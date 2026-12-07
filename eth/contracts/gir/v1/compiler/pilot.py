"""Fixed-program lowering pilot. Python is the test/assembly generator only.
Generated Lean fixtures compare every actual source and Mathlib TM2 step.
The external test limit is not the scheduler's internal metering feature.
"""
import itertools
import pathlib
import sys


class Assembly:
    def __init__(self, stack_max, out):
        self.stack_max, self.out, self.code = stack_max, out, []

    def reserve(self):
        self.code.append(None)
        return len(self.code) - 1

    def put(self, op):
        i = self.reserve()
        self.code[i] = op
        return i

    def push(self, r, b, next):
        return self.put(("push", r, bool(b), next))

    def pop(self, r, empty, zero, one):
        return self.put(("popBranch", r, empty, zero, one))

    def clear(self, r, done):
        loop = self.reserve()
        self.code[loop] = ("popBranch", r, done, loop, loop)
        return loop

    def move(self, r, dest, done):
        loop = self.reserve()
        z = self.push(dest, False, loop)
        o = self.push(dest, True, loop)
        self.code[loop] = ("popBranch", r, done, z, o)
        return loop

    def read_frame(self, dest, scratch, done, fail):
        # A frame is (1,b)* followed by 0; decode LSB-first by reversing.
        loop = self.reserve()
        transfer = self.move(scratch, dest, done)
        bit = self.pop(0, fail, self.push(scratch, False, loop),
                       self.push(scratch, True, loop))
        self.code[loop] = ("popBranch", 0, fail, transfer, bit)
        return loop

    def cleanup(self, done, keep=()):
        for r in range(self.stack_max + 1):
            if r not in keep:
                done = self.clear(r, done)
        return done

    def run(self, main, word):
        regs = [[] for _ in range(self.stack_max + 1)]
        regs[0] = list(word)
        pc, steps, peak = main, 0, len(word)
        while True:
            op, *args = self.code[pc]
            steps += 1
            assert steps < 1000000, "pilot test limit"
            if op == "halt":
                assert all(not v for i, v in enumerate(regs) if i != self.out)
                return regs[self.out], steps, peak
            if op == "push":
                r, b, pc = args
                regs[r].insert(0, b)
            elif op == "popBranch":
                r, e, z, o = args
                pc = (o if regs[r].pop(0) else z) if regs[r] else e
            elif op == "jump":
                pc, = args
            else:
                raise ValueError(op)
            peak = max(peak, sum(map(len, regs)))

    def lean(self, name, main):
        assert all(self.code)
        def fmt(op):
            return "." + " ".join(str(x).lower() if isinstance(x, bool)
                                    else str(x) for x in op)
        code = ",\n  ".join(map(fmt, self.code))
        return (f"def {name} : Source :=\n"
                f"  let code : Array (Instr {self.stack_max} {len(self.code)-1}) := #[\n  {code}]\n"
                f"  {{ stackMax := {self.stack_max}, labelMax := {len(self.code)-1}, "
                f"inputStack := 0, outputStack := {self.out}, main := {main}, "
                "code := fun pc => code[pc.val]! }\n")


def multiply():
    # I, A, B, accumulator, saved A, reversed sum, output.
    a = Assembly(6, 6)
    halt = a.put(("halt",))
    finish = a.cleanup(halt, (6,))
    fail = a.cleanup(halt)
    trim = a.reserve()
    rest = a.move(5, 6, finish)
    a.code[trim] = ("popBranch", 5, a.push(6, False, finish), trim,
                    a.push(6, True, rest))
    output = a.move(3, 5, trim)
    loop = a.reserve()
    shift = a.push(1, False, loop)
    restore = a.move(4, 1, a.move(5, 3, shift))
    carry_loops = [a.reserve(), a.reserve()]
    for carry, label in enumerate(carry_loops):
        starts = []
        for abit in (None, 0, 1):
            branches = []
            for cbit in (None, 0, 1):
                if abit is None and cbit is None:
                    dest = a.push(5, True, restore) if carry else restore
                else:
                    value = (abit or 0) + (cbit or 0) + carry
                    dest = a.push(5, value % 2, carry_loops[value // 2])
                branches.append(dest)
            dest = a.pop(3, *branches)
            if abit is not None:
                dest = a.push(4, abit, dest)
            starts.append(dest)
        a.code[label] = ("popBranch", 1, *starts)
    a.code[loop] = ("popBranch", 2, output, shift, carry_loops[0])
    main = a.read_frame(1, 4, a.read_frame(2, 4, loop, fail), fail)
    return a, main


def lookup():
    # I, query, saved query, key, value/output.
    a = Assembly(4, 4)
    halt = a.put(("halt",))
    finish = a.cleanup(halt, (4,))
    fail = a.cleanup(halt)
    found = a.push(4, True, finish)
    missing = a.push(4, False, finish)
    loop = a.reserve()
    mismatch = a.clear(3, a.move(2, 1, a.clear(4, loop)))
    cmp = a.reserve()
    short_key = a.pop(1, found, a.push(2, False, mismatch),
                      a.push(2, True, mismatch))
    zero = a.pop(1, mismatch, a.push(2, False, cmp), a.push(2, True, mismatch))
    one = a.pop(1, mismatch, a.push(2, False, mismatch), a.push(2, True, cmp))
    a.code[cmp] = ("popBranch", 3, short_key, zero, one)
    record = a.read_frame(3, 2, a.read_frame(4, 2, cmp, fail), fail)
    a.code[loop] = ("popBranch", 0, fail, missing, record)
    return a, a.read_frame(1, 2, loop, fail)


def bits(n):
    return [c == "1" for c in reversed(bin(n)[2:])]


def frame(w):
    return [x for b in w for x in (True, b)] + [False]


def ln(w):
    return "[" + ",".join(str(x).lower() for x in w) + "]"


def fixture(a, main, inputs):
    rows, max_steps, peak = [], 0, 0
    for word, want in inputs:
        got, steps, live = a.run(main, word)
        assert got == want, (word, got, want)
        max_steps = max(max_steps, steps)
        peak = max(peak, live)
        rows.append(f"({ln(word)},{ln(want)},{steps})")
    return rows, max_steps, peak


def main():
    m, mi = multiply()
    pairs = list(itertools.product(range(8), repeat=2))
    pairs += [(0, 255), (255, 0), (255, 255), (63, 17),
              (2**16-1, 2**9+1), (2**32-1, 2**17-1)]
    mf, mt, mp = fixture(m, mi, [(frame(bits(x)) + frame(bits(y)), bits(x*y))
                                  for x,y in pairs])
    l, li = lookup()
    records = [[], [(0,0)], [(1,2),(3,7)], [(0,5),(1,3),(2,8),(4,255)],
               [(1,1),(2,2),(4,4),(8,8),(16,16),(32,32)]]
    cases = []
    for rs in records:
        for q in (0,1,2,3,4,7,8,16,32,99):
            word = frame(bits(q))
            for k,v in rs:
                word += [True] + frame(bits(k)) + frame(bits(v))
            word += [False]
            value = dict(rs).get(q)
            want = [False] if value is None else [True]+bits(value)
            cases.append((word,want))
    lf, lt, lp = fixture(l, li, cases)
    output = "import CompilerPilot\nopen GIR.CompilerPilot GIR.Contract.V1\n"
    output += "set_option maxHeartbeats 0\nset_option maxRecDepth 4096\n"
    output += m.lean("mulProgram",mi) + l.lean("lookupProgram",li)
    output += """
def checkAll (name : String) (S : Source) (cases : List (Word × Word × Nat)) : IO Unit := do
  for (w, expected, ticks) in cases do
    match checkTrace S (ticks+1) w expected with
    | .ok actual =>
      if actual != ticks then throw (IO.userError s!"{name}: tick mismatch")
    | .error e => throw (IO.userError s!"{name}: {e}")
  IO.println s!"{name}: {cases.length} exact source/FinTM2 traces passed"
"""
    output += "#eval checkAll \"multiply\" mulProgram [\n" + ",\n".join(mf) + "]\n"
    output += "#eval checkAll \"lookup\" lookupProgram [\n" + ",\n".join(lf) + "]\n"
    pathlib.Path(sys.argv[1]).write_text(output)
    print(f"multiply: {len(mf)} source fixtures, {len(m.code)} labels, max {mt} steps, peak {mp} bits")
    print(f"lookup: {len(lf)} source fixtures, {len(l.code)} labels, max {lt} steps, peak {lp} bits")


if __name__ == "__main__":
    main()
