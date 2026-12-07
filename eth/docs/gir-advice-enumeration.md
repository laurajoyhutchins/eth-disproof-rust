# Exact advice enumeration and multiplicity

Independent [run 47848581709](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47848581709),
job 146730933860, successful kernel replay at exact source head 76095dc1f6d394b92c3d8e70a73140838fa0142b.
GirAdviceEnumeration.lean Git blob ac1e98a9d6e3a8af624399d80e57c14127551bde.
Pinned Lean 4.34.1: 28 modules, 240 printed axiom
checks, 16 new. No unexpected axioms, sorryAx or evaluation panics.
Proof-style CI succeeded. Earlier integer constructor injectivity
failure repaired by Int.ofNat.inj and exact source replay.

## Established

- choiceWords is a proof-only Cartesian enumeration. foldChoices_spec
  proves exact order and accumulator correspondence to the streaming
  fold, including nonempty prefixes and empty domains.
- choiceWords_length and choiceWords_nodup prove dimensions and no
  duplicates for duplicate-free coordinate domains. choiceWords_append_mem
  proves membership under concatenation.
- unpack_flatten and unpack_rectangular are inverse laws under the
  exact flat length or rectangular block shape, including width zero.
- adviceChoices is the exact unpacked domain of both actual advice loops.
  adviceChoices_nodup and adviceChoices_shape prove no duplicates
  and the shape used by the fibre uniqueness theorem.
- preparedAdvice_mem and splitAdvice_mem prove genuine vector membership;
  preparedAdvice_once and splitAdvice_once give multiplicity one.
- foldAdvice_spec identifies each actual streaming advice fold with the
  proof list. enumerated_checks_iff removes the previous explicit shape
  premise for actual enumerated advice; genuine_gamma_once proves exactly
  one accepted partial vector when the full advice is genuine.
- No existing runtime source changed and no materialization of the
  proof-only list was added to countPrepared.

## Remaining boundaries

Connect local assignment Cartesian choices to global words with exact
enumeration multiplicity, then reindex contraction over assignments
and advice, prove mask traversal and remote-selection truncation,
ownership completeness and signed literal/count semantics. No universal
counting or bit-complexity claim. Stacked on #544, unmerged.
