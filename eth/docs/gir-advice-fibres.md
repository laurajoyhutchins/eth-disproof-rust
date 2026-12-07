# GIR split-side advice checks and fibre uniqueness

Independent [run 47847126664](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47847126664),
job 146725762323, exact source head ef4244b1e5fa99ce97327891bbbb64b6540b9537: success.
Pinned Lean 4.34.1 core-only replay: 27 modules,
224 printed axiom checks (12 new), only the standard
foundational axioms propext, Classical.choice and Quot.sound.
No sorryAx or evaluation panics. Two unused simp-argument warnings
remain in GirAdviceFibres; these do not affect kernel checking.

- GirPreparedSupport Git blob 42e22ad3c5d53247ab836fbc49a55780bfa3ea0b
- GirAdviceFibres Git blob 03b651a04333205c92eafb7151a28964a2a79f38

## Established against actual execution

- occupied_side_coordinates: the mask bit selects exactly the left or
  right label for a slot's variable address; its reader has the other
  label. Added to GirPreparedSupport to reuse the existing private
  swap/slot facts without changing their statements or runtime code.
- AdviceSides and scheduled_advice_sides: both actual preparation
  branches have bounded labels, in-range slot variables, and exact
  mask-side colors. A nonempty occupied block is never omitted;
  the only permitted empty block has zero hint keys.
- hintVector_side_congr, left_hint_local and right_hint_local:
  actual hint counts depend only on the variables of their selected side.
- hintVector_split: the actual left and right integer hint lists add
  componentwise to the full hint list.
- localChecks_finite_congr: exact equality of the actual Boolean
  checker under agreement on in-range variables of the checked cluster.
- genuine_localChecks and localChecks_force_block: genuine full and
  partial advice passes every local check, and checks at both label
  colors force the two advice entries on each nonempty block. Equal
  label colors are covered by the same proof.
- localChecks_iff_genuine: for correctly shaped full and partial advice,
  all color checks pass iff both entire vectors are the genuine vectors.
  Includes the zero-width direct branch. The shape is an explicit
  premise, not an assumption about malformed runtime inputs.

## Remaining boundaries

Prove the actual foldChoices and unpack enumerate exactly the shaped
vectors in hintDomains, and that genuine full and split vectors occur
exactly once. Then combine with the assignment enumeration and
coefficient contraction proofs. Remote-selection truncation, ownership
completeness, signed clause semantics and final exact count remain open.
No new counting algorithm, no changes to countPrepared, no complexity
or ETH claim. Stacked on #543, unmerged.
