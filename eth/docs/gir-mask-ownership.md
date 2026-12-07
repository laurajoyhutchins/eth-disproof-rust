# Exact selection traversal and first-axis ownership

Independent [run 47855108415](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47855108415),
job 146753838681, successful pinned Lean 4.34.1 replay at 6f7e7562f13ea4d542012cd75fdb4a889e31fd63.
GirMaskOwnership.lean Git blob 76af693f1c7917ddb9c779e90fb0b263fdaf6b9a.
31 modules, 269 printed axiom checks, eight new;
only standard foundational axioms. No sorryAx or evaluation panics.
One unused simp-argument warning remains.

- foldMasks_spec proves exact order and accumulator correspondence
  of the actual streaming traversal to a proof-only enumeration.
- lowMasks_mem, lowMasks_nodup and lowMasks_once prove that each
  mask of the specified width and weight at most cap occurs once,
  and no other mask occurs.
- foldMasks_sum gives the exact integer sum of the actual selection loop.
- owner_firstLow and owner_some_spec prove that the actual owner returns
  the first eligible coordinate, when it exists.
- owner_exists proves that every positive-width exponent with
  total degree at most width times cap has an owner.

Remaining: prove the support invariant for actual polynomial products,
show omitted high-weight selections have no owned coefficients on that
axis, partition the entire polynomial into owner contributions, connect
the nested runtime folds to the global sum, and prove signed clause
and exact count semantics. No runtime changes, no resource claim.
Stacked on #547; unmerged.
