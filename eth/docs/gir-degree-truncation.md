# Graded polynomial support and truncation

Independent [run 47877619616](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47877619616),
job 146833529741, successful pinned Lean 4.34.1 replay at 1ffdfc91f8c6afbf7cc68b7922d12937fb2f192f.
GirDegreeTruncation.lean blob 716359f53cc800c247ceb561271090917771cd17.
32 modules, 281 printed axiom checks, 12 new, only standard foundational
axioms. No sorryAx or panics. Earlier failed tactic revisions superseded.

Actual insert/add/neg/mul/product preserve graded support; exponent width,
total degree and coordinate degree add under fixed-width multiplication.
Each selected remote incidence contributes at least one degree on the
current axis. remoteSlots_partition counts each selected incidence once.
globalUnchecked_lower and omitted_selection_zero establish that every
omitted high-weight selection has zero owned coefficient sum.

Upper degree of the complete marked clause product, selection expansion,
ownership partition, runtime fold reindexing and signed clause semantics
remain separate. No runtime changes or resource claim. Unmerged stack.
