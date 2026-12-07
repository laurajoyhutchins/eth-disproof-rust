# Concrete finite locality qualification

Independent [run 47845424807](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47845424807),
job 146719826354, exact source head eb4a8d4705cae3695b88025bc866991db6332698: kernel replay success.
GirConcreteLocality.lean Git blob d9f19d4424065069f8c55f524fed29974b8acfc5.
Pinned Lean 4.34.1 core-only replay: 26 modules,
212 printed axiom dependency checks, nine new checks.
Only standard foundational axioms; no sorryAx or evaluation panics.

## Established

- mismatches_coordinate identifies each marker with the actual color
  comparison, not merely its total distance.
- place_finite_locality and direct_finite_locality prove finite variable
  and predicate dimensions, valid addresses, in-range incidence endpoints
  and term indices, and exact marker coordinates.
- scheduled_finite_locality combines both actual preparation branches.
- finite_color_bound proves each in-range variable is in a valid cluster.
- finite_local_linear and finite_remote_linear prove exact list equality
  under agreement on only the in-range variables of the reader or target
  cluster, respectively. The remote lemma uses supportOK, which is
  established by scheduled_scheme.
- finite_clause_local transfers locality to actual clausePart for
  selections from the prepared incidence list.
- join_agrees proves agreement of the joined global assignment with the
  actual local bit lookup on its assigned cluster.

These results discharge the concrete finite-index and marker premises of
the earlier locality lemmas. No existing runtime source changed.

## Remaining boundaries

Explicit Cartesian enumeration multiplicity, locality and correctness of
the split-side advice checks, advice-fibre enumeration, remote-selection
expansion and truncation, owner completeness, final count correctness
and resource bounds. No full Theorem 1 or ETH claim. Keep stacked until
integration is reviewed.
