# Local/global assignment enumeration qualification

Independent [run 47849619557](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47849619557),
job 146734544264, successful pinned Lean 4.34.1 replay at 4e524391561900c4ad2cd2efba41aa25139b6948.
GirAssignmentEnumeration.lean Git blob cc7f6aed928ef1a0848c6c96382bb978d062c342.
29 modules, 250 printed axiom checks, ten new.
Only standard foundational axioms; no sorryAx or evaluation panics.

- assignmentDomains and assignmentChoices use the actual range of
  cluster colors and actual words of each filtered cluster size.
- choiceWords_get, choiceWords_map_mem and assignmentChoices_word
  establish legal coordinate choices; assignmentChoices_nodup proves
  no repeated tuples.
- joined_splitWord and split_joinedWord establish both inverse laws
  on actual Boolean word lists, including empty clusters.
- joinedWords_nodup and joinedWords_mem give exact global multiplicity.
- assignment_enumeration_perm and scheduled_assignment_perm establish
  a permutation to the complete global Boolean enumeration for actual
  prepared objects. No global enumeration is inserted in countPrepared.

Remaining: connect expandProducts to these choice tuples and use
finite locality and advice checks to reindex the actual contraction
over global words; then eliminate advice fibres, prove selection
truncation/ownership and signed clause semantics. No exact count or
resource claim. Stacked on #545; unmerged.
