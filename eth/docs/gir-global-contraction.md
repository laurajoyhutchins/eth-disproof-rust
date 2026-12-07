# Global contraction qualification

Independent [run 47854365574](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47854365574),
job 146751211906, exact source head 437d202d332796a6122e7cef3f89c1a844cce3c9, succeeded with pinned Lean 4.34.1.
GirGlobalContraction.lean blob a0041992b68c52e911cbe88739bacb419a732e63.
30 modules, 261 printed axiom checks (11 new);
standard foundational axioms only. No sorryAx or evaluation panics.
Proof-style CI passed.

- checkedFactor_congr proves exact locality of the actual checked factors.
- expandProducts_choices and tuple_product_global connect the actual
  expansion to local tuples and reconstructed global words.
- contract_global reindexes the actual contract over global words.
- globalChecked_gate and globalChecked_fibre prove that only the unique
  genuine advice pair contributes; any failed local check annihilates
  the product.
- int_sum_swap and int_sum_single justify signed finite reindexing.
- contract_advice_sum eliminates both enumerated advice domains for a
  fixed axis and selection. This still retains the geographic owner
  filter and cluster-ordered unchecked factors.

Remaining: connect actual nested runtime folds to the reindexed sum,
selection expansion/truncation, owner completeness, signed clause
semantics, input incidence multiplicity, and exact count. No runtime
change or resource claim. Unmerged stack.
