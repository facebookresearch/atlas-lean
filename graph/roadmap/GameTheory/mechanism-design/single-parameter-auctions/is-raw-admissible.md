# Admissible mechanisms with nonnegative reports

For `m` bidders, write `P` for the
product of `m` copies of `ν`. An allocation `p` and payment rule `x` satisfy these conditions:

* Each `t ↦ p t i` is measurable. At every profile, `0 ≤ p t i ≤ 1` and `∑ i, p t i ≤ 1`.
* Each `t ↦ x t i` is integrable under `P`, as is `t ↦ x (Function.update t i s) i` for every
  nonnegative report `s`.
* For each bidder and `ν`-almost every true type, truthful reporting gives at least the interim
  utility of **every** nonnegative report against truthful others (Bayesian incentive
  compatibility). A condition holding only almost everywhere in type–report pairs is weaker.
* For each bidder and `ν`-almost every true type, truthful interim utility is nonnegative
  (interim individual rationality).

The incentive and participation conditions use the interim allocations and payments under `P`.
The law and regularity hypotheses of the revenue comparison are separate from this structure.
