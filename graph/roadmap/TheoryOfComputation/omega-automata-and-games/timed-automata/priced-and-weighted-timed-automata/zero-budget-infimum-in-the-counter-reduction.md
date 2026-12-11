# The zero-budget infimum in the counter-machine reduction

Bhave, Krishna and Trivedi define $\mathrm{OptCost}(q,q')$ as the infimum
of the costs of finite runs between locations $q$ and $q'$. Their decision
problem compares this infimum with a budget $B$. At $B=0$, what must a
reduction establish about the costs of runs on each negative machine instance?

## Expansion

Use the initial valuation specified by the reduction. When the machine target
is unreachable, the required conclusion for this budget is
$\mathrm{OptCost}(q,q')>0$, with infimum $+\infty$ if there are no target
runs. If there are target runs, the question is whether their costs have a
positive lower bound for that instance, not merely whether every one has
positive cost. The bound need not be the same for different machines.

## Depends on

- [Priced timed automata with nonlinear prices](priced-timed-automata-with-nonlinear-prices.md)
- [From two-counter reachability to a run of cost zero](two-counter-reduction-to-zero-cost-reachability.md)

## Proof depends on

None.

## Sources

- D. Bhave, S. N. Krishna and A. Trivedi, [“On Nonlinear Prices in Timed Automata”](https://doi.org/10.4204/EPTCS.232.9), *EPTCS* 232 (2016), 65–78, §2, p. 68 (definition of $\mathrm{OptCost}$ and Theorem 2.1); §3, pp. 69–70 (the reduction's exact-zero condition).
