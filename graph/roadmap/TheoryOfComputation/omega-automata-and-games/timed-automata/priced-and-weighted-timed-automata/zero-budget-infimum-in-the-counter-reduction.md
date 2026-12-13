# The zero-budget infimum in the counter-machine reduction

In §2, Bhave, Krishna and Trivedi define $\mathrm{OptCost}(q,q')$ as the
infimum of the costs of finite runs from location $q$ to location $q'$.
Neither argument specifies a clock valuation. By contrast, the simulation in
§3 starts from the valuation encoding the machine's initial counters. The
infimum over runs from that fixed configuration is not the definition of
$\mathrm{OptCost}(q,q')$.

## Expansion

To apply the location-to-location problem of §2, show that the constructed
locations enforce the intended endpoint valuations: a run counted from $q$
to $q'$ must enter the simulation with the prescribed initial valuation and
reach the encoding of the prescribed target configuration to exit. Section 3
proposes scaling the endpoint valuations to integer coordinates; the
obligation concerns which runs the constructed locations actually admit.

At budget zero, a negative machine instance requires
$\mathrm{OptCost}(q,q')>0$. If there are no runs between the locations, the
infimum is $+\infty$. Otherwise one must exhibit, for that machine instance,
some $\varepsilon>0$ such that every run from $q$ to $q'$ costs at least
$\varepsilon$. Showing only that each run has positive cost does not supply
this bound. Different instances need not share the same $\varepsilon$.

## Depends on

- [Priced timed automata with nonlinear prices](priced-timed-automata-with-nonlinear-prices.md)
- [From two-counter reachability to a run of cost zero](two-counter-reduction-to-zero-cost-reachability.md)

## Proof depends on

None.

## Sources

- D. Bhave, S. N. Krishna and A. Trivedi, [“On Nonlinear Prices in Timed Automata”](https://doi.org/10.4204/EPTCS.232.9), *EPTCS* 232 (2016), 65–78, §2, p. 68 (definition of $\mathrm{OptCost}$ and Theorem 2.1); §3, pp. 69–70 (the reduction's exact-zero condition).
