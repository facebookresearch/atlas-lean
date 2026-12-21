# Return-time identity for several targets, component by component

The sum of the
expected positive return times over starting vertices in $B$ equals the number of vertices
in components meeting $B$. At finite horizon $n$, the sum over $x\in B$ and $j\le n$ of the
probability that the first return from $x$ to $B$ comes after step $j$ equals
$\sum_v$ `hitBy B n v`; by `target_visit_probability` this is the summed probability, from
every vertex, of visiting $B$ by time $n$. Non-hits have infinite time; no conditioning on
return is imposed.

## Sources

- Levin and Peres, *Markov Chains and Mixing Times*, second edition, [Lemma 21.12, Eq. (21.6), p. 296](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=312), for the stationary return identity in an irreducible chain. The disconnected identity and exact finite-horizon balance for labelled walks are proved here.
