# Causal sets and Malament's theorem

**Theorem (Penrose, §33.1 (not read; unverified)).** Penrose (§33.1) states that a bijection between future- and past-distinguishing spacetimes of dimension $\ge 3$ preserving the chronological relation in both directions is a smooth conformal isometry, motivating locally finite causal-set models.

Setting. Spacetimes are connected, smooth, time-oriented Lorentzian manifolds of signature $(-, +, \dots, +)$; $p \ll q$ is the chronological relation and $I^\pm(p)$ the chronological future and past ([chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)). A spacetime is **future-distinguishing** if $I^+(p) = I^+(q)$ implies $p = q$ and **past-distinguishing** if $I^-(p) = I^-(q)$ implies $p = q$ ([causal hierarchy](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)).

1. (Causal sets.) A **causal set** is a set $C$ with a partial order $\preceq$ (reflexive, antisymmetric and transitive) that is **locally finite**: for all $x, y \in C$ the interval $\{z \in C : x \preceq z \preceq y\}$ is finite. Two causal sets are isomorphic if there is an order-preserving bijection with order-preserving inverse.
2. (Malament's theorem.) Let $(M, g)$ and $(M', g')$ be spacetimes of the same dimension $n \ge 3$, each future- and past-distinguishing. If $f : M \to M'$ is a bijection such that for all $p, q \in M$

    $$
    p \ll q \iff f(p) \ll' f(q),
    $$

    then $f$ is a homeomorphism, indeed a smooth diffeomorphism, and there is a smooth function $\Omega > 0$ on $M$ with $f^* g' = \Omega^2 g$.

Thus, on such spacetimes, the chronological order determines the topology, the differentiable structure and the conformal class of the metric, leaving only a volume factor. The causal-set programme (Penrose, §33.1 (not read; unverified)) models spacetime by a causal set whose counting measure supplies that volume factor; it is a proposal for quantum gravity without experimental confirmation.

## Depends on

- [Chronological and causal futures and the push-up property](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)
- [Lorentzian causal hierarchy of spacetimes](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)

## Proof depends on

- [Chronological and causal futures and the push-up property](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)
- [Lorentzian causal hierarchy of spacetimes](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §33.1 (not read; unverified).
