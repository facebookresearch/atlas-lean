# Causal sets and Malament's theorem

**Theorem (Malament 1977).** A bijection between two future- and past-distinguishing spacetimes of dimension at least three that preserves the chronological relation in both directions is a smooth conformal isometry. This is the theorem behind causal set models, which take a locally finite partial order as the fundamental structure of spacetime.

Setting. Spacetimes are connected, smooth, time-oriented Lorentzian manifolds of signature $(-, +, \dots, +)$; $p \ll q$ is the chronological relation and $I^\pm(p)$ the chronological future and past ([chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)). A spacetime is **future-distinguishing** if $I^+(p) = I^+(q)$ implies $p = q$ and **past-distinguishing** if $I^-(p) = I^-(q)$ implies $p = q$ ([causal hierarchy](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)).

1. (Causal sets.) A **causal set** is a set $C$ with a partial order $\preceq$ (reflexive, antisymmetric and transitive) that is **locally finite**: for all $x, y \in C$ the interval $\{z \in C : x \preceq z \preceq y\}$ is finite. Two causal sets are isomorphic if there is an order-preserving bijection with order-preserving inverse.
2. (Malament's theorem.) Let $(M, g)$ and $(M', g')$ be spacetimes of the same dimension $n \ge 3$, each future- and past-distinguishing. If $f : M \to M'$ is a bijection such that for all $p, q \in M$

    $$
    p \ll q \iff f(p) \ll' f(q),
    $$

    then $f$ is a homeomorphism, indeed a smooth diffeomorphism, and there is a smooth function $\Omega > 0$ on $M$ with $f^* g' = \Omega^2 g$.

Thus, on such spacetimes, the chronological order determines the topology, the differentiable structure and the conformal class of the metric, leaving only a volume factor. The causal set programme (Bombelli, Lee, Meyer and Sorkin) models spacetime by a causal set, whose counting measure is proposed to supply that factor; it is a proposal for quantum gravity without experimental confirmation, and the statements above are theorems about spacetimes and definitions of discrete orders, not claims about nature.

## Depends on

- [Chronological and causal futures and the push-up property](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)
- [Lorentzian causal hierarchy of spacetimes](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)

## Proof depends on

- [Chronological and causal futures and the push-up property](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)
- [Lorentzian causal hierarchy of spacetimes](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)

## Remarks

Hawking, King and McCarthy proved the conclusion for strongly causal spacetimes under the extra hypothesis that $f$ is a homeomorphism; Malament dropped the continuity hypothesis, weakening strong causality to future and past distinguishability, by showing that the chronological relation determines the class of continuous timelike curves and hence the topology.

## Sources

- D. B. Malament, "The class of continuous timelike curves determines the topology of spacetime", *Journal of Mathematical Physics* 18 (1977), 1399–1404. https://doi.org/10.1063/1.523436
- S. W. Hawking, A. R. King and P. J. McCarthy, "A new topology for curved space-time which incorporates the causal, differential, and conformal structures", *Journal of Mathematical Physics* 17 (1976), 174–181. https://doi.org/10.1063/1.522874
- L. Bombelli, J. Lee, D. Meyer and R. D. Sorkin, "Space-time as a causal set", *Physical Review Letters* 59 (1987), 521–524. https://doi.org/10.1103/PhysRevLett.59.521
- E. Minguzzi and M. Sánchez, "The causal hierarchy of spacetimes", in *Recent Developments in Pseudo-Riemannian Geometry*, ESI Lectures in Mathematics and Physics, EMS, 2008, pp. 299–358. https://doi.org/10.4171/051-1/9
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §33.1 (theories where geometry has discrete elements).
