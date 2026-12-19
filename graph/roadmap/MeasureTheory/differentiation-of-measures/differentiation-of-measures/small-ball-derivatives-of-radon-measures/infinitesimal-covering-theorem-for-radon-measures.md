# Infinitesimal covering theorem for Radon measures

**Theorem (Kinnunen, §4.1, Theorem 4.12, p. 94).** Let $\lambda$ be a Radon measure on $\mathbb R^n$, write $\lambda^*$ for its outer measure, and let $A\subseteq\mathbb R^n$ be arbitrary. Let $\mathcal F$ be a family of closed balls such that, for every $x\in A$ and every $\delta>0$, it contains a closed ball centered at $x$ with radius in $(0,\delta)$. Then there is a countable pairwise disjoint subfamily $\mathcal G\subseteq\mathcal F$ such that

$$
\lambda^*\!\left(A\setminus\bigcup_{B\in\mathcal G}B\right)=0.
$$

For bounded $A$ of positive outer measure, let $Q=Q(n)$ be the number of subfamilies given by the [Besicovitch covering theorem](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=90). Choose an open superset $G$ with $\lambda(G)\le (1+1/(4Q))\lambda^*(A)$ and use only balls contained in $G$. Besicovitch gives $Q$ countable subfamilies that together cover $A$, with pairwise disjoint balls within each subfamily. By subadditivity, at least one subfamily has union of mass at least $\lambda^*(A)/Q$. By additivity on disjoint balls, a finite selection from that subfamily has mass at least $\lambda^*(A)/(2Q)$. Removing its union from $G$ bounds the uncovered outer measure by $(1-1/(4Q))\lambda^*(A)$. At each stage, the balls already chosen form a finite closed union, so points outside it still have arbitrarily small available balls disjoint from that union. Repeating the selection on the uncovered set drives its outer measure to zero (Theorem 4.12, pp. 94–96).

For unbounded $A$, choose concentric spheres about the origin with radii increasing to infinity, each of zero $\lambda$-mass. Apply the bounded case inside the innermost open ball and each successive open annulus, using only balls contained in the corresponding region. Selections from different regions are disjoint, and the uncovered set lies in the union of the omitted spheres and the null remainders from the bounded selections (Theorem 4.12, p. 96).

## Depends on

- [Regular measure](../../../measures/regular-measures/radon-measures/regular.md)

## Proof depends on

- [Measure of a set as an infimum over open supersets](../../../measures/regular-measures/outer-regularity-of-lebesgue-measure/measure-eq-i-inf-is-open.md): choose an open superset with nearly the same mass at each bounded selection stage.
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): compare the mass of the covered set with the sum over the $Q$ subfamilies, and combine the null remainders and spheres in the unbounded case.
- [Measure](../../../measures/measures-and-countable-additivity/measures/measure.md): compute the mass of a disjoint union of closed balls by summing their masses.

## Expansion

- Supply the Besicovitch covering theorem in the form that covers a bounded set by finitely many countable subfamilies, each consisting of pairwise disjoint balls, when the given family contains a closed ball centered at each point of the set (Kinnunen, §4.1, Theorem 4.2(2), pp. 87–93).
- Prove that only countably many radii $r>0$ can satisfy $\lambda(\{x\in\mathbb R^n:\lVert x\rVert=r\})>0$ (Kinnunen, §4.1, proof of Theorem 4.12, p. 96; left as an exercise).

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.1, Theorem 4.12 and its proof, pp. 94–96](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=97), using [Theorem 4.2(2), pp. 87–93](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=90) and the [null-sphere observation in the proof of Theorem 4.12, p. 96](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=99).
