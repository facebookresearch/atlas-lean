# Babai–Seress subexponential diameter bound for all permutation groups

Every permutation group $G \le S_n$ satisfies the unconditional worst-case diameter bound $\mathrm{diam}(G) \le \exp\bigl((1 + o(1))\sqrt{n \ln n}\bigr)$ as $n \to \infty$, matching Landau's maximum element order in $S_n$.

For every $\varepsilon > 0$, there exists $N(\varepsilon) \in \mathbb{N}$ such that for every integer $n \ge N(\varepsilon)$ and every subgroup $G \le S_n$, the worst-case Cayley diameter satisfies

$$\mathrm{diam}(G) \le \exp\!\left((1 + \varepsilon)\sqrt{n \ln n}\right).$$

## Depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)

## Proof depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Babai–Seress subexponential diameter bound for $S_n$ and $A_n$](babai-seress-symmetric-group-subexponential-diameter.md)

## Expansion

Decompose the proof of Babai–Seress (1992, Theorem 1.1) into: (1) bounding the diameter of a permutation group via a strong generating set along a stabilizer chain and Schreier trees, (2) bounding the lengths of strong generators in terms of the maximum element order in $S_n$ (Landau's function) and the Babai–Seress bound on symmetric/alternating composition factors, and (3) assembling the sifting bound across orbits to yield $\exp((1 + o(1))\sqrt{n \ln n})$.

## Sources

- L. Babai and Á. Seress, *On the diameter of permutation groups*, European J. Combin. 13(4) (1992), 231–243, Theorem 1.1, [DOI: 10.1016/s0195-6698(05)80029-0](https://doi.org/10.1016/s0195-6698(05)80029-0).
