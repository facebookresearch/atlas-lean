# Babai–Seress subexponential diameter bound for $S_n$ and $A_n$

The worst-case Cayley diameters of the symmetric group $S_n$ and alternating group $A_n$ satisfy $\mathrm{diam}(S_n), \mathrm{diam}(A_n) \le \exp\bigl((1 + o(1))\sqrt{n \ln n}\bigr)$ as $n \to \infty$.

For every $\varepsilon > 0$, there exists $N(\varepsilon) \in \mathbb{N}$ such that for every integer $n \ge N(\varepsilon)$ and $G \in \{A_n, S_n\}$, the worst-case Cayley diameter satisfies

$$\mathrm{diam}(G) \le \exp\!\left((1 + \varepsilon)\sqrt{n \ln n}\right).$$

Equivalently, $\mathrm{diam}(S_n) \le \exp\bigl((1 + o(1))\sqrt{n \ln n}\bigr)$ and $\mathrm{diam}(A_n) \le \exp\bigl((1 + o(1))\sqrt{n \ln n}\bigr)$. The exponent $\sqrt{n \ln n}$ matches Landau's bound on the maximum order of an element of $S_n$, reflecting the element-order bottleneck of constructing a $3$-cycle by powering a permutation of bounded support.

## Depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)
- [The alternating group on a finite set with at least five elements is simple](../../permutation-groups/symmetric-groups/simplicity-of-alternating-groups/alternating-group-simple.md)

## Expansion

Decompose the Babai–Seress (1988) proof into: (1) constructing a non-identity element of small support via short commutators and Schreier-tree coset representatives, (2) powering a permutation of $S_n$ using Landau's element-order bound $g(n) = \exp((1+o(1))\sqrt{n \ln n})$ to isolate a $3$-cycle (or transposition) as a word of length at most $\exp((1+o(1))\sqrt{n \ln n})$, and (3) conjugating that $3$-cycle across a spanning Schreier tree on ordered triples to express every permutation in $A_n$ (or $S_n$) as a short product of conjugate $3$-cycles.

## Sources

- L. Babai and Á. Seress, *On the diameter of Cayley graphs of the symmetric group*, J. Combin. Theory Ser. A 49(1) (1988), 175–179, Theorem 1.1, [DOI: 10.1016/0097-3165(88)90033-7](https://doi.org/10.1016/0097-3165(88)90033-7).
