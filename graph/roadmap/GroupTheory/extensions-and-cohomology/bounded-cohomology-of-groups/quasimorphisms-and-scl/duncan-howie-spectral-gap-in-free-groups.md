# Duncan-Howie spectral gap theorem for stable commutator length in free groups

In any free group $F$, every nontrivial element $g \in [F, F] \setminus \{1\}$ satisfies the uniform spectral gap $\mathrm{scl}_F(g) \ge 1/2$.

**Theorem (Duncan–Howie, 1991).** Let $F$ be a free group and let $g \in [F, F] \setminus \{1\}$ be any nontrivial element of the commutator subgroup. Then

$$
\mathrm{scl}_F(g) \ge \frac{1}{2}.
$$

## Depends on

- [Free group](../../../free-groups/free-group.md)
- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)

## Proof depends on

- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)
- [Free group](../../../free-groups/free-group.md)
- [The end-to-start cancellation test](../../../free-groups/cyclically-reduced-words/end-to-start-test.md)
- [Lower bounds pass to the infimum](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/lower-bounds-pass-to-the-infimum.md)

## Expansion

Split out: (1) topological interpretation of $\mathrm{cl}_F(g^n)$ as the minimal genus of an oriented compact connected surface $S$ with one boundary component mapped to the loop $g^n$ in a rose $K(F, 1)$; (2) Brodskii's theorem that every torsion-free one-relator group $\langle F \mid g \rangle$ is locally indicable and right-orderable (Calegari Theorem 4.109); (3) Howie's non-vanishing lemma for proper subwords of a cyclically reduced relator $g$ in $\langle F \mid g \rangle$ (Calegari Lemma 4.110); and (4) the Duncan–Howie combinatorial curvature / Magnus–Howie tower argument bounding the Euler characteristic $-\chi(S) \ge n$ for any admissible surface bounding $g^n$ without disk components, yielding $\mathrm{scl}_F(g) = \inf (-\chi(S) / (2n)) \ge 1/2$ (Calegari Theorem 4.111; Duncan–Howie Theorem 3.3).

## Sources

- Andrew J. Duncan and James Howie, *The genus problem for one-relator products of locally indicable groups*, Math. Z. 208 (1991), 225–237, [DOI 10.1007/BF02571522](https://doi.org/10.1007/BF02571522), Theorem 3.3.
- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 4, Theorem 4.111.
