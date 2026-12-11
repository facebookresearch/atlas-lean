# Regular-isotopy invariance and framing behavior of the Kauffman bracket

The normalized Kauffman bracket $\langle D \rangle_A$ is invariant under Reidemeister moves II and III, while positive and negative Reidemeister I twists multiply it by $-A^3$ and $-A^{-3}$, respectively.

Let $D$ be a nonempty link diagram.

1. **Reidemeister II invariance:** If $D'$ is obtained from $D$ by a single R2 move, then $\langle D' \rangle_A = \langle D \rangle_A$. Equivalently, expanding the two crossings in the R2 tangle yields coefficients $A^2 + A^{-2} + (-A^2 - A^{-2}) = 0$ on the cup-cap term and $1$ on the parallel-strands term.
2. **Reidemeister III invariance:** If $D'$ is obtained from $D$ by a single R3 move, then $\langle D' \rangle_A = \langle D \rangle_A$, following from one crossing expansion and two applications of R2 invariance.
3. **Reidemeister I framing law:** If $D_+$ (respectively $D_-$) is obtained from $D$ by adding a single positive (respectively negative) curl via R1, then

$$
\langle D_+ \rangle_A = -A^3 \langle D \rangle_A, \qquad \langle D_- \rangle_A = -A^{-3} \langle D \rangle_A.
$$

In the unnormalized $q$-bracket convention, an R2 move multiplies $\langle D \rangle_q$ by $-q$ (adding one positive and one negative crossing), an R3 move preserves $\langle D \rangle_q$, a positive R1 twist multiplies $\langle D \rangle_q$ by $q^{-1}$, and a negative R1 twist multiplies $\langle D \rangle_q$ by $-q^2$.

## Depends on

- [Kauffman bracket state-sum polynomial](kauffman-bracket-polynomial.md)
- [Reidemeister moves and Reidemeister's theorem](reidemeister-moves-and-theorem.md)

## Proof depends on

- [Kauffman bracket state-sum polynomial](kauffman-bracket-polynomial.md)

## Sources

- L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), no. 3, 395-407, Theorem 2.3, [doi:10.1016/0040-9383(87)90009-7](https://doi.org/10.1016/0040-9383(87)90009-7).
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 3, Lemma 3.2, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).
