# Upper bound for paired first occurrences

Let $F$ be a non-archimedean local field of characteristic zero. Fix a nontrivial unitary
additive character of $F$ and a sign $\epsilon\in\{1,-1\}$. Let $D$ be $F$, a quadratic extension
of $F$ or a quaternion division algebra over $F$, with the standard involution. Let $U$ be a
finite-dimensional nondegenerate $\epsilon$-Hermitian right $D$-space. Write $\bar G(U)$ for
its isometry group, replaced by the metaplectic double cover in the symplectic case.

Let $W_U$ be the group of Witt towers of enhanced oscillator representations and $t_U^\circ$
its anti-split tower. For a representation $\rho$ genuine for a tower $t$, let $n_t(\rho)$
be the least $D$-dimension of a space in $t$ in whose oscillator representation $\rho$ occurs.
The constant $d_{D,\epsilon}$ depends on the type of the $(-\epsilon)$-Hermitian left spaces:
$0$ for symplectic, $1$ for quaternionic Hermitian, $2$ for Hermitian or skew-Hermitian over
a quadratic extension, $3$ for quaternionic skew-Hermitian and $4$ for symmetric bilinear.

Suppose $t_1,t_2\in W_U$ satisfy $t_1-t_2=t_U^\circ$. Let $\pi$ be an irreducible smooth
admissible complex representation of $\bar G(U)$ genuine for $t_1$. Then $\pi$ is genuine for $t_2$ and

$$
n_{t_1}(\pi)+n_{t_2}(\pi)\le 2\dim_D U+d_{D,\epsilon}.
$$

## Depends on

- [Enhanced oscillator representations](enhanced-oscillator-representations.md)
- [Witt towers of enhanced oscillator representations form an abelian group](anisotropic-representatives-and-inverses-in-enhanced-witt-towers.md)
- [Occurrence of a representation in an enhanced oscillator representation](occurrence-in-enhanced-oscillator-representations.md)
- [First occurrence index of a representation in a Witt tower](first-occurrence-index.md)
- [Anti-split Witt tower](anti-split-witt-tower.md)

## Proof depends on

- [Occurrence in the stable range and Kudla's persistence principle](stable-range-occurrence-and-persistence.md)
- The alternative for occurrence in two classes of the Grothendieck group whose difference represents $t_U^\circ$ and whose dimensions sum to $2\dim_D U+d_{D,\epsilon}-2$.

## Expansion

Check the hypotheses and normalization in Corollary 5.7 and the occurrence alternative in Proposition 5.6. Separate the alternative from the passage to the two minima.

## Sources

- B. Sun and C.-B. Zhu, *Conservation relations for local theta correspondence*, arXiv:1204.2969v3 (2014), Corollary 5.7 and Proposition 5.6, and Proposition 1.6, equation (4), for $d_{D,\epsilon}$.
