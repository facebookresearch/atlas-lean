# Lower bound for first occurrences of a representation and its contragredient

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
admissible complex representation of $\bar G(U)$ genuine for $t_1$. Write $\pi^\vee$ for its smooth
contragredient and $-t_2$ for the inverse of $t_2$ in $W_U$. Then $\pi^\vee$ is genuine for
$-t_2$ and

$$
n_{t_1}(\pi)+n_{-t_2}(\pi^\vee)\ge 2\dim_D U+d_{D,\epsilon}.
$$

## Depends on

- [Enhanced oscillator representations](enhanced-oscillator-representations.md)
- [Witt towers of enhanced oscillator representations form an abelian group](anisotropic-representatives-and-inverses-in-enhanced-witt-towers.md)
- [Occurrence of a representation in an enhanced oscillator representation](occurrence-in-enhanced-oscillator-representations.md)
- [First occurrence index of a representation in a Witt tower](first-occurrence-index.md)
- [Anti-split Witt tower](anti-split-witt-tower.md)
- [Smooth and admissible representations of p-adic groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md)

## Proof depends on

- [Occurrence in the stable range and Kudla's persistence principle](stable-range-occurrence-and-persistence.md)
- Occurrence of the trivial representation in the sum of two enhanced oscillator representations in which $\pi$ and $\pi^\vee$ occur, respectively.
- The first occurrence of the trivial representation in the anti-split tower.

## Expansion

Check Proposition 6.2 for the inverse tower and the smooth dual. Check the first occurrence of the trivial representation against equation (9) before separating that step.

## Sources

- B. Sun and C.-B. Zhu, *Conservation relations for local theta correspondence*, arXiv:1204.2969v3 (2014), Proposition 6.2 and equation (9), and Proposition 1.6, equation (4), for $d_{D,\epsilon}$.
