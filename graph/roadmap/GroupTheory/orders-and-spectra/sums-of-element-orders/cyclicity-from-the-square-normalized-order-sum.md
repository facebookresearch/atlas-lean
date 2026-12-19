# Cyclicity from the square-normalized order sum

Let $G$ be a finite group. If

$$
\sigma(G)>\frac{7}{16},
$$

then $G$ is cyclic. The inequality is strict. The group $C_2\times C_2$, with $\psi=7$ and order $4$, attains the threshold and is not cyclic; thus the constant cannot be lowered.

The denominator in $\sigma(G)$ is $|G|^2$, not $\psi(C_{|G|})$.

The source's proof: $G$ is nilpotent by the nilpotency criterion, and by Lemma 2.1 it is cyclic or has a cyclic subgroup of index $2$, so $G = C \times H$ with $C$ cyclic of odd order and $H$ a Sylow $2$-subgroup with a cyclic maximal subgroup; $\sigma(H) = \sigma(G/C) \ge \sigma(G) > 7/16$, so $H$ is cyclic, and $G$, a direct product of cyclic groups of coprime orders, is cyclic.

## Depends on

- [Normalization by the square of the group order](square-normalized-sum.md)
- [Cyclic subgroups](../../group-basics/cyclic-subgroup.md)

- [Nilpotency from the square-normalized order sum](nilpotency-from-the-square-normalized-order-sum.md)
- [A cyclic subgroup of index two gives a cyclic normal 2-complement](cyclic-normal-two-complement-from-a-cyclic-subgroup-of-index-two.md)
- [Finite 2-groups with a cyclic maximal subgroup and a large square-normalized order sum](two-groups-with-a-cyclic-maximal-subgroup-and-large-order-sum.md)

## Proof depends on

- [Small cyclic index](large-normalized-sum-small-index.md)
- [Normal quotient bound](normal-quotient-bound.md)

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340v1), read in version 1, whose numbering is used (the source writes $\psi''$ for $\sigma$): Theorem 1.1 a) and its proof.
