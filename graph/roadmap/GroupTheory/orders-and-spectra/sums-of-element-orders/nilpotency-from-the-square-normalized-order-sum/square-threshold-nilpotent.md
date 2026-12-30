# Nilpotency from the square-normalized order sum

Let $G$ be a finite group. If

$$
\sigma(G)>\frac{13}{36},
$$

then $G$ is nilpotent. The inequality is strict. The group $S_3$, with $\psi=13$ and order $6$, attains the threshold and is not nilpotent; thus the constant cannot be lowered.

The denominator in $\sigma(G)$ is $|G|^2$, not $\psi(C_{|G|})$.

## Depends on

- [Normalization by the square of the group order](../square-normalized-sum.md)
- [Nilpotent group](../../../commutators-and-engel-conditions/nilpotent-group.md)

## Proof depends on

- [Small cyclic index](../large-normalized-sum-small-index.md)
- [Abelian groups are nilpotent](../../../soluble-finite-groups/fitting-and-frattini-subgroups/abelian-groups-are-nilpotent.md): the case where $G$ is cyclic.
- [Dihedral quotient from an odd inversion factor](dihedral-quotient-from-an-odd-inversion-factor.md): a non-nilpotent group with a cyclic subgroup of index two has such a quotient.
- [Normal quotient bound](../normal-quotient-bound.md)
- [Sum of element orders of a dihedral group](order-sum-of-a-dihedral-group.md)

## Expansion

A good expansion starts by checking the statement, with its strict inequality, against Theorem 1.1(c) of the source below. With the pages listed above proved,
only the deduction remains: $G$ is cyclic or has a cyclic subgroup of index two; it is nilpotent in the first case, and in the second a dihedral quotient of a
group that is not nilpotent would contradict the quotient bound and the order sum.

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), Theorem 1.1(c) (not read; unverified), for the criterion. The proof through a dihedral quotient is derived here.
