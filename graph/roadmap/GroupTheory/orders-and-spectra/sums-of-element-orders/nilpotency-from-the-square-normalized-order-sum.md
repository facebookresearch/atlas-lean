# Nilpotency from the square-normalized order sum

Let $G$ be a finite group. If

$$
\sigma(G)>\frac{13}{36},
$$

then $G$ is nilpotent. The inequality is strict. The group $S_3$, with $\psi=13$ and order $6$, attains the threshold and is not nilpotent; thus the constant cannot be lowered.

The denominator in $\sigma(G)$ is $|G|^2$, not $\psi(C_{|G|})$.

The source's proof: by Lemma 2.1, $G$ is cyclic or has a cyclic subgroup of index $2$, which gives $G = C \rtimes H$ with $C$ cyclic of odd order and $H$ a Sylow $2$-subgroup with a normal cyclic maximal subgroup $M$ centralizing $C$. If $G$ were not nilpotent, $H$ would act nontrivially on some Sylow subgroup $C_{q^k}$ of $C$; quotienting by the other Sylow subgroups of $C$ leaves that action intact. Since $M$ centralizes $C$, the action factors through $H/M\cong C_2$ and stays nontrivial; quotienting by $M$ then gives a nontrivial semidirect product $C_{q^k} \rtimes C_2$, and the normal quotient bound with the bound $13/36$ for such products gives $\sigma(G) \le 13/36$.

## Depends on

- [Normalization by the square of the group order](square-normalized-sum.md)
- [Nilpotent group](../../commutators-and-engel-conditions/nilpotent-group.md)

- [A cyclic subgroup of index two gives a cyclic normal 2-complement](cyclic-normal-two-complement-from-a-cyclic-subgroup-of-index-two.md)
- [The square-normalized order sum of a nontrivial semidirect product C_{p^n} ⋊ C_2 is at most 13/36](order-sum-of-a-dihedral-type-semidirect-product-of-odd-prime-power-order.md)

## Proof depends on

- [Small cyclic index](large-normalized-sum-small-index.md)
- [Normal quotient bound](normal-quotient-bound.md)

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340v1), read in version 1, whose numbering is used (the source writes $\psi''$ for $\sigma$): Theorem 1.1 c) and its proof.
