# Transfer on a Sylow subgroup central in its normalizer

Let $p$ be prime and $P$ a Sylow $p$-subgroup of a finite group $G$, with $P\subseteq Z(N_G(P))$. Let $V:G\to P$ be the transfer of the identity of the abelian group $P$. For each $u\in P\setminus\{1\}$,

$$
V(u)=u^{[G:P]}\ne 1.
$$

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md)
- [Center of a group](../../group-basics/group-center.md)
- [Normalizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)
- [Transfer of a homomorphism to an abelian group](transfer-of-a-homomorphism.md)
- [Index of a subgroup](../../group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [Computing transfer by coset cycles](coset-cycle-formula-for-transfer.md), for the transfer product
- [Fusion in the center of a Sylow subgroup](fusion-in-the-center-of-a-sylow-subgroup.md), to identify the conjugate powers occurring in the product
- [The integer powers of a group element that equal the identity are the multiples of its order](../../orders-and-spectra/element-order-divides-exponent.md), to exclude a nonidentity element of $p$-power order being killed by an exponent prime to $p$

## Remarks

The [Mathlib restriction formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Transfer.lean#L264 "MonoidHom.transferSylow_eq_pow") allows $G$ to be infinite: it assumes that $P$ has finite index, that there are finitely many Sylow $p$-subgroups, and that the normalizer of $P$ centralizes $P$.

## Sources

- David A. Craven, [*Finite Group Theory*](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2012.pdf), Hilary Term 2012, §1.3, proof of Theorem 1.21, p. 16.
