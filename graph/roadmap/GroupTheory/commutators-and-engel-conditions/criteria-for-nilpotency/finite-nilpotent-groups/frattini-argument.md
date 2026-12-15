# Frattini's argument

Let $G$ be a finite group, $H$ a [normal subgroup](../../../group-basics/normal-subgroup.md) of $G$, $p$ a prime and $P$ a [Sylow $p$-subgroup](../../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) of $H$. Then

$$
G = H \cdot N_G(P),
$$

that is, every element of $G$ is a product $h n$ with $h \in H$ and $n$ in the [normalizer](../../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md) $N_G(P)$ of $P$ in $G$.

## Depends on

- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Sylow p-subgroup: a maximal p-subgroup](../../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md)
- [Normalizer of a subset of a group](../../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)

## Proof depends on

- [Sylow p-subgroups are conjugate](../../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroups-are-conjugate.md)

## Remarks

For an arbitrary group $G$ with a normal subgroup $H$ having only finitely many Sylow $p$-subgroups, Mathlib proves the lattice equality $N_G(P) \vee H = G$ for each Sylow $p$-subgroup $P$ of $H$: [`Sylow.normalizer_sup_eq_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L534 "Sylow.normalizer_sup_eq_top") (mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Proposition 6.22, p. 96.
