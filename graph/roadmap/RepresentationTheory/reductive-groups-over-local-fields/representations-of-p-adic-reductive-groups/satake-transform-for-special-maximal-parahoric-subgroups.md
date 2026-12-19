# Satake transform for special maximal parahoric subgroups

Let $F$ be a non-archimedean local field, $\mathbf{G}$ a [connected reductive group](../linear-algebraic-groups-over-local-fields.md) over $F$, $v_F$ a [special vertex](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) in the [Bruhat–Tits building](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md), and $K = K_{v_F}$ the special maximal [parahoric subgroup](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) of the [group of rational points](../linear-algebraic-groups-over-local-fields.md) $\mathbf{G}(F)$ attached to $v_F$. Let $P = MN$ be a [minimal parabolic subgroup](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) with Levi $M = \mathrm{Cent}_{\mathbf{G}}(A)$ for a [maximal $F$-split torus](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) $A$, and unipotent radical $N$. Write [$M(F)_1$](parahoric-quotient-lambda-m-of-a-levi-subgroup.md) and [$\Lambda_M$](parahoric-quotient-lambda-m-of-a-levi-subgroup.md) for the subgroup and quotient defined there, so $R := \mathbb{C}[\Lambda_M]$ with $\Lambda_M = M(F)/M(F)_1$. Let $\mathcal{H}_K := C_c(K \backslash \mathbf{G}(F)/K)$ be the [Hecke algebra](hecke-algebra-corners-and-character-independence.md) of $K$-bi-invariant compactly-supported functions under convolution for the [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md) on $\mathbf{G}(F)$ giving $K$ volume $1$. Let $\mathbf{M} := C_c(M(F)_1 N(F) \backslash \mathbf{G}(F)/K)$ be the space of functions supported on finitely many double cosets, with right convolution action of $\mathcal{H}_K$ and left $R$-action by normalized convolutions

$$r \cdot \phi(m) := \int_{M(F)} \delta_P^{1/2}(m_1) \, r(m_1) \, \phi(m_1^{-1} m) \, dm_1,$$

where $dm_1$ is the Haar measure on $M(F)$ giving $M(F)_1$ volume $1$, and $\delta_P$ is the [modulus character](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) on $P(F)$ with $\delta_P(m) := \lvert \det(\mathrm{Ad}(m); \mathrm{Lie}(N(F))) \rvert_F$ for $m \in M(F)$. The actions of $R$ and $\mathcal{H}_K$ on $\mathbf{M}$ commute. $\mathbf{M}$ is an $(R,\mathcal{H}_K)$-bimodule. Let $v_1 := \mathrm{char}(M(F)_1 N(F) K)$; the $R$-module $\mathbf{M}$ is free of rank $1$ with generator $v_1$. Given $f \in \mathcal{H}_K$, let $f^\vee \in R$ denote the unique element with

$$v_1 f = f^\vee v_1.$$

The Satake transform is the map $f \mapsto f^\vee$.

## Expansion

- Prove that $P(F) \cap K = (M(F) \cap K) \cdot (N(F) \cap K)$ (used without proof in Haines and Rostami, 2010, §9.1, proof of Corollary 9.1.2, citing F. Bruhat and J. Tits, *Groupes réductifs sur un corps local II*, 1984, 5.2.4).
- Prove that the actions of $R$ and $\mathcal{H}_K$ on $\mathbf{M}$ commute (stated without proof in Haines and Rostami, 2010, §9.2).
- Prove that the $R$-module $\mathbf{M}$ is free of rank $1$ with generator $v_1$ (Haines and Rostami, 2010, §9.2, Lemma 9.2.1).

## Depends on

- [Parabolic subgroups, Bruhat–Tits buildings and Moy–Prasad filtrations](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md)
- [Linear algebraic groups over local fields and their groups of rational points](../linear-algebraic-groups-over-local-fields.md)
- [Hecke-algebra corners of smooth representations and independence of their characters](hecke-algebra-corners-and-character-independence.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Parahoric quotient Lambda_M of a Levi subgroup](parahoric-quotient-lambda-m-of-a-levi-subgroup.md)

## Proof depends on

None.

## Sources

T. J. Haines and S. Rostami, The Satake isomorphism for special maximal parahoric Hecke algebras, Represent. Theory 14 (2010), 264–284, [arXiv:0907.4506v2](https://arxiv.org/abs/0907.4506v2): §9.2
