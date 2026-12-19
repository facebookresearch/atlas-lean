# Cusp forms on Γ₁(N) with rational q-expansions span all cusp forms

Let $k \ge 1$ and $N \ge 1$, and let $S$ be the complex vector space of cusp forms of weight $k$ on $\Gamma_1(N)$, each
written by its $q$-expansion $f = \sum_{n \ge 1} a_n q^n$, $q = e^{2\pi i z}$. For a subfield $K$ of $\mathbb{C}$ let
$S(K)$ be the $K$-vector space of the $f \in S$ whose coefficients $a_n$ all lie in $K$. For $d \in (\mathbb{Z}/N\mathbb{Z})^*$
let $R_d$ be the operator $f \mapsto f|_k \gamma$ on $S$, where $(f|_k\gamma)(z) = (cz + d')^{-k} f\bigl(\frac{az + b}{cz + d'}\bigr)$
for any $\gamma = \left(\begin{smallmatrix} a & b \\ c & d' \end{smallmatrix}\right) \in \Gamma_0(N)$ with $d' \equiv d \pmod N$,
which depends only on $d$. Then:

1. the map $\mathbb{C} \otimes_{\mathbb{Q}} S(\mathbb{Q}) \to S$, $c \otimes f \mapsto c f$, is an isomorphism, that is, $S$ has a
   basis of forms with rational $q$-expansion coefficients;
2. for every subfield $K$ of $\mathbb{C}$, the map $K \otimes_{\mathbb{Q}} S(\mathbb{Q}) \to S(K)$, $c \otimes f \mapsto c f$, is an
   isomorphism;
3. $S(\mathbb{Q})$ is stable under the operators $R_d$.

This is (2.6.1) of Deligne–Serre with the criterion of their §2.6, read through the identification of their §2.4. For a
field $K$ of characteristic $0$ they write $S_K$ for the space of cusp forms of weight $k$ on $\Gamma_1(N)$ defined over $K$
in the sense of their §2.1: laws that attach to an elliptic curve $E$ over a $K$-algebra, with an embedding
$\alpha \colon \mu_N \to E$, a section of $\omega_E^{\otimes k}$. They show $S_K = K \otimes_{\mathbb{Q}} S_{\mathbb{Q}}$ (2.6.1), and,
for a subfield $K'$ of $K$, that $f \in S_K$ lies in $S_{K'}$ exactly when the coefficients of its expansion $f_\infty(q)$
lie in $K'$. For $K = \mathbb{C}$, §2.4 identifies $S_{\mathbb{C}}$ with $S$ by the analytic quotient formula (2.4.2).
Section 2.5, immediately after (2.5.2) on p. 512, identifies $f_\infty$ with the analytic $q$-expansion, so that $S_K$ is $S(K)$ for every subfield $K$ of $\mathbb{C}$: items 1 and 2 are (2.6.1) for $\mathbb{C}$
and for $K$. Item 3 holds because $(f|R_d)(E, \alpha) = f(E, d\alpha)$ (formula (2.2.1)) is defined over every field over
which $f$ is; Deligne and Serre use it at the start of the proof of their Proposition 2.7.

## Depends on

- [Cusp form](../../../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S$ and the weight-$k$ slash action
- [Congruence subgroup $\Gamma_1(N)$](../../../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)
- [Congruence subgroup $\Gamma_0(N)$](../../../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for the representatives defining $R_d$

## Proof depends on

- [Cuspidality for geometric forms of level Γ₁(N)](cuspidality-for-geometric-forms-of-level-gamma-one.md), for the space $S_K$ of geometric cusp forms
- [Complex comparison for geometric cusp forms](complex-comparison-for-geometric-cusp-forms.md), for the complex space, the expansion and $R_d$
- [Base change and coefficient descent for geometric cusp forms](base-change-and-coefficient-descent-for-geometric-cusp-forms.md), for scalar extension and the coefficient criterion

## Expansion

- Transport scalar extension along the complex comparison and the coefficient criterion, identifying the resulting map on pure tensors for each subfield of $\mathbb C$.
- Check compatibility of the level substitution with rational base change and transport it to the indicated slash operator.

## Sources

- P. Deligne and J.-P. Serre, [*Formes modulaires de poids 1*](https://www.numdam.org/item/ASENS_1974_4_7_4_507_0.pdf#page=5), Annales scientifiques de l’École Normale Supérieure (4) 7 (1974), §§1.2–1.4, p. 508, for the analytic conventions; §§2.1–2.2, p. 510, including (2.2.1), for the geometric law and $R_d$; §2.4, (2.4.2), p. 511, for the analytic quotient and §2.5, immediately after (2.5.2), p. 512, for equality of the expansions; §2.6, (2.6.1) and the subfield criterion, p. 512, for items 1–2; first sentence of the proof of Proposition 2.7, p. 512, for item 3.
- P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in Mathematics 349 (1973), VII, 3.2 and VII, §4 (not read; unverified), as cited in Deligne–Serre §§2.5–2.6.
