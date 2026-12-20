# Eichler–Shimura congruence relation and isomorphism for modular curves

For a prime $p \nmid N$, the Hecke correspondence $T_p$ on the mod-$p$ reduction of the modular curve $X_1(N)$ satisfies the Eichler–Shimura congruence relation $T_p = \mathrm{Frob}_p + \langle p \rangle \mathrm{Ver}_p$, matching Hecke eigenvalues with Frobenius traces on étale cohomology.

Let $N \ge 1$ be an integer, let $X_1(N)$ and $X_0(N)$ be the canonical smooth projective modular curves over $\mathbb{Q}$ with Jacobians $J_1(N)$ and $J_0(N)$, and let $p$ be a prime with $p \nmid N$. Because $p \nmid N$, $X_1(N)$ and $J_1(N)$ admit smooth proper integral models over $\mathbb{Z}_{(p)}$ with special fibers $X_1(N)_{\mathbb{F}_p}$ and $J_1(N)_{\mathbb{F}_p}$ over $\mathbb{F}_p$. Let $\mathrm{Frob}_p$ denote the relative $p$-power Frobenius endomorphism of $J_1(N)_{\mathbb{F}_p}$, let $\mathrm{Ver}_p$ denote its Verschiebung dual ($\mathrm{Frob}_p \circ \mathrm{Ver}_p = [p]$ and $\mathrm{Ver}_p \circ \mathrm{Frob}_p = [p]$), and let $\langle p \rangle$ be the diamond automorphism corresponding to $p \in (\mathbb{Z}/N\mathbb{Z})^\times$.

**Theorem (Eichler–Shimura congruence relation and cohomology isomorphism).**

1. **Eichler–Shimura congruence relation.** For every prime $p \nmid N$, as endomorphisms of $J_1(N)_{\mathbb{F}_p}$ (and of $J_0(N)_{\mathbb{F}_p}$ with $\langle p \rangle = 1$),

    $$T_p = \mathrm{Frob}_p + \langle p \rangle \mathrm{Ver}_p \in \mathrm{End}\bigl(J_1(N)_{\mathbb{F}_p}\bigr).$$

    Equivalently, on the $\ell$-adic étale cohomology $H^1_{\mathrm{et}}(X_1(N)_{\bar{\mathbb{Q}}}, \mathbb{Q}_\ell)$ (for any prime $\ell \ne p$, where geometric Frobenius acts as the dual of the Frobenius endomorphism on the Tate module $V_\ell J_1(N)$), geometric Frobenius $\mathrm{Frob}_p^{\mathrm{geom}}$ satisfies the quadratic Hecke polynomial

    $$\bigl(\mathrm{Frob}_p^{\mathrm{geom}}\bigr)^2 - T_p\,\mathrm{Frob}_p^{\mathrm{geom}} + p\,\langle p \rangle = 0.$$

2. **Eichler–Shimura isomorphism (weight $2$).** Over $\mathbb{C}$, there is a canonical Hecke-equivariant isomorphism

    $$H^1\bigl(X_1(N)(\mathbb{C}), \mathbb{C}\bigr) \cong S_2(\Gamma_1(N)) \oplus \overline{S_2(\Gamma_1(N))},$$

    and for every weight-$2$ normalized Hecke newform $f \in S_2(\Gamma_0(N), \chi)$ with $T_p f = a_p f$ and every prime $\ell$, the $2$-dimensional $\ell$-adic Galois representation $\rho_{f,\ell}$ realized on the $f$-isotypic quotient of $H^1_{\mathrm{et}}(X_1(N)_{\bar{\mathbb{Q}}}, \bar{\mathbb{Q}}_\ell)$ is unramified at every prime $p \nmid N\ell$ with

    $$\mathrm{Tr}\bigl(\rho_{f,\ell}(\mathrm{Frob}_p^{\mathrm{geom}})\bigr) = a_p, \qquad \det\bigl(\rho_{f,\ell}(\mathrm{Frob}_p^{\mathrm{geom}})\bigr) = \chi(p)\,p.$$

Boundary conditions: good reduction requires $p \nmid N$, and the $\ell$-adic étale comparison requires $\ell \ne p$; for higher weights $k \ge 2$, Deligne's theorem generalizes the isomorphism and relation to the cohomology of the symmetric-power local system $\mathrm{Sym}^{k-2} R^1 \pi_* \mathbb{Q}_\ell$ on the universal elliptic curve over $Y_1(N)$.

## Depends on

- [Shimura datum and complex Shimura variety](shimura-datum-and-shimura-variety.md), for the modular curve as a $\mathrm{GL}_2$ Shimura variety
- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md), for the modular curve $X_1(N)$ and its canonical model over $\mathbb{Q}$
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for the Hecke endomorphisms $T_p$ on the modular Jacobian
- [Hecke algebra of the Jacobian of a modular curve](../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/hecke-algebra-of-the-modular-jacobian.md), for the Hecke algebra of the modular Jacobian
- [The decomposition of $\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$ into right cosets](../../../NumberTheory/modular-forms-q-series/hecke-operators/double-coset-diag-eq-i-union.md), for the double coset decomposition of $T_p$

## Proof depends on

- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md), for the moduli interpretation of $X_1(N)$ over $\mathbb{Z}_{(p)}$ ($p \nmid N$)
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for decomposing the mod-$p$ Hecke correspondence $X_1(N, p)_{\mathbb{F}_p}$ into Frobenius and Verschiebung graphs
- [Hecke algebra of the Jacobian of a modular curve](../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/hecke-algebra-of-the-modular-jacobian.md), for Hodge decomposition of $H^1(X_1(N)(\mathbb{C}), \mathbb{C})$ and Hecke equivariance

## Sources

- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of the Mathematical Society of Japan 11, Princeton University Press, 1971, Chapter 7, §7.4, Theorem 7.9, and Chapter 8, §8.2 ([DOI](https://doi.org/10.1515/9781400883929)).
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228, Springer, 2005, Chapter 8, §8.7, Theorem 8.7.2, and Chapter 9, §9.5 ([DOI](https://doi.org/10.1007/978-0-387-27226-9)).
- P. Deligne, "Formes modulaires et représentations $\ell$-adiques", Séminaire Bourbaki, Exp. 355, Lecture Notes in Math. 179, Springer, 1971, pp. 139–172 ([Numdam](https://www.numdam.org/item/SB_1968-1969__11__139_0/)).
