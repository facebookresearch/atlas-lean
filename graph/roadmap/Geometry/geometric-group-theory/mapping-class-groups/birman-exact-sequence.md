# Birman exact sequence for punctured surfaces

For every connected orientable surface $S$ with negative Euler characteristic $\chi(S) < 0$ and marked point $x_0 \in \operatorname{int}(S)$, forgetting $x_0$ fits into a short exact sequence with kernel $\pi_1(S, x_0)$ embedded by the point-pushing homomorphism into $\mathrm{Mod}(S, x_0)$.

**Theorem (Birman Exact Sequence, 1969 — Farb–Margalit, Theorem 4.6).** Let $S$ be a connected orientable surface (possibly with boundary or punctures) satisfying $\chi(S) < 0$, and let $x_0 \in \operatorname{int}(S)$ be an additional marked point (with $\mathrm{Mod}(S, x_0)$ denoting the group of isotopy classes of orientation-preserving homeomorphisms fixing $\partial S$ pointwise and fixing $x_0$). Then there is a short exact sequence of groups

$$
1 \longrightarrow \pi_1(S, x_0) \xrightarrow{\;\mathrm{Push}\;} \mathrm{Mod}(S, x_0) \xrightarrow{\;\mathrm{Forget}\;} \mathrm{Mod}(S) \longrightarrow 1.
$$

Here $\mathrm{Forget}$ forgets the marked point $x_0$, and $\mathrm{Push}([\alpha])$ is the **point-pushing map** obtained by dragging $x_0$ along a loop $\alpha$ based at $x_0$ via an ambient isotopy of $S$. When $\alpha$ is a simple loop in $S$, $\mathrm{Push}([\alpha]) = T_{\alpha_L} T_{\alpha_R}^{-1}$ is the product of Dehn twists about the two boundary components $\alpha_L, \alpha_R$ of a regular annular neighborhood of $\alpha$ (which are isotopic in $S$ but separated by $x_0$ in $S \setminus \{x_0\}$; Farb–Margalit, Fact 4.7).

**Sharpness of $\chi(S) < 0$.** When $S = T^2$ ($\chi(T^2) = 0$), $\mathrm{Forget} : \mathrm{Mod}(T^2, x_0) \to \mathrm{Mod}(T^2)$ is an isomorphism of copies of $\mathrm{SL}_2(\mathbb{Z})$ and $\mathrm{Push}$ is the trivial homomorphism, because $\pi_1(\operatorname{Homeo}_0(T^2)) \cong \mathbb{Z}^2$ cancels $\pi_1(T^2, x_0)$ in the long exact sequence of the evaluation fibration.

**Proof outline.** Evaluating homeomorphisms at $x_0$ yields a locally trivial fiber bundle

$$
\operatorname{Homeo}^+(S, x_0) \longrightarrow \operatorname{Homeo}^+(S) \xrightarrow{\;\mathrm{ev}_{x_0}\;} S.
$$

Passing to the long exact sequence of homotopy groups gives

$$
\pi_1(\operatorname{Homeo}_0(S)) \longrightarrow \pi_1(S, x_0) \longrightarrow \mathrm{Mod}(S, x_0) \longrightarrow \mathrm{Mod}(S) \longrightarrow \pi_0(S) = 1.
$$

By the Earle–Eells / Hamstrom theorem, $\operatorname{Homeo}_0(S)$ is contractible whenever $\chi(S) < 0$, so $\pi_1(\operatorname{Homeo}_0(S)) = 1$ and $\mathrm{Push}$ is injective.

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Dehn twist about a simple closed curve](dehn-twist.md)
- [Kernel of a homomorphism from a group](../../../GroupTheory/group-basics/group-homomorphism-kernel.md)

## Proof depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Dehn twist about a simple closed curve](dehn-twist.md)

## Sources

- Joan S. Birman, *Mapping class groups and their relationship to braid groups*, Communications on Pure and Applied Mathematics 22 (1969), 213–238, [DOI 10.1002/cpa.3160220206](https://doi.org/10.1002/cpa.3160220206).
- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 4, Theorem 4.6 and Fact 4.7.
