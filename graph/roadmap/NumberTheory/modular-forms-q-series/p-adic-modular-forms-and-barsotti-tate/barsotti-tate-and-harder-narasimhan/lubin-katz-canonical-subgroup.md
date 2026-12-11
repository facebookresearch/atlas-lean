# Lubin–Katz canonical subgroup theorem

For a generalized elliptic curve $E$ over $\mathcal{O}_K$ whose Hasse invariant has valuation $v_p(E) < \frac{p}{p+1}$, the $p$-torsion $E[p]$ contains a unique canonical subgroup $C_1 \subset E[p]$ of rank $p$ lifting $\ker(F)$, which, when $v_p(E) < 1/2$, coincides with the first step of Fargues's Harder–Narasimhan filtration of $E[p]$.

**Theorem (Lubin–Katz, 1973, Theorem 3.10.7; Fargues, 2010).** Let $K$ be a complete non-archimedean field of mixed characteristic $(0, p)$ with valuation ring $\mathcal{O}_K$ and valuation $v_p(p) = 1$, and let $E/\mathcal{O}_K$ be an elliptic curve whose Hasse invariant valuation is $v_p(E) := \min(1, v_p(\widetilde{A}(E)))$ (where $\widetilde{A}(E)$ is any lift of the Hasse invariant in $\mathcal{O}_K$). Suppose

$$
v_p(E) < \frac{p}{p + 1}.
$$

Then:

1. (**Existence and uniqueness**) $E[p]$ contains a unique closed finite locally free subgroup scheme $C_1 \subset E[p]$ of rank $p$ (the **canonical subgroup**) satisfying $\deg(C_1) = 1 - v_p(E) > \frac{1}{p+1}$, lifting $\ker(F \colon E \to E^{(p)})$ over $\mathcal{O}_K / p^{1 - v_p(E)} \mathcal{O}_K$. When $v_p(E) < 1/2$, $C_1$ coincides with the first step $G_1$ of Fargues's Harder–Narasimhan filtration of $E[p]$, with slope $1 - v_p(E) > v_p(E) = \mu(E[p]/C_1)$.
2. (**Effect of quotienting by $C_1$**) If $v_p(E) < \frac{1}{p+1}$, then the quotient elliptic curve $E' = E/C_1$ has Hasse invariant valuation $v_p(E') = p\,v_p(E) < \frac{p}{p+1}$; the kernel of the dual isogeny $\check{\pi} \colon E' \to E$ is the non-canonical subgroup $E[p]/C_1(E) \subset E'[p]$, and $\check{\pi}$ maps $C_1(E')$ isomorphically onto $C_1(E)$ (inducing the Frobenius lift on the strict neighborhood $X(N)(v)$ for $v < \frac{1}{p+1}$).
3. (**Boundary sharpness**) When $v_p(E) \ge \frac{p}{p+1}$, the canonical subgroup ceases to exist: all $p + 1$ rank-$p$ subgroups of $E[p]$ have the same degree $\frac{1}{p+1}$ and $E[p]$ becomes Harder–Narasimhan semistable of slope $1/2$ (when $v_p(E) \ge \frac{p}{p+1}$ for $p$-torsion, every rank-$p$ subgroup has degree $\le \frac{1}{p+1}$ and the maximum slope drops).

## Expansion

This theorem is the geometric engine behind overconvergent modular forms and the $U_p$ operator. A formalizable expansion requires:

- formal group law computation of $[p]\,(T) = p T + \dots + u T^p + \dots + T^{p^2}$ with $v_p(u) = v_p(E)$ and Newton-polygon factorization of $[p]\,(T)$ when $v_p(E) < \frac{p}{p+1}$ (Lubin 1967, Katz 1973 §3.10);
- identification of the Newton-polygon root subgroup $C_1$ with the maximal destabilizing subgroup (for $v_p(E) < 1/2$) in Fargues's Harder–Narasimhan filtration of $E[p]$ (Fargues 2010, §7);
- verification of $v_p(E/C_1) = p v_p(E)$ for $v_p(E) < \frac{1}{p+1}$ (Katz 1973, Theorem 3.10.7).

## Depends on

- [Hasse invariant as a mod-p modular form](../katz-p-adic-modular-forms/hasse-invariant-modular-form.md)
- [Harder–Narasimhan filtration of finite flat group schemes](harder-narasimhan-filtration-of-finite-flat-group-schemes.md)

## Proof depends on

- [Hasse invariant as a mod-p modular form](../katz-p-adic-modular-forms/hasse-invariant-modular-form.md)
- [Harder–Narasimhan filtration of finite flat group schemes](harder-narasimhan-filtration-of-finite-flat-group-schemes.md)

## Sources

- Nicholas M. Katz, *$p$-adic properties of modular schemes and modular forms*, in *Modular Functions of One Variable III*, Lecture Notes in Mathematics 350, Springer, 1973, §3.10, Theorem 3.10.7, pp. 131–137, <https://doi.org/10.1007/978-3-540-37802-0_3>.
- Laurent Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*, Journal für die reine und angewandte Mathematik 645 (2010), 1–39, §7, <https://doi.org/10.1515/CRELLE.2010.058>.
- Jonathan Lubin, *Finite subgroups and isogenies of one-parameter formal Lie groups*, Annals of Mathematics (2) 85 (1967), no. 2, 296–302, <https://doi.org/10.2307/1970443>.
