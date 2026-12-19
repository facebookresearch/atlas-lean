# Higher canonical subgroups of truncated Barsotti–Tate groups

For a $p$-divisible group $\mathcal{G}/\mathcal{O}_K$ of dimension $d$ whose Hasse invariant valuation satisfies $v_p(\mathcal{G}) < \frac{1}{2 p^{n-1}}$ ($p \ne 2$) or $v_p(\mathcal{G}) < \frac{1}{3 p^{n-1}}$ ($p = 2$), $\mathcal{G}[p^n]$ admits a unique level-$n$ canonical subgroup $C_n \subset \mathcal{G}[p^n]$ of rank $p^{nd}$ given by Fargues's Harder–Narasimhan filtration.

**Theorem (Fargues, 2011; Buzzard, 2003; Tian, 2010 — Higher canonical subgroups of Barsotti–Tate groups).** Let $K$ be a complete non-archimedean field of mixed characteristic $(0, p)$ with valuation ring $\mathcal{O}_K$ and $v_p(p) = 1$, and let $\mathcal{G}$ be a $p$-divisible (Barsotti–Tate) group of dimension $d \ge 1$ and height $h \ge d$ over $\mathcal{O}_K$ (for instance $\mathcal{G} = A[p^\infty]$ for a $d$-dimensional abelian scheme $A/\mathcal{O}_K$, where $h = 2d$). Let $v_p(\mathcal{G}) = \min(1, v_p(\operatorname{Ha}(\mathcal{G})))$ denote the valuation of the generalized Hasse invariant of $\mathcal{G}$ (the determinant of Verschiebung on $\omega_{\mathcal{G}}$ modulo $p$). Let $n \ge 1$ be an integer, and assume

$$
v_p(\mathcal{G}) < \begin{cases} \dfrac{1}{2\,p^{n - 1}} & \text{if } p \ne 2, \\[8pt] \dfrac{1}{3\,p^{n - 1}} & \text{if } p = 2. \end{cases}
$$

Then $\mathcal{G}[p^n]$ contains a unique closed finite locally free subgroup scheme $C_n \subset \mathcal{G}[p^n]$ of rank $p^{nd}$ (the **level-$n$ canonical subgroup**) such that:

1. $C_n$ lifts $\ker(F^n \colon \mathcal{G} \to \mathcal{G}^{(p^n)})$ modulo $p^{\varepsilon}$ for $\varepsilon = 1 - \frac{p^n - 1}{p - 1} v_p(\mathcal{G}) > 0$;
2. $C_n$ is a breakpoint of height $nd$ in Fargues's Harder–Narasimhan filtration of $\mathcal{G}[p^n]$, with degree satisfying $\deg(C_n) \ge nd - \frac{p^n - 1}{p - 1} v_p(\mathcal{G})$;
3. the subgroups are compatible across levels: $C_n[p^k] = C_k$ for all $1 \le k \le n$, and $C_n / C_1 = C_{n-1}(\mathcal{G}/C_1)$.

## Remarks

The source's claims beyond the statement above. For $1$-dimensional Barsotti–Tate groups ($d = 1$, elliptic curves), the bound sharpens to $v_p(E) < \frac{p}{p+1}$ at $n = 1$ (Katz 1973, Chapter 3, §3.1, Theorem 3.1) and $v_p(E) < \frac{1}{p^{n-2}(p+1)}$ for $n \ge 2$ (Buzzard 2003, Theorem 3.3). For level $n = 1$ and $p \ge 3$, Tian constructs $C_1$ for arbitrary truncated Barsotti–Tate groups of level $1$ whose Hodge height is strictly less than $1/p$ (Tian 2010, Theorem 1.4).

## Expansion

Required sub-nodes include:

- definition of the generalized Hasse invariant $\operatorname{Ha}(\mathcal{G})$ for truncated Barsotti–Tate groups of level $1$ (BT$_1$) and its relation to the degree of $\ker(F)$ (Fargues 2010, §6; Tian 2010, §1.2 and Theorem 1.4 for $n = 1$, $p \ge 3$);
- inductive construction of $C_n$ via quotienting by $C_1$ and tracking the slope separation of the Harder–Narasimhan polygon of $\mathcal{G}[p^n]$ (Fargues 2011);
- compatibility with Cartier duality ($C_n(\mathcal{G}^D) = (\mathcal{G}[p^n]/C_n(\mathcal{G}))^D$).

## Depends on

- [Lubin–Katz canonical subgroup theorem](lubin-katz-canonical-subgroup.md)
- [Harder–Narasimhan filtration of finite flat group schemes](harder-narasimhan-filtration-of-finite-flat-group-schemes.md)
- [p-divisible group](../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/p-divisible-group.md)

## Proof depends on

- [Lubin–Katz canonical subgroup theorem](lubin-katz-canonical-subgroup.md)
- [Harder–Narasimhan filtration of finite flat group schemes](harder-narasimhan-filtration-of-finite-flat-group-schemes.md)

## Sources

- Laurent Fargues (avec la collaboration de Yichao Tian), *La filtration canonique des points de torsion des groupes $p$-divisibles*, Annales Scientifiques de l'École Normale Supérieure (4) 44 (2011), no. 6, 905–961, <https://doi.org/10.24033/asens.2157>.
- Laurent Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*, Journal für die reine und angewandte Mathematik 645 (2010), 1–39, §6, <https://doi.org/10.1515/CRELLE.2010.058>.
- Nicholas M. Katz, *$p$-adic properties of modular schemes and modular forms*, in *Modular Functions of One Variable III*, Lecture Notes in Mathematics 350, Springer, 1973, Chapter 3, §3.1, Theorem 3.1, pp. 112–113, <https://doi.org/10.1007/978-3-540-37802-0_3>.
- Kevin Buzzard, *Analytic continuation of overconvergent eigenforms*, Journal of the American Mathematical Society 16 (2003), no. 1, 29–55, Theorem 3.3, <https://doi.org/10.1090/S0894-0347-02-00405-8>.
- Yichao Tian, *Canonical subgroups of Barsotti–Tate groups*, Annals of Mathematics (2) 172 (2010), no. 2, 955–988, Theorem 1.4, <https://doi.org/10.4007/annals.2010.172.955>.
