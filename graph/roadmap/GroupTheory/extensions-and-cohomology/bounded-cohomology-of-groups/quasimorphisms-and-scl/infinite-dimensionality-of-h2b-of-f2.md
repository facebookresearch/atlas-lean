# Infinite-dimensionality of second bounded cohomology of the free group F_2

The space of homogeneous quasimorphisms modulo homomorphisms and the second bounded cohomology $H^2_b(F_2, \mathbb{R})$ of the free group $F_2$ of rank $2$ are infinite-dimensional over $\mathbb{R}$.

**Theorem (Brooks, 1981; Mitsumatsu, 1984; Rolli, 2009).** For the free group $F_2 = \langle a, b \rangle$ of rank $2$, the real vector spaces $Q^h(F_2) / \mathrm{Hom}(F_2, \mathbb{R})$ and $H^2_b(F_2, \mathbb{R})$ are infinite-dimensional (in fact, $\ell^\infty_{\mathrm{odd}}(\mathbb{Z})$ embeds linearly and injectively into $H^2_b(F_2, \mathbb{R})$).

**Proof.** Let $\ell^\infty_{\mathrm{odd}}(\mathbb{Z})$ be the infinite-dimensional Banach space of bounded odd functions $\alpha \colon \mathbb{Z} \to \mathbb{R}$ ($\alpha(-n) = -\alpha(n)$, so $\alpha(0) = 0$). Every reduced word $w \in F_2$ writes uniquely as an alternating product of nonzero powers $w = a^{m_1} b^{n_1} \cdots a^{m_k} b^{n_k}$ (possibly omitting the leading $a$-power or trailing $b$-power). Define $f_\alpha \colon F_2 \to \mathbb{R}$ by

$$
f_\alpha(w) = \sum_{i=1}^k \bigl(\alpha(m_i) + \alpha(n_i)\bigr).
$$

For any reduced words $u, v \in F_2$, write $u = x z$ and $v = z^{-1} y$ with $u v = x y$ reduced. Because $\alpha$ is odd, $f_\alpha(z^{-1}) = -f_\alpha(z)$, and all syllables strictly inside $x$, $y$, $z$, and $z^{-1}$ cancel in $f_\alpha(uv) - f_\alpha(u) - f_\alpha(v)$, leaving at most one merged syllable across each of the three tripod junctions $(x, z)$, $(z^{-1}, y)$, and $(x, y)$. Across one merged syllable of the same generator with exponents $p, q$, the discrepancy is $\alpha(p + q) - \alpha(p) - \alpha(q)$, which has absolute value at most $3\|\alpha\|_\infty$. Moreover, at most one of the three junctions $(x, z)$, $(z^{-1}, y)$, and $(x, y)$ can merge syllables of the same generator: if both $(x, z)$ and $(z^{-1}, y)$ merged, then the last letter of $x$ and first letter of $y$ would match opposite signs of the first letter of $z$, forcing cancellation in $xy$; and if $(x, y)$ merged together with either $(x, z)$ or $(z^{-1}, y)$, then $x$ and $y$ would share a generator whose sign also matched $z$ or $z^{-1}$, forcing cancellation in $z^{-1}y$ or $xz$. Hence $D(f_\alpha) \le 3\|\alpha\|_\infty < \infty$. Thus $f_\alpha \in Q(F_2)$. Suppose $f_\alpha = h + \beta$ with $h \in \mathrm{Hom}(F_2, \mathbb{R})$ and $\beta \in \ell^\infty(F_2, \mathbb{R})$. Evaluating on $a^n$ gives $\alpha(n) = n\,h(a) + \beta(a^n)$; since $\alpha$ and $\beta$ are bounded, $h(a) = 0$, and similarly $h(b) = 0$, so $h = 0$ and $f_\alpha$ is bounded. Evaluating on $(a^n b^n)^k$ gives $f_\alpha((a^n b^n)^k) = 2 k\,\alpha(n)$, which is bounded as $k \to \infty$ only if $\alpha(n) = 0$ for all $n \in \mathbb{Z}$. Hence $\alpha \mapsto [\delta^1 \tilde{f}_\alpha]$ gives a linear injection

$$
\ell^\infty_{\mathrm{odd}}(\mathbb{Z}) \hookrightarrow EH^2_b(F_2, \mathbb{R}) \subseteq H^2_b(F_2, \mathbb{R}),
$$

proving $\dim_{\mathbb{R}} H^2_b(F_2, \mathbb{R}) = \infty$.

## Depends on

- [Free group](../../../free-groups/free-group.md)
- [Bounded cohomology of a discrete group](../foundations/bounded-cohomology-of-a-group.md)
- [Exact sequence relating quasimorphisms and second bounded cohomology](quasimorphisms-and-exact-bounded-cohomology-sequence.md)

## Proof depends on

- [Exact sequence relating quasimorphisms and second bounded cohomology](quasimorphisms-and-exact-bounded-cohomology-sequence.md)
- [Homogenization of a quasimorphism](homogenization-of-a-quasimorphism.md)
- [Reduced-word normal form of an element of a free group](../../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 2, Section 2.6, Proposition 2.14 and Corollary 2.15 (following Rolli, 2009).
- Robert Brooks, *Some remarks on bounded cohomology*, in *Riemann Surfaces and Related Topics: Proceedings of the 1978 Stony Brook Conference*, Ann. of Math. Stud. 97, Princeton Univ. Press (1981), 53–64.
- Yoshihiko Mitsumatsu, *Bounded cohomology and $\ell^1$-homology of surfaces*, Topology 23 (1984), no. 4, 465–471, [DOI 10.1016/0040-9383(84)90006-5](https://doi.org/10.1016/0040-9383(84)90006-5).
