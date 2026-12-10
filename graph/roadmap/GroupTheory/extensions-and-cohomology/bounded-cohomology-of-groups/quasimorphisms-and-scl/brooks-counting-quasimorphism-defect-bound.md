# Defect bounds for Brooks counting quasimorphisms

For every nonempty reduced word $w$ in a free group $F$, the big Brooks function $H_w$ has defect $D(H_w) \le 3(|w| - 1)$ and the small Brooks function $h_w$ has defect $D(h_w) \le 3$; for $w = ab$ on distinct generators $a, b$, $H_{ab} = h_{ab}$ has exact defect $D(h_{ab}) = 1$.

**Theorem (Brooks, 1981; Calegari, 2009).** Let $F = F(S)$ be a free group and let $w \in F \setminus \{1\}$ be a nonempty reduced word of length $|w| \ge 1$.

1. The big Brooks function $H_w$ is a quasimorphism on $F$ with defect

    $$
    D(H_w) \le 3(|w| - 1).
    $$

2. The small Brooks function $h_w$ is a quasimorphism on $F$ with defect $D(h_w) \le 3$.
3. When $w = ab$ for distinct free generators $a, b \in S$, $w$ has no self-overlap so $H_{ab} = h_{ab}$, and its exact defect is $D(h_{ab}) = 1$.

**Proof outline.** Given any two reduced words $u, v \in F$, decompose the free-reduction tripod as $u = x z$, $v = z^{-1} y$, and $uv = x y$ with no cancellation inside $x z$, $z^{-1} y$, or $x y$. Because $H_w$ and $h_w$ are antisymmetric ($H_w(z^{-1}) = -H_w(z)$ and $h_w(z^{-1}) = -h_w(z)$), all occurrences strictly inside $x$, strictly inside $y$, or strictly inside $z$ and $z^{-1}$ cancel in the defect expression $H_w(uv) - H_w(u) - H_w(v)$ (respectively $h_w(uv) - h_w(u) - h_w(v)$). Only occurrences crossing one of the three junction points (between $x$ and $z$, between $z^{-1}$ and $y$, or between $x$ and $y$) can survive. For $H_w$, at most $|w| - 1$ copies of $w$ or $w^{-1}$ can straddle each of the three junctions, giving $D(H_w) \le 3(|w| - 1)$. For $h_w$, at most one non-overlapping copy can straddle each of the three junctions, giving $D(h_w) \le 3$. For $w = ab$ (length $2$, inverse $b^{-1}a^{-1}$), at most one copy of $ab$ or $b^{-1}a^{-1}$ can straddle each junction, contributing a sign $s_1, s_2, s_3 \in \{-1, 0, 1\}$ with defect contribution $s_3 - s_1 - s_2$. Let $x_{\mathrm{end}}$, $y_{\mathrm{start}}$, $z_{\mathrm{start}}$ be the three letters incident to the tripod center (each distinct from the others' inverses since $xz$, $z^{-1}y$, $xy$ are reduced). If $s_1 = +1$, then $(x_{\mathrm{end}}, z_{\mathrm{start}}) = (a, b)$, so $z^{-1}$ ends in $b^{-1}$, which prevents $s_2 = +1$ (needs $z^{-1}$ ending in $a$), and $x_{\mathrm{end}} = a$ prevents $s_3 = -1$ (needs $x_{\mathrm{end}} = b^{-1}$); hence $(s_1, s_2, s_3)$ cannot be $(1, 1, \cdot)$ or $(1, 0, -1)$, and similarly by symmetry $(s_3 - s_1 - s_2) \in \{-1, 0, 1\}$ in all cases. Thus $D(h_{ab}) \le 1$, and evaluating at $u = a$, $v = b$ gives $h_{ab}(ab) - h_{ab}(a) - h_{ab}(b) = 1$, so $D(h_{ab}) = 1$.

## Depends on

- [Quasimorphism and defect](quasimorphism-and-defect.md)
- [Brooks counting quasimorphisms on free groups](brooks-counting-quasimorphism-on-free-groups.md)

## Proof depends on

- [Brooks counting quasimorphisms on free groups](brooks-counting-quasimorphism-on-free-groups.md)
- [Reduced-word normal form of an element of a free group](../../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Lemma 2.29 and Proposition 2.30.
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 2, Section 2.6.
- Robert Brooks, *Some remarks on bounded cohomology*, in *Riemann Surfaces and Related Topics: Proceedings of the 1978 Stony Brook Conference*, Ann. of Math. Stud. 97, Princeton Univ. Press (1981), 53–64.
