# Ziegler's subfields of a Hahn series field

Let $k$ be a countable [field](../../../../Algebra/rings-and-fields/field.md) and $\Gamma$ a countable nontrivial ordered abelian group. Let $k((\Gamma))$ be the field of formal series $\sum_{\gamma} a_\gamma t^\gamma$ with $a_\gamma \in k$ and well-ordered support, with the valuation $v_\Gamma$ sending a nonzero series to the minimum of its support, and let $k(\Gamma)$ be its subfield of fractions of series with finite support. Let $v$ be a valuation on $k((\Gamma))$ that extends uniquely to every algebraic extension (a henselian valuation) and is the [composite](../../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/composite-valuation-and-coarsening.md) $v = v' \circ v_\Gamma$ of $v_\Gamma$ with a valuation $v'$ on $k$. Fix one of two readings of *pliant*: an element is pliant over a subfield if it is algebraic over it, or, in the other reading, if it is [separably](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md) algebraic over it. Here an *ordered abelian group* is an abelian group with a total order $\le$ such that $\alpha \le \beta$ implies $\alpha + \gamma \le \beta + \gamma$; a *valuation* on a field $K$ is a surjective map $v : K \to vK \cup \{\infty\}$ onto an ordered abelian group $vK$, its *value group*, with $v(a) = \infty$ exactly when $a = 0$, $v(ab) = v(a) + v(b)$ and $v(a + b) \ge \min(v(a), v(b))$; a *valued field* $(K, v)$ is a field with a valuation; $\mathcal O_v = \{a \in K : v(a) \ge 0\}$ is its *valuation ring* and $Kv = \mathcal O_v / \{a \in K : v(a) > 0\}$ its *residue field*; $v$ is *trivial* if $vK = 0$; an extension $(L, w)$ of a valued field $(K, v)$ is *immediate* if $w$ restricts to $v$ on $K$ and $w$ and $v$ have the same value group and the same residue field; and a subset $X$ of a structure $M$ is *definable with parameters* in $M$ in a language $\mathcal L$ if $X = \{x \in M : M \models \varphi(x, \bar b)\}$ for an $\mathcal L$-formula $\varphi(x, \bar y)$ and a tuple $\bar b$ of elements of $M$ (used without proof in Tyrrell, 2025, Section 4). Then for every prime $q > \operatorname{char}(k)$ there is a field $K_q$ with $k(\Gamma) \subseteq K_q \subseteq k((\Gamma))$ such that

1. $(K_q, v_\Gamma|_{K_q})$ is an immediate extension of $(k(\Gamma), v_\Gamma|_{k(\Gamma)})$, and $(K_q, v|_{K_q})$ is an immediate extension of $(k(\Gamma), v|_{k(\Gamma)})$;
2. $\mathbb Z$, if $k$ has [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) $0$, or $\mathbb F_p[z]$ for some $z \in k((\Gamma))$ transcendental over $\mathbb F_p$, if $k$ has characteristic $p > 0$, is definable with parameters in $K_q$ in the language of rings with a predicate for the valuation ring of $v|_{K_q}$;
3. if $a \in k((\Gamma)) \setminus K_q$ is pliant over $K_q$, then $q \mid [K_q(a) : K_q]$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)
- [Composite valuation and coarsening of higher-rank valuations](../../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/composite-valuation-and-coarsening.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

None.

## Expansion

- Prove that there are $t_1, \ldots, t_e \in k((\Gamma))$ algebraically independent over $k(\Gamma)$ such that, with $F = k((\Gamma)) \cap (k(\Gamma)(t_1, \ldots, t_e))^s$, the extension $(k((\Gamma)), v)$ of $(k(\Gamma), v|_{k(\Gamma)})$ is henselian and immediate, uncountably many elements of $k((\Gamma))$ are transcendental over $k(\Gamma)$, and $k((\Gamma)) = k((\Gamma))^q \cdot F^*$ for every prime $q > \operatorname{char}(k)$ (Tyrrell, 2025, Lemma 4.1).
- Prove that for the field $K_q$ of the Modified Construction the set $K_q \cap k((\Gamma))^q$ is definable in $K_q$ in the language of rings with a predicate for the valuation ring of $v|_{K_q}$ (Tyrrell, 2025, Lemma 4.7).
- Prove that for the field $K_q$ of the Modified Construction, $F$ and $\mathbb Z$ (resp. $\mathbb F_p[z]$) are definable in $K_q$ from the set of $q$-th powers of $K_q$ and the set $K_q \cap k((\Gamma))^q$ (Tyrrell, 2025, Lemma 4.5).
- Prove that if $(H_1, v_1)$ is a discretely valued field, $H_2 / H_1$ a finite extension and $q$ a prime not dividing $[H_2 : H_1]$, then $v_1$ has an extension $v_2$ to $H_2$ such that $q$ does not divide $(v_2 H_2 : v_1 H_1)$ (used without proof in Tyrrell, 2025, Lemma 3.2, citing Ziegler, *Einige unentscheidbare Körpertheorien*, 1982, Lemma 1).
- Prove that if $(H, v)$ is a valued field, $q$ a prime distinct from the characteristic of its residue field, and $a \in H \setminus H^q$ with $q \mid v(a)$, then $v$ has an extension $w$ to $H(\sqrt[q]{a})$ with the same value group (used without proof in Tyrrell, 2025, Lemma 3.3, citing Ziegler, *Einige unentscheidbare Körpertheorien*, 1982, Lemma 2).
- Prove that if $v_1, \ldots, v_k$ are pairwise independent valuations on a field $E$, then for all $a_1, \ldots, a_k \in E$ and all $\gamma_j$ in the value group of $v_j$ there is $b \in E$ with $v_j(b - a_j) > \gamma_j$ for every $j$ (used without proof in Tyrrell, 2025, Section 4, citing Engler and Prestel, *Valued fields*, 2005, Theorem 2.4.1).

## Sources

- B. Tyrrell, *Finite undecidability in NIP fields*, *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; read as arXiv:2210.12729v4, <https://arxiv.org/abs/2210.12729v4>: Section 4, Theorem 4.8 and its proof.
