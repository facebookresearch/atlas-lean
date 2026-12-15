# Separably defectless Kaplansky henselian valued fields are finitely undecidable

Write $\mathcal L_{\mathrm{val}}$ for the language of rings with a unary predicate for a valuation ring. A valued field $(K, v)$ is *henselian* if $v$ extends uniquely to every algebraic extension of $K$, and *nontrivially valued* if $v$ is not trivial. A valued field $(K, v)$ is *separably defectless* if $[L : K] = \sum_{w} e(w/v) f(w/v)$ for every finite [separable](../../../../FieldTheory/extensions-and-closure/separable-extension.md) extension $L/K$, the sum over the prolongations $w$ of $v$ to $L$, where $e(w/v) = (wL : vK)$ is the index of the value groups and $f(w/v) = [Lw : Kv]$ the degree of the residue field extension; for residue [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) $p > 0$ it is *Kaplansky* if its value group is $p$-divisible and its residue field is perfect and has no proper separable algebraic extension of degree divisible by $p$. Let $(K, v)$ be a separably defectless Kaplansky henselian nontrivially valued [field](../../../../Algebra/rings-and-fields/field.md) of equicharacteristic $p > 0$, that is, $K$ and its residue field both have characteristic $p$. Then the [complete $\mathcal L_{\mathrm{val}}$-theory](../../../first-order-logic/theory-of-structure.md) of $(K, v)$ is [finitely undecidable](finitely-undecidable-theories.md). Moreover, if the valuation ring $\mathcal O_v$ is definable with parameters in $K$ in the language of rings, then the complete theory of $K$ in the language of rings is finitely undecidable.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-extension.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Finitely undecidable theories](finitely-undecidable-theories.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

- [Ziegler's subfields of a Hahn series field](ziegler-subfields-of-hahn-series-fields.md)
- [Downward Löwenheim–Skolem theorem](../../downward-lowenheim-skolem-theorem.md)

## Expansion

- Define a valued field (used without definition in Tyrrell, Section 4).
- Define the value group of a valued field (used without definition in Tyrrell, Section 4).
- Define the residue field of a valued field (used without definition in Tyrrell, Section 4).
- Define definability with parameters of a subset of a structure in a given language (used without definition in Tyrrell, Section 4).
- Define the imperfection degree of a field of characteristic $p$ (used without definition in Tyrrell, Section 3).
- Prove that the $\mathcal L_{\mathrm{val}}$-theory of henselian separably defectless valued fields of equicharacteristic $p > 0$ with a given finite imperfection degree, a given complete theory of the residue field and a given complete theory of the value group is complete (used without proof in Tyrrell, Section 5, citing Delon, Théorème 3.1).
- Prove that for each $M \ge 1$ and each prime $q > M^M$, when $(k((\Gamma)), v_\Gamma)$ is separably defectless Kaplansky, the field $K_q$ of Ziegler's subfields of a Hahn series field can be chosen so that $[D : K_q] = \sum_w e(w/v_\Gamma) f(w/v_\Gamma)$ for every separable extension $D / K_q$ of degree at most $M$ (Tyrrell, Lemma 5.7).
- Prove that the field $K_q$ of Ziegler's subfields of a Hahn series field can be chosen to contain $k(\Gamma)(t_1, \ldots, t_{e-1}, t)$ for elements $t_1, \ldots, t_{e-1}, t$ algebraically independent over $k(\Gamma)$, and to be separable algebraic over it (Tyrrell, Lemma 4.1 and the Modified Construction).
- Prove that $k(\Gamma)(t_1, \ldots, t_{e-1})$ has imperfection degree exactly $e - 1$ when $k(\Gamma)$ is perfect (used without proof in Tyrrell, proof of Theorem 5.8, citing Fried and Jarden, *Field arithmetic*, Lemma 2.7.2).
- Prove that a separable algebraic extension of $k(\Gamma)(t_1, \ldots, t_{e-1}, t)$ has imperfection degree $e$ when $k(\Gamma)(t_1, \ldots, t_{e-1})$ has imperfection degree $e - 1$ (used without proof in Tyrrell, proof of Theorem 5.8, citing Fried and Jarden, *Field arithmetic*, Lemma 2.7.3).
- Prove that a valued field is separably defectless if and only if, for every $M \ge 1$, every finite separable extension of degree at most $M$ satisfies the defect formula, and that each of these conditions is expressible by a first-order $\mathcal L_{\mathrm{val}}$-sentence (used without proof in Tyrrell, Section 5, footnote 7, citing Anscombe and Jahnke, Lemma 2.4).
- Prove that a valued field $(K, v)$ is henselian if and only if for every $n \ge 1$ and all $a_0, \ldots, a_{n-2}$ in the maximal ideal of $\mathcal O_v$ the polynomial $X^n + X^{n-1} + a_{n-2} X^{n-2} + \cdots + a_0$ has a root in $K$ (used without proof in Tyrrell, proof of Theorem 5.8).
- Prove that an ultraproduct of valued fields $(K_s, v_s)$ over an ultrafilter $\mathcal U$ is a valued field whose value group is the ultraproduct of the value groups and whose residue field is the ultraproduct of the residue fields (used without proof in Tyrrell, Remark 4.9, citing Engler and Prestel, *Valued fields*, pp. 173–178).
- Prove that the henselisation of a valued subfield of a henselian valued field embeds over it into that field (used without proof in Tyrrell, proofs of Theorems 5.3 and 5.8, citing Engler and Prestel, *Valued fields*, Theorem 5.2.2).
- Prove that for a family of structures $(M_i)_{i \in I}$ and an ultrafilter $\mathcal U$ on $I$, a first-order sentence $\varphi$ holds in $\prod_i M_i / \mathcal U$ if and only if the set of $i$ with $M_i \models \varphi$ belongs to $\mathcal U$ (used without proof in Tyrrell, proofs of Corollary 4.10 and Theorems 5.3 and 5.8).
- Prove that if $\mathcal L$ is a finite expansion of the language of rings and $\mathbb Z$ is $\mathcal L$-definable with parameters in a field $K$ of characteristic $0$, or $\mathbb F_p[z]$ is $\mathcal L$-definable with parameters in a field $K$ of characteristic $p > 0$ for some $z$ transcendental over $\mathbb F_p$, then every $\mathcal L$-theory contained in the complete $\mathcal L$-theory of $K$ is undecidable (Tyrrell, Corollary 1.8).

## Sources

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; read as arXiv:2210.12729v4, <https://arxiv.org/abs/2210.12729v4>: Definitions 5.4 and 5.5, Lemma 5.7, and Theorem 5.8 and its proof.
