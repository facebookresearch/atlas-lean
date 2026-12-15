# Mixed characteristic henselian valued fields are finitely undecidable

Write $\mathcal L_{\mathrm{val}}$ for the language of rings with a unary predicate for a valuation ring. A valued field $(K, v)$ is *henselian* if $v$ extends uniquely to every algebraic extension of $K$, and *nontrivially valued* if $v$ is not trivial. Let $(K, v)$ be a henselian nontrivially valued [field](../../../../Algebra/rings-and-fields/field.md) of mixed [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md), that is, $K$ has characteristic $0$ and its residue field has characteristic $p > 0$. Then the [complete $\mathcal L_{\mathrm{val}}$-theory](../../../first-order-logic/theory-of-structure.md) of $(K, v)$ is [finitely undecidable](finitely-undecidable-theories.md). Moreover, if the valuation ring $\mathcal O_v$ is definable with parameters in $K$ in the language of rings, then the complete theory of $K$ in the language of rings is finitely undecidable.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Finitely undecidable theories](finitely-undecidable-theories.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

- [Ziegler's subfields of a Hahn series field](ziegler-subfields-of-hahn-series-fields.md)
- [Composite valuation and coarsening of higher-rank valuations](../../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/composite-valuation-and-coarsening.md)
- [Downward Löwenheim–Skolem theorem](../../downward-lowenheim-skolem-theorem.md)
- [Compactness theorem for first-order logic](../../compactness-theorem-for-first-order-logic.md)

## Expansion

- Define a valued field (used without definition in Tyrrell, Section 4).
- Define the value group of a valued field (used without definition in Tyrrell, Section 4).
- Define the residue field of a valued field (used without definition in Tyrrell, Section 4).
- Define definability with parameters of a subset of a structure in a given language (used without definition in Tyrrell, Section 4).
- Define convex subgroup of an ordered abelian group (used without definition in Tyrrell, Section 5).
- Define the standard decomposition $v = \hat v_0 \circ v_0$ of a mixed characteristic valuation, with $v_0$ the coarsening by the smallest convex subgroup containing $v(p)$ (Tyrrell, Section 5, before Lemma 5.1).
- Prove that a theory of fields with two valuations $v' , v$, where $v'$ is an equicharacteristic $0$ henselian coarsening of $v$, is complete if it entails complete theories of $(K, v')$ and of $(Kv', v)$ (used without proof in Tyrrell, Lemma 5.1, citing Anscombe and Jahnke, Lemma 6.5).
- Prove that for a mixed characteristic henselian nontrivially valued field $(K, v)$ whose value group strictly contains the smallest convex subgroup $\Delta_0$ containing $v(p)$, the bivalued field $(K, v_0, v)$ is elementarily equivalent to $(Kv_0((\Omega)), v_\Omega, \hat v_0 \circ v_\Omega)$ with $\Omega = vK / \Delta_0$ (Tyrrell, Corollary 5.2).
- Prove that a valued field $(K, v)$ is henselian if and only if for every $n \ge 1$ and all $a_0, \ldots, a_{n-2}$ in the maximal ideal of $\mathcal O_v$ the polynomial $X^n + X^{n-1} + a_{n-2} X^{n-2} + \cdots + a_0$ has a root in $K$ (used without proof in Tyrrell, proof of Theorem 5.3).
- Prove that two henselian valued fields of equicharacteristic $0$ are elementarily equivalent in $\mathcal L_{\mathrm{val}}$ if and only if their residue fields are elementarily equivalent in the language of rings and their value groups are elementarily equivalent in the language of ordered abelian groups (used without proof in Tyrrell, Theorem 4.6, citing Ax and Kochen, and Ershov).
- Prove that an ultraproduct of valued fields $(K_s, v_s)$ over an ultrafilter $\mathcal U$ is a valued field whose value group is the ultraproduct of the value groups and whose residue field is the ultraproduct of the residue fields (used without proof in Tyrrell, Remark 4.9, citing Engler and Prestel, *Valued fields*, pp. 173–178).
- Prove that the henselisation of a valued subfield of a henselian valued field embeds over it into that field (used without proof in Tyrrell, proofs of Theorems 5.3 and 5.8, citing Engler and Prestel, *Valued fields*, Theorem 5.2.2).
- Prove that for a family of structures $(M_i)_{i \in I}$ and an ultrafilter $\mathcal U$ on $I$, a first-order sentence $\varphi$ holds in $\prod_i M_i / \mathcal U$ if and only if the set of $i$ with $M_i \models \varphi$ belongs to $\mathcal U$ (used without proof in Tyrrell, proofs of Corollary 4.10 and Theorems 5.3 and 5.8).
- Prove that if $\mathcal L$ is a finite expansion of the language of rings and $\mathbb Z$ is $\mathcal L$-definable with parameters in a field $K$ of characteristic $0$, or $\mathbb F_p[z]$ is $\mathcal L$-definable with parameters in a field $K$ of characteristic $p > 0$ for some $z$ transcendental over $\mathbb F_p$, then every $\mathcal L$-theory contained in the complete $\mathcal L$-theory of $K$ is undecidable (Tyrrell, Corollary 1.8).

## Sources

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; read as arXiv:2210.12729v4, <https://arxiv.org/abs/2210.12729v4>: Theorem 5.3 and its proof.
