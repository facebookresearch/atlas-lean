# Mixed characteristic henselian valued fields are finitely undecidable

Write $\mathcal L_{\mathrm{val}}$ for the language of rings with a unary predicate for a valuation ring. Here an *ordered abelian group* is an abelian group with a total order $\le$ such that $\alpha \le \beta$ implies $\alpha + \gamma \le \beta + \gamma$; a *valuation* on a field $K$ is a surjective map $v : K \to vK \cup \{\infty\}$ onto an ordered abelian group $vK$, its *value group*, with $v(a) = \infty$ exactly when $a = 0$, $v(ab) = v(a) + v(b)$ and $v(a + b) \ge \min(v(a), v(b))$; a *valued field* $(K, v)$ is a field with a valuation; $\mathcal O_v = \{a \in K : v(a) \ge 0\}$ is its *valuation ring* and $Kv = \mathcal O_v / \{a \in K : v(a) > 0\}$ its *residue field*; $v$ is *trivial* if $vK = 0$; and a subset $X$ of a structure $M$ is *definable with parameters* in $M$ in a language $\mathcal L$ if $X = \{x \in M : M \models \varphi(x, \bar b)\}$ for an $\mathcal L$-formula $\varphi(x, \bar y)$ and a tuple $\bar b$ of elements of $M$ (used without definition in Tyrrell, 2025, Section 4). A valued field $(K, v)$ is *henselian* if $v$ extends uniquely to every algebraic extension of $K$, and *nontrivially valued* if $v$ is not trivial. Let $(K, v)$ be a henselian nontrivially valued [field](../../../../Algebra/rings-and-fields/field.md) of mixed [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md), that is, $K$ has characteristic $0$ and its residue field has characteristic $p > 0$. Then the [complete $\mathcal L_{\mathrm{val}}$-theory](../../../first-order-logic/theory-of-structure.md) of $(K, v)$ is [finitely undecidable](finitely-undecidable-theories.md). Moreover, if the valuation ring $\mathcal O_v$ is definable with parameters in $K$ in the language of rings, then the complete theory of $K$ in the language of rings is finitely undecidable.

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

- Define a subgroup $\Delta$ of an ordered abelian group $\Gamma$ to be convex if $0 \le \gamma \le \delta$ with $\delta \in \Delta$ and $\gamma \in \Gamma$ implies $\gamma \in \Delta$ (used without definition in Tyrrell, 2025, Section 5).
- Define, for a valued field $(K, v)$ of mixed characteristic with residue characteristic $p$, the standard decomposition $v = \hat v_0 \circ v_0$: $v_0$ is the [coarsening](../../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/composite-valuation-and-coarsening.md) of $v$ with value group $vK / \Delta_0$ for the smallest convex subgroup $\Delta_0$ of $vK$ containing $v(p)$, and $\hat v_0$ is the valuation that $v$ induces on the residue field $Kv_0$ (Tyrrell, 2025, Section 5, before Lemma 5.1).
- Prove that a theory of fields with two valuations $v' , v$, where $v'$ is an equicharacteristic $0$ henselian coarsening of $v$, is complete if it entails complete theories of $(K, v')$ and of $(Kv', v)$ (used without proof in Tyrrell, 2025, Lemma 5.1, citing S. Anscombe and F. Jahnke, "Characterising NIP henselian fields", 2019, Lemma 6.5).
- Prove that for a mixed characteristic henselian nontrivially valued field $(K, v)$ whose value group strictly contains the smallest convex subgroup $\Delta_0$ containing $v(p)$, the bivalued field $(K, v_0, v)$ is elementarily equivalent to $(Kv_0((\Omega)), v_\Omega, \hat v_0 \circ v_\Omega)$ with $\Omega = vK / \Delta_0$ (Tyrrell, 2025, Corollary 5.2).
- Prove that a valued field $(K, v)$ is henselian if and only if for every $n \ge 1$ and all $a_0, \ldots, a_{n-2}$ in the maximal ideal of $\mathcal O_v$ the polynomial $X^n + X^{n-1} + a_{n-2} X^{n-2} + \cdots + a_0$ has a root in $K$ (used without proof in Tyrrell, 2025, proof of Theorem 5.3).
- Prove that two henselian valued fields of equicharacteristic $0$ are elementarily equivalent in $\mathcal L_{\mathrm{val}}$ if and only if their residue fields are elementarily equivalent in the language of rings and their value groups are elementarily equivalent in the language of ordered abelian groups (used without proof in Tyrrell, 2025, Theorem 4.6, citing J. Ax and S. Kochen, "Diophantine problems over local fields I", 1965, and Yu. L. Ershov, "On the elementary theory of maximal normed fields", 1965).
- Prove that an ultraproduct of valued fields $(K_s, v_s)$ over an ultrafilter $\mathcal U$ is a valued field whose value group is the ultraproduct of the value groups and whose residue field is the ultraproduct of the residue fields (used without proof in Tyrrell, 2025, Remark 4.9, citing A. J. Engler and A. Prestel, *Valued fields*, 2005, pp. 173–178).
- Prove that the henselisation of a valued subfield of a henselian valued field embeds over it into that field (used without proof in Tyrrell, 2025, proofs of Theorems 5.3 and 5.8, citing A. J. Engler and A. Prestel, *Valued fields*, 2005, Theorem 5.2.2).
- Prove that for a family of structures $(M_i)_{i \in I}$ and an ultrafilter $\mathcal U$ on $I$, a first-order sentence $\varphi$ holds in $\prod_i M_i / \mathcal U$ if and only if the set of $i$ with $M_i \models \varphi$ belongs to $\mathcal U$ (used without proof in Tyrrell, 2025, proofs of Corollary 4.10 and Theorems 5.3 and 5.8).
- Prove that if $\mathcal L$ is a finite expansion of the language of rings and $\mathbb Z$ is $\mathcal L$-definable with parameters in a field $K$ of characteristic $0$, or $\mathbb F_p[z]$ is $\mathcal L$-definable with parameters in a field $K$ of characteristic $p > 0$ for some $z$ transcendental over $\mathbb F_p$, then every $\mathcal L$-theory contained in the complete $\mathcal L$-theory of $K$ is undecidable (Tyrrell, 2025, Corollary 1.8).

## Sources

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; read as arXiv:2210.12729v4, <https://arxiv.org/abs/2210.12729v4>: Theorem 5.3 and its proof.
