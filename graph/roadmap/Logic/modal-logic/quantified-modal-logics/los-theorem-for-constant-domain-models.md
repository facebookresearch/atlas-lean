# Łoś's theorem for one-variable formulas in constant-domain models

Formulas, constant-domain models and truth are as on the page [One-variable first-order modal logics Q¹K and Q¹S5](one-variable-first-order-modal-logics-q1k-and.md).

Let $S$ be a set, let $U$ be an ultrafilter on $S$, and let $\mathfrak M_i = (W_i, R_i, D_i, I_i)$ be a constant-domain model for each $i \in S$. For $w \in \prod_{i \in S} W_i$ write $[w]$ for the class of all $v \in \prod_{i \in S} W_i$ with $\{i \in S : v_i = w_i\} \in U$, and define $[d]$ for $d \in \prod_{i \in S} D_i$ in the same way.

The *ultraproduct* of the models $\mathfrak M_i$ over $U$ is the constant-domain model $\mathfrak M = (W, R, D, I)$ in which $W$ is the set of the classes $[w]$, $D$ is the set of the classes $[d]$, and

- $([w], [v]) \in R$ if and only if $\{i \in S : (w_i, v_i) \in R_i\} \in U$;
- $[d] \in p^{I([w])}$ if and only if $\{i \in S : d_i \in p^{I_i(w_i)}\} \in U$, for every predicate symbol $p$.

Neither condition depends on the choice of $w$, $v$ and $d$ in their classes, and $R = W \times W$ if $R_i = W_i \times W_i$ for every $i \in S$.

For every one-variable formula $\varphi$, every $w \in \prod_{i \in S} W_i$ and every $d \in \prod_{i \in S} D_i$,

$$\mathfrak M, [w], [d] \models \varphi \quad\Longleftrightarrow\quad \{i \in S : \mathfrak M_i, w_i, d_i \models \varphi\} \in U.$$

## Remarks

The source's claims beyond the statement above. The source uses an ultraproduct of constant-domain models in the proof of Example 5.4 (p. 6:28) and cites the properties of ultraproducts it needs from C. C. Chang and H. J. Keisler, *Model Theory*, Elsevier, 1998 (not read; unverified).

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](one-variable-first-order-modal-logics-q1k-and.md)
- [Ultrafilters](../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)

## Proof depends on

- [Testing truth on an ultrafilter-large set](../../model-theory/first-order-structures-and-their-theories/ultraproducts-and-o-s-theorem/testing-truth-on-an-ultrafilter-large-set.md), for first-order structures

## Expansion

A good expansion states on pages of their own

- a translation of the one-variable formulas into first-order logic that preserves truth in constant-domain models, such as the source's standard translation (Section 2, p. 6:6);
- an isomorphism between the first-order structure of an ultraproduct of constant-domain models and the ultraproduct of their first-order structures;

or cites a source that settles the theorem.

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), the version the journal published, which carries its header and page numbers 6:1–6:51: Section 2, pp. 6:5–6:6, for the formulas, the models and the standard translation. The theorem is derived here.
