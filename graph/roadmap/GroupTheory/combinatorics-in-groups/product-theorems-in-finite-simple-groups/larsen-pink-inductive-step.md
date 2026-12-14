# Larsen–Pink inductive step for symmetric subsets

Let $M \ge 1$, let $k$ be an algebraically closed field, and let $\mathbf{G}$ be an algebraic group over $k$ of [complexity](has-algebraic-group-complexity.md) at most $M$. Let $A \subseteq \mathbf{G}(k)$ be a finite symmetric subset ($A=A^{-1}$). Let $V^-,V^+ \subseteq \mathbf{G}$ be [subvarieties](is-zariski-closed-in.md) of [complexity](has-variety-complexity.md) at most $M$, and write $d^-=\dim V^-$ and $d^+=\dim V^+$. Suppose that

$$
0 < d^- \le d^+ < \dim \mathbf{G}.
$$

Then at least one of the following three alternatives holds:

1. $\mathbf{G}$ contains a proper [normal](../../group-basics/normal-subgroup.md) algebraic subgroup $H$ of complexity $O_M(1)$ and positive dimension.
2. $A$ is contained in a subvariety of $\mathbf{G}$ of complexity $O_M(1)$ and dimension strictly less than $\dim \mathbf{G}$.
3. There exist subvarieties $\widetilde V^-,\widetilde V^+ \subseteq \mathbf{G}$ of complexity $O_M(1)$ such that

$$
|A \cap V^-|\,|A \cap V^+|
\le 4|A^4 \cap \widetilde V^-|\,|A^4 \cap \widetilde V^+|,
$$

and, writing $\widetilde d^-=\dim \widetilde V^-$ and $\widetilde d^+=\dim \widetilde V^+$, either

$$
\widetilde d^- < d^-,
\qquad
\widetilde d^+ > d^+,
\qquad
\widetilde d^-+\widetilde d^+=d^-+d^+,
$$

or

$$
\widetilde d^-+\widetilde d^+<d^-+d^+.
$$

Here $A^4$ is the four-fold [product set](../product-growth-in-special-linear-groups-over-fin/aimcombinatorics0241-prod-set.md), and $O_M(1)$ denotes a bound depending only on $M$.

## Depends on

- [Has Algebraic Group Complexity](has-algebraic-group-complexity.md)
- [Has Variety Complexity](has-variety-complexity.md)
- [Is Zariski Closed In](is-zariski-closed-in.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Product set of a finite set](../product-growth-in-special-linear-groups-over-fin/aimcombinatorics0241-prod-set.md)

## Proof depends on

- [Product-conjugation phenomenon for varieties](product-conjugation-phenomenon-for-varieties.md)
- Breuillard–Green–Tao (2011, Section 3), the definitions and complexity properties of essential products and $O_M(1)$-generic points.
- Breuillard–Green–Tao (2011, Section 3), the slicing lemma and its ultrafilter-appendix proof.
- Breuillard–Green–Tao (2011, Section 4), the composition lemma invoked in Case 1 and the exceptional-subvariety and fibre-dimension bounds used there.
- Breuillard–Green–Tao (2011, Section 4), the counting steps in Cases 1, 2a and 2b of the proof of Lemma 4.2.

## Expansion

The cardinalities in the statement require $A$ to be finite.

Complete the proof dependencies named above. In particular, provide the statement and proof of the composition lemma, the essential-product definitions and fibre-dimension bounds, and the slicing lemma's appendix proof.

Resolve the notation and counting discrepancies in Section 4's proof of Lemma 4.2: the displayed Case 1 counting chain reverses the case's inequality for the exceptional subvariety; the primed dimensions are not introduced in the lemma; the displayed definition of $F_w$ leaves $v^+$ unbound; and the Case 2b counting chain drops a factor of two. Also resolve the product-set inclusions used in the proof under the stated symmetry hypothesis, and the empty-set and zero-dimensional conventions.

## Sources

- E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal. 21(4) (2011), 774–819, Lemma 4.2, [DOI: 10.1007/s00039-011-0122-y](https://doi.org/10.1007/s00039-011-0122-y).
