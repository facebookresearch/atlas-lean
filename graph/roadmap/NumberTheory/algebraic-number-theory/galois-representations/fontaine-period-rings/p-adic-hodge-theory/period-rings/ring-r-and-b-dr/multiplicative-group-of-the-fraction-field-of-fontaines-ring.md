# The multiplicative group of the fraction field of Fontaine's ring

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field $k$ of characteristic $p>0$. Let $C$ be the completion of an algebraic closure $\bar K$, with $v_C(p)=1$, and write $\bar k$ for its residue field. Use Fontaine's ring $R$ of compatible sequences $x=(x^{(n)})_{n\ge0}$ in $\mathcal O_C$ with $(x^{(n+1)})^p=x^{(n)}$, with $v_R(x)=v_C(x^{(0)})$. Put $K_0=W(k)[1/p]$ and $G_{K_0}=\operatorname{Gal}(\bar K/K_0)$. Let $G_{K_0}$ act on homomorphisms from the additive group $\mathbb Z[1/p]$ through their values and on compatible sequences coordinatewise. The natural identification

$$
\operatorname{Hom}(\mathbb Z[1/p],C^\times)\longrightarrow(\operatorname{Frac}R)^\times,\qquad
f\longmapsto(f(p^{-n}))_{n\ge0}
$$

is an isomorphism of $\mathbb Z[G_{K_0}]$-modules. It identifies $\operatorname{Hom}(\mathbb Z[1/p],\mathcal O_C^\times)$ with $R^\times$.

## Depends on

- [Fontaine's ring R and its valuation](the-ring-r.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](witt-vectors-of-a-perfect-ring.md)
- [Valuation subgroups of Fontaine's unit group](valuation-subgroups-of-fontaines-unit-group.md)
- [Compatible powers in an abelian group](compatible-powers-in-an-abelian-group.md)
- [Action of a monoid or a group on a set](../../../../../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

- [Compatible powers in an abelian group](compatible-powers-in-an-abelian-group.md), for evaluation in the two multiplicative groups
- [Fontaine's ring R and its valuation](the-ring-r.md), for the sequence model of the fraction field, its valuation and the action on coordinates

## Expansion

Track naturality for the coordinatewise action of $G_{K_0}$, and identify the subgroup on which every coordinate reduces to $1$. In the latter step the draft asks for the restriction $\operatorname{Hom}(\mathbb Z[1/p],U_C^+)\simeq U_R^+$, not just the valuation-zero restriction.

## Sources

- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=8), Astérisque 223 (1994), Exposé II, §0.1, p. 59, and §1.3.1, pp. 65–66, for the field conventions and valuation.
- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=22), Astérisque 223 (1994), Exposé II, §§3.1.1–3.1.2, pp. 79–80, for the natural identifications with both multiplicative groups. For $G_{K_0}$ take the base field $K_0$.
- O. Brinon and B. Conrad, [*CMI Summer School Notes on p-adic Hodge Theory*](https://math.stanford.edu/~conrad/papers/notes.pdf#page=51), preliminary version of 24 June 2009, p. 51, before (4.2.2), for the action by functoriality; Remark 4.2.4, pp. 50–51, for the common completed algebraic closure of $K$ and $K_0$.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=128), book draft of 26 May 2022, §5.1.3, Proposition 5.8 and part (1), pp. 118–119, for the explicit equivariance and restriction in the draft.
