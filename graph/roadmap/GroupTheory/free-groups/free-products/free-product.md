# Free product of monoids and groups

For a family of monoids $(M_i)_{i\in I}$, their **free product** $\ast_{i\in I}M_i$ is the quotient of the free monoid on the disjoint union of the $M_i$ by the relations identifying each factor's identity with the empty word and replacing two consecutive letters from one factor by their product in that factor.

The canonical maps from the factors have the coproduct universal property: a family of monoid homomorphisms $M_i\to N$ extends uniquely to a homomorphism $\ast_iM_i\to N$. When the factors are groups, this construction is a group and is their free product as groups. The notation $A\ast B$ denotes the two-factor case. Mathlib represents this binary coproduct separately as [`Monoid.Coprod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coprod/Basic.lean#L144 "Monoid.Coprod"), with scoped notation `A ∗ B`; it has the coproduct universal property for those same two factors.

## Notes

**A free product is not a direct product.** If $A$ and $B$ are nontrivial groups, the free product $A\ast B$ and the direct product $A\times B$ are not isomorphic. For example, the canonical morphism $A\ast B\to A\times B$ is not an isomorphism: for $a\in A\setminus\{1\}$ and $b\in B\setminus\{1\}$, $ab\ne ba$ in $A\ast B$, whereas $ab=ba$ in $A\times B$. Every element of $A\ast B$ can be written uniquely as a reduced word $g_1\cdots g_n$ with $n\ge0$, each letter in $A\setminus\{1\}$ or $B\setminus\{1\}$, and consecutive letters from different factors.

## Expansion

Derived here, not stated by the cited sources: for nontrivial $A$ and $B$, the group $A\ast B$ is [directly indecomposable](../../finite-simple-groups/composition-series-and-the-holder-program/indecomposable-group.md). It is not isomorphic to *any* direct product of two nontrivial groups.

The key is that every element commuting with a nonidentity $a\in A$ belongs to $A$. Indeed, for $g\notin A$, write $g=uc$, where $c\in A$ is the final $A$-syllable if there is one, and $c=1$ otherwise. The nonempty word $u$ ends in $B$. Then $gag^{-1}=u(cac^{-1})u^{-1}$ is reduced at both joins, so it has length at least three and cannot equal $a$. The same argument works with $A$ and $B$ interchanged.

Now suppose $A\ast B$ is an internal direct product $H\times K$. Both components of each element commute with that element. Thus the components of any $a\in A$ lie in $A$, and those of any $b\in B$ lie in $B$. Choose $a\ne1$ and name the factors so that its $H$-component is nontrivial. The $K$-component of every $b\in B$ commutes with this $H$-component, so belongs to $A\cap B=\{1\}$. Hence $B\subseteq H$. Choosing $b\ne1$ in $B$ now forces the $K$-component of every element of $A$ to be trivial in the same way. Since $A$ and $B$ generate the free product, $H=A\ast B$ and $K=1$.

## Sources

- Mathlib, [`Monoid.CoprodI`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L97 "Monoid.CoprodI"), with its canonical maps and universal property.
- Frédéric Paulin, [*Introduction topologique à la géométrie*, M1, Université Paris-Saclay, 2025–2026](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=98), §3.1.1, Exemple and footnote 55, p. 98 (a free product of two nontrivial groups is not isomorphic to their direct product; the canonical morphism); §3.1.2, Théorème 3.2 and the case of free products, pp. 100–101 (the normal form).
