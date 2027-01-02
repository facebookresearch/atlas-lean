# Double cosets in a restricted product

Let $I$ be a set and, for each $i\in I$, let $H_i$ and $K_i$ be subgroups of a group $G_i$.
Let $G=\prod_{i\in I}'(G_i,K_i)$ be the group of tuples $g=(g_i)\in\prod_{i\in I}G_i$ with
$g_i\in K_i$ for all but finitely many $i$, with coordinatewise operations. Put
$H=G\cap\prod_{i\in I}H_i$ and $K=\prod_{i\in I}K_i$.

Write $D_i=H_i\backslash G_i/K_i$ for the set of double cosets, with distinguished element $d_i=H_iK_i$.
The map

$$
\begin{aligned}
H\backslash G/K &\longrightarrow
\left\{(c_i)\in\prod_{i\in I}D_i : c_i=d_i\text{ for all but finitely many }i\right\},\\
HgK &\longmapsto (H_i g_i K_i)_{i\in I}
\end{aligned}
$$

is a bijection. The set $H\backslash G/K$ is finite if and only if every $D_i$ is finite and
$G_i=H_iK_i$ for all but finitely many $i$. For $I=\varnothing$ there is one double coset.

## Expansion

Separate the construction of the map on double cosets from the choice of representatives
for finitely supported families. For finiteness, relate the singleton condition on $D_i$
to the set product $H_iK_i$.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [The set of two-sided translates of an element](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/double-cosets/the-set-of-two-sided-translates-of-an-element.md)
- [Support of an element of a restricted product](../../../../Topology/general-topology/restricted-products-of-topological-spaces/support-finset.md)

## Proof depends on

- [Coordinatewise equality of double cosets in a restricted product](coordinatewise-double-coset-equality.md)
- [A finite restricted product has finite factors and finite support](finite-restricted-product-implies-finite-factors-and-support.md)
- [A restricted product with finite factors and finite support is finite](restricted-product-finite-of-finite-factors-and-support.md)
- [Intersecting double cosets of subgroups coincide](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/double-cosets/intersecting-double-cosets-of-subgroups-coincide.md)
- [Every element of the restricted product lies in a piece](../../../../Topology/general-topology/restricted-products-of-topological-spaces/mem-xs-of-restricted.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the definitions only:
  `RestrictedProduct` and its group operations (`Mathlib/Topology/Algebra/RestrictedProduct/Basic.lean`, lines 78 and 279–282)
  and `DoubleCoset.doubleCoset` and `DoubleCoset.Quotient` (`Mathlib/GroupTheory/DoubleCoset.lean`, lines 37–38 and 73–80).
  The bijection and the finiteness criterion are derived here.
