# A finitely generated group admits a left-invariant mean if and only if it satisfies the Følner condition

Let $G$ be a finitely generated group. Then $G$ admits a left-invariant mean if and only if $G$ satisfies the Følner condition: for every finite $K\subseteq G$ and every $\varepsilon>0$ there is a finite non-empty $F\subseteq G$ with $|sF\mathbin{\triangle}F|<\varepsilon|F|$ for all $s\in K$. Equivalently, for a finite generating set $S$ there are finite non-empty sets $F_n$ with $|\partial^S_rF_n|/|F_n|\to0$ for every $r\in\mathbb{N}$, where $\partial^S_rF$ is the set of points outside $F$ within word distance $r$ of $F$. This boundary form is a right-translation Følner condition; it is equivalent to the left one as an existence statement, via $F\mapsto F^{-1}$.

**Proof sketch for the comparison of formulations.** The finite-$K$ condition is equivalent to the existence of finite non-empty sets $F_n$ with $|gF_n\mathbin{\triangle}F_n|/|F_n|\to0$ for each $g\in G$: choose increasing finite sets $K_n$ exhausting the countable group $G$ and apply the condition with $K_n$ and $\varepsilon=1/n$ for $n\ge1$; conversely, convergence for each element of a finite $K$ gives one sufficiently large index that works for all of $K$. For the boundary comparison, let $B_r$ be the word-metric ball of radius $r$ about $1$. Then $\partial^S_rF=FB_r\setminus F$, and for $g\in B_r$,

$$
|Fg\mathbin{\triangle}F|\le2|\partial^S_rF|,
\qquad
|\partial^S_rF|\le\sum_{g\in B_r}|Fg\mathbin{\triangle}F|.
$$

These inequalities compare the boundary form with the right-translation sequence form; inversion converts it to the left-translation form.

## Depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Amenable group (Følner condition)](../is-amenable.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Quasi-isometric finitely generated groups](../../actions-and-coarse-geometry/quasi-isometric-groups/quasi-isometric-finitely-generated-groups.md), for the word metric $d_S$.

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Separate the passage from Følner sets to a left-invariant finitely additive probability measure on all subsets of $G$, which is Mathlib's [`IsFoelner.amenable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/FoelnerFilter.lean#L196 "IsFoelner.amenable") for $G$ acting on itself with counting measure; the bridge from such a measure to a left-invariant mean by integrating bounded functions; the converse, from a mean to Følner sets, by weak-* approximation by finitely supported probability densities and the Namioka trick; and the comparison of the boundary formulation with the symmetric-difference formulation.

## Sources

- Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester 2019 (version of July 30, 2019), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), Outlook 2.1.14, p. 73, for the boundary formulation (referring to the literature for its equivalence with amenability).
- *Amenability (Rigidity via Ergodic Methods)*, lecture handout dated August 2017, [Utah-hosted notes](https://www.math.utah.edu/agtrtg/rigidity/amenability.pdf), Theorem A(1) and (4), p. 1, for the equivalence of left-translation Følner sequences and left-invariant means in countable discrete groups.
