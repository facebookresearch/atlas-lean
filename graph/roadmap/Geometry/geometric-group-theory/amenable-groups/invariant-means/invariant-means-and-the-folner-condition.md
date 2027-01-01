# A finitely generated group admits a left-invariant mean if and only if it satisfies the Følner condition

Let $G$ be a finitely generated group. Then $G$ admits a left-invariant mean if and only if $G$ satisfies the Følner condition: for every finite $K\subseteq G$ and every $\varepsilon>0$ there is a finite non-empty $F\subseteq G$ with $|sF\mathbin{\triangle}F|<\varepsilon|F|$ for all $s\in K$. Equivalently, for a finite generating set $S$ there are finite non-empty sets $F_n$ with $|\partial^S_rF_n|/|F_n|\to0$ for every $r\in\mathbb{N}$, where $\partial^S_rF$ is the set of points outside $F$ within word distance $r$ of $F$. This boundary form is a right-translation Følner condition; it is equivalent to the left one as an existence statement, via $F\mapsto F^{-1}$.

## Depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Amenable group (Følner condition)](../is-amenable.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Quasi-isometric finitely generated groups](../../actions-and-coarse-geometry/quasi-isometric-groups/quasi-isometric-finitely-generated-groups.md), for the word metric $d_S$.

## Proof depends on

- [Invariant set functions from Følner filters](invariant-set-functions-from-folner-filters.md): an invariant finitely additive probability on all subsets in the case of counting measure on the discrete group.
- [Reiter’s criterion at $p=1$](../analytic-tests/reiter-condition-for-amenability.md): almost invariant finitely supported probability densities from a left-invariant mean.
- [Balls in the word metric](../f-lner-sets-and-polynomial-growth/word-ball.md): the sets of products of bounded length in $S\cup S^{-1}$.
- [The countable Følner criterion](../folner-sequences/countable-folner-criterion.md): the equivalence of the left finite-set condition and the existence of a right Følner sequence.
- [Finite thickening along a right Følner sequence](../folner-sequences/finite-thickening-is-negligible.md): vanishing relative excess for each fixed word ball.
- [The one-sided criterion for right Følner sequences](../folner-sequences/is-right-folner-sequence-iff-sdiff.md): vanishing of $|F_n\setminus F_ng|/|F_n|$ for each $g\in G$.

## Expansion

- Prove that if a group $G$ acting on a measure space $(X, \mu)$ by measure-preserving transformations admits a nontrivial Følner filter, then there exists a $G$-invariant set function $m \colon \mathcal{P}(X) \to [0, \infty]$ with $m(X) = 1$ that is finitely additive on disjoint pairs whose second set is measurable (Mathlib, `IsFoelner.amenable`).
- Prove that specializing this set function to $X = G$ with the discrete $\sigma$-algebra and counting measure gives a left-invariant finitely additive probability measure on all subsets of $G$ (not covered in *Amenability*, 2017, Theorem A, p. 1).
- Prove that integrating bounded real-valued functions on $G$ against a left-invariant finitely additive probability measure on $\mathcal{P}(G)$ produces a left-invariant mean on $\ell^\infty(G)$ (not covered in *Amenability*, 2017, Theorem A, p. 1).
- Prove that if $G$ admits a left-invariant mean on $\ell^\infty(G)$, then $G$ admits a left-translation Følner sequence (stated without proof in *Amenability*, 2017, Theorem A, p. 1).
- Prove that for a finite generating set $S$ with word-metric balls $B_r$ and every $g \in B_r$, $|Fg \mathbin{\triangle} F| \le 2|\partial_r^S F|$ (not covered in Löh, 2019, Outlook 2.1.14, p. 73).
- Prove that for a finite generating set $S$ with word-metric balls $B_r$, $|\partial_r^S F| \le \sum_{g \in B_r} |Fg \mathbin{\triangle} F|$ (not covered in Löh, 2019, Outlook 2.1.14, p. 73).
- Prove that $F \mapsto F^{-1}$ converts a right-translation Følner sequence in $G$ to a left-translation Følner sequence in $G$ (not covered in Löh, 2019, Outlook 2.1.14, p. 73).

## Sources

- Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester 2019 (version of July 30, 2019), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), Outlook 2.1.14, p. 73, for the boundary formulation (referring to the literature for its equivalence with amenability).
- *Amenability (Rigidity via Ergodic Methods)*, lecture handout dated August 2017, [Utah-hosted notes](https://www.math.utah.edu/agtrtg/rigidity/amenability.pdf), Theorem A(1) and (4), p. 1, for the equivalence of left-translation Følner sequences and left-invariant means in countable discrete groups.
- Mathlib (`fc4f59e5`), [`IsFoelner.amenable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/FoelnerFilter.lean#L196 "IsFoelner.amenable").
