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
