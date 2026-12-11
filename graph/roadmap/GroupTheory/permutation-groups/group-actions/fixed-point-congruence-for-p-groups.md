# Fixed-point congruence for actions of p-groups

Let $p$ be a prime and let $G$ be a $p$-group in the sense that every $g \in G$ satisfies $g^{p^k} = 1$ for some $k \ge 0$; $G$ need not be finite. Let $G$ [act](group-action.md) on a finite set $X$, and let $X^G$ be the set of [fixed points](fixed-points-of-an-action.md) of the action. Then

$$
|X| \equiv |X^G| \pmod{p}.
$$

## Remarks

Conrad (Theorem 4.1, p. 21) and Milne (Lemma 5.1, p. 78) state the result for a finite group $G$ whose order is a power of $p$. For a finite group this is the notion of $p$-group used above: [A finite group is a p-group exactly when its order is a power of p](../../finite-p-groups/basic-structure-of-finite-p-groups/a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md).

## Sources

- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf (PDF dated 8 December 2025), Theorem 4.1, p. 21, for a finite group of order a power of $p$.
- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 5, Lemma 5.1, p. 78, for a finite group of order a power of $p$ (a $p$-group in the sense of p. 8); the case of an infinite group is settled by the credited declaration.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsPGroup.card_modEq_card_fixedPoints`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PGroup.lean#L314 "IsPGroup.card_modEq_card_fixedPoints"), in `Mathlib.GroupTheory.PGroup`.
