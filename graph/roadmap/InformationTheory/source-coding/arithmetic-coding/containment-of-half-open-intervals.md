# Containment of half-open intervals

Let $a_1,b_1,a_2,b_2$ belong to a linearly ordered set, with $a_1<b_1$.
Write $[a,b)$ for the set of elements $t$ with $a\le t<b$. Then

$$
[a_1,b_1)\subseteq [a_2,b_2)
\quad\Longleftrightarrow\quad
a_2\le a_1 \text{ and } b_1\le b_2.
$$

## Sources

- The Mathlib Community, *Mathlib*, [`Set.Ico_subset_Ico_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/LinearOrder.lean#L71-L75).
