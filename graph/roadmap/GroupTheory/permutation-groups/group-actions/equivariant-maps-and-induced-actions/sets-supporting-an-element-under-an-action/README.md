# Sets supporting an element under an action

Let $M$ operate on sets $X$ and $Y$, let $S\subseteq X$ and take $y\in Y$. The set $S$ supports $y$ if every $m\in M$ that fixes every point of $S$ also fixes $y$. The set $S$ may be empty; in that case every scalar must fix $y$. No group or monoid laws are assumed.

## Idea

Let $S_3$ permute $\{1,2,3\}$. Marking $1$ does not keep $2$ in place: the transposition $(2\,3)$ fixes $1$ but sends $2$ to $3$. Thus $\{1\}$ does not support $2$.

Source: Mathlib, [`MulAction.Supports`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Support.lean#L36 "MulAction.Supports").

## Statements

- [Support defined by simultaneous fixed points](support-by-fixed-marks.md)
- [A superset of a supporting set still supports the element](supersets.md) — shows how enlarging the marked set affects the defining condition.
