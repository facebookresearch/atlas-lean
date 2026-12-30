# Membership induction for ZF sets

Fix a universe of Mathlib’s Zermelo–Fraenkel sets and a predicate $A$ on these sets. Suppose that for each set $x$ in this universe,

$$
\bigl(\forall y\in x,\ A(y)\bigr)\ \Longrightarrow\ A(x).
$$

Then $A(x)$ holds for every such $x$. The predicate is taken in the ambient theory, not restricted to formulas interpreted inside a particular model. For $x=\varnothing$ the induction step requires $A(\varnothing)$ with no hypotheses on members.

## Sources

- Mathlib, [`ZFSet.inductionOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Basic.lean#L554-L557).
