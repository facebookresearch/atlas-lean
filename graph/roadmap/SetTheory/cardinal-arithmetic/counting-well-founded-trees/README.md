# Counting well-founded trees

Let $A$ be a type of node labels and let $B(a)$ be a type of child positions for each label, all in one universe. Write $w$ for the number of well-founded trees formed from these labels and positions. Then $w=\sum_{a\in A} w^{|B(a)|}$ in cardinal arithmetic.

## Idea

The sum distinguishes the root labels. For each label the power counts the possible assignments of a subtree to every child position.

## Statements

- [A cardinal equation for a W-type (`WType.cardinalMk_eq_sum`)](a-cardinal-equation-for-a-w-type.md).
