# The higher-dimensional step of the sofic reduction

Fix $d>3$. Let $Y_3$ be the three-dimensional sofic subshift constructed for a nondeterministic Turing machine and a designated state. Let $S$ be a nonempty sofic subshift on $\mathbb Z^{d-2}$ in which every configuration has no nonzero period.

Write the coordinates of $\mathbb Z^d$ as $(i,j,k,u)$ with $u\in\mathbb Z^{d-3}$. Lift $Y_3$ along the new coordinates and use $S$ on the first and the new coordinates: configurations of the product of the two lifts have the form

$$
(i,j,k,u)\longmapsto \bigl(a(i,u),y(i,j,k)\bigr),\qquad a\in S,\quad y\in Y_3.
$$

This product contains a configuration with no nonzero period if and only if $Y_3$ does.

## Depends on

- [The three-dimensional sofic construction](sofic-recurrence-construction.md)
- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

- [The slice periods in the three-dimensional construction](sofic-recurrence-construction.md)

## Sources

- Antonin Callard and Benjamin Hellouin de Menibus, [*The Aperiodic Domino Problem in Higher Dimension*](https://doi.org/10.4230/LIPIcs.STACS.2022.19), STACS 2022, §3.2, Claim 15(1) (the distinguished first coordinate), and §3.3, “Case $d>3$” following Lemma 16, p. 19:8.
