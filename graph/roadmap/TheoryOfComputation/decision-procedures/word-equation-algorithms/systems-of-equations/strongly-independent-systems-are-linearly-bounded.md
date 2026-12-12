# Strongly independent systems are linearly bounded

The size of a strongly independent system is linearly bounded by the lengths of two of its equations, with a sharper bound when the system has a common solution of rank $n-1$.

Let $T = \{E_1, \dots, E_m\}$ be a strongly independent system in $n$ unknowns, with $m \ge 2$. Then

1. $m \le |E_1| + |E_2| + 2$, and
2. for some $1 \le k < \ell \le n$, $m \le 2(|E_1|_{x_k} + |E_1|_{x_\ell}) + 2$.

If $T$ has a solution of rank $n-1$, the two bounds improve respectively to

$$
m \le |E_1| + |E_2| + 1
$$

and

$$
m \le 2(|E_1|_{x_k} + |E_1|_{x_\ell}) + 1
$$

for some $k < \ell$.

For $m \ge 3$, witnesses for deleting $E_3,\dots,E_m$ give $m-2$ pairwise linearly nonequivalent common rank-$(n-1)$ solutions of $E_1$ and $E_2$. A common rank-$(n-1)$ solution of the whole system supplies one additional equivalence class.

## Depends on

- [Rank and defect of solutions of word equations](rank-and-defect-of-word-equation-solutions.md)
- [Strongly independent systems of word equations](strongly-independent-systems-of-word-equations.md)

## Proof depends on

- [Common rank-n-minus-one solutions of strongly independent equations are bounded](common-rank-n-minus-one-solutions-are-bounded.md)

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Theorem 21 and Lemma 20
