# Coefficient bound for minimal positive solutions

Let $A=(a_{ij})$ be an integer matrix with $m$ rows and $r\ge 1$ columns, and let $b\in\mathbb Z^m$. Consider the solutions of $Ax=b$ with all $x_j\ge 1$ integral. A solution $q$ is minimal if the only such solution $q'$ with $q'_j\le q_j$ for every $j$ is $q$ itself.

Set

$$
w=r+\sum_{i=1}^m |b_i|,\qquad c=\sum_{i=1}^m\sum_{j=1}^r |a_{ij}|.
$$

For **every** minimal solution $q$ and every $1\le j\le r$,

$$
q_j\le (w+r)e^{c/e}.
$$

The $r$ in the definition of $w$ counts the right-hand sides of the $r$ inequalities $x_j\ge 1$; $c$ counts only the coefficients of the equations.

## Depends on

None.

## Proof depends on

- [Subdeterminant bound for minimal positive solutions](subdeterminant-bound-for-minimal-positive-solutions.md)
- [Bounding coefficient minors in the presence of positivity constraints](coefficient-minors-with-positivity-constraints.md)

## Sources

- Artur Jeż, [Recompression: A Simple and Powerful Technique for Word Equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016). [arXiv:1203.3705v3, §8, equations (5a)–(5b) and Lemma 36, pp. 34–35](https://arxiv.org/pdf/1203.3705v3#page=34).
