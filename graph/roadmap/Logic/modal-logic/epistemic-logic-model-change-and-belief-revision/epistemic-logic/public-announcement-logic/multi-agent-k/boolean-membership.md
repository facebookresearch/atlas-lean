# Boolean membership laws for multi-agent K

Let $A$ be a finite nonempty set of $n$ agents, $P$ a nonempty set of propositional letters and $X$ a [maximal $K_n$-consistent set](consistency.md) of [basic modal formulas](../pal-formulas.md) over $A,P$. For all formulas $F,G$ of this language, membership in $X$ obeys the Boolean truth tables:

$$
\begin{aligned}
(\neg F)\in X &\iff F\notin X,\\
(F\land G)\in X &\iff F\in X\text{ and }G\in X.
\end{aligned}
$$

## Depends on

- [Formulas of public announcement logic (basic modal fragment)](../pal-formulas.md)
- [Consistency in multi-agent K](consistency.md)

## Proof depends on

None.

## Sources

- J. Y. Halpern and Y. Moses, [*A guide to completeness and complexity for modal logics of knowledge and belief*](https://www.cs.cornell.edu/home/halpern/papers/guide.pdf), *Artificial Intelligence* 54 (1992), authors' version of October 2, 1996, Lemma 2.2(a)–(b) and its proof (pp. 6–7).
