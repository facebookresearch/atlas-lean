# The canonical model of multi-agent K

Fix a finite nonempty set $A$ of $n$ agents and a nonempty set $P$ of propositional letters. The canonical [epistemic model](../../model.md) $M^c$ for $K_n$ has as its worlds all [maximal $K_n$-consistent sets](consistency.md) of [basic modal formulas](../pal-formulas.md) over $A,P$.

For worlds $X,Y$, an agent $a\in A$ and a letter $p\in P$, define accessibility and the valuation by

$$
\begin{aligned}
X R_a^c Y &\iff \{F:K_a F\in X\}\subseteq Y,\\
p\in V^c(X) &\iff p\in X.
\end{aligned}
$$

Thus it is the contents $F$ of the knowledge formulas at $X$, not the formulas $K_a F$ themselves, that the relation requires $Y$ to contain.

## Depends on

- [Formulas of public announcement logic (basic modal fragment)](../pal-formulas.md)
- [Consistency in multi-agent K](consistency.md)
- [Epistemic models](../../model.md)

## Proof depends on

- [Soundness of multi-agent K](soundness.md)
- [Lindenbaum's lemma for multi-agent K](maximal-extension.md)

## Sources

- H. van Ditmarsch, J. Y. Halpern, W. van der Hoek and B. Kooi, [*An Introduction to Logics of Knowledge and Belief*](https://arxiv.org/abs/1503.00806v1), in *Handbook of Epistemic Logic*, College Publications, 2015, Definitions 1.4 (p. 10, nonempty domain) and 1.21 (p. 39, worlds, relations and valuation).
