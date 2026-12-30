# Outer measure continuity and completion for a Borel probability measure

Let $X$ be a Polish space with [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) $\mathcal B_X$ and let $p$ be a Borel [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $X$. Define the $p$-outer measure $p^*$ on all subsets of $X$ by

$$p^*(E) = \inf\{p(B) : E \subseteq B,\ B \in \mathcal B_X\}.$$

Then:

1. for every increasing sequence $E_1 \subseteq E_2 \subseteq \cdots$ of subsets of $X$, $p^*(E_n) \uparrow p^*\bigl(\bigcup_{n=1}^{\infty} E_n\bigr)$;
2. for every subset $E \subseteq X$, $p^*(E) + p^*(X \setminus E) \ge 1$;
3. the [completion](universal-sigma-algebra.md) $\mathcal B_X(p)$ of $\mathcal B_X$ with respect to $p$ equals $\{E \subseteq X : p^*(E) + p^*(X \setminus E) = 1\}$, and $p^*$ restricted to $\mathcal B_X(p)$ is the unique probability measure extending $p$ to $\mathcal B_X(p)$, satisfying $p^*(B \cup N) = p(B)$ whenever $B \in \mathcal B_X$ and $N$ is contained in a $p$-null Borel set.

## Depends on

- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Universal σ-algebra and universally measurable maps](universal-sigma-algebra.md)

## Proof depends on

- [Monotonicity of a measure](../measures-and-countable-additivity/measures/measure-mono.md)
- [Countable subadditivity of a measure](../measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Continuity from below for increasing families of sets](../measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md), for item 1.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.2, Equation (87) and discussion preceding Definition 7.18, pp. 166–167.
- R. B. Ash, *Real Analysis and Probability*, Academic Press, 1972: Lemma 1.3.3(d), Theorem 1.3.5, and p. 18.
