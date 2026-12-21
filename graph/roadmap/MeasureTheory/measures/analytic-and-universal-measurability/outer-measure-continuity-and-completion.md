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

None.

## Expansion

- Prove that for every subset $E \subseteq X$, there exists a Borel set $B \in \mathcal B_X$ with $E \subseteq B$ and $p(B) = p^*(E)$ (Bertsekas and Shreve, 1978, Section 7.6.2, Equation (87), p. 166).
- Prove that for an increasing sequence $E_1 \subseteq E_2 \subseteq \cdots$ with Borel covers $B_n \supseteq E_n$ satisfying $p(B_n) = p^*(E_n)$, the increasing sets $C_n = \bigcap_{k=n}^{\infty} B_k$ satisfy $E_n \subseteq C_n$ for every $n$ (Ash, 1972, Lemma 1.3.3(d)).
- Prove that for the sets $C_n = \bigcap_{k=n}^{\infty} B_k$ above, $p(C_n) = p^*(E_n)$ for every $n$ (Ash, 1972, Lemma 1.3.3(d)).
- Prove that for the increasing Borel sets $C_n$ above, $p\bigl(\bigcup_{n=1}^{\infty} C_n\bigr) = \lim_{n \to \infty} p^*(E_n)$ (Ash, 1972, Lemma 1.3.3(d)).
- Prove that $p^*$ is finitely subadditive on subsets of $X$ (Ash, 1972, Section 1.3, p. 18).
- Prove that $\{E \subseteq X : p^*(E) + p^*(X \setminus E) = 1\}$ is a σ-algebra on $X$ (Ash, 1972, Theorem 1.3.5, p. 18).
- Prove that $p^*$ restricted to $\{E \subseteq X : p^*(E) + p^*(X \setminus E) = 1\}$ is countably additive (Ash, 1972, Theorem 1.3.5, p. 18).
- Prove that every set $E \subseteq X$ with $p^*(E) + p^*(X \setminus E) = 1$ differs from a Borel set by a subset of a $p$-null Borel set (Ash, 1972, Theorem 1.3.5, p. 18).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.2, Equation (87) and discussion preceding Definition 7.18, pp. 166–167.
- R. B. Ash, *Real Analysis and Probability*, Academic Press, 1972: Lemma 1.3.3(d), Theorem 1.3.5, and p. 18.
