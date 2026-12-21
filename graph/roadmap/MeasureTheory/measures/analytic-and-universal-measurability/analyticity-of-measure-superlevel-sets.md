# Analyticity of measure superlevel sets of analytic sets

Let $X$ be a Polish space with its space $\mathcal P(X)$ of Borel [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md), which is a [Polish space](../../measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md) under the weak topology. If $A \subseteq X$ is an [analytic set](analytic-set.md), then for every $c \in \mathbb R$, both $\{p \in \mathcal P(X) : p(A) \ge c\}$ and $\{p \in \mathcal P(X) : p(A) > c\}$ are analytic subsets of $\mathcal P(X)$, where $p(A)$ is evaluated through the [completion](universal-sigma-algebra.md) of $p$.

## Depends on

- [Analytic sets](analytic-set.md)
- [Universal σ-algebra and universally measurable maps](universal-sigma-algebra.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability measures on a Polish space form a Polish space](../../measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Analytic sets are universally measurable](analytic-sets-are-universally-measurable.md)

## Proof depends on

- [The Borel σ-algebra of the space of probability measures](../../measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md)

## Expansion

- Prove that a subset of $X$ is analytic if and only if it is the nucleus $\bigcup_{z \in \mathcal N} \bigcap_{s < z} S(s)$ of a family $S(s)$ of closed subsets of $X$ indexed by finite sequences $s$ of positive integers, where $s < z$ means that $s$ is an initial segment of $z$ (Bertsekas and Shreve, 1978, Section 7.6.1, Definition 7.16, Proposition 7.35(d) and Proposition 7.37, pp. 160 and 164).
- Prove that for an analytic set $A = \bigcup_{z \in \mathcal N} \bigcap_{s < z} S(s)$ given by closed subsets $S(s)$ of $X$ and finite-union closed approximations $K(\sigma_1, \dots, \sigma_k) = \bigcup_{\tau_1 \le \sigma_1, \dots, \tau_k \le \sigma_k} \bigcap_{j=1}^k S(\tau_1, \dots, \tau_j)$, every $c \in \mathbb R$ satisfies $\{p \in \mathcal P(X) : p(A) \ge c\} = \bigcap_{n=1}^{\infty} \bigcup_{z \in \mathcal N} \bigcap_{s < z} \{p \in \mathcal P(X) : p(K(s)) \ge c - 1/n\}$ (Bertsekas and Shreve, 1978, Section 7.6.3, proof of Proposition 7.43, Equation (98), p. 170, with (91)–(95) of the proof of Proposition 7.42, pp. 167–169).
- Prove that for every $n \ge 1$ and finite sequence $s$ of positive integers, the set $T_n(s) = \{p \in \mathcal P(X) : p(K(s)) \ge c - 1/n\}$ is Borel in $\mathcal P(X)$ ([The Borel σ-algebra of the space of probability measures](../../measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md); Bertsekas and Shreve, 1978, Section 7.6.3, proof of Proposition 7.43, p. 170).
- Prove that $\{p \in \mathcal P(X) : p(A) > c\} = \bigcup_{n=1}^{\infty} \{p \in \mathcal P(X) : p(A) \ge c + 1/n\}$ for every $c \in \mathbb R$ (Bertsekas and Shreve, 1978, Section 7.6.3, proof of Corollary 7.43.1, p. 171).
- Prove that the nucleus of a Suslin scheme of Borel subsets of $\mathcal P(X)$ is analytic and that countable unions and countable intersections of analytic subsets of $\mathcal P(X)$ are analytic (Bertsekas and Shreve, 1978, Section 7.6.1, Proposition 7.36 and Corollary 7.35.2, pp. 160–161).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/SOC_1978.pdf> (PDF SHA-256 `e9b792a9e70d769073cb7ae9be5867df1ae0562c9c4fbde218e15e11977d202c`): Section 7.6.3, Proposition 7.43 and Corollary 7.43.1, Equation (98), pp. 169–171.
