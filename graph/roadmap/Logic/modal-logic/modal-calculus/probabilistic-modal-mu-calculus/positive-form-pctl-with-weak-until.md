# Positive-form PCTL with weak until on Markov chains

The positive-form PCTL used in the translation into the threshold μp-calculus has state formulas $\phi$ and path formulas $\psi$ with grammar

$$\begin{aligned}
\phi &::= p\mid\neg p\mid\phi\vee\phi\mid\phi\wedge\phi\mid\mathbb{P}_J(\psi),\\
\psi &::= \bigcirc\phi\mid\phi\,\mathsf U\,\phi\mid\phi\,\mathsf W\,\phi.
\end{aligned}$$

Here $p$ ranges over atoms and a bound $J\in\{>,\ge\}\times[0,1]$ is a strict or non-strict lower probability bound. Interpret these formulas on a labeled countable [discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md) with finitely many positive-probability successors at each state. Atoms are read from the labels, and atomic negation, conjunction and disjunction have their Boolean meanings. On a path $\pi=s_0s_1\cdots$:

- $\bigcirc\phi$ holds when $s_1\models\phi$;
- $\phi_1\,\mathsf U\,\phi_2$ holds when $s_i\models\phi_2$ for some $i\ge0$ and $s_j\models\phi_1$ for all $0\le j<i$;
- $\phi_1\,\mathsf W\,\phi_2$ holds when $\phi_1\,\mathsf U\,\phi_2$ holds or when $s_i\models\phi_1$ for every $i\ge0$.

At state $s$, $\mathbb P_J(\psi)$ holds if the [path probability](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/path-measure.md) $\Pr_s\{\pi:\pi\models\psi\}$ satisfies $J$.

## Depends on

- [Discrete-time Markov chains](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Infinite path from a state](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/infinite-path.md)
- [Path measure of a discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/path-measure.md)

## Remarks

The [PCTL presentation over Markov decision processes](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/pctl.md) instead permits arbitrary state negation, all four inequality bounds, and bounded until, but has no primitive weak until. On a Markov chain the path probability needs no quantification over adversaries. Castro, Kilmurray and Piterman (§2, p. 213) introduce the usual abbreviations $\mathsf F$ and $\mathsf G$.

## Sources

- P. Castro, C. Kilmurray and N. Piterman, “Tractable probabilistic μ-calculus that expresses probabilistic temporal logics”, *STACS 2015*, LIPIcs 30, pp. 211–223, [doi:10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2, pp. 212–213 (chain hypotheses, probability bounds, positive syntax, and weak until); §3.2, p. 215, the clause for $t(\bigcirc\phi)$ (probabilistic next).
- V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, “Automated verification techniques for probabilistic systems”, *SFM 2011*, LNCS 6659, Springer, 2011, [authors’ copy](https://www.prismmodelchecker.org/papers/sfm11.pdf), §2.2, pp. 3–4 (Definition 3 and path measure), and §6.1, pp. 25–26 (Definitions 12 and 13, in particular the path clauses for next and until and the contrast with the MDP syntax).
