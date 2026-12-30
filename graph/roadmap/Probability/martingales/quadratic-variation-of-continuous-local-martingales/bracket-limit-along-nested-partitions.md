# The bracket as a limit along nested partitions

Let $M$ be a real continuous local martingale starting at zero on a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge 0},\mathbb P)$ satisfying the usual conditions: the filtration is right-continuous and $\mathcal F_0$ contains all subsets of null sets. Write $\langle M\rangle$ for its bracket, the continuous adapted nondecreasing process starting at zero for which $M^2-\langle M\rangle$ is a local martingale.

Let $\pi_n$ be deterministic partitions of $[0,\infty)$, each a strictly increasing sequence starting at zero and tending to infinity. Assume $\pi_n\subseteq\pi_{n+1}$ and that the supremum of the gaps between consecutive points tends to zero as $n\to\infty$. For $s\in\pi_n$ write $s'$ for its successor. Put

$$
Q_n(t)=\sum_{s\in\pi_n,\ s<t}\bigl(M_{s'\wedge t}-M_s\bigr)^2.
$$

For each finite $T\ge 0$,

$$
D_n(T):=\sup_{0\le t\le T}\bigl|Q_n(t)-\langle M\rangle_t\bigr|
\longrightarrow 0\quad\text{in probability}.
$$

If there is a deterministic $K<\infty$ such that almost surely $|M_t|\le K$ for all $t\ge 0$, then $\mathbb E[D_n(T)^2]\to 0$ as well.

## Depends on

- [Local martingales and localization](local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](quadratic-variation-process-m-for-continuous-loc.md)

## Proof depends on

- [The bracket of a bounded continuous martingale](bracket-of-a-bounded-continuous-martingale.md)
- [Pasting bounded brackets at exit times](pasting-bounded-brackets-at-exit-times.md)
- [Elementary stochastic integral against a continuous square-integrable martingale and its isometry](../../stochastic-calculus/it-integral/elementary-stochastic-integral-against-a-continu.md)
- [Doob's $L^2$ maximal inequality in continuous time](../doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1819/IntroStochAnalysis201819.pdf#page=133), University of Bonn lecture notes, 15 April 2019, §5.1, p. 96 (partitions), and §6.3, Theorem 6.11, pp. 129–130 (quadratic sums), and Corollary 6.13, p. 131 (identification with the bracket).
