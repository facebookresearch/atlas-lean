# Stationary workload for stationary ergodic increments

Let $(Z_j)_{j\in\mathbb Z}$ be a two-sided stationary ergodic sequence of real random variables on a probability space $(\Omega,\mathcal F,\mathbb P)$, with $\mathbb E|Z_0|<\infty$ and $\mathbb E Z_0<0$. Write $x^+=\max(0,x)$ for real $x$. For every integer $t$ and every nonnegative integer $k$, let

$$
V_{t,k}=\sum_{j=0}^{k-1}Z_{t-j},\qquad V_{t,0}=0.
$$

The supremum $\sup_{k\ge 0}V_{0,k}$ is almost surely finite and attained. Let $X'_0$ be this supremum, assigning it the value zero where the supremum is infinite, and define $X'_{n+1}=(X'_n+Z_{n+1})^+$ for every integer $n\ge 0$. Then $(X'_n)_{n\ge 0}$ is stationary and ergodic, and almost surely, simultaneously for all $n\ge 0$,

$$
X'_n=\sup_{k\ge 0}V_{n,k}.
$$

For every real-valued random variable $X_0$ on the same space, with no independence assumption, let $X_{n+1}=(X_n+Z_{n+1})^+$ for $n\ge 0$. There is an almost surely finite random cutoff $\tau$ such that almost surely $X_n=X'_n$ for every $n>\tau$. In particular,

$$
d_{\mathrm{TV}}(\operatorname{Law}(X_n),\operatorname{Law}(X'_0))\le\mathbb P(\tau\ge n)\longrightarrow 0.
$$

Here $\operatorname{Law}(U)$ denotes the distribution of $U$, and $d_{\mathrm{TV}}(\mu,\nu)=\sup_{A\in\mathcal B(\mathbb R)}|\mu(A)-\nu(A)|$ for probability laws $\mu,\nu$ on the real Borel sets $\mathcal B(\mathbb R)$.

## Proof

**Empty starts in the past.** For integers $m<n$, the recursion driven by the given increments and started at $Y_m=a$ has the pathwise expansion

$$
Y_n=\max\left\{\max_{0\le k<n-m}V_{n,k},\ a+\sum_{j=m+1}^{n}Z_j\right\}.
$$

At $n=m+1$ this is the recursion itself. For the induction step, adding $Z_{n+1}$ extends each suffix and the initial-value term by one increment, and taking the positive part adds the empty suffix. In particular, when $m=-N$ and $a=0$, the time-zero value is $\max_{0\le k\le N}V_{0,k}$ for each integer $N\ge 1$; it is also this maximum for $N=0$. The backward averages $V_{0,k}/k$ converge almost surely to $\mathbb E Z_0$ by time reversal and Birkhoff's theorem. Thus $V_{0,k}\to-\infty$, so the increasing sequence of finite maxima is eventually constant and its limit is the attained supremum. Stationarity and a countable intersection give the same conclusion at every integer time $t$ on one event of probability one.

**Stationary construction.** On the two-sided path space, let $\theta$ be the left shift and put $F(z)=\sup_{k\ge0}\sum_{j=0}^{k-1}z_{-j}$, with empty sum zero and value reset to zero if the supremum is infinite. This is measurable because the supremum is countable. For all paths on the event just obtained, splitting off the empty suffix and using $V_{n+1,k+1}=Z_{n+1}+V_{n,k}$ gives $F(\theta^{n+1}Z)=(F(\theta^n Z)+Z_{n+1})^+$. Hence the recursion agrees with $(F(\theta^n Z))_{n\ge 0}$. The map from an input path $z$ to $(F(\theta^n z))_{n\ge 0}$ commutes with the left shifts. Its output law is stationary, and an invariant event of the output pulls back to an invariant event of the input, so the output is ergodic.

**Eventual agreement.** Put $S_n=\sum_{j=1}^n Z_j$ for $n\ge 1$. By the forward ergodic theorem, $S_n/n\to\mathbb E Z_0<0$ almost surely. Take $\tau$ to be the supremum of $\{0\}\cup\{n\ge 1:S_n+\max(X_0,X'_0)\ge 0\}$. This cutoff is measurable and almost surely finite. For $n>\tau$, the initial-value terms in both pathwise expansions are negative, so both values equal $\max_{0\le k<n}V_{n,k}$. The total variation bound follows from eventual agreement and $\operatorname{Law}(X'_n)=\operatorname{Law}(X'_0)$.

## Depends on

- [Stationary ergodic sequences and their shifts](stationary-ergodic-sequences-and-their-shifts.md): the meaning of the stationarity and ergodicity hypotheses and conclusion.
- [Eventual agreement of two processes](eventual-agreement-of-two-processes.md): the almost-sure agreement required of the two workloads.

## Proof depends on

- [Time reversal preserves stationarity and ergodicity](time-reversal-preserves-stationary-ergodicity.md): stationarity and ergodicity of the input when read backward.
- [Birkhoff pointwise ergodic theorem (ergodic case)](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md): convergence of the backward and forward averages to the negative mean.
- [Total variation bound from eventual agreement](total-variation-bound-from-eventual-agreement.md): passage from agreement on the same probability space to convergence of the laws.

## Background

- [Reversal identifies the finite-horizon workload law](finite-horizon-lindley-reversal-law.md): the finite-horizon suffix-maximum representation.
- [The supremum of the random walk is a stationary law of Lindley's recursion](stationary-law-of-the-lindley-recursion.md): the independent, identically distributed case.

## Sources

- László Györfi and Gusztáv Morvai, “Queueing for ergodic arrivals and services,” in *Limit Theorems in Probability and Statistics*, Vol. II, 2002, pp. 127–141, [open copy](https://arxiv.org/pdf/0709.2330), §2.1, Definition 1 and Theorem 1, proof Steps 1–3 (numbered pp. 1–4 of the linked copy). The total variation inequality is a direct consequence of the eventual agreement in Definition 1 and Step 3.
