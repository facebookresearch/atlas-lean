# Anscombe-Aumann representation theorem

Nondegenerate preferences over horse-race lotteries satisfying the von Neumann-Morgenstern axioms and state-wise monotonicity are subjective expected utility with a unique probability over a finite state space.

**Theorem (Anscombe–Aumann).** Let $S$ be a nonempty finite set of states, $X$ a set of outcomes, $\Delta(X)$ the simple lotteries on $X$, and $\mathcal{F}=\Delta(X)^S$ the set of acts, mixed state-wise: $(\lambda f+(1-\lambda)g)(s)=\lambda f(s)+(1-\lambda)g(s)$. A relation $\succsim$ on $\mathcal{F}$ is a weak order that is nondegenerate (some $f\succ g$), satisfies mixture continuity (for $f\succ g\succ h$ there are $\alpha,\beta\in(0,1)$ with $\alpha f+(1-\alpha)h\succ g\succ\beta f+(1-\beta)h$), independence ($f\succsim g$ if and only if $\lambda f+(1-\lambda)h\succsim\lambda g+(1-\lambda)h$, for $\lambda\in(0,1]$) and monotonicity ($f(s)\succsim g(s)$ for all $s$, comparing constant acts, implies $f\succsim g$) if and only if there are a probability vector $p$ on $S$ and a nonconstant affine $u:\Delta(X)\to\mathbb{R}$ with

$$
f\succsim g\iff\sum_{s\in S}p(s)\,u\bigl(f(s)\bigr)\ge\sum_{s\in S}p(s)\,u\bigl(g(s)\bigr).
$$

Here $p$ is unique and $u$ is unique up to a positive affine transformation.

The objective randomization inside each state replaces Savage's small-event continuity, which makes the finite state space possible.

## Expansion

Apply the von Neumann–Morgenstern theorem to $\mathcal{F}$, viewed as a mixture space, to obtain an affine representation $U(f)=\sum_su_s(f(s))$. Use monotonicity and nondegeneracy to show that each $u_s$ is a nonnegative multiple $p(s)u$ of a common affine utility on lotteries, with $\sum_sp(s)=1$ after normalization. Prove uniqueness of $p$ from nondegeneracy and of $u$ from the uniqueness part of the von Neumann–Morgenstern theorem.

## Depends on

- [Existence of an expected-utility representation](../../../../Economics/choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio.md)

## Proof depends on

- [Existence of an expected-utility representation](../../../../Economics/choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio.md)

## Sources

- F. J. Anscombe and R. J. Aumann, *A definition of subjective probability*, Annals of Mathematical Statistics 34(1) (1963), 199–205, <https://doi.org/10.1214/aoms/1177704255>.
- I. Gilboa, *Theory of Decision under Uncertainty*, Cambridge University Press (2009), Chapter 14, <https://doi.org/10.1017/CBO9780511840203>.
