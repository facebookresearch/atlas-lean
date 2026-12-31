# The universal time-bounded sampler hits every x with probability about 2^{−pK^t(x|y)}

Let $U$ be the time-efficient universal machine in the definition of $\mathrm{pK}^t$. Define the **universal time-bounded sampler** $\mathrm{USamp}(1^n,1^t,y)$: pick a uniformly random $r\in\{0,1\}^m$, where $m$ is the number of binary digits of $n$, and let $k$ be the number with the binary digits $r$, so that $k$ is uniform on $\{0,1,\dots,2^m-1\}$ and $n<2^m\le 2n+1$; pick a uniformly random program $p\in\{0,1\}^k$ and, independently, a uniformly random $w\in\{0,1\}^t$; run $U(p,y,w)$ for $t$ steps and, if it has halted by then and printed at least $n$ bits, output the first $n$ of them, otherwise the fixed default string $0^n$. The sampler runs in time $\mathrm{poly}(n,t)$ and uses only fair random bits. For all $n\ge 1$, all $t$ and $k$, all $x\in\{0,1\}^n$ and all $y$ with $\mathrm{pK}^t(x\mid y)\le n$:

$$
\mathrm{pK}^t(x\mid y)\le k\ \Longrightarrow\ \Pr\bigl[\mathrm{USamp}(1^n,1^t,y)=x\bigr]\ \ge\ \frac{1}{3n\cdot 2^{k}}.
$$

Conversely, let $S$ be a probabilistic machine that is given $1^n$ and $y$, but not $t$, and let $P$ be a polynomial with natural-number coefficients. Then there are a number $n_0$ and a polynomial $q$ with natural-number coefficients such that, for all $n\ge n_0$, all $t$, all $T\ge q(n+t)$, all $x\in\{0,1\}^n$ and all $y$: if $S$ outputs $x$ within $P(n+t)$ steps with probability $\delta$, then $\mathrm{USamp}(1^n,1^T,y)$ outputs $x$ with probability at least $\delta/n^4$.

## Proof sketch

Write $\ell=\mathrm{pK}^t(x\mid y)$, so that $\ell\le k$ and $\ell\le n<2^m$. With probability at least $2/3$ the string $w$ is good, i.e. some program of length at most $\ell$ prints $x$ from $(y,w)$ within $t$ steps; for each good $w$ fix one such program $p_w$, whose length may depend on $w$. Given a good $w$, the sampler picks the length $|p_w|$ with probability $2^{-m}\ge 1/(2n)$, and then the uniformly random $p$ equals $p_w$ with probability $2^{-|p_w|}\ge 2^{-k}$. Multiplying gives the bound $\frac23\cdot\frac1{2n}\cdot 2^{-k}=\frac1{3n\cdot 2^k}$.

For the converse let $p$ encode the machine $S$ and the binary digits of $n$, but not the random bits of $S$. This takes $2m+O(1)$ bits, where the constant depends only on $S$. Run with the random string $w$, such a program writes out $1^n$ and simulates $S$ on $1^n$ and $y$, taking the random bits of $S$ from $w$. This is only polynomially slower than $S$, so for a suitable $q$ it outputs $x$ within $T$ steps with probability at least $\delta$ over $w$. For large $n$ the length of $p$ is less than $2^m$, and the sampler picks this $p$ with probability at least $2^{-m}\cdot 2^{-2m-O(1)}\ge n^{-4}$, independently of $w$. So it outputs $x$ with probability at least $\delta/n^4$.

## Depends on

- [Probabilistic time-bounded Kolmogorov complexity pK^t and its conditional form](pkt-probabilistic-time-bounded-kolmogorov-complexity.md)

## Sources

- Shuichi Hirahara, Rahul Ilango, Zhenjian Lu, Mikito Nanashima and Igor C. Oliveira, "A Duality Between One-Way Functions and Average-Case Symmetry of Information", STOC (2023), ECCC TR23-035.
- The range of $k$, the constant $3$, the exponent $4$ and the condition $n\ge n_0$ are derived here.
