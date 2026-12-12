# Explicit number-on-forehead lower bounds for at least log n players

No explicit Boolean function is known to require superlogarithmic number-on-forehead communication when the number $k$ of players is at least $\log_2 n$, where each forehead carries $n$ bits. The open problem asks for such an explicit function.

Fix $k \ge 2$ and $n \ge 1$. In the $k$-player number-on-forehead model the input is $(x_1, \dots, x_k) \in (\{0,1\}^n)^k$ and player $i$ sees every $x_j$ with $j \ne i$. A deterministic protocol has the players write bits on a shared blackboard: the board contents determine which player writes next, the written bit is a function of the board contents and of the inputs that player sees, and the board contents at the end determine the output. Its cost is the largest number of bits written on any input. For $f : (\{0,1\}^n)^k \to \{0,1\}$ let $D_k(f)$ be the least cost of a deterministic protocol computing $f$, and let $R_k(f)$ be the least cost of a public-coin randomized protocol computing $f$ with error at most $1/3$ on every input. A family $(f_n)$ is *explicit* if $f_n(x_1, \dots, x_{k(n)})$ is computable in time polynomial in $n\,k(n)$.

**Problem.** Find an explicit family $f_n : (\{0,1\}^n)^{k(n)} \to \{0,1\}$ with $k(n) \ge \log_2 n$ for all large $n$ such that

$$
\lim_{n \to \infty} \frac{R_{k(n)}(f_n)}{\log_2 n} = \infty .
$$

The deterministic version, with $D_{k(n)}$ in place of $R_{k(n)}$, is also open. Every $f$ satisfies $D_k(f) \le n + 1$: player $2$ writes $x_1$, after which player $1$ knows the whole input and writes $f$. A stronger target, superpolylogarithmic lower bounds for polylogarithmically many players, would give explicit lower bounds for $\mathsf{ACC}^0$ circuits.

## Depends on

None.

## Proof depends on

None.

## What would settle it

An explicit family and a proof that its $k(n)$-player randomized cost, with $k(n) \ge \log_2 n$, grows faster than $\log_2 n$ solves the problem. A proof that every explicit family has such cost $O(\log n)$ would refute the expectation behind it; no such result is known.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Beame, David, Pitassi and Woelfel state that no explicit function is known to satisfy nontrivial lower bounds for $k \ge \log n$ players, and that the best explicit lower bound, due to Babai, Nisan and Szegedy, breaks down once the number of players exceeds a logarithmic function of $n$. They also record the connection, through work of Yao, Beigel and Tarui, and Håstad and Goldmann, between superlogarithmic lower bounds for polylogarithmically many players and explicit $\mathsf{ACC}^0$ lower bounds. Chattopadhyay and Saks show that some block-composed functions have polylogarithmic-cost protocols once $k$ exceeds the logarithm of the forehead length, so the threshold near $\log n$ players is a genuine barrier for those functions.

## Sources

- P. Beame, M. David, T. Pitassi and P. Woelfel, "Separating deterministic from randomized multiparty communication complexity", *Theory of Computing* 6 (2010), [https://doi.org/10.4086/toc.2010.v006a009](https://doi.org/10.4086/toc.2010.v006a009).
- L. Babai, N. Nisan and M. Szegedy, "Multiparty protocols, pseudorandom generators for logspace, and time-space trade-offs", *Journal of Computer and System Sciences* 45 (1992).
- A. Chattopadhyay and M. Saks, "The power of super-logarithmic number of players", ECCC TR14-064, [https://eccc.weizmann.ac.il/report/2014/064/](https://eccc.weizmann.ac.il/report/2014/064/).
- A. K. Chandra, M. L. Furst and R. J. Lipton, "Multi-party protocols", Proceedings of the 15th ACM Symposium on Theory of Computing (1983).
