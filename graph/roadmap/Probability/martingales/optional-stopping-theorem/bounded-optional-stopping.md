# Optional stopping for submartingales at a bounded stopping time

Let $(X_n)_{n \ge 0}$ be a real-valued submartingale on a probability space, with respect to a filtration $(\mathcal F_n)_{n \ge 0}$, and let
$N$ be a stopping time, a random variable with values in $\{0, 1, 2, \dots\} \cup \{\infty\}$ such that
$\{N = n\} \in \mathcal F_n$ for every $n$. If $P(N \le k) = 1$ for some integer $k \ge 0$, then
$X_N = X_{N(\omega)}(\omega)$, which is defined almost surely, is integrable, and

$$E X_0 \le E X_N \le E X_k.$$

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed., §4.4, Theorem 4.4.1, p. 235, with the definition of a stopping time in Section 4.2 (numbering of the author's January 2019 PDF).
