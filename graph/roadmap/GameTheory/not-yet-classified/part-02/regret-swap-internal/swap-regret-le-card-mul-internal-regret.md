# Swap regret is at most $N$ times internal regret

Let $K$ be a nonempty finite set of $N$
actions, $T$ a number of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds
$t < T$ and actions $i \in K$. Then the swap regret is at most $N$ times the internal regret:

$$R_{\mathrm{swap}}^T \le N \cdot R_{\mathrm{in}}^T.$$

## Sources

- derived here, for the comparison of swap and internal regret of A. Blum and Y. Mansour, "From External to Internal Regret", *Journal of Machine Learning Research* 8 (2007), 1307–1324 (read in the published article), Section 2, p. 1311, and of their "Learning, Regret Minimization, and Equilibria", Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007 (numbering of the authors' copy, the version read), Exercise 4.1 (p. 28), which is stated there for probability distributions $p_t$ and losses in $[0, 1]$.
