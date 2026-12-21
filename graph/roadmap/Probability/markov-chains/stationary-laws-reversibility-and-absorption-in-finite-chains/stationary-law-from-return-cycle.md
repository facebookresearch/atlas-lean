# Stationary law from a return cycle

Let $P$ be an irreducible Markov chain on a nonempty
finite state space. It has a unique stationary probability vector $\pi$ with $\pi(z)>0$ for every
state $z$. Start the chain at any state $y$, let $R_y=\inf\{n\ge1:X_n=y\}$, and let $v_y(z)$
be the expected number of visits to $z$ at times $0\le k\lt R_y$. Then $v_yP=v_y$, $v_y(y)=1$, and
$\sum_z v_y(z)=\mathbb E_y[R_y]\lt \infty$. For each $z$, $\pi(z)=v_y(z)/\mathbb E_y[R_y]$;
in particular $\pi(y)=1/\mathbb E_y[R_y]$.

## Sources

- D. A. Levin and Y. Peres, with E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., [§1.5, Proposition 1.14, Corollary 1.17 and Proposition 1.19, pp. 11–13](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=27).
- R. Durrett, *Probability: Theory and Examples*, 5th ed., [Theorem 5.5.11, p. 306](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=314).
