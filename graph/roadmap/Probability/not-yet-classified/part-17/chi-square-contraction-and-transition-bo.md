# Chi-square and pointwise decay for a finite reversible chain

Let $P$ be a transition
matrix reversible for a strictly positive probability vector $\pi$, and $L$ its contraction
factor in the mean-zero weighted $L^2$ space. Write $\chi^2(\nu\Vert\pi)=\sum_y\nu(y)^2/\pi(y)-1$.
After $t$ steps, $\chi^2(\nu P^t\Vert\pi)\le L^{2t}\chi^2(\nu\Vert\pi)$ for every initial law
$\nu$. From state $x$, the chi-square bound is $L^{2t}(1-\pi(x))/\pi(x)$, the pointwise error
$|P^t(x,y)/\pi(y)-1|$ is at most $L^t/\sqrt{\pi(x)\pi(y)}$, and total variation is at most
$\tfrac12 L^t\sqrt{(1-\pi(x))/\pi(x)}$. The worst starting-state total variation obeys the same
bound with $\pi(x)$ replaced by $\min_y\pi(y)$.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., [§12.2, (12.8) and the proof of Theorem 12.4, (12.12)–(12.13), pp. 163–164](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=179). The source gives variance contraction and the pointwise bound in the irreducible setting. The chi-square and total-variation forms here use the variational factor without irreducibility.
