# Thinning with a position-dependent retention probability

Let $\tilde\mu$ be a finite measure on a measurable space $E$, let $\rho : E \to [0, 1]$ be measurable, and let $\mu = \rho\,\tilde\mu$ be the measure $\mu(A) = \int_A \rho\, d\tilde\mu$. Let $\tilde T_1, \dots, \tilde T_{\tilde N}$ be the points of a [Poisson point process](poisson-point-process.md) with intensity $\tilde\mu$, and keep each point $\tilde T_i$ independently, given the points, with probability $\rho(\tilde T_i)$.

**Theorem.** The kept points form a Poisson point process with intensity $\mu$: for pairwise disjoint measurable $A_1, \dots, A_m \subseteq E$, the numbers of kept points in $A_1, \dots, A_m$ are independent and Poisson distributed with means $\mu(A_1), \dots, \mu(A_m)$.

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge University Press, 2017, [authors' version of 21 August 2017](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf): Definition 3.1 (Poisson process), Proposition 3.5 (mixed binomial construction), Definition 5.3 ($K$-marking), Proposition 5.5 and Theorem 5.6 (marking and its intensity), Definition 5.7 ($p$-thinning) and Corollary 5.9 (thinning theorem); §5.3 gives the thinned intensity $p\,\lambda$. Locators refer to the authors' version.
