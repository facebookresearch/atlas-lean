# Points of a regular fiber are seen by nearby fibers

Let $\pi$, $\mu$, $(\pi_x)$ and $S$ be as in the lemma on [regular points of a disintegration](regular-points-of-a-disintegration.md), and let $x \in S$. If $B_1, \dots, B_k$ are pairwise disjoint rational semiopen intervals with $\pi_x(B_j) > 0$ for every $j$, then for every $\varepsilon > 0$ there is $A \subseteq S \cap [x - \varepsilon, x + \varepsilon]$ with $\mu(A) > 0$ and $\pi_t(B_j) > 0$ for all $t \in A$ and $j = 1, \dots, k$.

## Depends on

- [Regular points of a disintegration](regular-points-of-a-disintegration.md)

## Proof depends on

- [Regular points of a disintegration](regular-points-of-a-disintegration.md)

## Proof

Let $N_n = [x - \varepsilon_n, x + \varepsilon_n]$ with $\varepsilon_n \downarrow 0$; $\mu(N_n) > 0$ because $x$ is in the support of $\mu$ or, failing that, $S$ can be shrunk by the $\mu$-null set of points outside the support. By the lemma, for each $j$,

$$\mu(\{t \in N_n : |\pi_t(B_j) - \pi_x(B_j)| > \pi_x(B_j)/2\}) \le \frac{2}{\pi_x(B_j)} \int_{N_n} |\pi_t(B_j) - \pi_x(B_j)|\,d\mu(t) = o(\mu(N_n)).$$

So the set of $t \in N_n$ for which some $j$ has $\pi_t(B_j) \le \pi_x(B_j)/2$ has measure $o(\mu(N_n))$, and for large $n$ its complement $A' \subseteq N_n$ has positive measure. Take $A = A' \cap S$, which has the same measure, with $n$ large enough that $\varepsilon_n < \varepsilon$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, Corollary B.3 and its proof (using the two-sided intervals $N_n$).
