# Stein's method Wasserstein bound for sums of independent variables

Solutions of Stein's equation for Lipschitz test functions have bounded second derivatives, which yields a Wasserstein bound by the sum of third absolute moments for normalized sums of independent variables.

**Theorem (Stein).** Let $Z\sim N(0,1)$. For every Lipschitz $h:\mathbb{R}\to\mathbb{R}$ with Lipschitz constant $\|h'\|_\infty$, the Stein equation

$$
f'(w)-wf(w)=h(w)-Eh(Z),\qquad w\in\mathbb{R},
$$

has a solution $f_h$ with $f_h'$ absolutely continuous, $\|f_h'\|_\infty\le\sqrt{2/\pi}\,\|h'\|_\infty$ and $\|f_h''\|_\infty\le2\|h'\|_\infty$. Consequently, if $X_1,\dots,X_n$ are independent with $EX_i=0$, $E|X_i|^3<\infty$ and $\sum_iEX_i^2=1$, and $W=\sum_iX_i$, then

$$
d_W\big(\mathcal L(W),N(0,1)\big)=\sup_{\|h'\|_\infty\le1}|Eh(W)-Eh(Z)|\le\sum_{i=1}^nE|X_i|^3 .
$$

## Expansion

The solution is $f_h(w)=e^{w^2/2}\int_{-\infty}^w(h(t)-Eh(Z))e^{-t^2/2}dt$, and the derivative bounds follow from Gaussian tail estimates. For the sum, write $W^{(i)}=W-X_i$ and expand $E[Wf(W)]=\sum_iE[X_i(f(W)-f(W^{(i)}))]$ by Taylor's formula with the leave-one-out independence, comparing with $E f'(W)$; the remainder is bounded by $\|f''\|_\infty\sum_iE|X_i|^3/2$ times explicit constants. Pages needed: the Stein solution and its derivative bounds, and the Wasserstein-1 distance as a definition.

## Depends on

- [Berry–Esseen theorem](../../central-limit-theorems/berry-esseen-theorem/berry-esseen-bound/berry-esseen.md)

## Proof depends on

- [Berry–Esseen theorem](../../central-limit-theorems/berry-esseen-theorem/berry-esseen-bound/berry-esseen.md)

## Sources

- C. Stein, A bound for the error in the normal approximation to the distribution of a sum of dependent random variables, Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability, Vol. 2, University of California Press (1972), 583-602, <https://doi.org/10.1525/9780520423671-036>
- L. H. Y. Chen, L. Goldstein and Q.-M. Shao, Normal Approximation by Stein's Method, Probability and Its Applications, Springer (2011), Chapter 4 (L1 Bounds), <https://doi.org/10.1007/978-3-642-15007-4>
