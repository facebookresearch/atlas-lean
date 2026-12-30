# Clipped split-sample noisy gradient descent for linear regression

Let $d,n,T$ be positive integers with $T\le n$, and let the input be an ordered sample $((y_i,x_i))_{i=1}^n\in(\mathbb R\times\mathbb R^d)^n$. Fix an initial vector $\beta^0\in\mathbb R^d$, a step size $a>0$, radii $B,R,C>0$, and privacy parameters $0<\varepsilon\le 1$ and $0<\delta<1/2$. Here $\Pi_s$ is Euclidean projection onto the closed radius-$s$ ball about the origin, interpreted as projection onto $[-s,s]$ for a scalar argument, and $I_d$ is the $d\times d$ identity. Set $\bar x_i=\Pi_B(x_i)$ and $b=\lfloor n/T\rfloor$. Independently of the input, draw $(I_0,\ldots,I_{T-1})$ uniformly from all ordered $T$-tuples of pairwise disjoint $b$-element subsets of $\{1,\ldots,n\}$; discard unused indices. For $0\le t<T$, draw independently of the block choice and of all other draws a centered Gaussian vector $w_t$ with covariance $32a^2R^2B^2\log(1.25/\delta)I_d/(b^2\varepsilon^2)$, where $\log$ denotes the natural logarithm. The update is

$$
\beta^{t+1}=\Pi_C\left(\beta^t-\frac{a}{b}\sum_{i\in I_t}\Pi_R(\bar x_i^\top\beta^t-y_i)\bar x_i+w_t\right).
$$

The procedure returns $\beta^T$.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. T. Cai, Y. Wang, and L. Zhang, *The cost of privacy: Rates of convergence for parameter estimation with differential privacy*, arXiv:1902.04495v6 (2026), Section 4.2, equation (4.5) and Algorithm 4.1, p. 14; revision of *The cost of privacy: Optimal rates of convergence for parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850, doi:10.1214/21-AOS2058.
