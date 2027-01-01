# Orthogonality of compensated Poisson multiple integrals

**Theorem (Last and Penrose, §3, equation (3.5)).** Let $\eta$ be a Poisson process on a measurable space $(\mathbb X,\mathcal X)$ with $\sigma$-finite intensity $\lambda$, defined on a probability space with probability measure $\mathbb P$. For $n\ge 1$, the compensated multiple integral $I_n$ starts on product kernels $g=\bigotimes_{i=1}^n g_i$ with each $g_i$ bounded, measurable, and supported on a set of finite $\lambda$-measure. Its prescription there is

$$I_n(g)=\sum_{J\subseteq\{1,\ldots,n\}}(-1)^{n-|J|}\eta^{(|J|)}\left(\bigotimes_{i\in J}g_i\right)\prod_{i\notin J}\lambda(g_i).$$

Here $\lambda(g_i)=\int g_i\,d\lambda$, and $\eta^{(k)}(u)$ integrates a kernel $u$ against the factorial measure of order $k$. This measure is defined on rectangles of disjoint or equal finite-intensity sets by multiplying falling factorials of the counts, one per distinct set, with order its multiplicity. For point configurations it counts ordered selections of $k$ distinct point occurrences, even when their locations coincide. The factor for $J=\varnothing$ and any empty product are both $1$.

The prescription extends linearly and continuously to all real kernels in $L^2(\lambda^{\otimes n})$, with values in $L^2(\mathbb P)$. Set $I_0(c)=c$ for real constants, and take the order-zero inner product to be ordinary multiplication. For kernels $g$ of order $m$ and $h$ of order $n$, with $m,n\ge 0$, let $\widetilde g$ and $\widetilde h$ be their averages over permutations of the arguments (unchanged for constants). Then

$$\mathbb E[I_m(g)I_n(h)]=\begin{cases}0,&m\ne n,\\ n!\langle\widetilde g,\widetilde h\rangle_{L^2(\lambda^{\otimes n})},&m=n.\end{cases}$$

## Depends on

- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)

## Proof depends on

- [Mecke equation](../poisson-point-processes/lintegral-lintegral-mecke.md)

## Sources

- G. Last and M. D. Penrose, Poisson process Fock space representation, chaos expansion and covariance inequalities, Probability Theory and Related Fields 150 (2011), 663–690, §2, equations (2.9)–(2.10); §3, equations (3.1), (3.4)–(3.5) and Lemma 3.1, <https://doi.org/10.1007/s00440-010-0288-5>.
