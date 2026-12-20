# Mass of the Gaussian continuation density

Take the centered canonical Gaussian model at deterministic times $0<t_1<\cdots<t_K\le1$ and positive finite two-sided boundaries $c_1,\ldots,c_K$. Let $C_0=\Omega$ and $C_j=\bigcap_{i=1}^j\{|Z_i|<c_i\}$. For $1\le k\le K$ let $f_k$ be the Gaussian continuation sub-density of $Z_k$ on $C_{k-1}$. The first-crossing probability at look $k$ is

$$
p_k=\mathbb P(C_{k-1},|Z_k|\ge c_k)=\int_{\{|z|\ge c_k\}}f_k(z)\,dz.
$$

The mass of the sub-density is $\int_{\mathbb R}f_k(z)\,dz=\mathbb P(C_{k-1})=1-\sum_{j<k}p_j$. In particular, the total probability of any crossing is $\sum_{j=1}^K p_j$. The formula uses no separate early acceptance boundary.

## Depends on

- [Canonical joint-normal information-time test statistics](../canonical-joint-normal-information-time-statistics.md)
- [Gaussian recursion for the continuation density](gaussian-continuation-density-recursion.md)

## Proof depends on

- [Gaussian recursion for the continuation density](gaussian-continuation-density-recursion.md)

## Sources

- StataCorp, [*Stata 18 Adaptive Designs: Group Sequential Trials Reference Manual*](https://www.stata.com/manuals18/adapt.pdf), `gsbounds`, “Methods and formulas,” pp. 68–69, (2), the two-sided efficacy-only convention, and the sum of the stagewise probabilities.
- S. Tarima and N. Flournoy, [*Most Powerful Test Sequences with Early Stopping Options*](https://pmc.ncbi.nlm.nih.gov/articles/PMC9122302/), *Metrika* (2022), §2.4.1, (8), for the continuation mass that relates the sub-density and the conditional density.
