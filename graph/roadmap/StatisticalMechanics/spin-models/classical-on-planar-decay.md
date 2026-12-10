# Exponential decay for the planar classical O(n) model

**Setting.** Let $n\ge1$ and $L\ge1$ be integers. The two-dimensional discrete torus $\mathbb T_L^2$ of side length $2L$ has vertex set $V(\mathbb T_L^2)=\{-L+1,-L+2,\ldots,L\}^2$, two vertices being adjacent when they are equal in one coordinate and differ by exactly $1$ modulo $2L$ in the other; $\|x-y\|_1$ is the graph distance in $\mathbb T_L^2$. The *spin $O(n)$ model* on $\mathbb T_L^2$ at inverse temperature $\beta\in[0,\infty)$ is the probability measure on configurations $\sigma:V(\mathbb T_L^2)\to\mathbb S^{n-1}$ given by

$$
d\mu_{\mathbb T_L^2,n,\beta}(\sigma)=\frac{1}{Z_{\mathbb T_L^2,n,\beta}}\exp\Big[\beta\sum_{\{u,v\}\in E(\mathbb T_L^2)}\langle\sigma_u,\sigma_v\rangle\Big]\,d\sigma,
$$

where $\langle\cdot,\cdot\rangle$ is the standard inner product of $\mathbb R^n$, $d\sigma$ is the product of the uniform probability measures on $\mathbb S^{n-1}$ and $Z_{\mathbb T_L^2,n,\beta}$ is the normalizing constant. The *correlation* of two vertices $x,y$ is $\rho_{x,y}=\mathbb E\langle\sigma_x,\sigma_y\rangle$, for $\sigma$ drawn from $\mu_{\mathbb T_L^2,n,\beta}$.

The *Polyakov conjecture* asserts that, for every integer $n\ge3$ and every $\beta\in[0,\infty)$, there are constants $C_{n,\beta},c_{n,\beta}>0$, independent of $L$, such that

$$
\rho_{x,y}\le C_{n,\beta}\exp(-c_{n,\beta}\|x-y\|_1)\qquad\text{for all $L$ and all $x,y\in V(\mathbb T_L^2)$.}
$$

## Remarks

Peled and Spinka state the conjecture as follows: "Polyakov [101] predicted in 1975 that the spin $O(n)$ model with $n\geq 3$ should exhibit *exponential* decay of correlations in two dimensions at *any* positive temperature. That is, that there is no phase transition of the Berezinskii–Kosterlitz–Thouless type in the Heisenberg model and in the spin $O(n)$ models with larger $n$. On the torus, this prediction may be stated precisely as $d=2,\;n\geq 3,\;\beta\in[0,\infty)\colon\ \rho_{x,y}\leq C_{n,\beta}\exp(-c_{n,\beta}\|x-y\|_{1})$ for all $x,y\in V(\mathbb{T}_{L}^{2})$", with constants whose value "is always independent of the lattice size $L$", and they add: "Giving a mathematical proof of this statement (or its analog in infinite volume) remains one of the major challenges of the subject. The best known results in this direction are by Kupiainen [84] who performed a $1/n$-expansion as $n$ tends to infinity." (Section 2.2).

Aru, Garban and Sepúlveda, in a refereed article of 2025, write of the case $N\geq3$: "it has been predicted since [Pol75] that this model should exhibit exponential decay of correlations at all inverse temperatures $\beta>0$. This remains unproven and it is considered to be one of the major conjectures in statistical physics ([Sim84])." (Introduction).

At high temperature the decay is known: "All the models exhibit *exponential decay of correlations* at high temperature. Precisely, there exists a $\beta_{0}(d,n)>0$ such that" $\rho_{x,y}\leq C_{d,n,\beta}\exp(-c_{d,n,\beta}\|x-y\|_{1})$ for all $x,y\in V(\mathbb{T}_{L}^{d})$ when $\beta<\beta_{0}(d,n)$ (Section 2.2, (5)). Their high-temperature expansion proves it "when $\beta<\frac{1}{2}\log\left(\frac{2d-1}{2d-2}\right)$", which "gives exponential decay in dimension $d\geq 2$ whenever $\beta\leq 1/4d$" (Section 2.4 and Remark 2.7).

At every temperature there is no long-range order: "The *Mermin–Wagner theorem* [89, 88] asserts that in this case there is no phase with long-range order at any inverse temperature $\beta$", the case being the two-dimensional model with $n\geq 2$; and "Improving on earlier bounds, McBryan and Spencer [86] showed in 1977 that the decay occurs at least at a power-law rate", $\rho_{x,y}\leq C_{n,\beta}\|x-y\|_{1}^{-c_{n,\beta}}$ for $d=2$, $n\geq 2$ and $\beta\in[0,\infty)$ (Section 2.2, (7); proved in Section 2.6, Theorem 2.11).

Ding, Huang and Yang, "Exponential decay for the two-dimensional Heisenberg model" (arXiv, 3 November 2026), state in their abstract: "we prove exponential decay for the spin correlation of the spin $O(\mathsf{N})$ model for $\mathsf{N}\geq3$ at every inverse temperature $\beta>0$. In particular, our work confirms Polyakov's prediction in 1975 on the Heisenberg model, i.e., the case of $\mathsf{N}=3$." The source is an unrefereed preprint.

An OpenAI manuscript, "Exponential decay in two-dimensional classical $O(n)$ models" (23 September 2026), states as its Theorem 1.1 that "For every integer $n\ge3$ and every finite $\beta>0$, there are constants $A=A(n,\beta)<\infty$ and $m=m(n,\beta)>0$ such that, for every finite nearest-neighbor square-lattice subgraph $G$, every strength array $b\in[0,\beta]^E$, and all $x,y\in V$", $0\le\langle\sigma_x\cdot\sigma_y\rangle^{(n)}_{G,b}\le A\exp(-m\|x-y\|_2)$, for the free-boundary laws with edge strengths $b$; its abstract says that this "resolves positively the all-temperature exponential spin-decay conjecture for these models". The source is an unrefereed preprint.

The [finite planar classical O(n) Gibbs law](classical-on-gibbs-law.md) is the free-boundary finite-volume law, with edge strengths, that the manuscript works with.

## Sources

- R. Peled and Y. Spinka, "Lectures on the spin and loop $O(n)$ models", in V. Sidoravicius (ed.), *Sojourns in Probability Theory and Statistical Physics – I*, Springer Proceedings in Mathematics & Statistics, Springer, Singapore (2019), 246–320. <https://doi.org/10.1007/978-981-15-0294-1_10>. The published version of the preprint cited next. Locators and quotations are those of arXiv:1708.00058v3.
- R. Peled and Y. Spinka, "Lectures on the spin and loop $O(n)$ models", arXiv:1708.00058v3 (2019): Section 2.1 (the spin $O(n)$ model and the torus), Section 2.2 (the high-temperature bound (5), the Mermin–Wagner theorem, the power-law bound (7) and Polyakov's conjecture), Section 2.4 (Remark 2.7) and Section 2.6 (Theorem 2.11). <https://arxiv.org/abs/1708.00058v3>
- J. Aru, C. Garban and A. Sepúlveda, "Percolation for 2D classical Heisenberg model and exit sets of vector valued GFF", Communications in Mathematical Physics 406 (2025), article 37, Section 1 (Introduction). <https://doi.org/10.1007/s00220-024-05208-y>
- J. Ding, F. Huang and P. Yang, "Exponential decay for the two-dimensional Heisenberg model", arXiv:2611.04908v1 (2026), abstract. <https://arxiv.org/abs/2611.04908v1>
- OpenAI, "Exponential decay in two-dimensional classical $O(n)$ models", manuscript dated 23 September 2026, abstract and Theorem 1.1. [PDF](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Exponential-decay-in-two-dimensional-classical-On-models-September-23-2026/paper.pdf)
