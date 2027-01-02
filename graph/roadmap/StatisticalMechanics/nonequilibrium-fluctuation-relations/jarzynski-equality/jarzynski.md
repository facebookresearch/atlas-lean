# Jarzynski equality for the isolated system

For any natural number $d$, let $z=(q,p)$ lie in the phase space $\mathbb R^d\times\mathbb R^d$, and let $H:\mathbb R\times(\mathbb R^d\times\mathbb R^d)\to\mathbb R$. All phase-space integrals use Lebesgue measure. Under the [standing hypotheses](hypotheses.md) ($(\lambda,z)\mapsto H_\lambda(z)$ is $C^2$ on $\mathbb R\times(\mathbb R^d\times\mathbb R^d)$, $\beta>0$, $t_s>0$, $\varphi$ is a flow of the switched Hamiltonian system $\dot z=(\partial_p H_{t/t_s}(z),-\partial_q H_{t/t_s}(z))$ on $[0,t_s]$ with $\varphi_0(z_0)=z_0$ and every time slice $\varphi_t$ surjective for $t\in[0,t_s]$, and $e^{-\beta H_0}$ and $e^{-\beta H_1}$ are integrable), the [partition functions](partition-function.md) $Z_\lambda=\int e^{-\beta H_\lambda(z)}\,dz$ satisfy $Z_0>0$ and $Z_1>0$, and the canonical average of $e^{-\beta W}$, with the [trajectory work](work.md)

$$
W(z_0)=\int_0^{t_s}\frac1{t_s}\,\partial_\lambda H_{t/t_s}(\varphi_t(z_0))\,dt,
$$

satisfies

$$
\int Z_0^{-1} e^{-\beta H_0(z_0)} e^{-\beta W(z_0)}\,dz_0
=\frac{Z_1}{Z_0}=e^{-\beta\Delta F},
$$

where $F_\lambda=-\beta^{-1}\ln Z_\lambda$ for $\lambda\in\{0,1\}$ and $\Delta F=F_1-F_0=-\beta^{-1}\ln Z_1+\beta^{-1}\ln Z_0$.

## Sources

- C. Jarzynski, “Nonequilibrium equality for free energy differences,” *Physical Review Letters* 78 (1997), 2690–2693. In the [author manuscript, arXiv:cond-mat/9610209v1](https://arxiv.org/abs/cond-mat/9610209v1), Eq. (2a) states the equality, Eq. (3) defines the trajectory work, and Eqs. (6)–(8), pp. 4–5, establish the isolated-system case.
