# A compound Poisson process is a Lévy process

Let $(N_t)_{t\ge0}$ be a Poisson process of intensity $\lambda>0$ and let $H_1,H_2,\dots$ be independent $\mathbb R^d$-valued random variables with common law $\mu$, independent of $N$. The **compound Poisson process** with intensity $\lambda$ and jump law $\mu$ is

$$
C_t=H_1+\dots+H_{N_t},\qquad C_0=0 .
$$

Then $(C_t)_{t\ge0}$ is an $\mathbb R^d$-valued Lévy process with characteristic exponent

$$
\psi(\xi)=\lambda\int_{y\ne0}\bigl(1-e^{i\,y\cdot\xi}\bigr)\,\mu(dy),\qquad \xi\in\mathbb R^d,
$$

and $(N_t)_{t\ge0}$ is itself such a process, the case $d=1$ and $\mu=\delta_1$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)

## Proof depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md), whose jump times carry the Riemann–Stieltjes integral $\int_0^\infty\mathbf 1_{(a,b]}(t)\,dC_t=C_b-C_a$ and the Campbell formula that evaluates its exponential moment.

## Sources

- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/pdf/1603.00251v2), course notes of 2016, read 13 December 2026. Theorem 3.4, which states exactly the above, with the characteristic exponent (3.4), and its proof by the Campbell formula (3.3).
