# One-dimensional run-and-tumble (telegrapher) process

A one-dimensional run-and-tumble particle (Kac–Goldstein telegrapher process) moves at constant speed $v > 0$ whose direction $\sigma_t \in \{-1, +1\}$ reverses at the arrival times of an independent Poisson process of rate $\gamma > 0$.

Fix a speed $v > 0$, a tumble (velocity-reversal) rate $\gamma > 0$, an initial position $x_0 \in \mathbb{R}$, and an initial orientation $\sigma_0 \in \{-1, +1\}$ (either deterministic or random). Let $(N_t)_{t \ge 0}$ be a homogeneous Poisson process of rate $\gamma$ independent of $\sigma_0$. The **telegraph (dichotomous) velocity process** is $\sigma_t = \sigma_0 (-1)^{N_t}$, and the **one-dimensional run-and-tumble process** is the piecewise-linear continuous trajectory

$$
X_t = x_0 + v \int_0^t \sigma_s\,ds \qquad (t \ge 0).
$$

## Remarks

The pair $(X_t, \sigma_t)_{t \ge 0}$ is a piecewise-deterministic Markov process on $\mathbb{R} \times \{-1, +1\}$ with finite propagation speed $|X_t - x_0| \le v t$ for all $t \ge 0$, whereas the position $X_t$ alone is non-Markovian. For any initial orientation $\sigma_0 \in \{-1, +1\}$, the velocity autocorrelation is $\mathbb{E}[\sigma_s \sigma_t] = e^{-2\gamma |t - s|}$ ($s, t \ge 0$), giving mean-square displacement

$$
\mathbb{E}\bigl[(X_t - x_0)^2\bigr] = \frac{v^2}{2\gamma^2}\bigl(2\gamma t - 1 + e^{-2\gamma t}\bigr) \qquad (t \ge 0).
$$

## Depends on

- [Independent Poisson increments of the counting process](../../../point-processes/poisson-processes/has-law-count-increments.md)

## Proof depends on

- [Independent Poisson increments of the counting process](../../../point-processes/poisson-processes/has-law-count-increments.md)

## Sources

- S. Goldstein, *On diffusion by discontinuous movements, and on the telegraph equation*, Quart. J. Mech. Appl. Math. 4(2) (1951), 129–156, [Oxford Academic](https://doi.org/10.1093/qjmam/4.2.129).
- M. Kac, *A stochastic model related to the telegrapher's equation*, Rocky Mountain J. Math. 4(3) (1974), 497–509, [Project Euclid](https://doi.org/10.1216/RMJ-1974-4-3-497).
- K. Malakar, V. Jemseena, A. Kundu, K. Vijay Kumar, S. Sabhapandit, S. N. Majumdar, S. Redner, and A. Dhar, *Steady state, relaxation and first-passage properties of a run-and-tumble particle in one-dimension*, J. Stat. Mech. (2018), 043215, Section 2, [IOP](https://doi.org/10.1088/1742-5468/aab84f).
