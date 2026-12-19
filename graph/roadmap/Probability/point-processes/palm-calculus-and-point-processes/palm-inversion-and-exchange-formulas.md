# Palm inversion formula and Neveu's exchange formula

Stationary quantities can be recovered from the Palm distribution by averaging over a typical interpoint interval, and Palm expectations of two jointly stationary point processes are linked by Neveu's exchange formula.

**Theorem (Palm inversion and exchange formulas).** Let $(\Omega,\mathcal F,\Pr)$ carry a measurable flow $(\theta_t)_{t\in\mathbb R}$ preserving $\Pr$, and let $N$ be a simple point process on $\mathbb R$ compatible with the flow ($N\circ\theta_t=N(\cdot+t)$), with finite positive intensity $\lambda=\mathbb E N((0,1])$ and with $N(\mathbb R)>0$ almost surely; by stationarity $N$ then has infinitely many points in both directions almost surely. Index its points as $\cdots<T_0\le0<T_1<\cdots$ and let $\Pr^0$ be its Palm probability, $\Pr^0(A)=\lambda^{-1}\mathbb E\sum_{T_n\in(0,1]}\mathbf 1_A\circ\theta_{T_n}$. Then for every measurable $f:\Omega\to[0,\infty]$,

$$\mathbb E[f]=\lambda\,\mathbb E^0\Bigl[\int_0^{T_1}f\circ\theta_t\,dt\Bigr]\qquad(\text{Palm inversion}).$$

If $N'$ is another compatible simple point process with finite positive intensity $\lambda'$, points $T'_n$ and Palm probability $\Pr'^0$, then for every measurable $f\ge0$,

$$\lambda\,\mathbb E^0\Bigl[\sum_{n:\,0\le T'_n<T_1}f\circ\theta_{T'_n}\Bigr]=\lambda'\,\mathbb E'^0[f]\qquad(\text{Neveu's exchange formula}).$$

## Expansion

Introduce stationary marked point processes on a flow and define the Palm probability through the Campbell-Mecke formula. Prove the refined Campbell theorem, from which Palm inversion follows by applying it to the function integrating f over the interval following each point. Derive Neveu's exchange formula by applying the refined Campbell theorem to N' with a function that sums over points of N' in successive intervals of N, using invariance of the probability under the flow.

## Depends on

- [Renewal processes](../renewal-processes/renewal-processes.md)

## Proof depends on

- [Slivnyak's theorem on Palm distributions of Poisson processes](slivnyak-palm-distribution-of-poisson-process.md)
- [Little's law](../../queueing-theory/littles-law/littles-law.md)

## Sources

- F. Baccelli and P. Bremaud, Elements of Queueing Theory: Palm Martingale Calculus and Stochastic Recurrences, 2nd ed., Springer (2003), Chapter 1, Sections 1.2-1.3, <https://doi.org/10.1007/978-3-662-11657-9>.
- J. Neveu, Processus ponctuels, Ecole d'Ete de Probabilites de Saint-Flour VI-1976, Lecture Notes in Mathematics 598, Springer (1977), 249-445, <https://doi.org/10.1007/BFb0097494>.
