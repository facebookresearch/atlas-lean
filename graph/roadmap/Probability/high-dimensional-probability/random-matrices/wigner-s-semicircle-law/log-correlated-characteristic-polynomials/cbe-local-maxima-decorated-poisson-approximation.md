# Sequential decorated Poisson approximation of circular beta-ensemble local maxima

Fix $\beta>0$ and the real-part or imaginary-part mode $\sigma\in\{1,i\}$ of the reversed OPUC field $\varphi_n$. Use the arcs, right endpoints $\theta_j$, local decorations $D_j$, and the marked space $\Gamma=[0,2\pi]\times\mathbb R\times E_{k_1}$ of the coarse peak process. Set $m_n=\log n-\tfrac34\log\log n$ for $n\ge3$. The observed local-maximum process is

$$
\widehat W_j=\sup_{\theta\in\widehat I_{j,n}}\varphi_n(\theta)-\sqrt{8/\beta}\,m_n,
\qquad
\operatorname{Ex}_n^{k_1}=\sum_{j\in\mathcal J_{n,k_1}}\delta_{(\theta_j,\widehat W_j,D_j)},
$$

where $\widehat I_{j,n}$ is the half-open arc of (1.13) and $\delta$ is a unit point mass. The supremum can also be taken as a maximum on the closed interval parametrized by $u\in[-2\pi k_1,0]$. Use the same $\mathfrak p_{k_1}$ and suppressed auxiliary scales $k_4,k_5$ as in the coarse peak comparison. Let $\widehat{\mathfrak p}_{k_1}$ be the pushforward of $I(v)\,dv\,\mathfrak p_{k_1}(v,df)$ by the last two coordinates of the coarse-to-peak map $\iota$, using nonzero decorations for finite heights. Conditional on the derivative measure $\mathcal D_\infty$, let $\Pi^{k_1}$ be the Poisson random measure with intensity $\mathcal D_\infty\otimes\widehat{\mathfrak p}_{k_1}$. Define $\Pi^{k_1,\prime}$ and $\Pi^{k_1,\prime\prime}$ by using the wider and narrower densities $I'$ and $I''$ from the conditional approximation, respectively.

For any $b>0$, let $\widehat\Gamma_b=[0,2\pi]\times[-b,b]\times E_{k_1}$. With the point-process coupling distance $\partial_2$ of the conditional approximation,

$$
\limsup_{k_1\to\infty}\ \limsup_{n\to\infty}
\partial_2\!\left(\Pi^{k_1}|_{\widehat\Gamma_b},\operatorname{Ex}_n^{k_1}|_{\widehat\Gamma_b}\right)=0.
$$

The same conclusion holds with $\Pi^{k_1,\prime}$ or $\Pi^{k_1,\prime\prime}$ in place of $\Pi^{k_1}$. The inner upper limit is in $n$ for a fixed window $k_1$, and the comparison processes themselves depend on that window. The displayed limits use the source’s shorthand for the auxiliary scale convention of §1.3: $k_4,k_5$ are independent of $n$, with $k_1$ taken large before $k_4$, then $k_5$. This is not a statement that the decorations converge as $k_1\to\infty$.

## Depends on

- [Conditional Poisson approximation of the circular beta-ensemble coarse peak process](cbe-coarse-peaks-conditional-poisson-approximation.md): arcs, marks, kernels, pushforward, and distance.
- [Dyadic convergence of the circular beta-ensemble derivative measure](cbe-derivative-measure-dyadic-convergence.md)
- [Poisson point process with finite intensity](../../../../point-processes/poisson-point-processes/poisson-point-process.md): on the restricted height window.

## Proof depends on

- [Conditional Poisson approximation of the circular beta-ensemble coarse peak process](cbe-coarse-peaks-conditional-poisson-approximation.md)
- [Dyadic convergence of the circular beta-ensemble derivative measure](cbe-derivative-measure-dyadic-convergence.md)

## Expansion

Link the uniform bound on the mass of the height-restricted mark measure, (1.34) and Lemma 2.24, and the implication from bounded-Lipschitz comparison of intensities to comparison in $\partial_2$, Theorem A.2. The last step replaces the dyadic coarse intensity by the limiting derivative measure.

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm C\beta\mathrm E$ ensemble*, Forum Math. Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129). Equations (1.13)–(1.17) and (1.21)–(1.23), pp. 5–7, define the observed process and comparison intensities. Theorem 1.11, p. 8, equations (1.26)–(1.27), states the sequential restricted approximation; its proof on pp. 11–12 identifies the local height using the maximum in (1.22) over the closed decoration interval. The paragraph after (1.14), p. 5, explicitly does not assert convergence of the local decorations as the window grows.
