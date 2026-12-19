# Berman's theorem on maxima of stationary Gaussian sequences

If the covariances of a stationary standard Gaussian sequence satisfy r_n log n -> 0, its normalized maximum has the same Gumbel limit as an independent standard normal sample.

**Theorem (Berman).** Let $(\xi_n)_{n\ge1}$ be a stationary Gaussian sequence with $E\xi_1=0$, $E\xi_1^2=1$ and covariances $r_n=E\xi_1\xi_{n+1}$, and suppose $r_n\log n\to0$ as $n\to\infty$. Let $M_n=\max_{i\le n}\xi_i$,

$$
a_n=(2\log n)^{1/2},\qquad b_n=a_n-\frac{\log\log n+\log(4\pi)}{2a_n}.
$$

Then for every $x\in\mathbb{R}$, $P\big(a_n(M_n-b_n)\le x\big)\to\exp(-e^{-x})$. The same conclusion holds if $\sum_n r_n^2<\infty$.

## Expansion

The proof combines the normal comparison lemma, which bounds $|P(\max\xi_i\le u)-\Phi(u)^n|$ by a sum over pairs of $|r_{j-i}|(1-|r_{j-i}|^2)^{-1/2}\exp(-u^2/(1+|r_{j-i}|))$, with the choice $u_n=x/a_n+b_n$ for which $n(1-\Phi(u_n))\to e^{-x}$. The sum is shown to vanish by splitting small and large lags and using $\sup_{n\ge1}|r_n|<1$ (a consequence of $r_n\to0$ and stationarity). Pages needed: the normal comparison lemma and the Mills-ratio asymptotics of the normal tail.

## Depends on

- [Three types of normalized maxima](../distribution-functions/extreme-value-distributions/gev-types.md)

## Proof depends on

- [Three types of normalized maxima](../distribution-functions/extreme-value-distributions/gev-types.md)
- [A moving cutoff for an IID maximum](../distribution-functions/extreme-value-distributions/maxima-tail-criterion.md)
- [Extremal types theorem for stationary sequences](extremal-types-theorem-for-stationary-sequences.md)

## Sources

- S. M. Berman, Limit theorems for the maximum term in stationary sequences, Annals of Mathematical Statistics 35(2) (1964), 502-516, Gaussian-sequence theorem, <https://doi.org/10.1214/aoms/1177703551>
- M. R. Leadbetter, G. Lindgren and H. Rootzén, Extremes and Related Properties of Random Sequences and Processes, Springer Series in Statistics, Springer (1983), Chapter 4 (Normal Sequences), <https://doi.org/10.1007/978-1-4612-5449-2>
