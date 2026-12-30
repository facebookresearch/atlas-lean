# Marked arc maxima of the real OPUC field

Fix $\beta>0$ and use the reversed Szegő polynomials $\Phi_n^*$ and unit circle $\mathbb T$ from the real derivative-measure construction. For integers $k\geq 2$ and $n\geq 3$, put $m_n=\log n-\tfrac34\log\log n$, $J_k=[-2\pi k,0]$, and $\mathcal C_k=C(J_k,\mathbb C)$ with supremum norm $\|\cdot\|_\infty$. For each $1\leq j\leq\lceil n/k\rceil$, let $\theta_j=2\pi jk/n$, the right endpoint of the angular interval $[2\pi(j-1)k/n,2\pi jk/n)$. Use this entire interval even for the last index, evaluating polynomials periodically on the circle. The associated complex profile is

$$
D_{j,n}(u)=\bigl(\Phi_n^*(e^{i(\theta_j+u/n)})\bigr)^2\exp\!\left(-i(n+1)\theta_j-\sqrt{8/\beta}\,m_n\right),\qquad u\in J_k.
$$

The height $w_{j,n}=\log\|D_{j,n}\|_\infty$ is the supremum of $2\log|\Phi_n^*(e^{i\theta})|$ over angles $\theta$ in the arc, minus $\sqrt{8/\beta}\,m_n$. Taking the closure of the half-open angular interval leaves this supremum unchanged. The marked arc process is the finite counting measure

$$
\operatorname{Ex}_{n}^{k}=\sum_{j=1}^{\lceil n/k\rceil}\delta_{(e^{i\theta_j},w_{j,n},D_{j,n})}
$$

on $\mathbb T\times\mathbb R\times\mathcal C_k$, where $\delta_y$ denotes unit point mass at $y$. The profile retains the phase of the squared reversed polynomial, not just its modulus.

## Depends on

- [Dyadic convergence of the real OPUC derivative measures](opuc-real-derivative-measure-convergence.md) (Szegő polynomials and real field)

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the C$\beta$E ensemble*, Forum of Mathematics, Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129), §1.3, (1.13)–(1.17) for the real field and Remark 1.8.
