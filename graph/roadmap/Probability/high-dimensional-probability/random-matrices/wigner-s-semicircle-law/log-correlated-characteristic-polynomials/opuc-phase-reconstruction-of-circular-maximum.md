# Phase reconstruction of the circular characteristic-polynomial maximum

Fix $\beta>0$, integers $k\geq 2$ and $n\geq 3$, and a complex number $\alpha$ of modulus one. Use the reversed-polynomial profiles $D_{j,n}$ on $J_k=[-2\pi k,0]$ and the centering $m_n$ from the marked arc process. For a continuous complex function $f$ on $J_k$ and $a\in\mathbb R$, define its phase-corrected height by

$$
H_{k,a}(f;\alpha)=\tfrac12\log\!\left(2\max_{u\in J_k}\left(|f(u)|-\operatorname{Re}(\overline\alpha e^{-iau}f(u))\right)\right).
$$

The expression inside the logarithm is nonnegative; use $\log 0=-\infty$. Define $P_{n+1}(z)=\Phi_n^*(z)-\alpha z\Phi_n(z)$, where $\Phi_n$ and $\Phi_n^*$ are the Szegő polynomials and $z\in\mathbb C$. In the circular ensemble representation, $\alpha$ is uniform on the unit circle and independent of the Verblunsky coefficients. The identity itself holds for every choice of $\alpha$ as above:

$$
\max_{|z|=1}\log|P_{n+1}(z)|-\sqrt{2/\beta}\,m_n=\max_{1\leq j\leq\lceil n/k\rceil}H_{k,1+1/n}(D_{j,n};\alpha).
$$

For all $f$ and $a$ as above, $H_{k,a}(f;\alpha)\leq\tfrac12\log\|f\|_\infty+\log 2$, where $\|f\|_\infty$ is the supremum norm on $J_k$, with the same convention when $f=0$.

## Depends on

- [Marked arc maxima of the real OPUC field](opuc-marked-arc-maxima.md)

## Proof depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md) (reversal of the Szegő polynomials and the terminal unit-circle phase)

## Proof

On the circle $\Phi_n(z)=z^n\overline{\Phi_n^*(z)}$. Expanding the squared modulus of $P_{n+1}(z)$ at $z=e^{i(\theta_j+u/n)}$ and multiplying by $e^{-\sqrt{8/\beta}m_n}$ gives $2(|D_{j,n}(u)|-\operatorname{Re}(\overline\alpha e^{-iu(1+1/n)}D_{j,n}(u)))$. The closed arcs cover the circle. The upper bound follows from $|\operatorname{Re}(\overline\alpha e^{-iau}f(u))|\leq |f(u)|$.

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the C$\beta$E ensemble*, Forum of Mathematics, Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129), (1.7), (1.14), Remark 1.8, and (1.28)–(1.29) in the proof of Theorem 1.1.
