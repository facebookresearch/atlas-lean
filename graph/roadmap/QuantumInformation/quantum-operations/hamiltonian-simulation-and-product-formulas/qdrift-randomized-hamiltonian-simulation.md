# qDRIFT randomized compiler for Hamiltonian simulation

For a Hamiltonian $H = \sum_{j=1}^L h_j H_j$ ($h_j > 0$, $\|H_j\| \le 1$, $\lambda = \sum_j h_j$), the qDRIFT randomized compiler independently samples $N \ge 1$ gates $e^{-i (\lambda t / N) H_j}$ with probability $h_j / \lambda$, achieving half-diamond-norm error $\frac{1}{2}\|\mathcal{E}^N - \mathcal{U}_t\|_\diamond \le \frac{2\lambda^2 t^2}{N} e^{2\lambda |t| / N}$ independent of the term count $L$.

Let $H = \sum_{j=1}^L h_j H_j$ ($L \ge 1$) on a finite-dimensional complex Hilbert space $\mathcal{H}$ with positive weights $h_j > 0$, Hermitian terms $\|H_j\| \le 1$, and $\ell_1$-norm $\lambda = \sum_{j=1}^L h_j > 0$. For $t \in \mathbb{R}$ and integer $N \ge 1$, set $\tau = \lambda t / N$ and define the single-step *qDRIFT random-compiler channel* $\mathcal{E}(\rho) = \sum_{j=1}^L \frac{h_j}{\lambda} e^{-i \tau H_j} \rho e^{i \tau H_j}$, and let $\mathcal{U}_t(\rho) = e^{-itH}\rho e^{itH}$.

(Campbell 2019, Appendix B, equations (B10)–(B13)) The $N$-step qDRIFT channel $\mathcal{E}^N$ approximates $\mathcal{U}_t$ in half-diamond distance $d_\diamond(\mathcal{A}, \mathcal{B}) = \frac{1}{2}\|\mathcal{A} - \mathcal{B}\|_\diamond$ with error

$$
\frac{1}{2}\bigl\|\mathcal{E}^N - \mathcal{U}_t\bigr\|_\diamond \le \frac{2 \lambda^2 t^2}{N}\, e^{2 \lambda |t| / N} \qquad \Bigl(\text{equivalently }\bigl\|\mathcal{E}^N - \mathcal{U}_t\bigr\|_\diamond \le \frac{4 \lambda^2 t^2}{N}\, e^{2 \lambda |t| / N}\Bigr).
$$

In particular, for any target half-diamond accuracy $\varepsilon \in (0, 1)$ and $N \ge \max(2\lambda|t|,\, 2 e \lambda^2 t^2 / \varepsilon)$, qDRIFT achieves $\frac{1}{2}\|\mathcal{E}^N - \mathcal{U}_t\|_\diamond \le \varepsilon$ using $N = O(\lambda^2 t^2 / \varepsilon)$ elementary exponentials—completely independent of the number of terms $L$ in $H$.

## Proof sketch

Let $\mathcal{L}_j(\rho) = -i[H_j, \rho]$ and $\mathcal{L}(\rho) = -i[H, \rho] = \sum_j h_j \mathcal{L}_j(\rho)$, so $\|\mathcal{L}_j\|_\diamond \le 2\|H_j\| \le 2$ and $\|\mathcal{L}\|_\diamond \le 2\lambda$. Expand both single-step channels in Taylor series: $\mathcal{U}_{t/N} = \mathrm{id} + \frac{t}{N}\mathcal{L} + \sum_{k \ge 2} \frac{(t/N)^k}{k!} \mathcal{L}^k$ and $\mathcal{E} = \sum_j \frac{h_j}{\lambda} e^{\tau \mathcal{L}_j} = \mathrm{id} + \frac{t}{N}\mathcal{L} + \sum_{k \ge 2} \frac{\tau^k}{k!} \sum_j \frac{h_j}{\lambda} \mathcal{L}_j^k$. The $k = 0$ and $k = 1$ terms match identically; each $k \ge 2$ tail has diamond norm at most $\sum_{k \ge 2} \frac{(2\lambda|t|/N)^k}{k!} \le \frac{(2\lambda|t|/N)^2}{2} e^{2\lambda|t|/N} = \frac{2\lambda^2 t^2}{N^2} e^{2\lambda|t|/N}$. Adding the two tails gives $\|\mathcal{E} - \mathcal{U}_{t/N}\|_\diamond \le \frac{4\lambda^2 t^2}{N^2} e^{2\lambda|t|/N}$, so half-diamond distance per step is at most $\frac{2\lambda^2 t^2}{N^2} e^{2\lambda|t|/N}$. Subadditivity of diamond distance across $N$ steps multiplies by $N$ to yield the theorem.

## Depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](hamiltonian-simulation-problem.md)
- [Quantum channel](../quantum-channel.md)

## Proof depends on

- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [Telescoping estimate for differences of powers in a normed ring](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-pow-sub-pow-le.md)

## Sources

- E. Campbell, *Random compiler for fast Hamiltonian simulation*, Phys. Rev. Lett. 123 (2019), 070503; full derivation in arXiv:1811.08017v2, Appendix B, equations (B10)–(B13). <https://doi.org/10.1103/PhysRevLett.123.070503>
