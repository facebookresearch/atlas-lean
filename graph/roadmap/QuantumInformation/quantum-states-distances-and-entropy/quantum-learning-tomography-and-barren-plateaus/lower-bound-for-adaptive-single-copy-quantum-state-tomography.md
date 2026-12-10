# Lower bound for adaptive single-copy quantum state tomography

Any quantum state tomography algorithm restricted to single-copy measurements, even with arbitrary classical adaptivity between copies, needs $\Omega(d^3 / \varepsilon^2)$ copies to learn a general $d$-dimensional state to trace distance $\varepsilon$, a factor $d$ more than collective measurements.

Let $\rho$ be an unknown density operator on $\mathbb{C}^d$ ($d \ge 2$) of rank at most $r \in \{1, \dots, d\}$, and let $\varepsilon \in (0, 1/4)$. An *incoherent (single-copy adaptive) tomography protocol* performs $n$ sequential POVMs $\mathcal{M}_1, \dots, \mathcal{M}_n$, where $\mathcal{M}_t$ acts on the $t$-th copy of $\rho$ alone and may be chosen adaptively as an arbitrary function of the earlier classical outcomes $x_1, \dots, x_{t-1}$, and outputs an estimate $\hat{\rho}$ with probability at least $2/3$.

(Chen–Huang–Li–Liu–Sellke 2023, Theorem 1.1) Adaptivity provides no asymptotic speedup for full-state tomography of general $d$-dimensional states: every adaptive single-copy protocol learning arbitrary density operators on $\mathbb{C}^d$ to trace distance $\varepsilon \in (0, 1/4)$ with probability at least $2/3$ requires

$$
n = \Omega\!\left(\frac{d^3}{\varepsilon^2}\right)
$$

copies, establishing a $\Theta(d)$ separation between single-copy measurements without quantum memory and collective measurements across copies.

## Proof sketch

Chen–Huang–Li–Liu–Sellke consider a Gaussian-unitary-ensemble prior $\rho_G = \frac{1}{d}(I + c\varepsilon\, G / \sqrt{d})$ over traceless Hermitian perturbations and model an adaptive single-copy protocol as a depth-$n$ decision tree; rather than testing against $I/d$ (which costs only $\Theta(d^{3/2}/\varepsilon^2)$), they track the posterior covariance ("tilt") of $G$ along the decision tree via a martingale potential, proving that each rank-$1$ measurement reduces the posterior trace-distance error by at most $O(\varepsilon^2 / d^3)$ in expectation, so $n = \Omega(d^3 / \varepsilon^2)$ copies are required to localize $\rho_G$ to trace distance $\varepsilon$.

## Depends on

- [Sample-efficient collective quantum state tomography](collective-quantum-state-tomography-sample-complexity.md)
- [Chen-Cotler-Huang-Li: shadow tomography without quantum memory needs many samples](../classical-shadows-and-shadow-tomography/shadow-tomography-without-quantum-memory-lower-bound.md)

## Proof depends on

- [Chen-Cotler-Huang-Li: shadow tomography without quantum memory needs many samples](../classical-shadows-and-shadow-tomography/shadow-tomography-without-quantum-memory-lower-bound.md)

## Sources

- S. Chen, B. Huang, J. Li, A. Liu and M. Sellke, *When does adaptivity help for quantum state learning?*, Proc. 64th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2023), 391–404, Theorem 1.1. <https://doi.org/10.1109/FOCS57990.2023.00029>
