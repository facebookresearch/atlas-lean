# Anshu–Arunachalam–Kuwahara–Soleimanifar: sample-efficient learning of quantum many-body Hamiltonians

Anshu, Arunachalam, Kuwahara and Soleimanifar showed that the coefficients of a geometrically local Hamiltonian in a fixed orthogonal operator basis can be learned from polynomially many copies of its Gibbs state at any fixed positive temperature, using strong convexity of the log-partition function.

**Theorem (Anshu–Arunachalam–Kuwahara–Soleimanifar, 2020/2021).** Fix a lattice dimension $D$, a local dimension $d \ge 2$ and a locality $\kappa$. Let $\Lambda \subset \mathbb{Z}^D$ be a finite lattice with $n$ sites carrying $\mathbb{C}^d$ each, and $H(\mu) = \sum_{\ell=1}^{m} \mu_\ell E_\ell$, where the known operators $E_\ell$ are Hermitian and traceless ($\mathrm{tr}(E_\ell) = 0$ for all $\ell$, ensuring the identity is orthogonal to their entire span), each acts non-trivially on at most $\kappa$ sites forming a connected set of $\Lambda$, $\|E_\ell\| \le 1$, $\mathrm{tr}(E_\ell^2) = d^n$, and $\mathrm{tr}(E_k E_\ell) = 0$ for $k \ne \ell$ (for qubits: distinct non-identity Pauli strings supported on connected sets of at most $\kappa$ sites). The unknown coefficients satisfy $\max_\ell |\mu_\ell| \le 1$; geometric locality gives $m = O(n)$. For every inverse temperature $\beta > 0$, accuracy $\varepsilon > 0$ and failure probability $\delta \in (0, 1)$, there is an algorithm that, given

$$
N = O\Bigl(\frac{e^{O(\beta^{c})}}{\beta^{\tilde c}\, \varepsilon^2} \cdot m^3 \cdot \log\frac{m}{\delta}\Bigr)
$$

copies of $\rho_\beta(\mu) = e^{-\beta H(\mu)}/\mathrm{tr}\, e^{-\beta H(\mu)}$, outputs $\hat\mu$ with $\|\hat\mu - \mu\|_2 \le \varepsilon$ with probability at least $1 - \delta$; here $c, \tilde c \ge 1$ are constants depending only on the geometry ($D$, $\kappa$, $d$). The bound grows both as $\beta \to \infty$ and, through the factor $\beta^{-\tilde c}$, as $\beta \to 0$, where the Gibbs state approaches the maximally mixed state for every $\mu$.

## Expansion

Orthogonality of the traceless terms makes $\mu$ identifiable: $\mu \ne \mu'$ gives $H(\mu) - H(\mu')$ not a multiple of the identity, hence different Gibbs states, and the marginals $\mathrm{tr}(E_\ell \rho_\beta)$ form a sufficient statistic. The coefficients minimize the convex function $\lambda \mapsto \log \mathrm{tr}\, e^{-\beta H(\lambda)} + \beta \sum_\ell \lambda_\ell \,\mathrm{tr}(E_\ell \rho_\beta(\mu))$, whose gradient is $\beta$ times the difference of marginals, estimable from copies. The key result is strong convexity of the log-partition function $\lambda \mapsto \log \mathrm{tr}\, e^{-\beta H(\lambda)}$ on the box $\|\lambda\|_\infty \le 1$, with Hessian bounded below by $e^{-O(\beta^{c})}\beta^{c'}/m$ times the identity for geometric constants $c, c'$ (Theorem 6), proved by lower-bounding the variance of local operators in Gibbs states through quasi-local approximations and Lieb–Robinson bounds. Strong convexity converts gradient estimation errors into parameter errors.

Key unstated prerequisites needed before this node is ready for formalization:

- Gibbs states, the log-partition function and its convexity in the coefficients.
- Variance lower bounds for local operators in Gibbs states of geometrically local Hamiltonians, via quasi-locality and Lieb–Robinson bounds.
- Statistical estimation of local marginals and strong-convexity error propagation.

## Depends on

- [Quantum relative entropy as a classical divergence in the two eigenbases](../quantum-relative-entropy/relative-entropy-eigenbasis-representation.md)

## Proof depends on

- [Quantum relative entropy as a classical divergence in the two eigenbases](../quantum-relative-entropy/relative-entropy-eigenbasis-representation.md)

## Sources

- A. Anshu, S. Arunachalam, T. Kuwahara and M. Soleimanifar, “Sample-efficient learning of interacting quantum systems”, *Nature Physics* 17(8) (2021), 931–935, [doi:10.1038/s41567-021-01232-0](https://doi.org/10.1038/s41567-021-01232-0) (Theorem 2, sample-efficient Hamiltonian learning, for Problem 1 with the canonical representation of Definition 13; Theorem 6 for strong convexity; numbering of the arXiv version [arXiv:2004.07266](https://arxiv.org/abs/2004.07266)).
- A. Anshu, S. Arunachalam, T. Kuwahara and M. Soleimanifar, “Sample-efficient learning of quantum many-body systems”, *2020 IEEE 61st Annual Symposium on Foundations of Computer Science (FOCS)* (2020), 685–691, [doi:10.1109/focs46700.2020.00069](https://doi.org/10.1109/focs46700.2020.00069) (conference version).
