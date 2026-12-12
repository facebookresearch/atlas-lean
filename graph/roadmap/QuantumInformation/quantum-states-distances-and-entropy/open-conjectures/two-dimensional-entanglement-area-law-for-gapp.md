# Area law for ground states of gapped two-dimensional local Hamiltonians

For gapped nearest-neighbor Hamiltonians on the $L \times L$ square lattice with a unique ground state, is it true that the entanglement entropy of every rectangular region in the ground state is at most a constant times its boundary length, uniformly in $L$? The one-dimensional analogue holds by Hastings' theorem.

Let $d \ge 2$ and $\gamma > 0$. For $L \ge 1$ let $\Lambda_L = \{1, \dots, L\}^2$ with open boundary conditions and let $E_L$ be its set of nearest-neighbor edges. Attach $\mathbb{C}^d$ to each site and consider

$$
H_L = \sum_{e \in E_L} h_e ,
$$

where each $h_e$ is a Hermitian operator acting on the two sites of $e$ with $\lVert h_e \rVert \le 1$. Assume $H_L$ has a unique ground state $\lvert\Omega_L\rangle$ and spectral gap at least $\gamma$ above it. For $A \subseteq \Lambda_L$ let $\rho_A$ be the reduced density operator of $\lvert\Omega_L\rangle\langle\Omega_L\rvert$ on $A$, let $S(\rho_A) = -\operatorname{tr}(\rho_A \log \rho_A)$, and let $\partial A$ be the set of edges of $E_L$ with exactly one endpoint in $A$.

**Conjecture (2D area law).** There is $C = C(d, \gamma) < \infty$ such that for every $L \ge 1$, every $H_L$ as above and every rectangle $A = \{a, \dots, b\} \times \{c, \dots, e\} \subseteq \Lambda_L$,

$$
S(\rho_A) \le C\, |\partial A| .
$$

Boundary cases: if $A = \Lambda_L$ then $\rho_A$ is pure, so $S(\rho_A) = 0 = C\,|\partial A|$; the bound is required uniformly in $L$, which is what separates it from the trivial estimate $S(\rho_A) \le |A| \log d$. Versions for general regions $A$ are also discussed in the literature.

## Depends on

None.

## Proof depends on

None.

## What would settle it

A proof of the bound with $C$ depending only on $d$ and $\gamma$ settles it, as the [one-dimensional area law](../lieb-robinson-bounds-and-area-laws/hastings-1d-area-law-for-gapped-hamiltonians.md) does in one dimension. A sequence of gapped two-dimensional Hamiltonians with a unique ground state whose rectangular regions have $S(\rho_A)/|\partial A| \to \infty$ refutes it. [Exponential clustering of correlations](../lieb-robinson-bounds-and-area-laws/exponential-clustering-of-correlations-in-gapped-systems.md) holds in every dimension but is not known to imply an area law.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Hastings proved the one-dimensional area law for gapped nearest-neighbor chains. In two dimensions, Anshu, Arad and Gosset proved an area law for vertical cuts in locally gapped frustration-free systems; the general frustrated case remains open in the cited versions. As of 2026-12-12, an unrefereed manuscript of September 2026, "A two-dimensional area law from a global spectral gap", claims an area law for unique ground states on finite square-lattice domains under a global spectral gap; no refereed acceptance of it is verified here, so this page does not treat the conjecture as settled.

## Sources

- M. B. Hastings, "An area law for one-dimensional quantum systems", *J. Stat. Mech.: Theory Exp.* (2007); arXiv:0705.2024v4.
- J. Eisert, M. Cramer and M. B. Plenio, "Colloquium: Area laws for the entanglement entropy", *Reviews of Modern Physics* 82 (2010); arXiv:0808.3773v3.
- A. Anshu, I. Arad and D. Gosset, "An area law for 2D frustration-free spin systems", STOC (2022); arXiv:2103.02492v2.
