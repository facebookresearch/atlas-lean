# Ground state of the Schrödinger–Newton (Choquard) equation

**Theorem (Lieb 1977).** For each $N > 0$ the Choquard energy $\mathcal{E}(\varphi) = \int |\nabla \varphi|^2 - D(|\varphi|^2, |\varphi|^2)$ has a minimizer among $\varphi \in H^1(\mathbb{R}^3)$ with $\|\varphi\|_2^2 = N$. Exactly one minimizer is symmetric decreasing, and it is strictly positive.

Precise statement. With $D$ the Newtonian interaction energy of [positivity of the Newtonian interaction energy](newtonian-interaction-energy-positive.md), let

$$
\mathcal{E}(\varphi) = \int_{\mathbb{R}^3} |\nabla \varphi|^2\, dx - \iint \frac{|\varphi(x)|^2\, |\varphi(y)|^2}{|x - y|}\, dx\, dy, \qquad e(N) = \inf\{\mathcal{E}(\varphi) : \varphi \in H^1(\mathbb{R}^3),\ \|\varphi\|_2^2 = N\}.
$$

1. For every $N > 0$, $-\infty < e(N) < 0$ and the infimum is attained.
2. Exactly one minimizer $\varphi_N$ is symmetric decreasing (nonnegative, radially symmetric and non-increasing in $|x|$), and $\varphi_N > 0$.
3. $\varphi_N$ solves $-\Delta \varphi - 2\, (|\varphi|^2 * |x|^{-1})\, \varphi = -\lambda \varphi$ for some $\lambda > 0$.
4. Scaling: $\varphi_N(x) = N^2 \varphi_1(N x)$ and $e(N) = N^3 e(1)$.

## Depends on

- [Positivity of the Newtonian interaction energy](newtonian-interaction-energy-positive.md)

## Proof depends on

None.

## Expansion

This node is to be broken down. A good expansion adds pages for the Hardy–Littlewood–Sobolev inequality in three dimensions, the Sobolev inequality on $H^1(\mathbb{R}^3)$, symmetric decreasing rearrangement with the Riesz rearrangement and Pólya–Szegő inequalities, the compact embedding of radial $H^1$ functions used to pass to a limit, the Euler–Lagrange equation of the constrained problem, and Lieb's uniqueness theorem for its positive radial solution. The scaling of the infimum does not require uniqueness; identifying the scaled profile does. A separate question is whether every minimizer must be $e^{i\theta}\varphi_N(\cdot - a)$ for some $\theta \in \mathbb{R}$ and $a \in \mathbb{R}^3$. Answering it requires the equality cases of the strict rearrangement inequalities and of $\int |\nabla |\varphi||^2 \le \int |\nabla \varphi|^2$, which Lenzmann invokes in his Section 1 for the analogous pseudo-relativistic problem.

Relation to Lenzmann's statement: with $\psi = \sqrt 2\, \varphi$, Lenzmann's functional $E(\psi) = \int |\nabla\psi|^2 - \tfrac12 \iint |\psi(x)|^2 |\psi(y)|^2 |x - y|^{-1}$ (his (3.5) with $2m = 1$) equals $2\mathcal{E}(\varphi)$ and $\|\psi\|_2^2 = 2N$, so his problem (3.4) with mass $2N$ is this one. He states that it has a unique symmetric-decreasing minimizer, that its infimum is negative and that the minimizer is strictly positive and solves the Euler–Lagrange equation with $\lambda > 0$ (Proposition 1, Remark 2 and Appendix A, Lemma 9), crediting Lieb. Part 4 is a consequence of homogeneity, not a separate assertion of Proposition 1. The bijection $u(x)\mapsto N^2 u(Nx)$ takes mass $1$ to mass $N$ and multiplies both energy terms by $N^3$. Thus $e(N)=N^3 e(1)$; the rescaled positive symmetric-decreasing minimizer is $\varphi_N$ by item 2.

Existence uses the Hardy–Littlewood–Sobolev and Sobolev inequalities to bound $\mathcal{E}$ below, symmetric decreasing rearrangement (the Riesz rearrangement inequality raises the interaction term and the Pólya–Szegő inequality lowers the kinetic term) to restrict to radial functions, and compactness of radial minimizing sequences. The uniqueness invoked here is for the positive radial profile at the specified mass, not for arbitrary radial solutions. The factor $2$ in part 3 comes from differentiating the quartic term. The Schrödinger–Newton equation $i\hbar\, \partial_t \psi = -\tfrac{\hbar^2}{2m} \Delta \psi - G m^2 (|\psi|^2 * |x|^{-1})\, \psi$ has stationary states $\psi = e^{-iEt/\hbar}\phi$, and after rescaling $x$, $\phi$ and $E$ its ground state is $\varphi_N$. The equation appears in models that couple the Schrödinger equation to Newtonian gravity, among them Penrose's work on gravitational state reduction ([Diósi–Penrose energy](diosi-penrose-gravitational-energy.md)); any role of its stationary states in state reduction is conjectural, while the variational statement above is a theorem.

## Sources

- E. H. Lieb, "Existence and uniqueness of the minimizing solution of Choquard's nonlinear equation", Studies in Applied Mathematics 57 (1977), 93–105. https://doi.org/10.1002/sapm197757293
- V. Moroz and J. Van Schaftingen, "A guide to the Choquard equation", Journal of Fixed Point Theory and Applications 19 (2017), 773–813; arXiv:1606.02158v1, Sections 2.1 and 3.3.5. https://doi.org/10.1007/s11784-016-0373-1
- R. Penrose, "On gravity's role in quantum state reduction", General Relativity and Gravitation 28 (1996), 581–600. https://doi.org/10.1007/BF02105068
- E. Lenzmann, "Uniqueness of ground states for pseudorelativistic Hartree equations", Analysis & PDE 2 (2009), 1–27; arXiv:0801.3976v2, Section 1, Section 3, Proposition 1 and Remark 2, and Appendix A, Lemma 9. https://doi.org/10.2140/apde.2009.2.1
