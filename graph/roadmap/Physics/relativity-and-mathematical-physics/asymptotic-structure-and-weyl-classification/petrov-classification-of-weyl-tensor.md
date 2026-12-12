# Petrov classification of the Weyl tensor

At each event of a four-dimensional Lorentzian manifold, the Weyl curvature tensor falls into exactly one of six algebraic types, I, II, D, III, N and O. The types can be read either from the Jordan normal form of the Weyl tensor acting on self-dual bivectors, or from the coincidences among the four principal null directions obtained by factorizing the Weyl spinor.

Setting: Let $(M, g)$ be a four-dimensional Lorentzian manifold of signature $(-,+,+,+)$ and $p \in M$. The Weyl tensor is

$$C_{abcd} = R_{abcd} - \left(g_{a[c} R_{d]b} - g_{b[c} R_{d]a}\right) + \frac{1}{3} R\, g_{a[c} g_{d]b},$$

where $R_{abcd}$, $R_{ab}$ and $R$ are the Riemann, Ricci and scalar curvatures. Let $\Lambda_+$ be the three-dimensional complex vector space of self-dual bivectors at $p$ (complex two-forms $F$ with $\star F = -iF$ in a fixed convention), equipped with the complex bilinear form $\langle F, G \rangle = F_{ab} G^{ab}$, and let $Q: \Lambda_+ \to \Lambda_+$ be the linear map $Q(F)_{ab} = \frac{1}{2} C_{ab}{}^{cd} F_{cd}$; it is traceless and symmetric with respect to $\langle \cdot, \cdot \rangle$. A nonzero null vector $k^a$ spans a principal null direction if $k_{[e} C_{a]bc[d} k_{f]} k^b k^c = 0$. In two-spinor language $C_{abcd}$ corresponds to a totally symmetric Weyl spinor $\Psi_{ABCD}$.

**Theorem (Petrov 1954; Penrose 1960).** At each $p \in M$ exactly one of the following holds.

1. Type I: $Q$ is diagonalizable with three distinct eigenvalues.
2. Type D: $Q$ is diagonalizable with eigenvalues $\lambda, \lambda, -2\lambda$ for some $\lambda \ne 0$.
3. Type II: $Q$ is not diagonalizable and has eigenvalues $\lambda, \lambda, -2\lambda$ for some $\lambda \ne 0$.
4. Type III: $Q$ is nilpotent with $Q^2 \ne 0$.
5. Type N: $Q \ne 0$ and $Q^2 = 0$.
6. Type O: $Q = 0$, that is $C_{abcd}(p) = 0$.

Equivalently, if $\Psi_{ABCD} \ne 0$ then $\Psi_{ABCD} = \alpha_{(A} \beta_B \gamma_C \delta_{D)}$ for spinors $\alpha, \beta, \gamma, \delta$ unique up to order and scaling, the null vectors $\alpha^A \bar\alpha^{A'}, \dots, \delta^A \bar\delta^{A'}$ are exactly the principal null directions, and the multiplicity pattern of these four directions is $\{1,1,1,1\}$, $\{2,1,1\}$, $\{2,2\}$, $\{3,1\}$ or $\{4\}$ in types I, II, D, III and N respectively.

## Depends on

- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Ricci tensor](../lorentzian-geometry-and-causal-structure/ricci.md)
- [Celestial sphere and Möbius transformations](../lorentz-spinors-and-celestial-sphere/celestial-sphere-mobius.md)

## Proof depends on

- [Celestial sphere and Möbius transformations](../lorentz-spinors-and-celestial-sphere/celestial-sphere-mobius.md)

## Expansion

1. Define the Weyl tensor and prove its algebraic symmetries: Riemann symmetries, total tracelessness, and the identity $\star C = C \star$ for left and right duals.
2. Define self-dual bivectors, show $\dim_{\mathbb{C}} \Lambda_+ = 3$, and show that $Q$ preserves $\Lambda_+$, is traceless, and is symmetric for $\langle \cdot, \cdot \rangle$; conversely, every such $Q$ determines a unique Weyl tensor.
3. Classify Jordan normal forms of traceless complex-symmetric endomorphisms of a three-dimensional complex quadratic space, using that the orthogonal group $\mathrm{SO}(3, \mathbb{C}) \cong \mathrm{SO}^+(3,1)$ acts by conjugation; obtain exactly the six cases listed.
4. Introduce two-spinors via $\mathrm{SL}(2,\mathbb{C}) \to \mathrm{SO}^+(3,1)$ and show that the Weyl tensor corresponds to a totally symmetric spinor $\Psi_{ABCD}$ and its complex conjugate.
5. Identify null directions with points of $\mathbb{CP}^1$, so that $\Psi_{ABCD} \xi^A \xi^B \xi^C \xi^D$ is a binary quartic; factorize it over $\mathbb{C}$ by the fundamental theorem of algebra to obtain the principal spinors.
6. Prove the Bel criteria relating multiplicity of a root of the quartic to the tensorial conditions on $k^a$.
7. Match multiplicity patterns with Jordan types by computing $Q$ in a tetrad adapted to the principal null directions.

## Sources

- A. Z. Petrov, *Klassifikacya prostranstv opredelyayushchikh polya tyagoteniya*, Uchenye Zapiski Kazanskogo Gosudarstvennogo Universiteta **114** (8), 55–69 (1954); English translation *The classification of spaces defining gravitational fields*, General Relativity and Gravitation **32** (8), 1665–1685 (2000). doi:10.1023/A:1001910908054. The algebraic classification of the Weyl tensor via its action on bivectors.
- R. Penrose, *A spinor approach to general relativity*, Annals of Physics **10** (2), 171–201 (1960). doi:10.1016/0003-4916(60)90021-X. Factorization of the Weyl spinor and the principal null directions.
- H. Stephani, D. Kramer, M. MacCallum, C. Hoenselaers, E. Herlt, *Exact Solutions of Einstein's Field Equations*, 2nd edition, Cambridge University Press (2003). ISBN 0-521-46136-7. Chapter 4 (the Petrov classification).
- G. S. Hall, *Symmetries and Curvature Structure in General Relativity*, World Scientific (2004). ISBN 981-02-1051-5. Sections 7.3 and 7.4 (the Petrov classification and its equivalent formulations).
