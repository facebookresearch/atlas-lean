# Thermodynamic pressure for lattice spin systems

For a finite-spin lattice system with an absolutely summable translation-invariant interaction, the pressure along cubes exists and is independent of the boundary condition.

Let $E$ be a finite spin space, let $\Omega=E^{\mathbb Z^d}$, and fix $\beta>0$. Call an interaction $\Phi$ translation invariant when

$$
\Phi_{\theta_jB}(\omega)=\Phi_B(\theta_{-j}\omega),
$$

where $\theta_jB=B+j$ and $(\theta_j\omega)_i=\omega_{i-j}$; this identity is required for every finite $B\Subset\mathbb Z^d$, every $j\in\mathbb Z^d$, and every $\omega\in\Omega$. Assume that $\Phi$ is absolutely summable and translation invariant. For a finite region $\Lambda\Subset\mathbb Z^d$ and boundary condition $\eta\in\Omega$, write

$$
Z^\eta_{\Lambda;\beta\Phi}
 =\sum_{\omega_\Lambda\in E^\Lambda}
   e^{-\beta H^\Phi_\Lambda(\omega_\Lambda\mid\eta_{\Lambda^c})}.
$$

**Theorem (existence of lattice pressure).** For $B(n)=\{i\in\mathbb Z^d:\lVert i\rVert_\infty\le n\}$, the cube limit

$$
\psi(\Phi)
 =\lim_{n\to\infty}
  \frac1{\beta|B(n)|}\log Z^\eta_{B(n);\beta\Phi}
$$

exists and does not depend on $\eta$.

## Depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): finite-volume Hamiltonians, boundary conditions, and Gibbs specifications

## Proof depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): finite-volume Gibbs kernels and DLR consistency

## Expansion

Expand the proof into source-backed prerequisites for: (1) existence of a translation-invariant Gibbs measure for an absolutely summable translation-invariant interaction, which the book poses only as Exercise 6.22 and therefore needs a source that proves it; (2) existence of the specific entropy, Proposition 6.75; (3) existence of the average energy density, Proposition 6.78; and (4) the boundary-condition comparison and relative-entropy transfer of Lemma 6.80. Then prove the cube-pressure limit and boundary-condition independence as in Theorem 6.79.

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 6, the opening finite-spin extension note on p. 247, Exercise 6.22, Propositions 6.75 and 6.78, Theorem 6.79, Lemma 6.80, and equations (6.96)–(6.101), [public Chapter 6 PDF](https://www.unige.ch/~velenik/smbook/Infinite-Volume_Measures.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
