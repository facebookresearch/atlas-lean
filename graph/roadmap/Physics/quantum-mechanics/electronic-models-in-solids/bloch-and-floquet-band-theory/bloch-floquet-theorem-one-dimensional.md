# One-dimensional Bloch–Floquet theorem and band criterion

A one-dimensional periodic Schrödinger equation admits a nontrivial bounded solution at energy $E$ if and only if $|\Delta(E)| \le 2$, in which case solutions take the Bloch form $\psi_k(x) = e^{ikx}u_k(x)$ with $a$-periodic $u_k$ and $2\cos(ka) = \Delta(E)$.

**Theorem.** Let $\hbar, m, a > 0$, and consider either an $a$-periodic potential $V \in L^1_{\mathrm{loc}}(\mathbb{R};\mathbb{R})$ or an $a$-periodic real point-interaction problem (such as a Dirac comb) whose solution space at energy $E \in \mathbb{R}$ is two-dimensional and translates across one period $a$ by a unimodular monodromy matrix $M(E) \in \mathrm{SL}(2,\mathbb{R})$ with discriminant $\Delta(E) = \operatorname{tr} M(E)$.

**1. Allowed-band criterion ($|\Delta(E)| < 2$).** There is a unique $k \in (0, \pi/a)$ such that $2\cos(ka) = \Delta(E)$. The eigenvalues of $M(E)$ are $e^{\pm i k a}$, and the two-dimensional solution space is spanned by two linearly independent bounded **Bloch waves**

$$
\psi_{\pm k}(x) = e^{\pm i k x} u_{\pm k}(x), \qquad u_{\pm k}(x + a) = u_{\pm k}(x) \quad (x \in \mathbb{R}),
$$

satisfying the quasi-periodicity condition $\psi_{\pm k}(x + a) = e^{\pm i k a}\psi_{\pm k}(x)$.

**2. Band-edge case ($|\Delta(E)| = 2$).** The monodromy matrix has double eigenvalue $\lambda = \operatorname{sgn}(\Delta(E)) \in \{+1, -1\}$, corresponding to $k = 0$ ($\Delta = 2$) or $k = \pi/a$ ($\Delta = -2$). There is at least one nontrivial bounded solution satisfying $\psi(x + a) = \lambda\psi(x)$; all solutions are bounded if and only if $M(E) = \lambda I_2$.

**3. Forbidden-gap criterion ($|\Delta(E)| > 2$).** The eigenvalues of $M(E)$ are distinct real numbers $\lambda_+, \lambda_-$ with $|\lambda_+| > 1 > |\lambda_-| = |\lambda_+|^{-1}$, and every nontrivial solution is unbounded on $\mathbb{R}$ (growing exponentially in at least one direction $x \to \pm\infty$).

Consequently, the set $\{E \in \mathbb{R} : |\Delta(E)| \le 2\}$ is a union of closed intervals (energy bands) separated by open forbidden gaps where $|\Delta(E)| > 2$.

## Context

Undergraduate-to-graduate foundation of electronic band theory. The crystal momentum $k$ is defined modulo the reciprocal lattice vector $2\pi/a$ and therefore lives in the first Brillouin zone $[-\pi/a, \pi/a]$.

## Depends on

- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](periodic-schrodinger-floquet-monodromy.md)
- [First Brillouin zone](../../../../Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/first-brillouin-zone.md)

## Proof depends on

- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](periodic-schrodinger-floquet-monodromy.md)

## Expansion

The characteristic polynomial of $M(E) \in \mathrm{SL}(2,\mathbb{R})$ is $\lambda^2 - \Delta(E)\lambda + 1 = 0$. Since translation by $a$ preserves the solution space and acts on Cauchy data by $M(E)$, an eigenvector of $M(E)$ with eigenvalue $\lambda = e^{ika}$ yields $\psi(x+a) = e^{ika}\psi(x)$, so $u_k(x) := e^{-ikx}\psi(x)$ is $a$-periodic. For $|\Delta(E)| > 2$, real eigenvalues satisfy $|\lambda_+|>1>|\lambda_-|$, so any nonzero linear combination grows exponentially as $x \to +\infty$ or $x \to -\infty$.

## Sources

- F. Bloch, "Über die Quantenmechanik der Elektronen in Kristallgittern", *Zeitschrift für Physik* 52, 555–600 (1929), [doi.org](https://doi.org/10.1007/BF01339455).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 8, pp. 133–141.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators* (Academic Press, 1978), Theorem XIII.89, pp. 281–285.
