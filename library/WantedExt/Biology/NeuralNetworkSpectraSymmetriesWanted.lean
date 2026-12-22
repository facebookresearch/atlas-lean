/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Neural network spectra and symmetries

Nine statements to prove, covering four groups of results of mathematical neuroscience:

1. **Rajan–Abbott spectra of Dale's-law synaptic matrices.** An identity between the
   characteristic polynomials of a matrix whose rows sum to zero and of its sum with a matrix of
   constant columns; the circular law, and the absence of outliers under a fourth moment, for an
   iid matrix with centered rows plus balanced column means; and the limiting eigenvalue law of
   the two-population column variance profile, a radially symmetric density on the disk of
   radius $\sqrt{\alpha \sigma_E^2 + (1 - \alpha) \sigma_I^2}$.
2. **Bressloff–Cowan–Golubitsky V1 hallucination planforms.** Equivariance of the
   orientation-selective neural field under the shift-twist action of the Euclidean group
   $E(2)$, the axial planforms (rolls and squares) of the square-lattice action on
   $\mathbb{C}^2$, and the branching of both planforms.
3. **Ermentrout–Kopell phase locking in chains of oscillators.** For a nearest-neighbor chain
   with odd coupling, the partial-sum criterion for $1{:}1$ phase locking, the critical linear
   frequency gradient, and the stability of the locked state for sine coupling.
4. **The H/K theorem.** The pairs $K \subseteq H$ of spatial and spatio-temporal symmetry groups
   of periodic solutions of systems equivariant under a finite group acting linearly on
   $\mathbb{R}^n$, which Buono and Golubitsky apply to the gaits of central pattern generator
   networks.

## References

Locators are those of the version read. A work marked (not read; unverified) is credited only as a
read work states or cites it.

- A. Brauer, *Limits for the characteristic roots of a matrix IV: applications to stochastic
  matrices*, Duke Math. J. 19 (1952), 75–91 (not read; unverified).
- B. Cantó, R. Cantó and S. Kostova, *Stabilization of positive linear discrete-time systems by
  using a Brauer's theorem*, Sci. World J. 2014 (2014), Article ID 856356, Section 2, Theorem 1.
- K. Rajan and L. F. Abbott, *Eigenvalue spectra of random matrices for neural networks*, Phys. Rev.
  Lett. 97 (2006), 188104, pp. 188104-1 to 188104-4, read in the published version.
- T. Tao, *Outliers in the spectrum of iid matrices with bounded rank perturbations*, Probab. Theory
  Related Fields 155 (2013), 231–263, read as arXiv:1012.4818v6, Definitions 1.1–1.2 and Section 1.1
  (Theorem 1.13, the identity after it and Corollary 1.14).
- N. Cook, W. Hachem, J. Najim and D. Renfrew, *Non-Hermitian random matrices with a variance
  profile (I): deterministic equivalents and limiting ESDs*, Electron. J. Probab. 23 (2018), read as
  arXiv:1612.04428v2, Section 1 (p. 4), Assumptions A0–A2 (pp. 7–8), Proposition 2.5 (p. 11),
  Theorem 3.1 (p. 18) and Remark 3.1 with Eq. (3.1) (p. 19).
- P. C. Bressloff, J. D. Cowan, M. Golubitsky, P. J. Thomas and M. C. Wiener, *Geometric visual
  hallucinations, Euclidean symmetry and the functional architecture of striate cortex*, Philos.
  Trans. R. Soc. Lond. B 356 (2001), 299–330, read in the authors' version posted on the third
  author's reprint page, whose section, equation, table and appendix numbers are cited:
  Sections 2.1–2.3, 4.1–4.2 and Appendix A.2.
- G. B. Ermentrout and J. D. Cowan, *A mathematical theory of visual hallucination patterns*, Biol.
  Cybernet. 34 (1979), 137–150, Section 3, Eqs. (3.1)–(3.2).
- G. Cicogna, *Symmetry breakdown from bifurcation*, Lett. Nuovo Cimento 31 (1981), 600–602 (not
  read; unverified).
- M. Golubitsky, I. Stewart and D. G. Schaeffer, *Singularities and Groups in Bifurcation Theory*,
  Vol. II, Springer, 1988 (not read; unverified).
- A. H. Cohen, P. J. Holmes and R. H. Rand, *The nature of the coupling between segmental
  oscillators of the lamprey spinal generator for locomotion: a mathematical model*, J. Math. Biol.
  13 (1982), 345–369 (not read; unverified).
- G. B. Ermentrout and N. Kopell, *Frequency plateaus in a chain of weakly coupled oscillators, I*,
  SIAM J. Math. Anal. 15 (1984), 215–237, Sections 1 and 3 and the Appendix (pp. 215–224 and 234),
  read in the published version.
- P.-L. Buono and M. Golubitsky, *Models of central pattern generators for quadruped locomotion.
  I. Primary gaits*, J. Math. Biol. 42 (2001), 291–326, Section 2.1 and Appendix A (pp. 297–298 and
  321–322), read in the published version.
- N. Filipski and M. Golubitsky, *The abelian Hopf H mod K theorem*, SIAM J. Appl. Dyn. Syst. 9
  (2010), 283–291, Section 2 (pp. 284–285), read in the published version.
- M. Golubitsky and I. Stewart, *Symmetry methods in mathematical biology*, São Paulo J. Math. Sci.
  9 (2015), 1–36, Sections 3.5–3.6 (pp. 12 and 15), read in the published version.
- M. Golubitsky and I. Stewart, *The Symmetry Perspective*, Progress in Mathematics 200, Birkhäuser,
  2002 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace WantedExt.Biology.NeuralNetworkSpectraSymmetriesWanted

/-! ## Rajan–Abbott spectra of Dale's-law synaptic matrices -/

/-- **Rajan–Abbott row-sum identity, as a statement to prove.**

Let $N \ge 0$, let $Y$ be a real $N \times N$ matrix each of whose rows sums to zero, let
$m = (m_0, \dots, m_{N-1})$ be a real vector, and let $M$ be the real $N \times N$ matrix with
entries $M_{ij} = m_j$ for $0 \le i, j \le N - 1$. For a real square matrix $A$ let
$\chi_A(x) = \det(x I - A)$ be its characteristic polynomial, a polynomial with real
coefficients, and put $s = \sum_{j=0}^{N-1} m_j$. Then:

1. $x \, \chi_{Y+M}(x) = (x - s) \, \chi_Y(x)$ as polynomials in $x$;
2. if $s = 0$, then $\chi_{Y+M} = \chi_Y$;
3. for every integer $k$ with $0 \le k \le N$ and all real $\mu_E$ and $\mu_I$, the vector
   $d = (d_0, \dots, d_{N-1})$ with $d_j = \mu_E$ for $j < k$ and $d_j = -\mu_I$ for $j \ge k$
   satisfies $\sum_{j=0}^{N-1} d_j = k \mu_E - (N - k) \mu_I$.

Source: K. Rajan and L. F. Abbott, *Eigenvalue spectra of random matrices for neural networks*,
Phys. Rev. Lett. 97 (2006), 188104, read in the published version. On p. 188104-2 they require each
row of their matrix $J$ to sum to zero (their Eq. (2)) and add the matrix $M$ whose rows all equal
$N^{-1/2}$ times a vector with $fN$ entries $\mu_E$ and $(1 - f) N$ entries $\mu_I$ (their $\mu_I$
is the negative of the one here). They compute the eigenvalue of the all-ones vector under $M$,
which is $N^{-1/2}$ times the sum of clause 3 with $k = fN$, and show that when this value is zero
the matrices $J$ and $J + M$ have the same eigenvalues. On p. 188104-4 they state that, for their
matrices, when the value is not zero the eigenvalues of $J + M$ are those of $J$ except that the
eigenvalue at zero moves to that value.

Source: A. Brauer, *Limits for the characteristic roots of a matrix IV: applications to stochastic
matrices*, Duke Math. J. 19 (1952), 75–91 (not read; unverified), in the form stated by B. Cantó,
R. Cantó and S. Kostova, *Stabilization of positive linear discrete-time systems by using a Brauer's
theorem*, Sci. World J. 2014 (2014), Article ID 856356, Section 2, Theorem 1: if $v$ is an
eigenvector of an $n \times n$ matrix $A$ for an eigenvalue $\lambda$ and $q$ is any vector of
length $n$, then the eigenvalues of $A + v q^{T}$ are those of $A$ with $\lambda$ replaced by
$\lambda + q^{T} v$. With $A = Y$, $v = (1, \dots, 1)$, $\lambda = 0$ and $q = m$ this is clause 1,
read through the roots of both sides counted with multiplicity.

Source: T. Tao, *Outliers in the spectrum of iid matrices with bounded rank perturbations*, Probab.
Theory Related Fields 155 (2013), 231–263, read as arXiv:1012.4818v6, Section 1.1. With $P_n$ the
orthogonal projection onto the vectors whose entries sum to zero and
$\varphi_n = n^{-1/2}(1, \dots, 1)$, the identity displayed between Theorem 1.13 and Corollary 1.14,
whose derivation uses only a determinant identity and the orthogonality of $\psi_n$ to $\varphi_n$,
gives $n^{-1/2} X_n P_n$ and $n^{-1/2} X_n P_n + \varphi_n \psi_n^*$ the same characteristic
polynomial. Clause 2 is this identity for matrices of this form: $Y P_N = Y$, so
$Y = N^{-1/2} X_N P_N$ with $X_N = \sqrt N \, Y$, and $M = \varphi_N \psi_N^{T}$ with
$\psi_N = \sqrt N \, m$, which is orthogonal to $\varphi_N$ exactly when $s = 0$.

Clause 1 is credited to Rajan and Abbott and to Brauer's theorem in the form of Cantó, Cantó and
Kostova; clause 2 to the identity of Tao and to Rajan and Abbott; clause 3, the sum of the
Dale's-law column means, to Rajan and Abbott.
-/
theorem_wanted charpoly_add_columnMean_of_rowSum_eq_zero {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Y.mulVec (fun _ => (1 : ℝ)) = 0) (m : Fin N → ℝ) :
    Polynomial.X * (Y + Matrix.of fun _ j => m j).charpoly =
        (Polynomial.X - Polynomial.C (∑ j, m j)) * Y.charpoly ∧
      ((∑ j, m j) = 0 → (Y + Matrix.of fun _ j => m j).charpoly = Y.charpoly) ∧
      ∀ k : ℕ, k ≤ N → ∀ μE μI : ℝ,
        let d : Fin N → ℝ := fun j => if (j : ℕ) < k then μE else -μI
        ∑ j : Fin N, d j = (k : ℝ) * μE - ((N : ℝ) - k) * μI

/-- **No outliers for row-centered random matrices with balanced column means, as a statement
to prove.**

Let $X_{ij}$, for $i, j \in \{0, 1, 2, \dots\}$, be mutually independent, identically
distributed real random variables on a probability space $(\Omega, P)$ with
$\mathbb{E} X_{00} = 0$ and $\mathbb{E} X_{00}^2 = 1$, and let $m_{n,j}$, for
$n, j \in \{0, 1, 2, \dots\}$, be real numbers with $\sum_{j=0}^{n-1} m_{n,j} = 0$ for every
$n$. For each $n$ and each $\omega \in \Omega$ let $A_n(\omega)$ be the real $n \times n$ matrix
with entries
$$A_n(\omega)_{ij} = \frac{1}{\sqrt n} \Bigl( X_{ij}(\omega)
  - \frac1n \sum_{l=0}^{n-1} X_{il}(\omega) \Bigr) + m_{n,j}, \qquad 0 \le i, j \le n - 1.$$
The eigenvalues of a real $n \times n$ matrix $A$ are the complex roots of its characteristic
polynomial $\det(x I - A)$, counted with multiplicity, and for $F : \mathbb{C} \to \mathbb{R}$
put $E_A(F) = \frac1n \sum_\lambda F(\lambda)$, the sum running over these eigenvalues, and
$C(F) = \frac1\pi \int_{|z| \le 1} F(z) \, dz$, an integral against Lebesgue measure on
$\mathbb{C} = \mathbb{R}^2$. Then:

1. for every continuous, compactly supported $F : \mathbb{C} \to \mathbb{R}$ and $P$-almost
   every $\omega$, $E_{A_n(\omega)}(F) \to C(F)$ as $n \to \infty$;
2. if moreover $\mathbb{E} X_{00}^4 < \infty$, then for every $\varepsilon > 0$ and $P$-almost
   every $\omega$ there is an $n_0$ such that for every $n \ge n_0$ every eigenvalue $\lambda$
   of $A_n(\omega)$ satisfies $|\lambda| \le 1 + \varepsilon$ and some eigenvalue $\lambda$ of
   $A_n(\omega)$ satisfies $|\lambda| \ge 1 - \varepsilon$.

Source: T. Tao, *Outliers in the spectrum of iid matrices with bounded rank perturbations*, Probab.
Theory Related Fields 155 (2013), 231–263, read as arXiv:1012.4818v6. Definition 1.1 takes iid
matrices from one infinite array of independent, identically distributed entries of mean zero and
variance one, and Definition 1.2 defines almost sure convergence of empirical spectral distributions
through smooth compactly supported test functions. In Section 1.1, Corollary 1.14 gives, for
$n^{-1/2} X_n P_n + \varphi_n \psi_n^*$ with $P_n$ the orthogonal projection onto the vectors with
zero sum and $\psi_n$ orthogonal to $\varphi_n = n^{-1/2}(1, \dots, 1)$, almost sure convergence to
the uniform probability measure on the unit disk and spectral radius $1 + o(1)$ almost surely. The
matrix $A_n(\omega)$ has this form with $\psi_n = \sqrt n \, (m_{n,0}, \dots, m_{n,n-1})$,
orthogonal to $\varphi_n$ because the $m_{n,j}$ sum to zero. Clause 1 uses continuous rather than
smooth test functions; it follows from the smooth case by uniform approximation, since each $E_A$ is
an average over $n$ values. The corollary needs no fourth moment, so clause 2 is weaker than it.

Source: K. Rajan and L. F. Abbott, *Eigenvalue spectra of random matrices for neural networks*,
Phys. Rev. Lett. 97 (2006), 188104, read in the published version: a random matrix whose rows are
made to sum to zero by subtracting the same amount from every entry of a row, plus balanced column
means taking two values, is their model (pp. 188104-1 and 188104-2), and their Fig. 1(b) shows
numerically that its eigenvalues stay inside the unit circle. Tao notes after Corollary 1.14 that
they had obtained these results for Gaussian entries.
-/
theorem_wanted esd_rowCenteredPlusMean_tendsto_circular
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → ℕ → Ω → ℝ) (hindep : iIndepFun (fun p : ℕ × ℕ => X p.1 p.2) P)
    (hident : ∀ i j, IdentDistrib (X i j) (X 0 0) P P)
    (hmean : ∫ ω, X 0 0 ω ∂P = 0) (hvar : ∫ ω, X 0 0 ω ^ 2 ∂P = 1)
    (m : ℕ → ℕ → ℝ) (hbal : ∀ n, ∑ j ∈ Finset.range n, m n j = 0) :
    let eig : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → Multiset ℂ := fun _ A =>
      (A.map (fun x : ℝ => (x : ℂ))).charpoly.roots
    let esd : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → (ℂ → ℝ) → ℝ := fun n A F =>
      (n : ℝ)⁻¹ * ((eig n A).map F).sum
    let circ : (ℂ → ℝ) → ℝ := fun F => Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, F z
    let A : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℝ := fun n ω =>
      Matrix.of fun i j => (X i j ω - (n : ℝ)⁻¹ * ∑ l : Fin n, X i l ω) / Real.sqrt n + m n j
    (∀ F : ℂ → ℝ, Continuous F → HasCompactSupport F →
      ∀ᵐ ω ∂P, Tendsto (fun n => esd n (A n ω) F) atTop (𝓝 (circ F))) ∧
    (Integrable (fun ω => X 0 0 ω ^ 4) P →
      ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        (∀ z ∈ eig n (A n ω), ‖z‖ ≤ 1 + ε) ∧ ∃ z ∈ eig n (A n ω), 1 - ε ≤ ‖z‖)

/-- **Rajan–Abbott spectrum of the Dale's-law column variance profile, as a statement to
prove.**

Let $\sigma_E > 0$ and $\sigma_I > 0$, put $a = \sigma_E^2$ and $b = \sigma_I^2$, and for real
$\alpha$ put $\rho_\alpha = \alpha a + (1 - \alpha) b$ and $c_\alpha = 2 \rho_\alpha - (a + b)$.
Writing $\sqrt t$ for the nonnegative square root of $t \ge 0$ and $\sqrt t = 0$ for $t < 0$,
define for real $s$ and $r$
$$u_\alpha(s) = \frac{a b - s^2 (a + b)
  + \sqrt{s^4 (a - b)^2 + 2 s^2 a b \, c_\alpha + a^2 b^2}}{2 a b},$$
$$\varphi_\alpha(r) = \frac{1}{2 \pi a b} \Bigl( (a + b)
  - \frac{r^2 (a - b)^2 + a b \, c_\alpha}{\sqrt{r^4 (a - b)^2 + 2 r^2 a b \, c_\alpha
  + a^2 b^2}} \Bigr),$$
and let $\nu_\alpha$ be the measure on $\mathbb{C}$ whose density with respect to Lebesgue
measure is $\max(\varphi_\alpha(|z|), 0)$ at points $z$ with $|z|^2 < \rho_\alpha$ and $0$
elsewhere. Let $X_{ij}$, for $i, j \in \{0, 1, 2, \dots\}$, be mutually independent, identically
distributed real random variables on a probability space $(\Omega, P)$ with
$\mathbb{E} X_{00} = 0$, $\mathbb{E} X_{00}^2 = 1$ and $\mathbb{E} |X_{00}|^{4 + \eta} < \infty$
for some $\eta > 0$, and let $k_n$, for $n = 0, 1, 2, \dots$, be integers with
$0 \le k_n \le n$. For each $n$ and each $\omega \in \Omega$ let $Y_n(\omega)$ be the real
$n \times n$ matrix with entries $Y_n(\omega)_{ij} = \tau_{n,j} X_{ij}(\omega) / \sqrt n$ for
$0 \le i, j \le n - 1$, where $\tau_{n,j} = \sigma_E$ for $j < k_n$ and $\tau_{n,j} = \sigma_I$
for $j \ge k_n$. For a real $n \times n$ matrix $A$ and $F : \mathbb{C} \to \mathbb{R}$ put
$E_A(F) = \frac1n \sum_\lambda F(\lambda)$, the sum running over the complex roots $\lambda$ of
the characteristic polynomial $\det(x I - A)$, counted with multiplicity. Then:

1. for every $\alpha \in [0, 1]$, $\nu_\alpha$ is a probability measure, and every $s > 0$ with
   $s^2 < \rho_\alpha$ satisfies $\nu_\alpha(\{z : |z| \le s\}) = 1 - u_\alpha(s)$,
   $0 < u_\alpha(s) < 1$ and
   $$\frac{\alpha a}{s^2 + a \, u_\alpha(s)} + \frac{(1 - \alpha) b}{s^2 + b \, u_\alpha(s)}
     = 1;$$
2. for every $\alpha \in (0, 1)$, if $\sigma_E \ne \sigma_I$ then
   $1 / (\pi \rho_\alpha) < \varphi_\alpha(0)$;
3. for every continuous, compactly supported $F : \mathbb{C} \to \mathbb{R}$ and every
   $\delta > 0$, the probability that
   $\bigl| E_{Y_n(\omega)}(F) - \int F \, d\nu_{k_n / n} \bigr| > \delta$ tends to $0$ as
   $n \to \infty$.

Source: N. Cook, W. Hachem, J. Najim and D. Renfrew, *Non-Hermitian random matrices with a variance
profile (I): deterministic equivalents and limiting ESDs*, Electron. J. Probab. 23 (2018), read as
arXiv:1612.04428v2. Section 1 (p. 4) writes $Y_n \sim \mu_n$ in probability when
$\int f \, d\mu^Y_n - \int f \, d\mu_n$ tends to zero in probability for each bounded continuous
$f$, compactly supported test functions sufficing; clause 3 is this convergence for
$\mu_n = \nu_{k_n/n}$. Assumption A0 (p. 7) asks for a bounded moment of order $4 + \eta$, and A2
(p. 8) holds here by Proposition 2.5 (Section 2.4, p. 11), since every entry of the profile is at
least $\min(\sigma_E, \sigma_I) > 0$. Theorem 3.1 (p. 18) treats separable profiles
$\sigma_{ij}^2 = d_i \tilde d_j$: item (1) gives $u_n$ as the unique positive solution of its
equation, item (2) makes $1 - u_n(s)$ the mass of the disk of radius $s$ under a rotation-invariant
probability measure $\mu_n$, item (3) gives the density of $\mu_n$ and its support, the closed disk
of radius $\sqrt{\rho(V_n)}$, item (4) the value of the density at $0$, and item (5) gives
$Y_n \sim \mu_n$ in probability under A0 and A2. Remark 3.1 with Eq. (3.1) (p. 19) works out the
two-level case: the equation of clause 1, its positive root and the density $\varphi_\alpha$. The
profile here is separable with $d_i = 1$ and $\tilde d_j = \tau_{n,j}^2$, and these formulas involve
only the products $d_i \tilde d_i$, so they give $u_\alpha$, $\varphi_\alpha$ and $\nu_\alpha$ with
$\alpha = k_n / n$; the bounds $0 < u_\alpha(s) < 1$ follow from items (2) and (3). The source does
not state clause 2; it follows from item (4), which gives
$\varphi_\alpha(0) = (\alpha / a + (1 - \alpha) / b) / \pi$, by the Cauchy–Schwarz inequality.

Source: K. Rajan and L. F. Abbott, *Eigenvalue spectra of random matrices for neural networks*,
Phys. Rev. Lett. 97 (2006), 188104, read in the published version: they take $fN$ columns of one
variance and the other $(1 - f) N$ columns of another (p. 188104-3), compute the eigenvalue density
by a saddle-point approximation (Eqs. (6)–(14), pp. 188104-3 and 188104-4), and state that the
eigenvalues lie in a disk whose squared radius is the mean column variance multiplied by $N$
(p. 188104-4), which is the disk of radius $\sqrt{\rho_\alpha}$ here. The two-population model is
credited to them, and the formulas of clauses 1 and 3 to Cook, Hachem, Najim and Renfrew.
-/
theorem_wanted esd_daleColumnProfile_deterministicEquivalent (σE σI : ℝ) (hσE : 0 < σE)
    (hσI : 0 < σI) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → ℕ → Ω → ℝ) (hindep : iIndepFun (fun p : ℕ × ℕ => X p.1 p.2) P)
    (hident : ∀ i j, IdentDistrib (X i j) (X 0 0) P P)
    (hmean : ∫ ω, X 0 0 ω ∂P = 0) (hvar : ∫ ω, X 0 0 ω ^ 2 ∂P = 1)
    (hmom : ∃ ε : ℝ, 0 < ε ∧ Integrable (fun ω => |X 0 0 ω| ^ (4 + ε)) P)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    let esd : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → (ℂ → ℝ) → ℝ := fun n A F =>
      (n : ℝ)⁻¹ * (((A.map (fun x : ℝ => (x : ℂ))).charpoly.roots).map F).sum
    let a : ℝ := σE ^ 2
    let b : ℝ := σI ^ 2
    let ρ : ℝ → ℝ := fun α => α * a + (1 - α) * b
    let u : ℝ → ℝ → ℝ := fun α s =>
      (a * b - s ^ 2 * (a + b) +
          Real.sqrt (s ^ 4 * (a - b) ^ 2 + 2 * s ^ 2 * a * b * (2 * ρ α - (a + b)) +
            a ^ 2 * b ^ 2)) /
        (2 * a * b)
    let φ : ℝ → ℝ → ℝ := fun α r =>
      let c := 2 * ρ α - (a + b)
      ((a + b) - (r ^ 2 * (a - b) ^ 2 + a * b * c) /
          Real.sqrt (r ^ 4 * (a - b) ^ 2 + 2 * r ^ 2 * a * b * c + a ^ 2 * b ^ 2)) /
        (2 * Real.pi * a * b)
    let ν : ℝ → Measure ℂ := fun α =>
      (volume : Measure ℂ).withDensity
        (Set.indicator {z : ℂ | ‖z‖ ^ 2 < ρ α} (fun z => ENNReal.ofReal (φ α ‖z‖)))
    let Y : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℝ := fun n ω =>
      Matrix.of fun i j => (if (j : ℕ) < k n then σE else σI) * X i j ω / Real.sqrt n
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      IsProbabilityMeasure (ν α) ∧
      ∀ s : ℝ, 0 < s → s ^ 2 < ρ α →
        ν α (Metric.closedBall 0 s) = ENNReal.ofReal (1 - u α s) ∧
        0 < u α s ∧ u α s < 1 ∧
        α * a / (s ^ 2 + a * u α s) + (1 - α) * b / (s ^ 2 + b * u α s) = 1) ∧
    (∀ α : ℝ, 0 < α → α < 1 → σE ≠ σI → 1 / (Real.pi * ρ α) < φ α 0) ∧
    ∀ F : ℂ → ℝ, Continuous F → HasCompactSupport F → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n => P {ω | δ < |esd n (Y n ω) F - ∫ z, F z ∂(ν ((k n : ℝ) / n))|})
          atTop (𝓝 0)

/-! ## Bressloff–Cowan–Golubitsky V1 hallucination planforms -/

/-- **Solutions of the V1 neural field equation.**

Let $\alpha$ and $\mu$ be real numbers, let $\sigma : \mathbb{R} \to \mathbb{R}$, and let
$w(r, \varphi \mid r', \varphi')$ be a real function of two cortical positions
$r, r' \in \mathbb{R}^2$ and two orientations $\varphi, \varphi' \in \mathbb{R}$. A real
function $a(t, r, \varphi)$ of time $t \in \mathbb{R}$, position $r \in \mathbb{R}^2$ and
orientation $\varphi \in \mathbb{R}$ solves the neural field equation when for all $t$, $r$ and
$\varphi$ the function $\tau \mapsto a(\tau, r, \varphi)$ is differentiable at $t$ with
$$\partial_t a(t, r, \varphi) = -\alpha \, a(t, r, \varphi) + \frac{\mu}{\pi}
  \int_{\mathbb{R}^2} \int_0^\pi w(r, \varphi \mid r', \varphi') \,
  \sigma\bigl(a(t, r', \varphi')\bigr) \, d\varphi' \, dr',$$
the outer integral taken against Lebesgue measure on $\mathbb{R}^2$.

Source: P. C. Bressloff, J. D. Cowan, M. Golubitsky, P. J. Thomas and M. C. Wiener, *Geometric
visual hallucinations, Euclidean symmetry and the functional architecture of striate cortex*,
Philos. Trans. R. Soc. Lond. B 356 (2001), 299–330, read in the authors' version posted on the third
author's reprint page, whose section, equation, table and appendix numbers are cited. Section 2.1,
Eq. (2.1), is this evolution equation for the activity $a(r, \varphi, t)$ of the cells at cortical
position $r$ with orientation preference $\varphi \in [0, \pi)$, with decay and coupling
coefficients $\alpha$ and $\mu$, connection weights $w(r, \varphi \mid r', \varphi')$, an external
input $h(r, \varphi, t)$ and the sigmoid $\sigma$ of Eq. (2.2). The definition takes $h = 0$, lets
$\sigma$ be any real function and lets $\varphi$ range over $\mathbb{R}$; these are the form chosen
here. In Section 2.3, Eq. (2.16), the authors note that without the orientation label the equation
becomes a one-population form of the model of G. B. Ermentrout and J. D. Cowan, *A mathematical
theory of visual hallucination patterns*, Biol. Cybernet. 34 (1979), 137–150, whose field equations
for excitatory and inhibitory activity are Eq. (3.2) of its Section 3, the continuum limit of its
Eq. (3.1).
-/
def IsV1FieldSolution (α μ : ℝ) (σ : ℝ → ℝ) (w : ℝ × ℝ → ℝ → ℝ × ℝ → ℝ → ℝ)
    (a : ℝ → ℝ × ℝ → ℝ → ℝ) : Prop :=
  ∀ t r φ, HasDerivAt (fun τ => a τ r φ)
    (-α * a t r φ + μ / Real.pi *
      ∫ r' : ℝ × ℝ, ∫ φ' in (0 : ℝ)..Real.pi, w r φ r' φ' * σ (a t r' φ')) t

/-- **Shift-twist equivariance of the V1 neural field, as a statement to prove.**

Let $\alpha, \mu \in \mathbb{R}$, $\sigma : \mathbb{R} \to \mathbb{R}$ and
$w(r, \varphi \mid r', \varphi')$ be as in the neural field equation
$$\partial_t a(t, r, \varphi) = -\alpha \, a(t, r, \varphi) + \frac{\mu}{\pi}
  \int_{\mathbb{R}^2} \int_0^\pi w(r, \varphi \mid r', \varphi') \,
  \sigma\bigl(a(t, r', \varphi')\bigr) \, d\varphi' \, dr'$$
for a real function $a(t, r, \varphi)$ of $t \in \mathbb{R}$, $r \in \mathbb{R}^2$ and
$\varphi \in \mathbb{R}$, required for all $t$, $r$ and $\varphi$, with the outer integral
against Lebesgue measure. Let $R_\theta (x, y) = (x \cos\theta - y \sin\theta,
x \sin\theta + y \cos\theta)$ be the rotation of $\mathbb{R}^2$ by the angle $\theta$, and for
$s \in \mathbb{R}^2$, $\theta \in \mathbb{R}$ and $e \in \{0, 1\}$ let
$g_{s,\theta,e}(r, \varphi) = (R_\theta r + s, \varphi + \theta)$ if $e = 0$ and
$g_{s,\theta,e}((x, y), \varphi) = (R_\theta (x, -y) + s, \theta - \varphi)$ if $e = 1$.
Suppose that $w(g(r, \varphi) \mid g(r', \varphi')) = w(r, \varphi \mid r', \varphi')$ for
every $g = g_{s,\theta,e}$ and all arguments, that $w$ is $\pi$-periodic in $\varphi'$, that $a$
is $\pi$-periodic in $\varphi$, and that $a$ solves the equation. Then for all $s$, $\theta$
and $e$ the function $(t, r, \varphi) \mapsto a(t, g_{s,\theta,e}(r, \varphi))$ solves the same
equation.

Source: P. C. Bressloff, J. D. Cowan, M. Golubitsky, P. J. Thomas and M. C. Wiener, *Geometric
visual hallucinations, Euclidean symmetry and the functional architecture of striate cortex*,
Philos. Trans. R. Soc. Lond. B 356 (2001), 299–330, read in the authors' version posted on the third
author's reprint page, whose section, equation, table and appendix numbers are cited. In
Section 2.2, Eq. (2.9) lets a translation act on the position alone, a rotation by $\theta$ rotate
the position and add $\theta$ to the orientation, and the reflection $(x, y) \mapsto (x, -y)$
reflect the position and negate the orientation; Eq. (2.10) gives the induced action on functions.
The text that follows shows the weights of Eqs. (2.7)–(2.8) invariant, and the paragraph on the
implications of Euclidean symmetry applies a group element to Eq. (2.1) and finds that the equation
commutes with the action. The maps $g_{s,\theta,e}$ are compositions of these generators. Invariance
of $w$ under every $g$ is assumed here instead of being derived from Eqs. (2.7)–(2.8), and the
periodicity hypotheses on $w$ and $a$ replace the source's orientation range $[0, \pi)$; both are
formalization choices.
-/
theorem_wanted v1FieldSolution_comp_shiftTwist (α μ : ℝ) (σ : ℝ → ℝ)
    (w : ℝ × ℝ → ℝ → ℝ × ℝ → ℝ → ℝ)
    (hwper : ∀ r φ r' φ', w r φ r' (φ' + Real.pi) = w r φ r' φ')
    (a : ℝ → ℝ × ℝ → ℝ → ℝ) (haper : ∀ t r φ, a t r (φ + Real.pi) = a t r φ)
    (ha : IsV1FieldSolution α μ σ w a) :
    let rot : ℝ → ℝ × ℝ → ℝ × ℝ := fun θ r =>
      (Real.cos θ * r.1 - Real.sin θ * r.2, Real.sin θ * r.1 + Real.cos θ * r.2)
    let g : ℝ × ℝ → ℝ → Bool → ℝ × ℝ → ℝ → (ℝ × ℝ) × ℝ := fun s θ e r φ =>
      if e then (rot θ (r.1, -r.2) + s, θ - φ) else (rot θ r + s, φ + θ)
    (∀ s θ e r φ r' φ',
      w (g s θ e r φ).1 (g s θ e r φ).2 (g s θ e r' φ').1 (g s θ e r' φ').2 = w r φ r' φ') →
    ∀ (s : ℝ × ℝ) (θ : ℝ) (e : Bool),
      IsV1FieldSolution α μ σ w (fun t r φ => a t (g s θ e r φ).1 (g s θ e r φ).2)

/-- **Axial planforms of the square-lattice shift-twist action and their branches, as a
statement to prove.**

Fix a parity, even or odd, and put $\epsilon = 1$ in the even case and $\epsilon = -1$ in the
odd case. For $\theta_1, \theta_2 \in \mathbb{R}$, an integer $k \ge 0$ and $e \in \{0, 1\}$
let $g = g_{\theta_1, \theta_2, k, e}$ be the map of $\mathbb{C}^2$ given by
$g(z) = (e^{-i \theta_1} w_1, e^{-i \theta_2} w_2)$, where $(w_1, w_2) = \xi^k(\kappa^e(z))$,
$\kappa(z_1, z_2) = (\epsilon z_1, \epsilon \bar z_2)$, $\kappa^0$ is the identity and
$\xi(z_1, z_2) = (\bar z_2, z_1)$. Call $z \in \mathbb{C}^2$ axial when a vector
$v \in \mathbb{C}^2$ satisfies $g(v) = v$ for every such $g$ with $g(z) = z$ if and only if
$v = t z$ for some real $t$. Then:

1. a nonzero $z \in \mathbb{C}^2$ is axial if and only if some such $g$ and some real $x \ne 0$
   satisfy $g(z) = (x, 0)$ or $g(z) = (x, x)$;
2. let $f : \mathbb{C}^2 \times \mathbb{R} \to \mathbb{C}^2$ be twice continuously
   differentiable, with $\mathbb{C}^2$ read as the real space $\mathbb{R}^4$, and satisfy
   $f(g(z), p) = g(f(z, p))$ for every such $g$ and all $z$ and $p$; let
   $c : \mathbb{R} \to \mathbb{R}$ be such that for every $p$ the real derivative of
   $z \mapsto f(z, p)$ at $z = 0$ is $c(p)$ times the identity, with $c(0) = 0$ and $c$
   differentiable at $0$ with $c'(0) \ne 0$. Then there are $\delta > 0$ and functions
   $p_R, p_S : \mathbb{R} \to \mathbb{R}$, both continuous at $0$ with value $0$ there, such that
   every real $t$ with $0 < |t| < \delta$ satisfies $f((t, 0), p_R(t)) = 0$ and
   $f((t, t), p_S(t)) = 0$.

Source: P. C. Bressloff, J. D. Cowan, M. Golubitsky, P. J. Thomas and M. C. Wiener, *Geometric
visual hallucinations, Euclidean symmetry and the functional architecture of striate cortex*,
Philos. Trans. R. Soc. Lond. B 356 (2001), 299–330, read in the authors' version posted on the third
author's reprint page, whose section, equation, table and appendix numbers are cited. Section 4.1
restricts to patterns doubly periodic on the square lattice, whose symmetry group is
$D_4 \ltimes T^2$, and Table 2 writes the critical modes as
$c_1 u(\varphi) e^{i k_1 \cdot r} + c_2 u(\varphi - \pi/2) e^{i k_2 \cdot r}$ plus the complex
conjugate, with $u$ even or odd. In Appendix A.2, Table 5 gives the torus action and Table 6
(center) the action of the generators on $(c_1, c_2) \in \mathbb{C}^2$, with the sign $+1$ for even
$u$ and $-1$ for odd $u$; the maps $g$ here are these actions, with the torus element written
through the angles $\theta_1$ and $\theta_2$. Tables 7 and 8 list the axial subgroups up to
conjugacy, found after using the torus to make $c_1$ and $c_2$ real and nonnegative: on the square
lattice their fixed vectors are $(1, 0)$ for rolls and $(1, 1)$ for even squares or $(1, -1)$ for
odd squares, which the half-period translation in the second coordinate carries to $(1, 1)$. Clause
1 is this classification. Section 4.2 invokes the equivariant branching lemma, credited there to
M. Golubitsky, I. Stewart and D. G. Schaeffer, *Singularities and Groups in Bifurcation Theory*,
Vol. II, Springer, 1988 (not read; unverified), for a generic branch of solutions for each axial
subgroup.

Source: M. Golubitsky and I. Stewart, *Symmetry methods in mathematical biology*, São Paulo J. Math.
Sci. 9 (2015), 1–36, read in the published version, Section 3.6, p. 15: the equivariant branching
lemma, credited there to G. Cicogna, *Symmetry breakdown from bifurcation*, Lett. Nuovo Cimento 31
(1981), 600–602 (not read; unverified), gives, under nondegeneracy conditions that typically hold at
a steady-state bifurcation, a branch of equilibria in the fixed-point space of each axial subgroup.

A vector is axial here when its isotropy subgroup is axial in the sense of both read works, a
subgroup whose fixed vectors form a real line (Bressloff et al., Section 4.2; Golubitsky and
Stewart, Section 3.6). Neither read work states the lemma with the hypotheses of clause 2, which are
the form chosen here; under them the two branches follow from the implicit function theorem applied
on the lines of real multiples of $(1, 0)$ and of $(1, 1)$.
-/
theorem_wanted squareLattice_axial_planforms_and_branches (odd : Bool) :
    let act : ℝ → ℝ → ℕ → Bool → ℂ × ℂ → ℂ × ℂ := fun θ₁ θ₂ k e z =>
      let ε : ℂ := if odd then -1 else 1
      let κz : ℂ × ℂ := if e then (ε * z.1, ε * starRingEnd ℂ z.2) else z
      let ξz : ℂ × ℂ := (fun v : ℂ × ℂ => (starRingEnd ℂ v.2, v.1))^[k] κz
      (Complex.exp (-(θ₁ : ℂ) * Complex.I) * ξz.1, Complex.exp (-(θ₂ : ℂ) * Complex.I) * ξz.2)
    let IsAxial : ℂ × ℂ → Prop := fun z =>
      ∀ v : ℂ × ℂ,
        (∀ θ₁ θ₂ k e, act θ₁ θ₂ k e z = z → act θ₁ θ₂ k e v = v) ↔
        ∃ t : ℝ, v = ((t : ℂ) * z.1, (t : ℂ) * z.2)
    (∀ z : ℂ × ℂ, z ≠ 0 →
      (IsAxial z ↔
        ∃ θ₁ θ₂ k e, ∃ x : ℝ, x ≠ 0 ∧
          (act θ₁ θ₂ k e z = ((x : ℂ), 0) ∨ act θ₁ θ₂ k e z = ((x : ℂ), (x : ℂ))))) ∧
    ∀ (f : (ℂ × ℂ) × ℝ → ℂ × ℂ) (c : ℝ → ℝ) (c' : ℝ), ContDiff ℝ 2 f →
      (∀ θ₁ θ₂ k e z p, f (act θ₁ θ₂ k e z, p) = act θ₁ θ₂ k e (f (z, p))) →
      (∀ p, HasFDerivAt (fun z => f (z, p)) (c p • ContinuousLinearMap.id ℝ (ℂ × ℂ)) 0) →
      c 0 = 0 → HasDerivAt c c' 0 → c' ≠ 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ pR pS : ℝ → ℝ,
        Tendsto pR (𝓝 0) (𝓝 0) ∧ Tendsto pS (𝓝 0) (𝓝 0) ∧
        ∀ t : ℝ, 0 < |t| → |t| < δ →
          f (((t : ℂ), 0), pR t) = 0 ∧ f (((t : ℂ), (t : ℂ)), pS t) = 0

/-! ## Ermentrout–Kopell phase-locking in chains of coupled oscillators -/

/-- **Phase-locked solutions of a nearest-neighbor chain of oscillators.**

Let $N \ge 0$, let $H : \mathbb{R} \to \mathbb{R}$, and let $\omega_0, \dots, \omega_{N-1}$ be
real numbers. For $\theta \in \mathbb{R}^N$ and $0 \le k \le N - 1$ put
$$F_k(\theta) = \omega_k + H(\theta_{k+1} - \theta_k) + H(\theta_{k-1} - \theta_k),$$
where the term with $\theta_{k+1}$ is omitted for $k = N - 1$ and the term with $\theta_{k-1}$
is omitted for $k = 0$. Given $\Omega \in \mathbb{R}$ and $c \in \mathbb{R}^N$, the curve
$\theta(t) = (\Omega t + c_0, \dots, \Omega t + c_{N-1})$ is a $1{:}1$ phase-locked solution
with common frequency $\Omega$ and phase offsets $c$ when
$\theta_k'(t) = F_k(\theta(t))$ for every real $t$ and every $k$.

Source: G. B. Ermentrout and N. Kopell, *Frequency plateaus in a chain of weakly coupled
oscillators, I*, SIAM J. Math. Anal. 15 (1984), 215–237, read in the published version. Section 1,
Eqs. (1.3)–(1.4) (p. 215), give, to lowest order in the coupling, the phase equations of a chain of
$n + 1$ oscillators coupled to their nearest neighbors through a $2\pi$-periodic function $H$,
written for the first phase and the phase differences, with the differences of natural frequencies
entering through their $\Delta_k$; they are the equations $\theta_k' = F_k(\theta)$ above. On p. 216
they call a state phase-locked when all oscillators run at one common frequency and every phase
difference is constant in time. The definition lets $H$ be any real function; that is the form
chosen here.

Source: A. H. Cohen, P. J. Holmes and R. H. Rand, *The nature of the coupling between segmental
oscillators of the lamprey spinal generator for locomotion: a mathematical model*, J. Math. Biol. 13
(1982), 345–369 (not read; unverified), as cited by Ermentrout and Kopell (p. 217, their
reference [8]) among the treatments by phase differences closest to theirs.
-/
def IsPhaseLockedChain {N : ℕ} (H : ℝ → ℝ) (ω : Fin N → ℝ) (Ω : ℝ) (c : Fin N → ℝ) : Prop :=
  let F : (Fin N → ℝ) → Fin N → ℝ := fun θ k =>
    ω k + (if h : (k : ℕ) + 1 < N then H (θ ⟨(k : ℕ) + 1, h⟩ - θ k) else 0) +
      (if 0 < (k : ℕ) then
        H (θ ⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le (k : ℕ) 1) k.isLt⟩ - θ k) else 0)
  ∀ t : ℝ, ∀ k : Fin N, HasDerivAt (fun s => Ω * s + c k) (F (fun j => Ω * t + c j) k) t

/-- **Phase-locking criterion for chains with odd coupling, as a statement to prove.**

Let $N \ge 1$, let $H : \mathbb{R} \to \mathbb{R}$ be continuous and odd with largest value $M$
(so $H(x) \le M$ for all $x$, with equality for some $x$), and let
$\omega_0, \dots, \omega_{N-1}$ be real numbers with mean
$\bar\omega = \frac1N \sum_{i=0}^{N-1} \omega_i$. For $\theta \in \mathbb{R}^N$ put
$F_k(\theta) = \omega_k + H(\theta_{k+1} - \theta_k) + H(\theta_{k-1} - \theta_k)$ for
$0 \le k \le N - 1$, omitting the term with $\theta_{k+1}$ for $k = N - 1$ and the term with
$\theta_{k-1}$ for $k = 0$, and call $(\Omega, c) \in \mathbb{R} \times \mathbb{R}^N$ a
phase-locked solution when $\theta(t) = (\Omega t + c_0, \dots, \Omega t + c_{N-1})$ satisfies
$\theta_k'(t) = F_k(\theta(t))$ for every real $t$ and every $k$. Then:

1. a phase-locked solution exists if and only if
   $\bigl| \sum_{j=0}^{k} (\omega_j - \bar\omega) \bigr| \le M$ for every
   $k \in \{0, \dots, N - 1\}$;
2. every phase-locked solution $(\Omega, c)$ has $\Omega = \bar\omega$.

Source: G. B. Ermentrout and N. Kopell, *Frequency plateaus in a chain of weakly coupled
oscillators, I*, SIAM J. Math. Anal. 15 (1984), 215–237, read in the published version. For odd $H$,
Eq. (1.5) (p. 216) writes the phase differences $\psi$ as $\psi' = \beta A + K H(\psi)$, with $K$
tridiagonal, $-2$ on the diagonal and $1$ next to it. In the proof of Lemma 3.1 (Section 3, p. 222)
the locked states are the solutions of $H(\psi) = K^{-1}(-\beta A)$, their Eq. (3.1), which has a
solution when every component of $K^{-1}(-\beta A)$ lies between the least value $m$ and the largest
value $M$ of $H$. For the chain here these components are, up to sign, the partial sums
$\sum_{j=0}^{k} (\omega_j - \bar\omega)$ for $k \le N - 2$, and $m = -M$ since $H$ is odd; the
converse holds because $H$ takes no value outside $[m, M]$. This gives clause 1. On p. 218 they
state that for odd $H$, uniform isotropic coupling and a linear frequency gradient the locked
frequency is the mean of the natural frequencies; the source does not prove clause 2 for other
frequencies, which follows by adding the $N$ equations. The source takes $H$ $2\pi$-periodic, and in
Section 3 also shaped like the sine; the hypotheses on $H$ here are the form chosen here.

Source: A. H. Cohen, P. J. Holmes and R. H. Rand, *The nature of the coupling between segmental
oscillators of the lamprey spinal generator for locomotion: a mathematical model*, J. Math. Biol. 13
(1982), 345–369 (not read; unverified), as cited by Ermentrout and Kopell (p. 217, their
reference [8]) among the treatments by phase differences closest to theirs.
-/
theorem_wanted phaseLockedChain_iff_partialSums_le {N : ℕ} (hN : 1 ≤ N) (H : ℝ → ℝ)
    (hHc : Continuous H) (hHodd : ∀ x, H (-x) = -H x) (M : ℝ) (hM : ∀ x, H x ≤ M)
    (hMatt : ∃ x, H x = M) (ω : Fin N → ℝ) :
    ((∃ Ω c, IsPhaseLockedChain H ω Ω c) ↔
      ∀ k : Fin N, |∑ j ∈ Finset.Iic k, (ω j - (∑ i, ω i) / N)| ≤ M) ∧
    ∀ Ω c, IsPhaseLockedChain H ω Ω c → Ω = (∑ i, ω i) / N

/-- **Critical frequency gradient for global phase locking, as a statement to prove.**

Let $N \ge 1$, let $H : \mathbb{R} \to \mathbb{R}$ be continuous and odd with largest value $M$
(so $H(x) \le M$ for all $x$, with equality for some $x$), and let $\omega_0, \delta$ be real.
Consider the chain with the linear frequency gradient $\omega_k = \omega_0 + \delta k$ for
$0 \le k \le N - 1$: for $\theta \in \mathbb{R}^N$ put
$F_k(\theta) = \omega_k + H(\theta_{k+1} - \theta_k) + H(\theta_{k-1} - \theta_k)$, omitting
the term with $\theta_{k+1}$ for $k = N - 1$ and the term with $\theta_{k-1}$ for $k = 0$, and
call $(\Omega, c) \in \mathbb{R} \times \mathbb{R}^N$ a phase-locked solution when
$\theta(t) = (\Omega t + c_0, \dots, \Omega t + c_{N-1})$ satisfies
$\theta_k'(t) = F_k(\theta(t))$ for every real $t$ and every $k$. Then a phase-locked solution
exists if and only if $|\delta| \, \lfloor N^2 / 4 \rfloor \le 2 M$.

Source: G. B. Ermentrout and N. Kopell, *Frequency plateaus in a chain of weakly coupled
oscillators, I*, SIAM J. Math. Anal. 15 (1984), 215–237, read in the published version. A linear
frequency gradient makes the vector $A$ of Eq. (1.5) constant (Section 3, p. 223), and for
$A = -(1, \dots, 1)$ the components of $K^{-1} A$ are $k(n + 1 - k)/2$ up to sign, for
$1 \le k \le n$ (proof of Lemma 3.2, p. 224), the chain having $n + 1 = N$ oscillators. By the
criterion in the proof of Lemma 3.1 (p. 222), locked states exist exactly when $|\delta|$ times the
largest of these components is at most $M$; for odd $n$ they locate the largest at the middle index
(Lemma 3.2(ii), p. 224). The source does not state the closed form $\lfloor N^2 / 4 \rfloor$ for
every $N$: it is the largest value of $k(N - k)$ over $1 \le k \le N - 1$, attained at
$k = \lfloor N / 2 \rfloor$, and the condition is empty for $N = 1$ since $M \ge H(0) = 0$.

Source: A. H. Cohen, P. J. Holmes and R. H. Rand, *The nature of the coupling between segmental
oscillators of the lamprey spinal generator for locomotion: a mathematical model*, J. Math. Biol. 13
(1982), 345–369 (not read; unverified), as cited by Ermentrout and Kopell (p. 217, their
reference [8]) among the treatments by phase differences closest to theirs.
-/
theorem_wanted phaseLockedChain_linearGradient_iff {N : ℕ} (_hN : 1 ≤ N) (H : ℝ → ℝ)
    (hHc : Continuous H) (hHodd : ∀ x, H (-x) = -H x) (M : ℝ) (hM : ∀ x, H x ≤ M)
    (hMatt : ∃ x, H x = M) (ω₀ δ : ℝ) :
    (∃ Ω c, IsPhaseLockedChain H (fun k : Fin N => ω₀ + δ * ((k : ℕ) : ℝ)) Ω c) ↔
      |δ| * ((N ^ 2 / 4 : ℕ) : ℝ) ≤ 2 * M

/-- **Stability of the locked state for sine coupling, as a statement to prove.**

Let $N \ge 1$, let $a > 0$, let $H(x) = a \sin x$, and let $\omega_0, \dots, \omega_{N-1}$ be
real numbers with mean $\bar\omega = \frac1N \sum_{i=0}^{N-1} \omega_i$ such that
$\bigl| \sum_{j=0}^{k} (\omega_j - \bar\omega) \bigr| < a$ for every
$k \in \{0, \dots, N - 1\}$. Let $F : \mathbb{R}^N \to \mathbb{R}^N$ be given by
$F_k(\theta) = \omega_k + H(\theta_{k+1} - \theta_k) + H(\theta_{k-1} - \theta_k)$, omitting
the term with $\theta_{k+1}$ for $k = N - 1$ and the term with $\theta_{k-1}$ for $k = 0$. Then
there is $c \in \mathbb{R}^N$ such that
$\theta(t) = (\bar\omega t + c_0, \dots, \bar\omega t + c_{N-1})$ satisfies
$\theta_k'(t) = F_k(\theta(t))$ for every real $t$ and every $k$, and such that the derivative
$J$ of $F$ at $c$ satisfies $\sum_{k=0}^{N-1} v_k (J v)_k < 0$ for every $v \in \mathbb{R}^N$
with $v_i \ne v_j$ for some $i$ and $j$.

Source: G. B. Ermentrout and N. Kopell, *Frequency plateaus in a chain of weakly coupled
oscillators, I*, SIAM J. Math. Anal. 15 (1984), 215–237, read in the published version. In the proof
of Lemma 3.1 (p. 222) the linearization of Eq. (1.5) at a locked state is $K$ times the diagonal
matrix of the values $H'(\psi_k)$, and Proposition A.1 (Appendix, p. 234) shows that every
eigenvalue of such a product has negative real part when all diagonal entries are positive; so a
locked state at which $H'$ is positive at every phase difference is a sink. For $H(x) = a \sin x$,
with the partial sums of the hypothesis below $a$ in absolute value, the locked state with all phase
differences in $(-\pi/2, \pi/2)$ has $H'(\psi_k) = a \cos \psi_k > 0$. The source states stability
through these eigenvalues; the strict inequality for the quadratic form of $J$ on nonconstant $v$ is
the form chosen here, and it holds because $J$ is minus the path Laplacian with the positive weights
$a \cos(c_{k+1} - c_k)$.
-/
theorem_wanted phaseLockedChain_sine_stable {N : ℕ} (_hN : 1 ≤ N) (a : ℝ) (ha : 0 < a)
    (ω : Fin N → ℝ) (hS : ∀ k : Fin N, |∑ j ∈ Finset.Iic k, (ω j - (∑ i, ω i) / N)| < a) :
    let H : ℝ → ℝ := fun x => a * Real.sin x
    let F : (Fin N → ℝ) → Fin N → ℝ := fun θ k =>
      ω k + (if h : (k : ℕ) + 1 < N then H (θ ⟨(k : ℕ) + 1, h⟩ - θ k) else 0) +
        (if 0 < (k : ℕ) then
          H (θ ⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le (k : ℕ) 1) k.isLt⟩ - θ k) else 0)
    ∃ c : Fin N → ℝ, IsPhaseLockedChain H ω ((∑ i, ω i) / N) c ∧
      ∀ v : Fin N → ℝ, (∃ i j, v i ≠ v j) → ∑ k, v k * fderiv ℝ F c v k < 0

/-! ## The H/K theorem for central pattern generator gaits -/

/-- **The H/K theorem, as a statement to prove.**

Let a finite group $\Gamma$ act linearly on $\mathbb{R}^n$ by $\gamma \mapsto \rho(\gamma)$, and
let $K$ and $H$ be subgroups of $\Gamma$. Put
$\mathrm{Fix}(K) = \{v \in \mathbb{R}^n : \rho(\gamma) v = v \text{ for all } \gamma \in K\}$,
a linear subspace, and let $L_K$ be the set of $v \in \mathrm{Fix}(K)$ with $\rho(\gamma) v = v$
for some $\gamma \notin K$. The following are equivalent:

- there are a continuously differentiable map $f : \mathbb{R}^n \to \mathbb{R}^n$ with
  $f(\rho(\gamma) v) = \rho(\gamma) f(v)$ for all $\gamma$ and $v$, and a solution
  $x : \mathbb{R} \to \mathbb{R}^n$ of $x'(t) = f(x(t))$ for all real $t$, periodic with some
  period $T > 0$ and not constant, such that $K$ is the set of $\gamma$ with
  $\rho(\gamma) x(t) = x(t)$ for all $t$, and $H$ is the set of $\gamma$ for which some real
  $\vartheta$ gives $\rho(\gamma) x(t) = x(t + \vartheta)$ for all $t$;
- all four of the following hold:
  1. $K \subseteq H$, $h k h^{-1} \in K$ for all $h \in H$ and $k \in K$, and some $g \in H$
     has the property that every $h \in H$ satisfies $(g^m)^{-1} h \in K$ for some integer $m$;
  2. $K$ is the set of $\gamma$ with $\rho(\gamma) v = v$, for some $v \in \mathbb{R}^n$;
  3. $\dim \mathrm{Fix}(K) \ge 2$, and if $\dim \mathrm{Fix}(K) = 2$ then $H = K$ or $H$ is the
     normalizer $\{\gamma \in \Gamma : \gamma K \gamma^{-1} = K\}$ of $K$;
  4. some $v \in \mathrm{Fix}(K) \setminus L_K$ has the property that, with $C$ the connected
     component of $v$ in $\mathrm{Fix}(K) \setminus L_K$, every $h \in H$ satisfies
     $\rho(h)(C) = C$.

Source: P.-L. Buono and M. Golubitsky, *Models of central pattern generators for quadruped
locomotion. I. Primary gaits*, J. Math. Biol. 42 (2001), 291–326, read in the published version.
Section 2.1 (pp. 297–298) defines the spatial symmetries $K$ and the spatio-temporal symmetries $H$
of a periodic solution as here and shows that $H/K$ is cyclic, their condition (2.2). Appendix A,
for a finite group of orthogonal matrices, derives as necessary conditions that $K$ is an isotropy
subgroup, (A.2), that $\dim \mathrm{Fix}(K) \ge 2$, (A.3), that $H$ maps some connected component of
$\mathrm{Fix}(K) \setminus L_K$ to itself, (A.5) (all on p. 321), and that $H = K$ or $H$ is the
normalizer of $K$ when $\dim \mathrm{Fix}(K) = 2$, (A.6) (p. 322). Theorem A.1 (p. 322) states that
a pair meets these five conditions exactly when some equivariant system has a robust periodic
solution with these symmetries, which can moreover be taken to be a stable limit cycle.

Source: N. Filipski and M. Golubitsky, *The abelian Hopf H mod K theorem*, SIAM J. Appl. Dyn. Syst.
9 (2010), 283–291, read in the published version: Theorem 2.1 (Section 2, p. 284), with $L_K$ given
by Definition 2.2 (p. 285), states the equivalence as here, for a finite group acting on
$\mathbb{R}^n$ and a periodic solution of some equivariant system of differential equations, citing
M. Golubitsky and I. Stewart, *The Symmetry Perspective*, Progress in Mathematics 200, Birkhäuser,
2002, p. 65 (not read; unverified). M. Golubitsky and I. Stewart, *Symmetry methods in mathematical
biology*, São Paulo J. Math. Sci. 9 (2015), 1–36, Section 3.5 (p. 12), state it as well and credit
it to Buono and Golubitsky.

The read works do not fix the smoothness of the system: continuous differentiability of $f$, the
requirement that the solution be nonconstant and a linear action not assumed orthogonal are the form
chosen here.
-/
theorem_wanted spatiotemporalSymmetries_iff {Γ : Type*} [Group Γ] [Finite Γ] {n : ℕ}
    (ρ : Representation ℝ Γ (EuclideanSpace ℝ (Fin n))) (K H : Subgroup Γ) :
    let FixK : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      ⨅ (γ : Γ) (_ : γ ∈ K), LinearMap.ker (ρ γ - LinearMap.id)
    let LK : Set (EuclideanSpace ℝ (Fin n)) := {v | v ∈ FixK ∧ ∃ γ : Γ, γ ∉ K ∧ ρ γ v = v}
    (∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 f ∧
        (∀ γ v, f (ρ γ v) = ρ γ (f v)) ∧
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n), (∀ t, HasDerivAt x (f (x t)) t) ∧
          (∃ T : ℝ, 0 < T ∧ Function.Periodic x T) ∧ (∃ t₁ t₂, x t₁ ≠ x t₂) ∧
          (∀ γ, γ ∈ K ↔ ∀ t, ρ γ (x t) = x t) ∧
          (∀ γ, γ ∈ H ↔ ∃ θ : ℝ, ∀ t, ρ γ (x t) = x (t + θ))) ↔
      (K ≤ H ∧ (∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K) ∧
        ∃ g ∈ H, ∀ h ∈ H, ∃ m : ℤ, (g ^ m)⁻¹ * h ∈ K) ∧
      (∃ v, ∀ γ, γ ∈ K ↔ ρ γ v = v) ∧
      2 ≤ Module.finrank ℝ ↥FixK ∧
      (Module.finrank ℝ ↥FixK = 2 →
        H = K ∨ ∀ γ, γ ∈ H ↔ ∀ k, k ∈ K ↔ γ * k * γ⁻¹ ∈ K) ∧
      ∃ v ∈ (FixK : Set (EuclideanSpace ℝ (Fin n))) \ LK,
        ∀ h ∈ H,
          ρ h '' connectedComponentIn ((FixK : Set (EuclideanSpace ℝ (Fin n))) \ LK) v =
            connectedComponentIn ((FixK : Set (EuclideanSpace ℝ (Fin n))) \ LK) v

end WantedExt.Biology.NeuralNetworkSpectraSymmetriesWanted
