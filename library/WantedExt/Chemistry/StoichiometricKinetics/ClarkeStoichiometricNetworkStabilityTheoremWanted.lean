/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexDetailedBalance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Clarke's stoichiometric network analysis extreme-current stability theorem

Consider a mass-action network with $n$ species, $r$ reactions, integer stoichiometric matrix
$N \in \mathbb Z^{n \times r}$ and reactant-complex matrix $Y \in \mathbb N^{n \times r}$, whose
column $y_j$ is the reactant complex of reaction $j$. With rate constants $\kappa_j$ the
reaction rates are $v_j(x) = \kappa_j x^{y_j}$, where $x^{y} = \prod_i x_i^{y_i}$ and
$0^0 = 1$, and the vector field is $F(x) = N v(x)$. The flux cone is
$\mathcal C = \{ v \in [0, \infty)^r : N v = 0 \}$; a nonzero $e \in \mathcal C$ spans an
extreme ray of $\mathcal C$ when every decomposition $e = a + b$ with $a, b \in \mathcal C$ has
$a$ a real multiple of $e$. Let the columns $E_1, \dots, E_p$ of $E \in \mathbb R^{r \times p}$
be extreme currents: each spans an extreme ray, and every vector spanning an extreme ray is a
positive multiple of some $E_k$.

Positive steady states and rate constants are parametrized by inverse concentrations
$h_i = 1 / x^*_i$ and steady-state fluxes $v^* = E j$ with convex coordinates $j \in \mathbb R^p$,
and the Jacobian at the steady state is $J = -V(j) \operatorname{diag}(h)$ with the current
matrix $V(j) = -N \operatorname{diag}(E j)\, Y^{\mathsf T}$. The characteristic polynomial of
$J$ is built from the principal minors $V(j)[S]$, the determinants of the submatrices of $V(j)$
on the rows and columns in $S \subseteq \{1, \dots, n\}$ (with $V(j)[\emptyset] = 1$), through
the coefficients

$$a_m(j, h) = \sum_{\lvert S \rvert = m} V(j)[S] \prod_{i \in S} h_i ,$$

and a negative principal minor of order at most the rank of $N$ at an extreme current yields
positive rate constants with a positive steady state that is not linearly asymptotically stable
within its stoichiometric compatibility class: the Jacobian, restricted to the complexified
stoichiometric subspace $\operatorname{im} N$, has an eigenvalue with nonnegative real part.

Source: C. Conradi, E. Feliu and M. Mincheva, *On the existence of Hopf bifurcations in the
sequential and distributive double phosphorylation cycle*, arXiv:1905.08129v2 (2019), §3.2, (5)–(8),
Definition 2 and Proposition 2; E. Feliu and N. Kaihnsa, *Network reduction and absence of Hopf
bifurcations in dual phosphorylation networks with three intermediates*, arXiv:2405.16179v1 (2024),
§2.2, (3)–(5); and O. Hadač, F. Muzika, V. Nevoral, M. Přibyl and I. Schreiber, *Minimal oscillating
subnetwork in the Huang–Ferrell model of the MAPK cascade*, PLOS ONE 12 (2017), e0178457, Methods,
(2)–(4) and the paragraph after (4). These works credit the convex parametrization and the
principal-minor instability criterion to B. L. Clarke, *Stability of complex reaction networks*,
Advances in Chemical Physics 43 (1980), 1–215 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open Matrix Domains.Biology.Dynamics.ComplexDetailedBalance

/-- **Clarke's convex parametrization of steady states.** Let $N \in \mathbb Z^{n \times r}$
and $Y \in \mathbb N^{n \times r}$ be the stoichiometric and reactant-complex matrices of a
mass-action network, with rates $v_j(x) = \kappa_j x^{y_j}$ ($y_j$ the column $j$ of $Y$,
$x^{y} = \prod_i x_i^{y_i}$, $0^0 = 1$) and vector field $F(x) = N v(x)$, and let the columns
of $E \in \mathbb R^{r \times p}$ be extreme currents of the flux cone
$\mathcal C = \{ v \in [0, \infty)^r : N v = 0 \}$ (each column spans an extreme ray of
$\mathcal C$, and every vector spanning an extreme ray is a positive multiple of a column).
Write $V(j) = -N \operatorname{diag}(E j)\, Y^{\mathsf T}$ for $j \in \mathbb R^p$.

1. For all rate constants $\kappa \in (0, \infty)^r$ and every steady state
   $x^* \in (0, \infty)^n$, $F(x^*) = 0$, put $h_i = 1 / x^*_i$ and $v^* = v(x^*)$. Then
   $v^* \in \mathcal C$, every $v^*_j > 0$, $\kappa_j = v^*_j\, h^{y_j}$ for every $j$,
   $v^* = E j$ for some $j \in [0, \infty)^p$, and for every $j \in \mathbb R^p$ with
   $v^* = E j$ the matrix $-V(j) \operatorname{diag}(h)$ is the Jacobian of $F$ at $x^*$: its
   entry $(i, k)$ is the derivative at $x^*_k$ of $t \mapsto F_i(x^*)$ with the coordinate
   $x^*_k$ replaced by $t$.
2. Conversely, for every $h \in (0, \infty)^n$ and every $v^* \in \mathcal C$ with all
   $v^*_j > 0$, the rate constants $\kappa_j = v^*_j\, h^{y_j}$ and the point
   $x^*_i = 1 / h_i$ are positive, $F(x^*) = 0$ for these rate constants, and $v(x^*) = v^*$.

Source: C. Conradi, E. Feliu and M. Mincheva, *On the existence of Hopf bifurcations in the
sequential and distributive double phosphorylation cycle*, arXiv:1905.08129v2 (2019), §3.2, (5)–(8),
Definition 2 and Proposition 2, which credit the parametrization to B. L. Clarke, *Stability of
complex reaction networks*, Advances in Chemical Physics 43 (1980), 1–215 (not read; unverified). -/
public theorem_wanted clarke_convex_parametrization {n r p : ℕ} (N : Matrix (Fin n) (Fin r) ℤ)
    (Y : Matrix (Fin n) (Fin r) ℕ) (E : Matrix (Fin r) (Fin p) ℝ) :
    let Nr : Matrix (Fin n) (Fin r) ℝ := N.map (Int.cast : ℤ → ℝ)
    let rates : (Fin r → ℝ) → (Fin n → ℝ) → Fin r → ℝ :=
      fun κ x j ↦ κ j * monomial x (fun i ↦ Y i j)
    let field : (Fin r → ℝ) → (Fin n → ℝ) → Fin n → ℝ := fun κ x ↦ Nr *ᵥ rates κ x
    let cone : Set (Fin r → ℝ) := {v | (∀ j, 0 ≤ v j) ∧ Nr *ᵥ v = 0}
    let extreme : (Fin r → ℝ) → Prop := fun e ↦ e ∈ cone ∧ e ≠ 0 ∧
      ∀ a ∈ cone, ∀ b ∈ cone, a + b = e → ∃ t : ℝ, a = t • e
    let V : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun jc ↦
      -(Nr * Matrix.diagonal (E *ᵥ jc) * (Y.map (Nat.cast : ℕ → ℝ))ᵀ)
    ((∀ k : Fin p, extreme (fun j ↦ E j k)) ∧
      ∀ e : Fin r → ℝ, extreme e → ∃ (k : Fin p) (t : ℝ), 0 < t ∧ e = t • fun j ↦ E j k) →
      (∀ (κ : Fin r → ℝ) (xstar : Fin n → ℝ), (∀ j, 0 < κ j) → (∀ i, 0 < xstar i) →
        field κ xstar = 0 →
          let h : Fin n → ℝ := fun i ↦ (xstar i)⁻¹
          let vstar : Fin r → ℝ := rates κ xstar
          vstar ∈ cone ∧ (∀ j, 0 < vstar j) ∧
          (∀ j, κ j = vstar j * monomial h (fun i ↦ Y i j)) ∧
          (∃ jc : Fin p → ℝ, (∀ k, 0 ≤ jc k) ∧ vstar = E *ᵥ jc) ∧
          ∀ jc : Fin p → ℝ, vstar = E *ᵥ jc →
            ∀ a b : Fin n, HasDerivAt (fun t : ℝ ↦ field κ (Function.update xstar b t) a)
              ((-(V jc) * Matrix.diagonal h) a b) (xstar b)) ∧
      ∀ (h : Fin n → ℝ) (vstar : Fin r → ℝ), (∀ i, 0 < h i) → vstar ∈ cone →
        (∀ j, 0 < vstar j) →
          let κ : Fin r → ℝ := fun j ↦ vstar j * monomial h (fun i ↦ Y i j)
          let xstar : Fin n → ℝ := fun i ↦ (h i)⁻¹
          (∀ j, 0 < κ j) ∧ (∀ i, 0 < xstar i) ∧ field κ xstar = 0 ∧ rates κ xstar = vstar

/-- **Clarke's characteristic polynomial in terms of principal minors.** Let
$N \in \mathbb Z^{n \times r}$, $Y \in \mathbb N^{n \times r}$ and $E \in \mathbb R^{r \times p}$
be arbitrary, let $s$ be the rank of $N$ over $\mathbb R$, and for $j \in \mathbb R^p$ let
$V(j) = -N \operatorname{diag}(E j)\, Y^{\mathsf T}$. For $S \subseteq \{1, \dots, n\}$ let
$V(j)[S]$ be the determinant of the submatrix of $V(j)$ on the rows and columns in $S$ (equal
to $1$ for $S = \emptyset$), and for $h \in \mathbb R^n$ let
$a_m(j, h) = \sum_{\lvert S \rvert = m} V(j)[S] \prod_{i \in S} h_i$ and
$q(\lambda) = \sum_{m=0}^{s} a_m(j, h)\, \lambda^{s - m}$. Then for all $j \in \mathbb R^p$ and
$h \in \mathbb R^n$, with $J = -V(j) \operatorname{diag}(h)$:

- $\det(\lambda I - J) = \lambda^{n - s}\, q(\lambda)$;
- $a_m(j, h) = 0$ for every $m > s$;
- a complex number $\mu$ is an eigenvalue of $J$ on the complexified stoichiometric subspace,
  that is, $J w = \mu w$ for some nonzero $w = N u$ with $u \in \mathbb C^r$, if and only if
  $q(\mu) = 0$.

Moreover, for every $S \subseteq \{1, \dots, n\}$ the minor $V(j)[S]$ is, as a function of
$j \in \mathbb R^p$, given by a homogeneous polynomial of degree $\lvert S \rvert$ in $j$ with
real coefficients.

Source: E. Feliu and N. Kaihnsa, *Network reduction and absence of Hopf bifurcations in dual
phosphorylation networks with three intermediates*, arXiv:2405.16179v1 (2024), §2.2, (5), for the
factor $\lambda^{n - s}$ and the reduced characteristic polynomial, and §5, Step 3, for its
coefficients as sums of principal minors; and C. Conradi, E. Feliu and M. Mincheva, *On the
existence of Hopf bifurcations in the sequential and distributive double phosphorylation cycle*,
arXiv:1905.08129v2 (2019), Remark 3, for coefficients that are homogeneous polynomials in the convex
parameters. Both credit the convex parameters to B. L. Clarke, *Stability of complex reaction
networks*, Advances in Chemical Physics 43 (1980), 1–215 (not read; unverified). The sources do not
state the expansion through the minors of $V(j)$, the vanishing of $a_m(j, h)$ for $m > s$, the
eigenvalue clause or the homogeneity of each minor in this form. -/
public theorem_wanted clarke_charpoly_principal_minors {n r p : ℕ}
    (N : Matrix (Fin n) (Fin r) ℤ) (Y : Matrix (Fin n) (Fin r) ℕ)
    (E : Matrix (Fin r) (Fin p) ℝ) :
    let Nr : Matrix (Fin n) (Fin r) ℝ := N.map (Int.cast : ℤ → ℝ)
    let V : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun jc ↦
      -(Nr * Matrix.diagonal (E *ᵥ jc) * (Y.map (Nat.cast : ℕ → ℝ))ᵀ)
    let minor : Matrix (Fin n) (Fin n) ℝ → Finset (Fin n) → ℝ := fun M S ↦
      (M.submatrix (fun i : S ↦ (i : Fin n)) (fun i : S ↦ (i : Fin n))).det
    let coeff : (Fin p → ℝ) → (Fin n → ℝ) → ℕ → ℝ := fun jc h m ↦
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, minor (V jc) S * ∏ i ∈ S, h i
    let q : (Fin p → ℝ) → (Fin n → ℝ) → Polynomial ℝ := fun jc h ↦
      ∑ m ∈ Finset.range (Nr.rank + 1), Polynomial.C (coeff jc h m) * Polynomial.X ^ (Nr.rank - m)
    (∀ (jc : Fin p → ℝ) (h : Fin n → ℝ),
      let J : Matrix (Fin n) (Fin n) ℝ := -(V jc) * Matrix.diagonal h
      J.charpoly = Polynomial.X ^ (n - Nr.rank) * q jc h ∧
        (∀ m : ℕ, Nr.rank < m → coeff jc h m = 0) ∧
        ∀ μ : ℂ,
          (∃ w : Fin n → ℂ, w ≠ 0 ∧ (∃ u : Fin r → ℂ, w = N.map (Int.cast : ℤ → ℂ) *ᵥ u) ∧
            J.map (algebraMap ℝ ℂ) *ᵥ w = μ • w) ↔
          ((q jc h).map (algebraMap ℝ ℂ)).IsRoot μ) ∧
    ∀ S : Finset (Fin n), ∃ P : MvPolynomial (Fin p) ℝ, P.IsHomogeneous S.card ∧
      ∀ jc : Fin p → ℝ, minor (V jc) S = MvPolynomial.eval jc P

/-- **Clarke's extreme-current instability theorem.** With $N$, $Y$, $E$, $s$, $V(j)$, the
principal minors $V(j)[S]$ and the coefficients $a_m(j, h)$ as in the characteristic-polynomial
statement, the rates $v_j(x) = \kappa_j x^{y_j}$ and the vector field $F(x) = N v(x)$ as in the
convex parametrization, and the flux cone $\mathcal C = \{ v \in [0, \infty)^r : N v = 0 \}$:

1. For every $j \in \mathbb R^p$ and every $m$, some $h \in (0, \infty)^n$ has
   $a_m(j, h) < 0$ if and only if some $S$ with $\lvert S \rvert = m$ has $V(j)[S] < 0$.
2. Suppose the columns of $E$ are extreme currents of $\mathcal C$ (each spans an extreme ray,
   and every vector spanning an extreme ray is a positive multiple of a column) and the network
   is consistent: some $v \in \mathcal C$ has every entry positive. If for some extreme current
   $E_k$ and some $S$ with $1 \le \lvert S \rvert \le s$ the minor $V(e_k)[S]$ is negative, where
   $e_k$ is the $k$-th standard basis vector of $\mathbb R^p$, then there are rate constants
   $\kappa \in (0, \infty)^r$, a steady state $x^* \in (0, \infty)^n$ with $F(x^*) = 0$, and the
   Jacobian $J$ of $F$ at $x^*$ (its entry $(i, k)$ is the derivative at $x^*_k$ of
   $t \mapsto F_i(x^*)$ with $x^*_k$ replaced by $t$), such that $J$ has an eigenvalue $\mu$
   with $\operatorname{Re} \mu \ge 0$ on the complexified stoichiometric subspace:
   $J w = \mu w$ for some nonzero $w = N u$ with $u \in \mathbb C^r$.
3. If no principal minor $V(j)[S]$ with $\lvert S \rvert \le s$ is negative for any
   $j \in [0, \infty)^p$, then $a_m(j, h) \ge 0$ for all $j \in [0, \infty)^p$,
   $h \in (0, \infty)^n$ and $m \le s$.

Source: O. Hadač, F. Muzika, V. Nevoral, M. Přibyl and I. Schreiber, *Minimal oscillating subnetwork
in the Huang–Ferrell model of the MAPK cascade*, PLOS ONE 12 (2017), e0178457, Methods, (2)–(4) and
the paragraph after (4), which write the Jacobian at a steady state as $-V(j)\operatorname{diag}(h)$
and credit to B. L. Clarke, *Stability of complex reaction networks*, Advances in Chemical Physics
43 (1980), 1–215 (not read; unverified), the criterion behind clause 2: a negative principal minor
of $V(j)$ on a set $S$ of species gives the Jacobian an eigenvalue with positive real part once the
$h_i$ with $i \in S$ are large enough. The source does not state clauses 1 and 3, or clause 2 in
this form. -/
public theorem_wanted clarke_extreme_current_instability {n r p : ℕ}
    (N : Matrix (Fin n) (Fin r) ℤ) (Y : Matrix (Fin n) (Fin r) ℕ)
    (E : Matrix (Fin r) (Fin p) ℝ) :
    let Nr : Matrix (Fin n) (Fin r) ℝ := N.map (Int.cast : ℤ → ℝ)
    let rates : (Fin r → ℝ) → (Fin n → ℝ) → Fin r → ℝ :=
      fun κ x j ↦ κ j * monomial x (fun i ↦ Y i j)
    let field : (Fin r → ℝ) → (Fin n → ℝ) → Fin n → ℝ := fun κ x ↦ Nr *ᵥ rates κ x
    let cone : Set (Fin r → ℝ) := {v | (∀ j, 0 ≤ v j) ∧ Nr *ᵥ v = 0}
    let extreme : (Fin r → ℝ) → Prop := fun e ↦ e ∈ cone ∧ e ≠ 0 ∧
      ∀ a ∈ cone, ∀ b ∈ cone, a + b = e → ∃ t : ℝ, a = t • e
    let V : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun jc ↦
      -(Nr * Matrix.diagonal (E *ᵥ jc) * (Y.map (Nat.cast : ℕ → ℝ))ᵀ)
    let minor : Matrix (Fin n) (Fin n) ℝ → Finset (Fin n) → ℝ := fun M S ↦
      (M.submatrix (fun i : S ↦ (i : Fin n)) (fun i : S ↦ (i : Fin n))).det
    let coeff : (Fin p → ℝ) → (Fin n → ℝ) → ℕ → ℝ := fun jc h m ↦
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, minor (V jc) S * ∏ i ∈ S, h i
    (∀ (jc : Fin p → ℝ) (m : ℕ),
      (∃ h : Fin n → ℝ, (∀ i, 0 < h i) ∧ coeff jc h m < 0) ↔
        ∃ S : Finset (Fin n), S.card = m ∧ minor (V jc) S < 0) ∧
    (((∀ k : Fin p, extreme (fun j ↦ E j k)) ∧
        ∀ e : Fin r → ℝ, extreme e → ∃ (k : Fin p) (t : ℝ), 0 < t ∧ e = t • fun j ↦ E j k) →
      (∃ v ∈ cone, ∀ j, 0 < v j) →
      ∀ (k : Fin p) (S : Finset (Fin n)), 1 ≤ S.card → S.card ≤ Nr.rank →
        minor (V (Pi.single k 1)) S < 0 →
          ∃ κ : Fin r → ℝ, (∀ j, 0 < κ j) ∧ ∃ xstar : Fin n → ℝ, (∀ i, 0 < xstar i) ∧
            field κ xstar = 0 ∧ ∃ J : Matrix (Fin n) (Fin n) ℝ,
              (∀ a b : Fin n,
                HasDerivAt (fun t : ℝ ↦ field κ (Function.update xstar b t) a) (J a b)
                  (xstar b)) ∧
              ∃ μ : ℂ, 0 ≤ μ.re ∧ ∃ w : Fin n → ℂ, w ≠ 0 ∧
                (∃ u : Fin r → ℂ, w = N.map (Int.cast : ℤ → ℂ) *ᵥ u) ∧
                J.map (algebraMap ℝ ℂ) *ᵥ w = μ • w) ∧
    ((∀ jc : Fin p → ℝ, (∀ k, 0 ≤ jc k) → ∀ S : Finset (Fin n),
        S.card ≤ Nr.rank → 0 ≤ minor (V jc) S) →
      ∀ (jc : Fin p → ℝ) (h : Fin n → ℝ), (∀ k, 0 ≤ jc k) → (∀ i, 0 < h i) →
        ∀ m : ℕ, m ≤ Nr.rank → 0 ≤ coeff jc h m)

end WantedExt.Chemistry.StoichiometricKinetics
