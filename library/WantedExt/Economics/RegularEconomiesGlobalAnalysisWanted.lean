/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Consumer.BudgetSet
public import Domains.Economics.ExchangeEquilibriumExistence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Regular economies and global analysis

Statements of Debreu's finiteness theorem for regular economies, Dierker's index theorem,
Balasko's equilibrium manifold theorem, the Gale–Nikaido global univalence theorem and its
uniqueness corollary for exchange economies, and Negishi's welfare-weight characterization of
competitive equilibrium.

A smooth exchange economy has $\ell = n + 2 \ge 2$ commodities, commodity $\ell$ being the
numeraire, and $m$ consumers; a demand function is given by its extension
$f(p, w)$ to $\mathbb{R}^\ell_{++} \times (0, \infty)$ by homogeneity of degree zero.
-/

set_option autoImplicit false

namespace WantedExt.Economics.RegularEconomiesGlobalAnalysisWanted

open MeasureTheory Topology Filter
open MathlibExt.Economics.Consumer (budgetSet)
open MathlibExt.Economics.ExchangeEquilibriumExistence (priceSimplex)
open scoped Matrix

noncomputable section

-- The open price simplex S.
private def openSimplex (ℓ : ℕ) : Set (Fin ℓ → ℝ) := {p | (∀ h, 0 < p h) ∧ ∑ h, p h = 1}

-- The domain of positive prices and positive incomes.
private def demandDomain (ℓ : ℕ) : Set ((Fin ℓ → ℝ) × ℝ) := {q | (∀ h, 0 < q.1 h) ∧ 0 < q.2}

-- A smooth demand function of class C^r, given by its degree-zero homogeneous extension.
private def IsSmoothDemand {ℓ : ℕ} (r : ℕ) (f : (Fin ℓ → ℝ) × ℝ → Fin ℓ → ℝ) : Prop :=
  ContDiffOn ℝ (r : WithTop ℕ∞) f (demandDomain ℓ) ∧
    (∀ q ∈ demandDomain ℓ, 0 ≤ f q) ∧
    (∀ q ∈ demandDomain ℓ, q.1 ⬝ᵥ f q = q.2) ∧
    (∀ q ∈ demandDomain ℓ, ∀ c : ℝ, 0 < c → f (c • q.1, c * q.2) = f q) ∧
    ∀ (p : ℕ → Fin ℓ → ℝ) (w : ℕ → ℝ) (pbar : Fin ℓ → ℝ) (wbar : ℝ),
      (∀ k, p k ∈ openSimplex ℓ) → 0 ≤ pbar → ∑ h, pbar h = 1 →
      (∃ h, pbar h = 0) → 0 < wbar → Tendsto p atTop (𝓝 pbar) →
      Tendsto w atTop (𝓝 wbar) → Tendsto (fun k => ‖f (p k, w k)‖) atTop atTop

-- The space of economies: endowment profiles with strictly positive coordinates.
private def endowmentSpace (ℓ m : ℕ) : Set (Fin m → Fin ℓ → ℝ) := {ω | ∀ i h, 0 < ω i h}

-- Aggregate excess demand.
private def excessDemand {ℓ m : ℕ} (f : Fin m → (Fin ℓ → ℝ) × ℝ → Fin ℓ → ℝ)
    (ω : Fin m → Fin ℓ → ℝ) (p : Fin ℓ → ℝ) : Fin ℓ → ℝ :=
  ∑ i, (f i (p, p ⬝ᵥ ω i) - ω i)

-- Equilibrium prices in the open simplex.
private def equilibriumPrices {ℓ m : ℕ} (f : Fin m → (Fin ℓ → ℝ) × ℝ → Fin ℓ → ℝ)
    (ω : Fin m → Fin ℓ → ℝ) : Set (Fin ℓ → ℝ) :=
  {p | p ∈ openSimplex ℓ ∧ excessDemand f ω p = 0}

-- The Jacobian of the first ℓ - 1 excess demands in the first ℓ - 1 prices.
private def jacobian {n m : ℕ} (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
    (ω : Fin m → Fin (n + 2) → ℝ) (p : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun h k => fderiv ℝ (excessDemand f ω) p (Pi.single k.castSucc 1) h.castSucc

-- The economy is regular.
private def IsRegularEconomy {n m : ℕ} (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
    (ω : Fin m → Fin (n + 2) → ℝ) : Prop :=
  ∀ p ∈ equilibriumPrices f ω, (jacobian f ω p).det ≠ 0

-- The critical (non-regular) endowment profiles.
private def criticalSet {n m : ℕ} (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ) :
    Set (Fin m → Fin (n + 2) → ℝ) :=
  {ω | ω ∈ endowmentSpace (n + 2) m ∧ ¬ IsRegularEconomy f ω}

/-- **Debreu's generic finiteness theorem for regular economies.** Fix $\ell \ge 2$ commodities
and $m \ge 1$ consumers. Write $S = \{p \in \mathbb{R}^\ell_{++} : \sum_h p^h = 1\}$ for the open
price simplex. A smooth demand function is a map
$f \colon \mathbb{R}^\ell_{++} \times (0, \infty) \to \mathbb{R}^\ell_+$ of class $C^1$ that
satisfies Walras's law $p \cdot f(p, w) = w$, is homogeneous of degree zero
($f(c p, c w) = f(p, w)$ for $c > 0$), and satisfies the boundary condition: if $p_k \in S$
converges to a point of the closed simplex with some zero coordinate and $w_k \to w > 0$, then
$\lVert f(p_k, w_k) \rVert \to \infty$. Let $f_1, \dots, f_m$ be smooth demand functions. For an
endowment profile $\omega$ in the space of economies $\Omega = (\mathbb{R}^\ell_{++})^m$, the
aggregate excess demand is $Z_\omega(p) = \sum_i (f_i(p, p \cdot \omega_i) - \omega_i)$, the set
of equilibrium prices is $E(\omega) = \{p \in S : Z_\omega(p) = 0\}$, and the Jacobian
$J_\omega(p)$ is the $(\ell - 1) \times (\ell - 1)$ matrix of partial derivatives
$\partial Z^h_\omega / \partial p^k$ for $h, k \le \ell - 1$. The economy $\omega$ is regular if
$J_\omega(p)$ is nonsingular at every $p \in E(\omega)$, and critical otherwise; let
$C \subseteq \Omega$ be the set of critical economies. Debreu (1970, Theorem 1; not read;
unverified) states that, for continuously differentiable demand functions, almost every
economy is regular and a regular economy has finitely many equilibria, which depend smoothly
on the economy near it. The statement to prove here:

1. $\Omega \setminus C$ is open, and $C$ has Lebesgue measure zero;
2. every regular $\omega$ has finitely many equilibrium prices;
3. every regular $\omega_0$ has an open neighborhood $U \subseteq \Omega \setminus C$ and $C^1$
   maps $g_1, \dots, g_k$ on $U$ with pairwise distinct values at each point such that
   $E(\omega) = \{g_1(\omega), \dots, g_k(\omega)\}$ for every $\omega \in U$.

Source: Gerard Debreu, *Economies with a Finite Set of Equilibria*, Econometrica 38(3):387–392,
1970, https://doi.org/10.2307/1909545, Theorem 1, the theorem on critical economies for
continuously differentiable demand functions (not read; unverified). -/
public theorem_wanted debreu_regular_economies_finite {n m : ℕ} (hm : 0 < m)
    (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ) (hf : ∀ i, IsSmoothDemand 1 (f i)) :
    IsOpen (endowmentSpace (n + 2) m \ criticalSet f) ∧ volume (criticalSet f) = 0 ∧
    (∀ ω ∈ endowmentSpace (n + 2) m \ criticalSet f, (equilibriumPrices f ω).Finite) ∧
    ∀ ω₀ ∈ endowmentSpace (n + 2) m \ criticalSet f, ∃ U : Set (Fin m → Fin (n + 2) → ℝ),
      IsOpen U ∧ ω₀ ∈ U ∧ U ⊆ endowmentSpace (n + 2) m \ criticalSet f ∧
      ∃ (k : ℕ) (g : Fin k → (Fin m → Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ),
        (∀ j, ContDiffOn ℝ 1 (g j) U) ∧ (∀ ω ∈ U, ∀ j j', j ≠ j' → g j ω ≠ g j' ω) ∧
        ∀ ω ∈ U, equilibriumPrices f ω = Set.range fun j => g j ω

-- The index of an equilibrium with nonsingular Jacobian.
private def equilibriumIndex {n m : ℕ} (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
    (ω : Fin m → Fin (n + 2) → ℝ) (p : Fin (n + 2) → ℝ) : ℤ :=
  if 0 < (-jacobian f ω p).det then 1 else -1

/-- **Dierker's index theorem for regular economies.** Fix $\ell \ge 2$ commodities and
$m \ge 1$ consumers, and let $f_1, \dots, f_m$ be smooth demand functions: maps
$f \colon \mathbb{R}^\ell_{++} \times (0, \infty) \to \mathbb{R}^\ell_+$ of class $C^1$
satisfying Walras's law $p \cdot f(p, w) = w$, homogeneous of degree zero, and satisfying the
boundary condition ($\lVert f(p_k, w_k) \rVert \to \infty$ whenever $p_k$ in the open simplex
$S$ converges to a point of the closed simplex with some zero coordinate and $w_k \to w > 0$).
Let $\omega \in (\mathbb{R}^\ell_{++})^m$ be an endowment profile, with aggregate excess demand
$Z_\omega(p) = \sum_i (f_i(p, p \cdot \omega_i) - \omega_i)$, equilibrium prices
$E(\omega) = \{p \in S : Z_\omega(p) = 0\}$, and Jacobian $J_\omega(p)$, the matrix of
$\partial Z^h_\omega / \partial p^k$ for $h, k \le \ell - 1$, and suppose $\omega$ is regular:
$J_\omega(p)$ is nonsingular at every $p \in E(\omega)$. The index of $p \in E(\omega)$ is
$\operatorname{sign} \det(-J_\omega(p))$: $1$ if $\det(-J_\omega(p)) > 0$ and $-1$ otherwise.
Dierker (1972, the first remark; not read; unverified) states that the indices of the
equilibria of a regular economy sum to $1$, so that their number is odd. The statement to
prove here: $E(\omega)$ is finite,
$\sum_{p \in E(\omega)} \operatorname{sign} \det(-J_\omega(p)) = 1$, $E(\omega)$ has an odd
number of elements and is nonempty, and it is a singleton when $\det(-J_\omega(p)) > 0$ for
every $p \in E(\omega)$.

Source: Egbert Dierker, *Two Remarks on the Number of Equilibria of an Economy*, Econometrica
40(5):951–953, 1972, https://doi.org/10.2307/1912091, the first remark, the index formula and
the odd number of equilibria of a regular economy (not read; unverified). -/
public theorem_wanted dierker_index_sum_eq_one {n m : ℕ} (hm : 0 < m)
    (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ) (hf : ∀ i, IsSmoothDemand 1 (f i))
    (ω : Fin m → Fin (n + 2) → ℝ) (hω : ω ∈ endowmentSpace (n + 2) m)
    (hreg : IsRegularEconomy f ω) :
    ∃ s : Finset (Fin (n + 2) → ℝ), (s : Set (Fin (n + 2) → ℝ)) = equilibriumPrices f ω ∧
      ∑ p ∈ s, equilibriumIndex f ω p = 1 ∧ Odd s.card ∧ s.Nonempty ∧
      ((∀ p ∈ s, 0 < (-jacobian f ω p).det) → s.card = 1)

-- φ is a C^r diffeomorphism from A onto B.
private def IsDiffeoOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ) (φ : E → F) (A : Set E) (B : Set F) :
    Prop :=
  Set.MapsTo φ A B ∧ ContDiffOn ℝ (r : WithTop ℕ∞) φ A ∧ ∃ ψ : F → E, Set.MapsTo ψ B A ∧
    ContDiffOn ℝ (r : WithTop ℕ∞) ψ B ∧ (∀ x ∈ A, ψ (φ x) = x) ∧ ∀ y ∈ B, φ (ψ y) = y

-- Ω⁺: prices in S with every endowment of positive value.
private def omegaPlus (n k : ℕ) : Set ((Fin (n + 2) → ℝ) × (Fin (k + 1) → Fin (n + 2) → ℝ)) :=
  {q | q.1 ∈ openSimplex (n + 2) ∧ ∀ i, 0 < q.1 ⬝ᵥ q.2 i}

-- The equilibrium set 𝓔⁺.
private def equilibriumSetPlus {n k : ℕ}
    (f : Fin (k + 1) → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ) :
    Set ((Fin (n + 2) → ℝ) × (Fin (k + 1) → Fin (n + 2) → ℝ)) :=
  {q | q ∈ omegaPlus n k ∧ ∑ i, f i (q.1, q.1 ⬝ᵥ q.2 i) = ∑ i, q.2 i}

-- Balasko's chart.
private def balaskoChart {n k : ℕ} (q : (Fin (n + 2) → ℝ) × (Fin (k + 1) → Fin (n + 2) → ℝ)) :
    (Fin (n + 2) → ℝ) × ℝ × (Fin k → Fin (n + 2) → ℝ) :=
  (q.1, q.1 ⬝ᵥ q.2 (Fin.last k), fun i => q.2 i.castSucc)

-- The target of Balasko's chart.
private def balaskoTarget (n k : ℕ) : Set ((Fin (n + 2) → ℝ) × ℝ × (Fin k → Fin (n + 2) → ℝ)) :=
  {y | y.1 ∈ openSimplex (n + 2) ∧ 0 < y.2.1 ∧ ∀ i, 0 < y.1 ⬝ᵥ y.2.2 i}

-- The last endowment reconstructed from a point of the target.
private def balaskoLastEndowment {n k : ℕ}
    (f : Fin (k + 1) → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
    (y : (Fin (n + 2) → ℝ) × ℝ × (Fin k → Fin (n + 2) → ℝ)) : Fin (n + 2) → ℝ :=
  ∑ i : Fin (k + 1), f i (y.1, if h : (i : ℕ) < k then y.1 ⬝ᵥ y.2.2 ⟨i, h⟩ else y.2.1) -
    ∑ j, y.2.2 j

/-- **Balasko's equilibrium manifold diffeomorphism theorem.** Fix $\ell \ge 2$ commodities,
$m \ge 1$ consumers and $r \ge 1$, and let $f_1, \dots, f_m$ be smooth demand functions of class
$C^r$: maps $f \colon \mathbb{R}^\ell_{++} \times (0, \infty) \to \mathbb{R}^\ell_+$ of class
$C^r$ satisfying Walras's law $p \cdot f(p, w) = w$, homogeneous of degree zero, and satisfying
the boundary condition ($\lVert f(p_k, w_k) \rVert \to \infty$ whenever $p_k$ in the open
simplex $S = \{p \in \mathbb{R}^\ell_{++} : \sum_h p^h = 1\}$ converges to a point of the closed
simplex with some zero coordinate and $w_k \to w > 0$). Let
$$\Omega^{+} = \{(p, \omega) \in S \times (\mathbb{R}^\ell)^m : p \cdot \omega_i > 0
\text{ for every } i\}, \qquad
\mathcal{E}^{+} = \Bigl\{(p, \omega) \in \Omega^{+} :
\sum_i f_i(p, p \cdot \omega_i) = \sum_i \omega_i\Bigr\},$$
let $\varphi(p, \omega) = (p, p \cdot \omega_m, \omega_1, \dots, \omega_{m-1})$ be Balasko's
chart, with target
$B = \{(p, w, \omega_1, \dots, \omega_{m-1}) \in S \times (0, \infty) \times
(\mathbb{R}^\ell)^{m-1} : p \cdot \omega_i > 0 \text{ for } i < m\}$, and for
$(p, w, \omega_1, \dots, \omega_{m-1}) \in B$ let
$g(p, w, \omega_1, \dots, \omega_{m-1}) = \sum_i f_i(p, w_i) - \sum_{i < m} \omega_i$, where
$w_i = p \cdot \omega_i$ for $i < m$ and $w_m = w$. A $C^r$ diffeomorphism from $A$ onto $A'$
is a $C^r$ map from $A$ into $A'$ with a $C^r$ inverse from $A'$ into $A$. Balasko (1975,
both works below; not read; unverified) states that the equilibrium manifold is parametrized
through the chart $\varphi$ and is diffeomorphic to $\mathbb{R}^{\ell m}$. The statement to
prove here:

1. $\mathcal{E}^{+}$ is closed in $\Omega^{+}$;
2. $\varphi$ is a $C^r$ diffeomorphism from $\mathcal{E}^{+}$ onto $B$;
3. $B$ and $\mathcal{E}^{+}$ are each $C^r$-diffeomorphic to $\mathbb{R}^{\ell m}$;
4. $g$ is $C^r$ on $B$, and $\mathcal{E}^{+}$ is the set of $(p, \omega)$ with
   $\varphi(p, \omega) \in B$ and $\omega_m = g(\varphi(p, \omega))$, the graph of $g$ over $B$;
5. the equilibria with strictly positive endowments form a relatively open subset of
   $\mathcal{E}^{+}$, equal to the set of $(p, \omega) \in S \times (\mathbb{R}^\ell_{++})^m$
   with $\sum_i (f_i(p, p \cdot \omega_i) - \omega_i) = 0$.

Sources: Yves Balasko, *Some results on uniqueness and on stability of equilibrium in general
equilibrium theory*, Journal of Mathematical Economics 2(2):95–118, 1975,
https://doi.org/10.1016/0304-4068(75)90017-8, Section 2, the equilibrium manifold and its
parametrization (not read; unverified); Yves Balasko, *The Graph of the Walras Correspondence*,
Econometrica 43(5/6):907–912, 1975, https://doi.org/10.2307/1911333, the main theorem of the
note, the graph of the Walras correspondence is diffeomorphic to $\mathbb{R}^{\ell m}$
(not read; unverified). -/
public theorem_wanted balasko_equilibriumManifold_diffeomorphic {n k r : ℕ} (hr : 1 ≤ r)
    (f : Fin (k + 1) → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
    (hf : ∀ i, IsSmoothDemand r (f i)) :
    (∃ F, IsClosed F ∧ equilibriumSetPlus f = F ∩ omegaPlus n k) ∧
    IsDiffeoOn r balaskoChart (equilibriumSetPlus f) (balaskoTarget n k) ∧
    (∃ χ : (Fin (n + 2) → ℝ) × ℝ × (Fin k → Fin (n + 2) → ℝ) → Fin ((n + 2) * (k + 1)) → ℝ,
      IsDiffeoOn r χ (balaskoTarget n k) Set.univ) ∧
    (∃ χ : (Fin (n + 2) → ℝ) × (Fin (k + 1) → Fin (n + 2) → ℝ) → Fin ((n + 2) * (k + 1)) → ℝ,
      IsDiffeoOn r χ (equilibriumSetPlus f) Set.univ) ∧
    ContDiffOn ℝ (r : WithTop ℕ∞) (balaskoLastEndowment f) (balaskoTarget n k) ∧
    equilibriumSetPlus f = {q | balaskoChart q ∈ balaskoTarget n k ∧
      q.2 (Fin.last k) = balaskoLastEndowment f (balaskoChart q)} ∧
    (∃ U, IsOpen U ∧ equilibriumSetPlus f ∩ {q | q.2 ∈ endowmentSpace (n + 2) (k + 1)} =
      equilibriumSetPlus f ∩ U) ∧
    equilibriumSetPlus f ∩ {q | q.2 ∈ endowmentSpace (n + 2) (k + 1)} =
      {q | q.1 ∈ openSimplex (n + 2) ∧ q.2 ∈ endowmentSpace (n + 2) (k + 1) ∧
        excessDemand f q.2 q.1 = 0}

-- All principal minors are positive.
private def IsPMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s : Finset (Fin n), 0 < (A.submatrix (fun i : s => (i : Fin n)) fun i : s => (i : Fin n)).det

-- The Jacobian matrix of F at x.
private def jacobianMatrix {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ F x (Pi.single j 1) i

/-- **Gale–Nikaido global univalence theorem for P-matrices.** A real $n \times n$ matrix is a
$P$-matrix if all of its principal minors are positive. Let $n \ge 1$ and let
$R = \prod_{i=1}^n I_i \subseteq \mathbb{R}^n$ be a closed rectangular region, each $I_i$ a
closed interval of $\mathbb{R}$ with nonempty interior, possibly unbounded. Let
$F \colon \mathbb{R}^n \to \mathbb{R}^n$ be differentiable at every point of $R$, with Jacobian
matrix $DF(x) = (\partial F_i / \partial x_j(x))$ a $P$-matrix for every $x \in R$. Gale and
Nikaido (1965, Theorem 4; not read; unverified) state that such an $F$ is injective on $R$.
The statement to prove here: $F$ is injective on $R$.

Source: David Gale and Hukukane Nikaido, *The Jacobian matrix and global univalence of
mappings*, Mathematische Annalen 159(2):81–93, 1965, https://doi.org/10.1007/bf01360282,
Theorem 4, univalence on a closed rectangular region under a $P$-matrix Jacobian
(not read; unverified). -/
public theorem_wanted gale_nikaido_global_univalence {n : ℕ} (hn : 1 ≤ n) (I : Fin n → Set ℝ)
    (F : (Fin n → ℝ) → Fin n → ℝ)
    (hI : ∀ i, IsClosed (I i) ∧ Convex ℝ (I i) ∧ (interior (I i)).Nonempty)
    (hF : ∀ x ∈ Set.univ.pi I, DifferentiableAt ℝ F x)
    (hP : ∀ x ∈ Set.univ.pi I, IsPMatrix (jacobianMatrix F x)) :
    Set.InjOn F (Set.univ.pi I)

-- The price vector with the numeraire price set to 1.
private def numerairePrice {n : ℕ} (q : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  fun h => if hh : (h : ℕ) < n + 1 then q ⟨h, hh⟩ else 1

/-- **Uniqueness of equilibrium under a P-matrix Jacobian.** Fix $\ell \ge 2$ commodities and
$m \ge 1$ consumers, and let $f_1, \dots, f_m$ be smooth demand functions: maps
$f \colon \mathbb{R}^\ell_{++} \times (0, \infty) \to \mathbb{R}^\ell_+$ of class $C^1$
satisfying Walras's law $p \cdot f(p, w) = w$, homogeneous of degree zero
($f(c p, c w) = f(p, w)$ for $c > 0$), and satisfying the boundary condition
($\lVert f(p_k, w_k) \rVert \to \infty$ whenever $p_k$ in the open simplex
$S = \{p \in \mathbb{R}^\ell_{++} : \sum_h p^h = 1\}$ converges to a point of the closed simplex
with some zero coordinate and $w_k \to w > 0$). Let $\omega \in (\mathbb{R}^\ell_{++})^m$ be an
endowment profile, with aggregate excess demand
$Z_\omega(p) = \sum_i (f_i(p, p \cdot \omega_i) - \omega_i)$, set of equilibrium prices
$E(\omega) = \{p \in S : Z_\omega(p) = 0\}$, and Jacobian $J_\omega(p)$, the
$(\ell - 1) \times (\ell - 1)$ matrix of $\partial Z^h_\omega / \partial p^k(p)$ for
$h, k \le \ell - 1$. Suppose that $-J_\omega(\hat{p}, 1)$ has all of its principal minors
positive for every $\hat{p} \in \mathbb{R}^{\ell - 1}_{++}$, where $(\hat{p}, 1)$ is the price
vector with numeraire price $1$. Gale and Nikaido (1965, Theorem 4; not read; unverified)
state that a map whose Jacobian matrix is a $P$-matrix at every point of a closed rectangular
region is injective on it. The statement to prove here, a corollary for exchange economies:
$E(\omega)$ has at most one element. The source does not prove this corollary.

Source: David Gale and Hukukane Nikaido, *The Jacobian matrix and global univalence of
mappings*, Mathematische Annalen 159(2):81–93, 1965, https://doi.org/10.1007/bf01360282,
Theorem 4, the univalence theorem on closed rectangular regions under a $P$-matrix Jacobian
(not read; unverified). -/
public theorem_wanted gale_nikaido_uniqueness_of_equilibrium {n m : ℕ} (hm : 0 < m)
    (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ) (hf : ∀ i, IsSmoothDemand 1 (f i))
    (ω : Fin m → Fin (n + 2) → ℝ) (hω : ω ∈ endowmentSpace (n + 2) m)
    (hP : ∀ q : Fin (n + 1) → ℝ, (∀ h, 0 < q h) →
      IsPMatrix (-jacobian f ω (numerairePrice q))) :
    (equilibriumPrices f ω).Subsingleton

-- A feasible allocation.
private def IsFeasible {ℓ m : ℕ} (ω x : Fin m → Fin ℓ → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ ∑ i, ω i

-- x solves the welfare problem W(α).
private def IsWelfareMaximum {ℓ m : ℕ} (u : Fin m → (Fin ℓ → ℝ) → ℝ) (ω : Fin m → Fin ℓ → ℝ)
    (α : Fin m → ℝ) (x : Fin m → Fin ℓ → ℝ) : Prop :=
  IsFeasible ω x ∧ ∀ x', IsFeasible ω x' → ∑ i, α i * u i (x' i) ≤ ∑ i, α i * u i (x i)

-- A competitive equilibrium, with the shared budget set over the nonnegative orthant.
private def IsCompetitiveEquilibrium {ℓ m : ℕ} (u : Fin m → (Fin ℓ → ℝ) → ℝ)
    (ω : Fin m → Fin ℓ → ℝ) (p : Fin ℓ → ℝ) (x : Fin m → Fin ℓ → ℝ) : Prop :=
  p ≠ 0 ∧ ∑ i, x i = ∑ i, ω i ∧
    ∀ i, x i ∈ budgetSet (Set.Ici 0) p (p ⬝ᵥ ω i) ∧
      ∀ z ∈ budgetSet (Set.Ici 0) p (p ⬝ᵥ ω i), u i z ≤ u i (x i)

/-- **Negishi's welfare-weight characterization of competitive equilibrium.** Consider an
exchange economy with $\ell \ge 1$ commodities and $m \ge 1$ consumers, utility functions
$u_i \colon \mathbb{R}^\ell \to \mathbb{R}$ that are continuous and concave on
$\mathbb{R}^\ell_+$ and strictly increasing there ($z, z' \in \mathbb{R}^\ell_+$, $z \ge z'$
and $z \ne z'$ give $u_i(z) > u_i(z')$), and endowments $\omega_i \in \mathbb{R}^\ell_+$ with
$\omega = \sum_i \omega_i \gg 0$. A competitive equilibrium is a pair $(p, x)$ with
$p \in \mathbb{R}^\ell$, $p \ne 0$, and $\sum_i x_i = \omega$, such that each $x_i$ lies in the
budget set $\{z \in \mathbb{R}^\ell_+ : p \cdot z \le p \cdot \omega_i\}$ and maximizes $u_i$
on it. A feasible allocation is a family $x$ with $x_i \in \mathbb{R}^\ell_+$ and
$\sum_i x_i \le \omega$; for weights $\alpha$ in the simplex
$\Delta = \{\alpha \in \mathbb{R}^m_+ : \sum_i \alpha_i = 1\}$, $x$ solves the welfare problem
$W(\alpha)$ if it is feasible and maximizes $\sum_i \alpha_i u_i(x_i)$ over feasible
allocations. Negishi (1960, Sections 2–3; not read; unverified) states that competitive
equilibrium allocations are welfare maxima for suitable weights, with supporting prices, and
obtains an equilibrium by a fixed-point argument over the welfare weights. The statement to
prove here:

1. every competitive equilibrium allocation solves $W(\alpha)$ for some $\alpha \in \Delta$;
2. if $\alpha \in \Delta$, $\alpha \gg 0$, and $x$ solves $W(\alpha)$, then
   $\sum_i x_i = \omega$ and there is $p \in \mathbb{R}^\ell_+ \setminus \{0\}$ such that each
   $x_i$ maximizes $\alpha_i u_i(z) - p \cdot z$ over $z \in \mathbb{R}^\ell_+$; if moreover
   $p \cdot x_i = p \cdot \omega_i$ for every $i$, then $(p, x)$ is a competitive equilibrium;
3. if every $\omega_i \gg 0$, there are $\alpha \in \Delta$ with $\alpha \gg 0$, a solution $x$
   of $W(\alpha)$ and such a $p$ with $p \cdot x_i = p \cdot \omega_i$ for all $i$, and
   $(p, x)$ is a competitive equilibrium;
4. if $(p, x)$ is a competitive equilibrium with every $x_i \gg 0$ and each $u_i$
   differentiable at $x_i$, then $Du_i(x_i) = \lambda_i p$ for some $\lambda_i > 0$, and $x$
   solves $W(\alpha)$ for $\alpha_i = \lambda_i^{-1} / \sum_j \lambda_j^{-1}$.

The source does not prove part 4.

Source: Takashi Negishi, *Welfare Economics and Existence of an Equilibrium for a Competitive
Economy*, Metroeconomica 12(2–3):92–97, 1960,
https://doi.org/10.1111/j.1467-999x.1960.tb00275.x, Sections 2–3, the welfare maximum with its
supporting prices (parts 1 and 2) and the fixed-point argument over the welfare weights
(part 3) (not read; unverified). -/
public theorem_wanted negishi_welfareWeight_equilibrium {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m)
    (u : Fin m → (Fin ℓ → ℝ) → ℝ) (ω : Fin m → Fin ℓ → ℝ)
    (hcont : ∀ i, ContinuousOn (u i) (Set.Ici 0))
    (hconc : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i))
    (hmono : ∀ i, ∀ z ∈ Set.Ici (0 : Fin ℓ → ℝ), ∀ z' ∈ Set.Ici (0 : Fin ℓ → ℝ), z' ≤ z →
      z ≠ z' → u i z' < u i z)
    (hω : ∀ i, 0 ≤ ω i) (hpos : ∀ h, 0 < ∑ i, ω i h) :
    (∀ p x, IsCompetitiveEquilibrium u ω p x →
      ∃ α ∈ priceSimplex (Fin m), IsWelfareMaximum u ω α x) ∧
    (∀ α ∈ priceSimplex (Fin m), (∀ i, 0 < α i) → ∀ x, IsWelfareMaximum u ω α x →
      ∑ i, x i = ∑ i, ω i ∧ ∃ p : Fin ℓ → ℝ, 0 ≤ p ∧ p ≠ 0 ∧
        (∀ i, ∀ z ∈ Set.Ici (0 : Fin ℓ → ℝ),
          α i * u i z - p ⬝ᵥ z ≤ α i * u i (x i) - p ⬝ᵥ x i) ∧
        ((∀ i, p ⬝ᵥ x i = p ⬝ᵥ ω i) → IsCompetitiveEquilibrium u ω p x)) ∧
    ((∀ i h, 0 < ω i h) → ∃ α ∈ priceSimplex (Fin m), (∀ i, 0 < α i) ∧ ∃ x,
      IsWelfareMaximum u ω α x ∧ ∃ p : Fin ℓ → ℝ, 0 ≤ p ∧ p ≠ 0 ∧
        (∀ i, ∀ z ∈ Set.Ici (0 : Fin ℓ → ℝ),
          α i * u i z - p ⬝ᵥ z ≤ α i * u i (x i) - p ⬝ᵥ x i) ∧
        (∀ i, p ⬝ᵥ x i = p ⬝ᵥ ω i) ∧ IsCompetitiveEquilibrium u ω p x) ∧
    ∀ p x, IsCompetitiveEquilibrium u ω p x → (∀ i h, 0 < x i h) →
      (∀ i, DifferentiableAt ℝ (u i) (x i)) → ∃ lam : Fin m → ℝ, (∀ i, 0 < lam i) ∧
        (∀ i (v : Fin ℓ → ℝ), fderiv ℝ (u i) (x i) v = lam i * p ⬝ᵥ v) ∧
        IsWelfareMaximum u ω (fun i => (lam i)⁻¹ / ∑ j, (lam j)⁻¹) x

end

end WantedExt.Economics.RegularEconomiesGlobalAnalysisWanted
