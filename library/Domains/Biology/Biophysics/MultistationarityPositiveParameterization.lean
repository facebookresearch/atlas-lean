/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.PlaceTransitionNetSiphons
public import Domains.Biology.Biophysics.MultistationarityDegreeCriterion
import Domains.Biology.GlobalDeterminantCriterion.Flow
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.ThresholdBarrier
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# Positive parameterizations, dissipativity and siphons for the multistationarity criterion

For a reaction system $\dot x = f(x) = N v(x)$ with a row-reduced conservation matrix $W$, as in
`Domains.Biology.Biophysics.MultistationarityDegreeCriterion`:

* `IsPositiveParameterization` and `parameterizedDeterminant`: positive parameterizations $\Phi$ of
  the positive equilibria and the function $a(\hat x) = \det M(\Phi(\hat x))$.
* `positiveEquilibria_parameterized`: for a positive parameterization, $\Phi(\hat x)$ is a positive
  equilibrium in the class with $c = W \Phi(\hat x)$, and a sign condition on $a$ over
  $\mathbb{R}^m_{>0}$ is the same sign condition on $\det M$ at the positive equilibria of all
  classes.
* `dissipative_of_lyapunov`: for admissible rates, if every class with a positive point has a
  vector $\omega_c > 0$ and $R > 0$ with $\omega_c \cdot f(x) < 0$ at the points of the class with
  $\lVert x \rVert > R$, the semiflow is dissipative.
* `dissipative_of_conservative`: for admissible rates and a conservation law with positive
  coefficients, the semiflow is dissipative.
* `petriNet` and `noBoundaryEquilibria_of_siphons`: the place/transition net of a reaction
  system, whose siphons are those of the reaction system, and the siphon criterion: for admissible
  rates that are positive where all reactants are present, if every minimal siphon contains the
  support of a nonzero conservation relation with nonnegative coefficients, no class with a
  positive point has boundary equilibria.
-/

public section

open Filter Set Topology Metric

namespace Domains.Biology.Biophysics.MultistationarityPositiveParameterization

open WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

variable {n ℓ d : ℕ}

/-! ### Positive parameterizations -/

/-- **Positive parameterization of the positive equilibria of a reaction system.** For a reaction
system $\dot x = f(x)$ with $n$ species and $m < n$, a map $\Phi : \mathbb{R}^m \to \mathbb{R}^n$
sends $\mathbb{R}^m_{>0}$ onto the positive equilibria $\{f = 0\} \cap \mathbb{R}^n_{>0}$: every
$\hat x \in \mathbb{R}^m_{>0}$ has $\Phi(\hat x) \in \mathbb{R}^n_{>0}$ with $f(\Phi(\hat x)) = 0$,
and every positive equilibrium is $\Phi(\hat x)$ for some $\hat x \in \mathbb{R}^m_{>0}$. Taking
$\Phi$ defined on all of $\mathbb{R}^m$ is the reading introduced here; only its values on
$\mathbb{R}^m_{>0}$ matter.

Source: as defined on the repository page
[Parameter regions for multistationarity via positive parameterizations](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/reaction-network-structure/semidefinite-classification-of-parameter-regions/parameter-regions-for-multistationarity-via-positive-parameterizations.md),
which credits [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
multistationarity* (Eqs. (7)-(10))][conradi2017identifying] (not read; unverified). -/
def IsPositiveParameterization (G : ReactionSystem n ℓ) (m : ℕ)
    (Φ : (Fin m → ℝ) → Fin n → ℝ) : Prop :=
  m < n ∧ (∀ ξ : Fin m → ℝ, (∀ i, 0 < ξ i) → (∀ i, 0 < Φ ξ i) ∧ G.f (Φ ξ) = 0) ∧
    ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → G.f x = 0 → ∃ ξ : Fin m → ℝ, (∀ i, 0 < ξ i) ∧ Φ ξ = x

theorem isPositiveParameterization_iff (G : ReactionSystem n ℓ) (m : ℕ)
    (Φ : (Fin m → ℝ) → Fin n → ℝ) :
    IsPositiveParameterization G m Φ ↔
      m < n ∧ (∀ ξ : Fin m → ℝ, (∀ i, 0 < ξ i) → (∀ i, 0 < Φ ξ i) ∧ G.f (Φ ξ) = 0) ∧
        ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → G.f x = 0 →
          ∃ ξ : Fin m → ℝ, (∀ i, 0 < ξ i) ∧ Φ ξ = x := by
  rw [IsPositiveParameterization]

/-- **Determinant of the conservation-augmented Jacobian along a positive parameterization.** For a
reaction system with a row-reduced conservation matrix $W$ with pivots, the matrix $M(x)$ (the
Jacobian of the system $\varphi_c$ obtained from $f$ by replacing its pivot rows with the
conservation laws) and a map $\Phi : \mathbb{R}^m \to \mathbb{R}^n$, the function
$a(\hat x) = \det M(\Phi(\hat x))$.

Source: as defined on the repository page
[Parameter regions for multistationarity via positive parameterizations](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/reaction-network-structure/semidefinite-classification-of-parameter-regions/parameter-regions-for-multistationarity-via-positive-parameterizations.md),
which credits [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
multistationarity* (Eqs. (7)-(10))][conradi2017identifying] (not read; unverified). -/
noncomputable def parameterizedDeterminant (G : ReactionSystem n ℓ)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) {m : ℕ}
    (Φ : (Fin m → ℝ) → Fin n → ℝ) (ξ : Fin m → ℝ) : ℝ :=
  (G.M W piv (Φ ξ)).det

theorem parameterizedDeterminant_eq (G : ReactionSystem n ℓ) (W : Matrix (Fin d) (Fin n) ℝ)
    (piv : Fin d → Fin n) {m : ℕ} (Φ : (Fin m → ℝ) → Fin n → ℝ) (ξ : Fin m → ℝ) :
    parameterizedDeterminant G W piv Φ ξ = (G.M W piv (Φ ξ)).det := by
  rw [parameterizedDeterminant]

/-- **Positive equilibria through a positive parameterization.** For a reaction system with a
row-reduced conservation matrix $W$ with pivots and a positive parameterization $\Phi$ of its
positive equilibria, with $a(\hat x) = \det M(\Phi(\hat x))$:

1. for every $\hat x \in \mathbb{R}^m_{>0}$, $\Phi(\hat x)$ is a positive equilibrium in the class
   $P_c$ with $c = W \Phi(\hat x)$;
2. for every sign $\sigma$, $\operatorname{sign} a(\hat x) = \sigma$ for all
   $\hat x \in \mathbb{R}^m_{>0}$ exactly when $\operatorname{sign} \det M(x) = \sigma$ at every
   positive equilibrium $x$ of every class;
3. for every sign $\sigma$, $\operatorname{sign} a(\hat x) = \sigma$ for some
   $\hat x \in \mathbb{R}^m_{>0}$ exactly when $\operatorname{sign} \det M(x) = \sigma$ at some
   positive equilibrium $x$, which then lies in the class with $c = W x$.

Source: as stated on the repository page
[Parameter regions for multistationarity via positive parameterizations](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/reaction-network-structure/semidefinite-classification-of-parameter-regions/parameter-regions-for-multistationarity-via-positive-parameterizations.md),
which credits [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
multistationarity* (Eqs. (7)-(10), Corollary 2)][conradi2017identifying] (not read; unverified). -/
theorem positiveEquilibria_parameterized {G : ReactionSystem n ℓ} {m : ℕ}
    {Φ : (Fin m → ℝ) → Fin n → ℝ} (hΦ : IsPositiveParameterization G m Φ)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) :
    (∀ ξ : Fin m → ℝ, (∀ i, 0 < ξ i) →
      Φ ξ ∈ posClassSet W (W.mulVec (Φ ξ)) ∧ G.f (Φ ξ) = 0) ∧
    (∀ σ : SignType,
      (∀ ξ : Fin m → ℝ, (∀ i, 0 < ξ i) →
          SignType.sign (parameterizedDeterminant G W piv Φ ξ) = σ) ↔
        ∀ c x, x ∈ posClassSet W c → G.f x = 0 → SignType.sign (G.M W piv x).det = σ) ∧
    ∀ σ : SignType,
      (∃ ξ : Fin m → ℝ, (∀ i, 0 < ξ i) ∧
          SignType.sign (parameterizedDeterminant G W piv Φ ξ) = σ) ↔
        ∃ x, x ∈ posClassSet W (W.mulVec x) ∧ G.f x = 0 ∧
          SignType.sign (G.M W piv x).det = σ := by
  obtain ⟨-, hinto, honto⟩ := hΦ
  refine ⟨fun ξ hξ => ⟨⟨(hinto ξ hξ).1, rfl⟩, (hinto ξ hξ).2⟩, fun σ => ⟨fun h c x hx hfx => ?_,
    fun h ξ hξ => ?_⟩, fun σ => ⟨fun ⟨ξ, hξ, hs⟩ => ?_, fun ⟨x, hx, hfx, hs⟩ => ?_⟩⟩
  · obtain ⟨ξ, hξ, rfl⟩ := honto x hx.1 hfx
    rw [← h ξ hξ, parameterizedDeterminant_eq]
  · rw [parameterizedDeterminant_eq]
    exact h _ _ ⟨(hinto ξ hξ).1, rfl⟩ (hinto ξ hξ).2
  · exact ⟨Φ ξ, ⟨(hinto ξ hξ).1, rfl⟩, (hinto ξ hξ).2, by rwa [← parameterizedDeterminant_eq]⟩
  · obtain ⟨ξ, hξ, rfl⟩ := honto x hx.1 hfx
    exact ⟨ξ, hξ, by rwa [parameterizedDeterminant_eq]⟩

/-! ### Conservation relations -/

-- A vector in the span of the rows of `W` takes the same value at two points with the same image
-- under `W`.
private theorem dotProduct_eq_of_mem_span {W : Matrix (Fin d) (Fin n) ℝ} {w x y : Fin n → ℝ}
    (hw : w ∈ Submodule.span ℝ (Set.range W)) (hxy : W.mulVec x = W.mulVec y) :
    w ⬝ᵥ x = w ⬝ᵥ y := by
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, rfl⟩ := hv
    exact congrFun hxy k
  | zero => simp
  | add a b _ _ ha hb => rw [add_dotProduct, add_dotProduct, ha, hb]
  | smul r a _ ha => rw [smul_dotProduct, smul_dotProduct, ha]

-- At a nonnegative point where species `i` is absent, every term `N_ij v_j(x)` of `f_i(x)` is
-- nonnegative: a reaction consuming species `i` has rate `0`, and the others do not consume it.
-- Main's `ReactionSystem.f_nonneg_of_eq_zero` gives only the sum `f_i(x) ≥ 0`; the siphon
-- criterion (`isSiphon_zeroSet`) needs this termwise form.
private theorem N_mul_v_nonneg {G : ReactionSystem n ℓ} (hG : G.Admissible) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) {i : Fin n} (hi : x i = 0) (j : Fin ℓ) : 0 ≤ G.N i j * G.v x j := by
  simp only [ReactionSystem.N]
  rcases Nat.eq_zero_or_pos (G.α i j) with h | h
  · rw [h, Nat.cast_zero, sub_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hG.2.1 x hx j)
  · rw [hG.2.2 x hx j i hi h, mul_zero]

/-! ### Siphons -/

-- The siphons of a reaction system are those of its place/transition net
-- (`Cslib.PlaceTransitionNet.IsSiphon`). Main's siphons of reaction networks given by complexes
-- (`WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted.IsSiphon`) are on another network
-- type than the reaction systems of the multistationarity criterion.
/-- **Place/transition net of a reaction system.** For a reaction system with $n \ge 1$ species,
reactant coefficients $\alpha$ and product coefficients $\beta$, the place/transition net whose
places are the species and whose transitions are the reactions, with arc weight $\alpha_{ij}$ from
species $i$ to reaction $j$ and $\beta_{ij}$ from reaction $j$ to species $i$. Its siphons are the
siphons of the reaction system: the nonempty sets $Z$ of species such that every reaction producing
a species of $Z$ consumes a species of $Z$. Requiring at least one species, and siphons to be
nonempty, are the readings introduced here.

Source: as defined on the repository page
[Parameter regions for multistationarity via positive parameterizations](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/reaction-network-structure/semidefinite-classification-of-parameter-regions/parameter-regions-for-multistationarity-via-positive-parameterizations.md),
which credits [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
multistationarity* (Propositions 1-2)][conradi2017identifying] (not read; unverified). -/
def petriNet (G : ReactionSystem n ℓ) [NeZero n] : Cslib.PlaceTransitionNet (Fin n) (Fin ℓ) where
  nonempty := ⟨Sum.inl 0⟩
  input := G.α
  output := fun j i => G.β i j

theorem petriNet_input (G : ReactionSystem n ℓ) [NeZero n] (i : Fin n) (j : Fin ℓ) :
    (petriNet G).input i j = G.α i j := by
  rw [petriNet]

theorem petriNet_output (G : ReactionSystem n ℓ) [NeZero n] (j : Fin ℓ) (i : Fin n) :
    (petriNet G).output j i = G.β i j := by
  rw [petriNet]

-- The zero set of a boundary equilibrium is a siphon when the rates are positive where all
-- reactants are present: a reaction producing a species of the zero set and consuming none of it
-- would have a positive rate and make that species' rate of change positive.
private theorem isSiphon_zeroSet [NeZero n] {G : ReactionSystem n ℓ} (hG : G.Admissible)
    (hpos : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ j, (∀ i, 0 < G.α i j → 0 < x i) → 0 < G.v x j)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hfx : G.f x = 0) {i₀ : Fin n} (hi₀ : x i₀ = 0) :
    (petriNet G).IsSiphon {i | x i = 0} := by
  refine ⟨⟨i₀, hi₀⟩, fun j ⟨i, hi, hβ⟩ => ?_⟩
  rw [petriNet_output] at hβ
  by_contra hcon
  simp only [mem_ofPred_eq, petriNet_input, not_exists, not_and, not_lt, Nat.le_zero] at hcon
  have hi : x i = 0 := hi
  have hαj : ∀ k, 0 < G.α k j → 0 < x k := fun k hk => by
    rcases (hx k).eq_or_lt with h | h
    · exact absurd (hcon k h.symm) hk.ne'
    · exact h
  have hvj := hpos x hx j hαj
  -- the term of `f_i(x) = ∑_j (β_ij - α_ij) v_j(x)` at `j` is positive
  have hj : 0 < G.N i j * G.v x j := by
    simp only [ReactionSystem.N]
    rw [hcon i hi, Nat.cast_zero, sub_zero]
    exact mul_pos (Nat.cast_pos.2 hβ) hvj
  have hsum : 0 < ∑ j', G.N i j' * G.v x j' :=
    Finset.sum_pos' (fun j' _ => N_mul_v_nonneg hG hx hi j') ⟨j, Finset.mem_univ j, hj⟩
  have h0 := congrFun hfx i
  simp only [ReactionSystem.f, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
  linarith

/-- **Siphon criterion for the absence of boundary equilibria.** Let a reaction system have
$\mathcal C^1$ rates, nonnegative on the nonnegative orthant, with $v_j(x) = 0$ whenever a reactant
species of reaction $j$ is absent, and with $v_j(x) > 0$ at every nonnegative $x$ at which all
reactant species of reaction $j$ are present; let $W$ be a row-reduced conservation matrix with
pivots. If every minimal siphon $Z$ contains the support of a conservation relation with
nonnegative coefficients, that is, there is $\omega \ne 0$ with $\omega \ge 0$,
$\omega^\top N = 0$ and $\omega_i > 0$ only for $i \in Z$, where a minimal siphon is a siphon of the
place/transition net of the system containing no other siphon, then no class $P_c$ with
$P_c^+ \neq \emptyset$ contains a boundary equilibrium. The positivity of the rates where all
reactants are present, and reading the classes with nonempty interior as those with
$P_c^+ \neq \emptyset$, are the readings introduced here.

Source: as stated on the repository page
[Parameter regions for multistationarity via positive parameterizations](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/reaction-network-structure/semidefinite-classification-of-parameter-regions/parameter-regions-for-multistationarity-via-positive-parameterizations.md),
which credits [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
multistationarity* (Propositions 1-2)][conradi2017identifying] (not read; unverified). -/
theorem noBoundaryEquilibria_of_siphons [NeZero n] {G : ReactionSystem n ℓ} (hG : G.Admissible)
    (hpos : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ j, (∀ i, 0 < G.α i j → 0 < x i) → 0 < G.v x j)
    {W : Matrix (Fin d) (Fin n) ℝ} {piv : Fin d → Fin n}
    (hW : IsRowReducedConservation G.N W piv)
    (hsiph : ∀ Z : Set (Fin n), Minimal (petriNet G).IsSiphon Z → ∃ ω : Fin n → ℝ,
      (∀ i, 0 ≤ ω i) ∧ (∃ i, 0 < ω i) ∧ (∀ j, ∑ i, ω i * G.N i j = 0) ∧ ∀ i, 0 < ω i → i ∈ Z) :
    ∀ c, (posClassSet W c).Nonempty → ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0 := by
  rintro c ⟨y, hy⟩ x hx ⟨i₀, hi₀⟩ hfx
  obtain ⟨Z₀, hZ₀, hmin⟩ := exists_minimal_le_of_wellFoundedLT _ _
    (isSiphon_zeroSet hG hpos hx.1 hfx hi₀)
  obtain ⟨ω, hω, ⟨i₁, hi₁⟩, hωN, hsupp⟩ := hsiph Z₀ hmin
  have heq := dotProduct_eq_of_mem_span (hW.2.2.1 ω hωN) (hx.2.trans hy.2.symm)
  -- `ω` vanishes on the zero set of `x`, but is positive at the positive point `y`
  have hx0 : ω ⬝ᵥ x = 0 := Finset.sum_eq_zero fun i _ => by
    rcases (hω i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [show x i = 0 from hZ₀ (hsupp i h), mul_zero]
  have hy0 : 0 < ω ⬝ᵥ y := Finset.sum_pos' (fun i _ => mul_nonneg (hω i) (hy.1 i).le)
    ⟨i₁, Finset.mem_univ _, mul_pos hi₁ (hy.1 i₁)⟩
  linarith

/-! ### Dissipativity -/

-- A nonnegative point with `ω · x ≤ V` for positive weights `ω` has norm at most
-- `∑ᵢ max V 0 / ωᵢ`.
private theorem norm_le_of_dotProduct_le {ω x : Fin n → ℝ} (hω : ∀ i, 0 < ω i)
    (hx : ∀ i, 0 ≤ x i) {V : ℝ} (hV : ω ⬝ᵥ x ≤ V) : ‖x‖ ≤ ∑ i, max V 0 / ω i := by
  have hnn : ∀ k, 0 ≤ max V 0 / ω k := fun k => div_nonneg (le_max_right _ _) (hω k).le
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => hnn k)).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hx i)]
  calc x i ≤ max V 0 / ω i := by
        rw [le_div_iff₀ (hω i), mul_comm]
        exact (Finset.single_le_sum (f := fun k => ω k * x k)
          (fun k _ => mul_nonneg (hω k).le (hx k)) (Finset.mem_univ i)).trans
          (hV.trans (le_max_left _ _))
    _ ≤ ∑ k, max V 0 / ω k :=
        Finset.single_le_sum (f := fun k => max V 0 / ω k) (fun k _ => hnn k) (Finset.mem_univ i)

-- Along a solution on an order-connected set of times containing `0` that starts in the class
-- `P_c`, the solution stays in `P_c` at later times: the nonnegative orthant is invariant since the
-- field points into it on its faces, and `W x` is constant since `W N = 0`. Main's
-- `ReactionSystem.IsTrajectory.nonneg` and `ReactionSystem.IsTrajectory.mulVec_eq` need a
-- trajectory on all of `[0, ∞)`; this is used on the interval of a maximal solution.
private theorem mem_classSet {G : ReactionSystem n ℓ} (hG : G.Admissible)
    {W : Matrix (Fin d) (Fin n) ℝ} (hWN : W * G.N = 0) {I : Set ℝ}
    (hI : I.OrdConnected) (h0 : (0 : ℝ) ∈ I) {y : ℝ → Fin n → ℝ}
    (hy : ∀ t ∈ I, HasDerivAt y (G.f (y t)) t) {c : Fin d → ℝ} (hy0 : y 0 ∈ classSet W c)
    {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) : y t ∈ classSet W c := by
  refine ⟨MathlibExt.Analysis.ODE.preserves_nonnegative_of_lipschitzOnWith_of_inward
    (f := fun _ => G.f) hI (fun _ _ _ _ _ R => ?_)
    (fun _ _ z hz i hi => ReactionSystem.f_nonneg_of_eq_zero hG hz hi)
    (fun s hs => (hy s hs).hasDerivWithinAt) h0 hy0.1 t ht ht0, ?_⟩
  · obtain ⟨L, hL⟩ := ((ReactionSystem.contDiff_f hG).contDiffOn
      (s := closedBall (0 : Fin n → ℝ) R)).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
    exact ⟨L, fun _ _ => hL⟩
  · rw [← hy0.2]
    funext k
    have hsub : Icc 0 t ⊆ I := hI.out h0 ht
    have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => W.mulVec (y s) k) 0 s := fun s hs => by
      have h := HasDerivAt.fun_sum (u := Finset.univ)
        fun j _ => (hasDerivAt_pi.1 (hy s (hsub hs)) j).const_mul (W k j)
      have hz' : ∑ j, W k j * G.f (y s) j = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun (mulVec_f_eq_zero hWN (y s)) k
      rw [hz'] at h
      simpa [Matrix.mulVec, dotProduct] using h
    rcases ht0.eq_or_lt with h | h
    · rw [← h]
    · obtain ⟨ξ, -, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => W.mulVec (y s) k) (fun _ => 0) h
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => hd s (Ioo_subset_Icc_self hs))
      rw [eq_div_iff (by linarith)] at hslope
      linarith

/-- **Dissipativity from a decreasing weighted sum.** Let a reaction system have
$\mathcal C^1$ rates, nonnegative on the nonnegative orthant, with $v_j(x) = 0$ whenever a reactant
species of reaction $j$ is absent, and let the rows of $W$ be conservation relations, $W N = 0$.
If for every $c$ with $P_c^+ \neq \emptyset$ there are $\omega_c \in \mathbb{R}^n_{>0}$ and
$R > 0$ with $\omega_c \cdot f(x) < 0$ for all $x \in P_c$ with $\lVert x \rVert > R$, where
$\lVert x \rVert$ is the maximum norm, then the semiflow is dissipative: every point of such a
class starts a solution on $[0, \infty)$, and there is a compact subset of the class that every such
solution eventually enters. The page asks for $\omega_c$ and $R$ for every $c$; the statement here
does not require them for the classes with $P_c^+ = \emptyset$.

Source: as stated on the repository page
[Parameter regions for multistationarity via positive parameterizations](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/reaction-network-structure/semidefinite-classification-of-parameter-regions/parameter-regions-for-multistationarity-via-positive-parameterizations.md),
which credits [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
multistationarity* (Propositions 1-2)][conradi2017identifying] (not read; unverified). -/
theorem dissipative_of_lyapunov {G : ReactionSystem n ℓ} (hG : G.Admissible)
    {W : Matrix (Fin d) (Fin n) ℝ} (hWN : W * G.N = 0)
    (h : ∀ c, (posClassSet W c).Nonempty → ∃ ω : Fin n → ℝ, (∀ i, 0 < ω i) ∧
      ∃ R > 0, ∀ x ∈ classSet W c, R < ‖x‖ → ω ⬝ᵥ G.f x < 0) :
    G.Dissipative W := by
  have hfC : ContDiff ℝ 1 G.f := ReactionSystem.contDiff_f hG
  intro c hc
  obtain ⟨ω, hω, R, -, hneg⟩ := h c hc
  set C := (∑ i, ω i) * R + 1 with hC
  -- points of the class with `ω · x ≥ C` lie outside the ball of radius `R`
  have hout : ∀ x ∈ classSet W c, C ≤ ω ⬝ᵥ x → R < ‖x‖ := fun x _ hCx => by
    by_contra hle
    push Not at hle
    have : ω ⬝ᵥ x ≤ (∑ i, ω i) * R := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((le_abs_self (x i)).trans ((norm_le_pi_norm x i).trans hle)) (hω i).le
    linarith
  -- the sublevel sets of `ω · x` in the class are compact
  have hcpt : ∀ V : ℝ, IsCompact {x | x ∈ classSet W c ∧ ω ⬝ᵥ x ≤ V} := fun V => by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {x : Fin n → ℝ | W.mulVec x = c} :=
        isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_const
      have h3 : IsClosed {x : Fin n → ℝ | ω ⬝ᵥ x ≤ V} :=
        isClosed_le (continuous_const.dotProduct continuous_id) continuous_const
      convert (h1.inter h2).inter h3 using 1
      ext x
      simp [classSet, and_assoc]
    · exact (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)).2 ⟨_, fun x hx =>
        mem_closedBall_zero_iff.2 (norm_le_of_dotProduct_le hω hx.1.1 hx.2)⟩
  -- on a band `C ≤ ω · x ≤ V` of the class, `ω · f` is at most a negative constant
  have hband : ∀ V : ℝ, ∃ ε > 0, ∀ x ∈ classSet W c, C ≤ ω ⬝ᵥ x → ω ⬝ᵥ x ≤ V →
      ω ⬝ᵥ G.f x ≤ -ε := fun V => by
    set B := {x | x ∈ classSet W c ∧ ω ⬝ᵥ x ≤ V} ∩ {x | C ≤ ω ⬝ᵥ x} with hB
    have hBc : IsCompact B := (hcpt V).inter_right
      (isClosed_le continuous_const (continuous_const.dotProduct continuous_id))
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · refine ⟨1, one_pos, fun x hx h1 h2 => absurd (show x ∈ B from ⟨⟨hx, h2⟩, h1⟩) ?_⟩
      rw [hBe]
      exact id
    · obtain ⟨x₁, hx₁, hmax⟩ := hBc.exists_isMaxOn hBne
        (continuous_const.dotProduct hfC.continuous).continuousOn
      have hneg₁ : ω ⬝ᵥ G.f x₁ < 0 := hneg x₁ hx₁.1.1 (hout x₁ hx₁.1.1 hx₁.2)
      exact ⟨-(ω ⬝ᵥ G.f x₁), by linarith, fun x hx h1 h2 => by
        have := isMaxOn_iff.1 hmax x ⟨⟨hx, h2⟩, h1⟩
        linarith⟩
  -- the derivative of `ω · y` along a solution
  have hdot : ∀ (y : ℝ → Fin n → ℝ) (t : ℝ), HasDerivAt y (G.f (y t)) t →
      HasDerivAt (fun s => ω ⬝ᵥ y s) (ω ⬝ᵥ G.f (y t)) t := fun y t hyt => by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 hyt i).const_mul (ω i)
    simpa [dotProduct] using h
  -- along a solution in the class, `ω · y` stays below `max (ω · y 0) C`
  have hbar : ∀ I : Set ℝ, I.OrdConnected → (0 : ℝ) ∈ I → ∀ y : ℝ → Fin n → ℝ,
      (∀ t ∈ I, HasDerivAt y (G.f (y t)) t) → y 0 ∈ classSet W c → ∀ t ∈ I, 0 ≤ t →
        y t ∈ classSet W c ∧ ω ⬝ᵥ y t ≤ max (ω ⬝ᵥ y 0) C := by
    intro I hI h0 y hy hy0 t ht ht0
    have hcls : ∀ s ∈ I, 0 ≤ s → y s ∈ classSet W c := fun s hs hs0 =>
      mem_classSet hG hWN hI h0 hy hy0 hs hs0
    have hsub : Icc 0 t ⊆ I := hI.out h0 ht
    refine ⟨hcls t ht ht0, MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub
      (f := fun s => ω ⬝ᵥ y s) (f' := fun s => ω ⬝ᵥ G.f (y s)) (L := 0) (T := t)
      (fun s hs => hdot y s (hy s (hsub hs))) (le_max_left _ _) (fun s hs h1 _ => ?_) t
      ⟨ht0, le_rfl⟩⟩
    have hs' := hcls s (hsub (Ico_subset_Icc_self hs)) hs.1
    rw [zero_mul]
    exact (hneg _ hs' (hout _ hs' ((le_max_right _ _).trans h1.le))).le
  refine ⟨{x | x ∈ classSet W c ∧ ω ⬝ᵥ x ≤ C}, fun x hx => hx.1, hcpt C, fun x₀ hx₀ =>
    ⟨?_, fun y hy => ?_⟩⟩
  · -- every point of the class starts a solution on `[0, ∞)`: the maximal solution stays bounded
    obtain ⟨J, x, hx0, -, h0J, hJc, hxd, hexit⟩ :=
      MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
        (fun p : ℝ × (Fin n → ℝ) => G.f p.2) 0 x₀ isOpen_univ trivial
        (hfC.continuous.comp continuous_snd).continuousOn fun p _ => by
          obtain ⟨L, hL⟩ := (hfC.contDiffOn (s := closedBall p.2 1)).exists_lipschitzOnWith
            one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
          refine ⟨L, univ ×ˢ closedBall p.2 1,
            prod_mem_nhds univ_mem (closedBall_mem_nhds _ one_pos), ?_⟩
          rintro t u w ⟨⟨-, hu⟩, -⟩ ⟨⟨-, hw⟩, -⟩
          exact hL.dist_le_mul u hu w hw
    have hJ : J.OrdConnected := ⟨fun a ha b hb => hJc a ha b hb⟩
    have hd : ∀ t ∈ J, HasDerivAt x (G.f (x t)) t := fun t ht => (hxd t ht).2
    have hx0' : x 0 ∈ classSet W c := by rw [hx0]; exact hx₀
    have hb : ∀ t ∈ J, 0 ≤ t → ‖x t‖ ≤ ∑ i, max (max (ω ⬝ᵥ x₀) C) 0 / ω i :=
      fun t ht ht0 => by
        obtain ⟨hcl, hle⟩ := hbar J hJ h0J x hd hx0' t ht ht0
        rw [hx0] at hle
        exact norm_le_of_dotProduct_le hω hcl.1 hle
    have hglobal : Ici 0 ⊆ J := by
      intro T hT0
      by_contra hTJ
      obtain ⟨⟨c', hcJ, hc'⟩, -⟩ := hexit (Icc 0 T ×ˢ
        closedBall 0 (∑ i, max (max (ω ⬝ᵥ x₀) C) 0 / ω i))
        (isCompact_Icc.prod (isCompact_closedBall _ _)) (subset_univ _)
      have htJ : max c' 0 ∈ J := by rcases max_choice c' 0 with h | h <;> rw [h] <;> assumption
      have htT : max c' 0 ≤ T := by
        by_contra hgt
        exact hTJ (hJc 0 h0J _ htJ ⟨hT0, (not_le.1 hgt).le⟩)
      exact hc' _ htJ (le_max_left _ _) ⟨⟨le_max_right _ _, htT⟩,
        mem_closedBall_zero_iff.2 (hb _ htJ (le_max_right _ _))⟩
    exact ⟨x, hx0, fun t ht => hd t (hglobal ht)⟩
  · -- every solution from the class eventually enters the compact set
    obtain ⟨hy0, hyd⟩ := hy
    have hyd' : ∀ t ∈ Ici (0 : ℝ), HasDerivAt y (G.f (y t)) t := fun t ht => hyd t ht
    have hy0' : y 0 ∈ classSet W c := by rw [hy0]; exact hx₀
    obtain ⟨ε, hε, hεneg⟩ := hband (max (ω ⬝ᵥ x₀) C)
    have hev := MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le (t₀ := 0)
      (L := C) (f := fun s => ω ⬝ᵥ y s) (f' := fun s => ω ⬝ᵥ G.f (y s)) hε
      (fun t ht => hdot y t (hyd t ht.le)) fun t ht hCt => by
        obtain ⟨hcl, hle⟩ := hbar (Ici 0) ordConnected_Ici self_mem_Ici y hyd' hy0' t ht.le ht.le
        rw [hy0] at hle
        exact hεneg _ hcl hCt hle
    filter_upwards [hev, eventually_ge_atTop 0] with t h1 h2
    exact ⟨(hbar (Ici 0) ordConnected_Ici self_mem_Ici y hyd' hy0' t h2 h2).1, h1⟩

/-- **Conservative reaction systems are dissipative.** Let a reaction system have $\mathcal C^1$
rates, nonnegative on the nonnegative orthant, with $v_j(x) = 0$ whenever a reactant species of
reaction $j$ is absent, and let $W$ be a row-reduced conservation matrix with pivots. If there is a
conservation law with positive coefficients, $\omega \in \mathbb{R}^n_{>0}$ with
$\omega^\top N = 0$, the semiflow is dissipative.

Source: as stated on the repository page
[Parameter regions for multistationarity via positive parameterizations](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/reaction-network-structure/semidefinite-classification-of-parameter-regions/parameter-regions-for-multistationarity-via-positive-parameterizations.md),
which credits [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
multistationarity* (Propositions 1-2)][conradi2017identifying] (not read; unverified). -/
theorem dissipative_of_conservative {G : ReactionSystem n ℓ} (hG : G.Admissible)
    {W : Matrix (Fin d) (Fin n) ℝ} {piv : Fin d → Fin n} (hW : IsRowReducedConservation G.N W piv)
    {ω : Fin n → ℝ} (hω : ∀ i, 0 < ω i) (hωN : ∀ j, ∑ i, ω i * G.N i j = 0) :
    G.Dissipative W := by
  refine dissipative_of_lyapunov hG hW.2.1 fun c ⟨y, hy⟩ => ⟨ω, hω,
    ∑ i, max (ω ⬝ᵥ y) 0 / ω i + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ =>
      div_nonneg (le_max_right _ _) (hω i).le) one_pos, fun x hx hR => absurd hR (not_lt.2 ?_)⟩
  have heq := dotProduct_eq_of_mem_span (hW.2.2.1 ω hωN) (hx.2.trans hy.2.symm)
  exact (norm_le_of_dotProduct_le hω hx.1 heq.le).trans (le_add_of_nonneg_right zero_le_one)

end Domains.Biology.Biophysics.MultistationarityPositiveParameterization
