/-
Copyright (c) 2026 Naveen Raj Govindaraj. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Naveen Raj Govindaraj
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice

/-!
# Max-margin directions and gradient descent on separable data

Definitions for the implicit bias of gradient descent on linearly separable data, following
Soudry, Hoffer, Nacson, Gunasekar and Srebro, *The Implicit Bias of Gradient Descent on Separable
Data* (JMLR 2018, arXiv:1710.10345).

The data are given as per-sample vectors `z i` (for a labelled sample `(x i, y i)` with
`y i = ±1`, take `z i = -y i • x i`), and losses are written in the variable `s = ⟪w, z i⟫`,
so the source's `u = y i ⟪w, x i⟫` is `-s`.

## Main definitions

* `margin z w`: the smallest value of `-⟪w, z i⟫`.
* `Separable z`: some `u` has `⟪u, z i⟫ < 0` for every `i`.
* `IsMaxMarginDir z u₀`: `u₀` is a unit vector with the largest margin.
* `genLoss φ z`, `gradGenLoss φ' z`, `gdGenFrom φ' z η w₀`: the averaged loss, its gradient and
  gradient descent with constant step `η` from `w₀`.
* `HasTightExpTail`, `IsSmoothTailLoss`: the source's tight exponential tail and the loss class
  of its Theorem 3.

## Main statements

* `exists_pos_margin`: separable data have a direction of positive margin.
* `exists_dual_weights`: the max-margin direction is a nonnegative combination of the `-z i`
  supported on the support vectors.
-/

open Filter Topology
open scoped RealInnerProductSpace

@[expose] public section

namespace Cslib.MachineLearning.ImplicitBias

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- Margin of `w` on signed data `z`: the smallest value of `-⟪w, z i⟫`. -/
noncomputable def margin (z : Fin n → V) (w : V) : ℝ :=
  Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩
    fun i => -⟪w, z i⟫

/-- The data is linearly separable: some `u` has `⟪u, z i⟫ < 0` for every `i`. -/
def Separable (z : Fin n → V) : Prop :=
  ∃ u : V, ∀ i, ⟪u, z i⟫ < 0

/-- `u₀` is a max-margin direction: a unit vector whose margin is the largest
among all vectors of norm at most one. -/
def IsMaxMarginDir (z : Fin n → V) (u₀ : V) : Prop :=
  ‖u₀‖ = 1 ∧ ∀ u : V, ‖u‖ ≤ 1 → margin z u ≤ margin z u₀

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The margin is below every individual value `-⟪w, z i⟫`. -/
theorem margin_le (z : Fin n → V) (w : V) (i : Fin n) : margin z w ≤ -⟪w, z i⟫ := by
  unfold margin
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- A number is below the margin iff it is below every value `-⟪w, z i⟫`. -/
theorem le_margin_iff (z : Fin n → V) (w : V) (a : ℝ) :
    a ≤ margin z w ↔ ∀ i, a ≤ -⟪w, z i⟫ := by
  constructor
  · intro h i
    exact le_trans h (margin_le z w i)
  · intro h
    unfold margin
    exact (Finset.le_inf'_iff _ _).mpr fun i _ => h i

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- A number is strictly below the margin iff it is strictly below every `-⟪w, z i⟫`. -/
theorem lt_margin_iff (z : Fin n → V) (w : V) (a : ℝ) :
    a < margin z w ↔ ∀ i, a < -⟪w, z i⟫ := by
  constructor
  · intro h i
    exact lt_of_lt_of_le h (margin_le z w i)
  · intro h
    unfold margin
    exact (Finset.lt_inf'_iff _).mpr fun i _ => h i

/-- On separable data some vector of norm at most one has positive margin. -/
theorem exists_pos_margin (z : Fin n → V) (hsep : Separable z) :
    ∃ u : V, ‖u‖ ≤ 1 ∧ 0 < margin z u := by
  obtain ⟨u, hu⟩ := hsep
  have hu0 : u ≠ 0 := by
    rintro rfl
    have h := hu ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    rw [inner_zero_left] at h
    exact lt_irrefl 0 h
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hunit : ‖(‖u‖⁻¹ • u)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  refine ⟨‖u‖⁻¹ • u, hunit.le, ?_⟩
  rw [lt_margin_iff]
  intro i
  rw [real_inner_smul_left]
  have h := mul_pos (inv_pos.mpr hpos) (neg_pos.mpr (hu i))
  rw [mul_neg] at h
  exact h

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The loss `(1/n) ∑ φ ⟪w, z i⟫` for a per-sample loss `φ`. -/
noncomputable def genLoss (φ : ℝ → ℝ) (z : Fin n → V) (w : V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, φ ⟪w, z i⟫

/-- The gradient of `genLoss φ`, written out with the derivative `φ'` of `φ`:
`(1/n) ∑ φ' ⟪w, z i⟫ • z i`. -/
noncomputable def gradGenLoss (φ' : ℝ → ℝ) (z : Fin n → V) (w : V) : V :=
  (n : ℝ)⁻¹ • ∑ i, φ' ⟪w, z i⟫ • z i

/-- Gradient descent on `genLoss φ` from `w₀` with constant step `η`; it depends on `φ` only
through its derivative `φ'`. -/
noncomputable def gdGenFrom (φ' : ℝ → ℝ) (z : Fin n → V) (η : ℝ) (w₀ : V) : ℕ → V
  | 0 => w₀
  | t + 1 => gdGenFrom φ' z η w₀ t - η • gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

theorem gdGenFrom_zero (φ' : ℝ → ℝ) (z : Fin n → V) (η : ℝ) (w₀ : V) :
    gdGenFrom φ' z η w₀ 0 = w₀ := rfl

theorem gdGenFrom_succ (φ' : ℝ → ℝ) (z : Fin n → V) (η : ℝ) (w₀ : V) (t : ℕ) :
    gdGenFrom φ' z η w₀ (t + 1)
      = gdGenFrom φ' z η w₀ t - η • gradGenLoss φ' z (gdGenFrom φ' z η w₀ t) := rfl

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

private theorem sum_mul_neg (α x : Fin n → ℝ) : ∑ i, α i * (-x i) = -∑ i, α i * x i := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- With `u₀ = -∑ α i • z i`: `⟪u, u₀⟫ = -∑ α i ⟪u, z i⟫`. -/
private theorem inner_cert (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ} (hrep : u₀ = -∑ i, α i • z i)
    (u : V) : inner ℝ u u₀ = -∑ i, α i * inner ℝ u (z i) := by
  rw [hrep, inner_neg_right, inner_sum]
  simp only [real_inner_smul_right]

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- The weighted combination `-∑ l i • z i`. -/
private noncomputable def wsum (z : Fin n → V) (l : Fin n → ℝ) : V := -∑ i, l i • z i

private theorem isLinearMap_wsum (z : Fin n → V) : IsLinearMap ℝ (wsum z) where
  map_add l m := by
    simp only [wsum, Pi.add_apply, add_smul, Finset.sum_add_distrib, neg_add]
  map_smul c l := by
    unfold wsum
    rw [smul_neg, Finset.smul_sum]
    refine neg_inj.mpr (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]

private theorem continuous_wsum (z : Fin n → V) : Continuous (wsum z) := by
  have h : Continuous fun l : Fin n → ℝ => -∑ i, l i • z i :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).neg
  exact h

private theorem wsum_single (z : Fin n → V) (i : Fin n) : wsum z (Pi.single i 1) = -z i := by
  unfold wsum
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The point of smallest norm among the convex combinations of the `-z i`: weights `l` and
the point `p = -∑ l i • z i` with `‖p‖² ≤ -⟪p, z i⟫` for every `i`. -/
theorem exists_min_norm_comb [NeZero n] (z : Fin n → V) :
    ∃ (l : Fin n → ℝ) (p : V), (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ p = -∑ i, l i • z i ∧
      ∀ i, ‖p‖ ^ 2 ≤ -inner ℝ p (z i) := by
  set S : Set (Fin n → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1} with hS
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((Metric.isBounded_Icc (0 : Fin n → ℝ) 1).subset fun l hl => ⟨hl.1, fun i => ?_⟩)
    · have e : S = (⋂ i : Fin n, {l : Fin n → ℝ | (0 : ℝ) ≤ l i}) ∩
          {l : Fin n → ℝ | ∑ i, l i = 1} := by
        ext l
        simp [hS]
      rw [e]
      exact (isClosed_iInter fun i : Fin n =>
          isClosed_le continuous_const (continuous_apply (A := fun _ : Fin n => ℝ) i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ =>
          continuous_apply (A := fun _ : Fin n => ℝ) i) continuous_const)
    · change l i ≤ 1
      rw [← hl.2]
      exact Finset.single_le_sum (fun j _ => hl.1 j) (Finset.mem_univ i)
  have hSv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
  have hK : IsCompact (wsum z '' S) := hSc.image (continuous_wsum z)
  have hC : Convex ℝ (wsum z '' S) := hSv.is_linear_image (isLinearMap_wsum z)
  have hmem : ∀ i : Fin n, -z i ∈ wsum z '' S := fun i =>
    ⟨Pi.single i 1, ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩, wsum_single z i⟩
  have hne : (wsum z '' S).Nonempty :=
    ⟨_, hmem ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hC 0
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hC hp).mp hmin
  obtain ⟨l, hl, hlp⟩ := hp
  refine ⟨l, p, hl.1, hl.2, hlp.symm, fun i => ?_⟩
  have h := hproj (-z i) (hmem i)
  rw [zero_sub, inner_neg_left, inner_sub_right, inner_neg_right,
    real_inner_self_eq_norm_sq] at h
  linarith

/-- **Dual weights of the max-margin direction.** On separable data, a max-margin direction
`u₀` is a nonnegative combination `u₀ = -∑ i, α i • z i`, with weight only on the samples whose
margin `-⟪u₀, z i⟫` equals `margin z u₀` (complementary slackness). Derived here. -/
theorem exists_dual_weights [NeZero n] (z : Fin n → V) (hsep : Separable z) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) :
    ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i) ∧ u₀ = -∑ i, α i • z i ∧
      ∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0 := by
  obtain ⟨hunit, hmax⟩ := hu₀
  obtain ⟨l, p, hl0, hl1, hp, hmin⟩ := exists_min_norm_comb z
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hmax v hv1)
  have hip : inner ℝ u₀ p = -∑ i, l i * inner ℝ u₀ (z i) := inner_cert z hp u₀
  -- `γ ≤ ⟪u₀, p⟫`
  have h2 : margin z u₀ ≤ inner ℝ u₀ p := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        l i * margin z u₀ ≤ l i * (-inner ℝ u₀ (z i)) :=
      fun i _ => mul_le_mul_of_nonneg_left (margin_le z u₀ i) (hl0 i)
    have hs := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul, hl1, one_mul, sum_mul_neg, ← hip] at hs
    exact hs
  -- `⟪u₀, p⟫ ≤ ‖p‖`
  have h3 : inner ℝ u₀ p ≤ ‖p‖ := by
    have h := real_inner_le_norm u₀ p
    rw [hunit, one_mul] at h
    exact h
  have hp0 : 0 < ‖p‖ := lt_of_lt_of_le hγ (le_trans h2 h3)
  -- `‖p‖ ≤ γ`
  have h4 : ‖p‖ ≤ margin z u₀ := by
    have hun : ‖(‖p‖⁻¹ • p)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
    refine le_trans ?_ (hmax _ hun.le)
    rw [le_margin_iff]
    intro i
    rw [real_inner_smul_left]
    have h := mul_le_mul_of_nonneg_left (hmin i) (inv_nonneg.mpr hp0.le)
    have e : ‖p‖⁻¹ * ‖p‖ ^ 2 = ‖p‖ := by
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hp0.ne', one_mul]
    rw [e, mul_neg] at h
    linarith
  have hγp : ‖p‖ = margin z u₀ := le_antisymm h4 (le_trans h2 h3)
  have hin : inner ℝ u₀ p = margin z u₀ := le_antisymm (le_trans h3 hγp.le) h2
  -- equality in Cauchy–Schwarz: `p = γ • u₀`
  have hpu : p = margin z u₀ • u₀ := by
    have e1 : inner ℝ p (margin z u₀ • u₀) = margin z u₀ * margin z u₀ := by
      rw [real_inner_smul_right, real_inner_comm, hin]
    have e2 : ‖margin z u₀ • u₀‖ = margin z u₀ := by
      rw [norm_smul, hunit, mul_one, Real.norm_eq_abs, abs_of_pos hγ]
    have hz : ‖p - margin z u₀ • u₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, e1, e2, hγp]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz))
  have hrep : -∑ i, ((margin z u₀)⁻¹ * l i) • z i = (margin z u₀)⁻¹ • p := by
    rw [hp, smul_neg, Finset.smul_sum]
    refine neg_inj.mpr (Finset.sum_congr rfl fun i _ => ?_)
    rw [mul_smul]
  refine ⟨fun i => (margin z u₀)⁻¹ * l i,
    fun i => mul_nonneg (inv_nonneg.mpr hγ.le) (hl0 i), ?_, fun i => ?_⟩
  · change u₀ = -∑ i, ((margin z u₀)⁻¹ * l i) • z i
    rw [hrep, hpu, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  · change (margin z u₀)⁻¹ * l i * (-inner ℝ u₀ (z i) - margin z u₀) = 0
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ l j * (-inner ℝ u₀ (z j) - margin z u₀) :=
      fun j _ => mul_nonneg (hl0 j) (sub_nonneg.mpr (margin_le z u₀ j))
    have hsum : ∑ j, l j * (-inner ℝ u₀ (z j) - margin z u₀) = 0 := by
      have e : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          l j * (-inner ℝ u₀ (z j) - margin z u₀)
            = l j * (-inner ℝ u₀ (z j)) - l j * margin z u₀ := fun j _ => by ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, sum_mul_neg, ← hip,
        ← Finset.sum_mul, hl1, one_mul, hin, sub_self]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
    rw [mul_assoc, hi, mul_zero]

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- Sample `i` is a support vector for the direction `u₀`: it lies exactly at the margin. -/
def IsSupportVector (z : Fin n → V) (u₀ : V) (i : Fin n) : Prop :=
  -⟪u₀, z i⟫ = margin z u₀

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- `f` has a tight exponential tail with positive constants `c`, `a`, `μp`, `μm`, `up`, `um`:
`f u ≤ c (1 + exp (-μp u)) exp (-a u)` for `u > up` and
`f u ≥ c (1 - exp (-μm u)) exp (-a u)` for `u > um`.

Soudry et al. (2018), Definition 2, with the tail constants named; here `u` is the source's
variable, which is `-s` for the per-sample vectors `z i`. -/
def HasTightExpTail (f : ℝ → ℝ) (c a μp μm up um : ℝ) : Prop :=
  0 < c ∧ 0 < a ∧ 0 < μp ∧ 0 < μm ∧ 0 < up ∧ 0 < um ∧
    (∀ u : ℝ, up < u → f u ≤ c * (1 + Real.exp (-(μp * u))) * Real.exp (-(a * u))) ∧
    (∀ u : ℝ, um < u → c * (1 - Real.exp (-(μm * u))) * Real.exp (-(a * u)) ≤ f u)

end

section

/-- The loss class of the implicit-bias theorem, in the variable `s = -u`: `φ` is positive,
differentiable with derivative `φ'`, strictly increasing, tends to `0` at `-∞`, is `β`-smooth in
the form `φ (s + δ) ≤ φ s + φ' s δ + β / 2 δ ^ 2`, has a derivative bounded below by a positive
constant on every `[S, ∞)`, and `u ↦ φ' (-u)` has a tight exponential tail.

Soudry et al. (2018), Assumptions 2 and 3. The positive lower bound on `φ'` on every `[S, ∞)`
is a hypothesis added here; the source does not state it. -/
structure IsSmoothTailLoss (φ φ' : ℝ → ℝ) (β c a μp μm up um : ℝ) : Prop where
  /-- `φ' s` is the derivative of `φ` at `s`. -/
  hasDeriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s
  /-- The loss is positive. -/
  pos : ∀ s : ℝ, 0 < φ s
  /-- The loss is strictly increasing in `s` (decreasing in the paper's `u`). -/
  deriv_pos : ∀ s : ℝ, 0 < φ' s
  /-- The loss tends to zero in the tail. -/
  tendsto_zero : Tendsto φ atBot (𝓝 0)
  /-- Smoothness: `φ (s + δ) ≤ φ s + φ' s δ + β / 2 δ ^ 2`. -/
  smooth : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2
  /-- Away from the tail the derivative is bounded below by a positive constant. -/
  deriv_lower : ∀ S : ℝ, ∃ m : ℝ, 0 < m ∧ ∀ s : ℝ, S ≤ s → m ≤ φ' s
  /-- Minus the derivative of the paper's loss has a tight exponential tail. -/
  tail : HasTightExpTail (fun u => φ' (-u)) c a μp μm up um

end

end Cslib.MachineLearning.ImplicitBias

end
