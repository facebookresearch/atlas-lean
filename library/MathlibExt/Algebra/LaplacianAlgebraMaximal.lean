/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Laplacian algebras of polynomials are maximal (Radeschi's question)

F. Morgan and P. Pansu, A List of Open Problems in Differential Geometry (2018), Question 23 (M.
Radeschi, Spherical submetries): is every Laplacian algebra of polynomials maximal?
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

namespace MathlibExt.Algebra.LaplacianAlgebraMaximalAMR67Problem0023Wanted

/-!
Source: F. Morgan and P. Pansu, A List of Open Problems in Differential Geometry (2018), Question 23
(M. Radeschi, Spherical submetries). UnsolvedMath record UM-06800023 (`AMR-067-0023`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Definitions from Mendes–Radeschi (GAFA 2020; restated in the resolving paper, §1): a Laplacian
algebra is a subalgebra `A ⊆ ℝ[V]` (unital, Mathlib `Subalgebra`) containing `r² = ∑ xᵢ²` and
preserved by the Laplacian `Δ = ∑ ∂²/∂xᵢ²`; `A` is maximal when `A = B(L(A))`, i.e. every polynomial
constant on the common level sets of `A` (`x ∼ y` iff `g x = g y` for all `g ∈ A`) lies in `A`. `V =
ℝⁿ` with coordinates `x₁, …, xₙ` (any Euclidean space after an orthonormal basis).
-/

/-- The distance-squared polynomial `r² = x₁² + ⋯ + xₙ²` on `ℝⁿ`. -/
noncomputable def radiusSq (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.X i ^ 2

/-- The Laplacian `Δ = ∑ ∂²/∂xᵢ²` on `ℝ[x₁, …, xₙ]`. -/
noncomputable def laplacian {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i f)

/-- A Laplacian algebra: a subalgebra of `ℝ[V]` containing `r²` and preserved by `Δ`. -/
def IsLaplacianAlgebra {n : ℕ} (A : Subalgebra ℝ (MvPolynomial (Fin n) ℝ)) : Prop :=
  radiusSq n ∈ A ∧ ∀ f ∈ A, laplacian f ∈ A

/-- A maximal algebra: every polynomial constant on the common level sets of `A` (the classes of
`x ∼ y ⟺ g x = g y` for all `g ∈ A`) lies in `A`. -/
def IsMaximalAlgebra {n : ℕ} (A : Subalgebra ℝ (MvPolynomial (Fin n) ℝ)) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℝ,
    (∀ x y : Fin n → ℝ, (∀ g ∈ A, MvPolynomial.eval x g = MvPolynomial.eval y g) →
      MvPolynomial.eval x f = MvPolynomial.eval y f) → f ∈ A

/-- Radeschi's question (Morgan–Pansu, Open Problems in Differential Geometry, Question 23),
answered: every Laplacian algebra of real polynomials is maximal. -/
def laplacianAlgebrasMaximal : Prop :=
  ∀ (n : ℕ) (A : Subalgebra ℝ (MvPolynomial (Fin n) ℝ)), IsLaplacianAlgebra A → IsMaximalAlgebra A

/-!
## Proof by weighted orthogonality on the ball

Write `E = ∑ xᵢ ∂ᵢ`. The operator `L = Δ - E² - (n + 4) E` preserves the algebra
and is symmetric for integration with weight `(1 - r²)₊²`. In degree `k` it acts
modulo lower degrees by `-k(k + n + 4)`. The distinct scalars let us promote
orthogonality to algebra elements of bounded degree to orthogonality to the entire
algebra. Stone–Weierstrass on the space of common level sets then finishes the proof.
-/

open MvPolynomial MeasureTheory Filter Topology

noncomputable section

variable {n : ℕ}

local notation "Poly" => MvPolynomial (Fin n) ℝ
local notation "Point" => Fin n → ℝ

private def euler (p : Poly) : Poly := ∑ i, X i * pderiv i p

private def ballOp (p : Poly) : Poly :=
  laplacian p - euler (euler p) - ((n : ℝ) + 4) • euler p

private def rate (n k : ℕ) : ℝ := k * ((k : ℝ) + n + 4)

private lemma pderiv_radiusSq (i : Fin n) : pderiv i (radiusSq n) = 2 * X i := by
  simp [radiusSq, map_sum, pderiv_X, Pi.single_apply]

private lemma euler_mem {A : Subalgebra ℝ Poly} (hA : IsLaplacianAlgebra A)
    {p : Poly} (hp : p ∈ A) : euler p ∈ A := by
  have h : laplacian (radiusSq n * p) - radiusSq n * laplacian p - laplacian (radiusSq n) * p =
      (4 : ℝ) • euler p := by
    simp only [laplacian, euler, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [pderiv_mul, map_add, pderiv_radiusSq, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring
  have hm := A.sub_mem (A.sub_mem (hA.2 _ (A.mul_mem hA.1 hp))
    (A.mul_mem hA.1 (hA.2 _ hp))) (A.mul_mem (hA.2 _ hA.1) hp)
  rw [h] at hm
  simpa using A.smul_mem hm (4 : ℝ)⁻¹

private lemma ballOp_mem {A : Subalgebra ℝ Poly} (hA : IsLaplacianAlgebra A)
    {p : Poly} (hp : p ∈ A) : ballOp p ∈ A :=
  A.sub_mem (A.sub_mem (hA.2 _ hp) (euler_mem hA (euler_mem hA hp)))
    (A.smul_mem (euler_mem hA hp) _)

private lemma coeff_euler (p : Poly) (m : Fin n →₀ ℕ) :
    (euler p).coeff m = ↑(Finsupp.degree m : ℕ) * p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    simp only [euler, X_mul_pderiv_monomial, ← Finset.sum_smul, coeff_smul, coeff_monomial]
    rw [nsmul_eq_mul]
    split
    · subst d
      rw [show Finsupp.degree m = ∑ i, m i from m.sum_fintype (fun _ a ↦ a) (by simp)]
    · simp
  | add p q hp hq =>
    have h : euler (p + q) = euler p + euler q := by
      simp [euler, mul_add, Finset.sum_add_distrib]
    simp [h, hp, hq, mul_add]

private lemma lower_degree (p : Poly) :
    let q := ballOp p + rate n p.totalDegree • p
    q = 0 ∨ q.totalDegree < p.totalDegree := by
  intro q
  have vanish (m : Fin n →₀ ℕ) (hm : p.totalDegree ≤ Finsupp.degree m) : q.coeff m = 0 := by
    have hd : (laplacian p).coeff m = 0 := by
      rw [laplacian, coeff_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_pderiv, coeff_pderiv, coeff_eq_zero_of_totalDegree_lt, zero_mul, zero_mul]
      rw [← Finsupp.degree_apply, map_add, map_add, Finsupp.degree_single]
      omega
    change lcoeff ℝ m (ballOp p + rate n p.totalDegree • p) = 0
    rw [ballOp, map_add, map_sub, map_sub, map_smul, map_smul]
    simp only [lcoeff_apply, hd, coeff_euler, smul_eq_mul, rate]
    rcases hm.eq_or_lt with h | h
    · rw [h]; ring
    · rw [coeff_eq_zero_of_totalDegree_lt h]; ring
  by_cases h : p.totalDegree = 0
  · left
    exact MvPolynomial.ext _ _ fun m ↦ by simpa using vanish m (by rw [h]; exact Nat.zero_le _)
  right
  rw [totalDegree, Finset.sup_lt_iff (Nat.pos_of_ne_zero h)]
  intro m hm
  exact lt_of_not_ge fun hle ↦ (mem_support_iff.mp hm) (vanish m hle)

private lemma ballOp_degree (p : Poly) : (ballOp p).totalDegree ≤ p.totalDegree := by
  let V := restrictTotalDegree (Fin n) ℝ p.totalDegree
  have hp : p ∈ V := (mem_restrictTotalDegree _ _ _).2 le_rfl
  have h : ballOp p + rate n p.totalDegree • p ∈ V := by
    rcases lower_degree p with he | hd
    · rw [he]; exact V.zero_mem
    · exact (mem_restrictTotalDegree _ _ _).2 hd.le
  apply (mem_restrictTotalDegree _ _ _).1
  simpa using V.sub_mem h (V.smul_mem (rate n p.totalDegree) hp)

/-! ### The weight and its first derivatives -/

private def cutoff (x : Point) : ℝ := max (1 - eval x (radiusSq n)) 0

private lemma continuous_cutoff : Continuous (cutoff (n := n)) :=
  (continuous_const.sub (continuous_eval _)).max continuous_const

private lemma cutoff_eq_zero {x : Point} (hx : x ∉ Metric.ball (0 : Point) 1) :
    cutoff x = 0 := by
  apply max_eq_right
  apply sub_nonpos.mpr
  by_contra! h
  apply hx
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
  simp only [radiusSq, map_sum, map_pow, eval_X] at h
  intro i
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> nlinarith

private lemma integrable_weight (w : (Point) → ℝ) (hw : Continuous w)
    (hz : ∀ x, x ∉ Metric.closedBall (0 : Point) 1 → w x = 0) : Integrable w :=
  hw.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 1) hz)

private lemma deriv_pos_sq (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max t 0 ^ 2) (2 * max a 0) a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [max_eq_right ha.le, mul_zero]
    apply (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ha] with t ht
    simp [max_eq_right (le_of_lt ht)]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ ↦ max t 0) (𝓝[≠] 0) (𝓝 (2 * max (0 : ℝ) 0)) := by
      simpa using ((continuous_id.max (continuous_const (y := (0 : ℝ)))).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    apply h.congr'
    filter_upwards with t
    rcases le_or_gt t 0 with ht | ht
    · simp [max_eq_right ht]
    · simp [max_eq_left ht.le, sq, ht.ne']
  · rw [max_eq_left ha.le]
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * a) a := by
      simpa [sq, two_mul] using (hasDerivAt_id' a).fun_mul (hasDerivAt_id' a)
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ha] with t ht using congrArg (· ^ 2) (max_eq_left (le_of_lt ht))

private lemma eval_lineDeriv (p : Poly) (x : Point) (i : Fin n) :
    HasLineDerivAt ℝ (fun y ↦ eval y p) (eval x (pderiv i p)) x (Pi.single i 1) := by
  unfold HasLineDerivAt
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p j hp =>
    have hj := (hasDerivAt_const (0 : ℝ) (x j)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single i 1 : Point) j))
    by_cases hij : j = i <;>
      simpa [pderiv_mul, pderiv_X, Pi.single_apply, hij, mul_comm, add_comm] using hp.fun_mul hj

private lemma weight_lineDeriv (x : Point) (i : Fin n) :
    HasLineDerivAt ℝ (fun y ↦ cutoff y ^ 2) (-4 * (cutoff x * x i)) x (Pi.single i 1) := by
  have hd := eval_lineDeriv (radiusSq n) x i
  unfold HasLineDerivAt at hd ⊢
  have h := (deriv_pos_sq _).comp 0 (hd.const_sub 1)
  simp only [Function.comp_def, zero_smul, add_zero, pderiv_radiusSq, map_mul, map_ofNat,
    eval_X] at h
  unfold cutoff
  convert h using 1
  ring

private lemma integrable_moment (k : ℕ) (p : Poly) :
    Integrable (fun x ↦ cutoff x ^ (k + 1) * eval x p) :=
  integrable_weight _ ((continuous_cutoff.pow _).mul (continuous_eval p))
    (fun _ hx ↦ by simp [cutoff_eq_zero fun h ↦ hx (Metric.ball_subset_closedBall h)])

-- The exponent starts at one so all integrands have compact support. The square
-- gives the pairing, and differentiating it leaves the first power of the cutoff.
private def moment (k : ℕ) : Poly →ₗ[ℝ] ℝ where
  toFun p := ∫ x, cutoff x ^ (k + 1) * eval x p
  map_add' p q := by
    simp only [map_add, mul_add]
    exact integral_add (integrable_moment k p) (integrable_moment k q)
  map_smul' c p := by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, RingHom.id_apply, smul_eq_mul]
    simp_rw [mul_left_comm (cutoff _ ^ _) c]
    rw [integral_const_mul]

private lemma moment_pderiv (i : Fin n) (p : Poly) :
    moment 1 (pderiv i p) = 4 * moment 0 (X i * p) := by
  have hi : Integrable (fun x ↦ -4 * (cutoff x * x i) * eval x p) := by
    apply integrable_weight
    · exact (continuous_const.mul (continuous_cutoff.mul (continuous_apply i))).mul
        (continuous_eval p)
    · intro x hx; simp [cutoff_eq_zero fun h ↦ hx (Metric.ball_subset_closedBall h)]
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := Pi.single i 1)
    (f := fun x ↦ cutoff x ^ 2) (g := fun x ↦ eval x p)
    (f' := fun x ↦ -4 * (cutoff x * x i)) (g' := fun x ↦ eval x (pderiv i p))
    hi (integrable_moment 1 _) (integrable_moment 1 _)
    (fun x _ ↦ weight_lineDeriv x i) (fun x _ ↦ eval_lineDeriv p x i)
  change moment 1 _ = -∫ x, -4 * (cutoff x * x i) * eval x p at h
  rw [h]
  simp only [moment, LinearMap.coe_mk, AddHom.coe_mk, map_mul, eval_X, zero_add, pow_one,
    mul_assoc, integral_const_mul, neg_mul, integral_neg, neg_neg]

private lemma moment_radius (p : Poly) :
    moment 0 ((1 - radiusSq n) * p) = moment 1 p := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul, map_sub, map_one, zero_add, pow_one, cutoff]
  rcases le_total (1 - eval x (radiusSq n)) 0 with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

private lemma moment_nondegenerate (p : Poly) (hp : moment 1 (p * p) ≤ 0) : p = 0 := by
  have h : (fun x ↦ cutoff x ^ 2 * eval x (p * p)) = 0 := by
    have hn : 0 ≤ fun x ↦ cutoff x ^ 2 * eval x (p * p) := by
      intro x
      simp only [Pi.zero_apply, map_mul]
      exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    have hp0 : moment 1 (p * p) = 0 := le_antisymm hp (integral_nonneg hn)
    exact Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hn
      (integrable_moment 1 (p * p))).mp hp0)
      ((continuous_cutoff.pow 2).mul (continuous_eval _)) continuous_const
  have h0 : 0 < cutoff (0 : Point) := by simp [cutoff, radiusSq]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (continuous_cutoff.continuousAt
    (lt_mem_nhds h0))
  apply MvPolynomial.funext_set (fun _ ↦ Set.Ioo (-ε) ε)
    (fun _ ↦ Set.Ioo_infinite (by linarith))
  intro x hx
  have hpos : 0 < cutoff x := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    exact fun i ↦ by rw [Real.norm_eq_abs, abs_lt]; exact hx i trivial
  simpa [map_mul, hpos.ne'] using congrFun h x

/-! ### Symmetry by integration by parts -/

-- The radial component of `q (I - x xᵀ) ∇p` has a factor `1 - r²`. This restores
-- the full weight after integration by parts, giving the term `-4 E` in `L`.
private def flux (p q : Poly) (i : Fin n) : Poly := (pderiv i p - X i * euler p) * q

private lemma radial_flux (p q : Poly) :
    ∑ i, X i * flux p q i = (1 - radiusSq n) * (euler p * q) := by
  calc
    _ = ∑ i, ((X i * pderiv i p) * q - X i ^ 2 * (euler p * q)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold flux
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      sub_mul, one_mul]; rfl

private lemma div_flux (p q : Poly) :
    ∑ i, pderiv i (flux p q i) = ballOp p * q + (4 : ℝ) • (euler p * q) +
      (∑ i, pderiv i p * pderiv i q) - euler p * euler q := by
  calc
    _ = ∑ i, (pderiv i (pderiv i p) * q - (X i * pderiv i (euler p)) * q - euler p * q +
        pderiv i p * pderiv i q - euler p * (X i * pderiv i q)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [flux, pderiv_mul, map_sub, pderiv_mul, pderiv_X_self]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
      change laplacian p * q - euler (euler p) * q - n • (euler p * q) + _ -
        euler p * euler q = _
      simp only [ballOp, MvPolynomial.smul_eq_C_mul, map_add, map_natCast, map_ofNat, nsmul_eq_mul]
      ring

private lemma moment_ballOp_mul (p q : Poly) :
    moment 1 (ballOp p * q) = moment 1 (euler p * euler q) -
      moment 1 (∑ i, pderiv i p * pderiv i q) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun (i : Fin n) _ ↦ moment_pderiv i (flux p q i))
  rw [← map_sum, ← Finset.mul_sum, ← map_sum, div_flux, radial_flux, moment_radius,
    map_sub, map_add, map_add, map_smul, smul_eq_mul] at h
  linarith

private lemma ballOp_symmetric (p q : Poly) :
    moment 1 (ballOp p * q) = moment 1 (p * ballOp q) := by
  rw [mul_comm p, moment_ballOp_mul, moment_ballOp_mul, mul_comm (euler p)]
  simp_rw [mul_comm (pderiv _ p)]

/-! ### Orthogonality in finite degree and beyond -/

private lemma exists_projection (V : Submodule ℝ Poly) [FiniteDimensional ℝ V] (f : Poly) :
    ∃ a ∈ V, ∀ q ∈ V, moment 1 ((f - a) * q) = 0 := by
  let pair : Poly →ₗ[ℝ] Module.Dual ℝ V := LinearMap.mk₂ ℝ
    (fun p (q : V) ↦ moment 1 (p * q.val))
    (by intros; rw [add_mul, map_add]) (by intros; rw [smul_mul_assoc, map_smul])
    (by intros; rw [Submodule.coe_add, mul_add, map_add])
    (by intros; rw [Submodule.coe_smul_of_tower, mul_smul_comm, map_smul])
  have hpair (p : Poly) (q : V) : pair p q = moment 1 (p * q.val) := rfl
  have hs : Function.Surjective (pair.comp V.subtype) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp
    rw [injective_iff_map_eq_zero]
    intro a ha
    change pair a.val = 0 at ha
    apply Subtype.ext
    apply moment_nondegenerate
    rw [← hpair a.val a, ha]
    exact le_rfl
  obtain ⟨a, ha⟩ := hs (pair f)
  change pair a.val = pair f at ha
  refine ⟨a, a.property, fun q hq ↦ ?_⟩
  rw [sub_mul, map_sub, ← hpair f ⟨q, hq⟩, ← hpair a.val ⟨q, hq⟩, ha, sub_self]

private lemma rate_strictMono (n : ℕ) : StrictMono (rate n) := by
  intro j k hjk
  have h : (j : ℝ) < k := by exact_mod_cast hjk
  unfold rate
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h.le (by linarith) (by positivity)
    (by exact_mod_cast Nat.zero_lt_of_lt hjk)

-- Lower the degree on either side of the pairing. When the degrees differ, symmetry
-- forces the original pairing to vanish since the two diagonal entries are distinct.
private lemma orthogonal_all {A : Subalgebra ℝ Poly} (hA : IsLaplacianAlgebra A)
    {d : ℕ} (p q : Poly) (hp : p.totalDegree ≤ d) (hq : q ∈ A)
    (ho : ∀ a ∈ A, a.totalDegree ≤ d → moment 1 (p * a) = 0) : moment 1 (p * q) = 0 := by
  induction hk : p.totalDegree + q.totalDegree using Nat.strong_induction_on generalizing p q with
  | ind k ih =>
    by_cases hqd : q.totalDegree ≤ d
    · exact ho q hq hqd
    have h₁ : moment 1 ((ballOp p + rate n p.totalDegree • p) * q) = 0 := by
      rcases lower_degree p with he | hl
      · rw [he, zero_mul, map_zero]
      refine ih _ (Nat.add_lt_add_right hl _ |>.trans_eq hk) _ _ (hl.le.trans hp) hq ?_ rfl
      intro a ha had
      rw [add_mul, smul_mul_assoc, map_add, map_smul, ballOp_symmetric,
        ho _ (ballOp_mem hA ha) ((ballOp_degree a).trans had), ho a ha had, smul_zero, zero_add]
    have h₂ : moment 1 (p * (ballOp q + rate n q.totalDegree • q)) = 0 := by
      rcases lower_degree q with he | hl
      · rw [he, mul_zero, map_zero]
      exact ih _ ((Nat.add_lt_add_left hl _).trans_eq hk) _ _ hp
        (A.add_mem (ballOp_mem hA hq) (A.smul_mem hq _)) ho rfl
    rw [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, ballOp_symmetric] at h₁
    rw [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul] at h₂
    have hne := (rate_strictMono n (hp.trans_lt (lt_of_not_ge hqd))).ne
    exact (mul_eq_zero.mp (show (rate n p.totalDegree - rate n q.totalDegree) *
      moment 1 (p * q) = 0 by linarith)).resolve_left (sub_ne_zero.mpr hne)

/-! ### Approximation on the quotient by common level sets -/

private lemma approximate {A : Subalgebra ℝ Poly} (f : Poly)
    (hf : ∀ x y : Point, (∀ g ∈ A, eval x g = eval y g) → eval x f = eval y f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a ∈ A, ∀ x ∈ Metric.closedBall (0 : Point) 1, ‖eval x a - eval x f‖ < ε := by
  let K := Metric.closedBall (0 : Point) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let φ : K → A → ℝ := fun x a ↦ eval x.val a.val
  have hφ : Continuous φ :=
    continuous_pi fun a ↦ (continuous_eval a.val).comp continuous_subtype_val
  let Y := Set.range φ
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_range hφ)
  let π := Set.rangeFactorization φ
  have hπ : IsQuotientMap π := hφ.rangeFactorization.isClosedMap.isQuotientMap
    hφ.rangeFactorization Set.rangeFactorization_surjective
  have hfact : Function.FactorsThrough (fun x : K ↦ eval x.val f) π := by
    intro x y h
    exact hf _ _ fun a ha ↦ congrFun (congrArg Subtype.val h) ⟨a, ha⟩
  obtain ⟨F, hF⟩ := (Function.factorsThrough_iff _).mp hfact
  have hc : Continuous F := hπ.continuous_iff.mpr
    (hF ▸ (continuous_eval f).comp continuous_subtype_val)
  -- Each element of the algebra is now a coordinate on the compact image.
  let coords : A →ₐ[ℝ] C(↥Y, ℝ) :=
    { toFun := fun a ↦ ⟨fun y ↦ y.val a, (continuous_apply a).comp continuous_subtype_val⟩
      map_zero' := by ext ⟨_, x, rfl⟩; exact map_zero (eval x.val)
      map_one' := by ext ⟨_, x, rfl⟩; exact map_one (eval x.val)
      map_add' := by intros; ext ⟨_, x, rfl⟩; exact map_add (eval x.val) _ _
      map_mul' := by intros; ext ⟨_, x, rfl⟩; exact map_mul (eval x.val) _ _
      commutes' := by intro c; ext ⟨_, x, rfl⟩; exact eval_C (f := x.val) c }
  have hsep : coords.range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨a, ha⟩ := Function.ne_iff.mp (mt Subtype.ext hxy)
    exact ⟨coords a, ⟨coords a, ⟨a, rfl⟩, rfl⟩, ha⟩
  obtain ⟨⟨g, a, rfl⟩, ha⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      coords.range hsep ⟨F, hc⟩ ε hε
  refine ⟨a.val, a.property, fun x hx ↦ ?_⟩
  have h := ((coords a - (⟨F, hc⟩ : C(↥Y, ℝ))).norm_coe_le_norm (π ⟨x, hx⟩)).trans_lt ha
  change ‖eval x a.val - F (π ⟨x, hx⟩)‖ < ε at h
  rwa [← Function.comp_apply (f := F) (g := π), ← hF] at h

private lemma orthogonal_limit {A : Subalgebra ℝ Poly} (p f : Poly)
    (ho : ∀ a ∈ A, moment 1 (p * a) = 0)
    (hf : ∀ x y : Point, (∀ g ∈ A, eval x g = eval y g) → eval x f = eval y f) :
    moment 1 (p * f) = 0 := by
  let w := fun x ↦ ‖cutoff x ^ 2 * eval x p‖
  have hw : Integrable w := (integrable_moment 1 p).norm
  have bound (ε : ℝ) (hε : 0 < ε) : ‖moment 1 (p * f)‖ ≤ (∫ x, w x) * ε := by
    obtain ⟨a, ha, he⟩ := approximate f hf ε hε
    have h : moment 1 (p * (a - f)) = -moment 1 (p * f) := by
      rw [mul_sub, map_sub, ho _ ha, zero_sub]
    rw [← norm_neg, ← h, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_moment 1 (p * (a - f))).norm (hw.mul_const ε) ?_)
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Point) 1
    · change ‖cutoff x ^ 2 * eval x (p * (a - f))‖ ≤ w x * ε
      rw [map_mul, map_sub, ← mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_left (he x hx).le (norm_nonneg _)
    · simp [w, cutoff_eq_zero fun h ↦ hx (Metric.ball_subset_closedBall h)]
  have ht : Tendsto (fun ε : ℝ ↦ (∫ x, w x) * ε) (𝓝[>] 0) (𝓝 ((∫ x, w x) * 0)) :=
    (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ hε ↦ bound _ hε)
  simpa using h

end

/--
Resolved true: Mendes and Radeschi proved that every Laplacian algebra `A ⊆ ℝ[V]` (containing `r²`
and preserved by `Δ`) is maximal, i.e. contains every polynomial constant on its common level sets
(Theorem A), as conjectured in their GAFA paper. Source: F. Morgan and P. Pansu, A List of Open
Problems in Differential Geometry (2018), Question 23 (M. Radeschi, Spherical submetries);
resolution: R. A. E. Mendes and M. Radeschi, Maximality of Laplacian algebras, with applications to
Invariant Theory, Ann. Mat. Pura Appl. (4) 202 (2023), 1011-1031, arXiv:2012.07914, Theorem A: let A
⊆ ℝ[V] be a Laplacian algebra; then A is maximal (Laplacian: contains r² and is preserved by Δ;
maximal: A = B(L(A)), §2 definitions), https://arxiv.org/abs/2012.07914.
-/
public theorem laplacianAlgebrasMaximal_holds : laplacianAlgebrasMaximal := by
  intro n A hA f hf
  let V := restrictTotalDegree (Fin n) ℝ f.totalDegree
  obtain ⟨a, ⟨ha, had⟩, ho⟩ := exists_projection (A.toSubmodule ⊓ V) f
  have hd : (f - a).totalDegree ≤ f.totalDegree :=
    (mem_restrictTotalDegree _ _ _).mp (V.sub_mem ((mem_restrictTotalDegree _ _ _).mpr le_rfl) had)
  have hall : ∀ q ∈ A, moment 1 ((f - a) * q) = 0 := fun q hq ↦
    orthogonal_all hA _ q hd hq fun b hb hbd ↦ ho b ⟨hb, (mem_restrictTotalDegree _ _ _).mpr hbd⟩
  have he : f - a = 0 := by
    apply moment_nondegenerate
    rw [mul_sub, map_sub, orthogonal_limit _ _ hall hf, hall a ha, sub_zero]
  exact (sub_eq_zero.mp he).symm ▸ ha

end MathlibExt.Algebra.LaplacianAlgebraMaximalAMR67Problem0023Wanted
