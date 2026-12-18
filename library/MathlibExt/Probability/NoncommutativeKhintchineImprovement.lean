/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# A counterexample to the proposed noncommutative Khintchine improvement

Source: A. S. Bandeira, Ten Lectures and Forty-Two Open Problems in the Mathematics of Data Science
(2015-2016), Open Problem 4.1, https://afonsobandeira.wordpress.com/2015/10/25/10l42concentration/.
UnsolvedMath record UM-02800401 (`AMR-027-0401`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Open Problem 4.1 asks to prove or disprove Conjecture 4.21 of the notes. There `σ = ‖∑ₖ Aₖ²‖^{1/2}`
and the weak variance is `σ_* = max_{‖v‖ = 1} (∑ₖ (vᵀ Aₖ v)²)^{1/2}` (Definition 4.15); `‖·‖` is the
spectral norm (`Matrix.Norms.L2Operator`), `≲` means `≤ C ·` with a universal constant `C`, and the
expectation is over independent standard Gaussians `gₖ`. This `σ_*` is the case `w = v` of the weak
variance `σ_*(X) = sup_{‖v‖ = ‖w‖ = 1} (∑ₖ ⟨v, Aₖ w⟩²)^{1/2}` of Bandeira-Boedihardjo-van Handel, so
it is at most `σ_*(X)`.
-/

@[expose] public section

namespace MathlibExt.Probability.NoncommutativeKhintchineImprovementAMR27Problem0401Wanted

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `σ = ‖∑ₖ Aₖ²‖^{1/2}`, with the spectral norm, for arbitrary real `d × d` matrices `Aₖ`. For
symmetric `Aₖ`, `∑ₖ Aₖ² = E[X²]` for the Gaussian series `X = ∑ₖ gₖ Aₖ`, so `σ` is the square root
of the norm of its matrix variance `E[X²]` (Bandeira, equation (36)). Without symmetry, `σ` need
not equal `‖E[XXᵀ]‖^{1/2}`: the single coefficient `A = E₁₂` has `A² = 0`, while
`E[(g A)(g A)ᵀ] = E₁₁`, but the rotation `A = [[0, -1], [1, 0]]` has `A² = -I` and
`E[(g A)(g A)ᵀ] = I`, so both values are `1`. -/
noncomputable def sigma {d n : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt ‖∑ k, A k * A k‖

/-- `σ_* = sup_{‖v‖ = 1} (∑ₖ (vᵀ Aₖ v)²)^{1/2}` for arbitrary real `d × d` matrices `Aₖ` (`0` when
`d = 0`). For symmetric `Aₖ` it is the weak variance of the Gaussian series `∑ₖ gₖ Aₖ` (Bandeira,
Definition 4.15); for nonsymmetric `Aₖ` only the symmetric part of each `Aₖ` enters it. -/
noncomputable def sigmaStar {d n : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⨆ (v : Fin d → ℝ) (_ : ∑ i, v i ^ 2 = 1), Real.sqrt (∑ k, (v ⬝ᵥ (A k *ᵥ v)) ^ 2)

/-- Bandeira's Conjecture 4.21, with a positive answer: there is a universal `C` such that for all
real symmetric `A₁, …, Aₙ ∈ ℝ^{d × d}` and independent standard Gaussians `gₖ`,
`E ‖∑ₖ gₖ Aₖ‖ ≤ C (σ + (log d)^{1/2} σ_*)`. -/
def noncommutativeKhintchineImprovement : Prop :=
  ∃ C : ℝ, ∀ (d n : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ), (∀ k, (A k).IsSymm) →
    ∫ g, ‖∑ k, g k • A k‖ ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      C * (sigma A + Real.sqrt (Real.log d) * sigmaStar A)

open Finset

section Arrow

variable {D J B : Type*} [DecidableEq D] [DecidableEq J]

-- On every fiber, exchange the center and leaf j, and kill the other leaves.
private def arrow (e : D ≃ Option J × B) (j : J) : Matrix D D ℝ := fun x y =>
  if (e x).1 = none then (if y = e.symm (some j, (e x).2) then 1 else 0)
  else if (e x).1 = some j then (if y = e.symm (none, (e x).2) then 1 else 0) else 0

private lemma arrow_symm (e : D ≃ Option J × B) (j : J) : (arrow e j).IsSymm := by
  classical
  ext x y
  obtain ⟨⟨a, b⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨c, d⟩, rfl⟩ := e.symm.surjective y
  cases a <;> cases c <;> simp [arrow, Matrix.transpose_apply, eq_comm] <;> split_ifs <;> aesop

private lemma arrow_row [Fintype D] (e : D ≃ Option J × B) (j : J) (v : D → ℝ)
    (a : Option J) (b : B) :
    (arrow e j *ᵥ v) (e.symm (a, b)) = if a = none then v (e.symm (some j, b))
      else if a = some j then v (e.symm (none, b)) else 0 := by
  classical
  by_cases h : a = none <;> by_cases h' : a = some j <;>
    simp [Matrix.mulVec, dotProduct, arrow, h, h', ite_mul]

omit [DecidableEq D] [DecidableEq J] in
private lemma slice_sum [Fintype D] [Fintype J] [Fintype B] (e : D ≃ Option J × B) (f : D → ℝ) :
    ∑ x, f x = (∑ b, f (e.symm (none, b))) + ∑ j, ∑ b, f (e.symm (some j, b)) := by
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type, Fintype.sum_option]

private lemma arrow_quad [Fintype D] [Finite J] [Fintype B] (e : D ≃ Option J × B) (j : J)
    (v : D → ℝ) :
    v ⬝ᵥ (arrow e j *ᵥ v) = 2 * ∑ b, v (e.symm (none, b)) * v (e.symm (some j, b)) := by
  classical
  let := Fintype.ofFinite J
  unfold dotProduct
  rw [slice_sum e]
  simp [arrow_row, sum_ite_irrel, mul_comm, two_mul]

private lemma arrow_contraction [Fintype D] [Finite J] [Finite B] (e : D ≃ Option J × B)
    (j : J) (v : D → ℝ) : ∑ x, ((arrow e j *ᵥ v) x) ^ 2 ≤ ∑ x, (v x) ^ 2 := by
  classical
  let := Fintype.ofFinite J
  let := Fintype.ofFinite B
  rw [slice_sum e, slice_sum e (fun x => (v x) ^ 2)]
  have h := single_le_sum (f := fun j' => ∑ b, v (e.symm (some j', b)) ^ 2)
    (fun i _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
  simpa [arrow_row, ite_pow, sum_ite_irrel, add_comm] using
    (add_le_add_left h (∑ b, v (e.symm (none, b)) ^ 2))

private lemma arrow_norm [Fintype D] [Finite J] [Finite B] (e : D ≃ Option J × B) (j : J) :
    ‖arrow e j‖ ≤ 1 := by
  change ‖Matrix.toEuclideanCLM (n := D) (𝕜 := ℝ) (arrow e j)‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Matrix.ofLp_toEuclideanCLM]
  exact arrow_contraction e j v.ofLp

private lemma arrow_weak [Fintype D] [Fintype J] [Finite B] (e : D ≃ Option J × B)
    (v : D → ℝ) (hv : ∑ x, v x ^ 2 = 1) :
    ∑ j, (v ⬝ᵥ (arrow e j *ᵥ v)) ^ 2 ≤ 1 := by
  classical
  let := Fintype.ofFinite B
  let P := ∑ b, v (e.symm (none, b)) ^ 2
  let Q := fun j : J => ∑ b, v (e.symm (some j, b)) ^ 2
  have hmass : P + ∑ j, Q j = 1 := (slice_sum e _).symm.trans hv
  calc
    _ ≤ ∑ j, (4 * P) * Q j := by
      apply sum_le_sum
      intro j _
      rw [arrow_quad]
      have h := sum_mul_sq_le_sq_mul_sq univ (fun b => v (e.symm (none, b)))
        (fun b => v (e.symm (some j, b)))
      dsimp only [P, Q]
      linarith only [h]
    _ = (4 * P) * (∑ j, Q j) := (mul_sum ..).symm
    _ ≤ 1 := by nlinarith [sq_nonneg (P - ∑ j, Q j), congrArg (fun t : ℝ => t ^ 2) hmass]

end Arrow

-- Use the cardinality equivalences only at the boundary with the Fin-indexed conjecture.
private abbrev Profiles (p : ℕ) := Fin p → Option (Fin p)
private abbrev Dim (p : ℕ) := Fintype.card (Profiles p)
private abbrev Count (p : ℕ) := Fintype.card (Fin p × Fin p)
private noncomputable def profile (p : ℕ) := (Fintype.equivFin (Profiles p)).symm
private noncomputable def label (p : ℕ) := (Fintype.equivFin (Fin p × Fin p)).symm
private noncomputable def splitAtCoord {p : ℕ} (r : Fin p) :=
  (profile p).trans (Equiv.piSplitAt r fun _ => Option (Fin p))
private noncomputable def coeff (p : ℕ) (k : Fin (Count p)) :
    Matrix (Fin (Dim p)) (Fin (Dim p)) ℝ :=
  arrow (splitAtCoord (label p k).1) (label p k).2

private lemma coeff_sigma (p : ℕ) : sigma (coeff p) ≤ p := by
  classical
  have h (k : Fin (Count p)) : ‖coeff p k‖ ≤ 1 := arrow_norm _ _
  have hn : ‖∑ k, coeff p k * coeff p k‖ ≤ (p : ℝ) ^ 2 := calc
    _ ≤ ∑ k, ‖coeff p k * coeff p k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (Count p), (1 : ℝ) := sum_le_sum fun k _ => (norm_mul_le _ _).trans
      (by simpa using mul_le_mul (h k) (h k) (norm_nonneg _) zero_le_one)
    _ = _ := by simp [Count, sq]
  exact (Real.sqrt_le_sqrt hn).trans_eq (Real.sqrt_sq (Nat.cast_nonneg p))

private lemma coeff_weak (p : ℕ) : sigmaStar (coeff p) ≤ Real.sqrt p := by
  classical
  refine Real.iSup_le (fun v => Real.iSup_le (fun hv => Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  change ∑ k, (fun z : Fin p × Fin p => (v ⬝ᵥ (arrow (splitAtCoord z.1) z.2 *ᵥ v)) ^ 2)
    (label p k) ≤ (p : ℝ)
  rw [(label p).sum_comp (fun z => (v ⬝ᵥ (arrow (splitAtCoord z.1) z.2 *ᵥ v)) ^ 2),
    Fintype.sum_prod_type]
  simpa using sum_le_sum (s := (univ : Finset (Fin p))) fun r _ => arrow_weak (splitAtCoord r) v hv

private lemma tensor_mass {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (u : I → J → ℝ)
    (hu : ∀ i, ∑ j, u i j ^ 2 = 1) : (∑ x : I → J, (∏ i, u i (x i)) ^ 2) = 1 := by
  classical
  simp_rw [← prod_pow]
  rw [← Fintype.prod_sum (fun i j => u i j ^ 2)]
  simp [hu]

private noncomputable def tensor {p : ℕ} (u : Fin p → Option (Fin p) → ℝ)
    (x : Fin (Dim p)) : ℝ := ∏ i, u i (profile p x i)

private lemma tensor_slice {p : ℕ} (u : Fin p → Option (Fin p) → ℝ) (r : Fin p)
    (a : Option (Fin p)) (b : {s : Fin p // s ≠ r} → Option (Fin p)) :
    tensor u ((splitAtCoord r).symm (a, b)) = u r a * ∏ s, u s.1 (b s) := by
  classical
  unfold tensor splitAtCoord
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ r]
  simp only [ne_eq, Equiv.symm_trans, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.piSplitAt_symm_apply, ↓reduceDIte, eq_rec_constant, Subtype.coe_eta, dite_eq_ite,
    mul_eq_mul_left_iff]
  left
  exact prod_congr rfl fun x _ => by simp [x.property]

private lemma tensor_quad {p : ℕ} (u : Fin p → Option (Fin p) → ℝ)
    (hu : ∀ r, ∑ a, u r a ^ 2 = 1) (r j : Fin p) :
    tensor u ⬝ᵥ (arrow (splitAtCoord r) j *ᵥ tensor u) = 2 * u r none * u r (some j) := by
  classical
  rw [arrow_quad]
  simp_rw [tensor_slice]
  have h (t : ℝ) : (u r none * t) * (u r (some j) * t) =
      (u r none * u r (some j)) * t ^ 2 := by ring
  simp_rw [h]
  rw [← mul_sum, tensor_mass (fun s : {s : Fin p // s ≠ r} => u s.1) (fun s => hu s.1)]
  ring

private lemma rayleigh_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hv : ∑ x, v x ^ 2 = 1) : v ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw : ‖w‖ = 1 := by simp [EuclideanSpace.norm_eq, w, Real.norm_eq_abs, hv]
  let L := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M
  have h := real_inner_le_norm w (L w)
  have h' := L.le_opNorm w
  rw [hw, one_mul] at h
  rw [hw, mul_one] at h'
  change v ⬝ᵥ (M *ᵥ v) ≤ ‖L‖
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  simpa only [L, Matrix.ofLp_toEuclideanCLM, w, WithLp.ofLp_toLp] using h.trans h'

private noncomputable def signChoice (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma signChoice_sq (x : ℝ) : signChoice x ^ 2 = 1 := by
  unfold signChoice
  split <;> norm_num

private lemma mul_signChoice (x : ℝ) : x * signChoice x = |x| := by
  unfold signChoice
  split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, h, lt_of_not_ge]

-- Give the center half the mass and distribute the rest evenly among the leaves.
-- The signs depend on the realization, but no measurable choice of vector is needed.
private lemma coeff_lower (p : ℕ) (hp : 0 < p) (g : Fin (Count p) → ℝ) :
    (∑ k, |g k|) / Real.sqrt p ≤ ‖∑ k, g k • coeff p k‖ := by
  classical
  let t := Real.sqrt (p : ℝ)
  let a := Real.sqrt 2
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have ht2 : t ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have ha2 : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let u (r : Fin p) : Option (Fin p) → ℝ
    | none => 1 / a
    | some j => signChoice (g ((label p).symm (r, j))) / (a * t)
  have hu (r : Fin p) : ∑ z, u r z ^ 2 = 1 := by
    rw [Fintype.sum_option]
    simp only [u, div_pow, signChoice_sq, one_pow, mul_pow, ha2, ht2, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hp.ne']
    ring
  have hv : ∑ x, (tensor u x) ^ 2 = 1 :=
    ((profile p).sum_comp (fun z => (∏ i, u i (z i)) ^ 2)).trans (tensor_mass u hu)
  have hk (k : Fin (Count p)) : g k * (tensor u ⬝ᵥ (coeff p k *ᵥ tensor u)) = |g k| / t := by
    rw [coeff, tensor_quad u hu]
    simp only [u, Prod.mk.eta, Equiv.symm_apply_apply]
    field_simp [ha.ne', ht.ne']
    nlinarith only [mul_signChoice (g k), ha2,
      congrArg (fun z : ℝ => z * |g k|) ha2]
  have h := rayleigh_le (∑ k, g k • coeff p k) (tensor u) hv
  simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, hk, sum_div, t] using h

private noncomputable def absMean := ∫ x : ℝ, |x| ∂gaussianReal 0 1

private lemma normal_integrable : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)

private lemma absMean_pos : 0 < absMean := by
  apply (integral_pos_iff_support_of_nonneg (fun x : ℝ => abs_nonneg x) normal_integrable.abs).2
  let := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hs : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by ext; simp
  rw [hs, measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
  simp

private lemma coeff_mean (p : ℕ) (hp : 0 < p) :
    (p : ℝ) ^ 2 * absMean / Real.sqrt p ≤
      ∫ g, ‖∑ k, g k • coeff p k‖ ∂(Measure.pi fun _ : Fin (Count p) => gaussianReal 0 1) := by
  classical
  let μ := Measure.pi fun _ : Fin (Count p) => gaussianReal 0 1
  have hi (k : Fin (Count p)) : Integrable (fun g => g k) μ :=
    (measurePreserving_eval (fun _ : Fin (Count p) => gaussianReal 0 1) k)
      |>.integrable_comp_of_integrable normal_integrable
  have hleft := (integrable_finsetSum univ fun k _ => (hi k).abs).div_const (Real.sqrt p)
  have hright := (integrable_finsetSum univ fun k _ => (hi k).smul_const (coeff p k)).norm
  have h := integral_mono hleft hright (coeff_lower p hp)
  have he (k : Fin (Count p)) : (∫ g, |g k| ∂μ) = absMean :=
    integral_comp_eval (μ := fun _ : Fin (Count p) => gaussianReal 0 1) (i := k)
      normal_integrable.abs.aestronglyMeasurable
  rw [integral_div, integral_finsetSum _ fun k _ => (hi k).abs] at h
  simpa only [he, sum_const, card_univ, Fintype.card_fin, Count, Fintype.card_prod,
    nsmul_eq_mul, Nat.cast_mul, sq] using h

private lemma scalar_bound (C : ℝ) (hC : ∀ (d n : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ),
    (∀ k, (A k).IsSymm) →
    ∫ g, ‖∑ k, g k • A k‖ ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      C * (sigma A + Real.sqrt (Real.log d) * sigmaStar A)) (p : ℕ) (hp : 0 < p) :
    Real.sqrt p * absMean ≤ |C| * (1 + Real.sqrt (Real.log ((p : ℝ) + 1))) := by
  have h := (coeff_mean p hp).trans (hC _ _ _ fun _ => arrow_symm _ _)
  have hs : 0 ≤ sigmaStar (coeff p) := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ =>
    Real.sqrt_nonneg _
  have hn := Real.sqrt_nonneg (Real.log (Dim p))
  have h' := mul_le_mul (le_abs_self C)
    (add_le_add (coeff_sigma p) (mul_le_mul_of_nonneg_left (coeff_weak p) hn))
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hn hs)) (abs_nonneg C)
  have hd : (Dim p : ℝ) = ((p : ℝ) + 1) ^ p := by simp [Dim, Profiles]
  have hb := h.trans h'
  rw [hd, Real.log_pow, Real.sqrt_mul (Nat.cast_nonneg p)] at hb
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have ht := Real.sq_sqrt hp'.le
  have ht' := Real.sqrt_pos.2 hp'
  apply le_of_mul_le_mul_left (a := (p : ℝ)) _ hp'
  calc
    _ = (p : ℝ) ^ 2 * absMean / Real.sqrt p := by
      apply (eq_div_iff ht'.ne').2
      linear_combination (p : ℝ) * absMean * ht
    _ ≤ _ := hb
    _ = _ := by linear_combination |C| * Real.sqrt (Real.log ((p : ℝ) + 1)) * ht

/--
Resolved false: Bandeira, Boedihardjo and van Handel (Proposition 8.2) show that no bound `E ‖X‖ ≤ C
σ(X) + C σ_*(X) (log d)^β` holds for any universal `C, β > 0`, which disproves the conjecture of
Bandeira's notes; the counterexamples `X_{n,N} = ∑ₖ 1 ⊗ ⋯ ⊗ G_k ⊗ ⋯ ⊗ 1` are built from independent
real Wigner matrices, so they are real symmetric Gaussian series `∑ gᵢ Aᵢ`, and the `σ_*` of the
notes is at most their `σ_*(X)`. Source: A. S. Bandeira, Ten Lectures and Forty-Two Open Problems in
the Mathematics of Data Science (2015-2016), Open Problem 4.1,
https://afonsobandeira.wordpress.com/2015/10/25/10l42concentration/; resolution: A. S. Bandeira, M.
T. Boedihardjo and R. van Handel, Matrix concentration inequalities and free probability, Invent.
Math. 234 (2023); arXiv:2108.06312, Section 8.1.2, Proposition 8.2 and the paragraph after it: 'A
special case of Proposition 8.2 disproves the conjecture made in [41, 43, 5]: the parameter σ∗(X)
satisfies all four properties (1)-(4), and thus an inequality of the form (8.1) with σ∗∗(X) = σ∗(X)
cannot hold', where (8.1) is E‖X‖ ≤ Cσ(X) + Cσ∗∗(X)(log d)^β for d × d centered Gaussian matrices
and [5] is Bandeira's lecture notes; the counterexample X_{n,N} is a sum of tensor products of
standard Wigner matrices, which Definition 1.1 makes real symmetric with independent centered
Gaussian entries on and above the diagonal, https://doi.org/10.1007/s00222-023-01204-6.
-/
public theorem noncommutativeKhintchineImprovement_refuted :
    ¬ noncommutativeKhintchineImprovement := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (4 * |C| / absMean))
  have hn1 : (1 : ℝ) < n := (le_max_left ..).trans_lt hn
  have hnC := (div_lt_iff₀ absMean_pos).1 ((le_max_right ..).trans_lt hn)
  have hn0 : 0 < n := by exact_mod_cast (zero_lt_one.trans hn1 : (0 : ℝ) < n)
  have hb := scalar_bound C hC (n ^ 4) (pow_pos hn0 _)
  push_cast at hb
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs : Real.sqrt ((n : ℝ) ^ 4) = (n : ℝ) ^ 2 := by
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hl : Real.log ((n : ℝ) ^ 4 + 1) ≤ 4 * n := calc
    _ ≤ Real.log (((n : ℝ) + 1) ^ 4) := Real.log_le_log (by positivity)
      (by nlinarith [sq_nonneg (n : ℝ), pow_nonneg hn' 3])
    _ = 4 * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  have hl' : Real.sqrt (Real.log ((n : ℝ) ^ 4 + 1)) ≤ 2 * n := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, hl.trans (by nlinarith [mul_nonneg hn' (sub_nonneg.2 hn1.le)])⟩
  rw [hs] at hb
  have hupper := hb.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hl') (abs_nonneg C))
  nlinarith [mul_lt_mul_of_pos_left hnC (show (0 : ℝ) < n by positivity),
    mul_nonneg (abs_nonneg C) (sub_nonneg.2 hn1.le), abs_nonneg C]

end MathlibExt.Probability.NoncommutativeKhintchineImprovementAMR27Problem0401Wanted
