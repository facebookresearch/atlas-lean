/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008.SignMeans
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Type and cotype obstructions on finite intersections of kernels
-/

@[expose] public section

namespace MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p q b : ℝ}

/-- No constant bounds the sum of norms of every `n`-tuple by the constant times
`n^(1-b)` times its first sign moment. -/
def WeakFailure (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (b : ℝ) : Prop :=
  ∀ C : ℝ, ∃ (n : ℕ) (x : Fin n → Y),
    C * (n : ℝ) ^ (1 - b) * rademacherAverage x < ∑ i, ‖x i‖

open Finset MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
open scoped BigOperators

variable {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma project (K : Finset (X →L[ℝ] ℝ)) :
    ∃ (P : X →L[ℝ] X) (k : ℕ) (φ : Fin k → X →L[ℝ] ℝ) (v : Fin k → X),
    (∀ x, P x ∈ nullSpace K) ∧ ∀ x, x = P x + ∑ i, φ i x • v i := by
  classical
  have hn (K : Finset (X →L[ℝ] ℝ)) (x : X) :
      x ∈ nullSpace K ↔ ∀ g ∈ K, g x = 0 := by
    simp [nullSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨ContinuousLinearMap.id ℝ X, 0, Fin.elim0, Fin.elim0, by simp [hn], by simp⟩
  | @insert g K _ ih =>
    obtain ⟨P, k, φ, v, hP, he⟩ := ih
    by_cases h : ∀ x, g (P x) = 0
    · refine ⟨P, k, φ, v, ?_, he⟩
      intro x
      simpa [hn, h] using (hn _ _).mp (hP x)
    push Not at h
    obtain ⟨y, hy⟩ := h
    let u := (g (P y))⁻¹ • P y
    have hu : g u = 1 := by simp [u, map_smul, inv_mul_cancel₀ hy]
    let f := g.comp P
    let Q := P - f.smulRight u
    refine ⟨Q, k + 1, Fin.cons f φ, Fin.cons u v, ?_, ?_⟩
    · intro x
      rw [hn, forall_mem_insert]
      constructor
      · simp [Q, f, map_smul, hu]
      · apply (hn K _).mp
        exact Submodule.sub_mem _ (hP x) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hP y)))
    · intro x
      rw [Fin.sum_univ_succ]
      simp only [Q, sub_apply, ContinuousLinearMap.smulRight_apply, Fin.cons_zero, Fin.cons_succ]
      rw [← add_assoc, sub_add_cancel]
      exact he x

private lemma rad_image (P : X →L[ℝ] Y) (x : Fin n → X) :
    rademacherAverage (P ∘ x) ≤ ‖P‖ * rademacherAverage x := by
  rw [rad_eq, rad_eq, mul_expect]
  apply expect_le_expect
  intro ε _
  simpa only [map_sum, map_smul, Function.comp_apply] using
    P.le_opNorm (∑ i, BooleanCube.cubeVal (ε i) • x i)

private noncomputable def size (p : ℝ) (x : Fin n → X) := (∑ i, ‖x i‖ ^ p) ^ (1 / p)

private lemma size_image (hp : 0 < p) (P : X →L[ℝ] Y) (x : Fin n → X) :
    size p (P ∘ x) ≤ ‖P‖ * size p x := by
  unfold size
  rw [one_div]
  calc
    _ ≤ (∑ i, (‖P‖ * ‖x i‖) ^ p) ^ p⁻¹ := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (P.le_opNorm _) hp.le
    _ = _ := by
      simp_rw [Real.mul_rpow (norm_nonneg P) (norm_nonneg _)]
      rw [← mul_sum, Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_rpow_inv (norm_nonneg _) hp.ne']

private lemma rad_scalar (hp : 0 < p) (hp' : p < 2) (x : Fin n → ℝ) :
    rademacherAverage x ≤ size p x := by
  have h₁ : rademacherAverage x ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
    unfold rademacherAverage
    rw [div_eq_inv_mul]
    simpa only [rademacherSign] using average_rademacher_norm_le (𝕜 := ℝ) n x
  let R := size p x
  have hR : 0 ≤ R := by unfold R size; positivity
  have hpow : R ^ p = ∑ i, ‖x i‖ ^ p := by
    unfold R size
    rw [one_div, Real.rpow_inv_rpow (by positivity) hp.ne']
  have hi (i : Fin n) : ‖x i‖ ≤ R := by
    rw [← Real.rpow_le_rpow_iff (norm_nonneg _) hR hp, hpow]
    exact single_le_sum (f := fun i => ‖x i‖ ^ p) (fun _ _ => by positivity) (mem_univ i)
  refine h₁.trans (Real.sqrt_le_iff.mpr ⟨hR, ?_⟩)
  calc
    _ ≤ ∑ i, ‖x i‖ ^ p * R ^ (2 - p) := by
      apply sum_le_sum
      intro i _
      rcases (norm_nonneg (x i)).eq_or_lt with h | h
      · rw [← h, Real.zero_rpow hp.ne', zero_mul]; norm_num
      rw [← Real.rpow_two, show (2 : ℝ) = p + (2 - p) by ring, Real.rpow_add h]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      ring_nf
      exact Real.rpow_le_rpow h.le (hi i) (by linarith)
    _ = R ^ 2 := by
      rw [← sum_mul, ← hpow, ← Real.rpow_add_of_nonneg hR hp.le (by linarith), add_sub_cancel,
        Real.rpow_two]

private lemma rad_add (x y : Fin n → X) :
    rademacherAverage (x + y) ≤ rademacherAverage x + rademacherAverage y := by
  rw [rad_eq, rad_eq, rad_eq, ← expect_add_distrib]
  apply expect_le_expect
  intro ε _
  simp only [Pi.add_apply, smul_add, sum_add_distrib]
  exact norm_add_le _ _

private lemma rad_line (x : Fin n → ℝ) (v : X) :
    rademacherAverage (fun i => x i • v) = rademacherAverage x * ‖v‖ := by
  rw [rad_eq, rad_eq, expect_mul]
  apply expect_congr rfl
  intro ε _
  simp only [smul_smul, ← sum_smul, norm_smul, smul_eq_mul]

/-- In a real normed space, failure of type `1 < p < 2` persists on the common kernel
of any finite family of continuous linear functionals. -/
theorem type_on_null (hp : 1 < p) (hp' : p < 2) (h : ¬ HasType X p)
    (K : Finset (X →L[ℝ] ℝ)) : ¬ HasType (nullSpace K) p := by
  rintro ⟨C, hc⟩
  obtain ⟨P, k, φ, v, hP, he⟩ := project K
  let T := P.codRestrict (nullSpace K) hP
  apply h
  refine ⟨|C| * ‖T‖ + ∑ i, ‖φ i‖ * ‖v i‖, fun n x => ?_⟩
  have hp₀ : 0 < p := by linarith
  let u (i : Fin k) := fun j => φ i (x j) • v i
  have hsum : x = P ∘ x + ∑ i, u i := by
    funext j
    simpa [u] using he (x j)
  have ht : rademacherAverage (P ∘ x) ≤ |C| * ‖T‖ * size p x := by
    have hT : rademacherAverage (P ∘ x) = rademacherAverage (T ∘ x) := by
      rw [rad_eq, rad_eq]
      apply expect_congr rfl
      intro ε _
      conv_rhs => rw [← Submodule.norm_coe, Submodule.coe_sum]
      rfl
    rw [hT, mul_assoc]
    exact (hc n (T ∘ x)).trans (mul_le_mul (le_abs_self _) (size_image hp₀ T x)
      (by positivity) (abs_nonneg _))
  have hu : rademacherAverage (∑ i, u i) ≤ (∑ i, ‖φ i‖ * ‖v i‖) * size p x := by
    have h₀ : rademacherAverage (0 : Fin n → X) ≤ 0 := by simp [rademacherAverage]
    refine (le_sum_of_subadditive (fun y : Fin n → X => rademacherAverage y) h₀
      (fun y z => rad_add y z) univ u).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [show u i = (fun j => (φ i ∘ x) j • v i) from rfl, rad_line]
    exact (mul_le_mul_of_nonneg_right ((rad_scalar hp₀ hp' _).trans (size_image hp₀ (φ i) x))
      (norm_nonneg _)).trans_eq (by ring)
  change rademacherAverage x ≤ _ * size p x
  conv_lhs => rw [hsum]
  rw [add_mul]
  exact (rad_add _ _).trans (add_le_add ht hu)

private lemma weak_to_strong (hq : 0 < q) (hb : 1 / q < b) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (x : Fin n → X), ∑ i, ‖x i‖ ≤ C * (n : ℝ) ^ (1 - b) * rademacherAverage x) :
    HasCotype X q := by
  let f (i : ℕ) := 1 / ((i + 1 : ℕ) : ℝ) ^ (b * q)
  have hf : Summable f := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr ((div_lt_iff₀ hq).mp hb))
  have hf₀ (i) : 0 ≤ f i := by unfold f; positivity
  let S := ∑' i, f i
  have hS : 0 ≤ S := tsum_nonneg hf₀
  refine ⟨S ^ (1 / q) * C, fun n x => ?_⟩
  let e := Tuple.sortDesc (fun i => ‖x i‖)
  have hR := rad_nonneg x
  have hs (i : Fin n) : ‖x (e i)‖ ≤ (C * rademacherAverage x) / ((i.val + 1 : ℕ) : ℝ) ^ b := by
    let k := i.val + 1
    let p := Fin.castLEEmb (show k ≤ n from i.isLt)
    let g := p.trans e.toEmbedding
    have hk : (0 : ℝ) < k := by unfold k; positivity
    have he (j : Fin k) : ‖x (e i)‖ ≤ ‖x (g j)‖ := by
      have hj : p j ≤ i := show j.val ≤ i.val from Nat.le_of_lt_succ j.isLt
      exact Tuple.antitone_sortDesc (fun t => ‖x t‖) hj
    have h₁ : (k : ℝ) * ‖x (e i)‖ ≤ C * (k : ℝ) ^ (1 - b) * rademacherAverage x := by
      calc
        _ = ∑ _ : Fin k, ‖x (e i)‖ := by simp
        _ ≤ ∑ j, ‖(x ∘ g) j‖ := sum_le_sum fun j _ => he j
        _ ≤ _ := (h k _).trans (mul_le_mul_of_nonneg_left (rad_restrict x g) (by positivity))
    rw [Real.rpow_sub hk, Real.rpow_one] at h₁
    apply le_of_mul_le_mul_left _ hk
    change _ ≤ (k : ℝ) * (C * rademacherAverage x / (k : ℝ) ^ b)
    exact h₁.trans_eq (by ring)
  have h₁ : ∑ i, ‖x i‖ ^ q ≤ S * (C * rademacherAverage x) ^ q := by
    rw [← Equiv.sum_comp e (fun i => ‖x i‖ ^ q)]
    calc
      _ ≤ ∑ i : Fin n, f i.val * (C * rademacherAverage x) ^ q := by
        apply sum_le_sum
        intro i _
        apply (Real.rpow_le_rpow (norm_nonneg _) (hs i) hq.le).trans_eq
        unfold f
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        ring
      _ ≤ _ := by
        rw [← sum_mul, Fin.sum_univ_eq_sum_range f]
        exact mul_le_mul_of_nonneg_right (hf.sum_le_tsum _ (fun i _ => hf₀ i)) (by positivity)
  refine (Real.rpow_le_rpow (by positivity) h₁ (by positivity : 0 ≤ 1 / q)).trans_eq ?_
  rw [Real.mul_rpow hS (by positivity), one_div, Real.rpow_rpow_inv (by positivity) hq.ne',
    mul_assoc]

private lemma scalar_weak (hb' : b < 1 / 2) (x : Fin n → X) (φ : X →L[ℝ] ℝ) :
    ∑ i, |φ (x i)| ≤ 2 * ‖φ‖ * (n : ℝ) ^ (1 - b) * rademacherAverage x := by
  have hr := rad_nonneg x
  have hs : ∑ i, (φ (x i)) ^ 2 ≤ 2 * (‖φ‖ * rademacherAverage x) ^ 2 := by
    have ht := dual_sq (φ ∘ x) (ContinuousLinearMap.id ℝ ℝ) (by simp)
    exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rad_nonneg _)
      (rad_image φ x) 2) (by norm_num))
  have ht := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |φ (x i)|)
  simp only [sq_abs, card_univ, Fintype.card_fin] at ht
  have hf : (∑ i, |φ (x i)|) ≤ 2 * ‖φ‖ * Real.sqrt n * rademacherAverage x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [ht, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),
      show (0 : ℝ) ≤ n * (‖φ‖ * rademacherAverage x) ^ 2 by positivity]
  apply hf.trans
  gcongr
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n; rw [Nat.cast_zero, Real.sqrt_zero]; positivity
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

/-- If a real normed space fails cotype `q > 2`, the weak estimate fails for every
`1/q < b < 1/2` on each finite intersection of continuous linear kernels. -/
theorem weak_on_null (hq : 2 < q) (hb : 1 / q < b) (hb' : b < 1 / 2)
    (h : ¬ HasCotype X q) (K : Finset (X →L[ℝ] ℝ)) : WeakFailure (nullSpace K) b := by
  by_contra hw
  unfold WeakFailure at hw
  push Not at hw
  obtain ⟨C, hc⟩ := hw
  obtain ⟨P, k, φ, v, hP, he⟩ := project K
  let T := P.codRestrict (nullSpace K) hP
  apply h
  refine weak_to_strong (by linarith) hb (|C| * ‖T‖ + ∑ i, 2 * ‖φ i‖ * ‖v i‖)
    (by positivity) fun n x => ?_
  let d := (n : ℝ) ^ (1 - b)
  have hd : 0 ≤ d := by unfold d; positivity
  have ht : (∑ i, ‖P (x i)‖) ≤ |C| * ‖T‖ * d * rademacherAverage x := by
    refine (hc n (T ∘ x)).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hd) (rad_image T x)
      (rad_nonneg _) (by positivity)).trans_eq (by ring)
  have hu : (∑ i, ∑ j, |φ j (x i)| * ‖v j‖) ≤
      (∑ i, 2 * ‖φ i‖ * ‖v i‖) * d * rademacherAverage x := by
    rw [sum_comm, sum_mul, sum_mul]
    apply sum_le_sum
    intro j _
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (scalar_weak hb' x (φ j)) (norm_nonneg _)).trans_eq
      (by unfold d; ring)
  rw [add_mul, add_mul]
  refine le_trans ?_ (add_le_add ht hu)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  conv_lhs => rw [he (x i)]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (norm_sum_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])

end MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks
