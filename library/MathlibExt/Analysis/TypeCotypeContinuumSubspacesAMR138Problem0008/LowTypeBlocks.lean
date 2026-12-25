/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008.SignMeans
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
import MathlibExt.Probability.Concentration.BoundedDifferences

/-!
# Random coloring of tuples witnessing failure of type

At a fixed length take a tuple within a factor two of attaining the type constant. This
controls the cost of each row by averaging its scalar weights to the power `p`.
-/

@[expose] public section

namespace MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks

open Finset
open scoped BigOperators
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ} {n m l : ℕ}

/-- For any coefficient array and one selected entry per row, `m^b` times the sum of
their absolute values is at most `2m` times the norm of the full linear combination.
On each row, coefficients in the Euclidean unit ball give norm at most eight. -/
def LowBlock (b : ℝ) (v : Fin m → Fin l → X) : Prop :=
  (∀ (a : Fin m → Fin l → ℝ) (j : Fin m → Fin l),
    (m : ℝ) ^ b * (∑ i, |a i (j i)|) ≤ 2 * m * ‖∑ i, ∑ k, a i k • v i k‖) ∧
  ∀ (i : Fin m) (a : Fin l → ℝ), (∑ j, (a j) ^ 2) ≤ 1 → ‖∑ j, a j • v i j‖ ≤ 8

private def mass (p : ℝ) (x : Fin n → X) := ∑ i, ‖x i‖ ^ p

private lemma record (hp : 1 < p) (h : ¬ HasType X p) (B : ℝ) :
    ∃ (n : ℕ) (x : Fin n → X), mass p x = 1 ∧ B < rademacherAverage x ∧
      ∀ y : Fin n → X, rademacherAverage y ≤ 2 * rademacherAverage x * (mass p y) ^ (1 / p) := by
  have hp₀ : 0 < p := by linarith
  have hnorm {n : ℕ} (x : Fin n → X) (i : Fin n) : ‖x i‖ ≤ (mass p x) ^ (1 / p) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
      (by unfold mass; positivity) hp₀]
    exact single_le_sum (f := fun j => ‖x j‖ ^ p) (fun _ _ => by positivity) (mem_univ i)
  have hscale {n : ℕ} (x : Fin n → X) (hx : 0 < mass p x) :
      mass p (fun i => ((mass p x) ^ (1 / p))⁻¹ • x i) = 1 := by
    let t := ((mass p x) ^ (1 / p))⁻¹
    have ht : 0 < t := by unfold t; positivity
    change (∑ i, ‖t • x i‖ ^ p) = 1
    simp_rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _)]
    rw [← mul_sum]
    change t ^ p * mass p x = 1
    unfold t
    rw [Real.inv_rpow (by positivity), one_div, Real.rpow_inv_rpow hx.le hp₀.ne',
      inv_mul_cancel₀ hx.ne']
  have hn : ∃ n, ∃ x : Fin n → X, B < rademacherAverage x ∧ mass p x = 1 := by
    by_contra! hu
    apply h
    refine ⟨B, fun n x => ?_⟩
    change rademacherAverage x ≤ B * (mass p x) ^ (1 / p)
    rcases (show 0 ≤ mass p x by unfold mass; positivity).eq_or_lt with h₀ | h₀
    · have he (i) : x i = 0 := by
        have hi := hnorm x i
        rw [← h₀, Real.zero_rpow (by positivity)] at hi
        exact norm_le_zero_iff.mp hi
      simp [rad_eq, he, ← h₀, Real.zero_rpow (inv_ne_zero hp₀.ne')]
    · let t := (mass p x) ^ (1 / p)
      have ht : 0 < t := by unfold t; positivity
      have hu' : rademacherAverage (fun i => t⁻¹ • x i) ≤ B :=
        le_of_not_gt fun ht' => hu n _ ht' (hscale x h₀)
      rw [rad_scale, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht] at hu'
      exact (mul_comm t B) ▸ hu'
  obtain ⟨n, z, hz, hz'⟩ := hn
  let S := {r : ℝ | ∃ x : Fin n → X, mass p x = 1 ∧ r = rademacherAverage x}
  have hs : BddAbove S := by
    refine ⟨n, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [rad_eq]
    apply expect_le univ_nonempty
    intro ε _
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        have hi := hnorm x i
        rw [hx, Real.one_rpow] at hi
        cases ε i <;> simpa [BooleanCube.cubeVal] using hi
      _ = _ := by simp
  have hzS : rademacherAverage z ∈ S := ⟨z, hz', rfl⟩
  have ht := le_csSup hs hzS
  have ht' : 0 < sSup S := by
    by_contra! h₀
    have he (i) := (le_rad z i).trans (ht.trans h₀)
    have hzero (i) : z i = 0 := norm_le_zero_iff.mp (he i)
    simp [mass, hzero, Real.zero_rpow hp₀.ne'] at hz'
  obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_, hzS⟩)
    (show max B (sSup S / 2) < sSup S from max_lt (hz.trans_le ht) (by linarith))
  rw [max_lt_iff] at hmax
  refine ⟨n, x, hx, hmax.1, fun y => ?_⟩
  rcases (show 0 ≤ mass p y by unfold mass; positivity).eq_or_lt with h₀ | h₀
  · have he (i) : y i = 0 := by
      have hi := hnorm y i
      rw [← h₀, Real.zero_rpow (by positivity)] at hi
      exact norm_le_zero_iff.mp hi
    simp [rad_eq, he, ← h₀, Real.zero_rpow (inv_ne_zero hp₀.ne')]
  · let t := (mass p y) ^ (1 / p)
    have ht : 0 < t := by unfold t; positivity
    have hy : rademacherAverage (fun i => t⁻¹ • y i) ≤ sSup S :=
      le_csSup hs ⟨_, hscale y h₀, rfl⟩
    rw [rad_scale, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht] at hy
    exact hy.trans (by rw [mul_comm t]; gcongr; linarith [hmax.2])

private abbrev Color (m l : ℕ) := Fin m × (Fin l → Bool)

open BooleanCube (cubeVal)
open MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype

private def weight (a : Fin m → Fin l → ℝ) (c : Color m l) := ∑ j, cubeVal (c.2 j) * a c.1 j

private def sample (x : Fin n → X) (c : Fin n → Color m l) (a : Fin m → Fin l → ℝ) :=
  ∑ i, weight a (c i) • x i

private lemma colored_mean (x : Fin n → X) (a : Fin m → Fin l → ℝ) :
    (𝔼 c : Fin n → Color m l, ‖sample x c a‖) =
      𝔼 c : Fin n → Color m l, rademacherAverage (fun i => weight a (c i) • x i) := by
  simp_rw [rad_eq]
  rw [expect_comm]
  symm
  refine (expect_congr rfl ?_).trans (Fintype.expect_const _)
  intro ε _
  let f (c : Fin n → Color m l) (i : Fin n) : Color m l :=
    ((c i).1, fun j => (c i).2 j ^^ !(ε i))
  have hf : Function.Involutive f := by
    intro c
    funext i
    simp [f]
  apply Fintype.expect_equiv hf.toPerm
  intro c
  change _ = ‖sample x (f c) a‖
  unfold sample
  congr 1
  apply sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  unfold weight
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp [f]
  cases ε i <;> cases (c i).2 j <;> norm_num [cubeVal]

variable [NeZero m]

private lemma abs_mean_le_rad (x : Fin n → X) (w : Color m l → ℝ) :
    rademacherAverage x * (𝔼 c, |w c|) ≤
      𝔼 c : Fin n → Color m l, rademacherAverage (fun i => w (c i) • x i) := by
  have habs (c : Fin n → Color m l) :
      rademacherAverage (fun i => |w (c i)| • x i) ≤
        rademacherAverage (fun i => w (c i) • x i) := by
    let t (i : Fin n) : ℝ := if 0 ≤ w (c i) then 1 else -1
    refine le_trans (le_of_eq ?_) (rad_contract (fun i => w (c i) • x i) t fun i => ?_)
    · congr 1
      funext i
      rw [smul_smul]
      by_cases h : 0 ≤ w (c i)
      · simp [t, h, abs_of_nonneg h]
      · simp [t, h, abs_of_neg (lt_of_not_ge h)]
    · unfold t; split <;> norm_num
  refine le_trans ?_ (expect_le_expect fun c _ => habs c)
  simp_rw [rad_eq]
  rw [expect_mul, expect_comm (univ : Finset (Fin n → Color m l))]
  apply expect_le_expect
  intro ε _
  let y := ∑ i, cubeVal (ε i) • x i
  obtain ⟨φ, hφ, he⟩ := exists_dual_vector'' ℝ y
  change φ y = ‖y‖ at he
  change ‖y‖ * _ ≤ _
  rw [← he]
  have hf (c : Fin n → Color m l) :
      φ (∑ i, cubeVal (ε i) • |w (c i)| • x i) =
        ∑ i, φ (cubeVal (ε i) • x i) * |w (c i)| := by
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_comm, map_smul, smul_eq_mul, mul_comm]
  refine le_trans ?_ (expect_le_expect fun c _ =>
    (le_abs_self (φ (∑ i, cubeVal (ε i) • |w (c i)| • x i))).trans ?_)
  · simp_rw [hf]
    rw [expect_sum_comm]
    unfold y
    rw [map_sum, sum_mul]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    rw [← mul_expect, expect_entry i (fun c => |w c|)]
  · rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)

private lemma colored_lower (x : Fin n → X) (a : Fin m → Fin l → ℝ) (j : Fin m → Fin l) :
    rademacherAverage x * (∑ i, |a i (j i)|) ≤
      m * 𝔼 c : Fin n → Color m l, ‖sample x c a‖ := by
  have h : ∑ i, |a i (j i)| ≤ m * 𝔼 c, |weight a c| := by
    rw [← univ_product_univ, expect_product,
      show (m : ℝ) = Fintype.card (Fin m) by simp, Fintype.card_mul_expect]
    apply sum_le_sum
    intro i _
    have hi := le_rad (a i) (j i)
    rw [rad_eq] at hi
    simpa [weight, Real.norm_eq_abs, smul_eq_mul] using hi
  rw [colored_mean]
  exact (mul_le_mul_of_nonneg_left h (rad_nonneg x)).trans
    ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left (abs_mean_le_rad x (weight a))
      (Nat.cast_nonneg _)))

set_option maxHeartbeats 500000 in
-- The scalar and vector expectations use different finite products in this calculation.
private lemma colored_upper (hp : 1 < p) (hp' : p < 2) (x : Fin n → X) (hx : mass p x = 1)
    (hr : ∀ y : Fin n → X, rademacherAverage y ≤ 2 * rademacherAverage x * (mass p y) ^ (1 / p))
    (i : Fin m) (a : Fin l → ℝ) (ha : ∑ j, (a j) ^ 2 ≤ 1) :
    (m : ℝ) ^ (1 / p) * (𝔼 c : Fin n → Color m l, ‖sample x c (Pi.single i a)‖) ≤
      6 * rademacherAverage x := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hp₀ : 0 < p := by linarith
  let w := weight (Pi.single i a)
  let V (ε : Fin l → Bool) := ∑ j, cubeVal (ε j) * a j
  have h₂ : 𝔼 ε, V ε ^ 2 ≤ 1 := by
    have h (ε : Fin l → Bool) (j : Fin l) :
        cubeVal (ε j) * a j = if ε j then a j else -a j := by cases ε j <;> simp [cubeVal]
    rw [Fintype.expect_eq_sum_div_card, card_sign_vectors]
    push_cast
    simp_rw [V, h, sum_rademacher_sq_real]
    rw [mul_div_cancel_left₀ _ (by positivity)]
    exact ha
  have h₃ : 𝔼 ε, |V ε| ^ p ≤ 2 := by
    have hpt (ε) : |V ε| ^ p ≤ 1 + V ε ^ 2 := by
      rcases le_total |V ε| 1 with he | he
      · exact (Real.rpow_le_one (abs_nonneg _) he hp₀.le).trans
          (le_add_of_nonneg_right (sq_nonneg _))
      · have h := Real.rpow_le_rpow_of_exponent_le he hp'.le
        rw [Real.rpow_two, sq_abs] at h
        exact h.trans (le_add_of_nonneg_left zero_le_one)
    refine (expect_le_expect fun ε _ => hpt ε).trans ?_
    rw [expect_add_distrib, Fintype.expect_const]
    linarith
  have hw : (m : ℝ) * (𝔼 c, |w c| ^ p) ≤ 2 := by
    rw [← univ_product_univ, expect_product,
      show (m : ℝ) = Fintype.card (Fin m) by simp, Fintype.card_mul_expect, sum_eq_single i]
    · simpa [w, weight, V] using h₃
    · intro j _ hj
      simp [w, weight, Pi.single_eq_of_ne hj, Real.zero_rpow hp₀.ne']
    · simp
  let y (c : Fin n → Color m l) := fun j => w (c j) • x j
  have he : (𝔼 c, mass p (y c)) = 𝔼 c, |w c| ^ p := by
    change (𝔼 c : Fin n → Color m l, ∑ j, ‖w (c j) • x j‖ ^ p) = _
    simp_rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    rw [expect_sum_comm]
    simp_rw [← expect_mul, fun j => expect_entry (I := Fin n) j (fun c => |w c| ^ p)]
    rw [← mul_sum, show (∑ i, ‖x i‖ ^ p) = 1 from hx, mul_one]
  have hr₀ := rad_nonneg x
  have hpt (c) : (m : ℝ) ^ (1 / p) * rademacherAverage (y c) ≤
      2 * rademacherAverage x * (1 + m * mass p (y c)) := by
    have hy : 0 ≤ mass p (y c) := by unfold mass; positivity
    refine (mul_le_mul_of_nonneg_left (hr (y c)) (by positivity : 0 ≤ (m : ℝ) ^ (1 / p))).trans ?_
    rw [mul_left_comm, ← Real.mul_rpow hm.le hy]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total ((m : ℝ) * mass p (y c)) 1 with h | h
    · exact (Real.rpow_le_one (by positivity) h (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_self_of_one_le h ((div_le_one hp₀).mpr hp.le)).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [colored_mean, mul_expect]
  refine (expect_le_expect fun c _ => hpt c).trans ?_
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const, ← mul_expect, he]
  linarith only [mul_le_mul_of_nonneg_left hw hr₀]

/-- On a nonempty finite uniform product, a finite family of real functions with common
nonnegative coordinate oscillation bounds has a simultaneous deviation less than `t > 0`
if twice the family size is less than the exponential in the bounded differences estimate.
This is the union bound applied to `mcdiarmid_product_two_sided_general`. -/
theorem finite_choice {A I : Type} [Fintype A] [Nonempty A]
    (s : Finset I) (f : I → (Fin n → A) → ℝ) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (t : ℝ) (ht : 0 < t)
    (hu : 2 * (#s : ℝ) < Real.exp (2 * t ^ 2 / ∑ i, d i ^ 2))
    (hf : ∀ a ∈ s, ∀ i (x y : Fin n → A), (∀ j, j ≠ i → x j = y j) →
      |f a x - f a y| ≤ d i) :
    ∃ x, ∀ a ∈ s, |f a x - 𝔼 y, f a y| < t := by
  classical
  let p := (Fintype.card A : ℝ)⁻¹
  let N := (Fintype.card (Fin n → A) : ℝ)
  let u := 2 * t ^ 2 / ∑ i, d i ^ 2
  have hN : 0 < N := by unfold N; positivity
  have hp : (∑ _a : A, p) = 1 := by
    simp [p, Fintype.card_ne_zero]
  have hw : (∏ _i : Fin n, p) = N⁻¹ := by
    simp [p, N]
  let bad (a : I) := univ.filter fun x => t ≤ |f a x - 𝔼 y, f a y|
  have hbad (a) (ha : a ∈ s) : (#(bad a) : ℝ) ≤ 2 * Real.exp (-u) * N := by
    have hm := mcdiarmid_product_two_sided_general (α := fun _ : Fin n => A)
      (fun _ _ => p) (fun _ _ => by unfold p; positivity) (fun _ => hp) (f a) d hd t ht (hf a ha)
    have hmean : (∑ y, (∏ _i : Fin n, p) * f a y) = 𝔼 y, f a y := by
      rw [hw, ← mul_sum, Fintype.expect_eq_sum_div_card,
        div_eq_inv_mul]
    rw [hmean, hw, sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_iff₀ hN] at hm
    simpa only [u, neg_mul, neg_div, bad] using hm
  change 2 * (#s : ℝ) < Real.exp u at hu
  have hlt : (#(s.biUnion bad) : ℝ) < N := by
    calc
      _ ≤ ∑ a ∈ s, (#(bad a) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _a ∈ s, 2 * Real.exp (-u) * N := sum_le_sum hbad
      _ < N := by
        rw [sum_const, nsmul_eq_mul, Real.exp_neg]
        have hh := (div_lt_one (Real.exp_pos u)).mpr hu
        rw [div_eq_mul_inv] at hh
        convert mul_lt_mul_of_pos_right hh hN using 1 <;> ring
  by_contra! h
  have h₁ : (univ : Finset (Fin n → A)) ⊆ s.biUnion bad := by
    intro x _
    obtain ⟨a, ha, he⟩ := h x
    exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have hh := card_le_card h₁
  rw [card_univ] at hh
  exact (not_le.mpr hlt) (by unfold N; exact_mod_cast hh)

omit [NeZero m] in
private lemma weight_le (a : Fin m → Fin l → ℝ) (c : Color m l) :
    |weight a c| ≤ l * ‖a‖ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin l, ‖a‖ := by
      refine sum_le_sum fun j _ => ?_
      have h := (norm_le_pi_norm (a c.1) j).trans (norm_le_pi_norm a c.1)
      cases c.2 j <;> simpa [cubeVal, Real.norm_eq_abs] using h
    _ = _ := by simp

omit [NeZero m] in
private lemma sample_linear (x : Fin n → X) (c : Fin n → Color m l) :
    ∃ T : (Fin m → Fin l → ℝ) →L[ℝ] X, ∀ a, T a = sample x c a := by
  let L : (Fin m → Fin l → ℝ) →ₗ[ℝ] X :=
    { toFun := sample x c
      map_add' := by
        intro a b
        simp [sample, weight, mul_add, sum_add_distrib, add_smul]
      map_smul' := by
        intro t a
        simp only [sample, weight, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum]
        apply sum_congr rfl
        intro i _
        rw [smul_smul, mul_sum]
        congr 1
        exact sum_congr rfl fun j _ => mul_left_comm _ _ _ }
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

variable [NeZero l]

private lemma mean_bound (x : Fin n → X) (a : Fin m → Fin l → ℝ) :
    (𝔼 c : Fin n → Color m l, ‖sample x c a‖) ≤ l * rademacherAverage x * ‖a‖ := by
  rw [colored_mean]
  apply expect_le univ_nonempty
  intro c _
  by_cases ha : a = 0
  · simp [ha, weight, rad_eq]
  let t := l * ‖a‖
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr (NeZero.pos l)) (norm_pos_iff.mpr ha)
  have he : (fun i => weight a (c i) • x i) =
      fun i => t • (weight a (c i) / t) • x i := by
    funext i
    rw [smul_smul, mul_div_cancel₀ _ ht.ne']
  rw [he, rad_scale, abs_of_pos ht]
  have hw (i) : |weight a (c i) / t| ≤ 1 := by
    rw [abs_div, abs_of_pos ht]
    exact (div_le_one ht).mpr (weight_le a (c i))
  exact (mul_le_mul_of_nonneg_left (rad_contract x _ hw) ht.le).trans_eq (by unfold t; ring)

private lemma net_estimate (x : Fin n → X) (c : Fin n → Color m l) (t δ : ℝ)
    (ht : 0 < t) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hsmall : δ * (l * rademacherAverage x) ≤ t / 8) (ht' : t ≤ l * rademacherAverage x)
    (hc : ∀ a : Fin m → Fin l → ℝ, ‖a‖ = 1 →
      ∃ b : Fin m → Fin l → ℝ, ‖b‖ ≤ 1 ∧ ‖a - b‖ ≤ δ ∧
        |‖sample x c b‖ - 𝔼 d : Fin n → Color m l, ‖sample x d b‖| ≤ t)
    (a : Fin m → Fin l → ℝ) :
    |‖sample x c a‖ - 𝔼 d : Fin n → Color m l, ‖sample x d a‖| ≤ 2 * t * ‖a‖ := by
  choose T hT using fun d : Fin n → Color m l => sample_linear x d
  let W (a : Fin m → Fin l → ℝ) := 𝔼 d, ‖T d a‖
  let B := l * rademacherAverage x
  have hB : 0 ≤ B := ht.le.trans ht'
  have hW (v) : W v ≤ B * ‖v‖ := by simpa only [W, B, hT] using mean_bound x v
  have hp (v) (hv : ‖v‖ = 1) :
      |‖T c v‖ - W v| ≤ t + (‖T c‖ + B) * δ := by
    obtain ⟨b, -, hb, hb'⟩ := hc v hv
    have h₁ : |‖T c v‖ - ‖T c b‖| ≤ ‖T c‖ * δ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← map_sub]
      exact ((T c).le_opNorm _).trans (by gcongr)
    have h₂ : |W v - W b| ≤ B * δ := by
      refine le_trans ?_ ((hW (v - b)).trans (by gcongr))
      unfold W
      rw [← expect_sub_distrib]
      refine (abs_expect_le _ _).trans (expect_le_expect fun d _ => ?_)
      rw [map_sub]
      exact abs_norm_sub_norm_le _ _
    have h₃ : |‖T c b‖ - W b| ≤ t := by simpa only [hT, W] using hb'
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁, h₂, h₃]
  have hd : ‖T c‖ ≤ B + (t + (‖T c‖ + B) * δ) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have h₁ := hW v
    rw [hv, mul_one] at h₁
    linarith only [h₁, (abs_le.mp (hp v hv)).2]
  have hd' : ‖T c‖ + B ≤ 6 * B := by
    have h₁ := mul_le_mul_of_nonneg_left hδ' (add_nonneg (norm_nonneg (T c)) hB)
    change t ≤ B at ht'
    linarith only [hd, h₁, ht']
  have hu (v) (hv : ‖v‖ = 1) : |‖T c v‖ - W v| ≤ 2 * t := by
    change δ * B ≤ t / 8 at hsmall
    exact (hp v hv).trans (by linarith only [mul_le_mul_of_nonneg_right hd' hδ.le, hsmall, ht])
  simp_rw [← hT]
  by_cases ha : a = 0
  · simp [ha]
  let b := ‖a‖⁻¹ • a
  have hnorm := norm_pos_iff.mpr ha
  have hb : ‖b‖ = 1 := by rw [show b = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hnorm.ne']
  have he (d) : ‖T d a‖ = ‖a‖ * ‖T d b‖ := by
    rw [show b = ‖a‖⁻¹ • a from rfl, map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      ← mul_assoc, mul_inv_cancel₀ hnorm.ne', one_mul]
  simp_rw [he]
  rw [← mul_expect, ← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg a), mul_comm (2 * t)]
  exact mul_le_mul_of_nonneg_left (hu b hb) (norm_nonneg a)

omit [NeZero m] [NeZero l] in
private lemma changes (x : Fin n → X) (a : Fin m → Fin l → ℝ) (ha : ‖a‖ ≤ 1)
    (i : Fin n) (c d : Fin n → Color m l) (h : ∀ j, j ≠ i → c j = d j) :
    |‖sample x c a‖ - ‖sample x d a‖| ≤ 2 * l * ‖x i‖ := by
  apply (abs_norm_sub_norm_le _ _).trans
  unfold sample
  rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hv (v) := (weight_le a v).trans (mul_le_of_le_one_right (Nat.cast_nonneg l) ha)
    linarith only [abs_sub (weight a (c i)) (weight a (d i)), hv (c i), hv (d i)]
  · intro j _ hj
    rw [h j hj, sub_self]

private lemma simultaneous (hp : 1 < p) (hp' : p < 2) (h : ¬ HasType X p) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → Color m l), 0 < rademacherAverage x ∧
      mass p x = 1 ∧
      (∀ y : Fin n → X, rademacherAverage y ≤ 2 * rademacherAverage x * (mass p y) ^ (1 / p)) ∧
      ∀ a : Fin m → Fin l → ℝ,
        2 * m * |‖sample x c a‖ - 𝔼 d : Fin n → Color m l, ‖sample x d a‖| ≤
          rademacherAverage x * ‖a‖ := by
  classical
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans_le hm
  have hl₀ : (0 : ℝ) < l := zero_lt_one.trans_le hl
  let δ := 1 / (64 * (m : ℝ) * l)
  have hδ : 0 < δ := by unfold δ; positivity
  let A := Fin m → Fin l → ℝ
  obtain ⟨s, hs, hs', hcov⟩ := (isCompact_closedBall (0 : A) 1).finite_cover_balls hδ
  let F := hs'.toFinset
  let L := (#F : ℝ) * (2 * l : ℝ) ^ 2
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨n, x, hx, hx', hr⟩ := record hp h (8 * m * (1 + L))
  let R := rademacherAverage x
  let t := R / (8 * m)
  have hR : 0 < R := lt_trans (by positivity) hx'
  have ht : 0 < t := by unfold t; positivity
  have htL : 1 + L < t := by
    rw [show t = R / (8 * m) from rfl, lt_div_iff₀ (by positivity), mul_comm]
    exact hx'
  let d := fun i => 2 * l * ‖x i‖
  have hd : 0 < ∑ i, d i ^ 2 := by
    by_contra! h₀
    have he (i : Fin n) : x i = 0 := by
      have hi := (single_le_sum (f := fun j => d j ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ i)).trans h₀
      have hdi : d i = 0 := by nlinarith
      exact norm_eq_zero.mp ((mul_eq_zero.mp hdi).resolve_left (by positivity))
    simp [mass, he, Real.zero_rpow (show p ≠ 0 by linarith)] at hx
  have hd' : (∑ i, d i ^ 2) ≤ (2 * (l : ℝ)) ^ 2 := by
    simp_rw [d, mul_pow]
    rw [← mul_sum]
    apply mul_le_of_le_one_right (by positivity)
    refine (sum_le_sum (g := fun i => ‖x i‖ ^ p) fun i _ => ?_).trans hx.le
    have hi : ‖x i‖ ^ p ≤ 1 :=
      (single_le_sum (f := fun j => ‖x j‖ ^ p) (fun _ _ => by positivity) (mem_univ i)).trans hx.le
    have hi' : ‖x i‖ ≤ 1 := by
      by_contra! h'
      exact (not_lt.mpr hi) (Real.one_lt_rpow h' (by linarith))
    rcases (norm_nonneg (x i)).eq_or_lt with hi₀ | hi₀
    · rw [← hi₀, zero_pow (by decide : 2 ≠ 0)]
      positivity
    · rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hi₀ hi' hp'.le
  have hL' : (#F : ℝ) * (∑ i, d i ^ 2) < t ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _)).trans_lt ?_
    change L < t ^ 2
    nlinarith only [hL, htL]
  have hu : 2 * (#F : ℝ) < Real.exp (2 * t ^ 2 / ∑ i, d i ^ 2) := by
    have hh : 2 * (#F : ℝ) < 2 * t ^ 2 / ∑ i, d i ^ 2 :=
      (lt_div_iff₀ hd).mpr (by linarith only [hL'])
    linarith only [hh, Real.add_one_le_exp (2 * t ^ 2 / ∑ i, d i ^ 2)]
  obtain ⟨c, hc⟩ := finite_choice F (fun a c => ‖sample x c a‖) d
    (fun _ => by unfold d; positivity) t ht hu fun a ha => changes x a (by
      simpa [Metric.mem_closedBall] using hs (hs'.mem_toFinset.mp ha))
  have hδ' : δ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hm hl₀.le]
  have hsmall : δ * (l * R) ≤ t / 8 := by unfold δ t; field_simp; norm_num
  have ht' : t ≤ l * R := by
    have h₁ : t ≤ R := div_le_self hR.le (by linarith)
    exact h₁.trans (le_mul_of_one_le_left hR.le hl)
  refine ⟨n, x, c, hR, hx, hr, fun a => ?_⟩
  have hnet (a : A) (ha : ‖a‖ = 1) :=
    hcov (show a ∈ Metric.closedBall (0 : A) 1 by simp [Metric.mem_closedBall, ha])
  have h₁ := net_estimate x c t δ ht hδ hδ' hsmall ht' (by
    intro v hv
    obtain ⟨u, hu, hu'⟩ := Set.mem_iUnion₂.mp (hnet v hv)
    exact ⟨u, by simpa [Metric.mem_closedBall] using hs hu,
      by simpa [dist_eq_norm] using (Metric.mem_ball.mp hu').le,
      (hc u (hs'.mem_toFinset.mpr hu)).le⟩) a
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ 2 * m)).trans ?_
  change _ ≤ R * ‖a‖
  unfold t
  field_simp
  nlinarith [mul_nonneg hR.le (norm_nonneg a)]

/-- In a real normed space failing type `1 < p < 2`, every positive array shape admits a
`LowBlock` with exponent `1/p`. -/
theorem low_block (hp : 1 < p) (hp' : p < 2) (h : ¬ HasType X p) :
    ∃ v : Fin m → Fin l → X, LowBlock (1 / p) v := by
  obtain ⟨n, x, c, hR, hx, hr, hs⟩ := simultaneous (m := m) (l := l) hp hp' h
  let R := rademacherAverage x
  let M := (m : ℝ) ^ (1 / p)
  let t := M / R
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans_le hm
  have hM : 0 < M := by unfold M; positivity
  have ht : 0 < t := div_pos hM hR
  let V (i : Fin m) (j : Fin l) :=
    ∑ k : Fin n, (if (c k).1 = i then cubeVal ((c k).2 j) else 0) • x k
  have hV (a : Fin m → Fin l → ℝ) :
      (∑ i, ∑ j, a i j • t • V i j) = t • sample x c a := by
    simp_rw [smul_comm (a _ _) t, ← smul_sum]
    congr 1
    unfold V sample
    simp_rw [smul_sum, smul_smul]
    rw [show (∑ i, ∑ j, ∑ k, (a i j * (if (c k).1 = i then cubeVal ((c k).2 j) else 0)) • x k) =
        ∑ k, ∑ i, ∑ j, (a i j * (if (c k).1 = i then cubeVal ((c k).2 j) else 0)) • x k by
      simp_rw [sum_comm (s := (univ : Finset (Fin l))) (t := (univ : Finset (Fin n)))]
      rw [sum_comm]]
    apply sum_congr rfl
    intro k _
    rw [sum_eq_single (c k).1]
    · simp [weight, sum_smul, mul_comm]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  let W (a : Fin m → Fin l → ℝ) := 𝔼 d : Fin n → Color m l, ‖sample x d a‖
  refine ⟨fun i j => t • V i j, ?_, ?_⟩
  · intro a j
    have hw : 0 ≤ W a := expect_nonneg fun _ _ => norm_nonneg _
    have hnorm : R * ‖a‖ ≤ m * W a := by
      rw [mul_comm, ← le_div_iff₀ hR]
      have hz := div_nonneg (mul_nonneg hm₀.le hw) hR.le
      apply (pi_norm_le_iff_of_nonneg hz).mpr
      intro i
      apply (pi_norm_le_iff_of_nonneg hz).mpr
      intro k
      rw [Real.norm_eq_abs, le_div_iff₀ hR, mul_comm]
      exact (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => |a i k|)
        (fun _ _ => abs_nonneg _) (mem_univ i)) hR.le).trans (colored_lower x a fun _ => k)
    have he : R * (∑ i, |a i (j i)|) ≤ 2 * m * ‖sample x c a‖ := by
      have hh := (hs a).trans hnorm
      have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (‖sample x c a‖ - W a))
        (by positivity : (0 : ℝ) ≤ 2 * m)
      have h₂ : R * (∑ i, |a i (j i)|) ≤ m * W a := colored_lower x a j
      linarith only [hh, h₁, h₂]
    rw [hV, norm_smul, Real.norm_of_nonneg ht.le]
    change M * _ ≤ _ * (M / R * _)
    have hr₀ : 0 < R := hR
    field_simp
    linarith only [he]
  · intro i a ha
    let z : Fin m → Fin l → ℝ := Pi.single i a
    have hz : ‖z‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro k
      by_cases hk : k = i
      · subst k
        simp only [z, Pi.single_eq_same]
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro j
        rw [Real.norm_eq_abs]
        have hh := (single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _)
          (mem_univ j)).trans ha
        exact abs_le.mpr (by constructor <;> nlinarith)
      · simp [z, Pi.single_eq_of_ne hk]
    have hval : (∑ j, a j • t • V i j) = t • sample x c z := by
      rw [← hV, sum_eq_single i]
      · simp [z]
      · intro k _ hk; simp [z, Pi.single_eq_of_ne hk]
      · simp
    have h₁ := (hs z).trans (mul_le_of_le_one_right hR.le hz)
    have hM' : M ≤ (m : ℝ) := Real.rpow_le_self_of_one_le hm
      ((div_le_one (by linarith : 0 < p)).mpr hp.le)
    have h₂ : M * |‖sample x c z‖ - W z| ≤ R :=
      (mul_le_mul_of_nonneg_right (show M ≤ 2 * m by linarith) (abs_nonneg _)).trans h₁
    have h₃ : M * W z ≤ 6 * R := colored_upper hp hp' x hx hr i a ha
    have h₄ := mul_le_mul_of_nonneg_left (le_abs_self (‖sample x c z‖ - W z)) hM.le
    rw [hval, norm_smul, Real.norm_of_nonneg ht.le, show t = M / R from rfl, div_mul_eq_mul_div,
      div_le_iff₀ hR]
    have hr₀ : 0 < R := hR
    linarith only [h₂, h₃, h₄, hr₀]

end
end MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks
