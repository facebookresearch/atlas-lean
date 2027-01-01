/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.Balls
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.MeanInequalities

/-!
# Simultaneous doubling along a fixed flag of harmonic functions
-/

noncomputable section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open InnerProductSpace

variable {G : Type} [Group G] {m k : ℕ} (P : Group.Generators G (Fin m))

private def residual (u : Fin k → harmonic P) (R : ℕ) (i : Fin k) : ℝ :=
  ‖gramSchmidt ℝ (restrict P R ∘ u) i‖ ^ 2

private theorem independent_on_ball {u : Fin k → harmonic P} (hu : LinearIndependent ℝ u) :
    ∃ R₀, ∀ R ≥ R₀, LinearIndependent ℝ (restrict P R ∘ u) := by
  classical
  let L : (Fin k → ℝ) →ₗ[ℝ] harmonic P :=
    { toFun := fun a => ∑ i, a i • u i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  let K (R : ℕ) := LinearMap.ker ((restrict P R).comp L)
  have hK (R : ℕ) (a : Fin k → ℝ) : a ∈ K R ↔ ∀ x ∈ ball P R, (L a).val x = 0 := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h x hx
      exact congrArg (fun b : EuclideanSpace ℝ (ball P R) => b ⟨x, hx⟩) h
    · intro h
      ext x
      exact h x x.property
  have anti : Antitone K := by
    intro a b hab x hx
    exact (hK _ _).mpr fun g hg => (hK _ _).mp hx g (ball_mono P hab hg)
  have hex : ∃ n, ∃ R, Module.finrank ℝ (K R) = n := ⟨_, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have heq (R : ℕ) (hR : N ≤ R) : K R = K N :=
    Submodule.eq_of_le_of_finrank_le (anti hR) (hN ▸ Nat.find_min' hex ⟨R, rfl⟩)
  refine ⟨N, fun R hR => Fintype.linearIndependent_iff.mpr ?_⟩
  intro a ha
  have h : a ∈ K R := by
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    simpa [L, map_sum] using ha
  rw [heq _ hR] at h
  apply Fintype.linearIndependent_iff.mp hu
  change L a = 0
  ext x
  have hh : a ∈ K (N + P.wordLength x) := by rwa [heq _ (Nat.le_add_right _ _)]
  exact (hK _ _).mp hh x ((mem_ball P).mpr (Nat.le_add_left _ _))

private lemma residual_lift (u : Fin k → harmonic P) (R : ℕ) (i : Fin k) :
    ∃ v : harmonic P, v - u i ∈ Submodule.span ℝ (u '' Set.Iio i) ∧
      restrict P R v = gramSchmidt ℝ (restrict P R ∘ u) i := by
  let f := restrict P R ∘ u
  have h : f i - gramSchmidt ℝ f i ∈ Submodule.span ℝ (f '' Set.Iio i) := by
    rw [← span_gramSchmidt_Iio, sub_eq_iff_eq_add'.mpr (gramSchmidt_def'' ℝ f i)]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have h' : f i - gramSchmidt ℝ f i ∈ (Submodule.span ℝ (u '' Set.Iio i)).map (restrict P R) := by
    rw [Submodule.map_span, ← Set.image_comp]
    exact h
  obtain ⟨w, hw, he⟩ := h'
  refine ⟨u i - w, by simpa using Submodule.neg_mem _ hw, ?_⟩
  rw [map_sub, he]
  exact sub_sub_cancel _ _

private lemma residual_min (u : Fin k → harmonic P) (R : ℕ) (i : Fin k) :
    ∀ v : harmonic P, v - u i ∈ Submodule.span ℝ (u '' Set.Iio i) →
      residual P u R i ≤ mass P R v := by
  intro v hv
  obtain ⟨w, hw, he⟩ := residual_lift P u R i
  have hd : v - w ∈ Submodule.span ℝ (u '' Set.Iio i) := by
    simpa using Submodule.sub_mem _ hv hw
  have orth : inner ℝ (restrict P R w) (restrict P R (v - w)) = 0 := by
    rw [he]
    generalize v - w = z at hd ⊢
    induction hd using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      exact gramSchmidt_inv_triangular ℝ (restrict P R ∘ u) (show j < i from hj)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, inner_smul_right, hx, mul_zero]
  have eq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [← map_add, add_sub_cancel, he] at eq
  rw [← restrict_sq, residual]
  nlinarith [sq_nonneg ‖restrict P R (v - w)‖]

private lemma residual_mono (u : Fin k → harmonic P) (i : Fin k) :
    Monotone fun R => residual P u R i := by
  intro r R hr
  obtain ⟨v, hv, he⟩ := residual_lift P u R i
  refine (residual_min P u r i v hv).trans ?_
  change mass P r v ≤ ‖gramSchmidt ℝ (restrict P R ∘ u) i‖ ^ 2
  rw [← he, restrict_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (ball_mono P hr) fun _ _ _ => sq_nonneg _

-- A function bounded by a polynomial of degree p must have a step growing by at most
-- 4^(p+1), however far out we start looking.
private lemma scale (W : ℕ → ℝ) (p N : ℕ) (hN : 0 < N) (h : 0 < W N)
    (C : ℝ) (hc : ∀ n, 0 < n → W n ≤ C * n ^ p) :
    ∃ r ≥ N, W (4 * r) ≤ (4 : ℝ) ^ (p + 1) * W r := by
  by_contra! hh
  have lower (j : ℕ) : ((4 : ℝ) ^ (p + 1)) ^ j * W N ≤ W (4 ^ j * N) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ' (4 : ℕ), mul_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
        (hh _ (Nat.le_mul_of_pos_left _ (by positivity))).le
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C * N ^ p / W N) (by norm_num : (1 : ℝ) < 4)
  rw [div_lt_iff₀ h] at hj
  have he := (lower j).trans (hc _ (by positivity))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, pow_succ,
    mul_pow, pow_right_comm (4 : ℝ) p j] at he
  linarith only [he, mul_lt_mul_of_pos_left hj (show 0 < ((4 : ℝ) ^ j) ^ p by positivity)]

private lemma combined_growth {d C : ℕ} (hg : ∀ r, P.growth r ≤ C * (r + 1) ^ d)
    (u : Fin k → harmonic P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, 0 < t →
      (∏ i, residual P u t i) * (P.growth t : ℝ) ^ k ≤ B * t ^ ((2 * d + 2) * k) := by
  choose M hM hm using (fun i => (u i).property.2.2)
  let C₀ : ℝ := C * 2 ^ d
  let A (i : Fin k) := (C₀ * M i) ^ 2
  refine ⟨∏ i, A i, Finset.prod_nonneg (fun _ _ => sq_nonneg _), fun t ht => ?_⟩
  have hb : (P.growth t : ℝ) ≤ C₀ * (t : ℝ) ^ d := by
    have h : P.growth t ≤ C * (2 * t) ^ d := (hg t).trans (by gcongr; omega)
    rw [mul_pow, ← mul_assoc] at h
    unfold C₀
    exact_mod_cast h
  have hi (i : Fin k) : residual P u t i * P.growth t ≤ A i * (t : ℝ) ^ (2 * d + 2) := by
    have hq : mass P t (u i) ≤ (P.growth t : ℝ) * ((t : ℝ) * M i) ^ 2 := by
      rw [← card_ball, ← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro x hx
      have h := along_word P (u i).val (hm i) 1 x
      rw [one_mul, (u i).property.1, sub_zero] at h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((mem_ball P).mp hx)) (hM i))) _
    have hr := (residual_min P u t i (u i) (by simp)).trans hq
    calc
      _ ≤ ((P.growth t : ℝ) * ((t : ℝ) * M i) ^ 2) * P.growth t := by gcongr
      _ ≤ (C₀ * (t : ℝ) ^ d * ((t : ℝ) * M i) ^ 2) * (C₀ * (t : ℝ) ^ d) := by
        have := hb.trans' (Nat.cast_nonneg _)
        gcongr
      _ = _ := by unfold A; rw [pow_add, mul_comm 2 d, pow_mul]; ring
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => mul_nonneg (show 0 ≤ residual P u t i from sq_nonneg _) (Nat.cast_nonneg _))
    (fun i _ => hi i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_mul] using hprod

private theorem doubling {d C : ℕ} (hg : ∀ r, P.growth r ≤ C * (r + 1) ^ d)
    (hk : 0 < k) {u : Fin k → harmonic P} (hu : LinearIndependent ℝ u)
    {L : ℕ} (hL : 0 < L) :
    ∃ r : ℕ, 0 < r ∧ let R := 4 ^ L * r
      LinearIndependent ℝ (restrict P R ∘ u) ∧
      LinearIndependent ℝ (restrict P (4 * R) ∘ u) ∧
      P.growth R ≤ (4 ^ (2 * d + 3)) ^ L * P.growth r ∧
      (∏ i, residual P u (4 * R) i) ≤ (4 : ℝ) ^ ((2 * d + 3) * k) * ∏ i, residual P u R i := by
  obtain ⟨N, hN⟩ := independent_on_ball P hu
  let b (r : ℕ) := (P.growth r : ℝ)
  let D (t : ℕ) := ∏ i, residual P u t i
  let B (r : ℕ) := ∏ j ∈ Finset.range L, b (4 ^ j * r)
  let W (r : ℕ) := D (4 ^ L * r) ^ L * B r ^ k
  have bp (r : ℕ) : 0 < b r := by
    unfold b
    rw [← card_ball]
    exact Nat.cast_pos.mpr (ball_pos P r)
  have bm : Monotone b := by
    intro a c h
    unfold b
    rw [← card_ball, ← card_ball]
    exact Nat.cast_le.mpr (Finset.card_le_card (ball_mono P h))
  have dp (t : ℕ) (ht : N ≤ t) : 0 < D t := Finset.prod_pos fun i _ =>
    pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero i (hN _ ht))) _
  have dn (t : ℕ) : 0 ≤ D t := Finset.prod_nonneg fun _ _ => sq_nonneg _
  have dm : Monotone D := by
    intro a c h
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
      (fun i _ => residual_mono P u i h)
  have Bp (r : ℕ) : 0 < B r := Finset.prod_pos fun j _ => bp _
  have Bm : Monotone B := by
    intro a c h
    exact Finset.prod_le_prod₀ (fun _ _ => (bp _).le)
      (fun _ _ => bm (Nat.mul_le_mul_left _ h))
  have upper (r : ℕ) : B r ≤ b (4 ^ L * r) ^ L := by
    have h := Finset.prod_le_prod₀ (s := Finset.range L)
      (fun j _ => (bp (4 ^ j * r)).le) (fun j hj => bm (Nat.mul_le_mul_right r
        (Nat.pow_le_pow_right (by decide : 0 < 4) (Finset.mem_range.mp hj).le)))
    simpa only [Finset.prod_const, Finset.card_range] using h
  obtain ⟨C₀, hC₀, hc⟩ := combined_growth P hg u
  let p := (2 * d + 2) * k
  have hw (r : ℕ) (hr : 0 < r) :
      W r ≤ (C₀ * ((4 : ℝ) ^ L) ^ p) ^ L * (r : ℝ) ^ (p * L) := by
    let t := 4 ^ L * r
    calc
      _ ≤ D t ^ L * (b t ^ L) ^ k := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Bp _).le (upper r) _) (pow_nonneg (dn _) _)
      _ = (D t * b t ^ k) ^ L := by rw [mul_pow, pow_right_comm]
      _ ≤ (C₀ * (t : ℝ) ^ p) ^ L := pow_le_pow_left₀
        (mul_nonneg (dn _) (pow_nonneg (bp _).le _)) (hc t (by unfold t; positivity)) _
      _ = _ := by unfold t; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow _ _ p,
          ← mul_assoc, mul_pow, pow_mul (r : ℝ) p L]
  have hW : 0 < W (N + 1) := mul_pos (pow_pos (dp _ (Nat.le_succ N |>.trans
    (Nat.le_mul_of_pos_left _ (by positivity)))) _) (pow_pos (Bp _) _)
  obtain ⟨r, hr, hstep⟩ := scale W (p * L) (N + 1) (by omega) hW _ hw
  let R := 4 ^ L * r
  have hR : N ≤ R := (show N ≤ r by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h4 : R ≤ 4 * R := Nat.le_mul_of_pos_left _ (by decide)
  have hstep' : D (4 * R) ^ L * B (4 * r) ^ k ≤
      4 ^ ((2 * d + 3) * k * L) * (D R ^ L * B r ^ k) := by
    unfold W at hstep
    rw [mul_left_comm (4 ^ L) 4 r] at hstep
    have hkl : 1 ≤ k * L := Nat.mul_pos hk hL
    have hle : p * L + 1 ≤ (2 * d + 3) * k * L := by
      unfold p
      nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle)
      (mul_nonneg (pow_nonneg (dn _) _) (pow_nonneg (Bp _).le _)))
  refine ⟨r, by omega, hN _ hR, hN _ (hR.trans h4), ?_, ?_⟩
  · have hB : B (4 * r) ≤ ((4 : ℝ) ^ (2 * d + 3)) ^ L * B r := by
      apply (pow_le_pow_iff_left₀ (Bp _).le (mul_nonneg (by positivity) (Bp _).le) hk.ne').mp
      apply le_of_mul_le_mul_left _ (pow_pos (dp R hR) L)
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_left_comm (D R ^ L)]
      rw [mul_comm L k, ← mul_assoc (2 * d + 3) k L]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (dn _) (dm h4) _)
        (pow_nonneg (Bp _).le _)).trans hstep'
    have htel : B (4 * r) * b r = B r * b R := by
      have eq := (Finset.prod_range_succ' (fun j => b (4 ^ j * r)) L).symm.trans
        (Finset.prod_range_succ _ _)
      simpa only [pow_succ, mul_assoc, pow_zero, one_mul, B, R] using eq
    have he : b R ≤ ((4 : ℝ) ^ (2 * d + 3)) ^ L * b r := by
      apply le_of_mul_le_mul_left _ (Bp r)
      rw [← htel, mul_left_comm (B r), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB (bp _).le
    unfold b at he
    exact_mod_cast he
  · change D (4 * R) ≤ _ * D R
    apply (pow_le_pow_iff_left₀ (dn _) (mul_nonneg (by positivity) (dn _)) hL.ne').mp
    apply le_of_mul_le_mul_right _ (pow_pos (Bp r) k)
    rw [mul_pow, ← pow_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Bp _).le
      (Bm (Nat.le_mul_of_pos_left r (by decide : 0 < 4))) _) (pow_nonneg (dn _) _)).trans hstep'

/-- Given an independent family of `k > 0` normalized Lipschitz harmonic functions and a
volume growth bound of degree `d`, set `A = 4 ^ (2 * d + 3)`. For every `L > 0` there is a
positive radius `r` with `R = 4 ^ L * r` such that the volume ratio is at most `A ^ L` and a
family of `k` such functions orthonormal on the radius `4 * R` ball has total square mass at
least `k / A` on the radius `R` ball. -/
public theorem good_scale {d C : ℕ} (hg : ∀ r, P.growth r ≤ C * (r + 1) ^ d)
    (hk : 0 < k) {u : Fin k → harmonic P} (hu : LinearIndependent ℝ u)
    {L : ℕ} (hL : 0 < L) :
    ∃ r : ℕ, 0 < r ∧ let R := 4 ^ L * r
      P.growth R ≤ (4 ^ (2 * d + 3)) ^ L * P.growth r ∧
      ∃ v : Fin k → harmonic P, Orthonormal ℝ (restrict P (4 * R) ∘ v) ∧
        (k : ℝ) ≤ 4 ^ (2 * d + 3) * ∑ i, mass P R (v i) := by
  obtain ⟨r, hr, hs⟩ := doubling P hg hk hu hL
  let R := 4 ^ L * r
  obtain ⟨hi, hi', hb, hd⟩ := hs
  refine ⟨r, hr, hb, ?_⟩
  choose w hw hw' using residual_lift P u (4 * R)
  let f := restrict P (4 * R) ∘ u
  let v (i : Fin k) := ‖gramSchmidt ℝ f i‖⁻¹ • w i
  have hnorm : restrict P (4 * R) ∘ v = gramSchmidtNormed ℝ f := by
    funext i
    simp only [Function.comp_apply, v, map_smul, hw', gramSchmidtNormed, f,
      RCLike.ofReal_real_eq_id, id_eq]
  refine ⟨v, hnorm ▸ gramSchmidtNormed_orthonormal hi', ?_⟩
  let A := (4 : ℝ) ^ (2 * d + 3)
  let z (i : Fin k) := A * mass P R (v i)
  have hz (i : Fin k) : 0 ≤ z i :=
    mul_nonneg (by unfold A; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmul (i : Fin k) : A * residual P u R i ≤ z i * residual P u (4 * R) i := by
    have hn := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hi')
    refine (mul_le_mul_of_nonneg_left (residual_min P u R i (w i) (hw i))
      (by unfold A; positivity : 0 ≤ A)).trans_eq ?_
    change A * mass P R (w i) = A * mass P R (‖gramSchmidt ℝ f i‖⁻¹ • w i).val *
      ‖gramSchmidt ℝ f i‖ ^ 2
    rw [← restrict_sq, ← restrict_sq, map_smul, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, mul_pow, inv_pow]
    have hn' : ‖gramSchmidt ℝ f i‖ ≠ 0 := hn
    field_simp
  have hd' : (∏ i, residual P u (4 * R) i) ≤ A ^ k * ∏ i, residual P u R i := by
    unfold A
    rw [← pow_mul]
    exact hd
  have hp : 0 < ∏ i, residual P u (4 * R) i :=
    Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero i hi')) _
  have hz' : 1 ≤ ∏ i, z i := by
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul]
    refine hd'.trans ?_
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => mul_nonneg (show 0 ≤ A by unfold A; positivity)
        (show 0 ≤ residual P u R i from sq_nonneg _)) (fun i _ => hmul i)
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simpa using hk') (fun i _ => hz i)
  simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    mul_one, one_mul] at hm
  have h1 : 1 ≤ (∑ i, z i) / k :=
    (Real.one_le_rpow hz' (by positivity)).trans hm
  rw [le_div_iff₀ hk', one_mul] at h1
  simpa only [z, A, ← Finset.mul_sum] using h1

end MathlibExt.GroupTheory.PolynomialGrowth
