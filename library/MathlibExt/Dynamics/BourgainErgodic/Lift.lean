/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BourgainErgodic.Moments
public import MathlibExt.Dynamics.BourgainErgodic.Scalar

/-! # Lifting cyclic multipliers to a separate residue coordinate -/

@[expose] public noncomputable section

open Filter Finset
open scoped BigOperators ComplexConjugate

namespace PolynomialAverages

variable {L : ℕ} [NeZero L]

def model (a : Poly) (e A t u : ℕ) (w : Kernel) (j : ZMod L) : ℂ :=
  ∑ b ∈ grid e A t u L, (mask e t (j - b) : ℂ) * a.complete (period A A t) (freq b) *
    symbol w (freq (j - b))

variable {e A t u v r s : ℕ}

private inductive Band (e A t u r : ℕ) : (ZMod L → Signal L) → Prop
  | atom {b j : ZMod L} (hb : b ∈ grid e A t u L)
      (hj : widthDen e t * gap (freq j) ≤ r) (a : ℂ) :
      Band e A t u r (fun x z => a * ZMod.stdAddChar (j * x) * ZMod.stdAddChar (b * z))
  | add {f g : ZMod L → Signal L} (hf : Band e A t u r f) (hg : Band e A t u r g) :
      Band e A t u r (f + g)

variable {F G : ZMod L → Signal L}

private theorem Band.const (a : ℂ) : Band e A t u r (fun _ _ : ZMod L => a) := by
  simpa using Band.atom (show (0 : ZMod L) ∈ grid e A t u L by simp [grid, degree])
    (j := 0) (r := r) (by simp [freq, gap]) a

private theorem Band.sum {ι : Type*} (S : Finset ι) (H : ι → ZMod L → Signal L)
    (hh : ∀ i ∈ S, Band e A t u r (H i)) : Band e A t u r (fun x z => ∑ i ∈ S, H i x z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Band.const (e := e) (A := A) (t := t) (u := u) (r := r) (L := L) 0)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact Band.add (hh i (mem_insert_self _ _)) (ih fun j hj => hh j (mem_insert_of_mem hj))

private theorem Band.mul (hf : Band e A t u r F) (hg : Band e A t v s G) :
    Band e A t (u + v) (r + s) (F * G) := by
  induction hf with
  | add _ _ h₁ h₂ => rw [add_mul]; exact h₁.add h₂
  | @atom b j hb hj a =>
    induction hg with
    | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂
    | @atom c l hc hl d =>
      have h : widthDen e t * gap (freq (j + l)) ≤ ((r + s : ℕ) : ℝ) := by
        rw [freq_add, Nat.cast_add]
        apply (mul_le_mul_of_nonneg_left (gap_add _ _) (Nat.cast_nonneg _)).trans
        rw [mul_add]
        exact add_le_add hj hl
      convert Band.atom (grid_add hb hc) h (a * d) using 1
      ext x z
      simp only [Pi.mul_apply, add_mul, AddChar.map_add_eq_mul]
      ring

private theorem Band.conj (hf : Band e A t u r F) :
    Band e A t u r (fun x z => star (F x z)) := by
  induction hf with
  | @atom b j hb hj a =>
    convert Band.atom (grid_neg.mpr hb) (j := -j) (by rwa [freq_neg]) (star a) using 1
    ext x z
    simp only [neg_mul, AddChar.map_neg_eq_conj, starRingEnd_apply, star_mul]
    ring
  | add _ _ h₁ h₂ => simp only [Pi.add_apply, star_add]; exact h₁.add h₂

private theorem Band.pow (hf : Band e A t u r F) (n : ℕ) :
    Band e A t (n * u) (n * r) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Band.const 1
  | succ n ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact ih.mul hf

private theorem Band.diagonal (hf : Band e A t u r F)
    (hs : ∀ b ∈ grid e A t u L, b ≠ 0 → (r : ℝ) < widthDen e t * gap (freq b)) :
    (𝔼 x, F x x) = 𝔼 x, 𝔼 z, F x z := by
  induction hf with
  | add _ _ h₁ h₂ => simp only [Pi.add_apply, expect_add_distrib, h₁, h₂]
  | @atom b j hb hj a =>
    by_cases hz : b = 0
    · simp [hz]
    have hne : j + b ≠ 0 := by
      intro h
      rw [add_eq_zero_iff_eq_neg.mp h, freq_neg] at hj
      exact (hs b hb hz).not_ge hj
    conv_rhs =>
      simp only [expect_eq_sum_div_card, ← mul_sum, char_sum, ite_eq_right hz, mul_zero,
        zero_div, sum_const_zero]
    simp only [expect_eq_sum_div_card, mul_assoc, ← AddChar.map_add_eq_mul, ← add_mul,
      ← mul_sum, char_sum, ite_eq_right hne, mul_zero, zero_div]

private theorem lift_moment (e A u k : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (l : ℕ) [NeZero l],
    ∀ h : ZMod l → Signal l,
      (∀ b ∈ grid e A t u l, spectrum (univ.filter fun j => 0 < mask e t j) (h b)) →
      (𝔼 x, ‖∑ b ∈ grid e A t u l, ZMod.stdAddChar (b * x) * h b x‖ ^ (2 * k)) =
        𝔼 x, 𝔼 z, ‖∑ b ∈ grid e A t u l, ZMod.stdAddChar (b * z) * h b x‖ ^ (2 * k) := by
  filter_upwards [separation e A (k * (u + u)) (k * (1 + 1))] with t hsep
  intro l hl h hh
  let F (x z : ZMod l) := ∑ b ∈ grid e A t u l, ZMod.stdAddChar (b * z) * h b x
  have hf : Band e A t u 1 F := by
    unfold F
    apply Band.sum
    intro b hb
    let S := univ.filter fun j : ZMod l => 0 < mask e t j
    have heq (x : ZMod l) : h b x =
        ∑ j ∈ S, ((l : ℂ)⁻¹ * ZMod.dft (h b) j) * ZMod.stdAddChar (j * x) := by
      calc
        _ = ZMod.dft.symm (ZMod.dft (h b)) x := (congrFun (ZMod.dft.symm_apply_apply _) x).symm
        _ = ∑ j, ((l : ℂ)⁻¹ * ZMod.dft (h b) j) * ZMod.stdAddChar (j * x) := by
          rw [ZMod.invDFT_apply, smul_eq_mul, mul_sum]
          exact sum_congr rfl fun j _ => by rw [smul_eq_mul]; ring
        _ = _ := (sum_subset (subset_univ S) fun j _ hj => by rw [hh b hb j hj]; simp).symm
    simp_rw [heq, mul_sum]
    apply Band.sum
    intro j hj
    have hj' : widthDen e t * gap (freq j) ≤ ((1 : ℕ) : ℝ) := by
      have h₁ := (mem_filter.mp hj).2
      rw [mask, lt_max_iff] at h₁
      exact_mod_cast (show (widthDen e t : ℝ) * gap (freq j) ≤ 1 by
        linarith [h₁.resolve_left (lt_irrefl _)])
    simp_rw [mul_comm (ZMod.stdAddChar (b * _))]
    exact Band.atom hb hj' _
  have heq (x z : ZMod l) : ((F * (fun x z => star (F x z))) ^ k) x z =
      ((‖F x z‖ ^ (2 * k) : ℝ) : ℂ) := by
    change (F x z * conj (F x z)) ^ k = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    simp only [Complex.ofReal_pow]
  have he := ((hf.mul hf.conj).pow k).diagonal (hsep l)
  apply Complex.ofReal_injective
  simp only [heq, expect_eq_sum_div_card] at he
  simpa only [F, expect_eq_sum_div_card, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_natCast] using he

private def demod (f : Signal L) (b x : ZMod L) := f x * ZMod.stdAddChar (-(b * x))

private def envelope (K : ZMod L → ℝ) (f : Signal L) (b x : ZMod L) :=
  ∑ y, (K y : ℂ) * demod f b (x + y)

private def lift (E : Finset (ZMod L)) (h : ZMod L → Signal L) (x z : ZMod L) :=
  ∑ b ∈ E, ZMod.stdAddChar (b * z) * h b x

private theorem demod_dft (f : Signal L) (b j : ZMod L) :
    ZMod.dft (demod f b) j = ZMod.dft f (j + b) := by
  simp only [ZMod.dft_apply, smul_eq_mul, demod]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm (f x), ← mul_assoc, ← AddChar.map_add_eq_mul, mul_add, neg_add, mul_comm b x]

private theorem envelope_dft {K : ZMod L → ℝ}
    (hK : ∀ b, (∑ y, (K y : ℂ) * ZMod.stdAddChar (b * y)) = mask e t b)
    (f : Signal L) (b j : ZMod L) :
    ZMod.dft (envelope K f b) j = (mask e t j : ℂ) * ZMod.dft f (j + b) := by
  have he : envelope K f b = ∑ y, (K y : ℂ) • (fun x => demod f b (x + y)) := by
    ext x
    simp [envelope]
  rw [he, map_sum, Finset.sum_apply, ← hK, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, dft_shift, demod_dft, mul_assoc, mul_comm j y]

private theorem lift_project (E : Finset (ZMod L)) (K : ZMod L → ℝ) (f : Signal L)
    (x z : ZMod L) : lift E (envelope K f) x z = project E (fun y => K (y - x)) f z := by
  unfold lift envelope project demod
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  dsimp only
  rw [show Equiv.addLeft x y = x + y from rfl, add_sub_cancel_left, sub_eq_add_neg,
    mul_add b z, mul_neg, AddChar.map_add_eq_mul]
  ring

private theorem lift_estimate {k : ℕ} (hk : 2 ≤ k) (e A u : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ (l : ℕ) [NeZero l],
      ∀ K : ZMod l → ℝ, (∀ y, 0 ≤ K y) → ∑ y, K y = 1 →
      (∀ b, (∑ y, (K y : ℂ) * ZMod.stdAddChar (b * y)) = mask e t b) → ∀ f : Signal l,
      (𝔼 x, 𝔼 z, ‖lift (grid e A t u l) (envelope K f) x z‖ ^ (2 * k)) ≤
        C * 𝔼 y, ‖f y‖ ^ (2 * k) := by
  obtain ⟨C, hC, hp⟩ := projection_moment hk u
  refine ⟨C, hC, ?_⟩
  filter_upwards [separation e A (2 * k * u) 1] with t hsep
  intro l hl K hK hK₁ hKF f
  have hm (x : ZMod l) : Matches (grid e A t (2 * k * u) l) (fun y => K (y - x)) := by
    refine ⟨fun _ => hK _, (Equiv.subRight x).sum_comp K |>.trans hK₁, ?_⟩
    intro b hb hb'
    have he' : (∑ y, (K (y - x) : ℂ) * ZMod.stdAddChar (b * y)) =
        ZMod.stdAddChar (b * x) * ∑ y, (K y : ℂ) * ZMod.stdAddChar (b * y) := by
      rw [mul_sum]
      symm
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
      rw [show Equiv.addLeft x y = x + y from rfl, add_sub_cancel_left, mul_add,
        AddChar.map_add_eq_mul]
      ring
    have hh := hsep l b hb hb'
    rw [Nat.cast_one] at hh
    rw [he', hKF, mask, max_eq_left (by linarith), Complex.ofReal_zero, mul_zero]
  simp_rw [lift_project]
  refine (expect_le_expect (fun x _ => hp e A t l _ (hm x) f)).trans_eq ?_
  rw [← mul_expect, expect_sum_comm]
  congr 1
  simp only [expect_eq_sum_div_card, ← sum_div, ← sum_mul]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  have h : ∑ x, K (y - x) = 1 := (Equiv.subLeft y).sum_comp K |>.trans hK₁
  rw [h, one_mul]

private theorem multiplier_lift (a : Poly) (e A t u : ℕ) {K : ZMod L → ℝ}
    (hK : ∀ b, (∑ y, (K y : ℂ) * ZMod.stdAddChar (b * y)) = mask e t b)
    (w : Kernel) (f : Signal L) :
    let h := fun b => a.complete (period A A t) (freq b) • applyKernel w (envelope K f b)
    multiplier (model a e A t u w) f = fun x => lift (grid e A t u L) h x x := by
  intro h
  have he : (fun x => lift (grid e A t u L) h x x) =
      ∑ b ∈ grid e A t u L, demod (h b) (-b) := by
    ext x
    simp [lift, demod, mul_comm]
  rw [he]
  apply ZMod.dft.injective
  unfold multiplier
  rw [LinearEquiv.apply_symm_apply, map_sum]
  ext j
  rw [Finset.sum_apply, model, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [demod_dft, ← sub_eq_add_neg]
  unfold h
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← multiplier_symbol]
  unfold multiplier
  rw [LinearEquiv.apply_symm_apply, Function.comp_apply, envelope_dft hK, sub_add_cancel]
  ring

theorem symbol_avg (a : ℕ → ℕ) (n : ℕ) (b : ZMod L) :
    symbol (avg a n) (freq b) = 𝔼 j ∈ range n, ZMod.stdAddChar ((a j : ZMod L) * b) := by
  simp only [symbol_poly, phase_freq, expect_eq_sum_div_card, card_range, inv_mul_eq_div]

private theorem kernel_lift (w : Kernel) (E : Finset (ZMod L)) (h : ZMod L → Signal L)
    (x z : ZMod L) : lift E (fun b => applyKernel w (h b)) x z =
      applyKernel w (fun y => lift E h y z) x := by
  simp only [lift, applyKernel, Finsupp.sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => mul_left_comm _ _ _

theorem norm_average {ι : Type*} (S : Finset ι) (hs : S.Nonempty)
    (F : ι → ℂ) (n : ℕ) : ‖𝔼 j ∈ S, F j‖ ^ n ≤ 𝔼 j ∈ S, ‖F j‖ ^ n := by
  have hS : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have h := (convexOn_pow (𝕜 := ℝ) n).map_sum_le (t := S) (p := fun i => ‖F i‖)
    (w := fun _ => (S.card : ℝ)⁻¹) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS.ne']) (fun i _ => norm_nonneg _)
  simp only [smul_eq_mul, inv_mul_eq_div, ← sum_div] at h
  rw [expect_eq_sum_div_card, norm_div, Complex.norm_natCast, expect_eq_sum_div_card]
  exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (norm_sum_le _ _) hS.le)
    n).trans h

private theorem complete_lift (a : Poly) {D : ℕ} (hD : 0 < D) (E : Finset (ZMod L))
    (h : ZMod L → Signal L) (x : ZMod L) (n : ℕ) :
    (𝔼 z, ‖lift E (fun b => a.complete D (freq b) • h b) x z‖ ^ n) ≤
      𝔼 z, ‖lift E h x z‖ ^ n := by
  have he (z : ZMod L) : lift E (fun b => a.complete D (freq b) • h b) x z =
      𝔼 j ∈ range D, lift E h x (z + a.seq j) := by
    simp only [lift, Poly.complete, symbol_avg, Pi.smul_apply, smul_eq_mul]
    rw [expect_sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [expect_mul, mul_expect]
    refine expect_congr rfl fun j _ => ?_
    rw [mul_add, AddChar.map_add_eq_mul, mul_comm b (a.seq j : ZMod L), mul_assoc]
  simp_rw [he]
  refine (expect_le_expect (fun z _ =>
    norm_average _ (nonempty_range_iff.mpr hD.ne') _ n)).trans_eq ?_
  rw [expect_comm]
  have hh (j : ℕ) : (𝔼 z, ‖lift E h x (z + a.seq j)‖ ^ n) = 𝔼 z, ‖lift E h x z‖ ^ n :=
    Fintype.expect_equiv (Equiv.addRight (a.seq j : ZMod L)) _ _ fun _ => rfl
  simp_rw [hh, expect_const (nonempty_range_iff.mpr hD.ne')]

theorem conj_multiplier {b : Signal L} {p C : ℝ} (h : Strong p C (multiplier b)) :
    Strong p C (multiplier fun j => conj (b j)) := by
  let R (f : Signal L) (x : ZMod L) := conj (f (-x))
  have he (f : Signal L) : moment p (R f) = moment p f :=
    Fintype.expect_equiv (Equiv.neg _) _ _ fun x => by simp [R]
  have hd (f : Signal L) (j : ZMod L) : ZMod.dft (R f) j = conj (ZMod.dft f j) := by
    rw [ZMod.dft_apply, ZMod.dft_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
    simp only [R, Equiv.neg_apply, neg_mul, neg_neg, smul_eq_mul, map_mul (starRingEnd ℂ),
      AddChar.map_neg_eq_conj]
  intro f
  have hw : multiplier (fun j => conj (b j)) f = R (multiplier b (R f)) := by
    apply ZMod.dft.injective
    ext j
    rw [hd]
    simp only [multiplier, LinearEquiv.apply_symm_apply, hd, map_mul (starRingEnd ℂ),
      starRingEnd_self_apply]
  rw [hw, he]
  exact (h (R f)).trans_eq (by rw [he])

theorem model_signed_bound (a : Poly) (e A u k : ℕ)
    (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      ∀ (l : ℕ) [NeZero l], Fits e A t l → ∀ (w : Kernel) (B : ℝ),
        Strong (2 * k) B (applyKernel (L := l) w) →
        Strong (2 * k) (C * B) (multiplier (fun j : ZMod l => conj (model a e A t u w j))) := by
  obtain ⟨C, hC, hproj⟩ := lift_estimate hk e A u
  refine ⟨C, hC, ?_⟩
  filter_upwards [hproj, lift_moment e A u k, eventually_ge_atTop 2]
    with t hp hlift ht
  intro l hl hfit w B hB
  apply conj_multiplier
  obtain ⟨K, hK, hK₁, hKF⟩ := mask_kernel ht hfit
  let E := grid e A t u l
  let D := period A A t
  have hD : 0 < D := prod_pos fun p h => pow_pos (mem_filter.mp h).2.pos _
  have hpow (x : ℝ) : x ^ (2 * (k : ℝ)) = x ^ (2 * k) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.rpow_natCast x (2 * k)
  simp only [Strong, moment, hpow] at hB ⊢
  have hB₀ : 0 ≤ B := by
    have h := hB (fun _ => 1)
    simp only [norm_one, one_pow, expect_const univ_nonempty, mul_one] at h
    exact (expect_nonneg (fun _ _ => by positivity)).trans h
  intro f
  let H := envelope K f
  let V (b : ZMod l) := applyKernel w (H b)
  let W (b : ZMod l) := a.complete D (freq b) • V b
  have hW : ∀ b ∈ E, spectrum (univ.filter fun j => 0 < mask e t j) (W b) := by
    intro b _ j hj
    have heq : mask e t j = 0 := le_antisymm (le_of_not_gt fun h =>
      hj (mem_filter.mpr ⟨mem_univ _, h⟩)) (le_max_left _ _)
    unfold W V H
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ← multiplier_symbol]
    simp only [multiplier, LinearEquiv.apply_symm_apply, envelope_dft hKF, heq,
      Complex.ofReal_zero, zero_mul, mul_zero]
  rw [multiplier_lift a e A t u hKF]
  change (𝔼 x, ‖lift E W x x‖ ^ (2 * k)) ≤ C * B * _
  refine (hlift l W hW).trans_le ?_
  change (𝔼 x, 𝔼 z, ‖lift E W x z‖ ^ (2 * k)) ≤ _
  calc
    _ ≤ 𝔼 x, 𝔼 z, ‖lift E V x z‖ ^ (2 * k) :=
      expect_le_expect fun x _ => complete_lift a hD E V x _
    _ ≤ B * 𝔼 x, 𝔼 z, ‖lift E H x z‖ ^ (2 * k) := by
      rw [expect_comm, expect_comm _ _ (fun x z => ‖lift E H x z‖ ^ (2 * k)), mul_expect]
      refine expect_le_expect fun z _ => ?_
      simp only [V, kernel_lift]
      exact hB (fun x => lift E H x z)
    _ ≤ _ := by
      rw [mul_comm C B, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp l K hK hK₁ hKF f) hB₀

end PolynomialAverages
