/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BourgainErgodic.Comparison

/-! # Maximum error in a geometric block -/

@[expose] public noncomputable section

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate Topology

namespace PolynomialAverages

variable {L : ℕ} [NeZero L]

def MeanBound (k : ℕ) (C : ℝ) (b : Signal L) :=
  ∀ g : Signal L, (∀ x, ‖g x‖ ≤ 1) →
    (𝔼 x, ‖multiplier (fun j => conj (b j)) g x‖ ^ (2 * k)) ≤ C

private theorem adjoint (b f g : Signal L) :
    ∑ x, multiplier b f x * conj (g x) =
      ∑ x, f x * conj (multiplier (fun j => conj (b j)) g x) := by
  rw [scalar_product, scalar_product f]
  simp only [multiplier, LinearEquiv.apply_symm_apply, map_mul (starRingEnd ℂ),
    starRingEnd_self_apply]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

private theorem big_pair {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hkp : (k + 1 : ℝ) ≤ k * p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ 1 + x ^ p + y ^ (k + 1) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  by_cases h : x ≤ y ^ k
  · exact le_add_of_nonneg_of_le (by positivity) (by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h hy)
  apply le_add_of_le_of_nonneg _ (by positivity)
  rcases le_total x 1 with h₁ | h₁
  · have hy' : y ≤ 1 := by
      by_contra! hy'
      exact h (h₁.trans (one_le_pow₀ hy'.le))
    exact le_add_of_le_of_nonneg ((mul_le_of_le_one_right hx hy').trans h₁) (by positivity)
  have hx' := zero_lt_one.trans_le h₁
  have he : y ≤ x ^ (p - 1) := by
    rw [← pow_le_pow_iff_left₀ hy (by positivity) (by omega : k ≠ 0),
      ← Real.rpow_mul_natCast hx]
    exact (le_of_not_ge h).trans (le_trans (Real.rpow_one x).symm.le
      (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)))
  apply le_add_of_nonneg_of_le zero_le_one
  apply (mul_le_mul_of_nonneg_left he hx).trans
  rw [Real.rpow_sub_one hx'.ne', mul_div_cancel₀ _ hx'.ne']

theorem truncate {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hkp : (k + 1 : ℝ) ≤ k * p) {C : ℝ} (hC : 0 < C) {u : ℝ} (hu : 0 < u)
    (b : Signal L) (hb : ∀ j, ‖b j‖ ≤ C / u ^ (k + 1)) (hadj : MeanBound k C b)
    (f : Signal L) : (𝔼 x, ‖multiplier b f x‖) ≤
      (1 + C ^ 2 + C) / u * (1 + moment p f) := by
  let F := multiplier b f
  let g : Signal L := fun x => F x / (‖F x‖ : ℂ)
  have hg (x : ZMod L) : ‖g x‖ ≤ 1 := by
    simp only [g, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have hgf (x : ZMod L) : F x * conj (g x) = (‖F x‖ : ℂ) := by
    by_cases he : F x = 0
    · simp [he]
    simp only [g, map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj', sq]
    rw [mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr he)]
  let G := multiplier (fun j => conj (b j)) g
  have hpair : (𝔼 x, ‖F x‖) ≤ 𝔼 x, ‖f x‖ * ‖G x‖ := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he : ((∑ x, ‖F x‖ : ℝ) : ℂ) = ∑ x, f x * conj (G x) := by
      rw [Complex.ofReal_sum, ← adjoint b f g]
      exact sum_congr rfl fun x _ => (hgf x).symm
    rw [← Real.norm_of_nonneg (sum_nonneg (fun x _ => norm_nonneg (F x))),
      ← Complex.norm_real, he]
    exact (norm_sum_le _ _).trans (by simp)
  have h₂ : (𝔼 x, ‖G x‖ ^ 2) ≤ (C / u ^ (k + 1)) ^ 2 := by
    have h := plancherel_bound (b := fun j => conj (b j)) (C := C / u ^ (k + 1))
      (fun j => by rw [Complex.norm_conj]; exact hb j) g
    simp only [moment, Real.rpow_two] at h
    refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
    exact (expect_le_expect (fun x _ => pow_le_one₀ (norm_nonneg _) (hg x) (n := 2))).trans_eq
      (expect_const univ_nonempty 1)
  let U := u ^ (k + 1)
  have hhigh : (𝔼 x, (u * ‖G x‖) ^ (k + 1)) ≤ C ^ 2 + C := by
    have h (x : ZMod L) : (u * ‖G x‖) ^ (k + 1) ≤
        U ^ 2 * ‖G x‖ ^ 2 + ‖G x‖ ^ (2 * k) := by
      rw [mul_pow, pow_succ ‖G x‖, pow_mul' ‖G x‖ 2 k]
      change U * _ ≤ _
      nlinarith only [sq_nonneg (U * ‖G x‖ - ‖G x‖ ^ k), sq_nonneg (U * ‖G x‖),
        sq_nonneg (‖G x‖ ^ k)]
    apply (expect_le_expect (fun x _ => h x)).trans
    rw [expect_add_distrib, ← mul_expect]
    apply add_le_add _ (hadj g hg)
    exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg U)).trans_eq (by unfold U; field_simp)
  apply hpair.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hu, expect_mul]
  have hp₀ : 0 ≤ moment p f := expect_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have h (x : ZMod L) : ‖f x‖ * ‖G x‖ * u ≤ 1 + ‖f x‖ ^ p + (u * ‖G x‖) ^ (k + 1) := by
    rw [mul_assoc, mul_comm ‖G x‖]
    exact big_pair hk hkp (norm_nonneg _) (by positivity)
  apply (expect_le_expect fun x _ => h x).trans
  rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty]
  unfold moment at hp₀ ⊢
  linarith only [hhigh, mul_nonneg (show 0 ≤ C ^ 2 + C by positivity) hp₀]

private def signs (I : Finset (ℕ × ℕ)) (ω : I → Bool) (j : ℕ × ℕ) : ℝ :=
  if h : j ∈ I then (if ω ⟨j, h⟩ then 1 else -1) else 0

private theorem signs_abs (I : Finset (ℕ × ℕ)) (ω : I → Bool) (j : ℕ × ℕ) (hj : j ∈ I) :
    |signs I ω j| = 1 := by
  simp only [signs, dite_eq_left hj]
  split <;> simp

omit [NeZero L] in
private theorem signs_max (I : Finset (ℕ × ℕ)) (F : ℕ → Signal L) (x : ZMod L)
    {j : ℕ × ℕ} (hj : j ∈ I) :
    ‖F j.2 x - F j.1 x‖ ≤ 𝔼 ω : I → Bool, ‖increments I (signs I ω) F x‖ := by
  let flip (ω : I → Bool) (k : I) := if k.val = j then !ω k else ω k
  have hinv : Function.Involutive flip := by
    intro ω
    ext k
    simp only [flip]
    split <;> simp
  let e := hinv.toPerm
  let V (ω : I → Bool) := increments I (signs I ω) F x
  have h (ω : I → Bool) : 2 * ‖F j.2 x - F j.1 x‖ ≤ ‖V ω‖ + ‖V (e ω)‖ := by
    refine le_trans (le_of_eq ?_) (norm_sub_le (V ω) (V (e ω)))
    have he : V ω - V (e ω) =
        (2 * signs I ω j : ℝ) • (F j.2 x - F j.1 x) := by
      simp only [V, increments, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, ← sum_sub_distrib]
      rw [sum_eq_single_of_mem j hj ?_]
      · have hs : signs I (e ω) j = -signs I ω j := by
          change signs I (flip ω) j = _
          simp only [signs, dite_eq_left hj, flip, ite_eq_left rfl]
          cases ω ⟨j, hj⟩ <;> norm_num
        rw [hs, neg_smul, sub_neg_eq_add, two_mul, add_smul]
      · intro k hk hkj
        have hs : signs I (e ω) k = signs I ω k := by
          change signs I (flip ω) k = _
          simp [signs, hk, flip, hkj]
        rw [hs, sub_self]
    rw [he, norm_smul, Real.norm_eq_abs, abs_mul, signs_abs _ _ _ hj, mul_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := expect_le_expect (s := univ) (fun ω _ => h ω)
  rw [expect_const univ_nonempty, expect_add_distrib, show (𝔼 ω, ‖V (e ω)‖) = 𝔼 ω, ‖V ω‖ from
    Fintype.expect_equiv e _ _ fun _ => rfl, ← two_mul] at hh
  exact le_of_mul_le_mul_left hh (by norm_num)

private def mesh (s : Finset ℕ) (a n : ℕ) :=
  (s ×ˢ s).filter fun j => j.2 = j.1 + n ∧ ∃ k ≤ j.1, j.1 = a + k * n

private theorem mesh_admissible (s : Finset ℕ) (a n : ℕ) (hn : 0 < n)
    (ω : mesh s a n → Bool) : Admissible s (mesh s a n) (signs (mesh s a n) ω) := by
  constructor
  · intro j hj
    obtain ⟨h, he, _⟩ := mem_filter.mp hj
    exact ⟨(mem_product.mp h).1, (mem_product.mp h).2, by omega, (signs_abs _ _ _ hj).le⟩
  · intro j hj l hl hne
    obtain ⟨_, hj', i, _, hi⟩ := mem_filter.mp hj
    obtain ⟨_, hl', k, _, hk⟩ := mem_filter.mp hl
    rcases lt_trichotomy i k with h | h | h
    · have h' := Nat.mul_le_mul_right n (show i + 1 ≤ k from h)
      rw [Nat.succ_mul] at h'
      omega
    · subst i; exact (hne (Prod.ext (by omega) (by omega))).elim
    · have h' := Nat.mul_le_mul_right n (show k + 1 ≤ i from h)
      rw [Nat.succ_mul] at h'
      omega

private theorem prefix_max {d a b : ℕ} (hs : (Ico a b).Nonempty)
    (hcard : (Ico a b).card ≤ 2 ^ d) (F : ℕ → Signal L) (C : ℝ)
    (h₀ : ∀ i ∈ Ico a b, (𝔼 x, ‖F i x‖) ≤ C)
    (h : ∀ I σ, Admissible (Ico a b) I σ → (𝔼 x, ‖increments I σ F x‖) ≤ C) :
    (𝔼 x, (Ico a b).sup' hs (fun i => ‖F i x‖)) ≤ (d + 1 : ℝ) * C := by
  let s := Ico a b
  let M (l : ℕ) (x : ZMod L) :=
    𝔼 ω, ‖increments (mesh s a (2 ^ l)) (signs (mesh s a (2 ^ l)) ω) F x‖
  have hM (l : ℕ) : (𝔼 x, M l x) ≤ C := by
    unfold M
    rw [expect_comm]
    apply (expect_le_expect (fun ω _ => h _ _
      (mesh_admissible s a (2 ^ l) (by positivity) ω))).trans
    rw [expect_const univ_nonempty]
  have ha : a ∈ s := mem_Ico.mpr ⟨le_rfl, nonempty_Ico.mp hs⟩
  have hx (x : ZMod L) : s.sup' hs (fun i => ‖F i x‖) ≤ ‖F a x‖ + ∑ l ∈ range d, M l x := by
    refine sup'_le _ _ fun i hi => ?_
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
    let j (l : ℕ) := a + (i - a) / (2 ^ l) * (2 ^ l)
    have hj (l : ℕ) : j l ∈ s := mem_Ico.mpr ⟨Nat.le_add_right _ _, by
      have := Nat.div_mul_le_self (i - a) (2 ^ l)
      unfold j
      omega⟩
    have hj₀ : j 0 = i := by simp [j, Nat.add_sub_of_le h₁]
    have hjd : j d = a := by
      rw [Nat.card_Ico] at hcard
      simp [j, Nat.div_eq_of_lt (show i - a < 2 ^ d by omega)]
    have he := sum_range_sub' (fun l => F (j l) x) d
    rw [hj₀, hjd] at he
    apply le_trans (b := ‖F a x‖ + ‖F i x - F a x‖)
    · simpa using norm_add_le (F a x) (F i x - F a x)
    rw [← he]
    apply add_le_add le_rfl
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    let r := (i - a) / 2 ^ l
    have hj' : j (l + 1) = a + (r / 2 * 2) * 2 ^ l := by
      simp only [j, r, Nat.div_div_eq_div_mul, pow_succ]; ring
    have hstep : j l = j (l + 1) ∨ j l = j (l + 1) + 2 ^ l := by
      have hd : r = r / 2 * 2 ∨ r = r / 2 * 2 + 1 := by omega
      change a + r * 2 ^ l = _ ∨ a + r * 2 ^ l = _
      rw [hj']
      rcases hd with hd | hd
      · left; exact congrArg (fun z => a + z * 2 ^ l) hd
      · right; nth_rw 1 [hd]; ring
    rcases hstep with heq | heq
    · rw [heq, sub_self, norm_zero]; exact expect_nonneg fun _ _ => norm_nonneg _
    have hmem : (j (l + 1), j l) ∈ mesh s a (2 ^ l) := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hj _, hj _⟩, heq, r / 2 * 2, ?_, hj'⟩
      exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ l)).trans
        ((Nat.le_add_left _ a).trans_eq hj'.symm)
    exact signs_max _ F x hmem
  apply (expect_le_expect (fun x _ => hx x)).trans
  rw [expect_add_distrib, expect_sum_comm]
  apply (add_le_add (h₀ a ha) (sum_le_sum (fun l _ => hM l))).trans
  rw [sum_const, card_range, nsmul_eq_mul]; exact le_of_eq (by ring)

def Contract (k : ℕ) (w : Kernel) :=
  ∀ (l : ℕ) [NeZero l], Strong (2 * k) 1 (applyKernel (L := l) w)

theorem Contract.avg (k : ℕ) (a : ℕ → ℕ) {n : ℕ} (hn : 0 < n) : Contract k (avg a n) := by
  intro l hl f
  have he (x : ZMod l) : applyKernel (PolynomialAverages.avg a n) f x =
      𝔼 i ∈ range n, f (x + a i) := by
    have h (w : Kernel) : applyKernel w f x =
        Finsupp.linearCombination ℝ (fun j : ℕ => f (x + j)) w := by
      simp only [applyKernel, Finsupp.linearCombination_apply, Complex.real_smul]
    rw [h, PolynomialAverages.avg, map_smul, map_sum]
    simp only [Finsupp.linearCombination_single, one_smul, expect_eq_sum_div_card, card_range,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_eq_div]
  have hpow (x : ℝ) : x ^ (2 * (k : ℝ)) = x ^ (2 * k) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.rpow_natCast x (2 * k)
  simp only [moment, hpow, he, one_mul]
  apply (expect_le_expect (fun x _ => norm_average _ (nonempty_range_iff.mpr hn.ne') _ _)).trans
  rw [expect_comm]
  refine (expect_le_expect (fun i _ => le_of_eq (Fintype.expect_equiv
    (Equiv.addRight (a i : ZMod l)) _ (fun x => ‖f x‖ ^ (2 * k)) (fun _ => rfl)))).trans_eq ?_
  exact expect_const (nonempty_range_iff.mpr hn.ne') _

theorem Contract.combine {k : ℕ} {v w : Kernel} (hv : Contract k v) (hw : Contract k w) :
    Contract k (combine v w) := by
  intro l hl f
  have he : applyKernel (PolynomialAverages.combine v w) f = applyKernel v (applyKernel w f) := by
    simp only [← multiplier_symbol, multiplier, LinearEquiv.apply_symm_apply]
    congr 1
    funext j
    simp only [Function.comp_apply, symbol_combine, mul_assoc]
  rw [he]
  exact (hv l _).trans (mul_le_mul_of_nonneg_left ((hw l f).trans_eq (one_mul _)) zero_le_one)

private theorem contract_weight (a : Poly) (k : ℕ) {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    Contract k (dilation (weight a n q) q) := by
  let w := weight a n q
  let I := range (a.height n)
  have hw : ∀ j, 0 ≤ w j := (weight_anti a n q).2
  have hw₁ : ∑ j ∈ I, w j = 1 := weight_total a hn hq
  intro l hl f
  have he (x : ZMod l) : applyKernel (dilation w q) f x =
      ∑ j ∈ I, (w j : ℂ) * f (x + (↑(q * j) : ZMod l)) := by
    unfold applyKernel dilation
    rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
    simp only [Finsupp.sum_single_index (h := fun (j : ℕ) (c : ℝ) => (c : ℂ) * f (x + j))
      (by simp)]
    refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
    intro i hi
    exact mem_range.mpr (lt_of_not_ge fun h => Finsupp.mem_support_iff.mp hi (weight_zero a h))
  have hpow (x : ℝ) : x ^ (2 * (k : ℝ)) = x ^ (2 * k) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.rpow_natCast x (2 * k)
  simp only [moment, hpow, one_mul]
  apply le_trans (b := 𝔼 x, ∑ j ∈ I, w j * ‖f (x + (↑(q * j) : ZMod l))‖ ^ (2 * k))
  · refine expect_le_expect fun x _ => ?_
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw _)]
    exact (convexOn_pow (𝕜 := ℝ) (2 * k)).map_sum_le (w := w)
      (p := fun j => ‖f (x + (↑(q * j) : ZMod l))‖) (fun _ _ => hw _) hw₁
      (fun _ _ => norm_nonneg _)
  rw [expect_sum_comm]
  have hh (j : ℕ) : (𝔼 x, w j * ‖f (x + (↑(q * j) : ZMod l))‖ ^ (2 * k)) =
      w j * 𝔼 x, ‖f x‖ ^ (2 * k) := by
    rw [← mul_expect]
    congr 1
    exact Fintype.expect_equiv (Equiv.addRight (↑(q * j) : ZMod l)) _ _ (fun _ => rfl)
  simp_rw [hh, ← sum_mul, hw₁, one_mul]
  exact le_rfl

private theorem Contract.weight (a : Poly) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Contract k (weight a n 1) := by
  have he (w : Kernel) : dilation w 1 = w := by simp [dilation]
  simpa only [he] using contract_weight a k one_pos hn

private theorem Contract.comparison (a : Poly) (k : ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    Contract k (comparison a q n) :=
  Contract.combine (Contract.avg k _ hq) (contract_weight a k hq hn)

variable {k : ℕ} {B C : ℝ} {b c : Signal L}

private theorem MeanBound.of_strong (hC : 0 ≤ C)
    (h : Strong (2 * k) C (multiplier (fun j => conj (b j)))) : MeanBound k C b := by
  intro f hf
  have hpow (x : ℝ) : x ^ (2 * (k : ℝ)) = x ^ (2 * k) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.rpow_natCast x (2 * k)
  simp only [Strong, moment, hpow] at h
  exact (h f).trans (mul_le_of_le_one_right hC
    ((expect_le_expect fun x _ => pow_le_one₀ (norm_nonneg _) (hf x) (n := 2 * k)).trans_eq
      (expect_const univ_nonempty 1)))

theorem Contract.mean {w : Kernel} (h : Contract k w) :
    MeanBound k 1 (symbol w ∘ (freq (L := L))) := by
  apply MeanBound.of_strong zero_le_one
  apply conj_multiplier
  rw [multiplier_symbol]
  exact h L

theorem MeanBound.mono (h : MeanBound k B b) (hBC : B ≤ C) : MeanBound k C b :=
  fun f hf => (h f hf).trans hBC

private theorem multiplier_sub (b c f : Signal L) :
    multiplier (b - c) f = multiplier b f - multiplier c f := by
  simp only [multiplier, Pi.sub_apply, sub_mul]
  exact map_sub ZMod.dft.symm _ _

theorem MeanBound.sub (hb : MeanBound k B b) (hc : MeanBound k C c) :
    MeanBound k (2 ^ (2 * k - 1) * (B + C)) (b - c) := by
  intro f hf
  let g := multiplier (fun j => conj (b j)) f
  let h := multiplier (fun j => conj (c j)) f
  have he : multiplier (fun j => conj ((b - c) j)) f = g - h := by
    rw [show (fun j => conj ((b - c) j)) = (fun j => conj (b j)) - (fun j => conj (c j))
      from funext fun _ => map_sub _ _ _, multiplier_sub]
  rw [he]
  apply le_trans (b := 𝔼 x, (2 : ℝ) ^ (2 * k - 1) * (‖g x‖ ^ (2 * k) + ‖h x‖ ^ (2 * k)))
  · exact expect_le_expect fun x _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g x) (h x)) _).trans
        (add_pow_le (norm_nonneg _) (norm_nonneg _) _)
  rw [← mul_expect, expect_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (hb _ hf) (hc _ hf)) (by positivity)

private def error (a : Poly) (m e A t i : ℕ) : Kernel :=
  avg a.seq (scale m i) - comparison a (period e A t) (scale m i)

theorem symbol_sub (v w : Kernel) (x : ℝ) :
    symbol (v - w) x = symbol v x - symbol w x := by
  unfold symbol
  rw [Finsupp.sum_sub_index (by simp [sub_mul])]

theorem orbit_sub {X : Type*} (v w : Kernel) (T : X → X) (f : X → ℝ) (x : X) :
    orbit (v - w) T f x = orbit v T f x - orbit w T f x := by
  unfold orbit
  rw [Finsupp.sum_sub_index (by simp [sub_mul])]

private def residual (a : Poly) (e A t : ℕ) (w : Kernel) : Signal L :=
  model a e A t A w - model a e A t 0 w

private theorem residual_signed (a : Poly) (e A t m : ℕ) (I : Finset (ℕ × ℕ))
    (σ : ℕ × ℕ → ℝ) (f : Signal L) :
    multiplier (residual a e A t (signed a m I σ)) f =
      increments I σ (fun i => multiplier (residual a e A t (weight a (scale m i) 1)) f) := by
  let v (i : ℕ) := weight a (scale m i) 1
  have hm (u : ℕ) (j : ZMod L) : model a e A t u (signed a m I σ) j =
      ∑ i ∈ I, σ i • (model a e A t u (v i.2) j - model a e A t u (v i.1) j) := by
    simp only [model, symbol_signed, increments, mul_sum, Complex.real_smul,
      ← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    exact sum_congr rfl fun b _ => by unfold v; ring
  apply ZMod.dft.injective
  unfold multiplier increments
  rw [LinearEquiv.apply_symm_apply, map_sum]
  funext j
  rw [Finset.sum_apply]
  have hd (r : ℝ) (g : Signal L) : ZMod.dft (r • g) = r • ZMod.dft g :=
    map_smul (ZMod.dft.toLinearMap.restrictScalars ℝ) r g
  simp only [hd, map_sub, LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.sub_apply,
    residual, hm, ← sum_sub_distrib, sum_mul, Complex.real_smul]
  exact sum_congr rfl fun i _ => by unfold v; ring

private theorem model_bounds (a : Poly) (m e A B k : ℕ) (hk : 2 ≤ k) (heA : e ≤ A)
    (hd : Decay a e) (happ : Approximates a m e A B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ (l : ℕ) [NeZero l], Fits e A t l →
      valid a m (block (e + 2) t) l →
      (∀ i ∈ block (e + 2) t,
        let b : Signal l := symbol (error a m e A t i) ∘ freq -
          residual a e A t (weight a (scale m i) 1)
        (∀ j, ‖b j‖ ≤ C / (t : ℝ) ^ B) ∧ MeanBound k C b) ∧
      (∀ w : Kernel, ((∃ i, w = weight a (scale m i) 1) ∨
        (∃ I σ, Admissible (block (e + 2) t) I σ ∧ w = signed a m I σ)) →
        (∀ j : ZMod l, ‖residual a e A t w j‖ ≤ C / t) ∧
          MeanBound k C (residual (L := l) a e A t w)) := by
  obtain ⟨D, hD, h₁⟩ := model_signed_bound a e A A k hk
  obtain ⟨E, hE, h₀⟩ := model_signed_bound a e A 0 k hk
  obtain ⟨V, hV, hv⟩ := symbol_variation a m
  obtain ⟨S, hS, hsig⟩ := signed_bound a m hk
  let F := (2 : ℝ) ^ (2 * k - 1)
  let R := F * (D + E)
  let C := 2 + V + R + R * S + F * (F * (1 + 1) + R)
  have hF : 0 < F := by unfold F; positivity
  have hR : 0 < R := by unfold R; positivity
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [h₁, h₀, residual_variation a e A heA hd, happ, eventually_gt_atTop 0]
    with t h₁ h₀ hr ht ht₀
  intro l hl hfit hvalid
  have hC : 2 + V + R ≤ C := by
    unfold C
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hh (w : Kernel) (M : ℝ) (hM : 0 ≤ M) (hw : Strong (2 * k) M (applyKernel (L := l) w)) :
      MeanBound k (R * M) (residual (L := l) a e A t w) := by
    have ha := MeanBound.of_strong (mul_nonneg hD.le hM) (h₁ l hfit w M hw)
    have hb := MeanBound.of_strong (mul_nonneg hE.le hM) (h₀ l hfit w M hw)
    exact (ha.sub hb).mono (by unfold R F; exact le_of_eq (by ring))
  have hweight (i : ℕ) : MeanBound k R
      (residual (L := l) a e A t (weight a (scale m i) 1)) := by
    simpa only [mul_one] using hh _ 1 zero_le_one (Contract.weight a k (scale_pos m i) l)
  constructor
  · intro i hi b
    constructor
    · intro j
      obtain ⟨h₁', h₀'⟩ := ht l hfit i hi j
      dsimp [b, error, residual]
      rw [symbol_sub, sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ((add_le_add h₁' h₀').trans ?_)
      rw [← two_mul, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · let v := avg a.seq (scale m i)
      let w := comparison a (period e A t) (scale m i)
      have hu := (Contract.avg k a.seq (scale_pos m i)).mean (L := l)
      have hw := (Contract.comparison a k (scale_pos m i) (period_pos e A t)).mean (L := l)
      have he : symbol (error a m e A t i) ∘ (freq (L := l)) =
          symbol v ∘ freq - symbol w ∘ freq := funext fun j => symbol_sub _ _ _
      unfold b
      rw [he]
      exact ((hu.sub hw).sub (hweight i)).mono (by
        change F * (F * (1 + 1) + R) ≤ C
        unfold C
        exact le_add_of_nonneg_left (by positivity))
  · rintro w (⟨i, rfl⟩ | ⟨I, σ, h, rfl⟩)
    · exact ⟨fun j => (hr l _ 1 (weight_norm a one_pos (scale_pos m i)) j).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity)), (hweight i).mono (by linarith)⟩
    · refine ⟨fun j => (hr l _ V (hv _ _ _ h) j).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity)), ?_⟩
      apply (hh _ S hS.le (hsig _ _ _ h l hvalid)).mono
      unfold C
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem choose_exponent {p : ℝ} (hp : 1 < p) : ∃ k : ℕ, 2 ≤ k ∧ (k + 1 : ℝ) ≤ k * p := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (1 / (p - 1)))
  obtain ⟨hk₁, hk₂⟩ := max_lt_iff.mp hk
  rw [div_lt_iff₀ (by linarith : 0 < p - 1)] at hk₂
  exact ⟨k, by exact_mod_cast hk₁.le, by linarith⟩

private theorem rate (k e : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop,
      let t := 2 ^ j
      let d := (j + 1) * (e + 2)
      ((d : ℝ) + 2) * (C / ratio k ^ j) ≤ ((t : ℕ) : ℝ) ^ (-δ) := by
  let δ := 1 / (k + 1 : ℝ) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hv : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  let K := ((2 : ℝ) * (e + 2) + 2) * C
  have hh := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hv).const_mul K).eventually
    (gt_mem_nhds (show K * 0 < 1 by simp))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hh, eventually_ge_atTop 1] with j hj hj'
  dsimp only
  rw [pow_one, ← mul_div_assoc, div_lt_one (by positivity)] at hj
  have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj'
  have he : ratio k = 2 ^ δ * (2 : ℝ) ^ δ := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ratio]
    unfold δ
    congr 1; ring
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul
    (by norm_num), mul_comm (j : ℝ), Real.rpow_mul_natCast (by norm_num), he, mul_pow,
    ← mul_div_assoc, div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ (by positivity),
    one_mul]
  push_cast
  unfold K at hj
  nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ((e : ℝ) + 4) * C by positivity)]

private theorem cyclic_max (a : Poly) (m e : ℕ) (he : 0 < e) (hd : Decay a e)
    {p : ℝ} (hp : 1 < p) :
    ∃ A : ℕ, e ≤ A ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop,
      let t := 2 ^ j
      let s := block (e + 2) t
      ∀ hs : s.Nonempty, ∀ (l : ℕ) [NeZero l], Fits e A t l → valid a m s l →
        ∀ g : Signal l, (𝔼 x, s.sup' hs (fun i => ‖applyKernel (error a m e A t i) g x‖)) ≤
          (t : ℝ) ^ (-δ) * (1 + moment p g) := by
  obtain ⟨k, hk, hkp⟩ := choose_exponent hp
  let B := (e + 4) * (k + 1)
  obtain ⟨A, heA, hA⟩ := model_error a m e B he
  obtain ⟨C, hC, hc⟩ := model_bounds a m e A B k hk heA hd hA
  let D := 1 + C ^ 2 + C
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨δ, hδ, hrate⟩ := rate k e D hD
  refine ⟨A, heA, δ, hδ, ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).eventually hc,
    hrate, eventually_ge_atTop (e + 2)] with j ht hj hj'
  intro t s hs l hl hfit hvalid g
  obtain ⟨h₁, h₂⟩ := ht l hfit hvalid
  let d := (j + 1) * (e + 2)
  let u := ratio k ^ j
  have hr := ratio_gt k
  have hu : 0 < u := pow_pos (zero_lt_one.trans hr) _
  have ht₀ : 0 < t := by unfold t; positivity
  have hz : u ^ (k + 1) = (t : ℝ) := by
    unfold u ratio t
    rw [← pow_mul, mul_comm j, pow_mul, one_div, ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      Real.rpow_inv_natCast_pow (by norm_num) (by omega), Nat.cast_pow, Nat.cast_ofNat]
  have htu : u ≤ t := by
    rw [← hz]
    exact le_self_pow₀ (one_le_pow₀ hr.le) (by omega)
  have hs₀ : s.card ≤ 2 ^ d := by
    unfold s block t d
    rw [Nat.card_Ico, pow_mul, pow_succ' 2]
    exact Nat.sub_le _ _
  have hs₁ : s.card ≤ t ^ (e + 3) := by
    apply hs₀.trans
    unfold t d
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  let H := 1 + moment p g
  have hH : 0 ≤ H := add_nonneg zero_le_one
    (expect_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  let F := fun i => applyKernel (error a m e A t i) g
  let G := fun i => multiplier (residual a e A t (weight a (scale m i) 1)) g
  have herr (i : ℕ) (hi : i ∈ s) :
      (𝔼 x, ‖F i x - G i x‖) ≤ D / (t : ℝ) ^ (e + 4) * H := by
    obtain ⟨hsize, hmean⟩ := h₁ i hi
    have h := truncate hk hkp hC (by positivity : 0 < (t : ℝ) ^ (e + 4)) _
      (fun j => by rw [← pow_mul]; exact hsize j) hmean g
    simpa only [multiplier_sub, multiplier_symbol, Pi.sub_apply] using h
  have hmodel (w : Kernel) (hw : (∃ i, w = weight a (scale m i) 1) ∨
      ∃ I σ, Admissible s I σ ∧ w = signed a m I σ) :
      (𝔼 x, ‖multiplier (residual a e A t w) g x‖) ≤ D / u * H := by
    obtain ⟨hsize, hmean⟩ := h₂ w hw
    exact truncate hk hkp hC hu _ (fun j => by rw [hz]; exact hsize j) hmean g
  have hmax : (𝔼 x, s.sup' hs (fun i => ‖G i x‖)) ≤ (d + 1 : ℝ) * (D / u * H) := by
    apply prefix_max hs hs₀ G
    · exact fun i _ => hmodel _ (Or.inl ⟨i, rfl⟩)
    · intro I σ had
      simpa only [residual_signed] using hmodel _ (Or.inr ⟨I, σ, had, rfl⟩)
  have hsum : (∑ i ∈ s, 𝔼 x, ‖F i x - G i x‖) ≤ D / u * H := by
    apply (sum_le_sum herr).trans
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hu]
    have hc' : (s.card : ℝ) ≤ (t : ℝ) ^ (e + 3) := by exact_mod_cast hs₁
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hc' htu hu.le (by positivity)) hD.le]
  have hpoint (x : ZMod l) : s.sup' hs (fun i => ‖F i x‖) ≤
      s.sup' hs (fun i => ‖G i x‖) + ∑ i ∈ s, ‖F i x - G i x‖ := by
    refine sup'_le _ _ fun i hi => ?_
    apply le_trans (b := ‖G i x‖ + ‖F i x - G i x‖)
    · simpa using norm_add_le (G i x) (F i x - G i x)
    exact add_le_add (le_sup' (fun b => ‖G b x‖) hi)
      (single_le_sum (f := fun b => ‖F b x - G b x‖) (fun _ _ => norm_nonneg _) hi)
  apply (expect_le_expect (fun x _ => hpoint x)).trans
  rw [expect_add_distrib, expect_sum_comm]
  refine (add_le_add hmax hsum).trans ?_
  change ((d : ℝ) + 1) * (D / u * H) + D / u * H ≤ (t : ℝ) ^ (-δ) * H
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hj hH)
  change _ = ((d : ℝ) + 2) * (D / u) * H
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} {p : ℝ≥0∞} {f : X → ℝ}

omit [IsProbabilityMeasure μ] in
/-- For a countable family of nonnegative integrable real functions on a measure space,
summability of their integrals implies pointwise summability almost everywhere.
This is `MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top` at `p = 1`. -/
theorem summable_ae {ι : Type*} [Countable ι] (F : ι → X → ℝ)
    (hn : ∀ i x, 0 ≤ F i x) (hi : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ x, F i x ∂μ) : ∀ᵐ x ∂μ, Summable (fun i => F i x) := by
  have h : ∑' i, eLpNorm (F i) 1 μ ≠ ⊤ := by
    simp_rw [eLpNorm_one_eq_lintegral_eNorm (hi _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hi _), Real.norm_of_nonneg (hn _ _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hn i)) hs]
    exact ENNReal.ofReal_ne_top
  simpa only [Real.norm_of_nonneg (hn _ _)] using
    summable_norm_of_tsum_eLpNorm_ne_top le_rfl h

private theorem summable_two {δ : ℝ} (hδ : 0 < δ) :
    Summable fun j : ℕ => ((2 ^ j : ℕ) : ℝ) ^ (-δ) := by
  have h₁ : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have hs := summable_geometric_of_lt_one (inv_nonneg.mpr (zero_le_one.trans h₁.le))
    (inv_lt_one_of_one_lt₀ h₁)
  apply hs.congr
  intro j
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by positivity),
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (j : ℝ),
    Real.rpow_mul_natCast (by norm_num), inv_pow]

theorem block_error_ae (a : Poly) (m e : ℕ) (he : 0 < e) (hd : Decay a e)
    (hT : MeasurePreserving T μ μ) (hp : 1 < p) (hpt : p ≠ ∞) (hf : MemLp f p μ) :
    ∃ A : ℕ, e ≤ A ∧ ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      ∀ i ∈ block (e + 2) (2 ^ j),
        |orbit (avg a.seq (scale m i)) T f x -
          orbit (comparison a (period e A (2 ^ j)) (scale m i)) T f x| < ε := by
  have hp' : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  obtain ⟨A, hA, δ, hδ, hc⟩ := cyclic_max a m e he hd hp'
  let s (j : ℕ) := block (e + 2) (2 ^ j)
  have hs (j : ℕ) : (s j).Nonempty := nonempty_Ico.mpr (Nat.pow_lt_pow_left
    (by have h : 0 < 2 ^ j := by positivity
        omega) (by omega))
  let w j := error a m e A (2 ^ j)
  let F (j : ℕ) (x : X) := (s j).sup' (hs j) (fun i => |orbit (w j i) T f x|)
  have hF (j : ℕ) : Integrable (F j) μ := maximum_integrable hT (hf.integrable hp.le) (hs j) (w j)
  have hn (j : ℕ) (x : X) : 0 ≤ F j x := by
    obtain ⟨i, hi⟩ := hs j
    exact le_sup'_of_le _ hi (abs_nonneg _)
  let M := 1 + ∫ x, ‖f x‖ ^ p.toReal ∂μ
  have hsum : Summable fun j => ∫ x, F j x ∂μ := by
    refine Summable.of_norm_bounded_eventually (((summable_two hδ).mul_left 2).mul_right M) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hc] with j hj
    rw [Real.norm_of_nonneg (integral_nonneg (hn j))]
    apply transfer hT hp hpt hf (hs j) (w j)
    apply frequently_atTop.mpr
    intro b
    let r := (s j).sup (fun i => 4 * a.height (scale m i))
    let d := period A A (2 ^ j) * widthDen e (2 ^ j)
    have hd' : 0 < d := Nat.mul_pos (period_pos _ _ _) (by unfold widthDen; positivity)
    let l := d * (b + r + 1)
    have hl : b + r + 1 ≤ l := Nat.le_mul_of_pos_left _ hd'
    have hne : NeZero l := ⟨by omega⟩
    have hfit : Fits e A (2 ^ j) l :=
      ⟨dvd_trans (dvd_mul_right _ _) (dvd_mul_right d _),
        dvd_trans (dvd_mul_left _ _) (dvd_mul_right d _)⟩
    have hv : valid a m (s j) l := by
      intro i hi
      have hi' : 4 * a.height (scale m i) ≤ r := le_sup
        (f := fun i => 4 * a.height (scale m i)) hi
      omega
    exact ⟨l, by omega, hne, hj (hs j) l hfit hv⟩
  refine ⟨A, hA, ?_⟩
  filter_upwards [summable_ae F hn hF hsum] with x hx
  intro ε hε
  filter_upwards [hx.tendsto_atTop_zero.eventually (gt_mem_nhds hε)] with j hj
  intro i hi
  have hle : |orbit (w j i) T f x| ≤ F j x := le_sup' (fun i => |orbit (w j i) T f x|) hi
  simpa only [w, error, orbit_sub] using hle.trans_lt hj

end PolynomialAverages
