/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Dissipation
public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Fejer

import Mathlib.Tactic

/-!
# The exchange inequality for hole weights

Comparison, in the mean, of the removal of a particle from a site with the removal of a particle
from a Fejér-weighted neighbourhood of that site, up to the discrepancy `exch` of the hole weights.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {d N K Q : ℕ} {g : ℕ → ℝ} {gs g0 : ℝ}

/-- Fejér average `N⁻ᵈ ∑_y fejer K (u - y / N) p_y g(η_y)` of the exit rates around `u`. -/
noncomputable def fluxAvg (K : ℕ) (g : ℕ → ℝ) (p : Site d N → ℝ) (η : Config d N)
    (u : Torus d) : ℝ :=
  (∑ y : Site d N, fejer K (u - siteEmbed y) * flux g p η y) / (N : ℝ) ^ d

/-- Functions that on `[0, ∞)` are bounded by `C` and Lipschitz with constant `C`, and that vanish
at every `φ ≥ A`. -/
structure IsTest (A C : ℝ) (f : ℝ → ℝ) : Prop where
  /-- The function is bounded by `C` on `[0, ∞)`. -/
  bound : ∀ φ, 0 ≤ φ → |f φ| ≤ C
  /-- The function is Lipschitz with constant `C` on `[0, ∞)`. -/
  lip : ∀ φ φ', 0 ≤ φ → 0 ≤ φ' → |f φ - f φ'| ≤ C * |φ - φ'|
  /-- The function vanishes on `[A, ∞)`. -/
  supp : ∀ φ, A ≤ φ → f φ = 0

private theorem IsTest.nonneg {A C : ℝ} {f : ℝ → ℝ} (hf : IsTest A C f) : 0 ≤ C :=
  (abs_nonneg _).trans (hf.bound 0 le_rfl)

/-- The product of an `IsTest` with a function bounded and Lipschitz on `[0, A]` is an `IsTest`. -/
theorem IsTest.mul {A C : ℝ} {f : ℝ → ℝ} (hf : IsTest A C f) {h : ℝ → ℝ} {Ch : ℝ}
    (hCh : 0 ≤ Ch) (hb : ∀ φ ∈ Icc 0 A, |h φ| ≤ Ch)
    (hl : ∀ φ ∈ Icc 0 A, ∀ φ' ∈ Icc 0 A, |h φ - h φ'| ≤ Ch * |φ - φ'|) :
    IsTest A (2 * C * Ch) fun φ => f φ * h φ := by
  have hC := hf.nonneg
  have key : ∀ φ φ', 0 ≤ φ → 0 ≤ φ' → φ ≤ A →
      |f φ * h φ - f φ' * h φ'| ≤ 2 * C * Ch * |φ - φ'| := by
    intro φ φ' h0 h0' hA
    rcases le_or_gt φ' A with hA' | hA'
    · have e : f φ * h φ - f φ' * h φ' = (f φ - f φ') * h φ + f φ' * (h φ - h φ') := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (hf.lip φ φ' h0 h0') (hb φ ⟨h0, hA⟩) (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (hf.bound φ' h0') (hl φ ⟨h0, hA⟩ φ' ⟨h0', hA'⟩) (abs_nonneg _) hC
      linarith
    · have h3 := hf.supp φ' hA'.le
      have h4 := hf.lip φ φ' h0 h0'
      rw [h3, sub_zero] at h4
      rw [h3, zero_mul, sub_zero, abs_mul]
      have h5 := mul_le_mul h4 (hb φ ⟨h0, hA⟩) (abs_nonneg _) (by positivity)
      have h6 : 0 ≤ C * |φ - φ'| * Ch := by positivity
      linarith
  refine ⟨fun φ h0 => ?_, fun φ φ' h0 h0' => ?_, fun φ hφ => by simp [hf.supp φ hφ]⟩
  · rcases le_or_gt φ A with hA | hA
    · rw [abs_mul]
      have := mul_le_mul (hf.bound φ h0) (hb φ ⟨h0, hA⟩) (abs_nonneg _) hC
      have h6 : 0 ≤ C * Ch := by positivity
      linarith
    · simp only [hf.supp φ hA.le, zero_mul, abs_zero]
      positivity
  · rcases le_or_gt φ A with hA | hA
    · exact key φ φ' h0 h0' hA
    · rcases le_or_gt φ' A with hA' | hA'
      · have := key φ' φ h0' h0 hA'
        rwa [abs_sub_comm, abs_sub_comm φ' φ] at this
      · simp only [hf.supp φ hA.le, hf.supp φ' hA'.le, zero_mul, sub_self, abs_zero]
        positivity

section Discrepancy

variable [NeZero N]

/-- Sum of `|hole x ξ - hole (x + z) ξ|` over the sites `x` and the configurations `ξ` with at most
`Q` particles. -/
private noncomputable def shiftDisc (g : ℕ → ℝ) (p : Site d N → ℝ) (m : Config d N → ℝ) (Q : ℕ)
    (z : Site d N) : ℝ :=
  ∑ x : Site d N, ∑ ξ ∈ sector d N Q, |hole g p m x ξ - hole g p m (x + z) ξ|

variable {p : Site d N → ℝ} {m : Config d N → ℝ}

omit [NeZero N] in
private theorem shiftDisc_nonneg (z : Site d N) : 0 ≤ shiftDisc g p m Q z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem shiftDisc_zero : shiftDisc g p m Q 0 = 0 := by simp [shiftDisc]

private theorem shiftDisc_add_le (z w : Site d N) :
    shiftDisc g p m Q (z + w) ≤ shiftDisc g p m Q z + shiftDisc g p m Q w := by
  have h1 : shiftDisc g p m Q w = ∑ x : Site d N, ∑ ξ ∈ sector d N Q,
      |hole g p m (x + z) ξ - hole g p m (x + z + w) ξ| := by
    rw [shiftDisc, ← Equiv.sum_comp (Equiv.addRight z)]
    rfl
  rw [h1, shiftDisc, shiftDisc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ξ _ => ?_
  rw [← add_assoc]
  exact abs_sub_le _ _ _

private theorem shiftDisc_neg (z : Site d N) : shiftDisc g p m Q (-z) = shiftDisc g p m Q z := by
  rw [shiftDisc, ← Equiv.sum_comp (Equiv.addRight z)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ξ _ => ?_
  rw [abs_sub_comm]
  simp

private theorem shiftDisc_nsmul_le (n : ℕ) (z : Site d N) : shiftDisc g p m Q (n • z) ≤
    n * shiftDisc g p m Q z := by
  induction n with
  | zero => simp [shiftDisc_zero]
  | succ n ih =>
    rw [succ_nsmul]
    refine (shiftDisc_add_le _ _).trans ?_
    push_cast
    linarith

private theorem shiftDisc_sum_le {ι : Type*} (s : Finset ι) (f : ι → Site d N) :
    shiftDisc g p m Q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, shiftDisc g p m Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftDisc_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (shiftDisc_add_le _ _).trans (by linarith)

private theorem val_nsmul_one (n : ℕ) : (n • (1 : Fin N)).val = n % N := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Fin.val_add, ih, Fin.val_one', ← Nat.add_mod]

private theorem shiftDisc_single_le (i : Fin d) (t : Fin N) :
    shiftDisc g p m Q (Pi.single i t) ≤
      (min t.val (N - t.val) : ℕ) * shiftDisc g p m Q (Pi.single i 1) := by
  have h1 : (Pi.single i t : Site d N) = t.val • Pi.single i 1 := by
    rw [← Pi.single_smul]
    congr 1
    exact Fin.ext (by rw [val_nsmul_one, Nat.mod_eq_of_lt t.isLt])
  have h2 : (Pi.single i t : Site d N) = -((N - t.val) • Pi.single i 1) := by
    have h3 : N • (1 : Fin N) = 0 := Fin.ext (by rw [val_nsmul_one]; simp)
    rw [eq_neg_iff_add_eq_zero, h1, ← add_nsmul, Nat.add_sub_cancel' t.isLt.le, ← Pi.single_smul,
      h3, Pi.single_zero]
  rcases min_choice t.val (N - t.val) with h | h
  · rw [h]
    conv_lhs => rw [h1]
    exact shiftDisc_nsmul_le _ _
  · rw [h]
    conv_lhs => rw [h2, shiftDisc_neg]
    exact shiftDisc_nsmul_le _ _

private theorem shiftDisc_le (z : Site d N) :
    shiftDisc g p m Q z ≤ ∑ i, N * ‖siteEmbed z i‖ * shiftDisc g p m Q (Pi.single i 1) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  conv_lhs => rw [← Finset.univ_sum_single z]
  refine (shiftDisc_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (shiftDisc_single_le i (z i)).trans (le_of_eq ?_)
  rw [norm_siteEmbed_apply, mul_div_cancel₀ _ hN]

private theorem sum_shiftDisc_single :
    ∑ i : Fin d, shiftDisc g p m Q (Pi.single i 1) = exch g p m Q := by
  simp only [shiftDisc, exch]
  exact Finset.sum_comm

-- Fejér average of the discrepancies.
private theorem sum_fejer_mul_shiftDisc_le (hK : 0 < K) (hKN : K ≤ N) :
    ∑ z : Site d N, fejer K (siteEmbed z) * shiftDisc g p m Q z ≤
      (N : ℝ) ^ d * (N * exch g p m Q / √K) := by
  calc ∑ z : Site d N, fejer K (siteEmbed z) * shiftDisc g p m Q z
      ≤ ∑ z : Site d N, ∑ i, (N * shiftDisc g p m Q (Pi.single i 1)) *
          (fejer K (siteEmbed z) * ‖siteEmbed z i‖) := by
        refine Finset.sum_le_sum fun z _ => ?_
        refine (mul_le_mul_of_nonneg_left (shiftDisc_le z) (fejer_nonneg K _)).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, (N * shiftDisc g p m Q (Pi.single i 1)) *
          ∑ z : Site d N, fejer K (siteEmbed z) * ‖siteEmbed z i‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ ∑ i, (N * shiftDisc g p m Q (Pi.single i 1)) * ((N : ℝ) ^ d / √K) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (sum_fejer_mul_norm_le hK hKN i)
          (mul_nonneg (Nat.cast_nonneg _) (shiftDisc_nonneg _))
    _ = (N : ℝ) ^ d * (N * exch g p m Q / √K) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_shiftDisc_single]
        ring

end Discrepancy

section Phat

variable [NeZero N] {p : Site d N → ℝ} {m : Config d N → ℝ} {b : ℝ}

omit [NeZero N] in
/-- Under `IsRate`, the exit rates in a nonnegative environment are nonnegative. -/
theorem flux_nonneg (hg : IsRate g gs g0) (hp0 : ∀ x, 0 ≤ p x) (η : Config d N) (x : Site d N) :
    0 ≤ flux g p η x := mul_nonneg (hp0 x) (hg.nonneg _)

omit [NeZero N] in
/-- Under `IsRate`, the Fejér averages of the exit rates for `p ≥ 0` are nonnegative. -/
theorem fluxAvg_nonneg (hg : IsRate g gs g0) (hp0 : ∀ x, 0 ≤ p x) (η : Config d N) (u : Torus d) :
    0 ≤ fluxAvg K g p η u :=
  div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (fejer_nonneg _ _) (flux_nonneg hg hp0 _ _))
    (by positivity)

private theorem abs_fluxAvg_add_single_sub_le (hg : IsRate g gs g0) (hp0 : ∀ x, 0 ≤ p x)
    (hpb : ∀ x, p x ≤ b) (ξ : Config d N) (y : Site d N) (u : Torus d) :
    |fluxAvg K g p (ξ + Pi.single y 1) u - fluxAvg K g p ξ u| ≤
      (K : ℝ) ^ d * (b * gs) / (N : ℝ) ^ d := by
  have hn : (0 : ℝ) < (N : ℝ) ^ d := by have := NeZero.pos N; positivity
  have hb : 0 ≤ b := (hp0 y).trans (hpb y)
  rw [fluxAvg, fluxAvg, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right ?_ hn.le
  rw [Finset.sum_eq_single y]
  · rw [← mul_sub, abs_mul, abs_of_nonneg (fejer_nonneg _ _)]
    refine mul_le_mul (fejer_le _ _) ?_ (abs_nonneg _) (by positivity)
    simp only [flux, Pi.add_apply, Pi.single_eq_same]
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp0 y)]
    exact mul_le_mul (hpb y) (hg.lip _) (abs_nonneg _) hb
  · intro z _ hz
    simp [flux, Pi.single_eq_of_ne hz]
  · simp

/-- Exchange inequality between `flux` where `η x = n + 1` and `fluxAvg` where `η x = n`. -/
theorem abs_exchange_le (hg : IsRate g gs g0) (hp0 : ∀ x, 0 ≤ p x) (hpb : ∀ x, p x ≤ b)
    (hm : ∀ η, 0 ≤ m η) (hm1 : ∑ η ∈ sector d N (Q + 1), m η ≤ 1) (hK : 0 < K) (hKN : K ≤ N)
    {A C : ℝ} {B : Site d N → ℝ → ℝ} (hB : ∀ x, IsTest A C (B x)) (n : ℕ) :
    |secAvg m (Q + 1) (fun η => ∑ x, flux g p η x *
        ((if η x = n + 1 then 1 else 0) * B x (fluxAvg K g p η (siteEmbed x)))) -
      secAvg m (Q + 1) (fun η => ∑ x, fluxAvg K g p η (siteEmbed x) *
        ((if η x = n then 1 else 0) * B x (fluxAvg K g p η (siteEmbed x))))| ≤
      C * (N * exch g p m Q / √K +
        2 * (K : ℝ) ^ d * (b * gs) * (b * gs + 1) * (Q + 1) / (N : ℝ) ^ d) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set nn : ℝ := (N : ℝ) ^ d
  have hn : 0 < nn := by positivity
  have hb : 0 ≤ b := (hp0 (fun _ => 0)).trans (hpb _)
  have hgs := hg.lip_pos.le
  have hC : 0 ≤ C := (hB fun _ => 0).nonneg
  set U : Site d N → Site d N → Config d N → ℝ := fun x y ξ =>
    (if (ξ + Pi.single y 1 : Config d N) x = (if x = y then n + 1 else n) then 1 else 0) *
      B x (fluxAvg K g p (ξ + Pi.single y 1) (siteEmbed x))
  set V : Site d N → Site d N → Config d N → ℝ := fun x y ξ =>
    (if (ξ + Pi.single y 1 : Config d N) x = n then 1 else 0) *
      B x (fluxAvg K g p (ξ + Pi.single y 1) (siteEmbed x))
  -- the two sums through hole weights
  have e1 : secAvg m (Q + 1) (fun η => ∑ x, flux g p η x *
        ((if η x = n + 1 then 1 else 0) * B x (fluxAvg K g p η (siteEmbed x)))) =
      ∑ x, ∑ y, fejer K (siteEmbed (x - y)) / nn *
        ∑ ξ ∈ sector d N Q, hole g p m x ξ * U x x ξ := by
    have h1 : ∀ x : Site d N, ∑ y : Site d N, fejer K (siteEmbed (x - y)) / nn = 1 := by
      intro x
      simp only [siteEmbed_sub]
      rw [← Finset.sum_div, sum_fejer_sub hK hKN, div_self hn.ne']
    simp only [← Finset.sum_mul, h1, one_mul]
    rw [secAvg]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := sum_sector_flux hg.zero p m x Q fun η =>
      (if η x = n + 1 then 1 else 0) * B x (fluxAvg K g p η (siteEmbed x))
    rw [this]
    simp only [U, ite_true]
  have e2 : secAvg m (Q + 1) (fun η => ∑ x, fluxAvg K g p η (siteEmbed x) *
        ((if η x = n then 1 else 0) * B x (fluxAvg K g p η (siteEmbed x)))) =
      ∑ x, ∑ y, fejer K (siteEmbed (x - y)) / nn *
        ∑ ξ ∈ sector d N Q, hole g p m y ξ * V x y ξ := by
    rw [secAvg]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : ∀ y : Site d N, ∑ ξ ∈ sector d N Q, hole g p m y ξ * V x y ξ =
        ∑ η ∈ sector d N (Q + 1), m η * (flux g p η y *
          ((if η x = n then 1 else 0) * B x (fluxAvg K g p η (siteEmbed x)))) := fun y =>
      (sum_sector_flux hg.zero p m y Q fun η =>
        (if η x = n then 1 else 0) * B x (fluxAvg K g p η (siteEmbed x))).symm
    simp only [← Finset.mul_sum, h2]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    generalize B x (fluxAvg K g p η (siteEmbed x)) = Bv
    rw [fluxAvg, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [siteEmbed_sub]
    ring
  rw [e1, e2, ← Finset.sum_sub_distrib]
  -- pointwise bound for the difference
  set δ : ℝ := 2 * ((K : ℝ) ^ d * (b * gs) / nn)
  have hδ : 0 ≤ δ := by positivity
  have hUV : ∀ x y ξ, |U x x ξ - V x y ξ| ≤ C * δ + if x = y then 2 * C else 0 := by
    intro x y ξ
    have b1 : |U x x ξ| ≤ C := by
      simp only [U]
      split_ifs
      · rw [one_mul]; exact (hB x).bound _ (fluxAvg_nonneg hg hp0 _ _)
      · simpa using hC
      · rw [one_mul]; exact (hB x).bound _ (fluxAvg_nonneg hg hp0 _ _)
      · simpa using hC
    have b2 : |V x y ξ| ≤ C := by
      simp only [V]
      split_ifs
      · rw [one_mul]; exact (hB x).bound _ (fluxAvg_nonneg hg hp0 _ _)
      · simpa using hC
    by_cases hxy : x = y
    · rw [ite_eq_left hxy]
      have := abs_sub (U x x ξ) (V x y ξ)
      have h3 : 0 ≤ C * δ := by positivity
      linarith
    · rw [ite_eq_right hxy, add_zero]
      have c1 : (ξ + Pi.single x 1 : Config d N) x = ξ x + 1 := by simp
      have c2 : (ξ + Pi.single y 1 : Config d N) x = ξ x := by simp [Pi.single_eq_of_ne hxy]
      simp only [U, V, c1, c2, ite_true, Nat.add_right_cancel_iff]
      split_ifs
      · rw [one_mul, one_mul]
        refine ((hB x).lip _ _ (fluxAvg_nonneg hg hp0 _ _) (fluxAvg_nonneg hg hp0 _ _)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hC
        have d1 := abs_fluxAvg_add_single_sub_le (K := K) hg hp0 hpb ξ x (siteEmbed x)
        have d2 := abs_fluxAvg_add_single_sub_le (K := K) hg hp0 hpb ξ y (siteEmbed x)
        have d3 := abs_sub_le (fluxAvg K g p (ξ + Pi.single x 1) (siteEmbed x))
          (fluxAvg K g p ξ (siteEmbed x)) (fluxAvg K g p (ξ + Pi.single y 1) (siteEmbed x))
        rw [abs_sub_comm (fluxAvg K g p ξ (siteEmbed x))] at d3
        simp only [δ]
        linarith
      · simp only [zero_mul, sub_self, abs_zero]
        positivity
  have hterm : ∀ x y : Site d N, |fejer K (siteEmbed (x - y)) / nn *
        ∑ ξ ∈ sector d N Q, hole g p m x ξ * U x x ξ - fejer K (siteEmbed (x - y)) / nn *
        ∑ ξ ∈ sector d N Q, hole g p m y ξ * V x y ξ| ≤
      fejer K (siteEmbed (x - y)) / nn *
        (C * ∑ ξ ∈ sector d N Q, |hole g p m x ξ - hole g p m y ξ| +
        (C * δ + if x = y then 2 * C else 0) * ∑ ξ ∈ sector d N Q, hole g p m y ξ) := by
    intro x y
    rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (fejer_nonneg _ _) hn.le)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (fejer_nonneg _ _) hn.le)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
    have h3 : hole g p m x ξ * U x x ξ - hole g p m y ξ * V x y ξ =
        (hole g p m x ξ - hole g p m y ξ) * U x x ξ + hole g p m y ξ * (U x x ξ - V x y ξ) := by
      ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (hole g p m x ξ - hole g p m y ξ), abs_mul (hole g p m y ξ),
      abs_of_nonneg (hole_nonneg hg hp0 hm y ξ)]
    have b1 : |U x x ξ| ≤ C := by
      simp only [U]
      split_ifs
      · rw [one_mul]; exact (hB x).bound _ (fluxAvg_nonneg hg hp0 _ _)
      · simpa using hC
      · rw [one_mul]; exact (hB x).bound _ (fluxAvg_nonneg hg hp0 _ _)
      · simpa using hC
    have h4 := mul_le_mul_of_nonneg_left b1 (abs_nonneg (hole g p m x ξ - hole g p m y ξ))
    have h5 := mul_le_mul_of_nonneg_left (hUV x y ξ) (hole_nonneg hg hp0 hm y ξ)
    linarith
  have hH := sum_sum_hole_le hg hp0 hpb hm hm1
  set H : Site d N → ℝ := fun y => ∑ ξ ∈ sector d N Q, hole g p m y ξ
  have hH0 : ∀ y, 0 ≤ H y := fun y => Finset.sum_nonneg fun ξ _ => hole_nonneg hg hp0 hm y ξ
  have hdiscSum : ∑ x, ∑ y, fejer K (siteEmbed (x - y)) *
      ∑ ξ ∈ sector d N Q, |hole g p m x ξ - hole g p m y ξ| =
      ∑ z : Site d N, fejer K (siteEmbed z) * shiftDisc g p m Q z := by
    have h6 : ∀ x : Site d N, ∑ y, fejer K (siteEmbed (x - y)) *
        ∑ ξ ∈ sector d N Q, |hole g p m x ξ - hole g p m y ξ| =
        ∑ z, fejer K (siteEmbed z) * ∑ ξ ∈ sector d N Q,
          |hole g p m x ξ - hole g p m (x + z) ξ| := by
      intro x
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Equiv.coe_addLeft]
      rw [sub_add_cancel_left, siteEmbed_neg, fejer_neg]
    simp only [h6]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [shiftDisc, Finset.mul_sum]
  have hsumker : ∀ y : Site d N, ∑ x : Site d N, fejer K (siteEmbed (x - y)) = nn := by
    intro y
    simp only [siteEmbed_sub, fejer_sub_comm K _ (siteEmbed y)]
    exact sum_fejer_sub hK hKN _
  calc |∑ x, (∑ y, fejer K (siteEmbed (x - y)) / nn * ∑ ξ ∈ sector d N Q, hole g p m x ξ * U x x ξ -
        ∑ y, fejer K (siteEmbed (x - y)) / nn * ∑ ξ ∈ sector d N Q, hole g p m y ξ * V x y ξ)|
      ≤ ∑ x, ∑ y, fejer K (siteEmbed (x - y)) / nn *
          (C * ∑ ξ ∈ sector d N Q, |hole g p m x ξ - hole g p m y ξ| +
          (C * δ + if x = y then 2 * C else 0) * H y) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hterm x y)
    _ = C / nn * (∑ x, ∑ y, fejer K (siteEmbed (x - y)) *
          ∑ ξ ∈ sector d N Q, |hole g p m x ξ - hole g p m y ξ|) +
          C * δ / nn * (∑ y, (∑ x, fejer K (siteEmbed (x - y))) * H y) +
          2 * C / nn * ∑ x : Site d N, fejer K (siteEmbed (x - x)) * H x := by
        have h7 : ∀ x y : Site d N, fejer K (siteEmbed (x - y)) / nn *
            (C * ∑ ξ ∈ sector d N Q, |hole g p m x ξ - hole g p m y ξ| +
              (C * δ + if x = y then 2 * C else 0) * H y) =
            C / nn * (fejer K (siteEmbed (x - y)) *
              ∑ ξ ∈ sector d N Q, |hole g p m x ξ - hole g p m y ξ|) +
            C * δ / nn * (fejer K (siteEmbed (x - y)) * H y) +
            (if x = y then 2 * C / nn * (fejer K (siteEmbed (x - y)) * H y) else 0) := by
          intro x y
          split_ifs <;> ring
        simp only [h7, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
    _ ≤ C / nn * (nn * (N * exch g p m Q / √K)) + C * δ / nn * (nn * (b * gs * (Q + 1))) +
          2 * C / nn * ((K : ℝ) ^ d * (b * gs * (Q + 1))) := by
        have h8 := sum_fejer_mul_shiftDisc_le (g := g) (p := p) (m := m) (Q := Q) (d := d) hK hKN
        rw [← hdiscSum] at h8
        have h9 : ∑ y, (∑ x, fejer K (siteEmbed (x - y))) * H y ≤ nn * (b * gs * (Q + 1)) := by
          simp only [hsumker, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hH hn.le
        have h10 : ∑ x : Site d N, fejer K (siteEmbed (x - x)) * H x ≤
            (K : ℝ) ^ d * (b * gs * (Q + 1)) := by
          refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (fejer_le K _)
            (hH0 x)).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hH (by positivity)
        gcongr
    _ = C * (N * exch g p m Q / √K +
          2 * (K : ℝ) ^ d * (b * gs) * (b * gs + 1) * (Q + 1) / nn) := by
        simp only [δ]
        field_simp
        ring

end Phat

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
