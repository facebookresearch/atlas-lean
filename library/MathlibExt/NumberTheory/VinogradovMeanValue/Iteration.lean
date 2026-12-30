/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.VinogradovMeanValue.Mixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iteration of the mixed moment bound

At outer step `r` the gain is `r l (k-l)` times the depth of the second class. To advance
one step we induct on `l`, starting with a pure cap. The second input to Hölder is taken
from the previous outer step with the roles of the two sums reversed. The rounding error
in its depth costs a constant independent of the depth of the original system.
-/

open Finset

noncomputable section

namespace VinogradovMeanValue

variable {p k l m r b h n : ℕ} [Fact p.Prime] {u η g G w : ℝ}
  {ι Ω : Type} [Fintype Ω] [Nonempty Ω] {t : ι → ℤ} {f : ι → Ω → ℂ} {A B T : Finset ι}

/-- The mixed bound for a subset `A` in one first digit and a subset `B` at depth `b ≥ 1`
in a different first digit, inside a degree-`k` system of depth `n ≥ k ^ r * b` at prime `p`.
For fixed `p, k, r, l, u, g` and each `η > 0`, one positive constant works for all such depths,
finite nonempty sample spaces, systems and subsets. The power of `p` is
`(P k * u + η) * n - u * g * b`, and the square budgets have powers `q l` and `q k - q l`. -/
@[expose] public def MixedBound (p : ℕ) [Fact p.Prime] (k r l : ℕ) (u g : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (n b : ℕ), 1 ≤ b → k ^ r * b ≤ n →
    ∀ {ι Ω : Type} [Fintype Ω] [Nonempty Ω] (t : ι → ℤ) (f : ι → Ω → ℂ) (T A B : Finset ι),
      System p k n t f T → A ⊆ T → B ⊆ T → ∀ c d : ℤ, OnCap p 1 t A c → OnCap p b t B d →
      (c : ZMod p) ≠ d → mix (q l) (q k - q l) f A B ≤
        C * (p : ℝ) ^ (((P k : ℝ) * u + η) * n - u * g * b) *
        (budget p k n t f A ^ q l * budget p k n t f B ^ (q k - q l))

private lemma weaker (hu : 0 ≤ u) (H : MixedBound p k r l u G) (hg : g ≤ G) :
    MixedBound p k r l u g := by
  intro η hη
  obtain ⟨C, hC, h⟩ := H η hη
  refine ⟨C, hC, ?_⟩
  intro n b hb hn ι Ω _ _ t f T A B hT hA hB c d hc hd hcd
  refine (h n b hb hn t f T A B hT hA hB c d hc hd hcd).trans ?_
  have hx : 0 ≤ budget p k n t f A := budget_nonneg
  have hy : 0 ≤ budget p k n t f B := budget_nonneg
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg hu) (Nat.cast_nonneg b)) _)

private lemma q_lt (h : l < k) : q l < q k := by
  have he : P l < P k := Nat.mul_lt_mul_of_lt_of_le h (Nat.succ_le_succ h.le) (Nat.succ_pos k)
  rw [← two_q, ← two_q] at he
  omega

/-- At prime `p`, a degree-`k` bound with a nonnegative constant gives the mixed estimate
with no gain for two arbitrary subsets of the system and `1 ≤ l < k`, with the same constant
and exponent. -/
public lemma Bound.mixed {C : ℝ} (D : Bound p k n u C) (hC : 0 ≤ C)
    (hl : 1 ≤ l) (hlk : l < k) (H : System p k n t f T) (hA : A ⊆ T) (hB : B ⊆ T) :
    mix (q l) (q k - q l) f A B ≤ C * (p : ℝ) ^ ((P k : ℝ) * u * n) *
      (budget p k n t f A ^ q l * budget p k n t f B ^ (q k - q l)) := by
  have hq := q_pos hl
  have hlt := q_lt hlk
  have hk : 0 < (q k : ℝ) := by exact_mod_cast hq.trans hlt
  let w := (q l : ℝ) / q k
  have hw : 0 < w := by unfold w; positivity
  have hw' : w < 1 := (div_lt_one hk).mpr (by exact_mod_cast hlt)
  let U := C * (p : ℝ) ^ ((P k : ℝ) * u * n)
  have hu : 0 ≤ U := by unfold U; positivity
  have hx : mix (q k) 0 f A B ≤ U * (budget p k n t f A ^ q k * budget p k n t f B ^ 0) := by
    rw [mix_pure, pow_zero, mul_one]
    exact D _ _ _ (H.mono hA)
  have hy : mix 0 (q k) f A B ≤ U * (budget p k n t f A ^ 0 * budget p k n t f B ^ q k) := by
    rw [mix_swap, mix_pure, pow_zero, one_mul]
    exact D _ _ _ (H.mono hB)
  have he : U ^ w * U ^ (1 - w) = U := by
    rw [← Real.rpow_add_of_nonneg hu hw.le (sub_nonneg.mpr hw'.le),
      show w + (1 - w) = 1 by ring, Real.rpow_one]
  refine (mix_interpolate budget_nonneg budget_nonneg hu hu hw hw' (a := q l)
    (b := q k - q l) ?_ ?_ hx hy).trans_eq (by rw [he])
  · simp only [w, Nat.cast_zero, zero_mul, add_zero, mul_div_cancel₀ _ hk.ne']
  · rw [Nat.cast_sub hlt.le, Nat.cast_zero, zero_mul, zero_add, mul_sub, mul_one]
    unfold w
    rw [mul_div_cancel₀ _ hk.ne']

private lemma start (D : Decouples p k u) (hl : 1 ≤ l) (hlk : l < k) :
    MixedBound p k 0 l u 0 := by
  intro η hη
  obtain ⟨C, hC, h⟩ := D
  refine ⟨C, by linarith, ?_⟩
  intro n b _ _ ι Ω _ _ t f T A B hT hA hB c d _ _ _
  refine (Bound.mixed (h n) (zero_le_one.trans hC) hl hlk hT hA hB).trans ?_
  have hx : 0 ≤ budget p k n t f A := budget_nonneg
  have hy : 0 ≤ budget p k n t f B := budget_nonneg
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [mul_zero, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) (Nat.cast_nonneg _)

private def gain (k r l : ℕ) : ℝ := (k - (l : ℝ)) * (r * (l : ℝ) + k + 1)

private lemma pure (hk : 1 ≤ k) (hp : k < p) (D : Decouples p k u) (r : ℕ) :
    MixedBound p k (r + 1) 0 u (gain k r 0) := by
  intro η hη
  obtain ⟨C, hC, h⟩ := D
  refine ⟨C, by linarith, ?_⟩
  intro n b hb hn ι Ω _ _ t f T A B hT hA hB c d _ hd _
  have hbn := (Nat.le_mul_of_pos_left b (pow_pos hk (r + 1))).trans hn
  rw [show q 0 = 0 by rfl, Nat.sub_zero, pow_zero, one_mul, mix_swap, mix_pure]
  refine (Bound.onCap (h (n - b)) hk hp hT hB hd hb hbn).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC))
    (pow_nonneg budget_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [Nat.cast_sub hbn]
  simp only [P, gain, Nat.cast_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  linarith only [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]

private lemma scale (hl : 1 ≤ l) (hlk : l < k) (hb : 1 ≤ b) (hn : k ^ (r + 1) * b ≤ n) :
    ∃ h, 1 ≤ h ∧ k ^ r * h ≤ n ∧ h ≤ n ∧ (h = 1 ∨ l * h ≤ (k - l + 1) * b) ∧
      ((k : ℝ) - l + 1) * b - l ≤ (l : ℝ) * h := by
  let z := (k - l + 1) * b
  let h := max 1 (z / l)
  have hk : 0 < k := by omega
  have he : h ≤ k * b := max_le (Nat.mul_pos hk hb)
    ((Nat.div_le_self z l).trans (Nat.mul_le_mul_right b (by omega)))
  rw [pow_succ, mul_assoc] at hn
  have hr := (Nat.mul_le_mul_left (k ^ r) he).trans hn
  refine ⟨h, le_max_left _ _, hr, (Nat.le_mul_of_pos_left h (pow_pos hk r)).trans hr, ?_, ?_⟩
  · rcases le_total (z / l) 1 with hd | hd
    · exact Or.inl (max_eq_left hd)
    · exact Or.inr (by rw [show h = z / l from max_eq_right hd]; exact Nat.mul_div_le _ _)
  · have hfloor : (k - l + 1) * b ≤ l * (h + 1) := (Nat.lt_mul_div_succ z hl).le.trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right _ _)))
    have hc : (((k - l + 1) * b : ℕ) : ℝ) ≤ ↑(l * (h + 1) : ℕ) := by exact_mod_cast hfloor
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hlk.le, Nat.cast_one, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one] at hc
    linarith

private lemma balance (hl : 1 ≤ l) (hlk : l < k) (hw : w = 1 / ((k : ℝ) - l + 1)) :
    ((q k - q (k - l) : ℕ) : ℝ) * w + q (l - 1) * (1 - w) = q l ∧
    (q (k - l) : ℝ) * w + ((q k - q (l - 1) : ℕ) : ℝ) * (1 - w) = (q k - q l : ℕ) := by
  have hq (a : ℕ) : (q a : ℝ) = a * ((a : ℝ) + 1) / 2 := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (two_q a)
    simp only [P, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at he
    linarith
  have hkl : (l : ℝ) < k := by exact_mod_cast hlk
  have hm : 0 < (k : ℝ) - l + 1 := by linarith
  subst w
  rw [Nat.cast_sub (q_lt (show k - l < k by omega)).le,
    Nat.cast_sub (q_lt (show l - 1 < k by omega)).le, Nat.cast_sub (q_lt hlk).le]
  simp only [hq, Nat.cast_sub hlk.le, Nat.cast_sub hl, Nat.cast_one]
  constructor <;> field_simp <;> ring

private lemma gain_step (hl : 1 ≤ l) (hlk : l < k) (hw : w = 1 / ((k : ℝ) - l + 1))
    (hh : ((k : ℝ) - l + 1) * b - l ≤ (l : ℝ) * h) (r : ℕ) :
    gain k r l * b - w * r * (k - (l : ℝ)) * l ≤
      r * ((k - l : ℕ) : ℝ) * l * h * w + gain k r (l - 1) * b * (1 - w) := by
  have hkl : (l : ℝ) < k := by exact_mod_cast hlk
  have hm : 0 < (k : ℝ) - l + 1 := by linarith
  subst w
  unfold gain
  rw [Nat.cast_sub hlk.le, Nat.cast_sub hl, Nat.cast_one]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
    (sub_nonneg.mpr hkl.le))]

private lemma cost {C D E α β γ δ ε : ℝ} (hC : 0 < C) (hD : 0 < D) (hE : 0 < E)
    (he : γ + α * w + β * (1 - w) ≤ δ + ε) :
    E * (p : ℝ) ^ γ * ((C * (p : ℝ) ^ α) ^ w * (D * (p : ℝ) ^ β) ^ (1 - w)) ≤
      (E * (C ^ w * D ^ (1 - w)) * (p : ℝ) ^ δ) * (p : ℝ) ^ ε := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Real.mul_rpow hC.le (by positivity), Real.mul_rpow hD.le (by positivity),
    ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le]
  have H := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (p : ℝ) by exact_mod_cast (Fact.out : p.Prime).one_lt.le) he
  rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp] at H
  convert mul_le_mul_of_nonneg_left H (show 0 ≤ E * (C ^ w * D ^ (1 - w)) by positivity)
    using 1 <;> ring

private lemma step (hl : 1 ≤ l) (hlk : l < k) (hp : k < p) (hu : 0 < u)
    (lower : ∀ v : ℝ, 0 < v → Decouples p l v)
    (prev : MixedBound p k (r + 1) (l - 1) u (gain k r (l - 1)))
    (swap : MixedBound p k r (k - l) u ((r : ℝ) * (k - l : ℕ) * l)) :
    MixedBound p k (r + 1) l u (gain k r l) := by
  intro η hη
  have hkl : (l : ℝ) < k := by exact_mod_cast hlk
  have hm : 1 < (k : ℝ) - l + 1 := by linarith
  let w := 1 / ((k : ℝ) - l + 1)
  have hw : 0 < w := one_div_pos.mpr (zero_lt_one.trans hm)
  have hw' : w < 1 := (div_lt_one (zero_lt_one.trans hm)).mpr hm
  have hP : 0 < (P l : ℝ) := by exact_mod_cast Nat.mul_pos hl (Nat.succ_pos l)
  let v := η / (2 * (P l : ℝ))
  obtain ⟨E, hE, HE⟩ := lower v (by unfold v; positivity)
  obtain ⟨C, hC, HC⟩ := swap (η / 2) (by positivity)
  obtain ⟨D, hD, HD⟩ := prev (η / 2) (by positivity)
  -- Only the flooring defect is charged to the constant, not the number of children.
  let δ := u * (w * r * (k - (l : ℝ)) * l)
  have hE' := zero_lt_one.trans_le hE
  have hpr : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨E * (C ^ w * D ^ (1 - w)) * (p : ℝ) ^ δ, by positivity, ?_⟩
  intro n b hb hn ι Ω _ _ t f T A B hT hAT hBT c d hA hB hne
  obtain ⟨h, hh, hr, hhn, he, hfloor⟩ := scale hl hlk hb hn
  let α := ((P k : ℝ) * u + η / 2) * n - u * (r * ((k - l : ℕ) : ℝ) * l) * h
  let β := ((P k : ℝ) * u + η / 2) * n - u * gain k r (l - 1) * b
  let K := (C * (p : ℝ) ^ α) ^ w * (D * (p : ℝ) ^ β) ^ (1 - w)
  let U := K * budget p k n t f B ^ (q k - q l)
  have hY : 0 ≤ budget p k n t f B := budget_nonneg
  have hU : 0 ≤ U := by unfold U K; positivity
  have child (x : ZMod (p ^ h)) : mix (q l) (q k - q l) f (cap p h t A x) B ≤
      U * budget p k n t f (cap p h t A x) ^ q l := by
    obtain ⟨c', hx, hc⟩ := hA.child x
    have hB₁ : OnCap p 1 t B d := fun i hi ↦ (pow_dvd_pow _ hb).trans (hB i hi)
    have hA₁ : OnCap p 1 t (cap p h t A x) c := fun i hi ↦ hA i (cap_subset _ hi)
    have hsub : cap p h t A x ⊆ T := (cap_subset _).trans hAT
    have H₁ := HC n h hh hr t f T B _ hT hBT hsub d c' hB₁ hx (by rw [hc]; exact hne.symm)
    rw [mix_swap, mul_comm (budget p k n t f B ^ _)] at H₁
    have H₂ := HD n b hb hn t f T _ B hT hsub hBT c d hA₁ hB hne
    obtain ⟨ha, hb'⟩ := balance hl hlk (w := w) rfl
    refine (mix_interpolate budget_nonneg hY (by positivity) (by positivity) hw hw'
      ha hb' H₁ H₂).trans_eq ?_
    change K * (_ * _) = K * _ * _
    ring
  refine (mixed_split hl hlk.le hp hT hAT hBT hA hB hne hh hhn he hE (HE _) hU child).trans ?_
  have hX : 0 ≤ budget p k n t f A := budget_nonneg
  unfold U
  rw [mul_right_comm K, mul_assoc K, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply cost hC hD hE'
  have hγ : (P l : ℝ) * v * ((h - 1 : ℕ) : ℝ) ≤ η / 2 * n := by
    rw [show (P l : ℝ) * v = η / 2 by unfold v; field_simp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.sub_le h 1).trans hhn) (by positivity)
  have hG := mul_le_mul_of_nonneg_left (gain_step hl hlk (w := w) rfl hfloor r) hu.le
  unfold α β δ
  linarith only [hG, hγ]

/-- At prime `p > k ≥ 2`, assume degree `k` decoupling at `u > 0` and every lower positive
degree at every positive exponent. For all `r` and `1 ≤ l < k`, the mixed estimate holds
with gain `r * l * (k - l)` when `1 ≤ b` and `k ^ r * b ≤ n`. -/
public theorem mixed_iteration (hk : 2 ≤ k) (hp : k < p) (hu : 0 < u) (D : Decouples p k u)
    (lower : ∀ j, 1 ≤ j → j < k → ∀ v : ℝ, 0 < v → Decouples p j v)
    (r l : ℕ) (hl : 1 ≤ l) (hlk : l < k) :
    MixedBound p k r l u ((r : ℝ) * l * (k - l : ℕ)) := by
  induction r generalizing l with
  | zero => simpa using start D hl hlk
  | succ r ih =>
    have inner (j : ℕ) (hj : j < k) : MixedBound p k (r + 1) j u (gain k r j) := by
      induction j with
      | zero => exact pure (by omega) hp D r
      | succ j hj' =>
        apply step (by omega) hj hp hu (lower _ (by omega) hj) (hj' (by omega))
        have h := ih (k - (j + 1)) (by omega) (by omega)
        rwa [show k - (k - (j + 1)) = j + 1 by omega] at h
    apply weaker hu.le (inner l hlk)
    rw [gain, Nat.cast_add, Nat.cast_one, Nat.cast_sub hlk.le]
    have hh : (l : ℝ) < k := by exact_mod_cast hlk
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh.le) (show 0 ≤ (k : ℝ) + 1 - l by linarith)]

end VinogradovMeanValue
