/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes
import MathlibExt.Combinatorics.Words.WordCounting
import Mathlib.Tactic.Linarith

/-!
# A forward local scheme from a forbidden word

The selector takes the leftmost run of a specified letter and falls back to the start of
the window if no run fits. Its density is exactly the relative size of the forbidden-word
set, with the same window length in the selector and in the hitting set.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes

open Filter Finset MetaMathlibExt.UniversalHittingSet
open MetaMathlibExt.WordCounting (expect_comp_embedding)
open Domains.Biology.ComputationalBiology.ModMinimizer
open scoped BigOperators

variable {α : Type*} {w : ℕ}

/-- Select the first start of `d` consecutive copies of `a`, or position zero if there is
no such run. An empty run starts at zero. -/
noncomputable def forbiddenSelector (a : α) (d : ℕ) (hw : 0 < w) (x : Fin w → α) : Fin w := by
  classical
  exact if h : ContainsRun a d x then ⟨Nat.find h, by
    by_cases hd : d = 0
    · exact lt_of_le_of_lt (Nat.find_min' h (m := 0) ⟨by omega, by intros; omega⟩) hw
    have := (Nat.find_spec h).1
    omega⟩ else ⟨0, hw⟩

private lemma first_run (a : α) (d : ℕ) (hw : 0 < w) {x : Fin w → α}
    (h : ContainsRun a d x) :
    HasRunAt a d x (forbiddenSelector a d hw x).val ∧
      ∀ j, HasRunAt a d x j → (forbiddenSelector a d hw x).val ≤ j := by
  classical
  rw [forbiddenSelector, dite_eq_left h]
  exact ⟨Nat.find_spec h, fun _ hj ↦ Nat.find_min' h hj⟩

private lemma select_zero (a : α) (d : ℕ) (hw : 0 < w) (x : Fin w → α) :
    (forbiddenSelector a d hw x).val = 0 ↔ x ∈ forbiddenWordSet a d w := by
  by_cases h : ContainsRun a d x
  · obtain ⟨hr, hm⟩ := first_run a d hw h
    exact ⟨fun he ↦ Or.inl (he ▸ hr), fun he ↦
      Nat.eq_zero_of_le_zero (hm _ (he.resolve_right (not_not.mpr h)))⟩
  · exact iff_of_true (by rw [forbiddenSelector, dite_eq_right h]) (Or.inr h)

-- A run starting strictly after the first position persists, one position earlier,
-- after the slide. An earlier run in the new window would also fit in the old one.
private lemma slide (a : α) (d : ℕ) (hw : 0 < w) (c : Fin (w + 1) → α)
    (hp : (forbiddenSelector a d hw (firstWindow (k := 1) c)).val ≠ 0) :
    (forbiddenSelector a d hw (firstWindow (k := 1) c)).val =
      (forbiddenSelector a d hw (secondWindow (k := 1) c)).val + 1 := by
  let x : Fin w → α := firstWindow (w := w) (k := 1) c
  let y : Fin w → α := secondWindow (w := w) (k := 1) c
  let p := (forbiddenSelector a d hw x).val
  let q := (forbiddenSelector a d hw y).val
  change p ≠ 0 at hp
  change p = q + 1
  have h : ContainsRun a d x := by
    by_contra hn
    exact hp ((select_zero a d hw x).mpr (Or.inr hn))
  obtain ⟨⟨hb, hr⟩, hm⟩ := first_run a d hw h
  change p + d ≤ w at hb
  have hs : HasRunAt a d y (p - 1) := by
    refine ⟨by omega, fun j hj hj' ↦ ?_⟩
    exact hr ⟨j.val + 1, by omega⟩ (by change p ≤ j.val + 1; omega)
      (by change j.val + 1 < p + d; omega)
  obtain ⟨⟨_, hr'⟩, hm'⟩ := first_run a d hw (show ContainsRun a d y from ⟨_, hs⟩)
  have hq : q ≤ p - 1 := hm' _ hs
  have ht : HasRunAt a d x (q + 1) := by
    refine ⟨by omega, fun j hj hj' ↦ ?_⟩
    have he : x j = y ⟨j.val - 1, by omega⟩ := by
      apply congrArg c
      exact Fin.ext (show j.val = j.val - 1 + 1 by omega)
    rw [he]
    exact hr' _ (by change q ≤ j.val - 1; omega) (by change j.val - 1 < q + d; omega)
  exact le_antisymm (hm _ ht) (by omega)

/-- For any run length, the first-run selector is forward. Its density on a finite alphabet
is exactly the relative size of the words starting with the run or not containing it. -/
theorem forbiddenSelector_spec [Fintype α] [Nonempty α] (a : α) (d : ℕ) (hw : 0 < w) :
    IsForward (k := 1) (forbiddenSelector a d hw) ∧
    HasDensity (k := 1) (forbiddenSelector a d hw) (relativeSize (forbiddenWordSet a d w)) := by
  classical
  let f := forbiddenSelector a d hw
  have hf : IsForward (k := 1) f := by
    intro c
    by_cases hp : (f (firstWindow (k := 1) c)).val = 0
    · rw [hp]; exact Nat.zero_le _
    exact (slide a d hw c hp).le
  have hc (c : Fin (w + 1) → α) : Charged (k := 1) f c ↔
      firstWindow (w := w) (k := 1) c ∈ forbiddenWordSet a d w := by
    rw [← select_zero a d hw]
    exact ⟨fun h ↦ Classical.byContradiction fun hp ↦ h (slide a d hw c hp), fun h ↦ by
      unfold Charged f
      rw [h]
      exact Nat.zero_ne_add_one _⟩
  let e : Fin w ↪ Fin (w + 1) := Fin.castLEEmb (Nat.le_succ _)
  let P := fun x ↦ x ∈ forbiddenWordSet a d w
  have he : uniformProb (w + 1) (Charged (k := 1) f) = relativeSize (forbiddenWordSet a d w) := by
    calc
      _ = 𝔼 c : Fin (w + 1) → α, if P (c ∘ e) then (1 : ℝ) else 0 := by
        rw [uniformProb_eq_expect]
        refine expect_congr rfl fun c _ ↦ ?_
        exact if_congr (hc c) rfl rfl
      _ = 𝔼 x : Fin w → α, if P x then (1 : ℝ) else 0 :=
        expect_comp_embedding e (fun x ↦ if P x then 1 else 0)
      _ = uniformProb w P := (uniformProb_eq_expect w P).symm
      _ = _ := by rw [uniformProb, relativeSize, ← Nat.card_coe_set_eq]
  exact ⟨hf, he ▸ hf.hasDensity⟩

private lemma run_bounds {σ : ℕ} (hσ : 2 ≤ σ) :
    ∀ᶠ w : ℕ in atTop, 1 ≤ Real.log w ∧ 1 ≤ forbiddenRunLength σ w ∧
      (1 / 4 : ℝ) * Real.logb σ w ≤ (forbiddenRunLength σ w : ℝ) ∧
        (forbiddenRunLength σ w : ℝ) ≤ Real.logb σ w := by
  have hs : (1 : ℝ) < σ := by exact_mod_cast hσ
  have hn : Tendsto (fun w : ℕ ↦ (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  have hb := (Real.tendsto_logb_atTop hs).comp hn
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop 1),
    hb.eventually (eventually_ge_atTop 8),
    hl.eventually (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 2 by norm_num))]
    with w hw hlw hbw hsmall
  change 1 ≤ Real.log w at hlw
  change 8 ≤ Real.logb σ w at hbw
  have hp : 0 < Real.log w := zero_lt_one.trans_le hlw
  have hll := Real.log_nonneg hlw
  change ‖Real.log (Real.log w)‖ ≤ 1 / 2 * ‖Real.log w‖ at hsmall
  rw [Real.norm_of_nonneg hll, Real.norm_of_nonneg hp.le] at hsmall
  let z := Real.logb σ ((w : ℝ) / Real.log w)
  have hz : Real.logb σ w / 2 ≤ z ∧ z ≤ Real.logb σ w := by
    unfold z
    rw [Real.logb_div (by positivity) hp.ne']
    have h₁ : Real.logb σ (Real.log w) ≤ 1 / 2 * Real.logb σ w := by
      rw [Real.logb, Real.logb, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsmall (Real.log_pos hs).le
    constructor <;> linarith [Real.logb_nonneg hs hlw]
  have hfloor := Nat.lt_floor_add_one z
  have hge : 2 ≤ ⌊z⌋₊ := by
    by_contra! h
    have h' : (⌊z⌋₊ : ℝ) < 2 := by exact_mod_cast h
    linarith
  change 1 ≤ Real.log w ∧ 1 ≤ ⌊z⌋₊ - 1 ∧ _ ≤ ((⌊z⌋₊ - 1 : ℕ) : ℝ) ∧
    ((⌊z⌋₊ - 1 : ℕ) : ℝ) ≤ _
  rw [Nat.cast_sub (by omega : 1 ≤ ⌊z⌋₊), Nat.cast_one]
  exact ⟨hlw, by omega, by linarith, by linarith [Nat.floor_le (by linarith : 0 ≤ z)]⟩

/-- For a fixed alphabet of size `σ ≥ 2` and a fixed letter, all sufficiently large `w`
have an explicit forward scheme of window `w` with run length of order `log_σ w`.
The corresponding set hits every walk of `w` vertices and the common density is within a
logarithmic factor of the `1/w` lower bound.

Source: H. Zheng, C. Kingsford, G. Marçais, *Lower density selection schemes via small
universal hitting sets with short remaining path length*, Journal of Computational Biology
28(4) (2021), 395–409, Sections 2.1–2.2 and 3.1–3.4 (not read; unverified). -/
theorem forbiddenSelector_eventually [Fintype α] (hσ : 2 ≤ Fintype.card α) (a : α) :
    ∀ᶠ w : ℕ in atTop,
      let σ := Fintype.card α
      let d := forbiddenRunLength σ w
      let A := forbiddenWordSet a d w
      let ρ := relativeSize A
      (1 / 4 : ℝ) * Real.logb σ w ≤ (d : ℝ) ∧ (d : ℝ) ≤ Real.logb σ w ∧
      IsRelativeSizeUHS A ρ w ∧
      (∃ hw : 0 < w, IsForward (k := 1) (forbiddenSelector a d hw) ∧
        HasDensity (k := 1) (forbiddenSelector a d hw) ρ) ∧
      1 / (w : ℝ) ≤ ρ ∧ ρ ≤ ((σ : ℝ)^2 + 3) * (Real.log w / w) := by
  have : Nonempty α := ⟨a⟩
  filter_upwards [eventually_ge_atTop 1, run_bounds hσ] with w hw h
  obtain ⟨hl, hd, hd₁, hd₂⟩ := h
  obtain ⟨hhit, hsize⟩ := forbiddenWordSet_hitsWalks_relativeSize_le hσ a hd
  have hf := forbiddenSelector_spec a (forbiddenRunLength (Fintype.card α) w) hw
  refine ⟨hd₁, hd₂, ⟨rfl, hhit⟩, ⟨hw, hf⟩, HasDensity.one_div_le hw hf.2, hsize.trans ?_⟩
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes
