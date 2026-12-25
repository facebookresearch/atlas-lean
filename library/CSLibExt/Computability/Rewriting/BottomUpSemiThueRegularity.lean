/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bottom-up semi-Thue systems: left-basic inverses and regularity preservation
-/
module

public import CSLibExt.Computability.Rewriting.BottomUpSemiThue
public import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Bottom-up semi-Thue systems: left-basic inverses and regularity preservation

This file proves the two theorems of Durand and Sénizergues on bottom-up semi-Thue systems:

* `LeftBasic.isBUMinus_one_map_swap`: the inverse of every left-basic semi-Thue system is
  `BU⁻(1)` (Lemma 3.22).
* `IsBottomUp.isRegular_ancestors`: for a bottom-up semi-Thue system over a finite alphabet, the
  set of ancestors of any regular language is regular (Section 4, Theorem 4.2 / Corollary 4.20).

## References

* I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of Symbolic
  Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in arXiv:0903.2554v2.
* G. Sénizergues, "A polynomial algorithm testing partial confluence of basic semi-Thue
  systems", *Theoretical Computer Science* 192(1):55–75, 1998.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.Rewriting

section Helpers

variable {α : Type*}

private theorem take_add_drop {β : Type*} (l : List β) (i k : ℕ) :
    l.take (i + k) = l.take i ++ (l.drop i).take k := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rcases i with _ | i
    · simp
    · simpa [Nat.succ_add] using ih i

private theorem mem_drop_take_mem_take {β : Type*} {l : List β} {p len n : ℕ}
    (hle : p + len ≤ n) {x : β} (hx : x ∈ (l.drop p).take len) :
    x ∈ l.take n := by
  have hx1 : x ∈ l.take (p + len) := by
    rw [take_add_drop]
    exact List.mem_append_right _ hx
  have hsub : l.take (p + len) = (l.take n).take (p + len) := by
    rw [List.take_take, Nat.min_eq_left hle]
  rw [hsub] at hx1
  exact List.mem_of_mem_take hx1

private theorem foldr_max_zero_append (l₁ l₂ : List ℕ) (h : ∀ n ∈ l₁, n = 0) :
    (l₁ ++ l₂).foldr max 0 = l₂.foldr max 0 := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih =>
    have ha : a = 0 := h a List.mem_cons_self
    simp only [List.cons_append, List.foldr_cons, ha,
      ih fun n hn ↦ h n (List.mem_cons_of_mem _ hn)]
    exact Nat.zero_max _

/-- Resulting marked word after applying a list of rewriting steps. -/
private def applySteps (w : MarkedWord α) : List (ℕ × Rule α) → MarkedWord α
  | [] => w
  | μ :: τ => applySteps (w.stepAt μ).target τ

@[simp]
private theorem applySteps_nil (w : MarkedWord α) : applySteps w [] = w := rfl

@[simp]
private theorem applySteps_cons (w : MarkedWord α) (μ : ℕ × Rule α)
    (τ : List (ℕ × Rule α)) :
    applySteps w (μ :: τ) = applySteps (w.stepAt μ).target τ := rfl

private theorem applySteps_append (w : MarkedWord α) (τ₁ τ₂ : List (ℕ × Rule α)) :
    applySteps w (τ₁ ++ τ₂) = applySteps (applySteps w τ₁) τ₂ := by
  induction τ₁ generalizing w with
  | nil => rfl
  | cons μ τ₁ ih => simpa using ih (w.stepAt μ).target

private theorem markedSteps_append (w : MarkedWord α) (τ₁ τ₂ : List (ℕ × Rule α)) :
    w.markedSteps (τ₁ ++ τ₂) =
      w.markedSteps τ₁ ++ (applySteps w τ₁).markedSteps τ₂ := by
  induction τ₁ generalizing w with
  | nil => rfl
  | cons μ τ₁ ih =>
    simp only [List.cons_append, MarkedWord.markedSteps_cons, applySteps_cons]
    rw [ih]

private theorem letters_fst_ofWord (s : List α) :
    (MarkedWord.ofWord s).letters.map Prod.fst = s := by
  simp [MarkedWord.ofWord, Function.comp_def]

private theorem letters_fst_stepAt_target {R : List (Rule α)} {w : MarkedWord α}
    {μ : ℕ × Rule α} {t : List α}
    (htr : (rewriteLTS R).Tr (w.letters.map Prod.fst) μ t) :
    (w.stepAt μ).target.letters.map Prod.fst = t := by
  obtain ⟨p, l, r⟩ := μ
  obtain ⟨-, -, -, rfl⟩ := rewriteLTS_tr_iff.mp htr
  simp [MarkedStep.target, MarkedWord.stepAt, MarkedWord.raise, Function.comp_def,
    ← List.map_take, ← List.map_drop]

private theorem letters_fst_applySteps {R : List (Rule α)} :
    ∀ {τ : List (ℕ × Rule α)} {w : MarkedWord α} {t : List α},
      (rewriteLTS R).MTr (w.letters.map Prod.fst) τ t →
      (applySteps w τ).letters.map Prod.fst = t
  | [], w, t, hm => by rcases hm with _ | _; rfl
  | μ :: τ, w, t, hm => by
    rcases hm with _ | ⟨htr, hmtr'⟩
    rw [applySteps_cons]
    refine letters_fst_applySteps (R := R) ?_
    rwa [letters_fst_stepAt_target (w := w) htr]

private theorem mTr_append_singleton {R : List (Rule α)} {s t t' : List α}
    {τ : List (ℕ × Rule α)} {μ : ℕ × Rule α}
    (hmtr : (rewriteLTS R).MTr s τ t) (htr : (rewriteLTS R).Tr t μ t') :
    (rewriteLTS R).MTr s (τ ++ [μ]) t' :=
  LTS.MTr.stepR _ hmtr htr

private theorem mTr_append_iff {R : List (Rule α)} {s t : List α}
    {τ₁ τ₂ : List (ℕ × Rule α)} :
    (rewriteLTS R).MTr s (τ₁ ++ τ₂) t ↔
      ∃ mid, (rewriteLTS R).MTr s τ₁ mid ∧ (rewriteLTS R).MTr mid τ₂ t := by
  induction τ₁ generalizing s with
  | nil =>
    constructor
    · intro h; exact ⟨s, LTS.MTr.refl, h⟩
    · rintro ⟨mid, hm, h₂⟩
      rcases hm with _ | _
      exact h₂
  | cons μ τ₁ ih =>
    constructor
    · intro h
      cases h with
      | stepL htr hrest =>
        obtain ⟨mid, h₁, h₂⟩ := ih.mp hrest
        exact ⟨mid, LTS.MTr.stepL htr h₁, h₂⟩
    · rintro ⟨mid, h₁, h₂⟩
      cases h₁ with
      | stepL htr hrest =>
        exact LTS.MTr.stepL htr (ih.mpr ⟨mid, hrest, h₂⟩)

end Helpers

/-! ### Lemma 3.22: Inverses of left-basic systems are `BU⁻(1)` -/

section LeftBasic

variable {α : Type*}

private def lastZeroBound : ℕ → List (ℕ × Rule α) → ℕ
  | z, [] => z
  | _, μ :: τ => lastZeroBound (μ.1 + μ.2.2.length) τ

private theorem lastZeroBound_append_singleton (z : ℕ) (τ : List (ℕ × Rule α))
    (μ : ℕ × Rule α) :
    lastZeroBound z (τ ++ [μ]) = μ.1 + μ.2.2.length := by
  induction τ generalizing z with
  | nil => rfl
  | cons μ' τ ih => simpa [lastZeroBound] using ih (μ'.1 + μ'.2.2.length)

private def MarkPartition (w : MarkedWord α) (z : ℕ) : Prop :=
  z ≤ w.letters.length ∧ (∀ a ∈ w.letters.take z, a.2 = 0) ∧
    (∀ a ∈ w.letters.drop z, 1 ≤ a.2)

private theorem markPartition_ofWord (s : List α) :
    MarkPartition (MarkedWord.ofWord s) s.length := by
  refine ⟨by simp [MarkedWord.ofWord], fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · simp only [MarkedWord.ofWord, List.mem_take_iff_getElem, List.getElem_map] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rfl
  · have : (MarkedWord.ofWord s).letters.drop s.length = [] := by
      simp [MarkedWord.ofWord]
    simp [this] at ha

private theorem step_le_zeroBound_of_buMinusOne {w : MarkedWord α} {z : ℕ}
    (hpart : MarkPartition w z) {μ : ℕ × Rule α}
    (hle : μ.1 + μ.2.1.length ≤ w.letters.length)
    (hwbu : (w.stepAt μ).IsWeaklyBottomUp) (hfac : ∀ a ∈ (w.stepAt μ).factor, a.2 < 1) :
    μ.1 + μ.2.1.length ≤ z := by
  by_contra! hgt
  by_cases hnil : μ.2.1 = []
  · have hfacNil : (w.stepAt μ).factor = [] := by
      simp [MarkedWord.stepAt, hnil]
    unfold MarkedStep.IsWeaklyBottomUp at hwbu
    rw [hfacNil] at hwbu
    have hz : z < μ.1 := by
      have : μ.2.1.length = 0 := List.length_eq_zero_iff.mpr hnil
      omega
    have hzlen : z < w.letters.length := by
      have : μ.2.1.length = 0 := List.length_eq_zero_iff.mpr hnil
      omega
    have hmem1 : w.letters[z] ∈ (w.stepAt μ).pre := by
      simp only [MarkedWord.stepAt]
      exact List.mem_take_iff_getElem.mpr ⟨z, Nat.lt_min.mpr ⟨hz, hzlen⟩, rfl⟩
    have hmem2 : w.letters[z] ∈ w.letters.drop z :=
      List.mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩
    have h0 := hwbu _ hmem1
    have h1 := hpart.2.2 _ hmem2
    omega
  · have hpos : 0 < μ.2.1.length := List.length_pos_of_ne_nil hnil
    let idx := max μ.1 z
    have hidx_ge_p : μ.1 ≤ idx := le_max_left _ _
    have hidx_ge_z : z ≤ idx := le_max_right _ _
    have hidx_lt : idx < μ.1 + μ.2.1.length := max_lt (Nat.lt_add_of_pos_right hpos) hgt
    have hidx_len : idx < w.letters.length := Nat.lt_of_lt_of_le hidx_lt hle
    have hmem1 : w.letters[idx] ∈ (w.stepAt μ).factor := by
      simp only [MarkedWord.stepAt]
      rw [List.mem_take_iff_getElem]
      refine ⟨idx - μ.1, Nat.lt_min.mpr ⟨by omega, by simp; omega⟩, ?_⟩
      simp [Nat.add_sub_cancel' hidx_ge_p]
    have hmem2 : w.letters[idx] ∈ w.letters.drop z := by
      rw [List.mem_drop_iff_getElem]
      exact ⟨idx - z, by omega, by simp [Nat.add_sub_cancel' hidx_ge_z]⟩
    have h0 := hfac _ hmem1
    have h1 := hpart.2.2 _ hmem2
    omega

private theorem markPartition_stepAt {w : MarkedWord α} {z : ℕ} (hpart : MarkPartition w z)
    {μ : ℕ × Rule α} (hle : μ.1 + μ.2.1.length ≤ z) :
    (w.stepAt μ).IsWeaklyBottomUp ∧ (∀ a ∈ (w.stepAt μ).factor, a.2 < 1) ∧
      MarkPartition (w.stepAt μ).target (μ.1 + μ.2.2.length) := by
  have hp_le : μ.1 ≤ z := Nat.le_trans (Nat.le_add_right _ _) hle
  have hpre : ∀ a ∈ (w.stepAt μ).pre, a.2 = 0 := by
    intro a ha
    have ha' : a ∈ w.letters.take z := by
      have : (w.stepAt μ).pre = (w.letters.take z).take μ.1 := by
        simp [MarkedWord.stepAt, List.take_take, Nat.min_eq_left hp_le]
      rw [this] at ha
      exact List.mem_of_mem_take ha
    exact hpart.2.1 a ha'
  have hfac : ∀ a ∈ (w.stepAt μ).factor, a.2 = 0 := fun a ha ↦
    hpart.2.1 a (mem_drop_take_mem_take hle ha)
  have hwbu : (w.stepAt μ).IsWeaklyBottomUp := by
    unfold MarkedStep.IsWeaklyBottomUp
    cases hf : (w.stepAt μ).factor with
    | nil => exact hpre
    | cons f fs => exact hfac f (hf ▸ List.mem_cons_self)
  refine ⟨hwbu, fun a ha ↦ by rw [hfac a ha]; exact Nat.one_pos, ?_⟩
  have hlen : μ.1 ≤ w.letters.length := Nat.le_trans hp_le hpart.1
  have hprelen : (w.stepAt μ).pre.length = μ.1 := by
    simp [MarkedWord.stepAt, hlen]
  have hfrontlen : ((w.stepAt μ).pre ++ μ.2.2.map (fun a ↦ (a, 0))).length =
      μ.1 + μ.2.2.length := by
    simp [hprelen]
  have hrhs_len : (w.stepAt μ).rhs.length = μ.2.2.length := rfl
  refine ⟨?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · simp [MarkedStep.target, hprelen, hrhs_len]
  · simp only [MarkedStep.target] at ha
    change a ∈ ((w.stepAt μ).pre ++ μ.2.2.map (fun a ↦ (a, 0)) ++
        ((w.stepAt μ).post.raise (w.stepAt μ).bound).letters).take (μ.1 + μ.2.2.length) at ha
    rw [List.take_append_of_le_length hfrontlen.symm.le,
      List.take_of_length_le hfrontlen.le] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hpre a ha
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
      rfl
  · simp only [MarkedStep.target, MarkedWord.stepAt] at ha
    change a ∈ ((w.stepAt μ).pre ++ μ.2.2.map (fun a ↦ (a, 0)) ++
        (((w.letters.drop (μ.1 + μ.2.1.length)).map
          (fun (x : α × ℕ) ↦ (x.1, max x.2 (w.stepAt μ).bound))))).drop
        (μ.1 + μ.2.2.length) at ha
    rw [List.drop_append_of_le_length hfrontlen.symm.le,
      List.drop_of_length_le hfrontlen.le] at ha
    have ha' : a ∈ (w.letters.drop (μ.1 + μ.2.1.length)).map
        (fun (x : α × ℕ) ↦ (x.1, max x.2 (w.stepAt μ).bound)) := by
      simpa [hfrontlen] using ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha'
    have hbd : 1 ≤ (w.stepAt μ).bound := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.le_trans hbd (le_max_right _ _)

private theorem markPartition_applySteps {R : List (Rule α)} {w : MarkedWord α} {z : ℕ}
    (hpart : MarkPartition w z) {τ : List (ℕ × Rule α)} {t : List α}
    (hmtr : (rewriteLTS R).MTr (w.letters.map Prod.fst) τ t)
    (hbu : ∀ m ∈ w.markedSteps τ, m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < 1) :
    MarkPartition (applySteps w τ) (lastZeroBound z τ) := by
  induction τ generalizing w z with
  | nil => exact hpart
  | cons μ τ ih =>
    rcases hmtr with _ | ⟨htr, hmtr'⟩
    have hstep := hbu (w.stepAt μ) (by simp)
    have hle_w : μ.1 + μ.2.1.length ≤ w.letters.length := by
      simpa using (rewriteLTS_tr_iff.mp htr).2.1
    have hle_z := step_le_zeroBound_of_buMinusOne hpart hle_w hstep.1 hstep.2
    have hnext := markPartition_stepAt hpart hle_z
    rw [applySteps_cons, lastZeroBound]
    refine ih hnext.2.2 ?_ fun m hm ↦ hbu m (by simp [hm])
    rwa [letters_fst_stepAt_target htr]

private theorem step_order_of_leftBasic {R : List (Rule α)} (hR : LeftBasic R)
    {t : List α} {p₁ p₂ : ℕ} {u₁ v₁ u₂ v₂ : List α}
    (hr₁ : (u₁, v₁) ∈ R) (hr₂ : (u₂, v₂) ∈ R)
    (hle₁ : p₁ + u₁.length ≤ t.length) (hfac₁ : (t.drop p₁).take u₁.length = u₁)
    (hle₂ : p₂ + v₂.length ≤ t.length) (hfac₂ : (t.drop p₂).take v₂.length = v₂)
    (hgt : p₁ + u₁.length < p₂ + v₂.length) :
    p₁ + u₁.length ≤ p₂ := by
  by_contra! hlt
  by_cases hp : p₂ ≤ p₁
  · let x := (t.drop p₂).take (p₁ - p₂)
    let y := (t.drop (p₁ + u₁.length)).take (p₂ + v₂.length - (p₁ + u₁.length))
    have hv₂ : v₂ = x ++ u₁ ++ y := by
      have hsub :
          v₂.length = (p₁ - p₂) +
            (u₁.length + (p₂ + v₂.length - (p₁ + u₁.length))) := by
        omega
      rw [← hfac₂, hsub, take_add_drop, List.drop_drop, Nat.add_sub_cancel' hp,
        take_add_drop, List.drop_drop, hfac₁, List.append_assoc]
    have hy : y = [] := (hR.embed (u₂, v₂) hr₂ (u₁, v₁) hr₁ x y hv₂).2
    have hylen0 : y.length = 0 := by rw [hy]; rfl
    have hylen : y.length = p₂ + v₂.length - (p₁ + u₁.length) := by
      dsimp only [y]
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    omega
  · have hp' : p₁ < p₂ := Nat.lt_of_not_ge hp
    let x := (t.drop p₁).take (p₂ - p₁)
    let y := (t.drop (p₁ + u₁.length)).take (p₂ + v₂.length - (p₁ + u₁.length))
    have hEq : x ++ v₂ = u₁ ++ y := by
      have h1 : x ++ v₂ = (t.drop p₁).take ((p₂ - p₁) + v₂.length) := by
        rw [take_add_drop, List.drop_drop, Nat.add_sub_cancel' hp'.le, hfac₂]
      have h2 : u₁ ++ y =
          (t.drop p₁).take (u₁.length + (p₂ + v₂.length - (p₁ + u₁.length))) := by
        rw [take_add_drop, List.drop_drop, hfac₁]
      rw [h1, h2]
      congr 1
      omega
    have hy_or := hR.overlap (u₂, v₂) hr₂ (u₁, v₁) hr₁ x y hEq
    have hylen : y.length = p₂ + v₂.length - (p₁ + u₁.length) := by
      dsimp only [y]
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    have h_vlen : v₂.length = (u₂, v₂).2.length := rfl
    rcases hy_or with hy | hy
    · have hylen0 : y.length = 0 := by rw [hy]; rfl
      omega
    · omega

private theorem swap_mem_iff {R : List (Rule α)} {r : Rule α} :
    r ∈ R.map Prod.swap ↔ (r.2, r.1) ∈ R := by
  simp only [List.mem_map, Prod.exists, Prod.swap_prod_mk]
  constructor
  · rintro ⟨a, b, hab, h⟩
    cases h
    exact hab
  · intro h
    exact ⟨r.2, r.1, h, rfl⟩

private theorem mTr_append_singleton_inv {R : List (Rule α)} {s t : List α}
    {τ₀ : List (ℕ × Rule α)} {μₙ : ℕ × Rule α}
    (h : (rewriteLTS R).MTr s (τ₀ ++ [μₙ]) t) :
    ∃ t_mid, (rewriteLTS R).MTr s τ₀ t_mid ∧ (rewriteLTS R).Tr t_mid μₙ t := by
  induction τ₀ generalizing s with
  | nil =>
    rcases h with _ | ⟨htr, hrest⟩
    rcases hrest with _ | ⟨-, -⟩
    exact ⟨s, LTS.MTr.refl, htr⟩
  | cons μ τ₀ ih =>
    rcases h with _ | ⟨htr, hrest⟩
    obtain ⟨t_mid, hτ₀, hlast⟩ := ih hrest
    exact ⟨t_mid, LTS.MTr.stepL htr hτ₀, hlast⟩

private theorem commute_swap_steps {R : List (Rule α)} {t_mid t t' : List α}
    {pₙ p : ℕ} {vₙ uₙ v u : List α}
    (hₙ : (rewriteLTS (R.map Prod.swap)).Tr t_mid (pₙ, (vₙ, uₙ)) t)
    (hμ : (rewriteLTS (R.map Prod.swap)).Tr t (p, (v, u)) t')
    (hle : pₙ + uₙ.length ≤ p) :
    ∃ (p' : ℕ) (t_mid' : List α),
      pₙ + vₙ.length ≤ p' ∧
      (rewriteLTS (R.map Prod.swap)).Tr t_mid (p', (v, u)) t_mid' ∧
      (rewriteLTS (R.map Prod.swap)).Tr t_mid' (pₙ, (vₙ, uₙ)) t' := by
  obtain ⟨hmemₙ, xₙ, yₙ, rfl, rfl, rfl⟩ := hₙ
  obtain ⟨hmem, hle₂, hfac₂, rfl⟩ := rewriteLTS_tr_iff.mp hμ
  dsimp only at hle₂ hfac₂
  let d := p - (xₙ.length + uₙ.length)
  have hd : p = xₙ.length + uₙ.length + d := by omega
  have hyₙ_len : d + v.length ≤ yₙ.length := by
    simp only [List.length_append] at hle₂
    omega
  have hyₙ_fac : (yₙ.drop d).take v.length = v := by
    rw [List.drop_append] at hfac₂
    have hdrop1 : (xₙ ++ uₙ).drop p = [] := List.drop_of_length_le (by simp; omega)
    rw [hdrop1, List.nil_append] at hfac₂
    simpa [List.length_append, d] using hfac₂
  have hyₙ_split : yₙ = yₙ.take d ++ v ++ yₙ.drop (d + v.length) := by
    conv_lhs =>
      rw [← List.take_append_drop d yₙ, ← List.take_append_drop v.length (yₙ.drop d)]
    rw [hyₙ_fac, List.drop_drop, List.append_assoc]
  refine ⟨xₙ.length + vₙ.length + d,
    xₙ ++ vₙ ++ yₙ.take d ++ u ++ yₙ.drop (d + v.length), by omega, ?_, ?_⟩
  · refine ⟨hmem, xₙ ++ vₙ ++ yₙ.take d, yₙ.drop (d + v.length), ?_, ?_, rfl⟩
    · simp only [List.length_append, List.length_take]
      omega
    · simp only [List.append_assoc]
      congr 2
      simpa [List.append_assoc] using hyₙ_split
  · refine ⟨hmemₙ, xₙ, yₙ.take d ++ u ++ yₙ.drop (d + v.length), rfl, ?_, ?_⟩
    · simp [List.append_assoc]
    · have htake : (xₙ ++ uₙ ++ yₙ).take p = xₙ ++ uₙ ++ yₙ.take d := by
        rw [List.take_append]
        have ht1 : (xₙ ++ uₙ).take p = xₙ ++ uₙ := List.take_of_length_le (by simp; omega)
        rw [ht1, List.length_append]
      have hdrop : (xₙ ++ uₙ ++ yₙ).drop (p + v.length) = yₙ.drop (d + v.length) := by
        rw [List.drop_append]
        have hd1 : (xₙ ++ uₙ).drop (p + v.length) = [] :=
          List.drop_of_length_le (by simp; omega)
        rw [hd1, List.nil_append, List.length_append]
        congr 1
        omega
      rw [htake, hdrop]
      simp [List.append_assoc]

private theorem insertStep_buMinus_one {R : List (Rule α)} (hR : LeftBasic R) :
    ∀ (n : ℕ) {s t t' : List α} {τ : List (ℕ × Rule α)}, τ.length = n →
      (rewriteLTS (R.map Prod.swap)).MTr s τ t → IsBuMinusDerivation 1 s τ →
      ∀ {μ : ℕ × Rule α}, (rewriteLTS (R.map Prod.swap)).Tr t μ t' →
      ∃ τ', (rewriteLTS (R.map Prod.swap)).MTr s τ' t' ∧ IsBuMinusDerivation 1 s τ' ∧
        min (lastZeroBound s.length τ) μ.1 ≤ lastZeroBound s.length τ' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s t t' τ hlen hmτ hbuτ μ htr
    have hmtr_w : (rewriteLTS (R.map Prod.swap)).MTr
        ((MarkedWord.ofWord s).letters.map Prod.fst) τ t := by
      simpa [letters_fst_ofWord] using hmτ
    have hpart := markPartition_applySteps (markPartition_ofWord s) hmtr_w
      fun m hm ↦ ⟨hbuτ.1 m hm, hbuτ.2 m hm⟩
    by_cases hle : μ.1 + μ.2.1.length ≤ lastZeroBound s.length τ
    · refine ⟨τ ++ [μ], mTr_append_singleton hmτ htr, ?_, ?_⟩
      · have hstep := markPartition_stepAt hpart hle
        refine ⟨fun m hm ↦ ?_, fun m hm a ha ↦ ?_⟩
        · rw [markedSteps_append] at hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hbuτ.1 m hm
          · simp only [MarkedWord.markedSteps_cons, MarkedWord.markedSteps_nil,
              List.mem_singleton] at hm
            rw [hm]
            exact hstep.1
        · rw [markedSteps_append] at hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hbuτ.2 m hm a ha
          · simp only [MarkedWord.markedSteps_cons, MarkedWord.markedSteps_nil,
              List.mem_singleton] at hm
            rw [hm] at ha
            exact hstep.2.1 a ha
      · rw [lastZeroBound_append_singleton]
        exact le_trans (min_le_right _ _) (Nat.le_add_right _ _)
    · have hgt : lastZeroBound s.length τ < μ.1 + μ.2.1.length := Nat.lt_of_not_ge hle
      have hne : τ ≠ [] := by
        intro hnil
        subst hnil
        rcases hmτ with _ | _
        have htrLen : μ.1 + μ.2.1.length ≤ s.length := by
          simpa using (rewriteLTS_tr_iff.mp htr).2.1
        have hgt' : s.length < μ.1 + μ.2.1.length := hgt
        exact absurd hgt' (Nat.not_lt_of_ge htrLen)
      obtain ⟨τ₀, μₙ, hsplit⟩ := List.eq_nil_or_concat τ |>.resolve_left hne
      rw [List.concat_eq_append] at hsplit
      subst hsplit
      obtain ⟨t_mid, hτ₀, hlast⟩ := mTr_append_singleton_inv hmτ
      have hτ₀_w : (rewriteLTS (R.map Prod.swap)).MTr
          ((MarkedWord.ofWord s).letters.map Prod.fst) τ₀ t_mid := by
        simpa [letters_fst_ofWord] using hτ₀
      have hbu₀ : IsBuMinusDerivation 1 s τ₀ := by
        refine ⟨fun m hm ↦ hbuτ.1 m ?_, fun m hm a ha ↦ hbuτ.2 m ?_ a ha⟩ <;>
          rw [markedSteps_append] <;> exact List.mem_append_left _ hm
      have hlastStep : ((applySteps (MarkedWord.ofWord s) τ₀).stepAt μₙ).IsWeaklyBottomUp ∧
          ∀ a ∈ ((applySteps (MarkedWord.ofWord s) τ₀).stepAt μₙ).factor, a.2 < 1 := by
        refine ⟨hbuτ.1 _ ?_, hbuτ.2 _ ?_⟩ <;>
          rw [markedSteps_append] <;> exact List.mem_append_right _ (by simp)
      have hpart₀ := markPartition_applySteps (markPartition_ofWord s) hτ₀_w
        fun m hm ↦ ⟨hbu₀.1 m hm, hbu₀.2 m hm⟩
      have hlast_len : μₙ.1 + μₙ.2.1.length ≤
          (applySteps (MarkedWord.ofWord s) τ₀).letters.length := by
        have h1 := (rewriteLTS_tr_iff.mp hlast).2.1
        rw [← letters_fst_applySteps hτ₀_w, List.length_map] at h1
        exact h1
      have hlast_le_z₀ :=
        step_le_zeroBound_of_buMinusOne hpart₀ hlast_len hlastStep.1 hlastStep.2
      -- Compare `μₙ` and `μ` on `t` using C1 and C2.
      have hlast_tr := rewriteLTS_tr_iff.mp hlast
      have hμ_tr := rewriteLTS_tr_iff.mp htr
      have hmemₙ : (μₙ.2.2, μₙ.2.1) ∈ R := swap_mem_iff.mp hlast_tr.1
      have hmemμ : (μ.2.2, μ.2.1) ∈ R := swap_mem_iff.mp hμ_tr.1
      have h_t_lenₙ : μₙ.1 + μₙ.2.2.length ≤ t.length := by
        obtain ⟨-, xₙ, yₙ, hlenₙ, -, htₙ⟩ := hlast
        rw [htₙ]
        simp [List.length_append, hlenₙ]
      have h_t_facₙ : (t.drop μₙ.1).take μₙ.2.2.length = μₙ.2.2 := by
        obtain ⟨-, xₙ, yₙ, hlenₙ, -, htₙ⟩ := hlast
        rw [htₙ]
        simp [hlenₙ]
      rw [lastZeroBound_append_singleton] at hgt
      have horder : μₙ.1 + μₙ.2.2.length ≤ μ.1 :=
        step_order_of_leftBasic hR hmemₙ hmemμ h_t_lenₙ h_t_facₙ hμ_tr.2.1 hμ_tr.2.2.1 hgt
      obtain ⟨p', t_mid', hp'_ge, htr', hlast'⟩ :=
        commute_swap_steps hlast htr horder
      have hlen₀ : τ₀.length < n := by
        rw [← hlen, List.length_append]
        simp
      obtain ⟨τ₀', hmτ₀', hbu₀', hbd₀'⟩ :=
        ih τ₀.length hlen₀ rfl hτ₀ hbu₀ htr'
      have hmin_ge : μₙ.1 + μₙ.2.1.length ≤ min (lastZeroBound s.length τ₀) p' :=
        le_min hlast_le_z₀ hp'_ge
      have hle' : μₙ.1 + μₙ.2.1.length ≤ lastZeroBound s.length τ₀' :=
        le_trans hmin_ge hbd₀'
      have hmτ₀'_w : (rewriteLTS (R.map Prod.swap)).MTr
          ((MarkedWord.ofWord s).letters.map Prod.fst) τ₀' t_mid' := by
        simpa [letters_fst_ofWord] using hmτ₀'
      have hpart₀' := markPartition_applySteps (markPartition_ofWord s) hmτ₀'_w
        fun m hm ↦ ⟨hbu₀'.1 m hm, hbu₀'.2 m hm⟩
      have hstepₙ' := markPartition_stepAt hpart₀' hle'
      refine ⟨τ₀' ++ [μₙ], mTr_append_singleton hmτ₀' hlast', ?_, ?_⟩
      · refine ⟨fun m hm ↦ ?_, fun m hm a ha ↦ ?_⟩
        · rw [markedSteps_append] at hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hbu₀'.1 m hm
          · simp only [MarkedWord.markedSteps_cons, MarkedWord.markedSteps_nil,
              List.mem_singleton] at hm
            rw [hm]
            exact hstepₙ'.1
        · rw [markedSteps_append] at hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hbu₀'.2 m hm a ha
          · simp only [MarkedWord.markedSteps_cons, MarkedWord.markedSteps_nil,
              List.mem_singleton] at hm
            rw [hm] at ha
            exact hstepₙ'.2.1 a ha
      · rw [lastZeroBound_append_singleton, lastZeroBound_append_singleton]
        exact min_le_left _ _

/-- **Inverses of left-basic semi-Thue systems are $\mathrm{BU}^-(1)$.** Let $R$ be a list of rules
over an alphabet $\alpha$ that is left-basic: it satisfies the conditions C1 and C2
(for all rules $(u, v)$, $(u', v')$ of $R$ and all words $x, y$: $v = x u' y$ implies that $x$ and
$y$ are empty, and $x v = u' y$ implies that $y$ is empty or $|y| \ge |v|$). Then the inverse of
$R$, the list of the rules $(v, u)$ for the rules $(u, v)$ of $R$, is $\mathrm{BU}^-(1)$: any two
words related by its derivation relation are related by one of its $\mathrm{bu}^-(1)$-derivations.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Lemma 3.22 in Section 3 (bottom-up systems). -/
public theorem LeftBasic.isBUMinus_one_map_swap {α : Type*} {R : List (Rule α)}
    (hR : LeftBasic R) :
    IsBUMinus 1 (R.map Prod.swap) := by
  intro s t hst
  induction hst with
  | refl =>
    exact ⟨[], LTS.MTr.refl, fun m hm ↦ by simp at hm, fun m hm ↦ by simp at hm⟩
  | tail _ hstep ih =>
    obtain ⟨τ, hmτ, hbuτ⟩ := ih
    obtain ⟨μ, htr⟩ := exists_rewriteLTS_tr_iff_step.mpr hstep
    obtain ⟨τ', hmτ', hbuτ', -⟩ := insertStep_buMinus_one hR τ.length rfl hmτ hbuτ htr
    exact ⟨τ', hmτ', hbuτ'⟩

end LeftBasic

/-! ### Section 4: Bottom-up systems preserve regularity of ancestors -/

section Regularity

variable {α : Type*}

private def MarkedStepRel (k : ℕ) (R : List (Rule α)) (w w' : MarkedWord α) : Prop :=
  ∃ p r, r ∈ R ∧ p + r.1.length ≤ w.letters.length ∧
    (w.letters.drop p |>.take r.1.length |>.map Prod.fst) = r.1 ∧
    (w.stepAt (p, r)).IsWeaklyBottomUp ∧
    (∀ a ∈ (w.stepAt (p, r)).factor, a.2 < k) ∧
    w' = (w.stepAt (p, r)).target

private abbrev MarkedDerives (k : ℕ) (R : List (Rule α)) :
    MarkedWord α → MarkedWord α → Prop :=
  Relation.ReflTransGen (MarkedStepRel k R)

private theorem markedStepRel_of_tr {k : ℕ} {R : List (Rule α)} {w : MarkedWord α}
    {μ : ℕ × Rule α} {t : List α}
    (htr : (rewriteLTS R).Tr (w.letters.map Prod.fst) μ t)
    (hwbu : (w.stepAt μ).IsWeaklyBottomUp) (hfac : ∀ a ∈ (w.stepAt μ).factor, a.2 < k) :
    MarkedStepRel k R w (w.stepAt μ).target := by
  obtain ⟨p, l, r⟩ := μ
  obtain ⟨hmem, hle, hfac', -⟩ := rewriteLTS_tr_iff.mp htr
  refine ⟨p, (l, r), hmem, by simpa using hle, ?_, hwbu, hfac, rfl⟩
  simpa [List.map_take, List.map_drop] using hfac'

private theorem markedDerives_of_mTr {k : ℕ} {R : List (Rule α)} :
    ∀ {τ : List (ℕ × Rule α)} {w : MarkedWord α} {t : List α},
      (rewriteLTS R).MTr (w.letters.map Prod.fst) τ t →
      (∀ m ∈ w.markedSteps τ, m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k) →
      MarkedDerives k R w (applySteps w τ)
  | [], _, _, _, _ => Relation.ReflTransGen.refl
  | μ :: τ, w, t, hmtr, hbu => by
    rcases hmtr with _ | ⟨htr, hmtr'⟩
    have hstep := hbu (w.stepAt μ) (by simp)
    rw [applySteps_cons]
    refine Relation.ReflTransGen.head (markedStepRel_of_tr htr hstep.1 hstep.2) ?_
    have hmtr'' : (rewriteLTS R).MTr ((w.stepAt μ).target.letters.map Prod.fst) τ t := by
      rwa [letters_fst_stepAt_target (w := w) htr]
    exact markedDerives_of_mTr hmtr'' fun m hm ↦ hbu m (by simp [hm])

private theorem derives_of_markedDerives {k : ℕ} {R : List (Rule α)} {w w' : MarkedWord α}
    (h : MarkedDerives k R w w') :
    Derives R (w.letters.map Prod.fst) (w'.letters.map Prod.fst) := by
  induction h with
  | refl => exact Derives.refl _
  | @tail b _ _ hstep ih =>
    obtain ⟨p, r, hr, hle, hfac, -, -, rfl⟩ := hstep
    have hle' : p + r.1.length ≤ (b.letters.map Prod.fst).length := by simpa using hle
    have hfac' : ((b.letters.map Prod.fst).drop p).take r.1.length = r.1 := by
      simpa [List.map_take, List.map_drop] using hfac
    have htr0 : (rewriteLTS R).Tr (b.letters.map Prod.fst) (p, r)
        ((b.letters.map Prod.fst).take p ++ r.2 ++
          (b.letters.map Prod.fst).drop (p + r.1.length)) :=
      rewriteLTS_tr_iff.mpr ⟨hr, hle', hfac', rfl⟩
    have htr : (rewriteLTS R).Tr (b.letters.map Prod.fst) (p, r)
        ((b.stepAt (p, r)).target.letters.map Prod.fst) :=
      (letters_fst_stepAt_target (w := b) htr0).symm ▸ htr0
    have hstep' : Step R (b.letters.map Prod.fst)
        ((b.stepAt (p, r)).target.letters.map Prod.fst) :=
      exists_rewriteLTS_tr_iff_step.mp ⟨(p, r), htr⟩
    exact Relation.ReflTransGen.tail ih hstep'

private theorem markedStepRel_cons_left {k : ℕ} {R : List (Rule α)} (a : α)
    {w w' : MarkedWord α} (h : MarkedStepRel k R w w') :
    MarkedStepRel k R
      ⟨(a, 0) :: w.letters, w.endMark⟩ ⟨(a, 0) :: w'.letters, w'.endMark⟩ := by
  obtain ⟨p, r, hr, hle, hfac, hwbu, hlt, rfl⟩ := h
  have hm_pre : (MarkedWord.stepAt ⟨(a, 0) :: w.letters, w.endMark⟩ (p + 1, r)).pre =
      (a, 0) :: (w.stepAt (p, r)).pre := rfl
  have hm_fac : (MarkedWord.stepAt ⟨(a, 0) :: w.letters, w.endMark⟩ (p + 1, r)).factor =
      (w.stepAt (p, r)).factor := rfl
  have hm_post : (MarkedWord.stepAt ⟨(a, 0) :: w.letters, w.endMark⟩ (p + 1, r)).post =
      (w.stepAt (p, r)).post := by
    simp [MarkedWord.stepAt, Nat.add_right_comm]
  have hm_bd : (MarkedWord.stepAt ⟨(a, 0) :: w.letters, w.endMark⟩ (p + 1, r)).bound =
      (w.stepAt (p, r)).bound := by
    unfold MarkedStep.bound
    rw [hm_pre, hm_fac, List.cons_append, List.map_cons, List.foldr_cons]
    simp only [Nat.zero_max]
  refine ⟨p + 1, r, hr, by simp only [List.length_cons]; omega, by simpa using hfac, ?_, ?_, ?_⟩
  · unfold MarkedStep.IsWeaklyBottomUp at hwbu ⊢
    rw [hm_fac, hm_pre]
    cases hf : (w.stepAt (p, r)).factor with
    | nil =>
      rw [hf] at hwbu
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hwbu x hx
    | cons f fs =>
      rw [hf] at hwbu
      exact hwbu
  · simpa [hm_fac] using hlt
  · simp only [MarkedStep.target]
    rw [hm_pre, hm_post, hm_bd]
    rfl

private theorem markedDerives_cons_left {k : ℕ} {R : List (Rule α)} (a : α)
    {w w' : MarkedWord α} (h : MarkedDerives k R w w') :
    MarkedDerives k R
      ⟨(a, 0) :: w.letters, w.endMark⟩ ⟨(a, 0) :: w'.letters, w'.endMark⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (markedStepRel_cons_left a hstep)

private theorem markedStepRel_append_tail_word {k : ℕ} {R : List (Rule α)}
    {w w' : MarkedWord α} (tail : List (α × ℕ)) (et : ℕ)
    (h : MarkedStepRel k R w w') :
    ∃ (tail' : List (α × ℕ)) (et' : ℕ),
      MarkedStepRel k R ⟨w.letters ++ tail, et⟩ ⟨w'.letters ++ tail', et'⟩ ∧
      tail'.map Prod.fst = tail.map Prod.fst := by
  obtain ⟨p, r, hr, hle, hfac, hwbu, hlt, heq⟩ := h
  set m := w.stepAt (p, r)
  set mb := (MarkedWord.mk (w.letters ++ tail) et).stepAt (p, r)
  have hle' : p + r.1.length ≤ w.letters.length := hle
  have hp : p ≤ w.letters.length := Nat.le_trans (Nat.le_add_right _ _) hle'
  have hm_pre : mb.pre = m.pre := by
    simp [mb, m, MarkedWord.stepAt, List.take_append_of_le_length hp]
  have hm_fac : mb.factor = m.factor := by
    simp only [mb, m, MarkedWord.stepAt, List.drop_append_of_le_length hp]
    exact List.take_append_of_le_length (by simp [List.length_drop]; omega)
  have hm_bd : mb.bound = m.bound := by
    simp [MarkedStep.bound, hm_pre, hm_fac]
  have hm_post : mb.post.letters = m.post.letters ++ tail := by
    simp [mb, m, MarkedWord.stepAt, List.drop_append_of_le_length hle']
  let tail' := tail.map fun x ↦ (x.1, max x.2 m.bound)
  refine ⟨tail', mb.target.endMark, ⟨p, r, hr, by simp; omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hsub : mb.factor.map Prod.fst = m.factor.map Prod.fst :=
      congrArg (List.map Prod.fst) hm_fac
    simpa [mb, m, MarkedWord.stepAt] using hsub.trans hfac
  · unfold MarkedStep.IsWeaklyBottomUp at hwbu ⊢
    rwa [hm_pre, hm_fac]
  · rw [hm_fac]
    exact hlt
  · have hbuf' : w'.letters = m.target.letters := congrArg MarkedWord.letters heq
    rw [hbuf']
    change MarkedWord.mk (m.target.letters ++ tail') mb.target.endMark = mb.target
    simp only [MarkedStep.target, MarkedWord.raise, hm_pre, hm_bd, hm_post, List.map_append,
      tail', List.append_assoc]
    rfl
  · simp [tail', Function.comp_def]

private theorem markedDerives_append_tail {k : ℕ} {R : List (Rule α)}
    {buf buf' : List (α × ℕ)} {e e' : ℕ} (tail : List (α × ℕ)) (et : ℕ)
    (h : MarkedDerives k R ⟨buf, e⟩ ⟨buf', e'⟩) :
    ∃ (tail' : List (α × ℕ)) (et' : ℕ),
      MarkedDerives k R ⟨buf ++ tail, et⟩ ⟨buf' ++ tail', et'⟩ ∧
      tail'.map Prod.fst = tail.map Prod.fst := by
  suffices ∀ w w', MarkedDerives k R w w' →
      ∀ (tail : List (α × ℕ)) (et : ℕ),
      ∃ (tail' : List (α × ℕ)) (et' : ℕ),
        MarkedDerives k R ⟨w.letters ++ tail, et⟩ ⟨w'.letters ++ tail', et'⟩ ∧
        tail'.map Prod.fst = tail.map Prod.fst from
    this ⟨buf, e⟩ ⟨buf', e'⟩ h tail et
  intro w w' hw tail et
  induction hw with
  | refl => exact ⟨tail, et, Relation.ReflTransGen.refl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨tail₁, et₁, h₁, hfst₁⟩ := ih
    obtain ⟨tail₂, et₂, h₂, hfst₂⟩ := markedStepRel_append_tail_word tail₁ et₁ hstep
    exact ⟨tail₂, et₂, Relation.ReflTransGen.tail h₁ h₂, hfst₂.trans hfst₁⟩

/-! #### Sorted bounded marks along `MarkedDerives` -/

private def SortedLe (k : ℕ) (l : List (α × ℕ)) : Prop :=
  (l.map Prod.snd).Pairwise (· ≤ ·) ∧ ∀ x ∈ l, x.2 ≤ k

private theorem sortedLe_take {k : ℕ} {l : List (α × ℕ)} (n : ℕ) (hl : SortedLe k l) :
    SortedLe k (l.take n) :=
  ⟨List.map_take ▸ hl.1.take, fun x hx ↦ hl.2 x (List.mem_of_mem_take hx)⟩

private theorem sortedLe_ofWord (k : ℕ) (s : List α) :
    SortedLe k (MarkedWord.ofWord s).letters := by
  refine ⟨List.pairwise_of_forall_mem_list fun a ha b _ ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [MarkedWord.ofWord, List.map_map, List.mem_map] at ha
    obtain ⟨_, -, rfl⟩ := ha
    exact Nat.zero_le b
  · simp only [MarkedWord.ofWord, List.mem_map] at hx
    obtain ⟨_, -, rfl⟩ := hx
    exact Nat.zero_le k

private theorem sortedLe_stepAt_target {k : ℕ} (hk : 0 < k) {w : MarkedWord α}
    (hs : SortedLe k w.letters) {μ : ℕ × Rule α}
    (hwbu : (w.stepAt μ).IsWeaklyBottomUp) (hfac : ∀ a ∈ (w.stepAt μ).factor, a.2 < k) :
    SortedLe k (w.stepAt μ).target.letters := by
  set m := w.stepAt μ with hm
  have hsplit : w.letters = m.pre ++ m.factor ++ m.post.letters := by
    simpa [MarkedStep.source] using congrArg MarkedWord.letters (w.source_stepAt μ).symm
  have hpw := hs.1
  rw [hsplit, List.map_append, List.map_append, List.pairwise_append, List.pairwise_append] at hpw
  have hpre : ∀ a ∈ m.pre, a.2 = 0 := by
    unfold MarkedStep.IsWeaklyBottomUp at hwbu
    cases hf : m.factor with
    | nil => rw [hf] at hwbu; exact hwbu
    | cons f fs =>
      rw [hf] at hwbu
      intro a ha
      have := hpw.1.2.2 a.2 (List.mem_map_of_mem ha) f.2
        (List.mem_map_of_mem (hf ▸ List.mem_cons_self))
      omega
  have hbound : m.bound ≤ k := by
    refine foldr_max_lt_of_forall hk fun j hj ↦ ?_
    simp only [List.map_append, List.mem_append, List.mem_map] at hj
    rcases hj with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [hpre a ha]; exact hk
    · exact hfac a ha
  have hzero : ∀ j ∈ m.pre.map Prod.snd ++ (m.rhs.map (fun a ↦ (a, 0))).map Prod.snd,
      j = 0 := by
    intro j hj
    simp only [List.map_map, List.mem_append, List.mem_map] at hj
    rcases hj with ⟨a, ha, rfl⟩ | ⟨-, -, rfl⟩
    · exact hpre a ha
    · rfl
  refine ⟨?_, fun x hx ↦ ?_⟩
  · simp only [MarkedStep.target, MarkedWord.raise]
    rw [List.map_append, List.map_append, List.pairwise_append]
    refine ⟨?_, ?_, fun a ha b _ ↦ ?_⟩
    · refine List.pairwise_of_forall_mem_list fun a ha b _ ↦ (hzero a ha).symm ▸ Nat.zero_le b
    · have hp2 : List.Pairwise (· ≤ ·) ((m.post.letters.map Prod.snd).map (max · m.bound)) :=
        hpw.2.1.map _ fun a b hab ↦ max_le_max_right _ hab
      simpa [List.map_map, Function.comp_def] using hp2
    · exact (hzero a ha).symm ▸ Nat.zero_le b
  · simp only [MarkedStep.target, MarkedWord.raise, List.mem_append, List.mem_map] at hx
    rcases hx with (hx | ⟨_, -, rfl⟩) | ⟨x, hx, rfl⟩
    · exact hs.2 x (by rw [hsplit]; simp [hx])
    · exact Nat.zero_le k
    · exact max_le (hs.2 x (by rw [hsplit]; simp [hx])) hbound
where
  foldr_max_lt_of_forall {l : List ℕ} {k : ℕ} (hk : 0 < k) (h : ∀ j ∈ l, j < k) :
      l.foldr max 0 < k := by
    induction l with
    | nil => exact hk
    | cons a l ih =>
      exact max_lt (h a List.mem_cons_self) (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))

private theorem sortedLe_applySteps {k : ℕ} (hk : 0 < k) {w : MarkedWord α}
    (hs : SortedLe k w.letters) {τ : List (ℕ × Rule α)}
    (hbu : ∀ m ∈ w.markedSteps τ, m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k) :
    SortedLe k (applySteps w τ).letters := by
  induction τ generalizing w with
  | nil => exact hs
  | cons μ τ ih =>
    have hstep := hbu (w.stepAt μ) (by simp)
    rw [applySteps_cons]
    exact ih (sortedLe_stepAt_target hk hs hstep.1 hstep.2) fun m hm ↦ hbu m (by simp [hm])

/-! #### Cut decomposition and prefix bound -/

private def maxLhs (R : List (Rule α)) : ℕ :=
  (R.map fun r ↦ r.1.length).foldr max 0

private theorem le_maxLhs {R : List (Rule α)} {r : Rule α} (hr : r ∈ R) :
    r.1.length ≤ maxLhs R := by
  unfold maxLhs
  exact List.le_max_of_le' 0 (List.mem_map_of_mem hr) le_rfl

private def splitAtCut (c : ℕ) :
    List (ℕ × Rule α) → List (ℕ × Rule α) × List (ℕ × Rule α)
  | [] => ([], [])
  | (p, r) :: τ =>
    if c ≤ p then
      let (l, rest) := splitAtCut c τ
      ((p - c, r) :: l, rest)
    else ([], (p, r) :: τ)

private theorem splitAtCut_recombine (c : ℕ) (τ : List (ℕ × Rule α)) :
    τ = (splitAtCut c τ).1.map (fun μ ↦ (μ.1 + c, μ.2)) ++ (splitAtCut c τ).2 := by
  induction τ with
  | nil => rfl
  | cons μ τ ih =>
    rcases μ with ⟨p, r⟩
    simp only [splitAtCut]
    split_ifs with h
    · simp only [List.map_cons, List.cons_append]
      rw [Nat.sub_add_cancel h, ← ih]
    · rfl

private theorem splitAtCut_left_fst {c : ℕ} {τ : List (ℕ × Rule α)} :
    (splitAtCut c τ).2 = [] ∨ ∃ p r rest, (splitAtCut c τ).2 = (p, r) :: rest ∧ p < c := by
  induction τ with
  | nil => exact Or.inl rfl
  | cons μ τ ih =>
    rcases μ with ⟨p, r⟩
    simp only [splitAtCut]
    split_ifs with h
    · exact ih
    · exact Or.inr ⟨p, r, τ, rfl, Nat.lt_of_not_ge h⟩

private theorem splitAtCut_zero_snd (τ : List (ℕ × Rule α)) :
    (splitAtCut 0 τ).2 = [] := by
  induction τ with
  | nil => rfl
  | cons μ τ ih =>
    rcases μ with ⟨p, r⟩
    simp [splitAtCut, ih]

private theorem splitAtCut_shift_right {c : ℕ} {τ τ₁ τ₂ : List (ℕ × Rule α)}
    (h1 : splitAtCut (c + 1) τ = (τ₁, τ₂)) :
    ∃ σ, (splitAtCut c τ).1 = τ₁.map (fun μ ↦ (μ.1 + 1, μ.2)) ++ σ ∧
      splitAtCut c τ₂ = (σ, (splitAtCut c τ).2) := by
  induction τ generalizing τ₁ τ₂ with
  | nil =>
    simp only [splitAtCut, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    exact ⟨[], rfl, rfl⟩
  | cons μ τ ih =>
    rcases μ with ⟨p, r⟩
    simp only [splitAtCut] at h1 ⊢
    split_ifs at h1 with hc1
    · have hc : c ≤ p := Nat.le_trans (Nat.le_succ c) hc1
      simp only [hc, ↓reduceIte]
      obtain ⟨σ, hleft, hright⟩ := ih rfl
      have hp1 : p - (c + 1) + 1 = p - c := by omega
      simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      refine ⟨σ, ?_, hright⟩
      simp [hleft, hp1]
    · simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      by_cases hc : c ≤ p
      · refine ⟨(splitAtCut c ((p, r) :: τ)).1, ?_, ?_⟩
        · simp [splitAtCut, hc]
        · simp only [splitAtCut, hc, ↓reduceIte]
      · refine ⟨[], ?_, ?_⟩
        · simp [hc]
        · simp only [splitAtCut, hc, ↓reduceIte]

private theorem shift_stepAt {x : List (α × ℕ)} (hx : ∀ a ∈ x, a.2 = 0)
    (z : MarkedWord α) (p : ℕ) (r : Rule α) :
    let w : MarkedWord α := ⟨x ++ z.letters, z.endMark⟩
    let m := w.stepAt (p + x.length, r)
    let mz := z.stepAt (p, r)
    m.pre = x ++ mz.pre ∧ m.factor = mz.factor ∧ m.post = mz.post ∧
      m.bound = mz.bound ∧ m.target = ⟨x ++ mz.target.letters, mz.target.endMark⟩ ∧
      (m.IsWeaklyBottomUp ↔ mz.IsWeaklyBottomUp) := by
  intro w m mz
  have hpre : m.pre = x ++ mz.pre := by
    simp only [m, mz, w, MarkedWord.stepAt]
    rw [List.take_append, List.take_of_length_le (Nat.le_add_left _ _),
      Nat.add_sub_cancel_right]
  have hfac : m.factor = mz.factor := by
    simp only [m, mz, w, MarkedWord.stepAt]
    rw [List.drop_append, List.drop_of_length_le (Nat.le_add_left _ _),
      List.nil_append, Nat.add_sub_cancel_right]
  have hpost : m.post = mz.post := by
    simp only [m, mz, w, MarkedWord.stepAt]
    congr 1
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
    congr 1
    omega
  have hbd : m.bound = mz.bound := by
    simp only [MarkedStep.bound, hpre, hfac, List.append_assoc, List.map_append]
    rw [foldr_max_zero_append _ _ (fun n hn ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
      exact hx a ha)]
  have htar : m.target = ⟨x ++ mz.target.letters, mz.target.endMark⟩ := by
    simp only [MarkedStep.target, hpre, hpost, hbd]
    have hrhs : m.rhs = mz.rhs := rfl
    rw [hrhs]
    simp [List.append_assoc]
  have hwbu : m.IsWeaklyBottomUp ↔ mz.IsWeaklyBottomUp := by
    unfold MarkedStep.IsWeaklyBottomUp
    rw [hfac, hpre]
    cases mz.factor with
    | nil =>
      constructor
      · intro h a ha
        exact h a (List.mem_append_right _ ha)
      · intro h a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hx a ha
        · exact h a ha
    | cons _ _ => rfl
  exact ⟨hpre, hfac, hpost, hbd, htar, hwbu⟩

private theorem shift_steps_preserve {R : List (Rule α)} {k : ℕ}
    {x : List (α × ℕ)} (hx : ∀ a ∈ x, a.2 = 0)
    (z : MarkedWord α) (τ : List (ℕ × Rule α)) (t : List α)
    (hmtr : (rewriteLTS R).MTr (x.map Prod.fst ++ z.letters.map Prod.fst)
      (τ.map fun μ ↦ (μ.1 + x.length, μ.2)) t)
    (hbu : ∀ m ∈ (MarkedWord.mk (x ++ z.letters) z.endMark).markedSteps
      (τ.map fun μ ↦ (μ.1 + x.length, μ.2)),
      m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k) :
    ∃ t_z, t = x.map Prod.fst ++ t_z ∧
      (rewriteLTS R).MTr (z.letters.map Prod.fst) τ t_z ∧
      (∀ m ∈ z.markedSteps τ, m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k) ∧
      applySteps (MarkedWord.mk (x ++ z.letters) z.endMark)
        (τ.map fun μ ↦ (μ.1 + x.length, μ.2)) =
        MarkedWord.mk (x ++ (applySteps z τ).letters) (applySteps z τ).endMark := by
  induction τ generalizing z with
  | nil =>
    rcases hmtr with _ | _
    exact ⟨z.letters.map Prod.fst, rfl, LTS.MTr.refl, fun m hm ↦ by simp at hm, rfl⟩
  | cons μ τ ih =>
    rcases μ with ⟨p, r⟩
    cases hmtr with
    | stepL htr hmtr' =>
    have htr' : (rewriteLTS R).Tr (z.letters.map Prod.fst) (p, r)
        ((z.stepAt (p, r)).target.letters.map Prod.fst) := by
      obtain ⟨hmem, hle, hfac, -⟩ := rewriteLTS_tr_iff.mp htr
      dsimp only at hle hfac
      have hle' : p + r.1.length ≤ (z.letters.map Prod.fst).length := by
        simp only [List.length_append, List.length_map] at hle ⊢
        omega
      have hfac' : ((z.letters.map Prod.fst).drop p).take r.1.length = r.1 := by
        rw [List.drop_append, List.drop_of_length_le (by simp),
          List.nil_append, List.length_map, Nat.add_sub_cancel_right] at hfac
        exact hfac
      have htr0 : (rewriteLTS R).Tr (z.letters.map Prod.fst) (p, r)
          ((z.letters.map Prod.fst).take p ++ r.2 ++
            (z.letters.map Prod.fst).drop (p + r.1.length)) :=
        rewriteLTS_tr_iff.mpr ⟨hmem, hle', hfac', rfl⟩
      exact (letters_fst_stepAt_target (w := z) htr0).symm ▸ htr0
    have hs := shift_stepAt hx z p r
    have hstep_full := hbu ((MarkedWord.mk (x ++ z.letters) z.endMark).stepAt
        (p + x.length, r)) (by simp)
    have hstep_z : (z.stepAt (p, r)).IsWeaklyBottomUp ∧
        ∀ a ∈ (z.stepAt (p, r)).factor, a.2 < k :=
      ⟨hs.2.2.2.2.2.mp hstep_full.1, by simpa [hs.2.1] using hstep_full.2⟩
    have hmid : ((MarkedWord.mk (x ++ z.letters) z.endMark).stepAt
        (p + x.length, r)).target = MarkedWord.mk (x ++ (z.stepAt (p, r)).target.letters)
        (z.stepAt (p, r)).target.endMark := hs.2.2.2.2.1
    have hmtr_mid : (rewriteLTS R).MTr
        (x.map Prod.fst ++ (z.stepAt (p, r)).target.letters.map Prod.fst)
        (τ.map fun μ ↦ (μ.1 + x.length, μ.2)) t := by
      have hf := letters_fst_stepAt_target
        (w := MarkedWord.mk (x ++ z.letters) z.endMark)
        (by simpa [List.map_append] using htr)
      rw [hmid] at hf
      rw [← hf] at hmtr'
      simpa [List.map_append] using hmtr'
    have hbu_mid : ∀ m ∈ (MarkedWord.mk (x ++ (z.stepAt (p, r)).target.letters)
        (z.stepAt (p, r)).target.endMark).markedSteps
        (τ.map fun μ ↦ (μ.1 + x.length, μ.2)),
        m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k := by
      intro m hm
      exact hbu m (by simp [hmid, hm])
    obtain ⟨t_z, ht, hmtr_z, hbu_z, happ⟩ :=
      ih (z.stepAt (p, r)).target hmtr_mid hbu_mid
    refine ⟨t_z, ht, LTS.MTr.stepL htr' hmtr_z, fun m hm ↦ ?_, ?_⟩
    · simp only [MarkedWord.markedSteps_cons, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hstep_z
      · exact hbu_z m hm
    · simp only [List.map_cons, applySteps_cons]
      rw [hmid]
      exact happ

/-! #### Tracking consumed length past a cut -/

private def nextCut (cut p rlen vlen : ℕ) : ℕ :=
  cut + vlen - min rlen (cut - p)

private def trackCut : ℕ → List (ℕ × Rule α) → ℕ
  | _, [] => 0
  | cut, (p, r) :: τ =>
    ((p + r.1.length) - cut) + trackCut (nextCut cut p r.1.length r.2.length) τ

private def endCut : ℕ → List (ℕ × Rule α) → ℕ
  | cut, [] => cut
  | cut, (p, r) :: τ => endCut (nextCut cut p r.1.length r.2.length) τ

private def CutBounds : ℕ → List (ℕ × Rule α) → Prop
  | _, [] => True
  | cut, (p, r) :: τ => p ≤ cut ∧ CutBounds (nextCut cut p r.1.length r.2.length) τ

private theorem trackCut_append (cut : ℕ) (σ τ : List (ℕ × Rule α)) :
    trackCut cut (σ ++ τ) = trackCut cut σ + trackCut (endCut cut σ) τ := by
  induction σ generalizing cut with
  | nil => simp [trackCut, endCut]
  | cons μ σ ih =>
    rcases μ with ⟨p, r⟩
    simp only [List.cons_append, trackCut, endCut, ih, Nat.add_assoc]

private theorem cutBounds_append {cut : ℕ} {σ τ : List (ℕ × Rule α)} :
    CutBounds cut (σ ++ τ) ↔ CutBounds cut σ ∧ CutBounds (endCut cut σ) τ := by
  induction σ generalizing cut with
  | nil => simp [CutBounds, endCut]
  | cons μ σ ih =>
    rcases μ with ⟨p, r⟩
    simp only [List.cons_append, CutBounds, endCut, ih, and_assoc]

private def endTailCut : ℕ → List (ℕ × Rule α) → ℕ
  | n, [] => n
  | n, (_, r) :: τ => endTailCut (n - r.1.length + r.2.length) τ

private def StepsWithin (R : List (Rule α)) (tailCut : ℕ) (w : List α) :
    List (ℕ × Rule α) → List α → Prop
  | [], t => w = t
  | (p, r) :: τ, t =>
    ∃ w', (rewriteLTS R).Tr w (p, r) w' ∧ p + r.1.length ≤ tailCut ∧
      StepsWithin R (tailCut - r.1.length + r.2.length) w' τ t

private theorem stepsWithin_of_mTr {R : List (Rule α)} :
    ∀ {τ : List (ℕ × Rule α)} {w t : List α},
      (rewriteLTS R).MTr w τ t → StepsWithin R w.length w τ t
  | [], w, t, hm => by rcases hm with _ | _; rfl
  | (p, r) :: τ, w, t, hm => by
    rcases hm with _ | ⟨htr, hmtr'⟩
    have htr' := rewriteLTS_tr_iff.mp htr
    have hw' : w.length - r.1.length + r.2.length =
        (w.take p ++ r.2 ++ w.drop (p + r.1.length)).length := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    have hsub : StepsWithin R ((w.take p ++ r.2 ++ w.drop (p + r.1.length)).length)
        (w.take p ++ r.2 ++ w.drop (p + r.1.length)) τ t :=
      stepsWithin_of_mTr (htr'.2.2.2 ▸ hmtr')
    rw [← hw', ← htr'.2.2.2] at hsub
    exact ⟨_, htr, htr'.2.1, hsub⟩

private theorem stepsWithin_append_iff {R : List (Rule α)} {tailCut : ℕ} {w t : List α}
    {τ₁ τ₂ : List (ℕ × Rule α)} :
    StepsWithin R tailCut w (τ₁ ++ τ₂) t ↔
      ∃ mid, StepsWithin R tailCut w τ₁ mid ∧
        StepsWithin R (endTailCut tailCut τ₁) mid τ₂ t := by
  induction τ₁ generalizing tailCut w with
  | nil =>
    constructor
    · intro h; exact ⟨w, rfl, h⟩
    · rintro ⟨mid, rfl, h⟩; exact h
  | cons μ τ₁ ih =>
    rcases μ with ⟨p, r⟩
    simp only [List.cons_append, StepsWithin, endTailCut]
    constructor
    · rintro ⟨w', htr, hle, hrest⟩
      obtain ⟨mid, h1, h2⟩ := ih.mp hrest
      exact ⟨mid, ⟨w', htr, hle, h1⟩, h2⟩
    · rintro ⟨mid, ⟨w', htr, hle, h1⟩, h2⟩
      exact ⟨w', htr, hle, ih.mpr ⟨mid, h1, h2⟩⟩

private theorem nextCut_arith {cut p rlen vlen tailCut rest : ℕ}
    (hp : p ≤ cut) (hstep : p + rlen ≤ tailCut) (hcut : cut ≤ tailCut) :
    (nextCut cut p rlen vlen + rest ≤ tailCut - rlen + vlen ↔
      cut + (p + rlen - cut + rest) ≤ tailCut) ∧
    nextCut cut p rlen vlen ≤ tailCut - rlen + vlen := by
  unfold nextCut
  by_cases hcross : cut < p + rlen
  · have hmin : min rlen (cut - p) = cut - p := Nat.min_eq_right (by omega)
    rw [hmin]
    constructor
    · constructor <;> intro h <;> omega
    · omega
  · have hmin : min rlen (cut - p) = rlen := Nat.min_eq_left (by omega)
    rw [hmin]
    constructor
    · constructor <;> intro h <;> omega
    · omega

private theorem stepsWithin_of_trackCut {R : List (Rule α)} :
    ∀ {τ : List (ℕ × Rule α)} {w t : List α} {cut tailCut : ℕ},
      CutBounds cut τ → (rewriteLTS R).MTr w τ t → cut + trackCut cut τ ≤ tailCut →
      StepsWithin R tailCut w τ t
  | [], _, _, _, _, _, hm, _ => by
    rcases hm with _ | _
    rfl
  | (p, r) :: τ, w, t, cut, tailCut, hcb, hmtr, hle => by
    rcases hmtr with _ | ⟨htr, hmtr'⟩
    have htr' := rewriteLTS_tr_iff.mp htr
    have hstep : p + r.1.length ≤ tailCut := by
      dsimp only [trackCut] at hle
      omega
    have hcut : cut ≤ tailCut := by
      dsimp only [trackCut] at hle
      omega
    dsimp only [trackCut] at hle
    have hnext : nextCut cut p r.1.length r.2.length +
        trackCut (nextCut cut p r.1.length r.2.length) τ ≤ tailCut - r.1.length + r.2.length :=
      (nextCut_arith hcb.1 hstep hcut).1.mpr hle
    exact ⟨_, htr, hstep, stepsWithin_of_trackCut hcb.2 hmtr' hnext⟩

private theorem trackCut_le_of_within {R : List (Rule α)} :
    ∀ {τ : List (ℕ × Rule α)} {w t : List α} {cut tailCut : ℕ},
      CutBounds cut τ → cut ≤ tailCut → StepsWithin R tailCut w τ t →
      cut + trackCut cut τ ≤ tailCut
  | [], _, _, cut, tailCut, _, hle, _ => by simpa [trackCut] using hle
  | (p, r) :: τ, w, t, cut, tailCut, hcb, hle, ⟨w', _, hstep, hrest⟩ => by
    have harith := nextCut_arith (vlen := r.2.length)
      (rest := trackCut (nextCut cut p r.1.length r.2.length) τ) hcb.1 hstep hle
    have hih := trackCut_le_of_within hcb.2 harith.2 hrest
    dsimp only [trackCut]
    exact harith.1.mp hih

private theorem applySteps_within {k : ℕ} {R : List (Rule α)} :
    ∀ (τ : List (ℕ × Rule α)) (front tail : List (α × ℕ)) (ef e : ℕ) (t : List α),
      StepsWithin R front.length ((front ++ tail).map Prod.fst) τ t →
      (∀ m ∈ (MarkedWord.mk (front ++ tail) e).markedSteps τ,
        m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k) →
      ∃ tail',
        (applySteps (MarkedWord.mk (front ++ tail) e) τ).letters =
          (applySteps (MarkedWord.mk front ef) τ).letters ++ tail' ∧
        tail'.map Prod.fst = tail.map Prod.fst ∧
        (applySteps (MarkedWord.mk front ef) τ).letters.length = endTailCut front.length τ ∧
        MarkedDerives k R (MarkedWord.mk front ef) (applySteps (MarkedWord.mk front ef) τ) ∧
        (rewriteLTS R).MTr (front.map Prod.fst) τ
          ((applySteps (MarkedWord.mk front ef) τ).letters.map Prod.fst) ∧
        ∀ m ∈ (MarkedWord.mk front ef).markedSteps τ,
          m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k
  | [], front, tail, ef, e, t, _, _ =>
    ⟨tail, rfl, rfl, rfl, Relation.ReflTransGen.refl, LTS.MTr.refl, fun _ hm ↦ by simp at hm⟩
  | (p, r) :: τ, front, tail, ef, e, t, hwin, hbu => by
    obtain ⟨w', htr, hle_f, hrest⟩ := hwin
    have hstep := hbu ((MarkedWord.mk (front ++ tail) e).stepAt (p, r)) (by simp)
    have htr' := rewriteLTS_tr_iff.mp htr
    have hp_le : p ≤ front.length := Nat.le_trans (Nat.le_add_right _ _) hle_f
    set mf := (MarkedWord.mk front ef).stepAt (p, r)
    set mb := (MarkedWord.mk (front ++ tail) e).stepAt (p, r)
    have hm_pre : mb.pre = mf.pre := by
      simp [mb, mf, MarkedWord.stepAt, List.take_append_of_le_length hp_le]
    have hm_fac : mb.factor = mf.factor := by
      simp only [mb, mf, MarkedWord.stepAt, List.drop_append_of_le_length hp_le]
      exact List.take_append_of_le_length (by simp [List.length_drop]; omega)
    have hm_bd : mb.bound = mf.bound := by
      simp [MarkedStep.bound, hm_pre, hm_fac]
    have hm_post : mb.post.letters = mf.post.letters ++ tail := by
      simp [mb, mf, MarkedWord.stepAt, List.drop_append_of_le_length hle_f]
    have hstep_f : mf.IsWeaklyBottomUp ∧ ∀ a ∈ mf.factor, a.2 < k := by
      refine ⟨?_, ?_⟩
      · have hw := hstep.1
        unfold MarkedStep.IsWeaklyBottomUp at hw ⊢
        rwa [← hm_fac, ← hm_pre]
      · simpa [hm_fac] using hstep.2
    have hfac_f : ((front.map Prod.fst).drop p).take r.1.length = r.1 := by
      have h1 := htr'.2.2.1
      rw [List.map_append, List.drop_append_of_le_length (by simp [hp_le]),
        List.take_append_of_le_length (by simp [List.length_drop]; omega)] at h1
      exact h1
    have htr_f0 : (rewriteLTS R).Tr (front.map Prod.fst) (p, r)
        ((front.map Prod.fst).take p ++ r.2 ++ (front.map Prod.fst).drop (p + r.1.length)) :=
      rewriteLTS_tr_iff.mpr ⟨htr'.1, by simpa using hle_f, hfac_f, rfl⟩
    have hfst_mf := letters_fst_stepAt_target (w := MarkedWord.mk front ef) htr_f0
    have htr_f : (rewriteLTS R).Tr (front.map Prod.fst) (p, r)
        (mf.target.letters.map Prod.fst) := hfst_mf.symm ▸ htr_f0
    have hmrel_f : MarkedStepRel k R (MarkedWord.mk front ef) mf.target :=
      markedStepRel_of_tr htr_f hstep_f.1 hstep_f.2
    let tail₁ := tail.map fun x ↦ (x.1, max x.2 mf.bound)
    have hmb_tar : mb.target.letters = mf.target.letters ++ tail₁ := by
      have hrhs : mb.rhs = mf.rhs := rfl
      simp [MarkedStep.target, MarkedWord.raise, hm_pre, hm_bd, hm_post, hrhs, tail₁,
        List.append_assoc]
    have hmflen : mf.target.letters.length = front.length - r.1.length + r.2.length := by
      simp only [MarkedStep.target, mf, MarkedWord.stepAt, List.length_append, List.length_take,
        List.length_map, MarkedWord.raise, List.length_drop]
      omega
    have hw'_eq : w' = (mf.target.letters ++ tail₁).map Prod.fst := by
      have := letters_fst_stepAt_target (w := MarkedWord.mk (front ++ tail) e) htr
      change mb.target.letters.map Prod.fst = w' at this
      rw [hmb_tar] at this
      exact this.symm
    have hrest' : StepsWithin R mf.target.letters.length
        ((mf.target.letters ++ tail₁).map Prod.fst) τ t := by
      rw [hmflen, ← hw'_eq]
      exact hrest
    have hmb_eq : MarkedWord.mk (mf.target.letters ++ tail₁) mb.target.endMark = mb.target := by
      rw [← hmb_tar]
    have hbu' : ∀ m ∈
        (MarkedWord.mk (mf.target.letters ++ tail₁) mb.target.endMark).markedSteps τ,
        m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k := by
      intro m hm
      rw [hmb_eq] at hm
      exact hbu m (List.mem_cons_of_mem _ hm)
    obtain ⟨tail', htail', hfst', hendlen, hmder', hmtr', hbu_f'⟩ :=
      applySteps_within τ mf.target.letters tail₁ mf.target.endMark mb.target.endMark t
        hrest' hbu'
    refine ⟨tail', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [applySteps_cons]
      rw [← hmb_eq]
      exact htail'
    · simpa [tail₁, Function.comp_def] using hfst'
    · rw [hmflen] at hendlen
      rw [applySteps_cons, endTailCut]
      exact hendlen
    · exact Relation.ReflTransGen.head hmrel_f hmder'
    · exact LTS.MTr.stepL htr_f hmtr'
    · intro m hm
      simp only [MarkedWord.markedSteps_cons, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hstep_f
      · exact hbu_f' m hm

private theorem trackCut_pos_le {R : List (Rule α)} {k : ℕ} (hk : 0 < k) :
    ∀ (τ : List (ℕ × Rule α)) (w : MarkedWord α) (t : List α) (cut m₀ : ℕ),
      1 ≤ m₀ → m₀ ≤ k → cut ≤ w.letters.length → SortedLe k w.letters →
      (∀ a ∈ w.letters.drop cut, m₀ ≤ a.2) →
      (rewriteLTS R).MTr (w.letters.map Prod.fst) τ t →
      (∀ m ∈ w.markedSteps τ, m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k) →
      CutBounds cut τ ∧ trackCut cut τ ≤ (k - m₀) * maxLhs R
  | [], _, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, Nat.zero_le _⟩
  | (p, r) :: τ, w, t, cut, m₀, hm1, hmk, hcut, hs, hdrop, hmtr, hbu => by
    rcases hmtr with _ | ⟨htr, hmtr'⟩
    have hstep := hbu (w.stepAt (p, r)) (by simp)
    have htr' := rewriteLTS_tr_iff.mp htr
    have hlen : p + r.1.length ≤ w.letters.length := by simpa using htr'.2.1
    have hp_le_cut : p ≤ cut := by
      by_contra! hgt
      by_cases hnil : r.1 = []
      · have hfacNil : (w.stepAt (p, r)).factor = [] := by simp [MarkedWord.stepAt, hnil]
        have hwbu := hstep.1
        unfold MarkedStep.IsWeaklyBottomUp at hwbu
        rw [hfacNil] at hwbu
        have hmem1 : w.letters[cut] ∈ (w.stepAt (p, r)).pre := by
          simp only [MarkedWord.stepAt]
          exact List.mem_take_iff_getElem.mpr ⟨cut, Nat.lt_min.mpr ⟨hgt, by omega⟩, rfl⟩
        have hmem2 : w.letters[cut] ∈ w.letters.drop cut :=
          List.mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩
        have := hwbu _ hmem1
        have := hdrop _ hmem2
        omega
      · have hpos : 0 < r.1.length := List.length_pos_of_ne_nil hnil
        have hwbu := hstep.1
        unfold MarkedStep.IsWeaklyBottomUp at hwbu
        cases hf : (w.stepAt (p, r)).factor with
        | nil =>
          have : (w.stepAt (p, r)).factor.length = r.1.length := by
            simp [MarkedWord.stepAt]; omega
          rw [hf] at this
          simp only [List.length_nil] at this
          omega
        | cons f fs =>
          rw [hf] at hwbu
          have hf_eq : f = w.letters[p] := by
            have hget : ((w.letters.drop p).take r.1.length)[0]? = some w.letters[p] := by
              rw [List.getElem?_eq_getElem (by simp; omega)]
              simp
            have h0 : ((w.letters.drop p).take r.1.length)[0]? = some f := by
              change (w.stepAt (p, r)).factor[0]? = some f
              rw [hf]; rfl
            exact Option.some.inj (h0.symm.trans hget)
          have hmem2 : w.letters[p] ∈ w.letters.drop cut :=
            List.mem_drop_iff_getElem.mpr
              ⟨p - cut, by omega, by simp [Nat.add_sub_cancel' hgt.le]⟩
          have := hdrop _ hmem2
          rw [← hf_eq] at this
          omega
    have hs' := sortedLe_stepAt_target hk hs hstep.1 hstep.2
    have htlen : (w.stepAt (p, r)).target.letters.length =
        w.letters.length - r.1.length + r.2.length := by
      simp only [MarkedStep.target, MarkedWord.stepAt, List.length_append, List.length_take,
        List.length_map, MarkedWord.raise, List.length_drop]
      omega
    have hnext_len :
        nextCut cut p r.1.length r.2.length ≤ (w.stepAt (p, r)).target.letters.length := by
      unfold nextCut; omega
    have hmtr'' : (rewriteLTS R).MTr ((w.stepAt (p, r)).target.letters.map Prod.fst) τ t := by
      rwa [letters_fst_stepAt_target htr]
    have hbu'' : ∀ m ∈ (w.stepAt (p, r)).target.markedSteps τ,
        m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k := fun m hm ↦ hbu m (by simp [hm])
    have hp_le_w : p ≤ w.letters.length := Nat.le_trans (Nat.le_add_right _ _) hlen
    have hfront : ((w.letters.take p) ++ r.2.map (fun x ↦ (x, 0))).length = p + r.2.length := by
      simp [hp_le_w]
    by_cases hcross : cut < p + r.1.length
    · have hmem_fac : w.letters[cut] ∈ (w.stepAt (p, r)).factor := by
        simp only [MarkedWord.stepAt]
        rw [List.mem_take_iff_getElem]
        refine ⟨cut - p, Nat.lt_min.mpr ⟨by omega, by simp; omega⟩, ?_⟩
        simp [Nat.add_sub_cancel' hp_le_cut]
      have hmem_drop : w.letters[cut] ∈ w.letters.drop cut :=
        List.mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩
      have hlt_k : w.letters[cut].2 < k := hstep.2 _ hmem_fac
      have hge_m : m₀ ≤ w.letters[cut].2 := hdrop _ hmem_drop
      have hm_lt_k : m₀ < k := lt_of_le_of_lt hge_m hlt_k
      have hbd_ge : m₀ + 1 ≤ (w.stepAt (p, r)).bound := by
        have hmem_bd :
            w.letters[cut].2 ∈ ((w.stepAt (p, r)).pre ++ (w.stepAt (p, r)).factor).map Prod.snd :=
          List.mem_map_of_mem (List.mem_append_right _ hmem_fac)
        have := List.le_max_of_le' 0 hmem_bd le_rfl
        unfold MarkedStep.bound
        omega
      have hdrop' : ∀ a ∈ (w.stepAt (p, r)).target.letters.drop
          (nextCut cut p r.1.length r.2.length), m₀ + 1 ≤ a.2 := by
        intro a ha
        have hnc : nextCut cut p r.1.length r.2.length = p + r.2.length := by
          unfold nextCut; omega
        rw [hnc] at ha
        simp only [MarkedStep.target, MarkedWord.stepAt, MarkedWord.raise] at ha
        change a ∈ ((w.letters.take p ++ r.2.map (fun x ↦ (x, 0))) ++
            (w.letters.drop (p + r.1.length)).map
              (fun (x : α × ℕ) ↦ (x.1, max x.2 (w.stepAt (p, r)).bound))).drop
            (p + r.2.length) at ha
        rw [List.drop_append_of_le_length hfront.symm.le,
          List.drop_of_length_le hfront.le] at ha
        have ha' : a ∈ (w.letters.drop (p + r.1.length)).map
            (fun (x : α × ℕ) ↦ (x.1, max x.2 (w.stepAt (p, r)).bound)) := by
          simpa [hfront] using ha
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha'
        exact le_trans hbd_ge (le_max_right _ _)
      obtain ⟨hcb, hih⟩ := trackCut_pos_le hk τ (w.stepAt (p, r)).target t
        (nextCut cut p r.1.length r.2.length) (m₀ + 1) (by omega) hm_lt_k hnext_len hs' hdrop'
        hmtr'' hbu''
      have hrlen_max : r.1.length ≤ maxLhs R := le_maxLhs htr'.1
      have hused : p + r.1.length - cut ≤ maxLhs R := by omega
      have hmul : maxLhs R + (k - (m₀ + 1)) * maxLhs R = (k - m₀) * maxLhs R := by
        have : k - m₀ = (k - (m₀ + 1)) + 1 := by omega
        rw [this, Nat.succ_mul, Nat.add_comm]
      refine ⟨⟨hp_le_cut, hcb⟩, ?_⟩
      unfold trackCut
      omega
    · have hused0 : p + r.1.length - cut = 0 := by omega
      have hdrop' : ∀ a ∈ (w.stepAt (p, r)).target.letters.drop
          (nextCut cut p r.1.length r.2.length), m₀ ≤ a.2 := by
        intro a ha
        have hnc : nextCut cut p r.1.length r.2.length = cut - r.1.length + r.2.length := by
          unfold nextCut; omega
        rw [hnc] at ha
        simp only [MarkedStep.target, MarkedWord.stepAt, MarkedWord.raise] at ha
        change a ∈ ((w.letters.take p ++ r.2.map (fun x ↦ (x, 0))) ++
            (w.letters.drop (p + r.1.length)).map
              (fun (x : α × ℕ) ↦ (x.1, max x.2 (w.stepAt (p, r)).bound))).drop
            (cut - r.1.length + r.2.length) at ha
        rw [List.drop_append, List.drop_of_length_le (by rw [hfront]; omega), List.nil_append,
          hfront, ← List.map_drop, List.drop_drop] at ha
        have hidx : p + r.1.length + (cut - r.1.length + r.2.length - (p + r.2.length)) = cut := by
          omega
        rw [hidx] at ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact le_trans (hdrop x hx) (le_max_left _ _)
      obtain ⟨hcb, hih⟩ := trackCut_pos_le hk τ (w.stepAt (p, r)).target t
        (nextCut cut p r.1.length r.2.length) m₀ hm1 hmk hnext_len hs' hdrop' hmtr'' hbu''
      refine ⟨⟨hp_le_cut, hcb⟩, ?_⟩
      unfold trackCut
      omega

private theorem trackCut_split_le {R : List (Rule α)} {k : ℕ} (hk : 0 < k)
    {τ : List (ℕ × Rule α)} {w : MarkedWord α} {t : List α} {cut : ℕ}
    (hcut : cut ≤ w.letters.length) (hs : SortedLe k w.letters)
    (hstart : τ = [] ∨ ∃ p r rest, τ = (p, r) :: rest ∧ p < cut)
    (hmtr : (rewriteLTS R).MTr (w.letters.map Prod.fst) τ t)
    (hbu : ∀ m ∈ w.markedSteps τ, m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k) :
    CutBounds cut τ ∧ trackCut cut τ ≤ k * maxLhs R := by
  rcases hstart with rfl | ⟨p₀, r₀, τ', rfl, hp₀⟩
  · exact ⟨trivial, Nat.zero_le _⟩
  · rcases hmtr with _ | ⟨htr, hmtr'⟩
    have hstep := hbu (w.stepAt (p₀, r₀)) (by simp)
    have htr' := rewriteLTS_tr_iff.mp htr
    have hlen : p₀ + r₀.1.length ≤ w.letters.length := by simpa using htr'.2.1
    have hs' := sortedLe_stepAt_target hk hs hstep.1 hstep.2
    have htlen : (w.stepAt (p₀, r₀)).target.letters.length =
        w.letters.length - r₀.1.length + r₀.2.length := by
      simp only [MarkedStep.target, MarkedWord.stepAt, List.length_append, List.length_take,
        List.length_map, MarkedWord.raise, List.length_drop]
      omega
    have hnext_len : nextCut cut p₀ r₀.1.length r₀.2.length ≤
        (w.stepAt (p₀, r₀)).target.letters.length := by
      unfold nextCut; omega
    have hp₀_le : p₀ ≤ w.letters.length := Nat.le_trans (Nat.le_add_right _ _) hlen
    have hfront : ((w.letters.take p₀) ++ r₀.2.map (fun x ↦ (x, 0))).length =
        p₀ + r₀.2.length := by
      simp [hp₀_le]
    have hdrop' : ∀ a ∈ (w.stepAt (p₀, r₀)).target.letters.drop
        (nextCut cut p₀ r₀.1.length r₀.2.length), 1 ≤ a.2 := by
      intro a ha
      simp only [MarkedStep.target, MarkedWord.stepAt, MarkedWord.raise] at ha
      have hnc_ge : p₀ + r₀.2.length ≤ nextCut cut p₀ r₀.1.length r₀.2.length := by
        unfold nextCut; omega
      change a ∈ ((w.letters.take p₀ ++ r₀.2.map (fun x ↦ (x, 0))) ++
          (w.letters.drop (p₀ + r₀.1.length)).map
            (fun (x : α × ℕ) ↦ (x.1, max x.2 (w.stepAt (p₀, r₀)).bound))).drop
          (nextCut cut p₀ r₀.1.length r₀.2.length) at ha
      rw [List.drop_append, List.drop_of_length_le (by rw [hfront]; omega), List.nil_append,
        ← List.map_drop] at ha
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
    have hmtr'' :
        (rewriteLTS R).MTr ((w.stepAt (p₀, r₀)).target.letters.map Prod.fst) τ' t := by
      rwa [letters_fst_stepAt_target htr]
    have hbu'' : ∀ m ∈ (w.stepAt (p₀, r₀)).target.markedSteps τ',
        m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k := fun m hm ↦ hbu m (by simp [hm])
    obtain ⟨hcb, hih⟩ := trackCut_pos_le hk τ' (w.stepAt (p₀, r₀)).target t
      (nextCut cut p₀ r₀.1.length r₀.2.length) 1 le_rfl hk hnext_len hs' hdrop' hmtr'' hbu''
    have hrlen_max : r₀.1.length ≤ maxLhs R := le_maxLhs htr'.1
    have hused0 : p₀ + r₀.1.length - cut ≤ maxLhs R := by omega
    have hmul : maxLhs R + (k - 1) * maxLhs R = k * maxLhs R := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.succ_mul, Nat.add_comm]
    refine ⟨⟨hp₀.le, hcb⟩, ?_⟩
    unfold trackCut
    omega

/-! #### Right-to-left NFA recognizing `{s | ∃ t ∈ L, Derives R s t}.reverse` -/

private structure AncState (α Q : Type*) (k K : ℕ) where
  q : Q
  buf : List (α × Fin (k + 1))
  len_le : buf.length ≤ K

private instance {α Q : Type*} [Finite α] [Finite Q] (k K : ℕ) :
    Finite (AncState α Q k K) := by
  let enc : AncState α Q k K → Q × (Fin K → Option (α × Fin (k + 1))) :=
    fun st ↦ (st.q, fun i ↦ st.buf[i]?)
  refine Finite.of_injective enc fun a b hab ↦ ?_
  have hq : a.q = b.q := congrArg Prod.fst hab
  have hf : (fun i : Fin K ↦ a.buf[i]?) = (fun i : Fin K ↦ b.buf[i]?) := congrArg Prod.snd hab
  have hlen_le : ∀ {l₁ l₂ : List (α × Fin (k + 1))},
      l₁.length ≤ K → l₂.length ≤ K →
      (∀ i : Fin K, l₁[i]? = l₂[i]?) → l₁.length ≤ l₂.length := by
    intro l₁ l₂ h₁ h₂ heq
    by_contra! hlt
    have hltK : l₂.length < K := lt_of_lt_of_le hlt h₁
    have hsome := heq ⟨l₂.length, hltK⟩
    change l₁[l₂.length]? = l₂[l₂.length]? at hsome
    rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_none le_rfl] at hsome
    simp at hsome
  have hlen : a.buf.length = b.buf.length :=
    le_antisymm (hlen_le a.len_le b.len_le (congrFun hf))
      (hlen_le b.len_le a.len_le fun i ↦ (congrFun hf i).symm)
  have hget : ∀ (i : ℕ) (ha : i < a.buf.length) (hb : i < b.buf.length),
      a.buf[i] = b.buf[i] := by
    intro i ha hb
    have hsome := congrFun hf ⟨i, lt_of_lt_of_le ha a.len_le⟩
    change a.buf[i]? = b.buf[i]? at hsome
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at hsome
    exact Option.some.inj hsome
  have hbuf : a.buf = b.buf := List.ext_getElem hlen hget
  cases a; cases b; simp_all

private def toMarked {k : ℕ} (l : List (α × Fin (k + 1))) : List (α × ℕ) :=
  l.map fun p ↦ (p.1, p.2.1)

@[simp]
private theorem toMarked_nil {k : ℕ} : toMarked ([] : List (α × Fin (k + 1))) = [] := rfl

@[simp]
private theorem toMarked_length {k : ℕ} (l : List (α × Fin (k + 1))) :
    (toMarked l).length = l.length := by
  simp [toMarked]

private def liftBuf (k : ℕ) :
    (l : List (α × ℕ)) → (∀ x ∈ l, x.2 ≤ k) →
      { b : List (α × Fin (k + 1)) // toMarked b = l }
  | [], _ => ⟨[], rfl⟩
  | (a, m) :: l, hl =>
    let ⟨b, hb⟩ := liftBuf k l fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    have hm : m < k + 1 := Nat.lt_succ_of_le (hl (a, m) List.mem_cons_self)
    ⟨(a, ⟨m, hm⟩) :: b, by dsimp [toMarked]; exact congrArg ((a, m) :: ·) hb⟩

private noncomputable def ancestorsNFA {Q : Type*} (k : ℕ+) (R : List (Rule α)) (A : DFA α Q) :
    NFA α (AncState α Q k (k * maxLhs R)) where
  start := {st | ∃ tail e, MarkedDerives k R (MarkedWord.ofWord [])
    ⟨toMarked st.buf ++ tail, e⟩ ∧ st.q = A.eval (tail.map Prod.fst).reverse}
  step st a := {st' | ∃ extra e,
    MarkedDerives k R ⟨(a, 0) :: toMarked st.buf, 0⟩ ⟨toMarked st'.buf ++ extra, e⟩ ∧
    st'.q = A.evalFrom st.q (extra.map Prod.fst).reverse}
  accept := {st | st.buf = [] ∧ st.q ∈ A.accept}

private theorem ancestorsNFA_sound {Q : Type*} (k : ℕ+) (R : List (Rule α)) (A : DFA α Q)
    {w : List α} (hw : w ∈ (ancestorsNFA k R A).accepts) :
    ∃ t, t.reverse ∈ A.accepts ∧ Derives R w.reverse t := by
  have heval : ∀ (u : List α) {st : AncState α Q k (k * maxLhs R)},
      st ∈ (ancestorsNFA k R A).eval u →
      ∃ tail e, MarkedDerives k R (MarkedWord.ofWord u.reverse)
        ⟨toMarked st.buf ++ tail, e⟩ ∧ st.q = A.eval (tail.map Prod.fst).reverse := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro st hst
      rw [NFA.eval_nil] at hst
      exact hst
    | append_singleton u a ih =>
      intro st' hst'
      rw [NFA.eval_append_singleton, NFA.mem_stepSet] at hst'
      obtain ⟨st, hst, hstep⟩ := hst'
      obtain ⟨tail, e, hder₁, hq₁⟩ := ih hst
      obtain ⟨extra, e', hder₂, hq₂⟩ := hstep
      have hder₁' : MarkedDerives k R (MarkedWord.ofWord (u ++ [a]).reverse)
          ⟨(a, 0) :: (toMarked st.buf ++ tail), e⟩ := by
        simpa [MarkedWord.ofWord] using markedDerives_cons_left a hder₁
      obtain ⟨tail', e'', hder₂', hfst⟩ := markedDerives_append_tail tail e hder₂
      refine ⟨extra ++ tail', e'', hder₁'.trans ?_, ?_⟩
      · simpa [List.append_assoc] using hder₂'
      · rw [hq₂, hq₁, ← hfst]
        simp [DFA.eval, DFA.evalFrom_of_append]
  obtain ⟨st, hacc, hev⟩ := hw
  obtain ⟨tail, e, hder, hq⟩ := heval w hev
  rw [hacc.1, toMarked_nil, List.nil_append] at hder
  refine ⟨tail.map Prod.fst, ?_, ?_⟩
  · simpa [DFA.mem_accepts, hq] using hacc.2
  · simpa [letters_fst_ofWord] using derives_of_markedDerives hder

private theorem ancestorsNFA_complete {Q : Type*} (k : ℕ+) (R : List (Rule α)) (A : DFA α Q)
    (hk : IsBUMinus k R) {s t : List α} (ht : t.reverse ∈ A.accepts) (hst : Derives R s t) :
    s.reverse ∈ (ancestorsNFA k R A).accepts := by
  obtain ⟨τ, hmτ, hbuτ⟩ := hk s t hst
  have hmτ_w : (rewriteLTS R).MTr ((MarkedWord.ofWord s).letters.map Prod.fst) τ t := by
    simpa [letters_fst_ofWord] using hmτ
  have hbu_w : ∀ m ∈ (MarkedWord.ofWord s).markedSteps τ,
      m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k :=
    fun m hm ↦ ⟨hbuτ.1 m hm, hbuτ.2 m hm⟩
  have hkpos : 0 < (k : ℕ) := k.pos
  let K := (k : ℕ) * maxLhs R
  have inv : ∀ (u v : List α), s.reverse = u ++ v →
      let x := v.reverse
      let z := u.reverse
      let τz := (splitAtCut x.length τ).1
      let τc := (splitAtCut x.length τ).2
      let z' := applySteps (MarkedWord.ofWord z) τz
      let used := trackCut x.length τc
      ∃ st ∈ (ancestorsNFA k R A).eval u,
        toMarked st.buf = z'.letters.take used ∧
        st.q = A.eval ((z'.letters.drop used).map Prod.fst).reverse := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro v hW
      have hx : v.reverse = s := by
        have := congrArg List.reverse hW
        simpa using this.symm
      dsimp only
      rw [hx]
      set τz := (splitAtCut s.length τ).1
      set τc := (splitAtCut s.length τ).2
      set σp := τz.map fun μ ↦ (μ.1 + s.length, μ.2)
      have hsplit : τ = σp ++ τc := splitAtCut_recombine s.length τ
      rw [hsplit] at hmτ_w hbu_w
      obtain ⟨mid, hm₁, hm₂⟩ := mTr_append_iff.mp hmτ_w
      have hx_len : (MarkedWord.ofWord s).letters.length = s.length := by simp [MarkedWord.ofWord]
      have hx_zero : ∀ a ∈ (MarkedWord.ofWord s).letters, a.2 = 0 := by
        intro a ha
        simp only [MarkedWord.ofWord, List.mem_map] at ha
        obtain ⟨_, -, rfl⟩ := ha
        rfl
      have hm₁' : (rewriteLTS R).MTr
          ((MarkedWord.ofWord s).letters.map Prod.fst ++
            (MarkedWord.ofWord ([] : List α)).letters.map Prod.fst)
          (τz.map fun μ ↦ (μ.1 + (MarkedWord.ofWord s).letters.length, μ.2)) mid := by
        simpa [MarkedWord.ofWord, hx_len] using hm₁
      have hbu₁' : ∀ m ∈ (MarkedWord.mk
          ((MarkedWord.ofWord s).letters ++ (MarkedWord.ofWord ([] : List α)).letters)
          (MarkedWord.ofWord ([] : List α)).endMark).markedSteps
          (τz.map fun μ ↦ (μ.1 + (MarkedWord.ofWord s).letters.length, μ.2)),
          m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k := by
        intro m hm
        have h1 : MarkedWord.mk
            ((MarkedWord.ofWord s).letters ++ (MarkedWord.ofWord ([] : List α)).letters)
            (MarkedWord.ofWord ([] : List α)).endMark = MarkedWord.ofWord s := by
          simp [MarkedWord.ofWord]
        rw [h1, hx_len] at hm
        exact hbu_w m (by rw [markedSteps_append]; exact List.mem_append_left _ hm)
      obtain ⟨t_z, hmid_eq, hmtr_z, hbu_z, happ⟩ :=
        shift_steps_preserve hx_zero (MarkedWord.ofWord ([] : List α)) τz mid hm₁' hbu₁'
      set z' := applySteps (MarkedWord.ofWord ([] : List α)) τz
      have hmid_w : applySteps (MarkedWord.ofWord s) σp =
          MarkedWord.mk ((MarkedWord.ofWord s).letters ++ z'.letters) z'.endMark := by
        have h1 : MarkedWord.mk
            ((MarkedWord.ofWord s).letters ++ (MarkedWord.ofWord ([] : List α)).letters)
            (MarkedWord.ofWord ([] : List α)).endMark = MarkedWord.ofWord s := by
          simp [MarkedWord.ofWord]
        simpa [h1, hx_len, z', σp] using happ
      have hs_mid : SortedLe k (MarkedWord.mk ((MarkedWord.ofWord s).letters ++ z'.letters)
          z'.endMark).letters := by
        rw [← hmid_w]
        exact sortedLe_applySteps hkpos (sortedLe_ofWord k s)
          fun m hm ↦ hbu_w m (by rw [markedSteps_append]; exact List.mem_append_left _ hm)
      have hs_z' : SortedLe k z'.letters :=
        sortedLe_applySteps hkpos (sortedLe_ofWord k []) hbu_z
      have hm₂' : (rewriteLTS R).MTr
          ((MarkedWord.mk ((MarkedWord.ofWord s).letters ++ z'.letters) z'.endMark).letters.map
            Prod.fst) τc t := by
        have hf := letters_fst_applySteps hm₁
        rw [hmid_w] at hf
        rwa [hf]
      have hbu₂' : ∀ m ∈ (MarkedWord.mk ((MarkedWord.ofWord s).letters ++ z'.letters)
          z'.endMark).markedSteps τc, m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k := by
        intro m hm
        rw [← hmid_w] at hm
        exact hbu_w m (by rw [markedSteps_append]; exact List.mem_append_right _ hm)
      have hcut_le : s.length ≤ (MarkedWord.mk ((MarkedWord.ofWord s).letters ++ z'.letters)
          z'.endMark).letters.length := by
        simp [MarkedWord.ofWord]
      obtain ⟨-, hused_le⟩ :=
        trackCut_split_le hkpos hcut_le hs_mid splitAtCut_left_fst hm₂' hbu₂'
      have hbuf_le : (z'.letters.take (trackCut s.length τc)).length ≤ K :=
        le_trans (List.length_take_le _ _) hused_le
      obtain ⟨b, hb⟩ := liftBuf k (z'.letters.take (trackCut s.length τc))
        (sortedLe_take _ hs_z').2
      let tail := z'.letters.drop (trackCut s.length τc)
      let st : AncState α Q k K :=
        ⟨A.eval (tail.map Prod.fst).reverse, b,
          by rw [← toMarked_length b, hb]; exact hbuf_le⟩
      refine ⟨st, ?_, hb, rfl⟩
      refine ⟨tail, z'.endMark, ?_, rfl⟩
      have hder := markedDerives_of_mTr hmtr_z hbu_z
      rwa [hb, List.take_append_drop]
    | append_singleton u a ih =>
      intro v hW
      have hW' : s.reverse = u ++ (a :: v) := by simpa [List.append_assoc] using hW
      obtain ⟨st_prev, hev_prev, hbuf_prev, hq_prev⟩ := ih (a :: v) hW'
      dsimp only at hev_prev hbuf_prev hq_prev ⊢
      let x := v.reverse
      let z := u.reverse
      have hx_prev : (a :: v).reverse = x ++ [a] := List.reverse_cons
      have hz_next : (u ++ [a]).reverse = a :: z := by simp [z]
      rw [hx_prev] at hbuf_prev hq_prev
      rw [hz_next]
      set τz_prev := (splitAtCut (x ++ [a]).length τ).1
      set τc_prev := (splitAtCut (x ++ [a]).length τ).2
      set τz_next := (splitAtCut x.length τ).1
      set τc_next := (splitAtCut x.length τ).2
      have hxlen_prev : (x ++ [a]).length = x.length + 1 := by simp
      have hτz_prev' : τz_prev = (splitAtCut (x.length + 1) τ).1 := by
        simp [τz_prev, hxlen_prev]
      have hτc_prev' : τc_prev = (splitAtCut (x.length + 1) τ).2 := by
        simp [τc_prev, hxlen_prev]
      obtain ⟨σ, hτz_eq, hσ_split⟩ := splitAtCut_shift_right (c := x.length) (τ := τ) rfl
      let σp_prev := τz_prev.map fun μ ↦ (μ.1 + (x.length + 1), μ.2)
      let σp_next := τz_next.map fun μ ↦ (μ.1 + x.length, μ.2)
      let σp := σ.map fun μ ↦ (μ.1 + x.length, μ.2)
      have hrecomb_prev : τ = σp_prev ++ τc_prev := by
        simpa [σp_prev, τz_prev, τc_prev, hxlen_prev] using
          splitAtCut_recombine (x.length + 1) τ
      have hrecomb_next : τ = σp_next ++ τc_next := splitAtCut_recombine x.length τ
      have hrecomb_c : τc_prev = σp ++ τc_next := by
        rw [hτc_prev']
        have h1 := congrArg Prod.fst hσ_split
        have h2 := congrArg Prod.snd hσ_split
        have hrec := splitAtCut_recombine x.length (splitAtCut (x.length + 1) τ).2
        rw [h1, h2] at hrec
        exact hrec
      have hσp_eq : σp_next = σp_prev ++ σp := by
        simp only [σp_next, σp_prev, σp, τz_next, τz_prev, hxlen_prev]
        rw [hτz_eq, List.map_append, List.map_map]
        congr 1
        refine List.map_congr_left fun μ _ ↦ ?_
        simp only [Function.comp_def, Prod.mk.injEq, and_true]
        omega
      have hmtr_1 := mTr_append_iff.mp (hrecomb_prev ▸ hmτ_w)
      obtain ⟨mid_prev, hm₁_prev, hm₂_prev⟩ := hmtr_1
      have hxa_len : (MarkedWord.ofWord (x ++ [a])).letters.length = x.length + 1 := by
        simp [MarkedWord.ofWord]
      have hxa_zero : ∀ c ∈ (MarkedWord.ofWord (x ++ [a])).letters, c.2 = 0 := by
        intro c hc
        simp only [MarkedWord.ofWord, List.mem_map] at hc
        obtain ⟨_, -, rfl⟩ := hc
        rfl
      have hxz_eq : x ++ [a] ++ z = s := by
        have := congrArg List.reverse hW'
        simpa [x, z] using this.symm
      have hofWord_split : MarkedWord.ofWord s =
          MarkedWord.mk ((MarkedWord.ofWord (x ++ [a])).letters ++ (MarkedWord.ofWord z).letters)
            (MarkedWord.ofWord z).endMark := by
        simp [MarkedWord.ofWord, ← hxz_eq, List.append_assoc]
      have hmtr_z_prev' : (rewriteLTS R).MTr
          ((MarkedWord.ofWord (x ++ [a])).letters.map Prod.fst ++
            (MarkedWord.ofWord z).letters.map Prod.fst)
          (τz_prev.map fun μ ↦ (μ.1 + (MarkedWord.ofWord (x ++ [a])).letters.length, μ.2))
          mid_prev := by
        have h1 : (MarkedWord.ofWord (x ++ [a])).letters.map Prod.fst ++
            (MarkedWord.ofWord z).letters.map Prod.fst =
            (MarkedWord.ofWord s).letters.map Prod.fst := by
          rw [hofWord_split]; simp [List.map_append]
        rw [h1, hxa_len]
        exact hm₁_prev
      have hbu_z_prev' : ∀ m ∈ (MarkedWord.mk ((MarkedWord.ofWord (x ++ [a])).letters ++
          (MarkedWord.ofWord z).letters) (MarkedWord.ofWord z).endMark).markedSteps
          (τz_prev.map fun μ ↦ (μ.1 + (MarkedWord.ofWord (x ++ [a])).letters.length, μ.2)),
          m.IsWeaklyBottomUp ∧ ∀ b ∈ m.factor, b.2 < k := by
        intro m hm
        rw [← hofWord_split, hxa_len] at hm
        exact hbu_w m (by rw [hrecomb_prev, markedSteps_append]; exact List.mem_append_left _ hm)
      obtain ⟨_, _, hmtr_z_prev, hbu_z_prev, happ_prev⟩ :=
        shift_steps_preserve hxa_zero (MarkedWord.ofWord z) τz_prev mid_prev
          hmtr_z_prev' hbu_z_prev'
      set z'_prev := applySteps (MarkedWord.ofWord z) τz_prev
      have hmid_w_prev : applySteps (MarkedWord.ofWord s) σp_prev =
          MarkedWord.mk ((MarkedWord.ofWord (x ++ [a])).letters ++ z'_prev.letters)
            z'_prev.endMark := by
        rw [hofWord_split]
        simpa [hxa_len, σp_prev, z'_prev] using happ_prev
      have hmtr_c_prev : (rewriteLTS R).MTr
          ((MarkedWord.mk ((MarkedWord.ofWord (x ++ [a])).letters ++ z'_prev.letters)
            z'_prev.endMark).letters.map Prod.fst) τc_prev t := by
        have hf := letters_fst_applySteps hm₁_prev
        rw [hmid_w_prev] at hf
        rwa [hf]
      have hbu_c_prev : ∀ m ∈ (MarkedWord.mk ((MarkedWord.ofWord (x ++ [a])).letters ++
          z'_prev.letters) z'_prev.endMark).markedSteps τc_prev,
          m.IsWeaklyBottomUp ∧ ∀ b ∈ m.factor, b.2 < k := by
        intro m hm
        rw [← hmid_w_prev] at hm
        exact hbu_w m (by rw [hrecomb_prev, markedSteps_append]; exact List.mem_append_right _ hm)
      have hs_mid_prev : SortedLe k (MarkedWord.mk ((MarkedWord.ofWord (x ++ [a])).letters ++
          z'_prev.letters) z'_prev.endMark).letters := by
        rw [← hmid_w_prev]
        exact sortedLe_applySteps hkpos (sortedLe_ofWord k s) fun m hm ↦
          hbu_w m (by rw [hrecomb_prev, markedSteps_append]; exact List.mem_append_left _ hm)
      have hcut_prev : x.length + 1 ≤ (MarkedWord.mk ((MarkedWord.ofWord (x ++ [a])).letters ++
          z'_prev.letters) z'_prev.endMark).letters.length := by
        simp [MarkedWord.ofWord]
      have hstart_prev :
          τc_prev = [] ∨ ∃ p r rest, τc_prev = (p, r) :: rest ∧ p < x.length + 1 := by
        rw [hτc_prev']
        exact splitAtCut_left_fst
      obtain ⟨hcb_prev, _⟩ :=
        trackCut_split_le hkpos hcut_prev hs_mid_prev hstart_prev hmtr_c_prev hbu_c_prev
      set used_prev := trackCut (x.length + 1) τc_prev
      have hle_total_prev : x.length + 1 + used_prev ≤
          (MarkedWord.mk ((MarkedWord.ofWord (x ++ [a])).letters ++ z'_prev.letters)
            z'_prev.endMark).letters.length :=
        trackCut_le_of_within hcb_prev hcut_prev (by
          simpa using stepsWithin_of_mTr hmtr_c_prev)
      have hused_prev_le : used_prev ≤ z'_prev.letters.length := by
        simp only [MarkedWord.ofWord, List.length_append, List.length_map,
          List.length_singleton] at hle_total_prev
        omega
      let front_prev := (MarkedWord.ofWord (x ++ [a])).letters ++ z'_prev.letters.take used_prev
      let tail_prev := z'_prev.letters.drop used_prev
      have hfront_len : front_prev.length = x.length + 1 + used_prev := by
        dsimp only [front_prev]
        rw [List.length_append, hxa_len, List.length_take, Nat.min_eq_left hused_prev_le]
      have hsplit_prev : (MarkedWord.ofWord (x ++ [a])).letters ++ z'_prev.letters =
          front_prev ++ tail_prev := by
        simp [front_prev, tail_prev, List.append_assoc]
      have hwin_c_prev : StepsWithin R front_prev.length ((front_prev ++ tail_prev).map Prod.fst)
          τc_prev t := by
        rw [← hsplit_prev, hfront_len]
        exact stepsWithin_of_trackCut hcb_prev hmtr_c_prev le_rfl
      rw [hrecomb_c] at hwin_c_prev
      obtain ⟨mid_σ, hwin_σ, hwin_next⟩ := stepsWithin_append_iff.mp hwin_c_prev
      have hbu_σ : ∀ m ∈
          (MarkedWord.mk (front_prev ++ tail_prev) z'_prev.endMark).markedSteps σp,
          m.IsWeaklyBottomUp ∧ ∀ b ∈ m.factor, b.2 < k := by
        intro m hm
        rw [← hsplit_prev] at hm
        exact hbu_c_prev m (by rw [hrecomb_c, markedSteps_append]; exact List.mem_append_left _ hm)
      obtain ⟨tail_prev', happly_σ, hfst_σ, hendlen_σ, hmder_σ, hmtr_σ, hbu_σ_f⟩ :=
        applySteps_within σp front_prev tail_prev 0 z'_prev.endMark mid_σ hwin_σ hbu_σ
      -- Shift `σp` down by `x.length` to work on `(a, 0) :: toMarked st_prev.buf`.
      have hx_len : (MarkedWord.ofWord x).letters.length = x.length := by simp [MarkedWord.ofWord]
      have hx_zero : ∀ c ∈ (MarkedWord.ofWord x).letters, c.2 = 0 := by
        intro c hc
        simp only [MarkedWord.ofWord, List.mem_map] at hc
        obtain ⟨_, -, rfl⟩ := hc
        rfl
      have hfront_eq' : front_prev =
          (MarkedWord.ofWord x).letters ++ (a, 0) :: toMarked st_prev.buf := by
        have h1 : (MarkedWord.ofWord (x ++ [a])).letters =
            (MarkedWord.ofWord x).letters ++ [(a, 0)] := by
          simp [MarkedWord.ofWord]
        have h2 : z'_prev.letters.take used_prev = toMarked st_prev.buf := by
          simpa [used_prev, τc_prev, τz_prev, z'_prev, hxlen_prev] using hbuf_prev.symm
        dsimp only [front_prev]
        rw [h1, List.append_assoc, h2]
        rfl
      have hmtr_σ' : (rewriteLTS R).MTr
          ((MarkedWord.ofWord x).letters.map Prod.fst ++
            ((MarkedWord.mk ((a, 0) :: toMarked st_prev.buf) 0).letters.map Prod.fst))
          (σ.map fun μ ↦ (μ.1 + (MarkedWord.ofWord x).letters.length, μ.2))
          ((applySteps (MarkedWord.mk front_prev 0) σp).letters.map Prod.fst) := by
        rw [hfront_eq'] at hmtr_σ ⊢
        simpa [hx_len, σp, List.map_append] using hmtr_σ
      have hbu_σ'' : ∀ m ∈ (MarkedWord.mk ((MarkedWord.ofWord x).letters ++
          (MarkedWord.mk ((a, 0) :: toMarked st_prev.buf) 0).letters) 0).markedSteps
          (σ.map fun μ ↦ (μ.1 + (MarkedWord.ofWord x).letters.length, μ.2)),
          m.IsWeaklyBottomUp ∧ ∀ b ∈ m.factor, b.2 < k := by
        rw [← hfront_eq']
        simpa [hx_len, σp] using hbu_σ_f
      obtain ⟨_, _, hmtr_σ_buf, hbu_σ_buf, happ_σ⟩ :=
        shift_steps_preserve hx_zero (MarkedWord.mk ((a, 0) :: toMarked st_prev.buf) 0) σ
          ((applySteps (MarkedWord.mk front_prev 0) σp).letters.map Prod.fst) hmtr_σ' hbu_σ''
      set w_extra := applySteps (MarkedWord.mk ((a, 0) :: toMarked st_prev.buf) 0) σ
      have hw_front_after : applySteps (MarkedWord.mk front_prev 0) σp =
          MarkedWord.mk ((MarkedWord.ofWord x).letters ++ w_extra.letters) w_extra.endMark := by
        rw [hfront_eq']
        simpa [hx_len, σp, w_extra] using happ_σ
      -- Connect `applySteps (MarkedWord.ofWord s) σp_next` with `applySteps ... σp`.
      have hmtr_next := mTr_append_iff.mp (hrecomb_next ▸ hmτ_w)
      obtain ⟨mid_next, hm₁_next, hm₂_next⟩ := hmtr_next
      have hx_zero' : ∀ c ∈ (MarkedWord.ofWord x).letters, c.2 = 0 := hx_zero
      have hxz_next : x ++ (a :: z) = s := by
        simpa [List.append_assoc] using hxz_eq
      have hofWord_next : MarkedWord.ofWord s =
          MarkedWord.mk ((MarkedWord.ofWord x).letters ++ (MarkedWord.ofWord (a :: z)).letters)
            (MarkedWord.ofWord (a :: z)).endMark := by
        simp [MarkedWord.ofWord, ← hxz_next]
      have hmtr_z_next' : (rewriteLTS R).MTr
          ((MarkedWord.ofWord x).letters.map Prod.fst ++
            (MarkedWord.ofWord (a :: z)).letters.map Prod.fst)
          (τz_next.map fun μ ↦ (μ.1 + (MarkedWord.ofWord x).letters.length, μ.2))
          mid_next := by
        have h1 : (MarkedWord.ofWord x).letters.map Prod.fst ++
            (MarkedWord.ofWord (a :: z)).letters.map Prod.fst =
            (MarkedWord.ofWord s).letters.map Prod.fst := by
          rw [hofWord_next]; simp [List.map_append]
        rw [h1, hx_len]
        exact hm₁_next
      have hbu_z_next' : ∀ m ∈ (MarkedWord.mk ((MarkedWord.ofWord x).letters ++
          (MarkedWord.ofWord (a :: z)).letters) (MarkedWord.ofWord (a :: z)).endMark).markedSteps
          (τz_next.map fun μ ↦ (μ.1 + (MarkedWord.ofWord x).letters.length, μ.2)),
          m.IsWeaklyBottomUp ∧ ∀ b ∈ m.factor, b.2 < k := by
        intro m hm
        rw [← hofWord_next, hx_len] at hm
        exact hbu_w m (by rw [hrecomb_next, markedSteps_append]; exact List.mem_append_left _ hm)
      obtain ⟨_, _, hmtr_z_next, hbu_z_next, happ_next⟩ :=
        shift_steps_preserve hx_zero' (MarkedWord.ofWord (a :: z)) τz_next mid_next
          hmtr_z_next' hbu_z_next'
      set z'_next := applySteps (MarkedWord.ofWord (a :: z)) τz_next
      have hmid_w_next : applySteps (MarkedWord.ofWord s) σp_next =
          MarkedWord.mk ((MarkedWord.ofWord x).letters ++ z'_next.letters) z'_next.endMark := by
        rw [hofWord_next]
        simpa [hx_len, σp_next, z'_next] using happ_next
      have hletters_next : z'_next.letters = w_extra.letters ++ tail_prev' := by
        have hcomb : applySteps (MarkedWord.ofWord s) σp_next =
            applySteps (MarkedWord.mk (front_prev ++ tail_prev) z'_prev.endMark) σp := by
          rw [hσp_eq, applySteps_append, hmid_w_prev, hsplit_prev]
        have h1 := congrArg MarkedWord.letters hmid_w_next
        have h2 := congrArg MarkedWord.letters hcomb
        rw [h2, happly_σ, hw_front_after] at h1
        dsimp only at h1
        rw [List.append_assoc] at h1
        exact (List.append_cancel_left h1).symm
      -- Bound `used_next := trackCut x.length τc_next` by `w_extra.letters.length`.
      have hs_mid_next : SortedLe k (MarkedWord.mk ((MarkedWord.ofWord x).letters ++
          z'_next.letters) z'_next.endMark).letters := by
        rw [← hmid_w_next]
        exact sortedLe_applySteps hkpos (sortedLe_ofWord k s) fun m hm ↦
          hbu_w m (by rw [hrecomb_next, markedSteps_append]; exact List.mem_append_left _ hm)
      have hs_z'_next : SortedLe k z'_next.letters :=
        sortedLe_applySteps hkpos (sortedLe_ofWord k (a :: z)) hbu_z_next
      have hmtr_c_next : (rewriteLTS R).MTr
          ((MarkedWord.mk ((MarkedWord.ofWord x).letters ++ z'_next.letters)
            z'_next.endMark).letters.map Prod.fst) τc_next t := by
        have hf := letters_fst_applySteps hm₁_next
        rw [hmid_w_next] at hf
        rwa [hf]
      have hbu_c_next : ∀ m ∈ (MarkedWord.mk ((MarkedWord.ofWord x).letters ++
          z'_next.letters) z'_next.endMark).markedSteps τc_next,
          m.IsWeaklyBottomUp ∧ ∀ b ∈ m.factor, b.2 < k := by
        intro m hm
        rw [← hmid_w_next] at hm
        exact hbu_w m (by rw [hrecomb_next, markedSteps_append]; exact List.mem_append_right _ hm)
      have hcut_next : x.length ≤
          (MarkedWord.mk ((MarkedWord.ofWord x).letters ++ z'_next.letters)
          z'_next.endMark).letters.length := by
        simp [MarkedWord.ofWord]
      obtain ⟨hcb_next, hused_next_K⟩ :=
        trackCut_split_le hkpos hcut_next hs_mid_next splitAtCut_left_fst hmtr_c_next hbu_c_next
      have hle_next_extra : x.length + trackCut x.length τc_next ≤
          (MarkedWord.mk ((MarkedWord.ofWord x).letters ++ w_extra.letters)
            w_extra.endMark).letters.length :=
        trackCut_le_of_within hcb_next (by simp [MarkedWord.ofWord]) (by
          have hlen_tail : endTailCut front_prev.length σp =
              ((MarkedWord.mk ((MarkedWord.ofWord x).letters ++ w_extra.letters)
                w_extra.endMark).letters).length := by
            rw [← hendlen_σ, hw_front_after]
          rw [← hlen_tail]
          simpa [← hw_front_after] using hwin_next)
      have hused_le_extra : trackCut x.length τc_next ≤ w_extra.letters.length := by
        simp only [MarkedWord.ofWord, List.length_append, List.length_map] at hle_next_extra
        omega
      set used_next := trackCut x.length τc_next
      have hbuf_next_le : (z'_next.letters.take used_next).length ≤ K :=
        le_trans (List.length_take_le _ _) hused_next_K
      obtain ⟨b', hb'⟩ := liftBuf k (z'_next.letters.take used_next)
        (sortedLe_take _ hs_z'_next).2
      let extra := w_extra.letters.drop used_next
      let st' : AncState α Q k K :=
        ⟨A.eval ((z'_next.letters.drop used_next).map Prod.fst).reverse, b',
          by rw [← toMarked_length b', hb']; exact hbuf_next_le⟩
      refine ⟨st', ?_, hb', rfl⟩
      rw [NFA.eval_append_singleton, NFA.mem_stepSet]
      refine ⟨st_prev, hev_prev, extra, w_extra.endMark, ?_, ?_⟩
      · have hw_split : w_extra.letters = toMarked st'.buf ++ extra := by
          have htake : z'_next.letters.take used_next = w_extra.letters.take used_next := by
            rw [hletters_next, List.take_append_of_le_length hused_le_extra]
          rw [hb', htake, List.take_append_drop]
        have hder : MarkedDerives k R
            (MarkedWord.mk ((a, 0) :: toMarked st_prev.buf) 0) w_extra :=
          markedDerives_of_mTr hmtr_σ_buf hbu_σ_buf
        rw [← hw_split]
        exact hder
      · have hdrop_next : z'_next.letters.drop used_next = extra ++ tail_prev' := by
          rw [hletters_next, List.drop_append_of_le_length hused_le_extra]
        have hdrop_prev : tail_prev.map Prod.fst =
            (z'_prev.letters.drop used_prev).map Prod.fst := rfl
        have hq_prev' : st_prev.q =
            A.eval ((z'_prev.letters.drop used_prev).map Prod.fst).reverse := by
          simpa [used_prev, hxlen_prev] using hq_prev
        dsimp only [st']
        rw [hdrop_next, List.map_append, List.reverse_append, DFA.eval, DFA.evalFrom_of_append]
        congr 1
        change A.eval (tail_prev'.map Prod.fst).reverse = st_prev.q
        rw [hq_prev', ← hdrop_prev, ← hfst_σ]
  obtain ⟨st, hev, hbuf, hq⟩ := inv s.reverse [] (by simp)
  have hx0 : ([] : List α).reverse.length = 0 := rfl
  have htc : (splitAtCut ([] : List α).reverse.length τ).2 = [] := splitAtCut_zero_snd τ
  have hused0 : trackCut ([] : List α).reverse.length
      (splitAtCut ([] : List α).reverse.length τ).2 = 0 := by
    rw [htc]; rfl
  have hz0 : (applySteps (MarkedWord.ofWord s.reverse.reverse)
      (splitAtCut ([] : List α).reverse.length τ).1).letters =
      (applySteps (MarkedWord.ofWord s) τ).letters := by
    have hsplit0 : (splitAtCut 0 τ).1 = τ := by
      have hrec := splitAtCut_recombine 0 τ
      rw [splitAtCut_zero_snd, List.append_nil] at hrec
      simpa using hrec.symm
    simp [hsplit0]
  have hst_buf : st.buf = [] := by
    rw [hused0] at hbuf
    have h1 : (toMarked st.buf).length = 0 := by rw [hbuf]; simp
    simpa [List.length_eq_zero_iff] using h1
  have hst_q : st.q ∈ A.accept := by
    rw [hq, hused0, List.drop_zero, hz0, letters_fst_applySteps hmτ_w]
    exact ht
  exact ⟨st, ⟨hst_buf, hst_q⟩, hev⟩

/-- **Bottom-up semi-Thue systems preserve regularity under inverse rewriting.** Let $R$ be a list
of rules over a finite alphabet $\alpha$ that is bottom-up, that is, $\mathrm{BU}(k)$ for some
$k \ge 1$, and let $L$ be a regular language over $\alpha$. Then the set of ancestors of $L$,
$\{s \mid \exists t \in L,\ s \to_R^* t\}$, is a regular language.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 4 (preservation of recognizability), Theorem 4.2 and Corollary 4.20,
with Section 2 (words viewed as terms). -/
public theorem IsBottomUp.isRegular_ancestors {α : Type*} [Finite α]
    {R : List (Rule α)} (hR : IsBottomUp R) {L : Language α} (hL : L.IsRegular) :
    Language.IsRegular {s | ∃ t ∈ L, Derives R s t} := by
  obtain ⟨k, hk⟩ := hR
  rw [isBU_iff_isBUMinus] at hk
  obtain ⟨Q, hQ, A, hA⟩ := hL.reverse
  let T : Language α := {s | ∃ t ∈ L, Derives R s t}
  let N := ancestorsNFA k R A
  have hN : N.accepts = T.reverse := by
    ext w
    constructor
    · intro hw
      obtain ⟨t, htA, hder⟩ := ancestorsNFA_sound k R A hw
      have htL : t ∈ L := by
        rw [hA] at htA
        simpa [Language.mem_reverse] using htA
      exact ⟨t, htL, hder⟩
    · rintro ⟨t, htL, hder⟩
      have htA : t.reverse ∈ A.accepts := by
        rw [hA]
        simpa [Language.mem_reverse] using htL
      have hacc := ancestorsNFA_complete k R A hk htA hder
      simpa using hacc
  have hrev_reg : T.reverse.IsRegular :=
    Language.isRegular_iff.mpr ⟨Set (AncState α Q k (k * maxLhs R)), Fintype.ofFinite _,
      N.toDFA, by simp [hN]⟩
  have hrev_rev : T.reverse.reverse = T := by
    ext w
    simp
  change T.IsRegular
  exact hrev_rev ▸ hrev_reg.reverse

end Regularity

end Cslib.Decidability.Rewriting
