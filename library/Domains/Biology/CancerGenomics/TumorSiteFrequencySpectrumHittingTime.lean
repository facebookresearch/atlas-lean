/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TumorBirthDeathMutations
public import Domains.Biology.CancerGenomics.TumorFixedSizeHarmonic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The expected fixed-size site frequency spectrum of a birth–death tumour

For the birth–death tumour with neutral mutations of
`Domains.Biology.CancerGenomics.TumorBirthDeathMutations`, conditioned on reaching `N` cells, this
file proves the formula of Gunnarsson, Leder and Foo for the expected number of mutations carried by
exactly `j` cells at the time the tumour first has `N` cells
(`lintegral_siteFrequencySpectrum_hittingTime`). The right side is
`(w / q₀) · fixedSizeSpectrum N p₀ j`, a sum over solutions of the harmonic system of
`Domains.Biology.CancerGenomics.TumorFixedSizeHarmonic`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, "Exact site frequency spectra of neutrally evolving
tumors: a transition between power laws reveals a signature of cell viability", Theoretical
Population Biology 142 (2021), 67–90; arXiv:2102.11959v2, Proposition 2(2), eqs. (22)–(23), and
Appendix B, eqs. (49)–(52).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal
open Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
open Domains.Biology.CancerGenomics.BirthDeathTumourTree (Cell CellNoise Noise lifetime Divides
  newMutations IsBorn birthTime BornBy IsAlive IsDescendant lifetime_nonneg)

namespace WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted

/-! ### Descendants -/

private lemma desc_refl (c : Cell) : IsDescendant c c := ⟨rfl, List.suffix_rfl⟩

private lemma desc_trans {a b c : Cell} (h₁ : IsDescendant a b) (h₂ : IsDescendant b c) :
    IsDescendant a c := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

private lemma desc_antisymm {a b : Cell} (h₁ : IsDescendant a b) (h₂ : IsDescendant b a) :
    a = b := Prod.ext h₂.1 (h₁.2.eq_of_length_le h₂.2.length_le)

private lemma desc_total {a b c : Cell} (h₁ : IsDescendant a c) (h₂ : IsDescendant b c) :
    IsDescendant a b ∨ IsDescendant b a :=
  (List.suffix_or_suffix_of_suffix h₁.2 h₂.2).imp (fun h ↦ ⟨h₂.1.symm.trans h₁.1, h⟩)
    fun h ↦ ⟨h₁.1.symm.trans h₂.1, h⟩

private lemma desc_cons {c : Cell} {k : ℕ} {x : Bool} {p : List Bool} :
    IsDescendant c (k, x :: p) ↔ c = (k, x :: p) ∨ IsDescendant c (k, p) := by
  obtain ⟨i, r⟩ := c
  simp only [IsDescendant, List.suffix_cons_iff, Prod.mk.injEq, eq_comm (a := k), and_or_left]

private lemma desc_daughter (i : Cell) (x : Bool) : IsDescendant i (i.1, x :: i.2) :=
  desc_cons.2 (Or.inr (desc_refl i))

private lemma not_daughter_desc (i : Cell) (x : Bool) : ¬ IsDescendant (i.1, x :: i.2) i :=
  fun h ↦ by simpa using h.2.length_le

private lemma daughter_ne (i : Cell) (x : Bool) : (i.1, x :: i.2) ≠ i := fun h ↦
  not_daughter_desc i x (by rw [h]; exact desc_refl i)

/-- No cell of `A` descends from another one. -/
private def Unrelated (A : Finset Cell) : Prop := ∀ a ∈ A, ∀ a' ∈ A, IsDescendant a a' → a = a'

/-- The cells of `A`, with `i` replaced by its two daughters. -/
private def divide (i : Cell) (A : Finset Cell) : Finset Cell :=
  insert (i.1, false :: i.2) (insert (i.1, true :: i.2) (A.erase i))

private lemma mem_divide {i c : Cell} {A : Finset Cell} :
    c ∈ divide i A ↔ (∃ x : Bool, c = (i.1, x :: i.2)) ∨ c ∈ A.erase i := by
  simp only [divide, Finset.mem_insert, Bool.exists_bool, or_assoc]

private lemma Unrelated.erase {A : Finset Cell} (hA : Unrelated A) (i : Cell) :
    Unrelated (A.erase i) :=
  fun a ha a' ha' h ↦ hA a (Finset.mem_of_mem_erase ha) a' (Finset.mem_of_mem_erase ha') h

private lemma Unrelated.not_desc {A : Finset Cell} (hA : Unrelated A) {i a c : Cell} (hi : i ∈ A)
    (ha : a ∈ A.erase i) (h : IsDescendant i c) : ¬ IsDescendant a c := fun h' ↦ by
  rw [Finset.mem_erase] at ha
  rcases desc_total h h' with h₁ | h₁
  · exact ha.1 (hA i hi a ha.2 h₁).symm
  · exact ha.1 (hA a ha.2 i hi h₁)

private lemma Unrelated.divide {A : Finset Cell} (hA : Unrelated A) {i : Cell} (hi : i ∈ A) :
    Unrelated (divide i A) := by
  intro a ha a' ha' h
  rw [mem_divide] at ha ha'
  rcases ha with ⟨x, rfl⟩ | ha <;> rcases ha' with ⟨y, rfl⟩ | ha'
  · exact (desc_cons.1 h).resolve_right (not_daughter_desc i x)
  · exact absurd (desc_refl a') (hA.not_desc hi ha' (desc_trans (desc_daughter i x) h))
  · exact absurd h (hA.not_desc hi ha (desc_daughter i y))
  · exact hA.erase i a ha a' ha' h

private lemma sum_divide {M : Type*} [AddCommMonoid M] {A : Finset Cell} (hA : Unrelated A)
    {i : Cell} (hi : i ∈ A) (f : Cell → M) :
    ∑ a ∈ divide i A, f a =
      f (i.1, false :: i.2) + (f (i.1, true :: i.2) + ∑ a ∈ A.erase i, f a) := by
  have h (x : Bool) : (i.1, x :: i.2) ∉ A.erase i := fun h ↦
    daughter_ne i x (hA i hi _ (Finset.mem_of_mem_erase h) (desc_daughter i x)).symm
  rw [divide, Finset.sum_insert (by simp [h]), Finset.sum_insert (h true)]

private lemma card_divide {A : Finset Cell} (hA : Unrelated A) {i : Cell} (hi : i ∈ A) :
    (divide i A).card = A.card + 1 := by
  rw [Finset.card_eq_sum_ones, sum_divide hA hi, ← Finset.card_eq_sum_ones,
    ← Finset.card_erase_add_one hi]
  ring

/-! ### The tumour started from a finite set of cells

`BornFrom`, `birthFrom` and `aliveFrom` are the birth, the birth time and the living cells of the
tumour whose cells at time `0` are those of `A`, all newborn. -/

/-- The cell `(i, p)` is born in the tumour started from `A`. -/
private def BornFrom (b d : ℝ) (A : Finset Cell) (ω : Noise) (i : ℕ) : List Bool → Prop
  | [] => (i, []) ∈ A
  | x :: p => (i, x :: p) ∈ A ∨ (BornFrom b d A ω i p ∧ Divides b d ω (i, p))

/-- The birth time of `(i, p)` in the tumour started from `A`. -/
private noncomputable def birthFrom (b d : ℝ) (A : Finset Cell) (ω : Noise) (i : ℕ) :
    List Bool → ℝ
  | [] => 0
  | x :: p => if (i, x :: p) ∈ A then 0 else birthFrom b d A ω i p + lifetime b d ω (i, p)

/-- The cells alive at time `t` in the tumour started from `A`. -/
private def aliveFrom (b d : ℝ) (A : Finset Cell) (ω : Noise) (t : ℝ) : Set Cell :=
  {c | BornFrom b d A ω c.1 c.2 ∧ birthFrom b d A ω c.1 c.2 ≤ t ∧
    t < birthFrom b d A ω c.1 c.2 + lifetime b d ω c}

variable {b d : ℝ}

private lemma bornFrom_of_mem {A : Finset Cell} {ω : Noise} {k : ℕ} {p : List Bool}
    (h : (k, p) ∈ A) : BornFrom b d A ω k p := by
  cases p with
  | nil => exact h
  | cons x p => exact Or.inl h

private lemma birthFrom_of_mem {A : Finset Cell} {ω : Noise} {k : ℕ} {p : List Bool}
    (h : (k, p) ∈ A) : birthFrom b d A ω k p = 0 := by
  cases p with
  | nil => rfl
  | cons x p => simp [birthFrom, h]

private lemma BornFrom.exists_desc {A : Finset Cell} {ω : Noise} {k : ℕ} :
    ∀ {p : List Bool}, BornFrom b d A ω k p → ∃ a ∈ A, IsDescendant a (k, p)
  | [], h => ⟨_, h, desc_refl _⟩
  | _ :: _, Or.inl h => ⟨_, h, desc_refl _⟩
  | _ :: _, Or.inr h => by
      obtain ⟨a, ha, h'⟩ := h.1.exists_desc
      exact ⟨a, ha, desc_cons.2 (Or.inr h')⟩

/-- Started from the founder `(0, [])` this is the tumour with one founder. -/
private lemma aliveFrom_founder (ω : Noise) (t : ℝ) :
    aliveFrom b d {(0, [])} ω t = {c | IsAlive 1 b d ω t c} := by
  have hB : ∀ (k : ℕ) (p : List Bool), BornFrom b d {(0, [])} ω k p ↔ IsBorn 1 b d ω k p := by
    intro k p
    induction p with
    | nil => simp [BornFrom, IsBorn]
    | cons x p ih => simp [BornFrom, IsBorn, ih]
  have hb : ∀ (k : ℕ) (p : List Bool), birthFrom b d {(0, [])} ω k p = birthTime b d ω k p := by
    intro k p
    induction p with
    | nil => rfl
    | cons x p ih => simp [birthFrom, birthTime, ih]
  ext c
  simp only [aliveFrom, Set.mem_ofPred_eq, IsAlive, BornBy, hB, hb, and_assoc]

/-- The tumour started from `A` only uses the first two coordinates of the noise of the cells that
descend from `A`. -/
private lemma aliveFrom_congr {A : Finset Cell} {ω ω' : Noise}
    (h : ∀ c, (∃ a ∈ A, IsDescendant a c) → (ω c).1 = (ω' c).1 ∧ (ω c).2.1 = (ω' c).2.1) (t : ℝ) :
    aliveFrom b d A ω t = aliveFrom b d A ω' t := by
  have hl : ∀ {k : ℕ} {p : List Bool}, BornFrom b d A ω k p →
      lifetime b d ω (k, p) = lifetime b d ω' (k, p) := fun hB ↦ by
    simp only [lifetime, (h _ hB.exists_desc).1]
  have hv : ∀ {k : ℕ} {p : List Bool}, BornFrom b d A ω k p →
      (Divides b d ω (k, p) ↔ Divides b d ω' (k, p)) := fun hB ↦ by
    simp only [Divides, (h _ hB.exists_desc).2]
  have key : ∀ (k : ℕ) (p : List Bool), (BornFrom b d A ω k p ↔ BornFrom b d A ω' k p) ∧
      (BornFrom b d A ω k p → birthFrom b d A ω k p = birthFrom b d A ω' k p) := by
    intro k p
    induction p with
    | nil => exact ⟨Iff.rfl, fun _ ↦ rfl⟩
    | cons x p ih =>
      by_cases hc : (k, x :: p) ∈ A
      · exact ⟨iff_of_true (Or.inl hc) (Or.inl hc),
          fun _ ↦ by rw [birthFrom_of_mem hc, birthFrom_of_mem hc]⟩
      · simp only [BornFrom, birthFrom, hc, false_or, ite_false, ← ih.1]
        exact ⟨and_congr_right hv, fun hB ↦ by rw [ih.2 hB.1, hl hB.1]⟩
  ext c
  simp only [aliveFrom, Set.mem_ofPred_eq, ← (key c.1 c.2).1]
  refine and_congr_right fun hB ↦ ?_
  rw [(key c.1 c.2).2 hB, hl hB]

/-- As long as no cell of `A` has reached its lifetime, the living cells are those of `A`. -/
private lemma aliveFrom_of_lt (hbd : 0 < b + d) {A : Finset Cell} {ω : Noise} {T : ℝ}
    (hT : ∀ a ∈ A, T ≤ lifetime b d ω a) {t : ℝ} (ht : 0 ≤ t) (htT : t < T) :
    aliveFrom b d A ω t = A := by
  have key : ∀ (k : ℕ) (p : List Bool), BornFrom b d A ω k p →
      (k, p) ∈ A ∨ T ≤ birthFrom b d A ω k p := by
    intro k p
    induction p with
    | nil => exact fun h ↦ Or.inl h
    | cons x p ih =>
      intro h
      by_cases hc : (k, x :: p) ∈ A
      · exact Or.inl hc
      · have hl := lifetime_nonneg hbd ω (k, p)
        right
        simp only [birthFrom, hc, ite_false]
        rcases ih (h.resolve_left hc).1 with h₁ | h₁
        · rw [birthFrom_of_mem h₁, zero_add]
          exact hT _ h₁
        · linarith
  ext c
  constructor
  · rintro ⟨h1, h2, -⟩
    exact (key _ _ h1).resolve_right (by linarith)
  · intro h
    refine ⟨bornFrom_of_mem h, ?_, ?_⟩
    · rwa [birthFrom_of_mem h]
    · rw [birthFrom_of_mem h, zero_add]
      exact htT.trans_le (hT c h)

/-! ### Restarting the tumour at its first event -/

/-- `x ↦ x / u`, projected to the unit interval. -/
private noncomputable def rescale (u x : I) : I := Set.projIcc 0 1 zero_le_one ((x : ℝ) / u)

private lemma coe_rescale {u x : I} (h : x < u) : (rescale u x : ℝ) = x / u := by
  have hx : (x : ℝ) / u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg x.2.1 u.2.1, div_le_one_of_le₀ (le_of_lt h) u.2.1⟩
  rw [rescale, Set.projIcc_of_mem zero_le_one hx]

/-- The noise `ω` with the first coordinates at the indices in `s` divided by `u`. -/
private noncomputable def rescaleOn {ι Y : Type*} [DecidableEq ι] (s : Finset ι) (u : I)
    (ω : ι → I × Y) : ι → I × Y :=
  fun c ↦ if c ∈ s then (rescale u (ω c).1, (ω c).2) else ω c

/-- The clock coordinates of the cells of `A` other than `i` are positive and smaller than that of
`i`, so that `i` has the shortest lifetime. -/
private def EndsFirst (A : Finset Cell) (i : Cell) (ω : Noise) : Prop :=
  ∀ l ∈ A.erase i, 0 < (ω l).1 ∧ (ω l).1 < (ω i).1

private lemma lifetime_eq_add_rescaleOn {A : Finset Cell} {i : Cell} {ω : Noise}
    (hF : EndsFirst A i ω) {c : Cell} (h : c ∈ A.erase i) :
    lifetime b d ω c =
      lifetime b d ω i + lifetime b d (rescaleOn (A.erase i) (ω i).1 ω) c := by
  obtain ⟨h0, h1⟩ := hF c h
  have h0' : (0 : ℝ) < (ω c).1 := h0
  have h1' : (0 : ℝ) < (ω i).1 := h0'.trans h1
  simp only [lifetime, rescaleOn, h, ite_true, coe_rescale h1]
  rw [Real.log_div h0'.ne' h1'.ne']
  ring

private lemma EndsFirst.lifetime_le (hbd : 0 < b + d) {A : Finset Cell} {i : Cell} {ω : Noise}
    (hF : EndsFirst A i ω) {c : Cell} (hc : c ∈ A) : lifetime b d ω i ≤ lifetime b d ω c := by
  by_cases h : c = i
  · rw [h]
  · rw [lifetime_eq_add_rescaleOn hF (Finset.mem_erase.2 ⟨h, hc⟩)]
    linarith [lifetime_nonneg hbd (rescaleOn (A.erase i) (ω i).1 ω) c]

open Classical in
/-- The living cells of the tumour started from `A` once `i` has divided or died, before any other
event. -/
private noncomputable def afterEvent (b d : ℝ) (A : Finset Cell) (i : Cell) (ω : Noise) :
    Finset Cell :=
  if Divides b d ω i then divide i A else A.erase i

private lemma mem_afterEvent {A : Finset Cell} {i c : Cell} {ω : Noise} :
    c ∈ afterEvent b d A i ω ↔
      (Divides b d ω i ∧ ∃ x : Bool, c = (i.1, x :: i.2)) ∨ c ∈ A.erase i := by
  unfold afterEvent
  split_ifs with h
  · simp [mem_divide, h]
  · simp [h]

/-- When the cell `i` of `A` has the shortest lifetime, the tumour started from `A` is, from the end
of that lifetime on, the tumour started from `afterEvent b d A i ω` with rescaled clocks. -/
private lemma aliveFrom_add (hbd : 0 < b + d) {A : Finset Cell} (hA : Unrelated A) {i : Cell}
    (hi : i ∈ A) {ω : Noise} (hF : EndsFirst A i ω) {s : ℝ} (hs : 0 ≤ s) :
    aliveFrom b d A ω (lifetime b d ω i + s) =
      aliveFrom b d (afterEvent b d A i ω) (rescaleOn (A.erase i) (ω i).1 ω) s := by
  set T := lifetime b d ω i
  set A' := afterEvent b d A i ω
  set ω' := rescaleOn (A.erase i) (ω i).1 ω with hω'
  have hT : 0 ≤ T := lifetime_nonneg hbd ω i
  have hlife : ∀ c ∉ A.erase i, lifetime b d ω' c = lifetime b d ω c := fun c hc ↦ by
    simp only [lifetime, hω', rescaleOn, hc, ite_false]
  have hdiv : ∀ c, Divides b d ω' c ↔ Divides b d ω c := fun c ↦ by
    have : (ω' c).2 = (ω c).2 := by
      rw [hω', rescaleOn]
      split_ifs <;> rfl
    rw [Divides, Divides, this]
  have hmem : ∀ (k : ℕ) (p : List Bool), (k, p) ∈ A.erase i →
      (BornFrom b d A' ω' k p ↔ BornFrom b d A ω k p ∧ (k, p) ≠ i) ∧
      (BornFrom b d A' ω' k p → birthFrom b d A ω k p + lifetime b d ω (k, p) =
        T + (birthFrom b d A' ω' k p + lifetime b d ω' (k, p))) := by
    intro k p hce
    have hc' : (k, p) ∈ A' := mem_afterEvent.2 (Or.inr hce)
    obtain ⟨hne, hc⟩ := Finset.mem_erase.1 hce
    refine ⟨iff_of_true (bornFrom_of_mem hc') ⟨bornFrom_of_mem hc, hne⟩, fun _ ↦ ?_⟩
    rw [birthFrom_of_mem hc, birthFrom_of_mem hc', zero_add, zero_add]
    exact lifetime_eq_add_rescaleOn hF hce
  -- the cells born after the first event are the same but `i`, and they die `T` later
  have key : ∀ (k : ℕ) (p : List Bool),
      (BornFrom b d A' ω' k p ↔ BornFrom b d A ω k p ∧ (k, p) ≠ i) ∧
      (BornFrom b d A' ω' k p → birthFrom b d A ω k p + lifetime b d ω (k, p) =
        T + (birthFrom b d A' ω' k p + lifetime b d ω' (k, p))) := by
    intro k p
    induction p with
    | nil =>
      by_cases hce : (k, []) ∈ A.erase i
      · exact hmem k [] hce
      · have : ¬ BornFrom b d A' ω' k [] := fun h ↦
          (mem_afterEvent.1 h).elim (fun ⟨_, x, h⟩ ↦ by simp at h) hce
        exact ⟨iff_of_false this fun h ↦ hce (Finset.mem_erase.2 ⟨h.2, h.1⟩),
          fun h ↦ absurd h this⟩
    | cons x p ih =>
      by_cases hce : (k, x :: p) ∈ A.erase i
      · exact hmem k (x :: p) hce
      by_cases hci : (k, x :: p) = i
      · have : ¬ BornFrom b d A' ω' k (x :: p) := by
          rintro (h | ⟨h, -⟩)
          · rcases mem_afterEvent.1 h with ⟨-, y, h⟩ | h
            · exact daughter_ne i y (h.symm.trans hci)
            · exact hce h
          · obtain ⟨a, ha, h'⟩ := (ih.1.1 h).1.exists_desc
            rw [hA a ha i hi (hci ▸ desc_cons.2 (Or.inr h')), ← hci] at h'
            exact not_daughter_desc (k, p) x h'
        exact ⟨iff_of_false this fun h ↦ h.2 hci, fun h ↦ absurd h this⟩
      have hcA : (k, x :: p) ∉ A := fun h ↦ hce (Finset.mem_erase.2 ⟨hci, h⟩)
      by_cases hpi : (k, p) = i
      · have hnb : ¬ BornFrom b d A' ω' k p := fun h ↦ (ih.1.1 h).2 hpi
        have hmem' : (k, x :: p) ∈ A' ↔ Divides b d ω (k, p) := by
          rw [mem_afterEvent, or_iff_left hce, hpi, and_iff_left_iff_imp]
          exact fun _ ↦ ⟨x, by rw [← hpi]⟩
        refine ⟨?_, fun h ↦ ?_⟩
        · simp only [BornFrom, hcA, hmem', hnb, bornFrom_of_mem (hpi ▸ hi), hci, false_or,
            false_and, or_false, true_and, ne_eq, not_false_eq_true, and_true]
        · rw [birthFrom_of_mem (h.resolve_right fun h ↦ hnb h.1), hlife _ hce, birthFrom,
            ite_eq_right hcA, birthFrom_of_mem (hpi ▸ hi), hpi, zero_add, zero_add]
      · have hc' : (k, x :: p) ∉ A' := fun h ↦ (mem_afterEvent.1 h).elim (fun ⟨_, y, h⟩ ↦ by
          simp only [Prod.mk.injEq, List.cons.injEq] at h
          exact hpi (Prod.ext h.1 h.2.2)) hce
        refine ⟨?_, fun h ↦ ?_⟩
        · simp only [BornFrom, hcA, hc', hci, false_or, ih.1, hdiv, ne_eq, hpi,
            not_false_eq_true, and_true]
        · rw [birthFrom, birthFrom, ite_eq_right hcA, ite_eq_right hc', hlife _ hce,
            ih.2 (h.resolve_left hc').1, add_assoc]
  ext c
  obtain ⟨k1, k2⟩ := key c.1 c.2
  simp only [aliveFrom, Set.mem_ofPred_eq]
  by_cases hB : BornFrom b d A' ω' c.1 c.2
  · have h1 : birthFrom b d A ω c.1 c.2 + lifetime b d ω c =
        T + (birthFrom b d A' ω' c.1 c.2 + lifetime b d ω' c) := k2 hB
    refine and_congr (iff_of_true (k1.1 hB).1 hB)
      (and_congr ?_ (by rw [h1, add_lt_add_iff_left]))
    by_cases hce : c ∈ A.erase i
    · have hc : (c.1, c.2) ∈ A := Finset.mem_of_mem_erase hce
      have hc' : (c.1, c.2) ∈ A' := mem_afterEvent.2 (Or.inr hce)
      rw [birthFrom_of_mem hc, birthFrom_of_mem hc']
      exact iff_of_true (by positivity) hs
    · rw [hlife c hce] at h1
      constructor <;> intro h <;> linarith
  · refine iff_of_false (fun h ↦ hB (k1.2 ⟨h.1, fun hc ↦ ?_⟩)) fun h ↦ hB h.1
    obtain rfl : c = i := hc
    have h3 := h.2.2
    rw [birthFrom_of_mem (show (c.1, c.2) ∈ A from hi)] at h3
    linarith

/-! ### The first time of size `N` -/

/-- The times at which the tumour started from `A` has `N` cells. -/
private def sizeTimes (b d : ℝ) (N : ℕ) (A : Finset Cell) (ω : Noise) : Set ℝ :=
  {t | 0 ≤ t ∧ (aliveFrom b d A ω t).encard = N}

/-- The tumour started from `A` reaches `N` cells, and `Q` holds for its living cells at the infimum
of the times at which it has `N` cells. -/
private def atSize (b d : ℝ) (N : ℕ) (Q : Set Cell → Prop) (A : Finset Cell) : Set Noise :=
  {ω | (sizeTimes b d N A ω).Nonempty ∧ Q (aliveFrom b d A ω (sInf (sizeTimes b d N A ω)))}

variable {N : ℕ} {Q : Set Cell → Prop}

private lemma mem_atSize_congr {A : Finset Cell} {ω ω' : Noise}
    (h : ∀ c, (∃ a ∈ A, IsDescendant a c) → (ω c).1 = (ω' c).1 ∧ (ω c).2.1 = (ω' c).2.1) :
    ω ∈ atSize b d N Q A ↔ ω' ∈ atSize b d N Q A := by
  simp only [atSize, sizeTimes, Set.mem_ofPred_eq, aliveFrom_congr h]

private lemma mem_atSize_iff_afterEvent (hbd : 0 < b + d) {A : Finset Cell} (hA : Unrelated A)
    (hN : A.card ≠ N) {i : Cell} (hi : i ∈ A) {ω : Noise} (hF : EndsFirst A i ω) :
    ω ∈ atSize b d N Q A ↔
      rescaleOn (A.erase i) (ω i).1 ω ∈ atSize b d N Q (afterEvent b d A i ω) := by
  set T := lifetime b d ω i with hT
  set A' := afterEvent b d A i ω
  set ω' := rescaleOn (A.erase i) (ω i).1 ω
  have hT0 : 0 ≤ T := lifetime_nonneg hbd ω i
  have himg : sizeTimes b d N A ω = (fun s ↦ T + s) '' sizeTimes b d N A' ω' := by
    ext t
    constructor
    · rintro ⟨h0, h1⟩
      rcases lt_or_ge t T with h | h
      · rw [aliveFrom_of_lt hbd (fun a ha ↦ hF.lifetime_le hbd ha) h0 h,
          Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at h1
        exact absurd h1 hN
      · refine ⟨t - T, ⟨sub_nonneg.2 h, ?_⟩, by ring⟩
        rwa [← aliveFrom_add hbd hA hi hF (sub_nonneg.2 h), ← hT, add_sub_cancel]
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
      exact ⟨by positivity, by rwa [aliveFrom_add hbd hA hi hF h0]⟩
  simp only [atSize, Set.mem_ofPred_eq, himg, Set.image_nonempty]
  refine and_congr_right fun hne ↦ ?_
  have hinf : sInf ((fun s ↦ T + s) '' sizeTimes b d N A' ω') =
      T + sInf (sizeTimes b d N A' ω') :=
    ((OrderIso.addLeft T).map_csInf' hne ⟨0, fun s hs ↦ hs.1⟩).symm
  rw [hinf, aliveFrom_add hbd hA hi hF (le_csInf hne fun s hs ↦ hs.1)]

private lemma mem_atSize_of_card_eq (hbd : 0 < b + d) {A : Finset Cell} (hne : A.Nonempty)
    (hN : A.card = N) {ω : Noise} (hω : ∀ a ∈ A, 0 < lifetime b d ω a) :
    ω ∈ atSize b d N Q A ↔ Q A := by
  obtain ⟨i, hi, hmin⟩ := A.exists_min_image (lifetime b d ω) hne
  have h0 : aliveFrom b d A ω 0 = A := aliveFrom_of_lt hbd hmin le_rfl (hω i hi)
  have h1 : (0 : ℝ) ∈ sizeTimes b d N A ω :=
    ⟨le_rfl, by rw [h0, Set.encard_coe_eq_coe_finsetCard, hN]⟩
  have h2 : sInf (sizeTimes b d N A ω) = 0 :=
    le_antisymm (csInf_le ⟨0, fun s hs ↦ hs.1⟩ h1) (le_csInf ⟨0, h1⟩ fun s hs ↦ hs.1)
  simp only [atSize, Set.mem_ofPred_eq, h2, h0]
  exact and_iff_right ⟨0, h1⟩

private lemma atSize_empty (hN : 1 ≤ N) : atSize b d N Q ∅ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ ?_
  obtain ⟨t, -, ht⟩ := hω.1
  have h0 : aliveFrom b d ∅ ω t = ∅ := Set.eq_empty_iff_forall_notMem.2 fun c hc ↦ by
    simpa using hc.1.exists_desc
  rw [h0, Set.encard_empty] at ht
  have : 0 = N := by exact_mod_cast ht
  omega

/-! ### Redrawing and rescaling the noise -/

section Redraw

variable {ι X : Type*} [DecidableEq ι] [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- Redrawing one coordinate of a family of independent copies keeps its law. -/
private lemma measurePreserving_update (c : ι) :
    MeasurePreserving (fun z : (ι → X) × X ↦ Function.update z.1 c z.2)
      ((Measure.infinitePi fun _ : ι ↦ ν).prod ν) (Measure.infinitePi fun _ : ι ↦ ν) := by
  have hm : Measurable fun z : (ι → X) × X ↦ Function.update z.1 c z.2 := by
    refine measurable_pi_iff.2 fun a ↦ ?_
    by_cases h : a = c
    · subst h
      simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun _ _ ↦ ht _)]
  have hpre : (fun z : (ι → X) × X ↦ Function.update z.1 c z.2) ⁻¹' (s : Set ι).pi t =
      ((s.erase c : Finset ι) : Set ι).pi t ×ˢ (if c ∈ s then t c else Set.univ) := by
    ext ⟨ω, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun a ha ↦ by simpa [ha.1] using h a ha.2, ?_⟩
      split_ifs with hc
      · simpa using h c hc
      · trivial
    · rintro ⟨h1, h2⟩ a ha
      by_cases hac : a = c
      · subst hac
        simpa [ha] using h2
      · simpa [hac] using h1 a ⟨hac, ha⟩
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun a _ ↦ ht a]
  split_ifs with hc
  · rw [mul_comm, Finset.mul_prod_erase s (fun a ↦ ν (t a)) hc]
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hc]

private lemma lintegral_update (c : ι) {f : (ι → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(Measure.infinitePi fun _ : ι ↦ ν) =
      ∫⁻ ω, ∫⁻ x, f (Function.update ω c x) ∂ν ∂(Measure.infinitePi fun _ : ι ↦ ν) := by
  have h := measurePreserving_update ν c
  rw [← h.lintegral_comp hf]
  exact lintegral_prod _ (hf.comp h.measurable).aemeasurable

end Redraw

private lemma measurable_uncurry_rescale : Measurable (Function.uncurry rescale) :=
  continuous_projIcc.measurable.comp
    ((measurable_subtype_coe.comp measurable_snd).div (measurable_subtype_coe.comp measurable_fst))

/-- A uniform coordinate conditioned to lie in `(0, u)` is uniform after division by `u`. -/
private lemma map_rescale (u : I) :
    ((volume : Measure I).restrict {x | 0 < x ∧ x < u}).map (rescale u) =
      ENNReal.ofReal u • (volume : Measure I) := by
  have hm : Measurable (rescale u) := measurable_uncurry_rescale.of_uncurry_left
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic),
    smul_apply, unitInterval.volume_Iic, smul_eq_mul, ← ENNReal.ofReal_mul u.2.1]
  have hsub1 : Set.Ioo 0 (u * a) ⊆ rescale u ⁻¹' Set.Iic a ∩ {x | 0 < x ∧ x < u} := by
    rintro x ⟨h0, h1⟩
    have hu : x < u := h1.trans_le unitInterval.mul_le_left
    have h0' : (0 : ℝ) < x := h0
    have h1' : (x : ℝ) < u * a := h1
    refine ⟨?_, h0, hu⟩
    change (rescale u x : ℝ) ≤ a
    rw [coe_rescale hu, div_le_iff₀ (h0'.trans hu), mul_comm]
    exact h1'.le
  have hsub2 : rescale u ⁻¹' Set.Iic a ∩ {x | 0 < x ∧ x < u} ⊆ Set.Iic (u * a) := by
    rintro x ⟨h, h0, hu⟩
    have h0' : (0 : ℝ) < x := h0
    have h' : (rescale u x : ℝ) ≤ a := h
    rw [coe_rescale hu, div_le_iff₀ (h0'.trans hu), mul_comm] at h'
    exact h'
  refine le_antisymm ((measure_mono hsub2).trans_eq ?_) (Eq.trans_le ?_ (measure_mono hsub1))
  · rw [unitInterval.volume_Iic]
    rfl
  · rw [unitInterval.volume_Ioo]
    simp

private lemma lintegral_pow_unitInterval (n : ℕ) :
    ∫⁻ x : I, ENNReal.ofReal x ^ n = ((n : ℝ≥0∞) + 1)⁻¹ := by
  have h1 : ∫⁻ x : I, ENNReal.ofReal x ^ n =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (x ^ n) := by
    rw [← lintegral_subtype_comap measurableSet_Icc]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_pow x.2.1 n).symm
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ n) (Set.Icc 0 1) :=
    (continuous_pow n).continuousOn.integrableOn_Icc
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  · rw [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact pow_nonneg hx.1 n

section Rescale

variable {ι Y : Type*} [DecidableEq ι] [MeasurableSpace Y] (κ : Measure Y) [IsProbabilityMeasure κ]

private lemma lintegral_rescale (u : I) {f : I × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in {x | 0 < x.1 ∧ x.1 < u}, f (rescale u x.1, x.2) ∂((volume : Measure I).prod κ) =
      ENNReal.ofReal u * ∫⁻ x, f x ∂((volume : Measure I).prod κ) := by
  have hm : Measurable (rescale u) := measurable_uncurry_rescale.of_uncurry_left
  have hS : {x : I × Y | 0 < x.1 ∧ x.1 < u} = {x | 0 < x ∧ x < u} ×ˢ Set.univ := by
    ext x
    simp
  have hmap : (((volume : Measure I).prod κ).restrict ({x | 0 < x ∧ x < u} ×ˢ Set.univ)).map
      (Prod.map (rescale u) id) = ENNReal.ofReal u • (volume : Measure I).prod κ := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.map_prod_map _ _ hm measurable_id,
      map_rescale, Measure.map_id, Measure.prod_smul_left]
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap, lintegral_map hf (hm.prodMap measurable_id),
    hS]
  rfl

private lemma measurable_uncurry_rescaleOn (s : Finset ι) :
    Measurable (Function.uncurry (rescaleOn (Y := Y) s)) := by
  refine measurable_pi_iff.2 fun c ↦ ?_
  have hc : Measurable fun z : I × (ι → I × Y) ↦ z.2 c := by fun_prop
  simp only [Function.uncurry, rescaleOn]
  split_ifs
  · exact (measurable_uncurry_rescale.comp (measurable_fst.prodMk hc.fst)).prodMk hc.snd
  · exact hc

omit [DecidableEq ι] in
private lemma measurableSet_clocks (s : Finset ι) :
    MeasurableSet {z : I × (ι → I × Y) | ∀ l ∈ s, 0 < (z.2 l).1 ∧ (z.2 l).1 < z.1} := by
  rw [show {z : I × (ι → I × Y) | ∀ l ∈ s, 0 < (z.2 l).1 ∧ (z.2 l).1 < z.1} =
    ⋂ l ∈ s, {z | 0 < (z.2 l).1 ∧ (z.2 l).1 < z.1} by ext z; simp]
  refine s.measurableSet_biInter fun l _ ↦ ?_
  have h1 : Measurable fun z : I × (ι → I × Y) ↦ (z.2 l).1 := by fun_prop
  exact (measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 measurable_fst)

omit [DecidableEq ι] in
private lemma measurableSet_first (s : Finset ι) (i : ι) {W : Set Y} (hW : MeasurableSet W) :
    MeasurableSet
      {ω : ι → I × Y | (∀ l ∈ s, 0 < (ω l).1 ∧ (ω l).1 < (ω i).1) ∧ (ω i).2 ∈ W} := by
  have h1 : Measurable fun ω : ι → I × Y ↦ ((ω i).1, ω) := by fun_prop
  exact ((measurableSet_clocks s).preimage h1).inter
    (hW.preimage (measurable_snd.comp (measurable_pi_apply i)))

/-- The law of independent copies, indexed by `ι`, of a uniform clock coordinate and a mark of law
`κ`. -/
private noncomputable abbrev law (ι : Type*) : Measure (ι → I × Y) :=
  Measure.infinitePi fun _ : ι ↦ (volume : Measure I).prod κ

private lemma lintegral_rescaleOn (s : Finset ι) (u : I) :
    ∀ {g : (ι → I × Y) → ℝ≥0∞}, Measurable g →
      ∫⁻ ω in {ω | ∀ l ∈ s, 0 < (ω l).1 ∧ (ω l).1 < u}, g (rescaleOn s u ω) ∂(law κ ι) =
        ENNReal.ofReal u ^ s.card * ∫⁻ ω, g ω ∂(law κ ι) := by
  classical
  have hS : ∀ s : Finset ι, MeasurableSet
      {ω : ι → I × Y | ∀ l ∈ s, 0 < (ω l).1 ∧ (ω l).1 < u} := fun s ↦
    (measurableSet_clocks s).preimage (measurable_const.prodMk measurable_id)
  induction s using Finset.induction_on with
  | empty =>
    intro g _
    have : ∀ ω : ι → I × Y, rescaleOn ∅ u ω = ω := fun ω ↦ by
      funext c
      simp [rescaleOn]
    simp [this]
  | insert l s hl ih =>
    intro g hg
    have hupd := (measurePreserving_update ((volume : Measure I).prod κ) l).measurable
    set S : Set (ι → I × Y) := {ω | 0 < (ω l).1 ∧ (ω l).1 < u} with hSdef
    set G : (ι → I × Y) → ℝ≥0∞ := S.indicator fun ω ↦
      g (Function.update ω l (rescale u (ω l).1, (ω l).2)) with hGdef
    have hl0 : Measurable fun ω : ι → I × Y ↦ ω l := measurable_pi_apply l
    have hup : Measurable fun ω : ι → I × Y ↦
        Function.update ω l (rescale u (ω l).1, (ω l).2) :=
      hupd.comp (measurable_id.prodMk
        ((measurable_uncurry_rescale.of_uncurry_left.comp hl0.fst).prodMk hl0.snd))
    have hG : Measurable G := (hg.comp hup).indicator
      ((measurableSet_lt measurable_const hl0.fst).inter
        (measurableSet_lt hl0.fst measurable_const))
    have hint : ∫⁻ ω, G ω ∂(law κ ι) = ENNReal.ofReal u * ∫⁻ ω, g ω ∂(law κ ι) := by
      rw [lintegral_update _ l hG, lintegral_update _ l hg, ← lintegral_const_mul]
      · refine lintegral_congr fun ω ↦ ?_
        rw [← lintegral_rescale κ u, ← lintegral_indicator]
        · refine lintegral_congr fun x ↦ ?_
          simp only [hGdef, hSdef, Set.indicator_apply, Set.mem_ofPred_eq, Function.update_self,
            Function.update_idem]
        · exact measurableSet_Ioo.preimage measurable_fst
        · exact hg.comp (hupd.comp (measurable_const.prodMk measurable_id))
      · exact (hg.comp hupd).lintegral_prod_right'
    rw [Finset.card_insert_of_notMem hl, pow_succ, mul_assoc, ← hint, ← ih hG,
      ← lintegral_indicator (hS _), ← lintegral_indicator (hS _)]
    refine lintegral_congr fun ω ↦ ?_
    have h1 : rescaleOn s u ω l = ω l := by simp [rescaleOn, hl]
    have h2 : Function.update (rescaleOn s u ω) l (rescale u (ω l).1, (ω l).2) =
        rescaleOn (insert l s) u ω := by
      funext c
      by_cases hc : c = l
      · subst hc
        simp [rescaleOn]
      · simp [rescaleOn, hc]
    simp only [hGdef, hSdef, Set.indicator_apply, Set.mem_ofPred_eq, h1, h2,
      Finset.forall_mem_insert]
    by_cases h3 : 0 < (ω l).1 ∧ (ω l).1 < u <;> simp [h3]

/-- When the clock coordinate at `i` is larger than those in `s`, these are independent uniform
coordinates after division by it. -/
private lemma lintegral_first (s : Finset ι) {i : ι} (hi : i ∉ s) {W : Set Y}
    (hW : MeasurableSet W) {g : (ι → I × Y) → ℝ≥0∞} (hg : Measurable g)
    (hgi : ∀ ω x, g (Function.update ω i x) = g ω) :
    ∫⁻ ω in {ω | (∀ l ∈ s, 0 < (ω l).1 ∧ (ω l).1 < (ω i).1) ∧ (ω i).2 ∈ W},
        g (rescaleOn s (ω i).1 ω) ∂(law κ ι) =
      ((s.card : ℝ≥0∞) + 1)⁻¹ * κ W * ∫⁻ ω, g ω ∂(law κ ι) := by
  classical
  have hm : Measurable fun z : (I × Y) × (ι → I × Y) ↦ (z.1.1, z.2) := by fun_prop
  have hS := ((measurableSet_clocks (Y := Y) s).preimage hm).inter
    (hW.preimage (measurable_snd.comp measurable_fst))
  set S : Set ((I × Y) × (ι → I × Y)) :=
    {z | (∀ l ∈ s, 0 < (z.2 l).1 ∧ (z.2 l).1 < z.1.1) ∧ z.1.2 ∈ W} with hSdef
  set H : (I × Y) × (ι → I × Y) → ℝ≥0∞ :=
    S.indicator fun z ↦ g (rescaleOn s z.1.1 z.2) with hHdef
  have hH : Measurable H :=
    (hg.comp ((measurable_uncurry_rescaleOn s).comp hm)).indicator hS
  have hup : ∀ (ω : ι → I × Y) (x : I × Y),
      H (Function.update ω i x i, Function.update ω i x) = H (x, ω) := by
    intro ω x
    have h1 : ∀ l ∈ s, Function.update ω i x l = ω l := fun l hl ↦
      Function.update_of_ne (fun h : l = i ↦ hi (h ▸ hl)) _ _
    have h2 : rescaleOn s x.1 (Function.update ω i x) =
        Function.update (rescaleOn s x.1 ω) i x := by
      funext c
      by_cases hc : c = i
      · subst hc
        simp [rescaleOn, hi]
      · simp [rescaleOn, hc]
    have h3 : (∀ l ∈ s, 0 < (Function.update ω i x l).1 ∧ (Function.update ω i x l).1 < x.1) ↔
        ∀ l ∈ s, 0 < (ω l).1 ∧ (ω l).1 < x.1 :=
      forall₂_congr fun l hl ↦ by rw [h1 l hl]
    simp only [hHdef, hSdef, Set.indicator_apply, Set.mem_ofPred_eq, Function.update_self, h2, hgi,
      h3]
  have hd : Measurable fun ω : ι → I × Y ↦ (ω i, ω) :=
    (measurable_pi_apply i).prodMk measurable_id
  rw [← lintegral_indicator (measurableSet_first s i hW)]
  calc ∫⁻ ω, H (ω i, ω) ∂(law κ ι)
      = ∫⁻ ω, ∫⁻ x, H (x, ω) ∂((volume : Measure I).prod κ) ∂(law κ ι) :=
        (lintegral_update _ i (hH.comp hd)).trans
          (lintegral_congr fun ω ↦ lintegral_congr fun x ↦ hup ω x)
    _ = ∫⁻ x, ∫⁻ ω, H (x, ω) ∂(law κ ι) ∂((volume : Measure I).prod κ) :=
        lintegral_lintegral_swap (hH.comp measurable_swap).aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal x.1 ^ s.card * W.indicator (fun _ ↦ ∫⁻ ω, g ω ∂(law κ ι)) x.2
          ∂((volume : Measure I).prod κ) := by
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x.2 ∈ W
        · rw [Set.indicator_of_mem hx, ← lintegral_rescaleOn κ s x.1 hg, ← lintegral_indicator]
          · refine lintegral_congr fun ω ↦ ?_
            simp only [hHdef, hSdef, Set.indicator_apply, Set.mem_ofPred_eq, hx, and_true]
          · exact (measurableSet_clocks s).preimage (measurable_const.prodMk measurable_id)
        · simp [hHdef, hSdef, hx]
    _ = _ := by
        rw [lintegral_prod_mul (f := fun x : I ↦ ENNReal.ofReal x ^ s.card)
          (g := W.indicator fun _ ↦ ∫⁻ ω, g ω ∂(law κ ι)), lintegral_pow_unitInterval,
          lintegral_indicator hW, setLIntegral_const]
        · ring
        · exact (by fun_prop : Measurable fun x : I ↦ ENNReal.ofReal x ^ s.card).aemeasurable
        · exact (measurable_const.indicator hW).aemeasurable

/-- The set version of `lintegral_first` as an inequality, for sets that need not be measurable. -/
private lemma measure_first_le (s : Finset ι) {i : ι} (hi : i ∉ s) {W : Set Y}
    (hW : MeasurableSet W) {E : Set (ι → I × Y)}
    (hE : ∀ ω x, Function.update ω i x ∈ E ↔ ω ∈ E) :
    law κ ι {ω | ((∀ l ∈ s, 0 < (ω l).1 ∧ (ω l).1 < (ω i).1) ∧ (ω i).2 ∈ W) ∧
        rescaleOn s (ω i).1 ω ∈ E} ≤
      ((s.card : ℝ≥0∞) + 1)⁻¹ * κ W * law κ ι E := by
  have hEm : MeasurableSet (toMeasurable (law κ ι) E) := measurableSet_toMeasurable _ E
  set f : (ι → I × Y) → ℝ≥0∞ := (toMeasurable (law κ ι) E).indicator 1
  have hf : Measurable f := measurable_one.indicator hEm
  set g : (ι → I × Y) → ℝ≥0∞ := fun ω ↦
    ∫⁻ x, f (Function.update ω i x) ∂((volume : Measure I).prod κ) with hgdef
  have hg : Measurable g := (hf.comp
    (measurePreserving_update ((volume : Measure I).prod κ) i).measurable).lintegral_prod_right'
  have hgi : ∀ ω x, g (Function.update ω i x) = g ω := fun ω x ↦ by
    simp only [hgdef, Function.update_idem]
  have hgint : ∫⁻ ω, g ω ∂(law κ ι) = law κ ι E := by
    rw [← lintegral_update _ i hf, lintegral_indicator_one hEm, measure_toMeasurable]
  have hgE : ∀ ω ∈ E, g ω = 1 := fun ω hω ↦ by
    have : ∀ x, f (Function.update ω i x) = 1 := fun x ↦
      Set.indicator_of_mem (subset_toMeasurable _ E ((hE ω x).2 hω)) _
    simp only [hgdef, this, lintegral_const, measure_univ, mul_one]
  have hd : Measurable fun ω : ι → I × Y ↦ ((ω i).1, ω) := by fun_prop
  have hsh : Measurable fun ω : ι → I × Y ↦ g (rescaleOn s (ω i).1 ω) :=
    hg.comp ((measurable_uncurry_rescaleOn s).comp hd)
  rw [← hgint, ← lintegral_first κ s hi hW hg hgi]
  have h1 := meas_ge_le_lintegral_div (ε := 1) (hsh.aemeasurable (μ := (law κ ι).restrict
    {ω | (∀ l ∈ s, 0 < (ω l).1 ∧ (ω l).1 < (ω i).1) ∧ (ω i).2 ∈ W})) one_ne_zero
    ENNReal.one_ne_top
  rw [div_one, Measure.restrict_apply (measurableSet_le measurable_const hsh)] at h1
  refine (measure_mono ?_).trans h1
  exact fun ω hω ↦ ⟨(hgE _ hω.2).ge, hω.1⟩

omit [DecidableEq ι] in
private lemma measure_first (s : Finset ι) {i : ι} (hi : i ∉ s) :
    law κ ι {ω | ∀ l ∈ s, 0 < (ω l).1 ∧ (ω l).1 < (ω i).1} = ((s.card : ℝ≥0∞) + 1)⁻¹ := by
  classical
  have h := lintegral_first κ s hi MeasurableSet.univ (g := fun _ ↦ 1) measurable_const
    fun _ _ ↦ rfl
  simpa using h

end Rescale

/-! ### The first-event inequality -/

/-- `E A` is an event of the tumour started from `A` which, when `A` has other than `N` cells, is
read off the tumour restarted at its first event. -/
private structure Regenerative (b d : ℝ) (N : ℕ) (E : Finset Cell → Set Noise) : Prop where
  update : ∀ {A : Finset Cell} {i : Cell}, (∀ a ∈ A, ¬ IsDescendant a i) →
    ∀ (ω : Noise) (x : CellNoise), Function.update ω i x ∈ E A ↔ ω ∈ E A
  step : ∀ {A : Finset Cell}, Unrelated A → A.card ≠ N → ∀ {i : Cell}, i ∈ A → ∀ {ω : Noise},
    EndsFirst A i ω → (ω ∈ E A ↔ rescaleOn (A.erase i) (ω i).1 ω ∈ E (afterEvent b d A i ω))

private lemma regenerative_atSize (hbd : 0 < b + d) (N : ℕ) (Q : Set Cell → Prop) :
    Regenerative b d N (atSize b d N Q) :=
  ⟨fun {A i} hi ω x ↦ mem_atSize_congr fun c ⟨a, ha, h⟩ ↦ by
      have hc : c ≠ i := fun hc ↦ hi a ha (hc ▸ h)
      simp [Function.update_of_ne hc],
    fun hA hN _ hi _ hF ↦ mem_atSize_iff_afterEvent hbd hA hN hi hF⟩

private lemma Regenerative.compl {E : Finset Cell → Set Noise} (hE : Regenerative b d N E) :
    Regenerative b d N fun A ↦ (E A)ᶜ :=
  ⟨fun hi ω x ↦ not_congr (hE.update hi ω x), fun hA hN _ hi _ hF ↦
    not_congr (hE.step hA hN hi hF)⟩

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

private lemma measure_divides {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((volume : Measure I).prod μ) {y | (y.1 : ℝ) < q} = ENNReal.ofReal q := by
  rw [show {y : I × ℕ | (y.1 : ℝ) < q} = Set.Iio (⟨q, hq0, hq1⟩ : I) ×ˢ Set.univ by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]
      exact Iff.rfl,
    Measure.prod_prod, measure_univ, mul_one, unitInterval.volume_Iio]

private lemma measurableSet_divides (q : ℝ) : MeasurableSet {y : I × ℕ | (y.1 : ℝ) < q} :=
  measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const

private lemma cast_card_erase_add_one {A : Finset Cell} {i : Cell} (hi : i ∈ A) :
    ((A.erase i).card : ℝ≥0∞) + 1 = A.card := by
  exact_mod_cast Finset.card_erase_add_one hi

/-- Each cell of `A` is equally likely to have the shortest lifetime. -/
private lemma noiseLaw_endsFirst {A : Finset Cell} {i : Cell} (hi : i ∈ A) :
    noiseLaw μ {ω | EndsFirst A i ω} = (A.card : ℝ≥0∞)⁻¹ := by
  rw [← cast_card_erase_add_one hi]
  exact measure_first ((volume : Measure I).prod μ) (A.erase i) (Finset.notMem_erase i A)

private lemma noiseLaw_endsFirst_le {A : Finset Cell} {i : Cell} (hi : i ∈ A) {W : Set (I × ℕ)}
    (hW : MeasurableSet W) {E : Set Noise} (hE : ∀ ω x, Function.update ω i x ∈ E ↔ ω ∈ E) :
    noiseLaw μ {ω | (EndsFirst A i ω ∧ (ω i).2 ∈ W) ∧ rescaleOn (A.erase i) (ω i).1 ω ∈ E} ≤
      (A.card : ℝ≥0∞)⁻¹ * ((volume : Measure I).prod μ) W * noiseLaw μ E := by
  rw [← cast_card_erase_add_one hi]
  exact measure_first_le ((volume : Measure I).prod μ) (A.erase i) (Finset.notMem_erase i A) hW hE

private lemma measurableSet_endsFirst (A : Finset Cell) (i : Cell) :
    MeasurableSet {ω : Noise | EndsFirst A i ω} :=
  (measurableSet_clocks (Y := I × ℕ) (A.erase i)).preimage
    ((measurable_fst.comp (measurable_pi_apply i)).prodMk measurable_id)

private lemma Regenerative.measure_le {E : Finset Cell → Set Noise} (hE : Regenerative b d N E)
    {A : Finset Cell} (hA : Unrelated A) (hne : A.Nonempty) (hN : A.card ≠ N) :
    noiseLaw μ (E A) ≤ ∑ i ∈ A, ((A.card : ℝ≥0∞)⁻¹ *
      ((volume : Measure I).prod μ) {y | (y.1 : ℝ) < b / (b + d)} * noiseLaw μ (E (divide i A)) +
      (A.card : ℝ≥0∞)⁻¹ * ((volume : Measure I).prod μ) {y | (y.1 : ℝ) < b / (b + d)}ᶜ *
        noiseLaw μ (E (A.erase i))) := by
  set W : Set (I × ℕ) := {y | (y.1 : ℝ) < b / (b + d)}
  have hW : MeasurableSet W := measurableSet_divides _
  set F : Cell → Set Noise := fun i ↦ {ω | EndsFirst A i ω}
  have hFm : ∀ i, MeasurableSet (F i) := measurableSet_endsFirst A
  have hdisj : (A : Set Cell).PairwiseDisjoint F := fun i hi i' hi' hii' ↦
    Set.disjoint_left.2 fun ω h h' ↦ absurd (h i' (Finset.mem_erase.2 ⟨hii'.symm, hi'⟩)).2
      (h' i (Finset.mem_erase.2 ⟨hii', hi⟩)).2.not_gt
  have hU : noiseLaw μ (⋃ i ∈ A, F i) = 1 := by
    rw [measure_biUnion_finset hdisj fun i _ ↦ hFm i,
      Finset.sum_congr rfl fun i hi ↦ noiseLaw_endsFirst μ hi, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simpa using hne.ne_empty) (ENNReal.natCast_ne_top _)
  have hnull : noiseLaw μ (⋃ i ∈ A, F i)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (Finset.measurableSet_biUnion _ fun i _ ↦ hFm i)).2 hU
  have key : ∀ i ∈ A, noiseLaw μ (E A ∩ F i) ≤ (A.card : ℝ≥0∞)⁻¹ *
      ((volume : Measure I).prod μ) W * noiseLaw μ (E (divide i A)) +
      (A.card : ℝ≥0∞)⁻¹ * ((volume : Measure I).prod μ) Wᶜ * noiseLaw μ (E (A.erase i)) := by
    intro i hi
    have hd2 : ∀ a ∈ A.erase i, ¬ IsDescendant a i := fun a ha ↦ hA.not_desc hi ha (desc_refl i)
    have hd1 : ∀ a ∈ divide i A, ¬ IsDescendant a i := fun a ha ↦ by
      rcases mem_divide.1 ha with ⟨x, rfl⟩ | ha
      · exact not_daughter_desc i x
      · exact hd2 a ha
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      (add_le_add (noiseLaw_endsFirst_le μ hi hW (hE.update hd1))
        (noiseLaw_endsFirst_le μ hi hW.compl (hE.update hd2))))
    rintro ω ⟨hω, hF⟩
    have h := (hE.step hA hN hi hF).1 hω
    by_cases hdiv : Divides b d ω i
    · rw [afterEvent, ite_eq_left hdiv] at h
      exact Or.inl ⟨⟨hF, hdiv⟩, h⟩
    · rw [afterEvent, ite_eq_right hdiv] at h
      exact Or.inr ⟨⟨hF, hdiv⟩, h⟩
  calc noiseLaw μ (E A) ≤ noiseLaw μ ((⋃ i ∈ A, E A ∩ F i) ∪ (⋃ i ∈ A, F i)ᶜ) := by
        refine measure_mono fun ω hω ↦ ?_
        rw [← Set.inter_iUnion₂]
        exact (em (ω ∈ ⋃ i ∈ A, F i)).imp (fun h ↦ ⟨hω, h⟩) id
    _ ≤ noiseLaw μ (⋃ i ∈ A, E A ∩ F i) + noiseLaw μ (⋃ i ∈ A, F i)ᶜ := measure_union_le _ _
    _ = noiseLaw μ (⋃ i ∈ A, E A ∩ F i) := by rw [hnull, add_zero]
    _ ≤ ∑ i ∈ A, noiseLaw μ (E A ∩ F i) := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum key

section Prob

variable {E : Finset Cell → Set Noise} (hE : Regenerative b d N E) {q : ℝ} (hq0 : 0 < q)
  (hq1 : q ≤ 1) (hq : q = b / (b + d))
include hE hq0 hq1 hq

/-- **The first-event inequality.** -/
private lemma Regenerative.real_le {A : Finset Cell} (hA : Unrelated A) (hne : A.Nonempty)
    (hN : A.card ≠ N) :
    A.card * (noiseLaw μ).real (E A) ≤
      ∑ i ∈ A, (q * (noiseLaw μ).real (E (divide i A)) +
        (1 - q) * (noiseLaw μ).real (E (A.erase i))) := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have hc' : (A.card : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (by exact_mod_cast hne.card_pos.ne')
  have h := hE.measure_le μ hA hne hN
  rw [prob_compl_eq_one_sub (measurableSet_divides _), ← hq, measure_divides μ hq0.le hq1] at h
  have h' := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ by finiteness) h
  rw [ENNReal.toReal_sum fun i _ ↦ by finiteness] at h'
  have h1 : (1 - ENNReal.ofReal q).toReal = 1 - q := by
    rw [ENNReal.toReal_sub_of_le (by simpa using hq1) ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hq0.le]
  have h2 : ∀ i ∈ A, ((A.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal q * noiseLaw μ (E (divide i A)) +
      (A.card : ℝ≥0∞)⁻¹ * (1 - ENNReal.ofReal q) * noiseLaw μ (E (A.erase i))).toReal =
      (A.card : ℝ)⁻¹ * (q * (noiseLaw μ).real (E (divide i A)) +
        (1 - q) * (noiseLaw μ).real (E (A.erase i))) := by
    intro i _
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, h1,
      ENNReal.toReal_ofReal hq0.le, Measure.real]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum] at h'
  rwa [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm] at h'

end Prob

/-! ### A maximum principle for functions of the starting cells -/

/-- **Maximum principle.** Let `Φ` be bounded above on the sets of at most `N` cells, at most `0` at
`∅` and at the sets of `N` cells, and in between at most its mean after the first event, at which a
cell chosen uniformly divides with probability `q` and dies with probability `1 - q`. Then `Φ ≤ 0`
on the sets of at most `N` cells. -/
private lemma le_zero_of_step {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {𝒞 : Finset Cell → Prop}
    (hA : ∀ A, 𝒞 A → Unrelated A) (h𝒞 : ∀ A, 𝒞 A → ∀ i ∈ A, 𝒞 (divide i A) ∧ 𝒞 (A.erase i))
    {Φ : Finset Cell → ℝ} {M : ℝ} (hM : ∀ A, 𝒞 A → A.card ≤ N → Φ A ≤ M)
    (h0 : Φ ∅ ≤ 0) (hN : ∀ A, 𝒞 A → A.card = N → Φ A ≤ 0)
    (hstep : ∀ A, 𝒞 A → A.Nonempty → A.card < N →
      A.card * Φ A ≤ ∑ i ∈ A, (q * Φ (divide i A) + (1 - q) * Φ (A.erase i))) :
    ∀ A, 𝒞 A → A.card ≤ N → Φ A ≤ 0 := by
  have hpow : ∀ e, 0 ≤ 1 - q ^ e := fun e ↦ sub_nonneg.2 (pow_le_one₀ hq0.le hq1)
  -- a nonnegative upper bound can be lowered by the factor `1 - q ^ N`
  have contract : ∀ M : ℝ, 0 ≤ M → (∀ A, 𝒞 A → A.card ≤ N → Φ A ≤ M) →
      ∀ A, 𝒞 A → A.card ≤ N → Φ A ≤ (1 - q ^ N) * M := by
    intro M hM0 hM
    have key : ∀ e, ∀ A, 𝒞 A → A.card + e = N → Φ A ≤ (1 - q ^ e) * M := by
      intro e
      induction e with
      | zero =>
        intro A hA' hc
        simpa using hN A hA' (by omega)
      | succ e ih =>
        intro A hA' hc
        rcases A.eq_empty_or_nonempty with rfl | hne
        · exact h0.trans (mul_nonneg (hpow _) hM0)
        · have hcA : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
          have h2 : ∑ i ∈ A, (q * Φ (divide i A) + (1 - q) * Φ (A.erase i)) ≤
              ∑ i ∈ A, (1 - q ^ (e + 1)) * M := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have h3 := ih (divide i A) (h𝒞 A hA' i hi).1 (by rw [card_divide (hA A hA') hi]; omega)
            have h4 := hM (A.erase i) (h𝒞 A hA' i hi).2 (Finset.card_erase_le.trans (by omega))
            linear_combination q * h3 + (1 - q) * h4
          rw [Finset.sum_const, nsmul_eq_mul] at h2
          exact le_of_mul_le_mul_left ((hstep A hA' hne (by omega)).trans h2) hcA
    intro A hA' hc
    refine (key (N - A.card) A hA' (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hM0)
    linarith [pow_le_pow_of_le_one hq0.le hq1 (Nat.sub_le N A.card)]
  have iter : ∀ m : ℕ, ∀ A, 𝒞 A → A.card ≤ N → Φ A ≤ (1 - q ^ N) ^ m * max M 0 := by
    intro m
    induction m with
    | zero =>
      intro A hA' hc
      simpa using Or.inl (hM A hA' hc)
    | succ m ih =>
      intro A hA' hc
      refine (contract _ (mul_nonneg (pow_nonneg (hpow N) m) (le_max_right M 0)) ih A hA'
        hc).trans_eq ?_
      ring
  intro A hA' hc
  have hlim : Tendsto (fun m : ℕ ↦ (1 - q ^ N) ^ m * max M 0) atTop (𝓝 (0 * max M 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (hpow N) (by linarith [pow_pos hq0 N])).mul_const _
  rw [zero_mul] at hlim
  exact ge_of_tendsto' hlim fun m ↦ iter m A hA' hc

/-- **Comparison.** A bounded subsolution `Φ` of a first-event equation with source `r` lies below a
bounded supersolution `Ψ` when it does so at `∅` and at the sets of `N` cells. -/
private lemma le_of_step {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {𝒞 : Finset Cell → Prop}
    (hA : ∀ A, 𝒞 A → Unrelated A) (h𝒞 : ∀ A, 𝒞 A → ∀ i ∈ A, 𝒞 (divide i A) ∧ 𝒞 (A.erase i))
    {Φ Ψ r : Finset Cell → ℝ} {M : ℝ} (hΦ : ∀ A, 𝒞 A → A.card ≤ N → |Φ A| ≤ M)
    (hΨ : ∀ A, 𝒞 A → A.card ≤ N → |Ψ A| ≤ M) (h0 : Φ ∅ ≤ Ψ ∅)
    (hN : ∀ A, 𝒞 A → A.card = N → Φ A ≤ Ψ A)
    (hΦs : ∀ A, 𝒞 A → A.Nonempty → A.card < N →
      A.card * Φ A ≤ ∑ i ∈ A, (q * Φ (divide i A) + (1 - q) * Φ (A.erase i)) + r A)
    (hΨs : ∀ A, 𝒞 A → A.Nonempty → A.card < N →
      ∑ i ∈ A, (q * Ψ (divide i A) + (1 - q) * Ψ (A.erase i)) + r A ≤ A.card * Ψ A) :
    ∀ A, 𝒞 A → A.card ≤ N → Φ A ≤ Ψ A := by
  intro A hA' hc
  refine sub_nonpos.1 (le_zero_of_step hq0 hq1 hA h𝒞 (Φ := fun A ↦ Φ A - Ψ A) (M := M + M)
    (fun A h1 h2 ↦ ?_) (sub_nonpos.2 h0) (fun A h1 h2 ↦ sub_nonpos.2 (hN A h1 h2))
    (fun A h1 h2 h3 ↦ ?_) A hA' hc)
  · linarith [(abs_le.1 (hΦ A h1 h2)).2, (abs_le.1 (hΨ A h1 h2)).1]
  · rw [mul_sub]
    refine (sub_le_sub (hΦs A h1 h2 h3) (hΨs A h1 h2 h3)).trans_eq ?_
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Uniqueness.** A bounded solution of a first-event equation is determined by its values at `∅`
and at the sets of `N` cells. -/
private lemma eq_of_step {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {𝒞 : Finset Cell → Prop}
    (hA : ∀ A, 𝒞 A → Unrelated A) (h𝒞 : ∀ A, 𝒞 A → ∀ i ∈ A, 𝒞 (divide i A) ∧ 𝒞 (A.erase i))
    {Φ Ψ r : Finset Cell → ℝ} {M : ℝ} (hΦ : ∀ A, 𝒞 A → A.card ≤ N → |Φ A| ≤ M)
    (hΨ : ∀ A, 𝒞 A → A.card ≤ N → |Ψ A| ≤ M) (h0 : Φ ∅ = Ψ ∅)
    (hN : ∀ A, 𝒞 A → A.card = N → Φ A = Ψ A)
    (hΦs : ∀ A, 𝒞 A → A.Nonempty → A.card < N →
      A.card * Φ A = ∑ i ∈ A, (q * Φ (divide i A) + (1 - q) * Φ (A.erase i)) + r A)
    (hΨs : ∀ A, 𝒞 A → A.Nonempty → A.card < N →
      A.card * Ψ A = ∑ i ∈ A, (q * Ψ (divide i A) + (1 - q) * Ψ (A.erase i)) + r A) :
    ∀ A, 𝒞 A → A.card ≤ N → Φ A = Ψ A := fun A hA' hc ↦
  le_antisymm
    (le_of_step hq0 hq1 hA h𝒞 hΦ hΨ h0.le (fun A h1 h2 ↦ (hN A h1 h2).le)
      (fun A h1 h2 h3 ↦ (hΦs A h1 h2 h3).le) (fun A h1 h2 h3 ↦ (hΨs A h1 h2 h3).ge) A hA' hc)
    (le_of_step hq0 hq1 hA h𝒞 hΨ hΦ h0.ge (fun A h1 h2 ↦ (hN A h1 h2).ge)
      (fun A h1 h2 h3 ↦ (hΨs A h1 h2 h3).le) (fun A h1 h2 h3 ↦ (hΦs A h1 h2 h3).ge) A hA' hc)

/-! ### Measurability up to null sets, and the first-event equation -/

/-- A set is measurable up to a null set when its outer measure and that of its complement add up to
at most `1`. -/
private lemma nullMeasurableSet_of_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (h : P.real s + P.real sᶜ ≤ 1) :
    NullMeasurableSet s P := by
  set t := toMeasurable P s
  set t' := toMeasurable P sᶜ
  have ht' : MeasurableSet t' := measurableSet_toMeasurable P sᶜ
  have h1 : t'ᶜ ⊆ s := Set.compl_subset_comm.1 (subset_toMeasurable P sᶜ)
  have h2 : s ⊆ t := subset_toMeasurable P s
  have h3 : P t ≤ P t'ᶜ := by
    rw [prob_compl_eq_one_sub ht', measure_toMeasurable, measure_toMeasurable]
    refine ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) ENNReal.one_ne_top,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_one]
    exact h
  have h4 : t'ᶜ =ᵐ[P] t := ae_eq_of_subset_of_measure_ge (h1.trans h2) h3
    ht'.compl.nullMeasurableSet (measure_ne_top _ _)
  refine ⟨t, measurableSet_toMeasurable P s, ?_⟩
  filter_upwards [h4] with ω hω
  exact ⟨fun h ↦ h2 h, fun h ↦ h1 (hω.2 h)⟩

section Prob

variable {E : Finset Cell → Set Noise} (hE : Regenerative b d N E) {q : ℝ} (hq0 : 0 < q)
  (hq1 : q ≤ 1) (hq : q = b / (b + d))
include hE hq0 hq1 hq

private lemma Regenerative.nullMeasurableSet (h0 : NullMeasurableSet (E ∅) (noiseLaw μ))
    (hN : ∀ A, Unrelated A → A.card = N → NullMeasurableSet (E A) (noiseLaw μ)) :
    ∀ A, Unrelated A → A.card ≤ N → NullMeasurableSet (E A) (noiseLaw μ) := by
  intro A hA hc
  refine nullMeasurableSet_of_add_le (le_of_step hq0 hq1 (𝒞 := Unrelated) (fun _ h ↦ h)
    (fun A hA i hi ↦ ⟨hA.divide hi, hA.erase i⟩) (M := 1 + 1) (r := fun _ ↦ 0)
    (Φ := fun A ↦ (noiseLaw μ).real (E A) + (noiseLaw μ).real (E A)ᶜ) (Ψ := fun _ ↦ 1)
    (fun A _ _ ↦ ?_) (fun A _ _ ↦ by norm_num) ?_ (fun A hA hc ↦ ?_) (fun A hA hne hc ↦ ?_)
    (fun A hA hne hc ↦ by simp) A hA hc)
  · rw [abs_of_nonneg (by positivity)]
    exact add_le_add measureReal_le_one measureReal_le_one
  · rw [probReal_compl_eq_one_sub₀ h0, add_sub_cancel]
  · rw [probReal_compl_eq_one_sub₀ (hN A hA hc), add_sub_cancel]
  · rw [mul_add, add_zero]
    refine (add_le_add (hE.real_le μ hq0 hq1 hq hA hne hc.ne)
      (hE.compl.real_le μ hq0 hq1 hq hA hne hc.ne)).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The first-event equation.** -/
private lemma Regenerative.real_eq
    (hnull : ∀ A, Unrelated A → A.card ≤ N → NullMeasurableSet (E A) (noiseLaw μ))
    {A : Finset Cell} (hA : Unrelated A) (hne : A.Nonempty) (hN : A.card < N) :
    A.card * (noiseLaw μ).real (E A) =
      ∑ i ∈ A, (q * (noiseLaw μ).real (E (divide i A)) +
        (1 - q) * (noiseLaw μ).real (E (A.erase i))) := by
  refine le_antisymm (hE.real_le μ hq0 hq1 hq hA hne hN.ne) ?_
  have h := hE.compl.real_le μ hq0 hq1 hq hA hne hN.ne
  have h1 : ∀ i ∈ A, q * (noiseLaw μ).real (E (divide i A))ᶜ +
      (1 - q) * (noiseLaw μ).real (E (A.erase i))ᶜ = 1 - (q * (noiseLaw μ).real (E (divide i A)) +
        (1 - q) * (noiseLaw μ).real (E (A.erase i))) := fun i hi ↦ by
    rw [probReal_compl_eq_one_sub₀ (hnull (divide i A) (hA.divide hi)
        (by rw [card_divide hA hi]; omega)), probReal_compl_eq_one_sub₀ (hnull (A.erase i)
        (hA.erase i) (Finset.card_erase_le.trans hN.le))]
    ring
  rw [probReal_compl_eq_one_sub₀ (hnull A hA hN.le), Finset.sum_congr rfl h1,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_one] at h
  linarith

end Prob

private lemma ae_lifetime_pos (hbd : 0 < b + d) :
    ∀ᵐ ω ∂(noiseLaw μ), ∀ a : Cell, 0 < lifetime b d ω a := by
  refine ae_all_iff.2 fun a ↦ ?_
  have h1 : ∀ᵐ u : I, 0 < u ∧ u < 1 := by
    rw [ae_iff]
    refine measure_mono_null (t := Set.Icc 0 0 ∪ Set.Icc 1 1) (fun u hu ↦ ?_)
      (measure_union_null (by simp) (by simp))
    simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at hu
    exact hu.imp (fun h ↦ ⟨u.2.1, h⟩) fun h ↦ ⟨h, u.2.2⟩
  have h2 : MeasurePreserving (Function.eval a) (noiseLaw μ)
      ((volume : Measure I).prod ((volume : Measure I).prod μ)) :=
    measurePreserving_eval_infinitePi (fun _ : Cell ↦ _) a
  filter_upwards [h2.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae h1)] with ω hω
  exact div_pos (neg_pos.2 (Real.log_neg hω.1 hω.2)) hbd

/-- Started from `N` cells, the tumour has size `N` at time `0`. -/
private lemma atSize_ae_eq (hbd : 0 < b + d) (Q : Set Cell → Prop) {A : Finset Cell}
    (hne : A.Nonempty) (hN : A.card = N) :
    atSize b d N Q A =ᵐ[noiseLaw μ] {_ω : Noise | Q A} := by
  filter_upwards [ae_lifetime_pos μ hbd] with ω hω
  exact mem_atSize_of_card_eq hbd hne hN fun a _ ↦ hω a

private lemma real_atSize_of_card_eq (hbd : 0 < b + d) (Q : Set Cell → Prop) {A : Finset Cell}
    (hne : A.Nonempty) (hN : A.card = N) [Decidable (Q A)] :
    (noiseLaw μ).real (atSize b d N Q A) = if Q A then 1 else 0 := by
  rw [measureReal_congr (atSize_ae_eq μ hbd Q hne hN)]
  split_ifs with h <;> simp [h]

private lemma nullMeasurableSet_atSize (hb : 0 < b) (hd : 0 ≤ d) (hN : 1 ≤ N)
    (Q : Set Cell → Prop) : ∀ A, Unrelated A → A.card ≤ N →
      NullMeasurableSet (atSize b d N Q A) (noiseLaw μ) := by
  have hbd : 0 < b + d := by linarith
  refine (regenerative_atSize hbd N Q).nullMeasurableSet μ (q := b / (b + d)) (by positivity)
    ((div_le_one hbd).2 (by linarith)) rfl ?_ fun A _ hc ↦ ?_
  · rw [atSize_empty hN]
    exact nullMeasurableSet_empty
  · exact (MeasurableSet.const _).nullMeasurableSet.congr
      (atSize_ae_eq μ hbd Q (Finset.card_pos.1 (by omega)) hc).symm

/-! ### The harmonic system on the axes -/

/-- For the targets `(j, N - j)` with `j ≥ 1` the equation (23) also holds on the axes `ℓ = 0` and
`m = 0`. -/
private lemma absorptionProb_step {j : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hj : 1 ≤ j) {ℓ m : ℕ}
    (h : ℓ + m < N) :
    ((ℓ : ℝ) + m) * (1 + p) * absorptionProb N p j (N - j) ℓ m =
      ℓ * absorptionProb N p j (N - j) (ℓ + 1) m + ℓ * p * absorptionProb N p j (N - j) (ℓ - 1) m +
        m * absorptionProb N p j (N - j) ℓ (m + 1) +
        m * p * absorptionProb N p j (N - j) ℓ (m - 1) := by
  have hs := absorptionProb_spec N hp0 j (N - j)
  have hl : ∀ k ≤ N, absorptionProb N p j (N - j) 0 k = 0 := fun k hk ↦ by
    rw [hs.left k hk, ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [hl m (by omega), hl (m + 1) (by omega), hl (m - 1) (by omega)]
    simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hs.bottom ℓ (by omega), hs.bottom (ℓ + 1) (by omega), hs.bottom (ℓ - 1) (by omega)]
    have h0 : (j, N - j) ≠ (0, 0) := by simp; omega
    obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
    split_ifs
    · simp only [reachProb, Nat.add_sub_cancel, CharP.cast_eq_zero, add_zero, zero_mul]
      ring
    · simp
  · exact hs.interior ℓ m hℓ hm h

private lemma absorptionProb_of_add_eq {j : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hj : 1 ≤ j)
    (hjN : j ≤ N) {ℓ m : ℕ} (h : ℓ + m = N) :
    absorptionProb N p j (N - j) ℓ m = if ℓ = j then 1 else 0 := by
  have hs := absorptionProb_spec N hp0 j (N - j)
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [hs.left m (by omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega),
      ite_eq_right (by omega)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : ℓ = N := by omega
    have hpN : 1 - p ^ ℓ ≠ 0 := (sub_pos.2 (pow_lt_one₀ hp0 hp1 (by omega))).ne'
    have h0 : (j, ℓ - j) ≠ (0, 0) := by simp; omega
    have h1 : (j, ℓ - j) = (ℓ, 0) ↔ ℓ = j := by simp; omega
    simp only [hs.bottom ℓ le_rfl, h1, h0, ite_false, reachProb, div_self hpN]
  · obtain rfl : m = N - ℓ := by omega
    have h1 : (j, N - j) = (ℓ, N - ℓ) ↔ ℓ = j := by simp; omega
    simp only [hs.diagonal ℓ hℓ (by omega), h1]

/-- The sum `∑_{k=1}^{n-1} (1 - p^{n-k}) x_k`. -/
private noncomputable def weightedSum (p : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 n, (1 - p ^ (n - k)) * x k

private lemma weightedSum_step (p : ℝ) (x : ℕ → ℝ) (m : ℕ) :
    weightedSum p x (m + 2) + p * weightedSum p x m =
      (1 + p) * weightedSum p x (m + 1) + (1 - p) * x (m + 1) := by
  have h1 : weightedSum p x (m + 2) =
      ∑ k ∈ Finset.Ico 1 (m + 1), (1 - p ^ (m + 2 - k)) * x k + (1 - p) * x (m + 1) := by
    rw [weightedSum, Finset.sum_Ico_succ_top (by omega), show m + 2 - (m + 1) = 1 by omega, pow_one]
  have h2 : weightedSum p x m = ∑ k ∈ Finset.Ico 1 (m + 1), (1 - p ^ (m - k)) * x k := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [weightedSum]
    · rw [Finset.sum_Ico_succ_top (by omega)]
      simp [weightedSum]
  rw [h1, h2, weightedSum, Finset.mul_sum, Finset.mul_sum, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  obtain ⟨e, rfl⟩ : ∃ e, m = k + e := ⟨m - k, by omega⟩
  rw [show k + e + 2 - k = e + 2 by omega, show k + e - k = e by omega,
    show k + e + 1 - k = e + 1 by omega]
  ring

/-- For `0 ≤ p < 1`, the solution of `(1 + p) g(n) = g(n + 1) + 2 x_n + p g(n - 1)`, `1 ≤ n < N`,
that vanishes at `0` and `N`. -/
private noncomputable def meanFamilies (N : ℕ) (p : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 / (1 - p) * (weightedSum p x N / (1 - p ^ N) * (1 - p ^ n) - weightedSum p x n)

private lemma meanFamilies_zero (p : ℝ) (x : ℕ → ℝ) : meanFamilies N p x 0 = 0 := by
  simp [meanFamilies, weightedSum]

private lemma meanFamilies_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hN : 1 ≤ N) (x : ℕ → ℝ) :
    meanFamilies N p x N = 0 := by
  have hpN : 1 - p ^ N ≠ 0 := (sub_pos.2 (pow_lt_one₀ hp0 hp1 (by omega))).ne'
  rw [meanFamilies, div_mul_cancel₀ _ hpN, sub_self, mul_zero]

private lemma meanFamilies_one {p : ℝ} (hp1 : p < 1) (x : ℕ → ℝ) :
    meanFamilies N p x 1 = 2 * (weightedSum p x N / (1 - p ^ N)) := by
  have : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
  simp only [meanFamilies, weightedSum, Finset.Ico_self, Finset.sum_empty, pow_one, sub_zero]
  field_simp

private lemma meanFamilies_step {p : ℝ} (hp1 : p < 1) (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (1 + p) * meanFamilies N p x n =
      meanFamilies N p x (n + 1) + 2 * x n + p * meanFamilies N p x (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
  have h2 : weightedSum p x (m + 1 + 1) =
      (1 + p) * weightedSum p x (m + 1) + (1 - p) * x (m + 1) - p * weightedSum p x m := by
    linarith [weightedSum_step p x m]
  simp only [meanFamilies, Nat.add_sub_cancel]
  rw [h2]
  field_simp
  ring

/-! ### Family sizes at the first time of size `N` -/

open Classical in
/-- The number of cells of `A` that satisfy `s`. -/
private noncomputable def numWith (s : Cell → Prop) (A : Finset Cell) : ℕ :=
  ∑ a ∈ A, if s a then 1 else 0

private lemma numWith_add_not (s : Cell → Prop) (A : Finset Cell) :
    numWith s A + numWith (fun a ↦ ¬ s a) A = A.card := by
  rw [numWith, numWith, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : s a <;> simp [h]

private lemma sum_ite_eq_numWith (s : Cell → Prop) [DecidablePred s] (A : Finset Cell) (x y : ℝ) :
    ∑ i ∈ A, (if s i then x else y) = numWith s A * x + numWith (fun a ↦ ¬ s a) A * y := by
  rw [numWith, numWith, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : s a <;> simp [h]

open Classical in
private lemma numWith_erase_add {s : Cell → Prop} {A : Finset Cell} {i : Cell} (hi : i ∈ A) :
    numWith s (A.erase i) + (if s i then 1 else 0) = numWith s A :=
  Finset.sum_erase_add _ _ hi

open Classical in
private lemma numWith_divide {s : Cell → Prop} {A : Finset Cell} (hA : Unrelated A) {i : Cell}
    (hi : i ∈ A) (h : ∀ x : Bool, s (i.1, x :: i.2) ↔ s i) :
    numWith s (divide i A) = numWith s A + if s i then 1 else 0 := by
  rw [← numWith_erase_add hi, numWith, sum_divide hA hi]
  simp only [h, numWith]
  ring

/-- Exactly `j` cells of `S` are `c` or descend from it. -/
private def HasFamily (j : ℕ) (c : Cell) (S : Set Cell) : Prop :=
  {c' | c' ∈ S ∧ IsDescendant c c'}.encard = j

private lemma hasFamily_coe {j : ℕ} {c : Cell} {A : Finset Cell} :
    HasFamily j c A ↔ numWith (IsDescendant c) A = j := by
  classical
  have : {c' | c' ∈ (A : Set Cell) ∧ IsDescendant c c'} =
      (A.filter (IsDescendant c) : Finset Cell) := by
    ext a
    simp
  rw [HasFamily, this, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj, Finset.card_filter, numWith]

private lemma not_hasFamily {j : ℕ} (hj : 1 ≤ j) {c : Cell} {S : Set Cell}
    (h : ∀ c' ∈ S, ¬ IsDescendant c c') : ¬ HasFamily j c S := fun h' ↦ by
  rw [HasFamily, show {c' | c' ∈ S ∧ IsDescendant c c'} = ∅ from
    Set.eq_empty_iff_forall_notMem.2 fun a ha ↦ h a ha.1 ha.2, Set.encard_empty] at h'
  have : 0 = j := by exact_mod_cast h'
  omega

/-- The value `h^{(j,N-j)}_{(ℓ,m)}` at the numbers `ℓ` and `m` of cells of `A` that are `c` or
descend from it, and of the other cells of `A`. -/
private noncomputable def familyProb (N : ℕ) (p : ℝ) (j : ℕ) (c : Cell) (A : Finset Cell) : ℝ :=
  absorptionProb N p j (N - j) (numWith (IsDescendant c) A) (numWith (fun a ↦ ¬ IsDescendant c a) A)

/-- No cell of `A` descends from another one or is a strict ancestor of `c`. -/
private def NoAncestor (c : Cell) (A : Finset Cell) : Prop :=
  Unrelated A ∧ ∀ a ∈ A, IsDescendant a c → a = c

private lemma NoAncestor.next {c : Cell} {A : Finset Cell} (h : NoAncestor c A) {i : Cell}
    (hi : i ∈ A) : NoAncestor c (divide i A) ∧ NoAncestor c (A.erase i) := by
  refine ⟨⟨h.1.divide hi, fun a ha hac ↦ ?_⟩, h.1.erase i, fun a ha ↦
    h.2 a (Finset.mem_of_mem_erase ha)⟩
  rcases mem_divide.1 ha with ⟨x, rfl⟩ | ha
  · have := h.2 i hi (desc_trans (desc_daughter i x) hac)
    exact absurd (this ▸ hac) (not_daughter_desc i x)
  · exact h.2 a (Finset.mem_of_mem_erase ha) hac

private lemma NoAncestor.daughter {c : Cell} {A : Finset Cell} (h : NoAncestor c A) {i : Cell}
    (hi : i ∈ A) (x : Bool) : IsDescendant c (i.1, x :: i.2) ↔ IsDescendant c i := by
  rw [desc_cons, or_iff_right]
  rintro rfl
  exact daughter_ne i x (h.2 i hi (desc_daughter i x)).symm

private lemma familyProb_step {j : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hq : q * (1 + p) = 1) (hj : 1 ≤ j)
    {c : Cell} {A : Finset Cell} (h : NoAncestor c A) (hN : A.card < N) :
    A.card * familyProb N p j c A = ∑ i ∈ A,
      (q * familyProb N p j c (divide i A) + (1 - q) * familyProb N p j c (A.erase i)) := by
  classical
  set ℓ := numWith (IsDescendant c) A with hℓ
  set m := numWith (fun a ↦ ¬ IsDescendant c a) A with hm
  have hℓm : ℓ + m = A.card := numWith_add_not _ A
  set H := absorptionProb N p j (N - j) with hH
  have hsum : ∀ i ∈ A,
      q * familyProb N p j c (divide i A) + (1 - q) * familyProb N p j c (A.erase i) =
      if IsDescendant c i then q * H (ℓ + 1) m + (1 - q) * H (ℓ - 1) m
      else q * H ℓ (m + 1) + (1 - q) * H ℓ (m - 1) := by
    intro i hi
    have h1 := numWith_divide h.1 hi (h.daughter hi)
    have h2 := numWith_divide (s := fun a ↦ ¬ IsDescendant c a) h.1 hi fun x ↦
      not_congr (h.daughter hi x)
    have h3 := numWith_erase_add (s := IsDescendant c) hi
    have h4 := numWith_erase_add (s := fun a ↦ ¬ IsDescendant c a) hi
    rw [familyProb, familyProb, h1, h2]
    split_ifs at h3 h4 ⊢ with hd
    · rw [Nat.eq_sub_of_add_eq h3, add_zero,
        show numWith (fun a ↦ ¬ IsDescendant c a) (A.erase i) = m from h4]
    · rw [Nat.eq_sub_of_add_eq h4, add_zero,
        show numWith (IsDescendant c) (A.erase i) = ℓ from h3]
  rw [Finset.sum_congr rfl hsum, sum_ite_eq_numWith, ← hℓ, ← hm, familyProb, ← hℓ, ← hm, ← hH]
  have hs := absorptionProb_step (N := N) hp0 hj (ℓ := ℓ) (m := m) (by omega)
  have hc : (A.card : ℝ) = ℓ + m := by exact_mod_cast hℓm.symm
  rw [← hH] at hs
  rw [hc]
  linear_combination q * hs + (ℓ * H (ℓ - 1) m + m * H ℓ (m - 1) - (ℓ + m) * H ℓ m) * hq

/-- `c` is a strict descendant of a cell of `A`. -/
private def Unborn (A : Finset Cell) (c : Cell) : Prop := ∃ a ∈ A, IsDescendant a c ∧ a ≠ c

private lemma unborn_iff_divide {A : Finset Cell} {i : Cell} (hi : i ∈ A) {c : Cell} :
    Unborn A c ↔ Unborn (divide i A) c ∨ ∃ x : Bool, c = (i.1, x :: i.2) := by
  constructor
  · rintro ⟨a, ha, hac, hne⟩
    by_cases hai : a = i
    · subst hai
      obtain ⟨k, p⟩ := c
      obtain ⟨h1, s, hs⟩ := hac
      simp only at h1 hs
      rcases List.eq_nil_or_concat s with rfl | ⟨s', x, rfl⟩
      · exact absurd (Prod.ext h1.symm hs) hne
      · have h2 : IsDescendant (a.1, x :: a.2) (k, p) := ⟨h1, s', by simpa using hs⟩
        by_cases h3 : ((a.1, x :: a.2) : Cell) = (k, p)
        · exact Or.inr ⟨x, h3.symm⟩
        · exact Or.inl ⟨_, mem_divide.2 (Or.inl ⟨x, rfl⟩), h2, h3⟩
    · exact Or.inl ⟨a, mem_divide.2 (Or.inr (Finset.mem_erase.2 ⟨hai, ha⟩)), hac, hne⟩
  · rintro (⟨a, ha, hac, hne⟩ | ⟨x, rfl⟩)
    · rcases mem_divide.1 ha with ⟨x, rfl⟩ | ha
      · refine ⟨i, hi, desc_trans (desc_daughter i x) hac, ?_⟩
        rintro rfl
        exact not_daughter_desc i x hac
      · exact ⟨a, Finset.mem_of_mem_erase ha, hac, hne⟩
    · exact ⟨i, hi, desc_daughter i x, (daughter_ne i x).symm⟩

private lemma Unrelated.not_unborn {A : Finset Cell} (hA : Unrelated A) {c : Cell} (hc : c ∈ A) :
    ¬ Unborn A c := fun ⟨a, ha, hac, hne⟩ ↦ hne (hA a ha c hc hac)

private lemma Unborn.not_desc {A : Finset Cell} (hA : Unrelated A) {c a : Cell} (hc : Unborn A c)
    (ha : a ∈ A) : ¬ IsDescendant c a := by
  obtain ⟨a', ha', hac, hne⟩ := hc
  intro h
  obtain rfl := hA a' ha' a ha (desc_trans hac h)
  exact hne (desc_antisymm hac h)

private lemma numWith_desc_self {A : Finset Cell} (hA : Unrelated A) {c : Cell} (hc : c ∈ A) :
    numWith (IsDescendant c) A = 1 := by
  rw [numWith, Finset.sum_eq_single c
    (fun a ha hac ↦ ite_eq_right fun h ↦ hac (hA c hc a ha h).symm) (fun h ↦ absurd hc h),
    ite_eq_left (desc_refl c)]

private lemma atSize_hasFamily_eq_empty {j : ℕ} (hj : 1 ≤ j) {c : Cell} {A : Finset Cell}
    (h : ∀ a ∈ A, ∀ c', IsDescendant c c' → ¬ IsDescendant a c') :
    atSize b d N (HasFamily j c) A = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ not_hasFamily hj (fun c' hc' h' ↦ by
    obtain ⟨a, ha, h''⟩ := hc'.1.exists_desc
    exact h a ha c' h' h'') hω.2

open Classical in
/-- The probability that `j` cells are `c` or descend from it when the tumour started from `A` first
has `N` cells, for a cell `c` that is unborn at time `0`; `0` for the other cells `c`. -/
private noncomputable def unbornFamily (b d : ℝ) (N j : ℕ) (A : Finset Cell) (c : Cell) : ℝ :=
  if Unborn A c then (noiseLaw μ).real (atSize b d N (HasFamily j c) A) else 0

omit [IsProbabilityMeasure μ] in
private lemma unbornFamily_nonneg (N j : ℕ) (A : Finset Cell) (c : Cell) :
    0 ≤ unbornFamily μ b d N j A c := by
  unfold unbornFamily
  split_ifs
  exacts [measureReal_nonneg, le_rfl]

private lemma unbornFamily_le_one (N j : ℕ) (A : Finset Cell) (c : Cell) :
    unbornFamily μ b d N j A c ≤ 1 := by
  unfold unbornFamily
  split_ifs
  exacts [measureReal_le_one, zero_le_one]

omit [IsProbabilityMeasure μ] in
private lemma unbornFamily_empty (N j : ℕ) (c : Cell) : unbornFamily μ b d N j ∅ c = 0 := by
  simp [unbornFamily, Unborn]

section Params

variable {j : ℕ} {p q : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hdb : d < b) (hp : p = d / b)
  (hq : q = b / (b + d)) (hj : 1 ≤ j) (hjN : j ≤ N)

include hb hd hj in
private lemma unbornFamily_of_card_eq (hN : 1 ≤ N) {A : Finset Cell} (hA : Unrelated A)
    (hc : A.card = N) (c : Cell) : unbornFamily μ b d N j A c = 0 := by
  classical
  unfold unbornFamily
  split_ifs with h
  · rw [real_atSize_of_card_eq μ (by linarith) _ (Finset.card_pos.1 (by omega)) hc,
      ite_eq_right (not_hasFamily hj fun a ha ↦ h.not_desc hA ha)]
  · rfl

include hb hd hq

private lemma pos_of_eq_div : 0 < q := by
  rw [hq]
  positivity

private lemma le_one_of_eq_div : q ≤ 1 := by
  rw [hq, div_le_one (by positivity)]
  linarith

include hp in
private lemma mul_one_add_of_eq_div : q * (1 + p) = 1 := by
  rw [hq, hp]
  field_simp

include hdb hp

/-- The probability that the tumour started from `A` reaches `N` cells. -/
private lemma real_atSize_true (hN : 1 ≤ N) {A : Finset Cell} (hA : Unrelated A)
    (hc : A.card ≤ N) :
    (noiseLaw μ).real (atSize b d N (fun _ ↦ True) A) = reachProb N p A.card := by
  have hbd : 0 < b + d := by linarith
  have hp0 : 0 ≤ p := hp ▸ div_nonneg hd hb.le
  have hp1 : p < 1 := hp ▸ (div_lt_one hb).2 hdb
  have hpN : 1 - p ^ N ≠ 0 := (sub_pos.2 (pow_lt_one₀ hp0 hp1 (by omega))).ne'
  have hq0 := pos_of_eq_div hb hd hq
  have hq1 := le_one_of_eq_div hb hd hq
  refine eq_of_step hq0 hq1 (𝒞 := Unrelated) (fun _ h ↦ h)
    (fun A hA i hi ↦ ⟨hA.divide hi, hA.erase i⟩) (M := 1) (r := fun _ ↦ 0)
    (Φ := fun A ↦ (noiseLaw μ).real (atSize b d N (fun _ ↦ True) A))
    (Ψ := fun A ↦ reachProb N p A.card)
    (fun A _ _ ↦ ?_) (fun A _ hc ↦ ?_) ?_ (fun A hA hc ↦ ?_) (fun A hA hne hc ↦ ?_)
    (fun A hA hne hc ↦ ?_) A hA hc
  · rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · have := reachProb_mem_Icc hp0 hp1 hc
    rw [abs_of_nonneg this.1]
    exact this.2
  · simp [atSize_empty hN, reachProb]
  · rw [real_atSize_of_card_eq μ hbd _ (Finset.card_pos.1 (by omega)) hc, hc]
    simp [reachProb, div_self hpN]
  · rw [add_zero]
    exact (regenerative_atSize hbd N _).real_eq μ hq0 hq1 hq
      (nullMeasurableSet_atSize μ hb hd hN _) hA hne hc
  · obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := ⟨A.card - 1, by have := hne.card_pos; omega⟩
    have h1 : ∀ i ∈ A, q * reachProb N p (divide i A).card +
        (1 - q) * reachProb N p (A.erase i).card = reachProb N p A.card := fun i hi ↦ by
      rw [card_divide hA hi, Finset.card_erase_of_mem hi, hn, Nat.add_sub_cancel]
      simp only [reachProb]
      field_simp
      linear_combination (p ^ n - p ^ (n + 1)) * mul_one_add_of_eq_div hb hd hp hq
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, add_zero]

/-- The probability that `j` cells are `c` or descend from it when the tumour started from `A`
first has `N` cells. -/
private lemma real_atSize_hasFamily (hj : 1 ≤ j) (hjN : j ≤ N) {c : Cell} {A : Finset Cell}
    (hA : NoAncestor c A) (hc : A.card ≤ N) :
    (noiseLaw μ).real (atSize b d N (HasFamily j c) A) = familyProb N p j c A := by
  classical
  have hbd : 0 < b + d := by linarith
  have hp0 : 0 ≤ p := hp ▸ div_nonneg hd hb.le
  have hp1 : p < 1 := hp ▸ (div_lt_one hb).2 hdb
  have hq0 := pos_of_eq_div hb hd hq
  have hq1 := le_one_of_eq_div hb hd hq
  refine eq_of_step hq0 hq1 (𝒞 := NoAncestor c) (fun _ h ↦ h.1) (fun A hA i hi ↦ hA.next hi)
    (M := 1) (r := fun _ ↦ 0) (Φ := fun A ↦ (noiseLaw μ).real (atSize b d N (HasFamily j c) A))
    (Ψ := familyProb N p j c)
    (fun A _ _ ↦ ?_) (fun A _ hc ↦ ?_) ?_ (fun A hA hc ↦ ?_) (fun A hA hne hc ↦ ?_)
    (fun A hA hne hc ↦ ?_) A hA hc
  · rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · have := absorptionProb_mem_Icc N hp0 hp1 j (N - j)
      ((numWith_add_not (IsDescendant c) A).trans_le hc)
    rw [familyProb, abs_of_nonneg this.1]
    exact this.2
  · have h0 : ∀ s : Cell → Prop, numWith s ∅ = 0 := fun s ↦ by simp [numWith]
    have h1 := (absorptionProb_spec N hp0 j (N - j)).left 0 (by omega)
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)] at h1
    simp [atSize_empty (hj.trans hjN), familyProb, h0, h1]
  · rw [real_atSize_of_card_eq μ hbd _ (Finset.card_pos.1 (by omega)) hc, familyProb,
      absorptionProb_of_add_eq hp0 hp1 hj hjN ((numWith_add_not _ A).trans hc)]
    simp only [hasFamily_coe]
  · rw [add_zero]
    exact (regenerative_atSize hbd N _).real_eq μ hq0 hq1 hq
      (nullMeasurableSet_atSize μ hb hd (hj.trans hjN) _) hA.1 hne hc
  · rw [add_zero]
    exact familyProb_step hp0 (mul_one_add_of_eq_div hb hd hp hq) hj hA hc

private lemma meanFamilies_card_step (x : ℕ → ℝ) {A : Finset Cell} (hA : Unrelated A)
    (hne : A.Nonempty) :
    A.card * meanFamilies N p x A.card =
      ∑ i ∈ A, (q * meanFamilies N p x (divide i A).card +
        (1 - q) * meanFamilies N p x (A.erase i).card) + A.card * (q * (2 * x A.card)) := by
  have hp1 : p < 1 := hp ▸ (div_lt_one hb).2 hdb
  have h1 : ∀ i ∈ A, q * meanFamilies N p x (divide i A).card +
      (1 - q) * meanFamilies N p x (A.erase i).card =
      q * meanFamilies N p x (A.card + 1) + (1 - q) * meanFamilies N p x (A.card - 1) :=
    fun i hi ↦ by rw [card_divide hA hi, Finset.card_erase_of_mem hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  linear_combination (A.card * q : ℝ) * meanFamilies_step (N := N) hp1 x hne.card_pos -
    (A.card * (meanFamilies N p x A.card - meanFamilies N p x (A.card - 1)) : ℝ) *
      mul_one_add_of_eq_div hb hd hp hq

include hj hjN

/-- The first-event equation of `unbornFamily`: a division bears two cells, each the only one of its
family. -/
private lemma unbornFamily_step {A : Finset Cell} (hA : Unrelated A) (hne : A.Nonempty)
    (hc : A.card < N) (c : Cell) :
    A.card * unbornFamily μ b d N j A c =
      ∑ i ∈ A, (q * (unbornFamily μ b d N j (divide i A) c +
          ((if c = (i.1, false :: i.2) then absorptionProb N p j (N - j) 1 A.card else 0) +
            (if c = (i.1, true :: i.2) then absorptionProb N p j (N - j) 1 A.card else 0))) +
        (1 - q) * unbornFamily μ b d N j (A.erase i) c) := by
  classical
  have hx : ∀ i ∈ A, ∀ x : Bool, (noiseLaw μ).real (atSize b d N (HasFamily j (i.1, x :: i.2))
      (divide i A)) = absorptionProb N p j (N - j) 1 A.card := by
    intro i hi x
    have hm : ((i.1, x :: i.2) : Cell) ∈ divide i A := mem_divide.2 (Or.inl ⟨x, rfl⟩)
    have hS : NoAncestor (i.1, x :: i.2) (divide i A) :=
      ⟨hA.divide hi, fun a ha h ↦ hA.divide hi a ha _ hm h⟩
    rw [real_atSize_hasFamily μ hb hd hdb hp hq hj hjN hS (by rw [card_divide hA hi]; omega),
      familyProb]
    have h1 := numWith_desc_self hS.1 hm
    have h2 := numWith_add_not (IsDescendant (i.1, x :: i.2)) (divide i A)
    rw [card_divide hA hi, h1] at h2
    rw [h1, show numWith (fun a ↦ ¬ IsDescendant (i.1, x :: i.2) a) (divide i A) = A.card by omega]
  by_cases h : Unborn A c
  · rw [show unbornFamily μ b d N j A c = (noiseLaw μ).real (atSize b d N (HasFamily j c) A) from
      ite_eq_left h, (regenerative_atSize (by linarith) N _).real_eq μ (pos_of_eq_div hb hd hq)
      (le_one_of_eq_div hb hd hq) hq (nullMeasurableSet_atSize μ hb hd (hj.trans hjN) _) hA hne hc]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 2
    · by_cases h1 : ∃ x : Bool, c = (i.1, x :: i.2)
      · obtain ⟨x, rfl⟩ := h1
        rw [hx i hi x, unbornFamily,
          ite_eq_right ((hA.divide hi).not_unborn (mem_divide.2 (Or.inl ⟨x, rfl⟩)))]
        cases x <;> simp
      · rw [ite_eq_right fun h3 ↦ h1 ⟨_, h3⟩, ite_eq_right fun h3 ↦ h1 ⟨_, h3⟩, add_zero, add_zero,
          unbornFamily, ite_eq_left (((unborn_iff_divide hi).1 h).resolve_right h1)]
    · by_cases h1 : Unborn (A.erase i) c
      · rw [unbornFamily, ite_eq_left h1]
      · rw [unbornFamily, ite_eq_right h1, atSize_hasFamily_eq_empty hj, measureReal_empty]
        obtain ⟨a, ha, hac, hne'⟩ := h
        obtain rfl : a = i := by
          by_contra hai
          exact h1 ⟨a, Finset.mem_erase.2 ⟨hai, ha⟩, hac, hne'⟩
        exact fun a' ha' c' h2 ↦ hA.not_desc ha ha' (desc_trans hac h2)
  · have h1 : ∀ i ∈ A, ¬ Unborn (divide i A) c ∧ ∀ x : Bool, c ≠ (i.1, x :: i.2) := fun i hi ↦
      ⟨fun h' ↦ h ((unborn_iff_divide hi).2 (Or.inl h')),
        fun x h' ↦ h ((unborn_iff_divide hi).2 (Or.inr ⟨x, h'⟩))⟩
    have h3 : ∀ i ∈ A, ¬ Unborn (A.erase i) c := fun i hi ⟨a, ha, h'⟩ ↦
      h ⟨a, Finset.mem_of_mem_erase ha, h'⟩
    rw [unbornFamily, ite_eq_right h, mul_zero]
    refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
    rw [unbornFamily, unbornFamily, ite_eq_right (h1 i hi).1, ite_eq_right (h3 i hi),
      ite_eq_right ((h1 i hi).2 _), ite_eq_right ((h1 i hi).2 _)]
    simp

/-- The mean number of cells unborn at time `0` whose family has `j` cells when the tumour started
from `A` first has `N` cells. -/
private lemma hasSum_unbornFamily {A : Finset Cell} (hA : Unrelated A) (hc : A.card ≤ N) :
    HasSum (unbornFamily μ b d N j A)
      (meanFamilies N p (absorptionProb N p j (N - j) 1) A.card) := by
  classical
  have hN1 : 1 ≤ N := hj.trans hjN
  have hp0 : 0 ≤ p := hp ▸ div_nonneg hd hb.le
  have hp1 : p < 1 := hp ▸ (div_lt_one hb).2 hdb
  have hq0 := pos_of_eq_div hb hd hq
  have hq1 := le_one_of_eq_div hb hd hq
  set x := absorptionProb N p j (N - j) 1 with hx
  set K := ∑ n ∈ Finset.range (N + 1), |meanFamilies N p x n| with hKdef
  have hK : ∀ n ≤ N, |meanFamilies N p x n| ≤ K := fun n hn ↦
    Finset.single_le_sum (f := fun n ↦ |meanFamilies N p x n|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hstep : ∀ A : Finset Cell, Unrelated A → A.Nonempty → A.card < N → _ := fun A hA hne _ ↦
    meanFamilies_card_step (N := N) hb hd hdb hp hq x hA hne
  -- finite partial sums are at most the claimed value
  have hfin : ∀ (C A : Finset Cell), Unrelated A → A.card ≤ N →
      ∑ c ∈ C, unbornFamily μ b d N j A c ≤ meanFamilies N p x A.card := by
    intro C A hA hc
    refine le_of_step hq0 hq1 (𝒞 := Unrelated) (fun _ h ↦ h)
      (fun A hA i hi ↦ ⟨hA.divide hi, hA.erase i⟩) (M := C.card + K)
      (r := fun A ↦ A.card * (q * (2 * x A.card)))
      (Φ := fun A ↦ ∑ c ∈ C, unbornFamily μ b d N j A c) (Ψ := fun A ↦ meanFamilies N p x A.card)
      (fun A _ hc ↦ ?_) (fun A _ hc ↦ ?_) ?_ (fun A hA hc ↦ ?_) (fun A hA hne hc ↦ ?_)
      (fun A hA hne hc ↦ (hstep A hA hne hc).ge) A hA hc
    · rw [abs_of_nonneg (Finset.sum_nonneg fun c _ ↦ unbornFamily_nonneg μ N j A c)]
      have h1 : ∑ c ∈ C, unbornFamily μ b d N j A c ≤ C.card := by
        simpa using Finset.sum_le_sum fun c (_ : c ∈ C) ↦
          unbornFamily_le_one (b := b) (d := d) μ N j A c
      linarith [(abs_nonneg _).trans (hK _ hc)]
    · linarith [hK _ hc, Nat.cast_nonneg (α := ℝ) C.card]
    · simp [unbornFamily_empty, meanFamilies_zero]
    · rw [Finset.sum_eq_zero fun c _ ↦ unbornFamily_of_card_eq μ hb hd hj hN1 hA hc c, hc,
        meanFamilies_self hp0 hp1 hN1]
    · rw [Finset.mul_sum, Finset.sum_congr rfl fun c _ ↦
        unbornFamily_step μ hb hd hdb hp hq hj hjN hA hne hc c, Finset.sum_comm,
        ← nsmul_eq_mul A.card, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      have h2 : ∀ (s : Prop) [Decidable s], (if s then x A.card else 0) ≤ x A.card := fun s _ ↦ by
        split_ifs
        exacts [le_rfl, (absorptionProb_mem_Icc N hp0 hp1 j (N - j) (by omega)).1]
      linear_combination q * h2 ((i.1, false :: i.2) ∈ C) + q * h2 ((i.1, true :: i.2) ∈ C)
  have hsum : ∀ A : Finset Cell, Unrelated A → A.card ≤ N →
      Summable (unbornFamily μ b d N j A) := fun A hA hc ↦
    summable_of_sum_le (fun c ↦ unbornFamily_nonneg μ N j A c) fun C ↦ hfin C A hA hc
  have key : ∑' c, unbornFamily μ b d N j A c = meanFamilies N p x A.card := by
    refine eq_of_step hq0 hq1 (𝒞 := Unrelated) (fun _ h ↦ h)
      (fun A hA i hi ↦ ⟨hA.divide hi, hA.erase i⟩) (M := K)
      (Φ := fun A ↦ ∑' c, unbornFamily μ b d N j A c) (Ψ := fun A ↦ meanFamilies N p x A.card)
      (fun A hA hc ↦ ?_) (fun A _ hc ↦ hK _ hc) ?_ (fun A hA hc ↦ ?_) (fun A hA hne hc ↦ ?_)
      hstep A hA hc
    · rw [abs_of_nonneg (tsum_nonneg fun c ↦ unbornFamily_nonneg μ N j A c)]
      exact ((hsum A hA hc).tsum_le_of_sum_le fun C ↦ hfin C A hA hc).trans
        ((le_abs_self _).trans (hK _ hc))
    · simp [unbornFamily_empty, meanFamilies_zero]
    · simp only [unbornFamily_of_card_eq μ hb hd hj hN1 hA hc, tsum_zero, hc,
        meanFamilies_self hp0 hp1 hN1]
    · have h1 := (hsum A hA hc.le).hasSum.mul_left (A.card : ℝ)
      have h2 := hasSum_sum fun i (hi : i ∈ A) ↦
        (((hsum _ (hA.divide hi) (by rw [card_divide hA hi]; omega)).hasSum.add
          ((hasSum_ite_eq (i.1, false :: i.2) (x A.card)).add
            (hasSum_ite_eq (i.1, true :: i.2) (x A.card)))).mul_left q).add
          ((hsum _ (hA.erase i) (Finset.card_erase_le.trans hc.le)).hasSum.mul_left (1 - q))
      rw [funext fun c ↦ unbornFamily_step μ hb hd hdb hp hq hj hjN hA hne hc c] at h1
      rw [h1.unique h2, ← nsmul_eq_mul A.card, ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact key ▸ (hsum A hA hc).hasSum

end Params

/-! ### The mutation counts -/

/-- Redrawing the mutation count of one cell keeps the law of the noise. -/
private lemma measurePreserving_mutations (c : Cell) :
    MeasurePreserving (fun z : Noise × ℕ ↦ Function.update z.1 c ((z.1 c).1, (z.1 c).2.1, z.2))
      ((noiseLaw μ).prod μ) (noiseLaw μ) := by
  set ν : Measure CellNoise := (volume : Measure I).prod ((volume : Measure I).prod μ)
  have hΨ : MeasurePreserving (fun z : Noise × CellNoise ↦ Function.update z.1 c z.2)
      ((noiseLaw μ).prod ν) (noiseLaw μ) := measurePreserving_update ν c
  have hπ : MeasurePreserving (fun z : CellNoise × ℕ ↦ ((z.1.1, z.1.2.1, z.2) : CellNoise))
      (ν.prod μ) ν :=
    (measurePreserving_prodAssoc (volume : Measure I) (volume : Measure I) μ).comp
      (((MeasurePreserving.id (volume : Measure I)).prod measurePreserving_fst).prod
        (MeasurePreserving.id μ))
  have hm : Measurable fun z : Noise × ℕ ↦
      Function.update z.1 c ((z.1 c).1, (z.1 c).2.1, z.2) :=
    hΨ.measurable.comp (measurable_fst.prodMk (by fun_prop))
  have h1 := hΨ.prod (MeasurePreserving.id μ)
  have h2 := hΨ.comp (((MeasurePreserving.id (noiseLaw μ)).prod hπ).comp
    (measurePreserving_prodAssoc (noiseLaw μ) ν μ))
  refine ⟨hm, ?_⟩
  rw [← h1.map_eq, Measure.map_map hm h1.measurable]
  refine Eq.trans (congrArg (Measure.map · _) (funext fun z ↦ ?_)) h2.map_eq
  simp [Function.comp_def, MeasurableEquiv.prodAssoc]

private lemma measurable_newMutations (c : Cell) :
    Measurable fun ω : Noise ↦ (newMutations ω c : ℝ≥0∞) :=
  (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp
    (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply c)))

/-- On an event that does not depend on the mutation count of `c`, the mean of that count is
`∫ n dμ` times the probability of the event. -/
private lemma lintegral_newMutations {E : Set Noise} (hE : NullMeasurableSet E (noiseLaw μ))
    (c : Cell)
    (hEc : ∀ (ω : Noise) (k : ℕ), Function.update ω c ((ω c).1, (ω c).2.1, k) ∈ E ↔ ω ∈ E) :
    ∫⁻ ω, E.indicator (fun ω ↦ (newMutations ω c : ℝ≥0∞)) ω ∂(noiseLaw μ) =
      (∫⁻ n, (n : ℝ≥0∞) ∂μ) * noiseLaw μ E := by
  have hΘ := measurePreserving_mutations μ c
  have hf : AEMeasurable (E.indicator fun ω ↦ (newMutations ω c : ℝ≥0∞)) (noiseLaw μ) :=
    (measurable_newMutations c).aemeasurable.indicator₀ hE
  calc ∫⁻ ω, E.indicator (fun ω ↦ (newMutations ω c : ℝ≥0∞)) ω ∂(noiseLaw μ)
      = ∫⁻ z : Noise × ℕ, E.indicator 1 z.1 * (z.2 : ℝ≥0∞) ∂((noiseLaw μ).prod μ) := by
        rw [← hΘ.map_eq] at hf
        conv_lhs => rw [← hΘ.map_eq]
        rw [lintegral_map' hf hΘ.measurable.aemeasurable]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z.1 ∈ E
        · rw [Set.indicator_of_mem ((hEc z.1 z.2).2 hz), Set.indicator_of_mem hz]
          simp [newMutations]
        · rw [Set.indicator_of_notMem (mt (hEc z.1 z.2).1 hz), Set.indicator_of_notMem hz,
            zero_mul]
    _ = _ := by
        rw [lintegral_prod_mul (f := E.indicator (1 : Noise → ℝ≥0∞)) (g := fun n : ℕ ↦ (n : ℝ≥0∞))
          (aemeasurable_const.indicator₀ hE) measurable_from_nat.aemeasurable,
          lintegral_indicator_one₀ hE, mul_comm]

/-! ### The expected spectrum -/

/-- **The expected fixed-size spectrum of the whole tumour** (Gunnarsson–Leder–Foo,
Proposition 2(2), eq. (22)). Let `P` be birth–death parameters (`0 ≤ d₀ < r₀`, `p₀ = d₀ / r₀`,
`q₀ = 1 - p₀`), let `μ` be a probability law on `ℕ` for the number of new mutations of each
daughter cell, with mean `∫ n dμ = w / 2`, and let `τ_N = inf {t ≥ 0 | Z₀(t) = N}`. For `N ≥ 2`
and `1 ≤ j ≤ N`, the expected number of mutations carried by exactly `j` cells at time `τ_N`,
conditioned on `τ_N < ∞`, is
`E[S_j(τ_N) | τ_N < ∞] = (w / q₀) ∑_{k=1}^{N-1} (1 - p₀^{N-k}) h^{(j,N-j)}_{(1,k)}`, where
`h^{(j,N-j)} = absorptionProb N p₀ j (N - j)` is the unique solution on
`S_N = {(ℓ, m) | ℓ + m ≤ N}` of the harmonic system (23) with the boundary conditions (52)
(`IsFixedSizeHarmonic`, `eq_absorptionProb`). Without cell death (`d₀ = 0`, so `p₀ = 0` and
`q₀ = 1`) the right side is `w N / (j (j+1))` for `1 ≤ j ≤ N - 1` (`fixedSizeSpectrum_zero`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2), eqs. (22)
and (23), and Appendix B, eq. (52). -/
public theorem lintegral_siteFrequencySpectrum_hittingTime
    (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℝ)
    (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2)) {N j : ℕ} (hN : 2 ≤ N) (hj : 1 ≤ j)
    (hjN : j ≤ N) :
    ∫⁻ ω, P.siteFrequencySpectrum ω (P.hittingTime ω N) j ∂(noiseLaw μ)[|P.reachesSize N] =
      ENNReal.ofReal (w / P.survivalProb * fixedSizeSpectrum N P.extinctionProb j) := by
  classical
  set b := P.divisionRate with hbdef
  set d := P.deathRate with hddef
  have hb : 0 < b := P.divisionRate_pos
  have hd : 0 ≤ d := P.deathRate_nonneg
  have hdb : d < b := P.deathRate_lt_divisionRate
  set p := P.extinctionProb with hpdef
  have hp : p = d / b := rfl
  have hp0 : 0 ≤ p := P.extinctionProb_mem_Ico.1
  have hp1 : p < 1 := P.extinctionProb_mem_Ico.2
  have hN1 : 1 ≤ N := by omega
  have hpN : 0 < 1 - p ^ N := sub_pos.2 (pow_lt_one₀ hp0 hp1 (by omega))
  set root : Finset Cell := {(0, [])} with hroot
  have hcard : root.card = 1 := Finset.card_singleton _
  have hrel : Unrelated root := fun a ha a' ha' _ ↦ by
    rw [hroot, Finset.mem_singleton] at ha ha'
    rw [ha, ha']
  have hnull : ∀ Q, NullMeasurableSet (atSize b d N Q root) (noiseLaw μ) := fun Q ↦
    nullMeasurableSet_atSize μ hb hd hN1 Q root hrel (by omega)
  have htimes : ∀ ω, {t : ℝ | 0 ≤ t ∧ P.population ω t = N} = sizeTimes b d N root ω := fun ω ↦ by
    simp only [sizeTimes, hroot, aliveFrom_founder]
    rfl
  have hreach : P.reachesSize N = atSize b d N (fun _ ↦ True) root := by
    ext ω
    change {t : ℝ | 0 ≤ t ∧ P.population ω t = N}.Nonempty ↔
      (sizeTimes b d N root ω).Nonempty ∧ True
    rw [htimes, and_true]
  have hRnull : NullMeasurableSet (P.reachesSize N) (noiseLaw μ) := hreach ▸ hnull _
  have hRprob : noiseLaw μ (P.reachesSize N) = ENNReal.ofReal (reachProb N p 1) := by
    rw [hreach, ← ofReal_measureReal, real_atSize_true μ hb hd hdb hp rfl hN1 hrel (by omega),
      hcard]
  have hfam : ∀ (ω : Noise) (c : Cell), ω ∈ P.reachesSize N →
      (P.cloneSize ω (P.hittingTime ω N) c = j ↔ ω ∈ atSize b d N (HasFamily j c) root) := by
    intro ω c hω
    rw [hreach] at hω
    have h1 : P.hittingTime ω N = sInf (sizeTimes b d N root ω) := by
      rw [← htimes]
      rfl
    have h2 : P.cloneSize ω (P.hittingTime ω N) c = {c' | c' ∈ aliveFrom b d root ω
        (sInf (sizeTimes b d N root ω)) ∧ IsDescendant c c'}.encard := by
      rw [h1, hroot, aliveFrom_founder]
      rfl
    rw [h2]
    exact (and_iff_right hω.1).symm
  have hterm : ∀ ω, (P.reachesSize N).indicator
      (fun ω ↦ P.siteFrequencySpectrum ω (P.hittingTime ω N) j) ω =
      ∑' c : Cell, if c.2 ≠ [] then (atSize b d N (HasFamily j c) root).indicator
        (fun ω ↦ (newMutations ω c : ℝ≥0∞)) ω else 0 := by
    intro ω
    by_cases hω : ω ∈ P.reachesSize N
    · rw [Set.indicator_of_mem hω, BirthDeathParams.siteFrequencySpectrum]
      refine tsum_congr fun c ↦ ?_
      by_cases h1 : c.2 = []
      · simp [h1]
      · by_cases h2 : ω ∈ atSize b d N (HasFamily j c) root
        · rw [Set.indicator_of_mem h2, ite_eq_left h1, ite_eq_left ⟨h1, (hfam ω c hω).2 h2⟩]
        · rw [Set.indicator_of_notMem h2, ite_self,
            ite_eq_right fun h3 ↦ h2 ((hfam ω c hω).1 h3.2)]
    · rw [Set.indicator_of_notMem hω]
      refine (tsum_eq_zero_iff.2 fun c ↦ ?_).symm
      have h : ω ∉ atSize b d N (HasFamily j c) root := fun h ↦ hω (by
        rw [hreach]
        exact ⟨h.1, trivial⟩)
      rw [Set.indicator_of_notMem h, ite_self]
  have hunborn : ∀ c, Unborn root c ↔ c.1 = 0 ∧ c.2 ≠ [] := fun c ↦ by
    simp only [Unborn, hroot, Finset.mem_singleton, exists_eq_left, IsDescendant]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (Prod.ext h1.symm h3.symm)⟩, fun ⟨h1, h2⟩ ↦
      ⟨⟨h1, List.nil_suffix⟩, fun h3 ↦ h2 (by rw [← h3])⟩⟩
  have hint : ∀ c : Cell, ∫⁻ ω, (if c.2 ≠ [] then (atSize b d N (HasFamily j c) root).indicator
      (fun ω ↦ (newMutations ω c : ℝ≥0∞)) ω else 0) ∂(noiseLaw μ) =
      ENNReal.ofReal (w / 2) * ENNReal.ofReal (unbornFamily μ b d N j root c) := by
    intro c
    by_cases h1 : c.2 = []
    · simp [h1, unbornFamily, hunborn]
    · simp only [h1, ne_eq, not_false_eq_true, ite_true]
      rw [lintegral_newMutations μ (hnull _) c fun ω k ↦ mem_atSize_congr fun c' _ ↦ ?_, hμ]
      · congr 1
        by_cases h2 : c.1 = 0
        · rw [unbornFamily, ite_eq_left ((hunborn c).2 ⟨h2, h1⟩), ofReal_measureReal]
        · rw [unbornFamily, ite_eq_right (mt (hunborn c).1 fun h ↦ h2 h.1),
            atSize_hasFamily_eq_empty hj, measure_empty, ENNReal.ofReal_zero]
          intro a ha c' h3 h4
          rw [hroot, Finset.mem_singleton] at ha
          subst ha
          exact h2 (h3.1.symm.trans h4.1)
      · by_cases hc' : c' = c
        · subst hc'
          simp
        · simp [hc']
  have hsum := hasSum_unbornFamily μ hb hd hdb hp rfl hj hjN hrel (by omega : root.card ≤ N)
  have hr : 0 < reachProb N p 1 := by
    rw [reachProb, pow_one]
    exact div_pos (sub_pos.2 hp1) hpN
  have hG : 0 ≤ 2 * (weightedSum p (absorptionProb N p j (N - j) 1) N / (1 - p ^ N)) := by
    rw [← meanFamilies_one hp1, ← hcard]
    exact hsum.nonneg fun c ↦ unbornFamily_nonneg μ N j root c
  have hspec : fixedSizeSpectrum N p j = weightedSum p (absorptionProb N p j (N - j) 1) N := by
    rw [fixedSizeSpectrum, weightedSum]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega)
      fun _ _ ↦ rfl
  rw [ProbabilityTheory.cond, lintegral_smul_measure, ← lintegral_indicator₀ hRnull,
    lintegral_congr hterm, lintegral_tsum, tsum_congr hint, ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun c ↦ unbornFamily_nonneg μ N j root c) hsum.summable,
    hsum.tsum_eq, hRprob, hcard, meanFamilies_one hp1, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_mul' hG, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le)]
  · congr 1
    have h1 : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
    rw [hspec, reachProb, pow_one, BirthDeathParams.survivalProb, ← hpdef]
    field_simp
  · intro c
    split_ifs
    · exact (measurable_newMutations c).aemeasurable.indicator₀ (hnull _)
    · exact aemeasurable_const

end WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted
