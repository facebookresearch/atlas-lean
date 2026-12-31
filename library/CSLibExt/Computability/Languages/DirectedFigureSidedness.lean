/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.DirectedFigure
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

/-!
# Open-half-plane characterization of two-sided directed figure codes

We prove that a finite directed figure code `X` is two-sided if and only if no open half-plane
bounded by a line through the origin contains all translation vectors of elements of `X`.
-/

public section

open scoped BigOperators

namespace Cslib.DirectedFigure

private def vR {α : Type*} [Finite α] [Nonempty α] (x : UpToTranslation α) : ℝ × ℝ :=
  ((x.translationVector.1 : ℝ), (x.translationVector.2 : ℝ))

private def det2Z (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

private lemma nat_zero_combo_of_two_pos {a b : ℤ × ℤ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsum : t₁ • ((a.1 : ℝ), (a.2 : ℝ)) + t₂ • ((b.1 : ℝ), (b.2 : ℝ)) = 0) :
    ∃ n₁ n₂ : ℕ, (n₁ ≠ 0 ∨ n₂ ≠ 0) ∧ n₁ • a + n₂ • b = 0 := by
  have h1 : t₁ * (a.1 : ℝ) + t₂ * (b.1 : ℝ) = 0 := by
    simpa using congrArg Prod.fst hsum
  have h2 : t₁ * (a.2 : ℝ) + t₂ * (b.2 : ℝ) = 0 := by
    simpa using congrArg Prod.snd hsum
  have hdet : a.1 * b.2 = a.2 * b.1 := by
    have hR : (a.1 : ℝ) * (b.2 : ℝ) = (a.2 : ℝ) * (b.1 : ℝ) := by
      have : t₂ * ((a.1 : ℝ) * (b.2 : ℝ) - (a.2 : ℝ) * (b.1 : ℝ)) = 0 := by
        linear_combination (a.1 : ℝ) * h2 - (a.2 : ℝ) * h1
      linarith [(mul_eq_zero.mp this).resolve_left ht₂.ne']
    exact_mod_cast hR
  by_cases ha1 : a.1 ≠ 0
  · refine ⟨b.1.natAbs, a.1.natAbs, Or.inr (Int.natAbs_ne_zero.mpr ha1), ?_⟩
    have hb1_ne : b.1 ≠ 0 := by
      intro hz; rw [hz, Int.cast_zero, mul_zero, add_zero] at h1
      exact ha1 (by exact_mod_cast (mul_eq_zero.mp h1).resolve_left ht₁.ne')
    have hsame : (b.1.natAbs : ℤ) * a.1 + (a.1.natAbs : ℤ) * b.1 = 0 := by
      have ha1R : (a.1 : ℝ) ≠ 0 := by exact_mod_cast ha1
      have hsign : (a.1 < 0 ∧ 0 < b.1) ∨ (0 < a.1 ∧ b.1 < 0) := by
        rcases lt_or_gt_of_ne ha1 with ha | ha
        · left; refine ⟨ha, ?_⟩
          have : (a.1 : ℝ) < 0 := by exact_mod_cast ha
          have : (b.1 : ℝ) > 0 := by nlinarith
          exact_mod_cast this
        · right; refine ⟨ha, ?_⟩
          have : (a.1 : ℝ) > 0 := by exact_mod_cast ha
          have : (b.1 : ℝ) < 0 := by nlinarith
          exact_mod_cast this
      rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [Int.natAbs_of_nonneg hb.le, show (a.1.natAbs : ℤ) = -a.1 by omega]; ring
      · rw [show (b.1.natAbs : ℤ) = -b.1 by omega, Int.natAbs_of_nonneg ha.le]; ring
    apply Prod.ext
    · change (b.1.natAbs : ℤ) * a.1 + (a.1.natAbs : ℤ) * b.1 = 0; exact hsame
    · change (b.1.natAbs : ℤ) * a.2 + (a.1.natAbs : ℤ) * b.2 = 0
      have hmul : a.1 * ((b.1.natAbs : ℤ) * a.2 + (a.1.natAbs : ℤ) * b.2) = 0 := by
        calc a.1 * ((b.1.natAbs : ℤ) * a.2 + (a.1.natAbs : ℤ) * b.2)
            = (b.1.natAbs : ℤ) * a.1 * a.2 + (a.1.natAbs : ℤ) * (a.1 * b.2) := by ring
          _ = (b.1.natAbs : ℤ) * a.1 * a.2 + (a.1.natAbs : ℤ) * (a.2 * b.1) := by rw [hdet]
          _ = a.2 * ((b.1.natAbs : ℤ) * a.1 + (a.1.natAbs : ℤ) * b.1) := by ring
          _ = 0 := by rw [hsame, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left ha1
  · push Not at ha1
    by_cases ha2 : a.2 ≠ 0
    · refine ⟨b.2.natAbs, a.2.natAbs, Or.inr (Int.natAbs_ne_zero.mpr ha2), ?_⟩
      have hb1 : b.1 = 0 := by
        rw [ha1, Int.cast_zero, mul_zero, zero_add] at h1
        exact_mod_cast (mul_eq_zero.mp h1).resolve_left ht₂.ne'
      have hsame : (b.2.natAbs : ℤ) * a.2 + (a.2.natAbs : ℤ) * b.2 = 0 := by
        rcases lt_or_gt_of_ne ha2 with ha | ha
        · have : (a.2 : ℝ) < 0 := by exact_mod_cast ha
          have hbR : (b.2 : ℝ) > 0 := by nlinarith
          have hb : 0 < b.2 := by exact_mod_cast hbR
          rw [Int.natAbs_of_nonneg hb.le, show (a.2.natAbs : ℤ) = -a.2 by omega]; ring
        · have : (a.2 : ℝ) > 0 := by exact_mod_cast ha
          have hbR : (b.2 : ℝ) < 0 := by nlinarith
          have hb : b.2 < 0 := by exact_mod_cast hbR
          rw [show (b.2.natAbs : ℤ) = -b.2 by omega, Int.natAbs_of_nonneg ha.le]; ring
      apply Prod.ext
      · change (b.2.natAbs : ℤ) * a.1 + (a.2.natAbs : ℤ) * b.1 = 0; simp [ha1, hb1]
      · change (b.2.natAbs : ℤ) * a.2 + (a.2.natAbs : ℤ) * b.2 = 0; exact hsame
    · push Not at ha2
      refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      apply Prod.ext <;> simp [ha1, ha2]

private lemma nat_zero_combo_of_three_pos {a b c : ℤ × ℤ} {t₁ t₂ t₃ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht₃ : 0 < t₃)
    (hsum : t₁ • ((a.1 : ℝ), (a.2 : ℝ)) + t₂ • ((b.1 : ℝ), (b.2 : ℝ)) +
      t₃ • ((c.1 : ℝ), (c.2 : ℝ)) = 0) :
    ∃ n₁ n₂ n₃ : ℕ, (n₁ ≠ 0 ∨ n₂ ≠ 0 ∨ n₃ ≠ 0) ∧
      n₁ • a + n₂ • b + n₃ • c = 0 := by
  have h1 : t₁ * (a.1 : ℝ) + t₂ * (b.1 : ℝ) + t₃ * (c.1 : ℝ) = 0 := by
    simpa using congrArg Prod.fst hsum
  have h2 : t₁ * (a.2 : ℝ) + t₂ * (b.2 : ℝ) + t₃ * (c.2 : ℝ) = 0 := by
    simpa using congrArg Prod.snd hsum
  let d₁ : ℤ := det2Z b c
  let d₂ : ℤ := det2Z c a
  let d₃ : ℤ := det2Z a b
  have h12 : t₁ * (d₂ : ℝ) = t₂ * (d₁ : ℝ) := by
    simp only [d₁, d₂, det2Z, Int.cast_sub, Int.cast_mul]
    linear_combination (c.1 : ℝ) * h2 - (c.2 : ℝ) * h1
  have h23 : t₂ * (d₃ : ℝ) = t₃ * (d₂ : ℝ) := by
    simp only [d₂, d₃, det2Z, Int.cast_sub, Int.cast_mul]
    linear_combination (a.1 : ℝ) * h2 - (a.2 : ℝ) * h1
  have hcramer : d₁ • a + d₂ • b + d₃ • c = 0 := by
    apply Prod.ext
    · change d₁ * a.1 + d₂ * b.1 + d₃ * c.1 = 0
      simp only [d₁, d₂, d₃, det2Z]; ring
    · change d₁ * a.2 + d₂ * b.2 + d₃ * c.2 = 0
      simp only [d₁, d₂, d₃, det2Z]; ring
  by_cases hd₁ : d₁ = 0
  · have hd₂ : d₂ = 0 := by
      have : t₁ * (d₂ : ℝ) = 0 := by rw [h12, hd₁, Int.cast_zero, mul_zero]
      exact_mod_cast (mul_eq_zero.mp this).resolve_left ht₁.ne'
    have hd₃ : d₃ = 0 := by
      have : t₂ * (d₃ : ℝ) = 0 := by rw [h23, hd₂, Int.cast_zero, mul_zero]
      exact_mod_cast (mul_eq_zero.mp this).resolve_left ht₂.ne'
    by_cases ha0 : a = 0
    · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [ha0]⟩
    · by_cases hb0 : b = 0
      · exact ⟨0, 1, 0, Or.inr (Or.inl one_ne_zero), by simp [hb0]⟩
      · have hcol (k : ℤ × ℤ) (hk : det2Z a k = 0) :
            ∃ r : ℝ, (k.1 : ℝ) = r * (a.1 : ℝ) ∧ (k.2 : ℝ) = r * (a.2 : ℝ) := by
          by_cases ha1 : a.1 ≠ 0
          · refine ⟨(k.1 : ℝ) / (a.1 : ℝ), ?_, ?_⟩
            · have ha1R : (a.1 : ℝ) ≠ 0 := by exact_mod_cast ha1
              field_simp [ha1R]
            · have ha1R : (a.1 : ℝ) ≠ 0 := by exact_mod_cast ha1
              have hkR : (a.1 : ℝ) * (k.2 : ℝ) = (a.2 : ℝ) * (k.1 : ℝ) := by
                have : (a.1 : ℝ) * (k.2 : ℝ) - (a.2 : ℝ) * (k.1 : ℝ) = 0 := by
                  simpa [det2Z] using congrArg (Int.cast (R := ℝ)) hk
                linarith
              field_simp [ha1R]; linarith
          · push Not at ha1
            have ha2 : a.2 ≠ 0 := fun h => ha0 (Prod.ext ha1 h)
            have ha2R : (a.2 : ℝ) ≠ 0 := by exact_mod_cast ha2
            refine ⟨(k.2 : ℝ) / (a.2 : ℝ), ?_, ?_⟩
            · have hk1 : a.2 * k.1 = 0 := by
                have : a.1 * k.2 - a.2 * k.1 = 0 := hk; rw [ha1] at this; linarith
              simp [ha1, (mul_eq_zero.mp hk1).resolve_left ha2]
            · field_simp [ha2R]
        obtain ⟨rb, hrb1, hrb2⟩ := hcol b hd₃
        have hrb_ne : rb ≠ 0 := by
          intro hz; apply hb0; apply Prod.ext
          · exact_mod_cast (by simpa [hz] using hrb1)
          · exact_mod_cast (by simpa [hz] using hrb2)
        rcases lt_or_gt_of_ne hrb_ne with hneg | hpos
        · obtain ⟨n₁, n₂, hn, heq⟩ := nat_zero_combo_of_two_pos (a := a) (b := b)
            (t₁ := -rb) (t₂ := 1) (by linarith) one_pos (by
              apply Prod.ext
              · change (-rb) * (a.1 : ℝ) + 1 * (b.1 : ℝ) = 0; linarith
              · change (-rb) * (a.2 : ℝ) + 1 * (b.2 : ℝ) = 0; linarith)
          exact ⟨n₁, n₂, 0, Or.elim hn Or.inl (fun h => Or.inr (Or.inl h)),
            by simpa using heq⟩
        · obtain ⟨n₁, n₃, hn, heq⟩ := nat_zero_combo_of_two_pos (a := a) (b := c)
            (t₁ := t₁ + t₂ * rb) (t₂ := t₃) (by nlinarith) ht₃ (by
              apply Prod.ext
              · change (t₁ + t₂ * rb) * (a.1 : ℝ) + t₃ * (c.1 : ℝ) = 0; nlinarith
              · change (t₁ + t₂ * rb) * (a.2 : ℝ) + t₃ * (c.2 : ℝ) = 0; nlinarith)
          exact ⟨n₁, 0, n₃, Or.elim hn Or.inl (fun h => Or.inr (Or.inr h)),
            by simpa using heq⟩
  · rcases lt_or_gt_of_ne hd₁ with hneg | hpos
    · have hd₁R : (d₁ : ℝ) < 0 := by exact_mod_cast hneg
      have hd₂R : (d₂ : ℝ) < 0 := by nlinarith
      have hd₃R : (d₃ : ℝ) < 0 := by nlinarith
      have hd₂ : d₂ < 0 := by exact_mod_cast hd₂R
      have hd₃ : d₃ < 0 := by exact_mod_cast hd₃R
      refine ⟨d₁.natAbs, d₂.natAbs, d₃.natAbs, Or.inl (Int.natAbs_ne_zero.mpr hd₁), ?_⟩
      have heq := congrArg Neg.neg hcramer
      rw [neg_zero] at heq
      have h1' : (d₁.natAbs : ℤ) = -d₁ := by omega
      have h2' : (d₂.natAbs : ℤ) = -d₂ := by omega
      have h3' : (d₃.natAbs : ℤ) = -d₃ := by omega
      apply Prod.ext
      · change (d₁.natAbs : ℤ) * a.1 + (d₂.natAbs : ℤ) * b.1 +
          (d₃.natAbs : ℤ) * c.1 = 0
        rw [h1', h2', h3']; have := congrArg Prod.fst heq
        simpa [add_comm, add_left_comm, add_assoc] using this
      · change (d₁.natAbs : ℤ) * a.2 + (d₂.natAbs : ℤ) * b.2 +
          (d₃.natAbs : ℤ) * c.2 = 0
        rw [h1', h2', h3']; have := congrArg Prod.snd heq
        simpa [add_comm, add_left_comm, add_assoc] using this
    · have hd₁R : 0 < (d₁ : ℝ) := by exact_mod_cast hpos
      have hd₂R : 0 < (d₂ : ℝ) := by nlinarith
      have hd₃R : 0 < (d₃ : ℝ) := by nlinarith
      have hd₂ : 0 < d₂ := by exact_mod_cast hd₂R
      have hd₃ : 0 < d₃ := by exact_mod_cast hd₃R
      refine ⟨d₁.natAbs, d₂.natAbs, d₃.natAbs, Or.inl (Int.natAbs_ne_zero.mpr hd₁), ?_⟩
      apply Prod.ext
      · change (d₁.natAbs : ℤ) * a.1 + (d₂.natAbs : ℤ) * b.1 +
          (d₃.natAbs : ℤ) * c.1 = 0
        rw [Int.natAbs_of_nonneg hpos.le, Int.natAbs_of_nonneg hd₂.le,
          Int.natAbs_of_nonneg hd₃.le]
        exact congrArg Prod.fst hcramer
      · change (d₁.natAbs : ℤ) * a.2 + (d₂.natAbs : ℤ) * b.2 +
          (d₃.natAbs : ℤ) * c.2 = 0
        rw [Int.natAbs_of_nonneg hpos.le, Int.natAbs_of_nonneg hd₂.le,
          Int.natAbs_of_nonneg hd₃.le]
        exact congrArg Prod.snd hcramer

private lemma exists_dep_three_pos (u v w : ℝ × ℝ) :
    ∃ l₁ l₂ l₃ : ℝ, (0 < l₁ ∨ 0 < l₂ ∨ 0 < l₃) ∧
      l₁ • u + l₂ • v + l₃ • w = 0 := by
  let d₁ : ℝ := v.1 * w.2 - v.2 * w.1
  let d₂ : ℝ := w.1 * u.2 - w.2 * u.1
  let d₃ : ℝ := u.1 * v.2 - u.2 * v.1
  have hrel : d₁ • u + d₂ • v + d₃ • w = 0 := by
    apply Prod.ext
    · change d₁ * u.1 + d₂ * v.1 + d₃ * w.1 = 0; simp only [d₁, d₂, d₃]; ring
    · change d₁ * u.2 + d₂ * v.2 + d₃ * w.2 = 0; simp only [d₁, d₂, d₃]; ring
  have hmk (l₁ l₂ l₃ : ℝ) (hne : l₁ ≠ 0 ∨ l₂ ≠ 0 ∨ l₃ ≠ 0)
      (h : l₁ • u + l₂ • v + l₃ • w = 0) :
      ∃ a b c : ℝ, (0 < a ∨ 0 < b ∨ 0 < c) ∧ a • u + b • v + c • w = 0 := by
    by_cases hp : 0 < l₁ ∨ 0 < l₂ ∨ 0 < l₃
    · exact ⟨l₁, l₂, l₃, hp, h⟩
    · refine ⟨-l₁, -l₂, -l₃, ?_, ?_⟩
      · push Not at hp; rcases hne with h1 | h2 | h3
        · exact Or.inl (by linarith [lt_of_le_of_ne hp.1 h1])
        · exact Or.inr (Or.inl (by linarith [lt_of_le_of_ne hp.2.1 h2]))
        · exact Or.inr (Or.inr (by linarith [lt_of_le_of_ne hp.2.2 h3]))
      · have := congrArg Neg.neg h
        simpa [neg_add, add_comm, add_left_comm, add_assoc] using this
  by_cases hd : d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0
  · exact hmk d₁ d₂ d₃ hd hrel
  · push Not at hd
    by_cases hu1 : u.1 ≠ 0
    · refine hmk (-v.1) u.1 0 (Or.inr (Or.inl hu1)) ?_
      apply Prod.ext
      · change (-v.1) * u.1 + u.1 * v.1 + 0 * w.1 = 0; ring
      · change (-v.1) * u.2 + u.1 * v.2 + 0 * w.2 = 0; linarith [hd.2.2]
    · push Not at hu1
      by_cases hu2 : u.2 ≠ 0
      · refine hmk (-v.2) u.2 0 (Or.inr (Or.inl hu2)) ?_
        apply Prod.ext
        · change (-v.2) * u.1 + u.2 * v.1 + 0 * w.1 = 0
          have h3 : u.1 * v.2 - u.2 * v.1 = 0 := hd.2.2
          rw [hu1] at h3 ⊢; linarith
        · change (-v.2) * u.2 + u.2 * v.2 + 0 * w.2 = 0; ring
      · push Not at hu2
        exact ⟨1, 0, 0, Or.inl one_pos, by apply Prod.ext <;> simp [hu1, hu2]⟩

private lemma exists_pos_card_le_three_of_zero_mem_convexHull {α : Type*} [Finite α]
    [Nonempty α] (X : Finset (UpToTranslation α))
    (h0 : (0 : ℝ × ℝ) ∈ convexHull ℝ (vR '' (X : Set (UpToTranslation α)))) :
    ∃ (s : Finset (UpToTranslation α)) (t : UpToTranslation α → ℝ),
      s ⊆ X ∧ s.Nonempty ∧ s.card ≤ 3 ∧
        (∀ x ∈ s, 0 < t x) ∧ ∑ x ∈ s, t x • vR x = 0 := by
  classical
  let P (k : ℕ) : Prop :=
    ∃ (s : Finset (UpToTranslation α)) (t : UpToTranslation α → ℝ),
      s ⊆ X ∧ s.Nonempty ∧ s.card = k ∧
        (∀ x ∈ s, 0 < t x) ∧ ∑ x ∈ s, t x • vR x = 0
  have hex : ∃ k, P k := by
    rw [mem_convexHull_iff_exists_fintype] at h0
    obtain ⟨ι, _, w, z, hw0, hw1, hzmem, hsum⟩ := h0
    let f (i : ι) : UpToTranslation α := Classical.choose (hzmem i)
    have hfX (i : ι) : f i ∈ X := (Classical.choose_spec (hzmem i)).1
    have hfv (i : ι) : vR (f i) = z i := (Classical.choose_spec (hzmem i)).2
    let t (x : UpToTranslation α) : ℝ := ∑ i ∈ Finset.univ.filter (fun i => f i = x), w i
    let s : Finset (UpToTranslation α) := X.filter (fun x => 0 < t x)
    have ht_nonneg (x : UpToTranslation α) : 0 ≤ t x :=
      Finset.sum_nonneg fun i _ => hw0 i
    have ht_sum_eq : ∑ x ∈ X, t x = 1 := by
      have : ∑ x ∈ X, t x = ∑ i : ι, w i := by
        simpa [t] using Finset.sum_fiberwise_of_maps_to (g := f) (s := Finset.univ)
          (t := X) (fun i _ => hfX i) w
      rw [this, hw1]
    have hs_ne : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hall0 : ∀ x ∈ X, t x = 0 := fun x hx => by
        have hnot : ¬ (0 < t x) := fun hp => by
          have : x ∈ s := Finset.mem_filter.mpr ⟨hx, hp⟩
          simp [hne] at this
        linarith [ht_nonneg x]
      have : ∑ x ∈ X, t x = 0 := Finset.sum_eq_zero hall0
      linarith
    have hsum_X : ∑ x ∈ X, t x • vR x = 0 := by
      have hfib := Finset.sum_fiberwise_of_maps_to (g := f) (s := Finset.univ)
        (t := X) (fun i _ => hfX i) (fun i => w i • vR (f i))
      have hstep : ∑ x ∈ X, t x • vR x = ∑ i : ι, w i • vR (f i) := by
        rw [← hfib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hstep]
      simpa [hfv] using hsum
    have hsum_s : ∑ x ∈ s, t x • vR x = 0 := by
      rw [← hsum_X]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxs => ?_
      have hnot : ¬ (0 < t x) := fun hp => hxs (Finset.mem_filter.mpr ⟨hx, hp⟩)
      have hz : t x = 0 := le_antisymm (le_of_not_gt hnot) (ht_nonneg x)
      simp [hz]
    exact ⟨s.card, s, t, Finset.filter_subset _ _, hs_ne, rfl,
      fun x hx => (Finset.mem_filter.mp hx).2, hsum_s⟩
  let k := Nat.find hex
  obtain ⟨s, t, hsX, hs_ne, hscard, htpos, hsum⟩ := Nat.find_spec hex
  refine ⟨s, t, hsX, hs_ne, ?_, htpos, hsum⟩
  by_contra hgt
  have h4 : 4 ≤ s.card := by omega
  obtain ⟨a, ha, s1, hs1, hcard1⟩ : ∃ a ∈ s, ∃ s1, s1 = s.erase a ∧ 3 ≤ s1.card := by
    obtain ⟨a, ha⟩ := hs_ne
    exact ⟨a, ha, s.erase a, rfl, by rw [Finset.card_erase_of_mem ha]; omega⟩
  have hs1_ne : s1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ := hs1_ne
  let s2 := s1.erase b
  have hcard2 : 2 ≤ s2.card := by rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
  let s3 := s2.erase c
  have hcard3 : 1 ≤ s3.card := by rw [Finset.card_erase_of_mem hc]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < s3.card)
  have hba : b ≠ a := (Finset.mem_erase.mp (hs1 ▸ hb)).1
  have hbs : b ∈ s := (Finset.mem_erase.mp (hs1 ▸ hb)).2
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (hs1 ▸ (Finset.mem_erase.mp hc).2)).1
  have hcs : c ∈ s := (Finset.mem_erase.mp (hs1 ▸ (Finset.mem_erase.mp hc).2)).2
  have hys : y ∈ s := (Finset.mem_erase.mp (hs1 ▸ (Finset.mem_erase.mp
    (Finset.mem_erase.mp hy).2).2)).2
  have hyc : y ≠ c := (Finset.mem_erase.mp hy).1
  have hyb : y ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
  have hya : y ≠ a := (Finset.mem_erase.mp (hs1 ▸ (Finset.mem_erase.mp
    (Finset.mem_erase.mp hy).2).2)).1
  obtain ⟨l₁, l₂, l₃, hpos, hdep⟩ := exists_dep_three_pos (vR a) (vR b) (vR c)
  let l (x : UpToTranslation α) : ℝ :=
    if x = a then l₁ else if x = b then l₂ else if x = c then l₃ else 0
  let posS : Finset (UpToTranslation α) := ({a, b, c} : Finset _).filter (fun x => 0 < l x)
  have hpos_ne : posS.Nonempty := by
    rcases hpos with h1 | h2 | h3
    · exact ⟨a, Finset.mem_filter.mpr ⟨by simp, by simp [l, h1]⟩⟩
    · exact ⟨b, Finset.mem_filter.mpr ⟨by simp, by simp [l, hba, h2]⟩⟩
    · exact ⟨c, Finset.mem_filter.mpr ⟨by simp, by simp [l, hca, hcb, h3]⟩⟩
  let r (x : UpToTranslation α) : ℝ := t x / l x
  obtain ⟨x₀, hx₀, hx₀_min⟩ := posS.exists_min_image r hpos_ne
  let μ : ℝ := r x₀
  have hμ_pos : 0 < μ := by
    have hx₀_s : x₀ ∈ s := by
      have hm := (Finset.mem_filter.mp hx₀).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> assumption
    exact div_pos (htpos x₀ hx₀_s) (Finset.mem_filter.mp hx₀).2
  let t' (x : UpToTranslation α) : ℝ := t x - μ * l x
  have ht'_nonneg (x : UpToTranslation α) (hx : x ∈ s) : 0 ≤ t' x := by
    dsimp only [t']
    by_cases hl : 0 < l x
    · have hmem : x ∈ ({a, b, c} : Finset _) := by
        by_contra hnot
        have : l x = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [l, hnot.1, hnot.2.1, hnot.2.2]
        linarith
      have hle : μ ≤ t x / l x := hx₀_min x (Finset.mem_filter.mpr ⟨hmem, hl⟩)
      have := (le_div_iff₀ hl).mp hle
      linarith
    · push Not at hl; nlinarith [htpos x hx]
  have ht'_x0 : t' x₀ = 0 := by
    dsimp only [t', μ, r]
    have hl : l x₀ ≠ 0 := (Finset.mem_filter.mp hx₀).2.ne'
    field_simp [hl]; ring
  have ht'_y : 0 < t' y := by
    have : l y = 0 := by simp [l, hya, hyb, hyc]
    simpa [t', this] using htpos y hys
  have hx₀_s : x₀ ∈ s := by
    have hm := (Finset.mem_filter.mp hx₀).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> assumption
  have hsum_l : ∑ x ∈ s, l x • vR x = 0 := by
    have hsub : ({a, b, c} : Finset _) ⊆ s := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub (fun x _ hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [l, hnot.1, hnot.2.1, hnot.2.2])]
    rw [Finset.sum_insert (by simp [hba.symm, hca.symm]),
      Finset.sum_insert (by simp [hcb.symm]), Finset.sum_singleton]
    have ha_l : l a = l₁ := by simp [l]
    have hb_l : l b = l₂ := by simp [l, hba]
    have hc_l : l c = l₃ := by simp [l, hca, hcb]
    rw [ha_l, hb_l, hc_l]
    simpa [add_assoc] using hdep
  have hsum_t' : ∑ x ∈ s, t' x • vR x = 0 := by
    have : ∑ x ∈ s, t' x • vR x =
        ∑ x ∈ s, t x • vR x - μ • ∑ x ∈ s, l x • vR x := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [t', sub_smul, mul_smul]
    rw [this, hsum, hsum_l, smul_zero, sub_zero]
  let s' : Finset (UpToTranslation α) := s.filter (fun x => 0 < t' x)
  have hs'_sub : s' ⊆ s.erase x₀ := by
    intro x hx
    obtain ⟨hxs, hpx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_erase.mpr ⟨?_, hxs⟩
    intro heq; rw [heq, ht'_x0] at hpx; linarith
  have hs'_card_lt : s'.card < k := by
    calc s'.card ≤ (s.erase x₀).card := Finset.card_le_card hs'_sub
      _ < s.card := Finset.card_lt_card (Finset.erase_ssubset hx₀_s)
      _ = k := hscard
  have hsum_s' : ∑ x ∈ s', t' x • vR x = 0 := by
    rw [← hsum_t']
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxs' => ?_
    have hnot : ¬ (0 < t' x) := fun hp => hxs' (Finset.mem_filter.mpr ⟨hx, hp⟩)
    have hz : t' x = 0 := le_antisymm (le_of_not_gt hnot) (ht'_nonneg x hx)
    simp [hz]
  have hPs' : P s'.card :=
    ⟨s', t', (Finset.filter_subset _ _).trans hsX,
      ⟨y, Finset.mem_filter.mpr ⟨hys, ht'_y⟩⟩, rfl,
      fun x hx => (Finset.mem_filter.mp hx).2, hsum_s'⟩
  exact Nat.find_min hex hs'_card_lt hPs'

/-- **Open-half-plane characterization of two-sided codes.** For a code `X` over a finite
nonempty alphabet, `X` is two-sided if and only if no open half-plane bounded by a line through
the origin contains all its translation vectors. Such a half-plane consists of the vectors
whose scalar product with a nonzero real normal `n` is strictly positive. The hypothesis `hX`
restricts the characterization to codes; without it the right-hand condition can hold for a
set that is not a code.

Source: W. Moczurad, *Decidability of multiset, set and numerically decipherable directed figure
codes*, DMTCS 19(1) (2017), paper 11, doi:10.23638/DMTCS-19-1-11 (arXiv:1604.02167v3), §3,
the geometric characterization following Definition 9 (not read; unverified). The proof via
Hahn–Banach separation on the convex hull and rational reduction of a minimal-support relation
in the plane is derived here. -/
public theorem isTwoSided_iff_no_open_halfPlane {α : Type*} [Finite α] [Nonempty α]
    (X : Finset (UpToTranslation α)) (hX : IsCode X) :
    IsTwoSided X ↔ ¬ ∃ n : ℝ × ℝ, n ≠ 0 ∧ ∀ x ∈ X,
      0 < n.1 * (x.translationVector.1 : ℝ) + n.2 * (x.translationVector.2 : ℝ) := by
  classical
  constructor
  · rintro ⟨_, c, ⟨x₀, hx₀, hc₀⟩, hsum⟩ ⟨n, _, hpos⟩
    have hdot : ∑ x ∈ X, (c x : ℝ) *
        (n.1 * (x.translationVector.1 : ℝ) + n.2 * (x.translationVector.2 : ℝ)) = 0 := by
      have hf1Z : ∑ x ∈ X, (c x : ℤ) * x.translationVector.1 = 0 := by
        simpa [Prod.fst_sum] using congrArg Prod.fst hsum
      have hf2Z : ∑ x ∈ X, (c x : ℤ) * x.translationVector.2 = 0 := by
        simpa [Prod.snd_sum] using congrArg Prod.snd hsum
      have hf1 : ∑ x ∈ X, (c x : ℝ) * (x.translationVector.1 : ℝ) = 0 := by
        exact_mod_cast hf1Z
      have hf2 : ∑ x ∈ X, (c x : ℝ) * (x.translationVector.2 : ℝ) = 0 := by
        exact_mod_cast hf2Z
      calc ∑ x ∈ X, (c x : ℝ) *
              (n.1 * (x.translationVector.1 : ℝ) + n.2 * (x.translationVector.2 : ℝ))
          = n.1 * (∑ x ∈ X, (c x : ℝ) * (x.translationVector.1 : ℝ)) +
            n.2 * (∑ x ∈ X, (c x : ℝ) * (x.translationVector.2 : ℝ)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hf1, hf2]; ring
    have hgt : 0 < ∑ x ∈ X, (c x : ℝ) *
        (n.1 * (x.translationVector.1 : ℝ) + n.2 * (x.translationVector.2 : ℝ)) := by
      refine Finset.sum_pos' (fun x hx => mul_nonneg (Nat.cast_nonneg _) (hpos x hx).le) ?_
      exact ⟨x₀, hx₀,
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc₀)) (hpos x₀ hx₀)⟩
    linarith
  · intro hno
    refine ⟨hX, ?_⟩
    have hXne : X.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact hno ⟨(1, 0), by simp, by simp [hne]⟩
    have h0mem : (0 : ℝ × ℝ) ∈ convexHull ℝ (vR '' (X : Set (UpToTranslation α))) := by
      by_contra hnot
      have hconv : Convex ℝ (convexHull ℝ (vR '' (X : Set (UpToTranslation α)))) :=
        convex_convexHull ℝ _
      have hclosed : IsClosed (convexHull ℝ (vR '' (X : Set (UpToTranslation α)))) :=
        ((X.finite_toSet.image (vR (α := α))).isCompact_convexHull (𝕜 := ℝ)).isClosed
      obtain ⟨L, u, hLu, hLv⟩ :=
        geometric_hahn_banach_point_closed hconv hclosed hnot
      let n : ℝ × ℝ := (L (1, 0), L (0, 1))
      have hL_eq (w : ℝ × ℝ) : L w = n.1 * w.1 + n.2 * w.2 := by
        have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
          apply Prod.ext <;> simp
        conv_lhs => rw [hw]
        rw [map_add, map_smul, map_smul]
        simp [n, mul_comm]
      have hpos (x : UpToTranslation α) (hx : x ∈ X) :
          0 < n.1 * (x.translationVector.1 : ℝ) + n.2 * (x.translationVector.2 : ℝ) := by
        have hmem : vR x ∈ convexHull ℝ (vR '' (X : Set (UpToTranslation α))) :=
          subset_convexHull ℝ _ ⟨x, hx, rfl⟩
        have hgt := hLv (vR x) hmem
        have h0 : L 0 = 0 := map_zero L
        have := hL_eq (vR x)
        dsimp only [vR] at this hgt
        linarith
      have hn_ne : n ≠ 0 := by
        obtain ⟨x₀, hx₀⟩ := hXne
        intro hz
        have := hpos x₀ hx₀
        simp [hz] at this
      exact hno ⟨n, hn_ne, hpos⟩
    obtain ⟨s, t, hsX, hs_ne, hs_le, htpos, hsum⟩ :=
      exists_pos_card_le_three_of_zero_mem_convexHull X h0mem
    have hcard_cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by
      have := Finset.card_pos.mpr hs_ne; omega
    rcases hcard_cases with h1 | h2 | h3
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hta : 0 < t a := htpos a (by simp)
      have hva : vR a = 0 := by
        simp only [Finset.sum_singleton] at hsum
        exact (smul_eq_zero.mp hsum).resolve_left hta.ne'
      have ha0 : a.translationVector = 0 := by
        dsimp only [vR] at hva
        apply Prod.ext
        · have : (a.translationVector.1 : ℝ) = 0 := congrArg Prod.fst hva
          exact_mod_cast this
        · have : (a.translationVector.2 : ℝ) = 0 := congrArg Prod.snd hva
          exact_mod_cast this
      refine ⟨fun x => if x = a then 1 else 0, ⟨a, hsX (by simp), by simp⟩, ?_⟩
      have haX : a ∈ X := hsX (by simp)
      simp [haX, ha0]
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      have hta : 0 < t a := htpos a (by simp)
      have htb : 0 < t b := htpos b (by simp)
      have hs2 : t a • vR a + t b • vR b = 0 := by
        simpa [Finset.sum_pair hab] using hsum
      obtain ⟨n₁, n₂, hn, hcomb⟩ := nat_zero_combo_of_two_pos hta htb hs2
      let f (x : UpToTranslation α) : ℕ := if x = a then n₁ else if x = b then n₂ else 0
      refine ⟨f, ?_, ?_⟩
      · rcases hn with h1 | h2
        · exact ⟨a, hsX (by simp), by simp [f, h1]⟩
        · exact ⟨b, hsX (by simp), by simp [f, hab.symm, h2]⟩
      · have hsub : ({a, b} : Finset _) ⊆ X := hsX
        rw [← Finset.sum_subset hsub (fun x _ hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [f, hnot.1, hnot.2])]
        rw [Finset.sum_pair hab]
        simpa [f, hab.symm] using hcomb
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
      have hta : 0 < t a := htpos a (by simp)
      have htb : 0 < t b := htpos b (by simp)
      have htc : 0 < t c := htpos c (by simp)
      have hs3 : t a • vR a + t b • vR b + t c • vR c = 0 := by
        rw [Finset.sum_insert (by simp [hab, hac]),
          Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at hsum
        simpa [add_assoc] using hsum
      obtain ⟨n₁, n₂, n₃, hn, hcomb⟩ := nat_zero_combo_of_three_pos hta htb htc hs3
      let f (x : UpToTranslation α) : ℕ :=
        if x = a then n₁ else if x = b then n₂ else if x = c then n₃ else 0
      refine ⟨f, ?_, ?_⟩
      · rcases hn with h1 | h2 | h3
        · exact ⟨a, hsX (by simp), by simp [f, h1]⟩
        · exact ⟨b, hsX (by simp), by simp [f, hab.symm, h2]⟩
        · exact ⟨c, hsX (by simp), by simp [f, hac.symm, hbc.symm, h3]⟩
      · have hsub : ({a, b, c} : Finset _) ⊆ X := hsX
        rw [← Finset.sum_subset hsub (fun x _ hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [f, hnot.1, hnot.2.1, hnot.2.2])]
        rw [Finset.sum_insert (by simp [hab, hac]),
          Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
        simpa [f, hab.symm, hac.symm, hbc.symm, add_assoc] using hcomb

end Cslib.DirectedFigure
