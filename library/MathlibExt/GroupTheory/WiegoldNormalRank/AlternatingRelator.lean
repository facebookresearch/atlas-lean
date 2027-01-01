/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.StackedRelator
public import MathlibExt.GroupTheory.WiegoldNormalRank.AlternatingRoot

/-!
# Alternating powers and the single-relator quotient

Spell the first period explicitly so that the prefix images used by the stacking theorem are
the prefix heights in the diagram. Taking the shortest even period suffices: a proper power
lies in its root's normal closure, so a letter surviving the root also survives the power.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Function Monoid.Coprod

variable {A : Type*} [Group A]

private def side (j : ℕ) : Bool := decide (j % 2 ≠ 0)

/-- The occurrence spelling of the first `n` syllables, starting in the left factor. -/
@[expose] public def alternatingSpelling (g : ℕ → A) (n : ℕ) : List (Syllable A) :=
  (List.range n).map (fun j ↦ ⟨decide (j % 2 ≠ 0), g j⟩)

omit [Group A] in
private theorem phase_prefix (g : ℕ → A) (n : ℕ) :
    Phase false (alternatingSpelling g n) (side n) := by
  induction n with
  | zero => exact .nil false
  | succ n ih =>
    have next : side (n + 1) = !(side n) := by
      by_cases h : n % 2 = 0 <;> simp [side, h, show (n + 1) % 2 = (if n % 2 = 0 then 1 else 0) by
        split <;> omega]
    rw [alternatingSpelling, List.range_succ, List.map_append, List.map_singleton, next]
    exact ih.append (.cons _ (.nil _))

/-- The occurrence spelling has exactly the prefix products used by relative stacking. -/
public theorem alternatingSpelling_value (g : ℕ → A) (n : ℕ) :
    spellingValue (alternatingSpelling g n) = alternatingPrefix g n := by
  unfold spellingValue alternatingSpelling alternatingPrefix
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  by_cases h : j % 2 = 0
  · simp [syllableValue, atSlot, h, show (j : ℤ) % 2 = 0 by omega]
  · simp [syllableValue, atSlot, h, show (j : ℤ) % 2 ≠ 0 by omega]

omit [Group A] in
private theorem take_prefix (g : ℕ → A) {n j : ℕ} (hj : j ≤ n) :
    (alternatingSpelling g n).take j = alternatingSpelling g j := by
  simp only [alternatingSpelling, ← List.map_take, List.take_range, Nat.min_eq_left hj]

/-- No positive even period of an alternating word with nonidentity syllables normally
generates the free product of two copies of a group acting faithfully on the line. -/
public theorem alternating_ne_top [Nontrivial A] (ρ : A →* ℝ ≃o ℝ) (faithful : Injective ρ)
    (g : ℕ → A) (n : ℕ) (hg : Periodic g n) (hn : 0 < n) (he : n % 2 = 0)
    (hne : ∀ i, g i ≠ 1) : Subgroup.normalClosure {alternatingPrefix g n} ≠ ⊤ := by
  obtain ⟨r, k, pos, _, _, even, period, minimal, power⟩ := alternating_root hg hn he
  obtain ⟨act, x, fixed, injective⟩ := relative_stacking ρ faithful period even
    (fun i eq ↦ hne i (faithful (eq.trans (map_one _).symm))) minimal
  let w := alternatingSpelling g r
  have length : w.length = r := by simp [w, alternatingSpelling]
  have phase : Phase false w false := by simpa [side, even, w] using phase_prefix g r
  have hf : follow act w x = x := by simpa only [w, follow, alternatingSpelling_value] using fixed
  have hi : Injective (fun j : Fin w.length ↦ follow act (w.take j.val) x) := by
    intro i j eq
    have transfer (z : Fin w.length) :
        follow act (w.take z.val) x = act (alternatingPrefix g z.val)⁻¹ x := by
      rw [show w.take z.val = alternatingSpelling g z.val from take_prefix _ (length ▸ z.isLt.le)]
      rw [follow, alternatingSpelling_value]
    have traced := (transfer i).symm.trans (eq.trans (transfer j))
    exact Fin.ext (congrArg (Fin.val (n := r))
      (injective (a₁ := i.cast length) (a₂ := j.cast length) traced))
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  have survives := stacked_letter_survives w phase (length ▸ pos) (length ▸ even) act x hf hi a ha
  let N := Subgroup.normalClosure {alternatingPrefix g r}
  have hw : alternatingPrefix g r ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have le : Subgroup.normalClosure {alternatingPrefix g n} ≤ N :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (power ▸ N.pow_mem hw k))
  intro top
  have killed := le (top ▸ Subgroup.mem_top (inl a))
  exact survives (by simpa only [w, alternatingSpelling_value] using killed)

end MathlibExt.GroupTheory.WiegoldNormalRank
