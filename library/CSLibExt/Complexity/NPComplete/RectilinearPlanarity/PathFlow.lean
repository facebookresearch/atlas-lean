/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.FaceReach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paths missing one heading

In a disk, count the traversals of each side of a closed path with sign. These counts
are orthogonal to all vertex differences, so they are jumps of a face potential. On a
rectangularized disk, a closed walk missing the westward direction has nonnegative
eastward counts. The potential is monotone along transitions across eastward sides, and
in the opposite sense along transitions across westward sides. Both reach the exterior,
so all eastward counts vanish.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
open scoped Fin.CommRing

variable {V : Finset ℕ} {F : Multiset (List Step)} {e : Dart} {i : Fin 4}
  {x y : ℕ}

/-- A directed step that does not go opposite to the given heading. -/
def Advance (F : Multiset (List Step)) (i : Fin 4) (x y : ℕ) : Prop :=
  ∃ e ∈ sides F, e.src = x ∧ e.dst = y ∧ e.dir ≠ i + 2

private def pulse (d e : Dart) : ℚ :=
  (if e = d then 1 else 0) - (if e = d.rev then 1 else 0)

private theorem pulse_rev (d e : Dart) : pulse d e.rev = -pulse d e := by
  have he : e.rev = d ↔ e = d.rev :=
    ⟨fun h => by rw [← h, Dart.rev_rev], fun h => by rw [h, Dart.rev_rev]⟩
  have ht : e.rev = d.rev ↔ e = d :=
    ⟨fun h => by simpa only [Dart.rev_rev] using congrArg Dart.rev h, fun h => by rw [h]⟩
  simp [pulse, he, ht]

private theorem pulse_forward (d : Dart) (hd : d.dir ≠ i + 2) (e : Dart) (he : e.dir = i) :
    pulse d e = (if e = d then 1 else 0) := by
  have hn : e ≠ d.rev := by
    rintro rfl
    exact hd (by rw [← he]; exact (by decide : ∀ j : Fin 4, j = j + 2 + 2) _)
  simp [pulse, hn]

namespace Disk

private theorem pulse_sum (h : Disk V F) (he : e ∈ sides F) (f : ℕ → ℚ) :
    ∑ d ∈ sides F, rise f d * pulse e d = 2 * (f e.dst - f e.src) := by
  simp only [pulse, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', he, h.reverse he, ↓reduceIte]
  simp only [rise, Dart.rev]
  ring

private theorem path_counts (h : Disk V F) (hp : Relation.ReflTransGen (Advance F i) x y) :
    ∃ p : Dart → ℚ, (∀ d, p d.rev = -p d) ∧ (∀ d, d.dir = i → 0 ≤ p d) ∧
      ∀ f, ∑ d ∈ sides F, rise f d * p d = 2 * (f y - f x) := by
  induction hp with
  | refl => exact ⟨fun _ => 0, by simp⟩
  | tail _ ha ih =>
    obtain ⟨d, hd, rfl, rfl, hi⟩ := ha
    obtain ⟨p, hr, hn, hs⟩ := ih
    refine ⟨fun a => p a + pulse d a, fun a => ?_, fun a e => ?_, fun f => ?_⟩
    · simp only [hr, pulse_rev]; ring
    · simp only [pulse_forward d hi _ e]
      exact add_nonneg (hn a e) (by split <;> simp)
    simp only [mul_add, Finset.sum_add_distrib, hs, h.pulse_sum hd]
    ring

private theorem shared_level (h : Disk V F) (hr : Rectangular F)
    (g : List Step → ℚ) (hg : ∀ d ∈ sides F, d.dir = i → 0 ≤ jump F g d)
    (he : e ∈ sides F) : jump F g e = 0 := by
  obtain ⟨o, ho, ht, -⟩ := h.outer
  have hl (l) (hl : l ∈ F) : g o ≤ g l := by
    have hp := h.reach hr ho ht hl i
    clear hl
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact le_rfl
    | head ha _ ih =>
      obtain ⟨d, hd, hi, rfl, rfl⟩ := ha
      exact ih.trans (sub_nonneg.mp (hg _ hd hi))
  have hu (l) (hl : l ∈ F) : g l ≤ g o := by
    have hp := h.reach hr ho ht hl (i + 2)
    clear hl
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact le_rfl
    | head ha _ ih =>
      obtain ⟨d, hd, hi, rfl, rfl⟩ := ha
      have hx : d.rev.dir = i := by
        change d.dir + 2 = _
        rw [hi]
        exact (by decide : ∀ j : Fin 4, j + 2 + 2 = j) _
      have hm := hg _ (h.reverse hd) hx
      rw [jump, Dart.rev_rev] at hm
      exact (sub_nonneg.mp hm).trans ih
  have hz (l) (hm : l ∈ F) := le_antisymm (hu _ hm) (hl _ hm)
  rw [jump, hz _ (owner_spec he).1, hz _ (owner_spec (h.reverse he)).1, sub_self]

/-- In a rectangularized disk there is no return path from the end
of a directed side to its start that avoids the opposite heading. -/
theorem no_return (h : Disk V F) (hr : Rectangular F) (he : e ∈ sides F) :
    ¬Relation.ReflTransGen (Advance F e.dir) e.dst e.src := by
  intro hp
  obtain ⟨p, hrev, hn, hs⟩ := h.path_counts hp
  let u := fun d => p d + pulse e d
  obtain ⟨f, g, hu⟩ := h.potential u (fun d _ => by simp only [u, hrev, pulse_rev]; ring)
  have hz : ∀ d ∈ sides F, rise f d = 0 := by
    apply h.rise_zero (g := g)
    rw [Finset.sum_congr rfl (fun d hd => congrArg (rise f d * ·) (hu d hd))]
    simp only [u, mul_add, Finset.sum_add_distrib, hs, h.pulse_sum he]
    ring
  have hd (d) (hm : d ∈ sides F) : jump F g d = u d := by
    simpa only [current, hz d hm, zero_add] using hu d hm
  have hi : e.dir ≠ e.dir + 2 := (by decide : ∀ i : Fin 4, i ≠ i + 2) _
  have hh := h.shared_level (i := e.dir) hr g (by
    intro d hm hi'
    rw [hd d hm]
    unfold u
    rw [pulse_forward e hi d hi']
    exact add_nonneg (hn d hi') (by split <;> simp)) he
  rw [hd e he] at hh
  simp only [u, pulse_forward e hi _ rfl, ↓reduceIte] at hh
  linarith only [hh, hn e rfl]

end Disk

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
