/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.FaceColors

/-!
# Obtaining the quadrant partition from counting

For paired face boundaries, a covered quadrant forces the preceding
quadrant at the same vertex. Thus every vertex with an outgoing edge
has all four quadrants. The rotation sum and Euler count show that
none of these quadrants can be repeated.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing

variable {V : Finset ℕ} {F : Multiset (List Step)}

private theorem around (hf : ∀ l ∈ F, Face l) (hr : (darts F).map Dart.rev = darts F)
    {v : ℕ} {i : Fin 4} (h : (v, i) ∈ (steps F).bind Step.sectors) :
    (v, i - 1) ∈ (steps F).bind Step.sectors := by
  obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.mp h
  obtain ⟨rfl, rfl | h'⟩ := Step.clockwise hx
  · have hm : a.edge.rev ∈ darts F := by
      rw [← hr]
      exact Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨_, ha, rfl⟩, rfl⟩
    obtain ⟨l, hl, b, hb, he⟩ := mem_darts.mp hm
    obtain ⟨c, hc, ht, hn⟩ := (hf l hl).next hb
    refine Multiset.mem_bind.mpr ⟨_, mem_steps.mpr ⟨l, hl, hc⟩, ?_⟩
    have e := Step.last_sector hn
    change (c.start.1, c.start.2 + 1) ∈ c.sectors at e
    rw [← ht, Step.finish, he, Dart.rev] at e
    simpa only [show ∀ j : Fin 4, j + 2 + 1 = j - 1 by decide] using e
  · exact Multiset.mem_bind.mpr ⟨_, ha, h'⟩

private theorem sector_length (l : List Step) :
    (((l : Multiset Step).bind Step.sectors).card : ℤ) + rotation l = 2 * l.length := by
  induction l with
  | nil => simp [rotation]
  | cons a l ih =>
    have he : (a.sectors.card : ℤ) + a.turn = 2 := by
      have ht := a.turn_le
      have hn := a.right
      unfold Step.sectors
      split_ifs <;> simp <;> omega
    rw [← Multiset.cons_coe, Multiset.cons_bind, Multiset.card_add,
      show rotation (a :: l) = a.turn + rotation l by simp [rotation], List.length_cons]
    omega

private theorem full_count (hf : ∀ l ∈ F, Face l) :
    ((steps F).bind Step.sectors).card + 4 * F.card =
      2 * (darts F).card + 8 * (F.map exteriorMark).sum := by
  induction F using Multiset.induction_on with
  | empty => simp [steps, darts]
  | cons l F ih =>
    have hh := ih (fun _ h => hf _ (Multiset.mem_cons_of_mem h))
    have hl := sector_length l
    have ha := (hf l (by simp)).angle
    simp only [darts, steps, Multiset.card_map, Multiset.cons_bind, Multiset.add_bind,
      Multiset.card_cons, Multiset.card_add, Multiset.map_cons, Multiset.sum_cons,
      Multiset.coe_card] at hh ⊢
    unfold exteriorMark at hh ⊢
    split <;> omega

/-- Paired simple faces with exactly one exterior, Euler count two
and an outgoing edge at each listed vertex cover its quadrants once,
and no other quadrants. -/
theorem quadrant_partition (hf : ∀ l ∈ F, Face l) (ho : (F.map exteriorMark).sum = 1)
    (hr : (darts F).map Dart.rev = darts F)
    (he : 2 * V.card + 2 * F.card = (darts F).card + 4)
    (hv : ∀ v ∈ V, ∃ d ∈ darts F, d.src = v) :
    (steps F).bind Step.sectors = V.val.bind quadrants := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (quadrants_nodup V)).mpr
    rintro ⟨v, i⟩ h
    obtain ⟨u, hu, hq⟩ := Multiset.mem_bind.mp h
    have he : v = u := by simp [quadrants] at hq; tauto
    subst u
    obtain ⟨d, hd, rfl⟩ := hv _ hu
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hd
    have h₀ : (a.edge.src, a.edge.dir) ∈ (steps F).bind Step.sectors :=
      Multiset.mem_bind.mpr ⟨_, ha, a.first_sector⟩
    have h₁ := around hf hr h₀
    have h₂ := around hf hr h₁
    have h₃ := around hf hr h₂
    have hx : ∀ i j : Fin 4, i = j ∨ i = j - 1 ∨ i = j - 1 - 1 ∨ i = j - 1 - 1 - 1 := by decide
    rcases hx i a.edge.dir with rfl | rfl | rfl | rfl <;> assumption
  · have hc : (V.val.bind quadrants).card = 4 * V.card := by
      rw [Multiset.card_bind]
      simp [Function.comp_def, quadrants, mul_comm]
    have := full_count hf
    omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
