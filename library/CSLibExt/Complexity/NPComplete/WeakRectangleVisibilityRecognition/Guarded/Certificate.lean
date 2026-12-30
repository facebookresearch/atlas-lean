/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Spine

/-!
# Spine ranks from positions

Let every edge of `H` have exactly one endpoint satisfying `P`. Give the vertices with `P`
distinct positions within each block. Each vertex without `P` has at most two neighbours;
if it has two, they occupy consecutive positions in one block. If no two such vertices share
two neighbours, these positions give spine ranks (`exists_spineRanks_of_positions`). For a
finite graph, these ranks imply that `H` is a caterpillar forest.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

/-- In a C₄-free bipartite graph, rows with at most two consecutive neighbours give spine ranks. -/
theorem exists_spineRanks_of_positions {V ι : Type*} {H : SimpleGraph V} {P : V → Prop}
    {block : V → ι} {pos : V → ℕ} (hP : ∀ v w, H.Adj v w → (P v ↔ ¬ P w))
    (hpos : ∀ a b, P a → P b → block a = block b → pos a = pos b → a = b)
    (htwo : ∀ u a b c, ¬ P u → H.Adj u a → H.Adj u b → H.Adj u c → a = b ∨ a = c ∨ b = c)
    (hblock : ∀ u a b, ¬ P u → H.Adj u a → H.Adj u b → block a = block b)
    (hnext : ∀ u a b z, ¬ P u → H.Adj u a → H.Adj u b → P z → block z = block a →
      pos a < pos z → pos b ≤ pos z)
    (hC4 : ∀ u u' a b, u ≠ u' → a ≠ b → H.Adj u a → H.Adj u b → H.Adj u' a → H.Adj u' b → False) :
    ∃ r : V → ℕ, SpineRanks H r := by
  classical
  -- A vertex with `P` at position `i` gets rank `2 i + 2`, and a vertex between the positions `i`
  -- and `j > i` gets rank `2 i + 3`.
  have hr (v : V) : ∃ n, (P v → n = 2 * pos v + 2) ∧ (¬ P v →
      (n = 0 ∧ ∀ a b, H.Adj v a → H.Adj v b → a = b) ∨
        ∃ a b, H.Adj v a ∧ H.Adj v b ∧ pos a < pos b ∧ n = 2 * pos a + 3) := by
    by_cases hv : P v
    · exact ⟨2 * pos v + 2, fun _ => rfl, fun h => absurd hv h⟩
    by_cases h : ∃ a b, H.Adj v a ∧ H.Adj v b ∧ pos a < pos b
    · obtain ⟨a, b, ha, hb, hab⟩ := h
      exact ⟨2 * pos a + 3, fun h => absurd h hv, fun _ => .inr ⟨a, b, ha, hb, hab, rfl⟩⟩
    · refine ⟨0, fun h => absurd h hv, fun _ => .inl ⟨rfl, fun a b ha hb => ?_⟩⟩
      have hPa : P a := not_not.mp fun h => hv ((hP v a ha).mpr h)
      have hPb : P b := not_not.mp fun h => hv ((hP v b hb).mpr h)
      refine hpos a b hPa hPb (hblock v a b hv ha hb) (le_antisymm ?_ ?_)
      · exact not_lt.mp fun hlt => h ⟨b, a, hb, ha, hlt⟩
      · exact not_lt.mp fun hlt => h ⟨a, b, ha, hb, hlt⟩
  choose r hr₁ hr₂ using hr
  have odd {x y : V} (hxy : H.Adj x y) (hx : P x) : r x ≠ r y := by
    have h₁ := hr₁ x hx
    rcases hr₂ y ((hP x y hxy).mp hx) with ⟨h₂, -⟩ | ⟨a, b, -, -, -, h₂⟩ <;> omega
  -- A vertex with `P` and a neighbour of higher rank, or of lower positive rank.
  have higher {x y : V} (hxy : H.Adj x y) (hx : P x) (hlt : r x < r y) :
      ∃ b, H.Adj y b ∧ pos x < pos b := by
    have hy := (hP x y hxy).mp hx
    have h₁ := hr₁ x hx
    rcases hr₂ y hy with ⟨h₂, -⟩ | ⟨a, b, ha, hb, hab, h₂⟩
    · omega
    · rcases htwo y a b x hy ha hb hxy.symm with h | h | h
      · rw [h] at hab
        omega
      · exact ⟨b, hb, h ▸ hab⟩
      · rw [h] at hab
        omega
  have lower {x y : V} (hxy : H.Adj x y) (hx : P x) (h₀ : 0 < r y) (hlt : r y < r x) :
      ∃ a, H.Adj y a ∧ pos a < pos x := by
    have hy := (hP x y hxy).mp hx
    have h₁ := hr₁ x hx
    rcases hr₂ y hy with ⟨h₂, -⟩ | ⟨a, b, ha, hb, hab, h₂⟩
    · omega
    · exact ⟨a, ha, by omega⟩
  refine ⟨r, ⟨fun x y hxy => ?_, fun x y z hxy hxz h₁ h₂ => ?_,
    fun x y z hxy hxz hy₀ hz₀ h₁ h₂ => ?_⟩⟩
  · by_cases hx : P x
    · exact odd hxy hx
    · exact (odd hxy.symm (not_not.mp fun h => hx ((hP x y hxy).mpr h))).symm
  · by_cases hx : P x
    · have hy := (hP x y hxy).mp hx
      have hz := (hP x z hxz).mp hx
      obtain ⟨b, hb, hxb⟩ := higher hxy hx h₁
      obtain ⟨b', hb', hxb'⟩ := higher hxz hx h₂
      have hPb : P b := not_not.mp fun h => hy ((hP y b hb).mpr h)
      have hPb' : P b' := not_not.mp fun h => hz ((hP z b' hb').mpr h)
      have e₁ := hblock y b x hy hb hxy.symm
      have e₂ := hblock z b' x hz hb' hxz.symm
      have h₃ := hnext y x b b' hy hxy.symm hb hPb' e₂ hxb'
      have h₄ := hnext z x b' b hz hxz.symm hb' hPb e₁ hxb
      have h₅ := hpos b b' hPb hPb' (e₁.trans e₂.symm) (le_antisymm h₃ h₄)
      by_contra hyz
      exact hC4 y z x b hyz (fun h => by rw [h] at hxb; omega) hxy.symm hb hxz.symm (h₅ ▸ hb')
    · have hPy : P y := not_not.mp fun h => hx ((hP x y hxy).mpr h)
      have hPz : P z := not_not.mp fun h => hx ((hP x z hxz).mpr h)
      have k₁ := hr₁ y hPy
      have k₂ := hr₁ z hPz
      rcases hr₂ x hx with ⟨-, h⟩ | ⟨a, b, ha, hb, hab, h⟩
      · exact h y z hxy hxz
      · have hya : a ≠ y := fun e => by rw [e] at h; omega
        have hza : a ≠ z := fun e => by rw [e] at h; omega
        have hne : a ≠ b := fun e => by rw [e] at hab; omega
        have h₃ := ((htwo x a b y hx ha hb hxy).resolve_left hne).resolve_left hya
        have h₄ := ((htwo x a b z hx ha hb hxz).resolve_left hne).resolve_left hza
        exact h₃.symm.trans h₄
  · by_cases hx : P x
    · have hy := (hP x y hxy).mp hx
      have hz := (hP x z hxz).mp hx
      obtain ⟨a, ha, hax⟩ := lower hxy hx hy₀ h₁
      obtain ⟨a', ha', hax'⟩ := lower hxz hx hz₀ h₂
      have hPa : P a := not_not.mp fun h => hy ((hP y a ha).mpr h)
      have hPa' : P a' := not_not.mp fun h => hz ((hP z a' ha').mpr h)
      have e₁ := hblock y a x hy ha hxy.symm
      have e₂ := hblock z a' x hz ha' hxz.symm
      have h₃ := hnext y a x a' hy ha hxy.symm hPa' (e₂.trans e₁.symm)
      have h₄ := hnext z a' x a hz ha' hxz.symm hPa (e₁.trans e₂.symm)
      have h₅ := hpos a a' hPa hPa' (e₁.trans e₂.symm) (by omega)
      by_contra hyz
      exact hC4 y z a x hyz (fun h => by rw [h] at hax; omega) ha hxy.symm (h₅ ▸ ha') hxz.symm
    · have hPy : P y := not_not.mp fun h => hx ((hP x y hxy).mpr h)
      have hPz : P z := not_not.mp fun h => hx ((hP x z hxz).mpr h)
      have k₁ := hr₁ y hPy
      have k₂ := hr₁ z hPz
      rcases hr₂ x hx with ⟨-, h⟩ | ⟨a, b, ha, hb, hab, h⟩
      · exact h y z hxy hxz
      · have hyb : b ≠ y := fun e => by rw [e] at hab; omega
        have hzb : b ≠ z := fun e => by rw [e] at hab; omega
        have hne : a ≠ b := fun e => by rw [e] at hab; omega
        have h₃ := ((htwo x a b y hx ha hb hxy).resolve_left hne).resolve_right hyb
        have h₄ := ((htwo x a b z hx ha hb hxz).resolve_left hne).resolve_right hzb
        exact h₃.symm.trans h₄

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal
