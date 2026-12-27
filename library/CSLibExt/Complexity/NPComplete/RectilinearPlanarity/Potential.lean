/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CutCount
import Mathlib.Tactic.Linarith

/-!
# Potentials on a disk

Fix a vertex value and a face value at zero. Orthogonality and
connectivity show that the remaining values are determined by their
current. Euler's identity gives equality in the dimension bound.
We also record the kernel argument for smaller sets of sides.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
variable {V : Finset ℕ} {F : Multiset (List Step)} {l : List Step}

namespace Disk

/-- In a disk there is an exterior boundary of rotation minus four and all other
boundaries have rotation four. -/
theorem outer (h : Disk V F) :
    ∃ o ∈ F, rotation o = -4 ∧ ∀ l ∈ F, l ≠ o → rotation l = 4 := by
  have he := h.exterior
  by_cases hex : ∃ o ∈ F, rotation o = -4
  · obtain ⟨o, ho, h₁⟩ := hex
    refine ⟨o, ho, h₁, fun l hl hn => ?_⟩
    refine (h.face _ hl).angle.resolve_right fun h₂ => ?_
    have hm : l ∈ F.erase o := (Multiset.mem_erase_of_ne hn).mpr hl
    rw [← Multiset.cons_erase ho, ← Multiset.cons_erase hm] at he
    simp only [Multiset.map_cons, Multiset.sum_cons,
      show exteriorMark o = 1 by simp [exteriorMark, h₁],
      show exteriorMark l = 1 by simp [exteriorMark, h₂.1]] at he
    omega
  push Not at hex
  have hz : (F.map exteriorMark).sum = 0 := by
    have hm : F.map exteriorMark = F.map (fun _ => (0 : ℕ)) :=
      Multiset.map_congr rfl fun l hl => by simp [exteriorMark, hex l hl]
    rw [hm]
    simp
  omega

/-- If a rational vertex function vanishes at one vertex of a disk and its differences
vanish on all sides, it vanishes at every vertex of the disk. -/
theorem fixed_vertex (h : Disk V F) {f : ℕ → ℚ} {v : ℕ} (hv : v ∈ V) (hz : f v = 0)
    (he : ∀ e ∈ sides F, rise f e = 0) : ∀ x ∈ V, f x = 0 := by
  obtain ⟨b, hb⟩ := h.connected (fun x => decide (f x = 0)) fun e hm => by
    rw [sub_eq_zero.mp (he e (Multiset.mem_toFinset.mpr hm))]
  intro x hx
  exact of_decide_eq_true ((hb x hx).trans ((hb v hv).symm.trans (decide_eq_true hz)))

/-- If a rational face function vanishes at one face of a disk and its differences
across every edge vanish, it vanishes on all faces of the disk. -/
theorem fixed_face (h : Disk V F) {g : List Step → ℚ} (hl : l ∈ F) (hz : g l = 0)
    (he : ∀ e ∈ sides F, jump F g e = 0) : ∀ x ∈ F, g x = 0 := by
  obtain ⟨b, hb⟩ := h.dual_connected (fun x => decide (g x = 0)) (by
    intro r hr s hs a ha b hb heq
    have e := he _ (side_of_step hr ha)
    rw [jump, h.owner_eq hr ha, ← heq, h.owner_eq hs hb] at e
    rw [sub_eq_zero.mp e])
  intro x hx
  exact of_decide_eq_true ((hb x hx).trans ((hb l hl).symm.trans (decide_eq_true hz)))

/-- In a disk take a proper subset `U` of its vertices and a subset `B` of its sides.
Suppose omitted sides avoid `U` at both ends and zero jumps on `B` force every rational
face function supported on `A` to vanish. Then rational vertex and face functions
supported on `U` and `A` with zero combined current on `B` both vanish. -/
theorem detects (h : Disk V F) {U : Finset ℕ} {A : Finset (List Step)}
    {B : Finset Dart} {v : ℕ} (hv : v ∈ V) (hn : v ∉ U) (hu : U ⊆ V)
    (hb : B ⊆ sides F) (ho : ∀ e ∈ sides F, e ∉ B → e.src ∉ U ∧ e.dst ∉ U)
    (ha : ∀ g, (∀ l ∉ A, g l = 0) → (∀ e ∈ B, jump F g e = 0) → g = 0)
    (f : ℕ → ℚ) (g : List Step → ℚ) (hf : ∀ x ∉ U, f x = 0) (hg : ∀ l ∉ A, g l = 0)
    (hz : ∀ e ∈ B, current F f g e = 0) : f = 0 ∧ g = 0 := by
  have hd : ∀ e ∈ sides F, rise f e = 0 := by
    refine h.rise_zero (g := g) (Finset.sum_eq_zero fun e he => ?_)
    by_cases hm : e ∈ B
    · rw [hz e hm, mul_zero]
    obtain ⟨hx, hy⟩ := ho _ he hm
    rw [rise, hf _ hy, hf _ hx, sub_self, zero_mul]
  refine ⟨funext fun x => ?_, ha g hg fun e he => ?_⟩
  · by_cases hx : x ∈ U
    · exact h.fixed_vertex hv (hf _ hn) hd x (hu hx)
    exact hf _ hx
  simpa only [current, hd _ (hb he), zero_add] using hz e he

/-- Every antisymmetric rational assignment on the directed sides of
a disk is a sum of vertex differences and face differences. -/
theorem potential (h : Disk V F) (p : Dart → ℚ) (hp : ∀ e ∈ sides F, p e.rev = -p e) :
    ∃ f g, ∀ e ∈ sides F, current F f g e = p e := by
  obtain ⟨o, ho, -, -⟩ := h.outer
  obtain ⟨a, ha⟩ := (h.face _ ho).nonempty
  have hv := h.source (mem_steps.mpr ⟨_, ho, ha⟩)
  refine (current_count (F := F) (B := sides F) (U := V.erase a.edge.src)
    (A := F.toFinset.erase o) (fun _ => h.reverse)
    (h.detects hv (Finset.notMem_erase _ _) (Finset.erase_subset _ _) (by exact fun _ hx => hx)
      (fun _ he hn => (hn he).elim) ?_)).2 ?_ p hp
  · intro g hg he
    have ht := h.fixed_face ho (hg _ (Finset.notMem_erase _ _)) he
    ext l
    by_cases hl : l ∈ F
    · exact ht l hl
    exact hg _ (by simp [hl])
  have he := h.euler
  rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr ho),
    Multiset.toFinset_card_of_nodup h.faces_nodup, sides,
    Multiset.toFinset_card_of_nodup h.darts_nodup]
  have h₁ := Finset.card_pos.mpr ⟨_, hv⟩
  have h₂ : 0 < F.toFinset.card := Finset.card_pos.mpr ⟨_, Multiset.mem_toFinset.mpr ho⟩
  rw [Multiset.toFinset_card_of_nodup h.faces_nodup] at h₂
  omega

end Disk

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
