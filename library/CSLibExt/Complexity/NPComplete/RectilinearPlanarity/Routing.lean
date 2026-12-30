/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Reflection
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshDrawing

/-!
# Signed gates and drawings of the board

Read one assignment from the first lower boundary and propagate
it through the right half only. In the opposite direction, use
both halves to close all ports before applying the mesh theorem.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

variable {c i : ℕ} {gs : List Gate} {q : Link → ℤ}

private theorem read_gate (b : (board c gs.length).Balanced q)
    (hk : ∀ e ∈ (board c gs.length).links, (q e).natAbs = weights c gs e)
    (hi : i < gs.length) :
    OnGate c gs[i] (fun x r => q (east (half c + x) (rowBase c i + r)))
      (fun x r => -q (north (half c + x) (rowBase c i + r))) := by
  have hx (x) (h : x ≤ c + 2) : half c + x < (board c gs.length).w := by
    simp only [board, half]
    omega
  have hy (r) (h : r ≤ 12) : rowBase c i + r < (board c gs.length).h := by
    simp only [board, rowBase]
    omega
  constructor
  · intro x h r hr
    rw [hk _ (Mesh.mem_east.mpr ⟨hx x h.le,(hy r hr).le⟩),
      ← (wire_weights c x hi).1 r hr]
    simp [weights,east,cellX]
  · intro x h r hr
    rw [Int.natAbs_neg, hk _ (Mesh.mem_north.mpr ⟨(hx x h).le,hy r hr.le⟩),
      ← (wire_weights c x hi).2 r hr]
    simp [weights,north,wallX]
  · intro x h r hr
    have he := b.balance _ (hx x h.le) _ (hy r hr.le)
    simp only [curl, Nat.add_assoc] at he
    omega

private theorem read_gates (hg : Bounded c gs) (b : (board c gs.length).Balanced q)
    (hk : ∀ e ∈ (board c gs.length).links, (q e).natAbs = weights c gs e) : Soluble gs := by
  by_cases hem : gs = []
  · exact ⟨fun _ => false, by simp [hem]⟩
  let v (i x : ℕ) := q (east (half c + x) (rowBase c i))
  let a (x : ℕ) := decide (v 0 x = 1)
  have step (i) (hi : i < gs.length) (ha : ∀ x < c, v i x = spin (a x)) :
      (∀ x < c, v (i + 1) x = spin (a x)) ∧ Gate.holds gs[i] a := by
    obtain ⟨hv,he⟩ := (read_gate b hk hi).read (hg _ (List.getElem_mem hi)) (a := a) ha
    refine ⟨fun x hx => ?_, he⟩
    unfold v
    rw [show rowBase c (i + 1) = rowBase c i + 12 by unfold rowBase; omega]
    exact hv x hx
  have same (i : ℕ) (hi : i ≤ gs.length) : ∀ x < c, v i x = spin (a x) := by
    induction i with
    | zero =>
      intro x hx
      have hv : (v 0 x).natAbs = 1 := by
        have ht := (read_gate b hk (i := 0) (List.length_pos_iff.mpr hem)).vert x
          (by omega) 0 (by decide)
        simpa [v,gateWV,hx] using ht
      simp only [a, spin, decide_eq_true_eq]
      split <;> omega
    | succ i ih => exact (step i hi (ih (by omega))).1
  refine ⟨a, ?_⟩
  rw [List.forall_mem_iff_getElem]
  exact fun j hj => (step j hj (same j hj.le)).2

private theorem sign_board (hg : Bounded c gs) {a : ℕ → Bool}
    (ha : ∀ g ∈ gs, Gate.holds g a) :
    (board c gs.length).Balanced (reflected c gs a) := by
  let m := board c gs.length
  have hp := weights_padded c gs
  have zero (e) (he : e ∈ m.links)
      (hz : e.1.1 ≤ 1 ∨ e.1.2 ≤ 1 ∨ m.w ≤ e.1.1 + 1 ∨ m.h ≤ e.1.2 + 1) :
      reflected c gs a e = 0 := by
    exact Int.natAbs_eq_zero.mp ((reflected_size _ _ _ _).trans (hp.blank e he hz))
  refine ⟨?_, ?_, ?_, fun x _ y _ => reflected_curl hg ha x y⟩
  · intro e he
    have := (reflected_size c gs a e).trans_le (hp.small e he)
    rw [abs_le]
    omega
  · intro x hx
    exact ⟨zero _ (Mesh.mem_east.mpr ⟨hx,Nat.zero_le _⟩) (.inr (.inl (Nat.zero_le _))),
      zero _ (Mesh.mem_east.mpr ⟨hx,le_rfl⟩) (.inr (.inr (.inr (Nat.le_succ _))))⟩
  · intro y hy
    exact ⟨zero _ (Mesh.mem_north.mpr ⟨Nat.zero_le _,hy⟩) (.inl (Nat.zero_le _)),
      zero _ (Mesh.mem_north.mpr ⟨le_rfl,hy⟩) (.inr (.inr (.inl (Nat.le_succ _))))⟩

/-- A gate list with names below the column count has a common
solution exactly when its weighted board has a marked drawing. -/
theorem routed_iff (hg : Bounded c gs) :
    (∃ p, (board c gs.length).Draws (weights c gs) p) ↔ Soluble gs := by
  rw [(weights_padded c gs).draws_iff]
  exact ⟨fun ⟨_,b,hk⟩ => read_gates hg b hk,
    fun ⟨a,ha⟩ => ⟨_, sign_board hg ha, fun e _ => reflected_size c gs a e⟩⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
