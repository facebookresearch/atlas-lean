/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Tree

/-!
# The tracks of a switch rectangle are separate trees

Follow a parent until the first outlet. This assigns a unique slot to
all the unmarked branches as well as the tracks. A contour of the closed
rectangle visits just the mark and outlet belonging to that slot.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Core

open Block Equiv.Perm

variable {w : ℕ} {cut : Bool} {p q : Point}

/-- Follow a core bond towards its outlet, stopping at the last block. -/
inductive ToOutlet (cut : Bool) (s : Fin (2 * w)) : Point → Prop
  | done : ToOutlet cut s (outlet s, -29)
  | step {p q : Point} : Parent w cut p q → ToOutlet cut s q → ToOutlet cut s p

private theorem direction (h : Neighbor p q) : ∃ d, q = p + delta d := by
  rcases h with ⟨hx, e | e⟩ | ⟨hy, e | e⟩
  · exact ⟨2, by simp [delta, Prod.ext_iff]; omega⟩
  · exact ⟨0, by simp [delta, Prod.ext_iff]; omega⟩
  · exact ⟨1, by simp [delta, Prod.ext_iff]; omega⟩
  · exact ⟨3, by simp [delta, Prod.ext_iff]; omega⟩

instance finiteWhite : Finite (sewing w cut).White := by
  let key (b : (sewing w cut).White) : Fin (10 * w + 7) × Fin (2 * w + 32) :=
    have h : Inside w b.val := b.property.1
    ⟨⟨(b.val.1 + 5 * (w : ℤ) + 2).toNat, by unfold Inside at h; omega⟩,
      ⟨(b.val.2 + 29).toNat, by unfold Inside at h; omega⟩⟩
  apply Finite.of_injective key
  intro x y he
  have a : Inside w x.val := x.property.1
  have b : Inside w y.val := y.property.1
  unfold Inside at a b
  simp only [key, Prod.mk.injEq, Fin.mk.injEq] at he
  apply Subtype.ext
  apply Prod.ext <;> omega

variable (hw : 1 ≤ w) (upper : w ≤ 6)

include upper in
theorem toOutlet_track (s : Fin (2 * w)) (k : ℤ) (hk : 1 ≤ k) (hl : k ≤ length s) :
    ToOutlet cut s (track s k) := by
  induction k using (measure (fun i : ℤ => (length s - i).toNat)).wf.induction with
  | h k ih =>
    rcases hl.eq_or_lt with rfl | lt
    · rw [(ends upper s).2.2]; exact .done
    have e : (length s - (k + 1)).toNat < (length s - k).toNat := by omega
    exact .step (.path s k hk lt) (ih (k + 1) e (by omega) lt)

include hw upper in
theorem exists_slot (h : White w p) (cut : Bool) : ∃ s : Fin (2 * w), ToOutlet cut s p := by
  induction p using (measure (cost w cut)).wf.induction with
  | h p ih =>
    rcases outlet_or_parent upper h cut with ⟨s, rfl⟩ | ⟨q, e⟩
    · exact ⟨s, .done⟩
    obtain ⟨-, hq, -, lt⟩ := parent_step hw upper e
    obtain ⟨s, hs⟩ := ih q lt hq
    exact ⟨s, .step e hs⟩

include hw upper in
theorem ToOutlet.unique {s t : Fin (2 * w)} (a : ToOutlet cut s p) (b : ToOutlet cut t p) :
    s = t := by
  have stop (u : Fin (2 * w)) (q) (e : Parent w cut (outlet u, -29) q) : False := by
    have h := (parent_step hw upper e).2.2.2
    rw [← (ends upper u).2.2, (cost_track upper u _ (by have := bounds upper u; omega) le_rfl).1]
      at h
    omega
  induction a with
  | done =>
    generalize eq : (outlet s, (-29 : ℤ)) = z at b
    cases b with
    | done =>
      have e := (Prod.mk.inj eq).1
      rcases lt_trichotomy s t with h | h | h
      · have := spaced h; omega
      · exact h
      · have := spaced h; omega
    | step e _ => exact (stop s _ (eq.symm ▸ e)).elim
  | @step p q e _ ih =>
    cases b with
    | done => exact (stop t q e).elim
    | step f h => exact ih ((parent_single upper e f).symm ▸ h)

/-- The individual track block at an admissible index. -/
def block (upper : w ≤ 6) (cut : Bool) (s : Fin (2 * w)) (k : ℤ) (hk : 1 ≤ k)
    (hl : k ≤ length s) : (sewing w cut).White :=
  have h := clear upper (p := track s k) ⟨s, k, hk, hl, rfl⟩ cut
  ⟨track s k, h.1, fun e => h.2 (.inl e)⟩

/-- Contact next to the switch, on the side towards the hub. -/
def mark (upper : w ≤ 6) (cut : Bool) (s : Fin (2 * w)) : (sewing w cut).White × Fin 4 :=
  (block upper cut s 1 le_rfl (by have := bounds upper s; omega), face s + 2)

/-- The end where an exterior wire can attach. -/
def port (upper : w ≤ 6) (cut : Bool) (s : Fin (2 * w)) : (sewing w cut).White × Fin 4 :=
  (block upper cut s (length s) (by have := bounds upper s; omega) le_rfl, 0)

include hw upper in
theorem slot_step {s : Fin (2 * w)} (x : (sewing w cut).White × Fin 4)
    (h : ToOutlet cut s x.1.val) :
    ToOutlet cut s ((sewing w cut).seams.contour x).1.val := by
  let S := sewing w cut
  change ToOutlet cut s (S.exchange x).1.val
  obtain ⟨b, d⟩ := x
  by_cases use : S.Used b d
  · rw [S.cross use]
    rcases use.2 with e | e
    · obtain ⟨t, ht⟩ := exists_slot hw upper (S.other _ _ use).property cut
      have eq := ToOutlet.unique hw upper h (.step e ht)
      exact eq.symm ▸ ht
    exact .step e h
  rw [S.fixed use]
  exact h

include hw upper in
theorem reach_port {s : Fin (2 * w)} (x : (sewing w cut).White × Fin 4)
    (h : ToOutlet cut s x.1.val) :
    (sewing w cut).seams.contour.SameCycle x (port upper cut s) := by
  let S := sewing w cut
  have all := S.seams.corners (core_forest hw upper cut)
  generalize eq : x.1.val = p at h
  induction h generalizing x with
  | done =>
    have he : x.1 = (port upper cut s).1 := Subtype.ext (eq.trans (ends upper s).2.2.symm)
    exact (all x.1 x.2 (port upper cut s).2).trans (by rw [he])
  | @step p q e _ ih =>
    obtain ⟨-, hq, near, -⟩ := parent_step hw upper e
    obtain ⟨d, rfl⟩ := direction near
    subst p
    have u : S.Used x.1 d := ⟨hq, .inl e⟩
    apply (all x.1 x.2 d).apply_right.trans
    apply ih
    change (S.exchange (x.1, d)).1.val = _
    rw [S.cross u]
    rfl

include hw upper in
theorem closed_core (x : (sewing w cut).White × Fin 4) :
    ∃! s, (sewing w cut).seams.contour.SameCycle x (mark upper cut s) := by
  let c := (sewing w cut).seams.contour
  have start (s : Fin (2 * w)) : ToOutlet cut s (mark upper cut s).1.val :=
    toOutlet_track upper s 1 le_rfl (by have := bounds upper s; omega)
  obtain ⟨s, hs⟩ := exists_slot hw upper x.1.property cut
  refine ⟨s, (reach_port hw upper x hs).trans (reach_port hw upper _ (start s)).symm, ?_⟩
  intro t h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have step (i : ℕ) : ToOutlet cut s ((c ^ i) x).1.val := by
    induction i with
    | zero => exact hs
    | succ i ih => rw [pow_succ', mul_apply]; exact slot_step hw upper _ ih
  apply ToOutlet.unique hw upper (start t)
  rw [← hn]
  exact step n

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Core
