/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Contacts

/-!
# Reading tile transitions

In every circuit within the bound, a tile with one left connection has the same
state on its right. If both vertical detours are used, the state satisfies the literal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout.Circuit

variable {n m : ℕ} {g : Grid} (C : Circuit n m g)

instance instDecidableAdj (p q : Pt) : Decidable (C.Adj p q) := by unfold Adj; infer_instance

def used (i j u v : ℕ) := decide (C.Adj (cell g i j u) (endpoint g i j m u v))

private theorem at_entry (i j : ℕ) (a : Entry) (ha : a ∈ incident) (e : Key) (he : e ∈ a.2) :
    C.used i j e.1 e.2 = true ↔
    C.Adj (cell g i j a.1) (endpoint g i j m a.1 (other a.1 e)) := by
  obtain ⟨hk, hr⟩ := entry_ok a ha
  obtain ⟨h, hl⟩ := hr _ he
  rw [used, decide_eq_true_eq]
  rcases h with h | h
  · simp [h, other]
  · have he' : e.2 < 36 := h ▸ hk
    rw [show other a.1 e = e.1 by simp [other, h, hl.ne'], h,
      internal _ _ _ _ _ _ he', internal _ _ _ _ _ _ (hl.trans he')]
    exact ⟨C.symm, C.symm⟩

private theorem entry_deg {i j : ℕ} (hi : i < 2 * n + 2) (hj : j < m) :
    (incident.all fun r => countB 2 (r.2.map fun p => C.used i j p.1 p.2)) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  let x := cell g i j a.1
  let A := fun e => endpoint g i j m a.1 (other a.1 e)
  let L := a.2.map A
  have hn : L.Nodup := entry_nodup _ _ _ _ _ ha
  have hm : x ∈ board n m g := List.mem_append_left _
    (List.mem_append_right _ (cell_mem g hi hj (entry_ok _ ha).1))
  obtain ⟨u,v,hne,hh⟩ := C.degree x hm
  have hL (z : Pt) (h : C.Adj x z) : z ∈ L := List.mem_map.mpr (C.covers hi hj a ha z h)
  have hperm : (L.filter fun y => decide (C.Adj x y)).Perm [u,v] := by
    apply (List.perm_ext_iff_of_nodup (hn.filter _) (by simp [hne])).mpr
    intro z
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun hz => (hh z).mp hz.2, fun hz => ⟨hL z ((hh z).mpr hz), (hh z).mpr hz⟩⟩
  have he : a.2.map (fun p => C.used i j p.1 p.2) = L.map (fun y => decide (C.Adj x y)) := by
    rw [show L = a.2.map A from rfl, List.map_map]
    apply List.map_congr_left
    intro e he
    rw [Bool.eq_iff_iff, C.at_entry i j a ha e he]
    simp only [Function.comp_apply, decide_eq_true_eq, x, A]
  rw [countB_iff, he, List.count_eq_countP, List.countP_map]
  simp only [Function.comp_def, List.countP_eq_length_filter]
  exact hperm.length_eq

private theorem entry_cuts {i j : ℕ} (hi : i < 2 * n + 2) (hj : j < m) :
    (cuts.all fun r => r.2.any fun p => C.used i j p.1 p.2) = true := by
  have tab : ∀ r ∈ cuts, r.1 ≠ [] ∧ ∀ k ∈ r.1, ∃ a ∈ incident,
      a.1 = k ∧ ∀ e ∈ a.2, e ∈ r.2 ∨ (other a.1 e < 36 ∧ other a.1 e ∈ r.1) := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨hne, ht⟩ := tab r hr
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
  have hb (v : ℕ) (hv : v ∈ r.1) : v < 36 := by
    obtain ⟨a, ha, rfl, _⟩ := ht _ hv; exact (entry_ok _ ha).1
  let P := fun p => ∃ v ∈ r.1, cell g i j v = p
  have hq : ¬ P (18,35) := by
    rintro ⟨v,hv,he⟩
    have := (cell_box g i j v (hb v hv)).1
    rw [he] at this; simp at this
  have hm : cell g i j k ∈ board n m g := List.mem_append_left _
    (List.mem_append_right _ (cell_mem g hi hj (hb k hk)))
  obtain ⟨⟨p,q⟩,he,⟨v,hv,hv'⟩,hout⟩ := C.exits P _ hm ⟨k,hk,rfl⟩ _
    (by simp [board, frame, closure]) hq
  change cell g i j v = p at hv'
  subst p
  obtain ⟨a, ha, rfl, hc⟩ := ht v hv
  have hy : C.Adj (cell g i j a.1) q := Or.inl he
  obtain ⟨e, he', heq⟩ := C.covers hi hj a ha q hy
  subst q
  rcases hc _ he' with h | ⟨h, hk⟩
  · exact List.any_eq_true.mpr ⟨e, h, (C.at_entry i j a ha e he').mpr hy⟩
  · exact (hout ⟨_, hk, (internal _ _ _ _ _ _ h).symm⟩).elim

private theorem gates {i j : ℕ} (hi : i < 2 * n + 2) (hj : j < m) :
    ((C.used i j 4 5 || C.used i j 6 7) = true → (g i j).1 = true) ∧
    ((C.used i j 28 29 || C.used i j 30 31) = true → (g i j).2 = true) := by
  have h (x y : ℕ) (hx : x < 36) (hy : y < 36) (he : C.used i j x y = true) :
      sq ((tile (g i j)).getD x (0,0)) ((tile (g i j)).getD y (0,0)) ≤ 36 := by
    rw [used, decide_eq_true_eq, internal _ _ _ _ _ _ hy] at he
    have hd := C.near_body (by omega) he (Or.inr (cell_mem g hi hj hx))
      (Or.inr (cell_mem g hi hj hy))
    rwa [cell, cell, shift_sq] at hd
  constructor <;> intro h' <;> rcases Bool.or_eq_true_iff.mp h' with he | he <;>
    have hh := h _ _ (by decide) (by decide) he <;> clear h <;> revert hh <;>
    rcases g i j with ⟨_ | _, _ | _⟩ <;> decide +kernel

theorem transition {i j : ℕ} (hi : i < 2 * n + 2) (hj : j < m) (b : Bool)
    (hl : C.used i j 12 36 = !b) (hl' : C.used i j 18 36 = b) :
    C.used i j 17 37 = (!b) ∧ C.used i j 23 37 = b ∧
      (C.Adj (cell g i j 1) (gap i j 4) → C.Adj (cell g i j 33) (gap (i + 1) j 0) →
        (if b then (g i j).2 else (g i j).1) = true) := by
  have hu := C.upper hi hj
  have hd := C.lower hi hj
  have hu' := upper_pts g i j m
  have hd' := lower_pts g i j m
  have ht : C.used i j 1 38 = C.used i j 2 38 := by
    rw [Bool.eq_iff_iff, used, used, decide_eq_true_eq, decide_eq_true_eq, hu'.1, hu'.2,
      hu.1, hu.2]
  have hb : C.used i j 33 39 = C.used i j 34 39 := by
    rw [Bool.eq_iff_iff, used, used, decide_eq_true_eq, decide_eq_true_eq, hd'.1, hd'.2,
      hd.1, hd.2]
  have hg := C.gates hi hj
  have H := tile_logic (C.used i j) _ _ b (C.entry_deg hi hj) (C.entry_cuts hi hj)
    hg.1 hg.2 hl hl' ht hb
  exact ⟨H.1, H.2.1, fun h₁ h₂ => H.2.2 (by rwa [used, decide_eq_true_eq, hu'.1])
    (by rwa [used, decide_eq_true_eq, hd'.1])⟩

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout.Circuit
