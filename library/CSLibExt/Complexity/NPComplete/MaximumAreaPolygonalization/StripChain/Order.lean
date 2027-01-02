/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Charges

/-!
# Wire incidences on a spanning path
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

/-- At each interior index of the list, one of the two adjacent positions
is the wire neighbor. -/
def UsesWire (s : ι → Site) (l : List ι) : Prop :=
  ∀ i, ∀ _ : i + 2 < l.length,
    (s l[i + 1]).wire = (s l[i]).pos ∨ (s l[i + 1]).wire = (s l[i + 2]).pos

private theorem interior (h : Board d s adj r) {l : List ι}
    (hn : l.Nodup) (hc : l.IsChain adj) (i : ℕ) (hi : i + 2 < l.length) :
    let v := s l[i + 1]
    let x := (s l[i]).pos
    let y := (s l[i + 2]).pos
    v.other ≠ .terminal ∧ ((∃ a, v.other = .bend a) →
      ∀ z ∈ neighbors v, z = x ∨ z = y) ∧
    (v.wire = x ∨ v.wire = y ∨ ∃ a c, v.other = .corner a c) := by
  have hx := (h.edges _ _).mp (h.symmetric _ _ (List.isChain_iff_getElem.mp hc i (by omega)))
  have hy := (h.edges _ _).mp (List.isChain_iff_getElem.mp hc (i + 1) hi)
  have hne : (s l[i]).pos ≠ (s l[i + 2]).pos :=
    fun e => (show i ≠ i + 2 by omega) (hn.getElem_inj_iff.mp (h.different e))
  dsimp only
  cases he : (s l[i + 1]).other <;>
    simp [neighbors, he] at hx hy ⊢ <;> grind

private theorem forced (h : Board d s adj r) {l : List ι}
    (hn : l.Nodup) (hc : l.IsChain adj) (hm : ∀ j, j ∈ l)
    (hf : (s (l.head (List.ne_nil_of_mem (hm r)))).other = .terminal)
    (hl : (s (l.getLast (List.ne_nil_of_mem (hm r)))).other = .terminal)
    (hw : ∀ i a c, (s i).other = .corner a c → ∀ j, (s i).wire = (s j).pos →
      (s j).other = .terminal ∨ ∃ z, (s j).other = .bend z) : UsesWire s l := by
  intro i hi
  rcases (interior h hn hc i hi).2.2 with e | e | ⟨a, c, he⟩
  · exact .inl e
  · exact .inr e
  obtain ⟨j, hj⟩ := h.listed l[i + 1] _ (by simp [neighbors] : (s l[i + 1]).wire ∈ _)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hm j)
  have hm' := (h.edges _ _).mp (h.symmetric _ _ ((h.edges _ _).mpr
    (show (s l[k]).pos ∈ neighbors (s l[i + 1]) by rw [hj]; simp [neighbors])))
  have near : k = i ∨ k = i + 2 := by
    by_cases ht : (s l[k]).other = .terminal
    · simp only [neighbors, ht, List.mem_cons, List.not_mem_nil, or_false] at hm'
      have same : ∀ j, ∀ hj : j < l.length, (j + 1 = k ∨ k + 1 = j) → j = i + 1 := by
        intro j hj hn'
        have hkj : adj l[k] l[j] := by
          rcases hn' with rfl | rfl
          · exact h.symmetric _ _ (List.isChain_iff_getElem.mp hc _ hk)
          · exact List.isChain_iff_getElem.mp hc _ hj
        have hz := (h.edges _ _).mp hkj
        simp only [neighbors, ht, List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hn.getElem_inj_iff.mp (h.different (hz.trans hm'.symm))
      by_cases h0 : k = 0
      · have := same 1 (by omega) (by omega)
        omega
      have := same (k - 1) (by omega) (by omega)
      omega
    have h0 : k ≠ 0 := by
      rw [List.head_eq_getElem] at hf
      exact fun e => ht (by subst k; exact hf)
    have h1 : k ≠ l.length - 1 := by
      rw [List.getLast_eq_getElem] at hl
      exact fun e => ht (by subst k; exact hl)
    obtain _ | m := k
    · contradiction
    have hb := (hw _ _ _ he _ hj.symm).resolve_left ht
    rcases (interior h hn hc m (by omega)).2.1 hb _ hm' with e | e <;>
      have := hn.getElem_inj_iff.mp (h.different e) <;> omega
  rcases near with rfl | rfl
  · exact .inl hj.symm
  · exact .inr hj.symm

/-- On a board with a second terminal and only bends or terminals across
corner wires, a spanning path from the root gives a simple path from
the root to a terminal using the wire at every interior index. The sites
of its nonempty tail permute the remaining sites. -/
theorem order (h : Board d s adj r)
    (ht : ∃ t, t ≠ r ∧ (s t).other = .terminal)
    (hw : ∀ i a c, (s i).other = .corner a c → ∀ j, (s i).wire = (s j).pos →
      (s j).other = .terminal ∨ ∃ z, (s j).other = .bend z)
    (hp : Spans adj r) :
    ∃ j l, (r :: j :: l).Nodup ∧ (r :: j :: l).IsChain adj ∧
      ((j :: l).map s).Perm d.rest ∧ (s ((j :: l).getLast (by simp))).other = .terminal ∧
      UsesWire s (r :: j :: l) := by
  obtain ⟨l, hn, hm, hc⟩ := hp
  obtain ⟨t, hne, ht⟩ := ht
  obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp (hm t)
  cases k with
  | zero => exact (hne hkt.symm).elim
  | succ k =>
    have he : (s ((r :: l).getLast (by simp))).other = .terminal := by
      rw [List.getLast_eq_getElem]
      have hlast : k + 1 = (r :: l).length - 1 := by
        by_contra h'
        exact (interior h hn hc k (by omega)).1 (hkt ▸ ht)
      rw [(hn.getElem_inj_iff (i := k + 1) (hi := hk) (hj := by simp)).mpr hlast |>.symm, hkt]
      exact ht
    have hu := forced h hn hc hm (by simpa [h.start] using h.terminal) he hw
    obtain ⟨w, hw', hm', hs⟩ := h.enumeration
    have hperm := ((List.perm_ext_iff_of_nodup hn hw').mpr
      (fun a => iff_of_true (hm a) (hm' a))).map s
    rw [hs, List.map_cons, h.start] at hperm
    cases l with
    | nil => simp at hk
    | cons j l => exact ⟨j, l, hn, hc, hperm.cons_inv, he, hu⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain
