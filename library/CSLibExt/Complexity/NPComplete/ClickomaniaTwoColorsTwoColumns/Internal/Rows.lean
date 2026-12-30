/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Pieces

/-!
# Where the present pieces lie

For one column (`Spec`) and a set `P` of present pieces: the rows of the runs of gadget `j`, and the
converse, that a tile of a piece lies in the rows of that piece.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

theorem get_mid {α : Type} {A M C : List α} {i : ℕ} (hi : i < M.length) :
    (A ++ (M ++ C))[A.length + i]? = M[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi]

theorem loc_mid {α : Type} {A M C : List α} {x : α} (hA : x ∉ A) (hC : x ∉ C) {r : ℕ}
    (h : (A ++ (M ++ C))[r]? = some x) : A.length ≤ r ∧ r < A.length + M.length := by
  obtain ⟨hr, he⟩ := List.getElem?_eq_some_iff.1 h
  constructor
  · by_contra hlt
    rw [List.getElem_append_left (by omega)] at he
    exact hA (he ▸ List.getElem_mem _)
  · by_contra hlt
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at he
    exact hC (he ▸ List.getElem_mem _)

theorem altG_succ {α : Type} (x y : α) (h : ℕ) :
    altG x y (h + 1) = altG x y h ++ [if h % 2 = 0 then x else y] := by
  simp [altG, List.range_succ]

theorem mem_altG {α : Type} {x y v : α} {h : ℕ} (hv : v ∈ altG x y h) : v = x ∨ v = y := by
  simp only [altG, List.mem_map] at hv
  obtain ⟨r, -, rfl⟩ := hv
  split_ifs <;> simp

/- An alternating list keeps only its first piece. -/
theorem filter_altG_left {x y : Pc} {P : Pc → Bool} (hx : P x = true) (hy : P y = false) (h : ℕ) :
    (altG x y h).filter P = List.replicate ((h + 1) / 2) x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [altG_succ, List.filter_append, ih]
    rcases Nat.mod_two_eq_zero_or_one h with h0 | h0
    · rw [ite_eq_left h0, show (h + 1 + 1) / 2 = (h + 1) / 2 + 1 by omega, List.replicate_succ']
      simp [hx]
    · rw [ite_eq_right (by omega), show (h + 1 + 1) / 2 = (h + 1) / 2 by omega]
      simp [hy]

/- An alternating list keeps only its second piece. -/
theorem filter_altG_right {x y : Pc} {P : Pc → Bool} (hx : P x = false) (hy : P y = true) (h : ℕ) :
    (altG x y h).filter P = List.replicate (h / 2) y := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [altG_succ, List.filter_append, ih]
    rcases Nat.mod_two_eq_zero_or_one h with h0 | h0
    · rw [ite_eq_left h0, show (h + 1) / 2 = h / 2 by omega]
      simp [hx]
    · rw [ite_eq_right (by omega), show (h + 1) / 2 = h / 2 + 1 by omega, List.replicate_succ']
      simp [hy]

namespace Spec

/- The names used by a column are those of its own gadget. -/
structure Ok (C : Spec) : Prop where
  base : ∀ x ∈ C.base, x.idx = 0
  G : ∀ j, C.G j = .gl j ∨ C.G j = .gr j
  U : ∀ j, C.U j = .ul j ∨ C.U j = .ur j

variable {C : Spec} {P : Pc → Bool} {m j : ℕ}

theorem Ok.idx_gad (h : C.Ok) {x : Pc} (hx : x ∈ C.gad j) : x.idx = j + 1 := by
  simp only [gad, mid, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with ((⟨-, rfl⟩ | (⟨-, rfl⟩ | hx) | ⟨-, rfl⟩) | rfl) | ⟨-, rfl⟩
  · rcases h.G j with e | e <;> rw [e] <;> rfl
  · rfl
  · rcases mem_altG hx with rfl | rfl <;> rfl
  · rfl
  · rcases h.U j with e | e <;> rw [e] <;> rfl
  · rfl

theorem Ok.idx_up (h : C.Ok) {x : Pc} (hx : x ∈ C.up j) : x.idx ≤ j := by
  simp only [up, List.mem_append, List.mem_flatMap, List.mem_range] at hx
  rcases hx with hx | ⟨i, hi, hx⟩
  · rw [h.base x hx]; exact Nat.zero_le _
  · rw [h.idx_gad hx]; exact hi

/- The kept part of the middle of a gadget. -/
def midF (C : Spec) (P : Pc → Bool) (j : ℕ) : List Pc :=
  if P (.c j) then C.mid j else if P (.d j) then List.replicate (C.k2 + 1) (.d j) else []

theorem filter_mid (hcd : P (.c j) = true → P (.d j) = true) : (C.mid j).filter P = C.midF P j := by
  unfold mid midF
  cases hc : P (.c j) with
  | true =>
    rw [ite_eq_left rfl]
    refine List.filter_eq_self.2 fun x hx => ?_
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (⟨-, rfl⟩ | hx) | ⟨-, rfl⟩
    · exact hc
    · rcases mem_altG hx with rfl | rfl
      · exact hcd hc
      · exact hc
    · exact hc
  | false =>
    rw [ite_eq_right (by simp), List.filter_append, List.filter_append, List.filter_replicate,
      List.filter_replicate, ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]),
      List.nil_append,
      List.append_nil]
    cases hd : P (.d j) with
    | true =>
      rw [ite_eq_left rfl, filter_altG_left hd hc, show (2 * C.k2 + 1 + 1) / 2 = C.k2 + 1 by omega]
    | false =>
      rw [ite_eq_right (by simp)]
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      rcases mem_altG hx with rfl | rfl
      · simp [hd]
      · simp [hc]

/- The number of rows present below gadget `j`, and below its middle, its upper gate, its
separator. -/
def r0 (C : Spec) (P : Pc → Bool) (j : ℕ) : ℕ := ((C.up j).filter P).length
def r1 (C : Spec) (P : Pc → Bool) (j : ℕ) : ℕ := C.r0 P j + if P (C.G j) then C.k0 else 0
def r2 (C : Spec) (P : Pc → Bool) (j : ℕ) : ℕ :=
  C.r1 P j + if P (.c j) then C.k1 + (2 * C.k2 + 1) + C.k3 else if P (.d j) then C.k2 + 1 else 0
def r3 (C : Spec) (P : Pc → Bool) (j : ℕ) : ℕ := C.r2 P j + if P (C.U j) then 1 else 0

theorem length_midF : (C.midF P j).length =
    if P (.c j) then C.k1 + (2 * C.k2 + 1) + C.k3 else if P (.d j) then C.k2 + 1 else 0 := by
  unfold midF mid
  split_ifs <;> simp [altG_length, Nat.add_assoc]

/- The kept part of a run. -/
def runF (P : Pc → Bool) (x : Pc) (k : ℕ) : List Pc := if P x then List.replicate k x else []

theorem length_runF (x : Pc) (k : ℕ) : (runF P x k).length = if P x then k else 0 := by
  unfold runF; split_ifs <;> simp

theorem mem_runF {x y : Pc} {k : ℕ} (h : y ∈ runF P x k) : y = x := by
  unfold runF at h
  split_ifs at h
  · exact List.eq_of_mem_replicate h
  · simp at h

theorem filter_gad (hcd : P (.c j) = true → P (.d j) = true) : (C.gad j).filter P =
    runF P (C.G j) C.k0 ++ C.midF P j ++ runF P (C.U j) 1 ++ runF P (.s j) (C.k4 j) := by
  unfold gad runF
  rw [List.filter_append, List.filter_append, List.filter_append, filter_mid hcd,
    List.filter_replicate, List.filter_replicate]
  congr 2
  simp [List.filter_singleton]

theorem r0_succ (hcd : P (.c j) = true → P (.d j) = true) :
    C.r0 P (j + 1) = C.r3 P j + if P (.s j) then C.k4 j else 0 := by
  unfold r3 r2 r1 r0 up
  rw [List.range_succ, List.flatMap_append, ← List.append_assoc, List.filter_append,
    List.length_append, List.flatMap_singleton, filter_gad hcd]
  simp only [List.length_append, length_runF, length_midF]
  omega

/- The present tiles of the column around gadget `j`. -/
theorem split (C : Spec) (hj : j < m) (hcd : P (.c j) = true → P (.d j) = true) :
    ∃ tl : List Pc, (∀ x ∈ tl, ∃ i, j < i ∧ x ∈ C.gad i) ∧
      (C.up m).filter P = (C.up j).filter P ++ (runF P (C.G j) C.k0 ++ (C.midF P j ++
        (runF P (C.U j) 1 ++ (runF P (.s j) (C.k4 j) ++ tl)))) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - j - 1, by omega⟩
  refine ⟨(((List.range d).map (j + 1 + ·)).flatMap C.gad).filter P, fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 (List.mem_of_mem_filter hx)
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨k, -, rfl⟩ := hi
    exact ⟨_, by omega, hx⟩
  · unfold up
    rw [List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, ← List.append_assoc, ← List.append_assoc, List.filter_append,
      List.filter_append, filter_gad hcd]
    simp only [List.append_assoc]

theorem Ok.not_up (h : C.Ok) {x : Pc} (hx : x.idx = j + 1) : x ∉ (C.up j).filter P := fun hm => by
  have := h.idx_up (List.mem_of_mem_filter hm)
  omega

theorem Ok.not_tl (h : C.Ok) {x : Pc} {tl : List Pc} (htl : ∀ x ∈ tl, ∃ i, j < i ∧ x ∈ C.gad i)
    (hx : x.idx = j + 1) : x ∉ tl := fun hm => by
  obtain ⟨i, hi, hm⟩ := htl x hm
  have := h.idx_gad hm
  omega

theorem mem_midF {x : Pc} (hx : x ∈ C.midF P j) : x = .c j ∨ x = .d j := by
  unfold midF mid at hx
  split_ifs at hx
  · simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (⟨-, rfl⟩ | hx) | ⟨-, rfl⟩
    · exact .inl rfl
    · exact (mem_altG hx).symm
    · exact .inl rfl
  · exact .inr (List.eq_of_mem_replicate hx)
  · simp at hx

section Look

variable (h : C.Ok) (hj : j < m) (hcd : P (.c j) = true → P (.d j) = true)
include hj hcd

theorem row_G (hG : P (C.G j) = true) {i : ℕ} (hi : i < C.k0) :
    ((C.up m).filter P)[C.r0 P j + i]? = some (C.G j) := by
  obtain ⟨tl, -, e⟩ := C.split hj hcd
  rw [e, r0, get_mid (by rw [length_runF, ite_eq_left hG]; exact hi), runF, ite_eq_left hG,
    List.getElem?_replicate, ite_eq_left hi]

theorem row_mid {i : ℕ} (hi : i < (C.midF P j).length) :
    ((C.up m).filter P)[C.r1 P j + i]? = (C.midF P j)[i]? := by
  obtain ⟨tl, -, e⟩ := C.split hj hcd
  have hl : C.r1 P j = ((C.up j).filter P ++ runF P (C.G j) C.k0).length := by
    rw [List.length_append, length_runF, r1, r0]
  rw [e, ← List.append_assoc ((C.up j).filter P), hl, get_mid hi]

theorem row_c1 (hc : P (.c j) = true) {i : ℕ} (hi : i < C.k1) :
    ((C.up m).filter P)[C.r1 P j + i]? = some (.c j) := by
  rw [row_mid hj hcd (by rw [length_midF, ite_eq_left hc]; omega), midF, ite_eq_left hc, mid,
    List.append_assoc, List.getElem?_append_left (by simpa using hi), List.getElem?_replicate,
    ite_eq_left hi]

theorem row_c2 (hc : P (.c j) = true) {i : ℕ} (hi : i < 2 * C.k2 + 1) :
    ((C.up m).filter P)[C.r1 P j + C.k1 + i]? = some (if i % 2 = 0 then .d j else .c j) := by
  have e := get_mid (A := List.replicate C.k1 (Pc.c j)) (M := altG (Pc.d j) (Pc.c j) (2 * C.k2 + 1))
    (C := List.replicate C.k3 (Pc.c j)) (i := i) (by rw [altG_length]; exact hi)
  rw [List.length_replicate, altG_getElem? hi] at e
  rw [Nat.add_assoc, row_mid hj hcd (by rw [length_midF, ite_eq_left hc]; omega), midF,
    ite_eq_left hc, mid,
    List.append_assoc]
  exact e

theorem row_c3 (hc : P (.c j) = true) {i : ℕ} (hi : i < C.k3) :
    ((C.up m).filter P)[C.r1 P j + (C.k1 + (2 * C.k2 + 1)) + i]? = some (.c j) := by
  have e : (List.replicate C.k1 (Pc.c j) ++ altG (Pc.d j) (Pc.c j) (2 * C.k2 + 1)).length =
      C.k1 + (2 * C.k2 + 1) := by simp [altG_length]
  rw [Nat.add_assoc, row_mid hj hcd (by rw [length_midF, ite_eq_left hc]; omega), midF,
    ite_eq_left hc, mid,
    List.getElem?_append_right (by rw [e]; omega), e, Nat.add_sub_cancel_left,
    List.getElem?_replicate, ite_eq_left hi]

theorem row_d (hc : P (.c j) = false) (hd : P (.d j) = true) {i : ℕ} (hi : i < C.k2 + 1) :
    ((C.up m).filter P)[C.r1 P j + i]? = some (.d j) := by
  rw [row_mid hj hcd (by rw [length_midF, ite_eq_right (by simp [hc]), ite_eq_left hd]; exact hi),
    midF,
    ite_eq_right (by simp [hc]), ite_eq_left hd, List.getElem?_replicate, ite_eq_left hi]

theorem row_s (hs : P (.s j) = true) {i : ℕ} (hi : i < C.k4 j) :
    ((C.up m).filter P)[C.r3 P j + i]? = some (.s j) := by
  obtain ⟨tl, -, e⟩ := C.split hj hcd
  have hl : C.r3 P j = ((C.up j).filter P ++ runF P (C.G j) C.k0 ++ C.midF P j ++
      runF P (C.U j) 1).length := by
    rw [List.length_append, List.length_append, List.length_append, length_runF, length_midF,
      length_runF, r3, r2, r1, r0]
  rw [e, ← List.append_assoc ((C.up j).filter P), ← List.append_assoc, ← List.append_assoc, hl,
    get_mid (by rw [length_runF, ite_eq_left hs]; exact hi), runF, ite_eq_left hs,
    List.getElem?_replicate, ite_eq_left hi]

include h

theorem loc_G {r : ℕ} (hr : ((C.up m).filter P)[r]? = some (C.G j)) :
    C.r0 P j ≤ r ∧ r < C.r0 P j + C.k0 := by
  obtain ⟨tl, htl, e⟩ := C.split hj hcd
  rw [e] at hr
  have hi : (C.G j).idx = j + 1 := by rcases h.G j with e | e <;> rw [e] <;> rfl
  have := loc_mid (h.not_up hi) (fun hm => by
    simp only [List.mem_append] at hm
    rcases hm with hm | hm | hm | hm
    · rcases mem_midF hm with e' | e' <;> rcases h.G j with e | e <;> rw [e] at e' <;>
        exact absurd e' (by simp)
    · have e' := mem_runF hm
      rcases h.G j with e | e <;> rcases h.U j with e2 | e2 <;> rw [e, e2] at e' <;>
        exact absurd e' (by simp)
    · have e' := mem_runF hm
      rcases h.G j with e | e <;> rw [e] at e' <;> exact absurd e' (by simp)
    · exact h.not_tl htl hi hm) hr
  rw [length_runF] at this
  unfold r0
  split_ifs at this <;> omega

theorem loc_mid' {r : ℕ} {x : Pc} (hx : x = .c j ∨ x = .d j)
    (hr : ((C.up m).filter P)[r]? = some x) : C.r1 P j ≤ r ∧ r < C.r2 P j := by
  obtain ⟨tl, htl, e⟩ := C.split hj hcd
  rw [e, ← List.append_assoc ((C.up j).filter P)] at hr
  have hi : x.idx = j + 1 := by rcases hx with rfl | rfl <;> rfl
  have := loc_mid (fun hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact h.not_up hi hm
    · have e' := mem_runF hm
      rcases h.G j with e | e <;> rcases hx with rfl | rfl <;> rw [e] at e' <;>
        exact absurd e' (by simp)) (fun hm => by
    simp only [List.mem_append] at hm
    rcases hm with hm | hm | hm
    · have e' := mem_runF hm
      rcases h.U j with e2 | e2 <;> rcases hx with rfl | rfl <;> rw [e2] at e' <;>
        exact absurd e' (by simp)
    · have e' := mem_runF hm
      rcases hx with rfl | rfl <;> exact absurd e' (by simp)
    · exact h.not_tl htl hi hm) hr
  rw [List.length_append, length_runF, length_midF] at this
  unfold r2 r1 r0
  omega

theorem loc_U {r : ℕ} (hr : ((C.up m).filter P)[r]? = some (C.U j)) : r = C.r2 P j := by
  obtain ⟨tl, htl, e⟩ := C.split hj hcd
  rw [e, ← List.append_assoc ((C.up j).filter P), ← List.append_assoc] at hr
  have hi : (C.U j).idx = j + 1 := by rcases h.U j with e | e <;> rw [e] <;> rfl
  have := loc_mid (fun hm => by
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact h.not_up hi hm
    · have e' := mem_runF hm
      rcases h.G j with e | e <;> rcases h.U j with e2 | e2 <;> rw [e, e2] at e' <;>
        exact absurd e' (by simp)
    · rcases mem_midF hm with e' | e' <;> rcases h.U j with e | e <;> rw [e] at e' <;>
        exact absurd e' (by simp)) (fun hm => by
    simp only [List.mem_append] at hm
    rcases hm with hm | hm
    · have e' := mem_runF hm
      rcases h.U j with e | e <;> rw [e] at e' <;> exact absurd e' (by simp)
    · exact h.not_tl htl hi hm) hr
  rw [List.length_append, List.length_append, length_runF, length_midF, length_runF] at this
  unfold r2 r1 r0
  split_ifs at this ⊢ <;> omega

theorem loc_s {r : ℕ} (hr : ((C.up m).filter P)[r]? = some (.s j)) :
    C.r3 P j ≤ r ∧ r < C.r3 P j + C.k4 j := by
  obtain ⟨tl, htl, e⟩ := C.split hj hcd
  rw [e, ← List.append_assoc ((C.up j).filter P), ← List.append_assoc, ← List.append_assoc] at hr
  have hi : (Pc.s j).idx = j + 1 := rfl
  have := loc_mid (fun hm => by
    simp only [List.mem_append] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · exact h.not_up hi hm
    · have e' := mem_runF hm
      rcases h.G j with e | e <;> rw [e] at e' <;> exact absurd e' (by simp)
    · rcases mem_midF hm with e' | e' <;> exact absurd e' (by simp)
    · have e' := mem_runF hm
      rcases h.U j with e | e <;> rw [e] at e' <;> exact absurd e' (by simp)) (fun hm =>
      h.not_tl htl hi hm) hr
  rw [List.length_append, List.length_append, List.length_append, length_runF, length_midF,
    length_runF, length_runF] at this
  unfold r3 r2 r1 r0
  split_ifs at this ⊢ <;> omega

end Look

end Spec

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
