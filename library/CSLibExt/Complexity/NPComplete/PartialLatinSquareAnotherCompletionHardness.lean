/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.SplitIfs

/-!
# Finding another completion of a partial Latin square

Reduce exact cover by triples to recoloring a set of holes. A row for each triple can
change only as a whole. A common row links the elements in a cycle: if any element changes,
all must change. Mirroring the holes makes the two-symbol constraints work in both directions.
A Latin square built from four cyclic blocks supplies the first completion. Only the holes,
not the other entries used to install them, are erased.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

/-! ### Latin squares and recoloring -/

private abbrev Grid := ℕ → ℕ → ℕ

private def Latin (n : ℕ) (f : Grid) : Prop :=
  (∀ i < n, ∀ z < n, ∃ j < n, f i j = z) ∧ ∀ j < n, ∀ z < n, ∃ i < n, f i j = z

private theorem line_perm {n : ℕ} {f : ℕ → ℕ}
    (h : ∀ z < n, ∃ i < n, f i = z) : ((List.range n).map f).Perm (List.range n) := by
  have hs : List.range n ⊆ (List.range n).map f := by
    intro z hz
    simpa using h z (List.mem_range.mp hz)
  exact ((List.nodup_range.subperm hs).perm_of_length_le (by simp)).symm

private theorem line_inj {n i j : ℕ} {f : ℕ → ℕ} (h : ∀ z < n, ∃ k < n, f k = z)
    (hi : i < n) (hj : j < n) (he : f i = f j) : i = j := by
  have hd := (line_perm h).nodup_iff.mpr List.nodup_range
  apply (hd.getElem_inj_iff (i := i) (j := j) (hi := by simpa) (hj := by simpa)).mp
  simpa using he

private theorem Latin.lt {n i j : ℕ} {f : Grid} (h : Latin n f) (hi : i < n) (hj : j < n) :
    f i j < n := List.mem_range.mp ((line_perm (h.1 i hi)).mem_iff.mp
      (List.mem_map_of_mem (List.mem_range.mpr hj)))

-- To replace some cells it suffices to preserve the set of symbols on every affected line.
private theorem Latin.replace {n : ℕ} {f g : Grid} (h : Latin n f) {E : Type}
    (r c : E → ℕ) (hr : ∀ e, r e < n) (hc : ∀ e, c e < n)
    (fixed : ∀ i j, (¬∃ e, r e = i ∧ c e = j) → g i j = f i j)
    (rows : ∀ e, ∃ d, r d = r e ∧ g (r d) (c d) = f (r e) (c e))
    (cols : ∀ e, ∃ d, c d = c e ∧ g (r d) (c d) = f (r e) (c e)) : Latin n g := by
  constructor
  · intro i hi z hz
    obtain ⟨j, hj, rfl⟩ := h.1 i hi z hz
    by_cases he : ∃ e, r e = i ∧ c e = j
    · obtain ⟨e, rfl, rfl⟩ := he
      obtain ⟨d, hd, eq⟩ := rows e
      exact ⟨c d, hc d, hd ▸ eq⟩
    · exact ⟨j, hj, fixed i j he⟩
  · intro j hj z hz
    obtain ⟨i, hi, rfl⟩ := h.2 j hj z hz
    by_cases he : ∃ e, r e = i ∧ c e = j
    · obtain ⟨e, rfl, rfl⟩ := he
      obtain ⟨d, hd, eq⟩ := cols e
      exact ⟨r d, hr d, hd ▸ eq⟩
    · exact ⟨i, hi, fixed i j he⟩

private def table (n : ℕ) (f : Grid) := (List.range n).map fun i => (List.range n).map (f i)

private theorem at_table {n i j : ℕ} (f : Grid) (hi : i < n) (hj : j < n) :
    entry (table n f) i j = f i j := by
  simp [table, entry_eq_getD, hi, hj]

private theorem table_wf {n : ℕ} (hn : 0 < n) {f : Grid}
    (h : ∀ i < n, ∀ j < n, f i j ≤ n) : LatinSquareCompletion.WellFormed (n, table n f) := by
  simpa [LatinSquareCompletion.WellFormed, table, hn] using h

private theorem completes {n : ℕ} {f g : Grid} (hn : 0 < n) (h : Latin n f)
    (ag : ∀ i < n, ∀ j < n, g i j = 0 ∨ g i j = f i j + 1) :
    IsCompletion (n, table n g) (table n fun i j => f i j + 1) := by
  rw [isCompletion_iff]
  refine ⟨table_wf hn (fun i hi j hj => h.lt hi hj), ?_, ?_,
    table n (fun i j => f i j + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    rw [at_table _ hi hj]
    omega
  · intro i hi j hj
    rw [at_table _ hi hj, at_table _ hi hj]
    exact ag i hi j hj
  · simp [table]
  · simp [table]
  · intro i hi j hj
    exact Or.inr rfl
  · intro i hi
    simpa [table, hi, List.map_map, Function.comp_def] using
      (line_perm (h.1 i hi)).map (· + 1)
  · intro j hj
    have he : ∀ i ∈ List.range n,
        entry (table n fun i j => f i j + 1) i j = f i j + 1 :=
      fun _ hi => at_table _ (List.mem_range.mp hi) hj
    simp only [entry_eq_getD] at he
    rw [List.map_congr_left he]
    simpa [List.map_map, Function.comp_def] using (line_perm (h.2 j hj)).map (· + 1)

private theorem from_completion {n : ℕ} {g : Grid} {A : List (List ℕ)}
    (h : IsCompletion (n, table n g) A) :
    ∃ f, Latin n f ∧ A = table n (fun i j => f i j + 1) ∧
      ∀ i < n, ∀ j < n, g i j = 0 ∨ g i j = f i j + 1 := by
  obtain ⟨⟨_, hA, hw, _⟩, hn, ha, B, _, _, hb, hr, hc⟩ := (isCompletion_iff _ _).mp h
  dsimp only at hn ha hb hr hc hA hw
  simp only [← entry_eq_getD] at hb hc
  let f : Grid := fun i j => entry A i j - 1
  have hf (i) (hi : i < n) (j) (hj : j < n) : entry A i j = f i j + 1 :=
    (Nat.sub_add_cancel (Nat.pos_of_ne_zero (hn i hi j hj))).symm
  have he (i) (hi : i < n) (j) (hj : j < n) : entry B i j = f i j + 1 :=
    ((hb i hi j hj).resolve_left (hn i hi j hj)).symm.trans (hf i hi j hj)
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi z hz
    have hz' := (hr i hi).mem_iff.mpr (List.mem_map_of_mem (f := (· + 1))
      (List.mem_range.mpr hz))
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hz'
    have hj' : j < n := hj.trans_eq ((hr i hi).length_eq.trans (by simp))
    refine ⟨j, hj', Nat.succ.inj ((he i hi j hj').symm.trans ?_)⟩
    rw [entry_eq_getD, List.getD_eq_getElem _ _ hj, eq]
  · intro j hj z hz
    have hz' := (hc j hj).mem_iff.mpr (List.mem_map_of_mem (f := (· + 1))
      (List.mem_range.mpr hz))
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp hz'
    exact ⟨i, List.mem_range.mp hi, Nat.succ.inj ((he i (List.mem_range.mp hi) j hj).symm.trans eq)⟩
  · refine List.ext_getElem (by simp [table, hA]) fun i hi _ => ?_
    have hi' : i < n := hA ▸ hi
    refine List.ext_getElem (by simp [table, hw _ (List.getElem_mem hi)]) fun j hj _ => ?_
    have hj' : j < n := by simpa [hw _ (List.getElem_mem hi)] using hj
    simpa [entry_eq_getD, table, hi, hj] using hf i hi' j hj'
  · intro i hi j hj
    have h := ha i hi j hj
    rw [at_table _ hi hj, hf i hi j hj] at h
    exact h

private abbrev Mark := ℕ × ℕ × ℕ

private def lookup (l : List Mark) (f : Grid) : Grid := fun i j =>
  (l.flatMap fun a => if a.1 = i then if a.2.1 = j then [a.2.2] else [] else []).headD (f i j)

private def Lists {E : Type} (l : List Mark) (r c z : E → ℕ) : Prop :=
  ∀ a, a ∈ l ↔ ∃ e, a = (r e, c e, z e)

private def Separate {E A B : Type} (r : E → A) (c : E → B) : Prop :=
  ∀ ⦃e d⦄, r e = r d → c e = c d → e = d

private theorem lookup_spec {E : Type} {l : List Mark} {r c z : E → ℕ}
    (hl : Lists l r c z) (hs : Separate r c) (f : Grid) :
    (∀ e, lookup l f (r e) (c e) = z e) ∧
    ∀ i j, (¬∃ e, r e = i ∧ c e = j) → lookup l f i j = f i j := by
  let hits := fun i j => l.flatMap fun a =>
    if a.1 = i then if a.2.1 = j then [a.2.2] else [] else []
  have h (i j k) : k ∈ hits i j ↔ ∃ e, r e = i ∧ c e = j ∧ k = z e := by
    have mem : k ∈ hits i j ↔ (i, j, k) ∈ l := by simp [hits, apply_ite (k ∈ ·)]
    rw [mem, hl]
    simp [eq_comm]
  constructor
  · intro e
    have hm := (h (r e) (c e) (z e)).mpr ⟨e, rfl, rfl, rfl⟩
    change (hits _ _).headD _ = _
    cases h' : hits (r e) (c e) with
    | nil => simp [h'] at hm
    | cons k ks =>
      obtain ⟨d, hr, hc, hk⟩ := (h (r e) (c e) k).mp (by simp [h'])
      exact hk.trans (congrArg z (hs hr hc))
  · intro i j hne
    have hz : hits i j = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      obtain ⟨d, hr, hc, _⟩ := (h i j k).mp hk
      exact hne ⟨d, hr, hc⟩
    change (hits i j).headD _ = _
    rw [hz, List.headD_nil]

private def Covers {E V S : Type} (r : E → V) (w b : E → S) : Prop :=
  ∀ e, ∃ d, r d = r e ∧ w d = b e

private structure Line {E V S : Type} (r : E → V) (w b : E → S) : Prop where
  onto : Covers r w b
  allowed : Covers r b w
  inj : Separate r w

-- On a line, a symbol of the old square not in a hole is locked there in the new square.
private theorem locked {E V S : Type} {n : ℕ} {f g : Grid} (hf : Latin n f) (hg : Latin n g)
    {r : E → V} {c : E → ℕ} {b w : E → S} {u : V → ℕ} {v : S → ℕ}
    (hu : Function.Injective u) (hv : Function.Injective v) (hs : Separate r c)
    (hr : ∀ e, u (r e) < n) (hc : ∀ e, c e < n)
    (fixed : ∀ i j, i < n → j < n → (¬∃ e, u (r e) = i ∧ c e = j) → g i j = f i j)
    (hb : ∀ e, f (u (r e)) (c e) = v (b e)) (hw : ∀ e, g (u (r e)) (c e) = v (w e)) :
    Line r w b := by
  have aux {a d : Grid} {p q : E → S} (ha : Latin n a) (hd : Latin n d)
      (hp : ∀ e, a (u (r e)) (c e) = v (p e)) (hq : ∀ e, d (u (r e)) (c e) = v (q e))
      (fix : ∀ i j, i < n → j < n → (¬∃ e, u (r e) = i ∧ c e = j) → a i j = d i j) :
      Covers r p q := by
    intro e
    obtain ⟨j, hj, eq⟩ := ha.1 _ (hr e) _ (hd.lt (hr e) (hc e))
    by_cases he : ∃ k, u (r k) = u (r e) ∧ c k = j
    · obtain ⟨k, hk, rfl⟩ := he
      refine ⟨k, hu hk, hv ?_⟩
      rw [← hp, ← hq, hk, eq]
    · rw [fix _ _ (hr e) hj he] at eq
      exact (he ⟨e, rfl, (line_inj (hd.1 _ (hr e)) hj (hc e) eq).symm⟩).elim
  refine ⟨aux hg hf hw hb fixed, aux hf hg hb hw
    (fun i j hi hj h => (fixed i j hi hj h).symm), ?_⟩
  intro e d he hd
  apply hs he
  apply line_inj (hg.1 _ (hr e)) (hc e) (hc d)
  rw [hw, he, hw, hd]

private def board (n : ℕ) (f mask : Grid) : PartialLatinSquareAnotherCompletionInstance :=
  ((n, table n mask), table n fun i j => f i j + 1)

private theorem board_iff {E V S : Type} {n : ℕ} (hn : 0 < n) {f mask : Grid} (hf : Latin n f)
    {r c : E → V} {b : E → S} {u t : V → ℕ} {v : S → ℕ}
    (hu : Function.Injective u) (ht : Function.Injective t) (hv : Function.Injective v)
    (hs : Separate r c) (hr : ∀ e, u (r e) < n) (hc : ∀ e, t (c e) < n)
    (hb : ∀ e, f (u (r e)) (t (c e)) = v (b e))
    (zero : ∀ e, mask (u (r e)) (t (c e)) = 0)
    (fix : ∀ i j, (¬∃ e, u (r e) = i ∧ t (c e) = j) → mask i j = f i j + 1)
    {P : Prop} (make : P → ∃ w, Covers r w b ∧ Covers c w b ∧ w ≠ b)
    (read : ∀ w, Line r w b → Line c w b → w ≠ b → P) :
    WellFormed (board n f mask) ∧
      PartialLatinSquareAnotherCompletionFeasible (board n f mask) ↔ P := by
  classical
  have ag (i j) : mask i j = 0 ∨ mask i j = f i j + 1 := by
    by_cases he : ∃ e, u (r e) = i ∧ t (c e) = j
    · obtain ⟨e, rfl, rfl⟩ := he
      exact Or.inl (zero e)
    · exact Or.inr (fix i j he)
  rw [wellFormed_iff, partialLatinSquareAnotherCompletionFeasible_iff]
  constructor
  · rintro ⟨_, A, hA, ne⟩
    obtain ⟨g, hg, rfl, eq⟩ := from_completion (g := mask) (n := n) hA
    have fixed (i j) (hi : i < n) (hj : j < n)
        (h : ¬∃ e, u (r e) = i ∧ t (c e) = j) : g i j = f i j := by
      specialize eq i hi j hj
      rw [fix i j h] at eq
      omega
    have find (e : E) : ∃ y, g (u (r e)) (t (c e)) = v y := by
      obtain ⟨j, hj, he⟩ := hf.1 _ (hr e) _ (hg.lt (hr e) (hc e))
      by_cases hex : ∃ d, u (r d) = u (r e) ∧ t (c d) = j
      · obtain ⟨d, hd, rfl⟩ := hex
        exact ⟨b d, he.symm.trans (hd ▸ hb d)⟩
      · rw [← fixed _ _ (hr e) hj hex] at he
        exact (hex ⟨e, rfl, (line_inj (hg.1 _ (hr e)) hj (hc e) he).symm⟩).elim
    choose w hw using find
    apply read w
    · exact locked hf hg hu hv (fun _ _ h k => hs h (ht k)) hr hc fixed hb hw
    · exact locked (f := fun j i => f i j) (g := fun j i => g i j) ⟨hf.2, hf.1⟩ ⟨hg.2, hg.1⟩
        ht hv (fun _ _ h k => hs (hu k) h) hc hr
        (fun i j hi hj h => fixed j i hj hi fun ⟨d, hd, kd⟩ => h ⟨d, kd, hd⟩) hb hw
    · rintro rfl
      apply ne
      dsimp only [board, table]
      apply List.map_congr_left
      intro i hi
      apply List.map_congr_left
      intro j hj
      congr 1
      by_cases he : ∃ e, u (r e) = i ∧ t (c e) = j
      · obtain ⟨e, rfl, rfl⟩ := he
        exact (hw e).trans (hb e).symm
      · exact fixed i j (List.mem_range.mp hi) (List.mem_range.mp hj) he
  · intro hp
    obtain ⟨w, wr, wc, ne⟩ := make hp
    let g : Grid := fun i j =>
      if h : ∃ e, u (r e) = i ∧ t (c e) = j then v (w h.choose) else f i j
    have hw (e) : g (u (r e)) (t (c e)) = v (w e) := by
      have h : ∃ d, u (r d) = u (r e) ∧ t (c d) = t (c e) := ⟨e, rfl, rfl⟩
      simp only [g, dite_eq_left h, hs (hu h.choose_spec.1) (ht h.choose_spec.2)]
    have gf (i j) (h : ¬∃ e, u (r e) = i ∧ t (c e) = j) : g i j = f i j := dite_eq_right h
    have hg : Latin n g := by
      apply hf.replace (fun e => u (r e)) (fun e => t (c e)) hr hc gf
      · intro e
        obtain ⟨d, he, hd⟩ := wr e
        exact ⟨d, congrArg u he, by rw [hw, hd, hb]⟩
      · intro e
        obtain ⟨d, he, hd⟩ := wc e
        exact ⟨d, congrArg t he, by rw [hw, hd, hb]⟩
    refine ⟨⟨table_wf hn ?_, completes hn hf (fun i _ j _ => ag i j)⟩,
      _, completes (g := mask) hn hg ?_, ?_⟩
    · intro i hi j hj
      rcases ag i j with h | h <;> rw [h]
      · exact Nat.zero_le _
      · exact hf.lt hi hj
    · intro i hi j hj
      by_cases he : ∃ e, u (r e) = i ∧ t (c e) = j
      · obtain ⟨e, rfl, rfl⟩ := he
        exact Or.inl (zero e)
      · rw [gf _ _ he]
        exact ag i j
    · intro eq
      apply ne
      funext e
      have h := congrArg (fun A => entry A (u (r e)) (t (c e))) eq
      dsimp only [board] at h
      rw [at_table _ (hr e) (hc e), at_table _ (hr e) (hc e), hw, hb] at h
      exact hv (Nat.succ.inj h)

/-! ### Installing prescribed holes in a known Latin square -/

private def diff (m i j : ℕ) := if i < j then m + i - j else i - j

private def cyclic (m : ℕ) : Grid := fun i j =>
  if i < m then
    if j < m then diff m i j else m + diff m i (j - m)
  else
    if j < m then m + diff m j (i - m) else diff m (j - m) (i - m)

private theorem cyclic_latin (m : ℕ) : Latin (2 * m) (cyclic m) := by
  have left (i z : ℕ) (hi : i < m) (hz : z < m) : ∃ j < m, diff m i j = z := by
    refine ⟨diff m i z, ?_, ?_⟩ <;> unfold diff <;> split_ifs <;> omega
  have right (j z : ℕ) (hj : j < m) (hz : z < m) : ∃ i < m, diff m i j = z := by
    refine ⟨if z + j < m then z + j else z + j - m, ?_, ?_⟩ <;>
      (try simp only [diff]) <;> split_ifs <;> omega
  constructor
  · intro i hi z hz
    by_cases h : i < m <;> by_cases k : z < m
    · obtain ⟨j, hj, e⟩ := left i z h k
      exact ⟨j, by omega, by simp [cyclic, h, hj, e]⟩
    · obtain ⟨j, hj, e⟩ := left i (z - m) h (by omega)
      exact ⟨m + j, by omega, by simp [cyclic, h, e, Nat.add_sub_of_le (Nat.le_of_not_lt k)]⟩
    · obtain ⟨j, hj, e⟩ := right (i - m) z (by omega) k
      exact ⟨m + j, by omega, by simp [cyclic, h, e]⟩
    · obtain ⟨j, hj, e⟩ := right (i - m) (z - m) (by omega) (by omega)
      exact ⟨j, by omega, by simp [cyclic, h, hj, e, Nat.add_sub_of_le (Nat.le_of_not_lt k)]⟩
  · intro j hj z hz
    by_cases h : j < m <;> by_cases k : z < m
    · obtain ⟨i, hi, e⟩ := right j z h k
      exact ⟨i, by omega, by simp [cyclic, hi, h, e]⟩
    · obtain ⟨i, hi, e⟩ := left j (z - m) h (by omega)
      exact ⟨m + i, by omega, by simp [cyclic, h, e, Nat.add_sub_of_le (Nat.le_of_not_lt k)]⟩
    · obtain ⟨i, hi, e⟩ := left (j - m) z (by omega) k
      exact ⟨m + i, by omega, by simp [cyclic, h, e]⟩
    · obtain ⟨i, hi, e⟩ := right (j - m) (z - m) (by omega) (by omega)
      exact ⟨i, by omega, by simp [cyclic, hi, h, e, Nat.add_sub_of_le (Nat.le_of_not_lt k)]⟩

-- Coordinates i ≥ j ≥ z avoid modular wrap in all four corners of an exchange.
private def exchange (m : ℕ) (a : Mark) : List Mark :=
  let i := a.1
  let j := a.2.1
  let z := a.2.2
  [(i, j, m + z), (i, m + (i - z), i - j), (m + (j - z), j, i - j),
    (m + (j - z), m + (i - z), m + z)]

private def install (m : ℕ) (l : List Mark) := lookup (l.flatMap (exchange m)) (cyclic m)

private def puzzle (m : ℕ) (l : List Mark) :=
  let f := install m l
  board (2 * m) f (lookup (l.map fun a => (a.1, a.2.1, 0)) fun i j => f i j + 1)

private theorem install_spec {E : Type} {m : ℕ} {l : List Mark} {i j z : E → ℕ}
    (hl : Lists l i j z) (cell : Separate i j) (row : Separate i z) (col : Separate j z)
    (bounds : ∀ e, i e < m ∧ j e ≤ i e ∧ z e ≤ j e)
    (unique : Function.Injective fun e => i e - j e) :
    Latin (2 * m) (install m l) ∧ ∀ e, install m l (i e) (j e) = m + z e := by
  let r := fun p : E × Bool × Bool => if p.2.1 then m + (j p.1 - z p.1) else i p.1
  let c := fun p : E × Bool × Bool => if p.2.2 then m + (i p.1 - z p.1) else j p.1
  let b := fun p : E × Bool × Bool => if p.2.1 = p.2.2 then m + z p.1 else i p.1 - j p.1
  have list : Lists (l.flatMap (exchange m)) r c b := by
    intro a
    unfold Lists at hl
    simp only [List.mem_flatMap, hl, Prod.exists,
      Bool.exists_bool, exchange, List.mem_cons, List.not_mem_nil, or_false, r, c, b]
    simp [or_assoc]
  have sep : Separate r c := by
    rintro ⟨e, s, t⟩ ⟨d, u, v⟩ h k
    have he := bounds e
    have hd := bounds d
    have es : s = u := by cases s <;> cases u <;> simp [r] at h ⊢ <;> omega
    have et : t = v := by cases t <;> cases v <;> simp [c] at k ⊢ <;> omega
    subst u v
    suffices e = d by rw [this]
    cases s <;> cases t <;> dsimp [r, c] at h k
    · exact cell h k
    · exact row h (by omega)
    · exact col k (by omega)
    · exact unique (show i e - j e = i d - j d by omega)
  obtain ⟨hit, fixed⟩ := lookup_spec list sep (cyclic m)
  have old (e : E) (s t : Bool) : cyclic m (r (e, s, t)) (c (e, s, t)) = b (e, s, !t) := by
    have he := bounds e
    cases s <;> cases t <;> dsimp [r, c, b] <;>
      simp only [cyclic, diff, he.1, show j e < m by omega, ite_true,
        Nat.add_sub_cancel_left] <;> split_ifs <;> omega
  refine ⟨(cyclic_latin m).replace r c ?_ ?_ fixed ?_ ?_, fun e => hit (e, false, false)⟩
  · rintro ⟨e, s, t⟩
    have he := bounds e
    cases s <;> simp [r] <;> omega
  · rintro ⟨e, s, t⟩
    have he := bounds e
    cases t <;> simp [c] <;> omega
  · rintro ⟨e, s, t⟩
    exact ⟨(e, s, !t), rfl, (hit _).trans (old e s t).symm⟩
  · rintro ⟨e, s, t⟩
    refine ⟨(e, !s, t), rfl, (hit _).trans ?_⟩
    rw [old]
    cases s <;> cases t <;> rfl

private def height (w : ℕ) := (w + 2) * w + 1

private def space (w : ℕ) (a : Mark) : Mark := ((a.1 + 2) * w, w + a.2.1, a.2.2)

private def embed (w : ℕ) (l : List Mark) := puzzle (height w) (l.map (space w))

private theorem embed_iff {E V S : Type} {w : ℕ} {l : List Mark} {r c : E → V} {b : E → S}
    {u : V → ℕ} {v : S → ℕ} (hu : Function.Injective u) (hv : Function.Injective v)
    (hw : 0 < w) (hV : ∀ a, u a < w) (hS : ∀ a, v a < w)
    (hs : Separate r c) (hr : Separate r b) (hc : Separate c b)
    (hl : Lists l (u ∘ r) (u ∘ c) (v ∘ b))
    {P : Prop} (make : P → ∃ a, Covers r a b ∧ Covers c a b ∧ a ≠ b)
    (read : ∀ a, Line r a b → Line c a b → a ≠ b → P) :
    WellFormed (embed w l) ∧ PartialLatinSquareAnotherCompletionFeasible (embed w l) ↔ P := by
  let x a := (u a + 2) * w
  let y a := w + u a
  let m := height w
  have hx : Function.Injective x := fun _ _ h => hu
    (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hw h))
  have hy : Function.Injective y := fun _ _ h => hu (Nat.add_left_cancel h)
  have H : Lists (l.map (space w)) (x ∘ r) (y ∘ c) (v ∘ b) := by
    intro a
    unfold Lists at hl
    simp only [List.mem_map, hl, Function.comp_apply,
      space, x, y]
    simp [eq_comm]
  have sep : Separate (x ∘ r) (y ∘ c) := fun _ _ h k => hs (hx h) (hy k)
  have bounds (e) : x (r e) < m ∧ y (c e) ≤ x (r e) ∧ v (b e) ≤ y (c e) := by
    have := Nat.mul_le_mul_right w (Nat.add_le_add_right (hV (r e)).le 2)
    have := Nat.mul_le_mul_right w (show 2 ≤ u (r e) + 2 by omega)
    have := hV (c e)
    have := hS (b e)
    dsimp [x, y, m, height]
    omega
  have disjoint {e d : E} (h : x (r e) - y (c e) = x (r d) - y (c d)) :
      ¬u (r e) < u (r d) := by
    intro k
    have hmul := Nat.mul_le_mul_right w (show u (r e) + 2 + 1 ≤ u (r d) + 2 by omega)
    rw [Nat.succ_mul] at hmul
    have := bounds e
    have := bounds d
    have := hV (c d)
    dsimp only [x, y] at *
    omega
  have unique : Function.Injective fun e => x (r e) - y (c e) := by
    intro e d h
    have h₁ := disjoint h
    have h₂ := disjoint h.symm
    have he : r e = r d := hu (by omega)
    have := bounds d
    have := bounds e
    apply hs he
    apply hy
    dsimp only at h
    rw [he] at h
    rw [he] at this
    omega
  obtain ⟨latin, marks⟩ := install_spec H sep (fun _ _ h k => hr (hx h) (hv k))
    (fun _ _ h k => hc (hy h) (hv k)) bounds unique
  have blanks : Lists ((l.map (space w)).map fun a => (a.1, a.2.1, 0))
      (x ∘ r) (y ∘ c) (fun _ => 0) := by
    intro a
    unfold Lists at H
    simp only [List.mem_map, H]
    simp [eq_comm]
  obtain ⟨zero, fix⟩ := lookup_spec blanks sep
    (fun i j => install m (l.map (space w)) i j + 1)
  exact board_iff (by dsimp [m, height]; omega) latin hx hy (v := fun a => m + v a)
    (fun _ _ h => hv (Nat.add_left_cancel h)) hs (fun e => by have := bounds e; omega)
    (fun e => by have := bounds e; omega) marks zero fix make read

/-! ### A cycle for each triple and one for the universe -/

private def step (n j : ℕ) := if j + 1 < n then j + 1 else 0

private def next {n : ℕ} (j : Fin n) : Fin n :=
  ⟨step n j.val, by unfold step; split <;> omega⟩

private theorem prev {n : ℕ} (j : Fin n) : ∃ i, next i = j := by
  refine ⟨⟨if j.val = 0 then n - 1 else j.val - 1, by split <;> omega⟩, ?_⟩
  apply Fin.ext
  simp only [next, step]
  split_ifs <;> omega

private theorem circle {n : ℕ} {p : Fin n → Prop} (h : ∀ i, p i → p (next i))
    (i : Fin n) (hi : p i) (j : Fin n) : p j := by
  have move (a b : Fin n) (ha : p a) (hab : a.val ≤ b.val) : p b := by
    induction d : b.val - a.val generalizing b with
    | zero => rwa [show b = a by omega]
    | succ d ih =>
      let c : Fin n := ⟨b.val - 1, by omega⟩
      have hc : next c = b := by
        apply Fin.ext
        simp only [next, c, step]
        split <;> omega
      rw [← hc]
      exact h c (ih c (by dsimp [c]; omega) (by dsimp [c]; omega))
  let last : Fin n := ⟨n - 1, by have := i.isLt; omega⟩
  exact move (next last) j (h last (move i last hi (by dsimp [last]; omega)))
    (by simp only [next, last, step]; split <;> omega)

private abbrev Inc (m : ℕ) := Fin m × Fin 3

private def turn {m : ℕ} (i : Inc m) : Inc m := (i.1, next i.2)

private inductive Vertex (m n : ℕ)
  | triple (t : Fin m)
  | common
  | elem (x : Fin n)
  | link (i : Inc m)
  | back (i : Inc m)

private inductive Color (m n : ℕ)
  | tag (i : Inc m)
  | key (x : Fin n)

-- Each occurrence i of an element x has its own tag. When selected, item i sends that
-- tag to the key of x and send i changes from that key to the next tag of the triple.
-- In the common row, root x takes the selected tag and recv i takes the next element's key.
-- Each link and back column has only two holes including its diagonal. There is a
-- transposed copy of every off-diagonal hole, but no assumption of symmetry on a solution.
private inductive Hole (m n : ℕ)
  | item (i : Inc m)
  | root (x : Fin n)
  | send (i : Inc m)
  | recv (i : Inc m)
  | item' (i : Inc m)
  | root' (x : Fin n)
  | send' (i : Inc m)
  | recv' (i : Inc m)
  | tip (i : Inc m)
  | endpt (i : Inc m)

open Vertex Color Hole

variable {m n : ℕ}

private def mirror : Hole m n → Hole m n
  | item i => item' i
  | root x => root' x
  | send i => send' i
  | recv i => recv' i
  | item' i => item i
  | root' x => root x
  | send' i => send i
  | recv' i => recv i
  | h => h

private theorem mirror_mirror (e : Hole m n) : mirror (mirror e) = e := by cases e <;> rfl

variable (a : Inc m → Fin n)

private def src : Hole m n → Vertex m n
  | item i | send i => triple i.1
  | root _ | recv _ => common
  | item' i => elem (a i)
  | root' x => elem x
  | send' i | tip i => link i
  | recv' i | endpt i => back i

private def dst (e : Hole m n) := src a (mirror e)

private def label : Hole m n → Color m n
  | item i | item' i | recv i | recv' i => tag i
  | root x | root' x => key x
  | send i | send' i => key (a i)
  | tip i => tag (turn i)
  | endpt i => key (next (a i))

private theorem label_mirror (e : Hole m n) : label a (mirror e) = label a e := by
  cases e <;> rfl

private def Distinct : Prop := Separate (@Prod.fst (Fin m) (Fin 3)) a

private theorem positions (h : Distinct a) : Separate (src a) (dst a) := by
  intro e d
  unfold Distinct Separate at h
  cases e <;> cases d <;> simp [src, dst, mirror] <;> grind

private theorem symbols (h : Distinct a) : Separate (src a) (label a) := by
  intro e d
  unfold Distinct Separate at h
  cases e <;> cases d <;> simp [src, label] <;> grind

private theorem symbols' (h : Distinct a) : Separate (dst a) (label a) := by
  intro e d h₁ h₂
  exact (Function.LeftInverse.injective mirror_mirror) (symbols a h h₁ (by
    rw [label_mirror, label_mirror, h₂]))

private def Selection : Prop :=
  ∃ s : Fin m → Prop, ∀ x, ∃! i : Inc m, s i.1 ∧ a i = x

private theorem recolor (hn : 0 < n) (h : Selection a) :
    ∃ w, Covers (src a) w (label a) ∧ Covers (dst a) w (label a) ∧ w ≠ label a := by
  classical
  obtain ⟨s, hs⟩ := h
  unfold ExistsUnique at hs
  choose pick sel uniq using hs
  have chosen (i : Inc m) (hi : s i.1) : pick (a i) = i := (uniq _ i ⟨hi, rfl⟩).symm
  let w : Hole m n → Color m n
    | item i | item' i => if s i.1 then key (a i) else tag i
    | root x | root' x => tag (pick x)
    | send i | send' i => if s i.1 then tag (turn i) else key (a i)
    | recv i | recv' i => if s i.1 then key (next (a i)) else tag i
    | tip i => if s i.1 then key (a i) else tag (turn i)
    | endpt i => if s i.1 then tag i else key (next (a i))
  have sym (e) : w (mirror e) = w e := by cases e <;> rfl
  have rows : Covers (src a) w (label a) := by
    intro e
    cases e with
    | item i =>
      obtain ⟨j, hj⟩ := prev i.2
      by_cases hi : s i.1
      · exact ⟨send (i.1, j), rfl, by simp [w, hi, label, turn, hj]⟩
      · exact ⟨item i, rfl, by simp [w, hi, label]⟩
    | root x =>
      obtain ⟨y, rfl⟩ := prev x
      exact ⟨recv (pick y), rfl, by simp [w, label, (sel y).1, (sel y).2]⟩
    | send i =>
      by_cases hi : s i.1
      · exact ⟨item i, rfl, by simp [w, hi, label]⟩
      · exact ⟨send i, rfl, by simp [w, hi, label]⟩
    | recv i =>
      by_cases hi : s i.1
      · exact ⟨root (a i), rfl, by simp [w, label, chosen i hi]⟩
      · exact ⟨recv i, rfl, by simp [w, hi, label]⟩
    | item' i =>
      by_cases hi : s i.1
      · exact ⟨root' (a i), rfl, by simp [w, label, chosen i hi]⟩
      · exact ⟨item' i, rfl, by simp [w, hi, label]⟩
    | root' x => exact ⟨item' (pick x), by simp [src, (sel x).2], by
        simp [w, label, (sel x).1, (sel x).2]⟩
    | send' i =>
      by_cases hi : s i.1
      · exact ⟨tip i, rfl, by simp [w, hi, label]⟩
      · exact ⟨send' i, rfl, by simp [w, hi, label]⟩
    | recv' i =>
      by_cases hi : s i.1
      · exact ⟨endpt i, rfl, by simp [w, hi, label]⟩
      · exact ⟨recv' i, rfl, by simp [w, hi, label]⟩
    | tip i =>
      by_cases hi : s i.1
      · exact ⟨send' i, rfl, by simp [w, hi, label]⟩
      · exact ⟨tip i, rfl, by simp [w, hi, label]⟩
    | endpt i =>
      by_cases hi : s i.1
      · exact ⟨recv' i, rfl, by simp [w, hi, label]⟩
      · exact ⟨endpt i, rfl, by simp [w, hi, label]⟩
  refine ⟨w, rows, ?_, ?_⟩
  · intro e
    obtain ⟨d, hd, he⟩ := rows (mirror e)
    exact ⟨mirror d, by rw [dst, mirror_mirror]; exact hd, by rw [sym, he, label_mirror]⟩
  · intro eq
    have := congrFun eq (root ⟨0, hn⟩)
    contradiction

-- Read one orientation. Column palettes restrict a send or receive hole to two symbols.
-- In an element column, intersection with the triple row leaves only its own tag and the key.
private theorem rigid_half (hd : Distinct a) (no : ¬Selection a) (w : Hole m n → Color m n)
    (R : Line (src a) w (label a)) (C : Line (dst a) w (label a)) :
    (∀ i, w (item i) = tag i) ∧ (∀ x, w (root x) = key x) ∧
    (∀ i, w (send i) = key (a i)) ∧ (∀ i, w (recv i) = tag i) ∧
    (∀ i, w (tip i) = tag (turn i)) ∧ ∀ i, w (endpt i) = key (next (a i)) := by
  have atLink (d i) : dst a d = link i ↔ d = send i ∨ d = tip i := by
    cases d <;> simp [dst, src, mirror]
  have atBack (d i) : dst a d = back i ↔ d = recv i ∨ d = endpt i := by
    cases d <;> simp [dst, src, mirror]
  have atElem (d x) : dst a d = elem x ↔ (∃ i, d = item i ∧ a i = x) ∨ d = root x := by
    cases d <;> simp [dst, src, mirror]
  have linkChoice (i) : w (send i) = key (a i) ∨ w (send i) = tag (turn i) := by
    obtain ⟨d, h, k⟩ := C.allowed (send i)
    rcases (atLink d i).mp h with rfl | rfl
    · exact Or.inl k.symm
    · exact Or.inr k.symm
  have backChoice (i) : w (recv i) = tag i ∨ w (recv i) = key (next (a i)) := by
    obtain ⟨d, h, k⟩ := C.allowed (recv i)
    rcases (atBack d i).mp h with rfl | rfl
    · exact Or.inl k.symm
    · exact Or.inr k.symm
  have itemChoice (i) : w (item i) = tag i ∨ w (item i) = key (a i) := by
    obtain ⟨d, h, k⟩ := C.allowed (item i)
    rcases (atElem d (a i)).mp h with ⟨j, rfl, he⟩ | rfl
    · left
      obtain ⟨d, h', k'⟩ := R.allowed (item i)
      rw [← k] at k' ⊢
      cases d <;> simp only [src, label, reduceCtorEq, triple.injEq, tag.injEq] at h' k'
      subst_vars
      exact congrArg tag (hd h' he)
    · exact Or.inr k.symm
  let on (i) := w (item i) = key (a i)
  have advance (i) (hi : on i) : on (turn i) := by
    have h := (linkChoice i).resolve_left fun e => by
      have := R.inj (e := send i) (d := item i) rfl (e.trans (Eq.symm hi))
      contradiction
    exact (itemChoice _).resolve_left fun e => by
      have := R.inj (e := send i) (d := item (turn i)) rfl (h.trans e.symm)
      contradiction
  have full (i : Inc m) (j : Fin 3) (hi : on i) : on (i.1, j) :=
    circle (p := fun k => on (i.1, k)) (fun k => advance (i.1, k)) i.2 hi j
  let active (x) := w (root x) ≠ key x
  have fire (i) (hi : on i) : active (a i) := fun e => by
    have := C.inj (e := item i) (d := root (a i)) rfl (Eq.trans hi e.symm)
    contradiction
  have incoming (x) (hx : active x) : ∃ i, on i ∧ a i = x := by
    obtain ⟨d, h, k⟩ := C.onto (root x)
    rcases (atElem d x).mp h with ⟨i, rfl, he⟩ | rfl
    · exact ⟨i, by unfold on; rw [he]; exact k, he⟩
    · exact (hx k).elim
  have propagate (x) (hx : active x) : active (next x) := by
    obtain ⟨d, h, k⟩ := C.allowed (root x)
    rcases (atElem d x).mp h with ⟨i, rfl, hi⟩ | rfl
    · have he := (backChoice i).resolve_left fun e => by
        have := R.inj (e := recv i) (d := root x) rfl (e.trans k)
        contradiction
      rw [hi] at he
      intro e
      have := R.inj (e := recv i) (d := root (next x)) rfl (he.trans e.symm)
      contradiction
    · exact (hx k.symm).elim
  have off (x) : w (root x) = key x := by
    by_contra hx
    apply no
    refine ⟨fun t => on (t, 0), fun y => ?_⟩
    obtain ⟨i, hi, he⟩ := incoming y (circle propagate x hx y)
    refine ⟨i, ⟨full i 0 hi, he⟩, ?_⟩
    rintro j ⟨hj, hj'⟩
    have kj : on j := full (j.1, 0) j.2 hj
    have e : a j = a i := hj'.trans he.symm
    exact Hole.item.inj (C.inj (e := item j) (d := item i)
      (by simp [dst, mirror, src, e]) (by unfold on at kj hi; rw [kj, hi, e]))
  have items (i) := (itemChoice i).resolve_right fun e => fire i e (off _)
  have sends (i) := (linkChoice i).resolve_right fun e => by
    have := R.inj (e := send i) (d := item (turn i)) rfl (e.trans (items _).symm)
    contradiction
  have recvs (i) := (backChoice i).resolve_right fun e => by
    have := R.inj (e := recv i) (d := root (next (a i))) rfl (e.trans (off _).symm)
    contradiction
  refine ⟨items, off, sends, recvs, ?_, ?_⟩
  · intro i
    obtain ⟨d, h, k⟩ := C.onto (tip i)
    rcases (atLink d i).mp h with rfl | rfl
    · simp [label, sends] at k
    · exact k
  · intro i
    obtain ⟨d, h, k⟩ := C.onto (endpt i)
    rcases (atBack d i).mp h with rfl | rfl
    · simp [label, recvs] at k
    · exact k

private theorem read_selection (hd : Distinct a) (w : Hole m n → Color m n)
    (R : Line (src a) w (label a)) (C : Line (dst a) w (label a)) (ne : w ≠ label a) :
    Selection a := by
  by_contra no
  have flip {r s : Hole m n → Vertex m n} (hs : ∀ e, r (mirror e) = s e)
      (hr : Line r w (label a)) : Line s (w ∘ mirror) (label a) := by
    constructor
    · intro e
      obtain ⟨d, h, k⟩ := hr.onto (mirror e)
      exact ⟨mirror d, by rw [← hs, mirror_mirror, h, hs], by
        rw [Function.comp_apply, mirror_mirror, k, label_mirror]⟩
    · intro e
      obtain ⟨d, h, k⟩ := hr.allowed (mirror e)
      exact ⟨mirror d, by rw [← hs, mirror_mirror, h, hs], by rw [label_mirror, k]; rfl⟩
    · intro e d h k
      exact (Function.LeftInverse.injective mirror_mirror) (hr.inj (by rw [hs, hs, h]) k)
  obtain ⟨i, x, s, r, t, u⟩ := rigid_half a hd no w R C
  obtain ⟨i', x', s', r', _⟩ := rigid_half a hd no (w ∘ mirror)
    (flip (fun e => by rw [dst, mirror_mirror]) C) (flip (fun _ => rfl) R)
  apply ne
  funext e
  simp only [Function.comp_apply, mirror] at i' x' s' r'
  cases e <;> simp [label, i, x, s, r, t, u, i', x', s', r']

/-! ### Emitting the hole list -/

private def width (m : ℕ) := 10 * m + 1

private def number : Vertex m n → ℕ
  | common => 0
  | triple t => t.val + 1
  | elem x => m + 1 + x.val
  | link i => m + 1 + n + (3 * i.1.val + i.2.val)
  | back i => m + 1 + n + 3 * m + (3 * i.1.val + i.2.val)

private def color : Color m n → ℕ
  | key x => x.val
  | tag i => n + (3 * i.1.val + i.2.val)

private theorem number_inj : Function.Injective (@number m n) := by
  intro v w
  cases v <;> cases w <;> simp [number, Prod.ext_iff] <;> omega

private theorem color_inj : Function.Injective (@color m n) := by
  intro v w
  cases v <;> cases w <;> simp [color, Prod.ext_iff] <;> omega

private def roots (m x : ℕ) : List Mark := [(0, m + 1 + x, x), (m + 1 + x, 0, x)]

private def marks (m n t j x : ℕ) : List Mark :=
  let k := 3 * t + j
  let e := m + 1 + x
  let l := m + 1 + n + k
  let d := m + 1 + n + 3 * m + k
  [(t + 1, e, n + k), (e, t + 1, n + k), (t + 1, l, x), (l, t + 1, x),
    (0, d, n + k), (d, 0, n + k), (l, l, n + (3 * t + step 3 j)), (d, d, step n x)]

private def holes (n : ℕ) (L : List (List ℕ)) : List Mark :=
  (List.range n).flatMap (roots L.length) ++
    (List.range L.length).flatMap fun t => (List.range 3).flatMap fun j =>
      marks L.length n t j ((L.getD t []).getD j 0)

private def build (n : ℕ) (L : List (List ℕ)) := embed (width L.length) (holes n L)

private theorem build_iff (L : List (List ℕ)) (hn : 0 < n) (hle : n ≤ 3 * L.length)
    (f : Inc L.length → Fin n) (hd : Distinct f)
    (he : ∀ i : Inc L.length, (L.getD i.1.val []).getD i.2.val 0 = (f i).val) :
    WellFormed (build n L) ∧ PartialLatinSquareAnotherCompletionFeasible (build n L) ↔
      Selection f := by
  refine embed_iff number_inj color_inj (by unfold width; omega) ?_ ?_ (positions f hd)
    (symbols f hd) (symbols' f hd) ?_ (recolor f hn) (read_selection f hd)
  · intro v
    cases v <;> simp [width, number] <;> omega
  · intro z
    cases z <;> simp [width, color] <;> omega
  intro z
  have mem : z ∈ holes n L ↔ (∃ x : Fin n, z ∈ roots L.length x.val) ∨
      ∃ i : Inc L.length, z ∈ marks L.length n i.1.val i.2.val (f i).val := by
    simp only [holes, List.mem_append, List.mem_flatMap, List.mem_range]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨t, ht, j, hj, h⟩)
      · exact Or.inl ⟨⟨x, hx⟩, h⟩
      · exact Or.inr ⟨(⟨t, ht⟩, ⟨j, hj⟩), by rw [← he]; exact h⟩
    · rintro (⟨x, h⟩ | ⟨i, h⟩)
      · exact Or.inl ⟨_, x.isLt, h⟩
      · rw [← he] at h
        exact Or.inr ⟨_, i.1.isLt, _, i.2.isLt, h⟩
  rw [mem]
  constructor
  · rintro (⟨x, h⟩ | ⟨i, h⟩)
    · simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ⟨root x, h⟩
      · exact ⟨root' x, h⟩
    · simp only [marks, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h
      · exact ⟨item i, h⟩
      · exact ⟨item' i, h⟩
      · exact ⟨send i, h⟩
      · exact ⟨send' i, h⟩
      · exact ⟨recv i, h⟩
      · exact ⟨recv' i, h⟩
      · exact ⟨tip i, h⟩
      · exact ⟨endpt i, h⟩
  · rintro ⟨e, rfl⟩
    cases e with
    | root x | root' x =>
      exact Or.inl ⟨x, by simp [roots, number, src, dst, mirror, color, label]⟩
    | item i | item' i | send i | send' i | recv i | recv' i | tip i | endpt i =>
      exact Or.inr ⟨i, by simp [marks, number, src, dst, mirror, color, label, turn, next]⟩

/-! ### From indexed incidences to the sublist definition of exact cover -/

private abbrev Input := ExactCoverBy3Sets.ExactCoverBy3SetsInstance

private theorem selection_iff (g : Input) (f : Inc g.2.length → Fin (3 * g.1))
    (hd : Distinct f) (hm : ∀ t (x : Fin (3 * g.1)), x.val ∈ g.2.get t ↔ ∃ j, f (t, j) = x) :
    Selection f ↔ ExactCoverBy3Sets.ExactCoverBy3SetsFeasible g := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    let p (l : List ℕ) := ∃ t, s t ∧ g.2.get t = l
    refine ⟨g.2.filter (fun l => decide (p l)), List.filter_sublist, fun x hx => ?_⟩
    let y : Fin (3 * g.1) := ⟨x, hx⟩
    obtain ⟨i, ⟨hi, he⟩, uniq⟩ := hs y
    refine ⟨g.2.get i.1, ⟨List.mem_filter.mpr ⟨List.get_mem _ _, decide_eq_true
      (show p _ from ⟨i.1, hi, rfl⟩)⟩, (hm i.1 y).mpr ⟨i.2, he⟩⟩, ?_⟩
    rintro l ⟨hl, hy⟩
    obtain ⟨t, ht, rfl⟩ := of_decide_eq_true (List.mem_filter.mp hl).2
    obtain ⟨j, hj⟩ := (hm t y).mp hy
    exact congrArg (fun k => g.2.get k.1) (uniq (t, j) ⟨ht, hj⟩)
  · rintro ⟨L, hL, cover⟩
    -- A repeated list is one witness in the source. Choose just one occurrence of it.
    have rep (l) (hl : l ∈ L) : ∃ t, g.2.get t = l := List.mem_iff_get.mp (hL.subset hl)
    choose pos hp using rep
    refine ⟨fun t => ∃ l, ∃ hl : l ∈ L, pos l hl = t, fun x => ?_⟩
    obtain ⟨l, ⟨hl, hx⟩, uniq⟩ := cover x.val x.isLt
    obtain ⟨j, hj⟩ := (hm (pos l hl) x).mp (by rw [hp]; exact hx)
    refine ⟨(pos l hl, j), ⟨⟨l, hl, rfl⟩, hj⟩, ?_⟩
    rintro i ⟨⟨k, hk, he⟩, hi⟩
    have hmem := (hm i.1 x).mpr ⟨i.2, hi⟩
    rw [← he, hp] at hmem
    have eq := uniq k ⟨hk, hmem⟩
    subst k
    exact hd he.symm (hi.trans hj.symm)

private theorem build_correct {g : Input} (h : ExactCoverBy3Sets.WellFormed g)
    (hn : 0 < g.1) (hle : g.1 ≤ g.2.length) :
    WellFormed (build (3 * g.1) g.2) ∧
      PartialLatinSquareAnotherCompletionFeasible (build (3 * g.1) g.2) ↔
      ExactCoverBy3Sets.ExactCoverBy3SetsFeasible g := by
  have row (t) := h (g.2.get t) (List.get_mem _ _)
  let idx (t) (j : Fin 3) : Fin (g.2.get t).length := ⟨j.val, by rw [(row t).1]; exact j.isLt⟩
  let f : Inc g.2.length → Fin (3 * g.1) := fun i =>
    ⟨(g.2.get i.1).get (idx i.1 i.2), (row i.1).2.2 _ (List.get_mem _ _)⟩
  have hd : Distinct f := by
    rintro ⟨t, j⟩ ⟨s, k⟩ (h : t = s) he
    subst s
    have eq := (row t).2.1.get_inj_iff.mp
      (show (g.2.get t).get (idx t j) = (g.2.get t).get (idx t k) from congrArg Fin.val he)
    have ev := congrArg Fin.val eq
    exact Prod.ext rfl (Fin.ext ev)
  refine (build_iff g.2 (by omega) (by omega) f hd ?_).trans (selection_iff g f hd ?_)
  · intro i
    rw [List.getD_eq_get, List.getD_eq_getElem _ _ (idx i.1 i.2).isLt]
    rfl
  · intro t x
    rw [List.mem_iff_get]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨⟨i.val, by rw [← (row t).1]; exact i.isLt⟩, Fin.ext hi⟩
    · rintro ⟨j, hj⟩
      exact ⟨idx t j, congrArg Fin.val hj⟩

private theorem enough {g : Input} (h : ExactCoverBy3Sets.WellFormed g)
    (hf : ExactCoverBy3Sets.ExactCoverBy3SetsFeasible g) : g.1 ≤ g.2.length := by
  obtain ⟨L, hL, cov⟩ := hf
  have sub : List.range (3 * g.1) ⊆ g.2.flatten := by
    intro x hx
    obtain ⟨l, ⟨hl, hx⟩, _⟩ := cov x (List.mem_range.mp hx)
    exact List.mem_flatten.mpr ⟨l, hL.subset hl, hx⟩
  have count (K : List (List ℕ)) (hk : ∀ l ∈ K, l.length = 3) :
      K.flatten.length = 3 * K.length := by
    induction K with
    | nil => simp
    | cons l K ih =>
      simp only [List.forall_mem_cons] at hk
      simp [hk.1, ih hk.2, Nat.mul_add, Nat.add_comm]
  have le := (List.nodup_range.subperm sub).length_le
  rw [List.length_range, count _ fun l hl => (h l hl).1] at le
  omega

private def validRow (n : ℕ) (l : List ℕ) : Bool :=
  decide (l.length = 3) && decide (l.getD 0 0 < n) && decide (l.getD 1 0 < n) &&
    decide (l.getD 2 0 < n) && !decide (l.getD 0 0 = l.getD 1 0) &&
    !decide (l.getD 0 0 = l.getD 2 0) && !decide (l.getD 1 0 = l.getD 2 0)

private def valid (g : Input) := g.2.all (validRow (3 * g.1))

private theorem valid_iff (g : Input) : valid g ↔ ExactCoverBy3Sets.WellFormed g := by
  unfold valid ExactCoverBy3Sets.WellFormed
  rw [List.all_eq_true]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  by_cases h : l.length = 3
  · obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp h
    simp [validRow, and_assoc, and_comm, and_left_comm]
  · simp [validRow, h]

private def reject : PartialLatinSquareAnotherCompletionInstance := ((0, []), [])

-- Use a fixed positive instance for the empty universe.
private def accept := build 3 [[0, 1, 2]]

private def size (g : Input) := if g.2.length < g.1 then 0 else 3 * g.1

private def image (g : Input) :=
  if valid g then if g.1 = 0 then accept else
    if g.2.length < g.1 then reject else build (size g) g.2
  else reject

private def Yes (p : PartialLatinSquareAnotherCompletionInstance) :=
  WellFormed p ∧ PartialLatinSquareAnotherCompletionFeasible p

private theorem reject_no : ¬Yes reject := by
  intro h
  exact Nat.lt_irrefl 0 ((wellFormed_iff _).mp h.1).1.1

private theorem accept_yes : Yes accept := by
  let g : Input := (1, [[0, 1, 2]])
  apply (build_correct (g := g) (by simp [ExactCoverBy3Sets.WellFormed, g]) (by decide)
    (by decide)).mpr
  refine ⟨g.2, List.Sublist.refl _, fun x hx => ⟨[0, 1, 2], ⟨by simp [g], ?_⟩, ?_⟩⟩
  · simp only [g] at hx
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  · intro y hy
    simpa [g] using hy.1

private theorem image_iff (g : Input) : Yes (image g) ↔
    ExactCoverBy3Sets.WellFormed g ∧ ExactCoverBy3Sets.ExactCoverBy3SetsFeasible g := by
  unfold image
  split
  · rename_i hv
    have h := (valid_iff g).mp hv
    rw [and_iff_right h]
    split
    · rename_i hq
      exact iff_of_true accept_yes ⟨[], List.nil_sublist _, fun x hx => by omega⟩
    · split
      · rename_i hl
        exact iff_of_false reject_no fun hf => (Nat.not_le_of_lt hl) (enough h hf)
      · rename_i hl
        rw [size, ite_eq_right hl]
        exact build_correct h (by omega) (by omega)
  · rename_i h
    exact iff_of_false reject_no fun hf => h ((valid_iff g).mpr hf.1)

/-! ### Polynomial time on the canonical encodings -/

open MetaMathlibExt ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (comp)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem pLt {i j : α → ℕ} {x y : α → β} (hi : PolyRaw i) (hj : PolyRaw j)
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw (fun a => if i a < j a then x a else y a) :=
  (PolyRaw.ite ((hi.pair hj).comp PolyRaw.natLt) hx hy).congr fun _ => by simp

private theorem pEq {i j : α → ℕ} {x y : α → β} (hi : PolyRaw i) (hj : PolyRaw j)
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw (fun a => if i a = j a then x a else y a) :=
  (PolyRaw.ite ((hi.pair hj).comp PolyRaw.natEq) hx hy).congr fun _ => by simp

-- Adapt the private head, lookup and fold arguments of SerializabilityOfDatabaseHistoriesMemNP.
private theorem pHead : PolyRaw (fun p : List β × β => p.1.headD p.2) := by
  refine ⟨fun s => if (firstFrame s).isEmpty then afterFrame s else firstFrame (firstFrame s),
    polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
      (polyFirstFrame.comp polyFirstFrame), ?_⟩
  rintro ⟨_ | ⟨b, l⟩, d⟩
  · simp [PolyRaw.encode_pair, PolyRaw.encode_nil]
  · have h : delimit (bitEncode b) ≠ [] := by
      intro he
      simpa [length_delimit] using congrArg List.length he
    simp [PolyRaw.encode_pair, PolyRaw.encode_cons, h]

private theorem pGet (d : β) {l : α → List β} {i : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw (fun x => (l x).getD (i x) d) :=
  ((((hl.pair hi).comp PolyRaw.dropTakeOne).pair (PolyRaw.const d)).comp pHead).congr fun _ => by
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
      List.getD_eq_getElem?_getD]

private theorem pAll {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun p : α × β => f p.1 p.2)) : PolyRaw (fun x => (l x).all (f x)) := by
  have fold := PolyRaw.foldl (PolyRaw.boolOp Bool.and PolyRaw.fst PolyRaw.snd) 1
    (by intro c l; simp [PolyRaw.encode_bool])
  have aux (L : List Bool) (b : Bool) : L.foldl (· && ·) b = (b && L.all id) := by
    induction L generalizing b with
    | nil => simp
    | cons x L ih => simp [ih, Bool.and_assoc]
  exact (((PolyRaw.const true).pair (PolyRaw.listMap hl hf)).comp fold).congr fun a => by
    simp [aux, List.all_map]

private theorem pStep {n j : α → ℕ} (hn : PolyRaw n) (hj : PolyRaw j) :
    PolyRaw (fun x => step (n x) (j x)) :=
  pLt (hj.comp PolyRaw.succ) hn (hj.comp PolyRaw.succ) (PolyRaw.const 0)

private theorem pLookup {l : α → List Mark} {f i j : α → ℕ}
    (hl : PolyRaw l) (hf : PolyRaw f) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => lookup (l x) (fun _ _ => f x) (i x) (j x)) := by
  unfold lookup
  refine (PolyRaw.pair (PolyRaw.listFlatMap hl ?_) hf).comp pHead
  exact pEq PolyRaw.snd_fst (PolyRaw.fst.comp hi)
    (pEq (PolyRaw.snd_snd.comp PolyRaw.fst) (PolyRaw.fst.comp hj)
      (PolyRaw.snd_snd.comp PolyRaw.snd).singleton PolyRaw.nil) PolyRaw.nil

private theorem pDiff {m i j : α → ℕ} (hm : PolyRaw m) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => diff (m x) (i x) (j x)) :=
  pLt hi hj ((hm.natAdd hi).natSub hj) (hi.natSub hj)

private theorem pCyclic {m i j : α → ℕ} (hm : PolyRaw m) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => cyclic (m x) (i x) (j x)) :=
  pLt hi hm (pLt hj hm (pDiff hm hi hj) (hm.natAdd (pDiff hm hi (hj.natSub hm))))
    (pLt hj hm (hm.natAdd (pDiff hm hj (hi.natSub hm)))
      (pDiff hm (hj.natSub hm) (hi.natSub hm)))

private theorem pExchange {m : α → ℕ} {a : α → Mark} (hm : PolyRaw m) (ha : PolyRaw a) :
    PolyRaw (fun x => exchange (m x) (a x)) := by
  have i := ha.comp PolyRaw.fst
  have j := ha.comp PolyRaw.snd_fst
  have z := ha.comp PolyRaw.snd_snd
  have r := hm.natAdd (j.natSub z)
  have c := hm.natAdd (i.natSub z)
  have k := hm.natAdd z
  have d := i.natSub j
  exact (i.pair (j.pair k)).cons ((i.pair (c.pair d)).cons ((r.pair (j.pair d)).cons
    (r.pair (c.pair k)).singleton))

private theorem pInstall {m i j : α → ℕ} {l : α → List Mark} (hm : PolyRaw m)
    (hl : PolyRaw l) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => install (m x) (l x) (i x) (j x)) := by
  have he := PolyRaw.listFlatMap (f := fun x => exchange (m x)) hl
    (pExchange (PolyRaw.fst.comp hm) PolyRaw.snd)
  exact pLookup he (pCyclic hm hi hj) hi hj

private theorem pSpace {w : α → ℕ} {l : α → List Mark} (hw : PolyRaw w) (hl : PolyRaw l) :
    PolyRaw (fun x => (l x).map (space (w x))) := by
  refine PolyRaw.listMap hl ?_
  have w' : PolyRaw (fun p : α × Mark => w p.1) := PolyRaw.fst.comp hw
  exact ((PolyRaw.snd_fst.natAdd (PolyRaw.const 2)).natMul w').pair
    ((w'.natAdd (PolyRaw.snd_snd.comp PolyRaw.fst)).pair (PolyRaw.snd_snd.comp PolyRaw.snd))

end

private theorem pTable {α : Type} [BitstringEncoding α] {n : α → ℕ} {f : α → Grid}
    (hr : PolyRaw (fun x => List.range (n x)))
    (hf : PolyRaw (fun x : (α × ℕ) × ℕ => f x.1.1 x.1.2 x.2)) :
    PolyRaw (fun x => table (n x) (f x)) := by
  unfold table
  exact PolyRaw.listMap hr (PolyRaw.listMap (PolyRaw.fst.comp hr) hf)

private theorem pPuzzle {m : Input → ℕ} {l : Input → List Mark} (hm : PolyRaw m) (hl : PolyRaw l)
    (hr : PolyRaw (fun g => List.range (2 * m g))) :
    PolyRaw (fun g => puzzle (m g) (l g)) := by
  have proj : PolyRaw (fun p : (Input × ℕ) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have i : PolyRaw (fun p : (Input × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have base := (pInstall (proj.comp hm) (proj.comp hl) i PolyRaw.snd).comp PolyRaw.succ
  have blanks : PolyRaw (fun g => (l g).map fun a => (a.1, a.2.1, 0)) :=
    PolyRaw.listMap hl (PolyRaw.snd_fst.pair ((PolyRaw.snd_snd.comp PolyRaw.fst).pair
      (PolyRaw.const 0)))
  unfold puzzle board
  refine PolyRaw.pair (PolyRaw.pair ((PolyRaw.const 2).natMul hm) (pTable hr ?_)) (pTable hr base)
  exact pLookup (proj.comp blanks) base i PolyRaw.snd

private theorem pMarks {α : Type} [BitstringEncoding α] {m n t j x : α → ℕ}
    (hm : PolyRaw m) (hn : PolyRaw n) (ht : PolyRaw t) (hj : PolyRaw j) (hx : PolyRaw x) :
    PolyRaw (fun a => marks (m a) (n a) (t a) (j a) (x a)) := by
  have zero : PolyRaw (fun _ : α => (0 : ℕ)) := PolyRaw.const _
  have three : PolyRaw (fun _ : α => (3 : ℕ)) := PolyRaw.const _
  have k := (three.natMul ht).natAdd hj
  have e := (hm.comp PolyRaw.succ).natAdd hx
  have l := ((hm.comp PolyRaw.succ).natAdd hn).natAdd k
  have d := (((hm.comp PolyRaw.succ).natAdd hn).natAdd (three.natMul hm)).natAdd k
  have u := ht.comp PolyRaw.succ
  have z := hn.natAdd k
  have a := hn.natAdd ((three.natMul ht).natAdd (pStep three hj))
  exact (u.pair (e.pair z)).cons ((e.pair (u.pair z)).cons ((u.pair (l.pair hx)).cons
    ((l.pair (u.pair hx)).cons ((zero.pair (d.pair z)).cons ((d.pair (zero.pair z)).cons
      ((l.pair (l.pair a)).cons (d.pair (d.pair (pStep hn hx))).singleton))))))

private theorem input_le (g : Input) : g.2.length ≤ (bitEncode g).length := by
  rw [PolyRaw.encode_prod, List.length_append]
  exact (PolyRaw.length_le_encode_list g.2).trans (Nat.le_add_left _ _)

private theorem pSize : PolyRaw size :=
  pLt (PolyRaw.snd.comp PolyRaw.length) PolyRaw.fst (PolyRaw.const 0)
    ((PolyRaw.const 3).natMul PolyRaw.fst)

private theorem pHoles : PolyRaw (fun g : Input => holes (size g) g.2) := by
  have range := PolyRaw.range pSize (Polynomial.C 3 * Polynomial.X) fun g => by
    have := input_le g
    simp [size]
    split <;> omega
  unfold holes
  refine PolyRaw.append (PolyRaw.listFlatMap range ?_)
    (PolyRaw.listFlatMap (PolyRaw.snd.comp PolyRaw.rangeLength) ?_)
  · have e : PolyRaw (fun p : Input × ℕ => p.1.2.length + 1 + p.2) :=
      (((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.length).comp PolyRaw.succ).natAdd PolyRaw.snd
    exact ((PolyRaw.const 0).pair (e.pair PolyRaw.snd)).cons
      (e.pair ((PolyRaw.const 0).pair PolyRaw.snd)).singleton
  · refine PolyRaw.listFlatMap (PolyRaw.const (List.range 3)) ?_
    have g : PolyRaw (fun p : (Input × ℕ) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
    have t : PolyRaw (fun p : (Input × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
    have l := g.comp PolyRaw.snd
    exact pMarks (l.comp PolyRaw.length) (g.comp pSize) t PolyRaw.snd
      (pGet 0 (pGet [] l t) PolyRaw.snd)

private theorem pBuild : PolyRaw (fun g : Input => build (size g) g.2) := by
  have w : PolyRaw (fun g : Input => width g.2.length) :=
    ((PolyRaw.const 10).natMul (PolyRaw.snd.comp PolyRaw.length)).comp PolyRaw.succ
  have h : PolyRaw (fun g : Input => height (width g.2.length)) :=
    ((w.natAdd (PolyRaw.const 2)).natMul w).comp PolyRaw.succ
  apply pPuzzle h (pSpace w pHoles)
  let W : Polynomial ℕ := Polynomial.C 10 * Polynomial.X + 1
  apply PolyRaw.range ((PolyRaw.const 2).natMul h)
    (Polynomial.C 2 * ((W + Polynomial.C 2) * W + 1))
  intro g
  have le : 10 * g.2.length + 1 ≤ 10 * (bitEncode g).length + 1 := by
    have := input_le g
    omega
  simp only [W, width, height, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right le 2) le) 1)

private theorem pValid : PolyRaw valid := by
  unfold valid
  refine pAll PolyRaw.snd ?_
  have n : PolyRaw (fun p : Input × List ℕ => 3 * p.1.1) :=
    (PolyRaw.const 3).natMul (PolyRaw.fst.comp PolyRaw.fst)
  have e (j) : PolyRaw (fun p : Input × List ℕ => p.2.getD j 0) :=
    pGet 0 PolyRaw.snd (PolyRaw.const _)
  have lt (j) := ((e j).pair n).comp PolyRaw.natLt
  have ne (j k) := PolyRaw.boolOp (fun b _ => !b) (((e j).pair (e k)).comp PolyRaw.natEq)
    (PolyRaw.const true)
  have len : PolyRaw (fun p : Input × List ℕ => decide (p.2.length = 3)) :=
    ((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and len (lt 0))
      (lt 1)) (lt 2)) (ne 0 1)) (ne 0 2)) (ne 1 2)

private theorem pImage : PolyRaw image :=
  PolyRaw.ite pValid (pEq PolyRaw.fst (PolyRaw.const 0) (PolyRaw.const accept)
    (pLt (PolyRaw.snd.comp PolyRaw.length) PolyRaw.fst (PolyRaw.const reject) pBuild))
    (PolyRaw.const reject)

private def reduce (x : List Bool) := bitEncode ((bitDecode (α := Input) x).elim reject image)

private theorem pReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    pImage reject).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem correct (x : List Bool) :
    ExactCoverBy3Sets.exactCoverBy3SetsDec x =
      partialLatinSquareAnotherCompletionDec (reduce x) := by
  rw [Bool.eq_iff_iff, partialLatinSquareAnotherCompletionDec_eq_true_iff, reduce,
    ExactCoverBy3Sets.exactCoverBy3SetsDec]
  simp only [bitDecode_bitEncode, Option.some.injEq, exists_eq_left']
  cases bitDecode (α := Input) x with
  | none => exact iff_of_false (by decide) reject_no
  | some g => simpa only [decide_eq_true_eq, Yes, Option.elim] using (image_iff g).symm

/-- **SAT reduces to PARTIAL LATIN SQUARE: ANOTHER COMPLETION.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1983), problem [2], comment; Colbourn, Colbourn
and Stinson (1984). -/
public theorem satDec_polyManyOneRed_partialLatinSquareAnotherCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partialLatinSquareAnotherCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets ⟨reduce, pReduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion
