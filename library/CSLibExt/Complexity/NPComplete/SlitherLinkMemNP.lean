/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SlitherLinkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundMemNP
import CSLibExt.Complexity.NPComplete.GeodeticSetMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# SLITHER LINK belongs to NP

The certificate gives the numbers of rows and columns of cells, the length `len` of the loop, a
list `D` of indices and the loop's lattice points `V` in order, as pairs of natural numbers, with
the first point repeated at the end. Every nonzero index of `D` has its predecessor in `D`, and
`D` holds both dimensions and `len + 1`, so `D` lists every index the checks need; the verifier
quantifies over positions and cells by scanning `D` instead of counting up to a binary number.
It then checks that consecutive points are lattice points at distance one, that no point repeats
before the last, and that each numbered cell has the right number of sides among the loop's
steps. The only arithmetic is comparison and adding a constant, both on decoded binary numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SlitherLink

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open CodeGenerationUnfixedVariableLocationsFixedBound (Reads Tests readsId readsConst)
open GeodeticSet.Tests renaming imp → testImp, not → testNot, mem → testMem

/-! ### Counting the sides that satisfy a test -/

section Counting

variable {T : Type} [BitstringEncoding T]

open Classical in
/-- A test for the number of successful entries of a fixed list, plus an offset, matching `c`. -/
private theorem decides_countP_add {E : Type} {q : T → E → Prop} {c : T → ℕ}
    (hc : Reads c) (es : List (T → E)) (hq : ∀ e ∈ es, Tests fun t => q t (e t)) (a : ℕ) :
    Tests fun t => (es.map (· t)).countP (fun x => decide (q t x)) + a = c t := by
  induction es generalizing a with
  | nil => simpa using (readsConst a).eq hc
  | cons e es ih =>
    have he := hq e (by simp)
    have hes : ∀ e ∈ es, Tests fun t => q t (e t) := fun e' h => hq e' (by simp [h])
    convert (he.and (ih hes (a + 1))).or (Tests.and (testNot he) (ih hes a)) using 1
    funext t
    apply propext
    symm
    rw [List.map_cons, List.countP_cons]
    by_cases h : q t (e t)
    · rw [ite_eq_left (decide_eq_true h)]
      constructor
      · rintro (⟨-, h'⟩ | ⟨h', -⟩)
        · omega
        · exact absurd h h'
      · exact fun h' => Or.inl ⟨h, by omega⟩
    · rw [ite_eq_right (by simpa using h)]
      constructor
      · rintro (⟨h', -⟩ | ⟨-, h'⟩)
        · exact absurd h' h
        · omega
      · exact fun h' => Or.inr ⟨h, by omega⟩

end Counting

/-! ### The checked conditions -/

/-- Lattice points of the `m × n` lattice at distance one. -/
private def Step (m n : ℕ) (a b : ℕ × ℕ) : Prop :=
  a.1 ≤ m ∧ a.2 ≤ n ∧ b.1 ≤ m ∧ b.2 ≤ n ∧
    ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2 ∨ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1)

/-- Each nonzero entry has its predecessor in the list. -/
private def Downward (D : List ℕ) : Prop := ∀ j ∈ D, j = 0 ∨ ∃ k ∈ D, k + 1 = j

private theorem Downward.mem {D : List ℕ} (hD : Downward D) {x : ℕ} (hx : x ∈ D) {j : ℕ}
    (hj : j ≤ x) : j ∈ D := by
  induction x with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact hx
  | succ x ih =>
    rcases Nat.lt_or_ge j (x + 1) with h | h
    · rcases hD _ hx with h0 | ⟨k, hk, hkx⟩
      · omega
      · obtain rfl : k = x := by omega
        exact ih hk (by omega)
    · obtain rfl : j = x + 1 := by omega
      exact hx

/-- Check length and closure, testing steps and non-repetition only at indices in `D`. -/
private def Loop (D : List ℕ) (m n len : ℕ) (V : List (ℕ × ℕ)) : Prop :=
  2 < len ∧ (∃ k ∈ D, len + 1 = k ∧ V.length = k) ∧ V.getD 0 (0, 0) = V.getD len (0, 0) ∧
    ∀ j ∈ D, j < len →
      (∀ k ∈ D, k < len → V.getD j (0, 0) = V.getD k (0, 0) → j = k) ∧
      ∀ k ∈ D, j + 1 = k → Step m n (V.getD j (0, 0)) (V.getD k (0, 0))

/-- The side `e` joins entries at `j` and `j + 1` for some `j < len` with both indices in `D`. -/
private def OnLoop (D : List ℕ) (len : ℕ) (V : List (ℕ × ℕ)) (e : Sym2 (ℕ × ℕ)) : Prop :=
  ∃ j ∈ D, j < len ∧ ∃ k ∈ D, j + 1 = k ∧ e = s(V.getD j (0, 0), V.getD k (0, 0))

/-- The four sides of cell `(r, k)` as pairs in `ℕ × ℕ`, in the order of `sides`. -/
private def cellSides (r k : ℕ) : List (Sym2 (ℕ × ℕ)) :=
  [s((r + 0, k + 0), (r + 0, k + 1)), s((r + 1, k + 0), (r + 1, k + 1)),
    s((r + 0, k + 0), (r + 1, k + 0)), s((r + 0, k + 1), (r + 1, k + 1))]

open Classical in
/-- For numbered cells with both row and column in `D`, the number of sides detected by
`OnLoop` using `D` equals the cell's number. -/
private def Clues (i : SlitherLinkInstance) (D : List ℕ) (m n len : ℕ) (V : List (ℕ × ℕ)) :
    Prop :=
  ∀ r ∈ D, r < m → ∀ k ∈ D, k < n → (i.getD r []).getD k 0 ≠ 0 →
    (cellSides r k).countP (fun e => decide (OnLoop D len V e)) + 1 = (i.getD r []).getD k 0

/-- Everything the verifier checks. -/
private def Pass (i : SlitherLinkInstance) (m n len : ℕ) (D : List ℕ) (V : List (ℕ × ℕ)) :
    Prop :=
  i.length = m ∧ 0 < m ∧ 0 < n ∧ (∀ row ∈ i, row.length = n) ∧
    (∀ row ∈ i, ∀ e ∈ row, e ≤ 4) ∧ Downward D ∧ m ∈ D ∧ n ∈ D ∧ Loop D m n len V ∧
      Clues i D m n len V

/-! ### Lattice points as pairs of numbers -/

/-- A lattice point as a pair of natural numbers. -/
private def toN {i : SlitherLinkInstance} (p : Point i) : ℕ × ℕ := ((p.1 : ℕ), (p.2 : ℕ))

/-- A pair of natural numbers as a lattice point, reduced into range. -/
private def toPt (i : SlitherLinkInstance) (v : ℕ × ℕ) : Point i :=
  (⟨v.1 % (rows i + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    ⟨v.2 % (cols i + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

private theorem toN_injective (i : SlitherLinkInstance) : Function.Injective (toN (i := i)) :=
  fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem toN_toPt {i : SlitherLinkInstance} {v : ℕ × ℕ} (h₁ : v.1 ≤ rows i)
    (h₂ : v.2 ≤ cols i) : toN (toPt i v) = v := by
  simp only [toN, toPt, Fin.val_mk, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₁),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₂)]

private theorem adj_iff {i : SlitherLinkInstance} {p q : Point i} :
    (Lattice i).Adj p q ↔ Step (rows i) (cols i) (toN p) (toN q) := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  have h₃ := q.1.isLt
  have h₄ := q.2.isLt
  simp only [Lattice, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Step, toN, Fin.ext_iff]
  constructor <;> intro h <;> omega

private theorem getD_support {i : SlitherLinkInstance} {u : Point i} (p : (Lattice i).Walk u u)
    {j : ℕ} (hj : j ≤ p.length) : (p.support.map toN).getD j (0, 0) = toN (p.getVert j) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
    p.getVert_eq_support_getElem hj]

private theorem map_sides {i : SlitherLinkInstance} (r : Fin (rows i)) (k : Fin (cols i)) :
    (sides i r k).map (Sym2.map toN) = cellSides r k := by
  simp [sides, cellSides, toN]

open SimpleGraph.Walk in
private theorem loop_iff {i : SlitherLinkInstance} {D : List ℕ} {len : ℕ}
    (hD : ∀ j ≤ len + 1, j ∈ D) {V : List (ℕ × ℕ)} :
    Loop D (rows i) (cols i) len V ↔
      ∃ u, ∃ p : (Lattice i).Walk u u, p.IsCycle ∧ p.length = len ∧ p.support.map toN = V := by
  constructor
  · rintro ⟨hlen, ⟨k, -, rfl, hVk⟩, hclose, hstep⟩
    have hstep' (j : ℕ) (hj : j < len) :
        Step (rows i) (cols i) (V.getD j (0, 0)) (V.getD (j + 1) (0, 0)) :=
      (hstep j (hD j (by omega)) hj).2 _ (hD _ (by omega)) rfl
    have hbound (j : ℕ) (hj : j < len + 1) :
        (V.getD j (0, 0)).1 ≤ rows i ∧ (V.getD j (0, 0)).2 ≤ cols i := by
      rcases Nat.lt_or_ge j len with h | h
      · exact ⟨(hstep' j h).1, (hstep' j h).2.1⟩
      · obtain rfl : j = len := by omega
        have h' := hstep' (j - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h'
        exact ⟨h'.2.2.1, h'.2.2.2.1⟩
    have hpt (j : ℕ) (hj : j < len + 1) : toN (toPt i (V.getD j (0, 0))) = V.getD j (0, 0) :=
      toN_toPt (hbound j hj).1 (hbound j hj).2
    obtain ⟨P, hP⟩ : ∃ P, P = V.map (toPt i) := ⟨_, rfl⟩
    have hPlen : P.length = len + 1 := by simp [hP, hVk]
    have hPget (j : ℕ) (hj : j < P.length) : P[j] = toPt i (V.getD j (0, 0)) := by
      subst hP
      rw [List.getElem_map, List.getD_eq_getElem _ _ (by simpa using hj)]
    have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    have chain : P.IsChain (Lattice i).Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      rw [hPget j (by omega), hPget (j + 1) hj, adj_iff, hpt j (by omega), hpt (j + 1) (by omega)]
      exact hstep' j (by omega)
    have hc : P.head hne = P.getLast hne := by
      rw [List.head_eq_getElem, List.getLast_eq_getElem, hPget 0 (by omega),
        hPget _ (by omega)]
      rw [hPlen, Nat.add_sub_cancel, hclose]
    let p := (ofSupport P hne chain).copy rfl hc.symm
    have hs : p.support = P := by simp [p]
    have hp : p.length = len := by
      have := p.length_support
      rw [hs, hPlen] at this
      omega
    have hmap : p.support.map toN = V := by
      rw [hs]
      apply List.ext_getElem (by simp [hPlen, hVk])
      intro j h₁ h₂
      rw [List.getElem_map, hPget j (by simpa using h₁), hpt j (by simp at h₁; omega),
        List.getD_eq_getElem _ _ h₂]
    refine ⟨_, p, ?_, hp, hmap⟩
    rw [isCycle_iff_isPath_dropLast_and_le_length, isPath_def,
      support_dropLast (by rw [← length_eq_zero_iff]; omega), hs]
    refine ⟨List.nodup_iff_injective_getElem.mpr ?_, by omega⟩
    intro a b hab
    replace hab : P.dropLast[a.val] = P.dropLast[b.val] := hab
    have ha := a.isLt
    have hb := b.isLt
    simp only [List.length_dropLast, hPlen, Nat.add_sub_cancel] at ha hb
    apply Fin.ext
    rw [List.getElem_dropLast, List.getElem_dropLast, hPget _ (by omega),
      hPget _ (by omega)] at hab
    have h := congrArg toN hab
    rw [hpt _ (by omega), hpt _ (by omega)] at h
    exact (hstep a (hD _ (by omega)) ha).1 b (hD _ (by omega)) hb h
  · rintro ⟨u, p, hp, rfl, rfl⟩
    refine ⟨hp.three_le_length, ⟨p.length + 1, hD _ le_rfl, rfl, by simp⟩, ?_, ?_⟩
    · rw [getD_support p (Nat.zero_le _), getD_support p le_rfl, getVert_zero, getVert_length]
    · intro j _ hj
      refine ⟨fun k _ hk he => ?_, fun k _ hk => ?_⟩
      · rw [getD_support p hj.le, getD_support p hk.le] at he
        exact hp.getVert_injOn' (by change j ≤ p.length - 1; omega)
          (by change k ≤ p.length - 1; omega) (toN_injective i he)
      · subst hk
        rw [getD_support p hj.le, getD_support p hj, ← adj_iff]
        exact p.adj_getVert_succ hj

private theorem onLoop_iff {i : SlitherLinkInstance} {u : Point i} (p : (Lattice i).Walk u u)
    {D : List ℕ} (hD : ∀ j ≤ p.length, j ∈ D) (e : Sym2 (Point i)) :
    OnLoop D p.length (p.support.map toN) (e.map toN) ↔ e ∈ p.edges := by
  refine Sym2.ind (fun a b => ?_) e
  rw [SimpleGraph.Walk.mk_mem_edges_iff_exists]
  constructor
  · rintro ⟨j, -, hj, k, -, rfl, he⟩
    refine ⟨j, hj, Sym2.map.injective (toN_injective i) ?_⟩
    rw [getD_support p hj.le, getD_support p hj] at he
    simpa [Sym2.map_mk] using he.symm
  · rintro ⟨j, hj, he⟩
    refine ⟨j, hD j hj.le, hj, j + 1, hD _ hj, rfl, ?_⟩
    rw [getD_support p hj.le, getD_support p hj, ← he]
    simp [Sym2.map_mk]

open Classical in
private theorem count_eq {i : SlitherLinkInstance} {u : Point i} (p : (Lattice i).Walk u u)
    {D : List ℕ} (hD : ∀ j ≤ p.length, j ∈ D) (r : Fin (rows i)) (k : Fin (cols i)) :
    (cellSides r k).countP (fun e => decide (OnLoop D p.length (p.support.map toN) e)) =
      (sides i r k).countP (· ∈ p.edges) := by
  rw [← map_sides, List.countP_map]
  refine List.countP_congr fun e _ => ?_
  simp only [Function.comp_apply, decide_eq_true_eq, onLoop_iff p hD]

private theorem clues_iff {i : SlitherLinkInstance} {u : Point i} (p : (Lattice i).Walk u u)
    {D : List ℕ} (hD : ∀ j, j ≤ rows i ∨ j ≤ cols i ∨ j ≤ p.length + 1 → j ∈ D) :
    Clues i D (rows i) (cols i) p.length (p.support.map toN) ↔
      ∀ r k, clue i r k ≠ 0 → (sides i r k).countP (· ∈ p.edges) + 1 = clue i r k := by
  have hD' : ∀ j ≤ p.length, j ∈ D := fun j hj => hD j (by omega)
  constructor
  · intro h r k hrk
    have := h r (hD r (by omega)) r.isLt k (hD k (by omega)) k.isLt hrk
    rwa [count_eq p hD' r k] at this
  · intro h r _ hr k _ hk hrk
    have := h ⟨r, hr⟩ ⟨k, hk⟩ hrk
    rwa [← count_eq p hD'] at this

private theorem sound {i : SlitherLinkInstance} {m n len : ℕ} {D : List ℕ} {V : List (ℕ × ℕ)}
    (h : Pass i m n len D V) : WellFormed i ∧ SlitherLinkFeasible i := by
  obtain ⟨rfl, hm, hn, hrows, hent, hdown, hmD, hnD, hloop, hclues⟩ := h
  have hcols : cols i = n := by
    cases i with
    | nil => simp at hm
    | cons a l => exact hrows a (by simp)
  subst hcols
  obtain ⟨k, hkD, hk, -⟩ := hloop.2.1
  have hD : ∀ j, j ≤ rows i ∨ j ≤ cols i ∨ j ≤ len + 1 → j ∈ D := by
    rintro j (h | h | h)
    · exact hdown.mem hmD h
    · exact hdown.mem hnD h
    · exact hdown.mem hkD (by omega)
  obtain ⟨u, p, hp, rfl, rfl⟩ := (loop_iff fun j hj => hD j (Or.inr (Or.inr hj))).mp hloop
  exact ⟨⟨hm, hn, hrows, hent⟩, u, p, hp, (clues_iff p hD).mp hclues⟩

/-! ### The checks are polynomial-time -/

section Tests

variable {T : Type} [BitstringEncoding T]

private theorem decides_step {m n : T → ℕ} {a b : T → ℕ × ℕ} (hm : Reads m)
    (hn : Reads n) (ha : Reads a) (hb : Reads b) :
    Tests fun t => Step (m t) (n t) (a t) (b t) := by
  have one := readsConst (α := T) 1
  exact (ha.fst.le hm).and ((ha.snd.le hn).and ((hb.fst.le hm).and ((hb.snd.le hn).and
    ((((ha.fst.addEq one hb.fst).or (hb.fst.addEq one ha.fst)).and (ha.snd.eq hb.snd)).or
      (((ha.snd.addEq one hb.snd).or (hb.snd.addEq one ha.snd)).and (ha.fst.eq hb.fst))))))

private theorem decides_cornerEq {r k : T → ℕ} {p : T → ℕ × ℕ} (hr : Reads r)
    (hk : Reads k) (hp : Reads p) (a b : ℕ) :
    Tests fun t => (r t + a, k t + b) = p t := by
  simp only [Prod.ext_iff]
  exact (hr.addEq (readsConst a) hp.fst).and (hk.addEq (readsConst b) hp.snd)

private theorem decides_sideEq {r k : T → ℕ} {p q : T → ℕ × ℕ} (hr : Reads r)
    (hk : Reads k) (hp : Reads p) (hq : Reads q) (a b a' b' : ℕ) :
    Tests fun t => s((r t + a, k t + b), (r t + a', k t + b')) = s(p t, q t) := by
  simp only [Sym2.eq_iff]
  exact ((decides_cornerEq hr hk hp a b).and (decides_cornerEq hr hk hq a' b')).or
    ((decides_cornerEq hr hk hq a b).and (decides_cornerEq hr hk hp a' b'))

private theorem decides_onLoop {D : T → List ℕ} {len r k : T → ℕ} {V : T → List (ℕ × ℕ)}
    (hD : Reads D) (hlen : Reads len) (hV : Reads V) (hr : Reads r)
    (hk : Reads k) (a b a' b' : ℕ) :
    Tests fun t => OnLoop (D t) (len t) (V t) s((r t + a, k t + b), (r t + a', k t + b')) := by
  unfold OnLoop
  apply hD.ex
  have hj := (readsId (α := T × ℕ)).snd
  refine (hj.lt hlen.up).and ?_
  apply hD.up.ex
  have hj' := (readsId (α := (T × ℕ) × ℕ)).snd
  refine (hj.up.addEq (readsConst 1) hj').and ?_
  exact decides_sideEq hr.up.up hk.up.up (hV.up.up.atD hj.up (0, 0))
    (hV.up.up.atD hj' (0, 0)) a b a' b'

private theorem decides_loop {D : T → List ℕ} {m n len : T → ℕ} {V : T → List (ℕ × ℕ)}
    (hD : Reads D) (hm : Reads m) (hn : Reads n) (hlen : Reads len)
    (hV : Reads V) : Tests fun t => Loop (D t) (m t) (n t) (len t) (V t) := by
  simp only [Loop, Prod.ext_iff]
  have hj := (readsId (α := T × ℕ)).snd
  refine ((readsConst 2).lt hlen).and (Tests.and ?_ (Tests.and ?_ ?_))
  · apply hD.ex
    exact (hlen.up.addEq (readsConst 1) hj).and (hV.up.count hj)
  · have first := hV.atD (readsConst 0) (0, 0)
    have last := hV.atD hlen (0, 0)
    exact (first.fst.eq last.fst).and (first.snd.eq last.snd)
  · apply hD.all
    refine testImp (hj.lt hlen.up) ?_
    have hk := (readsId (α := (T × ℕ) × ℕ)).snd
    have left := (hV.up.atD hj (0, 0)).up (γ := ℕ)
    have right := hV.up.up.atD hk (0, 0)
    apply Tests.and
    · apply hD.up.all
      exact testImp (hk.lt hlen.up.up) (testImp
        ((left.fst.eq right.fst).and (left.snd.eq right.snd)) (hj.up.eq hk))
    · apply hD.up.all
      exact testImp (hj.up.addEq (readsConst 1) hk) (decides_step hm.up.up hn.up.up left right)

private theorem decides_clues {i : T → SlitherLinkInstance} {D : T → List ℕ} {m n len : T → ℕ}
    {V : T → List (ℕ × ℕ)} (hi : Reads i) (hD : Reads D) (hm : Reads m)
    (hn : Reads n) (hlen : Reads len) (hV : Reads V) :
    Tests fun t => Clues (i t) (D t) (m t) (n t) (len t) (V t) := by
  unfold Clues
  apply hD.all
  have hr := (readsId (α := T × ℕ)).snd
  refine testImp (hr.lt hm.up) ?_
  apply hD.up.all
  have hk := (readsId (α := (T × ℕ) × ℕ)).snd
  have hv := (hi.up.up.atD hr.up []).atD hk 0
  refine testImp (hk.lt hn.up.up) (testImp (testNot (hv.eq (readsConst 0))) ?_)
  have hq := fun a b a' b' => decides_onLoop hD.up.up hlen.up.up hV.up.up hr.up hk a b a' b'
  exact decides_countP_add hv
    [fun t => s((t.1.2 + 0, t.2 + 0), (t.1.2 + 0, t.2 + 1)),
      fun t => s((t.1.2 + 1, t.2 + 0), (t.1.2 + 1, t.2 + 1)),
      fun t => s((t.1.2 + 0, t.2 + 0), (t.1.2 + 1, t.2 + 0)),
      fun t => s((t.1.2 + 0, t.2 + 1), (t.1.2 + 1, t.2 + 1))]
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hq 0 0 0 1
      · exact hq 1 0 1 1
      · exact hq 0 0 1 0
      · exact hq 0 1 1 1) 1

private theorem decides_pass {i : T → SlitherLinkInstance} {m n len : T → ℕ} {D : T → List ℕ}
    {V : T → List (ℕ × ℕ)} (hi : Reads i) (hm : Reads m) (hn : Reads n)
    (hlen : Reads len) (hD : Reads D) (hV : Reads V) :
    Tests fun t => Pass (i t) (m t) (n t) (len t) (D t) (V t) := by
  unfold Pass
  refine (hi.count hm).and (((readsConst 0).lt hm).and (((readsConst 0).lt hn).and
    (Tests.and ?_ (Tests.and ?_ (Tests.and ?_ (Tests.and (testMem hm hD) (Tests.and (testMem hn hD)
      ((decides_loop hD hm hn hlen hV).and (decides_clues hi hD hm hn hlen hV)))))))))
  · apply hi.all
    exact (readsId (α := T × List ℕ)).snd.count hn.up
  · apply hi.all
    apply (readsId (α := T × List ℕ)).snd.all
    exact (readsId (α := (T × List ℕ) × ℕ)).snd.le (readsConst 4)
  · unfold Downward
    apply hD.all
    have hj := (readsId (α := T × ℕ)).snd
    refine (hj.eq (readsConst 0)).or ?_
    apply hD.up.ex
    exact (readsId (α := (T × ℕ) × ℕ)).snd.addEq (readsConst 1) hj.up

end Tests

/-! ### The verifier -/

private abbrev Cert := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

open Classical in
/-- Both strings must decode, and the decoded values must pass every check. -/
private noncomputable def accepts (q : List Bool × List Bool) : Bool :=
  decide (∃ (i : SlitherLinkInstance) (c : Cert), bitDecode q.1 = some i ∧
    bitDecode q.2 = some c ∧ Pass i c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)

private theorem polyAccepts : IsPolyTime accepts := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  let X : List Bool → List Bool := fun s => StreamScan.unframeBits (firstFrame s)
  let W : List Bool → List Bool := fun s => StreamScan.unframeBits (afterFrame s)
  have hX : IsPolyTime X := polyFirstFrame.comp hu
  have hW : IsPolyTime W := polyAfterFrame.comp hu
  have h := readsId (α := SlitherLinkInstance × Cert)
  have hc := h.snd
  obtain ⟨g, hg, hgd⟩ := decides_pass h.fst hc.fst hc.snd.fst hc.snd.snd.fst hc.snd.snd.snd.fst
    hc.snd.snd.snd.snd
  have h₁ : PolyDecodable SlitherLinkInstance :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have h₂ : PolyDecodable Cert :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
  -- The test reads a single pair, even when the two strings are not canonical encodings.
  refine polyFromRaw (combine Bool.and (combine Bool.and (h₁ _ hX) (h₂ _ hW))
    ((polyPack hX hW).comp hg)) ?_
  rintro ⟨x, w⟩
  have hx : X (bitEncode (x, w)) = x := by
    change StreamScan.unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)) = x
    simp [StreamScan.unframeBits_encode]
  have hw : W (bitEncode (x, w)) = w := by
    change StreamScan.unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)) = w
    simp [StreamScan.unframeBits_encode]
  rw [hx, hw]
  cases dx : bitDecode (α := SlitherLinkInstance) x with
  | none => simp [accepts, dx]
  | some i =>
    cases dw : bitDecode (α := Cert) w with
    | none => simp [accepts, dw]
    | some c =>
      have ht := hgd (delimit x ++ w) (i, c) (by
        rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
        simp [dx, dw])
      rw [Bool.eq_iff_iff]
      simp [accepts, dx, dw, hx, hw, ht]

/-! ### Short certificates for yes-instances -/

private theorem dims_le {x : List Bool} {i : SlitherLinkInstance} (hx : bitDecode x = some i) :
    rows i ≤ x.length ∧ cols i ≤ x.length := by
  refine ⟨decoded_list_length_le hx, ?_⟩
  have ht := sum_le_of_decode (List.length (α := ℕ)) (fun _ _ h => decoded_list_length_le h) hx
  cases i with
  | nil => simp [cols]
  | cons a l =>
    simp only [List.map_cons, List.sum_cons] at ht
    simp only [cols, List.headD_cons]
    exact (Nat.le_add_right a.length _).trans ht

private theorem complete {x : List Bool} {i : SlitherLinkInstance} (hx : bitDecode x = some i)
    (hwf : WellFormed i) (hf : SlitherLinkFeasible i) :
    ∃ y : List Bool, y.length ≤ 16 * ((x.length + 1) ^ 2 + 2) ^ 2 ∧ accepts (x, y) := by
  classical
  obtain ⟨hm, hn⟩ := dims_le hx
  obtain ⟨u, p, hp, hc⟩ := hf
  have hlen : p.length ≤ (rows i + 1) * (cols i + 1) := by
    have h := hp.nodup_dropLast_support.length_le_card
    simpa [Fintype.card_prod, Fintype.card_fin] using h
  obtain ⟨B, hB⟩ : ∃ B, B = (x.length + 1) ^ 2 + 1 := ⟨_, rfl⟩
  have hsq : (rows i + 1) * (cols i + 1) ≤ (x.length + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hx2 : x.length ≤ (x.length + 1) ^ 2 := by nlinarith
  have hmB : rows i ≤ B := by omega
  have hnB : cols i ≤ B := by omega
  have hlB : p.length + 1 ≤ B := by omega
  obtain ⟨D, hD⟩ : ∃ D, D = List.range (B + 1) := ⟨_, rfl⟩
  have hcov : ∀ j, j ≤ rows i ∨ j ≤ cols i ∨ j ≤ p.length + 1 → j ∈ D := by
    intro j hj
    rw [hD, List.mem_range]
    omega
  let cert : Cert := (rows i, cols i, p.length, D, p.support.map toN)
  refine ⟨bitEncode cert, ?_, ?_⟩
  · have hs (a : ℕ) (ha : a ≤ B) : a.size ≤ B := (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
    have hDl : (bitEncode D).length ≤ (B + 1) * (2 * B + 1) := by
      have h := MinimumEquivalentDigraph.length_encode_list_le D B fun a ha => by
        rw [BinaryNatEncoding.length_bitEncode]
        rw [hD, List.mem_range] at ha
        exact hs a (by omega)
      simpa only [hD, List.length_range] using h
    have hVl : (bitEncode (p.support.map toN)).length ≤ (B + 1) * (2 * (3 * B + 1) + 1) := by
      refine (MinimumEquivalentDigraph.length_encode_list_le _ (3 * B + 1) ?_).trans ?_
      · intro a ha
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        have h₁ := hs (toN v).1 (by have := v.1.isLt; simp only [toN]; omega)
        have h₂ := hs (toN v).2 (by have := v.2.isLt; simp only [toN]; omega)
        omega
      · exact Nat.mul_le_mul_right _ (by simp; omega)
    have hm' := hs _ hmB
    have hn' := hs _ hnB
    have hl' := hs p.length (by omega)
    have hsum : (bitEncode cert).length ≤ 16 * (B + 1) ^ 2 := by
      change (delimit (bitEncode (rows i)) ++ (delimit (bitEncode (cols i)) ++
        (delimit (bitEncode p.length) ++ (delimit (bitEncode D) ++
          bitEncode (p.support.map toN))))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      nlinarith
    calc (bitEncode cert).length ≤ 16 * (B + 1) ^ 2 := hsum
      _ = 16 * ((x.length + 1) ^ 2 + 2) ^ 2 := by rw [hB]
  · rw [accepts, decide_eq_true_eq]
    refine ⟨i, cert, hx, bitDecode_bitEncode cert, rfl, hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2,
      ?_, hcov _ (Or.inl le_rfl), hcov _ (Or.inr (Or.inl le_rfl)),
      (loop_iff fun j hj => hcov j (Or.inr (Or.inr hj))).mpr ⟨u, p, hp, rfl, rfl⟩,
      (clues_iff p hcov).mpr hc⟩
    intro j hj
    change j ∈ D at hj
    rcases Nat.eq_zero_or_pos j with h | h
    · exact Or.inl h
    · refine Or.inr ⟨j - 1, ?_, by omega⟩
      change j - 1 ∈ D
      rw [hD, List.mem_range] at hj ⊢
      omega

/-- **SLITHER LINK belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem slitherLink_mem_NP :
    slitherLinkDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * ((Polynomial.X + 1) ^ 2 + 2) ^ 2, accepts, polyAccepts, fun x => ?_⟩
  constructor
  · cases hx : bitDecode (α := SlitherLinkInstance) x with
    | none => simp [slitherLinkDec, hx]
    | some i =>
      simp only [slitherLinkDec, hx, decide_eq_true_eq]
      rintro ⟨hw, hf⟩
      simpa using complete hx hw hf
  · rintro ⟨y, _, hy⟩
    rw [accepts, decide_eq_true_eq] at hy
    obtain ⟨i, c, hx, _, hp⟩ := hy
    simpa only [slitherLinkDec, hx, decide_eq_true_eq] using sound hp

end MetaMathlibExt.Complexity.NPComplete.SlitherLink
