/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HexagonalSlitherLinkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hexagonal Slither Link belongs to NP

The certificate lists the vertices of the loop in order, repeating the initial vertex at the
end. It also supplies the dimensions, the loop length and an index list. Checking that the list
contains zero and is closed under successor up to each bound lets us quantify over positions
using frame loops, without running a loop up to an unchecked binary number.

The verifier works with decoded values, including on noncanonical encodings. We compose
polynomial-time checks on the decoded instance and certificate. The only coordinate arithmetic
is successor and adding the column parity bit to twice the row number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded

private abbrev Bits := List Bool
private abbrev Point := ℕ × ℕ
private abbrev Cert := ℕ × ℕ × ℕ × List ℕ × List Point

/-! ### Certificates and walks -/

/-- Start at zero and require a successor below any of the three bounds. -/
private def Covers (D : List ℕ) (w h n : ℕ) : Prop :=
  (∃ j ∈ D, j = 0) ∧ ∀ j ∈ D, j < w ∨ j < h ∨ j < n → ∃ k ∈ D, k = j + 1

private theorem Covers.mem {D : List ℕ} {w h n : ℕ} (hd : Covers D w h n) {j : ℕ}
    (hj : j ≤ w ∨ j ≤ h ∨ j ≤ n) : j ∈ D := by
  induction j with
  | zero => simpa using hd.1
  | succ j ih =>
    obtain ⟨k, hk, rfl⟩ := hd.2 j (ih (by omega)) (by omega)
    exact hk

/-- The edge at a position of the proposed loop, disregarding orientation. -/
private def link (V : List Point) (j : ℕ) := s(V.getD j (0, 0), V.getD (j + 1) (0, 0))

/-- A closed list of steps, all on grid sides, with no duplicate vertex before the last. -/
private def Loop (D : List ℕ) (w h n : ℕ) (V : List Point) : Prop :=
  2 < n ∧ V.length = n + 1 ∧ V.getD 0 (0, 0) = V.getD n (0, 0) ∧
    ∀ j ∈ D, j < n →
      (∀ k ∈ D, k < n → V.getD j (0, 0) = V.getD k (0, 0) → j = k) ∧
      (∃ c ∈ D, c < w ∧ ∃ r ∈ D, r < h ∧ link V j ∈ sides c r)

open Classical in
/-- Count a side once if it occurs at some position on the loop. -/
private noncomputable def tally (D : List ℕ) (n : ℕ) (V : List Point) (L : List (Sym2 Point)) : ℕ :=
  L.countP fun e => decide (∃ j ∈ D, j < n ∧ e = link V j)

/-- Clues are read only inside the rectangle. -/
private def Clues (i : HexagonalSlitherLinkInstance) (D : List ℕ) (w h n : ℕ)
    (V : List Point) : Prop :=
  ∀ c ∈ D, c < w → ∀ r ∈ D, r < h → 0 < clue i c r →
    tally D n V (sides c r) + 1 = clue i c r

/-- Check the dimensions against the input and the loop against every clue. -/
private def Pass (i : HexagonalSlitherLinkInstance) (cert : Cert) : Prop :=
  let (w, h, n, D, V) := cert
  i.length = w ∧ 0 < w ∧ 0 < h ∧ (∀ col ∈ i, col.length = h) ∧ Covers D w h n ∧
    Loop D w h n V ∧ Clues i D w h n V

open SimpleGraph.Walk

private theorem side_endpoints {c r : ℕ} {a b : Point} (he : s(a, b) ∈ sides c r) :
    a ≠ b ∧ a.1 ≤ c + 1 ∧ a.2 ≤ 2 * r + 3 := by
  obtain ⟨x, y⟩ := a
  obtain ⟨z, w⟩ := b
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he <;>
    simp only [Sym2.eq_iff, Prod.mk.injEq, ne_eq] at he ⊢ <;> omega

private theorem adj_iff {i : HexagonalSlitherLinkInstance} {a b : Point} :
    (Graph i).Adj a b ↔ ∃ c < width i, ∃ r < height i, s(a, b) ∈ sides c r := by
  rw [Graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [Sym2.eq_swap]
  · rintro ⟨c, hc, r, hr, he⟩
    exact ⟨(side_endpoints he).1, Or.inl ⟨c, hc, r, hr, he⟩⟩

private theorem loop_iff {i : HexagonalSlitherLinkInstance} {n : ℕ} {D : List ℕ}
    (hd : Covers D (width i) (height i) n) {V : List Point} :
    Loop D (width i) (height i) n V ↔
      ∃ u, ∃ p : (Graph i).Walk u u, p.IsCycle ∧ p.length = n ∧ p.support = V := by
  constructor
  · rintro ⟨hn, hl, hclose, hstep⟩
    have hne : V ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hc : V.head hne = V.getLast hne := by
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hclose
      simpa only [hl, Nat.add_sub_cancel] using hclose
    have chain : V.IsChain (Graph i).Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      obtain ⟨c, _, hcw, r, _, hrh, he⟩ := (hstep j (hd.mem (by omega)) (by omega)).2
      rw [link, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj] at he
      exact adj_iff.mpr ⟨c, hcw, r, hrh, he⟩
    let p := (ofSupport V hne chain).copy rfl hc.symm
    have hs : p.support = V := by simp [p]
    have hp : p.length = n := by have := p.length_support; rw [hs] at this; omega
    refine ⟨_, p, ?_, hp, hs⟩
    rw [isCycle_iff_isPath_dropLast_and_le_length, isPath_def,
      support_dropLast (by rw [← length_eq_zero_iff]; omega), hs]
    refine ⟨List.nodup_iff_injective_getElem.mpr ?_, by omega⟩
    intro j k he
    have hj := j.isLt
    have hk := k.isLt
    have hlen : V.dropLast.length = n := by simp [hl]
    apply Fin.ext
    apply (hstep j (hd.mem (by omega)) (by omega)).1 k (hd.mem (by omega)) (by omega)
    simpa only [List.getElem_dropLast, List.getD_eq_getElem _ _ (by omega : j.val < V.length),
      List.getD_eq_getElem _ _ (by omega : k.val < V.length)] using he
  · rintro ⟨u, p, hp, rfl, rfl⟩
    have hv (j : ℕ) (hj : j ≤ p.length) : p.support.getD j (0, 0) = p.getVert j := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), p.getVert_eq_support_getElem hj]
    refine ⟨hp.three_le_length, p.length_support, by simp, ?_⟩
    intro j _ hj
    constructor
    · intro k _ hk he
      rw [hv j hj.le, hv k hk.le] at he
      exact hp.getVert_injOn' (by change j ≤ p.length - 1; omega)
        (by change k ≤ p.length - 1; omega) he
    · obtain ⟨c, hc, r, hr, he⟩ := adj_iff.mp (p.adj_getVert_succ hj)
      refine ⟨c, hd.mem (by omega), hc, r, hd.mem (by omega), hr, ?_⟩
      rwa [link, hv j hj.le, hv (j + 1) hj]

private theorem tally_eq {i : HexagonalSlitherLinkInstance} {D : List ℕ} {u : Point}
    (p : (Graph i).Walk u u) (hd : Covers D (width i) (height i) p.length)
    (L : List (Sym2 Point)) : tally D p.length p.support L = L.countP (· ∈ p.edges) := by
  apply List.countP_congr
  intro e _
  have he (j : ℕ) (hj : j < p.edges.length) : p.edges[j] = link p.support j := by
    have hj' : j < p.length := by simpa using hj
    rw [link, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simpa)]
    simp only [edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail]
  simp only [decide_eq_true_eq, List.mem_iff_getElem (l := p.edges)]
  constructor
  · rintro ⟨j, _, hj, rfl⟩
    exact ⟨j, by simpa, he j (by simpa)⟩
  · rintro ⟨j, hj, rfl⟩
    have hj' : j < p.length := by simpa using hj
    exact ⟨j, hd.mem (by omega), hj', he j hj⟩

private theorem clues_iff {i : HexagonalSlitherLinkInstance} {D : List ℕ} {u : Point}
    (p : (Graph i).Walk u u) (hd : Covers D (width i) (height i) p.length) :
    Clues i D (width i) (height i) p.length p.support ↔
      ∀ c < width i, ∀ r < height i, 0 < clue i c r →
        (sides c r).countP (· ∈ p.edges) + 1 = clue i c r := by
  simp only [Clues, tally_eq p hd]
  exact ⟨fun H c hc r hr => H c (hd.mem (by omega)) hc r (hd.mem (by omega)) hr,
    fun H c _ hc r _ hr => H c hc r hr⟩

private theorem sound {i : HexagonalSlitherLinkInstance} {cert : Cert}
    (hpass : Pass i cert) : WellFormed i ∧ HexagonalSlitherLinkFeasible i := by
  obtain ⟨w, h, n, D, V⟩ := cert
  obtain ⟨rfl, hw, hh, hcols, hd, hl, hc⟩ := hpass
  have he : height i = h := by
    cases i with
    | nil => simp at hw
    | cons a l => exact hcols a (by simp)
  subst h
  obtain ⟨u, p, hp, rfl, rfl⟩ := (loop_iff hd).mp hl
  exact ⟨⟨hw, hh, hcols⟩, u, p, hp, (clues_iff p hd).mp hc⟩

/-! ### Polynomial checks on decoded data -/

section Checks

variable {T : Type} [enc : BitstringEncoding T] {a b : T → ℕ}

private theorem readIte {P : T → Prop} (hp : Test P) (ha : Readable a) (hb : Readable b)
    [decP : DecidablePred P] : Readable (fun t => if P t then a t else b t) := by
  obtain ⟨u, hu, hu'⟩ := hp
  obtain ⟨g, hg, he⟩ := ha
  obtain ⟨k, hk, hk'⟩ := hb
  refine ⟨_, polyIte hu hg hk, fun s t h => ?_⟩
  by_cases ht : P t <;> simp [hu' s t h, ht, he s t h, hk' s t h]

private theorem readRow (ha : Readable a) (hb : Readable b) :
    Readable (fun t => 2 * b t + a t % 2) := by
  -- The first bit gives parity even when the encoding has a noncanonical last bit.
  have odd : Test (fun t => a t % 2 = 1) := by
    obtain ⟨g, hg, he⟩ := ha
    refine ⟨_, polyHead hg, fun s t h => ?_⟩
    dsimp only
    rw [← show decodeNat (g s) = a t from Option.some.inj (he s t h)]
    cases g s with
    | nil => decide
    | cons u l =>
      cases u <;> cases l <;> simp [decodeNat, decodeNum, decodePosNum] <;> omega
  have parity : Readable (fun t => a t % 2) := by
    convert readIte odd (.const 1) (.const 0) using 1
    funext t
    split <;> omega
  simpa only [two_mul] using (hb.add hb).add parity

private theorem eqPoint {x y : T → Point} (hx : Readable x) (hy : Readable y) :
    Test (fun t => x t = y t) := by
  simp only [Prod.ext_iff]
  exact (Test.eq hx.fst hy.fst).and (Test.eq hx.snd hy.snd)

private theorem eqEdge {x y z w : T → Point} (hx : Readable x) (hy : Readable y)
    (hz : Readable z) (hw : Readable w) : Test (fun t => s(x t, y t) = s(z t, w t)) := by
  simp only [Sym2.eq_iff]
  exact ((eqPoint hx hz).and (eqPoint hy hw)).or ((eqPoint hx hw).and (eqPoint hy hz))

/-- A fold over the six sides only needs a rule for adding one computable pair of endpoints. -/
private theorem foldSides {c r : T → ℕ} (hc : Readable c) (hr : Readable r)
    (Q : (T → List (Sym2 Point)) → Prop) (hnil : Q (fun _ => []))
    (hcons : ∀ {x y : T → Point} {L : T → List (Sym2 Point)}, Readable x → Readable y → Q L →
      Q (fun t => s(x t, y t) :: L t)) : Q (fun t => sides (c t) (r t)) := by
  have hy := readRow hc hr
  have hc' := hc.add (.const 1)
  have h₀ := hc.pair hy
  have h₁ := hc'.pair hy
  have h₂ := hc'.pair (hy.add (.const 1))
  have h₃ := hc'.pair (hy.add (.const 2))
  have h₄ := hc.pair (hy.add (.const 2))
  have h₅ := hc.pair (hy.add (.const 1))
  exact hcons h₀ h₁ (hcons h₁ h₂ (hcons h₂ h₃ (hcons h₃ h₄ (hcons h₄ h₅ (hcons h₅ h₀ hnil)))))

variable {D : T → List ℕ} {V : T → List Point} {w h n c r j : T → ℕ}

private theorem testSide (hV : Readable V) (hj : Readable j) (hc : Readable c) (hr : Readable r) :
    Test (fun t => link (V t) (j t) ∈ sides (c t) (r t)) := by
  apply foldSides hc hr (fun L => Test (fun t => link (V t) (j t) ∈ L t))
  · simpa using Test.lt (Readable.const (Γ := T) 0) (.const 0)
  · intro x y L hx hy hL
    simp only [List.mem_cons]
    exact (eqEdge (hV.get hj (0, 0)) (hV.get (hj.add (.const 1)) (0, 0)) hx hy).or hL

private theorem readTally (hd : Readable D) (hn : Readable n) (hV : Readable V)
    (hc : Readable c) (hr : Readable r) :
    Readable (fun t => tally (D t) (n t) (V t) (sides (c t) (r t))) := by
  classical
  apply foldSides hc hr (fun L => Readable (fun t => tally (D t) (n t) (V t) (L t)))
  · exact Readable.const 0
  · intro x y L hx hy hL
    have hit : Test (fun t => ∃ j ∈ D t, j < n t ∧ s(x t, y t) = link (V t) j) := by
      apply Test.ex hd
      have hj : Readable (fun t : T × ℕ => t.2) := Readable.input.snd
      exact (Test.lt hj hn.lift).and (eqEdge hx.lift hy.lift
        (hV.lift.get hj (0, 0)) (hV.lift.get (hj.add (.const 1)) (0, 0)))
    simpa only [tally, List.countP_cons, decide_eq_true_eq, add_ite, Nat.add_zero]
      using readIte hit (hL.add (.const 1)) hL

private theorem testCovers (hd : Readable D) (hw : Readable w) (hh : Readable h) (hn : Readable n) :
    Test (fun t => Covers (D t) (w t) (h t) (n t)) := by
  simp only [Covers, exists_eq_right]
  have hj : Readable (fun t : T × ℕ => t.2) := Readable.input.snd
  refine (Test.mem (.const 0) hd).and (Test.all hd ?_)
  exact ((Test.lt hj hw.lift).or ((Test.lt hj hh.lift).or (Test.lt hj hn.lift))).imp
    (Test.mem (hj.add (.const 1)) hd.lift)

private theorem testLoop (hd : Readable D) (hw : Readable w) (hh : Readable h) (hn : Readable n)
    (hV : Readable V) : Test (fun t => Loop (D t) (w t) (h t) (n t) (V t)) := by
  refine (Test.lt (.const 2) hn).and ((Test.eq hV.len (hn.add (.const 1))).and
    ((eqPoint (hV.get (.const 0) (0, 0)) (hV.get hn (0, 0))).and (Test.all hd ?_)))
  have hj : Readable (fun t : T × ℕ => t.2) := Readable.input.snd
  have hk : Readable (fun t : (T × ℕ) × ℕ => t.2) := Readable.input.snd
  apply (Test.lt hj hn.lift).imp
  apply Test.and
  · apply Test.all hd.lift
    exact (Test.lt hk hn.lift.lift).imp
      ((eqPoint (hV.lift.lift.get hj.lift (0, 0)) (hV.lift.lift.get hk (0, 0))).imp
        (Test.eq hj.lift hk))
  · apply Test.ex hd.lift
    apply (Test.lt hk hw.lift.lift).and
    apply Test.ex hd.lift.lift
    have hr : Readable (fun t : ((T × ℕ) × ℕ) × ℕ => t.2) := Readable.input.snd
    exact (Test.lt hr hh.lift.lift.lift).and
      (testSide hV.lift.lift.lift hj.lift.lift hk.lift hr)

private theorem testClues {i : T → HexagonalSlitherLinkInstance} (hi : Readable i)
    (hd : Readable D) (hw : Readable w) (hh : Readable h) (hn : Readable n) (hV : Readable V) :
    Test (fun t => Clues (i t) (D t) (w t) (h t) (n t) (V t)) := by
  apply Test.all hd
  have hc : Readable (fun t : T × ℕ => t.2) := Readable.input.snd
  apply (Test.lt hc hw.lift).imp
  apply Test.all hd.lift
  have hr : Readable (fun t : (T × ℕ) × ℕ => t.2) := Readable.input.snd
  have hv := (hi.lift.lift.get hc.lift []).get hr 0
  have ht := readTally hd.lift.lift hn.lift.lift hV.lift.lift hc.lift hr
  exact (Test.lt hr hh.lift.lift).imp ((Test.lt (.const 0) hv).imp
    (Test.eq (ht.add (.const 1)) hv))

private theorem testPass {i : T → HexagonalSlitherLinkInstance} {cert : T → Cert}
    (hi : Readable i) (hc : Readable cert) : Test (fun t => Pass (i t) (cert t)) := by
  have hw := hc.fst
  have hh := hc.snd.fst
  have hn := hc.snd.snd.fst
  have hd := hc.snd.snd.snd.fst
  have hV := hc.snd.snd.snd.snd
  apply (Test.eq hi.len hw).and
  apply (Test.lt (.const 0) hw).and
  apply (Test.lt (.const 0) hh).and
  refine (Test.all hi ?_).and ((testCovers hd hw hh hn).and
    ((testLoop hd hw hh hn hV).and (testClues hi hd hw hh hn hV)))
  exact Test.eq Readable.input.snd.len hh.lift

end Checks

/-! ### Certificate size and verification -/

/-- Twice the square of one plus the input length bounds the dimensions, the length of any
cycle and both coordinates of each of its vertices. -/
private theorem loop_bounds {x : Bits} {i : HexagonalSlitherLinkInstance}
    (hx : bitDecode x = some i) {u : Point} {p : (Graph i).Walk u u} (hp : p.IsCycle) :
    let m := 2 * (x.length + 1) ^ 2
    width i ≤ m ∧ height i ≤ m ∧ p.length ≤ m ∧
      ∀ v ∈ p.support, v.1 ≤ m ∧ v.2 ≤ m := by
  have hw : width i ≤ x.length := decoded_list_length_le hx
  have hh : height i ≤ x.length := by
    have ht := sum_le_of_decode (List.length (α := ℕ)) (fun _ _ h => decoded_list_length_le h) hx
    cases i with
    | nil => simp [height]
    | cons a l =>
      simp only [List.map_cons, List.sum_cons] at ht
      exact (Nat.le_add_right a.length _).trans ht
  let box := List.range (width i + 1) ×ˢ List.range (2 * height i + 2)
  have hbox : p.support.dropLast ⊆ box := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hj' : j < p.length := by simpa using hj
    rw [List.getElem_dropLast, ← p.getVert_eq_support_getElem hj'.le]
    obtain ⟨c, hc, r, hr, he⟩ := adj_iff.mp (p.adj_getVert_succ hj')
    obtain ⟨_, h₁, h₂⟩ := side_endpoints he
    exact List.mem_product.mpr ⟨List.mem_range.mpr (by omega), List.mem_range.mpr (by omega)⟩
  have hlen := hp.nodup_dropLast_support.length_le_of_subset hbox
  simp only [List.length_dropLast, length_support, Nat.add_sub_cancel, box, List.length_product,
    List.length_range] at hlen
  have hdom : 2 * x.length + 2 ≤ 2 * (x.length + 1) ^ 2 := by nlinarith
  refine ⟨by omega, by omega, hlen.trans ?_, ?_⟩
  · calc
      (width i + 1) * (2 * height i + 2) ≤ (x.length + 1) * (2 * x.length + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (x.length + 1) ^ 2 := by ring
  · intro v hv
    have hv' : v ∈ p.support.dropLast := by
      by_cases he : v = u
      · subst v
        rw [← support_dropLast hp.not_nil]
        exact p.dropLast.start_mem_support
      have h := List.dropLast_append_getLast p.support_ne_nil
      rw [← h, List.mem_append, List.mem_singleton, getLast_support] at hv
      exact hv.resolve_right he
    obtain ⟨hv₁, hv₂⟩ := List.mem_product.mp (hbox hv')
    rw [List.mem_range] at hv₁ hv₂
    constructor <;> omega

private theorem complete {x : Bits} {i : HexagonalSlitherLinkInstance} (hx : bitDecode x = some i)
    (hwf : WellFormed i) (hf : HexagonalSlitherLinkFeasible i) :
    ∃ cert : Cert, (bitEncode cert).length ≤ 64 * (2 * (x.length + 1) ^ 2 + 1) ^ 2 ∧
      Pass i cert := by
  obtain ⟨u, p, hp, hc⟩ := hf
  let m := 2 * (x.length + 1) ^ 2
  let D := List.range (m + 1)
  obtain ⟨hw, hh, hn, hv⟩ := loop_bounds hx hp
  have hd : Covers D (width i) (height i) p.length := by
    refine ⟨⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩, fun j _ hj => ?_⟩
    exact ⟨j + 1, List.mem_range.mpr (by unfold m; omega), rfl⟩
  refine ⟨(width i, height i, p.length, D, p.support), ?_, ?_⟩
  · have hs (a : ℕ) (ha : a ≤ m) : (bitEncode a).length ≤ m := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
    have hD : (bitEncode D).length ≤ listSize (m + 1) m :=
      list_bound (by simp [D]) fun a ha => hs a (Nat.le_of_lt_succ (List.mem_range.mp ha))
    have hV : (bitEncode p.support).length ≤ listSize (m + 1) (pairSize m m) :=
      list_bound (by simpa using Nat.succ_le_succ hn) fun a ha =>
        pair_bound (hs _ (hv a ha).1) (hs _ (hv a ha).2)
    refine (pair_bound (hs _ hw) (pair_bound (hs _ hh) (pair_bound (hs _ hn)
      (pair_bound hD hV)))).trans ?_
    change _ ≤ 64 * (m + 1) ^ 2
    unfold listSize pairSize
    nlinarith only [Nat.zero_le m]
  · refine ⟨rfl, hwf.1, hwf.2.1, hwf.2.2, hd, ?_, (clues_iff p hd).mpr hc⟩
    exact (loop_iff hd).mpr ⟨u, p, hp, rfl, rfl⟩

/-- **HEXAGONAL SLITHER LINK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hexagonalSlitherLink_mem_NP :
    hexagonalSlitherLinkDec ∈ Cslib.Complexity.NP := by
  have hi : PolyDecodable HexagonalSlitherLinkInstance :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hc : PolyDecodable Cert :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
  obtain ⟨verify, hverify, spec⟩ := Test.verifier (R := Pass)
    (testPass Readable.input.fst Readable.input.snd) hi hc
  refine ⟨Polynomial.C 64 * (Polynomial.C 2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2,
    verify, hverify, fun x => ?_⟩
  constructor
  · cases hx : bitDecode (α := HexagonalSlitherLinkInstance) x with
    | none => simp [hexagonalSlitherLinkDec, hx]
    | some i =>
      simp only [hexagonalSlitherLinkDec, hx, decide_eq_true_eq]
      rintro ⟨hw, hf⟩
      obtain ⟨cert, hsize, hp⟩ := complete hx hw hf
      exact ⟨bitEncode cert, by simpa using hsize,
        (spec _ _).mpr ⟨i, cert, hx, bitDecode_bitEncode cert, hp⟩⟩
  · rintro ⟨y, _, hy⟩
    obtain ⟨i, cert, hx, _, hp⟩ := (spec x y).mp hy
    simpa only [hexagonalSlitherLinkDec, hx, decide_eq_true_eq] using sound hp

end MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink
