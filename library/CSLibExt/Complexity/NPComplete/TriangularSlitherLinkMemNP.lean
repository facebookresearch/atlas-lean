/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangularSlitherLinkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Tactic.Linarith

/-!
# TRIANGULAR SLITHER LINK belongs to NP

TRIANGULAR SLITHER LINK belongs to `Cslib.Complexity.NP` (`triangularSlitherLink_mem_NP`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangularSlitherLink

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyPair polyBlocks
  unframeBits unframeBits_encode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)

/-! ### Cycles through a list of vertices -/

-- The edges of the closed walk through the vertices of `V` in order.
private def loopEdges (V : List (ℕ × ℕ)) : List (Sym2 (ℕ × ℕ)) :=
  List.zipWith (fun a b => s(a, b)) V (V.tail ++ V.take 1)

private theorem exists_cycle {G : SimpleGraph (ℕ × ℕ)} {V : List (ℕ × ℕ)} (hn : 2 < V.length)
    (hd : V.Nodup) (ha : List.Forall₂ G.Adj V (V.tail ++ V.take 1)) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.edges = loopEdges V := by
  obtain ⟨a, V', rfl⟩ : ∃ a V', V = a :: V' := List.exists_cons_of_length_pos (by omega)
  have hne : a :: (V' ++ [a]) ≠ [] := List.cons_ne_nil _ _
  have hdrop : (a :: (V' ++ [a])).dropLast = a :: V' := by
    rw [← List.cons_append, List.dropLast_concat]
  have hchain : (a :: (V' ++ [a])).IsChain G.Adj := by
    rw [List.isChain_iff_forall₂, hdrop]
    simpa using ha
  let c : G.Walk a a := (SimpleGraph.Walk.ofSupport _ hne hchain).copy rfl (by simp)
  have hs : c.support = a :: (V' ++ [a]) :=
    (SimpleGraph.Walk.support_copy _ _ _).trans (SimpleGraph.Walk.support_ofSupport _ _)
  have hlen : c.length = V'.length + 1 := by
    have h := c.length_support
    rw [hs] at h
    simp at h
    omega
  simp only [List.length_cons] at hn
  refine ⟨a, c, ?_, ?_⟩
  · have hnil : ¬c.Nil := by
      rw [← SimpleGraph.Walk.length_eq_zero_iff]
      omega
    rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length, SimpleGraph.Walk.isPath_def,
      SimpleGraph.Walk.support_dropLast hnil, hs, hdrop]
    exact ⟨hd, by omega⟩
  · rw [SimpleGraph.Walk.edges_eq_zipWith_support, hs, loopEdges, List.tail_cons,
      ← List.cons_append, ← List.append_nil (V' ++ [a]), List.zipWith_append (by simp)]
    simp

private theorem loop_of_cycle {G : SimpleGraph (ℕ × ℕ)} {u : ℕ × ℕ} {c : G.Walk u u}
    (hc : c.IsCycle) :
    2 < c.support.dropLast.length ∧ c.support.dropLast.Nodup ∧
      List.Forall₂ G.Adj c.support.dropLast
        (c.support.dropLast.tail ++ c.support.dropLast.take 1) ∧
      loopEdges c.support.dropLast = c.edges := by
  have h3 := hc.three_le_length
  obtain ⟨t, ht⟩ : ∃ t, c.support = u :: t := ⟨c.support.tail, c.cons_tail_support.symm⟩
  have hlt : t.length = c.length := by
    have h := c.length_support
    rw [ht] at h
    simp at h
    omega
  have htne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : t.getLast htne = u := by
    have h := c.getLast_support
    simp only [ht, List.getLast_cons htne] at h
    exact h
  have ht' : t.dropLast ++ [u] = t := by
    rw [← hlast]
    exact List.dropLast_concat_getLast htne
  have hdrop : c.support.dropLast = u :: t.dropLast := by
    rw [ht, List.dropLast_cons_of_ne_nil htne]
  have hrot : c.support.dropLast.tail ++ c.support.dropLast.take 1 = t := by
    rw [hdrop]
    simpa using ht'
  have htail : c.support.tail = t := by rw [ht, List.tail_cons]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdrop, List.length_cons, List.length_dropLast]
    omega
  · have h := (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc).1
    rwa [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_dropLast hc.not_nil] at h
  · have h := List.isChain_iff_forall₂.mp c.isChain_adj_support
    rwa [hrot, ← htail]
  · have key : u :: t = (u :: t.dropLast) ++ [u] := by rw [List.cons_append, ht']
    have hz : ∀ m : List (ℕ × ℕ), (u :: t.dropLast).length = m.length →
        List.zipWith (fun a b => s(a, b)) ((u :: t.dropLast) ++ [u]) m =
          List.zipWith (fun a b => s(a, b)) (u :: t.dropLast) m := fun m hm => by
      rw [← List.append_nil m, List.zipWith_append hm]
      simp
    rw [SimpleGraph.Walk.edges_eq_zipWith_support, loopEdges, hrot, htail, hdrop, ht, key,
      hz t (by simp; omega)]

/-! ### The decoded certificate -/

-- Adjacency in the grid with `h` rows of length `w`, spelled out as in `graph_adj_iff`.
private def GridAdj (w h : ℕ) (p q : ℕ × ℕ) : Prop :=
  p.1 ≤ w ∧ p.2 ≤ h ∧ q.1 ≤ w ∧ q.2 ≤ h ∧
    (((q.2 = p.2 ∧ q.1 = p.1 + 1) ∨
        (q.2 = p.2 + 1 ∧ (q.1 = p.1 ∨ if p.2 % 2 = 0 then p.1 = q.1 + 1 else q.1 = p.1 + 1))) ∨
      ((p.2 = q.2 ∧ p.1 = q.1 + 1) ∨
        (p.2 = q.2 + 1 ∧ (p.1 = q.1 ∨ if q.2 % 2 = 0 then q.1 = p.1 + 1 else p.1 = q.1 + 1))))

-- The certificate `(H, W2, Y, K, V)` passes: `Y` and `K` index the `H` rows and their `W2`
-- triangles, every clue counts the sides of its triangle on the loop through `V`, and `V` is a
-- loop of the grid.
private def Passes (i : TriangularSlitherLinkInstance) (H W2 : ℕ) (Y K : List ℕ)
    (V : List (ℕ × ℕ)) : Prop :=
  Y = List.range H ∧ K = List.range W2 ∧ 1 < H ∧ 1 < W2 ∧ W2 % 2 = 0 ∧
    List.Forall₂ (fun row y => List.Forall₂ (fun c k =>
      c = 0 ∨ c = (sides y k).countP (· ∈ loopEdges V) + 1) row K) i Y ∧
    2 < V.length ∧ V.Nodup ∧ List.Forall₂ (GridAdj (W2 / 2) H) V (V.tail ++ V.take 1)

private theorem passes_sound {i : TriangularSlitherLinkInstance} {H W2 : ℕ} {Y K : List ℕ}
    {V : List (ℕ × ℕ)} (h : Passes i H W2 Y K V) :
    WellFormed i ∧ TriangularSlitherLinkFeasible i := by
  obtain ⟨rfl, rfl, hH, hW, hev, hrows, hn, hd, hadj⟩ := h
  have hlen : i.length = H := by simpa using hrows.length_eq
  have hrow : ∀ row ∈ i, row.length = W2 :=
    ((List.forall₂_and_left _ _).mp (hrows.imp fun row _ hr =>
      ⟨hr.length_eq.trans (List.length_range), hr⟩)).1
  obtain ⟨r₀, i', rfl⟩ : ∃ r₀ i', i = r₀ :: i' := List.exists_cons_of_length_pos (by omega)
  have hhead : ((r₀ :: i').headD []).length / 2 = W2 / 2 := by
    rw [List.headD_cons, hrow r₀ List.mem_cons_self]
  refine ⟨(wellFormed_iff _).mpr ⟨by omega, by rw [hhead]; omega, fun row hr => by
    rw [hhead, hrow row hr]; omega⟩, (triangularSlitherLinkFeasible_iff _).mpr ?_⟩
  have hadj' : List.Forall₂ (Graph (r₀ :: i')).Adj V (V.tail ++ V.take 1) :=
    hadj.imp fun p q hpq => (graph_adj_iff _ p q).mpr (by rw [hhead, hlen]; exact hpq)
  obtain ⟨u, c, hc, hedges⟩ := exists_cycle hn hd hadj'
  refine ⟨u, c, hc, fun y hy k hk hpos => ?_⟩
  rw [hhead] at hk
  have hyH : y < H := hlen ▸ hy
  have hcell := hrows.get hy (by simpa using hyH)
  simp only [List.get_eq_getElem, List.getElem_range] at hcell
  have hkr : k < (r₀ :: i')[y].length := by
    rw [hrow _ (List.getElem_mem hy)]
    omega
  have hk' := hcell.get hkr (by simp; omega)
  simp only [List.get_eq_getElem, List.getElem_range] at hk'
  rw [List.getD_eq_getElem _ _ hy, List.getD_eq_getElem _ _ hkr] at hpos ⊢
  rw [hedges]
  omega

private theorem passes_complete {i : TriangularSlitherLinkInstance} (hw : WellFormed i)
    (hf : TriangularSlitherLinkFeasible i) :
    ∃ V : List (ℕ × ℕ), Passes i i.length (i.headD []).length (List.range i.length)
      (List.range (i.headD []).length) V ∧
        ∀ p ∈ V, p.1 ≤ (i.headD []).length / 2 ∧ p.2 ≤ i.length := by
  obtain ⟨hH, hw0, hrow⟩ := (wellFormed_iff i).mp hw
  obtain ⟨u, c, hc, hclue⟩ := (triangularSlitherLinkFeasible_iff i).mp hf
  obtain ⟨hn, hd, hadj, hedges⟩ := loop_of_cycle hc
  obtain ⟨r₀, i', rfl⟩ : ∃ r₀ i', i = r₀ :: i' := List.exists_cons_of_length_pos (by omega)
  have hW : (r₀ :: i').headD [] = r₀ := rfl
  have hr₀ : r₀.length = 2 * (r₀.length / 2) := hrow r₀ List.mem_cons_self
  have hw0' : 0 < r₀.length / 2 := hw0
  have hadj' := hadj.imp fun p q h => (graph_adj_iff _ p q).mp h
  refine ⟨c.support.dropLast, ⟨rfl, rfl, hH, by rw [hW]; omega, by rw [hW]; omega, ?_, hn, hd,
    hadj'⟩, ((List.forall₂_and_left _ _).mp (hadj'.imp fun p q h => ⟨⟨h.1, h.2.1⟩, h⟩)).1⟩
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun y hy _ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_range]
  rw [List.forall₂_iff_get]
  have hlen := hrow _ (List.getElem_mem hy)
  refine ⟨by rw [List.length_range, hlen, hW, ← hr₀], fun k hk _ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_range]
  rcases Nat.eq_zero_or_pos (r₀ :: i')[y][k] with h0 | hpos
  · exact Or.inl h0
  · have hk2 : k < 2 * (((r₀ :: i').headD []).length / 2) := by rw [← hlen]; exact hk
    have := hclue y hy k hk2 (by rwa [List.getD_eq_getElem _ _ hy, List.getD_eq_getElem _ _ hk])
    rw [List.getD_eq_getElem _ _ hy, List.getD_eq_getElem _ _ hk, ← hedges] at this
    exact Or.inr this.symm

/-! ### Reading points, corners and loop edges on raw payloads -/

-- The point `(x, y)` read from the raw pair `δ(x) ++ y`.
local notation "readPt " p:max => (decodeNat (firstFrame p), decodeNat (afterFrame p))

-- `decodeNat a + 1 = decodeNat b`.
private def succEq (a b : List Bool) : Bool :=
  decide (decodeNat a + decodeNat [true] = decodeNat b)

-- The parity, the half and the successor of a binary number, as raw payloads.
private def oddBit (a : List Bool) : Bool := (normalizeNat a).headD false

private def half (a : List Bool) : List Bool := (normalizeNat a).tail

private def succRaw (a : List Bool) : List Bool := encodeNat (decodeNat a + decodeNat [true])

private theorem succEq_iff (a b : List Bool) :
    succEq a b = true ↔ decodeNat a + 1 = decodeNat b := by
  simp only [succEq, decide_eq_true_eq]
  rfl

private theorem oddBit_eq (a : List Bool) : oddBit a = decide (decodeNat a % 2 = 1) := by
  rw [oddBit, normalizeNat_eq_encode_decode, Cslib.Complexity.Karp.SSVerify.headD_encodeNat]

private theorem decodeNat_half (a : List Bool) : decodeNat (half a) = decodeNat a / 2 := by
  rw [half, normalizeNat_eq_encode_decode, Cslib.Complexity.Karp.SSVerify.tail_encodeNat,
    decode_encodeNat]

private theorem decodeNat_succRaw (a : List Bool) : decodeNat (succRaw a) = decodeNat a + 1 := by
  rw [succRaw, decode_encodeNat]
  rfl

-- The three corners of triangle `k` of row `y`, from binary `y` and `k`, as raw points.
private def cornerA (y k : List Bool) : List Bool :=
  delimit (half k) ++ if oddBit y == oddBit k then y else succRaw y

private def cornerB (y k : List Bool) : List Bool :=
  delimit (succRaw (half k)) ++ if oddBit y == oddBit k then y else succRaw y

private def cornerC (y k : List Bool) : List Bool :=
  if oddBit y == oddBit k then delimit (if oddBit y then succRaw (half k) else half k) ++ succRaw y
  else delimit (if oddBit y then half k else succRaw (half k)) ++ y

private theorem sides_corners (y k : List Bool) :
    sides (decodeNat y) (decodeNat k) =
      [s(readPt (cornerA y k), readPt (cornerB y k)), s(readPt (cornerB y k), readPt (cornerC y k)),
        s(readPt (cornerA y k), readPt (cornerC y k))] := by
  rw [sides_eq]
  have hy := Nat.mod_two_eq_zero_or_one (decodeNat y)
  have hk := Nat.mod_two_eq_zero_or_one (decodeNat k)
  simp only [cornerA, cornerB, cornerC, oddBit_eq]
  rcases hy with hy | hy <;> rcases hk with hk | hk <;>
    simp [hy, hk, firstFrame_delimit, afterFrame_delimit, decodeNat_half, decodeNat_succRaw,
      Nat.add_mod]

-- Some step of the loop through the raw vertex list `V` joins the raw points `A` and `B`,
-- comparing decoded coordinates.
private def onLoop (A B V : List Bool) : Bool :=
  !all2 (fun c v w =>
      !(((decide (decodeNat (firstFrame v) = decodeNat (firstFrame (firstFrame c))) &&
          decide (decodeNat (afterFrame v) = decodeNat (afterFrame (firstFrame c)))) &&
        (decide (decodeNat (firstFrame w) = decodeNat (firstFrame (afterFrame c))) &&
          decide (decodeNat (afterFrame w) = decodeNat (afterFrame (afterFrame c))))) ||
      ((decide (decodeNat (firstFrame v) = decodeNat (firstFrame (afterFrame c))) &&
          decide (decodeNat (afterFrame v) = decodeNat (afterFrame (afterFrame c)))) &&
        (decide (decodeNat (firstFrame w) = decodeNat (firstFrame (firstFrame c))) &&
          decide (decodeNat (afterFrame w) = decodeNat (afterFrame (firstFrame c)))))))
    (delimit A ++ B) V (afterFrame V ++ delimit (firstFrame V))

private theorem decode_rot {α : Type} [BitstringEncoding α] {V : List Bool} {L : List α}
    (hV : bitDecode (α := List α) V = some L) (hL : L ≠ []) :
    bitDecode (α := List α) (afterFrame V ++ delimit (firstFrame V)) =
      some (L.tail ++ L.take 1) := by
  change (undelimitBlocks V).bind (List.mapM bitDecode) = some L at hV
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hV
  have hV' := blocks_decode_sound hb
  cases hf : List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => exact absurd rfl hL
  | @cons b a bs' L' hba hrest =>
    subst hV'
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [show (bs'.map delimit).flatten ++ delimit b = ((bs' ++ [b]).map delimit).flatten by simp,
      undelimitBlocks_flatten_delimit, Option.bind_some,
      List.mapM_eq_some_iff_forall₂.mpr (List.rel_append hrest (.cons hba .nil))]
    simp

private theorem onLoop_eq {A B V : List Bool} {L : List (ℕ × ℕ)}
    (hV : bitDecode V = some L) (hL : L ≠ []) :
    onLoop A B V = decide (s(readPt A, readPt B) ∈ loopEdges L) := by
  have hpt : ∀ (v q : List Bool) (a : ℕ × ℕ), bitDecode v = some a →
      (decide (decodeNat (firstFrame v) = decodeNat (firstFrame q)) &&
        decide (decodeNat (afterFrame v) = decodeNat (afterFrame q))) = decide (a = readPt q) := by
    intro v q a hv
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := a.1) (b := a.2) hv
    have e₁ : decodeNat (firstFrame v) = a.1 := Option.some.inj h₁
    have e₂ : decodeNat (afterFrame v) = a.2 := Option.some.inj h₂
    rw [Bool.eq_iff_iff, e₁, e₂]
    simp [Prod.ext_iff]
  have hlen : L.length = (L.tail ++ L.take 1).length := by
    cases L with
    | nil => exact absurd rfl hL
    | cons a L => simp
  have hz : loopEdges L = (L.zip (L.tail ++ L.take 1)).map fun p => s(p.1, p.2) := by
    rw [loopEdges, List.map_zip_eq_zipWith]
    rfl
  rw [onLoop, all2_decode hV (decode_rot hV hL) (Q := fun v w =>
      !(decide (v = readPt A) && decide (w = readPt B) ||
        decide (v = readPt B) && decide (w = readPt A)))
      fun x y a b hx hy => by
        have h₁ := fun q => hpt x q a hx
        have h₂ := fun q => hpt y q b hy
        simp only [h₁, h₂, firstFrame_delimit, afterFrame_delimit],
    hz, decide_eq_true hlen, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq, List.mem_map]
  simp only [Bool.not_or, Bool.not_and, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_false,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, not_and, not_or, Decidable.not_not,
    Prod.exists, Sym2.eq, Prod.mk.eta, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => by tauto

/-! ### The clue cells -/

-- One more than the number of true bits among `b₁`, `b₂` and `b₃`, in binary.
private def tally (b₁ b₂ b₃ : Bool) : List Bool :=
  if b₁ then (if b₂ then (if b₃ then encodeNat 4 else encodeNat 3)
      else (if b₃ then encodeNat 3 else encodeNat 2))
    else (if b₂ then (if b₃ then encodeNat 3 else encodeNat 2)
      else (if b₃ then encodeNat 2 else encodeNat 1))

private theorem decodeNat_tally (b₁ b₂ b₃ : Bool) :
    decodeNat (tally b₁ b₂ b₃) =
      (if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) + 1 := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [tally]

-- In the context `δ(y) ++ V`, the clue `c` of triangle `k` of row `y` is absent, or one more than
-- the number of sides of the triangle on the loop through `V`.
private def clueCell (ctx c k : List Bool) : Bool :=
  decide (decodeNat c = decodeNat []) || decide (decodeNat c = decodeNat (tally
    (onLoop (cornerA (firstFrame ctx) k) (cornerB (firstFrame ctx) k) (afterFrame ctx))
    (onLoop (cornerB (firstFrame ctx) k) (cornerC (firstFrame ctx) k) (afterFrame ctx))
    (onLoop (cornerA (firstFrame ctx) k) (cornerC (firstFrame ctx) k) (afterFrame ctx))))

private theorem clueCell_eq {y V c k : List Bool} {L : List (ℕ × ℕ)} (hV : bitDecode V = some L)
    (hL : L ≠ []) :
    clueCell (delimit y ++ V) c k = decide (decodeNat c = 0 ∨
      decodeNat c = (sides (decodeNat y) (decodeNat k)).countP (· ∈ loopEdges L) + 1) := by
  rw [Bool.eq_iff_iff, clueCell, firstFrame_delimit, afterFrame_delimit, onLoop_eq hV hL,
    onLoop_eq hV hL, onLoop_eq hV hL, decodeNat_tally, sides_corners]
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.countP_cons, List.countP_nil]
  constructor <;> rintro (h | h) <;> [exact Or.inl h; skip; exact Or.inl h; skip] <;>
    right <;> rw [h] <;> simp <;> omega

-- In the context `δ(K) ++ V`, every clue of the row `R` at row index `y` passes, the clue at
-- position `j` against triangle index `K[j]`.
private def clueRow (ctx R y : List Bool) : Bool :=
  all2 clueCell (delimit y ++ afterFrame ctx) R (firstFrame ctx)

private theorem clueRows_iff {x K V Y : List Bool} {i : TriangularSlitherLinkInstance}
    {Kl Yl : List ℕ} {L : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hK : bitDecode K = some Kl)
    (hY : bitDecode Y = some Yl) (hV : bitDecode V = some L) (hL : L ≠ []) :
    all2 clueRow (delimit K ++ V) x Y = true ↔ List.Forall₂ (fun row y => List.Forall₂ (fun c k =>
      c = 0 ∨ c = (sides y k).countP (· ∈ loopEdges L) + 1) row Kl) i Yl := by
  rw [all2_decode hx hY (Q := fun row y => decide (row.length = Kl.length) && (row.zip Kl).all
      fun p => decide (p.1 = 0 ∨ p.1 = (sides y p.2).countP (· ∈ loopEdges L) + 1))
    fun R y row yv hR hy => by
      rw [clueRow, firstFrame_delimit, afterFrame_delimit]
      refine all2_decode hR hK (Q := fun c k =>
        decide (c = 0 ∨ c = (sides yv k).countP (· ∈ loopEdges L) + 1)) fun c k cv kv hc hk => ?_
      rw [clueCell_eq hV hL, ← Option.some.inj hc, ← Option.some.inj hk, ← Option.some.inj hy]]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip,
    Prod.forall]

/-! ### Index lists, grid steps and distinct vertices on raw payloads -/

private theorem range'_of_succ : ∀ (l : List ℕ) (a M : ℕ),
    List.Forall₂ (fun a b => a + 1 = b) (a :: l) (l ++ [M]) →
      a :: l = List.range' a (M - a) ∧ a < M
  | [], a, M, h => by
    have h' : a + 1 = M := by simpa using h
    subst h'
    simp
  | b :: l, a, M, h => by
    rw [List.cons_append, List.forall₂_cons] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨hl, hlt⟩ := range'_of_succ l (a + 1) M h
    refine ⟨?_, by omega⟩
    rw [hl, show M - a = M - (a + 1) + 1 by omega, List.range'_succ]

private theorem forall₂_succ_range' : ∀ (n s : ℕ),
    List.Forall₂ (fun a b => a + 1 = b) (List.range' s n) (List.range' (s + 1) n)
  | 0, _ => by simp
  | n + 1, s => by
    rw [List.range'_succ, List.range'_succ]
    exact .cons rfl (forall₂_succ_range' n (s + 1))

-- The raw list `L` is `0, 1, …, m - 1` when it starts at `0` and each entry is one less than the
-- next, with `m` after the last.
private theorem countsUp_iff {L m : List Bool} {l : List ℕ} (hL : bitDecode L = some l) :
    (decodeNat (frameAt [] L) = decodeNat [] ∧
      all2 (fun _ a b => succEq a b) [] L (afterFrame L ++ delimit m) = true) ↔
      l = List.range (decodeNat m) ∧ 0 < decodeNat m := by
  have h00 : decodeNat [] = 0 := rfl
  rw [all2_decode hL (MinimumEquivalentDigraph.decode_tail_append hL m)
    (Q := fun a b => decide (a + 1 = b)) fun a b av bv ha hb => by
      rw [Bool.eq_iff_iff, succEq_iff, ← Option.some.inj ha, ← Option.some.inj hb,
        decide_eq_true_eq]]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]
  have hf : (l.length = (l.tail ++ [decodeNat m]).length ∧ ∀ a b,
      (a, b) ∈ l.zip (l.tail ++ [decodeNat m]) → a + 1 = b) ↔
      List.Forall₂ (fun a b => a + 1 = b) l (l.tail ++ [decodeNat m]) := by
    rw [List.forall₂_iff_zip]
  rw [hf]
  constructor
  · rintro ⟨h0, h⟩
    cases l with
    | nil => simp at h
    | cons a l =>
      have hj : decodeNat [] < (a :: l).length := by rw [h00]; simp
      have e := Option.some.inj (frameAt_decode hL hj)
      rw [e] at h0
      simp only [h00, List.getElem_cons_zero] at h0
      subst h0
      obtain ⟨hl, hlt⟩ := range'_of_succ l 0 _ h
      exact ⟨by rw [hl, List.range_eq_range', Nat.sub_zero], hlt⟩
  · rintro ⟨rfl, hpos⟩
    refine ⟨?_, ?_⟩
    · have hj : decodeNat [] < (List.range (decodeNat m)).length := by rw [h00]; simpa using hpos
      have e := Option.some.inj (frameAt_decode hL hj)
      rw [e]
      simp
    · obtain ⟨M, hM⟩ : ∃ M, decodeNat m = M + 1 := ⟨decodeNat m - 1, by omega⟩
      have e₁ : (List.range (M + 1)).tail ++ [M + 1] = List.range' 1 (M + 1) := by
        rw [List.range_eq_range', List.range'_succ, List.tail_cons,
          show List.range' 1 (M + 1) = List.range' 1 M ++ [1 + 1 * M] from List.range'_concat]
        simp [Nat.add_comm]
      rw [hM, e₁, List.range_eq_range']
      exact forall₂_succ_range' (M + 1) 0

-- The raw point `q` is the grid neighbour of `p` to its right on the same line or on the next.
private def rightOf (p q : List Bool) : Bool :=
  (decide (decodeNat (afterFrame q) = decodeNat (afterFrame p)) &&
      succEq (firstFrame p) (firstFrame q)) ||
    (succEq (afterFrame p) (afterFrame q) &&
      (decide (decodeNat (firstFrame q) = decodeNat (firstFrame p)) ||
        if oddBit (afterFrame p) then succEq (firstFrame p) (firstFrame q)
        else succEq (firstFrame q) (firstFrame p)))

-- The raw points `p` and `q` lie in the rectangle whose half-width `w` and height `h` form the
-- context `δ(w) ++ h`, and are adjacent in its grid.
private def gridStep (ctx p q : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame ctx) < decodeNat (firstFrame p)) ||
      decide (decodeNat (afterFrame ctx) < decodeNat (afterFrame p)) ||
      decide (decodeNat (firstFrame ctx) < decodeNat (firstFrame q)) ||
      decide (decodeNat (afterFrame ctx) < decodeNat (afterFrame q))) &&
    (rightOf p q || rightOf q p)

private theorem gridStep_iff (w h p q : List Bool) :
    gridStep (delimit w ++ h) p q = true ↔
      GridAdj (decodeNat w) (decodeNat h) (readPt p) (readPt q) := by
  have hp := Nat.mod_two_eq_zero_or_one (decodeNat (afterFrame p))
  have hq := Nat.mod_two_eq_zero_or_one (decodeNat (afterFrame q))
  simp only [gridStep, rightOf, GridAdj, firstFrame_delimit, afterFrame_delimit, oddBit_eq]
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hp, hq, succEq_iff] <;> omega

-- With both coordinates of every raw point of `V` in canonical binary, distinct raw points are
-- distinct points.
private theorem nodup_of_canon {V : List Bool} {L : List (ℕ × ℕ)} (hV : bitDecode V = some L)
    (hc : allF (fun _ p => decide (normalizeNat (firstFrame p) = firstFrame p) &&
      decide (normalizeNat (afterFrame p) = afterFrame p)) [] V = true)
    (hn : FrameCount.countCheck false V [true, true] = true) : L.Nodup := by
  change (undelimitBlocks V).bind (List.mapM bitDecode) = some L at hV
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hV
  have key : ∀ b (a : ℕ × ℕ), bitDecode b = some a →
      (decide (normalizeNat (firstFrame b) = firstFrame b) &&
        decide (normalizeNat (afterFrame b) = afterFrame b)) = true → b = bitEncode a := by
    intro b a hba hcb
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hba
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      decide_eq_true_eq] at hcb
    have e₁ : decodeNat p = a.1 := Option.some.inj hp
    have e₂ : decodeNat r = a.2 := Option.some.inj hr
    change delimit p ++ r = delimit (encodeNat a.1) ++ encodeNat a.2
    rw [← e₁, ← e₂, ← normalizeNat_eq_encode_decode, ← normalizeNat_eq_encode_decode, hcb.1,
      hcb.2]
  rw [allF, hb, List.all_eq_true] at hc
  have henc : bs = L.map bitEncode := by
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    clear hm hb hn hV
    induction hf with
    | nil => rfl
    | @cons b a bs L hba _ ih =>
      rw [List.map_cons, ← key b a hba (hc b List.mem_cons_self),
        ih fun b' hb' => hc b' (List.mem_cons_of_mem _ hb')]
  have hnd : bs.Nodup := by
    rw [FrameCount.countCheck, hb, List.all_eq_true] at hn
    rw [List.nodup_iff_count_le_one]
    intro s
    by_cases hs : s ∈ bs
    · have := hn s hs
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · rw [List.count_eq_zero_of_not_mem hs]
      omega
  rw [henc] at hnd
  exact hnd.of_map _

private theorem canon_of_nodup {L : List (ℕ × ℕ)} (hL : L.Nodup) :
    allF (fun _ p => decide (normalizeNat (firstFrame p) = firstFrame p) &&
      decide (normalizeNat (afterFrame p) = afterFrame p)) [] (bitEncode L) = true ∧
      FrameCount.countCheck false (bitEncode L) [true, true] = true := by
  have hb : undelimitBlocks (bitEncode L) = some (L.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  have hinj : Function.Injective (bitEncode (α := ℕ × ℕ)) := fun a b h =>
    Option.some.inj (by rw [← bitDecode_bitEncode a, h, bitDecode_bitEncode])
  have hnd := hL.map hinj
  refine ⟨?_, ?_⟩
  · rw [allF, hb, List.all_eq_true]
    intro s hs
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
    change (decide (normalizeNat (firstFrame (delimit (encodeNat a.1) ++ encodeNat a.2)) =
      firstFrame (delimit (encodeNat a.1) ++ encodeNat a.2)) &&
        decide (normalizeNat (afterFrame (delimit (encodeNat a.1) ++ encodeNat a.2)) =
          afterFrame (delimit (encodeNat a.1) ++ encodeNat a.2))) = true
    simp [firstFrame_delimit, afterFrame_delimit]
  · rw [FrameCount.countCheck, hb, List.all_eq_true]
    intro s _
    have := List.nodup_iff_count_le_one.mp hnd s
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

private theorem gridSteps_iff {w h V : List Bool} {L : List (ℕ × ℕ)} (hV : bitDecode V = some L)
    (hL : L ≠ []) :
    all2 gridStep (delimit w ++ h) V (afterFrame V ++ delimit (firstFrame V)) = true ↔
      List.Forall₂ (GridAdj (decodeNat w) (decodeNat h)) L (L.tail ++ L.take 1) := by
  classical
  have hread : ∀ {p : List Bool} {a : ℕ × ℕ}, bitDecode p = some a → readPt p = a := fun hp => by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)
  rw [all2_decode hV (decode_rot hV hL)
    (Q := fun p q => decide (GridAdj (decodeNat w) (decodeNat h) p q)) fun p q a b hp hq => by
      rw [Bool.eq_iff_iff, gridStep_iff, decide_eq_true_eq, hread hp, hread hq]]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip,
    Prod.forall]

/-! ### The verifier -/

-- The check on the raw instance `x` and the raw certificate `c = δ(H) δ(W2) δ(Y) δ(K) V`: the
-- certificate lists the vertices of the cycle in order, with the row count, the number of
-- triangles per row and the row and triangle indices that the check pairs with the clue grid.
private def checkRaw (x c : List Bool) : Bool :=
  let H := firstFrame c
  let c₁ := afterFrame c
  let W := firstFrame c₁
  let c₂ := afterFrame c₁
  let Y := firstFrame c₂
  let c₃ := afterFrame c₂
  let K := firstFrame c₃
  let V := afterFrame c₃
  (decide (decodeNat (frameAt [] Y) = decodeNat []) &&
      all2 (fun _ a b => succEq a b) [] Y (afterFrame Y ++ delimit H)) &&
    (decide (decodeNat (frameAt [] K) = decodeNat []) &&
      all2 (fun _ a b => succEq a b) [] K (afterFrame K ++ delimit W)) &&
    decide (decodeNat [true] < decodeNat H) && decide (decodeNat [true] < decodeNat W) &&
    !oddBit W && all2 clueRow (delimit K ++ V) x Y && frameLt (encodeNat 2) V &&
    allF (fun _ p => decide (normalizeNat (firstFrame p) = firstFrame p) &&
      decide (normalizeNat (afterFrame p) = afterFrame p)) [] V &&
    FrameCount.countCheck false V [true, true] &&
    all2 gridStep (delimit (half W) ++ H) V (afterFrame V ++ delimit (firstFrame V))

private theorem checkRaw_sound {x c : List Bool} {i : TriangularSlitherLinkInstance} {H W2 : ℕ}
    {Y K : List ℕ} {V : List (ℕ × ℕ)} (hx : bitDecode x = some i)
    (hc : bitDecode c = some (H, W2, Y, K, V)) (h : checkRaw x c = true) :
    Passes i H W2 Y K V := by
  obtain ⟨hH, hc₁⟩ := decode_pair_fields hc
  obtain ⟨hW, hc₂⟩ := decode_pair_fields hc₁
  obtain ⟨hY, hc₃⟩ := decode_pair_fields hc₂
  obtain ⟨hK, hV⟩ := decode_pair_fields hc₃
  have eH : decodeNat (firstFrame c) = H := Option.some.inj hH
  have eW : decodeNat (firstFrame (afterFrame c)) = W2 := Option.some.inj hW
  simp only [checkRaw, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hy, hk⟩, hH1⟩, hW1⟩, hodd⟩, hrows⟩, hlen⟩, hcan⟩, hcnt⟩, hadj⟩ := h
  rw [frameLt_decode hV, decide_eq_true_eq, decode_encodeNat] at hlen
  have hVne : V ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [oddBit_eq, decide_eq_false_iff_not, eW] at hodd
  have hYr := ((countsUp_iff hY).mp hy).1
  have hKr := ((countsUp_iff hK).mp hk).1
  rw [eH] at hYr
  rw [eW] at hKr
  subst hYr hKr
  refine ⟨rfl, rfl, by rw [← eH]; exact hH1, by rw [← eW]; exact hW1, by omega,
    (clueRows_iff hx hK hY hV hVne).mp hrows, hlen, nodup_of_canon hV hcan hcnt, ?_⟩
  have h' := (gridSteps_iff hV hVne).mp hadj
  rwa [decodeNat_half, eW, eH] at h'

private theorem checkRaw_complete {x : List Bool} {i : TriangularSlitherLinkInstance} {H W2 : ℕ}
    {Y K : List ℕ} {V : List (ℕ × ℕ)} (hx : bitDecode x = some i) (h : Passes i H W2 Y K V) :
    checkRaw x (bitEncode (H, W2, Y, K, V)) = true := by
  obtain ⟨hYr, hKr, hH1, hW1, hev, hrows, hlen, hnd, hadj⟩ := h
  have hVne : V ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hc : bitEncode (H, W2, Y, K, V) = delimit (encodeNat H) ++ (delimit (encodeNat W2) ++
      (delimit (bitEncode Y) ++ (delimit (bitEncode K) ++ bitEncode V))) := rfl
  obtain ⟨hcan, hcnt⟩ := canon_of_nodup hnd
  rw [hc]
  simp only [checkRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨(countsUp_iff (bitDecode_bitEncode Y)).mpr ?_,
    (countsUp_iff (bitDecode_bitEncode K)).mpr ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    (clueRows_iff hx (bitDecode_bitEncode K) (bitDecode_bitEncode Y) (bitDecode_bitEncode V)
      hVne).mpr hrows⟩, ?_⟩, hcan⟩, hcnt⟩, (gridSteps_iff (bitDecode_bitEncode V) hVne).mpr ?_⟩
  · rw [decode_encodeNat]
    exact ⟨hYr, by omega⟩
  · rw [decode_encodeNat]
    exact ⟨hKr, by omega⟩
  · rw [decode_encodeNat]
    exact hH1
  · rw [decode_encodeNat]
    exact hW1
  · rw [oddBit_eq, decide_eq_false_iff_not, decode_encodeNat]
    omega
  · rw [frameLt_decode (bitDecode_bitEncode V), decide_eq_true_eq, decode_encodeNat]
    exact hlen
  · rwa [decodeNat_half, decode_encodeNat, decode_encodeNat]

/-! ### Polynomial time -/

section Poly

variable {a b y k A B V : List Bool → List Bool}

private theorem polyOddBit (ha : IsPolyTime a) : IsPolyTime fun s => oddBit (a s) :=
  polyHead (ha.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)

private theorem polyHalf (ha : IsPolyTime a) : IsPolyTime fun s => half (a s) :=
  (ha.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyTail

private theorem polySuccRaw (ha : IsPolyTime a) : IsPolyTime fun s => succRaw (a s) :=
  polyEncodeAdd ha (polyConst [true])

private theorem polyCorners (hy : IsPolyTime y) (hk : IsPolyTime k) :
    IsPolyTime (fun s => cornerA (y s) (k s)) ∧ IsPolyTime (fun s => cornerB (y s) (k s)) ∧
      IsPolyTime (fun s => cornerC (y s) (k s)) := by
  have hd := combine (· == ·) (polyOddBit hy) (polyOddBit hk)
  have hr := polyIte hd hy (polySuccRaw hy)
  have hq := polyHalf hk
  refine ⟨polyPack hq hr, polyPack (polySuccRaw hq) hr, polyIte hd ?_ ?_⟩
  · exact polyPack (polyIte (polyOddBit hy) (polySuccRaw hq) hq) (polySuccRaw hy)
  · exact polyPack (polyIte (polyOddBit hy) hq (polySuccRaw hq)) hy

private theorem polyOnLoop (hA : IsPolyTime A) (hB : IsPolyTime B) (hV : IsPolyTime V) :
    IsPolyTime fun s => onLoop (A s) (B s) (V s) := by
  have hc := polyFirstFrame
  have hv := polyAfterFrame.comp polyFirstFrame
  have hw := polyAfterFrame.comp polyAfterFrame
  have heq : ∀ {p q : List Bool → List Bool}, IsPolyTime p → IsPolyTime q →
      IsPolyTime fun s => decide (decodeNat (firstFrame (p s)) = decodeNat (firstFrame (q s))) &&
        decide (decodeNat (afterFrame (p s)) = decodeNat (afterFrame (q s))) := fun hp hq =>
    combine Bool.and (polyNatEq (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
      (polyNatEq (hp.comp polyAfterFrame) (hq.comp polyAfterFrame))
  have hP := polyNotB (combine Bool.or
    (combine Bool.and (heq hv (hc.comp polyFirstFrame)) (heq hw (hc.comp polyAfterFrame)))
    (combine Bool.and (heq hv (hc.comp polyAfterFrame)) (heq hw (hc.comp polyFirstFrame))))
  exact polyNotB (polyAll2 hP (polyPack hA hB) hV
    (polyAppend (hV.comp polyAfterFrame) ((hV.comp polyFirstFrame).comp polyDelimit)))

private theorem polyTally {g₁ g₂ g₃ : List Bool → Bool} (h₁ : IsPolyTime g₁)
    (h₂ : IsPolyTime g₂) (h₃ : IsPolyTime g₃) : IsPolyTime fun s => tally (g₁ s) (g₂ s) (g₃ s) :=
  polyIte h₁ (polyIte h₂ (polyIte h₃ (polyConst _) (polyConst _))
      (polyIte h₃ (polyConst _) (polyConst _)))
    (polyIte h₂ (polyIte h₃ (polyConst _) (polyConst _))
      (polyIte h₃ (polyConst _) (polyConst _)))

private theorem polyClueCell :
    IsPolyTime fun s => clueCell (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hy := polyFirstFrame.comp polyFirstFrame
  have hV := polyFirstFrame.comp polyAfterFrame
  have hc := polyAfterFrame.comp polyFirstFrame
  have hk := polyAfterFrame.comp polyAfterFrame
  obtain ⟨hA, hB, hC⟩ := polyCorners hy hk
  exact combine Bool.or (polyNatEq hc (polyConst []))
    (polyNatEq hc (polyTally (polyOnLoop hA hB hV) (polyOnLoop hB hC hV) (polyOnLoop hA hC hV)))

private theorem polyClueRow :
    IsPolyTime fun s => clueRow (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
  polyAll2 polyClueCell (polyPack (polyAfterFrame.comp polyAfterFrame)
      (polyFirstFrame.comp polyAfterFrame)) (polyAfterFrame.comp polyFirstFrame)
    (polyFirstFrame.comp polyFirstFrame)

private theorem polyRightOf (hp : IsPolyTime a) (hq : IsPolyTime b) :
    IsPolyTime fun s => rightOf (a s) (b s) := by
  have hs : ∀ {u v : List Bool → List Bool}, IsPolyTime u → IsPolyTime v →
      IsPolyTime fun s => succEq (u s) (v s) := fun hu hv =>
    MaximumWeightConnectedSubgraph.polyNatAdd hu (polyConst [true]) hv
  have hp₁ := hp.comp polyFirstFrame
  have hp₂ := hp.comp polyAfterFrame
  have hq₁ := hq.comp polyFirstFrame
  have hq₂ := hq.comp polyAfterFrame
  exact combine Bool.or (combine Bool.and (polyNatEq hq₂ hp₂) (hs hp₁ hq₁))
    (combine Bool.and (hs hp₂ hq₂) (combine Bool.or (polyNatEq hq₁ hp₁)
      (polyIteB (polyOddBit hp₂) (hs hp₁ hq₁) (hs hq₁ hp₁))))

private theorem polyGridStep :
    IsPolyTime fun s => gridStep (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hc := polyFirstFrame
  have hp := polyAfterFrame.comp polyFirstFrame
  have hq := polyAfterFrame.comp polyAfterFrame
  have hw := hc.comp polyFirstFrame
  have hh := hc.comp polyAfterFrame
  exact combine Bool.and (polyNotB (combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatLt hw (hp.comp polyFirstFrame)) (polyNatLt hh (hp.comp polyAfterFrame)))
      (polyNatLt hw (hq.comp polyFirstFrame))) (polyNatLt hh (hq.comp polyAfterFrame))))
    (combine Bool.or (polyRightOf hp hq) (polyRightOf hq hp))

end Poly

private theorem polyCheckRaw {x c : List Bool → List Bool} (hx : IsPolyTime x)
    (hc : IsPolyTime c) : IsPolyTime fun s => checkRaw (x s) (c s) := by
  have hH := hc.comp polyFirstFrame
  have hc₁ := hc.comp polyAfterFrame
  have hW := hc₁.comp polyFirstFrame
  have hc₂ := hc₁.comp polyAfterFrame
  have hY := hc₂.comp polyFirstFrame
  have hc₃ := hc₂.comp polyAfterFrame
  have hK := hc₃.comp polyFirstFrame
  have hV := hc₃.comp polyAfterFrame
  have hrange : ∀ {L m : List Bool → List Bool}, IsPolyTime L → IsPolyTime m →
      IsPolyTime fun s => decide (decodeNat (frameAt [] (L s)) = decodeNat []) &&
        all2 (fun _ a b => succEq a b) [] (L s) (afterFrame (L s) ++ delimit (m s)) :=
    fun hL hm => combine Bool.and (polyNatEq (polyFrameAt (polyConst []) hL) (polyConst []))
      (polyAll2 (MaximumWeightConnectedSubgraph.polyNatAdd (polyAfterFrame.comp polyFirstFrame)
        (polyConst [true]) (polyAfterFrame.comp polyAfterFrame))
        (polyConst []) hL (polyAppend (hL.comp polyAfterFrame) (hm.comp polyDelimit)))
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hp₁ := polyAfterFrame.comp polyFirstFrame
  have hp₂ := polyAfterFrame.comp polyAfterFrame
  have hcanon := polyAllF (P := fun _ p => decide (normalizeNat (firstFrame p) = firstFrame p) &&
      decide (normalizeNat (afterFrame p) = afterFrame p))
    (combine Bool.and ((polyPair (hp₁.comp hn) hp₁).comp polyListEq)
      ((polyPair (hp₂.comp hn) hp₂).comp polyListEq)) (polyConst []) hV
  have hrot := polyAppend (hV.comp polyAfterFrame) ((hV.comp polyFirstFrame).comp polyDelimit)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (hrange hY hH) (hrange hK hW)) (polyNatLt (polyConst [true]) hH))
      (polyNatLt (polyConst [true]) hW)) (polyNotB (polyOddBit hW)))
      (polyAll2 polyClueRow (polyPack hK hV) hx hY)) (polyFrameLt (polyConst (encodeNat 2)) hV))
      hcanon)
      ((polyPair hV (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)))
    (polyAll2 polyGridStep (polyPack (polyHalf hW) hH) hV hrot)

-- The verifier: both components decode, and the raw check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TriangularSlitherLinkInstance) q.1).isSome &&
    (bitDecode (α := ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) q.2).isSome && checkRaw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hc := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hC : PolyDecodable (ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hl (polyDecodable_prod hl
      (polyDecodable_list (polyDecodable_prod hn hn)))))
  refine polyFromRaw (combine Bool.and (combine Bool.and (polyDecodable_list hl _ hx) (hC _ hc))
    (polyCheckRaw hx hc)) fun ⟨x, c⟩ => ?_
  have he : bitEncode (x, c) = delimit (bitEncode x) ++ bitEncode c := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### NP membership -/

private theorem exists_short_certificate {x : List Bool} {i : TriangularSlitherLinkInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : TriangularSlitherLinkFeasible i) :
    ∃ V : List (ℕ × ℕ), Passes i i.length (i.headD []).length (List.range i.length)
        (List.range (i.headD []).length) V ∧
      (bitEncode (i.length, (i.headD []).length, List.range i.length,
        List.range (i.headD []).length, V)).length ≤ 20 * (x.length + 1) ^ 3 := by
  obtain ⟨V, hp, hbox⟩ := passes_complete hw hf
  refine ⟨V, hp, ?_⟩
  have hnd : V.Nodup := hp.2.2.2.2.2.2.2.1
  have hH : i.length ≤ x.length := decoded_list_length_le hx
  have hW : (i.headD []).length ≤ x.length := by
    have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
    cases i with
    | nil => simp
    | cons r i' => simp only [List.headD_cons, List.map_cons, List.sum_cons] at hs ⊢; omega
  set n := x.length
  have hVlen : V.length ≤ (n + 1) * (n + 1) := by
    have hsub : V.toFinset ⊆ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
      intro q hq
      obtain ⟨h₁, h₂⟩ := hbox q (List.mem_toFinset.mp hq)
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    have h := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, Finset.card_product, Finset.card_range] at h
  have hsize : ∀ m : ℕ, m ≤ n → (encodeNat m).length ≤ n := fun m hm => by
    rw [BinaryNatEncoding.length_encodeNat]
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans hm
  have hpt : ∀ q ∈ V, (bitEncode q).length ≤ 3 * n + 1 := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := hbox q hq
    change (delimit (encodeNat q.1) ++ encodeNat q.2).length ≤ _
    rw [List.length_append, length_delimit]
    have := hsize q.1 (by omega)
    have := hsize q.2 (by omega)
    omega
  have hEV := (MaximumWeightConnectedSubgraph.length_encode_list_le _ V hpt).trans
    (Nat.mul_le_mul_right _ hVlen)
  have hEY := bounded_nat_list_encode_length_le (List.range i.length) i.length (by simp)
    (by simp)
  have hEK := bounded_nat_list_encode_length_le (List.range (i.headD []).length)
    (i.headD []).length (by simp) (by simp)
  have hY' : i.length * (2 * i.length + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul hH (by omega)
  have hK' : (i.headD []).length * (2 * (i.headD []).length + 1) ≤ n * (2 * n + 1) :=
    Nat.mul_le_mul hW (by omega)
  have h₁ := hsize _ hH
  have h₂ := hsize _ hW
  change (delimit (encodeNat i.length) ++ (delimit (encodeNat (i.headD []).length) ++
    (delimit (bitEncode (List.range i.length)) ++
      (delimit (bitEncode (List.range (i.headD []).length)) ++ bitEncode V)))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.zero_le n]

/-- **TRIANGULAR SLITHER LINK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem triangularSlitherLink_mem_NP :
    triangularSlitherLinkDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  rw [triangularSlitherLinkDec_eq_true_iff]
  constructor
  · rintro ⟨i, hx, hw, hf⟩
    obtain ⟨V, hp, hl⟩ := exists_short_certificate hx hw hf
    refine ⟨bitEncode (i.length, (i.headD []).length, List.range i.length,
      List.range (i.headD []).length, V), by simpa using hl, ?_⟩
    simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
    exact checkRaw_complete hx hp
  · rintro ⟨c, -, hv⟩
    simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at hv
    obtain ⟨⟨⟨i, hx⟩, ⟨⟨H, W2, Y, K, V⟩, hc⟩⟩, hck⟩ := hv
    exact ⟨i, hx, passes_sound (checkRaw_sound hx hc hck)⟩

end MetaMathlibExt.Complexity.NPComplete.TriangularSlitherLink
