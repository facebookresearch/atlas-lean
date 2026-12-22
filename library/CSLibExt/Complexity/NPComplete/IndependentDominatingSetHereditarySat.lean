/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySatDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Reduction to independent domination on hereditary sat graphs

Use dense SAT so a clause never mentions both signs of one variable. The literal pairs form
a matching and the clauses form a clique. Even if a clause vertex is selected, it cannot dominate
both ends of any pair. A budget of one vertex per pair therefore forces the solution to consist
entirely of literals. An extra unused variable keeps the budget positive even on empty input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.DenseSAT
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)
open IndependentDominatingSet
  (Graph IndependentDominatingSetInstance IndependentDominatingSetFeasible)

private abbrev Bits := List Bool

/-! ### Accessing dense clauses by vertex number -/

private def vars (w : Bits) := w.length + 1
private def size (w : Bits) := 2 * vars w + (decodeCNF w).length
private def sign (u : ℕ) := decide (2 * (u / 2) < u)

private def frames (xs : List Bits) := (xs.map delimit).flatten
private def row (c : Clause) := frames (c.map Option.toList)
private def quote (p : Bits) := p.flatMap fun b => [true, b]

-- Reframe the two-bit tokens, closing even an unfinished final row. That row is not counted.
private def token : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, quote (delimit []))
  | some true, b => (none, quote (delimit [!b]))

private def table := scan token (fun _ => [false]) none

private theorem table_aux (w : Bits) (c : Clause) :
    ∃ t, quote (row c.reverse) ++ table w = frames ((decodeAux w c).map row ++ [t]) := by
  have finish (d : Clause) : quote (row d) ++ [false] = delimit (row d) := by
    simpa [quote, delimit] using (delimit_append (row d) []).symm
  have push (a : Option Bool) (d : Clause) :
      quote (row (a :: d).reverse) = quote (row d.reverse) ++ quote (delimit a.toList) := by
    simp [quote, row, frames]
  induction w, c using decodeAux.induct with
  | case1 r c ih =>
    obtain ⟨t, ht⟩ := ih
    change ∃ t, quote (row c.reverse) ++ ([false] ++ table r) = _
    have he : table r = frames ((decodeAux r []).map row ++ [t]) := ht
    refine ⟨t, ?_⟩
    rw [← List.append_assoc, finish, he, decodeAux]
    rfl
  | case2 r c ih =>
    obtain ⟨t, ht⟩ := ih
    rw [push, List.append_assoc] at ht
    exact ⟨t, ht⟩
  | case3 b r c ih =>
    obtain ⟨t, ht⟩ := ih
    rw [push, List.append_assoc] at ht
    exact ⟨t, ht⟩
  | case4 w c h₁ h₂ h₃ =>
    refine ⟨row c.reverse, ?_⟩
    cases w with
    | nil => simpa [table, scan, frames, decodeAux] using finish c.reverse
    | cons b w =>
      cases w with
      | nil => cases b <;> simpa [table, scan, token, frames, decodeAux] using finish c.reverse
      | cons b' w => cases b <;> cases b' <;> grind

private theorem table_eq (w : Bits) :
    ∃ t, table w = frames ((decodeCNF w).map row ++ [t]) := table_aux w []

private def slot (w : Bits) (u v : ℕ) :=
  frameAt (encodeNat (u / 2)) (frameAt (encodeNat v)
    (List.replicate (2 * vars w) false ++ table w))

private def hit (w : Bits) (u v : ℕ) :=
  !(slot w u v).isEmpty && ((slot w u v).headD false == sign u)

private theorem hit_iff (w : Bits) (u j : ℕ) (hj : j < (decodeCNF w).length) :
    hit w u (2 * vars w + j) ↔ (decodeCNF w)[j][u / 2]? = some (some (sign u)) := by
  obtain ⟨t, ht⟩ := table_eq w
  have pad (k : ℕ) (xs : List Bits) :
      List.replicate k false ++ frames xs = frames (List.replicate k [] ++ xs) := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.replicate_succ, List.cons_append, ih]; rfl
  have atFrame (l : List Bits) (k : ℕ) : frameAt (encodeNat k) (frames l) = l[k]?.getD [] := by
    simp [frameAt, frames, undelimitBlocks_flatten_delimit, decode_encodeNat,
      List.getD_eq_getElem?_getD]
  have hs : slot w u (2 * vars w + j) =
      (((decodeCNF w)[j][u / 2]?).map Option.toList).getD [] := by
    rw [slot, ht, pad, atFrame, List.getElem?_append_right (by simp)]
    rw [List.length_replicate, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hj), List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, row, atFrame,
      List.getElem?_map]
  rw [hit, hs]
  cases (decodeCNF w)[j][u / 2]? with
  | none => simp
  | some a => cases a <;> simp

/-! ### Emitting the canonical graph encoding -/

private def edge (w : Bits) (u v : ℕ) : Bool :=
  decide (u < v) && (if v < 2 * vars w then decide (u / 2 = v / 2)
    else decide (2 * vars w ≤ u) || hit w u v)

private def edges (w : Bits) :=
  ((List.range (size w)) ×ˢ (List.range (size w))).filter fun e => edge w e.1 e.2

private def target (w : Bits) : IndependentDominatingSetInstance := (size w, edges w, vars w)

private def Unary (n : Bits → ℕ) := IsPolyTime (fun w => List.replicate (n w) false)

private theorem unary_length {x : Bits → Bits} (h : IsPolyTime x) :
    Unary (fun s => (x s).length) := by
  simpa [Unary, Function.comp_def] using h.comp (polySize Polynomial.X)

private theorem Unary.add {n m : Bits → ℕ} (hn : Unary n) (hm : Unary m) :
    Unary (fun s => n s + m s) := by
  simp only [Unary, List.replicate_add]
  exact polyAppend hn hm

private theorem Unary.twice {n : Bits → ℕ} (hn : Unary n) : Unary (fun s => 2 * n s) := by
  simpa only [two_mul] using hn.add hn

private theorem Unary.binary {n : Bits → ℕ} (hn : Unary n) :
    IsPolyTime (fun s => encodeNat (n s)) := by
  have h := IsPolyTime.comp hn CardinalitySubsetSum.polyFramedLength
  have he (x : Bits) : firstFrame (delimit x) = x := by simpa using firstFrame_delimit x []
  simpa [Function.comp_def, he] using h.comp polyFirstFrame

private theorem Unary.lt {n m : Bits → ℕ} (hn : Unary n) (hm : Unary m) :
    IsPolyTime (fun s => decide (n s < m s)) := by
  simpa only [decode_encodeNat] using polyNatLt hn.binary hm.binary

private theorem Unary.half {n : Bits → ℕ} (hn : Unary n) : Unary (fun s => n s / 2) := by
  let step (q _ : Bool) := (!q, if q then [false] else [])
  have he (k : ℕ) : scan step (fun _ => []) false (List.replicate k false) =
      List.replicate (k / 2) false := by
    induction k using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more k ih _ =>
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, List.replicate_succ]
      exact congrArg (false :: ·) ih
  simpa only [Unary, Function.comp_def, he] using
    IsPolyTime.comp hn (polyScan step (fun _ => []) false)

private theorem unary_vars {x : Bits → Bits} (hx : IsPolyTime x) : Unary (fun s => vars (x s)) :=
  (unary_length hx).add (m := fun _ => 1) (polyConst [false])

private theorem unary_size {x : Bits → Bits} (hx : IsPolyTime x) : Unary (fun s => size (x s)) := by
  have count (w : Bits) : (frameMarks (table w)).tail.length = (decodeCNF w).length := by
    obtain ⟨t, ht⟩ := table_eq w
    rw [ht, frames, frameMarks_frames]
    simp
  have h : IsPolyTime table := polyScan _ _ _
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  apply (unary_vars hx).twice.add
  simpa only [Function.comp_def, count] using unary_length (((hx.comp h).comp hm).comp polyTail)

private theorem edge_poly {x : Bits → Bits} {u v : Bits → ℕ} (hx : IsPolyTime x)
    (hu : Unary u) (hv : Unary v) : IsPolyTime (fun s => edge (x s) (u s) (v s)) := by
  have hn := (unary_vars hx).twice
  have ht : IsPolyTime table := polyScan _ _ _
  have hs : IsPolyTime (fun s => slot (x s) (u s) (v s)) :=
    polyFrameAt hu.half.binary (polyFrameAt hv.binary (polyAppend hn (hx.comp ht)))
  have hh : IsPolyTime (fun s => hit (x s) (u s) (v s)) :=
    IsPolyTime.combine Bool.and (polyNotB (hs.comp polyIsEmpty))
      (IsPolyTime.combine (· == ·) (polyHead hs) (hu.half.twice.lt hu))
  have he := polyNatEq hu.half.binary hv.half.binary
  simp only [decode_encodeNat] at he
  have hge : IsPolyTime (fun s => decide (2 * vars (x s) ≤ u s)) := by
    convert polyNotB (hu.lt hn) using 2 with s
    rw [Bool.eq_iff_iff]
    simp
  simpa only [edge, decide_eq_true_eq] using IsPolyTime.combine Bool.and (hu.lt hv)
    (polyIteB (hv.lt hn) he (IsPolyTime.combine Bool.or hge hh))

private theorem encode_edges (w : Bits) : bitEncode (edges w) =
    (List.range (size w)).flatMap fun u => (List.range (size w)).flatMap fun v =>
      if edge w u v then delimit (delimit (encodeNat u) ++ encodeNat v) else [] := by
  have he (l : List (ℕ × ℕ)) : bitEncode (l.filter fun e => edge w e.1 e.2) =
      l.flatMap fun e => if edge w e.1 e.2 then delimit (bitEncode e) else [] := by
    induction l with
    | nil => rfl
    | cons e es ih =>
      cases h : edge w e.1 e.2 <;> simp only [List.filter_cons, h, Bool.false_eq_true, ite_false,
        ite_true, List.flatMap_cons, List.nil_append, ih]
      change delimit (bitEncode e) ++ bitEncode (es.filter fun p => edge w p.1 p.2) = _
      rw [ih]
  rw [edges, he]
  change List.flatMap _ (List.product _ _) = _
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]
  rfl

private theorem target_poly : IsPolyTime (fun w => bitEncode (target w)) := by
  have hid : IsPolyTime (fun w : Bits => w) := polyDecode polyEncode
  have he : IsPolyTime (fun w => bitEncode (edges w)) := by
    simp only [encode_edges]
    apply polyFlatMapRange (unary_size hid)
    apply polyFlatMapRange (unary_size polyAfterFrame)
    have hu := unary_length (polyAfterFrame.comp polyFirstFrame)
    have hv := unary_length polyFirstFrame
    exact polyIte (edge_poly (polyAfterFrame.comp polyAfterFrame) hu hv)
      ((polyPack hu.binary hv.binary).comp polyDelimit) (polyConst [])
  exact polyPack (unary_size hid).binary (polyPack he (unary_vars hid).binary)

/-! ### The clause clique and the literal matching -/

private abbrev Vertex (w : Bits) := Fin (size w)
private abbrev graph (w : Bits) : SimpleGraph (Vertex w) := Graph (target w)

variable {w : Bits} {u v : Vertex w}

private theorem adj_iff : (graph w).Adj u v ↔ edge w u v ∨ edge w v u := by
  change (Cslib.Complexity.Karp.edgeGraph (size w) (edges w)).Adj u v ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp only [edges, List.mem_filter, List.mem_product, List.mem_range, Fin.isLt,
    true_and]
  exact and_iff_right_of_imp fun h huv => by subst v; simp [edge] at h

private theorem pair_adj (hu : u.val < 2 * vars w) (hv : v.val < 2 * vars w) :
    (graph w).Adj u v ↔ u ≠ v ∧ u.val / 2 = v.val / 2 := by
  simp [adj_iff, edge, hu, hv, Fin.ext_iff]
  omega

private theorem clause_adj (hu : 2 * vars w ≤ u.val) (hv : 2 * vars w ≤ v.val)
    (hne : u ≠ v) : (graph w).Adj u v := by
  simp [adj_iff, edge, not_lt.mpr hu, not_lt.mpr hv, hu, hv]
  omega

private theorem cross_adj (hu : u.val < 2 * vars w) (hv : 2 * vars w ≤ v.val)
    {j : ℕ} (hj : j < (decodeCNF w).length) (he : v.val = 2 * vars w + j) :
    (graph w).Adj u v ↔ (decodeCNF w)[j][u.val / 2]? = some (some (sign u.val)) := by
  have huv := hu.trans_le hv
  simp only [adj_iff, edge, huv, not_lt.mpr huv.le, not_lt.mpr hv, not_le.mpr hu,
    decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or,
    Bool.false_eq_true, or_false, ite_false]
  rw [he, hit_iff w _ _ hj]

private theorem no_triangle {a : Vertex w} (ha : 2 * vars w ≤ a.val)
    (hu : u.val < 2 * vars w) (hv : v.val < 2 * vars w)
    (hau : (graph w).Adj a u) (hav : (graph w).Adj a v) : ¬ (graph w).Adj u v := by
  have h := a.isLt
  unfold size at h
  have hj : a.val - 2 * vars w < (decodeCNF w).length := by omega
  have he : a.val = 2 * vars w + (a.val - 2 * vars w) := by omega
  have h₁ := (cross_adj hu ha hj he).mp hau.symm
  have h₂ := (cross_adj hv ha hj he).mp hav.symm
  intro huv
  obtain ⟨hne, hq⟩ := (pair_adj hu hv).mp huv
  rw [hq, h₂] at h₁
  simp only [Option.some.injEq, sign, decide_eq_decide] at h₁
  apply hne
  apply Fin.ext
  by_cases h : 2 * (u.val / 2) < u.val
  · have := h₁.mpr h
    omega
  · have := mt h₁.mp h
    omega

private theorem wellFormed (w : Bits) : WellFormed (target w) := by
  refine ⟨⟨?_, ?_⟩, ?_, Nat.succ_pos _, ?_⟩
  · exact (List.nodup_range.product List.nodup_range).filter _
  · change ∀ e ∈ edges w, e.1 < size w ∧ e.2 < size w ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges w
    rintro ⟨i, j⟩ h
    simp only [edges, List.mem_filter, List.mem_product, List.mem_range, edge, Bool.and_eq_true,
      decide_eq_true_eq] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2.1.ne, fun hr => (not_lt.mpr h.2.1.le) hr.2.1⟩
  · change IsHereditarySat (graph w)
    refine ⟨Finset.univ.filter (fun a => 2 * vars w ≤ a.val), ?_, ?_, ?_⟩
    · intro u hu v hv hne
      exact clause_adj (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hne
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      intro a b c ha hb hc hab hac
      obtain ⟨hab', h₁⟩ := (pair_adj ha hb).mp hab
      obtain ⟨hac', h₂⟩ := (pair_adj ha hc).mp hac
      rw [Ne, Fin.ext_iff] at hab' hac'
      apply Fin.ext
      rcases lt_or_gt_of_ne hab' with h | h <;> omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact fun _ _ _ => no_triangle
  · change vars w ≤ 2 * vars w + (decodeCNF w).length
    omega

/-! ### Correctness of the reduction -/

private def lit (i : Fin (vars w)) (b : Bool) : Vertex w :=
  ⟨2 * i.val + b.toNat, by unfold size; cases b <;> simp <;> omega⟩

private theorem lit_lt (i : Fin (vars w)) (b : Bool) : (lit i b).val < 2 * vars w := by
  cases b <;> simp [lit]
  omega

private theorem lit_index (i : Fin (vars w)) (b : Bool) : (lit i b).val / 2 = i.val := by
  cases b <;> simp [lit]
  omega

private theorem lit_sign (i : Fin (vars w)) (b : Bool) : sign (lit i b).val = b := by
  cases b <;> simp [lit, sign]
  omega

private theorem feasible (h : SAT w) : IndependentDominatingSetFeasible (target w) := by
  obtain ⟨a, ha⟩ := h
  let pick (i : Fin (vars w)) := lit i (a.getD i.val false)
  let s := Finset.univ.image pick
  have mem (i : Fin (vars w)) : pick i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨s, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [target])
  · intro v
    change Vertex w at v
    by_cases hv : v.val < 2 * vars w
    · let i : Fin (vars w) := ⟨v.val / 2, by omega⟩
      by_cases he : pick i = v
      · exact .inl (he ▸ mem i)
      exact .inr ⟨pick i, mem i, (pair_adj (lit_lt _ _) hv).mpr ⟨he, lit_index _ _⟩⟩
    · have hsize := v.isLt
      unfold size at hsize
      let j := v.val - 2 * vars w
      have hj : j < (decodeCNF w).length := by unfold j; omega
      have hc := List.getElem_mem hj
      obtain ⟨k, b, hk, hb⟩ := ha _ hc
      have hk' := (List.getElem?_eq_some_iff.mp hk).choose
      have hlen := length_le_of_mem_decodeAux w [] _ hc
      let i : Fin (vars w) := ⟨k, by simp [vars]; simp at hlen; omega⟩
      refine .inr ⟨pick i, mem i, (cross_adj (lit_lt _ _) (le_of_not_gt hv) hj ?_).mpr ?_⟩
      · unfold j; omega
      · simp only [lit_index, lit_sign, i, List.getD_eq_getElem?_getD, hb, Option.getD_some]
        exact hk
  · intro u hu v hv hne huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have he := ((pair_adj (lit_lt _ _) (lit_lt _ _)).mp huv).2
    rw [lit_index, lit_index] at he
    exact hne (congrArg pick (Fin.ext he))

private theorem sat_of_feasible (h : IndependentDominatingSetFeasible (target w)) : SAT w := by
  obtain ⟨s, hcard, dom, indep⟩ := h
  change Finset (Vertex w) at s
  change s.card ≤ vars w at hcard
  -- If a pair is missed, both endpoints need a clause vertex. Independence forces the same
  -- clause to dominate both, which is impossible because the slot has only one sign.
  have cover (i : Fin (vars w)) : ∃ u ∈ s, u.val < 2 * vars w ∧ u.val / 2 = i.val := by
    by_contra! hn
    have byClause (b : Bool) : ∃ a ∈ s, 2 * vars w ≤ a.val ∧ (graph w).Adj a (lit i b) := by
      rcases dom (lit i b) with hm | ⟨a, ha, hadj⟩
      · exact (hn _ hm (lit_lt i b) (lit_index i b)).elim
      refine ⟨a, ha, ?_, hadj⟩
      by_contra! hlt
      exact hn a ha hlt (((pair_adj hlt (lit_lt i b)).mp hadj).2.trans (lit_index i b))
    obtain ⟨a, ha, ha', hadj⟩ := byClause false
    obtain ⟨b, hb, hb', hbadj⟩ := byClause true
    have he : a = b := by
      by_contra hne
      exact indep a ha b hb hne (clause_adj ha' hb' hne)
    subst b
    apply no_triangle ha' (lit_lt i false) (lit_lt i true) hadj hbadj
    apply (pair_adj (lit_lt i false) (lit_lt i true)).mpr
    rw [lit_index, lit_index]
    simp [Fin.ext_iff, lit]
  choose rep hmem hrep using cover
  have hinj : Function.Injective rep := by
    intro i j hij
    apply Fin.ext
    rw [← (hrep i).2, ← (hrep j).2, hij]
  have he : Finset.univ.image rep = s := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ => hmem i)
    simpa [Finset.card_image_of_injective _ hinj] using hcard
  refine ⟨List.ofFn (fun i => sign (rep i).val), ?_⟩
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  let v : Vertex w := ⟨2 * vars w + j, by unfold size; omega⟩
  have hv : 2 * vars w ≤ v.val := Nat.le_add_right _ _
  rcases dom v with hm | ⟨u, hu, hadj⟩
  · rw [← he] at hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact (not_lt.mpr hv (hi ▸ (hrep i).1)).elim
  · rw [← he] at hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have hhit := (cross_adj (hrep i).1 hv hj rfl).mp hadj
    rw [(hrep i).2] at hhit
    exact ⟨i.val, sign (rep i).val, hhit, by simp⟩

/-- **SAT reduces to INDEPENDENT DOMINATING SET for hereditary sat graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per ISGCI (graphclasses.org, class gc_1218, hereditary sat),
Independent dominating set is NP-complete, citing Zverovich, Satgraphs and independent domination.
Part 1 (2006). -/
public theorem satDec_polyManyOneRed_independentDominatingSetHereditarySat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentDominatingSetHereditarySatDec := by
  apply (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    cook_levin_SAT_np_complete.1).trans
  refine ⟨fun w => bitEncode (target w), target_poly, fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, independentDominatingSetHereditarySatDec, bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed, true_and]
  exact ⟨feasible, sat_of_feasible⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat
