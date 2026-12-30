/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulationDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Complete
import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Reduction
import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Sound
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-!
# SAT reduces to CONSTRAINED TRIANGULATION

`satDec_polyManyOneRed_constrainedTriangulation`: a polynomial-time many-one reduction from SAT to
CONSTRAINED TRIANGULATION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open MaximumLeafSpanningTree (inListRaw pairEqRaw pairEqRaw_eq)
open GraphColoring.Transducer (convF isPolyTime_convF)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Bits := List Bool

/-! ### The reduction -/

/-- The canonical edge list of the 3-COLOR instance. -/
private def edgesOf (x : Bits) : Bits := firstFrame (afterFrame (convF x))

/-- The edge test of the 3-COLOR instance. -/
private def memOf (x : Bits) (u w : ℕ) : Bool := inListRaw (edgesOf x) (bitEncode (u, w))

/-- The edges of the grid for the input `x`. -/
private def linksOf (x : Bits) : List (ℕ × ℕ) := gridLinks x.length (memOf x)

/-- The reduction on bit strings. -/
private def gridWord (x : Bits) : Bits :=
  bitEncode (gridInstance (3 * (x.length * x.length)) (4 * x.length) (linksOf x))

/-! ### Encodings -/

private theorem code_flatMap {α β : Type} [BitstringEncoding β] (l : List α) (f : α → List β) :
    bitEncode (l.flatMap f) = l.flatMap fun a => bitEncode (f a) := by
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem code_append {β : Type} [BitstringEncoding β] (l m : List β) :
    bitEncode (l ++ m) = bitEncode l ++ bitEncode m := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem code_ite {β : Type} [BitstringEncoding β] (c : Bool) (y : β) :
    bitEncode (if c then [y] else []) = if c then delimit (bitEncode y) else [] := by
  cases c <;> simp [bitEncode_eq_flatMap]

private theorem inListRaw_code (l : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    inListRaw (bitEncode l) (bitEncode e) = decide (e ∈ l) := by
  rw [Bool.eq_iff_iff, inListRaw, anyF_decode (Q := fun f => decide (e = f)) (bitDecode_bitEncode l)
    (fun _ _ hf => pairEqRaw_eq (bitDecode_bitEncode _) hf)]
  simp

private theorem filter_map_pair (a : ℕ) (l : List ℕ) (p : ℕ × ℕ → Bool) :
    (l.map (Prod.mk a)).filter p = l.flatMap fun b => if p (a, b) then [(a, b)] else [] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.filter_cons, List.flatMap_cons, ih]
    cases p (a, b) <;> rfl

private theorem filter_product (l₁ l₂ : List ℕ) (p : ℕ × ℕ → Bool) :
    (l₁ ×ˢ l₂).filter p = l₁.flatMap fun a => l₂.flatMap fun b =>
      if p (a, b) then [(a, b)] else [] := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    rw [List.product_cons, List.filter_append, ih, List.flatMap_cons, filter_map_pair]

private theorem flatMap_range_mul {γ : Type} (a b : ℕ) (f : ℕ → List γ) :
    (List.range (a * b)).flatMap f =
      (List.range b).flatMap fun j => (List.range a).flatMap fun i => f (a * j + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_map]
    simp

/-! ### The reduction as loops -/

/-- The edges of the grid as bits. -/
private def linksBits (x : Bits) : Bits :=
  ((List.range (4 * x.length + 1)).flatMap fun j =>
      (List.range (3 * (x.length * x.length) + 1)).flatMap fun i =>
        parts.flatMap fun e => if baseTest (3 * (x.length * x.length)) (4 * x.length) e.1 i j then
          delimit (bitEncode (linkCode (3 * (x.length * x.length)) i j e.2)) else []) ++
    ((List.range x.length).flatMap fun u => (List.range x.length).flatMap fun w =>
      (List.range x.length).flatMap fun v => litChoices.flatMap fun t =>
        if litTest (memOf x) u w t.1 v t.2.1 t.2.2 then
          delimit (bitEncode (linkCode (3 * (x.length * x.length))
            (3 * (x.length * u + w) + t.1) (4 * v + t.2.1)
              (literalEdge t.2.2 (decide (t.2.1 % 2 = 1))))) else [])

private theorem linksBits_eq (x : Bits) : linksBits x = bitEncode (linksOf x) := by
  simp only [linksBits, linksOf, gridLinks, baseLinks, litLinks, code_append, code_flatMap,
    code_ite]

/-- The number of vertices. -/
private def size (x : Bits) : ℕ := 8 * ((3 * (x.length * x.length) + 1) * (4 * x.length + 1))

/-- The edges of the instance as bits. -/
private def edgeBits (x : Bits) : Bits :=
  (List.range (size x)).flatMap fun a => (List.range (size x)).flatMap fun b =>
    if decide (a < b) && (inListRaw (linksBits x) (bitEncode (a, b)) ||
      inListRaw (linksBits x) (bitEncode (b, a))) then delimit (bitEncode (a, b)) else []

/-- The coordinates of the instance as bits. -/
private def coordBits (x : Bits) : Bits :=
  (List.range (4 * x.length + 1)).flatMap fun j =>
    (List.range (3 * (x.length * x.length) + 1)).flatMap fun i =>
      (List.range 8).flatMap fun p =>
        delimit (bitEncode (((8 * i + offX p, 0), (8 * j + offY p, 0)) : (ℕ × ℕ) × (ℕ × ℕ)))

private theorem edgeBits_eq (x : Bits) : edgeBits x =
    bitEncode (gridInstance (3 * (x.length * x.length)) (4 * x.length) (linksOf x)).2.1 := by
  simp only [edgeBits, size, gridInstance, filter_product, code_flatMap, code_ite, linksBits_eq,
    inListRaw_code]

private theorem coordBits_eq (x : Bits) : coordBits x =
    bitEncode (gridInstance (3 * (x.length * x.length)) (4 * x.length) (linksOf x)).2.2 := by
  simp only [gridInstance, bitEncode_eq_flatMap, List.flatMap_map]
  rw [flatMap_range_mul 8, flatMap_range_mul]
  simp only [coordBits]
  refine List.flatMap_congr fun j _ => List.flatMap_congr fun i hi =>
    List.flatMap_congr fun p hp => ?_
  rw [List.mem_range] at hi hp
  have h := nodeOf_codeOf (K := 3 * (x.length * x.length)) (u := (i, j, p)) (by simp; omega) hp
  simp only [codeOf] at h
  simp only [coordOf, h, pos]

/-- The reduction as bits. -/
private def wordBits (x : Bits) : Bits :=
  delimit (bitEncode (size x)) ++ (delimit (edgeBits x) ++ coordBits x)

private theorem wordBits_eq (x : Bits) : wordBits x = gridWord x := by
  rw [wordBits, edgeBits_eq, coordBits_eq]
  rfl

/-! ### Polynomial time -/

private theorem hid : IsPolyTime fun x : Bits => x := polyDecode polyEncode

private theorem polyBool (b : Bool) : IsPolyTime fun _ : Bits => b :=
  IsPolyTime.combine (fun _ _ => b) polyIsEmpty polyIsEmpty

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => f s && g s := IsPolyTime.combine Bool.and hf hg

private theorem polyOr {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => f s || g s := IsPolyTime.combine Bool.or hf hg

private theorem polyLt {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun s => decide (a s < b s) := by
  simpa only [Nat.lt_iff_add_one_le] using PolyCount.le (ha.add (PolyCount.const 1)) hb

private theorem polyZone (z : Zone) {n i : Bits → ℕ} (hn : PolyCount n) (hi : PolyCount i) :
    IsPolyTime fun s => z.test (n s) (i s) := by
  cases z
  · exact PolyCount.le hi hn
  · exact polyLt hi hn
  · exact PolyCount.eq hi (PolyCount.const 0)
  · exact PolyCount.eq hi hn

private theorem polyBaseTest (p : Part) {K R i j : Bits → ℕ} (hK : PolyCount K)
    (hR : PolyCount R) (hi : PolyCount i) (hj : PolyCount j) :
    IsPolyTime fun s => baseTest (K s) (R s) p (i s) (j s) := by
  unfold baseTest
  refine polyAnd (polyAnd (polyZone _ hK hi) (polyZone _ hR hj)) ?_
  cases p with
  | along b =>
    exact polyAnd (polyOr (polyNotB (PolyCount.eq hj (PolyCount.const 0))) (polyBool _))
      (polyOr (polyNotB (PolyCount.eq hj hR)) (polyBool _))
  | literal => exact polyBool false
  | _ => exact polyBool true

private theorem countCode (q : Node) {K i j : Bits → ℕ} (hK : PolyCount K) (hi : PolyCount i)
    (hj : PolyCount j) : PolyCount fun s => codeOf (K s) (shift (i s) (j s) q) :=
  ((PolyCount.const 8).mul (((hK.add (PolyCount.const 1)).mul
    ((PolyCount.const q.2.1).add hj)).add ((PolyCount.const q.1).add hi))).add
      (PolyCount.const q.2.2)

private theorem polyLink (e : Link) {K i j : Bits → ℕ} (hK : PolyCount K) (hi : PolyCount i)
    (hj : PolyCount j) :
    IsPolyTime fun s => delimit (bitEncode (linkCode (K s) (i s) (j s) e)) :=
  (polyPack (countCode e.1 hK hi hj).binary (countCode e.2 hK hi hj).binary).comp polyDelimit

private theorem polyFixed {α : Type} (l : List α) {F : α → Bits → Bits}
    (hF : ∀ a ∈ l, IsPolyTime (F a)) : IsPolyTime fun s => l.flatMap fun a => F a s := by
  induction l with
  | nil => exact polyConst []
  | cons a l ih =>
    simpa only [List.flatMap_cons] using
      polyAppend (hF a List.mem_cons_self) (ih fun b hb => hF b (List.mem_cons_of_mem _ hb))

private theorem polyPairEq : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
  IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyMem {x : Bits → Bits} {u w : Bits → ℕ} (hx : IsPolyTime x)
    (hu : PolyCount u) (hw : PolyCount w) : IsPolyTime fun s => memOf (x s) (u s) (w s) :=
  polyAnyF polyPairEq (polyPack hu.binary hw.binary)
    (((hx.comp isPolyTime_convF).comp polyAfterFrame).comp polyFirstFrame)

private theorem polyLitTest (c d : ℕ) (b : Bool) {m : Bits → ℕ → ℕ → Bool} {u w v : Bits → ℕ}
    (hm : IsPolyTime fun s => m s (u s) (w s)) (hu : PolyCount u) (hw : PolyCount w)
    (hv : PolyCount v) : IsPolyTime fun s => litTest (m s) (u s) (w s) c (v s) d b := by
  have h := polyIteB (PolyCount.eq hu hw)
    (polyAnd (polyAnd (polyBool b) (PolyCount.eq hv hu)) (polyBool (!decide (d = 3))))
    (polyIteB hm (polyAnd (polyAnd (polyBool (!b)) (polyBool (decide (d = c))))
      (polyOr (PolyCount.eq hv hu) (PolyCount.eq hv hw))) (polyBool true))
  convert h using 2 with s
  simp only [litTest, decide_eq_true_eq]

private theorem polyLinksBits : IsPolyTime linksBits := by
  have hN : PolyCount fun x : Bits => x.length := PolyCount.length hid
  have a2 : IsPolyTime fun s : Bits => afterFrame (afterFrame s) :=
    polyAfterFrame.comp polyAfterFrame
  have a3 : IsPolyTime fun s : Bits => afterFrame (afterFrame (afterFrame s)) :=
    a2.comp polyAfterFrame
  have f0 : PolyCount fun s : Bits => (firstFrame s).length := PolyCount.length polyFirstFrame
  have f1 : PolyCount fun s : Bits => (firstFrame (afterFrame s)).length :=
    PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have f2 : PolyCount fun s : Bits => (firstFrame (afterFrame (afterFrame s))).length :=
    PolyCount.length (a2.comp polyFirstFrame)
  have n1 : PolyCount fun s : Bits => (afterFrame s).length := PolyCount.length polyAfterFrame
  have n2 : PolyCount fun s : Bits => (afterFrame (afterFrame s)).length := PolyCount.length a2
  have n3 : PolyCount fun s : Bits => (afterFrame (afterFrame (afterFrame s))).length :=
    PolyCount.length a3
  have sq {n : Bits → ℕ} (h : PolyCount n) : PolyCount fun s => 3 * (n s * n s) :=
    (PolyCount.const 3).mul (h.mul h)
  have fr {n : Bits → ℕ} (h : PolyCount n) : PolyCount fun s => 4 * n s :=
    (PolyCount.const 4).mul h
  unfold linksBits
  refine polyAppend ?_ ?_
  · refine polyFlatMapRange ((fr hN).add (PolyCount.const 1)) ?_
    refine polyFlatMapRange ((sq n1).add (PolyCount.const 1)) ?_
    refine polyFixed parts fun e _ => ?_
    exact polyIte (polyBaseTest e.1 (sq n2) (fr n2) f0 f1) (polyLink e.2 (sq n2) f0 f1)
      (polyConst [])
  · refine polyFlatMapRange hN ?_
    refine polyFlatMapRange n1 ?_
    refine polyFlatMapRange n2 ?_
    refine polyFixed litChoices fun t _ => ?_
    exact polyIte (polyLitTest t.1 t.2.1 t.2.2 (polyMem a3 f2 f1) f2 f1 f0)
      (polyLink _ (sq n3) (((PolyCount.const 3).mul ((n3.mul f2).add f1)).add (PolyCount.const _))
        ((fr f0).add (PolyCount.const _))) (polyConst [])

private theorem polyWordBits : IsPolyTime wordBits := by
  have hN : PolyCount fun x : Bits => x.length := PolyCount.length hid
  have a2 : IsPolyTime fun s : Bits => afterFrame (afterFrame s) :=
    polyAfterFrame.comp polyAfterFrame
  have f0 : PolyCount fun s : Bits => (firstFrame s).length := PolyCount.length polyFirstFrame
  have f1 : PolyCount fun s : Bits => (firstFrame (afterFrame s)).length :=
    PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have n1 : PolyCount fun s : Bits => (afterFrame s).length := PolyCount.length polyAfterFrame
  have sz {n : Bits → ℕ} (h : PolyCount n) :
      PolyCount fun s => 8 * ((3 * (n s * n s) + 1) * (4 * n s + 1)) :=
    (PolyCount.const 8).mul ((((PolyCount.const 3).mul (h.mul h)).add (PolyCount.const 1)).mul
      (((PolyCount.const 4).mul h).add (PolyCount.const 1)))
  have edges : IsPolyTime edgeBits := by
    unfold edgeBits size
    refine polyFlatMapRange (sz hN) ?_
    refine polyFlatMapRange (sz n1) ?_
    have hL := a2.comp polyLinksBits
    exact polyIte (polyAnd (polyLt f1 f0)
      (polyOr (polyAnyF polyPairEq (polyPack f1.binary f0.binary) hL)
        (polyAnyF polyPairEq (polyPack f0.binary f1.binary) hL)))
      ((polyPack f1.binary f0.binary).comp polyDelimit) (polyConst [])
  have coords : IsPolyTime coordBits := by
    unfold coordBits
    refine polyFlatMapRange (((PolyCount.const 4).mul hN).add (PolyCount.const 1)) ?_
    refine polyFlatMapRange ((((PolyCount.const 3).mul (n1.mul n1))).add (PolyCount.const 1)) ?_
    refine polyFixed (List.range 8) fun p _ => ?_
    exact (polyPack (polyPack (((PolyCount.const 8).mul f0).add (PolyCount.const _)).binary
      (polyConst (bitEncode (0 : ℕ)))) (polyPack (((PolyCount.const 8).mul f1).add
        (PolyCount.const _)).binary (polyConst (bitEncode (0 : ℕ))))).comp polyDelimit
  unfold wordBits
  exact polyPack (sz hN).binary (polyPack edges coords)

private theorem isPolyTime_gridWord : IsPolyTime gridWord := by
  rw [show gridWord = wordBits from funext fun x => (wordBits_eq x).symm]
  exact polyWordBits

/-! ### Correctness -/

private theorem length_bound {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 ≠ e.2) :
    n + 3 * es.length ≤ (encodeE n es).length := by
  induction es with
  | nil => simp [encodeE]
  | cons e es ih =>
    have hne := hb e List.mem_cons_self
    specialize ih (fun f hf => hb f (List.mem_cons_of_mem _ hf))
    simp only [encodeE, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil] at ih ⊢
    omega

private theorem gridWord_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = constrainedTriangulationDec (gridWord (encodeE n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have bound := length_bound (n := n) fun e he => (hb e he).2.2
  have hg : ∀ e ∈ GraphColoring.Hardness.gad n es,
      e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨h₁, h₂, h₃, -⟩ := (GraphColoring.Hardness.wellFormed_target hr).2 e he
    exact ⟨h₁, h₂, h₃⟩
  have hgN : ∀ e ∈ GraphColoring.Hardness.gad n es,
      e.1 < (encodeE n es).length ∧ e.2 < (encodeE n es).length ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hg e he).1.trans_le bound, (hg e he).2.1.trans_le bound, (hg e he).2.2⟩
  have edges : edgesOf (encodeE n es) = bitEncode (GraphColoring.Hardness.gad n es) := by
    rw [edgesOf, GraphColoring.Hardness.convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (GraphColoring.Hardness.gad n es)) ++ bitEncode (3 : ℕ)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  have hmem : memOf (encodeE n es) =
      fun u w => decide ((u, w) ∈ GraphColoring.Hardness.gad n es) := by
    funext u w
    rw [memOf, edges, inListRaw_code]
  have hN : 0 < (encodeE n es).length := by
    simp only [encodeE, List.length_append, List.length_cons]
    omega
  have hreal := realizes_gridInstance (K := 3 * ((encodeE n es).length * (encodeE n es).length))
    (R := 4 * (encodeE n es).length) (l := linksOf (encodeE n es))
    (lit := colorLit (encodeE n es).length (memOf (encodeE n es))) fun a b => mem_gridLinks
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    ← GraphColoring.Hardness.colorable_target_iff hb,
    show (GraphColoring.Graph (GraphColoring.Hardness.target n es)).Colorable 3 ↔
      (edgeGraph (n + 3 * es.length) (GraphColoring.Hardness.gad n es)).Colorable 3 from Iff.rfl,
    colorable_iff_exists_colProper hg, ← colorLit_iff hgN, ← hmem]
  simp only [gridWord, constrainedTriangulationDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (wellFormed_gridInstance _ _ _)]
  constructor
  · rintro ⟨y, hy⟩
    exact feasible_of_assignment hreal (Nat.mul_pos (by norm_num) (Nat.mul_pos hN hN))
      (by omega) (by omega) hy
  · intro hf
    exact exists_assignment hreal (by omega) (by omega) hf

/-- **SAT reduces to CONSTRAINED TRIANGULATION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Lloyd (1977) (abstract). -/
public theorem satDec_polyManyOneRed_constrainedTriangulation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec constrainedTriangulationDec := by
  refine ⟨gridWord ∘ reduceCol, isPolyTime_reduceCol.comp isPolyTime_gridWord, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  exact gridWord_correct hb

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
