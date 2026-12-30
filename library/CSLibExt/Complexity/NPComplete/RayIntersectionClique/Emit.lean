/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Encode
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
public import CSLibExt.Computability.Complexity.Basic
public import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# A polynomial-time reduction from dense satisfiability

An exponential column coordinate is always manipulated in binary. A unary exponent supplies
precisely the zero bits preceding the final one in the binary encoding of its power of two.
After scanning the padded width and height the encoder emits the rays and the threshold in
the canonical encoding. Empty formulas use the one-vertex layout.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Build

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan Cslib.Complexity.DenseSAT
open DominatingSetPartialGrid.PadDense DominatingSetPartialGrid.Construction Book Grid
open MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Dual

/-- Polynomial-time production of the binary numeral for a value. -/
def Bin (a : Bits → ℕ) : Prop := IsPolyTime (fun w => encodeNat (a w))

variable {a b i j m n k : Bits → ℕ} {bits : Bits → Bits} {es : Bits → List Edge}

/-- A fixed binary numeral can be emitted in polynomial time by `polyConst`. -/
theorem Bin.const (a : ℕ) : Bin (fun _ => a) := polyConst _

/-- The sum of polynomial-time binary numerals can be emitted in polynomial time by
`polyEncodeAdd`. -/
theorem Bin.add (ha : Bin a) (hb : Bin b) : Bin (fun w => a w + b w) := by
  unfold Bin at *
  simpa only [decode_encodeNat] using polyEncodeAdd ha hb

/-- The product of polynomial-time binary numerals can be emitted in polynomial time by
`polyEncodeMul`. -/
theorem Bin.mul (ha : Bin a) (hb : Bin b) : Bin (fun w => a w * b w) := by
  unfold Bin at *
  simpa only [decode_encodeNat] using polyEncodeMul ha hb

private theorem scale_poly (hi : PolyCount i) : Bin (fun w => scale (i w)) := by
  simp only [Bin, scale, Cslib.Complexity.Karp.Emit3.encodeNat_two_pow]
  exact polyAppend ((PolyCount.const 12).mul hi) (polyConst _)

private theorem factor_poly (hn : PolyCount n) : Bin (fun w => factor (n w)) :=
  (Bin.const 1024).mul (scale_poly hn)

private structure Two (z : Bits → ℕ × ℕ) : Prop where
  first : Bin (fun w => (z w).1)
  second : Bin (fun w => (z w).2)

private theorem Two.encode {z : Bits → ℕ × ℕ} (h : Two z) :
    IsPolyTime (fun w => bitEncode (z w)) := by
  have h₁ := h.first
  have h₂ := h.second
  unfold Bin at h₁ h₂
  exact polyPack h₁ h₂

private theorem offset_poly (p : Kind) (hi : PolyCount i) (hj : PolyCount j) :
    Two (fun w => offset ⟨p, i w, j w⟩) := by
  have hx := scale_poly hi
  have hy := scale_poly hj
  cases p
  · exact ⟨(Bin.const 50).mul hy, (Bin.const 90).mul hx⟩
  · exact ⟨Bin.const 0, Bin.const 0⟩
  · exact ⟨(Bin.const 4).mul hx, Bin.const 0⟩
  · exact ⟨(Bin.const 8).mul hx, Bin.const 0⟩
  · exact ⟨(Bin.const 110).mul hx, (Bin.const 1200).mul hy⟩
  · exact ⟨Bin.const 0, (Bin.const 1493).mul hx⟩
  · exact ⟨Bin.const 0, Bin.const 0⟩

private theorem start_poly (p : Kind) (hn : PolyCount n) (hi : PolyCount i) (hj : PolyCount j) :
    Two (fun w => start (n w) ⟨p, i w, j w⟩) := by
  have hq := factor_poly hn
  have hx := scale_poly (sub (hn.add hi) hj)
  cases p
  case v => exact ⟨Bin.const 0, (Bin.const 2).mul hq⟩
  case a => exact ⟨hq.add ((Bin.const 256).mul hx), Bin.const 0⟩
  case u => exact ⟨hq.add (scale_poly hn), Bin.const 0⟩
  case z => exact ⟨Bin.const 0, hq.add ((Bin.const 4096).mul hx)⟩
  all_goals exact ⟨Bin.const 0, (Bin.const 100).mul hq⟩

private theorem line_poly {x d : Bits → ℕ × ℕ} {q : Bits → ℕ} (left : Bool)
    (hq : Bin q) (hm : Bin m) (hd : Two d) (hx : Two x) :
    IsPolyTime (fun w => bitEncode (line (q w) (m w) (d w) (x w) left)) := by
  have hy : Two (fun w => (m w * (x w).1 + (d w).1 * q w, m w * (x w).2 + (d w).2 * q w)) :=
    ⟨(hm.mul hx.first).add (hd.first.mul hq), (hm.mul hx.second).add (hd.second.mul hq)⟩
  have hp := polyPack hx.encode hy.encode
  have hn : Two (fun w => (0, m w)) := ⟨Bin.const 0, hm⟩
  have hs : Two (fun w => (m w, 0)) := ⟨hm, Bin.const 0⟩
  cases left
  · exact polyPack hp (polyPack (polyConst (bitEncode ((1, 0) : ℕ × ℕ))) hs.encode)
  · exact polyPack hp (polyPack (polyConst (bitEncode ((0, 1) : ℕ × ℕ))) hn.encode)

/-- For a fixed role, polynomial-time unary functions for the position bound and both indices
suffice to emit a binary ray in polynomial time. -/
theorem emit_poly (p : Kind) (hn : PolyCount n) (hi : PolyCount i) (hj : PolyCount j) :
    IsPolyTime (fun w => bitEncode (emit (n w) ⟨p, i w, j w⟩)) :=
  line_poly (lowerCut p) (factor_poly hn) ((Bin.const (coeff p)).mul (scale_poly hi))
    (offset_poly p hi hj) (start_poly p hn hi hj)

private def PS (s : Bits → Slot) : Prop :=
  ∃ (p : Kind) (i j : Bits → ℕ), PolyCount i ∧ PolyCount j ∧ s = fun w => ⟨p, i w, j w⟩

private theorem add_slot {ss : Bits → List Slot} (p : Kind) (hi : PolyCount i) (hj : PolyCount j)
    (hs : Scan PS ss) : Scan PS (fun w => ⟨p, i w, j w⟩ :: ss w) :=
  Scan.cons (fun _ ht => ⟨p, _, _, pull hi ht, pull hj ht, rfl⟩) hs

private theorem auxiliary {e : Bits → Edge} (he : PE e) : Scan PS (fun w => aux (e w)) :=
  Scan.ite he.page
    (add_slot .u he.x he.y (add_slot .w he.x he.y (add_slot .z he.x he.y
      (add_slot .t he.y he.x Scan.nil))))
    (add_slot .a he.x he.y (add_slot .b he.y he.x Scan.nil))

private theorem slots_scan (hn : PolyCount n) (he : Scan PE es) :
    Scan PS (fun w => slots (n w) (es w)) := by
  refine Scan.append ?_ (he.flatMap (f := fun _ => aux) fun _ _ _ hx => auxiliary hx)
  exact (Scan.range hn).map (f := fun _ => Dual.vertex) (fun _ _ _ hi => ⟨.v, _, _, hi, hi, rfl⟩)

private theorem instance_poly (hn : PolyCount n) (hk : PolyCount k) (he : Scan PE es) :
    IsPolyTime (fun w => bitEncode (instanceOf (n w) (k w) (es w))) := by
  have hhigh := he.filter (f := fun _ => Edge.high) (fun _ _ _ h => h.page)
  have ht := (hk.add (he.length.add hhigh.length)).binary
  have hr : IsPolyTime (fun w => bitEncode ((slots (n w) (es w)).map (emit (n w)))) := by
    simp only [Converter.bitEncode_eq_flatMap, List.flatMap_map]
    apply slots_scan hn he
    rintro t ht s ⟨p, i, j, hi, hj, rfl⟩
    exact (emit_poly p (pull hn ht) hi hj).comp polyDelimit
  exact polyPack hr ht

/-- The encoded array instance takes polynomial time given polynomial-time unary dimensions and
a polynomial-time literal string, without a validity assumption. -/
theorem array_poly (hm : PolyCount m) (hn : PolyCount n) (hb : IsPolyTime bits) :
    IsPolyTime (fun w => bitEncode (arrayInstance (m w) (n w) (bits w))) := by
  have h := hm.mul hn
  have hv := (PolyCount.const 471).mul h
  exact instance_poly ((PolyCount.const 5).mul hv)
    (((PolyCount.const 230).mul h).add ((PolyCount.const 2).mul hv)) (split_scan hm hn hb)

/-- Output one false bit for each true bit in the leading run. -/
def unaryStep (taking b : Bool) : Bool × Bits :=
  (taking && b, if taking && b then [false] else [])

/-- Copy only the part strictly after the first false bit. -/
def skipStep (taking b : Bool) : Bool × Bits :=
  (taking && b, if taking then [] else [b])

/-- Width or height from an initial run of true bits. -/
def header (w : Bits) := (scan unaryStep (fun _ => []) true w).length

/-- The part after the initial run of true bits and its terminator. -/
def rest := scan skipStep (fun _ => []) true

private theorem header_spec (n : ℕ) (w : Bits) :
    header (List.replicate n true ++ false :: w) = n ∧
    rest (List.replicate n true ++ false :: w) = w := by
  have he (x : Bits) : scan unaryStep (fun _ => []) false x = [] ∧
      scan skipStep (fun _ => []) false x = x := by
    induction x with
    | nil => exact ⟨rfl, rfl⟩
    | cons b x ih => simp [scan, unaryStep, skipStep, ih]
  unfold header rest
  induction n with
  | zero => simp [scan, unaryStep, skipStep, he]
  | succ n ih => simp [List.replicate_succ, scan, unaryStep, skipStep, ih]

/-- Map an empty formula to one vertex, and a padded nonempty formula to the ray array. -/
def reduce (w : Bits) : Bits :=
  let p := padDense w
  if p.isEmpty then bitEncode (instanceOf 1 1 [])
  else bitEncode (arrayInstance (header (rest p)) (header p) (rest (rest p)))

/-- The full map on raw dense formula strings takes polynomial time. -/
theorem reduce_poly : IsPolyTime reduce := by
  have h₁ : IsPolyTime rest := polyScan _ _ _
  have h₂ : PolyCount header := PolyCount.length (polyScan _ _ _)
  have hp := isPolyTime_padDense
  have hr := hp.comp h₁
  exact polyIte (hp.comp polyIsEmpty) (polyConst _)
    (array_poly (pull h₂ hr) (pull h₂ hp) (hr.comp h₁))

private theorem trivial_layout : Layout 1 [] := by constructor <;> simp

private theorem trivial_yes : WellFormed (instanceOf 1 1 []) ∧
    RayIntersectionCliqueFeasible (instanceOf 1 1 []) := by
  refine ⟨well_formed trivial_layout (by decide) le_rfl, (feasible trivial_layout _).mpr ?_⟩
  exact ⟨fun _ => true, by simp [Independent], by decide⟩

private theorem output_true (a : RayIntersectionCliqueInstance) :
    rayIntersectionCliqueDec (bitEncode a) = true ↔
      WellFormed a ∧ RayIntersectionCliqueFeasible a := by
  simp [rayIntersectionCliqueDec, bitDecode_bitEncode]

/-- On every bit string the dense satisfiability decision equals the ray clique decision on its
image under `reduce`. -/
theorem reduce_correct (w : Bits) : denseSatDec w = rayIntersectionCliqueDec (reduce w) := by
  classical
  rw [Bool.eq_iff_iff, denseSatDec, decide_eq_true_eq, SAT]
  cases h : (decodeCNF w).isEmpty
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length h
    let n := w.length / 2
    let m := (decodeCNF w).length
    let bits := paddedBits n (decodeCNF w)
    have h₁ := header_spec n (List.replicate m true ++ false :: bits)
    have h₂ := header_spec m bits
    have h₃ : (List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)).isEmpty =
        false := by simp
    have he : reduce w = bitEncode (arrayInstance m n bits) := by
      have hp : padDense w = List.replicate n true ++ false ::
          (List.replicate m true ++ false :: bits) := by simp only [padDense, h]; rfl
      simp only [reduce, hp, h₃, Bool.false_eq_true, ↓reduceIte, h₁, h₂]
    obtain ⟨hw, hf⟩ := array_correct hm hn bits
    rw [he, output_true, and_iff_right hw, hf]
    exact (signals_iff hn (decodeCNF_clause_length_le w)).symm
  · have h₁ : decodeCNF w = [] := List.isEmpty_iff.mp h
    have he : reduce w = bitEncode (instanceOf 1 1 []) := by simp [reduce, padDense, h]
    rw [h₁, he, output_true]
    exact iff_of_true ⟨[], by simp [cnfSat]⟩ trivial_yes

/-- Dense satisfiability reduces to clique for the frozen encoding of open rays. -/
theorem hardness : Cslib.Complexity.PolyManyOneRed denseSatDec rayIntersectionCliqueDec :=
  ⟨reduce, reduce_poly, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Build
