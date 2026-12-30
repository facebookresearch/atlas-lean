/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to side-chain positioning

The reduction uses 3-colorability. Each vertex has one rotamer per color. The only nonzero
energies penalize equal colors at the endpoints of an edge, and the energy bound is zero.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SideChainPositioning

/-- An instance: the number `p` of positions, the position of each rotamer, the self energies,
the pairwise energy matrix (rows and columns indexed by rotamers), and the bound `K`. -/
abbrev SideChainPositioningInstance :=
  ℕ × List ℕ × List (ℕ × ℕ) × List (List (ℕ × ℕ)) × (ℕ × ℕ)

/-- The integer `a - b` encoded by the pair `(a, b)`. -/
def intOf (z : ℕ × ℕ) : ℤ := (z.1 : ℤ) - (z.2 : ℤ)

/-- Well-formedness of an instance: every rotamer is at one of the positions `0, …, p - 1`,
every position has at least one rotamer, there is one self energy per rotamer, and the pairwise
energies form an `R × R` matrix. -/
def WellFormed (i : SideChainPositioningInstance) : Prop :=
  (∀ j ∈ i.2.1, j < i.1) ∧ (∀ j < i.1, j ∈ i.2.1) ∧
    i.2.2.1.length = i.2.1.length ∧ i.2.2.2.1.length = i.2.1.length ∧
    ∀ row ∈ i.2.2.2.1, row.length = i.2.1.length

/-- The self energy `E(r)` of rotamer `r`. -/
def selfEnergy (i : SideChainPositioningInstance) (r : ℕ) : ℤ :=
  intOf (i.2.2.1.getD r (0, 0))

/-- The pairwise energy `E(r, s)` of rotamers `r` and `s`. -/
def pairEnergy (i : SideChainPositioningInstance) (r s : ℕ) : ℤ :=
  intOf ((i.2.2.2.1.getD r []).getD s (0, 0))

/-- The total energy `∑ᵢ E(rᵢ) + ∑ᵢ ∑_{j < i} E(rᵢ, rⱼ)` of the choice `c` of rotamers. -/
def totalEnergy (i : SideChainPositioningInstance) (c : Fin i.1 → ℕ) : ℤ :=
  ∑ a, selfEnergy i (c a) + ∑ a, ∑ b ∈ Finset.Iio a, pairEnergy i (c a) (c b)

/-- There is a choice of one rotamer at each position with total energy at most `K`. -/
def SideChainPositioningFeasible (i : SideChainPositioningInstance) : Prop :=
  ∃ c : Fin i.1 → ℕ, (∀ a, c a < i.2.1.length ∧ i.2.1.getD (c a) 0 = a) ∧
    totalEnergy i c ≤ intOf i.2.2.2.2

open Classical in
/-- SIDE-CHAIN POSITIONING as a decision problem over bitstrings. -/
noncomputable def sideChainPositioningDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SideChainPositioningInstance) x with
  | some i => decide (WellFormed i ∧ SideChainPositioningFeasible i)
  | none => false

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open Polynomial (X C)

private abbrev Edge := ℕ × ℕ
private abbrev Energy := ℕ × ℕ

private def clash (es : List Edge) (r s : ℕ) : Prop :=
  r % 3 = s % 3 ∧ ((r / 3, s / 3) ∈ es ∨ (s / 3, r / 3) ∈ es)

private instance instDecidableClash (es : List Edge) (r s : ℕ) :
    Decidable (clash es r s) := by
  unfold clash
  infer_instance

private def penalty (es : List Edge) (r s : ℕ) : Energy :=
  if clash es r s then (1, 0) else (0, 0)

private def ofGraph (n : ℕ) (es : List Edge) : SideChainPositioningInstance :=
  (n, (List.range (3 * n)).map (· / 3), List.replicate (3 * n) (0, 0),
    (List.range (3 * n)).map fun r => (List.range (3 * n)).map (penalty es r), (0, 0))

private theorem ofGraph_wellFormed (n : ℕ) (es : List Edge) : WellFormed (ofGraph n es) := by
  refine ⟨?_, ?_, by simp [ofGraph], by simp [ofGraph], ?_⟩
  · simp only [ofGraph, List.mem_map, List.mem_range]
    rintro j ⟨r, hr, rfl⟩
    omega
  · intro j hj
    change j < n at hj
    simp only [ofGraph, List.mem_map, List.mem_range]
    exact ⟨3 * j, by omega, by omega⟩
  · simp only [ofGraph, List.mem_map, List.length_map, List.length_range]
    rintro row ⟨r, -, rfl⟩
    simp

private theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {r n : ℕ} (hr : r < n) :
    ((List.range n).map f).getD r d = f r := by
  rw [List.getD_eq_getElem _ _ (by simpa using hr)]
  simp

private theorem ofGraph_self (n : ℕ) (es : List Edge) (r : ℕ) :
    selfEnergy (ofGraph n es) r = 0 := by
  simp only [selfEnergy, ofGraph, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp [intOf]

private theorem ofGraph_pair {n r s : ℕ} (es : List Edge) (hr : r < 3 * n) (hs : s < 3 * n) :
    pairEnergy (ofGraph n es) r s = if clash es r s then 1 else 0 := by
  simp only [pairEnergy, ofGraph, getD_map_range _ _ hr, getD_map_range _ _ hs, penalty]
  split <;> simp [intOf]

private theorem ofGraph_choice {n : ℕ} {es : List Edge} {a : Fin n} {r : ℕ} :
    (r < (ofGraph n es).2.1.length ∧ (ofGraph n es).2.1.getD r 0 = a) ↔
      r < 3 * n ∧ r / 3 = a := by
  simp only [ofGraph, List.length_map, List.length_range]
  exact and_congr_right fun h => by rw [getD_map_range _ _ h]

private theorem feasible_ofGraph {n : ℕ} {es : List Edge}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    SideChainPositioningFeasible (ofGraph n es) ↔ ∃ c, ColProper c es := by
  classical
  have zero_iff (c : Fin n → ℕ) (hc : ∀ a, c a < 3 * n) :
      totalEnergy (ofGraph n es) c ≤ intOf (ofGraph n es).2.2.2.2 ↔
        ∀ a b : Fin n, b < a → ¬clash es (c a) (c b) := by
    have hpair (a b : Fin n) := ofGraph_pair es (hc a) (hc b)
    simp only [totalEnergy, ofGraph_self, Finset.sum_const_zero, zero_add]
    change (∑ a : Fin n, ∑ b ∈ Finset.Iio a, pairEnergy (ofGraph n es) (c a) (c b)) ≤ 0 ↔ _
    simp_rw [hpair]
    have hn (a b : Fin n) : 0 ≤ (if clash es (c a) (c b) then (1 : ℤ) else 0) := by
      split <;> omega
    have H (a : Fin n) : 0 ≤ ∑ b ∈ Finset.Iio a,
        (if clash es (c a) (c b) then (1 : ℤ) else 0) :=
      Finset.sum_nonneg fun _ _ => hn _ _
    have hs := Finset.sum_nonneg (s := Finset.univ) fun a _ => H a
    have eq_zero {z : ℤ} (hz : 0 ≤ z) : z ≤ 0 ↔ z = 0 :=
      ⟨fun h => le_antisymm h hz, Eq.le⟩
    rw [eq_zero hs, Finset.sum_eq_zero_iff_of_nonneg (fun a _ => H a)]
    simp only [Finset.mem_univ, forall_const]
    simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn _ b), Finset.mem_Iio]
    apply forall_congr'
    intro a
    apply forall_congr'
    intro b
    by_cases h : clash es (c a) (c b) <;> simp [h]
  constructor
  · rintro ⟨r, hr, hzero⟩
    change Fin n → ℕ at r
    have h (a : Fin n) := ofGraph_choice.mp (hr a)
    have hz := (zero_iff r fun a => (h a).1).mp hzero
    let c (v : ℕ) : Fin 3 := if hv : v < n then ⟨r ⟨v, hv⟩ % 3, by omega⟩ else 0
    refine ⟨c, fun e hm heq => ?_⟩
    obtain ⟨hu, hv, hne⟩ := he e hm
    let u : Fin n := ⟨e.1, hu⟩
    let v : Fin n := ⟨e.2, hv⟩
    have hcolor : r u % 3 = r v % 3 := by
      have val_eq (j : ℕ) (hj : j < n) : (c j).val = r ⟨j, hj⟩ % 3 := by
        simp only [c, dite_eq_left hj]
      exact (val_eq _ hu).symm.trans ((congrArg Fin.val heq).trans (val_eq _ hv))
    have hlt : u < v ∨ v < u := lt_or_gt_of_ne (fun h => hne (congrArg Fin.val h))
    rcases hlt with hlt | hlt
    · exact hz v u hlt ⟨hcolor.symm, Or.inr (by simpa [(h u).2, (h v).2] using hm)⟩
    · exact hz u v hlt ⟨hcolor, Or.inl (by simpa [(h u).2, (h v).2] using hm)⟩
  · rintro ⟨c, hc⟩
    let r (a : Fin n) := 3 * a.val + (c a.val).val
    have hf (a : Fin n) : r a < 3 * n ∧ r a / 3 = a := by
      have := (c a.val).isLt
      have := a.isLt
      dsimp [r]
      omega
    have hm (a : Fin n) : r a % 3 = (c a.val).val := by
      have := (c a.val).isLt
      dsimp [r]
      omega
    refine ⟨r, fun a => ofGraph_choice.mpr (hf a),
      (zero_iff r fun a => (hf a).1).mpr ?_⟩
    intro a b _ h
    obtain ⟨hcolor, hadj⟩ := h
    rw [hm, hm] at hcolor
    rw [(hf a).2, (hf b).2] at hadj
    rcases hadj with hadj | hadj
    · exact hc _ hadj (Fin.ext hcolor)
    · exact hc _ hadj (Fin.ext hcolor.symm)

/-! ### Bounded output loops -/

private theorem polyId : IsPolyTime (fun b : Bits => b) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- The first frame holds the live data. The rest is padding. When a new frame fits,
-- keep enough of the old state after it to fill the original space.
private def overwrite (next : Bits → Bits) (s : Bits) : Bits :=
  let data := delimit (next (firstFrame s))
  if data.length ≤ s.length then data ++ s.take (s.length - data.length) else s

private theorem zipZeros (xs : Bits) (n : ℕ) :
    List.zipWith xor xs (List.replicate n false) = xs.take n := by
  induction xs generalizing n with
  | nil => simp
  | cons b xs ih => cases n <;> simp [List.replicate_succ, ih]

private theorem polyOverwrite {next : Bits → Bits} (hn : IsPolyTime next) :
    IsPolyTime (overwrite next) := by
  have hd := (polyFirstFrame.comp hn).comp polyDelimit
  have hz : IsPolyTime fun s : Bits => List.replicate s.length false := by
    simpa only [Polynomial.eval_X] using polySize X
  have hclip := (polyPair (polyAppend hd polyId) hz).comp ZipXor.isPolyTime_zipWith_xor
  have h := polyIte ((polyPair polyId hd).comp polyLengthLe) hclip polyId
  convert h using 2 with s
  simp only [overwrite, Function.comp_apply, decide_eq_true_eq, zipZeros]
  split
  · rename_i hfit
    rw [List.take_append, List.take_of_length_le hfit]
  · rfl

private theorem overwrite_length (next : Bits → Bits) (s : Bits) :
    (overwrite next s).length = s.length := by
  unfold overwrite
  dsimp only
  split
  · simp only [List.length_append, List.length_take]
    omega
  · rfl

private def loopData (w ctx out : Bits) : Bits := delimit w ++ (delimit ctx ++ out)

private def nextIndex (f : Bits → ℕ → Bits) (d : Bits) : Bits :=
  match firstFrame d with
  | [] => d
  | _ :: w =>
    let ctx := firstFrame (afterFrame d)
    loopData w ctx (f ctx w.length ++ afterFrame (afterFrame d))

private theorem polyNextIndex {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (nextIndex f) := by
  have hw := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hchunk := (polyPack hw hx).comp hf
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at hchunk
  have h := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack hw (polyPack hx (polyAppend hchunk (polyAfterFrame.comp polyAfterFrame))))
  convert h using 1
  funext d
  cases he : firstFrame d <;> simp [nextIndex, he, loopData]

private theorem runIndex {f : Bits → ℕ → Bits} {ctx : Bits} {m B : ℕ}
    (hb : ∀ j < m, (f ctx j).length ≤ B)
    (w out s : Bits) (k : ℕ) (hk : w.length ≤ k) (hm : w.length ≤ m)
    (hd : firstFrame s = loopData w ctx out)
    (hs : (delimit (loopData w ctx out)).length + 2 * (w.length * B) ≤ s.length) :
    firstFrame ((overwrite (nextIndex f))^[k] s) =
      loopData [] ctx ((List.range w.length).flatMap (f ctx) ++ out) := by
  induction w generalizing k out s with
  | nil =>
    simp only [List.length_nil, List.range_zero, List.flatMap_nil, List.nil_append]
    clear hk hm hs
    induction k with
    | zero => exact hd
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rw [overwrite, ih]
      have hnext : nextIndex f (loopData [] ctx out) = loopData [] ctx out := by
        simp [nextIndex, loopData]
      rw [hnext]
      split
      · simp
      · exact ih
  | cons bit w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let out' := f ctx w.length ++ out
      have hchunk := hb w.length (by simpa using hm)
      have hspace : (delimit (loopData w ctx out')).length + 2 * (w.length * B) ≤ s.length := by
        simp only [loopData, length_delimit, List.length_append, List.length_cons,
          Nat.succ_mul, out'] at hs ⊢
        omega
      have hnext : nextIndex f (firstFrame s) = loopData w ctx out' := by
        simp [hd, nextIndex, loopData, out']
      let t := overwrite (nextIndex f) s
      have ht : firstFrame t = loopData w ctx out' := by
        unfold t overwrite
        dsimp only
        rw [hnext, ite_eq_left (show (delimit (loopData w ctx out')).length ≤ s.length by omega),
          firstFrame_delimit]
      rw [Function.iterate_succ_apply, ih out' t k (by simpa using hk) (Nat.le_of_succ_le hm)
        ht (by simpa [t, overwrite_length] using hspace)]
      simp only [List.length_cons, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, out', List.append_assoc]

private theorem polyIndices {w ctx : Bits → Bits} {f : Bits → ℕ → Bits}
    (hw : IsPolyTime w) (hc : IsPolyTime ctx)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (w x).length).flatMap (f (ctx x)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let pack (x : Bits) := delimit (w x) ++ ctx x
  let init (x : Bits) := delimit (loopData (w x) (ctx x) []) ++
    List.replicate (2 * ((pack x).length * q.eval (pack x).length)) false
  have hp := (polyPack hw hc).comp (polySize (C 2 * (X * q)))
  have hi : IsPolyTime init := by
    simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hp
    exact polyPack (polyPack hw (polyPack hc (polyConst []))) hp
  have hloop := (polyOverwrite (polyNextIndex hf)).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, overwrite_length, Nat.add_zero])
  have h := ((hi.comp hloop).comp polyFirstFrame).comp (polyAfterFrame.comp polyAfterFrame)
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  have hb (j : ℕ) (hj : j < (w x).length) :
      (f (ctx x) j).length ≤ q.eval (pack x).length := by
    have hbound := hq (delimit (List.replicate j false) ++ ctx x)
    simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at hbound
    exact hbound.trans (TM2Composition.eval_mono q (by
      simp only [pack, List.length_append, length_delimit, List.length_replicate]
      omega))
  have hk : (w x).length ≤ (bitEncode (init x)).length + 1 := by
    simp only [init, loopData, length_bitEncode_bits, List.length_append, length_delimit]
    omega
  have hs : (delimit (loopData (w x) (ctx x) [])).length +
      2 * ((w x).length * q.eval (pack x).length) ≤ (init x).length := by
    simp only [init, List.length_append, List.length_replicate]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _
      (by simp [pack]; omega))) _
  rw [runIndex hb (w x) [] (init x) _ hk le_rfl (by simp [init]) hs]
  simp [loopData]

/-! ### Writing the energy matrix -/

private def unary (k : ℕ) : Bits := List.replicate k false

@[simp] private theorem length_unary (k : ℕ) : (unary k).length = k := List.length_replicate

private theorem unary_succ (k : ℕ) : unary (k + 1) = false :: unary k :=
  List.replicate_succ

private theorem polyUnary : IsPolyTime fun x : Bits => unary x.length := by
  simpa only [unary, Polynomial.eval_X] using polySize X

private def splitStep (header b : Bool) : Bool × Bits :=
  if header then
    if b then (true, [true, false]) else (false, [false])
  else (false, [b])

private def splitGraph : Bits → Bits := scan splitStep (fun _ => []) true

private theorem splitGraph_encode (n : ℕ) (es : List Edge) :
    splitGraph (encodeE n es) = delimit (unary n) ++ edgeBits es := by
  rw [encodeE_eq]
  unfold splitGraph
  have copy (x : Bits) : scan splitStep (fun _ => []) false x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan, splitStep] using congrArg (List.cons b) ih
  induction n with
  | zero => simpa [scan, splitStep, unary, delimit] using congrArg (List.cons false) (copy _)
  | succ n ih =>
    simp [List.replicate_succ, scan, splitStep, unary, delimit, ih]

private def edgeStep (second b : Bool) : Bool × Bits :=
  if b then
    (second, if second then [true, false] else [true, true, true, false])
  else if second then (false, [false]) else (true, [true, false])

private def edgeCode (e : Edge) : Bits := delimit (unary e.1) ++ unary e.2

private def edgeStream : Bits → Bits := scan edgeStep (fun _ => []) false

private theorem edgeStream_encode (es : List Edge) :
    edgeStream (edgeBits es) = ((es.map edgeCode).map delimit).flatten := by
  have right (v : ℕ) (rest : Bits) :
      scan edgeStep (fun _ => []) true (List.replicate v true ++ false :: rest) =
        delimit (unary v) ++ edgeStream rest := by
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ, scan, edgeStep, delimit, unary, ih]
  have left (u v : ℕ) (rest : Bits) :
      edgeStream (List.replicate u true ++ false :: (List.replicate v true ++ false :: rest)) =
        delimit (edgeCode (u, v)) ++ edgeStream rest := by
    unfold edgeStream at ⊢
    induction u with
    | zero => simp [scan, edgeStep, edgeCode, unary, delimit, right, edgeStream]
    | succ u ih =>
      simp [List.replicate_succ, scan, edgeStep, edgeCode, unary, delimit, ih]
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : edgeBits (e :: es) =
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    simp [h, left, ih]

private def tallyStep (q : Fin 3) (_ : Bool) : Fin 3 × Bits :=
  (q + 1, if q = 2 then [true, false] else [])

private def tally : Bits → Bits := scan tallyStep (fun q => false :: unary q.val) 0

private theorem tally_unary (r : ℕ) :
    tally (unary r) = delimit (unary (r / 3)) ++ unary (r % 3) := by
  suffices h : ∀ q : Fin 3,
      scan tallyStep (fun q => false :: unary q.val) q (unary r) =
        delimit (unary ((r + q.val) / 3)) ++ unary ((r + q.val) % 3) by
    simpa [tally] using h 0
  induction r with
  | zero =>
    intro q
    simp [unary, scan, delimit, Nat.div_eq_of_lt q.isLt, Nat.mod_eq_of_lt q.isLt]
  | succ r ih =>
    intro q
    rw [unary_succ]
    by_cases h : q = 2
    · subst q
      change true :: false :: scan tallyStep _ 0 (unary r) = _
      rw [ih]
      change _ = delimit (unary ((r + 1 + 2) / 3)) ++ unary ((r + 1 + 2) % 3)
      rw [show (r + 1 + 2) / 3 = r / 3 + 1 by omega,
        show (r + 1 + 2) % 3 = r % 3 by omega, unary_succ]
      simp [delimit]
    · have hlt : q.val + 1 < 3 := by
        have := q.isLt
        have hne : q.val ≠ 2 := fun e => h (Fin.ext e)
        omega
      have hv : (q + 1).val = q.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [scan, tallyStep, ite_eq_right h, List.nil_append, ih, hv]
      rw [show r + 1 + q.val = r + (q.val + 1) by omega]

private def lenEq (x y : Bits) : Bool := decide (x.length = y.length)

private theorem polyLenEq {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => lenEq (x s) (y s) := by
  have h := IsPolyTime.combine Bool.and ((polyPair hx hy).comp polyLengthLe)
    ((polyPair hy hx).comp polyLengthLe)
  convert h using 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [lenEq, Function.comp_apply, decide_eq_true_eq, Bool.and_eq_true]
  omega

private def edgeMatches (uv edge : Bits) : Bool :=
  let u := firstFrame uv
  let v := afterFrame uv
  let a := firstFrame edge
  let b := afterFrame edge
  (lenEq u a && lenEq v b) || (lenEq u b && lenEq v a)

private theorem polyMatches : IsPolyTime fun s => edgeMatches (firstFrame s) (afterFrame s) := by
  have hu := polyFirstFrame.comp polyFirstFrame
  have hv := polyFirstFrame.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyLenEq hu ha) (polyLenEq hv hb))
    (IsPolyTime.combine Bool.and (polyLenEq hu hb) (polyLenEq hv ha))

private def cell (ctx : Bits) (s : ℕ) : Bits :=
  let r := tally (firstFrame ctx)
  let t := tally (unary s)
  let sameColor := lenEq (afterFrame r) (afterFrame t)
  let adjacent := anyF edgeMatches (delimit (firstFrame r) ++ firstFrame t) (afterFrame ctx)
  if sameColor && adjacent then delimit (bitEncode ((1, 0) : Energy))
  else delimit (bitEncode ((0, 0) : Energy))

private theorem polyCell : IsPolyTime fun s => cell (afterFrame s) (firstFrame s).length := by
  have ht : IsPolyTime tally := polyScan _ _ _
  have hr := (polyAfterFrame.comp polyFirstFrame).comp ht
  have hs := (polyFirstFrame.comp polyUnary).comp ht
  have hc := polyLenEq (hr.comp polyAfterFrame) (hs.comp polyAfterFrame)
  have ha := polyAnyF (P := edgeMatches) polyMatches
    (polyPack (hr.comp polyFirstFrame) (hs.comp polyFirstFrame))
    (polyAfterFrame.comp polyAfterFrame)
  exact polyIte (IsPolyTime.combine Bool.and hc ha) (polyConst _) (polyConst _)

private theorem cell_eq (es : List Edge) (r s : ℕ) :
    cell (delimit (unary r) ++ edgeStream (edgeBits es)) s =
      delimit (bitEncode (penalty es r s)) := by
  have h (u v : ℕ) :
      anyF edgeMatches (delimit (unary u) ++ unary v) (edgeStream (edgeBits es)) = true ↔
        (u, v) ∈ es ∨ (v, u) ∈ es := by
    rw [edgeStream_encode]
    simp only [anyF, undelimitBlocks_flatten_delimit, List.any_map,
      List.any_eq_true, Function.comp_apply, edgeMatches, edgeCode, firstFrame_delimit,
      afterFrame_delimit, Bool.or_eq_true, Bool.and_eq_true, lenEq, decide_eq_true_eq, unary,
      List.length_replicate]
    constructor
    · rintro ⟨⟨a, b⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (he | he)
      · exact ⟨(u, v), he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(v, u), he, Or.inr ⟨rfl, rfl⟩⟩
  simp only [cell, firstFrame_delimit, afterFrame_delimit, tally_unary, lenEq, length_unary,
    Bool.and_eq_true, decide_eq_true_eq, h, penalty, clash]
  split <;> simp_all

private def row (ctx : Bits) (r : ℕ) : Bits :=
  delimit ((List.range (firstFrame ctx).length).flatMap
    (cell (delimit (unary r) ++ afterFrame ctx)))

private theorem polyRow : IsPolyTime fun s => row (afterFrame s) (firstFrame s).length :=
  (polyIndices (polyAfterFrame.comp polyFirstFrame)
    (polyPack (polyFirstFrame.comp polyUnary) (polyAfterFrame.comp polyAfterFrame))
    polyCell).comp polyDelimit

open TM2Program in
private theorem polyBinary : IsPolyTime fun x : Bits => bitEncode x.length := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := .A) (cO := .O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool) _ (C 710 * X + C 306) rfl
  intro x
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  have ha : S .A = cnt EmitSS.U x.length := by simp [S, cnt]
  obtain ⟨v, U, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false S ha
    (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  refine ⟨v, U, ?_, ?_⟩
  · simpa [S, UnaryNat.component] using hr
  · simpa using ho

private def posBlock (_ : Bits) (r : ℕ) : Bits :=
  delimit (bitEncode (r / 3))

private theorem polyPosBlock :
    IsPolyTime fun s => posBlock (afterFrame s) (firstFrame s).length := by
  have ht : IsPolyTime tally := polyScan _ _ _
  have h := ((((polyFirstFrame.comp polyUnary).comp ht).comp polyFirstFrame).comp
    polyBinary).comp polyDelimit
  convert h using 1
  funext x
  simp only [Function.comp_apply, posBlock, tally_unary, firstFrame_delimit, length_unary]

private def selfBlock : Bits := delimit (bitEncode ((0, 0) : Energy))

private def selfStream : Bits → Bits :=
  scan (fun (_ : Unit) _ => ((), selfBlock)) (fun _ => []) ()

private theorem selfStream_eq (x : Bits) :
    selfStream x = bitEncode (List.replicate x.length ((0, 0) : Energy)) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons, List.replicate_succ, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
    simp only [selfStream, scan] at ih ⊢
    rw [← ih, selfBlock]

private def matrix (graph : Bits) : Bits :=
  let vertices := firstFrame graph
  let rotamers := unary (3 * vertices.length)
  let ctx := delimit rotamers ++ edgeStream (afterFrame graph)
  (List.range rotamers.length).flatMap (row ctx)

private theorem polyRotamers : IsPolyTime fun g : Bits => unary (3 * (firstFrame g).length) := by
  have h := polyFirstFrame.comp (polySize (C 3 * X))
  convert h using 2 with g
  simp [Function.comp_apply, unary]

private def writeInstance (g : Bits) : Bits :=
  let rotamers := unary (3 * (firstFrame g).length)
  delimit (bitEncode (firstFrame g).length) ++
    (delimit ((List.range rotamers.length).flatMap (posBlock [])) ++
      (delimit (selfStream rotamers) ++ (delimit (matrix g) ++ bitEncode ((0, 0) : Energy))))

private theorem polyWrite : IsPolyTime writeInstance :=
  polyPack (polyFirstFrame.comp polyBinary)
    (polyPack (polyIndices polyRotamers (polyConst []) polyPosBlock)
      (polyPack (polyRotamers.comp (polyScan _ _ _))
        (polyPack (polyIndices polyRotamers
          (polyPack polyRotamers (polyAfterFrame.comp (polyScan _ _ _))) polyRow)
          (polyConst _))))

private theorem writeInstance_encode (n : ℕ) (es : List Edge) :
    writeInstance (splitGraph (encodeE n es)) = bitEncode (ofGraph n es) := by
  rw [splitGraph_encode]
  simp only [writeInstance, matrix, ofGraph, firstFrame_delimit, afterFrame_delimit,
    selfStream_eq, length_unary]
  change _ = delimit (bitEncode n) ++
    (delimit (bitEncode ((List.range (3 * n)).map (· / 3))) ++
      (delimit (bitEncode (List.replicate (3 * n) ((0, 0) : Energy))) ++
        (delimit (bitEncode ((List.range (3 * n)).map
          fun r => (List.range (3 * n)).map (penalty es r))) ++ bitEncode ((0, 0) : Energy))))
  have hpos : ((List.range (3 * n)).flatMap (posBlock [])) =
      bitEncode ((List.range (3 * n)).map (· / 3)) := by
    rw [bitEncode_eq_flatMap, List.flatMap_map]
    rfl
  have hrow (r : ℕ) :
      row (delimit (unary (3 * n)) ++ edgeStream (edgeBits es)) r =
        delimit (bitEncode ((List.range (3 * n)).map (penalty es r))) := by
    rw [row, firstFrame_delimit, afterFrame_delimit, bitEncode_eq_flatMap, List.flatMap_map]
    rw [length_unary]
    congr 1
    apply congrArg (List.flatMap · _)
    funext s
    exact cell_eq es r s
  have hmatrix :
      (List.range (3 * n)).flatMap (row (delimit (unary (3 * n)) ++ edgeStream (edgeBits es))) =
        bitEncode ((List.range (3 * n)).map fun r => (List.range (3 * n)).map (penalty es r)) := by
    rw [bitEncode_eq_flatMap, List.flatMap_map]
    apply congrArg (List.flatMap · _)
    funext r
    exact hrow r
  rw [hpos, hmatrix]

/-- **SAT reduces to SIDE-CHAIN POSITIONING (PROTEIN DESIGN).** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Pierce and Winfree (2002); Chazelle, Kingsford and Singh
(2004). -/
public theorem satDec_polyManyOneRed_sideChainPositioning :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sideChainPositioningDec
    := by
  let f := writeInstance ∘ splitGraph
  have hf : IsPolyTime f := (polyScan _ _ _).comp polyWrite
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, he⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  change col3Dec (encodeE n es) = sideChainPositioningDec
    (writeInstance (splitGraph (encodeE n es)))
  rw [writeInstance_encode]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, colorable_iff_exists_colProper he]
  simp only [sideChainPositioningDec, bitDecode_bitEncode, decide_eq_true_eq,
    ofGraph_wellFormed, true_and, feasible_ofGraph he]
  exact and_iff_right (fun e h => ⟨(he e h).1, (he e h).2.1⟩)

end MetaMathlibExt.Complexity.NPComplete.SideChainPositioning
