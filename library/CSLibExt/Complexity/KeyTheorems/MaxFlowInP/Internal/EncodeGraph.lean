/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MaxFlowInP.Internal.GraphBridge
public import CSLibExt.Complexity.KeyTheorems.MaxFlowInP.Internal.PolyOps
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Bitstring encodings of vertices, residual matrices, paths, and initial capacities
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP.Internal

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open Cslib.Algorithms.Lean EdmondsKarp
open scoped BigOperators

/-! ### Basic size and list-encoding lemmas -/

theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha : a < 2 ^ a.size := Nat.lt_size_self a
  have hb : b < 2 ^ b.size := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ max a.size b.size :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : 2 ^ b.size ≤ 2 ^ max a.size b.size :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  omega

private theorem size_le_of_bitDecode_nat {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    n.size ≤ b.length + 1 := by
  have hn := length_normalizeNat_le b
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at hn
  have heq : decodeNat b = n := Option.some.inj h
  rwa [← heq]

private theorem bitEncode_list_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  change (((l₁ ++ l₂).map bitEncode).map delimit).flatten =
    ((l₁.map bitEncode).map delimit).flatten ++ ((l₂.map bitEncode).map delimit).flatten
  simp [List.map_append, List.flatten_append]

theorem bitEncode_list_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  change (([a].map bitEncode).map delimit).flatten = delimit (bitEncode a)
  simp

theorem frameAt_bitEncode_nat (l : List ℕ) {j : ℕ} (hj : j < l.length) :
    frameAt (encodeNat j) (bitEncode l) = encodeNat l[j] := by
  have hu : undelimitBlocks (bitEncode l) = some (l.map encodeNat) :=
    undelimitBlocks_flatten_delimit (l.map encodeNat)
  simp only [frameAt, hu, decode_encodeNat]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem size_le_length_bitEncode_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    a.size ≤ (bitEncode l).length := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    change a.size ≤ (delimit (encodeNat x) ++ bitEncode l).length
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem length_le_length_bitEncode {α : Type} [BitstringEncoding α] (l : List α) :
    l.length ≤ (bitEncode l).length :=
  decoded_list_length_le (bitDecode_bitEncode l)

theorem polyNormalize : IsPolyTime fun s => encodeNat (decodeNat s) := by
  have h : (fun s => encodeNat (decodeNat s)) = normalizeNat :=
    funext fun s => (normalizeNat_eq_encode_decode s).symm
  rw [h]
  exact isPolyTime_normalizeNat

theorem polyCapLin (a b : ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => List.replicate (a * (f s).length + b) false := by
  have hp := polySize (Polynomial.C a * Polynomial.X + Polynomial.C b)
  convert hf.comp hp using 1
  funext s
  simp

theorem polyCapSq (a : ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => List.replicate (a * ((f s).length + 1) ^ 2) false := by
  have hp := polySize (Polynomial.C a * (Polynomial.X + 1) ^ 2)
  convert hf.comp hp using 1
  funext s
  simp

theorem polyCapCube (a : ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => List.replicate (a * ((f s).length + 1) ^ 3) false := by
  have hp := polySize (Polynomial.C a * (Polynomial.X + 1) ^ 3)
  convert hf.comp hp using 1
  funext s
  simp

/-! ### Flat matrix, vector, and path encodings -/

def matList {V : ℕ} (R : ResMat V) : List ℕ :=
  (List.finRange V).flatMap fun u => (List.finRange V).map fun v => R u v

theorem matList_eq {V : ℕ} (R : ResMat V) :
    matList R = (List.finRange V).flatMap fun u => (List.finRange V).map fun v => R u v := by rfl

def matBits {V : ℕ} (R : ResMat V) : Bits :=
  bitEncode (matList R)

theorem matBits_eq {V : ℕ} (R : ResMat V) : matBits R = bitEncode (matList R) := by rfl

def vecList {V : ℕ} (d : Fin V → ℕ) : List ℕ :=
  (List.finRange V).map d

theorem vecList_eq {V : ℕ} (d : Fin V → ℕ) : vecList d = (List.finRange V).map d := by rfl

def vecBits {V : ℕ} (d : Fin V → ℕ) : Bits :=
  bitEncode (vecList d)

theorem vecBits_eq {V : ℕ} (d : Fin V → ℕ) : vecBits d = bitEncode (vecList d) := by rfl

def pathBits {V : ℕ} (p : List (Fin V)) : Bits :=
  bitEncode (p.map Fin.val)

theorem pathBits_eq {V : ℕ} (p : List (Fin V)) : pathBits p = bitEncode (p.map Fin.val) := by rfl

private theorem length_matList {V : ℕ} (R : ResMat V) : (matList R).length = V * V := by
  simp [matList, List.length_flatMap, List.map_const']

private theorem matList_idx_lt {V : ℕ} (R : ResMat V) (u v : Fin V) :
    u.val * V + v.val < (matList R).length := by
  rw [length_matList]
  calc u.val * V + v.val < u.val * V + V := Nat.add_lt_add_left v.isLt _
    _ = (u.val + 1) * V := by rw [Nat.succ_mul]
    _ ≤ V * V := Nat.mul_le_mul_right V u.isLt

private theorem matList_getElem {V : ℕ} (R : ResMat V) (u v : Fin V) :
    (matList R)[u.val * V + v.val]'(matList_idx_lt R u v) = R u v := by
  have aux : ∀ (us : List (Fin V)) (i : ℕ) (hi : i < us.length) (w : Fin V),
      let l := us.flatMap fun x => (List.finRange V).map fun y => R x y
      ∃ hlt : i * V + w.val < l.length, l[i * V + w.val]'hlt = R us[i] w := by
    intro us
    induction us with
    | nil => intro i hi; simp at hi
    | cons a us ih =>
      intro i hi w
      cases i with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        have hlen : ((List.finRange V).map fun y => R a y).length = V := by simp
        have hlt : w.val < ((List.finRange V).map fun y => R a y).length := by omega
        refine ⟨Nat.lt_of_lt_of_le hlt (by simp), ?_⟩
        rw [List.getElem_append_left hlt]
        simp
      | succ i =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        obtain ⟨hlt, heq⟩ := ih i (by simpa using hi) w
        have hlen : ((List.finRange V).map fun y => R a y).length = V := by simp
        have hidx : (i + 1) * V + w.val = V + (i * V + w.val) := by
          rw [Nat.succ_mul]; omega
        refine ⟨by rw [List.length_append, hlen, hidx]; omega, ?_⟩
        rw [List.getElem_append_right (by rw [hlen, hidx]; omega)]
        simpa [hlen, hidx] using heq
  obtain ⟨hlt, heq⟩ := aux (List.finRange V) u.val (by simp) v
  simpa [matList] using heq

theorem mem_matList {V : ℕ} (R : ResMat V) (u v : Fin V) : R u v ∈ matList R := by
  simp [matList]

private theorem length_vecList {V : ℕ} (d : Fin V → ℕ) : (vecList d).length = V := by
  simp [vecList]

private theorem vecList_getElem {V : ℕ} (d : Fin V → ℕ) (u : Fin V) :
    (vecList d)[u.val]'(by rw [length_vecList]; exact u.isLt) = d u := by
  simp [vecList]

theorem frameAt_vecBits {V : ℕ} (d : Fin V → ℕ) (u : Fin V) :
    frameAt (encodeNat u.val) (vecBits d) = encodeNat (d u) := by
  have hlt : u.val < (vecList d).length := by rw [length_vecList]; exact u.isLt
  rw [vecBits, frameAt_bitEncode_nat (vecList d) hlt, vecList_getElem]

def matGet (V_b R_b u_b v_b : Bits) : Bits :=
  frameAt (encodeNat (decodeNat u_b * decodeNat V_b + decodeNat v_b)) R_b

theorem polyMatGet {V_b R_b u_b v_b : Bits → Bits} (hV : IsPolyTime V_b) (hR : IsPolyTime R_b)
    (hu : IsPolyTime u_b) (hv : IsPolyTime v_b) :
    IsPolyTime fun s => matGet (V_b s) (R_b s) (u_b s) (v_b s) := by
  have hidx := polyEncodeAdd (polyEncodeMul hu hV) hv
  have h := polyFrameAt hidx hR
  simpa only [matGet, decode_encodeNat] using h

theorem matGet_matBits {V : ℕ} (R : ResMat V) (u v : Fin V) :
    matGet (encodeNat V) (matBits R) (encodeNat u.val) (encodeNat v.val) = encodeNat (R u v) := by
  simp only [matGet, matBits, decode_encodeNat]
  rw [frameAt_bitEncode_nat (matList R) (matList_idx_lt R u v), matList_getElem]

theorem V_sq_le_length_matBits {V : ℕ} (R : ResMat V) : V * V ≤ (matBits R).length := by
  rw [← length_matList R]
  exact length_le_length_bitEncode (matList R)

theorem V_le_length_matBits {V : ℕ} (R : ResMat V) : V ≤ (matBits R).length := by
  have h := V_sq_le_length_matBits R
  have h1 : V ≤ V * V := Nat.le_mul_self V
  omega

theorem length_matBits_le {V B : ℕ} (R : ResMat V) (hB : ∀ u v, (R u v).size ≤ B) :
    (matBits R).length ≤ V * V * (2 * B + 1) := by
  have h := list_nat_encode_length_le (matList R) B fun a ha => by
    simp only [matList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ha
    obtain ⟨u, v, rfl⟩ := ha
    exact hB u v
  rwa [length_matList] at h

theorem length_vecBits_le {V B : ℕ} (d : Fin V → ℕ) (hB : ∀ u, (d u).size ≤ B) :
    (vecBits d).length ≤ V * (2 * B + 1) := by
  have h := list_nat_encode_length_le (vecList d) B fun a ha => by
    simp only [vecList, List.mem_map, List.mem_finRange, true_and] at ha
    obtain ⟨u, rfl⟩ := ha
    exact hB u
  rwa [length_vecList] at h

/-! ### Testing whether an ordered pair is an edge of an encoded path -/

private def hasEdgeState (u v : Bits) (found : Bool) (rem : Bits) : Bits :=
  delimit u ++ (delimit v ++ (delimit [found] ++ rem))

private def hasEdgeStep (s : Bits) : Bits :=
  let u := firstFrame s
  let v := firstFrame (afterFrame s)
  let found := (firstFrame (afterFrame (afterFrame s))).headD false
  let rem := afterFrame (afterFrame (afterFrame s))
  if rem.isEmpty || (afterFrame rem).isEmpty then s
  else
    let a := firstFrame rem
    let b := firstFrame (afterFrame rem)
    let hit := decide (decodeNat a = decodeNat u) && decide (decodeNat b = decodeNat v)
    hasEdgeState u v (found || hit) (afterFrame rem)

private theorem length_hasEdgeStep_le (s : Bits) : (hasEdgeStep s).length ≤ s.length + 5 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  have h3 := length_frames (afterFrame (afterFrame s))
  have h4 := length_afterFrame_le (afterFrame (afterFrame (afterFrame s)))
  simp only [hasEdgeStep]
  split
  · omega
  · simp only [hasEdgeState, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega

private theorem polyHasEdgeStep : IsPolyTime hasEdgeStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu := hF
  have hv := hA.comp hF
  have hfound := polyHead ((hA.comp hA).comp hF)
  have hrem := (hA.comp hA).comp hA
  have hstop := combine Bool.or (hrem.comp polyIsEmpty) ((hrem.comp hA).comp polyIsEmpty)
  have hhit := combine Bool.and (polyNatEq (hrem.comp hF) hu)
    (polyNatEq ((hrem.comp hA).comp hF) hv)
  have hbit : IsPolyTime fun s => [(firstFrame (afterFrame (afterFrame s))).headD false ||
      (decide (decodeNat (firstFrame (afterFrame (afterFrame (afterFrame s)))) =
        decodeNat (firstFrame s)) &&
      decide (decodeNat (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))) =
        decodeNat (firstFrame (afterFrame s))))] :=
    (combine Bool.or hfound hhit).comp PHCollapse.polyEncode
  exact polyIte hstop polyId (polyPack hu (polyPack hv (polyPack hbit (hrem.comp hA))))

def hasPathEdge (u v p : Bits) : Bool :=
  let s₀ := hasEdgeState u v false p
  (firstFrame (afterFrame (afterFrame (hasEdgeStep^[(bitEncode s₀).length + 1] s₀)))).headD false

theorem polyHasPathEdge {u v p : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (hp : IsPolyTime p) :
    IsPolyTime fun s => hasPathEdge (u s) (v s) (p s) := by
  have hs0 : IsPolyTime fun s => hasEdgeState (u s) (v s) false (p s) :=
    polyPack hu (polyPack hv (polyPack (polyConst [false]) hp))
  have hiter := polyHasEdgeStep.iterate 15 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_hasEdgeStep_le s
    omega
  have h := (hs0.comp hiter).comp
    (polyHead (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)))
  exact h

private theorem afterFrame_delimit_nil (p : Bits) : afterFrame (delimit p) = [] := by
  simpa using afterFrame_delimit p []

private theorem hasEdgeStep_iterate (u v : ℕ) :
    ∀ (k : ℕ) (p : List ℕ) (found : Bool), p.length ≤ k →
      (firstFrame (afterFrame (afterFrame (hasEdgeStep^[k]
        (hasEdgeState (encodeNat u) (encodeNat v) found (bitEncode p)))))).headD false =
      (found || decide ((u, v) ∈ pathEdges p)) := by
  intro k
  induction k with
  | zero =>
    intro p found hp
    obtain rfl : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hasEdgeState, pathEdges]
  | succ k ih =>
    intro p found hp
    cases p with
    | nil =>
      have hfix : hasEdgeStep (hasEdgeState (encodeNat u) (encodeNat v) found
          (bitEncode ([] : List ℕ))) =
          hasEdgeState (encodeNat u) (encodeNat v) found (bitEncode ([] : List ℕ)) := by
        rw [bitEncode_list_nil]
        simp [hasEdgeStep, hasEdgeState, afterFrame_delimit_nil]
      rw [Function.iterate_fixed hfix]
      simp [hasEdgeState, pathEdges]
    | cons x rest =>
      cases rest with
      | nil =>
        have hfix : hasEdgeStep (hasEdgeState (encodeNat u) (encodeNat v) found (bitEncode [x])) =
            hasEdgeState (encodeNat u) (encodeNat v) found (bitEncode [x]) := by
          rw [bitEncode_list_singleton]
          simp [hasEdgeStep, hasEdgeState, afterFrame_delimit_nil]
        rw [Function.iterate_fixed hfix]
        simp [hasEdgeState, pathEdges]
      | cons y tail =>
        have hne1 : (bitEncode (x :: y :: tail)).isEmpty = false := by
          change (delimit (encodeNat x) ++ bitEncode (y :: tail)).isEmpty = false
          cases encodeNat x <;> simp [delimit]
        have hne2 : (afterFrame (bitEncode (x :: y :: tail))).isEmpty = false := by
          change (afterFrame (delimit (encodeNat x) ++
            (delimit (encodeNat y) ++ bitEncode tail))).isEmpty = false
          rw [afterFrame_delimit]
          cases encodeNat y <;> simp [delimit]
        have hstep : hasEdgeStep (hasEdgeState (encodeNat u) (encodeNat v) found
            (bitEncode (x :: y :: tail))) =
            hasEdgeState (encodeNat u) (encodeNat v)
              (found || (decide (x = u) && decide (y = v))) (bitEncode (y :: tail)) := by
          simp only [hasEdgeStep, hasEdgeState, firstFrame_delimit, afterFrame_delimit,
            hne1, hne2, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
          change hasEdgeState (encodeNat u) (encodeNat v)
            (found || (decide (decodeNat (firstFrame (delimit (encodeNat x) ++
              (delimit (encodeNat y) ++ bitEncode tail))) = decodeNat (encodeNat u)) &&
            decide (decodeNat (firstFrame (afterFrame (delimit (encodeNat x) ++
              (delimit (encodeNat y) ++ bitEncode tail)))) = decodeNat (encodeNat v))))
            (afterFrame (delimit (encodeNat x) ++ (delimit (encodeNat y) ++ bitEncode tail))) = _
          simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
          rfl
        have hp' : (y :: tail).length ≤ k := by
          simp only [List.length_cons] at hp ⊢
          omega
        rw [Function.iterate_succ_apply, hstep, ih (y :: tail) _ hp']
        rw [Bool.eq_iff_iff]
        simp only [pathEdges, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.mem_cons, Prod.mk.injEq]
        tauto

private theorem mem_pathEdges_map_val {V : ℕ} (p : List (Fin V)) (u v : Fin V) :
    (u.val, v.val) ∈ pathEdges (p.map Fin.val) ↔ (u, v) ∈ pathEdges p := by
  induction p with
  | nil => simp [pathEdges]
  | cons a p ih =>
    cases p with
    | nil => simp [pathEdges]
    | cons b p =>
      change (u.val, v.val) ∈ (a.val, b.val) :: pathEdges ((b :: p).map Fin.val) ↔
        (u, v) ∈ (a, b) :: pathEdges (b :: p)
      simp only [List.mem_cons, Prod.mk.injEq, Fin.ext_iff, ih]

theorem hasPathEdge_pathBits {V : ℕ} (u v : Fin V) (p : List (Fin V)) :
    hasPathEdge (encodeNat u.val) (encodeNat v.val) (pathBits p) =
      decide ((u, v) ∈ pathEdges p) := by
  unfold hasPathEdge pathBits
  have hk : (p.map Fin.val).length ≤
      (bitEncode (hasEdgeState (encodeNat u.val) (encodeNat v.val) false
        (bitEncode (p.map Fin.val)))).length + 1 := by
    have hlen := length_le_length_bitEncode (p.map Fin.val)
    rw [length_bitEncode_bits]
    simp only [hasEdgeState, List.length_append, length_delimit]
    omega
  rw [hasEdgeStep_iterate u.val v.val _ (p.map Fin.val) false hk, Bool.false_or]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact mem_pathEdges_map_val p u v

/-! ### Active vertex compression and frame counting on bit strings -/

private def addIfNewBits (v_b acc : Bits) : Bits :=
  if anyF (fun t x => decide (decodeNat t = decodeNat x)) v_b acc then acc
  else acc ++ delimit (encodeNat (decodeNat v_b))

private theorem polyAddIfNewBits {v_b acc : Bits → Bits} (hv : IsPolyTime v_b)
    (hacc : IsPolyTime acc) : IsPolyTime fun s => addIfNewBits (v_b s) (acc s) := by
  have hmem := polyAnyF (P := fun t x => decide (decodeNat t = decodeNat x))
    (polyNatEq polyFirstFrame polyAfterFrame) hv hacc
  exact polyIte hmem hacc (polyAppend hacc ((hv.comp polyNormalize).comp polyDelimit))

private theorem addIfNewBits_spec (vs : List ℕ) (v_b : Bits) :
    addIfNewBits v_b (bitEncode vs) = bitEncode (addIfNew vs (decodeNat v_b)) := by
  have hany : anyF (fun t x => decide (decodeNat t = decodeNat x)) v_b (bitEncode vs) =
      decide (decodeNat v_b ∈ vs) := by
    rw [anyF_decode (Q := fun a => decide (decodeNat v_b = a)) (bitDecode_bitEncode vs)
      (fun b a h => by simp [Option.some.inj h])]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro h; exact ⟨decodeNat v_b, h, rfl⟩
  unfold addIfNewBits
  rw [hany, addIfNew_eq]
  by_cases h : decodeNat v_b ∈ vs
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, bitEncode_list_append,
      bitEncode_list_singleton, BinaryNatEncoding.bitEncode_nat]

private def activeVertsBody (_ e acc : Bits) : Bits :=
  addIfNewBits (firstFrame (afterFrame e)) (addIfNewBits (firstFrame e) acc)

def activeVertsBits (E_b s_b t_b : Bits) : Bits :=
  let s := delimit E_b ++ (delimit s_b ++ t_b)
  foldFrames activeVertsBody (List.replicate (16 * s.length + 64) false) [] E_b
    (delimit (encodeNat (decodeNat s_b)) ++ delimit (encodeNat (decodeNat t_b)))

theorem polyActiveVertsBits {E_b s_b t_b : Bits → Bits} (hE : IsPolyTime E_b)
    (hs : IsPolyTime s_b) (ht : IsPolyTime t_b) :
    IsPolyTime fun x => activeVertsBits (E_b x) (s_b x) (t_b x) := by
  have hs' := polyPack hE (polyPack hs ht)
  have hcap := polyCapLin 16 64 hs'
  have hbody : IsPolyTime fun z =>
      activeVertsBody (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
    have he := polyAfterFrame.comp polyFirstFrame
    have hacc := polyAfterFrame.comp polyAfterFrame
    exact polyAddIfNewBits (he.comp (polyAfterFrame.comp polyFirstFrame))
      (polyAddIfNewBits (he.comp polyFirstFrame) hacc)
  have hinit := polyAppend ((hs.comp polyNormalize).comp polyDelimit)
    ((ht.comp polyNormalize).comp polyDelimit)
  exact polyFoldFrames hbody hcap (polyConst []) hE hinit

private theorem length_addIfNew_bitEncode (vs : List ℕ) (v_b : Bits) :
    (bitEncode (addIfNew vs (decodeNat v_b))).length ≤
      (bitEncode vs).length + 2 * v_b.length + 3 := by
  rw [addIfNew_eq]
  split
  · omega
  · rw [bitEncode_list_append, bitEncode_list_singleton, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    have hsz : (decodeNat v_b).size ≤ v_b.length + 1 := size_le_of_bitDecode_nat rfl
    omega

theorem activeVertsBits_spec {E_b s_b t_b : Bits} {E : List (ℕ × ℕ × ℕ)} {s t : ℕ}
    (hE : bitDecode E_b = some E) (hs : bitDecode s_b = some s) (ht : bitDecode t_b = some t) :
    activeVertsBits E_b s_b t_b = bitEncode (activeVerts E s t) := by
  have hs' : decodeNat s_b = s := Option.some.inj hs
  have ht' : decodeNat t_b = t := Option.some.inj ht
  change (undelimitBlocks E_b).bind (List.mapM bitDecode) = some E at hE
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hE
  have hEb : E_b = (bs.map delimit).flatten := blocks_decode_sound hb
  have hfor := List.mapM_eq_some_iff_forall₂.mp hm
  have hlenE : bs.length ≤ E_b.length := blocks_length_le hb
  have hstep_eq : ∀ (xs : List Bits) (es : List (ℕ × ℕ × ℕ)) (init : List ℕ),
      List.Forall₂ (fun b e => bitDecode b = some e) xs es →
      xs.foldl (fun acc b => activeVertsBody [] b acc) (bitEncode init) =
        bitEncode (es.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) init) ∧
      (bitEncode (es.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) init)).length ≤
        (bitEncode init).length + 6 * (xs.map delimit).flatten.length := by
    intro xs es init hf
    induction hf generalizing init with
    | nil => simp
    | @cons b e xs es hbe _ ih =>
      obtain ⟨hu, hrest⟩ := decode_pair_fields hbe
      obtain ⟨hv, -⟩ := decode_pair_fields hrest
      have hu' : decodeNat (firstFrame b) = e.1 := Option.some.inj hu
      have hv' : decodeNat (firstFrame (afterFrame b)) = e.2.1 := Option.some.inj hv
      have hbody_eq : activeVertsBody [] b (bitEncode init) =
          bitEncode (addIfNew (addIfNew init e.1) e.2.1) := by
        simp only [activeVertsBody, addIfNewBits_spec, hu', hv']
      obtain ⟨h1, h2⟩ := ih (addIfNew (addIfNew init e.1) e.2.1)
      have hb1 := length_frames b
      have hb2 := length_frames (afterFrame b)
      have hl1 := length_addIfNew_bitEncode init (firstFrame b)
      have hl2 := length_addIfNew_bitEncode (addIfNew init e.1) (firstFrame (afterFrame b))
      rw [hu'] at hl1
      rw [hv'] at hl2
      refine ⟨by simpa [hbody_eq] using h1, ?_⟩
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons, List.length_append,
        length_delimit] at h2 ⊢
      omega
  have hinit_eq : delimit (encodeNat (decodeNat s_b)) ++ delimit (encodeNat (decodeNat t_b)) =
      bitEncode ([s, t] : List ℕ) := by
    rw [hs', ht']
    change delimit (encodeNat s) ++ delimit (encodeNat t) =
      delimit (encodeNat s) ++ (delimit (encodeNat t) ++ [])
    simp
  have hinit_len : (bitEncode ([s, t] : List ℕ)).length ≤ 2 * s_b.length + 2 * t_b.length + 6 := by
    rw [← hinit_eq, List.length_append, length_delimit, length_delimit,
      BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat]
    have h1 := size_le_of_bitDecode_nat hs
    have h2 := size_le_of_bitDecode_nat ht
    rw [hs', ht']
    omega
  set w := delimit E_b ++ (delimit s_b ++ t_b)
  have hwlen : w.length = 2 * E_b.length + 1 + (2 * s_b.length + 1 + t_b.length) := by
    simp [w, List.length_append, length_delimit]
  unfold activeVertsBits
  dsimp only
  change foldFrames activeVertsBody (List.replicate (16 * w.length + 64) false) [] E_b _ = _
  rw [hinit_eq, hEb]
  rw [foldFrames_spec activeVertsBody _ [] bs (bitEncode [s, t])]
  · rw [activeVerts_eq]
    exact (hstep_eq bs E [s, t] hfor).1
  · simp only [List.length_replicate, hwlen]; omega
  · intro k hk
    have hfor_take := List.forall₂_take k hfor
    have hacc_len := (hstep_eq (bs.take k) (E.take k) [s, t] hfor_take).2
    rw [(hstep_eq (bs.take k) (E.take k) [s, t] hfor_take).1]
    have htake_drop : ((bs.take k).map delimit).flatten.length +
        ((bs.drop k).map delimit).flatten.length = E_b.length := by
      rw [hEb, ← List.length_append, ← List.flatten_append, ← List.map_append,
        List.take_append_drop]
    simp only [foldFramesState_eq, List.length_replicate, List.length_append,
      length_delimit, List.length_nil, hwlen]
    omega

private def countFramesBody (_ _ acc : Bits) : Bits :=
  encodeNat (decodeNat acc + 1)

def countFramesBits (xs : Bits) : Bits :=
  foldFrames countFramesBody (List.replicate (16 * xs.length + 32) false) [] xs []

theorem polyCountFramesBits {xs : Bits → Bits} (hxs : IsPolyTime xs) :
    IsPolyTime fun s => countFramesBits (xs s) := by
  have hcap := polyCapLin 16 32 hxs
  have hbody : IsPolyTime fun z =>
      countFramesBody (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
    have h := polyEncodeAdd (polyAfterFrame.comp polyAfterFrame) (polyConst [true])
    simpa only [countFramesBody, Function.comp_apply, show decodeNat [true] = 1 from rfl] using h
  exact polyFoldFrames hbody hcap (polyConst []) hxs (polyConst [])

theorem countFramesBits_bitEncode {α : Type} [BitstringEncoding α] (l : List α) :
    countFramesBits (bitEncode l) = encodeNat l.length := by
  set bs := l.map bitEncode
  have hlen : bs.length = l.length := by simp [bs]
  have hle : bs.length ≤ (bitEncode l).length := by
    rw [hlen]; exact length_le_length_bitEncode l
  have hfold : ∀ (xs : List Bits) (n : ℕ),
      xs.foldl (fun acc _ => encodeNat (decodeNat acc + 1)) (encodeNat n) =
        encodeNat (n + xs.length) := by
    intro xs
    induction xs with
    | nil => intro n; simp
    | cons _ xs ih =>
      intro n
      simp only [List.foldl_cons, decode_encodeNat, ih, List.length_cons]
      congr 1; omega
  have hbl : bitEncode l = (bs.map delimit).flatten := rfl
  unfold countFramesBits
  rw [hbl]
  rw [foldFrames_spec countFramesBody _ [] bs []]
  · change bs.foldl (fun acc _ => encodeNat (decodeNat acc + 1)) (encodeNat 0) = encodeNat l.length
    simpa [hlen] using hfold bs 0
  · simp only [List.length_replicate, ← hbl]; omega
  · intro k hk
    have htake : (bs.take k).length = k := List.length_take_of_le hk
    have hf : (bs.take k).foldl (fun acc b => countFramesBody [] b acc) [] = encodeNat k := by
      change (bs.take k).foldl (fun acc _ => encodeNat (decodeNat acc + 1)) (encodeNat 0) = _
      simpa [htake] using hfold (bs.take k) 0
    rw [hf]
    have hdrop : ((bs.drop k).map delimit).flatten.length ≤ (bitEncode l).length := by
      have hsplit : ((bs.take k).map delimit).flatten.length +
          ((bs.drop k).map delimit).flatten.length = (bitEncode l).length := by
        rw [← List.length_append, ← List.flatten_append, ← List.map_append, List.take_append_drop]
        rfl
      omega
    have hk_sz : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [foldFramesState_eq, List.length_replicate, List.length_append, length_delimit,
      List.length_nil, BinaryNatEncoding.length_encodeNat, ← hbl]
    omega

/-! ### Building the compressed `V × V` capacity matrix -/

private def sumEdgeCapBody (ctx e acc : Bits) : Bits :=
  let u := firstFrame ctx
  let v := afterFrame ctx
  let eu := firstFrame e
  let ev := firstFrame (afterFrame e)
  let ec := afterFrame (afterFrame e)
  if decide (decodeNat eu = decodeNat u) && decide (decodeNat ev = decodeNat v) then
    encodeNat (decodeNat acc + decodeNat ec)
  else acc

private def sumEdgeCapBits (E_b u_b v_b : Bits) : Bits :=
  let s := delimit E_b ++ (delimit u_b ++ v_b)
  foldFrames sumEdgeCapBody (List.replicate (16 * s.length + 32) false)
    (delimit u_b ++ v_b) E_b []

private theorem polySumEdgeCapBits {E_b u_b v_b : Bits → Bits} (hE : IsPolyTime E_b)
    (hu : IsPolyTime u_b) (hv : IsPolyTime v_b) :
    IsPolyTime fun x => sumEdgeCapBits (E_b x) (u_b x) (v_b x) := by
  have hs := polyPack hE (polyPack hu hv)
  have hcap := polyCapLin 16 32 hs
  have hbody : IsPolyTime fun z =>
      sumEdgeCapBody (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
    have hctx := polyFirstFrame
    have he := polyAfterFrame.comp polyFirstFrame
    have hacc := polyAfterFrame.comp polyAfterFrame
    have hcond := combine Bool.and
      (polyNatEq (he.comp polyFirstFrame) (hctx.comp polyFirstFrame))
      (polyNatEq (he.comp (polyAfterFrame.comp polyFirstFrame)) (hctx.comp polyAfterFrame))
    exact polyIte hcond (polyEncodeAdd hacc (he.comp (polyAfterFrame.comp polyAfterFrame))) hacc
  exact polyFoldFrames hbody hcap (polyPack hu hv) hE (polyConst [])

private theorem sum_edges_size_le {E_b : Bits} {E : List (ℕ × ℕ × ℕ)}
    (hE : bitDecode E_b = some E) (f : ℕ × ℕ × ℕ → ℕ) (hf : ∀ e ∈ E, f e ≤ e.2.2) :
    (E.map f).sum.size ≤ E_b.length + E.length := by
  have aux : ∀ (xs : List Bits) (es : List (ℕ × ℕ × ℕ)),
      List.Forall₂ (fun b e => bitDecode b = some e) xs es →
      (∀ e ∈ es, f e ≤ e.2.2) →
      (es.map f).sum.size ≤ (xs.map delimit).flatten.length + es.length := by
    intro xs es hfor hle
    induction hfor with
    | nil => simp
    | @cons b e xs es hbe _ ih =>
      obtain ⟨-, hrest⟩ := decode_pair_fields hbe
      obtain ⟨-, hc⟩ := decode_pair_fields hrest
      have hcsz : e.2.2.size ≤ (afterFrame (afterFrame b)).length + 1 :=
        size_le_of_bitDecode_nat hc
      have hfsz : (f e).size ≤ b.length + 1 := by
        have h1 := Nat.size_le_size (hle e List.mem_cons_self)
        have h2 := length_afterFrame_le b
        have h3 := length_afterFrame_le (afterFrame b)
        omega
      have hih := ih fun e' he' => hle e' (List.mem_cons_of_mem _ he')
      have hadd := size_add_le (f e) (es.map f).sum
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
        length_delimit, List.length_cons]
      omega
  change (undelimitBlocks E_b).bind (List.mapM bitDecode) = some E at hE
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hE
  rw [blocks_decode_sound hb]
  exact aux bs E (List.mapM_eq_some_iff_forall₂.mp hm) hf

private theorem sumEdgeCapBits_spec {E_b : Bits} {E : List (ℕ × ℕ × ℕ)}
    (hE : bitDecode E_b = some E) (u v : ℕ) :
    sumEdgeCapBits E_b (encodeNat u) (encodeNat v) =
      encodeNat ((E.map fun e => if e.1 = u ∧ e.2.1 = v then e.2.2 else 0).sum) := by
  change (undelimitBlocks E_b).bind (List.mapM bitDecode) = some E at hE
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hE
  have hEb : E_b = (bs.map delimit).flatten := blocks_decode_sound hb
  have hfor := List.mapM_eq_some_iff_forall₂.mp hm
  have hlenE : bs.length ≤ E_b.length := blocks_length_le hb
  let ctx := delimit (encodeNat u) ++ encodeNat v
  have hfold : ∀ (xs : List Bits) (es : List (ℕ × ℕ × ℕ)) (acc : ℕ),
      List.Forall₂ (fun b e => bitDecode b = some e) xs es →
      xs.foldl (fun a b => sumEdgeCapBody ctx b a) (encodeNat acc) =
        encodeNat (acc + (es.map fun e => if e.1 = u ∧ e.2.1 = v then e.2.2 else 0).sum) := by
    intro xs es acc hf
    induction hf generalizing acc with
    | nil => simp
    | @cons b e xs es hbe _ ih =>
      obtain ⟨hu, hrest⟩ := decode_pair_fields hbe
      obtain ⟨hv, hc⟩ := decode_pair_fields hrest
      have hu' : decodeNat (firstFrame b) = e.1 := Option.some.inj hu
      have hv' : decodeNat (firstFrame (afterFrame b)) = e.2.1 := Option.some.inj hv
      have hc' : decodeNat (afterFrame (afterFrame b)) = e.2.2 := Option.some.inj hc
      have hbody : sumEdgeCapBody ctx b (encodeNat acc) =
          encodeNat (acc + if e.1 = u ∧ e.2.1 = v then e.2.2 else 0) := by
        simp only [sumEdgeCapBody, ctx, firstFrame_delimit, afterFrame_delimit, hu', hv', hc',
          decode_encodeNat]
        by_cases h : e.1 = u ∧ e.2.1 = v <;> simp [h]
      simp only [List.foldl_cons, hbody, ih, List.map_cons, List.sum_cons, Nat.add_assoc]
  set s := delimit E_b ++ ctx
  have hslen : s.length = 2 * E_b.length + 1 + ctx.length := by
    simp [s, List.length_append, length_delimit]
  have hz : ([] : Bits) = encodeNat 0 := rfl
  unfold sumEdgeCapBits
  dsimp only
  change foldFrames sumEdgeCapBody (List.replicate (16 * s.length + 32) false) ctx E_b [] = _
  rw [hEb, hz, foldFrames_spec sumEdgeCapBody _ ctx bs (encodeNat 0)]
  · simpa using hfold bs E 0 hfor
  · simp only [List.length_replicate, hslen]; omega
  · intro k hk
    have hft := List.forall₂_take k hfor
    rw [hfold (bs.take k) (E.take k) 0 hft, Nat.zero_add]
    have hsz : (((E.take k).map fun e : ℕ × ℕ × ℕ =>
        if e.1 = u ∧ e.2.1 = v then e.2.2 else 0).sum).size ≤
        E_b.length + E.length := by
      have hszE := sum_edges_size_le (E_b := E_b) (by
        change (undelimitBlocks E_b).bind (List.mapM bitDecode) = some E
        rw [hb, Option.bind_some]; exact hm)
        (fun e : ℕ × ℕ × ℕ => if e.1 = u ∧ e.2.1 = v then e.2.2 else 0)
        (fun e _ => by split <;> omega)
      have hle_sum : ((E.take k).map fun e => if e.1 = u ∧ e.2.1 = v then e.2.2 else 0).sum ≤
          (E.map fun e => if e.1 = u ∧ e.2.1 = v then e.2.2 else 0).sum := by
        have := List.take_append_drop k E
        conv_rhs => rw [← this, List.map_append, List.sum_append]
        omega
      exact le_trans (Nat.size_le_size hle_sum) hszE
    have hElen : E.length ≤ E_b.length := by
      rw [← hfor.length_eq]; exact hlenE
    have hdrop : ((bs.drop k).map delimit).flatten.length ≤ E_b.length := by
      have hsplit : ((bs.take k).map delimit).flatten.length +
          ((bs.drop k).map delimit).flatten.length = E_b.length := by
        rw [hEb, ← List.length_append, ← List.flatten_append, ← List.map_append,
          List.take_append_drop]
      omega
    simp only [foldFramesState_eq, List.length_replicate, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat, hslen]
    omega

private def compCapRowBody (ctx v_b acc : Bits) : Bits :=
  let E_b := firstFrame ctx
  let vs_b := firstFrame (afterFrame ctx)
  let u_b := afterFrame (afterFrame ctx)
  acc ++ delimit (sumEdgeCapBits E_b (frameAt u_b vs_b) (frameAt v_b vs_b))

private def compCapRowBits (E_b vs_b V_b u_b : Bits) : Bits :=
  let s := delimit E_b ++ (delimit vs_b ++ (delimit V_b ++ u_b))
  foldNat compCapRowBody (List.replicate (16 * (s.length + 1) ^ 2) false)
    (delimit E_b ++ (delimit vs_b ++ u_b)) V_b []

private theorem polyCompCapRowBits {E_b vs_b V_b u_b : Bits → Bits} (hE : IsPolyTime E_b)
    (hvs : IsPolyTime vs_b) (hV : IsPolyTime V_b) (hu : IsPolyTime u_b) :
    IsPolyTime fun x => compCapRowBits (E_b x) (vs_b x) (V_b x) (u_b x) := by
  have hs := polyPack hE (polyPack hvs (polyPack hV hu))
  have hcap := polyCapSq 16 hs
  have hbody : IsPolyTime fun z =>
      compCapRowBody (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
    have hctx := polyFirstFrame
    have hv := polyAfterFrame.comp polyFirstFrame
    have hacc := polyAfterFrame.comp polyAfterFrame
    have hE' := hctx.comp polyFirstFrame
    have hvs' := hctx.comp (polyAfterFrame.comp polyFirstFrame)
    have hu' := hctx.comp (polyAfterFrame.comp polyAfterFrame)
    have h := polyAppend hacc
      ((polySumEdgeCapBits hE' (polyFrameAt hu' hvs') (polyFrameAt hv hvs')).comp polyDelimit)
    simpa only [compCapRowBody, Function.comp_def] using h
  exact polyFoldNat (body := compCapRowBody) hbody hcap
    (polyPack hE (polyPack hvs hu)) hV (polyConst [])

private theorem compCapRowBits_spec {E_b : Bits} {E : List (ℕ × ℕ × ℕ)}
    (hE : bitDecode E_b = some E) (vs : List ℕ) (u : Fin vs.length) :
    compCapRowBits E_b (bitEncode vs) (encodeNat vs.length) (encodeNat u.val) =
      bitEncode ((List.finRange vs.length).map fun v => compCap E vs u v) := by
  let ctx := delimit E_b ++ (delimit (bitEncode vs) ++ encodeNat u.val)
  set s := delimit E_b ++
    (delimit (bitEncode vs) ++ (delimit (encodeNat vs.length) ++ encodeNat u.val))
  have hVle : vs.length ≤ (bitEncode vs).length := length_le_length_bitEncode vs
  have hslen : s.length = 2 * E_b.length + 1 +
      (2 * (bitEncode vs).length + 1 + (2 * vs.length.size + 1 + u.val.size)) := by
    simp [s, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hElen : E.length ≤ E_b.length := decoded_list_length_le hE
  have hcap_sz (v : Fin vs.length) : (compCap E vs u v).size ≤ 2 * E_b.length := by
    have h := sum_edges_size_le hE (fun e => if e.1 = vs[u] ∧ e.2.1 = vs[v] then e.2.2 else 0)
      (fun e _ => by split <;> omega)
    rw [← compCap_eq] at h
    omega
  have hfold : ∀ m (hm : m ≤ vs.length),
      (List.range m).foldl (fun acc j => compCapRowBody ctx (encodeNat j) acc) [] =
        bitEncode (((List.finRange vs.length).take m).map fun v => compCap E vs u v) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hmlt : m < vs.length := by omega
      have htake : (List.finRange vs.length).take (m + 1) =
          (List.finRange vs.length).take m ++ [⟨m, hmlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmlt])]
        simp
      rw [htake, List.map_append, List.map_singleton, bitEncode_list_append,
        bitEncode_list_singleton]
      simp only [compCapRowBody, ctx, firstFrame_delimit, afterFrame_delimit,
        frameAt_bitEncode_nat vs u.isLt, frameAt_bitEncode_nat vs hmlt,
        sumEdgeCapBits_spec hE, BinaryNatEncoding.bitEncode_nat, compCap_eq]
      rfl
  unfold compCapRowBits
  dsimp only
  change foldNat compCapRowBody (List.replicate (16 * (s.length + 1) ^ 2) false)
    ctx (encodeNat vs.length) [] = _
  rw [foldNat_spec compCapRowBody _ ctx (encodeNat vs.length) []]
  · rw [decode_encodeNat, hfold vs.length le_rfl, List.take_of_length_le (by simp)]
  · rw [decode_encodeNat]
    simp only [List.length_replicate]
    nlinarith
  · intro m hm
    rw [decode_encodeNat] at hm
    rw [hfold m hm]
    have hacc : (bitEncode (((List.finRange vs.length).take m).map fun v =>
        compCap E vs u v)).length ≤ vs.length * (4 * E_b.length + 1) := by
      have h1 := list_nat_encode_length_le
        (((List.finRange vs.length).take m).map fun v => compCap E vs u v) (2 * E_b.length)
        fun a ha => by
          obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
          exact hcap_sz v
      rw [show 2 * (2 * E_b.length) + 1 = 4 * E_b.length + 1 by omega] at h1
      have h2 : (((List.finRange vs.length).take m).map fun v => compCap E vs u v).length ≤
          vs.length := by
        simp
      exact le_trans h1 (Nat.mul_le_mul_right _ h2)
    have hmsz : m.size ≤ vs.length.size := Nat.size_le_size hm
    have hctx_len : ctx.length ≤ s.length := by
      simp only [ctx, s, List.length_append, length_delimit]; omega
    simp only [foldNatState_eq, List.length_replicate, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat]
    nlinarith

private def compCapBody (ctx u_b acc : Bits) : Bits :=
  let E_b := firstFrame ctx
  let vs_b := firstFrame (afterFrame ctx)
  let V_b := afterFrame (afterFrame ctx)
  acc ++ compCapRowBits E_b vs_b V_b u_b

def compCapBits (E_b vs_b V_b : Bits) : Bits :=
  let s := delimit E_b ++ (delimit vs_b ++ V_b)
  foldNat compCapBody (List.replicate (16 * (s.length + 1) ^ 3) false) s V_b []

theorem polyCompCapBits {E_b vs_b V_b : Bits → Bits} (hE : IsPolyTime E_b)
    (hvs : IsPolyTime vs_b) (hV : IsPolyTime V_b) :
    IsPolyTime fun x => compCapBits (E_b x) (vs_b x) (V_b x) := by
  have hs := polyPack hE (polyPack hvs hV)
  have hcap := polyCapCube 16 hs
  have hbody : IsPolyTime fun z =>
      compCapBody (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
    have hctx := polyFirstFrame
    have hu := polyAfterFrame.comp polyFirstFrame
    have hacc := polyAfterFrame.comp polyAfterFrame
    exact polyAppend hacc (polyCompCapRowBits (hctx.comp polyFirstFrame)
      (hctx.comp (polyAfterFrame.comp polyFirstFrame))
      (hctx.comp (polyAfterFrame.comp polyAfterFrame)) hu)
  exact polyFoldNat hbody hcap hs hV (polyConst [])

theorem compCapBits_spec {E_b : Bits} {E : List (ℕ × ℕ × ℕ)} (hE : bitDecode E_b = some E)
    (vs : List ℕ) :
    compCapBits E_b (bitEncode vs) (encodeNat vs.length) = matBits (compCap E vs) := by
  set s := delimit E_b ++ (delimit (bitEncode vs) ++ encodeNat vs.length)
  have hVle : vs.length ≤ (bitEncode vs).length := length_le_length_bitEncode vs
  have hslen : s.length = 2 * E_b.length + 1 +
      (2 * (bitEncode vs).length + 1 + vs.length.size) := by
    simp [s, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hElen : E.length ≤ E_b.length := decoded_list_length_le hE
  have hcap_sz (u v : Fin vs.length) : (compCap E vs u v).size ≤ 2 * E_b.length := by
    have h := sum_edges_size_le hE (fun e => if e.1 = vs[u] ∧ e.2.1 = vs[v] then e.2.2 else 0)
      (fun e _ => by split <;> omega)
    rw [← compCap_eq] at h
    omega
  have hfold : ∀ m (hm : m ≤ vs.length),
      (List.range m).foldl (fun acc j => compCapBody s (encodeNat j) acc) [] =
        bitEncode (((List.finRange vs.length).take m).flatMap fun u =>
          (List.finRange vs.length).map fun v => compCap E vs u v) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hmlt : m < vs.length := by omega
      have htake : (List.finRange vs.length).take (m + 1) =
          (List.finRange vs.length).take m ++ [⟨m, hmlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmlt])]
        simp
      rw [htake, List.flatMap_append, List.flatMap_singleton, bitEncode_list_append]
      simp only [compCapBody, s, firstFrame_delimit, afterFrame_delimit,
        compCapRowBits_spec hE vs ⟨m, hmlt⟩]
  unfold compCapBits
  dsimp only
  change foldNat compCapBody (List.replicate (16 * (s.length + 1) ^ 3) false)
    s (encodeNat vs.length) [] = _
  rw [foldNat_spec compCapBody _ s (encodeNat vs.length) []]
  · rw [decode_encodeNat, hfold vs.length le_rfl, List.take_of_length_le (by simp)]
    rfl
  · rw [decode_encodeNat]
    simp only [List.length_replicate]
    nlinarith [sq_nonneg s.length]
  · intro m hm
    rw [decode_encodeNat] at hm
    rw [hfold m hm]
    have hacc : (bitEncode (((List.finRange vs.length).take m).flatMap fun u =>
        (List.finRange vs.length).map fun v => compCap E vs u v)).length ≤
        vs.length * vs.length * (4 * E_b.length + 1) := by
      have h1 := list_nat_encode_length_le
        (((List.finRange vs.length).take m).flatMap fun u =>
          (List.finRange vs.length).map fun v => compCap E vs u v) (2 * E_b.length)
        fun a ha => by
          simp only [List.mem_flatMap, List.mem_map] at ha
          obtain ⟨u, -, v, -, rfl⟩ := ha
          exact hcap_sz u v
      rw [show 2 * (2 * E_b.length) + 1 = 4 * E_b.length + 1 by omega] at h1
      have h2 : (((List.finRange vs.length).take m).flatMap fun u =>
          (List.finRange vs.length).map fun v => compCap E vs u v).length ≤
          vs.length * vs.length := by
        rw [List.length_flatMap]
        simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
          smul_eq_mul, List.length_take]
        exact Nat.mul_le_mul_right _ (by omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ h2)
    have hmsz : m.size ≤ vs.length.size := Nat.size_le_size hm
    have hVsq : vs.length * vs.length ≤ s.length * s.length := Nat.mul_le_mul (by omega) (by omega)
    have hEs : 4 * E_b.length + 1 ≤ 2 * s.length := by omega
    have hprod : vs.length * vs.length * (4 * E_b.length + 1) ≤ 2 * s.length ^ 3 := by
      calc vs.length * vs.length * (4 * E_b.length + 1)
          ≤ (s.length * s.length) * (2 * s.length) := Nat.mul_le_mul hVsq hEs
        _ = 2 * s.length ^ 3 := by ring
    simp only [foldNatState_eq, List.length_replicate, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat]
    nlinarith [sq_nonneg s.length]

/-! ### Summing row 0 of a residual matrix -/

private def sumRow0Body (ctx v_b acc : Bits) : Bits :=
  let V_b := firstFrame ctx
  let R_b := afterFrame ctx
  encodeNat (decodeNat acc + decodeNat (matGet V_b R_b [] v_b))

def sumRow0Bits (V_b R_b : Bits) : Bits :=
  let s := delimit V_b ++ R_b
  foldNat sumRow0Body (List.replicate (16 * s.length + 64) false) s V_b []

theorem polySumRow0Bits {V_b R_b : Bits → Bits} (hV : IsPolyTime V_b) (hR : IsPolyTime R_b) :
    IsPolyTime fun x => sumRow0Bits (V_b x) (R_b x) := by
  have hs := polyPack hV hR
  have hcap := polyCapLin 16 64 hs
  have hbody : IsPolyTime fun z =>
      sumRow0Body (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
    have hctx := polyFirstFrame
    have hv := polyAfterFrame.comp polyFirstFrame
    have hacc := polyAfterFrame.comp polyAfterFrame
    exact polyEncodeAdd hacc (polyMatGet (hctx.comp polyFirstFrame) (hctx.comp polyAfterFrame)
      (polyConst []) hv)
  exact polyFoldNat hbody hcap hs hV (polyConst [])

theorem sumRow0Bits_spec {V : ℕ} (hV : 0 < V) (R : ResMat V) :
    sumRow0Bits (encodeNat V) (matBits R) = encodeNat (∑ v : Fin V, R ⟨0, hV⟩ v) := by
  set s := delimit (encodeNat V) ++ matBits R
  have hVle : V ≤ (matBits R).length := V_le_length_matBits R
  have hslen : s.length = 2 * V.size + 1 + (matBits R).length := by
    simp [s, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hfold : ∀ m (hm : m ≤ V),
      (List.range m).foldl (fun acc j => sumRow0Body s (encodeNat j) acc) [] =
        encodeNat (((List.finRange V).take m).map (R ⟨0, hV⟩)).sum := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hmlt : m < V := by omega
      have htake : (List.finRange V).take (m + 1) = (List.finRange V).take m ++ [⟨m, hmlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmlt])]; simp
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      simp only [sumRow0Body, s, firstFrame_delimit, afterFrame_delimit]
      have hget := matGet_matBits R ⟨0, hV⟩ ⟨m, hmlt⟩
      change encodeNat (decodeNat (encodeNat _) +
        decodeNat (matGet (encodeNat V) (matBits R) (encodeNat 0) (encodeNat m))) = _
      rw [hget, decode_encodeNat, decode_encodeNat]
  have hsum_size : ∀ m (hm : m ≤ V),
      (((List.finRange V).take m).map (R ⟨0, hV⟩)).sum.size ≤ (matBits R).length + m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmlt : m < V := by omega
      have htake : (List.finRange V).take (m + 1) = (List.finRange V).take m ++ [⟨m, hmlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmlt])]; simp
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hih := ih (by omega)
      have hcur : (R ⟨0, hV⟩ ⟨m, hmlt⟩).size ≤ (matBits R).length :=
        size_le_length_bitEncode_of_mem (mem_matList R ⟨0, hV⟩ ⟨m, hmlt⟩)
      have hadd := size_add_le (((List.finRange V).take m).map (R ⟨0, hV⟩)).sum
        (R ⟨0, hV⟩ ⟨m, hmlt⟩)
      omega
  unfold sumRow0Bits
  dsimp only
  change foldNat sumRow0Body (List.replicate (16 * s.length + 64) false) s (encodeNat V) [] = _
  rw [foldNat_spec sumRow0Body _ s (encodeNat V) []]
  · rw [decode_encodeNat, hfold V le_rfl, List.take_of_length_le (by simp), Fin.sum_univ_def]
  · rw [decode_encodeNat]
    simp only [List.length_replicate, hslen]; omega
  · intro m hm
    rw [decode_encodeNat] at hm
    rw [hfold m hm]
    have hsz := hsum_size m hm
    have hmsz : m.size ≤ V.size := Nat.size_le_size hm
    simp only [foldNatState_eq, List.length_replicate, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat, hslen]
    omega

end MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP.Internal
