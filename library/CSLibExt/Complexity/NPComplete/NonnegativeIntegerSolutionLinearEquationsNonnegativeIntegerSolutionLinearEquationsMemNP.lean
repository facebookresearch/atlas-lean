/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.LinearAlgebra.Matrix.RankMinors

/-!
# Non-negative integer solution of linear equations belongs to NP

The verifier reads a binary-encoded list of natural numbers and checks each equation
by accumulating its positive and negative contributions separately. For a feasible system
with at least one equation, choose a solution with the fewest coordinates at or above a
bound on the absolute values of the minors. A dependence among the corresponding columns
would give an integral kernel vector along which one more coordinate could fall below the bound.
Cramer's rule then bounds the remaining coordinates in terms of the input, giving a certificate
of polynomial bit length. An empty system uses an empty certificate for every dimension.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations

open IntegerProgramming (toInt dot)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private def coeffPart (pos : Bool) (p : ℕ × ℕ) : ℕ :=
  if pos then p.1 else p.2

private def coeffBits (pos : Bool) (p : Bits) : Bits :=
  if pos then firstFrame p else afterFrame p

private def dotState (a y acc : Bits) : Bits :=
  delimit a ++ (delimit y ++ acc)

private def dotStep (pos : Bool) (s : Bits) : Bits :=
  let a := firstFrame s
  let y := firstFrame (afterFrame s)
  if a.isEmpty || y.isEmpty then s else
    dotState (afterFrame a) (afterFrame y) (encodeNat
      (decodeNat (afterFrame (afterFrame s)) +
        decodeNat (coeffBits pos (firstFrame a)) * decodeNat (firstFrame y)))

private theorem polyDotStep (pos : Bool) : IsPolyTime (dotStep pos) := by
  have ha := polyFirstFrame
  have hy := polyAfterFrame.comp polyFirstFrame
  have hc : IsPolyTime (coeffBits pos) := by
    cases pos
    · exact polyAfterFrame
    · exact polyFirstFrame
  have hmul := polyEncodeMul ((ha.comp polyFirstFrame).comp hc) (hy.comp polyFirstFrame)
  have hsum := polyEncodeAdd (polyAfterFrame.comp polyAfterFrame) hmul
  simp only [Function.comp_apply, decode_encodeNat] at hsum
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyIte (combine Bool.or (ha.comp polyIsEmpty) (hy.comp polyIsEmpty)) hid
    (polyPack (ha.comp polyAfterFrame) (polyPack (hy.comp polyAfterFrame) hsum))

private theorem decodeNat_lt_two_pow (p : Bits) : decodeNat p < 2 ^ (p.length + 1) := by
  have h := length_normalizeNat_le p
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h
  exact Nat.size_le.mp h

private theorem dotStep_length (pos : Bool) (s : Bits) : (dotStep pos s).length ≤ s.length + 5 := by
  unfold dotStep
  dsimp only
  split
  · omega
  let a := firstFrame s
  let y := firstFrame (afterFrame s)
  let z := afterFrame (afterFrame s)
  let p := coeffBits pos (firstFrame a)
  let q := firstFrame y
  have hp : p.length ≤ (firstFrame a).length := by
    have := length_frames (firstFrame a)
    cases pos <;> simp only [p, coeffBits, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hm : decodeNat p * decodeNat q < 2 ^ (p.length + 1 + (q.length + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (decodeNat_lt_two_pow p)
      (decodeNat_lt_two_pow q).le (by positivity)
  have he : (encodeNat (decodeNat z + decodeNat p * decodeNat q)).length ≤
      z.length + p.length + q.length + 3 := by
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le, pow_succ]
    have h₁ := (decodeNat_lt_two_pow z).trans_le
      (Nat.pow_le_pow_right (by decide)
        (show z.length + 1 ≤ z.length + p.length + q.length + 2 by omega))
    have h₂ := hm.trans_le
      (Nat.pow_le_pow_right (by decide)
        (show p.length + 1 + (q.length + 1) ≤ z.length + p.length + q.length + 2 by omega))
    omega
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames a
  have h₄ := length_frames y
  change (dotState (afterFrame a) (afterFrame y)
    (encodeNat (decodeNat z + decodeNat p * decodeNat q))).length ≤ _
  simp only [dotState, List.length_append, length_delimit]
  dsimp only [a, y, z, q] at *
  omega

private def dotRaw (pos : Bool) (a y acc : Bits) : Bits :=
  let s := dotState a y acc
  afterFrame (afterFrame ((dotStep pos)^[(bitEncode s).length + 1] s))

private theorem polyDotRaw (pos : Bool) {A Y B : Bits → Bits}
    (hA : IsPolyTime A) (hY : IsPolyTime Y) (hB : IsPolyTime B) :
    IsPolyTime fun s => dotRaw pos (A s) (Y s) (B s) :=
  ((polyPack hA (polyPack hY hB)).comp ((polyDotStep pos).iterate 15 fun s => by
    simp only [length_bitEncode_bits]
    have := dotStep_length pos s
    omega)).comp (polyAfterFrame.comp polyAfterFrame)

private theorem dotRun (pos : Bool)
    {as : List (ℕ × ℕ)} {ys : List ℕ} {ap yp : List Bits}
    (ha : List.Forall₂ (fun p a => bitDecode p = some a) ap as)
    (hy : List.Forall₂ (fun p y => bitDecode p = some y) yp ys)
    (hlen : as.length = ys.length) (acc : Bits) (k : ℕ) (hk : as.length ≤ k) :
    decodeNat (afterFrame (afterFrame
      ((dotStep pos)^[k] (dotState (ap.map delimit).flatten (yp.map delimit).flatten acc)))) =
      decodeNat acc + (List.zipWith (fun a y => coeffPart pos a * y) as ys).sum := by
  induction ha generalizing yp ys acc k with
  | nil =>
    have hfix : dotStep pos (dotState [] (yp.map delimit).flatten acc) =
        dotState [] (yp.map delimit).flatten acc := by
      simp [dotStep, dotState]
    simp only [List.map_nil, List.flatten_nil, List.zipWith_nil_left, List.sum_nil, Nat.add_zero]
    rw [Function.iterate_fixed hfix]
    simp [dotState]
  | @cons p a ps as hpa hpas ih =>
    cases hy with
    | nil => simp at hlen
    | @cons q y qs ys hqy hqys =>
      cases k with
      | zero => simp at hk
      | succ k =>
        obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hpa
        have hcoeff : decodeNat (coeffBits pos p) = coeffPart pos a := by
          cases pos
          · exact Option.some.inj hp₂
          · exact Option.some.inj hp₁
        have hyval : decodeNat q = y := Option.some.inj hqy
        have hne : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by
          cases p <;> rfl
        have hneY : (delimit q ++ (qs.map delimit).flatten).isEmpty = false := by
          cases q <;> rfl
        simp only [List.map_cons, List.flatten_cons, Function.iterate_succ_apply]
        rw [show dotStep pos (dotState (delimit p ++ (ps.map delimit).flatten)
              (delimit q ++ (qs.map delimit).flatten) acc) =
            dotState (ps.map delimit).flatten (qs.map delimit).flatten
              (encodeNat (decodeNat acc + coeffPart pos a * y)) by
          simp [dotStep, dotState, hne, hneY, hcoeff, hyval]]
        rw [ih hqys (by simpa using hlen) _ k (by simpa using hk)]
        simp [Nat.add_assoc]

private theorem dotRaw_decode (pos : Bool) {a y acc : Bits}
    {as : List (ℕ × ℕ)} {ys : List ℕ}
    (ha : bitDecode a = some as) (hy : bitDecode y = some ys)
    (hlen : as.length = ys.length) :
    decodeNat (dotRaw pos a y acc) =
      decodeNat acc + (List.zipWith (fun a y => coeffPart pos a * y) as ys).sum := by
  have hsize := decoded_list_length_le ha
  change (undelimitBlocks a).bind (List.mapM bitDecode) = some as at ha
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some ys at hy
  obtain ⟨ap, hpa, hma⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨yp, hpy, hmy⟩ := Option.bind_eq_some_iff.mp hy
  unfold dotRaw
  rw [blocks_decode_sound hpa] at hsize
  rw [blocks_decode_sound hpa, blocks_decode_sound hpy]
  exact dotRun pos (List.mapM_eq_some_iff_forall₂.mp hma)
    (List.mapM_eq_some_iff_forall₂.mp hmy) hlen _ _ (by
      simp only [length_bitEncode_bits, dotState, length_delimit, List.length_append]
      omega)

private theorem dot_eq_parts (a : List (ℕ × ℕ)) (y : List ℕ) :
    dot a (y.map fun n : ℕ => (n : ℤ)) =
      (((List.zipWith (fun c n => c.1 * n) a y).sum : ℕ) : ℤ) -
        (((List.zipWith (fun c n => c.2 * n) a y).sum : ℕ) : ℤ) := by
  induction a generalizing y with
  | nil => simp [dot]
  | cons c a ih =>
    cases y with
    | nil => simp [dot]
    | cons n y =>
      change toInt c * (n : ℤ) + dot a (y.map fun w : ℕ => (w : ℤ)) =
        ((c.1 * n + (List.zipWith (fun d w => d.1 * w) a y).sum : ℕ) : ℤ) -
          ((c.2 * n + (List.zipWith (fun d w => d.2 * w) a y).sum : ℕ) : ℤ)
      simp only [Nat.cast_add, Nat.cast_mul]
      rw [ih]
      unfold toInt
      ring

private def rowCheck (ctx row : Bits) : Bool :=
  let m := firstFrame ctx
  let y := afterFrame ctx
  let a := firstFrame row
  let b := afterFrame row
  frameCountEq m a &&
    decide (decodeNat (dotRaw true a y (afterFrame b)) =
      decodeNat (dotRaw false a y (firstFrame b)))

private def checkRaw (x y : Bits) : Bool :=
  (afterFrame x).isEmpty ||
    (frameCountEq (firstFrame x) y && allF rowCheck (delimit (firstFrame x) ++ y) (afterFrame x))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := NonnegativeIntegerSolutionLinearEquationsInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && checkRaw q.1 q.2

private theorem polyCheckRaw {X Y : Bits → Bits} (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => checkRaw (X s) (Y s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hrow : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (polyDotRaw true (hA.comp hF) (hF.comp hA) (hA.comp (hA.comp hA)))
        (polyDotRaw false (hA.comp hF) (hF.comp hA) (hA.comp (hA.comp hF))))
  exact combine Bool.or ((hX.comp hA).comp polyIsEmpty)
    (combine Bool.and (polyFrameCountEq (hX.comp hF) hY)
      (polyAllF hrow (polyPack (hX.comp hF) hY) (hX.comp hA)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hY := polyAfterFrame.comp hu
  have hnat := polyDecodable_nat
  have hint := polyDecodable_prod hnat hnat
  have hi := polyDecodable_prod hnat
    (polyDecodable_list (polyDecodable_prod (polyDecodable_list hint) hint))
  apply polyFromRaw
    (combine Bool.and (combine Bool.and (hi _ hX) (polyDecodable_list hnat _ hY))
      (polyCheckRaw hX hY))
  rintro ⟨x, y⟩
  rw [show bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y from rfl]
  simp [verify, unframeBits_encode]

private theorem decoded_rows_nil {x : Bits} {rows : List (List (ℕ × ℕ) × (ℕ × ℕ))}
    (h : bitDecode x = some rows) : x.isEmpty = true ↔ rows = [] := by
  constructor
  · intro hx
    have : x = [] := List.isEmpty_iff.mp hx
    subst x
    exact (Option.some.inj h).symm
  · rintro rfl
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some [] at h
    obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
    have he := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    have : ps = [] := List.eq_nil_of_length_eq_zero he
    subst ps
    simp [blocks_decode_sound hp]

private theorem rowCheck_decode {m y row : Bits} {a : List (ℕ × ℕ)} {b : ℕ × ℕ}
    {ys : List ℕ} (hy : bitDecode y = some ys) (hr : bitDecode row = some (a, b))
    (hlen : ys.length = decodeNat m) :
    rowCheck (delimit m ++ y) row =
      decide (a.length = decodeNat m ∧ dot a (ys.map fun n : ℕ => (n : ℤ)) = toInt b) := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hr
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp only [rowCheck, firstFrame_delimit, afterFrame_delimit, frameCountEq_decode ha]
  by_cases h : a.length = decodeNat m
  · have hal := h.trans hlen.symm
    rw [dotRaw_decode true ha hy hal, dotRaw_decode false ha hy hal,
      (Option.some.inj hb₁ : decodeNat (firstFrame (afterFrame row)) = b.1),
      (Option.some.inj hb₂ : decodeNat (afterFrame (afterFrame row)) = b.2)]
    simp only [h, decide_true, Bool.true_and, true_and, dot_eq_parts, toInt, coeffPart,
      ite_true, Bool.false_eq_true, ite_false]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · simp [h]

private theorem checkRaw_decode {x y : Bits} {i : NonnegativeIntegerSolutionLinearEquationsInstance}
    {ys : List ℕ} (hx : bitDecode x = some i) (hy : bitDecode y = some ys) :
    checkRaw x y = true ↔ i.2 = [] ∨
      ys.length = i.1 ∧ WellFormed i ∧
        ∀ p ∈ i.2, dot p.1 (ys.map fun n : ℕ => (n : ℤ)) = toInt p.2 := by
  obtain ⟨m, rows⟩ := i
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  have hmv : decodeNat (firstFrame x) = m := Option.some.inj hm
  simp only [checkRaw, Bool.or_eq_true, Bool.and_eq_true, decoded_rows_nil hr,
    frameCountEq_decode hy, hmv, decide_eq_true_eq]
  by_cases hl : ys.length = m
  · have hrows := allF_decode (Q := fun p : List (ℕ × ℕ) × (ℕ × ℕ) =>
      decide (p.1.length = m ∧ dot p.1 (ys.map fun n : ℕ => (n : ℤ)) = toInt p.2))
      hr (fun _ _ h => by
        simpa only [hmv] using rowCheck_decode hy h (hl.trans hmv.symm))
    simp only [hrows, hl, true_and, WellFormed, List.all_eq_true, decide_eq_true_eq]
    simp only [imp_and, forall_and]
  · simp [hl]


/-! ### A bound on the integer solution -/

open Matrix
open scoped BigOperators

private theorem natAbs_sum_le {ι : Type} [Fintype ι] (f : ι → ℤ) :
    (∑ i, f i).natAbs ≤ ∑ i, (f i).natAbs := by
  apply Int.ofNat_le.mp
  simpa only [Nat.cast_sum, Int.natCast_natAbs] using
    (Finset.abs_sum_le_sum_abs f Finset.univ)

private theorem det_bound {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (C : ℕ)
    (h : ∀ i j, (M i j).natAbs ≤ C) : M.det.natAbs ≤ r.factorial * C ^ r := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) * ∏ i, M (σ i) i).natAbs :=
      natAbs_sum_le _
    _ ≤ ∑ _ : Equiv.Perm (Fin r), C ^ r := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.natAbs_mul, show (Equiv.Perm.sign σ : ℤ).natAbs = 1 by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hu | hu <;> simp [hu], one_mul]
      have hp (s : Finset (Fin r)) : (∏ i ∈ s, M (σ i) i).natAbs ≤ C ^ s.card := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Int.natAbs_mul, Finset.card_insert_of_notMem hi, pow_succ']
          exact Nat.mul_le_mul (h _ _) ih
      simpa using hp Finset.univ
    _ = _ := by simp [Fintype.card_perm]

-- Extend a vector by zero along an injection of its coordinate set.
private noncomputable def extendVec {ι κ : Type} [Fintype ι] (e : ι → κ)
    (v : ι → ℤ) (j : κ) : ℤ := by
  classical
  exact ∑ i, if e i = j then v i else 0

private theorem extendVec_at {ι κ : Type} [Fintype ι] {e : ι → κ} (he : Function.Injective e)
    (v : ι → ℤ) (i : ι) : extendVec e v (e i) = v i := by
  classical
  simp [extendVec, he.eq_iff]

private theorem extendVec_off {ι κ : Type} [Fintype ι] {e : ι → κ} (v : ι → ℤ)
    {j : κ} (hj : j ∉ Set.range e) : extendVec e v j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  simp [show e i ≠ j from fun h => hj ⟨i, h⟩]

private theorem mulVec_extend {ρ ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ρ κ ℤ) (e : ι → κ) (v : ι → ℤ) :
    A *ᵥ extendVec e v = A.submatrix id e *ᵥ v := by
  classical
  funext i
  simp only [Matrix.mulVec, dotProduct, extendVec, Finset.mul_sum, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem kernel_of_selected_rows {ρ κ : Type} [Finite ρ] [Fintype κ]
    (A : Matrix ρ κ ℤ) (v : κ → ℤ) {r : ℕ} (rows : Fin r → ρ) (cols : Fin r → κ)
    (hdet : (A.submatrix rows cols).det ≠ 0)
    (hrank : (A.map (Int.castRingHom ℚ)).rank = r)
    (h : A.submatrix rows id *ᵥ v = 0) : A *ᵥ v = 0 := by
  classical
  let E := A.map (Int.castRingHom ℚ)
  let B := E.submatrix rows id
  have hd : (B.submatrix id cols).det ≠ 0 := by
    change ((A.submatrix rows cols).map (Int.castRingHom ℚ)).det ≠ 0
    have he := ((Int.castRingHom ℚ).map_det (A.submatrix rows cols)).symm
    apply he.trans_ne
    change ((A.submatrix rows cols).det : ℚ) ≠ 0
    exact_mod_cast hdet
  have hb : B.rank = r := by
    refine le_antisymm ?_ (Matrix.le_rank_of_det_submatrix_ne_zero B id cols hd)
    simpa using B.rank_le_card_height
  have hk : LinearMap.ker E.mulVecLin = LinearMap.ker B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      exact LinearMap.mem_ker.mpr (funext fun i => congrFun (LinearMap.mem_ker.mp hv) (rows i))
    · have hE := E.mulVecLin.finrank_range_add_finrank_ker
      have hB := B.mulVecLin.finrank_range_add_finrank_ker
      change E.rank + _ = _ at hE
      change B.rank + _ = _ at hB
      change E.rank = r at hrank
      omega
  let w : κ → ℚ := fun j => v j
  have hw : B.mulVecLin w = 0 := by
    funext i
    have hi := congrFun h i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq, Pi.zero_apply] at hi ⊢
    change (∑ j, (A (rows i) j : ℚ) * (v j : ℚ)) = 0
    exact_mod_cast hi
  have hwk : w ∈ LinearMap.ker B.mulVecLin := LinearMap.mem_ker.mpr hw
  rw [← hk] at hwk
  have he := LinearMap.mem_ker.mp hwk
  funext i
  have hi := congrFun he i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
  change (∑ j, (A i j : ℚ) * (v j : ℚ)) = 0 at hi
  exact_mod_cast hi

private theorem abs_mulVec_le {ρ κ : Type} [Fintype κ]
    (A : Matrix ρ κ ℤ) (v : κ → ℤ) (C D : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ C) (hv : ∀ j, (v j).natAbs ≤ D) (i : ρ) :
    ((A *ᵥ v) i).natAbs ≤ Fintype.card κ * (C * D) := by
  change (∑ j, A i j * v j).natAbs ≤ _
  calc
    _ ≤ ∑ j, (A i j * v j).natAbs :=
      natAbs_sum_le _
    _ ≤ ∑ _ : κ, C * D := Finset.sum_le_sum fun j _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hA _ _) (hv _)
    _ = _ := by simp

private theorem minor_bound {r n s t : ℕ} (hrs : r ≤ n) (hns : n ≤ s)
    (M : Matrix (Fin r) (Fin r) ℤ) (h : ∀ i j, (M i j).natAbs ≤ 2 ^ t) :
    M.det.natAbs ≤ 2 ^ ((s + t) * s) := by
  have hr := hrs.trans hns
  calc
    _ ≤ r.factorial * (2 ^ t) ^ r := det_bound M _ h
    _ ≤ (2 ^ s) ^ r * (2 ^ t) ^ r := by
      gcongr
      exact (Nat.factorial_le_pow _).trans
        (Nat.pow_le_pow_left (hr.trans Nat.lt_two_pow_self.le) _)
    _ = 2 ^ ((s + t) * r) := by rw [← mul_pow, ← pow_add, ← pow_mul]
    _ ≤ _ := by gcongr

private theorem lower_large_count {n : ℕ} {D : ℕ} {y v : Fin n → ℤ}
    (hy : ∀ j, 0 ≤ y j)
    (hv : ∀ j, (v j).natAbs ≤ D)
    (hsupp : ∀ j, y j < (D : ℤ) → v j = 0)
    {i : Fin n} (hi : 0 < v i) :
    ∃ t : ℕ, (∀ j, 0 ≤ y j - (t : ℤ) * v j) ∧
      (Finset.univ.filter (fun j => (D : ℤ) ≤ y j - (t : ℤ) * v j)).card <
        (Finset.univ.filter (fun j => (D : ℤ) ≤ y j)).card := by
  classical
  -- The first crossing is taken only over coordinates on which the direction is nonzero.
  have hex' : ∃ k : ℕ, ∃ j, v j ≠ 0 ∧ y j - ((k : ℤ) + 1) * v j < (D : ℤ) := by
    refine ⟨(y i).toNat, i, ne_of_gt hi, ?_⟩
    rw [Int.toNat_of_nonneg (hy i)]
    have hyi := hy i
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ v i by omega)
      (show 0 ≤ y i + 1 by omega)
    linarith [show (0 : ℤ) ≤ D by positivity]
  let k' := Nat.find hex'
  obtain ⟨j₀, hjne, hjlt⟩ := Nat.find_spec hex'
  have hprev (j : Fin n) (hj : v j ≠ 0) : (D : ℤ) ≤ y j - (k' : ℤ) * v j := by
    by_contra! hlt
    by_cases hk : k' = 0
    · exact hj (hsupp _ (by simpa [hk] using hlt))
    · have hlt' : k' - 1 < Nat.find hex' := by change k' - 1 < k'; omega
      apply Nat.find_min hex' hlt'
      refine ⟨j, hj, ?_⟩
      have he : ((k' - 1 : ℕ) : ℤ) + 1 = k' := by omega
      rwa [he]
  refine ⟨k' + 1, fun j => ?_, ?_⟩
  · by_cases hj : v j = 0
    · simpa [hj] using hy j
    · have hjb := hv j
      have hle : v j ≤ (D : ℤ) := by omega
      push_cast
      rw [add_mul, one_mul, ← sub_sub]
      exact sub_nonneg.mpr (hle.trans (hprev j hj))
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra! hlt
      exact (not_le.mpr hlt) (by simpa [hsupp j hlt] using hj)
    · intro he
      have hjlarge : (D : ℤ) ≤ y j₀ := le_of_not_gt fun h => hjne (hsupp _ h)
      have hjmem : j₀ ∈ Finset.univ.filter (fun j => (D : ℤ) ≤ y j) := by simp [hjlarge]
      rw [← he] at hjmem
      exact (not_le.mpr hjlt) (by simpa using hjmem)

set_option maxHeartbeats 800000 in
-- The proof constructs a maximal minor and applies Cramer's rule twice.
private theorem small_matrix_solution {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (hn : n ≤ s) (hs : 1 ≤ s)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ s) (hb : ∀ i, (b i).natAbs ≤ 2 ^ s)
    (hex : ∃ y : Fin n → ℤ, (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b) :
    ∃ y : Fin n → ℤ, (∀ j, 0 ≤ y j ∧ (y j).natAbs ≤ 2 ^ ((2 * s * s + 3 * s + 1) * s)) ∧
      A *ᵥ y = b := by
  classical
  let D : ℕ := 2 ^ (2 * s * s)
  let large (y : Fin n → ℤ) := Finset.univ.filter (fun j => (D : ℤ) ≤ y j)
  have hmin : ∃ k, ∃ y, (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧ (large y).card = k := by
    obtain ⟨y, hy, hey⟩ := hex
    exact ⟨_, y, hy, hey, rfl⟩
  obtain ⟨y, hy, hey, hcard⟩ := Nat.find_spec hmin
  let J := large y
  let A' := A.submatrix id (Subtype.val : J → Fin n)
  let E := A'.map (Int.castRingHom ℚ)
  let r := E.rank
  obtain ⟨rows, cols, hd⟩ := Matrix.exists_isUnit_det_submatrix_of_rank_eq E (rfl : E.rank = r)
  let M := A'.submatrix rows cols
  have hd' : M.det ≠ 0 := by
    have h := hd.ne_zero
    change (M.map (Int.castRingHom ℚ)).det ≠ 0 at h
    intro hzero
    apply h
    exact ((Int.castRingHom ℚ).map_det M).symm.trans (by simp [hzero])
  have hr : r ≤ n := by
    have hh := E.rank_le_card_width
    change r ≤ Fintype.card J at hh
    exact hh.trans (by simpa using Finset.card_le_univ J)
  have hM : ∀ i j, (M i j).natAbs ≤ 2 ^ s := fun i j => hA _ _
  have hdet : M.det.natAbs ≤ D := by
    convert minor_bound hr hn M hM using 2
    ring
  have hsurj : Function.Surjective cols := by
    intro i
    by_contra! hi
    let c : Fin r → ℤ := M.cramer (fun k => A' (rows k) i)
    let v : J → ℤ := fun j => (if i = j then M.det else 0) - extendVec cols c j
    have hvc (j : Fin r) : v (cols j) = -c j := by
      have hne : i ≠ cols j := fun h => hi j h.symm
      simp [v, hne, extendVec_at cols.injective]
    have hvo (j : J) (hj : j ∉ Set.range cols) :
        v j = if i = j then M.det else 0 := by
      simp [v, extendVec_off c hj]
    have hvi : v i = M.det := by
      simp only [hvo i (by simpa [Set.mem_range] using hi), ite_true]
    have hvb (j : J) : (v j).natAbs ≤ D := by
      by_cases hj : j ∈ Set.range cols
      · obtain ⟨k, rfl⟩ := hj
        rw [hvc, Int.natAbs_neg]
        change (M.updateCol k (fun l => A' (rows l) i)).det.natAbs ≤ D
        rw [show D = 2 ^ ((s + s) * s) by dsimp [D]; ring_nf]
        exact minor_bound hr hn _ fun l t => by
          by_cases he : t = k
          · subst t
            rw [Matrix.updateCol_self]
            exact hA (rows l) i.val
          · rw [Matrix.updateCol_ne he]
            exact hM l t
      · rw [hvo _ hj]
        split <;> simp [hdet]
    have hvk : A'.submatrix rows id *ᵥ v = 0 := by
      change A'.submatrix rows id *ᵥ ((fun j => if i = j then M.det else 0) -
        extendVec cols c) = 0
      rw [Matrix.mulVec_sub, mulVec_extend, sub_eq_zero]
      funext k
      have hk := congrFun (Matrix.mulVec_cramer M (fun l => A' (rows l) i)) k
      change _ = (M *ᵥ c) k
      rw [hk]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    have hker := kernel_of_selected_rows A' v rows cols hd' (rfl : E.rank = r) hvk
    let w := extendVec (Subtype.val : J → Fin n) v
    have hwker : A *ᵥ w = 0 := by
      rw [show w = extendVec (Subtype.val : J → Fin n) v from rfl, mulVec_extend]
      exact hker
    have hwi : w i.val = M.det := (extendVec_at Subtype.val_injective v i).trans hvi
    have hwb (j : Fin n) : (w j).natAbs ≤ D := by
      by_cases hj : j ∈ J
      · have he : w j = v ⟨j, hj⟩ := extendVec_at Subtype.val_injective v ⟨j, hj⟩
        rw [he]
        exact hvb ⟨j, hj⟩
      · have hz : w j = 0 := extendVec_off _ (by simpa using hj)
        simp [hz]
    have hwz (j : Fin n) (hj : y j < (D : ℤ)) : w j = 0 :=
      extendVec_off _ (by simpa [J, large] using not_le.mpr hj)
    have hstep : ∃ u : Fin n → ℤ, A *ᵥ u = 0 ∧ (∀ j, (u j).natAbs ≤ D) ∧
        (∀ j, y j < (D : ℤ) → u j = 0) ∧ 0 < u i.val := by
      by_cases hsign : 0 < w i.val
      · exact ⟨w, hwker, hwb, hwz, hsign⟩
      · refine ⟨-w, by rw [Matrix.mulVec_neg, hwker, neg_zero], fun j => by simpa using hwb j,
          fun j hj => by simp [hwz j hj], ?_⟩
        change 0 < -w i.val
        omega
    obtain ⟨u, huk, hub, huz, hui⟩ := hstep
    obtain ⟨t, hnonneg, hlt⟩ := lower_large_count hy hub huz hui
    let z : Fin n → ℤ := y - (t : ℤ) • u
    have hz : A *ᵥ z = b := by
      rw [show z = y - (t : ℤ) • u from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul, huk,
        smul_zero, sub_zero, hey]
    exact Nat.find_min hmin (hlt.trans_eq hcard) ⟨z, hnonneg, hz, rfl⟩
  let small : Fin n → ℤ := fun j => if j ∈ J then 0 else y j
  let big : Fin r → ℤ := fun k => y (cols k).val
  have hsmall : ∀ j, (small j).natAbs ≤ D := by
    intro j
    by_cases hj : j ∈ J
    · simp [small, hj]
    · have hlt : y j < (D : ℤ) := by simpa [J, large] using hj
      have := hy j
      simp only [small, hj, ite_false]
      omega
  have hsplit : y = small + extendVec (Subtype.val ∘ cols) big := by
    funext j
    by_cases hj : j ∈ J
    · obtain ⟨k, hk⟩ := hsurj ⟨j, hj⟩
      have h₁ : (Subtype.val ∘ cols) k = j := congrArg Subtype.val hk
      have he := extendVec_at (Subtype.val_injective.comp cols.injective) big k
      rw [h₁] at he
      simp [small, hj, he, big, hk]
    · have he : j ∉ Set.range (Subtype.val ∘ cols) := by
        rintro ⟨k, rfl⟩
        exact hj (cols k).property
      simp [small, hj, extendVec_off _ he]
  let res : Fin r → ℤ := fun k => b (rows k) - (A *ᵥ small) (rows k)
  have hres : M *ᵥ big = res := by
    rw [hsplit, Matrix.mulVec_add, mulVec_extend] at hey
    funext k
    have h := congrFun hey (rows k)
    change (A *ᵥ small) (rows k) + (M *ᵥ big) k = b (rows k) at h
    dsimp [res]
    omega
  let T := 2 * s * s + 2 * s + 1
  have hTb : ∀ k, (res k).natAbs ≤ 2 ^ T := by
    intro k
    have hs2 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    have H := (abs_mulVec_le A small (2 ^ s) D hA hsmall (rows k))
    rw [Fintype.card_fin] at H
    have h₁ : 2 ^ s ≤ 2 ^ (2 * s * s + 2 * s) := by gcongr; omega
    have h₂ : n * (2 ^ s * D) ≤ 2 ^ (2 * s * s + 2 * s) := by
      calc
        _ ≤ 2 ^ s * (2 ^ s * D) := Nat.mul_le_mul_right _ (hn.trans hs2)
        _ = _ := by dsimp [D]; rw [← pow_add, ← pow_add]; congr 1; omega
    have hbrow := hb (rows k)
    have h₃ := Int.natAbs_sub_le (b (rows k)) ((A *ᵥ small) (rows k))
    dsimp [res, T]
    rw [pow_succ]
    omega
  have hT : s ≤ T := by dsimp [T]; omega
  have hbig (j : Fin r) : (big j).natAbs ≤ 2 ^ ((s + T) * s) := by
    have hcr : M.cramer res j = M.det * big j := by
      rw [← hres]
      simp only [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
        one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hh : (M.cramer res j).natAbs ≤ 2 ^ ((s + T) * s) := by
      rw [Matrix.cramer_apply]
      apply minor_bound hr hn
      intro k l
      by_cases hl : l = j
      · subst l
        rw [Matrix.updateCol_self]
        exact hTb k
      · rw [Matrix.updateCol_ne hl]
        exact (hM k l).trans (Nat.pow_le_pow_right (by decide) hT)
    rw [hcr, Int.natAbs_mul] at hh
    have hpos : 1 ≤ M.det.natAbs := Int.natAbs_pos.mpr hd'
    simpa using (Nat.mul_le_mul_right (big j).natAbs hpos).trans hh
  refine ⟨y, fun j => ⟨hy j, ?_⟩, hey⟩
  have hExp : s + T = 2 * s * s + 3 * s + 1 := by dsimp [T]; omega
  rw [← hExp]
  by_cases hj : j ∈ J
  · obtain ⟨k, hk⟩ := hsurj ⟨j, hj⟩
    simpa [big, hk] using hbig k
  · have hle := hsmall j
    rw [show small j = y j by simp [small, hj]] at hle
    exact hle.trans (Nat.pow_le_pow_right (by decide) (by
      dsimp [T]
      have h := Nat.mul_le_mul_right s (show 2 * s ≤ s + (2 * s * s + 2 * s + 1) by omega)
      simpa [D, Nat.mul_assoc] using h))


/-! ### From decoded systems to short certificates -/

private def pairSize (p : ℕ × ℕ) : ℕ :=
  max p.1.size p.2.size

private theorem pairSize_le {x : Bits} {p : ℕ × ℕ} (h : bitDecode x = some p) :
    pairSize p ≤ x.length := by
  obtain ⟨u, v, rfl, h₁, h₂⟩ := decoded_pair_parts h
  have h₁' := decodeNat_lt_two_pow u
  have h₂' := decodeNat_lt_two_pow v
  rw [(Option.some.inj h₁ : decodeNat u = p.1)] at h₁'
  rw [(Option.some.inj h₂ : decodeNat v = p.2)] at h₂'
  simp only [List.length_append, length_delimit]
  exact max_le (Nat.size_le.mpr h₁' |>.trans (by omega))
    (Nat.size_le.mpr h₂' |>.trans (by omega))

private theorem int_of_pair_bound {p : ℕ × ℕ} {L : ℕ} (h : pairSize p ≤ L + 1) :
    (toInt p).natAbs ≤ 2 ^ (L + 2) := by
  have hp₁ := Nat.size_le.mp ((le_max_left _ _).trans h)
  have hp₂ := Nat.size_le.mp ((le_max_right _ _).trans h)
  have hsub := Int.natAbs_sub_le (p.1 : ℤ) (p.2 : ℤ)
  simp only [Int.natAbs_natCast] at hsub
  unfold toInt
  rw [show L + 2 = L + 1 + 1 by omega, pow_succ]
  omega

private def rowSize (p : List (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  max p.1.length (max (p.1.map pairSize).sum (pairSize p.2))

private theorem rowSize_le {x : Bits} {p : List (ℕ × ℕ) × (ℕ × ℕ)}
    (h : bitDecode x = some p) : rowSize p ≤ x.length := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  have hal := decoded_list_length_le ha
  have has := sum_le_of_decode pairSize (fun _ _ h => pairSize_le h) ha
  have hbs := pairSize_le hb
  have := length_frames x
  exact max_le (by omega) (max_le (by omega) (by omega))

private theorem rowSize_input {x : Bits} {i : NonnegativeIntegerSolutionLinearEquationsInstance}
    (hx : bitDecode x = some i) {p : List (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ i.2) :
    rowSize p ≤ x.length := by
  obtain ⟨_, hr⟩ := decode_pair_fields hx
  exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp)).trans
    ((sum_le_of_decode rowSize (fun _ _ h => rowSize_le h) hr).trans (length_afterFrame_le x))

private theorem dot_ofFn {n : ℕ} (a : Fin n → ℕ × ℕ) (y : Fin n → ℕ) :
    dot (List.ofFn a) ((List.ofFn y).map fun w : ℕ => (w : ℤ)) =
      ∑ j, toInt (a j) * (y j : ℤ) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    change _ + dot (List.ofFn (a ∘ Fin.succ))
      ((List.ofFn (y ∘ Fin.succ)).map fun w : ℕ => (w : ℤ)) = _
    rw [ih]
    rfl

private def certSize (s : ℕ) : ℕ := (2 * s * s + 3 * s + 1) * s + 1

private theorem bounded_certificate {x : Bits}
    {i : NonnegativeIntegerSolutionLinearEquationsInstance}
    (hx : bitDecode x = some i) (hne : i.2 ≠ []) (hw : WellFormed i)
    (hf : NonnegativeIntegerSolutionLinearEquationsFeasible i) :
    ∃ y : List ℕ, y.length = i.1 ∧
      (∀ p ∈ i.2, dot p.1 (y.map fun n : ℕ => (n : ℤ)) = toInt p.2) ∧
      (bitEncode y).length ≤ (x.length + 2) * (2 * certSize (x.length + 2) + 1) := by
  obtain ⟨ys, hy, heq⟩ := hf
  let s := x.length + 2
  let row (k : Fin i.2.length) := i.2.get k
  have hmem (k : Fin i.2.length) : row k ∈ i.2 := List.get_mem _ _
  have hrow (k : Fin i.2.length) : (row k).1.length = i.1 := hw _ (hmem k)
  let coeff (k : Fin i.2.length) (j : Fin i.1) : ℕ × ℕ :=
    (row k).1.get (Fin.cast (hrow k).symm j)
  have hcoeff (k : Fin i.2.length) : List.ofFn (coeff k) = (row k).1 := by
    apply List.ext_getElem
    · simpa using (hrow k).symm
    · intro j hj hj'
      simp [coeff]
  let A : Matrix (Fin i.2.length) (Fin i.1) ℤ := fun k j => toInt (coeff k j)
  let b : Fin i.2.length → ℤ := fun k => toInt (row k).2
  have hsize (k : Fin i.2.length) : rowSize (row k) ≤ x.length :=
    (rowSize_input hx (hmem k)).trans (by omega)
  have hn : i.1 ≤ s := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil i.2 hne
    have hb := (le_max_left p.1.length _).trans (rowSize_input hx hp)
    have := hw p hp
    dsimp only [s]
    omega
  have hA : ∀ k j, (A k j).natAbs ≤ 2 ^ s := by
    intro k j
    have hm : coeff k j ∈ (row k).1 := List.get_mem _ _
    have hsum : pairSize (coeff k j) ≤ ((row k).1.map pairSize).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hm)
    have hh := hsum.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hsize k)))
    exact int_of_pair_bound (L := x.length) (hh.trans (by omega))
  have hb : ∀ k, (b k).natAbs ≤ 2 ^ s := by
    intro k
    have hh := (le_max_right _ _).trans ((le_max_right _ _).trans (hsize k))
    exact int_of_pair_bound (L := x.length) (hh.trans (by omega))
  have hex : ∃ z : Fin i.1 → ℤ, (∀ j, 0 ≤ z j) ∧ A *ᵥ z = b := by
    let y (j : Fin i.1) : ℕ := ys.get (Fin.cast hy.symm j)
    have hy' : List.ofFn y = ys := by
      apply List.ext_getElem
      · simpa using hy.symm
      · intro j hj hj'
        simp [y]
    refine ⟨fun j => y j, fun j => by positivity, ?_⟩
    funext k
    change (∑ j, toInt (coeff k j) * (y j : ℤ)) = toInt (row k).2
    rw [← dot_ofFn, hcoeff, hy']
    exact heq _ (hmem k)
  obtain ⟨z, hz, hzb⟩ := small_matrix_solution A b hn (by dsimp [s]; omega) hA hb hex
  let y := List.ofFn fun j => (z j).toNat
  have hylen : y.length = i.1 := by simp [y]
  refine ⟨y, hylen, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    let k : Fin i.2.length := ⟨j, hj⟩
    change dot (row k).1 (y.map fun n : ℕ => (n : ℤ)) = toInt (row k).2
    change dot (row k).1 ((List.ofFn fun j => (z j).toNat).map fun n : ℕ => (n : ℤ)) = _
    rw [← hcoeff k, dot_ofFn]
    have he (j : Fin i.1) : ((z j).toNat : ℤ) = z j := Int.toNat_of_nonneg (hz j).1
    simp only [he]
    exact congrFun hzb k
  · apply (list_nat_encode_length_le y (certSize s) ?_).trans
      (Nat.mul_le_mul_right _ (hylen.le.trans hn))
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    apply Nat.size_le.mpr
    have h := (hz j).2
    have hcast : ((z j).toNat : ℤ) = z j := Int.toNat_of_nonneg (hz j).1
    have he : (z j).toNat = (z j).natAbs := by
      simpa only [Int.natAbs_natCast] using congrArg Int.natAbs hcast
    rw [he, certSize, pow_succ]
    have hp : 0 < 2 ^ ((2 * s * s + 3 * s + 1) * s) := by positivity
    omega

/-- **NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem nonnegativeIntegerSolutionLinearEquations_mem_NP :
    nonnegativeIntegerSolutionLinearEquationsDec ∈ Cslib.Complexity.NP := by
  classical
  let S : Polynomial ℕ := Polynomial.X + 2
  let P := S * (2 * ((2 * S * S + 3 * S + 1) * S + 1) + 1)
  refine ⟨P, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := NonnegativeIntegerSolutionLinearEquationsInstance) x with
  | none => simp [nonnegativeIntegerSolutionLinearEquationsDec, hx, verify]
  | some i =>
    simp only [nonnegativeIntegerSolutionLinearEquationsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      by_cases he : i.2 = []
      · refine ⟨bitEncode ([] : List ℕ), Nat.zero_le _, ?_⟩
        simp [verify, hx, bitDecode_bitEncode, (checkRaw_decode hx (bitDecode_bitEncode _)).mpr
          (Or.inl he)]
      · obtain ⟨y, hy, hdot, hsize⟩ := bounded_certificate hx he hw hf
        refine ⟨bitEncode y, ?_, ?_⟩
        · simpa [P, S, certSize] using hsize
        · simp [verify, hx, bitDecode_bitEncode,
            (checkRaw_decode hx (bitDecode_bitEncode y)).mpr (Or.inr ⟨hy, hw, hdot⟩)]
    · rintro ⟨y, -, hv⟩
      cases hy : bitDecode (α := List ℕ) y with
      | none => simp [verify, hx, hy] at hv
      | some ys =>
        have hc : checkRaw x y = true := by simpa [verify, hx, hy] using hv
        rcases (checkRaw_decode hx hy).mp hc with he | ⟨hlen, hw, hdot⟩
        · exact ⟨by simp [WellFormed, he], List.replicate i.1 0, by simp, by simp [he]⟩
        · exact ⟨hw, ys, hlen, hdot⟩

end MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations
