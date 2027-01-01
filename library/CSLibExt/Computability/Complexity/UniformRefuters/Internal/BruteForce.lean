/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import CSLibExt.Computability.Complexity.UniformRefuters.Internal.Compile
import CSLibExt.Computability.Complexity.UniformRefuters.Internal.Pipe
import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Padding
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-! Deciding NP problems by exhaustive search of witnesses on the multi-tape model. -/

set_option autoImplicit false

namespace Cslib.UniformRefutersWanted.Internal

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open _root_.Turing

-- The `j` lowest binary digits of `i`, least significant first.
private def bitsFixed (j i : ℕ) : List Bool := (List.range j).map (fun b => i.testBit b)

private theorem length_bitsFixed (j i : ℕ) : (bitsFixed j i).length = j := by simp [bitsFixed]

-- Every word of length `j` lists the `j` lowest binary digits of a number below `2 ^ j`.
private theorem exists_bitsFixed (z : List Bool) :
    ∃ i < 2 ^ z.length, bitsFixed z.length i = z := by
  induction z with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons b z ih =>
    obtain ⟨i, hi, hz⟩ := ih
    refine ⟨Nat.bit b i, ?_, ?_⟩
    · rw [Nat.bit_val, List.length_cons, pow_succ]
      cases b <;> simp <;> omega
    · change (List.range (z.length + 1)).map (fun j => (Nat.bit b i).testBit j) = b :: z
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.testBit_bit_zero]
      congr 1
      conv_rhs => rw [← hz]
      exact List.map_congr_left fun j _ => Nat.testBit_bit_succ j b i

-- The search problem: an input `u` carries a word `w` in its first block, and the problem asks
-- whether `V` accepts `w` with some witness of length at most `min (p |w|) |u|`.
open Classical in
private noncomputable def searchProblem (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (u : List Bool) : Bool :=
  decide (∃ z : List Bool, z.length ≤ min (p.eval (firstFrame u).length) u.length ∧
    V (firstFrame u, z) = true)

-- The test on a padded word `t`: try every witness of length at most the bound among the digit
-- lists of the numbers up to the length of `t`.
private def searchTest (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) (t : List Bool) :
    Bool :=
  ((List.range (min (p.eval (firstFrame (firstFrame t)).length) (firstFrame t).length + 1)).flatMap
    (fun j => (List.range (t.length + 1)).map (bitsFixed j))).any
      (fun z => V (firstFrame (firstFrame t), z))

private theorem searchTest_padded (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (u : List Bool) (m : ℕ) (hm : 2 ^ u.length ≤ m) :
    searchTest p V (delimit u ++ List.replicate m false) = searchProblem p V u := by
  classical
  have hlen : (delimit u ++ List.replicate m false).length = 2 * u.length + 1 + m := by
    simp [length_delimit]
  rw [searchTest, searchProblem, firstFrame_delimit, hlen]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, List.any_eq_true]
  constructor
  · rintro ⟨z, hz, hv⟩
    obtain ⟨j, hj, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
    refine ⟨bitsFixed j i, ?_, hv⟩
    rw [length_bitsFixed]
    exact Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  · rintro ⟨z, hz, hv⟩
    obtain ⟨i, hi, hiz⟩ := exists_bitsFixed z
    refine ⟨z, List.mem_flatMap.mpr ⟨z.length, List.mem_range.mpr (Nat.lt_succ_of_le hz),
      List.mem_map.mpr ⟨i, List.mem_range.mpr ?_, hiz⟩⟩, hv⟩
    have h₁ : 2 ^ z.length ≤ 2 ^ u.length :=
      Nat.pow_le_pow_right (by norm_num) (hz.trans (min_le_right _ _))
    omega

private theorem isPolyTime_searchTest (p : Polynomial ℕ) {V : List Bool × List Bool → Bool}
    (hV : IsPolyTime V) : IsPolyTime (searchTest p V) := by
  have hf : PolyRaw (fun t : List Bool => firstFrame t) := PolyRaw.of_bits polyFirstFrame
  have hw : PolyRaw (fun t : List Bool => firstFrame (firstFrame t)) := hf.comp hf
  have hlen3 (t : List Bool) : t.length ≤ (bitEncode t).length := by
    rw [length_bitEncode_bits]; omega
  have hJ : PolyRaw (fun t : List Bool =>
      min (p.eval (firstFrame (firstFrame t)).length) (firstFrame t).length) := by
    have ha := PolyRaw.polyEval p (hw.comp PolyRaw.length)
    have hb := hf.comp PolyRaw.length
    exact (PolyRaw.ite (PolyRaw.le ha hb) ha hb).congr fun t => by
      split_ifs with h <;> simp_all [min_def]
  have hJle (t : List Bool) :
      min (p.eval (firstFrame (firstFrame t)).length) (firstFrame t).length ≤ t.length :=
    (min_le_right _ _).trans (by have := length_frames t; omega)
  -- The outer range of witness lengths.
  have hR₁ : PolyRaw (fun t : List Bool =>
      List.range (min (p.eval (firstFrame (firstFrame t)).length) (firstFrame t).length + 1)) :=
    PolyRaw.range (hJ.comp PolyRaw.succ) (Polynomial.X + 1) fun t => by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have := hJle t; have := hlen3 t; omega
  -- The inner list of candidate witnesses of one length, with the length capped by `|t|`.
  let inner : List Bool × ℕ → List (List Bool) :=
    fun q => (List.range (q.1.length + 1)).map (bitsFixed (min q.2 q.1.length))
  have hinner : PolyRaw inner := by
    have hR : PolyRaw (fun q : List Bool × ℕ => List.range (q.1.length + 1)) :=
      PolyRaw.range ((PolyRaw.fst.comp PolyRaw.length).comp PolyRaw.succ) (Polynomial.X + 1)
        fun q => by
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          have h₁ := hlen3 q.1
          have h₂ := PolyRaw.length_encode_fst_le q
          omega
    have hbits :
        PolyRaw (fun r : (List Bool × ℕ) × ℕ => bitsFixed (min r.1.2 r.1.1.length) r.2) := by
      have ha : PolyRaw (fun r : (List Bool × ℕ) × ℕ => r.1.2) := PolyRaw.fst.comp PolyRaw.snd
      have hb : PolyRaw (fun r : (List Bool × ℕ) × ℕ => r.1.1.length) :=
        (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.length
      have hm : PolyRaw (fun r : (List Bool × ℕ) × ℕ => min r.1.2 r.1.1.length) :=
        (PolyRaw.ite (PolyRaw.le ha hb) ha hb).congr fun r => by
          split_ifs with h <;> simp_all [min_def]
      have hrange : PolyRaw (fun r : (List Bool × ℕ) × ℕ => List.range (min r.1.2 r.1.1.length)) :=
        PolyRaw.range hm Polynomial.X fun r => by
          simp only [Polynomial.eval_X]
          have h₁ := hlen3 r.1.1
          have h₂ := PolyRaw.length_encode_fst_le r.1
          have h₃ := PolyRaw.length_encode_fst_le r
          have h₄ := min_le_right r.1.2 r.1.1.length
          omega
      have htb : PolyRaw (fun x : ((List Bool × ℕ) × ℕ) × ℕ => x.1.2.testBit x.2) :=
        (PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd).comp PolyRaw.testBit
      exact PolyRaw.listMap hrange htb
    exact PolyRaw.listMap hR hbits
  have hflat : PolyRaw (fun t : List Bool =>
      (List.range
        (min (p.eval (firstFrame (firstFrame t)).length) (firstFrame t).length + 1)).flatMap
          (fun j => inner (t, j))) :=
    PolyRaw.listFlatMap (f := fun t j => inner (t, j)) hR₁ hinner
  have hVw : PolyRaw (fun x : List Bool × List Bool => V (firstFrame (firstFrame x.1), x.2)) :=
    (PolyRaw.pair (PolyRaw.fst.comp hw) PolyRaw.snd).comp (PolyRaw.of_bitsPair hV)
  refine PolyRaw.isPolyTime
    ((PolyRaw.any_comp (p := fun t z => V (firstFrame (firstFrame t), z)) hflat hVw).congr
      fun t => ?_)
  rw [searchTest]
  congr 1
  refine List.flatMap_congr fun j hj => ?_
  have : min j t.length = j := min_eq_left
    ((Nat.lt_succ_iff.mp (List.mem_range.mp hj)).trans (hJle t))
  simp only [inner, this]

-- An input word followed by a block of `p (|w|)` ones, so that exponential padding of the result
-- leaves room for every witness of `w`.
private def stretch (p : Polynomial ℕ) (w : List Bool) : List Bool :=
  delimit w ++ List.replicate (p.eval w.length) true

private theorem isPolyTime_stretch (p : Polynomial ℕ) : IsPolyTime (stretch p) := by
  have hd : PolyRaw (fun w : List Bool => delimit w) := PolyRaw.of_bits StreamScan.polyDelimit
  have hr : PolyRaw (fun w : List Bool => List.range (p.eval w.length)) :=
    PolyRaw.range (PolyRaw.length.comp (PolyRaw.polyEval p PolyRaw.id)) p fun w =>
      TM2Composition.eval_mono p (by rw [length_bitEncode_bits]; omega)
  have hm : PolyRaw (fun w : List Bool => (List.range (p.eval w.length)).map fun _ => true) :=
    PolyRaw.listMap hr (PolyRaw.const true)
  refine PolyRaw.isPolyTime ((PolyRaw.append hd hm).congr fun w => ?_)
  simp [stretch, List.map_const']

private theorem length_stretch (p : Polynomial ℕ) (w : List Bool) :
    (stretch p w).length = 2 * w.length + 1 + p.eval w.length := by
  simp [stretch, length_delimit]

-- `a + c * 2 ^ b ≤ 2 ^ (a + c + b)`.
private theorem add_mul_two_pow_le (a b c : ℕ) : a + c * 2 ^ b ≤ 2 ^ (a + c + b) := by
  have ha : a < 2 ^ a := Nat.lt_two_pow_self
  have hc : c < 2 ^ c := Nat.lt_two_pow_self
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h₁ : (a + 1) * (c + 1) ≤ 2 ^ a * 2 ^ c := Nat.mul_le_mul ha hc
  have h₂ : a ≤ a * 2 ^ b := Nat.le_mul_of_pos_right a hb
  rw [pow_add, pow_add]
  calc a + c * 2 ^ b ≤ (a + 1) * (c + 1) * 2 ^ b := by nlinarith [Nat.zero_le (a * c * 2 ^ b)]
    _ ≤ 2 ^ a * 2 ^ c * 2 ^ b := Nat.mul_le_mul_right _ h₁

-- Every NP problem is decided by a finite-state binary multi-tape machine within `2 ^ q (n)`
-- steps on inputs of length `n`, for a polynomial `q`.
public theorem exists_exp_machine {L : DecisionProblem} (hL : L ∈ NP) :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (T : MultiTapeTM k Bool S) (q : Polynomial ℕ),
      ∀ w, T.Computes w [L w] ∧ T.RunsInTime w (2 ^ q.eval w.length) := by
  obtain ⟨p, V, hV, hLV⟩ := hL
  have hEXP : searchProblem p V ∈ Cslib.Complexity.Classes.EXP :=
    MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal.mem_EXP_of_padded
      (isPolyTime_searchTest p hV) fun u m hm => searchTest_padded p V u m hm
  obtain ⟨d, hd⟩ := hEXP
  obtain ⟨c₁, c₂, k₃, State₃, hS₃, M₃, hdec, htime, -⟩ :=
    Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mp hd
  obtain ⟨kS, NS, MS, qS, hMS⟩ := exists_machine_of_isPolyTime (isPolyTime_stretch p)
  obtain ⟨k, S, hS, G, hG⟩ := exists_pipe MS M₃
  let s : Polynomial ℕ := 2 * Polynomial.X + 1 + p
  refine ⟨k, S, hS, G, (2 * qS + s + Polynomial.C c₂ + 6) + Polynomial.C c₁ + s ^ d,
    fun w => ?_⟩
  have hs : (stretch p w).length = s.eval w.length := by
    rw [length_stretch]; simp [s]
  have hsearch : searchProblem p V (stretch p w) = L w := by
    classical
    have hmin : min (p.eval (firstFrame (stretch p w)).length) (stretch p w).length =
        p.eval w.length := by
      rw [stretch, firstFrame_delimit, ← stretch, length_stretch]; omega
    rw [searchProblem, hmin, stretch, firstFrame_delimit]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, hLV w]
  have hind : Turing.MultiTapeTM.indicator
      (Cslib.Complexity.Classes.langOf (searchProblem p V)) (stretch p w) = L w := by
    rw [← hsearch]
    by_cases hx : searchProblem p V (stretch p w) = true <;>
      simp [Turing.MultiTapeTM.indicator, Cslib.Complexity.Classes.langOf, hx]
  have hc₃ := hdec (stretch p w)
  rw [hind] at hc₃
  have h := hG w (stretch p w) [L w] (qS.eval w.length)
    (c₁ * 2 ^ ((stretch p w).length ^ d) + c₂) (hMS w).1 (hMS w).2.1 hc₃ (htime (stretch p w))
  refine ⟨h.1, h.2.mono ?_⟩
  have hb := add_mul_two_pow_le (2 * qS.eval w.length + s.eval w.length + c₂ + 6)
    (s.eval w.length ^ d) c₁
  rw [hs]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_ofNat]
  calc 2 * qS.eval w.length + s.eval w.length + (c₁ * 2 ^ (s.eval w.length ^ d) + c₂) + 6
      = 2 * qS.eval w.length + s.eval w.length + c₂ + 6 + c₁ * 2 ^ (s.eval w.length ^ d) := by
        ring
    _ ≤ _ := hb

end Cslib.UniformRefutersWanted.Internal
