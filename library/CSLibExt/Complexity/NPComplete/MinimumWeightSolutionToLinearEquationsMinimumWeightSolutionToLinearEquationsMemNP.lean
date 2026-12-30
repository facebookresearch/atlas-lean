/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquationsDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Minimum weight solution to linear equations belongs to NP

`minimumWeightSolutionToLinearEquations_mem_NP` proves NP membership for rational solutions
with a bound on the number of nonzero coordinates. For a nonempty system, a small rational
solution on the given support yields integer numerators and a common positive denominator.
The verifier checks the support size and the scaled equations. An empty system has a
constant-size certificate even when its binary-encoded dimension is large.

The problem is MP5 in M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide
to the Theory of NP-Completeness*, W. H. Freeman (1979).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open ComplexityTheory.IsPolyTime (combine)
open Partition (reduceToSubsetSum)
open Partition.MembershipMachine (isPolyTime_reduceToSubsetSum)
open scoped BigOperators Matrix

private abbrev Instance := MinimumWeightSolutionToLinearEquationsInstance

private def signedPair (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

@[simp] private theorem intOf_signedPair (z : ℤ) : intOf (signedPair z) = z := by
  unfold intOf signedPair
  omega

private theorem pair_length {b : Bits} {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {u : α} {v : β} (h : bitDecode b = some (u, v)) :
    (firstFrame b).length ≤ b.length ∧ (afterFrame b).length ≤ b.length := by
  obtain ⟨p, r, hr, _, _⟩ := decoded_pair_parts h
  rw [hr, firstFrame_delimit, afterFrame_delimit]
  simp only [List.length_append, length_delimit]
  omega

private theorem member_payload {α : Type} [BitstringEncoding α] {b : Bits} {as : List α}
    (h : bitDecode b = some as) {a : α} (ha : a ∈ as) :
    ∃ p : Bits, bitDecode p = some a ∧ p.length ≤ b.length := by
  change (undelimitBlocks b).bind (·.mapM bitDecode) = some as at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  have hps := List.mapM_eq_some_iff_forall₂.mp hm
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
  have hj : j.val < ps.length := by simp [hps.length_eq]
  have hdec := (List.forall₂_iff_get.mp hps).2 j.val hj j.isLt
  rw [blocks_decode_sound hp]
  refine ⟨ps[j.val], hdec, ?_⟩
  have hmem : delimit ps[j.val] ∈ ps.map delimit := List.mem_map_of_mem (List.getElem_mem _)
  have hlen : (delimit ps[j.val]).length ≤ ((ps.map delimit).flatten).length := by
    rw [List.length_flatten]
    exact List.le_sum_of_mem (List.mem_map_of_mem hmem)
  simp only [length_delimit] at hlen
  omega

private theorem pair_width {b : Bits} {a : ℕ × ℕ} (h : bitDecode b = some a) :
    a.1 < 2 ^ (b.length + 1) ∧ a.2 < 2 ^ (b.length + 1) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  have hl := pair_length h
  have size (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
    have hh := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    simpa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using hh
  exact ⟨Nat.size_le.mp ((Option.some.inj h₁ ▸ size (firstFrame b)).trans (by omega)),
    Nat.size_le.mp ((Option.some.inj h₂ ▸ size (afterFrame b)).trans (by omega))⟩

private def PairFits (l : ℕ) (a : ℕ × ℕ) : Prop := a.1 < 2 ^ l ∧ a.2 < 2 ^ l

private theorem PairFits.mono {l k : ℕ} {a : ℕ × ℕ} (h : PairFits l a) (hl : l ≤ k) :
    PairFits k a :=
  ⟨h.1.trans_le (Nat.pow_le_pow_right (by decide) hl),
    h.2.trans_le (Nat.pow_le_pow_right (by decide) hl)⟩

private theorem PairFits.int_bound {l : ℕ} {a : ℕ × ℕ} (h : PairFits l a) :
    |intOf a| ≤ (2 : ℤ) ^ l := by
  have h₁ : (a.1 : ℤ) < 2 ^ l := by exact_mod_cast h.1
  have h₂ : (a.2 : ℤ) < 2 ^ l := by exact_mod_cast h.2
  rw [intOf, abs_le]
  omega

private theorem instance_width {b : Bits} {i : Instance} (h : bitDecode b = some i) :
    i.2.1.length ≤ b.length ∧
    ∀ e ∈ i.2.1, e.1.length ≤ b.length ∧ PairFits (b.length + 1) e.2 ∧
      ∀ a ∈ e.1, PairFits (b.length + 1) a := by
  obtain ⟨_, hi⟩ := decode_pair_fields h
  obtain ⟨he, _⟩ := decode_pair_fields hi
  have ht := pair_length h
  have hs := pair_length hi
  have hlen := hs.1.trans ht.2
  refine ⟨(decoded_list_length_le he).trans hlen, fun e hem => ?_⟩
  obtain ⟨r, hr, hrl⟩ := member_payload he hem
  obtain ⟨ha, hb⟩ := decode_pair_fields hr
  have hl := pair_length hr
  refine ⟨(decoded_list_length_le ha).trans (hl.1.trans (hrl.trans hlen)),
    (PairFits.mono (pair_width hb) (by omega)), fun a ham => ?_⟩
  obtain ⟨p, hp, hpl⟩ := member_payload ha ham
  exact PairFits.mono (pair_width hp) (by omega)

private def width (n : ℕ) : ℕ := (n + 1) * (3 * n + 3) ^ 2

private theorem small_scaled {b : Bits} {i : Instance} (hi : bitDecode b = some i)
    (hw : WellFormed i) (hne : i.2.1 ≠ []) (hf : MinimumWeightSolutionToLinearEquationsFeasible i) :
    ∃ (d : ℕ) (z : Fin i.1 → ℤ), 0 < d ∧ d < 2 ^ width b.length ∧
      (∀ j, (z j).natAbs < 2 ^ width b.length) ∧
      (Finset.univ.filter fun j => z j ≠ 0).card ≤ i.2.2 ∧
      ∀ e ∈ i.2.1, ∑ j : Fin i.1, intOf (e.1.getD j (0, 0)) * z j = intOf e.2 * (d : ℤ) := by
  classical
  obtain ⟨y, hyc, hy⟩ := hf
  obtain ⟨hn, hb⟩ := instance_width hi
  have hm : i.1 ≤ b.length := by
    cases he : i.2.1 with
    | nil => exact (hne he).elim
    | cons e es =>
      have hmem : e ∈ i.2.1 := by simp [he]
      exact (hw.1 e hmem).symm.le.trans (hb e hmem).1
  -- Fix signs before applying the nonnegative feasibility bound. Zero signs preserve sparsity.
  let s (j : Fin i.1) : ℤ := if y j < 0 then -1 else if y j = 0 then 0 else 1
  have hs (j : Fin i.1) : (s j : ℚ) * |y j| = y j := by
    unfold s
    split_ifs with h₁ h₂
    · simp [abs_of_neg h₁]
    · simp [h₂]
    · simp [abs_of_nonneg (le_of_not_gt h₁)]
  have hs₀ (j : Fin i.1) (hj : y j = 0) : s j = 0 := by simp [s, hj]
  have hs₁ (j : Fin i.1) : |s j| ≤ 1 := by unfold s; split_ifs <;> decide
  let A : Matrix (Fin i.2.1.length) (Fin i.1) ℤ :=
    Matrix.of fun k j => intOf ((i.2.1.get k).1.getD j (0, 0)) * s j
  let rhs (k : Fin i.2.1.length) := intOf (i.2.1.get k).2
  have hA (k : Fin i.2.1.length) (j : Fin i.1) : |A k j| ≤ (2 : ℤ) ^ (b.length + 1) := by
    have he := (hb (i.2.1.get k) (List.get_mem ..)).2.2
    have hj : j.val < (i.2.1.get k).1.length := by
      rw [hw.1 _ (List.get_mem ..)]
      exact j.isLt
    change |intOf ((i.2.1.get k).1.getD j (0, 0)) * s j| ≤ _
    rw [abs_mul, List.getD_eq_getElem _ _ hj]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hs₁ j)).trans
      (he _ (List.getElem_mem hj)).int_bound
  have hr (k : Fin i.2.1.length) : |rhs k| ≤ (2 : ℤ) ^ (b.length + 1) :=
    (hb _ (List.get_mem ..)).2.1.int_bound
  have hAy : (A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j => |(y j : ℝ)|) =
      fun k => (rhs k : ℝ) := by
    funext k
    have he := hy _ (List.get_mem i.2.1 k)
    have hr' : ∑ j : Fin i.1, (intOf ((i.2.1.get k).1.getD j (0, 0)) : ℝ) * (y j : ℝ) =
        (rhs k : ℝ) := by exact_mod_cast he
    rw [← hr']
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Int.cast_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (s j : ℝ) * |(y j : ℝ)| = (y j : ℝ) := by exact_mod_cast hs j
    rw [mul_assoc, hj]
  obtain ⟨q, _, hq, hsize⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le A rhs
      (b.length + 1) hA hr (fun j => abs_nonneg _) hAy
  let B := (3 * b.length + 3) ^ 2
  have hB : (Fintype.card (Fin i.1) + Fintype.card (Fin i.2.1.length) + (b.length + 1) + 2) ^ 2
      ≤ B := by
    simp only [Fintype.card_fin]
    exact Nat.pow_le_pow_left (by omega) _
  have hd (j : Fin i.1) : (q j).den < 2 ^ B :=
    Nat.size_le.mp ((hsize j).2.trans hB)
  have hnum (j : Fin i.1) : (q j).num.natAbs < 2 ^ B :=
    Nat.size_le.mp ((hsize j).1.trans hB)
  -- Clearing all denominators together keeps every row equation at the same scale.
  let d := ∏ j : Fin i.1, (q j).den
  let f (j : Fin i.1) := ∏ k ∈ (Finset.univ.erase j), (q k).den
  let z (j : Fin i.1) := s j * (f j : ℤ) * (q j).num
  have hpos (t : Finset (Fin i.1)) : 0 < ∏ j ∈ t, (q j).den :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (q j).pos.ne')
  have hdpos : 0 < d := hpos Finset.univ
  have hdf (j : Fin i.1) : (q j).den * f j = d :=
    Finset.mul_prod_erase Finset.univ (fun k => (q k).den) (Finset.mem_univ j)
  have hprod (t : Finset (Fin i.1)) : ∏ j ∈ t, (q j).den ≤ 2 ^ (b.length * B) := by
    calc
      _ ≤ ∏ _ ∈ t, 2 ^ B := Finset.prod_le_prod fun j _ => (hd j).le
      _ = 2 ^ (t.card * B) := by rw [Finset.prod_const, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
        ((Finset.card_le_univ _).trans (by simpa using hm)))
  have hfz (j : Fin i.1) : (z j : ℚ) = (d : ℚ) * ((s j : ℚ) * q j) := by
    have he : (d : ℚ) = ((q j).den : ℚ) * (f j : ℚ) := by exact_mod_cast (hdf j).symm
    have hnz : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (q j).pos)
    have hmul : ((q j).den : ℚ) * q j = ((q j).num : ℚ) := by
      calc
        _ = ((q j).den : ℚ) * (((q j).num : ℚ) / ((q j).den : ℚ)) :=
          congrArg _ (Rat.num_div_den (q j)).symm
        _ = _ := by field_simp
    rw [he]
    push_cast [z]
    calc
      _ = (f j : ℚ) * (s j : ℚ) * ((q j).num : ℚ) := by ring
      _ = _ := by rw [← hmul]; ring
  have hzc : (Finset.univ.filter fun j => z j ≠ 0).card ≤ i.2.2 := by
    refine (Finset.card_le_card ?_).trans hyc
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact fun hh => hj (by simp [z, hs₀ j hh])
  refine ⟨d, z, hdpos, ?_, ?_, hzc, fun e he => ?_⟩
  · refine (hprod Finset.univ).trans_lt ?_
    apply Nat.pow_lt_pow_right (by decide)
    have hBp : 0 < B := by dsimp [B]; positivity
    change b.length * B < (b.length + 1) * B
    rw [Nat.add_mul, one_mul]
    omega
  · intro j
    have hsg : (s j).natAbs ≤ 1 := by
      have hp := hs₁ j
      rw [Int.abs_eq_natAbs] at hp
      exact_mod_cast hp
    have hfp : 0 < f j := hpos (Finset.univ.erase j)
    calc
      (z j).natAbs = (s j).natAbs * f j * (q j).num.natAbs := by simp [z, Int.natAbs_mul]
      _ ≤ f j * (q j).num.natAbs := by
        simpa using Nat.mul_le_mul_right ((q j).num.natAbs) (Nat.mul_le_mul_right (f j) hsg)
      _ < f j * 2 ^ B := Nat.mul_lt_mul_of_pos_left (hnum j) hfp
      _ ≤ 2 ^ (b.length * B) * 2 ^ B := Nat.mul_le_mul_right _ (hprod _)
      _ = _ := by rw [← pow_add, width, Nat.add_mul, one_mul]
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp he
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hk := congrFun hq k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Int.cast_mul] at hk
    simp only [hfz]
    rw [← hk, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [rhs]
    ring

/-! ## Checking the certificate -/

private abbrev RowCert := List ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ × List ℕ
private abbrev Cert := ℕ × List (ℕ × ℕ) × List ℕ × List RowCert

private def posTerm (u : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := u.1.1 * u.2.1 + u.1.2 * u.2.2
private def negTerm (u : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := u.1.1 * u.2.2 + u.1.2 * u.2.1
private def indicator (z : ℕ × ℕ) : ℕ := if z.1 = z.2 then 0 else 1

private def rowValid (d : ℕ) (zs : List (ℕ × ℕ)) (e : (List (ℕ × ℕ) × (ℕ × ℕ))) (t : RowCert) : Prop :=
  t.1.map Prod.fst = e.1 ∧ t.1.map Prod.snd = zs ∧
    t.1.map posTerm = t.2.1 ∧ t.1.map negTerm = t.2.2 ∧
    t.2.1.sum + e.2.2 * d = t.2.2.sum + e.2.1 * d

private structure CertificateChecks (i : Instance) (c : Cert) : Prop where
  wellFormed : WellFormed i
  denominator_pos : 0 < c.1
  indicators : c.2.1.map indicator = c.2.2.1
  weight_le : c.2.2.1.sum ≤ i.2.2
  equations : List.Forall₂ (rowValid c.1 c.2.1) i.2.1 c.2.2.2

private theorem read_sum {b : Bits} {ns : List ℕ} (h : bitDecode b = some ns) :
    decodeNat (firstFrame (reduceToSubsetSum b)) = ns.sum := by
  simp [reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit, decode_encodeNat]

private def plus (a b : Bits) : Bits := encodeNat (decodeNat a + decodeNat b)
private def times (a b : Bits) : Bits := encodeNat (decodeNat a * decodeNat b)

private def pairEq (a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def countCheck (_ z c : Bits) : Bool :=
  let zero := decide (decodeNat (firstFrame z) = decodeNat (afterFrame z))
  decide (decodeNat (if zero then [] else [true]) = decodeNat c)

private def scaledTotal (terms factor d : Bits) : Bits :=
  plus (firstFrame (reduceToSubsetSum terms)) (times factor d)

private def term (p : Bool) (u : Bits) : Bits :=
  let a := firstFrame u
  let z := afterFrame u
  if p then
    plus (times (firstFrame a) (firstFrame z)) (times (afterFrame a) (afterFrame z))
  else
    plus (times (firstFrame a) (afterFrame z)) (times (afterFrame a) (firstFrame z))

private def rowCheck (ctx e t : Bits) : Bool :=
  let d := firstFrame ctx
  let zs := afterFrame ctx
  let us := firstFrame t
  let ps := firstFrame (afterFrame t)
  let ns := afterFrame (afterFrame t)
  let rhs := afterFrame e
  all2 (fun _ a u => pairEq a (firstFrame u)) [] (firstFrame e) us &&
    all2 (fun _ z u => pairEq z (afterFrame u)) [] zs us &&
    all2 (fun _ u p => decide (decodeNat (term true u) = decodeNat p)) [] us ps &&
    all2 (fun _ u n => decide (decodeNat (term false u) = decodeNat n)) [] us ns &&
    decide (decodeNat (scaledTotal ps (afterFrame rhs) d) =
      decodeNat (scaledTotal ns (firstFrame rhs) d))

private def checkInstance (x : Bits) : Bool :=
  let m := firstFrame x
  let rows := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  (bitDecode (α := Instance) x).isSome &&
    allF (fun n r => frameCountEq n (firstFrame r)) m rows &&
    decide (0 < decodeNat k) && !decide (decodeNat m < decodeNat k)

private def checkWeight (k w : Bits) : Bool :=
  let zs := firstFrame (afterFrame w)
  let counts := firstFrame (afterFrame (afterFrame w))
  (bitDecode (α := Cert) w).isSome && decide (0 < decodeNat (firstFrame w)) &&
    all2 countCheck [] zs counts && !decide (decodeNat k < decodeNat
      (firstFrame (reduceToSubsetSum counts)))

private def verify (x w : Bits) : Bool :=
  let rows := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  let numerators := firstFrame (afterFrame w)
  let traces := afterFrame (afterFrame (afterFrame w))
  checkInstance x && checkWeight k w &&
    all2 rowCheck (delimit (firstFrame w) ++ numerators) rows traces

private theorem polyPlus {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => plus (a s) (b s)) := polyEncodeAdd ha hb

private theorem polyTimes {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => times (a s) (b s)) := polyEncodeMul ha hb

private theorem polyPairEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => pairEq (a s) (b s)) :=
  combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private theorem polyCount :
    IsPolyTime (fun s => countCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) := by
  have hz := polyAfterFrame.comp polyFirstFrame
  exact polyNatEq (polyIte (polyNatEq (hz.comp polyFirstFrame) (hz.comp polyAfterFrame))
    (polyConst []) (polyConst [true])) (polyAfterFrame.comp polyAfterFrame)

private theorem polyTerm {u : Bits → Bits} (hu : IsPolyTime u) (p : Bool) :
    IsPolyTime (fun s => term p (u s)) := by
  have ha := hu.comp polyFirstFrame
  have hz := hu.comp polyAfterFrame
  cases p
  · exact polyPlus (polyTimes (ha.comp polyFirstFrame) (hz.comp polyAfterFrame))
      (polyTimes (ha.comp polyAfterFrame) (hz.comp polyFirstFrame))
  · exact polyPlus (polyTimes (ha.comp polyFirstFrame) (hz.comp polyFirstFrame))
      (polyTimes (ha.comp polyAfterFrame) (hz.comp polyAfterFrame))

private theorem polyRow :
    IsPolyTime (fun s => rowCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have he := hA.comp hF
  have ht := hA.comp hA
  have hu := ht.comp hF
  have hp := (ht.comp hA).comp hF
  have hn := (ht.comp hA).comp hA
  have hd := hF.comp hF
  have hr := he.comp hA
  have h₁ := polyAll2
    (P := fun _ a u => pairEq a (firstFrame u)) (polyPairEq he (ht.comp hF))
    (polyConst []) (he.comp hF) hu
  have h₂ := polyAll2
    (P := fun _ z u => pairEq z (afterFrame u)) (polyPairEq he (ht.comp hA))
    (polyConst []) (hF.comp hA) hu
  have h₃ := polyAll2 (P := fun _ u p => decide (decodeNat (term true u) = decodeNat p))
    (polyNatEq (polyTerm he true) ht) (polyConst []) hu hp
  have h₄ := polyAll2 (P := fun _ u n => decide (decodeNat (term false u) = decodeNat n))
    (polyNatEq (polyTerm he false) ht) (polyConst []) hu hn
  have h₅ := polyNatEq
    (polyPlus ((hp.comp isPolyTime_reduceToSubsetSum).comp hF) (polyTimes (hr.comp hA) hd))
    (polyPlus ((hn.comp isPolyTime_reduceToSubsetSum).comp hF) (polyTimes (hr.comp hF) hd))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄) h₅

private theorem polyCheckInstance {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => checkInstance (x s) := by
  have dec : PolyDecodable Instance := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have hm := hx.comp polyFirstFrame
  have htail := hx.comp polyAfterFrame
  have hk := htail.comp polyAfterFrame
  have rows := polyAllF (P := fun n r => frameCountEq n (firstFrame r))
    (polyFrameCountEq polyFirstFrame (polyAfterFrame.comp polyFirstFrame)) hm
    (htail.comp polyFirstFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and (dec _ hx) rows)
    (polyNatLt (polyConst []) hk)) (polyNotB (polyNatLt hm hk))

private theorem polyCheckWeight {k w : Bits → Bits} (hk : IsPolyTime k) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkWeight (k s) (w s) := by
  have dec : PolyDecodable Cert := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have htail := hw.comp polyAfterFrame
  have hc := (htail.comp polyAfterFrame).comp polyFirstFrame
  have flags := polyAll2 polyCount (polyConst []) (htail.comp polyFirstFrame) hc
  have weight := (hc.comp isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (dec _ hw)
    (polyNatLt (polyConst []) (hw.comp polyFirstFrame))) flags) (polyNotB (polyNatLt hk weight))

private theorem polyVerify : IsPolyTime (Function.uncurry verify) := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp unframe
  have hw := polyAfterFrame.comp unframe
  have instanceTail := hx.comp polyAfterFrame
  have certTail := hw.comp polyAfterFrame
  have checks := combine Bool.and (polyCheckInstance hx)
    (polyCheckWeight (instanceTail.comp polyAfterFrame) hw)
  have equations := polyAll2 polyRow
    (polyPack (hw.comp polyFirstFrame) (certTail.comp polyFirstFrame))
    (instanceTail.comp polyFirstFrame) ((certTail.comp polyAfterFrame).comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and checks equations) ?_
  rintro ⟨x, w⟩
  change _ = verify x w
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem read_pair {b : Bits} {a : ℕ × ℕ} (h : bitDecode b = some a) :
    decodeNat (firstFrame b) = a.1 ∧ decodeNat (afterFrame b) = a.2 :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem pairEq_iff {a b : Bits} {x y : ℕ × ℕ}
    (ha : bitDecode a = some x) (hb : bitDecode b = some y) : pairEq a b = true ↔ x = y := by
  simp [pairEq, (read_pair ha).1, (read_pair ha).2, (read_pair hb).1, (read_pair hb).2,
    Prod.ext_iff]

private theorem read_term {u : Bits} {o : (ℕ × ℕ) × (ℕ × ℕ)} (h : bitDecode u = some o) (p : Bool) :
    decodeNat (term p u) = if p then posTerm o else negTerm o := by
  obtain ⟨ha, hz⟩ := decode_pair_fields h
  cases p <;> simp [term, posTerm, negTerm, plus, times, decode_encodeNat,
    (read_pair ha).1, (read_pair ha).2, (read_pair hz).1, (read_pair hz).2]

private theorem check2 {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {R : α → β → Prop} {c xs ys : Bits}
    {as : List α} {bs : List β} (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs)
    (h : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → (P c x y = true ↔ R a b)) :
    all2 P c xs ys = true ↔ List.Forall₂ R as bs := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy (fun x y a b hx' hy' => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h x y a b hx' hy'])]
  simp [List.forall₂_iff_zip, List.all_eq_true, Prod.forall]

private theorem map_relation {α β : Type} (f : α → β) (as : List α) (bs : List β) :
    List.Forall₂ (fun a b => f a = b) as bs ↔ as.map f = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih => cases bs <;> simp [List.forall₂_cons, ih]

private theorem map_right_relation {α β : Type} (f : β → α) (as : List α) (bs : List β) :
    List.Forall₂ (fun a b => f b = a) as bs ↔ bs.map f = as := by
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih => cases bs <;> simp [List.forall₂_cons, ih]

private theorem rowCheck_iff {ctx e t : Bits} {d : ℕ} {zs : List (ℕ × ℕ)} {r : (List (ℕ × ℕ) × (ℕ × ℕ))} {v : RowCert}
    (hd : bitDecode (firstFrame ctx) = some d) (hz : bitDecode (afterFrame ctx) = some zs)
    (he : bitDecode e = some r) (ht : bitDecode t = some v) :
    rowCheck ctx e t = true ↔ rowValid d zs r v := by
  obtain ⟨ha, hr⟩ := decode_pair_fields he
  obtain ⟨hu, ht'⟩ := decode_pair_fields ht
  obtain ⟨hp, hn⟩ := decode_pair_fields ht'
  have h₁ : all2 (fun _ a u => pairEq a (firstFrame u)) [] (firstFrame e) (firstFrame t) = true ↔
      v.1.map Prod.fst = r.1 := by
    rw [← map_right_relation]
    exact check2 ha hu (fun _ _ _ _ ha' hu' =>
      (pairEq_iff ha' (decode_pair_fields hu').1).trans eq_comm)
  have h₂ : all2 (fun _ z u => pairEq z (afterFrame u)) [] (afterFrame ctx) (firstFrame t) = true ↔
      v.1.map Prod.snd = zs := by
    rw [← map_right_relation]
    exact check2 hz hu (fun _ _ _ _ hz' hu' =>
      (pairEq_iff hz' (decode_pair_fields hu').2).trans eq_comm)
  have h₃ : all2 (fun _ u p => decide (decodeNat (term true u) = decodeNat p)) [] (firstFrame t)
      (firstFrame (afterFrame t)) = true ↔ v.1.map posTerm = v.2.1 := by
    rw [← map_relation]
    exact check2 hu hp fun u p _ _ hu' hp' => by
      simp [read_term hu', Option.some.inj hp']
  have h₄ : all2 (fun _ u n => decide (decodeNat (term false u) = decodeNat n)) [] (firstFrame t)
      (afterFrame (afterFrame t)) = true ↔ v.1.map negTerm = v.2.2 := by
    rw [← map_relation]
    exact check2 hu hn fun u n _ _ hu' hn' => by
      simp [read_term hu', Option.some.inj hn']
  simp only [rowCheck, Bool.and_eq_true, h₁, h₂, h₃, h₄]
  simp only [scaledTotal, plus, times, decode_encodeNat, read_sum hp, read_sum hn, (read_pair hr).1,
    (read_pair hr).2, Option.some.inj hd, decide_eq_true_eq, rowValid, and_assoc]

private theorem verify_iff {x w : Bits} {i : Instance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify x w = true ↔ CertificateChecks i c := by
  obtain ⟨hm, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hx'
  obtain ⟨hd, hw'⟩ := decode_pair_fields hw
  obtain ⟨hz, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hc, ht⟩ := decode_pair_fields hw''
  have h₁ : allF (fun m e => frameCountEq m (firstFrame e)) (firstFrame x)
      (firstFrame (afterFrame x)) = true ↔ ∀ e ∈ i.2.1, e.1.length = i.1 := by
    rw [allF_decode (Q := fun e : (List (ℕ × ℕ) × (ℕ × ℕ)) => decide (e.1.length = i.1)) he
      (fun r e hr => by rw [frameCountEq_decode (decode_pair_fields hr).1, Option.some.inj hm])]
    simp [List.all_eq_true]
  have h₂ : all2 countCheck [] (firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame w))) = true ↔ c.2.1.map indicator = c.2.2.1 := by
    rw [← map_relation]
    refine check2 hz hc fun z k a n ha hn => ?_
    have hzero : decodeNat [] = 0 := rfl
    have hone : decodeNat [true] = 1 := rfl
    by_cases h : a.1 = a.2 <;>
      simp [countCheck, (read_pair ha).1, (read_pair ha).2, Option.some.inj hn,
        indicator, h, hzero, hone]
  have h₃ := check2 (P := rowCheck) (c := delimit (firstFrame w) ++ firstFrame (afterFrame w))
    he ht (fun _ _ _ _ hr hv => rowCheck_iff
      (by rwa [firstFrame_delimit]) (by rwa [afterFrame_delimit]) hr hv)
  simp only [verify, checkInstance, checkWeight, hx, hw, Option.isSome_some, Bool.and_eq_true,
    true_and, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, Option.some.inj hk, Option.some.inj hm,
    Option.some.inj hd, h₁, h₂, h₃, read_sum hc, and_assoc]
  constructor
  · rintro ⟨hs, hk, hm, hd, hflags, hweight, heqs⟩
    exact ⟨⟨hs, hk, hm⟩, hd, hflags, hweight, heqs⟩
  · rintro ⟨⟨hs, hk, hm⟩, hd, hflags, hweight, heqs⟩
    exact ⟨hs, hk, hm, hd, hflags, hweight, heqs⟩

/-! ## Correctness and size of certificates -/

private theorem ofFn_getD {α : Type} (xs : List α) (a : α) {m : ℕ} (h : xs.length = m) :
    List.ofFn (fun j : Fin m => xs.getD j a) = xs := by
  subst m
  refine Eq.trans ?_ (List.ofFn_get xs)
  congr 1
  funext j
  rw [List.get_eq_getElem, List.getD_eq_getElem _ _ j.isLt]

private theorem sum_indicators {m : ℕ} (z : Fin m → ℕ × ℕ) :
    ((List.ofFn z).map indicator).sum = (Finset.univ.filter fun j => intOf (z j) ≠ 0).card := by
  rw [List.map_ofFn, List.sum_ofFn, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (z j).1 = (z j).2
  · simp [indicator, intOf, h]
  · have hz : intOf (z j) ≠ 0 := by unfold intOf; omega
    simp [indicator, h, hz]

private theorem row_balance {m : ℕ} (u : Fin m → (ℕ × ℕ) × (ℕ × ℕ))
    (rhs : ℕ × ℕ) (d : ℕ) :
    ((List.ofFn u).map posTerm).sum + rhs.2 * d =
      ((List.ofFn u).map negTerm).sum + rhs.1 * d ↔
    ∑ j, intOf (u j).1 * intOf (u j).2 = intOf rhs * (d : ℤ) := by
  simp only [List.map_ofFn, List.sum_ofFn]
  have h : (∑ j, (posTerm (u j) : ℤ)) - ∑ j, (negTerm (u j) : ℤ) =
      ∑ j, intOf (u j).1 * intOf (u j).2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold intOf posTerm negTerm
    push_cast
    ring
  have hr : intOf rhs * (d : ℤ) = (rhs.1 : ℤ) * d - (rhs.2 : ℤ) * d := by
    unfold intOf
    ring
  rw [← h, hr]
  constructor
  · intro he
    have hh : (∑ j, (posTerm (u j) : ℤ)) + (rhs.2 : ℤ) * d =
        (∑ j, (negTerm (u j) : ℤ)) + (rhs.1 : ℤ) * d := by exact_mod_cast he
    omega
  · intro he
    have hh : (∑ j, (posTerm (u j) : ℤ)) + (rhs.2 : ℤ) * d =
        (∑ j, (negTerm (u j) : ℤ)) + (rhs.1 : ℤ) * d := by omega
    exact_mod_cast hh

private theorem cert_sound {i : Instance} {c : Cert} (h : CertificateChecks i c) :
    WellFormed i ∧ MinimumWeightSolutionToLinearEquationsFeasible i := by
  obtain ⟨hw, hd, hmap, hcount, ht⟩ := h
  refine ⟨hw, ?_⟩
  by_cases he : i.2.1 = []
  · exact ⟨fun _ => 0, by simp, by simp [he]⟩
  obtain ⟨e, hem⟩ := List.exists_mem_of_ne_nil _ he
  have row (e : (List (ℕ × ℕ) × (ℕ × ℕ))) (he : e ∈ i.2.1) : ∃ t, rowValid c.1 c.2.1 e t := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
    have hlt : j.val < c.2.2.2.length := by simp [← ht.length_eq]
    exact ⟨c.2.2.2[j.val], (List.forall₂_iff_get.mp ht).2 j.val j.isLt hlt⟩
  obtain ⟨t, ht'⟩ := row e hem
  have hlen : c.2.1.length = i.1 := by
    rw [← ht'.2.1, List.length_map, ← List.length_map (f := Prod.fst), ht'.1, hw.1 e hem]
  let z (j : Fin i.1) := c.2.1.getD j (0, 0)
  have hz : List.ofFn z = c.2.1 := ofFn_getD _ _ hlen
  have hdq : (c.1 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  refine ⟨fun j => (intOf (z j) : ℚ) / (c.1 : ℚ), ?_, fun r hr => ?_⟩
  · rw [← hmap, ← hz, sum_indicators] at hcount
    have hs : (Finset.univ.filter fun j => (intOf (z j) : ℚ) / (c.1 : ℚ) ≠ 0) =
        (Finset.univ.filter fun j => intOf (z j) ≠ 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h hj => h (by simp [hj]), fun h => div_ne_zero (by exact_mod_cast h) hdq⟩
    rw [hs]
    exact hcount
  obtain ⟨v, hv₁, hv₂, hp, hn, hbal⟩ := row r hr
  let u (j : Fin i.1) : (ℕ × ℕ) × (ℕ × ℕ) := (r.1.getD j (0, 0), z j)
  have hlu : v.1.length = i.1 := by
    simpa [List.length_map, hw.1 r hr] using congrArg List.length hv₁
  have hu : v.1 = List.ofFn u := by
    rw [← ofFn_getD v.1 ((0, 0), (0, 0)) hlu]
    congr 1
    funext j
    have hj : j.val < v.1.length := by simp [hlu]
    have ha : j.val < r.1.length := by simp [hw.1 r hr]
    have hz' : j.val < c.2.1.length := by simp [hlen]
    apply Prod.ext
    · simp only [u, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ ha]
      have hg := congrArg (fun l : List (ℕ × ℕ) => l[j.val]?) hv₁
      simpa [List.getElem?_map, hj, ha] using hg
    · simp only [u, z, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hz']
      have hg := congrArg (fun l : List (ℕ × ℕ) => l[j.val]?) hv₂
      simpa [List.getElem?_map, hj, hz'] using hg
  have hdot := (row_balance u r.2 c.1).mp (by rwa [← hu, hp, hn])
  have hq : ∑ j : Fin i.1, (intOf (r.1.getD j (0, 0)) : ℚ) * (intOf (z j) : ℚ) =
      (intOf r.2 : ℚ) * (c.1 : ℚ) := by exact_mod_cast hdot
  simp_rw [← mul_div_assoc, ← Finset.sum_div, hq, mul_div_cancel_right₀ _ hdq]

private def makeRow {m : ℕ} (z : Fin m → ℤ) (e : (List (ℕ × ℕ) × (ℕ × ℕ))) : RowCert :=
  let us := List.ofFn fun j : Fin m => (e.1.getD j (0, 0), signedPair (z j))
  (us, us.map posTerm, us.map negTerm)

private def makeCert (i : Instance) (d : ℕ) (z : Fin i.1 → ℤ) : Cert :=
  let zs := List.ofFn fun j => signedPair (z j)
  (d, zs, zs.map indicator, i.2.1.map (makeRow z))

private theorem makeCert_valid {i : Instance} {d : ℕ} {z : Fin i.1 → ℤ}
    (hw : WellFormed i) (hd : 0 < d)
    (hz : (Finset.univ.filter fun j => z j ≠ 0).card ≤ i.2.2)
    (he : ∀ e ∈ i.2.1, ∑ j : Fin i.1, intOf (e.1.getD j (0, 0)) * z j = intOf e.2 * (d : ℤ)) :
    CertificateChecks i (makeCert i d z) := by
  refine ⟨hw, hd, rfl, ?_, ?_⟩
  · simpa only [makeCert, sum_indicators, intOf_signedPair] using hz
  · refine List.forall₂_iff_get.mpr ⟨by simp [makeCert], fun k hk hk' => ?_⟩
    simp only [makeCert, List.get_eq_getElem, List.getElem_map]
    let e := i.2.1[k]
    have hem : e ∈ i.2.1 := List.getElem_mem hk
    change rowValid d (List.ofFn fun j => signedPair (z j)) e (makeRow z e)
    refine ⟨?_, by simp [makeRow, List.map_ofFn, Function.comp_def], rfl, rfl, ?_⟩
    · simpa [makeRow, List.map_ofFn, Function.comp_def] using
        ofFn_getD e.1 (0, 0) (hw.1 e hem)
    · exact (row_balance _ _ _).mpr (by simpa [intOf_signedPair] using he e hem)

private def pairSpace {R : Type} [Semiring R] (left right : R) : R := 2 * left + 1 + right

private def listSpace {R : Type} [Semiring R] (n entry : R) : R := n * (2 * entry + 1)

private def rowSpace {R : Type} [Semiring R] (n scalar : R) : R :=
  let signed := pairSpace scalar scalar
  let operands := listSpace n (pairSpace signed signed)
  let totals := listSpace n scalar
  pairSpace operands (pairSpace totals totals)

private theorem pairSpace_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {left : α} {right : β} {a b : ℕ}
    (hl : (bitEncode left).length ≤ a) (hr : (bitEncode right).length ≤ b) :
    (bitEncode (left, right)).length ≤ pairSpace a b := by
  change (delimit (bitEncode left) ++ bitEncode right).length ≤ _
  rw [List.length_append, length_delimit]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 1) hr

private theorem encoding_list_le {α : Type} [BitstringEncoding α] {xs : List α} {n B : ℕ}
    (hn : xs.length ≤ n) (h : ∀ x ∈ xs, (bitEncode x).length ≤ B) :
    (bitEncode xs).length ≤ n * (2 * B + 1) := by
  suffices h' : (bitEncode xs).length ≤ xs.length * (2 * B + 1) by
    exact h'.trans (Nat.mul_le_mul_right (2 * B + 1) hn)
  clear hn n
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih fun x hx => h x (by simp [hx])
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ (xs.length + 1) * (2 * B + 1)
    simp only [List.length_append, length_delimit, Nat.add_mul, one_mul]
    omega

private theorem encoding_nat_lt {a B : ℕ} (h : a < 2 ^ B) : (bitEncode a).length ≤ B := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr h

private theorem signedPair_fits {z : ℤ} {B : ℕ} (h : z.natAbs < 2 ^ B) :
    PairFits B (signedPair z) := by
  have hz : z.toNat ≤ z.natAbs := by cases z <;> simp
  have hn : (-z).toNat ≤ (-z).natAbs := by cases (-z) <;> simp
  exact ⟨hz.trans_lt h, hn.trans_lt (by simpa using h)⟩

private theorem product_fits {a z : ℕ × ℕ} {A B : ℕ} (ha : PairFits A a) (hz : PairFits B z) :
    posTerm (a, z) < 2 ^ (A + B + 1) ∧ negTerm (a, z) < 2 ^ (A + B + 1) := by
  have mul_bound {x y : ℕ} (hx : x < 2 ^ A) (hy : y < 2 ^ B) : x * y < 2 ^ (A + B) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ hx.le).trans_lt
      (Nat.mul_lt_mul_of_pos_left hy (by positivity))
  have h₁ := mul_bound ha.1 hz.1
  have h₂ := mul_bound ha.2 hz.2
  have h₃ := mul_bound ha.1 hz.2
  have h₄ := mul_bound ha.2 hz.1
  simp only [posTerm, negTerm, pow_succ]
  omega

private def certificateSpace {R : Type} [Semiring R] (n : R) : R :=
  let scalar := (n + 1) * (3 * n + 3) ^ 2 + (n + 1) + 1
  let numerators := listSpace n (pairSpace scalar scalar)
  let indicators := listSpace n scalar
  let traces := listSpace n (rowSpace n scalar)
  pairSpace scalar (pairSpace numerators (pairSpace indicators traces))

private theorem eval_certificateSpace (n : ℕ) :
    (certificateSpace Polynomial.X).eval n = certificateSpace n := by
  simp only [certificateSpace, rowSpace, pairSpace, listSpace, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_X]

private theorem makeCert_length {x : Bits} {i : Instance} {d : ℕ} {z : Fin i.1 → ℤ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hm : i.1 ≤ x.length)
    (hd : d < 2 ^ width x.length) (hz : ∀ j, (z j).natAbs < 2 ^ width x.length) :
    (bitEncode (makeCert i d z)).length ≤ certificateSpace x.length := by
  obtain ⟨hrows, hfit⟩ := instance_width hx
  let B := width x.length + (x.length + 1) + 1
  have hWB : width x.length ≤ B := by dsimp [B]; omega
  have hXB : x.length + 1 ≤ B := by dsimp [B]; omega
  have hpair {p : ℕ × ℕ} (hp : PairFits B p) :
      (bitEncode p).length ≤ pairSpace B B := pairSpace_le
    (encoding_nat_lt hp.1) (encoding_nat_lt hp.2)
  have hnum (j : Fin i.1) : PairFits (width x.length) (signedPair (z j)) :=
    signedPair_fits (hz j)
  have hrow (e : (List (ℕ × ℕ) × (ℕ × ℕ))) (he : e ∈ i.2.1) :
      (bitEncode (makeRow z e)).length ≤ rowSpace x.length B := by
    let u (j : Fin i.1) : (ℕ × ℕ) × (ℕ × ℕ) := (e.1.getD j (0, 0), signedPair (z j))
    have hu (j : Fin i.1) : PairFits (x.length + 1) (u j).1 := by
      have hj : j.val < e.1.length := by simp [hw.1 e he]
      change PairFits (x.length + 1) (e.1.getD j (0, 0))
      rw [List.getD_eq_getElem _ _ hj]
      exact (hfit e he).2.2 _ (List.getElem_mem hj)
    have hprod (j : Fin i.1) : posTerm (u j) < 2 ^ B ∧ negTerm (u j) < 2 ^ B := by
      simpa only [B, Nat.add_comm (x.length + 1)] using
        product_fits (hu j) (hnum j)
    change (bitEncode (List.ofFn u, (List.ofFn u).map posTerm,
      (List.ofFn u).map negTerm)).length ≤ _
    refine pairSpace_le (encoding_list_le (by simpa using hm) ?_)
      (pairSpace_le (encoding_list_le (by simpa using hm) ?_)
        (encoding_list_le (by simpa using hm) ?_))
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact pairSpace_le (hpair ((hu j).mono hXB)) (hpair ((hnum j).mono hWB))
    · intro a ha
      rw [List.map_ofFn] at ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact encoding_nat_lt (hprod j).1
    · intro a ha
      rw [List.map_ofFn] at ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact encoding_nat_lt (hprod j).2
  unfold certificateSpace makeCert
  refine pairSpace_le (encoding_nat_lt (hd.trans_le (Nat.pow_le_pow_right (by decide) hWB)))
    (pairSpace_le (encoding_list_le (by simpa using hm) ?_)
      (pairSpace_le (encoding_list_le (by simpa using hm) ?_)
        (encoding_list_le (by simpa using hrows) ?_)))
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact hpair ((hnum j).mono hWB)
  · intro a ha
    rw [List.map_ofFn] at ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hB : 0 < B := by dsimp [B]; omega
    have hi : indicator (signedPair (z j)) ≤ 1 := by unfold indicator; split_ifs <;> decide
    exact encoding_nat_lt (hi.trans_lt (Nat.one_lt_two_pow_iff.mpr hB.ne'))
  · intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact hrow e he

private theorem cert_complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MinimumWeightSolutionToLinearEquationsFeasible i) :
    ∃ c : Cert, CertificateChecks i c ∧ (bitEncode c).length ≤ certificateSpace x.length := by
  by_cases he : i.2.1 = []
  · refine ⟨(1, [], [], []), ⟨hw, by decide, rfl, by simp, by simp [he]⟩, ?_⟩
    change 5 ≤ _
    simp only [certificateSpace, pairSpace]
    omega
  obtain ⟨d, z, hd, hd', hz, hweight, hrows⟩ := small_scaled hx hw he hf
  obtain ⟨e, hem⟩ := List.exists_mem_of_ne_nil _ he
  have hm : i.1 ≤ x.length := (hw.1 e hem).symm.le.trans ((instance_width hx).2 e hem).1
  exact ⟨makeCert i d z, makeCert_valid hw hd hweight hrows, makeCert_length hx hw hm hd' hz⟩

/-- **MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumWeightSolutionToLinearEquations_mem_NP :
    minimumWeightSolutionToLinearEquationsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨certificateSpace Polynomial.X, Function.uncurry verify, polyVerify, fun x => ?_⟩
  simp only [Function.uncurry, eval_certificateSpace]
  cases hx : bitDecode (α := Instance) x with
  | none => simp [minimumWeightSolutionToLinearEquationsDec, verify, checkInstance, hx]
  | some i =>
    simp only [minimumWeightSolutionToLinearEquationsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := cert_complete hx hw hf
      exact ⟨bitEncode c, hl, (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, checkWeight, hw] at hv
      | some c => exact cert_sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
