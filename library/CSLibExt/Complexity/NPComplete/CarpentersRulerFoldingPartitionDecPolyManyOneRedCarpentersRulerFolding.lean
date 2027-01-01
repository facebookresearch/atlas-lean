/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.Partition
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CarpentersRulerFoldingDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.CookLevin

/-!
# PARTITION reduces to CARPENTER'S RULER FOLDING

## Main results

* `MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding.partitionDec_polyManyOneRed_carpentersRulerFolding` ([source](https://doi.org/10.1137/0214025))
  gives a polynomial-time reduction preserving the decision on every bit string.

## References

* J. Hopcroft, D. Joseph and S. Whitesides, "On the movement of robot arms in 2-dimensional bounded
  regions", SIAM Journal on Computing 14 (1985), 315-333, doi:10.1137/0214025.
* J. Hopcroft, D. Joseph and S. Whitesides, "Movement problems for 2-dimensional linkages",
  SIAM Journal on Computing 13(3) (1984), 610–629, doi:10.1137/0213038.
* [G. Călinescu and A. Dumitrescu, *The carpenter's ruler folding problem*
  (Combinatorial and Computational Geometry, MSRI Publications 52, 2005,
  155–166)][calinescuDumitrescu2005]
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding

open Partition

private theorem partition_filter (as : List ℕ) :
    PartitionFeasible (as.filter (· != 0)) ↔ PartitionFeasible as := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.trans List.filter_sublist, by simpa using he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s.filter (· != 0), hs.filter _, by simpa using he⟩

private theorem prefix_bounds (as : List ℕ) (ds : List Bool) (j : ℕ) :
    -(as.sum : ℤ) ≤ jointPos as ds j ∧ jointPos as ds j ≤ (as.sum : ℤ) := by
  induction as generalizing ds j with
  | nil => simp [jointPos]
  | cons a as ih =>
    cases ds with
    | nil =>
      simp only [jointPos, List.zipWith_nil_right, List.take_nil, List.sum_nil]
      have : (0 : ℤ) ≤ ((a :: as).sum : ℤ) := Int.natCast_nonneg _
      omega
    | cons d ds =>
      cases j with
      | zero =>
        simp only [jointPos, List.take_zero, List.sum_nil]
        have : (0 : ℤ) ≤ ((a :: as).sum : ℤ) := Int.natCast_nonneg _
        omega
      | succ j =>
        have h := ih ds j
        cases d <;> simp [jointPos, List.sum_cons] at h ⊢ <;> omega

private theorem selection_of_dirs (as : List ℕ) (ds : List Bool)
    (hd : ds.length = as.length) :
    ∃ s : List ℕ, s.Sublist as ∧
      (s.sum : ℤ) * 2 = (as.sum : ℤ) + jointPos as ds as.length := by
  induction as generalizing ds with
  | nil =>
    exact ⟨[], .slnil, by simp [jointPos]⟩
  | cons a as ih =>
    cases ds with
    | nil => simp at hd
    | cons d ds =>
      obtain ⟨s, hs, he⟩ := ih ds (by simpa using hd)
      cases d with
      | false =>
        exact ⟨s, hs.cons a, by simp [jointPos, List.sum_cons] at he ⊢; omega⟩
      | true =>
        exact ⟨a :: s, hs.cons_cons a, by simp [jointPos, List.sum_cons] at he ⊢; omega⟩

private theorem dirs_of_selection (s as : List ℕ) (hs : s.Sublist as) :
    ∃ ds : List Bool, ds.length = as.length ∧
      jointPos as ds as.length = (s.sum : ℤ) * 2 - (as.sum : ℤ) := by
  induction hs with
  | slnil => exact ⟨[], rfl, by simp [jointPos]⟩
  | cons a hs ih =>
    obtain ⟨ds, hd, he⟩ := ih
    exact ⟨false :: ds, by simpa using hd,
      by simp [jointPos, List.sum_cons] at he ⊢; omega⟩
  | cons_cons a hs ih =>
    obtain ⟨ds, hd, he⟩ := ih
    exact ⟨true :: ds, by simpa using hd,
      by simp [jointPos, List.sum_cons] at he ⊢; omega⟩

private theorem partition_iff_dirs (as : List ℕ) :
    PartitionFeasible as ↔
      ∃ ds : List Bool, ds.length = as.length ∧ jointPos as ds as.length = 0 := by
  constructor
  · rintro ⟨s, hs, he⟩
    obtain ⟨ds, hd, hsum⟩ := dirs_of_selection s as hs
    exact ⟨ds, hd, by rw [hsum]; omega⟩
  · rintro ⟨ds, hd, he⟩
    obtain ⟨s, hs, hsum⟩ := selection_of_dirs as ds hd
    exact ⟨s, hs, by omega⟩

private def padded (as : List ℕ) (B : ℕ) : CarpentersRulerFoldingInstance :=
  (2 * B :: B :: (as ++ [B, 2 * B]), 2 * B)

private theorem joint_append (as bs : List ℕ) (ds es : List Bool)
    (hd : ds.length = as.length) (j : ℕ) :
    jointPos (as ++ bs) (ds ++ es) j =
      jointPos as ds j + jointPos bs es (j - as.length) := by
  simp [jointPos, List.zipWith_append hd.symm, List.take_append,
    List.length_zipWith, hd]

private theorem joint_full (as : List ℕ) (ds : List Bool) (j : ℕ)
    (hj : as.length ≤ j) : jointPos as ds j = jointPos as ds as.length := by
  unfold jointPos
  rw [List.take_of_length_le (by simp only [List.length_zipWith]; omega),
    List.take_of_length_le (by simp only [List.length_zipWith]; omega)]

private theorem padded_offset (as : List ℕ) (B : ℕ) (ds : List Bool)
    (hd : ds.length = as.length) (b₀ b₁ b₂ b₃ : Bool) (j : ℕ) :
    jointPos (padded as B).1 (b₀ :: b₁ :: (ds ++ [b₂, b₃])) (j + 2) =
      (if b₀ then ((2 * B : ℕ) : ℤ) else -((2 * B : ℕ) : ℤ)) +
      (if b₁ then (B : ℤ) else -(B : ℤ)) +
      jointPos as ds j + jointPos [B, 2 * B] [b₂, b₃] (j - as.length) := by
  rw [show j + 2 = (j + 1) + 1 by omega]
  simp only [padded, jointPos, List.zipWith_cons_cons, List.take_succ_cons,
    List.sum_cons]
  rw [← jointPos, joint_append as [B, 2 * B] ds [b₂, b₃] hd]
  simp [jointPos]
  omega

private theorem padded_positions (as : List ℕ) (B : ℕ) (ds : List Bool)
    (hd : ds.length = as.length) (b₀ b₁ b₂ b₃ : Bool) :
    let ls := (padded as B).1
    let dd := b₀ :: b₁ :: (ds ++ [b₂, b₃])
    let u : ℤ := if b₀ then ((2 * B : ℕ) : ℤ) else -((2 * B : ℕ) : ℤ)
    let v : ℤ := if b₁ then B else -B
    let w : ℤ := if b₂ then B else -B
    let z : ℤ := if b₃ then ((2 * B : ℕ) : ℤ) else -((2 * B : ℕ) : ℤ)
    jointPos ls dd 0 = 0 ∧ jointPos ls dd 1 = u ∧ jointPos ls dd 2 = u + v ∧
      jointPos ls dd (as.length + 2) = u + v + jointPos as ds as.length ∧
      jointPos ls dd (as.length + 3) = u + v + jointPos as ds as.length + w ∧
      jointPos ls dd (as.length + 4) = u + v + jointPos as ds as.length + w + z := by
  have h := padded_offset as B ds hd b₀ b₁ b₂ b₃
  simp only
  refine ⟨rfl, by simp [padded, jointPos], by simp [padded, jointPos], ?_, ?_, ?_⟩
  · simpa [jointPos] using h as.length
  · have hh := h (as.length + 1)
    rw [joint_full as ds (as.length + 1) (by omega)] at hh
    simpa [jointPos, Nat.add_assoc] using hh
  · have hh := h (as.length + 2)
    rw [joint_full as ds (as.length + 2) (by omega)] at hh
    simpa [jointPos, Nat.add_assoc, add_assoc] using hh

private theorem padded_feasible (as : List ℕ) (B : ℕ) (hB : as.sum < B) :
    RulerFoldingFeasible (padded as B) ↔ PartitionFeasible as := by
  constructor
  · rintro ⟨dd, hdd, hr⟩
    simp only [padded, List.length_cons, List.length_append, List.length_nil] at hdd hr
    cases dd with
    | nil => simp at hdd
    | cons b₀ dd =>
      cases dd with
      | nil => simp at hdd
      | cons b₁ rest =>
        simp only [List.length_cons] at hdd
        let ds := rest.take as.length
        have hd : ds.length = as.length := by simp [ds]; omega
        have ht : (rest.drop as.length).length = 2 := by simp at hdd; simp; omega
        obtain ⟨b₂, b₃, htail⟩ : ∃ b₂ b₃, rest.drop as.length = [b₂, b₃] := by
          generalize rest.drop as.length = tail at ht ⊢
          cases tail with
          | nil => simp at ht
          | cons b₂ tail =>
            cases tail with
            | nil => simp at ht
            | cons b₃ tail =>
              have hn : tail = [] := by simpa using ht
              exact ⟨b₂, b₃, by rw [hn]⟩
        have he : rest = ds ++ [b₂, b₃] := by
          rw [← htail, List.take_append_drop]
        rw [he] at hr
        obtain ⟨p₀, p₁, p₂, pn₂, pn₃, pn₄⟩ :=
          padded_positions as B ds hd b₀ b₁ b₂ b₃
        have hg (j j' : ℕ) (hj : j ≤ as.length + 4) (hj' : j' ≤ as.length + 4) :=
          hr j (by omega) j' (by omega)
        have h10 := hg 1 0 (by omega) (by omega)
        have h01 := hg 0 1 (by omega) (by omega)
        have h20 := hg 2 0 (by omega) (by omega)
        have h02 := hg 0 2 (by omega) (by omega)
        have h30 := hg (as.length + 3) 0 (by omega) (by omega)
        have h03 := hg 0 (as.length + 3) (by omega) (by omega)
        have h31 := hg (as.length + 3) 1 (by omega) (by omega)
        have h13 := hg 1 (as.length + 3) (by omega) (by omega)
        have h40 := hg (as.length + 4) 0 (by omega) (by omega)
        have h04 := hg 0 (as.length + 4) (by omega) (by omega)
        have h41 := hg (as.length + 4) 1 (by omega) (by omega)
        have h14 := hg 1 (as.length + 4) (by omega) (by omega)
        have hb := prefix_bounds as ds as.length
        have hz : jointPos as ds as.length = 0 := by
          simp only [padded] at p₀ p₁ p₂ pn₂ pn₃ pn₄
          cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul,
              Nat.cast_ofNat] at p₁ p₂ pn₂ pn₃ pn₄ <;>
            omega
        exact partition_iff_dirs as |>.mpr ⟨ds, hd, hz⟩
  · intro ha
    obtain ⟨ds, hd, hz⟩ := (partition_iff_dirs as).mp ha
    let dd := true :: false :: (ds ++ [true, false])
    have hpos (j : ℕ) (hj : j ≤ as.length + 4) :
        0 ≤ jointPos (padded as B).1 dd j ∧
          jointPos (padded as B).1 dd j ≤ (2 * B : ℕ) := by
      cases j with
      | zero => simp [jointPos]; omega
      | succ j =>
        cases j with
        | zero => simp [jointPos, padded, dd]; omega
        | succ j =>
          have ho := padded_offset as B ds hd true false true false j
          change _ = _ at ho
          simp only [Bool.false_eq_true, ↓reduceIte,
            Nat.cast_mul, Nat.cast_ofNat] at ho
          by_cases hj' : j ≤ as.length
          · have hb := prefix_bounds as ds j
            have hn : j - as.length = 0 := by omega
            rw [hn] at ho
            change jointPos (padded as B).1 (true :: false :: (ds ++ [true, false]))
              (j + 2) = 2 * (B : ℤ) - (B : ℤ) + jointPos as ds j + 0 at ho
            change 0 ≤ jointPos (padded as B).1
              (true :: false :: (ds ++ [true, false])) (j + 2) ∧ jointPos (padded as B).1
                (true :: false :: (ds ++ [true, false])) (j + 2) ≤ ((2 * B : ℕ) : ℤ)
            omega
          · have hfull := joint_full as ds j (by omega)
            rw [hfull, hz] at ho
            have hjn : j = as.length + 1 ∨ j = as.length + 2 := by omega
            rcases hjn with rfl | rfl
            · simp only [Nat.add_sub_cancel_left] at ho
              change jointPos (padded as B).1 (true :: false :: (ds ++ [true, false]))
                (as.length + 1 + 2) = 2 * (B : ℤ) - (B : ℤ) + 0 + (B : ℤ) at ho
              change 0 ≤ jointPos (padded as B).1
                (true :: false :: (ds ++ [true, false])) (as.length + 1 + 2) ∧
                jointPos (padded as B).1
                  (true :: false :: (ds ++ [true, false])) (as.length + 1 + 2) ≤
                    ((2 * B : ℕ) : ℤ)
              omega
            · simp only [Nat.add_sub_cancel_left] at ho
              have ht : jointPos [B, 2 * B] [true, false] 2 =
                  (B : ℤ) - ((2 * B : ℕ) : ℤ) := by simp [jointPos, sub_eq_add_neg]
              rw [ht] at ho
              change jointPos (padded as B).1 (true :: false :: (ds ++ [true, false]))
                (as.length + 2 + 2) = 2 * (B : ℤ) - (B : ℤ) + 0 +
                  ((B : ℤ) - ((2 * B : ℕ) : ℤ)) at ho
              change 0 ≤ jointPos (padded as B).1
                (true :: false :: (ds ++ [true, false])) (as.length + 2 + 2) ∧
                jointPos (padded as B).1
                  (true :: false :: (ds ++ [true, false])) (as.length + 2 + 2) ≤
                    ((2 * B : ℕ) : ℤ)
              omega
    refine ⟨dd, by simp [dd, padded, hd], ?_⟩
    intro j hj j' hj'
    have h := hpos j (by simpa [padded] using hj)
    have h' := hpos j' (by simpa [padded] using hj')
    change _ ≤ ((2 * B : ℕ) : ℤ)
    omega

open BitstringEncoding Computability
open ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan

private def zeroScan :=
  blocks [] (fun b => [true, b]) (fun o => if o.isSome then [false] else [])

private theorem zeroScan_frame (p r : List Bool) :
    zeroScan (delimit p ++ r) = (if p = [] then [] else delimit p) ++ zeroScan r := by
  unfold zeroScan
  rw [blocks_frame]
  induction p with
  | nil => simp
  | cons b p ih =>
    cases p with
    | nil => rfl
    | cons c p => simpa [delimit, List.append_assoc] using ih

private theorem zeroScan_frames (ps : List (List Bool)) :
    zeroScan (ps.map delimit).flatten =
      ((ps.filter (· != [])).map delimit).flatten := by
  induction ps with
  | nil => simp [zeroScan]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, zeroScan_frame, ih]
    cases p <;> simp

private def powerBits (x : List Bool) : List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false, false])) (fun _ => [false, true]) () x

private theorem powerBits_eq (x : List Bool) :
    powerBits x = List.replicate (2 * x.length + 1) false ++ [true] := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [powerBits, scan] at ih ⊢
    rw [ih]
    simp [List.replicate_succ, Nat.mul_add, Nat.add_assoc]

private theorem decode_power (n : ℕ) :
    decodeNat (List.replicate n false ++ [true]) = 2 ^ n := by
  have h (n : ℕ) :
      (decodePosNum (List.replicate n false ++ [true]) : ℕ) = 2 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, decodePosNum, PosNum.cast_bit0]
      rw [ih, pow_succ]
      omega
  simpa [decodeNat, decodeNum, List.append_eq_nil_iff] using h n

private theorem decode_bound (p : List Bool) : decodeNat p < 2 ^ (p.length + 1) := by
  have h (p : List Bool) : (decodePosNum p : ℕ) < 2 ^ (p.length + 1) := by
    induction p with
    | nil => decide
    | cons b p ih =>
      cases b with
      | false =>
        simp only [decodePosNum, PosNum.cast_bit0, List.length_cons, pow_succ] at ih ⊢
        omega
      | true =>
        cases p with
        | nil => decide
        | cons c p =>
          simp only [decodePosNum, List.cons_ne_nil, ↓reduceIte, PosNum.cast_bit1,
            List.length_cons, pow_succ] at ih ⊢
          omega
  cases p with
  | nil => decide
  | cons b p => simpa [decodeNat, decodeNum] using h (b :: p)

private theorem decode_zero (p : List Bool) : decodeNat p = 0 ↔ p = [] := by
  cases p with
  | nil => decide
  | cons b p =>
    have h := PosNum.to_nat_pos (decodePosNum (b :: p))
    simpa [decodeNat, decodeNum] using (Nat.ne_of_gt h)

private theorem decode_frames (ps : List (List Bool)) :
    bitDecode (α := List ℕ) (ps.map delimit).flatten = some (ps.map decodeNat) := by
  change ((undelimitBlocks (ps.map delimit).flatten).bind
    (fun xs => xs.mapM (fun p => some (decodeNat p)))) = _
  rw [undelimitBlocks_flatten_delimit]
  induction ps with
  | nil => rfl
  | cons p ps ih => simp_all

private theorem decoded_sum_bound (ps : List (List Bool)) :
    (ps.map decodeNat).sum < 2 ^ (2 * (ps.map delimit).flatten.length + 1) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    let n := (delimit p ++ (ps.map delimit).flatten).length
    have hp : decodeNat p < 2 ^ (2 * n) :=
      (decode_bound p).trans_le (Nat.pow_le_pow_right (by decide) (by
        simp [n, length_delimit]; omega))
    have hs : (ps.map decodeNat).sum < 2 ^ (2 * n) :=
      ih.trans_le (Nat.pow_le_pow_right (by decide) (by simp [n, length_delimit]; omega))
    simp only [List.map_cons, List.sum_cons, List.flatten_cons]
    change decodeNat p + (ps.map decodeNat).sum < 2 ^ (2 * n + 1)
    rw [pow_succ]
    omega

private theorem decode_filter (ps : List (List Bool)) :
    (ps.filter (· != [])).map decodeNat = (ps.map decodeNat).filter (· != 0) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p = [] <;> simp [decode_zero, ih, hp]

private def guardBits (x : List Bool) : List Bool := false :: powerBits x

private def linkBits (x : List Bool) : List Bool :=
  delimit (guardBits x) ++ delimit (powerBits x) ++ zeroScan x ++
    delimit (powerBits x) ++ delimit (guardBits x) ++ listRejectSuffix x

private def reduction (x : List Bool) : List Bool := delimit (linkBits x) ++ guardBits x

private theorem reduction_poly : ComplexityTheory.IsPolyTime reduction := by
  have hb : ComplexityTheory.IsPolyTime powerBits := polyScan _ _ _
  have hc : ComplexityTheory.IsPolyTime (fun _ : List Bool => [false]) := by
    have he : scan (fun (_ : Unit) (_ : Bool) => ((), [])) (fun _ => [false]) () =
        (fun _ : List Bool => [false]) := by
      funext x
      induction x <;> simp_all [scan]
    exact he ▸ polyScan _ _ _
  have hg : ComplexityTheory.IsPolyTime guardBits := polyAppend hc hb
  have hl : ComplexityTheory.IsPolyTime linkBits :=
    polyAppend (polyAppend (polyAppend (polyAppend
      (polyAppend (hg.comp polyDelimit) (hb.comp polyDelimit)) (polyBlocks _ _ _))
      (hb.comp polyDelimit)) (hg.comp polyDelimit)) polyListRejectSuffix
  exact polyAppend (hl.comp polyDelimit) hg

private theorem frames_shape (fuel : ℕ) (x : List Bool) (ps : List (List Bool))
    (h : undelimitBlocksAux fuel x = some ps) : x = (ps.map delimit).flatten := by
  induction fuel generalizing x ps with
  | zero =>
    cases x <;> simp [undelimitBlocksAux] at h
    subst ps
    rfl
  | succ fuel ih =>
    cases x with
    | nil => simp [undelimitBlocksAux] at h; subst ps; rfl
    | cons b x =>
      cases hu : undelimit (b :: x) with
      | none => simp [undelimitBlocksAux, hu] at h
      | some pr =>
        obtain ⟨p, r⟩ := pr
        cases ht : undelimitBlocksAux fuel r with
        | none => simp [undelimitBlocksAux, hu, ht] at h
        | some qs =>
          simp only [undelimitBlocksAux, hu, Option.bind_some, ht, Option.map_some,
            Option.some.injEq] at h
          subst ps
          have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
          rw [he, ih r qs ht]
          rfl

private theorem frames_last (ps : List (List Bool)) :
    (ps.map delimit).flatten.getLast? ≠ some true := by
  have hp (p : List Bool) : (delimit p).getLast? = some false := by
    induction p with
    | nil => rfl
    | cons b p ih =>
      simp only [delimit, List.getLast?_cons_cons]
      cases p <;> simp_all [delimit]
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.getLast?_append, hp]
    cases ht : (ps.map delimit).flatten.getLast? with
    | none => decide
    | some b => cases b <;> simp_all

private theorem bad_suffix (x : List Bool) : undelimitBlocks (x ++ [true]) = none := by
  cases h : undelimitBlocks (x ++ [true]) with
  | none => rfl
  | some ps =>
    have he := frames_shape (x ++ [true]).length (x ++ [true]) ps h
    have hl := frames_last ps
    rw [← he, List.getLast?_concat] at hl
    contradiction

private theorem reduction_decode (x : List Bool) (ps : List (List Bool))
    (hu : undelimitBlocks x = some ps) :
    bitDecode (α := CarpentersRulerFoldingInstance) (reduction x) =
      some (padded ((ps.map decodeNat).filter (· != 0)) (2 ^ (2 * x.length + 1))) := by
  have he := frames_shape x.length x ps hu
  have hz : zeroScan x = ((ps.filter (· != [])).map delimit).flatten := by
    rw [he, zeroScan_frames]
  let B := 2 ^ (2 * x.length + 1)
  have hb : decodeNat (powerBits x) = B := by rw [powerBits_eq, decode_power]
  have hg : decodeNat (guardBits x) = 2 * B := by
    simpa [guardBits, powerBits_eq, List.replicate_succ, pow_succ, Nat.mul_comm, B] using
      decode_power (2 * x.length + 1 + 1)
  let qs := [guardBits x, powerBits x] ++ ps.filter (· != []) ++ [powerBits x, guardBits x]
  have hl : linkBits x = (qs.map delimit).flatten := by
    simp [linkBits, qs, hz, listRejectSuffix, hu, List.map_append, List.flatten_append,
      List.append_assoc]
  have hd : bitDecode (α := List ℕ) (linkBits x) =
      some (2 * B :: B :: (((ps.map decodeNat).filter (· != 0)) ++ [B, 2 * B])) := by
    rw [hl, decode_frames]
    simp [qs, List.map_append, hg, hb, decode_filter]
  unfold bitDecode reduction
  unfold BitstringEncoding.instProd
  dsimp only
  rw [undelimit_delimit]
  dsimp only
  rw [hd]
  change some (_, decodeNat (guardBits x)) = _
  rw [hg]
  rfl

private theorem reduction_reject (x : List Bool) (hu : undelimitBlocks x = none) :
    bitDecode (α := CarpentersRulerFoldingInstance) (reduction x) = none := by
  have hl : undelimitBlocks (linkBits x) = none := by
    simpa [linkBits, listRejectSuffix, hu, List.append_assoc] using
      bad_suffix (delimit (guardBits x) ++ delimit (powerBits x) ++ zeroScan x ++
        delimit (powerBits x) ++ delimit (guardBits x))
  have hd : bitDecode (α := List ℕ) (linkBits x) = none := by
    change (undelimitBlocks (linkBits x)).bind _ = none
    rw [hl]
    rfl
  unfold bitDecode reduction
  unfold BitstringEncoding.instProd
  dsimp only
  rw [undelimit_delimit]
  dsimp only
  rw [hd]

private theorem reduction_correct (x : List Bool) :
    partitionDec x = carpentersRulerFoldingDec (reduction x) := by
  cases hu : undelimitBlocks x with
  | none =>
    have hi : bitDecode (α := List ℕ) x = none := by
      change (undelimitBlocks x).bind _ = none
      rw [hu]
      rfl
    simp [partitionDec, hi, carpentersRulerFoldingDec, reduction_reject x hu]
  | some ps =>
    have he := frames_shape x.length x ps hu
    have hi : bitDecode (α := List ℕ) x = some (ps.map decodeNat) := by
      rw [he, decode_frames]
    have hb : (ps.map decodeNat).sum < 2 ^ (2 * x.length + 1) := by
      rw [he]
      exact decoded_sum_bound ps
    have hf : ((ps.map decodeNat).filter (· != 0)).sum < 2 ^ (2 * x.length + 1) := by
      simpa using hb
    have hw : WellFormed
        (padded ((ps.map decodeNat).filter (· != 0)) (2 ^ (2 * x.length + 1))) := by
      have hB : 0 < 2 ^ (2 * x.length + 1) := by omega
      refine ⟨by simp [padded], ?_, by simp [padded]⟩
      intro l hl
      simp only [padded, List.mem_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hl
      rcases hl with rfl | rfl | hl | rfl | rfl <;> try omega
      simp only [List.mem_filter, bne_iff_ne] at hl
      omega
    simp [partitionDec, hi, carpentersRulerFoldingDec, reduction_decode x ps hu, hw,
      padded_feasible _ _ hf, partition_filter]

/-- **PARTITION reduces to CARPENTER'S RULER FOLDING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Hopcroft, Joseph and Whitesides (1985); Călinescu and
Dumitrescu (2005). -/
public theorem partitionDec_polyManyOneRed_carpentersRulerFolding :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec carpentersRulerFoldingDec
    := by
  exact ⟨reduction, reduction_poly, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding
