/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CosineProductIntegrationDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.CookLevin
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CosineProductIntegral

/-!
# COSINE PRODUCT INTEGRATION (nonzero form) belongs to NP

This module proves `cosineProductIntegrationNonzero_mem_NP`: the decision problem
`cosineProductIntegrationNonzeroDec` belongs to NP.

For integers $a_1, \dots, a_n$, the integral $\int_0^{2\pi} \prod_j \cos(a_j\theta)\,d\theta$ is
nonzero exactly when some set $S$ of positions has $\sum_{j \in S} a_j = \sum_{j \notin S} a_j$
(`MetaMathlibExt.integral_prod_map_cos_intCast_mul_ne_zero_iff`). Changing the sign of an entry
does not change whether such a set exists, so the instance is feasible exactly when PARTITION
accepts $(|a_1|, \dots, |a_n|)$ (`cosineProductIntegrationNonzeroFeasible_iff`).

So membership follows from `Partition.partitionDec_mem_NP` along a polynomial-time map on bit
strings (`mem_NP_of_polyManyOneRed`). An instance is a sequence of frames, one per integer, whose
payload is the frame of the bits `A` of the positive part followed by the bits `B` of the negative
part. On a well-formed instance one of `A` and `B` is empty, so `A ++ B` decodes under `decodeNat`
to the absolute value (it need not be the canonical encoding of that value), and the map replaces
each payload `delimit A ++ B` by `A ++ B`: the result decodes to the PARTITION instance of the
absolute values. When the input is not a well-formed instance (it is
not a sequence of frames, a payload does not begin with a complete frame, or both parts of an
integer are nonzero), the map appends `true`, and an output that ends in `true` does not decode.
The map is built from finite-state scans run inside the frames (`FrameMap.frameMap`) and the
payload test `positive` of `EqualCardinalityPartition`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration

/-! ### Feasibility is PARTITION of the absolute values -/

-- Splitting off the first entry: a sublist either skips it or keeps it.
private theorem exists_sublist_cons_iff (a : ℤ) (l : List ℤ) (t : ℤ) :
    (∃ s : List ℤ, s.Sublist (a :: l) ∧ 2 * s.sum - (a :: l).sum = t) ↔
      (∃ s : List ℤ, s.Sublist l ∧ 2 * s.sum - l.sum = t + a) ∨
        ∃ s : List ℤ, s.Sublist l ∧ 2 * s.sum - l.sum = t - a := by
  constructor
  · rintro ⟨s, hs, he⟩
    rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
    · exact Or.inl ⟨s, hs, by simp only [List.sum_cons] at he; omega⟩
    · exact Or.inr ⟨r, hr, by simp only [List.sum_cons] at he; omega⟩
  · rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · exact ⟨s, hs.cons a, by simp only [List.sum_cons]; omega⟩
    · exact ⟨a :: s, hs.cons_cons a, by simp only [List.sum_cons]; omega⟩

-- The values `2 * s.sum - l.sum` over the sublists `s` do not change when every entry of `l` is
-- replaced by its absolute value.
private theorem exists_sublist_natAbs_iff (l : List ℤ) (t : ℤ) :
    (∃ s : List ℤ, s.Sublist l ∧ 2 * s.sum - l.sum = t) ↔
      ∃ s : List ℤ, s.Sublist (l.map fun a => (a.natAbs : ℤ)) ∧
        2 * s.sum - (l.map fun a => (a.natAbs : ℤ)).sum = t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, exists_sublist_cons_iff, exists_sublist_cons_iff, ih, ih]
    rcases le_or_gt 0 a with ha | ha
    · rw [Int.natAbs_of_nonneg ha]
    · rw [show ((a.natAbs : ℕ) : ℤ) = -a by omega, sub_neg_eq_add, ← sub_eq_add_neg, or_comm]

-- A list of integers has a sublist with twice its sum equal to the total exactly when PARTITION
-- accepts the list of the absolute values.
private theorem exists_sublist_iff_partitionFeasible (l : List ℤ) :
    (∃ s : List ℤ, s.Sublist l ∧ 2 * s.sum = l.sum) ↔
      Partition.PartitionFeasible (l.map Int.natAbs) := by
  have h := exists_sublist_natAbs_iff l 0
  simp only [sub_eq_zero] at h
  have hl : (l.map fun a => (a.natAbs : ℤ)) = (l.map Int.natAbs).map (Nat.cast : ℕ → ℤ) := by
    rw [List.map_map]
    rfl
  rw [h, hl, Partition.PartitionFeasible]
  constructor
  · rintro ⟨s, hs, he⟩
    obtain ⟨r, hr, rfl⟩ := List.sublist_map_iff.mp hs
    refine ⟨r, hr, ?_⟩
    rw [← Nat.cast_list_sum, ← Nat.cast_list_sum] at he
    omega
  · rintro ⟨r, hr, he⟩
    refine ⟨r.map Nat.cast, hr.map _, ?_⟩
    rw [← Nat.cast_list_sum, ← Nat.cast_list_sum]
    omega

/-- **COSINE PRODUCT INTEGRATION (nonzero form) as PARTITION of the absolute values.** Let
$(u_1, v_1), \dots, (u_n, v_n)$, $n \ge 0$, be pairs of natural numbers, the $j$-th standing for
the integer $a_j = u_j - v_j$ (both parts may be nonzero). Then
$\int_0^{2\pi} \prod_{j=1}^n \cos(a_j\theta)\,d\theta \neq 0$ if and only if there is a set
$S \subseteq \{1, \dots, n\}$ with $2 \sum_{j \in S} |a_j| = \sum_{j=1}^n |a_j|$.

Source: derived here. -/
public theorem cosineProductIntegrationNonzeroFeasible_iff (i : CosineProductIntegrationInstance) :
    CosineProductIntegrationNonzeroFeasible i ↔
      Partition.PartitionFeasible (i.map fun p => (intOf p).natAbs) := by
  have hi : (fun θ : ℝ => (i.map fun p => Real.cos ((intOf p : ℝ) * θ)).prod) =
      fun θ : ℝ => ((i.map intOf).map fun a : ℤ => Real.cos ((a : ℝ) * θ)).prod := by
    funext θ
    rw [List.map_map]
    rfl
  have ha : (i.map fun p => (intOf p).natAbs) = (i.map intOf).map Int.natAbs := by
    rw [List.map_map]
    rfl
  rw [CosineProductIntegrationNonzeroFeasible, hi,
    MetaMathlibExt.integral_prod_map_cos_intCast_mul_ne_zero_iff, ha]
  exact exists_sublist_iff_partitionFeasible _

/-! ### The bit-level map -/

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open EqualCardinalityPartition (positive positive_frames decodeNat_pos_iff decode_append_true)

-- The frame of an integer, from the bits of its positive and of its negative part.
private def pairFrame (q : List Bool × List Bool) : List Bool := delimit (delimit q.1 ++ q.2)

-- The pair of natural numbers that the two parts decode to.
private def decodePair (q : List Bool × List Bool) : ℕ × ℕ := (decodeNat q.1, decodeNat q.2)

-- Copy both parts of a payload `delimit A ++ B`, without framing. The state `some false` expects
-- a marker bit of the frame of `A`, `some true` a bit of `A`, and `none` copies `B`. This is the
-- map `StreamScan.field true true`, whose step function is private; `frameMap` takes the step.
private def joinStep : Option Bool → Bool → Option Bool × List Bool
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, [b])
  | none, b => (none, [b])

private theorem join_pair (A B : List Bool) :
    scan joinStep (fun _ => []) (some false) (delimit A ++ B) = A ++ B := by
  have tail (B : List Bool) : scan joinStep (fun _ => []) none B = B := by
    induction B with
    | nil => rfl
    | cons b B ih => simp [scan, joinStep, ih]
  induction A with
  | nil => simp [delimit, scan, joinStep, tail]
  | cons b A ih => simp [delimit, scan, joinStep, ih]

-- Test a payload: it is a frame `delimit A` followed by `B`, with `A` or `B` empty. The state is
-- the position, as for `joinStep`, whether `A` is nonempty, and whether `B` is nonempty; the test
-- writes `[true]` on success and nothing otherwise.
private def checkStep :
    Option Bool × Bool × Bool → Bool → (Option Bool × Bool × Bool) × List Bool
  | (some false, a, c), b => ((if b then some true else none, a, c), [])
  | (some true, _, c), _ => ((some false, true, c), [])
  | (none, a, _), _ => ((none, a, true), [])

private def checkFinish : Option Bool × Bool × Bool → List Bool
  | (none, a, c) => if a && c then [] else [true]
  | (some _, _, _) => []

private abbrev check : List Bool → List Bool :=
  scan checkStep checkFinish (some false, false, false)

private theorem check_tail (B : List Bool) (a c : Bool) :
    scan checkStep checkFinish (none, a, c) B = checkFinish (none, a, c || !B.isEmpty) := by
  induction B generalizing c with
  | nil => simp [scan]
  | cons b B ih => simp [scan, checkStep, ih]

private theorem check_delimit (A B : List Bool) (a : Bool) :
    scan checkStep checkFinish (some false, a, false) (delimit A ++ B) =
      checkFinish (none, a || !A.isEmpty, !B.isEmpty) := by
  induction A generalizing a with
  | nil => simp [delimit, scan, checkStep, check_tail]
  | cons b A ih => simp [delimit, scan, checkStep, ih]

private theorem check_pair (A B : List Bool) :
    check (delimit A ++ B) = if A = [] ∨ B = [] then [true] else [] := by
  rw [check, check_delimit]
  cases A <;> cases B <;> simp [checkFinish]

-- A payload without a complete first frame fails the test.
private theorem check_bad (x : List Bool) (h : undelimit x = none) (a : Bool) :
    scan checkStep checkFinish (some false, a, false) x = [] := by
  induction x using undelimit.induct generalizing a with
  | case1 r => simp [undelimit] at h
  | case2 b r ih =>
    have hr : undelimit r = none := by simpa [undelimit] using h
    simpa [scan, checkStep] using ih hr true
  | case3 x h₁ h₂ =>
    have hx : x = [] ∨ x = [true] := by
      cases x with
      | nil => simp
      | cons b xs => cases b <;> cases xs <;> simp_all
    rcases hx with rfl | rfl <;> simp [scan, checkStep, checkFinish]

private theorem check_ne_nil_iff (x : List Bool) :
    check x ≠ [] ↔ ∃ A B, x = delimit A ++ B ∧ (A = [] ∨ B = []) := by
  constructor
  · intro hx
    cases hu : undelimit x with
    | none => exact absurd (check_bad x hu false) hx
    | some p =>
      obtain ⟨A, B⟩ := p
      obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
      refine ⟨A, B, rfl, ?_⟩
      by_contra hn
      rw [check_pair, ite_eq_right hn] at hx
      exact hx rfl
  · rintro ⟨A, B, rfl, hAB⟩
    rw [check_pair, ite_eq_left hAB]
    simp

-- Whether the input is a well-formed instance: a sequence of complete frames whose payloads all
-- pass the test.
private def accept (x : List Bool) : Bool :=
  (undelimitBlocks x).isSome &&
    positive (frameMap checkStep checkFinish (some false, false, false) x)

-- `true` for every `false` bit.
private def flagFalse : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), if b then [] else [true])) (fun _ => []) ()

-- The PARTITION instance of the absolute values. When the input is not a well-formed instance,
-- the output ends in `true`, so it does not decode.
private def toPartition (x : List Bool) : List Bool :=
  frameMap joinStep (fun _ => []) (some false) x ++ flagFalse [accept x]

private theorem isPolyTime_toPartition : IsPolyTime toPartition := by
  have hpos : IsPolyTime positive :=
    (polyBlocks _ _ _).comp (isPolyTime_dup.comp (isPolyTime_heads fun b _ => !b))
  have hacc : IsPolyTime accept :=
    IsPolyTime.combine Bool.and polyUndelimitBlocksIsSome ((polyFrameMap _ _ _).comp hpos)
  exact polyAppend (polyFrameMap _ _ _)
    ((hacc.comp isPolyTime_singleton).comp (polyScan _ _ _))

private theorem flagFalse_singleton (b : Bool) : flagFalse [b] = if b then [] else [true] := by
  cases b <;> rfl

private theorem pairFrames_eq (qs : List (List Bool × List Bool)) :
    (qs.map pairFrame).flatten = ((qs.map fun q => delimit q.1 ++ q.2).map delimit).flatten := by
  rw [List.map_map]
  rfl

-- A sequence of pair frames decodes to the pairs of the numbers of their parts.
private theorem bitDecode_pairs (qs : List (List Bool × List Bool)) :
    bitDecode (α := CosineProductIntegrationInstance) (qs.map pairFrame).flatten =
      some (qs.map decodePair) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.flatten_cons, pairFrame, decode_list_delimit, ih,
      NatPair.decode_pair_nat, undelimit_delimit]
    rfl

-- An input that decodes is a sequence of pair frames.
private theorem eq_pairs_of_bitDecode {x : List Bool} {i : CosineProductIntegrationInstance}
    (h : bitDecode (α := CosineProductIntegrationInstance) x = some i) :
    ∃ qs : List (List Bool × List Bool),
      x = (qs.map pairFrame).flatten ∧ i = qs.map decodePair := by
  change (undelimitBlocks x).bind (·.mapM (bitDecode (α := ℕ × ℕ))) = some i at h
  obtain ⟨ps, hps, hmap⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := blocks_decode_sound hps
  clear h hps
  induction ps generalizing i with
  | nil =>
    obtain rfl : i = [] := by simpa using hmap.symm
    exact ⟨[], rfl, rfl⟩
  | cons p ps ih =>
    rw [List.mapM_cons] at hmap
    obtain ⟨a, ha, hmap⟩ := Option.bind_eq_some_iff.mp hmap
    obtain ⟨as, has, hi⟩ := Option.bind_eq_some_iff.mp hmap
    obtain rfl : i = a :: as := (Option.some.inj hi).symm
    obtain ⟨qs, hqs, rfl⟩ := ih has
    rw [NatPair.decode_pair_nat] at ha
    obtain ⟨⟨A, B⟩, hu, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
    exact ⟨(A, B) :: qs, by simp [hqs, pairFrame], rfl⟩

private theorem accept_pairs (qs : List (List Bool × List Bool)) :
    accept (qs.map pairFrame).flatten = true ↔ ∀ q ∈ qs, q.1 = [] ∨ q.2 = [] := by
  rw [accept, pairFrames_eq, undelimitBlocks_flatten_delimit, frameMap_frames]
  have hf : ((qs.map fun q => delimit q.1 ++ q.2).map fun p =>
      delimit (scan checkStep checkFinish (some false, false, false) p)).flatten =
      EqualCardinalityPartition.frames ((qs.map fun q => delimit q.1 ++ q.2).map check) := by
    simp [EqualCardinalityPartition.frames, List.map_map, Function.comp_def]
  rw [hf, Option.isSome_some, Bool.true_and, positive_frames]
  simp only [List.map_map, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Function.comp_apply]
  refine forall₂_congr fun q _ => ?_
  rw [check_pair]
  split_ifs with h <;> simp [h]

-- An accepted input is a sequence of pair frames, each with a part empty.
private theorem eq_pairs_of_accept {x : List Bool} (h : accept x = true) :
    ∃ qs : List (List Bool × List Bool), x = (qs.map pairFrame).flatten ∧
      ∀ q ∈ qs, q.1 = [] ∨ q.2 = [] := by
  have hb : (undelimitBlocks x).isSome = true := by
    simp only [accept, Bool.and_eq_true] at h
    exact h.1
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp hb
  obtain rfl := blocks_decode_sound hps
  have hgood : ∀ p ∈ ps, ∃ A B, p = delimit A ++ B ∧ (A = [] ∨ B = []) := by
    have hp : positive (frameMap checkStep checkFinish (some false, false, false)
        (ps.map delimit).flatten) = true := by
      simp only [accept, Bool.and_eq_true] at h
      exact h.2
    rw [frameMap_frames] at hp
    have hf : (ps.map fun p => delimit (scan checkStep checkFinish (some false, false, false) p)
        ).flatten = EqualCardinalityPartition.frames (ps.map check) := by
      simp [EqualCardinalityPartition.frames, List.map_map, Function.comp_def]
    rw [hf, positive_frames] at hp
    intro p hp'
    exact (check_ne_nil_iff p).1 (hp _ (List.mem_map_of_mem hp'))
  let split (p : List Bool) : List Bool × List Bool := (undelimit p).getD ([], [])
  have hsplit : ∀ p ∈ ps, delimit (split p).1 ++ (split p).2 = p ∧
      ((split p).1 = [] ∨ (split p).2 = []) := by
    intro p hp
    obtain ⟨A, B, rfl, hAB⟩ := hgood p hp
    simp [split, undelimit_delimit, hAB]
  refine ⟨ps.map split, ?_, ?_⟩
  · have hps : (ps.map split).map (fun q => delimit q.1 ++ q.2) = ps := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id ps]
      exact List.map_congr_left fun p hp => (hsplit p hp).1
    rw [pairFrames_eq, hps]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (hsplit p hp).2

private theorem wellFormed_pairs (qs : List (List Bool × List Bool)) :
    WellFormed (qs.map decodePair) ↔ ∀ q ∈ qs, q.1 = [] ∨ q.2 = [] := by
  have hz (p : List Bool) : decodeNat p = 0 ↔ p = [] := by
    rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, decodeNat_pos_iff]
  simp only [WellFormed, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    decodePair, hz]

-- On a pair with a part empty, the absolute value is the number of the two parts' bits.
private theorem natAbs_decodePair {q : List Bool × List Bool} (hq : q.1 = [] ∨ q.2 = []) :
    (intOf (decodePair q)).natAbs = decodeNat (q.1 ++ q.2) := by
  obtain ⟨A, B⟩ := q
  rcases hq with h | h <;> simp only at h <;> subst h <;>
    simp [intOf, decodePair, show decodeNat [] = 0 from rfl]

private theorem cosineProductIntegrationNonzeroDec_eq (x : List Bool) :
    cosineProductIntegrationNonzeroDec x = Partition.partitionDec (toPartition x) := by
  classical
  cases hacc : accept x with
  | false =>
    -- the output ends in `true`, and the input is not a well-formed instance
    have hrhs : Partition.partitionDec (toPartition x) = false := by
      rw [toPartition, hacc, flagFalse_singleton]
      simp [Partition.partitionDec, decode_append_true]
    rw [hrhs]
    delta cosineProductIntegrationNonzeroDec
    cases hdec : bitDecode (α := CosineProductIntegrationInstance) x with
    | none => rfl
    | some i =>
      obtain ⟨qs, rfl, rfl⟩ := eq_pairs_of_bitDecode hdec
      rw [decide_eq_false_iff_not]
      rintro ⟨hwf, -⟩
      rw [(accept_pairs qs).2 ((wellFormed_pairs qs).1 hwf)] at hacc
      exact absurd hacc (by decide)
  | true =>
    obtain ⟨qs, rfl, hqs⟩ := eq_pairs_of_accept hacc
    have hout : toPartition (qs.map pairFrame).flatten =
        ((qs.map fun q => q.1 ++ q.2).map delimit).flatten := by
      rw [toPartition, hacc, flagFalse_singleton, ite_eq_left rfl, List.append_nil, pairFrames_eq,
        frameMap_frames, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply, join_pair]
    have hlist : (qs.map decodePair).map (fun p => (intOf p).natAbs) =
        (qs.map fun q => q.1 ++ q.2).map decodeNat := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun q hq => natAbs_decodePair (hqs q hq)
    delta cosineProductIntegrationNonzeroDec
    rw [bitDecode_pairs, hout]
    simp only [Partition.partitionDec, decode_list_nat, undelimitBlocks_flatten_delimit,
      Option.map_some]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      and_iff_right ((wellFormed_pairs qs).2 hqs), cosineProductIntegrationNonzeroFeasible_iff,
      hlist]

/-- **COSINE PRODUCT INTEGRATION (nonzero form) belongs to NP.** A certificate is a sign vector
$\varepsilon \in \{\pm 1\}^n$ with $\sum_i \varepsilon_i a_i = 0$. Writing
$\cos x = (e^{ix} + e^{-ix})/2$ and using $\int_0^{2\pi} \cos(k\theta)\,d\theta = 2\pi\,[k = 0]$
for an integer $k$, the integral equals $2\pi \cdot 2^{-n}$ times the number of such sign
vectors, so it is nonzero exactly when one exists. -/
public theorem cosineProductIntegrationNonzero_mem_NP :
    cosineProductIntegrationNonzeroDec ∈ Cslib.Complexity.NP :=
  mem_NP_of_polyManyOneRed Partition.partitionDec_mem_NP
    ⟨toPartition, isPolyTime_toPartition, cosineProductIntegrationNonzeroDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration
