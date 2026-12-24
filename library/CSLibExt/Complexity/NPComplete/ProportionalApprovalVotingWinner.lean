/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ProportionalApprovalVotingWinnerDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Proportional approval voting winner determination

`proportionalApprovalVotingWinner_npComplete` proves NP-completeness for the score
threshold problem. A certificate lists the approved members of a committee. The
verifier uses exact rational arithmetic and the committee can be completed using
candidates that need not occur on any ballot.

The reduction from independent set balances the number of approvals for each
candidate. A ballot approving both ends of an edge gives strictly less credit when
both are selected than two separate approvals would give.

Source: H. Aziz, S. Gaspers, J. Gudmundsson, S. Mackenzie, N. Mattei and T. Walsh,
"Computational aspects of multi-winner approval voting", AAMAS 2015, pp. 107–115,
Theorem 2 and Corollary 1.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ProportionalApprovalVotingWinner

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith (natLe_raw natMul_raw natAdd_raw natSub_raw)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp
open Cslib.CookLevin
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private theorem rawFilter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => (l a).filter fun b => p (a, b)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p (a, b) then [b] else [])
    hl (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  generalize l a = bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : p (a, b) <;> simp [h, ih]

private theorem rawAny {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => (l a).any fun b => p (a, b)) := by
  refine (((PolyRaw.const 0).pair ((rawFilter hl hp).comp PolyRaw.length)).comp
    PolyRaw.natLt).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
  cases h : (l a).filter (fun b => p (a, b)) with
  | nil =>
    simp only [List.length_nil, lt_self_iff_false, false_iff]
    rintro ⟨b, hb, hpb⟩
    have hm : b ∈ (l a).filter (fun b => p (a, b)) := List.mem_filter.mpr ⟨hb, hpb⟩
    simp [h] at hm
  | cons b bs =>
    refine iff_of_true (by simp) ?_
    have hm : b ∈ (l a).filter (fun b => p (a, b)) := by simp [h]
    exact ⟨b, (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2⟩

private theorem rawAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => (l a).all fun b => p (a, b)) := by
  have hn : PolyRaw (fun q : α × β => !p q) :=
    PolyRaw.boolOp (fun b _ => !b) hp (PolyRaw.const false)
  refine (PolyRaw.boolOp (fun b _ => !b) (rawAny hl hn) (PolyRaw.const false)).congr
    fun a => ?_
  generalize l a = bs
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [← ih]

private theorem rawContains : PolyRaw (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1)) :=
  (rawAny PolyRaw.fst ((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp
    PolyRaw.natEq)).congr fun p => by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      simp only [decide_eq_true_eq, exists_eq_right]

private theorem rawNodup : PolyRaw (fun l : List ℕ =>
    l.all fun c => decide ((l.filter (fun d => decide (d = c))).length = 1)) := by
  have h : PolyRaw (fun q : (List ℕ × ℕ) × ℕ => decide (q.2 = q.1.2)) :=
    (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natEq
  have count := (rawFilter PolyRaw.fst h).comp PolyRaw.length
  exact rawAll PolyRaw.id ((count.pair (PolyRaw.const 1)).comp PolyRaw.natEq)

private def distinct (l : List ℕ) : Bool :=
  l.all fun c => decide ((l.filter (fun d => decide (d = c))).length = 1)

private theorem distinct_spec (l : List ℕ) : distinct l = true ↔ l.Nodup := by
  simp [distinct, List.nodup_iff_count_eq_one, List.count_eq_length_filter, beq_eq_decide]

private def validBallot (m : ℕ) (A : List ℕ) : Bool :=
  distinct A && A.all fun c => decide (c < m)

private theorem rawValidBallot : PolyRaw (fun p : ℕ × List ℕ => validBallot p.1 p.2) :=
  PolyRaw.boolOp Bool.and (PolyRaw.snd.comp rawNodup) <|
    rawAll PolyRaw.snd ((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.fst)).comp PolyRaw.natLt)

private def denominators (s : List ℕ) (A : List ℕ) : List ℕ :=
  (List.range (A.filter fun c => decide (c ∈ s)).length).map (· + 1)

private theorem rawDenominators : PolyRaw (fun p : List ℕ × List ℕ =>
    denominators p.1 p.2) := by
  have h := rawFilter (β := ℕ) (α := List ℕ × List ℕ) PolyRaw.snd
    (((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd).comp rawContains)
  exact PolyRaw.listMap (h.comp PolyRaw.rangeLength) (PolyRaw.snd.comp PolyRaw.succ)

-- Keep the numerator and denominator unreduced. Their maximum bit length grows
-- additively in the total length of the reciprocals' denominators.
private def addReciprocal (r : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  (r.1 * d + r.2, r.2 * d)

private theorem rawAddReciprocal :
    PolyRaw (fun p : (ℕ × ℕ) × ℕ => addReciprocal p.1 p.2) := by
  have hn : PolyRaw (fun p : (ℕ × ℕ) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hd : PolyRaw (fun p : (ℕ × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  exact (((hn.pair PolyRaw.snd).comp natMul_raw).pair hd |>.comp natAdd_raw).pair
    ((hd.pair PolyRaw.snd).comp natMul_raw)

private theorem reciprocal_size (r : ℕ × ℕ) (d : ℕ) :
    max (addReciprocal r d).1.size (addReciprocal r d).2.size ≤
      max r.1.size r.2.size + d.size + 1 := by
  let B := 2 ^ max r.1.size r.2.size
  let D := 2 ^ d.size
  have hB (a : ℕ) (ha : a.size ≤ max r.1.size r.2.size) : a < B :=
    Nat.size_le.mp ha
  have h₁ := hB r.1 (le_max_left _ _)
  have h₂ := hB r.2 (le_max_right _ _)
  have h₃ : d < D := Nat.lt_size_self d
  have hD : 1 ≤ D := Nat.one_le_two_pow
  have hp := Nat.mul_lt_mul'' h₁ h₃
  have hq := Nat.mul_lt_mul'' h₂ h₃
  have hr : r.2 < B * D := h₂.trans_le (by simpa using Nat.mul_le_mul_left B hD)
  apply max_le
  · rw [Nat.size_le, pow_succ, pow_add]
    change r.1 * d + r.2 < B * D * 2
    omega
  · rw [Nat.size_le, pow_succ, pow_add]
    change r.2 * d < B * D * 2
    omega

private theorem reciprocal_fold_size (l : List ℕ) (r : ℕ × ℕ) :
    max (l.foldl addReciprocal r).1.size (l.foldl addReciprocal r).2.size ≤
      max r.1.size r.2.size + (bitEncode l).length := by
  induction l generalizing r with
  | nil => simp [PolyRaw.encode_nil]
  | cons d l ih =>
    have hs := reciprocal_size r d
    have ht := ih (addReciprocal r d)
    simp only [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    omega

private theorem rawReciprocalSum :
    PolyRaw (fun l : List ℕ => l.foldl addReciprocal (0, 1)) := by
  refine ((PolyRaw.const ((0, 1) : ℕ × ℕ)).pair PolyRaw.id).comp
    (g := fun p : (ℕ × ℕ) × List ℕ => p.2.foldl addReciprocal p.1) ?_
  apply PolyRaw.foldl rawAddReciprocal (Polynomial.C 3 * Polynomial.X + 1)
  intro r l
  have h := reciprocal_fold_size l r
  have h₁ := le_max_left (l.foldl addReciprocal r).1.size (l.foldl addReciprocal r).2.size
  have h₂ := le_max_right (l.foldl addReciprocal r).1.size (l.foldl addReciprocal r).2.size
  change (bitEncode (l.foldl addReciprocal r)).length ≤ _
  rw [PolyRaw.encode_pair r l, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private theorem reciprocal_fold_spec (l : List ℕ) (r : ℕ × ℕ) (hr : 0 < r.2)
    (hl : ∀ d ∈ l, 0 < d) :
    0 < (l.foldl addReciprocal r).2 ∧
      ((l.foldl addReciprocal r).1 : ℚ) / (l.foldl addReciprocal r).2 =
        (r.1 : ℚ) / r.2 + (l.map fun d : ℕ => (d : ℚ)⁻¹).sum := by
  induction l generalizing r with
  | nil => simp [hr]
  | cons d l ih =>
    have hd := hl d (by simp)
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    obtain ⟨hp, he⟩ := ih (addReciprocal r d) (Nat.mul_pos hr hd)
      fun a ha => hl a (by simp [ha])
    refine ⟨hp, he.trans ?_⟩
    simp only [addReciprocal, Nat.cast_add, Nat.cast_mul]
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hr' : (r.2 : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
    ring

private theorem harmonic_range (n : ℕ) :
    ((List.range n).map fun j => ((j + 1 : ℕ) : ℚ)⁻¹).sum = harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, harmonic_succ]
    simp

private def scoreFor (A : List (List ℕ)) (s : List ℕ) : ℚ :=
  (A.map fun B => harmonic (B.filter fun c => decide (c ∈ s)).length).sum

private def scoreFraction (A : List (List ℕ)) (s : List ℕ) : ℕ × ℕ :=
  (A.flatMap (denominators s)).foldl addReciprocal (0, 1)

private theorem scoreFraction_spec (A : List (List ℕ)) (s : List ℕ) :
    0 < (scoreFraction A s).2 ∧
      ((scoreFraction A s).1 : ℚ) / (scoreFraction A s).2 = scoreFor A s := by
  have h := reciprocal_fold_spec (A.flatMap (denominators s)) (0, 1) (by decide) (by
    simp only [List.mem_flatMap, denominators, List.mem_map, List.mem_range]
    rintro d ⟨B, -, j, -, rfl⟩
    omega)
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [Nat.cast_zero, zero_div, zero_add]
  clear h
  induction A with
  | nil => rfl
  | cons B A ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih]
    unfold scoreFor
    simp only [List.map_cons, List.sum_cons, denominators, List.map_map, Function.comp_def,
      harmonic_range]

private abbrev Instance := ProportionalApprovalVotingWinnerInstance
private abbrev Input := Instance × List ℕ

private def check (p : Input) : Bool :=
  let m := p.1.1
  let A := p.1.2.1
  let k := p.1.2.2.1
  let num := p.1.2.2.2.1
  let den := p.1.2.2.2.2
  let r := scoreFraction A p.2
  (A.all (validBallot m)) && decide (0 < k) && decide (k ≤ m) && decide (0 < den) &&
    validBallot m p.2 && decide (p.2.length ≤ k) && decide (num * r.2 ≤ r.1 * den)

private abbrev BallotsAndCommittee := List (List ℕ) × List ℕ

private def allDenominators (p : BallotsAndCommittee) : List ℕ :=
  p.1.flatMap (denominators p.2)

private theorem rawAllDenominators : PolyRaw allDenominators := by
  let ballot := fun q : BallotsAndCommittee × List ℕ => (q.1.2, q.2)
  have fields : PolyRaw ballot := (PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd
  have one := PolyRaw.comp (f := ballot) fields rawDenominators
  exact PolyRaw.listFlatMap (h := Prod.fst) (f := fun p : BallotsAndCommittee =>
    denominators p.2) PolyRaw.fst one

private theorem rawScoreFraction : PolyRaw (fun p : BallotsAndCommittee =>
    scoreFraction p.1 p.2) := by
  unfold scoreFraction
  exact PolyRaw.comp (f := allDenominators) (g := fun ds => ds.foldl addReciprocal (0, 1))
    rawAllDenominators rawReciprocalSum

private theorem rawCheck : PolyRaw check := by
  have hm : PolyRaw (fun p : Input => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hA : PolyRaw (fun p : Input => p.1.2.1) :=
    (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst
  have hk : PolyRaw (fun p : Input => p.1.2.2.1) :=
    ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hn : PolyRaw (fun p : Input => p.1.2.2.2.1) :=
    (((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hd : PolyRaw (fun p : Input => p.1.2.2.2.2) :=
    (((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd
  have hScore : PolyRaw (fun p : Input => scoreFraction p.1.2.1 p.2) :=
    (hA.pair PolyRaw.snd).comp rawScoreFraction
  have ballots : PolyRaw (fun p : Input => p.1.2.1.all (validBallot p.1.1)) :=
    rawAll hA (((PolyRaw.fst.comp hm).pair PolyRaw.snd).comp rawValidBallot)
  have sizePos : PolyRaw (fun p : Input => decide (0 < p.1.2.2.1)) :=
    ((PolyRaw.const 0).pair hk).comp PolyRaw.natLt
  have sizeLe : PolyRaw (fun p : Input => decide (p.1.2.2.1 ≤ p.1.1)) :=
    (hk.pair hm).comp natLe_raw
  have denPos : PolyRaw (fun p : Input => decide (0 < p.1.2.2.2.2)) :=
    ((PolyRaw.const 0).pair hd).comp PolyRaw.natLt
  have committee : PolyRaw (fun p : Input => validBallot p.1.1 p.2) :=
    (hm.pair PolyRaw.snd).comp rawValidBallot
  have enough : PolyRaw (fun p : Input => decide (p.2.length ≤ p.1.2.2.1)) :=
    ((PolyRaw.snd.comp PolyRaw.length).pair hk).comp natLe_raw
  have threshold : PolyRaw (fun p : Input => decide
      (p.1.2.2.2.1 * (scoreFraction p.1.2.1 p.2).2 ≤
        (scoreFraction p.1.2.1 p.2).1 * p.1.2.2.2.2)) :=
    (((hn.pair (hScore.comp PolyRaw.snd)).comp natMul_raw).pair
      (((hScore.comp PolyRaw.fst).pair hd).comp natMul_raw)).comp natLe_raw
  have conj {f g : Input → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun p => f p && g p) := PolyRaw.boolOp Bool.and hf hg
  exact conj (conj (conj (conj (conj (conj ballots sizePos) sizeLe) denPos) committee) enough)
    threshold

private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := Input) (delimit p.1 ++ p.2)).elim false check

private theorem instanceCanonical : PolyCanonical Instance :=
  polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat)))

private theorem polyVerify : IsPolyTime verify := by
  have hc := polyCanonical_prod instanceCanonical (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)))
  have hv := PolyRaw.decodeElim hc (polyDecodable_prod hd (polyDecodable_list polyDecodable_nat))
    rawCheck false
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hp : IsPolyTime (fun p : List Bool × List Bool => delimit p.1 ++ p.2) := by
    have h := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h
    intro p
    rcases p with ⟨x, w⟩
    simp [PolyRaw.encode_pair, unframeBits_encode]
  exact hp.comp hv

private theorem verify_decode (x w : List Bool) :
    verify (x, w) =
      (match bitDecode (α := Instance) x, bitDecode (α := List ℕ) w with
       | some i, some s => check (i, s)
       | _, _ => false) := by
  simp only [verify, ManipulationInstance.bitDecode_prod_eq (α := Instance) (β := List ℕ),
    undelimit_delimit, Option.bind_some]
  cases bitDecode (α := Instance) x <;> cases bitDecode (α := List ℕ) w <;> rfl

private theorem check_spec (i : Instance) (s : List ℕ) :
    check (i, s) = true ↔ WellFormed i ∧ s.Nodup ∧ (∀ c ∈ s, c < i.1) ∧
      s.length ≤ i.2.2.1 ∧ (i.2.2.2.1 : ℚ) / i.2.2.2.2 ≤ scoreFor i.2.1 s := by
  obtain ⟨m, A, k, num, den⟩ := i
  obtain ⟨hb, he⟩ := scoreFraction_spec A s
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, validBallot, distinct_spec,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hA, hk⟩, hkm⟩, hd⟩, hs, hsm⟩, hsk⟩, h⟩
    refine ⟨⟨hA, hk, hkm, hd⟩, hs, hsm, hsk, ?_⟩
    rw [← he, div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hb)]
    exact_mod_cast h
  · rintro ⟨⟨hA, hk, hkm, hd⟩, hs, hsm, hsk, h⟩
    refine ⟨⟨⟨⟨⟨⟨hA, hk⟩, hkm⟩, hd⟩, hs, hsm⟩, hsk⟩, ?_⟩
    rw [← he, div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hb)] at h
    exact_mod_cast h

private def selected (m : ℕ) (s : List ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun c => c.val ∈ s

private theorem selected_card {m : ℕ} {s : List ℕ} (hs : s.Nodup) (hm : ∀ c ∈ s, c < m) :
    (selected m s).card = s.length := by
  have h : (selected m s).image Fin.val = s.toFinset := by
    ext c
    simp only [Finset.mem_image, selected, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    exact ⟨fun ⟨v, hv, he⟩ => he ▸ hv, fun hc => ⟨⟨c, hm c hc⟩, hc, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, h, List.toFinset_card_of_nodup hs]

private theorem score_selected (i : Instance) (h : WellFormed i) (s : List ℕ) :
    pavScore i (selected i.1 s) = scoreFor i.2.1 s := by
  unfold pavScore scoreFor
  congr 1
  apply List.map_congr_left
  intro A hA
  congr 1
  obtain ⟨hd, hm⟩ := h.1 A hA
  have he : ((selected i.1 s).filter fun c => c.val ∈ A).image Fin.val =
      (A.filter fun c => decide (c ∈ s)).toFinset := by
    ext c
    simp only [Finset.mem_image, selected, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨v, ⟨hv, ha⟩, e⟩ => e ▸ ⟨ha, hv⟩,
      fun ⟨ha, hs⟩ => ⟨⟨c, hm c ha⟩, ⟨hs, ha⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, he,
    List.toFinset_card_of_nodup (hd.filter _)]

private theorem score_mono (i : Instance) {V W : Finset (Fin i.1)} (h : V ⊆ W) :
    pavScore i V ≤ pavScore i W := by
  have hm : Monotone harmonic := monotone_nat_of_le_succ fun n => by
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)
  unfold pavScore
  generalize i.2.1 = A
  induction A with
  | nil => simp
  | cons B A ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hm (Finset.card_le_card (Finset.filter_subset_filter _ h))) ih

private theorem certificate_length {s t : List ℕ} (h : s.Sublist t) :
    (bitEncode s).length ≤ (bitEncode t).length := by
  induction h with
  | slnil => rfl
  | cons a _ ih => simp only [PolyRaw.encode_cons, List.length_append]; omega
  | cons_cons a _ ih => simp only [PolyRaw.encode_cons, List.length_append]; omega

private theorem flatten_length (A : List (List ℕ)) :
    (bitEncode A.flatten).length ≤ (bitEncode A).length := by
  induction A with
  | nil => rfl
  | cons B A ih =>
    simp only [List.flatten_cons, PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append,
      length_delimit]
    omega

private theorem decision_encode_iff (i : Instance) :
    proportionalApprovalVotingWinnerDec (bitEncode i) = true ↔
      WellFormed i ∧ ProportionalApprovalVotingWinnerFeasible i := by
  simp [proportionalApprovalVotingWinnerDec, bitDecode_bitEncode]

private theorem membership : proportionalApprovalVotingWinnerDec ∈ NP := by
  obtain ⟨canon, hcanon, hspec⟩ := instanceCanonical
  obtain ⟨bound, hbound⟩ := IsPolyTime.length_bound hcanon
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none =>
    simp [proportionalApprovalVotingWinnerDec, hx, verify_decode]
  | some i =>
    simp only [proportionalApprovalVotingWinnerDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, W, hk, hW⟩
      let s := i.2.1.flatten.dedup.filter fun c => decide (c ∈ W.image Fin.val)
      have hs {c : ℕ} : c ∈ s ↔ c ∈ i.2.1.flatten ∧ c ∈ W.image Fin.val := by
        simp [s]
      have hnodup : s.Nodup := (List.nodup_dedup _).filter _
      have hm : ∀ c ∈ s, c < i.1 := by
        intro c hc
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hs.mp hc).2
        exact v.isLt
      have hsub : selected i.1 s ⊆ W := by
        intro c hc
        have hc' : c.val ∈ s := (Finset.mem_filter.mp hc).2
        obtain ⟨v, hv, e⟩ := Finset.mem_image.mp (hs.mp hc').2
        rwa [Fin.ext e] at hv
      have hscore : scoreFor i.2.1 s = pavScore i W := by
        rw [← score_selected i hi]
        unfold pavScore
        congr 1
        apply List.map_congr_left
        intro A hA
        congr 2
        ext c
        simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hc, ha⟩ => ⟨hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩), ha⟩,
          fun ⟨hc, ha⟩ => ⟨hs.mpr ⟨List.mem_flatten.mpr ⟨A, hA, ha⟩,
            Finset.mem_image_of_mem _ hc⟩, ha⟩⟩
      refine ⟨bitEncode s, ?_, ?_⟩
      · calc
          (bitEncode s).length ≤ (bitEncode i.2.1.flatten).length :=
            certificate_length (List.filter_sublist.trans (List.dedup_sublist _))
          _ ≤ (bitEncode i.2.1).length := flatten_length _
          _ ≤ (bitEncode i).length := by
            obtain ⟨m, A, k, n, d⟩ := i
            simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
            omega
          _ ≤ bound.eval x.length := by rw [← hspec x i hx]; exact hbound x
      · rw [verify_decode, hx, bitDecode_bitEncode, check_spec, hscore]
        refine ⟨hi, hnodup, hm, ?_, hW⟩
        rw [← selected_card hnodup hm, ← hk]
        exact Finset.card_le_card hsub
    · rintro ⟨w, _, hw⟩
      cases hs : bitDecode (α := List ℕ) w with
      | none => simp [verify_decode, hx, hs] at hw
      | some s =>
        rw [verify_decode, hx, hs, check_spec] at hw
        obtain ⟨hi, hn, hm, hk, hscore⟩ := hw
        obtain ⟨W, hsub, _, hW⟩ := Finset.exists_subsuperset_card_eq
          (Finset.subset_univ (selected i.1 s)) ((selected_card hn hm).le.trans hk)
          (by simpa using hi.2.2.1)
        exact ⟨hi, W, hW, hscore.trans ((score_selected i hi s).ge.trans (score_mono i hsub))⟩

private abbrev Edge := (ℕ × ℕ) × Bool
private abbrev GraphInput := List Bool × List Bool × List Bool

private def pairEdge (E : List Edge) (i j : ℕ) : Bool :=
  E.any fun e => decide (e.1.1 = i) && decide (e.1.2 = j) && e.2

private theorem pairEdge_spec {E : List Edge} {i j : ℕ} :
    pairEdge E i j = true ↔ ((i, j), true) ∈ E := by
  simp only [pairEdge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, h, ⟨rfl, rfl⟩, rfl⟩
    exact h
  · intro h
    exact ⟨_, h, ⟨rfl, rfl⟩, rfl⟩

private theorem rawPairEdge : PolyRaw (fun p : (List Edge × ℕ) × ℕ =>
    pairEdge p.1.1 p.1.2 p.2) := by
  have hE : PolyRaw (fun p : ((List Edge × ℕ) × ℕ) × Edge => p.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have hi : PolyRaw (fun p : ((List Edge × ℕ) × ℕ) × Edge => p.1.1.2) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd
  have hj : PolyRaw (fun p : ((List Edge × ℕ) × ℕ) × Edge => p.1.2) :=
    PolyRaw.fst.comp PolyRaw.snd
  apply rawAny (p := fun q : ((List Edge × ℕ) × ℕ) × Edge => decide (q.2.1.1 = q.1.1.2) &&
    decide (q.2.1.2 = q.1.2) && q.2.2) (PolyRaw.fst.comp PolyRaw.fst)
  exact (((hE.comp PolyRaw.fst).pair hi |>.comp PolyRaw.natEq).boolOp Bool.and
    (((hE.comp PolyRaw.snd).pair hj).comp PolyRaw.natEq)).boolOp Bool.and
    (PolyRaw.snd.comp PolyRaw.snd)

-- Each ordered pair contributes one approval per endpoint. A double approval
-- ballot merges the two singleton ballots exactly when the pair is an edge.
private def blockBallots (E : List Edge) (i j : ℕ) : List (List ℕ) :=
  if pairEdge E i j then [[i, j]] else [[i], [j]]

private theorem rawBlockBallots : PolyRaw (fun p : (List Edge × ℕ) × ℕ =>
    blockBallots p.1.1 p.1.2 p.2) := by
  have hi : PolyRaw (fun p : (List Edge × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hj : PolyRaw (fun p : (List Edge × ℕ) × ℕ => p.2) := PolyRaw.snd
  exact PolyRaw.ite rawPairEdge (PolyRaw.singleton (hi.cons (PolyRaw.singleton hj)))
    ((PolyRaw.singleton hi).cons (PolyRaw.singleton (PolyRaw.singleton hj)))

private def graphElection (n k : ℕ) (E : List Edge) : Instance :=
  (n, (List.range n).flatMap fun i => (List.range n).flatMap (blockBallots E i),
    k, 2 * n * k, 1)

private theorem rawElection : PolyRaw (fun p : GraphInput × List Edge =>
    graphElection p.1.2.1.length p.1.1.length p.2) := by
  have hn : PolyRaw (fun p : GraphInput × List Edge => p.1.2.1.length) :=
    ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst).comp PolyRaw.length
  have hk : PolyRaw (fun p : GraphInput × List Edge => p.1.1.length) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.length
  have hr : PolyRaw (fun p : GraphInput × List Edge => List.range p.1.2.1.length) :=
    ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst).comp PolyRaw.rangeLength
  have hb : PolyRaw (fun p : (GraphInput × List Edge) × ℕ =>
      (List.range p.1.1.2.1.length).flatMap (blockBallots p.1.2 p.2)) := by
    apply PolyRaw.listFlatMap (PolyRaw.fst.comp hr)
    exact (((((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd).pair
      (PolyRaw.fst.comp PolyRaw.snd)).pair PolyRaw.snd).comp rawBlockBallots)
  exact hn.pair ((PolyRaw.listFlatMap hr hb).pair
    (hk.pair ((((PolyRaw.const 2).pair hn |>.comp natMul_raw).pair hk |>.comp natMul_raw).pair
      (PolyRaw.const 1))))

private theorem reverse_range (n : ℕ) :
    (List.range n).reverse = (List.range n).map (fun i => n - 1 - i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_range]

private theorem rawPairs : PolyRaw (fun p : GraphInput => pairs p.2.1.length) := by
  have hr : PolyRaw (fun p : GraphInput => List.range p.2.1.length) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.rangeLength
  have hn : PolyRaw (fun p : GraphInput => p.2.1.length) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length
  have hv : PolyRaw (fun p : GraphInput × ℕ =>
      p.1.2.1.length - 1 - p.2) :=
    ((((PolyRaw.fst.comp hn).pair (PolyRaw.const 1)).comp natSub_raw).pair
      PolyRaw.snd).comp natSub_raw
  have hrev : PolyRaw (fun p : GraphInput => (List.range p.2.1.length).reverse) :=
    (PolyRaw.listMap hr hv).congr fun p => (reverse_range p.2.1.length).symm
  unfold pairs
  apply PolyRaw.listFlatMap hr
  have hc : PolyRaw (fun p : (GraphInput × ℕ) × ℕ => decide (p.1.2 < p.2)) :=
    ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp PolyRaw.natLt
  exact PolyRaw.listMap (rawFilter (PolyRaw.fst.comp hrev) hc)
    ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)

private def noElection : Instance := (1, [], 1, 1, 1)

private def yesElection : Instance := (1, [[0]], 1, 1, 1)

private def fromGraph (p : GraphInput) : Instance :=
  let n := p.2.1.length
  let k := p.1.length
  let ps := pairs n
  if decide (p.2.2.length = ps.length) then
    if decide (k = 0) then yesElection else graphElection n k (ps.zip p.2.2)
  else noElection

private theorem rawFromGraph : PolyRaw fromGraph := by
  have hbits : PolyRaw (fun p : GraphInput => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hk : PolyRaw (fun p : GraphInput => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  exact PolyRaw.ite (((hbits.comp PolyRaw.length).pair (rawPairs.comp PolyRaw.length)).comp
    PolyRaw.natEq)
    (PolyRaw.ite ((hk.pair (PolyRaw.const 0)).comp PolyRaw.natEq) (PolyRaw.const yesElection)
      ((PolyRaw.id.pair ((rawPairs.pair hbits).comp PolyRaw.zip)).comp rawElection))
    (PolyRaw.const noElection)

private def unaryScan (head : Bool) (before b : Bool) : Bool × List Bool :=
  (before && b, if head then (if before && b then [true] else [])
    else (if before then [] else [b]))

private def unaryHead : List Bool → List Bool :=
  scan (unaryScan true) (fun _ => []) true

private def unaryTail : List Bool → List Bool :=
  scan (unaryScan false) (fun _ => []) true

private def hasSeparator (x : List Bool) : Bool :=
  (scan (fun before b => (before && b, [])) (fun before => [!before]) true x).headD false

private theorem unary_scan_after (head : Bool) (finish : Bool → List Bool) (x : List Bool) :
    scan (unaryScan head) finish false x = (if head then [] else x) ++ finish false := by
  induction x with
  | nil => cases head <;> rfl
  | cons b x ih => cases head <;> simp [scan, unaryScan, ih]

private theorem unary_scan_prefix (head : Bool) (finish : Bool → List Bool) (k : ℕ)
    (x : List Bool) :
    scan (unaryScan head) finish true (List.replicate k true ++ x) =
      (if head then List.replicate k true else []) ++ scan (unaryScan head) finish true x := by
  induction k with
  | zero => simp
  | succ k ih => cases head <;> simp [List.replicate_succ, scan, unaryScan, ih]

private theorem separator_spec (x : List Bool) (b : Bool) :
    scan (fun before c => (before && c, [])) (fun before => [!before]) b x =
      [!(b && x.all id)] := by
  induction x generalizing b with
  | nil => cases b <;> rfl
  | cons c x ih => simp [scan, ih, Bool.and_assoc]

private theorem unary_split (k : ℕ) (x : List Bool) :
    unaryHead (List.replicate k true ++ false :: x) = List.replicate k true ∧
    unaryTail (List.replicate k true ++ false :: x) = x ∧
    hasSeparator (List.replicate k true ++ false :: x) = true := by
  simp [unaryHead, unaryTail, hasSeparator, unary_scan_prefix, scan, unaryScan, unary_scan_after,
    separator_spec]

private theorem noSeparator_replicate (k : ℕ) :
    hasSeparator (List.replicate k true) = false := by
  simp [hasSeparator, separator_spec]

private theorem separator_exists {x : List Bool} (h : hasSeparator x = true) :
    ∃ k r, x = List.replicate k true ++ false :: r := by
  have split (l : List Bool) : (∃ k, l = List.replicate k true) ∨
      ∃ k r, l = List.replicate k true ++ false :: r := by
    induction l with
    | nil => exact Or.inl ⟨0, rfl⟩
    | cons b l ih =>
      cases b
      · exact Or.inr ⟨0, l, rfl⟩
      · rcases ih with ⟨k, rfl⟩ | ⟨k, r, rfl⟩
        · exact Or.inl ⟨k + 1, rfl⟩
        · exact Or.inr ⟨k + 1, r, rfl⟩
  rcases split x with ⟨k, rfl⟩ | h
  · simp [noSeparator_replicate] at h
  · exact h

private def reduction (x : List Bool) : List Bool :=
  let t := unaryTail x
  if hasSeparator x && hasSeparator t then
    bitEncode (fromGraph (unaryHead x, unaryHead t, unaryTail t))
  else bitEncode noElection

private theorem polyReduction : IsPolyTime reduction := by
  have hh : IsPolyTime unaryHead := polyScan _ _ _
  have ht : IsPolyTime unaryTail := polyScan _ _ _
  have hs : IsPolyTime hasSeparator := polyHead (polyScan _ _ _)
  have gp := (PolyRaw.of_bits hh).pair ((PolyRaw.of_bits (ht.comp hh)).pair
    (PolyRaw.of_bits (ht.comp ht)))
  have hg := (gp.isPolyTime.comp rawFromGraph.isPolyTime).comp polyEncode
  exact polyIte (IsPolyTime.combine Bool.and hs (ht.comp hs)) hg
    (polyConst (bitEncode noElection))

private theorem graph_wellFormed {n k : ℕ} {bits : List Bool} (hk : 0 < k) (hkn : k ≤ n) :
    WellFormed (graphElection n k ((pairs n).zip bits)) := by
  refine ⟨?_, hk, hkn, Nat.zero_lt_one⟩
  intro A hA
  simp only [graphElection, List.mem_flatMap, List.mem_range] at hA
  obtain ⟨i, hi, j, hj, hA⟩ := hA
  unfold blockBallots at hA
  split at hA
  next h =>
    have hlt := (mem_pairs.mp (List.of_mem_zip (pairEdge_spec.mp h)).1).1
    simp only [List.mem_singleton] at hA
    subst A
    simp [graphElection, hlt.ne, hi, hj]
  next h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl <;> simp_all [graphElection]

private def approval (s : List ℕ) (i : ℕ) : ℚ := if i ∈ s then 1 else 0

private def penalty (E : List Edge) (s : List ℕ) (i j : ℕ) : ℚ :=
  if pairEdge E i j = true ∧ i ∈ s ∧ j ∈ s then 1 / 2 else 0

private theorem block_score (E : List Edge) (s : List ℕ) (i j : ℕ) :
    scoreFor (blockBallots E i j) s = approval s i + approval s j - penalty E s i j := by
  cases he : pairEdge E i j <;> by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    norm_num [blockBallots, scoreFor, approval, penalty, he, hi, hj, harmonic_succ]

private theorem scoreFor_flatMap {α : Type} (l : List α) (f : α → List (List ℕ)) (s : List ℕ) :
    scoreFor (l.flatMap f) s = (l.map fun a => scoreFor (f a) s).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    unfold scoreFor at *
    rw [List.map_append, List.sum_append, ih]

private theorem sum_range_fin (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

private theorem mem_voters {n : ℕ} (W : Finset (Fin n)) (a : Fin n) :
    a.val ∈ (W.image Fin.val).toList ↔ a ∈ W := by
  simp [Finset.mem_image, Fin.val_inj]

private theorem graph_score {n k : ℕ} {E : List Edge}
    (h : WellFormed (graphElection n k E)) (W : Finset (Fin n)) :
    pavScore (graphElection n k E) W = (2 : ℚ) * n * W.card -
      ∑ i : Fin n, ∑ j : Fin n, penalty E (W.image Fin.val).toList i.val j.val := by
  let s := (W.image Fin.val).toList
  have hs : selected n s = W := by
    ext a
    simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and, s, mem_voters]
  have happ : ∀ i : Fin n, approval s i.val = if i ∈ W then 1 else 0 := by
    intro i
    simp only [approval, s, mem_voters]
  have hsum : ∑ i : Fin n, approval s i.val = (W.card : ℚ) := by
    simp_rw [happ]
    rw [Finset.sum_ite_mem]
    simp
  change pavScore (graphElection n k E) W =
    (2 : ℚ) * n * W.card - ∑ i : Fin n, ∑ j : Fin n, penalty E s i.val j.val
  have hscore := score_selected (graphElection n k E) h s
  change pavScore (graphElection n k E) (selected n s) = _ at hscore
  rw [hs] at hscore
  rw [hscore]
  change scoreFor ((List.range n).flatMap fun i => (List.range n).flatMap
    (blockBallots E i)) s = _
  rw [scoreFor_flatMap, sum_range_fin]
  simp_rw [scoreFor_flatMap, sum_range_fin, block_score, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hsum]
  rw [← Finset.mul_sum, hsum]
  ring

private theorem penalty_nonneg (E : List Edge) (s : List ℕ) (i j : ℕ) :
    0 ≤ penalty E s i j := by
  unfold penalty
  split <;> norm_num

private theorem graph_threshold {n k : ℕ} {bits : List Bool}
    (h : WellFormed (graphElection n k ((pairs n).zip bits)))
    (hlen : bits.length = (pairs n).length) (W : Finset (Fin n)) (hcard : W.card = k) :
    (((2 * n * k : ℕ) : ℚ) / 1 ≤ pavScore (graphElection n k ((pairs n).zip bits)) W) ↔
      KGVerify.SetOk .indep n bits W := by
  let E := (pairs n).zip bits
  let s := (W.image Fin.val).toList
  have hn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, penalty E s i.val j.val :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => penalty_nonneg E s i j
  rw [graph_score h, hcard]
  simp only [Nat.cast_mul, Nat.cast_ofNat, div_one]
  have he : (2 : ℚ) * n * k ≤ 2 * n * k -
      ∑ i : Fin n, ∑ j : Fin n, penalty E s i.val j.val ↔
      ∑ i : Fin n, ∑ j : Fin n, penalty E s i.val j.val = 0 := by
    constructor <;> intro hh <;> linarith
  have hz : (∑ i : Fin n, ∑ j : Fin n, penalty E s i.val j.val) = 0 ↔
      ∀ i j : Fin n, penalty E s i.val j.val = 0 := by
    constructor
    · intro hz i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun (a : Fin n) _ =>
        Finset.sum_nonneg fun (b : Fin n) _ => penalty_nonneg E s a.val b.val)).mp hz i
          (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun (b : Fin n) _ =>
        penalty_nonneg E s i.val b.val)).mp hi j (Finset.mem_univ j)
    · intro hzero
      simp [hzero]
  rw [he, hz]
  have he' : (∀ i j : Fin n, penalty E s i.val j.val = 0) ↔
      E.all (fun e => !(e.2 && decide (e.1.1 ∈ s) && decide (e.1.2 ∈ s))) = true := by
    rw [List.all_eq_true]
    constructor
    · intro hp e hem
      obtain ⟨⟨i, j⟩, b⟩ := e
      have ⟨hij, hj⟩ := mem_pairs.mp (List.of_mem_zip hem).1
      cases b
      · rfl
      · have hb : pairEdge E i j = true := pairEdge_spec.mpr hem
        by_cases hi' : i ∈ s
        · by_cases hj' : j ∈ s
          · have hx : penalty E s i j = 0 := hp ⟨i, hij.trans hj⟩ ⟨j, hj⟩
            norm_num [penalty, hb, hi', hj'] at hx
          · simp [hi', hj']
        · simp [hi']
    · intro hp i j
      by_cases hh : pairEdge E i.val j.val = true ∧ i.val ∈ s ∧ j.val ∈ s
      · have hx := hp _ (pairEdge_spec.mp hh.1)
        simp [hh.2.1, hh.2.2] at hx
      · simp [penalty, hh]
  rw [he', KGVerify.all_zip_pairs hlen (fun ij e =>
    !(e && decide (ij.1 ∈ s) && decide (ij.2 ∈ s)))]
  have ok (edge first second : Bool) :
      (!(edge && first && second)) = KGVerify.Mode.ok .indep edge first second := by
    cases edge <;> cases first <;> cases second <;> rfl
  unfold KGVerify.SetOk
  constructor
  · intro hp i j hij
    simpa only [s, mem_voters, ok] using hp i.val j.val hij j.isLt
  · intro hp i j hij hj
    let a : Fin n := ⟨i, hij.trans hj⟩
    let b : Fin n := ⟨j, hj⟩
    change (!(adjBits n bits a b && decide (a.val ∈ s) && decide (b.val ∈ s))) = true
    simpa only [s, mem_voters, ok] using hp a b hij

private theorem noElection_rejects :
    proportionalApprovalVotingWinnerDec (bitEncode noElection) = false := by
  rw [Bool.eq_false_iff, ne_eq, decision_encode_iff]
  simp [noElection, ProportionalApprovalVotingWinnerFeasible, pavScore]

private theorem yesElection_accepts :
    proportionalApprovalVotingWinnerDec (bitEncode yesElection) = true := by
  rw [decision_encode_iff]
  refine ⟨by simp [yesElection, WellFormed], {⟨0, by decide⟩}, rfl, ?_⟩
  norm_num [yesElection, pavScore, harmonic_succ, Finset.filter_singleton]

private theorem reduction_correct (x : List Bool) :
    indSetDec x = proportionalApprovalVotingWinnerDec (reduction x) := by
  by_cases h : (hasSeparator x && hasSeparator (unaryTail x)) = true
  · rw [Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨k, r, rfl⟩ := separator_exists h₁
    rw [(unary_split k r).2.1] at h₂
    obtain ⟨n, bits, rfl⟩ := separator_exists h₂
    change indSetDec (encodeKG k n bits) =
      proportionalApprovalVotingWinnerDec (reduction (encodeKG k n bits))
    rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
    simp only [reduction, encodeKG, (unary_split _ _).1, (unary_split _ _).2.1,
      (unary_split _ _).2.2, Bool.and_self, ↓reduceIte, fromGraph, List.length_replicate,
      decide_eq_true_eq]
    by_cases hlen : bits.length = (pairs n).length
    · simp only [hlen, ite_true, true_and]
      by_cases hk : k = 0
      · subst k
        simp only [ite_true, yesElection_accepts, iff_true]
        exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
      · simp only [hk, ite_false, decision_encode_iff]
        rw [KGVerify.indep_iff]
        constructor
        · rintro ⟨W, hW, hi⟩
          have hkn := hW ▸ Finset.card_le_univ W
          have hf := graph_wellFormed (bits := bits) (Nat.pos_of_ne_zero hk) (by simpa using hkn)
          exact ⟨hf, W, hW, (graph_threshold hf hlen W hW).mpr hi⟩
        · rintro ⟨hf, W, hW, hi⟩
          exact ⟨W, hW, (graph_threshold hf hlen W hW).mp hi⟩
    · simp [hlen, noElection_rejects]
  · have hd : decodeKG x = none := by
      cases hd : decodeKG x with
      | none => rfl
      | some p =>
        obtain ⟨k, n, bits⟩ := p
        rw [decodeKG_eq_some_iff] at hd
        subst x
        simp [encodeKG, (unary_split _ _).2.1, (unary_split _ _).2.2] at h
    rw [indSetDec, kgDec_of_decodeKG_eq_none hd]
    simpa [reduction, h] using noElection_rejects.symm

/-- **PROPORTIONAL APPROVAL VOTING WINNER DETERMINATION is NP-complete.** Source: Aziz, Gaspers,
Gudmundsson, Mackenzie, Mattei and Walsh (2015), Theorem 2 and Corollary 1. -/
public theorem proportionalApprovalVotingWinner_npComplete :
    proportionalApprovalVotingWinnerDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L proportionalApprovalVotingWinnerDec := by
  refine ⟨membership, fun L hL => ?_⟩
  exact (indSetDec_npHard L hL).trans ⟨reduction, polyReduction, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ProportionalApprovalVotingWinner
