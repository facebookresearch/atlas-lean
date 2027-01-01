/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ProportionalApprovalVotingWinnerDefs
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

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
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp

attribute [local fun_prop] PolyRaw.le PolyRaw.listProd PolyRaw.listSum PolyRaw.reverse PolyRaw.zip

private abbrev Instance := ProportionalApprovalVotingWinnerInstance

private def validBallot (m : ℕ) (A : List ℕ) : Bool :=
  decide (A.dedup = A) && A.all fun c => decide (c < m)

-- The denominators `1, ..., t` of the credit of each ballot in `A`, where `t` counts its entries
-- in `s`.
private def denominators (A : List (List ℕ)) (s : List ℕ) : List ℕ :=
  A.flatMap fun B => (List.range (B.filter fun c => decide (c ∈ s)).length).map fun j => j + 1

-- For a list `ds` of positive numbers, the numerator of the sum of their reciprocals over the
-- common denominator `ds.prod`.
private def numerator (ds : List ℕ) : ℕ := (ds.map fun d => ds.prod / d).sum

private theorem numerator_spec {ds : List ℕ} (h : ∀ d ∈ ds, 0 < d) :
    (numerator ds : ℚ) / ds.prod = (ds.map fun d : ℕ => (d : ℚ)⁻¹).sum := by
  have hp : (ds.prod : ℚ) ≠ 0 := by exact_mod_cast (List.prod_pos h).ne'
  rw [div_eq_iff hp, ← List.sum_map_mul_right, numerator, Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
  rw [Function.comp_apply, eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast (h d hd).ne'),
    ← Nat.cast_mul, Nat.mul_div_cancel' (List.dvd_prod hd)]

private def scoreFor (A : List (List ℕ)) (s : List ℕ) : ℚ :=
  (A.map fun B => harmonic (B.filter fun c => decide (c ∈ s)).length).sum

private theorem scoreFor_eq (A : List (List ℕ)) (s : List ℕ) :
    ((denominators A s).map fun d : ℕ => (d : ℚ)⁻¹).sum = scoreFor A s := by
  induction A with
  | nil => rfl
  | cons B A ih =>
    rw [scoreFor, List.map_cons, List.sum_cons, ← scoreFor, ← ih, denominators, List.flatMap_cons,
      List.map_append, List.sum_append, List.map_map]
    rfl

private def check (p : Instance × List ℕ) : Bool :=
  p.1.2.1.all (validBallot p.1.1) && decide (0 < p.1.2.2.1) && decide (p.1.2.2.1 ≤ p.1.1) &&
    decide (0 < p.1.2.2.2.2) && validBallot p.1.1 p.2 && decide (p.2.length ≤ p.1.2.2.1) &&
    decide (p.1.2.2.2.1 * (denominators p.1.2.1 p.2).prod ≤
      numerator (denominators p.1.2.1 p.2) * p.1.2.2.2.2)

private theorem rawCheck : PolyRaw check := by
  unfold check validBallot numerator denominators; fun_prop

private theorem check_spec (i : Instance) (s : List ℕ) :
    check (i, s) = true ↔ WellFormed i ∧ s.Nodup ∧ (∀ c ∈ s, c < i.1) ∧
      s.length ≤ i.2.2.1 ∧ (i.2.2.2.1 : ℚ) / i.2.2.2.2 ≤ scoreFor i.2.1 s := by
  have hp : ∀ d ∈ denominators i.2.1 s, 0 < d := by
    simp only [denominators, List.mem_flatMap, List.mem_map]
    rintro _ ⟨_, _, _, _, rfl⟩
    exact Nat.succ_pos _
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, validBallot,
    List.dedup_eq_self, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hd => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  rw [← scoreFor_eq, ← numerator_spec hp, div_le_div_iff₀ (by exact_mod_cast hd)
    (by exact_mod_cast List.prod_pos hp)]
  exact_mod_cast Iff.rfl

private def selected (m : ℕ) (s : List ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun c => c.val ∈ s

private theorem selected_card {m : ℕ} {s : List ℕ} (hs : s.Nodup) (hm : ∀ c ∈ s, c < m) :
    (selected m s).card = s.length := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective, ← List.toFinset_card_of_nodup hs]
  congr 1
  ext c
  simpa [selected, Fin.exists_iff] using hm c

private theorem score_selected (i : Instance) (h : WellFormed i) (s : List ℕ) :
    pavScore i (selected i.1 s) = scoreFor i.2.1 s := by
  refine congrArg List.sum (List.map_congr_left fun A hA => congrArg harmonic ?_)
  rw [← selected_card ((h.1 A hA).1.filter _) fun c hc =>
    (h.1 A hA).2 c (List.mem_of_mem_filter hc)]
  congr 1
  ext c
  simp [selected, and_comm]

private theorem score_mono (i : Instance) {V W : Finset (Fin i.1)} (h : V ⊆ W) :
    pavScore i V ≤ pavScore i W := by
  have hm : Monotone harmonic := monotone_nat_of_le_succ fun n => by
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)
  exact List.sum_le_sum fun A _ => hm (Finset.card_le_card (Finset.filter_subset_filter _ h))

private theorem decision_encode_iff (i : Instance) :
    proportionalApprovalVotingWinnerDec (bitEncode i) = true ↔
      WellFormed i ∧ ProportionalApprovalVotingWinnerFeasible i := by
  simp [proportionalApprovalVotingWinnerDec, bitDecode_bitEncode]

private theorem membership : proportionalApprovalVotingWinnerDec ∈ NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  obtain ⟨q, hq⟩ := PolyRaw.length_bound (f := fun i : Instance => i.2.1.flatten) (by fun_prop)
  refine mem_NP_of_polyRaw (α := Instance)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn))
      (polyCanonical_prod cn (polyCanonical_prod cn cn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn))
      (polyDecodable_prod dn (polyDecodable_prod dn dn))))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ ProportionalApprovalVotingWinnerFeasible i) (fun x => ?_)
    rawCheck (fun i s h => ?_) q fun i ⟨hi, W, hk, hW⟩ => ?_
  · cases h : bitDecode (α := Instance) x <;> simp [proportionalApprovalVotingWinnerDec, h]
  · obtain ⟨hi, hn, hm, hk, hscore⟩ := (check_spec i s).mp h
    obtain ⟨W, hsub, _, hW⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (selected i.1 s)) ((selected_card hn hm).le.trans hk)
      (by simpa using hi.2.2.1)
    exact ⟨hi, W, hW, hscore.trans ((score_selected i hi s).ge.trans (score_mono i hsub))⟩
  · let s := i.2.1.flatten.dedup.filter fun c => decide (c ∈ W.image Fin.val)
    have hn : s.Nodup := (List.nodup_dedup _).filter _
    have hm : ∀ c ∈ s, c < i.1 := fun c hc => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true (List.mem_filter.mp hc).2)
      exact v.isLt
    have hsub : selected i.1 s ⊆ W := fun c => by simp [selected, s, Fin.val_inj]
    refine ⟨s, (check_spec i s).mpr ⟨hi, hn, hm, ?_, hW.trans_eq ?_⟩,
      (Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist
        (List.filter_sublist.trans (List.dedup_sublist _))).trans (hq i)⟩
    · exact (selected_card hn hm).ge.trans ((Finset.card_le_card hsub).trans_eq hk)
    · rw [← score_selected i hi]
      refine congrArg List.sum (List.map_congr_left fun A hA => ?_)
      congr 2
      ext c
      have hc (ha : c.val ∈ A) : ∃ B ∈ i.2.1, c.val ∈ B := ⟨A, hA, ha⟩
      simp +contextual [selected, s, Fin.val_inj, hc, and_comm (b := c.val ∈ A)]

private abbrev Edge := (ℕ × ℕ) × Bool
private abbrev GraphInput := List Bool × List Bool × List Bool

-- Each ordered pair contributes one approval per endpoint. A double approval
-- ballot merges the two singleton ballots exactly when the pair is an edge.
private def blockBallots (E : List Edge) (i j : ℕ) : List (List ℕ) :=
  if ((i, j), true) ∈ E then [[i, j]] else [[i], [j]]

private def graphElection (n k : ℕ) (E : List Edge) : Instance :=
  (n, (List.range n).flatMap fun i => (List.range n).flatMap (blockBallots E i),
    k, 2 * n * k, 1)

private def noElection : Instance := (1, [], 1, 1, 1)

private def yesElection : Instance := (1, [[0]], 1, 1, 1)

private def fromGraph (p : GraphInput) : Instance :=
  if p.2.2.length = (pairs p.2.1.length).length then
    if p.1.length = 0 then yesElection
    else graphElection p.2.1.length p.1.length ((pairs p.2.1.length).zip p.2.2)
  else noElection

@[local fun_prop]
private theorem rawFromGraph : PolyRaw fromGraph := by
  unfold fromGraph graphElection blockBallots pairs; fun_prop

-- The run of ones at the start of `x`, and what follows the zero that ends it (nothing when `x`
-- has no zero).
private def header (x : List Bool) : List Bool × List Bool :=
  (x.take (x.idxOf false), x.drop (x.idxOf false + 1))

@[local fun_prop]
private theorem rawHeader : PolyRaw header := by unfold header; fun_prop

private theorem header_append (k : ℕ) (r : List Bool) :
    header (List.replicate k true ++ false :: r) = (List.replicate k true, r) := by
  have h : (List.replicate k true ++ false :: r).idxOf false = k := by
    simp [List.idxOf_append]
  rw [header, h]
  simp [List.drop_append]

private theorem exists_header {x : List Bool} (h : false ∈ x) :
    ∃ k r, x = List.replicate k true ++ false :: r := by
  obtain ⟨l, r, rfl, hl⟩ := List.eq_append_cons_of_mem h
  refine ⟨l.length, r, congrArg (· ++ _) (List.eq_replicate_of_mem fun b hb => ?_)⟩
  cases b
  · exact absurd hb hl
  · rfl

private def reduction (x : List Bool) : Instance :=
  if false ∈ x ∧ false ∈ (header x).2 then
    fromGraph ((header x).1, header (header x).2)
  else noElection

private theorem polyReduction : IsPolyTime fun x => bitEncode (reduction x) := by
  have h : PolyRaw reduction := by unfold reduction; fun_prop
  have he : PolyRaw fun x : List Bool => x.flatMap fun b => [true, b, false] := by fun_prop
  obtain ⟨F, hF, hFe⟩ := h
  convert he.isPolyTime.comp hF using 2 with x
  rw [Function.comp_apply, ← hFe, PolyRaw.encode_list, List.map_map]
  rfl

private theorem graph_wellFormed {n k : ℕ} {bits : List Bool} (hk : 0 < k) (hkn : k ≤ n) :
    WellFormed (graphElection n k ((pairs n).zip bits)) := by
  refine ⟨fun A hA => ?_, hk, hkn, Nat.zero_lt_one⟩
  simp only [graphElection, List.mem_flatMap, List.mem_range, blockBallots] at hA ⊢
  obtain ⟨i, hi, j, hj, hA⟩ := hA
  split at hA
  next h =>
    obtain rfl := List.mem_singleton.mp hA
    simp [(mem_pairs.mp (List.of_mem_zip h).1).1.ne, hi, hj]
  next h =>
    rcases List.mem_pair.mp hA with rfl | rfl <;> simp [hi, hj]

private def penalty (E : List Edge) (s : List ℕ) (i j : ℕ) : ℚ :=
  if ((i, j), true) ∈ E ∧ i ∈ s ∧ j ∈ s then 1 / 2 else 0

private theorem block_score (E : List Edge) (s : List ℕ) (i j : ℕ) :
    scoreFor (blockBallots E i j) s =
      (if i ∈ s then 1 else 0) + (if j ∈ s then 1 else 0) - penalty E s i j := by
  by_cases he : ((i, j), true) ∈ E <;> by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    norm_num [blockBallots, scoreFor, penalty, he, hi, hj, harmonic_succ]

private theorem scoreFor_range (n : ℕ) (f : ℕ → List (List ℕ)) (s : List ℕ) :
    scoreFor ((List.range n).flatMap f) s = ∑ i : Fin n, scoreFor (f i) s := by
  rw [← Finset.sum_range fun i => scoreFor (f i) s, scoreFor, List.map_flatMap, List.flatMap,
    List.sum_flatten, List.map_map]
  rfl

private theorem graph_threshold {n k : ℕ} {bits : List Bool}
    (h : WellFormed (graphElection n k ((pairs n).zip bits)))
    (hlen : bits.length = (pairs n).length) (W : Finset (Fin n)) (hcard : W.card = k) :
    (((2 * n * k : ℕ) : ℚ) / 1 ≤ pavScore (graphElection n k ((pairs n).zip bits)) W) ↔
      KGVerify.SetOk .indep n bits W := by
  set E := (pairs n).zip bits
  let s := (W.image Fin.val).toList
  have hs (a : Fin n) : a.val ∈ s ↔ a ∈ W := by simp [s, Fin.val_inj]
  have hW : selected n s = W := by ext a; simp [selected, hs]
  have hscore : pavScore (graphElection n k E) W =
      2 * n * k - ∑ p : Fin n × Fin n, penalty E s p.1 p.2 := by
    rw [← hcard]
    conv_lhs => rw [← hW]
    refine (score_selected _ h s).trans ?_
    simp only [graphElection, scoreFor_range, block_score, hs, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
    ring
  have hmem (i j : Fin n) : ((i.val, j.val), true) ∈ E ↔ i < j ∧ adjBits n bits i j = true := by
    have h := KGVerify.all_zip_pairs hlen fun p b => !(b && decide (p = (i.val, j.val)))
    simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Prod.forall, Prod.mk.injEq] at h
    grind
  rw [hscore, div_one]
  push_cast
  rw [le_sub_self_iff, (Finset.sum_nonneg fun p _ => by unfold penalty; positivity).ge_iff_eq',
    Finset.sum_eq_zero_iff_of_nonneg fun p _ => by unfold penalty; positivity]
  simp only [Finset.mem_univ, true_imp_iff, Prod.forall, penalty, hmem, hs, KGVerify.SetOk,
    KGVerify.Mode.ok]
  refine forall₂_congr fun i j => ?_
  grind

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
    indSetDec x = proportionalApprovalVotingWinnerDec (bitEncode (reduction x)) := by
  by_cases h : false ∈ x ∧ false ∈ (header x).2
  · obtain ⟨k, r, rfl⟩ := exists_header h.1
    rw [header_append] at h
    obtain ⟨n, bits, rfl⟩ := exists_header h.2
    change indSetDec (encodeKG k n bits) = _
    rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, KGVerify.indep_iff]
    simp only [reduction, header_append, List.mem_append, List.mem_cons, true_or, or_true,
      and_self, ↓reduceIte, fromGraph, List.length_replicate]
    by_cases hlen : bits.length = (pairs n).length
    · by_cases hk : k = 0
      · subst k
        simp only [hlen, ↓reduceIte, yesElection_accepts, iff_true]
        exact ⟨trivial, ∅, by simp [KGVerify.SetOk, KGVerify.Mode.ok]⟩
      · simp only [hlen, hk, ↓reduceIte, true_and, decision_encode_iff]
        constructor
        · rintro ⟨W, hW, hi⟩
          have hf := graph_wellFormed (bits := bits) (Nat.pos_of_ne_zero hk)
            (by simpa [hW] using Finset.card_le_univ W)
          exact ⟨hf, W, hW, (graph_threshold hf hlen W hW).mpr hi⟩
        · rintro ⟨hf, W, hW, hi⟩
          exact ⟨W, hW, (graph_threshold hf hlen W hW).mp hi⟩
    · simp [hlen, noElection_rejects]
  · have hd : decodeKG x = none := by
      by_contra hd
      obtain ⟨⟨k, n, bits⟩, hd⟩ := Option.ne_none_iff_exists'.mp hd
      rw [decodeKG_eq_some_iff] at hd
      simp [hd, encodeKG, header_append] at h
    rw [indSetDec, kgDec_of_decodeKG_eq_none hd, reduction, ite_eq_right h, noElection_rejects]

/-- **PROPORTIONAL APPROVAL VOTING WINNER DETERMINATION is NP-complete.** Source: Aziz, Gaspers,
Gudmundsson, Mackenzie, Mattei and Walsh (2015), Theorem 2 and Corollary 1. -/
public theorem proportionalApprovalVotingWinner_npComplete :
    proportionalApprovalVotingWinnerDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L proportionalApprovalVotingWinnerDec := by
  refine ⟨membership, fun L hL => ?_⟩
  exact (indSetDec_npHard L hL).trans ⟨_, polyReduction, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ProportionalApprovalVotingWinner
