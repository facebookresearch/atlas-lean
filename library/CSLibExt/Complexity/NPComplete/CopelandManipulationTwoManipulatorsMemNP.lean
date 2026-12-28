/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CopelandManipulationTwoManipulatorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# COPELAND^α MANIPULATION with two manipulators belongs to NP

Write `E` for the election of the nonmanipulative votes `V` followed by the two manipulative
votes. A certificate holds:

* the two manipulative votes and a list `U` of the candidates `0, …, m - 1`;
* for every vote of `E`, its inverse: the position of every candidate;
* for every pair `(a, b)` of candidates, the mask of the voters that prefer `a` to `b` and its
  number of marks `N(a, b)`;
* for every candidate `a`, the masks along `U` of the candidates that `a` defeats
  (`N(b, a) < N(a, b)`) and ties with (`N(a, b) = N(b, a)`, `b ≠ a`), their numbers of marks
  `W_a` and `T_a`, and the two sides `L_a = k W_a + k₁ T_a + k₂ T_p` and
  `R_a = k W_p + k₁ T_p + k₂ T_a`, where `α = (k₁ - k₂) / k` in lowest terms.

The check (`fullCheck`) asks that `p` is a candidate, that every vote of `E` and the list `U` list
the candidates once each, that the inverses locate every candidate, that the masks are those of the
inverses and the counts their numbers of marks, and that `L_a ≤ R_a` for every `a`: then
`N(a, b)` is the number of supporters of `a` against `b`, `W_a + α T_a` is the Copeland^α score
of `a` (`score_eq`), and `L_a ≤ R_a` says that `a` scores at most as much as `p`
(`score_le_iff`). An election without nonmanipulative votes may have exponentially many
candidates; it always has two votes that rank `p` first, so the check accepts it when `p` is a
candidate.

* `check_sound`, `fullCheck_complete`: a passing certificate gives a well-formed instance and two
  votes that make `p` a Copeland^α winner, and two such votes pass their certificate, which is
  polynomially long (`length_le_of_small`).
* `verify`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`checkRaw_eq`). Numbers of marks and the sums
  `L_a`, `R_a` are checked by the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck`
  (`cntRaw_eq`, `sumRaw_eq`), and distinctness by the multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on canonical codes, as in
  `KAnonymityMemNP`.
* `copelandManipulationDec_mem_NP`: the problem belongs to NP for every rational `α`; the case
  `0 < α < 1`, `α ≠ 1/2` is `copelandManipulation_mem_NP`.

Credits:

* `natStep`, `natFinish`, `scan_natStep_aux` and `scan_natStep` are copies of the private
  `natStep`, `natFinish`, `scan_nat_aux` and `scan_nat` of
  `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and `unframeBits_frames` of its private
  lemma of that name; `cntRaw` follows its `guard`, `polyCnt` its `polyGuard`, and the counting
  argument of `countCheck_nats` its `canon_iff`.
* `verify` (with its docstring), `verify_of_decode`, `verify_of_decode_none_left`,
  `verify_of_decode_none_right`, `decodeNat_eq_of_decode`, `polyVerify` and the proof of
  `copelandManipulationDec_mem_NP` are adapted from
  `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
* `list_parts` is adapted from the private `blocks_of_decode` of
  `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CopelandManipulationTwoManipulators

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

open BordaManipulationTwoManipulators (BordaManipulationInstance IsVote WellFormed)
open CondorcetConstructiveControlByAddingVoters (profile voteOrder)
open CopelandConstructiveControlByAddingVoters (copelandScore)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

/-! ### The check on decoded instances -/

/-- A row of the certificate's score table: the numbers of wins and ties of a candidate, the two
sides of its comparison with the distinguished candidate, and the masks of its wins and ties. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ × List Bool × List Bool

/-- The certificate: the manipulators' votes, a list of the candidates, the inverse of every vote,
the table of pairwise counts with their voter masks, and the score table. -/
private abbrev Certificate :=
  List (List ℕ) × List ℕ × List (List ℕ) × List (List (ℕ × List Bool)) × List Row

/-- `v` lists the candidates `0, …, m - 1`, each once. -/
private def permOk (m : ℕ) (v : List ℕ) : Bool :=
  decide v.Nodup && decide (v.length = m) && v.all fun e => decide (e < m)

/-- `inv` gives, for every candidate `c` in `U`, a position of `c` in `v`. -/
private def invOk (U inv v : List ℕ) : Bool :=
  U.all fun c => decide (inv.getD c 0 < v.length) && decide (v.getD (inv.getD c 0) 0 = c)

/-- The cell of the pair `(a, b)` in the table of pairwise counts. -/
private def cell (CM : List (List (ℕ × List Bool))) (a b : ℕ) : ℕ × List Bool :=
  (CM.getD a []).getD b (0, [])

/-- The voters that prefer `a` to `b`, as a mask over the inverses `Inv` of their votes. -/
private def bitsOk (a b : ℕ) (mask : List Bool) (Inv : List (List ℕ)) : Bool :=
  decide (mask.length = Inv.length) &&
    (mask.zip Inv).all fun e => e.1 == decide (e.2.getD a 0 < e.2.getD b 0)

/-- The cell of `(a, b)` counts the voters that prefer `a` to `b`. -/
private def pairOk (CM : List (List (ℕ × List Bool))) (Inv : List (List ℕ)) (a b : ℕ) : Bool :=
  bitsOk a b (cell CM a b).2 Inv && decide ((cell CM a b).2.count true = (cell CM a b).1)

/-- The row of candidate `a` in the score table. -/
private def rowAt (Rows : List Row) (a : ℕ) : Row := Rows.getD a (0, 0, 0, 0, [], [])

/-- `wm` marks, along `U`, the candidates that `a` defeats. -/
private def winOk (CM : List (List (ℕ × List Bool))) (U : List ℕ) (a : ℕ) (wm : List Bool) : Bool :=
  decide (wm.length = U.length) && (wm.zip U).all fun e =>
    e.1 == decide (e.2 ≠ a ∧ (cell CM e.2 a).1 < (cell CM a e.2).1)

/-- `tm` marks, along `U`, the candidates that `a` ties with. -/
private def tieOk (CM : List (List (ℕ × List Bool))) (U : List ℕ) (a : ℕ) (tm : List Bool) : Bool :=
  decide (tm.length = U.length) && (tm.zip U).all fun e =>
    e.1 == decide (e.2 ≠ a ∧ (cell CM a e.2).1 = (cell CM e.2 a).1)

/-- The row of `a` counts its wins and ties, and its two comparison sides are
`L = k W_a + k₁ T_a + k₂ T_p` and `R = k W_p + k₁ T_p + k₂ T_a` with `L ≤ R`. -/
private def rowOk (k k₁ k₂ : ℕ) (CM : List (List (ℕ × List Bool))) (U : List ℕ) (Rows : List Row)
    (p a : ℕ) : Bool :=
  winOk CM U a (rowAt Rows a).2.2.2.2.1 && tieOk CM U a (rowAt Rows a).2.2.2.2.2 &&
    decide ((rowAt Rows a).2.2.2.2.1.count true = (rowAt Rows a).1) &&
    decide ((rowAt Rows a).2.2.2.2.2.count true = (rowAt Rows a).2.1) &&
    decide (k * (rowAt Rows a).1 + k₁ * (rowAt Rows a).2.1 + k₂ * (rowAt Rows p).2.1 =
      (rowAt Rows a).2.2.1) &&
    decide (k * (rowAt Rows p).1 + k₁ * (rowAt Rows p).2.1 + k₂ * (rowAt Rows a).2.1 =
      (rowAt Rows a).2.2.2.1) &&
    decide ((rowAt Rows a).2.2.1 ≤ (rowAt Rows a).2.2.2.1)

/-- The full check of a certificate. -/
private def fullCheck (k k₁ k₂ : ℕ) (i : BordaManipulationInstance) (c : Certificate) : Bool :=
  decide (i.2.2 < i.1) && decide (c.1.length = 2) && (i.2.1 ++ c.1).all (permOk i.1) &&
    permOk i.1 c.2.1 && decide (c.2.2.1.length = (i.2.1 ++ c.1).length) &&
    (c.2.2.1.zip (i.2.1 ++ c.1)).all (fun e => invOk c.2.1 e.1 e.2) &&
    c.2.1.all (fun a => c.2.1.all fun b => pairOk c.2.2.2.1 c.2.2.1 a b) &&
    c.2.1.all (rowOk k k₁ k₂ c.2.2.2.1 c.2.1 c.2.2.2.2 i.2.2)

/-- The check: either there are no nonmanipulative votes and `p` is a candidate, so two votes
that rank `p` first make it a winner, or the full check passes. -/
private def check (k k₁ k₂ : ℕ) (i : BordaManipulationInstance) (c : Certificate) : Bool :=
  (i.2.1.isEmpty && decide (i.2.2 < i.1)) || fullCheck k k₁ k₂ i c

/-! ### Pairwise majorities and scores -/

open Classical in
-- For distinct candidates, every voter prefers one of them to the other, and not both. This is the
-- public `MetricDistortion.card_supporters_add_card_supporters` of
-- `MathlibExt.GameTheory.SocialChoice.WeightedUncoveredSet`, whose import would add about 55
-- modules, mostly Mathlib measure theory.
private theorem card_supporters_add {Alt Voter : Type} [Fintype Voter]
    (P : MathlibExt.GameTheory.SocialChoice.ArrowWanted.Profile Alt Voter) {a b : Alt}
    (hab : a ≠ b) : (supporters P a b).card + (supporters P b a).card = Fintype.card Voter := by
  have h : supporters P b a = Finset.univ.filter fun i => ¬ (P i).lt a b := by
    ext i
    simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h h' => (P i).irrefl a ((P i).trans h' h)
    · exact fun h => ((P i).total hab).resolve_left h
  rw [h, supporters, Finset.card_filter_add_card_filter_not, Finset.card_univ]

-- On a vote without repetitions, the preference between two candidates compares their positions
-- given by an inverse.
private theorem lt_voteOrder_iff {m : ℕ} {v inv : List ℕ} (hv : v.Nodup) {a b : Fin m}
    (ha : inv.getD a 0 < v.length ∧ v.getD (inv.getD a 0) 0 = a)
    (hb : inv.getD b 0 < v.length ∧ v.getD (inv.getD b 0) 0 = b) :
    (voteOrder (m := m) v).lt a b ↔ inv.getD a 0 < inv.getD b 0 := by
  have hia : v.idxOf (a : ℕ) = inv.getD a 0 := by
    have := hv.idxOf_getElem _ ha.1
    rwa [← List.getD_eq_getElem _ 0 ha.1, ha.2] at this
  have hib : v.idxOf (b : ℕ) = inv.getD b 0 := by
    have := hv.idxOf_getElem _ hb.1
    rwa [← List.getD_eq_getElem _ 0 hb.1, hb.2] at this
  change v.idxOf (a : ℕ) < v.idxOf (b : ℕ) ∨ (v.idxOf (a : ℕ) = v.idxOf (b : ℕ) ∧ (a : ℕ) < b) ↔ _
  rw [hia, hib]
  constructor
  · rintro (h | ⟨h, hlt⟩)
    · exact h
    · have : (a : ℕ) = b := by rw [← ha.2, ← hb.2, h]
      omega
  · exact Or.inl

-- A list of distinct numbers below `m` with `m` entries is a permutation of the numbers below `m`.
private theorem perm_range_of_permOk {m : ℕ} {v : List ℕ} (h : permOk m v = true) :
    v.Perm (List.range m) := by
  simp only [permOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hlen⟩, hlt⟩ := h
  refine (List.subperm_of_subset hnd fun e he => List.mem_range.2 (hlt e he)).perm_of_length_le ?_
  simp [hlen]

private theorem permOk_of_perm {m : ℕ} {v : List ℕ} (h : v.Perm (List.range m)) :
    permOk m v = true := by
  simp only [permOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨h.nodup_iff.2 List.nodup_range, by simp [h.length_eq]⟩,
    fun e he => List.mem_range.1 (h.subset he)⟩

-- A mask along a permutation `U` of the numbers below `m` that marks the `b` with `P b` has as
-- many marks as there are such candidates.
private theorem count_true_of_perm {m : ℕ} {U : List ℕ} (hU : U.Perm (List.range m)) (P : ℕ → Prop)
    [DecidablePred P] {mask : List Bool} (hlen : mask.length = U.length)
    (hmask : ∀ k (hk : k < mask.length), mask[k] = decide (P (U[k]'(hlen ▸ hk)))) :
    mask.count true = (Finset.univ.filter fun b : Fin m => P b).card := by
  have hm : mask = U.map fun b => decide (P b) := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk _
    simp [hmask k hk]
  rw [hm]
  have h1 : (U.map fun b => decide (P b)).count true = U.countP fun b => decide (P b) := by
    rw [List.count_eq_countP, List.countP_map]
    rfl
  have h2 : List.ofFn (fun i : Fin m => (i : ℕ)) = List.range m := by
    apply List.ext_getElem (by simp)
    intro k _ _
    simp
  rw [h1, hU.countP_eq, ← h2, List.countP_ofFn]
  simp

-- The cells of the pairwise table count the supporters, when the inverses are right.
private theorem count_eq_card_supporters {m : ℕ} {E Inv : List (List ℕ)} {U : List ℕ}
    (hU : U.Perm (List.range m)) (hE : ∀ v ∈ E, v.Nodup) (hlen : Inv.length = E.length)
    (hinv : ∀ e ∈ Inv.zip E, invOk U e.1 e.2 = true) {CM : List (List (ℕ × List Bool))}
    {a b : Fin m} (h : pairOk CM Inv a b = true) :
    (cell CM a b).1 = (supporters (profile m E) a b).card := by
  classical
  simp only [pairOk, bitsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨hml, hbits⟩, hcount⟩ := h
  rw [← hcount]
  -- The inverse of vote `j` locates every candidate.
  have hloc : ∀ (j : ℕ) (hj : j < E.length) (c : Fin m),
      (Inv[j]'(hlen ▸ hj)).getD c 0 < E[j].length ∧
        E[j].getD ((Inv[j]'(hlen ▸ hj)).getD c 0) 0 = c := by
    intro j hj c
    have hmem : (Inv[j]'(hlen ▸ hj), E[j]) ∈ Inv.zip E :=
      List.mem_iff_getElem.2 ⟨j, by simp [hlen, hj], by simp⟩
    have := hinv _ hmem
    simp only [invOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this c (hU.mem_iff.2 (List.mem_range.2 c.2))
  have hmask : (cell CM a b).2 =
      List.ofFn fun j : Fin E.length => decide ((profile m E j).lt a b) := by
    apply List.ext_getElem (by simp [hml, hlen])
    intro j hj _
    have hjE : j < E.length := by rw [← hlen, ← hml]; exact hj
    have hb := hbits ((cell CM a b).2[j], Inv[j]'(hlen ▸ hjE))
      (List.mem_iff_getElem.2 ⟨j, by simp [hml, hlen, hjE], by simp⟩)
    rw [List.getElem_ofFn]
    simp only at hb
    rw [hb]
    congr 1
    exact propext (lt_voteOrder_iff (hE _ (List.getElem_mem hjE)) (hloc j hjE a)
      (hloc j hjE b)).symm
  rw [hmask, List.count_ofFn, supporters]
  congr 1

-- The mask conditions of `winOk` and `tieOk`, entry by entry.
private theorem getElem_of_zip_all {U : List ℕ} {mask : List Bool} {Q : ℕ → Bool}
    (hlen : mask.length = U.length) (h : ∀ e ∈ mask.zip U, (e.1 == Q e.2) = true) :
    ∀ k (hk : k < mask.length), mask[k] = Q (U[k]'(hlen ▸ hk)) := by
  intro k hk
  have hk' : k < U.length := hlen ▸ hk
  have := h (mask[k], U[k]) (List.mem_iff_getElem.2 ⟨k, by simp [hk, hk'], by simp⟩)
  simpa using this

/-- The pairwise majority from the counts: `a` defeats `b ≠ a` when more voters prefer `a`. -/
private theorem majorityPrefers_iff {m : ℕ} {E : List (List ℕ)} {CM : List (List (ℕ × List Bool))}
    (hN : ∀ a b : Fin m, (cell CM a b).1 = (supporters (profile m E) a b).card) {a b : Fin m}
    (hab : a ≠ b) :
    MajorityPrefers (profile m E) a b ↔ (cell CM b a).1 < (cell CM a b).1 := by
  have hs := card_supporters_add (profile m E) hab
  rw [Fintype.card_fin] at hs
  rw [MajorityPrefers, Fintype.card_fin, hN, hN]
  omega

-- The score of a candidate from its row.
private theorem score_eq (α : ℚ) {m : ℕ} {E : List (List ℕ)} {CM : List (List (ℕ × List Bool))}
    {U : List ℕ} {Rows : List Row} (hU : U.Perm (List.range m))
    (hN : ∀ a b : Fin m, (cell CM a b).1 = (supporters (profile m E) a b).card) {a : Fin m}
    (hw : winOk CM U a (rowAt Rows a).2.2.2.2.1 = true)
    (ht : tieOk CM U a (rowAt Rows a).2.2.2.2.2 = true)
    (hcw : (rowAt Rows a).2.2.2.2.1.count true = (rowAt Rows a).1)
    (hct : (rowAt Rows a).2.2.2.2.2.count true = (rowAt Rows a).2.1) :
    copelandScore α (profile m E) a = (rowAt Rows a).1 + α * (rowAt Rows a).2.1 := by
  classical
  simp only [winOk, tieOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw ht
  have hW := count_true_of_perm hU (fun x => x ≠ (a : ℕ) ∧ (cell CM x a).1 < (cell CM a x).1)
    hw.1 (fun k hk => getElem_of_zip_all
      (Q := fun x => decide (x ≠ (a : ℕ) ∧ (cell CM x a).1 < (cell CM a x).1)) hw.1 hw.2 k hk)
  have hT := count_true_of_perm hU (fun x => x ≠ (a : ℕ) ∧ (cell CM a x).1 = (cell CM x a).1)
    ht.1 (fun k hk => getElem_of_zip_all
      (Q := fun x => decide (x ≠ (a : ℕ) ∧ (cell CM a x).1 = (cell CM x a).1)) ht.1 ht.2 k hk)
  rw [hcw] at hW
  rw [hct] at hT
  rw [copelandScore, hW, hT]
  congr 3
  · ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hba : (b : ℕ) ≠ a ↔ b ≠ a := Fin.val_ne_iff
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hba.2 h1, (majorityPrefers_iff hN (Ne.symm h1)).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hba.1 h1, (majorityPrefers_iff hN (Ne.symm (hba.1 h1))).2 h2⟩
  · congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hba : (b : ℕ) ≠ a ↔ b ≠ a := Fin.val_ne_iff
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hab := (majorityPrefers_iff hN (Ne.symm h1)).not.1 h2
      have hba' := (majorityPrefers_iff hN h1).not.1 h3
      exact ⟨hba.2 h1, by omega⟩
    · rintro ⟨h1, h2⟩
      have h1' := hba.1 h1
      refine ⟨h1', fun h => ?_, fun h => ?_⟩
      · have := (majorityPrefers_iff hN (Ne.symm h1')).1 h
        omega
      · have := (majorityPrefers_iff hN h1').1 h
        omega

/-- The comparison of two Copeland^α scores, cleared of the denominator of `α`. -/
private theorem score_le_iff (α : ℚ) (W₁ T₁ W₂ T₂ : ℕ) :
    (W₁ : ℚ) + α * T₁ ≤ W₂ + α * T₂ ↔
      α.den * W₁ + α.num.toNat * T₁ + (-α.num).toNat * T₂ ≤
        α.den * W₂ + α.num.toNat * T₂ + (-α.num).toNat * T₁ := by
  have hd : (0 : ℚ) < α.den := by exact_mod_cast α.den_pos
  have hn : α * α.den = (α.num.toNat : ℚ) - ((-α.num).toNat : ℚ) := by
    rw [Rat.mul_den_eq_num]
    exact_mod_cast (Int.toNat_sub_toNat_neg α.num).symm
  have key : ∀ W T : ℕ, (α.den : ℚ) * (W + α * T) =
      α.den * W + α.num.toNat * T - (-α.num).toNat * T := by
    intro W T
    have : (α.den : ℚ) * (α * T) = (α * α.den) * T := by ring
    rw [mul_add, this, hn]
    ring
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h hd.le
    rw [key, key] at this
    linarith
  · intro h
    have h' : (α.den : ℚ) * (W₁ + α * T₁) ≤ α.den * (W₂ + α * T₂) := by
      rw [key, key]
      linarith
    exact le_of_mul_le_mul_left h' hd

/-! ### Soundness -/

-- What `fullCheck` says.
private theorem facts_of_fullCheck {k k₁ k₂ : ℕ} {i : BordaManipulationInstance} {c : Certificate}
    (h : fullCheck k k₁ k₂ i c = true) :
    i.2.2 < i.1 ∧ c.1.length = 2 ∧ (∀ v ∈ i.2.1 ++ c.1, permOk i.1 v = true) ∧
      permOk i.1 c.2.1 = true ∧ c.2.2.1.length = (i.2.1 ++ c.1).length ∧
      (∀ e ∈ c.2.2.1.zip (i.2.1 ++ c.1), invOk c.2.1 e.1 e.2 = true) ∧
      (∀ a ∈ c.2.1, ∀ b ∈ c.2.1, pairOk c.2.2.2.1 c.2.2.1 a b = true) ∧
      (∀ a ∈ c.2.1, rowOk k k₁ k₂ c.2.2.2.1 c.2.1 c.2.2.2.2 i.2.2 a = true) := by
  simp only [fullCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  tauto

/-- **Soundness of the full check.** A passing certificate gives a well-formed instance and two
votes that make `p` a Copeland^α winner. -/
private theorem fullCheck_sound (α : ℚ) {i : BordaManipulationInstance} {c : Certificate}
    (h : fullCheck α.den α.num.toNat (-α.num).toNat i c = true) :
    WellFormed i ∧ CopelandManipulationFeasible α i := by
  obtain ⟨m, V, p⟩ := i
  obtain ⟨W, U, Inv, CM, Rows⟩ := c
  obtain ⟨hp, hW2, hperm, hUok, hlen, hinv, hpair, hrow⟩ := facts_of_fullCheck h
  simp only at hp hW2 hperm hUok hlen hinv hpair hrow
  have hU := perm_range_of_permOk hUok
  have hmemU : ∀ c : Fin m, (c : ℕ) ∈ U := fun c => hU.mem_iff.2 (List.mem_range.2 c.2)
  have hvote : ∀ v ∈ V ++ W, IsVote m v := fun v hv => perm_range_of_permOk (hperm v hv)
  obtain ⟨w₁, w₂, rfl⟩ : ∃ w₁ w₂, W = [w₁, w₂] := by
    match W, hW2 with
    | [w₁, w₂], _ => exact ⟨w₁, w₂, rfl⟩
  have hN : ∀ a b : Fin m, (cell CM a b).1 = (supporters (profile m (V ++ [w₁, w₂])) a b).card :=
    fun a b => count_eq_card_supporters hU (fun v hv => (hvote v hv).nodup_iff.2 List.nodup_range)
      hlen hinv (hpair a (hmemU a) b (hmemU b))
  refine ⟨⟨fun v hv => hvote v (List.mem_append_left _ hv), hp⟩, w₁, w₂,
    hvote w₁ (by simp), hvote w₂ (by simp), ?_⟩
  intro a d ha
  have hra := hrow a (hmemU a)
  have hrd := hrow d (hmemU d)
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at hra hrd
  rw [score_eq α hU hN hra.1.1.1.1.1.1 hra.1.1.1.1.1.2 hra.1.1.1.1.2 hra.1.1.1.2,
    score_eq α hU hN hrd.1.1.1.1.1.1 hrd.1.1.1.1.1.2 hrd.1.1.1.1.2 hrd.1.1.1.2, score_le_iff]
  have hL := hrd.1.1.2
  have hR := hrd.1.2
  have hLR := hrd.2
  simp only at ha
  rw [ha]
  omega

-- In an election of two equal votes, `a` defeats `b` exactly when the vote prefers `a`. This is a
-- special case of the public `majorityPrefers_iff_of_majority_ballot` of
-- `MathlibExt.GameTheory.SocialChoice.CondorcetDomainBounds`, whose import would add six modules.
private theorem majorityPrefers_two_iff {m : ℕ} (w : List ℕ) (a b : Fin m) :
    MajorityPrefers (profile m [w, w]) a b ↔ (voteOrder (m := m) w).lt a b := by
  classical
  have hj : ∀ j : Fin [w, w].length, [w, w][j] = w := by
    intro j
    fin_cases j <;> rfl
  have hs : supporters (profile m [w, w]) a b =
      Finset.univ.filter fun _ : Fin [w, w].length => (voteOrder (m := m) w).lt a b := by
    ext j
    simp [supporters, profile, hj]
  rw [MajorityPrefers, hs]
  by_cases h : (voteOrder (m := m) w).lt a b <;> simp [h]

-- The candidate ranked first by both of two equal votes is a Copeland^α winner.
private theorem isCopelandWinner_two (α : ℚ) {m p : ℕ} :
    IsCopelandWinner α m [p :: (List.range m).erase p, p :: (List.range m).erase p] p := by
  classical
  set w := p :: (List.range m).erase p
  -- With no ties, the score of a candidate is the number of candidates it is preferred to.
  have hs : ∀ x : Fin m, copelandScore α (profile m [w, w]) x =
      ((Finset.univ.filter fun b : Fin m => b ≠ x ∧ (voteOrder (m := m) w).lt x b).card : ℚ) := by
    intro x
    rw [copelandScore, ← add_zero ((Finset.univ.filter fun b : Fin m =>
      b ≠ x ∧ (voteOrder (m := m) w).lt x b).card : ℚ), ← mul_zero α, ← Nat.cast_zero,
      ← Finset.card_empty (α := Fin m)]
    congr 3
    · ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, majorityPrefers_two_iff]
    · congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and, not_not, majorityPrefers_two_iff]
      intro hbx h
      exact ((voteOrder (m := m) w).total (Ne.symm hbx)).resolve_left h
  intro a d ha
  rw [hs, hs, Nat.cast_le]
  have hfirst : ∀ b : Fin m, b ≠ a → (voteOrder (m := m) w).lt a b := by
    intro b hba
    left
    have hb : (b : ℕ) ≠ p := fun h => hba (Fin.ext (h.trans ha.symm))
    rw [ha]
    simp [w, List.idxOf_cons_ne _ (Ne.symm hb)]
  calc (Finset.univ.filter fun b : Fin m => b ≠ d ∧ (voteOrder (m := m) w).lt d b).card
      ≤ (Finset.univ.filter fun b : Fin m => b ≠ d).card :=
        Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.1)
    _ = (Finset.univ.filter fun b : Fin m => b ≠ a).card := by
        rw [Finset.filter_ne', Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_erase_of_mem (Finset.mem_univ _)]
    _ = (Finset.univ.filter fun b : Fin m => b ≠ a ∧ (voteOrder (m := m) w).lt a b).card := by
        congr 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h, hfirst b h⟩, fun h => h.1⟩

/-- **Soundness.** A passing certificate gives a well-formed instance and two votes that make `p`
a Copeland^α winner. -/
private theorem check_sound (α : ℚ) {i : BordaManipulationInstance} {c : Certificate}
    (h : check α.den α.num.toNat (-α.num).toNat i c = true) :
    WellFormed i ∧ CopelandManipulationFeasible α i := by
  obtain ⟨m, V, p⟩ := i
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  rcases h with ⟨rfl, hp⟩ | h
  · have hw : IsVote m (p :: (List.range m).erase p) :=
      (List.perm_cons_erase (List.mem_range.2 hp)).symm
    exact ⟨⟨fun v hv => by simp at hv, hp⟩, _, _, hw, hw, isCopelandWinner_two α⟩
  · exact fullCheck_sound α h

/-! ### Completeness -/

/-- The inverses of the votes `E`. -/
private def invsOf (m : ℕ) (E : List (List ℕ)) : List (List ℕ) :=
  E.map fun v => (List.range m).map fun c => v.idxOf c

/-- The mask of the voters that prefer `a` to `b`. -/
private def maskOf (Inv : List (List ℕ)) (a b : ℕ) : List Bool :=
  Inv.map fun inv => decide (inv.getD a 0 < inv.getD b 0)

/-- The table of pairwise counts. -/
private def tableOf (m : ℕ) (Inv : List (List ℕ)) : List (List (ℕ × List Bool)) :=
  (List.range m).map fun a => (List.range m).map fun b =>
    ((maskOf Inv a b).count true, maskOf Inv a b)

/-- The score table. -/
private def rowsOf (k k₁ k₂ m p : ℕ) (CM : List (List (ℕ × List Bool))) : List Row :=
  let wm := fun a => (List.range m).map fun b => decide (b ≠ a ∧ (cell CM b a).1 < (cell CM a b).1)
  let tm := fun a => (List.range m).map fun b => decide (b ≠ a ∧ (cell CM a b).1 = (cell CM b a).1)
  (List.range m).map fun a =>
    ((wm a).count true, (tm a).count true,
      k * (wm a).count true + k₁ * (tm a).count true + k₂ * (tm p).count true,
      k * (wm p).count true + k₁ * (tm p).count true + k₂ * (tm a).count true, wm a, tm a)

/-- The certificate of two manipulative votes. -/
private def certOf (k k₁ k₂ : ℕ) (i : BordaManipulationInstance) (w₁ w₂ : List ℕ) : Certificate :=
  ([w₁, w₂], List.range i.1, invsOf i.1 (i.2.1 ++ [w₁, w₂]),
    tableOf i.1 (invsOf i.1 (i.2.1 ++ [w₁, w₂])),
    rowsOf k k₁ k₂ i.1 i.2.2 (tableOf i.1 (invsOf i.1 (i.2.1 ++ [w₁, w₂]))))

private theorem cell_tableOf {m : ℕ} {Inv : List (List ℕ)} {a b : ℕ} (ha : a < m) (hb : b < m) :
    cell (tableOf m Inv) a b = ((maskOf Inv a b).count true, maskOf Inv a b) := by
  simp [cell, tableOf, List.getD_eq_getElem?_getD, ha, hb]

private theorem rowAt_rowsOf {k k₁ k₂ m p : ℕ} {CM : List (List (ℕ × List Bool))} {a : ℕ}
    (ha : a < m) :
    rowAt (rowsOf k k₁ k₂ m p CM) a =
      (((List.range m).map fun b => decide (b ≠ a ∧ (cell CM b a).1 < (cell CM a b).1)).count true,
        ((List.range m).map fun b => decide (b ≠ a ∧ (cell CM a b).1 = (cell CM b a).1)).count true,
        k * ((List.range m).map fun b =>
            decide (b ≠ a ∧ (cell CM b a).1 < (cell CM a b).1)).count true +
          k₁ * ((List.range m).map fun b =>
            decide (b ≠ a ∧ (cell CM a b).1 = (cell CM b a).1)).count true +
          k₂ * ((List.range m).map fun b =>
            decide (b ≠ p ∧ (cell CM p b).1 = (cell CM b p).1)).count true,
        k * ((List.range m).map fun b =>
            decide (b ≠ p ∧ (cell CM b p).1 < (cell CM p b).1)).count true +
          k₁ * ((List.range m).map fun b =>
            decide (b ≠ p ∧ (cell CM p b).1 = (cell CM b p).1)).count true +
          k₂ * ((List.range m).map fun b =>
            decide (b ≠ a ∧ (cell CM a b).1 = (cell CM b a).1)).count true,
        (List.range m).map fun b => decide (b ≠ a ∧ (cell CM b a).1 < (cell CM a b).1),
        (List.range m).map fun b => decide (b ≠ a ∧ (cell CM a b).1 = (cell CM b a).1)) := by
  simp [rowAt, rowsOf, List.getD_eq_getElem?_getD, ha]

private theorem zip_map_all {β : Type} (f : ℕ → β) (Q : β → ℕ → Bool) (h : ∀ x, Q (f x) x = true)
    (U : List ℕ) : ((U.map f).zip U).all (fun e => Q e.1 e.2) = true := by
  induction U with
  | nil => rfl
  | cons x U ih => simp [h x, ih]

private theorem zip_map_left_all {β : Type} (f : List ℕ → β) (Q : β → List ℕ → Bool)
    (E : List (List ℕ)) (h : ∀ x ∈ E, Q (f x) x = true) :
    ((E.map f).zip E).all (fun e => Q e.1 e.2) = true := by
  induction E with
  | nil => rfl
  | cons x E ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨h x (by simp), ih fun y hy => h y (by simp [hy])⟩

private theorem invOk_invsOf {m : ℕ} {v : List ℕ} (hv : IsVote m v) :
    invOk (List.range m) ((List.range m).map fun c => v.idxOf c) v = true := by
  simp only [invOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro c hc
  have hcm := List.mem_range.1 hc
  have hcv : c ∈ v := hv.mem_iff.2 hc
  have hg : ((List.range m).map fun c => v.idxOf c).getD c 0 = v.idxOf c := by
    simp [List.getD_eq_getElem?_getD, hcm]
  rw [hg]
  have hlt := List.idxOf_lt_length_of_mem hcv
  exact ⟨hlt, by rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]⟩

/-- **Completeness of the full check.** Two manipulative votes that make `p` a Copeland^α winner
of a well-formed instance pass the certificate built from them. -/
private theorem fullCheck_complete (α : ℚ) {i : BordaManipulationInstance} (hw : WellFormed i)
    {w₁ w₂ : List ℕ} (h₁ : IsVote i.1 w₁) (h₂ : IsVote i.1 w₂)
    (hwin : IsCopelandWinner α i.1 (i.2.1 ++ [w₁, w₂]) i.2.2) :
    fullCheck α.den α.num.toNat (-α.num).toNat i
      (certOf α.den α.num.toNat (-α.num).toNat i w₁ w₂) = true := by
  classical
  obtain ⟨m, V, p⟩ := i
  obtain ⟨hV, hp⟩ := hw
  simp only at h₁ h₂ hV hp hwin
  set E := V ++ [w₁, w₂] with hE
  have hvote : ∀ v ∈ E, IsVote m v := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact hV v hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact h₁
      · exact h₂
  set Inv := invsOf m E with hInv
  set CM := tableOf m Inv with hCM
  set Rows := rowsOf α.den α.num.toNat (-α.num).toNat m p CM with hRows
  have hU : (List.range m).Perm (List.range m) := List.Perm.refl _
  have hlen : Inv.length = E.length := by simp [hInv, invsOf]
  have hinv : ∀ e ∈ Inv.zip E, invOk (List.range m) e.1 e.2 = true := by
    rw [← List.all_eq_true]
    exact zip_map_left_all _ (fun inv v => invOk (List.range m) inv v) E
      fun v hv => invOk_invsOf (hvote v hv)
  have hpair : ∀ a ∈ List.range m, ∀ b ∈ List.range m, pairOk CM Inv a b = true := by
    intro a ha b hb
    rw [pairOk, hCM, cell_tableOf (List.mem_range.1 ha) (List.mem_range.1 hb)]
    simp only [bitsOk, maskOf, List.length_map, decide_true, Bool.true_and, Bool.and_true]
    exact zip_map_left_all _ (fun bit inv => bit == decide (inv.getD a 0 < inv.getD b 0)) Inv
      fun _ _ => by simp
  have hN : ∀ a b : Fin m, (cell CM a b).1 = (supporters (profile m E) a b).card :=
    fun a b => count_eq_card_supporters hU (fun v hv => (hvote v hv).nodup_iff.2 List.nodup_range)
      hlen hinv (hpair a (List.mem_range.2 a.2) b (List.mem_range.2 b.2))
  -- The rows count wins and ties.
  have hparts : ∀ a < m, winOk CM (List.range m) a (rowAt Rows a).2.2.2.2.1 = true ∧
      tieOk CM (List.range m) a (rowAt Rows a).2.2.2.2.2 = true ∧
      (rowAt Rows a).2.2.2.2.1.count true = (rowAt Rows a).1 ∧
      (rowAt Rows a).2.2.2.2.2.count true = (rowAt Rows a).2.1 := by
    intro a ha
    rw [hRows, rowAt_rowsOf ha]
    simp only [winOk, tieOk, List.length_map, decide_true, Bool.true_and, and_true]
    exact ⟨zip_map_all _ (fun bit b => bit == decide (b ≠ a ∧ (cell CM b a).1 < (cell CM a b).1))
      (fun _ => by simp) _,
      zip_map_all _ (fun bit b => bit == decide (b ≠ a ∧ (cell CM a b).1 = (cell CM b a).1))
      (fun _ => by simp) _⟩
  have hscore : ∀ a : Fin m, copelandScore α (profile m E) a =
      (rowAt Rows a).1 + α * (rowAt Rows a).2.1 := fun a =>
    score_eq α hU hN (hparts a a.2).1 (hparts a a.2).2.1 (hparts a a.2).2.2.1 (hparts a a.2).2.2.2
  simp only [fullCheck, certOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hp, rfl⟩, fun v hv => permOk_of_perm (hvote v hv)⟩, permOk_of_perm hU⟩,
    decide_eq_true hlen⟩, hinv⟩, hpair⟩, fun a ha => ?_⟩
  have ham := List.mem_range.1 ha
  obtain ⟨hw', ht', hcw, hct⟩ := hparts a ham
  have hle := hwin ⟨p, hp⟩ ⟨a, ham⟩ rfl
  rw [hscore, hscore, score_le_iff] at hle
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨hw', ht'⟩, hcw⟩, hct⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [rowAt_rowsOf ham, rowAt_rowsOf hp]
  · rw [rowAt_rowsOf ham, rowAt_rowsOf hp]
  · have e1 : (rowAt Rows a).2.2.1 = α.den * (rowAt Rows a).1 + α.num.toNat * (rowAt Rows a).2.1 +
        (-α.num).toNat * (rowAt Rows p).2.1 := by
      rw [hRows, rowAt_rowsOf ham, rowAt_rowsOf hp]
    have e2 : (rowAt Rows a).2.2.2.1 = α.den * (rowAt Rows p).1 +
        α.num.toNat * (rowAt Rows p).2.1 + (-α.num).toNat * (rowAt Rows a).2.1 := by
      rw [hRows, rowAt_rowsOf ham, rowAt_rowsOf hp]
    change (rowAt Rows a).2.2.1 ≤ (rowAt Rows a).2.2.2.1
    rw [e1, e2]
    exact hle

/-! ### Raw frames -/

-- A decoded list is the concatenation of the frames of raw payloads, one per element, each
-- decoding to its element (adapted from the private `blocks_of_decode` of `FrameLoop`).
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_frames {α : Type} [BitstringEncoding α] {ps : List (List Bool)} {as : List α}
    (h : List.Forall₂ (fun p a => bitDecode p = some a) ps as) :
    bitDecode (α := List α) (ps.map delimit).flatten = some as := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
  rw [undelimitBlocks_flatten_delimit]
  exact List.mapM_eq_some_iff_forall₂.2 h

-- Two decoded lists, written one after the other, decode to their concatenation.
private theorem decode_append {α : Type} [BitstringEncoding α] {r s : List Bool} {as bs : List α}
    (hr : bitDecode r = some as) (hs : bitDecode s = some bs) :
    bitDecode (α := List α) (r ++ s) = some (as ++ bs) := by
  obtain ⟨ps, rfl, hp⟩ := list_parts hr
  obtain ⟨qs, rfl, hq⟩ := list_parts hs
  rw [← List.flatten_append, ← List.map_append]
  exact decode_frames (List.rel_append hp hq)

-- Beyond the decoded entries, `frameAt` reads the empty payload.
private theorem frameAt_eq_nil {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  simp only [frameAt, undelimitBlocks_flatten_delimit]
  exact List.getD_eq_default _ _ (hf.length_eq ▸ hj)

-- `frameAt` reads an entry of a decoded list, or a default that the empty payload decodes to.
private theorem frameAt_decode_getD {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode x = some as) {d : α} (hd : bitDecode (α := α) [] = some d) (j : List Bool) :
    bitDecode (α := α) (frameAt j x) = some (as.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  · rw [frameAt_eq_nil h (by omega), List.getD_eq_default _ _ (by omega)]
    exact hd

private theorem decode_nil_nat : bitDecode (α := ℕ) [] = some 0 := rfl

private theorem decode_nil_list {α : Type} [BitstringEncoding α] :
    bitDecode (α := List α) [] = some [] :=
  rfl

private theorem natAt {x : List Bool} {ns : List ℕ} (h : bitDecode x = some ns) (j : List Bool) :
    decodeNat (frameAt j x) = ns.getD (decodeNat j) 0 :=
  Option.some.inj (frameAt_decode_getD h decode_nil_nat j)

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

/-! ### Canonical codes and distinctness -/

-- `natStep`, `natFinish`, `scan_natStep_aux` and `scan_natStep` are copies of the private
-- `natStep`, `natFinish`, `scan_nat_aux` and `scan_nat` of `KAnonymityMemNP`: the scan copies a
-- payload and appends `true` when its last bit is `false`, which is `normalizeNat`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_natStep_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_natStep (p : List Bool) :
    scan natStep natFinish none p = FramedCNF.normalizeNat p := by
  rw [scan_natStep_aux, FramedCNF.normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

/-- The frames of the canonical codes of a list of natural numbers, read on its raw code. -/
private def normNats : List Bool → List Bool := frameMap natStep natFinish none

private theorem normNats_eq {r : List Bool} {ns : List ℕ} (h : bitDecode r = some ns) :
    normNats r = bitEncode ns := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  clear h
  rw [normNats, frameMap_frames]
  change _ = ((ns.map bitEncode).map delimit).flatten
  congr 1
  induction hf with
  | nil => rfl
  | cons hp _ ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih, scan_natStep,
      FramedCNF.normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hp]
    rfl

/-- Distinct numbers: the multiplicity check with the bound two on the canonical codes. -/
private theorem countCheck_nats {r : List Bool} {ns : List ℕ} (h : bitDecode r = some ns) :
    FrameCount.countCheck false (normNats r) [true, true] = decide ns.Nodup := by
  have hinj : Function.Injective (bitEncode (α := ℕ)) :=
    (BitstringEncoding.toEncoding (α := ℕ)).encode_injective
  rw [normNats_eq h]
  change FrameCount.countCheck false ((ns.map bitEncode).map delimit).flatten _ = _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj,
    List.length_cons, List.length_nil]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  refine ⟨fun h b => ?_, fun h b _ => ?_⟩
  · by_cases hb : b ∈ ns
    · have := h b hb
      simp only [beq_iff_eq, decide_eq_false_iff_not, not_le] at this
      omega
    · simp [List.count_eq_zero_of_not_mem hb]
  · have := h b
    simp only [beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

/-! ### Counts and sums by the SUBSET-SUM verifier -/

/-- A frame `δ(1)` for every frame of the input. -/
private def onesOf : List Bool → List Bool :=
  frameMap (fun (_ : Unit) (_ : Bool) => ((), [])) (fun _ => [true]) ()

/-- The number of `true` entries of the mask `maskR` (frames of one bit each) is `N`: the
SUBSET-SUM verifier on the ones selected by the mask, with target `N`. -/
private def cntRaw (N maskR : List Bool) : Bool :=
  Karp.SSVerify.ssCheck (delimit (FramedCNF.normalizeNat N) ++ onesOf maskR) (unframeBits maskR)

-- Removing one level of frames from a sequence of frames concatenates their payloads (as the
-- private `unframeBits_frames` of `KAnonymityMemNP`).
private theorem unframeBits_frames (ps : List (List Bool)) :
    unframeBits (ps.map delimit).flatten = ps.flatten := by
  induction ps with
  | nil => simp [unframeBits]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

private theorem sum_pick_ones : ∀ (w : List Bool),
    (Karp.SSVerify.pick (List.replicate w.length 1) w).sum = w.count true
  | [] => rfl
  | b :: w => by
    cases b <;> simp [Karp.SSVerify.pick, List.replicate_succ, sum_pick_ones w, Nat.add_comm]

private theorem cntRaw_eq {N maskR : List Bool} {mask : List Bool}
    (h : bitDecode maskR = some mask) :
    cntRaw N maskR = decide (mask.count true = decodeNat N) := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  have hps : ps = mask.map fun b => [b] := by
    clear h
    induction hf with
    | nil => rfl
    | cons hp _ ih => rw [ih, List.map_cons, bool_eq_of_decode hp]
  subst hps
  clear hf h
  have hones : onesOf ((mask.map fun b => [b]).map delimit).flatten =
      ((List.replicate mask.length 1).map fun a => delimit (encodeNat a)).flatten := by
    rw [onesOf, frameMap_frames, List.map_map]
    congr 1
    induction mask with
    | nil => rfl
    | cons b mask ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, Function.comp_apply]
      rw [← ih]
      rfl
  have hu : unframeBits ((mask.map fun b => [b]).map delimit).flatten = mask := by
    rw [unframeBits_frames]
    clear hones
    induction mask with
    | nil => rfl
    | cons b mask ih =>
      rw [List.map_cons, List.flatten_cons, ih]
      rfl
  have he : delimit (FramedCNF.normalizeNat N) ++
      onesOf ((mask.map fun b => [b]).map delimit).flatten =
        Karp.encodeSS (List.replicate mask.length 1) (decodeNat N) := by
    rw [hones, FramedCNF.normalizeNat_eq_encode_decode, Karp.encodeSS, List.flatMap_def]
  rw [cntRaw, he, hu, Bool.eq_iff_iff, Karp.SSVerify.ssCheck_encode, sum_pick_ones,
    decide_eq_true_iff]

/-- `k` copies of `s`. -/
private def repR : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, s => s ++ repR k s

/-- `k W + k₁ T + k₂ T' = t`: the SUBSET-SUM verifier on `k` copies of `W`, `k₁` copies of `T`
and `k₂` copies of `T'` with the full mask and target `t`. -/
private def sumRaw (k k₁ k₂ : ℕ) (t W T T' : List Bool) : Bool :=
  Karp.SSVerify.ssCheck (delimit (FramedCNF.normalizeNat t) ++
      repR k (delimit (FramedCNF.normalizeNat W)) ++ repR k₁ (delimit (FramedCNF.normalizeNat T)) ++
      repR k₂ (delimit (FramedCNF.normalizeNat T'))) (List.replicate (k + k₁ + k₂) true)

private theorem repR_eq (k : ℕ) (n : ℕ) :
    repR k (delimit (encodeNat n)) =
      (List.replicate k n).flatMap fun a => delimit (encodeNat a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repR, ih, List.replicate_succ, List.flatMap_cons]

private theorem sumRaw_eq (k k₁ k₂ : ℕ) (t W T T' : List Bool) :
    sumRaw k k₁ k₂ t W T T' =
      decide (k * decodeNat W + k₁ * decodeNat T + k₂ * decodeNat T' = decodeNat t) := by
  have he : delimit (FramedCNF.normalizeNat t) ++ repR k (delimit (FramedCNF.normalizeNat W)) ++
      repR k₁ (delimit (FramedCNF.normalizeNat T)) ++
        repR k₂ (delimit (FramedCNF.normalizeNat T')) =
        Karp.encodeSS (List.replicate k (decodeNat W) ++ List.replicate k₁ (decodeNat T) ++
          List.replicate k₂ (decodeNat T')) (decodeNat t) := by
    simp only [FramedCNF.normalizeNat_eq_encode_decode, repR_eq, Karp.encodeSS,
      List.flatMap_append, List.append_assoc]
  rw [sumRaw, he, Bool.eq_iff_iff, Karp.SSVerify.ssCheck_encode,
    SSVerifierSum.pick_all _ _ (by simp; omega), decide_eq_true_iff]
  simp [List.sum_replicate, Nat.add_assoc]

/-! ### The check on raw bit strings -/

private theorem isEmpty_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode x = some as) : x.isEmpty = as.isEmpty := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  cases hf with
  | nil => rfl
  | cons _ _ =>
    simp only [List.map_cons, List.flatten_cons, List.isEmpty_cons]
    cases h' : delimit _ with
    | nil => simpa [length_delimit] using congrArg List.length h'
    | cons _ _ => rfl

/-- A vote `v` over the candidates below `M`, read on `delimit M ++ v`. -/
private def permOkRaw (M v : List Bool) : Bool :=
  FrameCount.countCheck false (normNats v) [true, true] && frameCountEq M v &&
    allF (fun M e => decide (decodeNat e < decodeNat M)) M v

private theorem permOkRaw_eq (M : List Bool) {v : List Bool} {vs : List ℕ}
    (h : bitDecode v = some vs) :
    permOkRaw M v = permOk (decodeNat M) vs := by
  rw [permOkRaw, permOk, countCheck_nats h, frameCountEq_decode h,
    allF_decode h fun e n he => by rw [decodeNat_eq_of_decode he]]

/-- A candidate `c` located by the inverse `inv` in the vote `v`, read on
`delimit (delimit inv ++ v) ++ c`. -/
private def invCRaw (ctx c : List Bool) : Bool :=
  frameLt (frameAt c (firstFrame ctx)) (afterFrame ctx) &&
    decide (decodeNat (frameAt (frameAt c (firstFrame ctx)) (afterFrame ctx)) = decodeNat c)

/-- `invOk`, read on the raw list `U`, inverse `inv` and vote `v`. -/
private def invOkRaw (U inv v : List Bool) : Bool := allF invCRaw (delimit inv ++ v) U

private theorem invOkRaw_eq {U inv v : List Bool} {Us invs vs : List ℕ} (hU : bitDecode U = some Us)
    (hi : bitDecode inv = some invs) (hv : bitDecode v = some vs) :
    invOkRaw U inv v = invOk Us invs vs := by
  rw [invOkRaw, invOk, allF_decode hU]
  intro c n hc
  rw [invCRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hv, natAt hv, natAt hi,
    decodeNat_eq_of_decode hc]

-- The fields of a cell of the raw pairwise table.
private theorem cell_raw {Cr : List Bool} {CM : List (List (ℕ × List Bool))}
    (h : bitDecode Cr = some CM)
    (a b : List Bool) :
    decodeNat (firstFrame (frameAt b (frameAt a Cr))) = (cell CM (decodeNat a) (decodeNat b)).1 ∧
      bitDecode (α := List Bool) (afterFrame (frameAt b (frameAt a Cr))) =
        some (cell CM (decodeNat a) (decodeNat b)).2 := by
  have hrow := frameAt_decode_getD h decode_nil_list a
  rw [cell]
  by_cases hb : decodeNat b < (CM.getD (decodeNat a) []).length
  · rw [List.getD_eq_getElem _ _ hb]
    have hc := frameAt_decode hrow hb
    generalize (CM.getD (decodeNat a) [])[decodeNat b] = e at hc
    obtain ⟨hN, hm⟩ := decode_pair_fields hc
    exact ⟨decodeNat_eq_of_decode hN, hm⟩
  · rw [frameAt_eq_nil hrow (by omega), List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl⟩

/-- One bit of the mask of `(a, b)`, against the inverse `inv` of a vote, read on
`delimit (delimit a ++ b) ++ ...`. -/
private def bitRaw (ctx bit inv : List Bool) : Bool :=
  bit.headD false == decide (decodeNat (frameAt (firstFrame ctx) inv) <
    decodeNat (frameAt (afterFrame ctx) inv))

/-- The cell of `(a, b)`, read on `delimit (delimit a ++ delimit Inv ++ CM) ++ b`. -/
private def pairRaw (ctx b : List Bool) : Bool :=
  all2 bitRaw (delimit (firstFrame ctx) ++ b)
      (afterFrame (frameAt b (frameAt (firstFrame ctx) (afterFrame (afterFrame ctx)))))
      (firstFrame (afterFrame ctx)) &&
    cntRaw (firstFrame (frameAt b (frameAt (firstFrame ctx) (afterFrame (afterFrame ctx)))))
      (afterFrame (frameAt b (frameAt (firstFrame ctx) (afterFrame (afterFrame ctx)))))

/-- The cells of the row `a`, read on `delimit (delimit U ++ delimit Inv ++ CM) ++ a`. -/
private def pairsRaw (ctx a : List Bool) : Bool :=
  allF pairRaw (delimit a ++ (delimit (firstFrame (afterFrame ctx)) ++ afterFrame (afterFrame ctx)))
    (firstFrame ctx)

private theorem pairRaw_eq {Ir Cr a b : List Bool} {Inv : List (List ℕ)}
    {CM : List (List (ℕ × List Bool))} (hI : bitDecode Ir = some Inv)
    (hC : bitDecode Cr = some CM) :
    pairRaw (delimit a ++ (delimit Ir ++ Cr)) b = pairOk CM Inv (decodeNat a) (decodeNat b) := by
  obtain ⟨hN, hm⟩ := cell_raw hC a b
  simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, pairOk, bitsOk, cntRaw_eq hm, hN]
  congr 1
  rw [all2_decode (Q := fun bb (invs : List ℕ) =>
    bb == decide (invs.getD (decodeNat a) 0 < invs.getD (decodeNat b) 0)) hm hI]
  intro bit inv bb invs hb hinv
  rw [bitRaw, firstFrame_delimit, afterFrame_delimit, natAt hinv, natAt hinv,
    bool_eq_of_decode hb, List.headD_cons]

private theorem pairsRaw_eq {Ur Ir Cr a : List Bool} {U : List ℕ} {Inv : List (List ℕ)}
    {CM : List (List (ℕ × List Bool))} (hU : bitDecode Ur = some U)
    (hI : bitDecode Ir = some Inv) (hC : bitDecode Cr = some CM) :
    pairsRaw (delimit Ur ++ (delimit Ir ++ Cr)) a =
      U.all fun b => pairOk CM Inv (decodeNat a) b := by
  rw [pairsRaw, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit, afterFrame_delimit,
    allF_decode hU]
  intro b n hb
  rw [pairRaw_eq hI hC, decodeNat_eq_of_decode hb]

/-- The fields of a raw row: wins, ties, the two comparison sides, the win mask and the tie mask. -/
private def rW (r : List Bool) : List Bool := firstFrame r
private def rT (r : List Bool) : List Bool := firstFrame (afterFrame r)
private def rL (r : List Bool) : List Bool := firstFrame (afterFrame (afterFrame r))
private def rR (r : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame r)))
private def rWM (r : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame r))))
private def rTM (r : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame r))))

private theorem row_raw {Rr : List Bool} {Rows : List Row} (h : bitDecode Rr = some Rows)
    (a : List Bool) :
    decodeNat (rW (frameAt a Rr)) = (rowAt Rows (decodeNat a)).1 ∧
      decodeNat (rT (frameAt a Rr)) = (rowAt Rows (decodeNat a)).2.1 ∧
      decodeNat (rL (frameAt a Rr)) = (rowAt Rows (decodeNat a)).2.2.1 ∧
      decodeNat (rR (frameAt a Rr)) = (rowAt Rows (decodeNat a)).2.2.2.1 ∧
      bitDecode (α := List Bool) (rWM (frameAt a Rr)) =
        some (rowAt Rows (decodeNat a)).2.2.2.2.1 ∧
      bitDecode (α := List Bool) (rTM (frameAt a Rr)) =
        some (rowAt Rows (decodeNat a)).2.2.2.2.2 := by
  rw [rowAt]
  by_cases ha : decodeNat a < Rows.length
  · rw [List.getD_eq_getElem _ _ ha]
    have hr := frameAt_decode h ha
    generalize Rows[decodeNat a] = r at hr
    obtain ⟨W, T, L, R, wm, tm⟩ := r
    obtain ⟨hW, h1⟩ := decode_pair_fields hr
    obtain ⟨hT, h2⟩ := decode_pair_fields h1
    obtain ⟨hL, h3⟩ := decode_pair_fields h2
    obtain ⟨hR, h4⟩ := decode_pair_fields h3
    obtain ⟨hwm, htm⟩ := decode_pair_fields h4
    exact ⟨decodeNat_eq_of_decode hW, decodeNat_eq_of_decode hT, decodeNat_eq_of_decode hL,
      decodeNat_eq_of_decode hR, hwm, htm⟩
  · rw [frameAt_eq_nil h (by omega), List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The raw count of the cell `(x, y)` in the raw pairwise table `Cr`. -/
private def cellNR (Cr x y : List Bool) : List Bool := firstFrame (frameAt y (frameAt x Cr))

/-- The count of the cell `(x, y)` in the raw pairwise table `Cr`. -/
private def cntR (Cr x y : List Bool) : ℕ := decodeNat (cellNR Cr x y)

/-- One bit of the win mask of `a`, at candidate `b`, read on `delimit (delimit a ++ CM) ++ ...`. -/
private def winBitRaw (ctx bit b : List Bool) : Bool :=
  bit.headD false == (!decide (decodeNat b = decodeNat (firstFrame ctx)) &&
    decide (cntR (afterFrame ctx) b (firstFrame ctx) < cntR (afterFrame ctx) (firstFrame ctx) b))

/-- One bit of the tie mask of `a`, at candidate `b`. -/
private def tieBitRaw (ctx bit b : List Bool) : Bool :=
  bit.headD false == (!decide (decodeNat b = decodeNat (firstFrame ctx)) &&
    decide (cntR (afterFrame ctx) (firstFrame ctx) b = cntR (afterFrame ctx) b (firstFrame ctx)))

/-- The row of `a`, read on `delimit (delimit U ++ delimit CM ++ delimit Rows ++ p) ++ a`. -/
private def rowRaw (k k₁ k₂ : ℕ) (ctx a : List Bool) : Bool :=
  all2 winBitRaw (delimit a ++ firstFrame (afterFrame ctx))
      (rWM (frameAt a (firstFrame (afterFrame (afterFrame ctx))))) (firstFrame ctx) &&
    all2 tieBitRaw (delimit a ++ firstFrame (afterFrame ctx))
      (rTM (frameAt a (firstFrame (afterFrame (afterFrame ctx))))) (firstFrame ctx) &&
    cntRaw (rW (frameAt a (firstFrame (afterFrame (afterFrame ctx)))))
      (rWM (frameAt a (firstFrame (afterFrame (afterFrame ctx))))) &&
    cntRaw (rT (frameAt a (firstFrame (afterFrame (afterFrame ctx)))))
      (rTM (frameAt a (firstFrame (afterFrame (afterFrame ctx))))) &&
    sumRaw k k₁ k₂ (rL (frameAt a (firstFrame (afterFrame (afterFrame ctx)))))
      (rW (frameAt a (firstFrame (afterFrame (afterFrame ctx)))))
      (rT (frameAt a (firstFrame (afterFrame (afterFrame ctx)))))
      (rT (frameAt (afterFrame (afterFrame (afterFrame ctx)))
        (firstFrame (afterFrame (afterFrame ctx))))) &&
    sumRaw k k₁ k₂ (rR (frameAt a (firstFrame (afterFrame (afterFrame ctx)))))
      (rW (frameAt (afterFrame (afterFrame (afterFrame ctx)))
        (firstFrame (afterFrame (afterFrame ctx)))))
      (rT (frameAt (afterFrame (afterFrame (afterFrame ctx)))
        (firstFrame (afterFrame (afterFrame ctx)))))
      (rT (frameAt a (firstFrame (afterFrame (afterFrame ctx))))) &&
    !decide (decodeNat (rR (frameAt a (firstFrame (afterFrame (afterFrame ctx))))) <
      decodeNat (rL (frameAt a (firstFrame (afterFrame (afterFrame ctx))))))

private theorem rowRaw_eq (k k₁ k₂ : ℕ) {Ur Cr Rr P a : List Bool} {U : List ℕ}
    {CM : List (List (ℕ × List Bool))} {Rows : List Row} (hU : bitDecode Ur = some U)
    (hC : bitDecode Cr = some CM) (hR : bitDecode Rr = some Rows) :
    rowRaw k k₁ k₂ (delimit Ur ++ (delimit Cr ++ (delimit Rr ++ P))) a =
      rowOk k k₁ k₂ CM U Rows (decodeNat P) (decodeNat a) := by
  obtain ⟨hW, hT, hL, hRR, hwm, htm⟩ := row_raw hR a
  obtain ⟨hWp, hTp, -, -, -, -⟩ := row_raw hR P
  have hcnt : ∀ x y, cntR Cr x y = (cell CM (decodeNat x) (decodeNat y)).1 :=
    fun x y => (cell_raw hC x y).1
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, rowOk, winOk, tieOk,
    cntRaw_eq hwm, cntRaw_eq htm, sumRaw_eq, hW, hT, hL, hRR, hWp, hTp]
  rw [all2_decode (Q := fun bb (b : ℕ) =>
      bb == decide (b ≠ decodeNat a ∧ (cell CM b (decodeNat a)).1 < (cell CM (decodeNat a) b).1))
      hwm hU (fun bit b bb n hb hn => by
        rw [winBitRaw, firstFrame_delimit, afterFrame_delimit, hcnt, hcnt,
          decodeNat_eq_of_decode hn, bool_eq_of_decode hb, List.headD_cons]
        simp only [ne_eq, Bool.decide_and, decide_not]),
    all2_decode (Q := fun bb (b : ℕ) =>
      bb == decide (b ≠ decodeNat a ∧ (cell CM (decodeNat a) b).1 = (cell CM b (decodeNat a)).1))
      htm hU (fun bit b bb n hb hn => by
        rw [tieBitRaw, firstFrame_delimit, afterFrame_delimit, hcnt, hcnt,
          decodeNat_eq_of_decode hn, bool_eq_of_decode hb, List.headD_cons]
        simp only [ne_eq, Bool.decide_and, decide_not])]
  congr 1
  rw [Bool.eq_iff_iff]
  simp

/-- The check on a raw instance `x = delimit M ++ delimit V ++ p` and a raw certificate
`w = delimit W ++ delimit U ++ delimit Inv ++ delimit CM ++ Rows`. -/
private def checkRaw (k k₁ k₂ : ℕ) (x w : List Bool) : Bool :=
  ((firstFrame (afterFrame x)).isEmpty &&
      decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (firstFrame x))) ||
    (decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (firstFrame x)) &&
      frameCountEq (encodeNat 2) (firstFrame w) &&
      allF permOkRaw (firstFrame x) (firstFrame (afterFrame x) ++ firstFrame w) &&
      permOkRaw (firstFrame x) (firstFrame (afterFrame w)) &&
      all2 invOkRaw (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
        (firstFrame (afterFrame x) ++ firstFrame w) &&
      allF pairsRaw (delimit (firstFrame (afterFrame w)) ++
        (delimit (firstFrame (afterFrame (afterFrame w))) ++
          firstFrame (afterFrame (afterFrame (afterFrame w)))))
        (firstFrame (afterFrame w)) &&
      allF (rowRaw k k₁ k₂) (delimit (firstFrame (afterFrame w)) ++
        (delimit (firstFrame (afterFrame (afterFrame (afterFrame w)))) ++
          (delimit (afterFrame (afterFrame (afterFrame (afterFrame w)))) ++
            afterFrame (afterFrame x))))
        (firstFrame (afterFrame w)))

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq (k k₁ k₂ : ℕ) {x w : List Bool} {i : BordaManipulationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw k k₁ k₂ x w = check k k₁ k₂ i c := by
  obtain ⟨m, V, p⟩ := i
  obtain ⟨W, U, Inv, CM, Rows⟩ := c
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hV, hP⟩ := decode_pair_fields hx₁
  obtain ⟨hW, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hU, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hI, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hC, hR⟩ := decode_pair_fields hw₃
  have hE := decode_append hV hW
  have eM := decodeNat_eq_of_decode hM
  have eP := decodeNat_eq_of_decode hP
  simp only [checkRaw, check, fullCheck, isEmpty_of_decode hV, eM, eP, frameCountEq_decode hW,
    decode_encodeNat, permOkRaw_eq _ hU]
  rw [allF_decode hE fun v vs hv => permOkRaw_eq _ hv,
    all2_decode hI hE fun inv v invs vs hi hv => invOkRaw_eq hU hi hv,
    allF_decode hU fun a n ha => by rw [pairsRaw_eq hU hI hC, decodeNat_eq_of_decode ha],
    allF_decode hU fun a n ha => by rw [rowRaw_eq k k₁ k₂ hU hC hR, eP, decodeNat_eq_of_decode ha],
    eM]
  simp only [Bool.and_assoc]

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (k k₁ k₂ : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BordaManipulationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw k k₁ k₂ q.1 q.2

private theorem verify_of_decode (k k₁ k₂ : ℕ) {x w : List Bool} {i : BordaManipulationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify k k₁ k₂ (x, w) = check k k₁ k₂ i c := by
  simp [verify, hx, hw, checkRaw_eq k k₁ k₂ hx hw]

private theorem verify_of_decode_none_left (k k₁ k₂ : ℕ) {x : List Bool}
    (hx : bitDecode (α := BordaManipulationInstance) x = none) (w : List Bool) :
    verify k k₁ k₂ (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right (k k₁ k₂ : ℕ) {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) :
    verify k k₁ k₂ (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCnt {N M : List Bool → List Bool} (hN : IsPolyTime N) (hM : IsPolyTime M) :
    IsPolyTime fun s => cntRaw (N s) (M s) := by
  have hn := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have ho : IsPolyTime onesOf := polyFrameMap _ _ _
  exact (polyPair (polyAppend ((hN.comp hn).comp polyDelimit) (hM.comp ho)) (hM.comp hu)).comp
    Karp.isPolyTime_ssCheck

private theorem polyRepR (k : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => repR k (f s) := by
  induction k with
  | zero => exact polyConst []
  | succ k ih => exact polyAppend hf ih

private theorem polySum (k k₁ k₂ : ℕ) {t W T T' : List Bool → List Bool} (ht : IsPolyTime t)
    (hW : IsPolyTime W) (hT : IsPolyTime T) (hT' : IsPolyTime T') :
    IsPolyTime fun s => sumRaw k k₁ k₂ (t s) (W s) (T s) (T' s) := by
  have hn := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hd : ∀ {f : List Bool → List Bool}, IsPolyTime f →
      IsPolyTime fun s => delimit (FramedCNF.normalizeNat (f s)) :=
    fun hf => (hf.comp hn).comp polyDelimit
  exact (polyPair (polyAppend (polyAppend (polyAppend (hd ht) (polyRepR k (hd hW)))
    (polyRepR k₁ (hd hT))) (polyRepR k₂ (hd hT')))
    (polyConst (List.replicate (k + k₁ + k₂) true))).comp
    Karp.isPolyTime_ssCheck

private theorem polyPermOkRaw {M v : List Bool → List Bool} (hM : IsPolyTime M)
    (hv : IsPolyTime v) :
    IsPolyTime fun s => permOkRaw (M s) (v s) := by
  have hc : IsPolyTime fun s => FrameCount.countCheck false (normNats (v s)) [true, true] :=
    (polyPair (hv.comp (polyFrameMap _ _ _)) (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and hc (polyFrameCountEq hM hv))
    (polyAllF (P := fun M e => decide (decodeNat e < decodeNat M))
      (polyNatLt polyAfterFrame polyFirstFrame) hM hv)

private theorem polyInvCRaw : IsPolyTime fun s => invCRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hj := polyFrameAt hA (hF.comp hF)
  exact combine Bool.and (polyFrameLt hj (hF.comp hA))
    (polyNatEq (polyFrameAt hj (hF.comp hA)) hA)

private theorem polyInvOkRaw :
    IsPolyTime fun s => invOkRaw (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyAllF polyInvCRaw (polyPack (hA.comp hF) (hA.comp hA)) hF

private theorem polyCellNR {Cr x y : List Bool → List Bool} (hC : IsPolyTime Cr) (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime fun s => cellNR (Cr s) (x s) (y s) :=
  (polyFrameAt hy (polyFrameAt hx hC)).comp polyFirstFrame

private theorem polyBitRaw : IsPolyTime fun s => bitRaw (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine (· == ·) (polyHead (hA.comp hF)) (polyNatLt (polyFrameAt (hF.comp hF)
    (hA.comp hA)) (polyFrameAt (hF.comp hA) (hA.comp hA)))

private theorem polyWinBitRaw :
    IsPolyTime fun s => winBitRaw (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hF.comp hF
  have hC := hF.comp hA
  have hb := hA.comp hA
  exact combine (· == ·) (polyHead (hA.comp hF)) (combine Bool.and (polyNotB (polyNatEq hb ha))
    (polyNatLt (polyCellNR hC hb ha) (polyCellNR hC ha hb)))

private theorem polyTieBitRaw :
    IsPolyTime fun s => tieBitRaw (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hF.comp hF
  have hC := hF.comp hA
  have hb := hA.comp hA
  exact combine (· == ·) (polyHead (hA.comp hF)) (combine Bool.and (polyNotB (polyNatEq hb ha))
    (polyNatEq (polyCellNR hC ha hb) (polyCellNR hC hb ha)))

private theorem polyPairRaw : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hF.comp hF
  have hI := (hF.comp hA).comp hF
  have hC := (hF.comp hA).comp hA
  have hcell := polyFrameAt hA (polyFrameAt ha hC)
  exact combine Bool.and (polyAll2 polyBitRaw (polyPack ha hA) (hcell.comp hA) hI)
    (polyCnt (hcell.comp hF) (hcell.comp hA))

private theorem polyPairsRaw : IsPolyTime fun s => pairsRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyAllF polyPairRaw (polyPack hA (polyPack ((hF.comp hA).comp hF)
    ((hF.comp hA).comp hA))) (hF.comp hF)

private theorem polyRowRaw (k k₁ k₂ : ℕ) :
    IsPolyTime fun s => rowRaw k k₁ k₂ (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hU := hF.comp hF
  have hC := (hF.comp hA).comp hF
  have hR := ((hF.comp hA).comp hA).comp hF
  have hP := ((hF.comp hA).comp hA).comp hA
  have hr := polyFrameAt hA hR
  have hrp := polyFrameAt hP hR
  have fW : ∀ {r : List Bool → List Bool}, IsPolyTime r → IsPolyTime fun s => rW (r s) :=
    fun h => h.comp hF
  have fT : ∀ {r : List Bool → List Bool}, IsPolyTime r → IsPolyTime fun s => rT (r s) :=
    fun h => (h.comp hA).comp hF
  have fL : ∀ {r : List Bool → List Bool}, IsPolyTime r → IsPolyTime fun s => rL (r s) :=
    fun h => ((h.comp hA).comp hA).comp hF
  have fR : ∀ {r : List Bool → List Bool}, IsPolyTime r → IsPolyTime fun s => rR (r s) :=
    fun h => (((h.comp hA).comp hA).comp hA).comp hF
  have fWM : ∀ {r : List Bool → List Bool}, IsPolyTime r → IsPolyTime fun s => rWM (r s) :=
    fun h => ((((h.comp hA).comp hA).comp hA).comp hA).comp hF
  have fTM : ∀ {r : List Bool → List Bool}, IsPolyTime r → IsPolyTime fun s => rTM (r s) :=
    fun h => ((((h.comp hA).comp hA).comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAll2 polyWinBitRaw (polyPack hA hC) (fWM hr) hU)
      (polyAll2 polyTieBitRaw (polyPack hA hC) (fTM hr) hU))
    (polyCnt (fW hr) (fWM hr))) (polyCnt (fT hr) (fTM hr)))
    (polySum k k₁ k₂ (fL hr) (fW hr) (fT hr) (fT hrp)))
    (polySum k k₁ k₂ (fR hr) (fW hrp) (fT hrp) (fT hr)))
    (polyNotB (polyNatLt (fR hr) (fL hr)))

private theorem polyCheckRaw (k k₁ k₂ : ℕ) {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw k k₁ k₂ (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hM := hX.comp hF
  have hV := (hX.comp hA).comp hF
  have hP := (hX.comp hA).comp hA
  have hWr := hW.comp hF
  have hU := (hW.comp hA).comp hF
  have hI := ((hW.comp hA).comp hA).comp hF
  have hC := (((hW.comp hA).comp hA).comp hA).comp hF
  have hR := (((hW.comp hA).comp hA).comp hA).comp hA
  have hE := polyAppend hV hWr
  have hlt := polyNatLt hP hM
  exact combine Bool.or (combine Bool.and (hV.comp polyIsEmpty) hlt)
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and hlt
        (polyFrameCountEq (polyConst (encodeNat 2)) hWr))
      (polyAllF (P := permOkRaw) (polyPermOkRaw hF hA) hM hE)) (polyPermOkRaw hM hU))
      (polyAll2 polyInvOkRaw hU hI hE))
      (polyAllF polyPairsRaw (polyPack hU (polyPack hI hC)) hU))
      (polyAllF (polyRowRaw k k₁ k₂) (polyPack hU (polyPack hC (polyPack hR hP))) hU))

private theorem polyVerify (k k₁ k₂ : ℕ) : IsPolyTime (verify k k₁ k₂) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable BordaManipulationInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
          (polyDecodable_prod (polyDecodable_list (polyDecodable_list
            (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_bool))))
            (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
              polyDecodable_nat (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
                polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
                  (polyDecodable_list polyDecodable_bool))))))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    (polyCheckRaw k k₁ k₂ hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) : (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (xs : List α) (B : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ B) : (bitEncode xs).length ≤ xs.length * (2 * B + 1) := by
  induction xs with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih fun y hy => h y (by simp [hy])
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_encode_nat_le {v B : ℕ} (h : v ≤ B) : (bitEncode v).length ≤ B :=
  (Karp.EmitSS.encodeNat_length_le v).trans h

/-- The size conditions on a certificate that bound its length. -/
private structure Small (n K : ℕ) (c : Certificate) : Prop where
  votes : c.1.length ≤ 2 ∧ ∀ w ∈ c.1, w.length ≤ n ∧ ∀ v ∈ w, v < n
  cands : c.2.1.length ≤ n ∧ ∀ v ∈ c.2.1, v < n
  invs : c.2.2.1.length ≤ n ∧ ∀ inv ∈ c.2.2.1, inv.length ≤ n ∧ ∀ v ∈ inv, v < n
  table : c.2.2.2.1.length ≤ n ∧ ∀ r ∈ c.2.2.2.1, r.length ≤ n ∧
    ∀ e ∈ r, e.1 ≤ n ∧ e.2.length ≤ n
  rows : c.2.2.2.2.length ≤ n ∧ ∀ r ∈ c.2.2.2.2, r.1 ≤ n ∧ r.2.1 ≤ n ∧ r.2.2.1 ≤ K * n ∧
    r.2.2.2.1 ≤ K * n ∧ r.2.2.2.2.1.length ≤ n ∧ r.2.2.2.2.2.length ≤ n

private theorem length_le_of_small {n K : ℕ} {c : Certificate} (h : Small n K c) :
    (bitEncode c).length ≤ (40 * K + 200) * (n + 1) ^ 3 := by
  obtain ⟨W, U, Inv, CM, Rows⟩ := c
  obtain ⟨⟨hW, hW'⟩, ⟨hU, hU'⟩, ⟨hI, hI'⟩, ⟨hC, hC'⟩, ⟨hR, hR'⟩⟩ := h
  simp only at hW hW' hU hU' hI hI' hC hC' hR hR'
  have eW := (length_encode_list_le W (n * (2 * n + 1)) fun w hw =>
    bounded_nat_list_encode_length_le w n (hW' w hw).1 (hW' w hw).2)
  have eU := bounded_nat_list_encode_length_le U n hU hU'
  have eI := (length_encode_list_le Inv (n * (2 * n + 1)) fun inv hi =>
    bounded_nat_list_encode_length_le inv n (hI' inv hi).1 (hI' inv hi).2)
  have eC := length_encode_list_le CM (n * (2 * (5 * n + 1) + 1)) fun r hr =>
    (length_encode_list_le r (5 * n + 1) fun e he => by
      rw [length_encode_pair, length_bitEncode_bits]
      have h1 := length_encode_nat_le ((hC' r hr).2 e he).1
      have h2 := ((hC' r hr).2 e he).2
      omega).trans (Nat.mul_le_mul_right _ (hC' r hr).1)
  have eR := length_encode_list_le Rows ((4 * K + 18) * (n + 1)) fun r hr => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR' r hr
    obtain ⟨W, T, L, R, wm, tm⟩ := r
    simp only at h1 h2 h3 h4 h5 h6
    simp only [length_encode_pair, length_bitEncode_bits]
    have := length_encode_nat_le h1
    have := length_encode_nat_le h2
    have := length_encode_nat_le h3
    have := length_encode_nat_le h4
    nlinarith
  simp only [length_encode_pair]
  have hW2 : W.length * (2 * (n * (2 * n + 1)) + 1) ≤ 2 * (2 * (n * (2 * n + 1)) + 1) :=
    Nat.mul_le_mul_right _ hW
  have hI2 : Inv.length * (2 * (n * (2 * n + 1)) + 1) ≤ n * (2 * (n * (2 * n + 1)) + 1) :=
    Nat.mul_le_mul_right _ hI
  have hC2 : CM.length * (2 * (n * (2 * (5 * n + 1) + 1)) + 1) ≤
      n * (2 * (n * (2 * (5 * n + 1) + 1)) + 1) := Nat.mul_le_mul_right _ hC
  have hR2 : Rows.length * (2 * ((4 * K + 18) * (n + 1)) + 1) ≤
      n * (2 * ((4 * K + 18) * (n + 1)) + 1) := Nat.mul_le_mul_right _ hR
  nlinarith

private theorem small_certOf (k k₁ k₂ : ℕ) {m n : ℕ} {V : List (List ℕ)} {p : ℕ} {w₁ w₂ : List ℕ}
    (hV : ∀ v ∈ V, IsVote m v) (h₁ : IsVote m w₁) (h₂ : IsVote m w₂) (hm : m ≤ n)
    (hn : V.length + 2 ≤ n) :
    Small n (k + k₁ + k₂) (certOf k k₁ k₂ (m, V, p) w₁ w₂) := by
  have hvote : ∀ v ∈ V ++ [w₁, w₂], IsVote m v := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact hV v hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact h₁
      · exact h₂
  have hlenv : ∀ v ∈ V ++ [w₁, w₂], v.length = m := fun v hv => by
    simpa using (hvote v hv).length_eq
  have hentry : ∀ v ∈ V ++ [w₁, w₂], ∀ e ∈ v, e < n := fun v hv e he =>
    (List.mem_range.1 ((hvote v hv).subset he)).trans_le hm
  have hInvLen : (invsOf m (V ++ [w₁, w₂])).length ≤ n := by simp [invsOf]; omega
  set Inv := invsOf m (V ++ [w₁, w₂])
  unfold certOf
  refine ⟨⟨by simp, fun w hw => ⟨(hlenv w (List.mem_append_right _ hw)).le.trans hm,
      hentry w (List.mem_append_right _ hw)⟩⟩,
    ⟨by simpa using hm, fun v hv => (List.mem_range.1 hv).trans_le hm⟩,
    ⟨hInvLen, fun inv hi => ?_⟩, ⟨by simpa [tableOf] using hm, fun r hr => ?_⟩,
    ⟨by simpa [rowsOf] using hm, fun r hr => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hi
    refine ⟨by simpa using hm, fun e he => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact (List.idxOf_lt_length_of_mem ((hvote v hv).mem_iff.2 hc)).trans_le
      ((hlenv v hv).le.trans hm)
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simpa using hm, fun e he => ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 he
    have hl : (maskOf Inv a b).length ≤ n := by simpa [maskOf] using hInvLen
    exact ⟨(List.count_le_length).trans hl, hl⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    have hw : ∀ (f : ℕ → Bool), ((List.range m).map f).count true ≤ n := fun f =>
      (List.count_le_length).trans (by simpa using hm)
    refine ⟨hw _, hw _, ?_, ?_, by simpa using hm, by simpa using hm⟩
    · set C := tableOf m Inv
      have h1 := hw fun b => decide (b ≠ a ∧ (cell C b a).1 < (cell C a b).1)
      have h2 := hw fun b => decide (b ≠ a ∧ (cell C a b).1 = (cell C b a).1)
      have h3 := hw fun b => decide (b ≠ p ∧ (cell C p b).1 = (cell C b p).1)
      simp only
      nlinarith
    · set C := tableOf m Inv
      have h1 := hw fun b => decide (b ≠ p ∧ (cell C b p).1 < (cell C p b).1)
      have h2 := hw fun b => decide (b ≠ p ∧ (cell C p b).1 = (cell C b p).1)
      have h3 := hw fun b => decide (b ≠ a ∧ (cell C a b).1 = (cell C b a).1)
      simp only
      nlinarith

-- The number of candidates and the number of votes of a decoded instance with a vote are at most
-- the length of the input.
private theorem le_length_of_decode {x : List Bool} {m p : ℕ} {V : List (List ℕ)}
    (hx : bitDecode x = some (m, V, p)) (hV : ∀ v ∈ V, IsVote m v) (hne : V ≠ []) :
    m ≤ x.length ∧ V.length ≤ x.length := by
  refine ⟨?_, decoded_middle_list_length_le hx⟩
  obtain ⟨Mp, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨Vp, Pp, rfl, hVp, -⟩ := decoded_pair_parts hr
  have hs := sum_le_of_decode (fun v : List ℕ => v.length)
    (fun b v hb => decoded_list_length_le hb) hVp
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil V hne
  have hvm : v.length = m := by simpa using (hV v hv).length_eq
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : List ℕ => v.length) hv)
  simp only [List.length_append, length_delimit]
  omega

/-- **COPELAND^α MANIPULATION with two manipulators belongs to NP for every rational $\alpha$.**
For every rational number $\alpha$, a yes-instance of COPELAND^α MANIPULATION with two
manipulators has a polynomially bounded certificate checkable in polynomial time.

Source: derived here. -/
public theorem copelandManipulationDec_mem_NP (α : ℚ) :
    copelandManipulationDec α ∈ Cslib.Complexity.NP := by
  classical
  set k := α.den
  set k₁ := α.num.toNat
  set k₂ := (-α.num).toNat
  refine ⟨Polynomial.C (40 * (k + k₁ + k₂) + 200) * (Polynomial.X + 3) ^ 3, verify k k₁ k₂,
    polyVerify k k₁ k₂, fun x => ?_⟩
  cases hx : bitDecode (α := BordaManipulationInstance) x with
  | none =>
    simp [copelandManipulationDec, hx, verify_of_decode_none_left k k₁ k₂ hx]
  | some i =>
    simp only [copelandManipulationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, w₁, w₂, h₁, h₂, hwin⟩
      obtain ⟨m, V, p⟩ := i
      by_cases hV : V = []
      · subst hV
        refine ⟨bitEncode (([], [], [], [], []) : Certificate), ?_, ?_⟩
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
          have : (bitEncode (([], [], [], [], []) : Certificate)).length = 4 := rfl
          rw [this]
          have h3 : (1 : ℕ) ≤ (x.length + 3) ^ 3 := Nat.one_le_pow _ _ (by omega)
          nlinarith
        · rw [verify_of_decode k k₁ k₂ hx (bitDecode_bitEncode _)]
          simp [check, hw.2]
      · obtain ⟨hm, hlen⟩ := le_length_of_decode hx hw.1 hV
        refine ⟨bitEncode (certOf k k₁ k₂ (m, V, p) w₁ w₂), ?_, ?_⟩
        · have h := length_le_of_small (small_certOf k k₁ k₂ (n := x.length + 2) (p := p) hw.1 h₁ h₂
            (by simp only; omega) (by simp only; omega))
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
          exact_mod_cast h
        · rw [verify_of_decode k k₁ k₂ hx (bitDecode_bitEncode _), check,
            fullCheck_complete α hw h₁ h₂ hwin, Bool.or_true]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right k k₁ k₂ hw] at hv
      | some c =>
        rw [verify_of_decode k k₁ k₂ hx hw] at hv
        exact check_sound α hv

-- `h₀`, `h₁` and `hα` are not needed: see `copelandManipulationDec_mem_NP`.
set_option linter.unusedVariables false in
/-- **COPELAND^α MANIPULATION with two manipulators belongs to NP for every rational `α` with `0 <
α < 1` and `α ≠ 1/2`.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
@[nolint unusedArguments]
public theorem copelandManipulation_mem_NP (α : ℚ) (h₀ : 0 < α) (h₁ : α < 1)
    (hα : α ≠ 1 / 2) :
    copelandManipulationDec α ∈ Cslib.Complexity.NP :=
  copelandManipulationDec_mem_NP α

end MetaMathlibExt.Complexity.NPComplete.CopelandManipulationTwoManipulators
