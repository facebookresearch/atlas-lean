/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CopelandManipulationTwoManipulatorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# COPELAND^α MANIPULATION with two manipulators belongs to NP

Fix any rational `α`. The verifier checks that the instance is well formed. If there is at least
one nonmanipulative vote, it checks two proposed votes and uses the first to enumerate the
candidates. It counts wins and ties in the combined election and clears the denominator of `α`
to compare each score with that of the distinguished candidate `p`.

For each well-formed instance where two valid votes make `p` a winner, `complete` constructs a
witness whose encoding is no longer than the canonical instance encoding. If there is a
nonmanipulative vote, the witness consists of the two votes, both permutations of that vote.
Otherwise `complete` uses two empty lists: when `p` is a candidate and there are no other voters,
two identical votes ranking `p` first make `p` a winner.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CopelandManipulationTwoManipulators

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open BordaManipulationTwoManipulators (BordaManipulationInstance IsVote WellFormed)
open CondorcetConstructiveControlByAddingVoters (profile voteOrder)
open CopelandConstructiveControlByAddingVoters (copelandScore)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

/-! ### The check on decoded instances -/

/-- `v` lists the candidates `0, …, m - 1`, each once. -/
private def permOk (m : ℕ) (v : List ℕ) : Bool :=
  decide v.Nodup && decide (v.length = m) && v.all fun e => decide (e < m)

private theorem permOk_iff {m : ℕ} {v : List ℕ} : permOk m v = true ↔ IsVote m v := by
  simp only [permOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, IsVote]
  constructor
  · rintro ⟨⟨hnd, hlen⟩, hlt⟩
    refine (List.subperm_of_subset hnd fun e he => List.mem_range.2 (hlt e he)).perm_of_length_le ?_
    simp [hlen]
  · intro h
    exact ⟨⟨h.nodup_iff.2 List.nodup_range, by simp [h.length_eq]⟩,
      fun e he => List.mem_range.1 (h.subset he)⟩

-- Use the same tie-break on positions as `voteOrder`, even on malformed votes.
private def beats (E : List (List ℕ)) (a b : ℕ) : Bool :=
  decide (E.length < 2 * E.countP fun v =>
    decide (v.idxOf a < v.idxOf b ∨ (v.idxOf a = v.idxOf b ∧ a < b)))

private def wins (E : List (List ℕ)) (U : List ℕ) (a : ℕ) : ℕ :=
  U.countP fun b => decide (b ≠ a) && beats E a b

private def ties (E : List (List ℕ)) (U : List ℕ) (a : ℕ) : ℕ :=
  U.countP fun b => decide (b ≠ a) && !beats E a b && !beats E b a

private def winner (k k₁ k₂ : ℕ) (E : List (List ℕ)) (U : List ℕ) (p : ℕ) : Bool :=
  U.all fun a => decide (k * wins E U a + k₁ * ties E U a + k₂ * ties E U p ≤
    k * wins E U p + k₁ * ties E U p + k₂ * ties E U a)

private def check (k k₁ k₂ : ℕ) (i : BordaManipulationInstance) (w : List ℕ × List ℕ) : Bool :=
  decide (i.2.2 < i.1) && i.2.1.all (fun v => permOk i.1 v) &&
    (i.2.1.isEmpty || (permOk i.1 w.1 && permOk i.1 w.2 &&
      winner k k₁ k₂ (i.2.1 ++ [w.1, w.2]) w.1 i.2.2))

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck (k k₁ k₂ : ℕ) :
    PolyRaw (fun z : BordaManipulationInstance × List ℕ × List ℕ => check k k₁ k₂ z.1 z.2) := by
  simp only [check, permOk, winner, wins, ties, beats, ← List.dedup_eq_self,
    List.countP_eq_length_filter, ne_eq, decide_not, Bool.decide_or, Bool.decide_and]
  fun_prop

/-! ### Pairwise majorities and scores -/

private theorem beats_iff {m : ℕ} (E : List (List ℕ)) (a b : Fin m) :
    beats E a b = true ↔ MajorityPrefers (profile m E) a b := by
  have hc (f : List ℕ → Bool) :
      E.countP f = (Finset.univ.filter fun i : Fin E.length => f (E.get i)).card := by
    simpa only [List.ofFn_get] using List.countP_ofFn E.get f
  rw [beats, decide_eq_true_eq, hc, MajorityPrefers, Fintype.card_fin, supporters]
  apply iff_of_eq
  congr 3
  ext i
  simp [profile, voteOrder]

private theorem score_eq (α : ℚ) {m : ℕ} (E : List (List ℕ)) {U : List ℕ} (hU : IsVote m U)
    (a : Fin m) : copelandScore α (profile m E) a = wins E U a + α * ties E U a := by
  classical
  have hr : List.ofFn (fun i : Fin m => (i : ℕ)) = List.range m := by
    apply List.ext_getElem (by simp)
    intro k _ _
    simp
  have hc (f : ℕ → Bool) : U.countP f = (Finset.univ.filter fun b : Fin m => f b).card := by
    rw [hU.countP_eq, ← hr, List.countP_ofFn]
  rw [copelandScore, wins, ties, hc, hc]
  congr 3
  · ext b
    simp [Fin.val_ne_iff, beats_iff]
  · congr 1
    ext b
    simp [Fin.val_ne_iff, ← beats_iff, and_assoc]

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

private theorem winner_iff (α : ℚ) {m p : ℕ} (E : List (List ℕ)) {U : List ℕ}
    (hU : IsVote m U) (hp : p < m) :
    winner α.den α.num.toNat (-α.num).toNat E U p = true ↔ IsCopelandWinner α m E p := by
  simp only [winner, List.all_eq_true, decide_eq_true_eq, ← score_le_iff, IsCopelandWinner,
    score_eq α E hU]
  constructor
  · intro h a d ha
    rw [ha]
    exact h d (hU.mem_iff.2 (List.mem_range.2 d.2))
  · intro h d hd
    exact h ⟨p, hp⟩ ⟨d, List.mem_range.1 (hU.subset hd)⟩ rfl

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

/-! ### Soundness and completeness -/

private theorem check_sound (α : ℚ) (i : BordaManipulationInstance) (w : List ℕ × List ℕ)
    (h : check α.den α.num.toNat (-α.num).toNat i w = true) :
    WellFormed i ∧ CopelandManipulationFeasible α i := by
  obtain ⟨m, V, p⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, permOk_iff,
    Bool.or_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨hp, hV⟩, h⟩ := h
  refine ⟨⟨hV, hp⟩, ?_⟩
  rcases h with rfl | ⟨⟨h₁, h₂⟩, hwin⟩
  · have hw : IsVote m (p :: (List.range m).erase p) :=
      (List.perm_cons_erase (List.mem_range.2 hp)).symm
    exact ⟨_, _, hw, hw, isCopelandWinner_two α⟩
  · exact ⟨_, _, h₁, h₂, (winner_iff α _ h₁ hp).1 hwin⟩

private theorem complete (α : ℚ) (i : BordaManipulationInstance)
    (h : WellFormed i ∧ CopelandManipulationFeasible α i) :
    ∃ w, check α.den α.num.toNat (-α.num).toNat i w = true ∧
      (bitEncode w).length ≤ (bitEncode i).length := by
  obtain ⟨m, V, p⟩ := i
  obtain ⟨⟨hV, hp⟩, w₁, w₂, h₁, h₂, hwin⟩ := h
  cases V with
  | nil =>
    refine ⟨([], []), by simp [check, hp], ?_⟩
    simp only [PolyRaw.length_encode_prod, PolyRaw.encode_nil, List.length_nil]
    omega
  | cons v V =>
    refine ⟨(w₁, w₂), ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, permOk_iff,
        Bool.or_eq_true]
      exact ⟨⟨hp, hV⟩, .inr ⟨⟨h₁, h₂⟩, (winner_iff α _ h₁ hp).2 hwin⟩⟩
    · have hv := hV v (by simp)
      have len (w : List ℕ) (hw : IsVote m w) : (bitEncode w).length = (bitEncode v).length :=
        (((hw.trans hv.symm).map bitEncode).map delimit).flatten.length_eq
      simp only [PolyRaw.length_encode_prod, PolyRaw.encode_cons, List.length_append,
        length_delimit, len w₁ h₁, len w₂ h₂]
      omega

/-- **COPELAND^α MANIPULATION with two manipulators belongs to NP for every rational $\alpha$.**
For every rational number $\alpha$, a yes-instance of COPELAND^α MANIPULATION with two
manipulators has a polynomially bounded certificate checkable in polynomial time.

Source: derived here. -/
public theorem copelandManipulationDec_mem_NP (α : ℚ) :
    copelandManipulationDec α ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CopelandManipulationFeasible α i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hc)
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hd)
      polyDecodable_nat))
    (polyCanonical_prod hc hc) (polyDecodable_prod hd hd) ?_
    (polyCheck α.den α.num.toNat (-α.num).toNat) (check_sound α) Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := BordaManipulationInstance) x <;> simp [copelandManipulationDec, hx]
  · simpa only [Polynomial.eval_X] using complete α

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
