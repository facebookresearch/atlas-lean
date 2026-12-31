/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Fin

/-!
# COPELAND^α constructive control by adding voters belongs to NP

For each fixed nonnegative rational tie weight, a yes-instance has an accepted mask with one
Boolean per unregistered voter. Zipping the mask with the ballots selects a sublist, so voters
who cast identical ballots can be selected independently. The verifier checks each decoded
ballot for length, range and absence of duplicates.

A nonempty election supplies its own candidate enumeration in the first vote, avoiding a loop
bounded by a binary input. With no voters every score is equal. Multiplying by the denominator
of the tie weight lets the verifier compare scores as natural numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open CondorcetConstructiveControlByAddingVoters (profile voteOrder)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

private abbrev Bits := List Bool
private abbrev Instance :=
  CondorcetConstructiveControlByAddingVoters.CondorcetConstructiveControlByAddingVotersInstance

/-! ### Selecting voters -/

private def masked {α : Type} (w : Bits) (l : List α) :=
  ((w.zip l).filter Prod.fst).map Prod.snd

private theorem masked_sublist {α : Type} (w : Bits) (l : List α) : (masked w l).Sublist l := by
  induction l generalizing w with
  | nil => simp [masked]
  | cons a l ih =>
    cases w with
    | nil => exact List.nil_sublist _
    | cons b w =>
      cases b
      · exact .cons _ (ih w)
      · exact .cons_cons _ (ih w)

private theorem mask_exists {α : Type} {k l : List α} (h : k.Sublist l) :
    ∃ w : Bits, w.length = l.length ∧ masked w l = k := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨w, hw, hk⟩ := ih
    exact ⟨false :: w, by simp [hw], hk⟩
  | cons_cons a _ ih =>
    obtain ⟨w, hw, hk⟩ := ih
    exact ⟨true :: w, by simp [hw], congrArg (a :: ·) hk⟩

/-! ### Checking ballots and counting supporters -/

private def validVote (m : ℕ) (v : List ℕ) : Bool :=
  decide (v.length = m) && v.all (fun a => decide (a < m)) && decide (v.dedup = v)

private theorem validVote_iff (m : ℕ) (l : List ℕ) :
    validVote m l = true ↔ l.Perm (List.range m) := by
  simp only [validVote, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self]
  constructor
  · rintro ⟨⟨hl, hb⟩, hn⟩
    exact (List.subperm_of_subset hn fun a ha => List.mem_range.mpr (hb a ha)).perm_of_length_le
      (by simp [hl])
  · intro hp
    exact ⟨⟨by simpa using hp.length_eq, fun _ ha => List.mem_range.mp (hp.subset ha)⟩,
      hp.nodup_iff.mpr List.nodup_range⟩

private def prefers (a b : ℕ) (v : List ℕ) :=
  decide (v.idxOf a < v.idxOf b) || (decide (v.idxOf a = v.idxOf b) && decide (a < b))

private def majority (E : List (List ℕ)) (a b : ℕ) :=
  decide (E.length < 2 * (E.filter (prefers a b)).length)

-- Both the voters and the candidates can be counted by enumerating a finite ordinal.
private theorem count_fin {α : Type} {m : ℕ} {l : List α} {f : Fin m → α}
    (hl : l.Perm ((List.finRange m).map f)) (p : α → Bool) (P : Fin m → Prop) [DecidablePred P]
    (hp : ∀ i, p (f i) = true ↔ P i) : (l.filter p).length = (Finset.univ.filter P).card := by
  have he : p ∘ f = fun i => decide (P i) := by
    funext i
    exact Bool.eq_iff_iff.mpr (by simp [hp])
  rw [(hl.filter p).length_eq, List.filter_map, List.length_map, he,
    ← List.countP_eq_length_filter, ← (List.nodup_finRange m).card_eq_countP (P := P),
    List.toFinset_finRange]

private theorem majority_iff {m : ℕ} (E : List (List ℕ)) (a b : Fin m) :
    majority E a b = true ↔ MajorityPrefers (profile m E) a b := by
  classical
  have he : E.Perm ((List.finRange E.length).map E.get) := by rw [List.map_get_finRange]
  unfold majority MajorityPrefers supporters
  rw [decide_eq_true_eq, Fintype.card_fin]
  rw [count_fin he (prefers a b) (fun i => (profile m E i).lt a b)
    (fun i => by simp [prefers, profile, voteOrder])]

/-! ### Scores and unique winners -/

private def contest (tie : Bool) (E : List (List ℕ)) (a b : ℕ) :=
  !decide (b = a) && if tie then !majority E a b && !majority E b a else majority E a b

private def score (α : ℚ) (E : List (List ℕ)) (U : List ℕ) (a : ℕ) :=
  α.den * (U.filter (contest false E a)).length + α.num.toNat * (U.filter (contest true E a)).length

private theorem score_eq {α : ℚ} (hα : 0 ≤ α) {m : ℕ} (E : List (List ℕ)) {U : List ℕ}
    (hU : U.Perm (List.range m)) (a : Fin m) :
    (score α E U a : ℚ) = α.den * copelandScore α (profile m E) a := by
  classical
  rw [← List.map_coe_finRange_eq_range] at hU
  have hw := count_fin hU (contest false E a)
    (fun b => b ≠ a ∧ MajorityPrefers (profile m E) a b) (fun b => by
      simp [contest, majority_iff, Fin.val_inj])
  have ht := count_fin hU (contest true E a)
    (fun b => b ≠ a ∧ ¬MajorityPrefers (profile m E) a b ∧ ¬MajorityPrefers (profile m E) b a)
    (fun b => by simp [contest, ← Bool.not_eq_true, majority_iff, Fin.val_inj])
  have hn : (α.num.toNat : ℚ) = (α.den : ℚ) * α := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hα), mul_comm]
    exact (div_eq_iff (by exact_mod_cast α.den_pos.ne')).mp α.num_div_den
  rw [score, hw, ht, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hn, copelandScore, mul_add,
    mul_assoc]
  congr 5
  ext
  simp

private theorem empty_winner (α : ℚ) {m p : ℕ} (hp : p < m) :
    IsUniqueCopelandWinner α m [] p ↔ m = 1 := by
  classical
  have hs (a : Fin m) : copelandScore α (profile m []) a = α * ((m - 1 : ℕ) : ℚ) := by
    have hn (x y : Fin m) : ¬MajorityPrefers (profile m []) x y := by
      rw [← majority_iff]; simp [majority]
    have he : (Finset.univ.filter fun b : Fin m => b ≠ a) = Finset.univ.erase a := by
      ext; simp
    simp [copelandScore, hn, he, Finset.card_erase_of_mem]
  constructor
  · intro h
    have hall (d : Fin m) : d = ⟨p, hp⟩ := by
      by_contra hne
      simpa [hs] using h ⟨p, hp⟩ d rfl hne
    by_contra hne
    have he := (hall ⟨0, by omega⟩).trans (hall ⟨1, by omega⟩).symm
    exact absurd (congrArg Fin.val he) (by simp)
  · rintro rfl a d _ hne
    exact (hne (Subsingleton.elim _ _)).elim

private def winner (α : ℚ) (m : ℕ) (E : List (List ℕ)) (p : ℕ) : Bool :=
  if E.isEmpty then decide (m = 1)
  else
    let U := E.headD []
    U.all fun d => decide (d = p) || decide (score α E U d < score α E U p)

private theorem winner_iff {α : ℚ} (hα : 0 ≤ α) {m p : ℕ} {E : List (List ℕ)} (hp : p < m)
    (hw : ∀ v ∈ E, v.Perm (List.range m)) :
    winner α m E p = true ↔ IsUniqueCopelandWinner α m E p := by
  cases E with
  | nil => simp [winner, empty_winner α hp]
  | cons U t =>
    let E := U :: t
    have hU := hw U List.mem_cons_self
    let a : Fin m := ⟨p, hp⟩
    have lt (d : Fin m) : score α E U d < score α E U a ↔
        copelandScore α (profile _ E) d < copelandScore α (profile _ E) a := by
      rw [← Nat.cast_lt (α := ℚ), score_eq hα E hU, score_eq hα E hU,
        mul_lt_mul_iff_right₀ (by exact_mod_cast α.den_pos : (0 : ℚ) < α.den)]
    simp only [winner, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_eq_head?_getD,
      List.head?_cons, Option.getD_some, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h b d hb hne
      have hba : b = a := Fin.ext hb
      subst b
      exact (lt d).mp ((h d (hU.mem_iff.mpr (List.mem_range.mpr d.isLt))).resolve_left
        (fun eq => hne (Fin.ext eq)))
    · intro h d hmem
      let b : Fin m := ⟨d, List.mem_range.mp (hU.subset hmem)⟩
      by_cases hba : b = a
      · exact .inl (congrArg Fin.val hba)
      · exact .inr ((lt b).mpr (h a b rfl hba))

/-! ### The verifier on decoded values -/

private def check (α : ℚ) (i : Instance) (w : Bits) : Bool :=
  let (m, V, W, p, k) := i
  let q := masked w W
  V.all (validVote m) && W.all (validVote m) && decide (p < m) && decide (q.length ≤ k) &&
    winner α m (V ++ q) p

@[local fun_prop]
private theorem polyWinner {δ : Type} [BitstringEncoding δ] (α : ℚ) {m p : δ → ℕ}
    {E : δ → List (List ℕ)} (hm : PolyRaw m) (he : PolyRaw E) (hp : PolyRaw p) :
    PolyRaw (fun z => winner α (m z) (E z) (p z)) := by
  unfold winner score contest majority prefers
  simp only [↓reduceIte, Bool.false_eq_true]
  fun_prop

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck (α : ℚ) : PolyRaw (fun z : Instance × Bits => check α z.1 z.2) := by
  have hz : PolyRaw (fun z : Instance × Bits => z.2.zip z.1.2.2.1) :=
    PolyRaw.comp (PolyRaw.pair PolyRaw.snd (by fun_prop)) PolyRaw.zip
  unfold check masked validVote
  fun_prop

private theorem check_iff {α : ℚ} (hα : 0 ≤ α) (i : Instance) (w : Bits) :
    check α i w = true ↔ WellFormed i ∧ (masked w i.2.2.1).length ≤ i.2.2.2.2 ∧
      IsUniqueCopelandWinner α i.1 (i.2.1 ++ masked w i.2.2.1) i.2.2.2.1 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, validVote_iff, decide_eq_true_eq,
    WellFormed, and_assoc]
  refine and_congr_right fun hV => and_congr_right fun hW => and_congr_right fun hpm =>
    and_congr_right fun _ => winner_iff hα hpm ?_
  intro v h
  rcases List.mem_append.mp h with h | h
  · exact hV v h
  · exact hW v ((masked_sublist _ _).subset h)

private theorem mem_of_nonneg (α : ℚ) (hα : 0 ≤ α) :
    copelandConstructiveControlByAddingVotersDec α ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hi : PolyCanonical Instance := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod hc (polyCanonical_prod hc (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat)))
  have hi' : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hd (polyDecodable_prod hd (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)))
  refine mem_NP_of_polyRaw hi hi' (polyCanonical_list polyCanonical_bool)
    (polyDecodable_list polyDecodable_bool)
    (P := fun i => WellFormed i ∧ CopelandConstructiveControlByAddingVotersFeasible α i)
    ?_ (polyCheck α) ?_ (Polynomial.C 3 * Polynomial.X) ?_
  · intro x
    cases h : bitDecode (α := Instance) x <;> simp [copelandConstructiveControlByAddingVotersDec, h]
  · intro i w h
    obtain ⟨hf, hk, hw⟩ := (check_iff hα i w).mp h
    exact ⟨hf, masked w i.2.2.1, masked_sublist _ _, hk, hw⟩
  · rintro i ⟨hf, Q, hs, hk, hw⟩
    obtain ⟨w, hlen, hq⟩ := mask_exists hs
    refine ⟨w, (check_iff hα i w).mpr ?_, ?_⟩
    · rw [hq]; exact ⟨hf, hk, hw⟩
    · rw [length_bitEncode_bits, hlen, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have := PolyRaw.length_le_encode_list i.2.2.1
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega

/-- **COPELAND^α CONSTRUCTIVE CONTROL BY ADDING VOTERS belongs to NP for every rational `0 ≤ α`.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem copelandConstructiveControlByAddingVoters_mem_NP (α : ℚ) (h₀ : 0 ≤ α) :
    copelandConstructiveControlByAddingVotersDec α ∈ Cslib.Complexity.NP :=
  mem_of_nonneg α h₀

end MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters
