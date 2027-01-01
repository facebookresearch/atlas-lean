/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.GameTheory.SocialChoice.Black
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Perm.Subperm

/-!
# SAT reduces to Copeland^α constructive control by adding voters

Reduce from exact cover by 3-sets. Besides the `n = 3q` elements there are two candidates:
`p = n` and `g = n + 1`. The latter beats every element. To outscore `g`, `p` must beat
`g`, which requires adding the full quota of `q` voters. Then the electorate is odd, and
`p` beats exactly the elements covered by the selected triples. Missing even one element
leaves `p` at best level with `g`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters

open CondorcetConstructiveControlByAddingVoters (profile voteOrder)
open MathlibExt.GameTheory.SocialChoice (not_majority_both majorityPrefers_of_not)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private abbrev Election :=
  CondorcetConstructiveControlByAddingVoters.CondorcetConstructiveControlByAddingVotersInstance

/-! ### Counting the triples -/

-- X3C asks for uniqueness by row value, not by position. Remove repetitions before
-- counting in the forward direction. Conversely, q triples covering 3q elements
-- cannot repeat any element.
private theorem exact_iff {q : ℕ} {C : List (List ℕ)} (hw : ExactCoverBy3Sets.WellFormed (q, C)) :
    ExactCoverBy3SetsFeasible (q, C) ↔
      ∃ S : List (List ℕ), S.Sublist C ∧ S.length = q ∧ ∀ x < 3 * q, x ∈ S.flatten := by
  have size (S : List (List ℕ)) (hs : S.Sublist C) : S.flatten.length = 3 * S.length := by
    rw [List.length_flatten, List.map_congr_left (g := fun _ => 3)
      (fun t ht => (hw t (hs.subset ht)).1), List.map_const']
    simp [mul_comm]
  constructor
  · rintro ⟨S, hs, hu⟩
    have sub := (List.dedup_sublist S).trans hs
    have nd : S.dedup.flatten.Nodup := by
      refine List.nodup_flatten.mpr ⟨fun t ht => (hw t (sub.subset ht)).2.1,
        (List.nodup_dedup _).pairwise_of_forall_ne ?_⟩
      intro t ht u hu' hne x hxt hxu
      exact hne ((hu x ((hw t (sub.subset ht)).2.2 x hxt)).unique
        ⟨List.mem_dedup.mp ht, hxt⟩ ⟨List.mem_dedup.mp hu', hxu⟩)
    have perm : S.dedup.flatten.Perm (List.range (3 * q)) := by
      apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
      intro x
      simp only [List.mem_flatten, List.mem_dedup, List.mem_range]
      exact ⟨by rintro ⟨t, ht, hx⟩; exact (hw t (hs.subset ht)).2.2 x hx,
        fun hx => (hu x hx).exists⟩
    have hl := perm.length_eq
    rw [size _ sub, List.length_range] at hl
    exact ⟨_, sub, by omega, fun _ hx => perm.mem_iff.mpr (List.mem_range.mpr hx)⟩
  · rintro ⟨S, hs, hl, hc⟩
    have sub : List.range (3 * q) ⊆ S.flatten := fun _ hx => hc _ (List.mem_range.mp hx)
    have perm := (List.subperm_of_subset List.nodup_range sub).perm_of_length_le
      (by rw [size S hs, hl, List.length_range])
    have disj := (List.nodup_flatten.mp (perm.nodup_iff.mp List.nodup_range)).2
    refine ⟨S, hs, fun x hx => ?_⟩
    obtain ⟨t, ht, hxt⟩ := List.mem_flatten.mp (hc x hx)
    refine ⟨t, ⟨ht, hxt⟩, fun u hu => ?_⟩
    by_contra hne
    exact disj.forall hu.1 ht hne hu.2 hxt

/-! ### Ballots and well-formedness -/

-- The three fixed votes give p a margin of one over g and a deficit of one
-- against each element. They give g a margin of one against each element.
-- This works also for q = 0, when p and g are the only candidates.
private def registered (n q : ℕ) : List (List ℕ) :=
  let xs := List.range n
  List.replicate q ((n + 1) :: n :: xs) ++
    [xs ++ [n, n + 1], (n + 1) :: (xs ++ [n]), n :: (n + 1) :: xs]

-- Put the unmodified row at the end. A duplicate or out-of-range entry therefore
-- invalidates the ranking. A row of the wrong length gives an invalid empty ballot.
private def ballot (n : ℕ) (t : List ℕ) : List ℕ :=
  if t.length = 3 then (List.range n).filter (fun x => decide (x ∉ t)) ++ n :: (n + 1) :: t
  else []

private def election (q : ℕ) (C : List (List ℕ)) : Election :=
  (3 * q + 2, registered (3 * q) q, C.map (ballot (3 * q)), 3 * q, q)

private theorem front_perm (n : ℕ) :
    (n :: (n + 1) :: List.range n).Perm (List.range (n + 2)) := by
  rw [List.range_succ, List.range_succ, List.append_assoc]
  exact List.perm_append_comm (l₁ := [n, n + 1])

private theorem ballot_perm (n : ℕ) (t : List ℕ) :
    (ballot n t).Perm (List.range (n + 2)) ↔ t.length = 3 ∧ t.Nodup ∧ ∀ x ∈ t, x < n := by
  unfold ballot
  split
  · rename_i ht
    let r := (List.range n).filter (fun x => decide (x ∉ t))
    have move : (r ++ n :: (n + 1) :: t).Perm (n :: (n + 1) :: (r ++ t)) :=
      List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
    constructor
    · intro hp
      have h : (r ++ t).Perm (List.range n) :=
        ((move.symm.trans (hp.trans (front_perm n).symm)).cons_inv).cons_inv
      exact ⟨ht, (h.nodup_iff.mpr List.nodup_range).of_append_right, fun x hx =>
        List.mem_range.mp (h.mem_iff.mp (List.mem_append_right _ hx))⟩
    · rintro ⟨_, nd, hb⟩
      have h : (r ++ t).Perm (List.range n) := by
        have hd : r.Disjoint t := by
          intro x hx
          simpa using (List.mem_filter.mp hx).2
        apply (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).append nd hd)
          List.nodup_range).mpr
        intro x
        simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_range]
        by_cases hx : x ∈ t
        · simp [hx, hb x hx]
        · simp [hx]
      exact move.trans ((List.Perm.cons _ (List.Perm.cons _ h)).trans (front_perm n))
  · rename_i ht
    simp [ht]

private theorem election_wf (q : ℕ) (C : List (List ℕ)) :
    WellFormed (election q C) ↔ ExactCoverBy3Sets.WellFormed (q, C) := by
  have reg (n : ℕ) : ∀ v ∈ registered n q, v.Perm (List.range (n + 2)) := by
    have h := (List.Perm.swap _ _ _).trans (front_perm n)
    intro v hv
    simp only [registered, List.mem_append, List.mem_replicate, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with ⟨_, rfl⟩ | rfl | rfl | rfl
    · exact h
    · rw [List.range_succ, List.range_succ, List.append_assoc]
      exact List.Perm.refl _
    · rw [List.range_succ, List.range_succ]
      exact List.perm_append_comm (l₁ := [n + 1])
    · exact front_perm n
  simp only [WellFormed, election, List.forall_mem_map, ballot_perm, ExactCoverBy3Sets.WellFormed,
    and_iff_left (show 3 * q < 3 * q + 2 by omega)]
  exact and_iff_right (reg _)

/-! ### Comparing scores even when some contests are tied -/

section Scores

variable {m : ℕ} {V : Type} [Fintype V] {α : ℚ} {P : Profile (Fin m) V} {a b : Fin m}

open Classical in
private noncomputable def points (α : ℚ) (P : Profile (Fin m) V) (a b : Fin m) : ℚ :=
  (if MajorityPrefers P a b then 1 else 0) +
    (if ¬ MajorityPrefers P a b ∧ ¬ MajorityPrefers P b a then α else 0)

-- Single out one opponent. Each remaining opponent contributes at most one,
-- with equality for each win.
private theorem score_bound (h₁ : α ≤ 1) (P : Profile (Fin m) V) (hab : a ≠ b) :
    copelandScore α P a ≤ points α P a b + ↑(m - 2) ∧
    ((∀ x, x ≠ a → x ≠ b → MajorityPrefers P a x) →
      copelandScore α P a = points α P a b + ↑(m - 2)) := by
  classical
  have total : copelandScore α P a = ∑ x ∈ Finset.univ.erase a, points α P a x := by
    unfold points
    rw [← Finset.filter_ne', Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp [copelandScore, Finset.filter_filter, mul_comm]
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [← Finset.add_sum_erase _ _ hb] at total
  let rest := (Finset.univ.erase a).erase b
  have card : rest.card = m - 2 := by
    unfold rest
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  rw [total, ← card]
  constructor
  · apply add_le_add_right
    simpa using rest.sum_le_card_nsmul (points α P a) 1 (by
      intro x _
      by_cases h : MajorityPrefers P a x
      · simp [points, h]
      · simp [points, h]; split <;> simp [h₁])
  · intro h
    congr 1
    have e : ∑ x ∈ rest, points α P a x = ∑ _x ∈ rest, (1 : ℚ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [rest, Finset.mem_erase] at hx
      simp [points, h x hx.2.1 hx.1]
    simpa using e

private theorem score_lt (h₁ : α ≤ 1) (hab : a ≠ b)
    (ha : ∀ x, x ≠ a → MajorityPrefers P a x) :
    copelandScore α P b < copelandScore α P a := by
  rw [(score_bound h₁ P hab).2 (fun x hx _ => ha x hx)]
  apply lt_of_le_of_lt (score_bound h₁ P hab.symm).1
  have h := ha b hab.symm
  have hn : ¬ MajorityPrefers P b a := not_majority_both P a b h
  simp [points, h, hn]

-- If g beats all elements, p must beat g to win uniquely. Moreover p cannot
-- afford a loss to any element, even if its contest with g earns a full point.
private theorem must_win (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (hab : a ≠ b)
    (hb : ∀ x, x ≠ b → x ≠ a → MajorityPrefers P b x)
    (h : copelandScore α P b < copelandScore α P a) :
    MajorityPrefers P a b ∧ ∀ x, x ≠ a → ¬ MajorityPrefers P x a := by
  rw [(score_bound h₁ P hab.symm).2 hb] at h
  have need (x : Fin m) (hx : x ≠ a) : points α P b a < points α P a x :=
    lt_of_add_lt_add_right (lt_of_lt_of_le h (score_bound h₁ P hx.symm).1)
  constructor
  · by_contra h'
    have hn := need b hab.symm
    by_cases hba : MajorityPrefers P b a
    · apply not_lt_of_ge (zero_le_one : (0 : ℚ) ≤ 1)
      simpa [points, h', hba] using hn
    · simp [points, h', hba] at hn
  · intro x hx hxa
    have hn := need x hx
    have ha : ¬ MajorityPrefers P a x := not_majority_both P x a hxa
    have he : points α P a x = 0 := by simp [points, hxa, ha]
    rw [he] at hn
    apply hn.not_ge
    classical
    unfold points
    exact add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg h₀ le_rfl)

end Scores

/-! ### Head-to-head contests -/

private def prefers (a b : ℕ) (v : List ℕ) : Bool :=
  decide (v.idxOf a < v.idxOf b ∨ (v.idxOf a = v.idxOf b ∧ a < b))

private theorem majority_iff {m : ℕ} (E : List (List ℕ)) (a b : Fin m) :
    MajorityPrefers (profile m E) a b ↔ E.length < 2 * E.countP (prefers a b) := by
  classical
  have count : (supporters (profile m E) a b).card = E.countP (prefers a b) := by
    let p (j : Fin E.length) := (profile m E j).lt a b
    have h := (List.nodup_finRange E.length).card_eq_countP (P := p)
    rw [List.toFinset_finRange] at h
    refine h.trans ?_
    conv_rhs => rw [← E.map_get_finRange, List.countP_map]
    apply List.countP_congr
    intro j _
    simp [p, profile, voteOrder, prefers]
  rw [MajorityPrefers, count, Fintype.card_fin]

private theorem registered_counts (n q : ℕ) :
    (registered n q).countP (prefers n (n + 1)) = 2 ∧
    ∀ x < n, (registered n q).countP (prefers (n + 1) x) = q + 2 ∧
      (registered n q).countP (prefers n x) = q + 1 := by
  have hn : n ∉ List.range n := by simp
  have hg : n + 1 ∉ List.range n := by simp
  constructor
  · simp [registered, List.countP_replicate, prefers,
      List.idxOf_append_of_notMem hn, List.idxOf_append_of_notMem hg]
  · intro x hx
    have hm := List.mem_range.mpr hx
    have hi := List.idxOf_lt_length_iff.mpr hm
    rw [List.length_range] at hi
    have hne : n + 1 ≠ x := by omega
    simp [registered, List.countP_cons, List.countP_replicate, prefers,
      List.idxOf_append_of_notMem hn, List.idxOf_append_of_notMem hg, List.idxOf_append_of_mem hm,
      hx.ne', hne, hi.ne', not_lt_of_ge hi.le, show ¬n + 1 < x by omega, not_lt_of_ge hx.le]
    omega

private theorem ballot_prefers (n : ℕ) {t : List ℕ} (ht : t.length = 3) :
    prefers n (n + 1) (ballot n t) = true ∧
    ∀ x < n, (prefers n x (ballot n t) = true ↔ x ∈ t) := by
  let r := (List.range n).filter (fun y => decide (y ∉ t))
  have hn : n ∉ r := by simp [r]
  have hg : n + 1 ∉ r := by simp [r]
  rw [ballot, ite_eq_left ht]
  constructor
  · rw [prefers, decide_eq_true_eq, List.idxOf_append_of_notMem hn,
      List.idxOf_append_of_notMem hg]
    simp
  · intro x hx
    rw [prefers, decide_eq_true_eq, List.idxOf_append_of_notMem hn]
    by_cases h : x ∈ t
    · have hr : x ∉ r := by simp [r, h]
      rw [List.idxOf_append_of_notMem hr]
      simp [hx.ne', h]
    · have hr : x ∈ r := by simp [r, hx, h]
      have hi := List.idxOf_lt_length_iff.mpr hr
      rw [List.idxOf_append_of_mem hr, List.idxOf_cons_self]
      simp [h, not_lt_of_ge hi.le, not_lt_of_ge hx.le]

private theorem contests {n q : ℕ} {S : List (List ℕ)} (hs : S.length ≤ q)
    (ht : ∀ t ∈ S, t.length = 3) (p g : Fin (n + 2)) (hp : p.val = n) (hg : g.val = n + 1) :
    let P := profile (n + 2) (registered n q ++ S.map (ballot n))
    (MajorityPrefers P p g ↔ S.length = q) ∧
    ∀ x : Fin (n + 2), x.val < n → MajorityPrefers P g x ∧
      (S.length = q → (MajorityPrefers P p x ↔ x.val ∈ S.flatten)) := by
  have hl : (registered n q).length = q + 3 := by simp [registered]
  have hr := registered_counts n q
  simp only [majority_iff, List.length_append, hl, List.length_map, List.countP_append, hp, hg]
  constructor
  · have ha : (S.map (ballot n)).countP (prefers n (n + 1)) = S.length := by
      rw [List.countP_map]
      exact List.countP_eq_length.mpr fun t h => (ballot_prefers n (ht t h)).1
    rw [ha, hr.1]
    omega
  · intro x hx
    obtain ⟨h₁, h₂⟩ := hr.2 x hx
    rw [h₁, h₂]
    refine ⟨by omega, fun he => ?_⟩
    have hc : 0 < (S.map (ballot n)).countP (prefers n x) ↔ x.val ∈ S.flatten := by
      rw [List.countP_map, List.countP_pos_iff, List.mem_flatten]
      exact exists_congr fun t => and_congr_right fun h => (ballot_prefers n (ht t h)).2 x hx
    rw [← hc]
    omega

private theorem winner_iff {α : ℚ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (n : ℕ) {q : ℕ}
    {S : List (List ℕ)} (hs : S.length ≤ q) (ht : ∀ t ∈ S, t.length = 3) :
    IsUniqueCopelandWinner α (n + 2) (registered n q ++ S.map (ballot n)) n ↔
      S.length = q ∧ ∀ x < n, x ∈ S.flatten := by
  let p : Fin (n + 2) := ⟨n, by omega⟩
  let g : Fin (n + 2) := ⟨n + 1, by omega⟩
  have ne : p ≠ g := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self n))
  have elem (x : Fin (n + 2)) (hx : x ≠ g) (hy : x ≠ p) : x.val < n := by
    have hg : x.val ≠ n + 1 := fun h => hx (Fin.ext h)
    have hp : x.val ≠ n := fun h => hy (Fin.ext h)
    omega
  obtain ⟨gate, hits⟩ := contests hs ht p g rfl rfl
  constructor
  · intro win
    obtain ⟨pg, noLoss⟩ := must_win h₀ h₁ ne
      (fun x hx hy => (hits x (elem x hx hy)).1) (win p g rfl ne.symm)
    have he := gate.mp pg
    refine ⟨he, fun x hx => ?_⟩
    let d : Fin (n + 2) := ⟨x, by omega⟩
    have hd : d ≠ p := Fin.ne_of_val_ne hx.ne
    apply ((hits d hx).2 he).mp
    have odd : Odd (Fintype.card (Fin (registered n q ++ S.map (ballot n)).length)) := by
      refine ⟨q + 1, ?_⟩
      simp only [Fintype.card_fin, List.length_append, List.length_map, he, registered,
        List.length_replicate, List.length_cons, List.length_nil]
      omega
    exact of_not_not fun h => noLoss d hd (majorityPrefers_of_not _ odd hd.symm h)
  · rintro ⟨he, hc⟩ a d ha hd
    obtain rfl : p = a := Fin.ext ha.symm
    apply score_lt h₁ hd.symm
    intro x hx
    by_cases hg : x = g
    · exact hg ▸ gate.mpr he
    · have hx' := elem x hg hx
      exact ((hits x hx').2 he).mpr (hc x hx')

private theorem election_iff {α : ℚ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1) {q : ℕ} {C : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, C)) :
    CopelandConstructiveControlByAddingVotersFeasible α (election q C) ↔
      ExactCoverBy3SetsFeasible (q, C) := by
  rw [exact_iff hw]
  have ht (S : List (List ℕ)) (hs : S.Sublist C) := fun t h => (hw t (hs.subset h)).1
  simp only [CopelandConstructiveControlByAddingVotersFeasible, election]
  constructor
  · rintro ⟨Q, hQ, hl, win⟩
    obtain ⟨S, hs, rfl⟩ := List.sublist_map_iff.mp hQ
    rw [List.length_map] at hl
    exact ⟨S, hs, (winner_iff h₀ h₁ _ hl (ht S hs)).mp win⟩
  · rintro ⟨S, hs, hl, hc⟩
    exact ⟨_, hs.map _, by simp [hl], (winner_iff h₀ h₁ _ hl.le (ht S hs)).mpr ⟨hl, hc⟩⟩

/-! ### Polynomial time on the bit encodings -/

private theorem poly_filter {A : Type} [BitstringEncoding A] {l : A → List ℕ} {f : A → ℕ → Bool}
    (hl : PolyRaw l) (hf : PolyRaw (fun z : A × ℕ => f z.1 z.2)) :
    PolyRaw (fun a => (l a).filter (f a)) := by
  refine (PolyRaw.listFlatMap (f := fun a x => if f a x then [x] else []) hl
    (hf.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_cons, ih]
    split <;> simp

private theorem poly_notMem : PolyRaw (fun z : List ℕ × ℕ => decide (z.2 ∉ z.1)) := by
  have eq : PolyRaw (fun z : List ℕ × ℕ => z.1.filter fun y => decide (y = z.2)) :=
    poly_filter PolyRaw.fst ((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natEq)
  refine (((eq.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun z => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  exact ⟨fun h hx => h _ hx rfl, fun h x hx he => h (he ▸ hx)⟩

private theorem poly_ballot {A : Type} [BitstringEncoding A] {n : A → ℕ} {t : A → List ℕ}
    (hn : PolyRaw n) (hr : PolyRaw (fun a => List.range (n a))) (ht : PolyRaw t) :
    PolyRaw (fun a => ballot (n a) (t a)) := by
  have rest := poly_filter (f := fun a x => decide (x ∉ t a)) hr
    (((PolyRaw.fst.comp ht).pair PolyRaw.snd).comp poly_notMem)
  have len := ((ht.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq
  refine (len.ite (rest.append (hn.cons ((hn.comp PolyRaw.succ).cons ht))) PolyRaw.nil).congr
    fun a => ?_
  simp [ballot]

private theorem poly_registered {A : Type} [BitstringEncoding A] {q n : A → ℕ}
    (hn : PolyRaw n) (hr : PolyRaw (fun a => List.range (n a)))
    (hq : PolyRaw (fun a => List.range (q a))) : PolyRaw (fun a => registered (n a) (q a)) := by
  have hg := hn.comp PolyRaw.succ
  have copies := PolyRaw.listMap (f := fun a _ => (n a + 1) :: n a :: List.range (n a)) hq
    (PolyRaw.fst.comp (hg.cons (hn.cons hr)))
  refine (copies.append ((hr.append (hn.cons hg.singleton)).cons
    ((hg.cons (hr.append hn.singleton)).cons (hn.cons (hg.cons hr)).singleton))).congr fun a => ?_
  simp [registered, List.map_const']

private def reject : Election := (0, [], [], 0, 0)

private def convert (i : ExactCoverBy3SetsInstance) : Election :=
  if i.2.length < i.1 then reject else election i.1 i.2

-- A feasible input has at least q triples. Clamp both loops even on inputs
-- where the binary header would make the candidate list exponentially long.
private theorem poly_convert : PolyRaw convert := by
  let q (i : ExactCoverBy3SetsInstance) := min i.1 i.2.length
  have len : PolyRaw (fun i : ExactCoverBy3SetsInstance => i.2.length) :=
    PolyRaw.snd.comp PolyRaw.length
  have small := (len.pair PolyRaw.fst).comp PolyRaw.natLt
  have hq : PolyRaw q := by
    refine (small.ite len PolyRaw.fst).congr fun i => ?_
    simp only [q, decide_eq_true_eq]
    split <;> omega
  have bound (i : ExactCoverBy3SetsInstance) : q i ≤ (bitEncode i).length := by
    rw [PolyRaw.encode_prod, List.length_append]
    exact (min_le_right _ _).trans ((PolyRaw.length_le_encode_list i.2).trans (Nat.le_add_left _ _))
  have hn := (PolyRaw.const 3).natMul hq
  have hr := PolyRaw.range hn (Polynomial.C 3 * Polynomial.X) (fun i => by
    simpa using Nat.mul_le_mul_left 3 (bound i))
  have reg := poly_registered hn hr (PolyRaw.range hq Polynomial.X fun i => by simpa using bound i)
  have votes : PolyRaw (fun i : ExactCoverBy3SetsInstance => i.2.map (ballot (3 * q i))) :=
    PolyRaw.listMap (f := fun i => ballot (3 * q i)) PolyRaw.snd
      (poly_ballot (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hr) PolyRaw.snd)
  have out := (hn.natAdd (PolyRaw.const 2)).pair (reg.pair (votes.pair (hn.pair hq)))
  refine (small.ite (PolyRaw.const reject) out).congr fun i => ?_
  by_cases h : i.2.length < i.1
  · simp [h, convert]
  · simp [h, convert, q, min_eq_left (le_of_not_gt h), election]

private def reduce (x : List Bool) : List Bool := bitEncode ((bitDecode x).elim reject convert)

private theorem poly_reduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    poly_convert reject).comp polyEncode

private theorem correct {α : ℚ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (x : List Bool) :
    exactCoverBy3SetsDec x = copelandConstructiveControlByAddingVotersDec α (reduce x) := by
  have bad : ¬ WellFormed reject := by simp [WellFormed, reject]
  rw [Bool.eq_iff_iff, exactCoverBy3SetsDec, reduce, copelandConstructiveControlByAddingVotersDec,
    bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [bad]
  | some i =>
    obtain ⟨q, C⟩ := i
    simp only [decide_eq_true_eq]
    simp only [Option.elim_some, convert]
    split
    · rename_i h
      simp only [bad, false_and, iff_false]
      rintro ⟨hw, hf⟩
      obtain ⟨S, hs, hl, _⟩ := (exact_iff hw).mp hf
      exact h.not_ge (hl ▸ hs.length_le)
    · rw [election_wf]
      exact and_congr_right fun hw => (election_iff h₀ h₁ hw).symm

/-- **SAT reduces to COPELAND^α CONSTRUCTIVE CONTROL BY ADDING VOTERS for every rational `0 ≤ α ≤
1`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Faliszewski, Hemaspaandra, Hemaspaandra and Rothe (2009),
Theorem 4.17. -/
public theorem satDec_polyManyOneRed_copelandConstructiveControlByAddingVoters (α : ℚ)
    (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (copelandConstructiveControlByAddingVotersDec α) :=
  Cslib.Complexity.PolyManyOneRed.trans ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets
    ⟨reduce, poly_reduce, correct h₀ h₁⟩

end MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters
