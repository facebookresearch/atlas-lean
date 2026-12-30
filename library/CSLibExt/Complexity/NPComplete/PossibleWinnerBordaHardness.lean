/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PossibleWinnerBordaDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.PossibleWinnerBordaMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to POSSIBLE WINNER for Borda

`satDec_polyManyOneRed_possibleWinnerBorda` states that SAT has a polynomial-time many-one reduction
to POSSIBLE WINNER for Borda (`possibleWinnerBordaDec`). The reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda

/-! ### Rankings of `0, …, S - 1` -/

section Rankings

-- `1` when the ranking `l` puts `a` before `b`, else `0`.
private def above (l : List ℕ) (a b : ℕ) : ℕ := if l.idxOf a < l.idxOf b then 1 else 0

private theorem above_of_lt {l : List ℕ} {a b : ℕ} (h : l.idxOf a < l.idxOf b) :
    above l a b = 1 := ite_eq_left h

private theorem above_of_gt {l : List ℕ} {a b : ℕ} (h : l.idxOf b < l.idxOf a) :
    above l a b = 0 := ite_eq_right h.not_gt

private theorem above_self (l : List ℕ) (a : ℕ) : above l a a = 0 := ite_eq_right (lt_irrefl _)

private theorem above_le (l : List ℕ) (a b : ℕ) : above l a b ≤ 1 := by
  unfold above; split_ifs <;> omega

private theorem lt_of_above {l : List ℕ} {a b : ℕ} (h : above l a b ≠ 0) :
    l.idxOf a < l.idxOf b := by
  by_contra hn
  exact h (ite_eq_right hn)

variable {S : ℕ}

private theorem above_add {l : List ℕ} (h : l.Perm (List.range S)) {a b : ℕ} (ha : a < S)
    (hab : a ≠ b) : above l a b + above l b a = 1 := by
  have : l.idxOf a ≠ l.idxOf b := fun he =>
    hab ((List.idxOf_inj (h.mem_iff.mpr (List.mem_range.mpr ha))).mp he)
  unfold above
  split_ifs <;> omega

private theorem points_eq_sum {l : List ℕ} (h : l.Perm (List.range S)) {a : ℕ} (ha : a < S) :
    S - 1 - l.idxOf a = ∑ b ∈ Finset.range S, above l a b := by
  have hp := points_eq_card List.nodup_range h (List.mem_range.mpr ha)
  rw [List.length_range] at hp
  rw [hp, Finset.card_filter, List.toFinset_range]
  rfl

-- Some ranking puts an alternative with a smaller key before one with a larger key.
private theorem exists_ranking (S : ℕ) (key : ℕ → ℕ) : ∃ l : List ℕ, l.Perm (List.range S) ∧
    ∀ a < S, ∀ b < S, key a < key b → l.idxOf a < l.idxOf b := by
  let l := (List.range S).mergeSort fun a b => decide (key a ≤ key b)
  have hp : l.Perm (List.range S) := List.mergeSort_perm _ _
  have hs : l.Pairwise fun a b => key a ≤ key b := by
    simpa using List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at h₁ h₂ ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (List.range S)
  have hm {a : ℕ} (ha : a < S) : a ∈ l := hp.mem_iff.mpr (List.mem_range.mpr ha)
  refine ⟨l, hp, fun a ha b hb hab => ?_⟩
  by_contra hn
  rcases (not_lt.mp hn).lt_or_eq with h | h
  · have := List.pairwise_iff_getElem.mp hs _ _ (List.idxOf_lt_length_iff.mpr (hm hb))
      (List.idxOf_lt_length_iff.mpr (hm ha)) h
    rw [List.getElem_idxOf, List.getElem_idxOf] at this
    omega
  · rw [(List.idxOf_inj (hm hb)).mp h] at hab
    omega

private theorem sum_range_eq {n c : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i = c) :
    ∑ i ∈ Finset.range n, f i = n * c := by
  rw [Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi), Finset.sum_const,
    Finset.card_range, smul_eq_mul]

end Rankings

/-! ### Voters listed by keys -/

-- When the voters are listed by distinct keys, a profile gives a ranking to each key.
private theorem feasible_keys_iff {κ : Type} [DecidableEq κ] {C : List ℕ} {keys : List κ}
    (hk : keys.Nodup) (vote : κ → List (ℕ × ℕ)) (c : ℕ) :
    PossibleWinnerBordaFeasible (C, keys.map vote, c) ↔
      ∃ Q : κ → List ℕ, (∀ q ∈ keys, (Q q).Perm C) ∧
        (∀ q ∈ keys, ∀ a b, (a, b) ∈ vote q → (Q q).idxOf a < (Q q).idxOf b) ∧
        ∀ a ∈ C, a ≠ c → ∑ q ∈ keys.toFinset, (C.length - 1 - (Q q).idxOf a) <
          ∑ q ∈ keys.toFinset, (C.length - 1 - (Q q).idxOf c) := by
  let i : PossibleWinnerBordaInstance := (C, keys.map vote, c)
  have hlt (v : Voter i) : v.val < keys.length := by simpa [i] using v.isLt
  let e : Voter i → κ := fun v => keys[v.val]'(hlt v)
  have hsum (f : κ → ℕ) : ∑ v, f (e v) = ∑ q ∈ keys.toFinset, f q := by
    refine Finset.sum_bij (fun v _ => e v) (fun v _ => List.mem_toFinset.mpr (List.getElem_mem _))
      (fun v _ w _ h => Fin.ext ((hk.getElem_inj_iff).mp h)) (fun q hq => ?_) (fun _ _ => rfl)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hq)
    exact ⟨⟨j, by simpa [i] using hj⟩, Finset.mem_univ _, rfl⟩
  have hall {p : κ → Prop} : (∀ v, p (e v)) ↔ ∀ q ∈ keys, p q := by
    refine ⟨fun hp q hq => ?_, fun hp v => hp _ (List.getElem_mem _)⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact hp ⟨j, by simpa [i] using hj⟩
  have hvote (v : Voter i) (a b : ℕ) : Pref i v a b ↔ (a, b) ∈ vote (e v) := by
    simp [Pref, i, e]
  have key (P : Voter i → List ℕ) (Q : κ → List ℕ) (h : ∀ v, P v = Q (e v)) :
      ((∀ v, (P v).Perm C) ∧ (∀ v a b, Pref i v a b → (P v).idxOf a < (P v).idxOf b) ∧
        ∀ a ∈ C, a ≠ c → bordaScore i P a < bordaScore i P c) ↔
      ((∀ q ∈ keys, (Q q).Perm C) ∧
        (∀ q ∈ keys, ∀ a b, (a, b) ∈ vote q → (Q q).idxOf a < (Q q).idxOf b) ∧
        ∀ a ∈ C, a ≠ c → ∑ q ∈ keys.toFinset, (C.length - 1 - (Q q).idxOf a) <
          ∑ q ∈ keys.toFinset, (C.length - 1 - (Q q).idxOf c)) := by
    have hs (a : ℕ) : bordaScore i P a = ∑ q ∈ keys.toFinset, (C.length - 1 - (Q q).idxOf a) := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun v _ => by rw [h v]
    simp only [hs, h, hvote]
    rw [hall (p := fun q => (Q q).Perm C),
      hall (p := fun q => ∀ a b, (a, b) ∈ vote q → (Q q).idxOf a < (Q q).idxOf b)]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨fun q => if h : q ∈ keys then P ⟨keys.idxOf q, by
      simpa [i] using List.idxOf_lt_length_iff.mpr h⟩ else [], (key P _ fun v => ?_).mp hP⟩
    have hm : e v ∈ keys := List.getElem_mem _
    have hv : keys.idxOf (e v) = v.val := hk.idxOf_getElem _ (hlt v)
    simp only [hm, dite_true]
    exact congrArg P (Fin.ext hv.symm)
  · rintro ⟨Q, hQ⟩
    exact ⟨fun v => Q (e v), (key _ Q fun _ => rfl).mpr hQ⟩

/-! ### The election -/

section Election

variable (V N F : ℕ) (met : ℕ → ℕ → ℕ → Bool)

-- The alternatives are `0`, which is to win; a selector `v + 1` for each `v < V`; the clauses, the
-- `N` numbers after `V`; and the fillers, the `F` numbers after `V + N`. The test `met a v k` says
-- that option `k` of `v` meets the clause `a`.
private def size : ℕ := V + N + 1 + F

-- The place of `a` when `0`, the selectors and the clauses that option `k` of `v` does not meet
-- come first, then the clauses that it meets, then the fillers, each group in increasing order.
private def rank (v k a : ℕ) : ℕ :=
  if V + N < a then a + N + 2 else if met a v k then a + N + 1 else a

-- Each option `k` of each `v < V` has an open voter `(v, k, false)` and a closed voter
-- `(v, k, true)`. A voter gives every alternative an interval of places from `lo` to `hi`, and
-- prefers `a` to `b` when the interval of `a` ends before that of `b` starts. All intervals are
-- single places but one: the open voter may put the selector `v + 1` anywhere after `0`, the other
-- selectors and the clauses that the option does not meet. The closed voter puts this selector
-- first, then the other alternatives in the opposite order, except that the fillers stay last.
private def lo (q : ℕ × ℕ × Bool) (a : ℕ) : ℕ :=
  if q.2.2 then
    if V + N < a then a + N + 2
    else if a = q.1 + 1 then 0 else V + 2 * N + 2 - rank V N met q.1 q.2.1 a
  else if a = q.1 + 1 then V + N + 1 else rank V N met q.1 q.2.1 a

private def hi (q : ℕ × ℕ × Bool) (a : ℕ) : ℕ :=
  if !q.2.2 && decide (a = q.1 + 1) then V + 2 * N + F + 3 else lo V N met q a

private def vote (q : ℕ × ℕ × Bool) : List (ℕ × ℕ) :=
  (List.range (size V N F) ×ˢ List.range (size V N F)).filter fun e =>
    decide (hi V N F met q e.1 < lo V N met q e.2)

private def voters (K : ℕ) : List (ℕ × ℕ × Bool) :=
  List.range V ×ˢ (List.range K ×ˢ [false, true])

private def election (K : ℕ) : PossibleWinnerBordaInstance :=
  (List.range (size V N F), (voters V K).map (vote V N F met), 0)

variable {V N F met}

private theorem mem_vote {q : ℕ × ℕ × Bool} {a b : ℕ} : (a, b) ∈ vote V N F met q ↔
    a < size V N F ∧ b < size V N F ∧ hi V N F met q a < lo V N met q b := by
  simp [vote, List.mem_product, and_assoc]

private theorem mem_voters {K : ℕ} {q : ℕ × ℕ × Bool} : q ∈ voters V K ↔ q.1 < V ∧ q.2.1 < K := by
  obtain ⟨v, k, s⟩ := q
  simp [voters, List.mem_product]

private theorem lo_le_hi {q : ℕ × ℕ × Bool} (hq : q.1 < V) (a : ℕ) :
    lo V N met q a ≤ hi V N F met q a := by
  obtain ⟨v, k, s⟩ := q
  cases s
  · simp only [hi, lo, Bool.false_eq_true, Bool.not_false, Bool.true_and, ite_false,
      decide_eq_true_eq]
    split_ifs <;> omega
  · simp [hi]

private theorem election_wellFormed (K : ℕ) : WellFormed (election V N F met K) := by
  refine ⟨List.nodup_range, List.mem_range.mpr (by simp [size, election]), fun O hO e he => ?_,
    fun i => ?_⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hO
    obtain ⟨h₁, h₂, -⟩ := mem_vote.mp he
    exact ⟨List.mem_range.mpr h₁, List.mem_range.mpr h₂⟩
  · obtain ⟨q, hq, he⟩ := List.mem_map.mp (List.get_mem (election V N F met K).2.1 i)
    have hle := lo_le_hi (N := N) (F := F) (met := met) (mem_voters.mp hq).1
    have hp (a b : ℕ) : Pref (election V N F met K) i a b ↔
        a < size V N F ∧ b < size V N F ∧ hi V N F met q a < lo V N met q b := by
      rw [Pref, ← he, mem_vote]
    refine { irrefl := fun a h => ?_, trans := fun a b c h₁ h₂ => ?_ }
    · exact ((hp a a).mp h).2.2.not_ge (hle a)
    · obtain ⟨ha, -, h₁⟩ := (hp a b).mp h₁
      obtain ⟨-, hc, h₂⟩ := (hp b c).mp h₂
      exact (hp a c).mpr ⟨ha, hc, h₁.trans_le ((hle b).trans h₂.le)⟩

/-! ### The points given by the two voters of an option -/

section Pair

variable {v k : ℕ} {α β : List ℕ} (hv : v < V)
  (hmet : ∀ a, met a v k = true → V < a ∧ a ≤ V + N)
  (hα : α.Perm (List.range (size V N F))) (hβ : β.Perm (List.range (size V N F)))
  (hα' : ∀ a b, (a, b) ∈ vote V N F met (v, k, false) → α.idxOf a < α.idxOf b)
  (hβ' : ∀ a b, (a, b) ∈ vote V N F met (v, k, true) → β.idxOf a < β.idxOf b)

include hv hmet hα' in
private theorem open_filler {a b : ℕ} (ha : a ≤ V + N) (hav : a ≠ v + 1) (hb : V + N < b)
    (hb' : b < size V N F) : α.idxOf a < α.idxOf b := by
  refine hα' a b (mem_vote.mpr ⟨by omega, hb', ?_⟩)
  have := hmet a
  simp only [hi, lo, rank, Bool.false_eq_true, Bool.not_false, Bool.true_and, hav, decide_false,
    ite_false, hb, ite_true]
  split_ifs <;> omega

include hv hα' in
private theorem open_unmet {a : ℕ} (ha : a ≤ V + N) (hav : a ≠ v + 1) (hm : met a v k = false) :
    α.idxOf a < α.idxOf (v + 1) := by
  refine hα' a _ (mem_vote.mpr ⟨by unfold size; omega, by unfold size; omega, ?_⟩)
  simp only [hi, lo, rank, Bool.false_eq_true, Bool.not_false, Bool.true_and, hav, decide_false,
    ite_false, hm, ite_true]
  split_ifs <;> omega

include hv hα' in
private theorem met_of_above {a : ℕ} (ha : a ≤ V + N) (h : above α (v + 1) a ≠ 0) :
    met a v k = true := by
  have hlt := lt_of_above h
  by_contra hm
  have hav : a ≠ v + 1 := by rintro rfl; omega
  have := open_unmet hv hα' ha hav (by simpa using hm)
  omega

include hβ' in
private theorem closed_filler {a b : ℕ} (ha : a ≤ V + N) (hb : V + N < b)
    (hb' : b < size V N F) : β.idxOf a < β.idxOf b := by
  refine hβ' a b (mem_vote.mpr ⟨by omega, hb', ?_⟩)
  simp only [hi, lo, ha.not_gt, hb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_true,
    ite_false]
  split_ifs <;> omega

private theorem rank_le {a : ℕ} (ha : a ≤ V + N) : rank V N met v k a ≤ V + 2 * N + 1 := by
  unfold rank; split_ifs <;> omega

include hv hβ' in
private theorem closed_top {a : ℕ} (ha : a ≤ V + N) (hav : a ≠ v + 1) :
    β.idxOf (v + 1) < β.idxOf a := by
  refine hβ' _ a (mem_vote.mpr ⟨by unfold size; omega, by unfold size; omega, ?_⟩)
  have := rank_le (met := met) (v := v) (k := k) ha
  simp only [hi, lo, ha.not_gt, show ¬ V + N < v + 1 by omega, hav, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ite_true, ite_false]
  omega

include hmet hα hβ hα' hβ' in
-- The two voters disagree on any two alternatives other than the selector and the fillers.
private theorem split_pair {a b : ℕ} (ha : a ≤ V + N) (hav : a ≠ v + 1) (hb : b ≤ V + N)
    (hbv : b ≠ v + 1) (hab : a ≠ b) : above α a b + above β a b = 1 := by
  have hsa : a < size V N F := by unfold size; omega
  have hsb : b < size V N F := by unfold size; omega
  have h₁ := above_add hα hsa hab
  have h₂ := above_add hβ hsa hab
  have hra := rank_le (met := met) (v := v) (k := k) ha
  have hrb := rank_le (met := met) (v := v) (k := k) hb
  have hr : rank V N met v k a ≠ rank V N met v k b := by
    simp only [rank, ha.not_gt, hb.not_gt, ite_false]
    split_ifs with h h' h'
    · omega
    · have := hmet a h; omega
    · have := hmet b h'; omega
    · exact hab
  have hopen {c d : ℕ} (hc : c < size V N F) (hd : d < size V N F) (hcv : c ≠ v + 1)
      (hdv : d ≠ v + 1) (h : rank V N met v k c < rank V N met v k d) : above α c d = 1 :=
    above_of_lt (hα' c d (mem_vote.mpr ⟨hc, hd, by simpa [hi, lo, hcv, hdv] using h⟩))
  have hclosed {c d : ℕ} (hc : c ≤ V + N) (hd : d ≤ V + N) (hcv : c ≠ v + 1) (hdv : d ≠ v + 1)
      (h : rank V N met v k d < rank V N met v k c) (hr : rank V N met v k c ≤ V + 2 * N + 1) :
      above β c d = 1 :=
    above_of_lt (hβ' c d (mem_vote.mpr ⟨by unfold size; omega, by unfold size; omega, by
      simp only [hi, lo, hcv, hdv, hc.not_gt, hd.not_gt, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ite_true, ite_false]
      omega⟩))
  rcases Nat.lt_or_gt_of_ne hr with h | h
  · rw [hopen hsa hsb hav hbv h]
    rw [hclosed hb ha hbv hav h hrb] at h₂
    omega
  · rw [hclosed ha hb hav hbv h hra]
    rw [hopen hsb hsa hbv hav h] at h₁
    omega

include hv hmet hα hβ hα' hβ' in
-- `0`, the other selectors and the clauses get a common total, less one point if the open voter
-- puts the selector above them.
private theorem points_other {a : ℕ} (ha : a ≤ V + N) (hav : a ≠ v + 1) :
    ∑ b ∈ Finset.range (size V N F), above α a b + ∑ b ∈ Finset.range (size V N F), above β a b +
      above α (v + 1) a = V + N + 2 * F := by
  have hsa : a < size V N F := by unfold size; omega
  rw [← Finset.sum_add_distrib, size, Finset.sum_range_add _ (V + N + 1) F]
  have h₁ : ∑ b ∈ Finset.range (V + N + 1), (above α a b + above β a b +
      ((if b = a then 1 else 0) + if b = v + 1 then above α (v + 1) a else 0)) =
      (V + N + 1) * 1 := by
    refine sum_range_eq fun b hb => ?_
    by_cases hba : b = a
    · subst hba
      simp [above_self, hav]
    · by_cases hbv : b = v + 1
      · subst hbv
        have e₁ := above_add hα hsa hav
        rw [above_of_gt (closed_top hv hβ' ha hav), ite_eq_right hba, ite_eq_left rfl]
        omega
      · rw [split_pair hmet hα hβ hα' hβ' ha hav (by omega) hbv (Ne.symm hba), ite_eq_right hba,
          ite_eq_right hbv]
  have h₂ : ∑ i ∈ Finset.range F, (above α a (V + N + 1 + i) + above β a (V + N + 1 + i)) =
      F * 2 := sum_range_eq fun i hi => by
    rw [above_of_lt (open_filler hv hmet hα' ha hav (by omega) (by unfold size; omega)),
      above_of_lt (closed_filler hβ' ha (by omega) (by unfold size; omega))]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun b => if b = a then 1 else 0),
    Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
    ite_eq_left (Finset.mem_range.mpr (by omega))] at h₁
  omega

include hv hα hβ' in
-- The selector gets the common total, plus a point for each alternative other than a filler that
-- the open voter puts below it, and less a point for each filler that this voter puts above it.
private theorem points_selector :
    ∑ b ∈ Finset.range (size V N F), above α (v + 1) b +
        ∑ b ∈ Finset.range (size V N F), above β (v + 1) b +
      ∑ i ∈ Finset.range F, above α (V + N + 1 + i) (v + 1) =
    V + N + 2 * F + ∑ b ∈ Finset.range (V + N + 1), above α (v + 1) b := by
  rw [size, Finset.sum_range_add _ (V + N + 1) F, Finset.sum_range_add _ (V + N + 1) F]
  have h₁ : ∑ b ∈ Finset.range (V + N + 1), (above β (v + 1) b + if b = v + 1 then 1 else 0) =
      (V + N + 1) * 1 := sum_range_eq fun b hb => by
    by_cases hbv : b = v + 1
    · simp [hbv, above_self]
    · rw [above_of_lt (closed_top hv hβ' (by omega) hbv), ite_eq_right hbv]
  have h₂ : ∑ i ∈ Finset.range F, above β (v + 1) (V + N + 1 + i) = F * 1 :=
    sum_range_eq fun i hi =>
      above_of_lt (closed_filler hβ' (by omega) (by omega) (by unfold size; omega))
  have h₃ : ∑ i ∈ Finset.range F, (above α (v + 1) (V + N + 1 + i) +
      above α (V + N + 1 + i) (v + 1)) = F * 1 :=
    sum_range_eq fun i hi => above_add hα (by unfold size; omega) (by omega)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (by omega))] at h₁
  rw [Finset.sum_add_distrib] at h₃
  omega

include hv hmet hα' hβ' in
-- A filler gets less than the common total.
private theorem points_filler {z : ℕ} (hz : V + N < z) (hz' : z < size V N F) :
    ∑ b ∈ Finset.range (size V N F), above α z b + ∑ b ∈ Finset.range (size V N F), above β z b <
      V + N + 2 * F := by
  rw [← Finset.sum_add_distrib, size, Finset.sum_range_add _ (V + N + 1) F]
  have h₁ : ∑ b ∈ Finset.range (V + N + 1), (above α z b + above β z b) ≤
      ∑ b ∈ Finset.range (V + N + 1), if b = v + 1 then 1 else 0 := by
    refine Finset.sum_le_sum fun b hb => ?_
    have hb' : b ≤ V + N := by have := Finset.mem_range.mp hb; omega
    rw [above_of_gt (closed_filler hβ' hb' hz hz')]
    split_ifs with hbv
    · exact above_le α z b
    · rw [above_of_gt (open_filler hv hmet hα' hb' hbv hz hz')]
  obtain ⟨j, rfl⟩ : ∃ j, z = V + N + 1 + j := ⟨z - (V + N + 1), by omega⟩
  have hj : j < F := by unfold size at hz'; omega
  have h₂ : ∑ i ∈ Finset.range F, (above α (V + N + 1 + j) (V + N + 1 + i) +
      above β (V + N + 1 + j) (V + N + 1 + i) + if i = j then 2 else 0) ≤ F • 2 := by
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans (by rw [Finset.card_range])
    split_ifs with hij
    · simp [hij, above_self]
    · have := above_le α (V + N + 1 + j) (V + N + 1 + i)
      have := above_le β (V + N + 1 + j) (V + N + 1 + i)
      omega
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj),
    smul_eq_mul] at h₂
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))] at h₁
  omega

end Pair

/-! ### When `0` can win -/

section Profile

variable {K : ℕ} {Q : ℕ × ℕ × Bool → List ℕ}
  (hmet : ∀ a v k, k < K → met a v k = true → V < a ∧ a ≤ V + N)
  (hQ : ∀ q ∈ voters V K, (Q q).Perm (List.range (size V N F)))
  (hQ' : ∀ q ∈ voters V K, ∀ a b, (a, b) ∈ vote V N F met q → (Q q).idxOf a < (Q q).idxOf b)

include hQ in
private theorem score_eq_sum {a : ℕ} (ha : a < size V N F) :
    ∑ q ∈ (voters V K).toFinset, (size V N F - 1 - (Q q).idxOf a) =
      ∑ v ∈ Finset.range V, ∑ k ∈ Finset.range K,
        (∑ b ∈ Finset.range (size V N F), above (Q (v, k, false)) a b +
          ∑ b ∈ Finset.range (size V N F), above (Q (v, k, true)) a b) := by
  have : (voters V K).toFinset =
      Finset.range V ×ˢ (Finset.range K ×ˢ ({false, true} : Finset Bool)) := by
    ext ⟨v, k, s⟩
    simp [mem_voters]
  rw [this, Finset.sum_product]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hm (s : Bool) : (v, k, s) ∈ voters V K :=
    mem_voters.mpr ⟨Finset.mem_range.mp hv, Finset.mem_range.mp hk⟩
  rw [Finset.sum_pair (by decide), points_eq_sum (hQ _ (hm _)) ha, points_eq_sum (hQ _ (hm _)) ha]

include hmet hQ hQ' in
private theorem score_other {a : ℕ} (ha : a ≤ V + N) (hav : a = 0 ∨ V < a) :
    ∑ q ∈ (voters V K).toFinset, (size V N F - 1 - (Q q).idxOf a) +
        ∑ v ∈ Finset.range V, ∑ k ∈ Finset.range K, above (Q (v, k, false)) (v + 1) a =
      V * (K * (V + N + 2 * F)) := by
  rw [score_eq_sum hQ (by unfold size; omega), ← Finset.sum_add_distrib]
  refine sum_range_eq fun v hv => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_range_eq fun k hk => ?_
  have hm (s : Bool) : (v, k, s) ∈ voters V K := mem_voters.mpr ⟨hv, hk⟩
  exact points_other hv (fun a => hmet a v k hk) (hQ _ (hm _)) (hQ _ (hm _)) (hQ' _ (hm _))
    (hQ' _ (hm _)) ha (by omega)

include hmet hQ hQ' in
private theorem score_selector {w : ℕ} (hw : w < V) :
    ∑ q ∈ (voters V K).toFinset, (size V N F - 1 - (Q q).idxOf (w + 1)) +
        ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range F,
          above (Q (w, k, false)) (V + N + 1 + i) (w + 1) =
      V * (K * (V + N + 2 * F)) + ∑ k ∈ Finset.range K, ∑ b ∈ Finset.range (V + N + 1),
        above (Q (w, k, false)) (w + 1) b := by
  have hm {v k : ℕ} (hv : v < V) (hk : k < K) (s : Bool) : (v, k, s) ∈ voters V K :=
    mem_voters.mpr ⟨hv, hk⟩
  rw [score_eq_sum hQ (by unfold size; omega), ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hw)]
  have h₁ : ∑ k ∈ Finset.range K, (∑ b ∈ Finset.range (size V N F),
      above (Q (w, k, false)) (w + 1) b + ∑ b ∈ Finset.range (size V N F),
        above (Q (w, k, true)) (w + 1) b + ∑ i ∈ Finset.range F,
          above (Q (w, k, false)) (V + N + 1 + i) (w + 1)) =
      ∑ k ∈ Finset.range K, (V + N + 2 * F + ∑ b ∈ Finset.range (V + N + 1),
        above (Q (w, k, false)) (w + 1) b) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    exact points_selector hw (hQ _ (hm hw hk' _)) (hQ' _ (hm hw hk' _))
  have h₂ : ∑ v ∈ (Finset.range V).erase w, ∑ k ∈ Finset.range K,
      (∑ b ∈ Finset.range (size V N F), above (Q (v, k, false)) (w + 1) b +
        ∑ b ∈ Finset.range (size V N F), above (Q (v, k, true)) (w + 1) b) =
      (V - 1) * (K * (V + N + 2 * F)) := by
    rw [Finset.sum_congr rfl fun v hv => ?_, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_range.mpr hw), Finset.card_range, smul_eq_mul]
    obtain ⟨hvw, hv⟩ := Finset.mem_erase.mp hv
    rw [Finset.mem_range] at hv
    refine sum_range_eq fun k hk => ?_
    rw [← points_other hv (fun a => hmet a v k hk) (hQ _ (hm hv hk _)) (hQ _ (hm hv hk _))
      (hQ' _ (hm hv hk _)) (hQ' _ (hm hv hk _)) (a := w + 1) (by omega) (by omega), eq_comm,
      Nat.add_eq_left]
    by_contra hne
    have := hmet _ _ _ hk (met_of_above hv (hQ' _ (hm hv hk _)) (by omega) hne)
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun _ => V + N + 2 * F),
    Finset.sum_const, Finset.card_range, smul_eq_mul] at h₁
  have hV : V * (K * (V + N + 2 * F)) =
      (V - 1) * (K * (V + N + 2 * F)) + K * (V + N + 2 * F) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  omega

include hmet hQ' hQ in
private theorem score_filler (hV : 0 < V) (hK : 0 < K) {z : ℕ} (hz : V + N < z)
    (hz' : z < size V N F) :
    ∑ q ∈ (voters V K).toFinset, (size V N F - 1 - (Q q).idxOf z) <
      V * (K * (V + N + 2 * F)) := by
  have hR : V * (K * (V + N + 2 * F)) =
      ∑ v ∈ Finset.range V, ∑ k ∈ Finset.range K, (V + N + 2 * F) := by simp
  rw [score_eq_sum hQ hz', hR]
  refine Finset.sum_lt_sum_of_nonempty (by simpa using hV.ne') fun v hv =>
    Finset.sum_lt_sum_of_nonempty (by simpa using hK.ne') fun k hk => ?_
  rw [Finset.mem_range] at hv hk
  have hm (s : Bool) : (v, k, s) ∈ voters V K := mem_voters.mpr ⟨hv, hk⟩
  exact points_filler hv (fun a => hmet a v k hk) (hQ' _ (hm _)) (hQ' _ (hm _)) hz hz'

end Profile

-- `0` can win exactly when each `v` can give up one of its options so that every clause is still
-- met by an option that is not given up.
private theorem election_feasible_iff {K : ℕ} (hV : 0 < V) (hK : 0 < K) (hF : K * N < F)
    (hmet : ∀ a v k, k < K → met a v k = true → V < a ∧ a ≤ V + N) :
    PossibleWinnerBordaFeasible (election V N F met K) ↔
      ∃ d : ℕ → ℕ, (∀ v < V, d v < K) ∧ ∀ a, V < a → a ≤ V + N →
        ∃ v < V, ∃ k < K, met a v k = true ∧ d v ≠ k := by
  have hnd : (voters V K).Nodup := List.nodup_range.product (List.nodup_range.product (by decide))
  have hm {v k : ℕ} (hv : v < V) (hk : k < K) (s : Bool) : (v, k, s) ∈ voters V K :=
    mem_voters.mpr ⟨hv, hk⟩
  rw [election, feasible_keys_iff hnd, List.length_range]
  constructor
  · rintro ⟨Q, hQ, hQ', hwin⟩
    have h0 := score_other hmet hQ hQ' (a := 0) (by omega) (Or.inl rfl)
    have hd (v : ℕ) (hv : v < V) : ∃ k < K, ∃ z, V + N < z ∧ z < size V N F ∧
        (Q (v, k, false)).idxOf z < (Q (v, k, false)).idxOf (v + 1) := by
      have hw := hwin (v + 1) (List.mem_range.mpr (by unfold size; omega)) (by omega)
      have hs := score_selector hmet hQ hQ' hv
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.range K)
        (f := fun k => ∑ i ∈ Finset.range F, above (Q (v, k, false)) (V + N + 1 + i) (v + 1))
        (by omega)
      obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk'
      rw [Finset.mem_range] at hk hi
      exact ⟨k, hk, V + N + 1 + i, by omega, by unfold size; omega, lt_of_above hi'⟩
    choose! d hdK z hz hz' hzd using hd
    refine ⟨d, hdK, fun a ha ha' => ?_⟩
    have hw := hwin a (List.mem_range.mpr (by unfold size; omega)) (by omega)
    have hs := score_other hmet hQ hQ' ha' (Or.inr ha)
    obtain ⟨v, hv, hv'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.range V)
      (f := fun v => ∑ k ∈ Finset.range K, above (Q (v, k, false)) (v + 1) a) (by omega)
    obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv'
    rw [Finset.mem_range] at hv hk
    refine ⟨v, hv, k, hk, met_of_above hv (hQ' _ (hm hv hk _)) ha' hk', ?_⟩
    rintro rfl
    have h₁ := lt_of_above hk'
    have h₂ := hzd v hv
    have h₃ := open_filler hv (fun a => hmet a v _ hk) (hQ' _ (hm hv hk _)) ha' (by omega)
      (hz v hv) (hz' v hv)
    omega
  · rintro ⟨d, hd, hall⟩
    -- The open voter of the option given up by `v` puts the selector of `v` last.
    let key : ℕ × ℕ × Bool → ℕ → ℕ := fun q a =>
      if q.2.2 = false ∧ a = q.1 + 1 ∧ q.2.1 = d q.1 then V + 2 * N + F + 3 else lo V N met q a
    choose Q hQ hQkey using fun q => exists_ranking (size V N F) (key q)
    have hQ' : ∀ q ∈ voters V K, ∀ a b, (a, b) ∈ vote V N F met q →
        (Q q).idxOf a < (Q q).idxOf b := by
      intro q hq a b hab
      obtain ⟨ha, hb, hlt⟩ := mem_vote.mp hab
      have hv := (mem_voters.mp hq).1
      refine hQkey q a ha b hb (lt_of_le_of_lt ?_ (hlt.trans_le ?_)) <;> dsimp only [key] <;>
        split_ifs with h
      · simp [hi, h.1, h.2.1]
      · exact lo_le_hi hv a
      · simp only [lo, h.1, h.2.1, Bool.false_eq_true, ite_false, ite_true]
        omega
      · exact le_rfl
    have h0 := score_other hmet (fun q _ => hQ q) hQ' (a := 0) (by omega) (Or.inl rfl)
    rw [Finset.sum_eq_zero (s := Finset.range V) fun v hv => Finset.sum_eq_zero fun k hk => ?_,
      Nat.add_zero] at h0
    swap
    · rw [Finset.mem_range] at hv hk
      by_contra hne
      have := hmet _ _ _ hk (met_of_above hv (hQ' _ (hm hv hk _)) (by omega) hne)
      omega
    refine ⟨Q, fun q _ => hQ q, hQ', fun a ha ha0 => ?_⟩
    have ha' := List.mem_range.mp ha
    rw [h0]
    by_cases hz : V + N < a
    · exact score_filler hmet (fun q _ => hQ q) hQ' hV hK hz ha'
    by_cases hVa : V < a
    · -- A clause: the open voter of an option that meets it puts the selector above it.
      have hs := score_other hmet (fun q _ => hQ q) hQ' (not_lt.mp hz) (Or.inr hVa)
      obtain ⟨v, hv, k, hk, hak, hdk⟩ := hall a hVa (not_lt.mp hz)
      have hpos : above (Q (v, k, false)) (v + 1) a = 1 := by
        refine above_of_lt (hQkey (v, k, false) _ (by unfold size; omega) _ ha' ?_)
        simp only [key, lo, rank, hdk.symm, hz, hak, show a ≠ v + 1 by omega, and_false,
          Bool.false_eq_true, ite_false, ite_true]
        omega
      have h₁ := Finset.single_le_sum (f := fun k => above (Q (v, k, false)) (v + 1) a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
      have h₂ := Finset.single_le_sum
        (f := fun v => ∑ k ∈ Finset.range K, above (Q (v, k, false)) (v + 1) a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hv)
      omega
    · -- A selector: at most `K * N` clauses are below it, and `F` fillers are above it.
      obtain ⟨w, rfl⟩ : ∃ w, a = w + 1 := ⟨a - 1, by omega⟩
      have hw : w < V := by omega
      have hs := score_selector hmet (fun q _ => hQ q) hQ' hw
      have hup : ∑ k ∈ Finset.range K, ∑ b ∈ Finset.range (V + N + 1),
          above (Q (w, k, false)) (w + 1) b ≤ K * N := by
        refine (Finset.sum_le_card_nsmul _ _ N fun k hk => ?_).trans (by simp)
        rw [show V + N + 1 = V + 1 + N by omega, Finset.sum_range_add, Finset.sum_eq_zero,
          Nat.zero_add]
        · exact (Finset.sum_le_card_nsmul _ _ 1 fun i _ => above_le _ _ _).trans (by simp)
        · intro b hb
          rw [Finset.mem_range] at hb hk
          by_contra hne
          have := hmet _ _ _ hk (met_of_above hw (hQ' _ (hm hw hk _)) (by omega) hne)
          omega
      have hdn : ∑ i ∈ Finset.range F, above (Q (w, d w, false)) (V + N + 1 + i) (w + 1) =
          F * 1 := sum_range_eq fun i hi => by
        refine above_of_lt (hQkey _ _ (by unfold size; omega) _ (by unfold size; omega) ?_)
        simp only [key, lo, rank, show V + N + 1 + i ≠ w + 1 by omega,
          show V + N < V + N + 1 + i by omega, and_false, false_and, and_self,
          Bool.false_eq_true, ite_false, ite_true]
        omega
      have := Finset.single_le_sum
        (f := fun k => ∑ i ∈ Finset.range F, above (Q (w, k, false)) (V + N + 1 + i) (w + 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (hd w hw))
      omega

end Election

/-! ### The election of a graph -/

section Graph

open Cslib.Complexity.Karp (ColProper)

-- The vertices are the numbers below `V`, and the options of a vertex are the colors `0, 1, 2`. The
-- clause `V + 1 + (3 * i + k)`, for the edge of index `i` and the color `k`, is met by option `k`
-- of the two ends of the edge: not both have color `k`.
private def edgeMet (V : ℕ) (es : List (ℕ × ℕ)) (a v k : ℕ) : Bool :=
  es.zipIdx.any fun e => decide (a = V + 1 + (3 * e.2 + k)) &&
    (decide (e.1.1 = v) || decide (e.1.2 = v))

-- The election of the graph with the given edges, with one vertex for each bit of `x.1`.
private def graphElection (x : List Bool × List (ℕ × ℕ)) : PossibleWinnerBordaInstance :=
  election x.1.length (3 * x.2.length) (9 * x.2.length + 1) (edgeMet x.1.length x.2) 3

private theorem graphElection_wellFormed (x : List Bool × List (ℕ × ℕ)) :
    WellFormed (graphElection x) := election_wellFormed 3

private theorem edgeMet_iff {V : ℕ} {es : List (ℕ × ℕ)} {a v k : ℕ} : edgeMet V es a v k = true ↔
    ∃ i e, es[i]? = some e ∧ a = V + 1 + (3 * i + k) ∧ (e.1 = v ∨ e.2 = v) := by
  simp only [edgeMet, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e, i⟩, he, h⟩
    exact ⟨i, e, List.mem_zipIdx_iff_getElem?.mp he, h⟩
  · rintro ⟨i, e, he, h⟩
    exact ⟨(e, i), List.mem_zipIdx_iff_getElem?.mpr he, h⟩

private theorem graphElection_feasible_iff {u : List Bool} {es : List (ℕ × ℕ)}
    (hu : 0 < u.length) (hb : ∀ e ∈ es, e.1 < u.length ∧ e.2 < u.length) :
    PossibleWinnerBordaFeasible (graphElection (u, es)) ↔ ∃ f, ColProper f es := by
  have hmet : ∀ a v k, k < 3 → edgeMet u.length es a v k = true →
      u.length < a ∧ a ≤ u.length + 3 * es.length := by
    intro a v k hk h
    obtain ⟨i, e, he, rfl, -⟩ := edgeMet_iff.mp h
    have := (List.getElem?_eq_some_iff.mp he).1
    omega
  rw [graphElection, election_feasible_iff hu (by decide) (by dsimp only; omega) hmet]
  constructor
  · rintro ⟨d, hd, hall⟩
    refine ⟨fun v => ⟨d v % 3, Nat.mod_lt _ (by decide)⟩, fun e he hc => ?_⟩
    have h₁ := hd _ (hb e he).1
    have h₂ := hd _ (hb e he).2
    have hc' : d e.1 = d e.2 := by
      have : d e.1 % 3 = d e.2 % 3 := congrArg Fin.val hc
      omega
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨v, -, k, hk, hm, hne⟩ := hall (u.length + 1 + (3 * i + d es[i].1)) (by omega)
      (by omega)
    obtain ⟨i', e', he', ha, hv⟩ := edgeMet_iff.mp hm
    obtain ⟨rfl, rfl⟩ : i' = i ∧ k = d es[i].1 := by omega
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at he'
    subst he'
    rcases hv with rfl | rfl
    · exact hne rfl
    · exact hne hc'.symm
  · rintro ⟨f, hf⟩
    refine ⟨fun v => f v, fun v _ => (f v).isLt, fun a ha ha' => ?_⟩
    obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < 3 ∧ a = u.length + 1 + (3 * i + k) :=
      ⟨(a - u.length - 1) / 3, (a - u.length - 1) % 3, Nat.mod_lt _ (by decide), by omega⟩
    have hi : i < es.length := by omega
    have hmem := List.getElem_mem hi
    have hm (v : ℕ) (hv : es[i].1 = v ∨ es[i].2 = v) :
        edgeMet u.length es (u.length + 1 + (3 * i + k)) v k = true :=
      edgeMet_iff.mpr ⟨i, es[i], List.getElem?_eq_getElem hi, rfl, hv⟩
    by_cases h : (f es[i].1 : ℕ) = k
    · exact ⟨_, (hb _ hmem).2, k, hk, hm _ (Or.inr rfl), fun h' =>
        hf _ hmem (Fin.ext (h.trans h'.symm))⟩
    · exact ⟨_, (hb _ hmem).1, k, hk, hm _ (Or.inl rfl), h⟩

end Graph

/-! ### Polynomial time -/

section Poly

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open PolyRaw (fst snd snd_fst snd_snd pair const natAdd natMul natSub)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem polyIf {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyRaw fun a => decide (p a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if p a then f a else g a :=
  (PolyRaw.ite hp hf hg).congr fun a => by by_cases h : p a <;> simp [h]

private theorem polyProduct {l : α → List β} {m : α → List γ} (hl : PolyRaw l) (hm : PolyRaw m) :
    PolyRaw fun a => l a ×ˢ m a :=
  PolyRaw.listFlatMap (f := fun a b => (m a).map (Prod.mk b)) hl
    (PolyRaw.listMap (f := fun (q : α × β) c => (q.2, c)) (fst.comp hm)
      (pair (fst.comp snd) snd))

section Places

variable {x : α → List Bool × List (ℕ × ℕ)} {v k a : α → ℕ} {q : α → ℕ × ℕ × Bool}
  (hx : PolyRaw x) (hv : PolyRaw v) (hk : PolyRaw k) (ha : PolyRaw a) (hq : PolyRaw q)

include hx in
private theorem polyV : PolyRaw fun c => (x c).1.length := (hx.comp fst).comp PolyRaw.length

include hx in
private theorem polyN : PolyRaw fun c => 3 * (x c).2.length :=
  natMul (const 3) ((hx.comp snd).comp PolyRaw.length)

include hx in
private theorem polyF : PolyRaw fun c => 9 * (x c).2.length + 1 :=
  natAdd (natMul (const 9) ((hx.comp snd).comp PolyRaw.length)) (const 1)

include hx hv hk ha in
private theorem polyRank : PolyRaw fun c => rank (x c).1.length (3 * (x c).2.length)
    (edgeMet (x c).1.length (x c).2) (v c) (k c) (a c) := by
  have hmet : PolyRaw fun c => edgeMet (x c).1.length (x c).2 (a c) (v c) (k c) :=
    polyAny ((hx.comp snd).comp PolyRaw.zipIdx)
      ((polyEq (fst.comp ha) (natAdd (natAdd (polyV (fst.comp hx)) (const 1))
        (natAdd (natMul (const 3) (snd.comp snd)) (fst.comp hk)))).boolOp and
        ((polyEq ((snd.comp fst).comp fst) (fst.comp hv)).boolOp or
          (polyEq ((snd.comp fst).comp snd) (fst.comp hv))))
  exact polyIf (polyLt (natAdd (polyV hx) (polyN hx)) ha) (natAdd (natAdd ha (polyN hx)) (const 2))
    (PolyRaw.ite hmet (natAdd (natAdd ha (polyN hx)) (const 1)) ha)

include hx hq ha in
private theorem polyLo : PolyRaw fun c => lo (x c).1.length (3 * (x c).2.length)
    (edgeMet (x c).1.length (x c).2) (q c) (a c) := by
  have hVN := natAdd (polyV hx) (polyN hx)
  have hrank := polyRank hx (hq.comp fst) (hq.comp snd_fst) ha
  have hsel := polyEq ha (natAdd (hq.comp fst) (const 1))
  exact PolyRaw.ite (hq.comp snd_snd)
    (polyIf (polyLt hVN ha) (natAdd (natAdd ha (polyN hx)) (const 2))
      (polyIf hsel (const 0)
        (natSub (natAdd (natAdd (polyV hx) (natMul (const 2) (polyN hx))) (const 2)) hrank)))
    (polyIf hsel (natAdd hVN (const 1)) hrank)

include hx hq ha in
private theorem polyHi : PolyRaw fun c => hi (x c).1.length (3 * (x c).2.length)
    (9 * (x c).2.length + 1) (edgeMet (x c).1.length (x c).2) (q c) (a c) :=
  PolyRaw.ite ((hq.comp snd_snd).boolOp (fun s t => !s && t)
      (polyEq ha (natAdd (hq.comp fst) (const 1))))
    (natAdd (natAdd (natAdd (polyV hx) (natMul (const 2) (polyN hx))) (polyF hx)) (const 3))
    (polyLo hx ha hq)

end Places

private theorem polyGraphElection : PolyRaw graphElection := by
  have hx : PolyRaw fun x : List Bool × List (ℕ × ℕ) => x := PolyRaw.id
  have hrange : PolyRaw fun x : List Bool × List (ℕ × ℕ) =>
      List.range (size x.1.length (3 * x.2.length) (9 * x.2.length + 1)) := by
    refine PolyRaw.range (natAdd (natAdd (natAdd (polyV hx) (polyN hx)) (const 1)) (polyF hx))
      (Polynomial.C 12 * Polynomial.X + Polynomial.C 2) fun x => ?_
    have h₁ := PolyRaw.length_le_encode_list x.1
    have h₂ := PolyRaw.length_le_encode_list x.2
    simp only [size, PolyRaw.encode_prod, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hvote : PolyRaw fun y : (List Bool × List (ℕ × ℕ)) × (ℕ × ℕ × Bool) =>
      vote y.1.1.length (3 * y.1.2.length) (9 * y.1.2.length + 1) (edgeMet y.1.1.length y.1.2)
        y.2 :=
    polyFilter (polyProduct (fst.comp hrange) (fst.comp hrange))
      (polyLt (polyHi (fst.comp fst) (snd.comp fst) (fst.comp snd))
        (polyLo (fst.comp fst) (snd.comp snd) (fst.comp snd)))
  exact pair hrange (pair (PolyRaw.listMap (polyProduct (fst.comp PolyRaw.rangeLength) (const _))
    hvote) (const 0))

end Poly

/-! ### The reduction -/

section Reduction

open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open GraphColoring.Hardness GraphColoring.Transducer

private theorem length_encodeE_ge (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 2 * es.length < (encodeE n es).length := by
  have h : 2 * es.length ≤ (es.flatMap fun e => List.replicate e.1 true ++
      false :: (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_replicate,
        List.length_nil] at ih ⊢
      omega
  simp only [encodeE, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- **SAT reduces to POSSIBLE WINNER for Borda.** The satisfiability problem
`Cslib.CookLevin.satDec` has a polynomial-time many-one reduction to `possibleWinnerBordaDec`. The
reduction is derived here. -/
public theorem satDec_polyManyOneRed_possibleWinnerBorda :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec possibleWinnerBordaDec := by
  obtain ⟨G, hG, he⟩ : PolyRaw fun x : List Bool × GraphColoring.GraphColoringInstance =>
      graphElection (x.1, x.2.2.1) :=
    (PolyRaw.pair PolyRaw.fst (PolyRaw.snd.comp PolyRaw.snd_fst)).comp polyGraphElection
  -- `convF` writes the graph of `reduceCol x` as an instance of GRAPH COLORING with three colors.
  -- The election has one vertex for each bit of `u x`, which is more than this graph has.
  let u := fun x => reduceCol x ++ reduceCol x
  have hu : IsPolyTime fun x => bitEncode (u x) :=
    (StreamScan.polyAppend isPolyTime_reduceCol isPolyTime_reduceCol).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  refine ⟨fun x => G (delimit (bitEncode (u x)) ++ convF (reduceCol x)),
    (FrameLoop.polyPack hu (isPolyTime_reduceCol.comp isPolyTime_convF)).comp hG, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hlen : n + 3 * es.length < (u x).length := by
    have := length_encodeE_ge n es
    simp only [u, hx, List.length_append]
    omega
  have hf := graphElection_feasible_iff (u := u x) (by omega) fun e he =>
    ⟨(hg e he).1.trans hlen, (hg e he).2.1.trans hlen⟩
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← graphColoringDec_target hb,
    ← PolyRaw.encode_pair, he, Bool.eq_iff_iff]
  simp only [possibleWinnerBordaDec, GraphColoring.graphColoringDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [and_iff_right hw, target, hf, and_iff_right (graphElection_wellFormed _)]
  exact colorable_iff_exists_colProper hg

end Reduction

end MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda
