/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option

/-!
# Greedy manipulation for score-based voting rules

One manipulator, all other ballots fixed. A rule is given by a score `S r a` of each candidate
`a` as a function of the manipulator's complete ballot `r`, listed best first. It is
*BTT monotone* when, for every two complete ballots, the set of candidates ranked below `a`
shrinking can only lower the score of `a`; reordering other candidates is allowed. A candidate
with maximal score is a (co-)winner.

`greedyManipulation` places the target first. For each next slot it scans the unplaced
candidates in a caller-supplied order and places the first candidate whose own score, on one
completion of the ballot with that candidate in the slot, is at most the target's score. It fails
when no candidate qualifies. The test compares the trial candidate with the target; it does not
ask whether the target wins the whole trial completion.

## Main results

* `greedyManipulation_sound`: when `enum` lists every candidate exactly once and the score
  is BTT-monotone, a returned list is a complete ballot making the target a co-winner.
* `greedyManipulation_isSome_iff`: for a BTT-monotone score with values in any linear order,
  greedy succeeds iff some complete ballot makes the target a co-winner;
  `greedyManipulation_isSome_iff_real` is the real-valued source statement.
* `bttMonotone_positionalTrialScore`, `bttMonotone_borda`, `bttMonotone_plurality`: positional
  scoring with an antitone vector, in particular Borda and plurality, is BTT monotone.
* `greedyManipulation_positional_iff`, `greedyManipulation_borda_iff`,
  `greedyManipulation_plurality_iff`: the same equivalence for the landed `winners`,
  `scoringScore` and `bordaScore`, over every strict ballot of the added voter.

This file states correctness only. It makes no claim about the number of score evaluations or
running time, and it does not assume that the score can be evaluated efficiently. Copeland and
maximin instances are not included here.

## References

* J. J. Bartholdi III, C. A. Tovey and M. A. Trick, *The computational difficulty of
  manipulating an election*, Social Choice and Welfare 6 (1989), 227–241, §3, Algorithm
  Greedy-Manipulation, Theorem 1 and its corollary.
  <https://www.cs.cmu.edu/~arielpro/15896s15/docs/BTT89.pdf>
* V. Conitzer and T. Walsh, *Barriers to manipulation in voting*, in *Handbook of Computational
  Social Choice*, Cambridge University Press, 2016, §6.4.1, Definition 6.1 and Theorem 6.4.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.SocialChoice

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)

/-! ### Complete ballots and the BTT conditions -/

/-- `r` lists every candidate exactly once, best first: a complete strict ballot. -/
def IsRanking {Alt : Type*} (r : List Alt) : Prop :=
  r.Nodup ∧ ∀ a, a ∈ r

/-- **BTT monotonicity**, below-set form. For complete ballots `r` and `r'`, if every candidate
ranked below `a` in `r` is also ranked below `a` in `r'`, then `a` scores at most as much under
`r` as under `r'`. Other candidates may be reordered arbitrarily; equal below-sets give equal
scores. -/
def BTTMonotone {Alt Γ : Type*} [DecidableEq Alt] [LinearOrder Γ]
    (score : List Alt → Alt → Γ) : Prop :=
  ∀ r r' : List Alt, IsRanking r → IsRanking r' → ∀ a : Alt,
    (∀ b : Alt, r.idxOf a < r.idxOf b → r'.idxOf a < r'.idxOf b) →
    score r a ≤ score r' a

/-- `p` is a co-winner under the ballot `r`: its score is at least every candidate's score. -/
def ScoreWinner {Alt Γ : Type*} [LinearOrder Γ] (score : List Alt → Alt → Γ) (p : Alt)
    (r : List Alt) : Prop :=
  ∀ a, score r a ≤ score r p

/-! ### The greedy algorithm -/

/-- The greedy fill loop. `placed` is the fixed prefix and `rem` the unplaced candidates in scan
order. A step places the first `a ∈ rem` whose score on the completion
`placed ++ a :: rem.erase a` is at most `targetScore`, and fails if there is none. The fuel is
the number of slots left: with no candidates left it succeeds at any fuel, including `0`, and
with candidates left and fuel `0` it fails. `greedyManipulation` supplies exactly the number
of remaining slots as fuel, so exhaustion cannot occur there. -/
def greedyFill {Alt Γ : Type*} [DecidableEq Alt] [LinearOrder Γ]
    (score : List Alt → Alt → Γ) (targetScore : Γ) :
    ℕ → List Alt → List Alt → Option (List Alt)
  | _, placed, [] => some placed
  | 0, _, _ :: _ => none
  | n + 1, placed, x :: xs =>
      match (x :: xs).find?
          (fun a => decide (score (placed ++ a :: (x :: xs).erase a) a ≤ targetScore)) with
      | none => none
      | some a => greedyFill score targetScore n (placed ++ [a]) ((x :: xs).erase a)

/-- **Greedy-Manipulation** (Bartholdi, Tovey and Trick). `enum` lists the candidates and fixes
the scan order (for the correctness theorem it must list every candidate exactly once, so the
candidate type is finite); `p` is the target and `score r a` the score of `a` when the
manipulator casts
`r`. The target is placed first and its score is read once, on `p :: enum.erase p`. Returns the
manipulator's ballot, best first, or `none`. -/
def greedyManipulation {Alt Γ : Type*} [DecidableEq Alt] [LinearOrder Γ] (enum : List Alt)
    (p : Alt) (score : List Alt → Alt → Γ) : Option (List Alt) :=
  greedyFill score (score (p :: enum.erase p) p) (enum.erase p).length [p] (enum.erase p)

private theorem score_eq_of_belowSet_eq {Alt Γ : Type*} [DecidableEq Alt] [LinearOrder Γ]
    {score : List Alt → Alt → Γ} (hmono : BTTMonotone score)
    {r r' : List Alt} (hr : IsRanking r) (hr' : IsRanking r') (a : Alt)
    (h : ∀ b : Alt, r.idxOf a < r.idxOf b ↔ r'.idxOf a < r'.idxOf b) :
    score r a = score r' a :=
  le_antisymm (hmono r r' hr hr' a fun b hb => (h b).mp hb)
    (hmono r' r hr' hr a fun b hb => (h b).mpr hb)

private theorem idxOf_head_append_cons {Alt : Type*} [DecidableEq Alt]
    (pre : List Alt) (a : Alt) (s : List Alt) (ha : a ∉ pre) :
    (pre ++ a :: s).idxOf a = pre.length := by
  rw [List.idxOf_append_of_notMem ha, List.idxOf_cons_self, add_zero]

private theorem belowSet_append_cons {Alt : Type*} [DecidableEq Alt]
    {pre : List Alt} {a : Alt} {s : List Alt}
    (hnd : (pre ++ a :: s).Nodup) (b : Alt) (hb : b ∈ pre ++ a :: s) :
    (pre ++ a :: s).idxOf a < (pre ++ a :: s).idxOf b ↔ b ∈ s := by
  obtain ⟨hnd_pre, hnd_cons, hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨ha_s, hnd_s⟩ := List.nodup_cons.mp hnd_cons
  have ha_pre : a ∉ pre := fun h => (hdisj a h a List.mem_cons_self) rfl
  have hidx_a : (pre ++ a :: s).idxOf a = pre.length :=
    idxOf_head_append_cons pre a s ha_pre
  have hnot_pre_of_mem_s : ∀ {b : Alt}, b ∈ s → b ∉ pre := by
    intro b hbs hbp
    exact (hdisj b hbp b (List.mem_cons_of_mem a hbs)) rfl
  rcases List.mem_append.mp hb with hbp | hcons
  · have hidx_b : (pre ++ a :: s).idxOf b = pre.idxOf b :=
      List.idxOf_append_of_mem hbp
    have hlt : pre.idxOf b < pre.length := List.idxOf_lt_length_of_mem hbp
    have hns : b ∉ s := fun h => hnot_pre_of_mem_s h hbp
    rw [hidx_a, hidx_b]
    exact iff_of_false (by omega) hns
  · rcases List.mem_cons.mp hcons with rfl | hbs
    · exact iff_of_false (lt_irrefl _) ha_s
    · have hnb_pre : b ∉ pre := hnot_pre_of_mem_s hbs
      have hne : a ≠ b := by
        intro h
        rw [h] at ha_s
        exact ha_s hbs
      rw [hidx_a, List.idxOf_append_of_notMem hnb_pre, List.idxOf_cons_ne s hne]
      exact iff_of_true (by omega) hbs

private theorem not_mem_erase_self {Alt : Type*} [DecidableEq Alt]
    {l : List Alt} (hnd : l.Nodup) (a : Alt) : a ∉ l.erase a :=
  fun h => ((hnd.mem_erase_iff).mp h).1 rfl

private def IsCompletion {Alt : Type*} (placed rem r : List Alt) : Prop :=
  placed <+: r ∧ r.Nodup ∧ ∀ b : Alt, b ∈ r ↔ b ∈ placed ∨ b ∈ rem

private theorem isRanking_of_isCompletion {Alt : Type*}
    {placed rem r : List Alt} (hmem : ∀ b : Alt, b ∈ placed ∨ b ∈ rem)
    (hr : IsCompletion placed rem r) : IsRanking r := by
  obtain ⟨-, hnd_r, hmem_r⟩ := hr
  exact ⟨hnd_r, fun b => (hmem_r b).mpr (hmem b)⟩

private theorem mem_step {Alt : Type*} [DecidableEq Alt]
    {placed rem : List Alt} {a : Alt} (hamem : a ∈ rem)
    (hmem : ∀ b : Alt, b ∈ placed ∨ b ∈ rem) :
    ∀ b : Alt, b ∈ placed ++ [a] ∨ b ∈ rem.erase a := by
  intro b
  rcases hmem b with hbp | hbr
  · exact Or.inl (List.mem_append.mpr (Or.inl hbp))
  · by_cases hba : b = a
    · subst hba
      exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
    · exact Or.inr ((List.mem_erase_of_ne hba).mpr hbr)

private theorem isCompletion_of_step {Alt : Type*} [DecidableEq Alt]
    {placed rem : List Alt} {a : Alt} (hamem : a ∈ rem)
    (hnd : (placed ++ rem).Nodup)
    {r : List Alt} (hr : IsCompletion (placed ++ [a]) (rem.erase a) r) :
    IsCompletion placed rem r := by
  obtain ⟨hnd_pre, hnd_rem, hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨hpref, hnd_r, hmem⟩ := hr
  refine ⟨List.IsPrefix.trans ⟨[a], rfl⟩ hpref, hnd_r, ?_⟩
  intro b
  rw [hmem b]
  constructor
  · rintro (hb | hb)
    · rcases List.mem_append.mp hb with hbp | hba
      · exact Or.inl hbp
      · rw [List.mem_singleton] at hba
        subst hba
        exact Or.inr hamem
    · exact Or.inr (List.mem_of_mem_erase hb)
  · rintro (hb | hb)
    · exact Or.inl (List.mem_append.mpr (Or.inl hb))
    · by_cases hba : b = a
      · subst hba
        exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
      · exact Or.inr ((List.mem_erase_of_ne hba).mpr hb)

private theorem isRanking_trial {Alt : Type*} [DecidableEq Alt]
    {placed rem : List Alt} {a : Alt} (hamem : a ∈ rem)
    (hnd : (placed ++ rem).Nodup) (hmem : ∀ b : Alt, b ∈ placed ∨ b ∈ rem) :
    IsRanking (placed ++ a :: rem.erase a) := by
  obtain ⟨hnd_pre, hnd_rem, hdisj⟩ := List.nodup_append.mp hnd
  have ha_pre : a ∉ placed := fun h => (hdisj a h a hamem) rfl
  have ha_erase : a ∉ rem.erase a := not_mem_erase_self hnd_rem a
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd_pre, List.nodup_cons.mpr ⟨ha_erase, hnd_rem.erase a⟩, ?_⟩
    intro x hxp y hy hxy
    rcases List.mem_cons.mp hy with hya | hye
    · have hxa : x = a := hxy.trans hya
      rw [hxa] at hxp
      exact ha_pre hxp
    · have hxyr : y ∈ rem := List.mem_of_mem_erase hye
      rw [← hxy] at hxyr
      exact (hdisj x hxp x hxyr) rfl
  · intro b
    rcases hmem b with hbp | hbr
    · exact List.mem_append.mpr (Or.inl hbp)
    · by_cases hba : b = a
      · subst hba
        exact List.mem_append.mpr (Or.inr List.mem_cons_self)
      · exact List.mem_append.mpr
          (Or.inr (List.mem_cons_of_mem a ((List.mem_erase_of_ne hba).mpr hbr)))

private theorem belowSet_trial_eq_completion {Alt : Type*} [DecidableEq Alt]
    {placed rem : List Alt} {a : Alt} (hamem : a ∈ rem)
    (hnd : (placed ++ rem).Nodup) (hmem : ∀ b : Alt, b ∈ placed ∨ b ∈ rem)
    {r : List Alt} (hr : IsCompletion (placed ++ [a]) (rem.erase a) r) (b : Alt) :
    (placed ++ a :: rem.erase a).idxOf a < (placed ++ a :: rem.erase a).idxOf b ↔
      r.idxOf a < r.idxOf b := by
  obtain ⟨hnd_pre, hnd_rem, hdisj⟩ := List.nodup_append.mp hnd
  have ha_erase : a ∉ rem.erase a := not_mem_erase_self hnd_rem a
  obtain ⟨hpref, hnd_r, hmem_r⟩ := hr
  obtain ⟨t, hrt⟩ := hpref
  have hrt' : r = placed ++ a :: t := by rw [← hrt, List.append_assoc]; rfl
  have hnd_r' : (placed ++ a :: t).Nodup := by
    rw [← hrt']
    exact hnd_r
  have ht_mem : ∀ b : Alt, b ∈ t ↔ b ∈ rem.erase a := by
    intro b
    constructor
    · intro hbt
      have hbr : b ∈ r := by
        rw [hrt']
        exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem a hbt))
      rcases (hmem_r b).mp hbr with hbl | hbr'
      · exfalso
        have h2 := hnd_r
        rw [← hrt] at h2
        obtain ⟨-, -, hdisj_rt⟩ := List.nodup_append.mp h2
        exact (hdisj_rt b hbl b hbt) rfl
      · exact hbr'
    · intro hbe
      have hbr : b ∈ r := (hmem_r b).mpr (Or.inr hbe)
      rw [hrt'] at hbr
      rcases List.mem_append.mp hbr with hbp | hbc
      · exfalso
        exact (hdisj b hbp b (List.mem_of_mem_erase hbe)) rfl
      · rcases List.mem_cons.mp hbc with hba | hbt2
        · exfalso
          rw [hba] at hbe
          exact ha_erase hbe
        · exact hbt2
  have hrank_c := isRanking_trial hamem hnd hmem
  have hrank_r : IsRanking r := isRanking_of_isCompletion (mem_step hamem hmem)
    ⟨⟨t, hrt⟩, hnd_r, hmem_r⟩
  rw [belowSet_append_cons hrank_c.1 b (hrank_c.2 b), ← ht_mem b, hrt']
  exact (belowSet_append_cons hnd_r' b (by rw [← hrt']; exact hrank_r.2 b)).symm

private theorem exists_min_idxOf {Alt : Type*} (f : Alt → ℕ) :
    ∀ (rem : List Alt), rem ≠ [] → ∃ c : Alt, c ∈ rem ∧ ∀ b : Alt, b ∈ rem → f c ≤ f b := by
  intro rem
  induction rem with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro hne
    by_cases hxs : xs = []
    · subst hxs
      exact ⟨x, List.mem_cons_self, fun b hb => by
        rw [List.mem_singleton] at hb
        subst hb
        exact le_rfl⟩
    · obtain ⟨c, hcmem, hcmin⟩ := ih hxs
      by_cases hle : f x ≤ f c
      · exact ⟨x, List.mem_cons_self, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hbx
          · exact le_rfl
          · exact le_trans hle (hcmin b hbx)⟩
      · exact ⟨c, List.mem_cons_of_mem x hcmem, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hbx
          · omega
          · exact hcmin b hbx⟩

private theorem greedyFill_sound_base {Alt Γ : Type*} [DecidableEq Alt] [LinearOrder Γ]
    {score : List Alt → Alt → Γ}
    {t : Γ} {p : Alt} {n : ℕ} {placed : List Alt}
    (hnd : (placed ++ []).Nodup)
    (hmem : ∀ b : Alt, b ∈ placed ∨ b ∈ [])
    (htest : ∀ a : Alt, a ∈ placed → a ≠ p → ∃ c : List Alt, IsRanking c ∧ score c a ≤ t ∧
      ∀ r : List Alt, IsCompletion placed [] r →
        ∀ b : Alt, c.idxOf a < c.idxOf b ↔ r.idxOf a < r.idxOf b)
    (hp_test : ∃ c : List Alt, IsRanking c ∧ score c p = t ∧
      ∀ r : List Alt, IsCompletion placed [] r →
        ∀ b : Alt, c.idxOf p < c.idxOf b ↔ r.idxOf p < r.idxOf b)
    {r : List Alt} (hr : greedyFill score t n placed [] = some r) :
    IsCompletion placed [] r ∧ ∀ a : Alt, a ∈ r → ∃ c : List Alt, IsRanking c ∧
      score c a ≤ t ∧ ∀ b : Alt, c.idxOf a < c.idxOf b ↔ r.idxOf a < r.idxOf b := by
  rw [greedyFill.eq_1] at hr
  have hrr : r = placed := (Option.some_inj.mp hr).symm
  rw [hrr]
  have hnd_p : placed.Nodup := by simpa using hnd
  have hmem_p : ∀ b : Alt, b ∈ placed := fun b => by
    rcases hmem b with h | h
    · exact h
    · simp at h
  have hcomp : IsCompletion placed [] placed :=
    ⟨List.prefix_rfl, hnd_p, fun b => by simp⟩
  refine ⟨hcomp, ?_⟩
  intro a hap
  by_cases ha : a = p
  · rw [ha]
    obtain ⟨c, hrank_c, hscore_c, hbelow_c⟩ := hp_test
    exact ⟨c, hrank_c, le_of_eq hscore_c, hbelow_c placed hcomp⟩
  · obtain ⟨c, hrank_c, hscore_c, hbelow_c⟩ := htest a hap ha
    exact ⟨c, hrank_c, hscore_c, hbelow_c placed hcomp⟩

private theorem greedyFill_sound_core {Alt Γ : Type*} [DecidableEq Alt] [LinearOrder Γ]
    {score : List Alt → Alt → Γ}
    {t : Γ} {p : Alt} (n : ℕ) :
    ∀ (placed rem : List Alt),
    (placed ++ rem).Nodup →
    (∀ b : Alt, b ∈ placed ∨ b ∈ rem) →
    placed.head? = some p →
    (∀ a : Alt, a ∈ placed → a ≠ p → ∃ c : List Alt, IsRanking c ∧ score c a ≤ t ∧
      ∀ r : List Alt, IsCompletion placed rem r →
        ∀ b : Alt, c.idxOf a < c.idxOf b ↔ r.idxOf a < r.idxOf b) →
    (∃ c : List Alt, IsRanking c ∧ score c p = t ∧
      ∀ r : List Alt, IsCompletion placed rem r →
        ∀ b : Alt, c.idxOf p < c.idxOf b ↔ r.idxOf p < r.idxOf b) →
    ∀ (r : List Alt), greedyFill score t n placed rem = some r →
      IsCompletion placed rem r ∧ ∀ a : Alt, a ∈ r → ∃ c : List Alt, IsRanking c ∧
        score c a ≤ t ∧ ∀ b : Alt, c.idxOf a < c.idxOf b ↔ r.idxOf a < r.idxOf b := by
  induction n with
  | zero =>
    intro placed rem hnd hmem hpref htest hp_test r hr
    cases rem with
    | nil => exact greedyFill_sound_base hnd hmem htest hp_test hr
    | cons x xs =>
      rw [greedyFill.eq_2] at hr
      simp at hr
  | succ n ih =>
    intro placed rem hnd hmem hpref htest hp_test r hr
    cases rem with
    | nil => exact greedyFill_sound_base hnd hmem htest hp_test hr
    | cons x xs =>
      rw [greedyFill.eq_3] at hr
      match hfind : (x :: xs).find?
          (fun a => decide (score (placed ++ a :: (x :: xs).erase a) a ≤ t)) with
      | none =>
        rw [hfind] at hr
        simp at hr
      | some a =>
        rw [hfind] at hr
        have hamem : a ∈ x :: xs := List.mem_of_find?_eq_some hfind
        have hpass : score (placed ++ a :: (x :: xs).erase a) a ≤ t := by
          have h2 := List.find?_some hfind
          simpa using h2
        have hnd_step : ((placed ++ [a]) ++ (x :: xs).erase a).Nodup := by
          rw [List.append_assoc]
          exact (isRanking_trial hamem hnd hmem).1
        have hmem_step := mem_step hamem hmem
        have hpref_step : (placed ++ [a]).head? = some p := by
          cases placed with
          | nil => simp at hpref
          | cons y ys =>
            simp only [List.cons_append, List.head?_cons] at hpref ⊢
            exact hpref
        have htest_step : ∀ a' : Alt, a' ∈ placed ++ [a] → a' ≠ p → ∃ c : List Alt,
            IsRanking c ∧ score c a' ≤ t ∧ ∀ r : List Alt,
              IsCompletion (placed ++ [a]) ((x :: xs).erase a) r →
              ∀ b : Alt, c.idxOf a' < c.idxOf b ↔ r.idxOf a' < r.idxOf b := by
          intro a' ha'mem hne
          by_cases ha'eq : a' = a
          · rw [ha'eq]
            refine ⟨placed ++ a :: (x :: xs).erase a, isRanking_trial hamem hnd hmem,
              hpass, ?_⟩
            intro r hrcomp b
            exact belowSet_trial_eq_completion hamem hnd hmem hrcomp b
          · have ha'old : a' ∈ placed := by
              rcases List.mem_append.mp ha'mem with h | h
              · exact h
              · rw [List.mem_singleton] at h
                exact absurd h ha'eq
            obtain ⟨c, hrank_c, hle_c, hbelow_c⟩ := htest a' ha'old hne
            exact ⟨c, hrank_c, hle_c, fun r hrcomp b =>
              hbelow_c r (isCompletion_of_step hamem hnd hrcomp) b⟩
        have hp_test_step : ∃ c : List Alt, IsRanking c ∧ score c p = t ∧
            ∀ r : List Alt, IsCompletion (placed ++ [a]) ((x :: xs).erase a) r →
              ∀ b : Alt, c.idxOf p < c.idxOf b ↔ r.idxOf p < r.idxOf b := by
          obtain ⟨c, hrank_c, heq_c, hbelow_c⟩ := hp_test
          exact ⟨c, hrank_c, heq_c, fun r hrcomp b =>
            hbelow_c r (isCompletion_of_step hamem hnd hrcomp) b⟩
        obtain ⟨hcomp_step, htested_step⟩ := ih (placed ++ [a]) ((x :: xs).erase a)
          hnd_step hmem_step hpref_step htest_step hp_test_step r hr
        exact ⟨isCompletion_of_step hamem hnd hcomp_step, htested_step⟩

private theorem isRanking_p_erase {Alt : Type*} [DecidableEq Alt]
    {enum : List Alt} (henum : IsRanking enum) (p : Alt) :
    IsRanking (p :: enum.erase p) := by
  obtain ⟨henum_nd, henum_mem⟩ := henum
  refine ⟨List.nodup_cons.mpr ⟨not_mem_erase_self henum_nd p, henum_nd.erase p⟩, ?_⟩
  intro b
  by_cases hb : b = p
  · rw [hb]
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem p ((List.mem_erase_of_ne hb).mpr (henum_mem b))

private theorem mem_cons_erase {Alt : Type*} [DecidableEq Alt]
    {enum : List Alt} (henum : IsRanking enum) (p : Alt) :
    ∀ b : Alt, b ∈ [p] ∨ b ∈ enum.erase p := by
  intro b
  by_cases hb : b = p
  · exact Or.inl (List.mem_singleton.mpr hb)
  · exact Or.inr ((List.mem_erase_of_ne hb).mpr (henum.2 b))

private theorem nodup_cons_erase_append {Alt : Type*} [DecidableEq Alt]
    {enum : List Alt} (henum : IsRanking enum) (p : Alt) :
    ([p] ++ enum.erase p).Nodup :=
  List.nodup_cons.mpr ⟨not_mem_erase_self henum.1 p, henum.1.erase p⟩

private theorem greedyFill_complete_core {Alt Γ : Type*} [DecidableEq Alt] [LinearOrder Γ]
    {score : List Alt → Alt → Γ} (hmono : BTTMonotone score)
    {t : Γ} {p : Alt} {rstar : List Alt} (hrank_star : IsRanking rstar)
    (hwin_star : ScoreWinner score p rstar) (hle_star : score rstar p ≤ t)
    (n : ℕ) :
    ∀ (placed rem : List Alt),
    (placed ++ rem).Nodup →
    (∀ b : Alt, b ∈ placed ∨ b ∈ rem) →
    placed.head? = some p →
    n = rem.length →
    (greedyFill score t n placed rem).isSome = true := by
  induction n with
  | zero =>
    intro placed rem hnd hmem hpref hlen
    cases rem with
    | nil =>
      simp only [greedyFill.eq_1, Option.isSome_some]
    | cons x xs =>
      simp at hlen
  | succ n ih =>
    intro placed rem hnd hmem hpref hlen
    cases rem with
    | nil =>
      simp only [greedyFill.eq_1, Option.isSome_some]
    | cons x xs =>
      rw [greedyFill.eq_3]
      obtain ⟨c, hcmem, hcmin⟩ :=
        exists_min_idxOf (fun b => rstar.idxOf b) (x :: xs) (by simp)
      have hnd_rem : (x :: xs).Nodup := (List.nodup_append.mp hnd).2.1
      have hcpass : score (placed ++ c :: (x :: xs).erase c) c ≤ t := by
        have hrank_trial := isRanking_trial hcmem hnd hmem
        have hsub : ∀ b : Alt, (placed ++ c :: (x :: xs).erase c).idxOf c <
            (placed ++ c :: (x :: xs).erase c).idxOf b → rstar.idxOf c < rstar.idxOf b := by
          intro b hb
          have hbe : b ∈ (x :: xs).erase c :=
            (belowSet_append_cons hrank_trial.1 b (hrank_trial.2 b)).mp hb
          have hbr : b ∈ x :: xs := List.mem_of_mem_erase hbe
          have hne : b ≠ c := by
            intro h
            rw [h] at hbe
            exact not_mem_erase_self hnd_rem c hbe
          have hle := hcmin b hbr
          have hne_idx : rstar.idxOf c ≠ rstar.idxOf b := by
            intro heq
            exact hne (((List.idxOf_inj (hrank_star.2 c)).mp heq).symm)
          exact lt_of_le_of_ne hle hne_idx
        exact le_trans (hmono _ _ hrank_trial hrank_star c hsub)
          (le_trans (hwin_star c) hle_star)
      have hne_none : (x :: xs).find?
          (fun a => decide (score (placed ++ a :: (x :: xs).erase a) a ≤ t)) ≠ none := by
        intro hnone
        have hall := List.find?_eq_none.mp hnone c hcmem
        have htrue : decide (score (placed ++ c :: (x :: xs).erase c) c ≤ t) = true :=
          decide_eq_true hcpass
        exact hall htrue
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne_none
      simp only [ha]
      have hamem : a ∈ x :: xs := List.mem_of_find?_eq_some ha
      have hlen' : n = ((x :: xs).erase a).length := by
        rw [List.length_erase_of_mem hamem]
        omega
      have hnd_step : ((placed ++ [a]) ++ (x :: xs).erase a).Nodup := by
        rw [List.append_assoc]
        exact (isRanking_trial hamem hnd hmem).1
      have hpref_step : (placed ++ [a]).head? = some p := by
        cases placed with
        | nil => simp at hpref
        | cons y ys =>
          simp only [List.cons_append, List.head?_cons] at hpref ⊢
          exact hpref
      exact ih (placed ++ [a]) ((x :: xs).erase a) hnd_step (mem_step hamem hmem)
        hpref_step hlen'

/-! ### Correctness -/

/-- **Soundness.** When `enum` lists every candidate exactly once and the score is
BTT-monotone, a ballot returned by greedy manipulation is complete and makes the target a
co-winner. -/
theorem greedyManipulation_sound {Alt Γ : Type*} [DecidableEq Alt] [LinearOrder Γ]
    {enum : List Alt} (henum : IsRanking enum) {p : Alt} {score : List Alt → Alt → Γ}
    (hmono : BTTMonotone score) {r : List Alt}
    (hr : greedyManipulation enum p score = some r) :
    IsRanking r ∧ ScoreWinner score p r := by
  unfold greedyManipulation at hr
  have htest0 : ∀ a : Alt, a ∈ [p] → a ≠ p → ∃ c : List Alt, IsRanking c ∧
      score c a ≤ score (p :: enum.erase p) p ∧
      ∀ r : List Alt, IsCompletion [p] (enum.erase p) r →
        ∀ b : Alt, c.idxOf a < c.idxOf b ↔ r.idxOf a < r.idxOf b := by
    intro a ham hne
    rw [List.mem_singleton] at ham
    exact absurd ham hne
  have hp_test0 : ∃ c : List Alt, IsRanking c ∧ score c p = score (p :: enum.erase p) p ∧
      ∀ r : List Alt, IsCompletion [p] (enum.erase p) r →
        ∀ b : Alt, c.idxOf p < c.idxOf b ↔ r.idxOf p < r.idxOf b := by
    refine ⟨p :: enum.erase p, isRanking_p_erase henum p, rfl, ?_⟩
    intro r hrcomp b
    exact belowSet_trial_eq_completion (placed := []) (rem := enum) (a := p)
      (henum.2 p) henum.1 (fun b => Or.inr (henum.2 b)) hrcomp b
  obtain ⟨hcomp, htested⟩ := greedyFill_sound_core ((enum.erase p).length)
    [p] (enum.erase p) (nodup_cons_erase_append henum p) (mem_cons_erase henum p)
    rfl htest0 hp_test0 r hr
  have hrank : IsRanking r := isRanking_of_isCompletion (mem_cons_erase henum p) hcomp
  obtain ⟨cp, hrank_cp, heq_cp, hbelow_cp⟩ := hp_test0
  have hscore_p : score r p = score (p :: enum.erase p) p :=
    (score_eq_of_belowSet_eq hmono hrank_cp hrank p (hbelow_cp r hcomp)).symm.trans heq_cp
  refine ⟨hrank, ?_⟩
  intro b
  obtain ⟨c, hrank_c, hle_c, hbelow_c⟩ := htested b (hrank.2 b)
  have heq := score_eq_of_belowSet_eq hmono hrank_c hrank b hbelow_c
  calc score r b = score c b := heq.symm
    _ ≤ score (p :: enum.erase p) p := hle_c
    _ = score r p := hscore_p.symm

/-- **Bartholdi–Tovey–Trick, Theorem 1.** For a BTT-monotone score and an `enum` listing
every candidate exactly once, greedy manipulation succeeds if and only if some complete ballot
of the manipulator makes the target a co-winner. -/
theorem greedyManipulation_isSome_iff {Alt Γ : Type*} [DecidableEq Alt] [LinearOrder Γ]
    {enum : List Alt} (henum : IsRanking enum) (p : Alt) {score : List Alt → Alt → Γ}
    (hmono : BTTMonotone score) :
    (greedyManipulation enum p score).isSome = true ↔
      ∃ r : List Alt, IsRanking r ∧ ScoreWinner score p r := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact ⟨r, greedyManipulation_sound henum hmono hr⟩
  · rintro ⟨rstar, hrank_star, hwin_star⟩
    unfold greedyManipulation
    have hle_star : score rstar p ≤ score (p :: enum.erase p) p :=
      hmono rstar (p :: enum.erase p) hrank_star (isRanking_p_erase henum p) p
        (fun b hb => by
          have hne : b ≠ p := by
            intro heq
            rw [heq] at hb
            exact lt_irrefl _ hb
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hne)]
          omega)
    exact greedyFill_complete_core hmono hrank_star hwin_star hle_star _
      [p] (enum.erase p) (nodup_cons_erase_append henum p) (mem_cons_erase henum p) rfl rfl

/-- **Bartholdi–Tovey–Trick, Theorem 1**, for a BTT-monotone real-valued score and an
`enum` listing every candidate exactly once, as in the source. -/
theorem greedyManipulation_isSome_iff_real {Alt : Type*} [DecidableEq Alt]
    {enum : List Alt} (henum : IsRanking enum) (p : Alt) {score : List Alt → Alt → ℝ}
    (hmono : BTTMonotone score) :
    (greedyManipulation enum p score).isSome = true ↔
      ∃ r : List Alt, IsRanking r ∧ ScoreWinner score p r := by
  exact greedyManipulation_isSome_iff henum p hmono

/-! ### Native profiles and positional scoring -/

/-- The profile `P` with one more voter, `none`, the manipulator, who casts `b`. -/
def addBallot {Alt Voter : Type*} (P : Profile Alt Voter)
    (b : MathlibExt.Order.StrictTotalOrder Alt) : Profile Alt (Option Voter) :=
  fun o => o.elim b P

/-- The strict ballot of a complete ranking: earlier in the list is better. -/
def ballotOfRanking {Alt : Type*} [DecidableEq Alt] (r : {l : List Alt // IsRanking l}) :
    MathlibExt.Order.StrictTotalOrder Alt :=
  MathlibExt.GameTheory.Matching.StableMechanism.rankOrder (fun a => r.1.idxOf a)
    (fun _ _ h => (List.idxOf_inj (r.2.2 _)).1 h)

/-- The score of `a` under the positional vector `w` once the manipulator casts the list `r`:
the landed score of the fixed profile plus `w` at the position of `a` in `r`. -/
noncomputable def positionalTrialScore {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (w : ℕ → ℤ) (P : Profile Alt Voter) (r : List Alt) (a : Alt) : ℤ :=
  scoringScore w P a + w (r.idxOf a)

/-- The landed 0-based rank of a candidate in `ballotOfRanking r` is its index in `r`. -/
theorem rankAbove_ballotOfRanking {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    (r : {l : List Alt // IsRanking l}) (a : Alt) :
    rankAbove (ballotOfRanking r) a = r.1.idxOf a := by
  classical
  have hmem : ∀ b : Alt, b ∈ r.1 := r.2.2
  have hnd : r.1.Nodup := r.2.1
  have hfilter : Finset.univ.filter (fun b => (ballotOfRanking r).lt b a) =
      (r.1.take (r.1.idxOf a)).toFinset := by
    apply Finset.ext
    intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    have hlt : (ballotOfRanking r).lt b a ↔ r.1.idxOf b < r.1.idxOf a := Iff.rfl
    rw [hlt, List.mem_take_iff_idxOf_lt (hmem b)]
  unfold rankAbove
  rw [hfilter, List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hnd),
    List.length_take, Nat.min_eq_left (Nat.le_of_lt (List.idxOf_lt_length_of_mem (hmem a)))]

/-- On a finite candidate type, every strict ballot is induced by a list that contains each
candidate exactly once. -/
theorem exists_ballotOfRanking_eq {Alt : Type*} [Finite Alt] [DecidableEq Alt]
    (b : MathlibExt.Order.StrictTotalOrder Alt) :
    ∃ r : {l : List Alt // IsRanking l}, ballotOfRanking r = b := by
  classical
  let _ := Fintype.ofFinite Alt
  let r : Alt → Alt → Prop := fun x y => x = y ∨ b.lt x y
  have _instTrans : IsTrans Alt r := ⟨fun a c e hac hce => by
    simp only [r] at hac hce ⊢
    rcases hac with rfl | hac <;> rcases hce with rfl | hce
    · exact Or.inl rfl
    · exact Or.inr hce
    · exact Or.inr hac
    · exact Or.inr (b.trans hac hce)⟩
  have _instAntisymm : Std.Antisymm r := ⟨fun a e hab hba => by
    simp only [r] at hab hba
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact absurd (b.trans hab hba) (b.irrefl a)⟩
  have _instTotal : Std.Total r := ⟨fun a e => by
    simp only [r]
    by_cases h : a = e
    · exact Or.inl (Or.inl h)
    · rcases b.total h with hlt | hlt
      · exact Or.inl (Or.inr hlt)
      · exact Or.inr (Or.inr hlt)⟩
  set l : List Alt := Finset.univ.sort r with hl
  have hnd : l.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ a : Alt, a ∈ l := fun a => by
    rw [hl, Finset.mem_sort]
    exact Finset.mem_univ a
  have hpair : l.Pairwise r := Finset.pairwise_sort _ _
  have hidx_of : ∀ {x y : Alt}, x ∈ l → y ∈ l → l.idxOf x < l.idxOf y → r x y := by
    intro x y hx hy hlt
    have hi : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
    have hj : l.idxOf y < l.length := List.idxOf_lt_length_of_mem hy
    have hx_eq : l[l.idxOf x] = x := List.getElem_idxOf hi
    have hy_eq : l[l.idxOf y] = y := List.getElem_idxOf hj
    have h := (List.pairwise_iff_getElem.mp hpair) _ _ hi hj hlt
    rw [hx_eq, hy_eq] at h
    exact h
  have hiff : ∀ x y : Alt, l.idxOf x < l.idxOf y ↔ b.lt x y := by
    intro x y
    constructor
    · intro hlt
      have hr := hidx_of (hmem x) (hmem y) hlt
      simp only [r] at hr
      rcases hr with heq | hlt'
      · subst heq
        exact absurd hlt (lt_irrefl _)
      · exact hlt'
    · intro hlt
      by_contra hcon
      have hle : l.idxOf y ≤ l.idxOf x := not_lt.mp hcon
      rcases lt_or_eq_of_le hle with hlt' | heq
      · have hr := hidx_of (hmem y) (hmem x) hlt'
        simp only [r] at hr
        rcases hr with heq2 | hlt2
        · subst heq2
          exact absurd hlt (b.irrefl _)
        · exact absurd (b.trans hlt hlt2) (b.irrefl _)
      · have heq2 : y = x := (List.idxOf_inj (hmem y)).mp heq
        subst heq2
        exact absurd hlt (b.irrefl _)
  have hrank : IsRanking l := ⟨hnd, hmem⟩
  refine ⟨⟨l, hrank⟩, ?_⟩
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext x y
  apply propext
  change (l.idxOf x < l.idxOf y) ↔ b.lt x y
  exact hiff x y

/-- On a complete ranking, the positional trial score is the landed scoring score of the
profile with the manipulator's ballot added. -/
theorem positionalTrialScore_eq_scoringScore {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (w : ℕ → ℤ) (P : Profile Alt Voter) (r : {l : List Alt // IsRanking l})
    (a : Alt) :
    positionalTrialScore w P r.1 a = scoringScore w (addBallot P (ballotOfRanking r)) a := by
  unfold positionalTrialScore scoringScore addBallot
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, rankAbove_ballotOfRanking]
  rw [add_comm]

/-- Co-winning under the positional trial score is membership in the landed `winners`. -/
theorem scoreWinner_positionalTrialScore_iff {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] (w : ℕ → ℤ) (P : Profile Alt Voter)
    (r : {l : List Alt // IsRanking l}) (p : Alt) :
    ScoreWinner (positionalTrialScore w P) p r.1 ↔
      p ∈ winners (scoringScore w (addBallot P (ballotOfRanking r))) := by
  classical
  unfold ScoreWinner winners
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h b
    rw [← positionalTrialScore_eq_scoringScore, ← positionalTrialScore_eq_scoringScore]
    exact h b
  · intro h b
    rw [positionalTrialScore_eq_scoringScore, positionalTrialScore_eq_scoringScore]
    exact h b

private theorem card_above_eq_idxOf {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    {r : List Alt} (hrank : IsRanking r) (a : Alt) :
    (Finset.univ.filter fun b => r.idxOf b < r.idxOf a).card = r.idxOf a := by
  classical
  have hmem : ∀ b : Alt, b ∈ r := hrank.2
  have hnd : r.Nodup := hrank.1
  have hfilter : Finset.univ.filter (fun b => r.idxOf b < r.idxOf a) =
      (r.take (r.idxOf a)).toFinset := by
    apply Finset.ext
    intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_take_iff_idxOf_lt (hmem b)]
  rw [hfilter, List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hnd),
    List.length_take, Nat.min_eq_left (Nat.le_of_lt (List.idxOf_lt_length_of_mem (hmem a)))]

/-- Positional scoring with an antitone vector is BTT monotone. -/
theorem bttMonotone_positionalTrialScore {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] {w : ℕ → ℤ} (hw : Antitone w) (P : Profile Alt Voter) :
    BTTMonotone (positionalTrialScore w P) := by
  classical
  intro r r' hrank hrank' a hsub
  unfold positionalTrialScore
  have hle_idx : r'.idxOf a ≤ r.idxOf a := by
    have hsub' : ∀ b : Alt, r'.idxOf b < r'.idxOf a → r.idxOf b < r.idxOf a := by
      intro b hb'
      have hnot : ¬ r.idxOf a < r.idxOf b := by
        intro h
        have h' := hsub b h
        exact absurd (lt_trans h' hb') (lt_irrefl _)
      have hle : r.idxOf b ≤ r.idxOf a := not_lt.mp hnot
      have hne : r.idxOf b ≠ r.idxOf a := by
        intro heq
        have hbeq : b = a := (List.idxOf_inj (hrank.2 b)).mp heq
        subst hbeq
        exact absurd hb' (lt_irrefl _)
      exact lt_of_le_of_ne hle hne
    have hsubset : Finset.univ.filter (fun b => r'.idxOf b < r'.idxOf a) ⊆
        Finset.univ.filter (fun b => r.idxOf b < r.idxOf a) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hsub' b hb
    have hcard := Finset.card_le_card hsubset
    rw [card_above_eq_idxOf hrank', card_above_eq_idxOf hrank] at hcard
    exact hcard
  have hwle : w (r.idxOf a) ≤ w (r'.idxOf a) := hw hle_idx
  exact add_le_add_right hwle _

/-- Borda scoring is BTT monotone. -/
theorem bttMonotone_borda {Alt Voter : Type*} [Fintype Alt] [Fintype Voter] [DecidableEq Alt]
    (P : Profile Alt Voter) :
    BTTMonotone (positionalTrialScore (fun k => (Fintype.card Alt : ℤ) - 1 - k) P) := by
  apply bttMonotone_positionalTrialScore _ P
  intro a b hab
  simp only
  have hcast : (a : ℤ) ≤ (b : ℤ) := Nat.cast_le.mpr hab
  omega

/-- Plurality scoring is BTT monotone. -/
theorem bttMonotone_plurality {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (P : Profile Alt Voter) :
    BTTMonotone (positionalTrialScore (fun k => if k = 0 then 1 else 0) P) := by
  apply bttMonotone_positionalTrialScore _ P
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    simp [ha]
  · simp only [hb, ↓reduceIte]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]
      exact zero_le_one
    · simp only [ha, ↓reduceIte]
      exact le_rfl

/-- For an antitone positional vector and an `enum` listing every candidate exactly once, a
ballot returned by greedy manipulation makes the target a co-winner of the landed scoring
rule with that ballot added. -/
theorem greedyManipulation_positional_sound {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] {enum : List Alt} (henum : IsRanking enum) {w : ℕ → ℤ}
    (hw : Antitone w) (P : Profile Alt Voter) {p : Alt} {r : List Alt}
    (hr : greedyManipulation enum p (positionalTrialScore w P) = some r) :
    ∃ hr' : IsRanking r,
      p ∈ winners (scoringScore w (addBallot P (ballotOfRanking ⟨r, hr'⟩))) := by
  obtain ⟨hrank, hwin⟩ :=
    greedyManipulation_sound henum (bttMonotone_positionalTrialScore hw P) hr
  exact ⟨hrank, (scoreWinner_positionalTrialScore_iff w P ⟨r, hrank⟩ p).mp hwin⟩

/-- For an antitone positional vector and an `enum` listing every candidate exactly once,
greedy manipulation succeeds if and only if some strict ballot of the added voter makes the
target a co-winner of the landed scoring rule. -/
theorem greedyManipulation_positional_iff {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] {enum : List Alt} (henum : IsRanking enum) {w : ℕ → ℤ}
    (hw : Antitone w) (P : Profile Alt Voter) (p : Alt) :
    (greedyManipulation enum p (positionalTrialScore w P)).isSome = true ↔
      ∃ b : MathlibExt.Order.StrictTotalOrder Alt,
        p ∈ winners (scoringScore w (addBallot P b)) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hrank, hwin⟩ :=
      greedyManipulation_sound henum (bttMonotone_positionalTrialScore hw P) hr
    exact ⟨ballotOfRanking ⟨r, hrank⟩,
      (scoreWinner_positionalTrialScore_iff w P ⟨r, hrank⟩ p).mp hwin⟩
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr_eq⟩ := exists_ballotOfRanking_eq b
    have hb' : p ∈ winners (scoringScore w (addBallot P (ballotOfRanking r))) := by
      rw [hr_eq]
      exact hb
    have hwin : ScoreWinner (positionalTrialScore w P) p r.1 :=
      (scoreWinner_positionalTrialScore_iff w P r p).mpr hb'
    have h := (greedyManipulation_isSome_iff henum p
      (bttMonotone_positionalTrialScore hw P)).mpr ⟨r.1, r.2, hwin⟩
    exact h

/-- **Borda.** When `enum` lists every candidate exactly once, greedy manipulation succeeds
if and only if some strict ballot of the added voter makes the target a co-winner by the
landed `bordaScore`. -/
theorem greedyManipulation_borda_iff {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] {enum : List Alt} (henum : IsRanking enum) (P : Profile Alt Voter)
    (p : Alt) :
    (greedyManipulation enum p
        (positionalTrialScore (fun k => (Fintype.card Alt : ℤ) - 1 - k) P)).isSome = true ↔
      ∃ b : MathlibExt.Order.StrictTotalOrder Alt,
        p ∈ winners (fun a => (bordaScore (addBallot P b) a : ℤ)) := by
  have hw : Antitone (fun k : ℕ => (Fintype.card Alt : ℤ) - 1 - (k : ℤ)) := by
    intro a b hab
    simp only
    have hcast : (a : ℤ) ≤ (b : ℤ) := Nat.cast_le.mpr hab
    omega
  rw [greedyManipulation_positional_iff henum hw P p]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    have hfun : scoringScore (fun k => (Fintype.card Alt : ℤ) - 1 - (k : ℤ))
        (addBallot P b) = fun a => (bordaScore (addBallot P b) a : ℤ) := by
      funext a
      exact scoringScore_bordaVector _ _
    rw [hfun] at hb
    exact hb
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    have hfun : scoringScore (fun k => (Fintype.card Alt : ℤ) - 1 - (k : ℤ))
        (addBallot P b) = fun a => (bordaScore (addBallot P b) a : ℤ) := by
      funext a
      exact scoringScore_bordaVector _ _
    rw [hfun]
    exact hb

/-- **Plurality.** When `enum` lists every candidate exactly once, greedy manipulation
succeeds if and only if some strict ballot of the added voter makes the target a co-winner by
plurality score. -/
theorem greedyManipulation_plurality_iff {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] {enum : List Alt} (henum : IsRanking enum) (P : Profile Alt Voter)
    (p : Alt) :
    (greedyManipulation enum p
        (positionalTrialScore (fun k => if k = 0 then 1 else 0) P)).isSome = true ↔
      ∃ b : MathlibExt.Order.StrictTotalOrder Alt,
        p ∈ winners (scoringScore (fun k => if k = 0 then 1 else 0) (addBallot P b)) := by
  have hw : Antitone (fun k : ℕ => if k = 0 then (1 : ℤ) else 0) := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      have ha : a = 0 := Nat.eq_zero_of_le_zero hab
      simp [ha]
    · simp only [hb, ↓reduceIte]
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte]
        exact zero_le_one
      · simp only [ha, ↓reduceIte]
        exact le_rfl
  exact greedyManipulation_positional_iff henum hw P p

end MathlibExt.GameTheory.SocialChoice
