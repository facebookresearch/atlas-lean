/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RankedPairsManipulationDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import Mathlib.Data.List.Dedup
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# RANKED PAIRS MANIPULATION (single manipulator, co-winner) is NP-complete

INSTANCE: a set `C` of candidates, a distinguished candidate `p ∈ C`, and a collection `V` of
sincere votes, each a linear order on `C`.
QUESTION: is there a linear order on `C` for one additional voter (the manipulator) such that
`p` is among the ranked-pairs winners of the election with votes `V` and the manipulator's vote?

Ranked pairs (Xia et al. 2009, Section 2, after Tideman): "This rule first creates an entire
ranking of all the candidates, as follows. ... In each step, we consider a pair of candidates
`cᵢ, cⱼ` that we have not previously considered (as a pair): specifically, we choose the remaining
pair with the highest `adv_P(cᵢ, cⱼ)`. We then fix the order `cᵢ ≻ cⱼ`, unless this contradicts
previous orders that we fixed (that is, it violates transitivity). We continue until we have
considered all pairs of candidates (hence, in the end, we have a full ranking). The candidate at
the top of the ranking wins." Here `adv_P(cᵢ, cⱼ)`, the advantage of `cᵢ` over `cⱼ`, is "the
number of votes in `P` that rank `cᵢ` ahead of `cⱼ`" (Section 2, maximin), counted over all votes,
the manipulator's included. "All
of these rules allow for the possibility that multiple candidates end up tied for the win.
Technically, therefore, they are really voting correspondences": the source fixes no
tie-breaking, and its proof of Theorem 2 lets ties among pairs fall either way ("no matter how
ties are broken"; "We now construct a way to fix the pairwise rankings such that `c` is not the
winner"). So a candidate is a winner when it is at the top of the ranking built from some order of
consideration allowed by the rule (`IsConsiderationOrder`): each pair is considered once, in its
orientation with the larger number of votes (either orientation when the two numbers are equal),
and these numbers never increase along the order. `lockedPairs` fixes the pairs in that order,
skipping a pair `(a, b)` when `b` is already above `a` through fixed pairs, and `IsTop` says that
`p` is above every other candidate through fixed pairs.

This is the co-winner formulation ("we require that `c ∈ r(P_NM ∪ P_M)`") with a single
manipulator. Xia et al. prove both formulations NP-complete for one manipulator (COMSOC 2008,
Theorem 2: UCMU and UCMC; IJCAI 2009, Theorem 4.1 and "Our results hold for the co-winner
formulation as well"). The co-winner form is in NP with this tie handling: the manipulator's
vote and an order of consideration are a certificate, checked in polynomial time. The
unique-winner form is not formalized here: with ties broken every possible way, its membership in
NP is not established by these sources.

As in `WantedExt.Complexity.NPComplete.SecondOrderCopelandManipulationWanted`, whose instance
type, `WellFormed` and candidate type are reused: candidates are distinct natural numbers listed
in `C`, a sincere vote is a permutation of `C` from most to least preferred, `V` is a list (equal
votes may repeat), voters are numbered in the order of `V` and the manipulator is the last voter,
whose vote is any strict total order on `C` (`MathlibExt.GameTheory.SocialChoice.ArrowWanted
.Profile`). The number of votes ranking `a` ahead of `b` is the size of
`MathlibExt.GameTheory.SocialChoice.CondorcetCycle.supporters`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.RankedPairsManipulation

open MathlibExt.Order (StrictTotalOrder)
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (supporters)
open SecondOrderCopelandManipulation (SecondOrderCopelandManipulationInstance WellFormed Candidate)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open BitstringEncoding ComplexityTheory Relation
open MultipleDepotVehicleScheduling (Calc Test)

private abbrev Election := SecondOrderCopelandManipulationInstance
private abbrev Ranking (A : Type) := StrictTotalOrder A
private abbrev Votes := List (List ℕ)
private abbrev Table := List (ℕ × ℕ × ℕ)

private def score (V : Votes) (a b : ℕ) : ℕ :=
  (V.filter fun v => decide (v.idxOf a < v.idxOf b)).length

private def strong (s : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Prop) (t a b : ℕ) : Prop :=
  r a b ∧ s b a ≤ s a b + 1 ∧ t ≤ s a b + 1

private def Explains (i : Election) (r : ℕ → ℕ → Prop) : Prop :=
  (∀ a ∈ i.1, ¬ r a a) ∧
  (∀ a ∈ i.1, ∀ b ∈ i.1, ∀ c ∈ i.1, r a b → r b c → r a c) ∧
  (∀ a ∈ i.1, ∀ b ∈ i.1, a ≠ b → r a b ∨ r b a) ∧
  (∀ a ∈ i.1, a ≠ i.2.2 → r i.2.2 a) ∧
  ∀ a ∈ i.1, ∀ b ∈ i.1, r a b →
    TransGen (fun x y => x ∈ i.1 ∧ y ∈ i.1 ∧ strong (score i.2.1) r (score i.2.1 b a) x y) a b

section Locking

variable {A V : Type} [Fintype V]

private abbrev reach (l : List (A × A)) := TransGen (fun x y => (x, y) ∈ l)

private theorem append_lock (l : List (A × A)) (a b : A) :
    lockedPairs (l ++ [(a, b)]) =
      (open Classical in if reach (lockedPairs l) b a then lockedPairs l
        else lockedPairs l ++ [(a, b)]) := by
  classical
  rw [lockedPairs, List.foldl_append]
  rfl

private theorem prefix_locks {l : List (A × A)} (s : List (A × A)) :
    lockedPairs l ⊆ lockedPairs (l ++ s) := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s e ih =>
    obtain ⟨a, b⟩ := e
    rw [← List.append_assoc, append_lock]
    split
    · exact ih
    · exact fun _ h => List.mem_append_left _ (ih h)

private theorem locks_subset (l : List (A × A)) : lockedPairs l ⊆ l := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ h => h
  | append_singleton l e ih =>
    obtain ⟨a, b⟩ := e
    rw [append_lock]
    split
    · exact fun _ h => List.mem_append_left _ (ih h)
    · exact fun _ h => List.mem_append.mpr ((List.mem_append.mp h).imp_left (fun hx => ih hx))

private theorem acyclic_insert {F : List (A × A)} (hF : ∀ x, ¬ reach F x x)
    {a b : A} (hne : a ≠ b) (h : ¬ reach F b a) (x : A) : ¬ reach (F ++ [(a, b)]) x x := by
  let R (i j : A) := (i, j) ∈ F
  have aux {u v : A} (p : reach (F ++ [(a, b)]) u v) :
      TransGen R u v ∨ (ReflTransGen R u a ∧ ReflTransGen R b v) := by
    induction p with
    | single e =>
      rcases List.mem_append.mp e with e | e
      · exact .inl (.single e)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
        exact .inr ⟨.refl, .refl⟩
    | tail _ e ih =>
      rcases List.mem_append.mp e with e | e
      · exact ih.imp (fun p => p.tail e) fun p => ⟨p.1, p.2.tail e⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
        exact .inr ⟨ih.elim (fun p => p.to_reflTransGen) And.left, .refl⟩
  intro p
  rcases aux p with hx | ⟨h₁, h₂⟩
  · exact hF x hx
  · exact (reflTransGen_iff_eq_or_transGen.mp (h₂.trans h₁)).elim hne h

private theorem acyclic {l : List (A × A)} (hn : ∀ e ∈ l, e.1 ≠ e.2) :
    ∀ a, ¬ reach (lockedPairs l) a a := by
  induction l using List.reverseRecOn with
  | nil =>
    intro a h
    obtain ⟨_, he, _⟩ := TransGen.head'_iff.mp h
    exact List.not_mem_nil he
  | append_singleton l e ih =>
    obtain ⟨a, b⟩ := e
    have h := ih (fun e he => hn e (List.mem_append_left _ he))
    rw [append_lock]
    split
    · exact h
    · exact acyclic_insert h (hn (a, b) (by simp)) (by assumption)

private noncomputable abbrev weight (P : Profile A V) (a b : A) := (supporters P a b).card

-- Each considered edge is either locked, or already opposed by a path of at least its strength.
private theorem processed {P : Profile A V} {l : List (A × A)} (hl : IsConsiderationOrder P l)
    {a b : A} (he : (a, b) ∈ l) :
    (a, b) ∈ lockedPairs l ∨
      TransGen (fun x y => (x, y) ∈ lockedPairs l ∧ weight P a b ≤ weight P x y) b a := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem he
  by_cases h : reach (lockedPairs u) b a
  · right
    refine TransGen.mono (r := fun x y => (x, y) ∈ lockedPairs u) ?_ _ _ h
    intro x y hxy
    exact ⟨prefix_locks _ hxy, hl.2.2.2.rel_of_mem_append (locks_subset u hxy)
      List.mem_cons_self⟩
  · left
    rw [← List.singleton_append, ← List.append_assoc]
    exact prefix_locks v (by rw [append_lock, ite_eq_right h]; simp)

private theorem comparable {P : Profile A V} {l : List (A × A)} (hl : IsConsiderationOrder P l)
    {a b : A} (hne : a ≠ b) : reach (lockedPairs l) a b ∨ reach (lockedPairs l) b a := by
  have aux {x y : A} (he : (x, y) ∈ l) :
      reach (lockedPairs l) x y ∨ reach (lockedPairs l) y x :=
    (processed hl he).imp TransGen.single (TransGen.mono (fun _ _ h => h.1) _ _)
  exact (hl.2.2.1 a b hne).elim aux fun h => (aux h).symm

private theorem strong_path {P : Profile A V} {l : List (A × A)} (hl : IsConsiderationOrder P l)
    {a b : A} (hab : reach (lockedPairs l) a b) :
    TransGen (fun x y => (x, y) ∈ lockedPairs l ∧ weight P b a ≤ weight P x y) a b := by
  have hir := acyclic (fun e h => (hl.2.1 e h).1)
  have hne : a ≠ b := fun h => hir b (h ▸ hab)
  rcases hl.2.2.1 a b hne with h | h
  · rcases processed hl h with he | p
    · exact .single ⟨he, (hl.2.1 _ h).2.2⟩
    · exact (hir a (hab.trans (TransGen.mono (fun _ _ h => h.1) _ _ p))).elim
  · exact (processed hl h).resolve_left (fun he => hir a (hab.tail he))

-- Sort descending by strength, favouring forward edges on ties. At each prefix exactly
-- its forward edges have locked; a backward edge already has a blocking path.
private theorem realise [Finite A] (P : Profile A V) (R : Ranking A) (p : A)
    (ht : ∀ a, a ≠ p → R.lt p a)
    (paths : ∀ a b, R.lt a b → TransGen (fun x y => R.lt x y ∧ weight P y x ≤ weight P x y ∧
      weight P b a ≤ weight P x y) a b) :
    ∃ l, IsConsiderationOrder P l ∧ IsTop l p := by
  classical
  let := Fintype.ofFinite A
  let ok (e : A × A) := weight P e.2 e.1 < weight P e.1 e.2 ∨
    (weight P e.2 e.1 = weight P e.1 e.2 ∧ R.lt e.1 e.2)
  let key (e : A × A) := 2 * weight P e.1 e.2 + if R.lt e.1 e.2 then 1 else 0
  let cmp (x y : A × A) := decide (key y ≤ key x)
  let l := (Finset.univ.filter ok).toList.mergeSort cmp
  have mem (e : A × A) : e ∈ l ↔ ok e := by simp [l]
  have hn (e : A × A) (h : e ∈ l) : e.1 ≠ e.2 := by
    obtain ⟨a, b⟩ := e
    have he := (mem _).mp h
    intro heq
    change a = b at heq
    subst b
    exact he.elim (lt_irrefl _) fun h => R.irrefl _ h.2
  have hs : l.Pairwise fun x y => key y ≤ key x := by
    have h := List.pairwise_mergeSort (le := cmp) (fun a b c => by simp [cmp]; omega)
      (fun a b => by simp [cmp]; omega) (Finset.univ.filter ok).toList
    simpa only [cmp, decide_eq_true_eq] using h
  have hl : IsConsiderationOrder P l := by
    refine ⟨List.nodup_mergeSort.mpr (Finset.nodup_toList _), ?_, ?_, ?_⟩
    · intro e he
      have h := (mem e).mp he
      refine ⟨hn e he, ?_, h.elim le_of_lt fun h => h.1.le⟩
      intro hf
      have h' := (mem _).mp hf
      have ha : ¬ (R.lt e.1 e.2 ∧ R.lt e.2 e.1) := fun h => R.irrefl _ (R.trans h.1 h.2)
      simp only [ok] at h h'
      grind
    · intro a b h
      rw [mem, mem]
      have := R.total h
      simp only [ok]
      grind
    · exact hs.imp fun {a b} h => by
        change weight P b.1 b.2 ≤ weight P a.1 a.2
        simp only [key] at h
        split_ifs at h <;> omega
  have inv (u : List (A × A)) (hu : ∃ v, l = u ++ v) :
      ∀ a b, (a, b) ∈ lockedPairs u ↔ (a, b) ∈ u ∧ R.lt a b := by
    induction u using List.reverseRecOn with
    | nil => simp [lockedPairs]
    | append_singleton u e ih =>
      obtain ⟨a, b⟩ := e
      obtain ⟨v, hv⟩ := hu
      rw [List.append_assoc, List.singleton_append] at hv
      specialize ih ⟨_, hv⟩
      have he : (a, b) ∈ l := by rw [hv]; simp
      by_cases h : R.lt a b
      · have no : ¬ reach (lockedPairs u) b a := fun hba => R.irrefl a
          (R.trans h (transGen_minimal (r' := R.lt) (fun x y h => ((ih x y).mp h).2) _ _ hba))
        intro x y
        rw [append_lock, ite_eq_right no, List.mem_append, List.mem_append, ih]
        simp only [List.mem_singleton, Prod.mk.injEq]
        grind
      · have hba := (R.total (show a ≠ b from hn _ he)).resolve_left h
        have block : reach (lockedPairs u) b a := by
          refine TransGen.mono ?_ _ _ (paths b a hba)
          rintro x y ⟨hxy, hle, hgt⟩
          refine (ih _ _).mpr ⟨?_, hxy⟩
          have hin : (x, y) ∈ l := (mem _).mpr (hle.eq_or_lt.elim (fun e => .inr ⟨e, hxy⟩) Or.inl)
          have hk : key (a, b) < key (x, y) := by
            simp only [key, ite_eq_right h, ite_eq_left hxy]; omega
          rw [hv] at hin hs
          rcases List.mem_append.mp hin with h | h
          · exact h
          rcases List.mem_cons.mp h with heq | hy
          · exact (lt_irrefl _ (heq ▸ hk)).elim
          · have hw := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 _ hy
            exact (not_le.mpr hk hw).elim
        intro x y
        rw [append_lock, ite_eq_left block, List.mem_append, ih]
        simp only [List.mem_singleton, Prod.mk.injEq]
        grind
  refine ⟨l, hl, fun q hq => ?_⟩
  refine TransGen.mono ?_ _ _ (paths p q (ht q hq))
  rintro x y ⟨hxy, hle, -⟩
  exact (inv l ⟨[], by simp⟩ x y).mpr ⟨(mem _).mpr
    (hle.eq_or_lt.elim (fun e => .inr ⟨e, hxy⟩) Or.inl), hxy⟩

end Locking

private abbrev FullProfile (i : Election) := Profile (Candidate i) (Fin (i.2.1.length + 1))

private def sincere {i : Election} (P : FullProfile i) :=
  ∀ k : Fin i.2.1.length, ∀ a b : Candidate i,
    (P k.castSucc).lt a b ↔ (i.2.1.get k).idxOf a.1 < (i.2.1.get k).idxOf b.1

private theorem votes_eq {i : Election} {P : FullProfile i} (hs : sincere P)
    (a b : Candidate i) : weight P a b = score i.2.1 a.val b.val +
      (open Classical in if (P (Fin.last i.2.1.length)).lt a b then 1 else 0) := by
  classical
  let f (v : List ℕ) : ℕ := if v.idxOf a.1 < v.idxOf b.1 then 1 else 0
  have eq (V : Votes) : (V.map f).sum = score V a.1 b.1 := by
    induction V with
    | nil => rfl
    | cons v V ih =>
      rw [List.map_cons, List.sum_cons, ih]
      by_cases h : v.idxOf a.1 < v.idxOf b.1 <;> simp [f, score, h, Nat.add_comm]
  rw [weight, supporters, Finset.card_filter, Fin.sum_univ_castSucc, ← eq]
  congr 1
  calc
    _ = ∑ k : Fin i.2.1.length, f (i.2.1.get k) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [hs k, f]
    _ = _ := by
      rw [← List.sum_ofFn]
      change (List.ofFn (f ∘ i.2.1.get)).sum = _
      rw [← List.map_ofFn, List.ofFn_get]

private theorem feasible_iff {i : Election} (hw : WellFormed i) :
    RankedPairsManipulationFeasible i ↔ ∃ r, Explains i r := by
  classical
  constructor
  · rintro ⟨hp, P, hs, l, hl, top⟩
    let r (a b : ℕ) := ∀ ha : a ∈ i.1, ∀ hb : b ∈ i.1,
      reach (lockedPairs l) ⟨a, ha⟩ ⟨b, hb⟩
    have hir := acyclic (fun e h => (hl.2.1 e h).1)
    refine ⟨r, fun a ha h => hir _ (h ha ha), ?_, ?_, ?_, ?_⟩
    · exact fun _ _ _ hb _ _ h g ha hc => (h ha hb).trans (g hb hc)
    · intro a ha b hb h
      have hn : (⟨a, ha⟩ : Candidate i) ≠ ⟨b, hb⟩ := fun e => h (congrArg Subtype.val e)
      exact (comparable hl hn).imp (fun p _ _ => p) (fun p _ _ => p)
    · exact fun _ _ hn _ hb => top ⟨_, hb⟩ (fun e => hn (congrArg Subtype.val e))
    · intro a ha b hb hab
      refine TransGen.lift (p := fun x y => x ∈ i.1 ∧ y ∈ i.1 ∧
        strong (score i.2.1) r (score i.2.1 b a) x y) Subtype.val ?_ _ _
        (strong_path hl (hab ha hb))
      rintro x y ⟨he, hle⟩
      have hmaj : weight P y x ≤ weight P x y := (hl.2.1 _ (locks_subset l he)).2.2
      refine ⟨x.2, y.2, fun _ _ => .single he, ?_, ?_⟩
      · rw [votes_eq hs, votes_eq hs] at hmaj
        split_ifs at hmaj <;> omega
      · rw [votes_eq hs, votes_eq hs] at hle
        dsimp only at hle
        split_ifs at hle <;> omega
  · rintro ⟨r, hi, ht, hc, hp, hs⟩
    let R : Ranking (Candidate i) := {
      lt := fun a b => r a.val b.val
      irrefl := fun a => hi _ a.2
      trans := fun {a b c} => ht _ a.2 _ b.2 _ c.2
      total := fun {a b} hn => hc _ a.2 _ b.2 (fun e => hn (Subtype.ext e)) }
    let vote (k : Fin i.2.1.length) : Ranking (Candidate i) := {
      lt := fun a b => (i.2.1.get k).idxOf a.1 < (i.2.1.get k).idxOf b.1
      irrefl := fun _ => lt_irrefl _
      trans := fun h g => lt_trans h g
      total := fun {a b} hn => lt_or_gt_of_ne fun e => hn (Subtype.ext ((List.idxOf_inj
        ((hw.2.1 _ (List.get_mem _ k)).mem_iff.mpr a.2)).mp e)) }
    let P : FullProfile i := Fin.lastCases (motive := fun _ => Ranking (Candidate i)) R vote
    have honest : sincere P := by intro k a b; simp only [P, Fin.lastCases_castSucc]; rfl
    have w (a b : Candidate i) : weight P a b = score i.2.1 a.1 b.1 +
        if r a.1 b.1 then 1 else 0 := by
      rw [votes_eq honest]
      simp only [P, Fin.lastCases_last, R]
    refine ⟨hw.2.2, P, honest, realise P R _ (fun q h => hp _ q.2
      (fun e => h (Subtype.ext e))) ?_⟩
    intro a b hab
    have rev {x y : Candidate i} (h : R.lt x y) : ¬ r y.1 x.1 :=
      fun g => R.irrefl x (R.trans h g)
    let E (x y : Candidate i) := R.lt x y ∧ weight P y x ≤ weight P x y ∧
      weight P b a ≤ weight P x y
    have step (x y : Candidate i) (h : strong (score i.2.1) r (score i.2.1 b.1 a.1) x.1 y.1) :
        E x y := by
      refine ⟨h.1, ?_⟩
      rw [w, w, w, ite_eq_left h.1, ite_eq_right (rev hab),
        ite_eq_right (rev (x := x) (y := y) h.1)]
      exact h.2
    suffices ∀ d : ℕ, TransGen (fun x y => x ∈ i.1 ∧ y ∈ i.1 ∧
        strong (score i.2.1) r (score i.2.1 b.1 a.1) x y) a.1 d →
        ∀ hd : d ∈ i.1, TransGen E a ⟨d, hd⟩ from this _ (hs _ a.2 _ b.2 hab) b.2
    intro d h
    induction h with
    | single e => exact fun hd => .single (step a ⟨_, hd⟩ e.2.2)
    | tail _ e ih => exact fun hd => .tail (ih e.1) (step ⟨_, e.1⟩ ⟨_, hd⟩ e.2.2)

private def rel (T : Table) (x y : ℕ) := (x, y, x) ∈ T

private def checks (i : Election) (T : Table) : Prop :=
  (∀ a ∈ i.1, ¬ rel T a a) ∧
  (∀ a ∈ i.1, ∀ b ∈ i.1, ∀ c ∈ i.1, rel T a b → rel T b c → rel T a c) ∧
  (∀ a ∈ i.1, ∀ b ∈ i.1, a ≠ b → rel T a b ∨ rel T b a) ∧
  (∀ a ∈ i.1, a ≠ i.2.2 → rel T i.2.2 a) ∧
  ∀ a ∈ i.1, ∀ b ∈ i.1, ∀ c ∈ i.1, (a, b, c) ∈ T →
    ∃ z ∈ i.1, strong (score i.2.1) (rel T) (score i.2.1 b c) a z ∧ (z = b ∨ (z, b, c) ∈ T)

private theorem sound {i : Election} {T : Table} (h : checks i T) : Explains i (rel T) := by
  obtain ⟨hi, ht, hc, hp, hs⟩ := h
  refine ⟨hi, ht, hc, hp, fun a ha b hb hab => ?_⟩
  let R (x y : Candidate i) := rel T y.val x.val
  let : IsTrans _ R := ⟨fun x y z hxy hyz => ht _ z.2 _ y.2 _ x.2 hyz hxy⟩
  let : Std.Irrefl R := ⟨fun x => hi _ x.2⟩
  suffices ∀ x : Candidate i, (x.val, b, a) ∈ T →
      TransGen (fun u v => u ∈ i.1 ∧ v ∈ i.1 ∧
        strong (score i.2.1) (rel T) (score i.2.1 b a) u v) x.val b from this ⟨a, ha⟩ hab
  intro x
  induction x using (Finite.wellFounded_of_trans_of_irrefl R).induction with
  | h x ih =>
    intro hx
    obtain ⟨z, hz, he, rfl | hz'⟩ := hs _ x.2 _ hb _ ha hx
    · exact .single ⟨x.2, hz, he⟩
    · exact .head ⟨x.2, hz, he⟩ (ih ⟨z, hz⟩ he.1 hz')

private noncomputable def bound : Polynomial ℕ :=
  Polynomial.C 32 * (Polynomial.X + 1) ^ 4

private theorem table_size {i : Election} {x : List Bool} (hx : bitDecode x = some i)
    {T : Table} (ht : T.Sublist (i.1 ×ˢ (i.1 ×ˢ i.1))) :
    (bitEncode T).length ≤ bound.eval x.length := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hu := decoded_list_nat_encode_length_le (decode_pair_fields hx).1
  have hv := length_frames x
  have small (a : ℕ) (ha : a ∈ i.1) : (bitEncode a).length ≤ 3 * x.length := by
    obtain ⟨l, m, he⟩ := List.append_of_mem ha
    rw [he, PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append, List.length_append,
      length_delimit] at hu
    omega
  have hlen : T.length ≤ (x.length + 1) ^ 3 := by
    refine ht.length_le.trans ?_
    rw [List.length_product, List.length_product, pow_succ, pow_two, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hb (e : ℕ × ℕ × ℕ) (he : e ∈ T) :
      (delimit (bitEncode e)).length ≤ 32 * (x.length + 1) := by
    obtain ⟨a, b, c⟩ := e
    have hm := ht.subset he
    simp only [List.mem_product] at hm
    have := small a hm.1
    have := small b hm.2.1
    have := small c hm.2.2
    simp only [length_delimit, PolyRaw.encode_pair, List.length_append]
    omega
  have hsum (L : Table) (hL : L ⊆ T) :
      (bitEncode L).length ≤ 32 * (x.length + 1) * L.length := by
    induction L with
    | nil => simp [PolyRaw.encode_nil]
    | cons e l ih =>
      have := hb e (hL (by simp))
      have := ih (fun _ h => hL (List.mem_cons_of_mem _ h))
      rw [PolyRaw.encode_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  refine (hsum T (by exact fun _ h => h)).trans ((Nat.mul_le_mul_left _ hlen).trans ?_)
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [Nat.mul_assoc, ← pow_succ']

private theorem complete {i : Election} (hw : WellFormed i) {r : ℕ → ℕ → Prop} (h : Explains i r)
    {x : List Bool} (hx : bitDecode x = some i) :
    ∃ T : Table, (bitEncode T).length ≤ bound.eval x.length ∧ checks i T := by
  classical
  obtain ⟨hi, ht, hc, hp, hs⟩ := h
  let E (b c x y : ℕ) := x ∈ i.1 ∧ y ∈ i.1 ∧ strong (score i.2.1) r (score i.2.1 b c) x y
  let T : Table := (i.1 ×ˢ (i.1 ×ˢ i.1)).filter fun e =>
    decide (TransGen (E e.2.1 e.2.2) e.1 e.2.1)
  have mem (a b c : ℕ) (ha : a ∈ i.1) (hb : b ∈ i.1) (hc : c ∈ i.1) :
      (a, b, c) ∈ T ↔ TransGen (E b c) a b := by simp [T, ha, hb, hc]
  have he (a : ℕ) (ha : a ∈ i.1) (b : ℕ) (hb : b ∈ i.1) : rel T a b ↔ r a b := by
    rw [rel, mem _ _ _ ha hb ha]
    refine ⟨?_, hs a ha b hb⟩
    suffices ∀ d, TransGen (E b a) a d → d ∈ i.1 ∧ r a d from fun h => (this _ h).2
    intro d hd
    induction hd with
    | single e => exact ⟨e.2.1, e.2.2.1⟩
    | tail _ e ih => exact ⟨e.2.1, ht _ ha _ ih.1 _ e.2.1 ih.2 e.2.2.1⟩
  refine ⟨T, table_size hx (List.filter_sublist), fun a ha h => hi a ha ((he a ha a ha).mp h),
    ?_, ?_, ?_, ?_⟩
  · intro a ha b hb c hc' hab hbc
    exact (he _ ha _ hc').mpr (ht a ha b hb c hc' ((he _ ha _ hb).mp hab) ((he _ hb _ hc').mp hbc))
  · intro a ha b hb hn
    exact (hc a ha b hb hn).imp (he _ ha _ hb).mpr (he _ hb _ ha).mpr
  · intro a ha hn
    exact (he _ hw.2.2 _ ha).mpr (hp a ha hn)
  · intro a ha b hb c hc' ht'
    obtain ⟨z, ⟨_, hz, hr, hst⟩, rest⟩ := TransGen.head'_iff.mp ((mem a b c ha hb hc').mp ht')
    refine ⟨z, hz, ⟨(he _ ha _ hz).mpr hr, hst⟩, ?_⟩
    exact (reflTransGen_iff_eq_or_transGen.mp rest).imp Eq.symm (mem _ _ _ hz hb hc').mpr

section Verification

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
  {P Q : A → Prop}

private theorem negTest (hp : Test P) : Test fun a => ¬ P a := by
  obtain ⟨_, ht, he⟩ := hp
  exact ⟨_, polyNotB ht, fun hd => by rw [Bool.not_eq_true', ← Bool.not_eq_true, he hd]⟩

private theorem orTest (hp : Test P) (hq : Test Q) : Test fun a => P a ∨ Q a := by
  obtain ⟨_, hf, he⟩ := hp
  obtain ⟨_, hg, hh⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hf hg, fun hd => by rw [Bool.or_eq_true, he hd, hh hd]⟩

private theorem impTest (hp : Test P) (hq : Test Q) : Test fun a => P a → Q a :=
  (orTest (negTest hp) hq).congr fun _ => imp_iff_not_or.symm

private theorem exTest {f : A → List B} (hf : Calc f) {R : A → B → Prop}
    (hp : Test fun z : A × B => R z.1 z.2) : Test fun a => ∃ b ∈ f a, R a b :=
  (negTest (hf.all (P := fun a b => ¬ R a b) (negTest hp))).congr fun _ => by simp

private theorem idx_le {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    l.idxOf (l.getD k 0) ≤ k := by
  rw [List.getD_eq_getElem _ _ hk, ← Nat.lt_succ_iff, ← List.mem_take_iff_idxOf_lt
    (List.getElem_mem hk)]
  exact List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩

private theorem before_iff (l : List ℕ) (a b : ℕ) :
    (∃ k, k < l.length ∧ l.getD k 0 = a ∧
      ∀ j < l.length, l.getD j 0 = b → k < j) ↔ l.idxOf a < l.idxOf b := by
  constructor
  · rintro ⟨k, hk, rfl, h⟩
    refine lt_of_le_of_lt (idx_le hk) ?_
    by_cases hb : l.idxOf b < l.length
    · exact h _ hb (by rw [List.getD_eq_getElem _ _ hb, List.getElem_idxOf])
    · omega
  · intro hab
    have ha := hab.trans_le List.idxOf_le_length
    refine ⟨_, ha, by rw [List.getD_eq_getElem _ _ ha, List.getElem_idxOf], ?_⟩
    rintro j hj rfl
    exact hab.trans_le (idx_le hj)

private theorem testBefore {l : A → List ℕ} {a b : A → ℕ} (hl : Calc l) (ha : Calc a)
    (hb : Calc b) : Test fun z => (l z).idxOf (a z) < (l z).idxOf (b z) := by
  have t := Calc.ident (A := A × ℕ)
  have s := Calc.ident (A := (A × ℕ) × ℕ)
  let F (z : A) (k : ℕ) := (l z).getD k 0 = a z ∧
    ∀ j < (l z).length, (l z).getD j 0 = b z → k < j
  have h : Test (fun q : A × ℕ => F q.1 q.2) := by
    unfold F
    refine (((t.fst.comp hl).getD t.snd 0).eq (t.fst.comp ha)).and
      ((t.fst.comp hl).forIndices (impTest ?_ (s.fst.snd.lt s.snd)))
    exact ((s.fst.fst.comp hl).getD s.snd 0).eq (s.fst.fst.comp hb)
  refine (negTest (hl.forIndices (P := fun z k => ¬ F z k) (negTest h))).congr fun z => ?_
  rw [← before_iff]
  simp only [not_forall, not_not, exists_prop, F]

private theorem leTest {u v : A → ℕ} (hu : Calc u) (hv : Calc v) : Test fun z => u z ≤ v z :=
  (negTest (hv.lt hu)).congr fun _ => not_lt

private theorem plusCalc {u v : A → ℕ} (hu : Calc u) (hv : Calc v) :
    Calc fun z => u z + v z := by
  obtain ⟨a, ha, ea⟩ := hu
  obtain ⟨b, hb, eb⟩ := hv
  refine ⟨_, polyEncodeAdd ha hb, ?_⟩
  intro x z hx
  have h₁ : Computability.decodeNat (a x) = u z := Option.some.inj (ea hx)
  have h₂ : Computability.decodeNat (b x) = v z := Option.some.inj (eb hx)
  dsimp only
  rw [h₁, h₂]
  exact bitDecode_bitEncode _

private theorem filterCalc {u : A → List B} (hu : Calc u) {R : A → B → Prop}
    [∀ a b, Decidable (R a b)] (hr : Test fun p : A × B => R p.1 p.2) :
    Calc fun z => (u z).filter fun b => decide (R z b) := by
  have emit := hr.branch (Calc.ident (A := A × B)).snd.single (Calc.const [])
  have eq (z : A) (l : List B) : (l.flatMap fun b => if R z b then [b] else []) =
      l.filter (fun b => decide (R z b)) := by
    induction l with
    | nil => rfl
    | cons b l ih => by_cases h : R z b <;> simp [h, ih]
  simpa only [eq] using hu.flatMap (g := fun z b => if R z b then [b] else []) emit

private theorem countCalc {u : A → List ℕ} {v : A → ℕ} (hu : Calc u) (hv : Calc v) :
    Calc fun z => (u z).count (v z) := by
  have t := Calc.ident (A := A × ℕ)
  simpa only [List.count_eq_length_filter, beq_eq_decide] using
    (filterCalc hu (R := fun z a => a = v z) (t.snd.eq (t.fst.comp hv))).length

private theorem calcScore {f : A → Votes} {a b : A → ℕ} (hf : Calc f) (ha : Calc a)
    (hb : Calc b) : Calc fun z => score (f z) (a z) (b z) := by
  have t := Calc.ident (A := A × List ℕ)
  exact (filterCalc hf (R := fun z v => v.idxOf (a z) < v.idxOf (b z))
    (testBefore t.snd (t.fst.comp ha) (t.fst.comp hb))).length

private theorem testMem {f : A → Table} {a b c : A → ℕ} (hf : Calc f) (ha : Calc a)
    (hb : Calc b) (hc : Calc c) : Test fun z => (a z, b z, c z) ∈ f z := by
  have t := Calc.ident (A := A × ℕ × ℕ × ℕ)
  refine (exTest hf (R := fun z e => e.1 = a z ∧ e.2.1 = b z ∧ e.2.2 = c z)
    ((t.snd.fst.eq (t.fst.comp ha)).and ((t.snd.snd.fst.eq (t.fst.comp hb)).and
      (t.snd.snd.snd.eq (t.fst.comp hc))))).congr fun z => ?_
  simp [Prod.exists]

private theorem testWF {f : A → Election} (hf : Calc f) : Test fun z => WellFormed (f z) := by
  have t := Calc.ident (A := A × ℕ)
  have v := Calc.ident (A := A × List ℕ)
  have H := hf.fst.all (P := fun z a => (f z).1.count a ≤ 1)
    (leTest (countCalc (t.fst.comp hf).fst t.snd) (Calc.const 1))
  have N : Test fun z => (f z).1.Nodup := by
    refine H.congr fun z => ?_
    rw [List.nodup_iff_count_le_one]
    exact ⟨fun h a => if ha : a ∈ (f z).1 then h a ha else by
      rw [List.count_eq_zero_of_not_mem ha]; omega, fun h a _ => h a⟩
  refine N.and ((hf.snd.fst.all (v.snd.perm (v.fst.comp hf).fst)).and ?_)
  exact (exTest hf.fst (R := fun z a => a = (f z).2.2)
    (t.snd.eq (t.fst.comp hf).snd.snd)).congr fun z => by simp

private theorem test : Test (fun p : Election × Table => WellFormed p.1 ∧ checks p.1 p.2) := by
  let S := Election × Table
  have t := Calc.ident (A := S)
  have u := Calc.ident (A := S × ℕ)
  have v := Calc.ident (A := (S × ℕ) × ℕ)
  have w := Calc.ident (A := ((S × ℕ) × ℕ) × ℕ)
  have y := Calc.ident (A := (((S × ℕ) × ℕ) × ℕ) × ℕ)
  unfold checks rel strong
  refine (testWF t.fst).and ((t.fst.fst.all (negTest ?_)).and
    ((t.fst.fst.all (u.fst.fst.fst.all (v.fst.fst.fst.fst.all (impTest ?_ (impTest ?_ ?_))))).and
    ((t.fst.fst.all (u.fst.fst.fst.all (impTest (negTest ?_) (orTest ?_ ?_)))).and
    ((t.fst.fst.all (impTest (negTest ?_) ?_)).and (t.fst.fst.all (u.fst.fst.fst.all
      (v.fst.fst.fst.fst.all (impTest ?_ (exTest w.fst.fst.fst.fst.fst ?_)))))))))
  · exact testMem u.fst.snd u.snd u.snd u.snd
  · exact testMem w.fst.fst.fst.snd w.fst.fst.snd w.fst.snd w.fst.fst.snd
  · exact testMem w.fst.fst.fst.snd w.fst.snd w.snd w.fst.snd
  · exact testMem w.fst.fst.fst.snd w.fst.fst.snd w.snd w.fst.fst.snd
  · exact v.fst.snd.eq v.snd
  · exact testMem v.fst.fst.snd v.fst.snd v.snd v.fst.snd
  · exact testMem v.fst.fst.snd v.snd v.fst.snd v.snd
  · exact u.snd.eq u.fst.fst.snd.snd
  · exact testMem u.fst.snd u.fst.fst.snd.snd u.snd u.fst.fst.snd.snd
  · exact testMem w.fst.fst.fst.snd w.fst.fst.snd w.fst.snd w.snd
  · have T := y.fst.fst.fst.fst.snd
    have V := y.fst.fst.fst.fst.fst.snd.fst
    have a := y.fst.fst.fst.snd
    have b := y.fst.fst.snd
    have c := y.fst.snd
    have k := plusCalc (calcScore V a y.snd) (Calc.const 1)
    exact ((testMem T a y.snd a).and ((leTest (calcScore V y.snd a) k).and
      (leTest (calcScore V b c) k))).and (orTest (y.snd.eq b) (testMem T y.snd b c))

end Verification

open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private theorem membership : rankedPairsManipulationDec ∈ NP := by
  classical
  obtain ⟨g, hg, hg'⟩ := test
  let v (q : List Bool × List Bool) := (bitDecode (α := Election) q.1).isSome &&
    (bitDecode (α := Table) q.2).isSome && g (delimit q.1 ++ q.2)
  have hn := polyDecodable_nat
  have hi : PolyDecodable Election := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn)
  have ht : PolyDecodable Table := polyDecodable_list (polyDecodable_prod hn
    (polyDecodable_prod hn hn))
  refine ⟨bound, v, ?_, fun x => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have X := polyFirstFrame.comp hu
    have W := polyAfterFrame.comp hu
    refine polyFromRaw (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (hi _ X) (ht _ W)) ((polyPack X W).comp hg)) ?_
    rintro ⟨a, b⟩
    simp only [PolyRaw.encode_pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, v]
  · cases hx : bitDecode (α := Election) x with
    | none => simp [rankedPairsManipulationDec, hx, v]
    | some i =>
      simp only [rankedPairsManipulationDec, hx, decide_eq_true_eq]
      constructor
      · rintro ⟨hw, h⟩
        obtain ⟨r, hr⟩ := (feasible_iff hw).mp h
        obtain ⟨T, hl, hT⟩ := complete hw hr hx
        refine ⟨bitEncode T, hl, ?_⟩
        simpa [v, hx] using (hg' (MultipleDepotVehicleScheduling.decodePair hx
          (bitDecode_bitEncode T))).mpr ⟨hw, hT⟩
      · rintro ⟨w, -, hv⟩
        cases hd : bitDecode (α := Table) w with
        | none => simp [v, hd] at hv
        | some T =>
          obtain ⟨hw, hT⟩ := (hg' (MultipleDepotVehicleScheduling.decodePair hx hd)).mp
            (by simpa [v, hx, hd] using hv)
          exact ⟨hw, (feasible_iff hw).mpr ⟨_, sound hT⟩⟩

/-! ### Realising prescribed strengths by concrete ballots -/

private abbrev Edge := ℕ × ℕ
private abbrev Edges := List Edge

private def others (C : List ℕ) (e : Edge) := C.filter fun k => decide (k ≠ e.1 ∧ k ≠ e.2)

private def ballots (C : List ℕ) (e : Edge) : Votes :=
  [e.1 :: e.2 :: others C e, (others C e).reverse ++ [e.1, e.2]]

private theorem ballots_perm {C : List ℕ} (hC : C.Nodup) {e : Edge}
    (ha : e.1 ∈ C) (hb : e.2 ∈ C) (hne : e.1 ≠ e.2) :
    ∀ v ∈ ballots C e, v.Perm C := by
  have hd : (e.1 :: e.2 :: others C e).Nodup := by
    simp [others, hne, hC.filter]
  have h : (e.1 :: e.2 :: others C e).Perm C := by
    rw [List.perm_ext_iff_of_nodup hd hC]
    intro k
    simp only [others, List.mem_filter, decide_eq_true_eq, List.mem_cons]
    grind
  intro v hv
  simp only [ballots, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact h
  · exact (List.perm_append_comm.trans ((List.reverse_perm _).cons e.2 |>.cons e.1)).trans h

private theorem reverse_idx {C : List ℕ} (hC : C.Nodup) {a : ℕ} (ha : a ∈ C) :
    C.reverse.idxOf a = C.length - 1 - C.idxOf a := by
  have h := List.idxOf_lt_length_of_mem ha
  have hr : C.length - 1 - C.idxOf a < C.reverse.length := by rw [List.length_reverse]; omega
  have he : C.reverse[C.length - 1 - C.idxOf a] = a := by
    rw [List.getElem_reverse]
    have eq (k : ℕ) (hk : k < C.length) (e : k = C.idxOf a) : C[k] = a := by
      subst k; exact List.getElem_idxOf hk
    exact eq _ _ (by omega)
  simpa only [he] using ((List.reverse_perm C).nodup_iff.mpr hC).idxOf_getElem _ hr

private theorem ballot_score {C : List ℕ} (hd : C.Nodup) {x y : ℕ} (hx : x ∈ C)
    (hy : y ∈ C) (hne : x ≠ y) {a b : ℕ} (hab : a ≠ b) :
    score (ballots C (a, b)) x y + (if (a, b) = (y, x) then 1 else 0) =
      1 + (if (a, b) = (x, y) then 1 else 0) := by
  let r := others C (a, b)
  have ha : a ∉ r.reverse := by simp [r, others]
  have hb : b ∉ r.reverse := by simp [r, others]
  have ht (z : ℕ) (hz : z ∈ C) (hza : z ≠ a) (hzb : z ≠ b) : z ∈ r := by
    simp [r, others, hz, hza, hzb]
  have h₁ : (r.reverse ++ [a, b]).idxOf a = r.length := by
    simp [List.idxOf_append_of_notMem ha]
  have h₂ : (r.reverse ++ [a, b]).idxOf b = r.length + 1 := by
    simp [List.idxOf_append_of_notMem hb, List.idxOf_cons_ne _ hab]
  have h₃ (z : ℕ) (hz : z ∈ r) : (r.reverse ++ [a, b]).idxOf z = r.length - 1 - r.idxOf z :=
    (List.idxOf_append_of_mem (List.mem_reverse.mpr hz)).trans (reverse_idx (hd.filter _) hz)
  have hs : score (ballots C (a, b)) x y =
      (if (a :: b :: r).idxOf x < (a :: b :: r).idxOf y then 1 else 0) +
      (if (r.reverse ++ [a, b]).idxOf x < (r.reverse ++ [a, b]).idxOf y then 1 else 0) := by
    change score [a :: b :: r, r.reverse ++ [a, b]] x y = _
    simp only [score, List.filter_cons, decide_eq_true_eq, List.filter_nil]
    split_ifs <;> rfl
  rw [hs]
  have ox : x = a ∨ x = b ∨ (x ≠ a ∧ x ≠ b ∧ x ∈ r ∧ r.idxOf x < r.length) := by
    by_cases h : x = a
    · exact .inl h
    by_cases k : x = b
    · exact .inr (.inl k)
    exact .inr (.inr ⟨h, k, ht x hx h k, List.idxOf_lt_length_of_mem (ht x hx h k)⟩)
  have oy : y = a ∨ y = b ∨ (y ≠ a ∧ y ≠ b ∧ y ∈ r ∧ r.idxOf y < r.length) := by
    by_cases h : y = a
    · exact .inl h
    by_cases k : y = b
    · exact .inr (.inl k)
    exact .inr (.inr ⟨h, k, ht y hy h k, List.idxOf_lt_length_of_mem (ht y hy h k)⟩)
  have outer (z : ℕ) (ha : z ≠ a) (hb : z ≠ b) :
      (a :: b :: r).idxOf z = (r.idxOf z).succ.succ := by
    rw [List.idxOf_cons_ne _ ha.symm, List.idxOf_cons_ne _ hb.symm]
  rcases ox with rfl | rfl | ⟨xa, xb, xm, xl⟩ <;>
    rcases oy with rfl | rfl | ⟨ya, yb, ym, yl⟩ <;> try contradiction
  all_goals
    try have := mt (List.idxOf_inj xm).mp hne
    try rw [outer _ xa xb, h₃ _ xm]
    try rw [outer _ ya yb, h₃ _ ym]
    simp only [Prod.mk.injEq, List.idxOf_cons_self, List.idxOf_cons_ne _ hab, h₁, h₂]
    split_ifs <;> omega

private theorem profile_score {C : List ℕ} (hd : C.Nodup) {x y : ℕ} (hx : x ∈ C)
    (hy : y ∈ C) (hne : x ≠ y) (E : Edges) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    score (E.flatMap (ballots C)) x y + E.count (y, x) = E.length + E.count (x, y) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have h := ballot_score hd hx hy hne (hE e (by simp))
    have hs (V W : Votes) : score (V ++ W) x y = score V x y + score W x y := by
      simp [score]
    specialize ih (fun f hf => hE f (List.mem_cons_of_mem _ hf))
    simp only [Prod.mk.eta] at h
    simp only [List.flatMap_cons, hs, List.count_cons, beq_iff_eq, List.length_cons]
    omega

private def boosts (C : List ℕ) (g : ℕ → ℕ → ℕ) : Edges :=
  (C ×ˢ C).flatMap fun e => List.replicate (g e.1 e.2) e

private theorem count_boosts {C : List ℕ} (hd : C.Nodup) (g : ℕ → ℕ → ℕ)
    {x y : ℕ} (hx : x ∈ C) (hy : y ∈ C) : (boosts C g).count (x, y) = g x y := by
  let f (e : Edge) := List.replicate (g e.1 e.2) e
  have aux (l : Edges) : (l.flatMap f).count (x, y) = l.count (x, y) * g x y := by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.flatMap_cons, List.count_append, ih, List.count_cons, Nat.add_mul]
      by_cases he : e = (x, y) <;> simp [f, he, List.count_replicate, Nat.add_comm]
  exact (aux (C ×ˢ C)).trans (by rw [List.count_eq_one_of_mem (hd.product hd)
    (List.mem_product.mpr ⟨hx, hy⟩), one_mul])

/-! ### A switch for each possible choice of a vertex colour -/

open Cslib.Complexity.Karp (ColProper)

private def vertices (G : Edges) : List ℕ := G.flatMap fun e => [e.1, e.2]
private def options (G : Edges) : Edges := vertices G ×ˢ [0, 1, 2]
private def gate (x : Edge) : ℕ := 9 * x.1 + 3 * x.2 + 1
private def port (x : Edge) : ℕ := 9 * x.1 + 3 * x.2 + 2
private def sink (u : ℕ) : ℕ := 3 * u + 3

private def names (G : Edges) : List ℕ :=
  (0 :: ((vertices G).map sink ++ (options G).map gate ++ (options G).map port)).dedup

private def conflict (G : Edges) (x y : Edge) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (x.1 ≠ y.1 ∧ x.2 = y.2 ∧ ((x.1, y.1) ∈ G ∨ (y.1, x.1) ∈ G))

private def fixed (G : Edges) (a b : ℕ) : Prop :=
  ∃ x ∈ options G, (a = 0 ∧ b = gate x) ∨ (a = port x ∧ b = sink x.1) ∨
    (a = port x ∧ ∃ y ∈ options G, conflict G x y ∧ b = gate y)

private def switch (G : Edges) (a b : ℕ) : Prop :=
  ∃ x ∈ options G, a = gate x ∧ b = port x

private def threat (G : Edges) (a b : ℕ) : Prop :=
  ∃ u ∈ vertices G, a = sink u ∧ b = 0

open Classical in
private noncomputable def gain (G : Edges) (a b : ℕ) : ℕ :=
  if fixed G a b then 6 else if switch G a b then 4 else if threat G a b then 2 else 0

private noncomputable def attacks (G : Edges) := boosts (names G) (gain G)
private noncomputable def election (G : Edges) : Election :=
  (names G, (attacks G).flatMap (ballots (names G)), 0)

variable {G : Edges} {a b : ℕ} {x y : Edge}

private theorem opt : x ∈ options G ↔ x.1 ∈ vertices G ∧ x.2 < 3 := by
  obtain ⟨u, c⟩ := x
  simp [options]; omega

private theorem gate_inj (hx : x ∈ options G) (hy : y ∈ options G)
    (h : gate x = gate y) : x = y := by
  have := (opt.mp hx).2
  have := (opt.mp hy).2
  unfold gate at h
  exact Prod.ext (by omega) (by omega)

private theorem port_inj (hx : x ∈ options G) (hy : y ∈ options G)
    (h : port x = port y) : x = y := by
  exact gate_inj hx hy (by unfold gate; unfold port at h; omega)

private theorem named_zero (G : Edges) : 0 ∈ names G := by simp [names]
private theorem named_gate (hx : x ∈ options G) : gate x ∈ names G := by
  simp only [names, List.mem_dedup, List.mem_cons, List.mem_append]
  exact .inr (.inl (.inr (List.mem_map_of_mem hx)))
private theorem named_port (hx : x ∈ options G) : port x ∈ names G := by
  simp only [names, List.mem_dedup, List.mem_cons, List.mem_append]
  exact .inr (.inr (List.mem_map_of_mem hx))
private theorem named_sink (hu : a ∈ vertices G) : sink a ∈ names G := by
  simp only [names, List.mem_dedup, List.mem_cons, List.mem_append]
  exact .inr (.inl (.inl (List.mem_map_of_mem hu)))

private theorem fixed_end (h : fixed G a b) : (a = 0 ∨ ∃ x, a = port x) ∧
    ((∃ x, b = gate x) ∨ ∃ u, b = sink u) := by
  obtain ⟨x, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, y, _, _, rfl⟩)⟩ := h
  · exact ⟨.inl rfl, .inl ⟨_, rfl⟩⟩
  · exact ⟨.inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩⟩
  · exact ⟨.inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩⟩

private theorem fixed_stop {z : ℕ} (h : fixed G a b) (h' : fixed G b z) : False := by
  rcases (fixed_end h).2 with ⟨x, hx⟩ | ⟨u, hu⟩ <;>
    rcases (fixed_end h').1 with hh | ⟨y, hy⟩ <;>
    simp only [gate, port, sink] at * <;> omega

private theorem conflict_symm (h : conflict G x y) : conflict G y x := by
  unfold conflict at *; grind

private theorem no_clash (hx : x ∈ options G) : ¬ fixed G (port x) (gate x) := by
  rintro ⟨u, hu, (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, v, hv, hc, he⟩)⟩
  · unfold port at h; omega
  · unfold gate sink at h; omega
  · obtain rfl := port_inj hx hu h
    obtain rfl := gate_inj hx hv he
    simp [conflict] at hc

private theorem fixed_level (h : fixed G a b) : gain G a b = 6 ∧ gain G b a = 0 := by
  have hs : ¬ switch G b a := by
    rintro ⟨x, hx, rfl, rfl⟩
    exact no_clash hx h
  have ht : ¬ threat G b a := by
    rintro ⟨u, _, rfl, rfl⟩
    obtain ⟨x, _, (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ := h <;> simp only [gate, port, sink] at * <;> omega
  simp [gain, h, hs, ht, show ¬ fixed G b a from fixed_stop h]

private theorem switch_level (hx : x ∈ options G) :
    gain G (gate x) (port x) = 4 ∧ gain G (port x) (gate x) = 0 := by
  have hf : ¬ fixed G (gate x) (port x) := by
    intro h
    rcases (fixed_end h).1 with h | ⟨_, h⟩ <;> simp only [gate, port] at * <;> omega
  have hs : ¬ switch G (port x) (gate x) := by
    rintro ⟨_, _, h, _⟩; unfold gate port at h; omega
  have ht : ¬ threat G (port x) (gate x) := by
    rintro ⟨_, _, _, h⟩; unfold gate at h; omega
  have h : switch G (gate x) (port x) := ⟨_, hx, rfl, rfl⟩
  simp [gain, h, hf, hs, ht, no_clash hx]

private theorem threat_level (hu : a ∈ vertices G) :
    gain G (sink a) 0 = 2 ∧ gain G 0 (sink a) = 0 := by
  have hf : ¬ fixed G (sink a) 0 := by
    intro h
    rcases (fixed_end h).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp only [gate, sink] at * <;> omega
  have hr : ¬ fixed G 0 (sink a) := by
    rintro ⟨x, _, (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ <;> simp only [gate, port, sink] at * <;> omega
  have hs : ¬ switch G (sink a) 0 := by rintro ⟨_, _, _, h⟩; unfold port at h; omega
  have hk : ¬ switch G 0 (sink a) := by rintro ⟨_, _, h, _⟩; unfold gate at h; omega
  have ht : ¬ threat G 0 (sink a) := by rintro ⟨_, _, _, h⟩; unfold sink at h; omega
  have h : threat G (sink a) 0 := ⟨_, hu, rfl, rfl⟩
  simp [gain, hf, hr, hs, hk, ht, h]

private theorem attack_ok (he : x ∈ attacks G) :
    x.1 ∈ names G ∧ x.2 ∈ names G ∧ x.1 ≠ x.2 := by
  obtain ⟨⟨a, b⟩, hm, hx⟩ := List.mem_flatMap.mp he
  obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hx
  obtain ⟨ha, hb⟩ := List.mem_product.mp hm
  refine ⟨ha, hb, ?_⟩
  change a ≠ b
  intro h
  change gain G a b ≠ 0 at hn
  subst b
  have hf : ¬ fixed G a a := fun h => fixed_stop h h
  have hs : ¬ switch G a a := by rintro ⟨_, _, h, h'⟩; unfold gate at h; unfold port at h'; omega
  have ht : ¬ threat G a a := by rintro ⟨_, _, h, h'⟩; unfold sink at h; omega
  simp [gain, hf, hs, ht] at hn

private theorem valid (G : Edges) : WellFormed (election G) := by
  have hd : (names G).Nodup := List.nodup_dedup _
  refine ⟨hd, ?_, named_zero G⟩
  intro v hv
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hv
  obtain ⟨ha, hb, hn⟩ := attack_ok he
  exact ballots_perm hd ha hb hn _ h

private noncomputable abbrev total (G : Edges) := (attacks G).length
private noncomputable abbrev tally (G : Edges) := score (election G).2.1

private theorem margin (ha : a ∈ names G) (hb : b ∈ names G) (hn : a ≠ b) :
    tally G a b + gain G b a = total G + gain G a b := by
  have hd : (names G).Nodup := List.nodup_dedup _
  have h := profile_score hd ha hb hn (attacks G) (fun _ he => (attack_ok he).2.2)
  unfold attacks at h
  rw [count_boosts hd _ ha hb, count_boosts hd _ hb ha] at h
  exact h

private def step (G : Edges) (r : ℕ → ℕ → Prop) (k a b : ℕ) : Prop :=
  a ∈ names G ∧ b ∈ names G ∧ strong (tally G) r k a b

private theorem forced {r : ℕ → ℕ → Prop} (h : Explains (election G) r)
    (ha : a ∈ names G) (hb : b ∈ names G) (hf : fixed G a b) : r a b := by
  obtain ⟨hi, _, hc, _, hp⟩ := h
  have hn : a ≠ b := by rintro rfl; exact fixed_stop hf hf
  refine (hc _ ha _ hb hn).resolve_right fun rev => ?_
  have he := margin ha hb hn
  obtain ⟨hg, hz⟩ := fixed_level hf
  have key {x y : ℕ} (hs : step G r (tally G a b) x y) : fixed G x y := by
    have hn' : x ≠ y := by rintro rfl; exact hi _ hs.1 hs.2.2.1
    have hm := margin hs.1 hs.2.1 hn'
    have hl := hs.2.2.2.2
    by_contra hn
    have hk : gain G x y ≤ 4 := by rw [gain, ite_eq_right hn]; split_ifs <;> omega
    omega
  obtain ⟨z, e, -⟩ := TransGen.head'_iff.mp (hp _ hb _ ha rev)
  exact fixed_stop hf (key e)

-- An attack of a sink on the favourite must be blocked. Its blocking path ends
-- with a port, and that port can only have been reached through its own switch.
private theorem chosen {r : ℕ → ℕ → Prop} (h : Explains (election G) r)
    {u : ℕ} (hu : u ∈ vertices G) : ∃ c : Fin 3, r (gate (u, c.val)) (port (u, c.val)) := by
  obtain ⟨hi, _, _, ht, hp⟩ := h
  have hu' := named_sink hu
  have hn : sink u ≠ 0 := by unfold sink; omega
  have hg := margin hu' (named_zero G) hn
  obtain ⟨hk, hz⟩ := threat_level hu
  let E := step G r (tally G (sink u) 0)
  have paths : TransGen E 0 (sink u) := hp _ (named_zero G) _ hu' (ht _ hu' hn)
  have pos {x y : ℕ} (he : E x y) : fixed G x y ∨ switch G x y ∨ threat G x y := by
    have hn' : x ≠ y := by rintro rfl; exact hi _ he.1 he.2.2.1
    have hm := margin he.1 he.2.1 hn'
    have hl : tally G (sink u) 0 ≤ tally G x y + 1 := he.2.2.2.2
    by_contra! h
    have h0 : gain G x y = 0 := by simp [gain, h.1, h.2.1, h.2.2]
    omega
  obtain ⟨z, rest, e⟩ := TransGen.tail'_iff.mp paths
  have port_end : ∃ x ∈ options G, z = port x ∧ x.1 = u := by
    rcases pos e with ⟨x, hx, (⟨_, h⟩ | ⟨h, h'⟩ | ⟨_, _, _, _, h⟩)⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · unfold gate sink at h; omega
    · exact ⟨x, hx, h, by unfold sink at h'; omega⟩
    · unfold sink gate at h; omega
    · unfold port sink at h; omega
    · contradiction
  obtain ⟨x, hx, rfl, rfl⟩ := port_end
  have hne : port x ≠ 0 := by unfold port; omega
  obtain ⟨w, _, e'⟩ := TransGen.tail'_iff.mp
    ((reflTransGen_iff_eq_or_transGen.mp rest).resolve_left hne)
  refine ⟨⟨x.2, (opt.mp hx).2⟩, ?_⟩
  rcases pos e' with hf | ⟨y, hy, rfl, he⟩ | ⟨_, _, _, h⟩
  · rcases (fixed_end hf).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp only [gate, port, sink] at * <;> omega
  · obtain rfl := port_inj hx hy he
    exact e'.2.2.1
  · contradiction

private theorem proper_of_order {r : ℕ → ℕ → Prop} (h : Explains (election G) r)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) : ∃ f, ColProper f G := by
  classical
  have ex (u : ℕ) : ∃ c : Fin 3, u ∈ vertices G → r (gate (u, c.val)) (port (u, c.val)) := by
    by_cases hu : u ∈ vertices G
    · obtain ⟨c, hc⟩ := chosen h hu
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun hv => (hu hv).elim⟩
  choose f hf using ex
  refine ⟨f, ?_⟩
  rintro ⟨u, v⟩ he eq
  have hu : u ∈ vertices G := List.mem_flatMap.mpr ⟨(u, v), he, by simp⟩
  have hv : v ∈ vertices G := List.mem_flatMap.mpr ⟨(u, v), he, by simp⟩
  let x := (u, (f u).val)
  let y := (v, (f v).val)
  have hx : x ∈ options G := opt.mpr ⟨hu, (f u).isLt⟩
  have hy : y ∈ options G := opt.mpr ⟨hv, (f v).isLt⟩
  have hc : conflict G x y := .inr ⟨hG _ he, congrArg Fin.val eq, .inl he⟩
  have edge {s t : Edge} (hs : s ∈ options G) (ht : t ∈ options G) (h' : conflict G s t) :
      r (port s) (gate t) := forced h (named_port hs) (named_gate ht)
    ⟨s, hs, .inr (.inr ⟨rfl, t, ht, h', rfl⟩)⟩
  have tr := h.2.1
  have xy := tr _ (named_gate hx) _ (named_port hx) _ (named_gate hy) (hf u hu) (edge hx hy hc)
  have yx := tr _ (named_gate hy) _ (named_port hy) _ (named_gate hx) (hf v hv)
    (edge hy hx (conflict_symm hc))
  exact h.1 _ (named_gate hx) (tr _ (named_gate hx) _ (named_gate hy) _ (named_gate hx) xy yx)

-- Place the ports of unused colours first after 0, then the open switches, then
-- the gates of the unused colours, and finally all the sinks. Break ties by name.
private def stage (f : ℕ → Fin 3) (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 3 = 0 then 5 else
    if n % 3 = 1 then (if (f (n / 9)).val = n % 9 / 3 then 2 else 4)
    else if (f (n / 9)).val = n % 9 / 3 then 3 else 1

private def earlier (f : ℕ → Fin 3) (a b : ℕ) :=
  stage f a < stage f b ∨ (stage f a = stage f b ∧ a < b)

variable {f : ℕ → Fin 3}

private theorem gate_stage (hx : x ∈ options G) :
    stage f (gate x) = if (f x.1).val = x.2 then 2 else 4 := by
  have := (opt.mp hx).2
  have a : gate x ≠ 0 := by unfold gate; omega
  have b : gate x % 3 = 1 := by unfold gate; omega
  have c : gate x / 9 = x.1 := by unfold gate; omega
  have d : gate x % 9 / 3 = x.2 := by unfold gate; omega
  simp [stage, a, b, c, d]

private theorem port_stage (hx : x ∈ options G) :
    stage f (port x) = if (f x.1).val = x.2 then 3 else 1 := by
  have := (opt.mp hx).2
  have a : port x ≠ 0 := by unfold port; omega
  have b : port x % 3 = 2 := by unfold port; omega
  have c : port x / 9 = x.1 := by unfold port; omega
  have d : port x % 9 / 3 = x.2 := by unfold port; omega
  simp [stage, a, b, c, d]

private theorem sink_stage (u : ℕ) : stage f (sink u) = 5 := by
  have a : sink u ≠ 0 := by unfold sink; omega
  have b : sink u % 3 = 0 := by unfold sink; omega
  simp [stage, a, b]

private theorem fixed_forward (hf : ColProper f G) (h : fixed G a b) : earlier f a b := by
  left
  obtain ⟨x, hx, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, y, hy, hc, rfl⟩)⟩ := h
  · rw [gate_stage hx, show stage f 0 = 0 from rfl]; split <;> decide
  · rw [port_stage hx, sink_stage]; split <;> decide
  · rw [port_stage hx, gate_stage hy]
    split_ifs with h₁ h₂ <;> try decide
    rcases hc with ⟨he, hn⟩ | ⟨_, he, hg | hg⟩
    · rw [he] at h₁
      exact (hn (h₁.symm.trans h₂)).elim
    · exact (hf (x.1, y.1) hg (Fin.ext (h₁.trans (he.trans h₂.symm)))).elim
    · exact (hf (y.1, x.1) hg (Fin.ext (h₂.trans (he.symm.trans h₁.symm)))).elim

private theorem earlier_ne (h : earlier f a b) : a ≠ b := by unfold earlier at h; grind

private theorem good_step (ha : a ∈ names G) (hb : b ∈ names G) (h : earlier f a b)
    {t : ℕ} (hr : gain G b a = 0) (hk : t ≤ total G + gain G a b + 1) :
    step G (earlier f) t a b := by
  have := margin ha hb (earlier_ne h)
  have := margin hb ha (earlier_ne h).symm
  exact ⟨ha, hb, h, by omega, by omega⟩

private theorem fixed_step (hf : ColProper f G) (ha : a ∈ names G) (hb : b ∈ names G)
    {t : ℕ} (hk : t ≤ total G + 6) (h : fixed G a b) : step G (earlier f) t a b :=
  good_step ha hb (fixed_forward hf h) (fixed_level h).2 (by rw [(fixed_level h).1]; omega)

private theorem open_step (hx : x ∈ options G) (h : (f x.1).val = x.2)
    {t : ℕ} (hk : t ≤ total G + 4) : step G (earlier f) t (gate x) (port x) := by
  have he : earlier f (gate x) (port x) := Or.inl (by rw [gate_stage hx, port_stage hx]; simp [h])
  exact good_step (named_gate hx) (named_port hx) he (switch_level hx).2
    (by rw [(switch_level hx).1]; omega)

private theorem order_of_proper (hf : ColProper f G) : Explains (election G) (earlier f) := by
  have zero (x : ℕ) (h : x ≠ 0) : earlier f 0 x := by
    have : stage f 0 = 0 := rfl
    unfold earlier; omega
  refine ⟨fun _ _ h => earlier_ne h rfl, ?_, ?_, fun a _ h => zero a h, ?_⟩
  · intro a _ b _ c _ h g
    unfold earlier at *; omega
  · intro a _ b _ h
    unfold earlier; omega
  intro a ha b hb hab
  change a ∈ names G at ha
  change b ∈ names G at hb
  change TransGen (step G (earlier f) (tally G b a)) a b
  have h := margin hb ha (earlier_ne hab).symm
  by_cases hf' : fixed G b a
  · have hba := fixed_forward hf hf'
    unfold earlier at hab hba; omega
  by_cases hs : switch G b a
  · obtain ⟨x, hx, rfl, rfl⟩ := hs
    have bad : (f x.1).val ≠ x.2 := by
      intro h
      unfold earlier at hab
      rw [port_stage hx, gate_stage hx, ite_eq_left h, ite_eq_left h] at hab
      omega
    let y := (x.1, (f x.1).val)
    have hy : y ∈ options G := opt.mpr ⟨(opt.mp hx).1, (f x.1).isLt⟩
    have hc : conflict G x y := .inl ⟨rfl, bad.symm⟩
    have level := (switch_level hx).1
    exact .head (fixed_step hf ha (named_gate hy) (by omega)
      ⟨x, hx, .inr (.inr ⟨rfl, y, hy, hc, rfl⟩)⟩) (.tail (.single (open_step hy rfl (by omega)))
      (fixed_step hf (named_port hy) hb (by omega) ⟨y, hy, .inr
        (.inr ⟨rfl, x, hx, conflict_symm hc, rfl⟩)⟩))
  by_cases ht : threat G b a
  · obtain ⟨u, hu, rfl, rfl⟩ := ht
    let x := (u, (f u).val)
    have hx : x ∈ options G := opt.mpr ⟨hu, (f u).isLt⟩
    have level := (threat_level hu).1
    exact .head (fixed_step hf ha (named_gate hx) (by omega) ⟨x, hx, .inl ⟨rfl, rfl⟩⟩)
      (.tail (.single (open_step hx rfl (by omega)))
        (fixed_step hf (named_port hx) hb (by omega) ⟨x, hx, .inr (.inl ⟨rfl, rfl⟩)⟩))
  have hz : gain G b a = 0 := by simp [gain, hf', hs, ht]
  exact .single (good_step ha hb hab hz (by omega))

private theorem election_iff (hG : ∀ e ∈ G, e.1 ≠ e.2) :
    RankedPairsManipulationFeasible (election G) ↔ ∃ f, ColProper f G := by
  rw [feasible_iff (valid G)]
  exact ⟨fun ⟨_, hr⟩ => proper_of_order hr hG, fun ⟨_, hf⟩ => ⟨_, order_of_proper hf⟩⟩

/-! ### Computing the profile on the decoded graph -/

section Emit

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

private theorem catCalc {u v : A → List B} (hu : Calc u) (hv : Calc v) :
    Calc fun z => u z ++ v z := by
  obtain ⟨_, hp, he⟩ := hu
  obtain ⟨_, hq, hf⟩ := hv
  exact ⟨_, polyAppend hp hq, fun hd => MultipleDepotVehicleScheduling.decodeAppend (he hd) (hf hd)⟩

private theorem consCalc {u : A → B} {v : A → List B} (hu : Calc u) (hv : Calc v) :
    Calc fun z => u z :: v z := catCalc hu.single hv

private theorem prodCalc {u : A → List B} {v : A → List D} (hu : Calc u) (hv : Calc v) :
    Calc fun z => u z ×ˢ v z := by
  have t := Calc.ident (A := A × B)
  have w := Calc.ident (A := (A × B) × D)
  exact hu.flatMap (g := fun z a => (v z).map (a, ·))
    ((t.fst.comp hv).map (g := fun q d => (q.2, d)) (w.fst.snd.pair w.snd))

private theorem memTest {u : A → ℕ} {v : A → List ℕ} (hu : Calc u) (hv : Calc v) :
    Test fun z => u z ∈ v z := by
  have t := Calc.ident (A := A × ℕ)
  exact (exTest hv (R := fun z a => a = u z) (t.snd.eq (t.fst.comp hu))).congr fun _ => by simp

-- Reversal and deletion of duplicates both fold from an empty list, prepending
-- or discarding the current element. The accumulator never outgrows the input.
private theorem prependFold {u : A → List ℕ} (hu : Calc u) (F : List ℕ × ℕ → List ℕ)
    (hf : Calc F) (hstep : ∀ l a, F (l, a) = l ∨ F (l, a) = a :: l) :
    Calc fun z => (u z).foldl (fun l a => F (l, a)) [] := by
  obtain ⟨canon, hc, ec⟩ := polyCanonical_list polyCanonical_nat
  have raw : PolyRaw F := by
    obtain ⟨run, hp, ep⟩ := hf
    exact ⟨_, hp.comp hc, fun p => ec _ _ (ep (bitDecode_bitEncode p))⟩
  have lens (l acc : List ℕ) :
      (bitEncode (l.foldl (fun c a => F (c, a)) acc)).length ≤
        (bitEncode acc).length + (bitEncode l).length := by
    induction l generalizing acc with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append]
      refine (ih (F (acc, a))).trans ?_
      rcases hstep acc a with h | h
      · rw [h]; omega
      · rw [h, PolyRaw.encode_cons, List.length_append]; omega
  have hfold := raw.foldl Polynomial.X fun c l => by
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    exact (lens l c).trans (by omega)
  obtain ⟨run, hp, ep⟩ := ((PolyRaw.const ([] : List ℕ)).pair PolyRaw.id).comp hfold
  obtain ⟨v, hv, ev⟩ := hu
  refine ⟨_, (hv.comp hc).comp hp, ?_⟩
  intro x z hx
  simp only [Function.comp_apply, ec _ _ (ev hx), ep, bitDecode_bitEncode]

private theorem reverseCalc {u : A → List ℕ} (hu : Calc u) : Calc fun z => (u z).reverse := by
  have t := Calc.ident (A := List ℕ × ℕ)
  have h := prependFold hu (fun p => p.2 :: p.1) (consCalc t.snd t.fst) (fun _ _ => .inr rfl)
  have eq (l : List ℕ) : l.foldl (fun c a => a :: c) [] = l.reverse :=
    List.reverse_injective (by rw [List.reverse_foldl, List.reverse_reverse])
  simpa only [eq] using h

private theorem dedupCalc {u : A → List ℕ} (hu : Calc u) : Calc fun z => (u z).dedup := by
  let F (p : List ℕ × ℕ) := if p.2 ∈ p.1 then p.1 else p.2 :: p.1
  have t := Calc.ident (A := List ℕ × ℕ)
  have hf : Calc F := (memTest t.snd t.fst).branch t.fst (consCalc t.snd t.fst)
  have h := prependFold (reverseCalc hu) F hf (by intro l a; unfold F; split <;> simp)
  have eq (l : List ℕ) : l.reverse.foldl (fun c a => F (c, a)) [] = l.dedup := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      by_cases ha : a ∈ l <;> simp [F, ha]
  simpa only [eq] using h

private theorem scaleCalc (n : ℕ) {u : A → ℕ} (hu : Calc u) : Calc fun z => n * u z := by
  induction n with
  | zero => simpa only [Nat.zero_mul] using (Calc.const (A := A) 0)
  | succ n ih => simpa only [Nat.succ_mul] using plusCalc ih hu

private theorem gateCalc {u : A → Edge} (hu : Calc u) : Calc fun z => gate (u z) :=
  plusCalc (plusCalc (scaleCalc 9 hu.fst) (scaleCalc 3 hu.snd)) (Calc.const 1)

private theorem portCalc {u : A → Edge} (hu : Calc u) : Calc fun z => port (u z) :=
  plusCalc (plusCalc (scaleCalc 9 hu.fst) (scaleCalc 3 hu.snd)) (Calc.const 2)

private theorem sinkCalc {u : A → ℕ} (hu : Calc u) : Calc fun z => sink (u z) :=
  plusCalc (scaleCalc 3 hu) (Calc.const 3)

private theorem verticesCalc {g : A → Edges} (hg : Calc g) : Calc fun z => vertices (g z) := by
  have e := (Calc.ident (A := A × Edge)).snd
  exact hg.flatMap (g := fun _ e => [e.1, e.2]) (consCalc e.fst e.snd.single)

private theorem optionsCalc {g : A → Edges} (hg : Calc g) : Calc fun z => options (g z) :=
  prodCalc (verticesCalc hg) (Calc.const [0, 1, 2])

private theorem namesCalc {g : A → Edges} (hg : Calc g) : Calc fun z => names (g z) := by
  have e := (Calc.ident (A := A × Edge)).snd
  exact dedupCalc (consCalc (Calc.const 0) (catCalc (catCalc
    ((verticesCalc hg).map (g := fun _ => sink) (sinkCalc (Calc.ident (A := A × ℕ)).snd))
    ((optionsCalc hg).map (g := fun _ => gate) (gateCalc e)))
    ((optionsCalc hg).map (g := fun _ => port) (portCalc e))))

private theorem edgeTest {g : A → Edges} {u v : A → ℕ} (hg : Calc g) (hu : Calc u)
    (hv : Calc v) : Test fun z => (u z, v z) ∈ g z := by
  have t := Calc.ident (A := A × Edge)
  exact (exTest hg (R := fun z e => e.1 = u z ∧ e.2 = v z)
    ((t.snd.fst.eq (t.fst.comp hu)).and (t.snd.snd.eq (t.fst.comp hv)))).congr fun _ => by
      simp [Prod.exists]

private theorem conflictTest {g : A → Edges} {u v : A → Edge} (hg : Calc g) (hu : Calc u)
    (hv : Calc v) : Test fun z => conflict (g z) (u z) (v z) :=
  orTest ((hu.fst.eq hv.fst).and (negTest (hu.snd.eq hv.snd)))
    ((negTest (hu.fst.eq hv.fst)).and ((hu.snd.eq hv.snd).and
      (orTest (edgeTest hg hu.fst hv.fst) (edgeTest hg hv.fst hu.fst))))

private theorem fixedTest {g : A → Edges} {e : A → Edge} (hg : Calc g) (he : Calc e) :
    Test fun z => fixed (g z) (e z).1 (e z).2 := by
  have q := Calc.ident (A := A × Edge)
  have s := Calc.ident (A := (A × Edge) × Edge)
  have a := (q.fst.comp he).fst
  have b := (q.fst.comp he).snd
  unfold fixed
  exact exTest (optionsCalc hg) (orTest ((a.eq (Calc.const 0)).and (b.eq (gateCalc q.snd)))
    (orTest ((a.eq (portCalc q.snd)).and (b.eq (sinkCalc q.snd.fst)))
      ((a.eq (portCalc q.snd)).and (exTest (optionsCalc (q.fst.comp hg))
        ((conflictTest (s.fst.fst.comp hg) s.fst.snd s.snd).and
          ((s.fst.comp b).eq (gateCalc s.snd)))))))

private theorem copiesCalc (n : ℕ) {e : A → Edge} (he : Calc e) :
    Calc fun z => List.replicate n (e z) := by
  induction n with
  | zero => exact Calc.const []
  | succ n ih => simp only [List.replicate_succ]; exact consCalc he ih

private theorem gainCalc {g : A → Edges} {e : A → Edge} (hg : Calc g) (he : Calc e) :
    Calc fun z => List.replicate (gain (g z) (e z).1 (e z).2) (e z) := by
  classical
  have q := Calc.ident (A := A × Edge)
  have u := Calc.ident (A := A × ℕ)
  have hs : Test fun z => switch (g z) (e z).1 (e z).2 := by
    unfold switch
    exact exTest (optionsCalc hg) (((q.fst.comp he).fst.eq (gateCalc q.snd)).and
      ((q.fst.comp he).snd.eq (portCalc q.snd)))
  have ht : Test fun z => threat (g z) (e z).1 (e z).2 := by
    unfold threat
    exact exTest (verticesCalc hg) (((u.fst.comp he).fst.eq (sinkCalc u.snd)).and
      ((u.fst.comp he).snd.eq (Calc.const 0)))
  convert (fixedTest hg he).branch (copiesCalc 6 he)
    (hs.branch (copiesCalc 4 he) (ht.branch (copiesCalc 2 he) (copiesCalc 0 he))) using 1
  funext z
  unfold gain
  split_ifs <;> rfl

private theorem ballotsCalc {c : A → List ℕ} {e : A → Edge} (hc : Calc c) (he : Calc e) :
    Calc fun z => ballots (c z) (e z) := by
  have t := Calc.ident (A := A × ℕ)
  have h := filterCalc hc (R := fun z k => k ≠ (e z).1 ∧ k ≠ (e z).2)
    ((negTest (t.snd.eq (t.fst.comp he).fst)).and (negTest (t.snd.eq (t.fst.comp he).snd)))
  exact consCalc (consCalc he.fst (consCalc he.snd h))
    (catCalc (reverseCalc h) (consCalc he.fst he.snd.single)).single

private theorem electionCalc : Calc fun i : GraphColoring.GraphColoringInstance =>
    election i.2.1 := by
  have g := (Calc.ident (A := GraphColoring.GraphColoringInstance)).snd.fst
  have c := namesCalc g
  have t := Calc.ident (A := GraphColoring.GraphColoringInstance × Edge)
  have h : Calc fun i : GraphColoring.GraphColoringInstance => attacks i.2.1 :=
    (prodCalc c c).flatMap (g := fun i e => List.replicate (gain i.2.1 e.1 e.2) e)
      (gainCalc (t.fst.comp g) t.snd)
  exact c.pair ((h.flatMap (g := fun i => ballots (names i.2.1))
    (ballotsCalc (t.fst.comp c) t.snd)).pair (Calc.const 0))

end Emit

open GraphColoring.Hardness GraphColoring.Transducer Cslib.Complexity.Karp

private theorem reduction : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    rankedPairsManipulationDec := by
  classical
  obtain ⟨emit, hp, he⟩ := electionCalc
  refine ⟨emit ∘ (convF ∘ reduceCol), (isPolyTime_reduceCol.comp isPolyTime_convF).comp hp, ?_⟩
  intro z
  obtain ⟨n, es, eq, hb⟩ := reduceCol_range z
  have hw := wellFormed_target (n := n) (es := es) (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)
  have hG : ∀ e ∈ (target n es).2.1, e.1 < (target n es).1 ∧ e.2 < (target n es).1 ∧
      e.1 ≠ e.2 := fun e h => ⟨(hw.2 e h).1, (hw.2 e h).2.1, (hw.2 e h).2.2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, eq, convF_encodeE,
    ← graphColoringDec_target hb, Bool.eq_iff_iff]
  simp only [GraphColoring.graphColoringDec, rankedPairsManipulationDec, bitDecode_bitEncode,
    he (bitDecode_bitEncode (target n es)), decide_eq_true_eq, hw, valid, true_and,
    election_iff (G := (target n es).2.1) (fun e h => (hG e h).2.2)]
  exact colorable_iff_exists_colProper hG

/-- **RANKED PAIRS MANIPULATION (single manipulator, co-winner) is NP-complete.** Source: Xia,
Zuckerman, Procaccia, Conitzer and Rosenschein (2009), Theorem 4.1; Xia, Conitzer, Procaccia and
Rosenschein (2008), Theorem 2. -/
public theorem rankedPairsManipulation_npComplete :
    rankedPairsManipulationDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L rankedPairsManipulationDec :=
  Cslib.Complexity.NPComplete.mk membership (Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard reduction)

end MetaMathlibExt.Complexity.NPComplete.RankedPairsManipulation
