/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.List

/-!
# McNaughton's theorem

A nondeterministic Büchi automaton on finitely many states has an equivalent
deterministic Muller automaton, as stated by `Cslib.McNaughtonWanted.mcNaughton_wanted`.

The construction selects one predecessor per reachable state using the lexicographic
order of Büchi acceptance histories. In the resulting graph, a tracker follows all
descendants of a seed and resets whenever every surviving path has visited an
accepting state since its last reset. The Muller condition detects a persistent
tracker that resets infinitely often.
-/

@[expose] public section

namespace Cslib.McNaughtonWanted

open Cslib.Automata.NA
open Cslib.Automata.DA
open Cslib.Automata.ωAcceptor
open Filter

variable {Q A : Type*}

/-- Edges of a layered graph, specified by the unique parent of each vertex
that has a parent. -/
private abbrev Parents (Q : Type*) := ℕ → Q → Option Q

private inductive Descends (p : Parents Q) (i : ℕ) (q : Q) : ℕ → Q → Prop
  | refl : Descends p i q i q
  | step {j : ℕ} {r s : Q} :
      Descends p i q j r → p j s = some r → Descends p i q (j + 1) s

private lemma descends_le {p : Parents Q} {i j : ℕ} {q r : Q}
    (h : Descends p i q j r) : i ≤ j := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => exact ih.trans (Nat.le_succ _)

private lemma descends_same {p : Parents Q} {i : ℕ} {q r : Q}
    (h : Descends p i q i r) : q = r := by
  cases h with
  | refl => rfl
  | step h _ => have := descends_le h; omega

private lemma descends_trans {p : Parents Q} {i j k : ℕ} {q r s : Q}
    (h : Descends p i q j r) (h' : Descends p j r k s) : Descends p i q k s := by
  induction h' with
  | refl => exact h
  | step _ he ih => exact ih.step he

private lemma descends_split {p : Parents Q} {i j k : ℕ} {q s : Q}
    (h : Descends p i q k s) (hij : i ≤ j) (hjk : j ≤ k) :
    ∃ r, Descends p i q j r ∧ Descends p j r k s := by
  induction h with
  | refl =>
    have : j = i := le_antisymm hjk hij
    subst j
    exact ⟨q, .refl, .refl⟩
  | @step k r s h he ih =>
    by_cases hj : j ≤ k
    · obtain ⟨u, hu, hv⟩ := ih hj
      exact ⟨u, hu, hv.step he⟩
    · have : j = k + 1 := by omega
      subst j
      exact ⟨s, h.step he, .refl⟩

private lemma descends_unique {p : Parents Q} {i j : ℕ} {q r s : Q}
    (h : Descends p i q j s) (h' : Descends p i r j s) : q = r := by
  induction h with
  | refl => exact (descends_same h').symm
  | @step j u s h he ih =>
    cases h' with
    | refl => have := descends_le h; omega
    | step h' he' =>
      have := Option.some.inj (he.symm.trans he')
      subst_vars
      exact ih h'

private lemma branch_descends {p : Parents Q} {b : ℕ → Q}
    (hb : ∀ j, p j (b (j + 1)) = some (b j)) {i j : ℕ} (hij : i ≤ j) :
    Descends p i (b i) j (b j) := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih => exact ih.step (hb j)

/-- A vertex has descendants satisfying the target predicate at unbounded levels. -/
private def Live (p : Parents Q) (target : ℕ → Q → Prop) (i : ℕ) (q : Q) : Prop :=
  ∃ᶠ j in atTop, ∃ r, Descends p i q j r ∧ target j r

private lemma live_at [Finite Q] {p : Parents Q} {target : ℕ → Q → Prop}
    {i j : ℕ} {q : Q} (h : Live p target i q) (hij : i ≤ j) :
    ∃ r, Descends p i q j r ∧ Live p target j r := by
  have h' : ∃ᶠ k in atTop, ∃ r, Descends p i q j r ∧
      ∃ s, Descends p j r k s ∧ target k s := by
    apply (h.and_eventually (eventually_ge_atTop j)).mono
    rintro k ⟨⟨s, hs, ht⟩, hk⟩
    obtain ⟨r, hr, hs'⟩ := descends_split hs hij hk
    exact ⟨r, hr, s, hs', ht⟩
  obtain ⟨r, _, hr⟩ := (Set.finite_univ (α := Q)).frequently_exists.mp
    (h'.mono fun _ ⟨r, hr⟩ => ⟨r, Set.mem_univ _, hr⟩)
  obtain ⟨_, hd, _⟩ := hr.exists
  exact ⟨r, hd, hr.mono fun _ h => h.2⟩

private lemma live_child [Finite Q] {p : Parents Q} {target : ℕ → Q → Prop}
    {i : ℕ} {q : Q} (h : Live p target i q) :
    ∃ r, p i r = some q ∧ Live p target (i + 1) r := by
  obtain ⟨r, hr, hl⟩ := live_at h (Nat.le_succ i)
  refine ⟨r, ?_, hl⟩
  cases hr with
  | step h he => exact (descends_same h) ▸ he

private lemma descends_first {p : Parents Q} {i k : ℕ} {q s : Q}
    (h : Descends p i q k s) (hik : i < k) :
    ∃ r, p i r = some q ∧ Descends p (i + 1) r k s := by
  obtain ⟨r, hr, hs⟩ := descends_split h (Nat.le_succ i) hik
  refine ⟨r, ?_, hs⟩
  cases hr with
  | step h he => exact (descends_same h) ▸ he

private lemma live_root [Finite Q] {p : Parents Q} {target : ℕ → Q → Prop}
    {i : ℕ} {q q₀ : Q} (h : Live p target i q) (hroot : Descends p 0 q₀ i q) :
    ∃ b : ℕ → Q, b 0 = q₀ ∧ b i = q ∧
      (∀ j, p j (b (j + 1)) = some (b j)) ∧ ∀ j, Live p target j (b j) := by
  classical
  let nodes (j : ℕ) := {r : Q // Live p target (i + j) r}
  have hnext (j : ℕ) (r : nodes j) : ∃ s : nodes (j + 1),
      p (i + j) s.1 = some r.1 := by
    obtain ⟨s, hs, hl⟩ := live_child r.2
    exact ⟨⟨s, hl⟩, hs⟩
  let tail : (j : ℕ) → nodes j :=
    Nat.rec ⟨q, h⟩ fun j r => (hnext j r).choose
  have htail (j : ℕ) : p (i + j) (tail (j + 1)).1 = some (tail j).1 :=
    (hnext j (tail j)).choose_spec
  have ancestor (j : ℕ) (hj : j ≤ i) :
      ∃ r, Descends p j r i q := by
    obtain ⟨r, _, hr⟩ := descends_split hroot (Nat.zero_le j) hj
    exact ⟨r, hr⟩
  let b (j : ℕ) : Q := if hj : j < i then (ancestor j hj.le).choose else (tail (j - i)).1
  have hb (j : ℕ) (hj : j ≤ i) : Descends p j (b j) i q := by
    by_cases hj' : j < i
    · simpa only [b, dite_eq_left hj'] using (ancestor j hj'.le).choose_spec
    · have : j = i := by omega
      subst j
      dsimp only [b]
      rw [dite_eq_right (Nat.lt_irrefl i), Nat.sub_self]
      exact .refl
  have hb' (j : ℕ) : b (i + j) = (tail j).1 := by
    dsimp only [b]
    rw [dite_eq_right (show ¬ i + j < i by omega), Nat.add_sub_cancel_left]
  refine ⟨b, descends_unique (hb 0 (Nat.zero_le i)) hroot, descends_same (hb i le_rfl), ?_, ?_⟩
  · intro j
    by_cases hj : j < i
    · obtain ⟨r, hr, hs⟩ := descends_first (hb j hj.le) hj
      rw [descends_unique (hb (j + 1) hj) hs]
      exact hr
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hj)
      simpa only [Nat.add_assoc, hb'] using htail k
  · intro j
    by_cases hj : j ≤ i
    · exact h.mono fun _ ⟨r, hr, ht⟩ => ⟨r, descends_trans (hb j hj) hr, ht⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
      rw [hb']
      exact (tail k).2

/-- The finite control retains reachability and the order of the best Büchi histories. -/
private abbrev Ranking (Q : Type*) := Set Q × (Q → Q → Prop)

private noncomputable def bit (a : Automata.NA.Buchi Q A) (q : Q) : ℕ :=
  open scoped Classical in if q ∈ a.accept then 1 else 0

private lemma bit_le (a : Automata.NA.Buchi Q A) (q : Q) : bit a q ≤ 1 := by
  classical
  unfold bit
  split <;> omega

private def Best (a : Automata.NA.Buchi Q A) (R : Ranking Q) (x : A) (q p : Q) : Prop :=
  p ∈ R.1 ∧ a.Tr p x q ∧ ∀ r ∈ R.1, a.Tr r x q → R.2 r p

private noncomputable def parent (a : Automata.NA.Buchi Q A) (R : Ranking Q) (x : A) (q : Q) :
    Option Q :=
  open scoped Classical in if h : ∃ p, Best a R x q p then some h.choose else none

private lemma parent_best {a : Automata.NA.Buchi Q A} {R : Ranking Q} {x : A} {q p : Q}
    (h : parent a R x q = some p) : Best a R x q p := by
  classical
  unfold parent at h
  split at h
  · rename_i h'
    rw [← Option.some.inj h]
    exact h'.choose_spec
  · contradiction

private lemma parent_exists {a : Automata.NA.Buchi Q A} {R : Ranking Q} {x : A} {q : Q}
    (h : ∃ p, Best a R x q p) : ∃ p, parent a R x q = some p := by
  exact ⟨h.choose, dite_eq_left h⟩

private noncomputable def rankStart (a : Automata.NA.Buchi Q A) : Ranking Q :=
  (a.start, fun q r => bit a q ≤ bit a r)

private noncomputable def rankUpdate (a : Automata.NA.Buchi Q A)
    (R : Ranking Q) (p : Q → Option Q) : Ranking Q :=
  ({q | ∃ u, p q = some u}, fun q r => ∃ u v,
    p q = some u ∧ p r = some v ∧ R.2 u v ∧ (R.2 v u → bit a q ≤ bit a r))

private noncomputable def rankRun (a : Automata.NA.Buchi Q A) (x : ωSequence A) :
    ℕ → Ranking Q
  | 0 => rankStart a
  | j + 1 =>
    let R := rankRun a x j
    rankUpdate a R (parent a R (x j))

private noncomputable def edge (a : Automata.NA.Buchi Q A) (x : ωSequence A) : Parents Q :=
  fun j => parent a (rankRun a x j) (x j)

/-- A proof-only score encodes the most significant acceptance bit first. -/
private noncomputable def score (a : Automata.NA.Buchi Q A) (p : Parents Q) : ℕ → Q → ℕ
  | 0, q => bit a q
  | j + 1, q => match p j q with
    | some r => 2 * score a p j r + bit a q
    | none => 0

private lemma score_step {a : Automata.NA.Buchi Q A} {p : Parents Q}
    {j : ℕ} {q r : Q} (h : p j q = some r) :
    score a p (j + 1) q = 2 * score a p j r + bit a q := by
  simp [score, h]

private lemma edge_active {a : Automata.NA.Buchi Q A} {x : ωSequence A} {j : ℕ} {q r : Q}
    (h : edge a x j q = some r) : r ∈ (rankRun a x j).1 :=
  (parent_best h).1

private lemma rank_order (a : Automata.NA.Buchi Q A) (x : ωSequence A) (j : ℕ)
    {q r : Q} (hq : q ∈ (rankRun a x j).1) (hr : r ∈ (rankRun a x j).1) :
    (rankRun a x j).2 q r ↔ score a (edge a x) j q ≤ score a (edge a x) j r := by
  induction j generalizing q r with
  | zero => rfl
  | succ j ih =>
    obtain ⟨u, hu⟩ : ∃ u, edge a x j q = some u := hq
    obtain ⟨v, hv⟩ : ∃ v, edge a x j r = some v := hr
    have hau := edge_active hu
    have hav := edge_active hv
    change (∃ u' v', edge a x j q = some u' ∧ edge a x j r = some v' ∧
      (rankRun a x j).2 u' v' ∧ ((rankRun a x j).2 v' u' → bit a q ≤ bit a r)) ↔ _
    rw [score_step hu, score_step hv]
    have hq' := bit_le a q
    have hr' := bit_le a r
    constructor
    · rintro ⟨u', v', hu', hv', hle, hbit⟩
      rw [hu] at hu'
      rw [hv] at hv'
      cases hu'
      cases hv'
      rw [ih hau hav] at hle
      rw [ih hav hau] at hbit
      omega
    · intro h
      refine ⟨u, v, hu, hv, (ih hau hav).mpr (by omega), ?_⟩
      intro hle
      have := (ih hav hau).mp hle
      omega

private lemma edge_exists [Finite Q] {a : Automata.NA.Buchi Q A} {x : ωSequence A}
    {j : ℕ} {q r : Q} (hr : r ∈ (rankRun a x j).1) (ht : a.Tr r (x j) q) :
    ∃ u, edge a x j q = some u := by
  let S : Set Q := {u | u ∈ (rankRun a x j).1 ∧ a.Tr u (x j) q}
  let hS := Set.toFinite S
  have hne : hS.toFinset.Nonempty := ⟨r, hS.mem_toFinset.mpr ⟨hr, ht⟩⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image hS.toFinset (score a (edge a x) j) hne
  have hu' := hS.mem_toFinset.mp hu
  exact parent_exists ⟨u, hu'.1, hu'.2, fun v hv htr =>
    (rank_order a x j hv hu'.1).mpr (hmax v (hS.mem_toFinset.mpr ⟨hv, htr⟩))⟩

private lemma active_from_start {a : Automata.NA.Buchi Q A} {x : ωSequence A}
    {j : ℕ} {q : Q} (h : q ∈ (rankRun a x j).1) :
    ∃ r ∈ a.start, Descends (edge a x) 0 r j q := by
  induction j generalizing q with
  | zero => exact ⟨q, h, .refl⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ : ∃ u, edge a x j q = some u := h
    obtain ⟨r, hr, hp⟩ := ih (edge_active hu)
    exact ⟨r, hr, hp.step hu⟩

private lemma run_active [Finite Q] {a : Automata.NA.Buchi Q A} {x : ωSequence A}
    {r : ωSequence Q} (hr : a.Run x r) (j : ℕ) : r j ∈ (rankRun a x j).1 := by
  induction j with
  | zero => exact hr.start
  | succ j ih => exact edge_exists ih (hr.trans j)

private lemma score_ancestor_mono {a : Automata.NA.Buchi Q A} {p : Parents Q}
    {i j : ℕ} {q r u v : Q} (hu : Descends p i q j u) (hv : Descends p i r j v)
    (h : score a p j u ≤ score a p j v) : score a p i q ≤ score a p i r := by
  induction hu generalizing v with
  | refl => simpa only [descends_same hv] using h
  | @step j w z hu he ih =>
    cases hv with
    | refl => have := descends_le hu; omega
    | step hv he' =>
      apply ih hv
      rw [score_step he, score_step he'] at h
      have := bit_le a z
      have := bit_le a v
      omega

private lemma run_score_le [Finite Q] {a : Automata.NA.Buchi Q A} {x : ωSequence A}
    {r : ωSequence Q} (hr : a.Run x r) {i j : ℕ} {q : Q}
    (h : Descends (edge a x) i q j (r j)) :
    score a (edge a x) i (r i) ≤ score a (edge a x) i q := by
  induction j, descends_le h using Nat.le_induction generalizing q with
  | base => rw [descends_same h]
  | succ j hij ih =>
    cases h with
    | refl => omega
    | step h hp =>
      obtain ⟨_, _, hpath⟩ := active_from_start (run_active hr j)
      obtain ⟨v, _, hv⟩ := descends_split hpath (Nat.zero_le i) hij
      apply (ih hv).trans (score_ancestor_mono hv h ?_)
      have hb := parent_best hp
      exact (rank_order a x j (run_active hr j) hb.1).mp (hb.2.2 _ (run_active hr j) (hr.trans j))

private lemma score_of_rejecting_tail {a : Automata.NA.Buchi Q A} {p : Parents Q}
    {b : ℕ → Q} (hb : ∀ j, p j (b (j + 1)) = some (b j))
    {i j : ℕ} {q : Q} (h : Descends p i (b i) j q) (hbad : ∀ l > i, b l ∉ a.accept) :
    score a p j (b j) + bit a q ≤ score a p j q + bit a (b j) := by
  induction h with
  | refl => exact le_rfl
  | @step j r s hp he ih =>
    have hprefix : score a p j (b j) ≤ score a p j r := by
      by_cases hj : i < j
      · have hzero : bit a (b j) = 0 := by simp [bit, hbad _ hj]
        omega
      · have : j = i := le_antisymm (Nat.le_of_not_gt hj) (descends_le hp)
        subst j
        rw [descends_same hp]
    rw [score_step (hb j), score_step he]
    omega

private lemma accepting_branch [Finite Q] {a : Automata.NA.Buchi Q A} {x : ωSequence A}
    {r : ωSequence Q} (hr : a.Run x r) (hacc : ∃ᶠ j in atTop, r j ∈ a.accept) :
    ∃ b : ℕ → Q, b 0 ∈ a.start ∧ (∀ j, edge a x j (b (j + 1)) = some (b j)) ∧
      ∃ᶠ j in atTop, b j ∈ a.accept := by
  let target (j : ℕ) (q : Q) : Prop := q = r j ∧ q ∈ a.accept
  have h : ∃ᶠ j in atTop, ∃ u ∈ a.start, ∃ q, Descends (edge a x) 0 u j q ∧ target j q := by
    apply hacc.mono
    intro j hj
    obtain ⟨u, hu, hp⟩ := active_from_start (run_active hr j)
    exact ⟨u, hu, r j, hp, rfl, hj⟩
  obtain ⟨u, hu, hlu⟩ := (Set.toFinite a.start).frequently_exists.mp h
  obtain ⟨b, hb₀, _, hb, hl⟩ := live_root (show Live (edge a x) target 0 u from hlu) .refl
  refine ⟨b, hb₀ ▸ hu, hb, ?_⟩
  by_contra hn
  obtain ⟨i, hi⟩ := eventually_atTop.mp (not_frequently.mp hn)
  obtain ⟨j, hj, q, hp, hq, hgood⟩ := frequently_atTop.mp (hl i) (i + 1)
  subst q
  have hlt : score a (edge a x) j (b j) < score a (edge a x) j (r j) := by
    have hs := score_of_rejecting_tail hb hp (fun l hl => hi l hl.le)
    simp only [bit, ite_eq_left hgood, ite_eq_right (hi j (by omega))] at hs
    omega
  obtain ⟨k, _, q, hk, hq, _⟩ := frequently_atTop.mp (hl j) j
  subst q
  exact (not_lt_of_ge (run_score_le hr hk)) hlt

/-- In a finite-width graph with unique parents, every infinite branch is eventually
isolated among the branches that survive indefinitely. -/
private lemma branch_isolated [Finite Q] {p : Parents Q} {b : ℕ → Q}
    (hb : ∀ j, p j (b (j + 1)) = some (b j)) :
    ∃ i, ∀ j ≥ i, ∀ q, Descends p i (b i) j q →
      Live p (fun _ _ => True) j q → q = b j := by
  classical
  let := Fintype.ofFinite Q
  let V (j : ℕ) := {q : Q // Live p (fun _ _ => True) j q}
  let size (j : ℕ) := Fintype.card (V j)
  have hsize (j : ℕ) : size j ≤ Fintype.card Q :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hf : (Set.range size).Finite :=
    (Set.finite_le_nat (Fintype.card Q)).subset (by rintro _ ⟨j, rfl⟩; exact hsize j)
  let S := hf.toFinset
  have hS : S.Nonempty := ⟨size 0, hf.mem_toFinset.mpr (Set.mem_range_self 0)⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S id hS
  obtain ⟨i, rfl⟩ := hf.mem_toFinset.mp hm
  have hi (j : ℕ) : size j ≤ size i := hmax _ (hf.mem_toFinset.mpr (Set.mem_range_self j))
  have hl (j : ℕ) : Live p (fun _ _ => True) j (b j) :=
    (eventually_ge_atTop j).frequently.mono fun k hk => ⟨b k, branch_descends hb hk, trivial⟩
  refine ⟨i, fun j hij q hq hlq => ?_⟩
  have hnext (u : V i) : ∃ v : V j, Descends p i u.1 j v.1 := by
    obtain ⟨r, hr, hr'⟩ := live_at u.2 hij
    exact ⟨⟨r, hr'⟩, hr⟩
  let f (u : V i) : V j := (hnext u).choose
  have hf (u : V i) : Descends p i u.1 j (f u).1 := (hnext u).choose_spec
  have hinj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (descends_unique (hf u) (h ▸ hf v))
  have heq : Fintype.card (V i) = Fintype.card (V j) :=
    le_antisymm (Fintype.card_le_of_injective f hinj) (hi j)
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, heq⟩).2
  have hval (r : V j) (hr : Descends p i (b i) j r.1) : f ⟨b i, hl i⟩ = r := by
    obtain ⟨u, rfl⟩ := hsurj r
    congr 1
    exact Subtype.ext (descends_unique hr (hf u))
  exact congrArg Subtype.val
    ((hval ⟨q, hlq⟩ hq).symm.trans (hval ⟨b j, hl j⟩ (branch_descends hb hij)))

private def pull (p : Q → Option Q) (D : Set Q) : Set Q :=
  {q | ∃ r ∈ D, p q = some r}

private lemma propagates {p : Parents Q} {S : ℕ → Set Q} {i j : ℕ} {q : Q}
    (hS : ∀ k ≥ i, S (k + 1) ⊆ pull (p k) (S k)) (hij : i ≤ j) (hq : q ∈ S j) :
    ∃ r ∈ S i, Descends p i r j q := by
  induction j, hij using Nat.le_induction generalizing q with
  | base => exact ⟨q, hq, .refl⟩
  | succ k hk ih =>
    obtain ⟨u, hu, he⟩ := hS k hk hq
    obtain ⟨r, hr, hp⟩ := ih hu
    exact ⟨r, hr, hp.step he⟩

private lemma live_of_propagates [Finite Q] {p : Parents Q} {S : ℕ → Set Q} {i : ℕ}
    (hS : ∀ k ≥ i, S (k + 1) ⊆ pull (p k) (S k))
    (h : ∃ᶠ j in atTop, (S j).Nonempty) :
    ∃ r ∈ S i, Live p (fun _ _ => True) i r := by
  exact (Set.toFinite (S i)).frequently_exists.mp <|
    (h.and_eventually (eventually_ge_atTop i)).mono fun j ⟨⟨q, hq⟩, hj⟩ => by
      obtain ⟨r, hr, hp⟩ := propagates hS hj hq
      exact ⟨r, hr, q, hp, trivial⟩

/-- The frontier contains all descendants of a seed. The waiting set contains
those whose path has not met an accepting state since the last reset. -/
private abbrev Tracker (Q : Type*) := Set Q × Set Q

private def Green (u : Tracker Q) : Prop :=
  u.1.Nonempty ∧ u.2 = ∅

private noncomputable def trackerStep (F : Set Q) (p : Q → Option Q) (u : Tracker Q) :
    Tracker Q :=
  (pull p u.1, pull p (open scoped Classical in if u.2 = ∅ then u.1 else u.2) \ F)

private lemma tracker_waiting {F : Set Q} {p : Q → Option Q} {u : Tracker Q}
    (h : u.2 ⊆ u.1) : (trackerStep F p u).2 ⊆ (trackerStep F p u).1 := by
  classical
  intro q hq
  change q ∈ pull p u.1
  have h' := hq.1
  by_cases he : u.2 = ∅
  · simpa only [ite_eq_left he] using h'
  · simp only [ite_eq_right he] at h'
    obtain ⟨r, hr, hp⟩ := h'
    exact ⟨r, h hr, hp⟩

private lemma tracker_sound [Finite Q] {p : Parents Q} {F I : Set Q}
    {u : ℕ → Tracker Q} {i : ℕ}
    (hstep : ∀ j ≥ i, u (j + 1) = trackerStep F (p j) (u j))
    (hroot : ∀ q ∈ (u i).1, ∃ r ∈ I, Descends p 0 r i q)
    (hgreen : ∃ᶠ j in atTop, Green (u j)) :
    ∃ b : ℕ → Q, b 0 ∈ I ∧ (∀ j, p j (b (j + 1)) = some (b j)) ∧
      ∃ᶠ j in atTop, b j ∈ F := by
  have hfront (j : ℕ) (hj : i ≤ j) : (u (j + 1)).1 = pull (p j) (u j).1 := by
    rw [hstep j hj]
    rfl
  obtain ⟨q, hq, hl⟩ := live_of_propagates (fun j hj => (hfront j hj).le)
    (hgreen.mono fun _ h => h.1)
  obtain ⟨r, hr, hp⟩ := hroot q hq
  obtain ⟨b, hb₀, hbi, hb, _⟩ := live_root hl hp
  refine ⟨b, hb₀ ▸ hr, hb, ?_⟩
  have hm (j : ℕ) (hj : i ≤ j) : b j ∈ (u j).1 := by
    induction j, hj using Nat.le_induction with
    | base => exact hbi.symm ▸ hq
    | succ j hj ih => exact (hfront j hj).symm ▸ ⟨b j, ih, hb j⟩
  by_contra hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp hn)
  obtain ⟨k, hk, _, hw⟩ := frequently_atTop.mp hgreen (max i N)
  have hwait (j : ℕ) (hj : k + 1 ≤ j) : b j ∈ (u j).2 := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [hstep k (by omega), trackerStep, ite_eq_left hw]
      exact ⟨⟨b k, hm k (by omega), hb k⟩, hN _ (by omega)⟩
    | succ j hj ih =>
      have he : (u j).2 ≠ ∅ := fun h => Set.notMem_empty _ (h ▸ ih)
      rw [hstep j (by omega), trackerStep, ite_eq_right he]
      exact ⟨⟨b j, ih, hb j⟩, hN _ (by omega)⟩
  obtain ⟨j, hj, _, he⟩ := frequently_atTop.mp hgreen (k + 1)
  exact Set.notMem_empty _ (he ▸ hwait j hj)

private def orbit {T : Type*} (step : ℕ → T → T) (i : ℕ) (s : T) : ℕ → T
  | 0 => s
  | j + 1 => if i ≤ j then step j (orbit step i s j) else s

private lemma orbit_at {T : Type*} (step : ℕ → T → T) (i : ℕ) (s : T) :
    orbit step i s i = s := by
  cases i with
  | zero => rfl
  | succ j => simp [orbit]

private lemma orbit_succ {T : Type*} {step : ℕ → T → T} {i j : ℕ} {s : T} (h : i ≤ j) :
    orbit step i s (j + 1) = step j (orbit step i s j) := by
  simp [orbit, h]

private lemma tracker_complete [Finite Q] {p : Parents Q} {F : Set Q} {b : ℕ → Q}
    (hb : ∀ j, p j (b (j + 1)) = some (b j)) (hbF : ∃ᶠ j in atTop, b j ∈ F) :
    ∃ i, ∃ᶠ j in atTop,
      Green (orbit (fun k => trackerStep F (p k)) i ({b i}, {b i}) j) := by
  obtain ⟨i, hi⟩ := branch_isolated hb
  refine ⟨i, ?_⟩
  let u := orbit (fun k => trackerStep F (p k)) i ({b i}, {b i})
  have hstart : u i = ({b i}, {b i}) := orbit_at _ _ _
  have hstep (j : ℕ) (hj : i ≤ j) : u (j + 1) = trackerStep F (p j) (u j) := orbit_succ hj
  have hfront (j : ℕ) (hj : i ≤ j) : (u (j + 1)).1 = pull (p j) (u j).1 := by
    rw [hstep j hj]
    rfl
  have hmem (j : ℕ) (hj : i ≤ j) : b j ∈ (u j).1 := by
    induction j, hj using Nat.le_induction with
    | base => simp [hstart]
    | succ j hj ih => exact (hfront j hj).symm ▸ ⟨b j, ih, hb j⟩
  have hwaiting (j : ℕ) (hj : i ≤ j) : (u j).2 ⊆ (u j).1 := by
    induction j, hj using Nat.le_induction with
    | base => rw [hstart]
    | succ j hj ih => rw [hstep j hj]; exact tracker_waiting ih
  change ∃ᶠ j in atTop, Green (u j)
  by_contra hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp hn)
  obtain ⟨k, hk, hbFk⟩ := frequently_atTop.mp hbF (max (i + 1) N)
  have hne (j : ℕ) (hj : k ≤ j) : (u j).2 ≠ ∅ :=
    fun he => hN j (by omega) ⟨⟨b j, hmem j (by omega)⟩, he⟩
  have hne' : ∃ᶠ j in atTop, (u j).2.Nonempty :=
    (eventually_ge_atTop k).frequently.mono fun j hj => Set.nonempty_iff_ne_empty.mpr (hne j hj)
  have hprop (j : ℕ) (hj : k ≤ j) : (u (j + 1)).2 ⊆ pull (p j) (u j).2 := by
    rw [hstep j (by omega), trackerStep, ite_eq_right (hne j hj)]
    exact fun _ h => h.1
  obtain ⟨q, hq, hl⟩ := live_of_propagates hprop hne'
  obtain ⟨r, hr, hp⟩ := propagates (S := fun j => (u j).1)
    (fun j hj => (hfront j hj).le) (show i ≤ k by omega) (hwaiting k (by omega) hq)
  have he : r = b i := by simpa [hstart] using hr
  subst r
  have he := hi k (by omega) q hp hl
  subst q
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [hstep l (by omega)] at hq
  exact hq.2 hbFk

private noncomputable def appendFresh {T : Type*} (xs : List T) (x : T) : List T :=
  open scoped Classical in if x ∈ xs then xs else xs ++ [x]

private lemma mem_appendFresh {T : Type*} (xs : List T) (x y : T) :
    y ∈ appendFresh xs x ↔ y ∈ xs ∨ y = x := by
  by_cases h : x ∈ xs
  · simp only [appendFresh, ite_eq_left h]
    exact ⟨Or.inl, fun hy => hy.elim id (fun he => he.symm ▸ h)⟩
  · simp [appendFresh, h]

private lemma foldFresh_mem {T : Type*} (xs ys : List T) (x : T) :
    x ∈ ys.foldl appendFresh xs ↔ x ∈ xs ∨ x ∈ ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih => simp [ih, mem_appendFresh, or_assoc]

private lemma foldFresh_nodup {T : Type*} (xs ys : List T) (h : xs.Nodup) :
    (ys.foldl appendFresh xs).Nodup := by
  induction ys generalizing xs with
  | nil => exact h
  | cons y ys ih =>
    apply ih
    by_cases hy : y ∈ xs
    · simpa only [appendFresh, ite_eq_left hy] using h
    · simpa [appendFresh, hy, List.nodup_append] using
        (show xs.Nodup ∧ ∀ z ∈ xs, ¬z = y from ⟨h, fun _ hz he => hy (he ▸ hz)⟩)

private lemma foldFresh_idxOf {T : Type*} [DecidableEq T] (xs ys : List T) {x : T}
    (hx : x ∈ xs) : (ys.foldl appendFresh xs).idxOf x = xs.idxOf x := by
  induction ys generalizing xs with
  | nil => rfl
  | cons y ys ih =>
    have hmem := (mem_appendFresh xs y x).mpr (.inl hx)
    rw [List.foldl_cons, ih _ hmem]
    by_cases hy : y ∈ xs
    · simp [appendFresh, hy]
    · simp [appendFresh, hy, List.idxOf_append_of_mem hx]

private lemma foldFresh_rank {T : Type*} [DecidableEq T] (xs ys : List T) {x : T} {i : ℕ}
    (h : ys[i]? = some x) : (ys.foldl appendFresh xs).idxOf x ≤ xs.length + i := by
  induction ys generalizing xs i with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.foldl_cons]
    cases i with
    | zero =>
      have he : y = x := by simpa using h
      subst y
      rw [foldFresh_idxOf _ _ ((mem_appendFresh xs x x).mpr (.inr rfl))]
      by_cases hx : x ∈ xs
      · simpa [appendFresh, hx] using (List.idxOf_le_length (l := xs) (a := x))
      · simp [appendFresh, hx, List.idxOf_append]
    | succ i =>
      have h' := ih (appendFresh xs y) (by simpa using h : ys[i]? = some x)
      have hlen : (appendFresh xs y).length ≤ xs.length + 1 := by
        unfold appendFresh
        split <;> simp
      omega

private abbrev Slots (T : Type*) := Fin (Nat.card T)

private abbrev Monitor (T : Type*) := {xs : List T // xs.Nodup} × Set (Slots T)

private lemma list_length_bound {T : Type*} [Finite T] {xs : List T} (h : xs.Nodup) :
    xs.length ≤ Nat.card T := by
  let := Fintype.ofFinite T
  simpa only [Nat.card_eq_fintype_card] using h.length_le_card

private instance nodupListFinite {T : Type*} [Finite T] : Finite {xs : List T // xs.Nodup} :=
  ((List.finite_length_le T (Nat.card T)).subset
    (show {xs : List T | xs.Nodup} ⊆ _ from fun _ hx => list_length_bound hx)).to_subtype

private noncomputable def monitorStart {T : Type*} (spawn : List T) : Monitor T := by
  classical
  exact (⟨spawn.foldl appendFresh [], foldFresh_nodup [] spawn List.nodup_nil⟩, ∅)

private noncomputable def monitorStep {T : Type*} (f : T → T) (spawn : List T)
    (s : Monitor T) : Monitor T := by
  classical
  let raw := s.1.1.map f ++ spawn
  let next := raw.foldl appendFresh []
  exact (⟨next, foldFresh_nodup [] raw List.nodup_nil⟩,
    {j | next[j.val]? ≠ (s.1.1[j.val]?).map f})

private def Visits {T : Type*} (P : T → Prop) (s : Monitor T) (j : Slots T) : Prop :=
  ∃ u, s.1.1[j.val]? = some u ∧ P u

private lemma rank_stabilizes {f : ℕ → ℕ} {i : ℕ} (h : ∀ j ≥ i, f (j + 1) ≤ f j) :
    ∃ N ≥ i, ∀ j ≥ N, f j = f N := by
  classical
  let p (m : ℕ) : Prop := ∃ j ≥ i, f j = m
  let hm : ∃ m, p m := ⟨f i, i, le_rfl, rfl⟩
  obtain ⟨N, hN, he⟩ := Nat.find_spec hm
  refine ⟨N, hN, fun j hj => le_antisymm ?_ ?_⟩
  · induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (h j (hN.trans hj)).trans ih
  · rw [he]
    exact Nat.find_min' hm ⟨j, hN.trans hj, rfl⟩

private lemma slot_of_orbit {T : Type*} [Finite T] {step : ℕ → T → T}
    {spawn : ℕ → List T} {M : ℕ → Monitor T} {i : ℕ} {u : T} {P : T → Prop}
    (hM : ∀ j, M (j + 1) = monitorStep (step j) (spawn (j + 1)) (M j))
    (hu : u ∈ (M i).1.1) (hP : ∃ᶠ j in atTop, P (orbit step i u j)) :
    ∃ k : Slots T, (∃ᶠ j in atTop, Visits P (M j) k) ∧
      ∀ᶠ j in atTop, k ∉ (M j).2 := by
  classical
  let v := orbit step i u
  let rank (j : ℕ) := (M j).1.1.idxOf (v j)
  have hmem (j : ℕ) (hj : i ≤ j) : v j ∈ (M j).1.1 := by
    induction j, hj using Nat.le_induction with
    | base => simpa only [v, orbit_at] using hu
    | succ j hj ih =>
      rw [show v (j + 1) = step j (v j) from orbit_succ hj, hM j]
      exact (foldFresh_mem _ _ _).mpr <| Or.inr <| List.mem_append_left _ <|
        List.mem_map.mpr ⟨v j, ih, rfl⟩
  have hget (j : ℕ) (hj : i ≤ j) : (M j).1.1[rank j]? = some (v j) :=
    List.getElem?_idxOf (hmem j hj)
  have hle (j : ℕ) (hj : i ≤ j) : rank (j + 1) ≤ rank j := by
    have hlt := List.idxOf_lt_length_of_mem (hmem j hj)
    have hraw : (((M j).1.1.map (step j)) ++ spawn (j + 1))[rank j]? =
        some (v (j + 1)) := by
      rw [List.getElem?_append_left (by simpa [rank] using hlt), List.getElem?_map,
        hget j hj, show v (j + 1) = step j (v j) from orbit_succ hj]
      rfl
    simpa [rank, hM j, monitorStep] using foldFresh_rank [] _ hraw
  obtain ⟨N, hN, hstable⟩ := rank_stabilizes hle
  have hslot : rank N < Nat.card T :=
    (List.idxOf_lt_length_of_mem (hmem N hN)).trans_le (list_length_bound (M N).1.2)
  refine ⟨⟨rank N, hslot⟩, ?_, ?_⟩
  · exact (hP.and_eventually (eventually_ge_atTop N)).mono fun j ⟨hp, hj⟩ =>
      ⟨v j, by
        change (M j).1.1[rank N]? = some (v j)
        rw [← hstable j hj]
        exact hget j (hN.trans hj), hp⟩
  · refine eventually_atTop.mpr ⟨N + 1, fun j hj => ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    have hl : N ≤ l := by omega
    have hcur : (M (l + 1)).1.1[rank N]? = some (v (l + 1)) := by
      rw [← hstable (l + 1) (by omega)]
      exact hget _ (by omega)
    have hold : (M l).1.1[rank N]? = some (v l) := by
      rw [← hstable l hl]
      exact hget _ (by omega)
    rw [hM l] at hcur ⊢
    change ¬ ((monitorStep (step l) (spawn (l + 1)) (M l)).1.1[rank N]? ≠
      ((M l).1.1[rank N]?).map (step l))
    rw [hcur, hold, show v (l + 1) = step l (v l) from orbit_succ (by omega)]
    simp

private lemma stable_slot {T : Type*} {step : ℕ → T → T} {spawn : ℕ → List T}
    {M : ℕ → Monitor T} {P : T → Prop} {k : Slots T}
    (hM : ∀ j, M (j + 1) = monitorStep (step j) (spawn (j + 1)) (M j))
    (hP : ∃ᶠ j in atTop, Visits P (M j) k) (hquiet : ∀ᶠ j in atTop, k ∉ (M j).2) :
    ∃ i u, u ∈ (M i).1.1 ∧ ∃ᶠ j in atTop, P (orbit step i u j) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hquiet
  obtain ⟨i, hi, u, hu, _⟩ := frequently_atTop.mp hP N
  refine ⟨i, u, List.mem_of_getElem? hu, ?_⟩
  have hget (j : ℕ) (hj : i ≤ j) : (M j).1.1[k.val]? = some (orbit step i u j) := by
    induction j, hj using Nat.le_induction with
    | base => simpa only [orbit_at] using hu
    | succ j hj ih =>
      have he := hN (j + 1) (by omega)
      rw [hM j] at he
      change ¬ ((monitorStep (step j) (spawn (j + 1)) (M j)).1.1[k.val]? ≠
        ((M j).1.1[k.val]?).map (step j)) at he
      simpa only [hM j, ih, Option.map_some, orbit_succ hj] using not_not.mp he
  apply (hP.and_eventually (eventually_ge_atTop i)).mono
  rintro j ⟨⟨w, hw, hp⟩, hj⟩
  rw [hget j hj] at hw
  exact Option.some.inj hw ▸ hp

private def seed (q : Q) : Tracker Q := ({q}, {q})

private noncomputable def seeds [Finite Q] (S : Set Q) : List (Tracker Q) :=
  (Set.toFinite S).toFinset.toList.map seed

private lemma mem_seeds [Finite Q] {S : Set Q} {u : Tracker Q} :
    u ∈ seeds S ↔ ∃ q ∈ S, seed q = u := by
  simp [seeds]

private abbrev Control (Q : Type*) := Ranking Q × Monitor (Tracker Q)

private noncomputable def determinize [Finite Q] (a : Automata.NA.Buchi Q A) :
    Automata.DA.Muller (Control Q) A where
  start := (rankStart a, monitorStart (seeds a.start))
  tr s x :=
    let p := parent a s.1 x
    let R := rankUpdate a s.1 p
    (R, monitorStep (trackerStep a.accept p) (seeds R.1) s.2)
  accept := {L | ∃ j : Slots (Tracker Q),
    (∃ s ∈ L, Visits Green s.2 j) ∧ ∀ s ∈ L, j ∉ s.2.2}

private lemma control_rank [Finite Q] (a : Automata.NA.Buchi Q A) (x : ωSequence A) (j : ℕ) :
    ((determinize a).run x j).1 = rankRun a x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Automata.DA.run_succ]
    change rankUpdate a ((determinize a).run x j).1
      (parent a ((determinize a).run x j).1 (x j)) = _
    rw [ih]
    rfl

private lemma control_monitor [Finite Q] (a : Automata.NA.Buchi Q A) (x : ωSequence A) (j : ℕ) :
    ((determinize a).run x (j + 1)).2 =
      monitorStep (trackerStep a.accept (edge a x j))
        (seeds (rankRun a x (j + 1)).1) ((determinize a).run x j).2 := by
  rw [Automata.DA.run_succ]
  change monitorStep (trackerStep a.accept (parent a ((determinize a).run x j).1 (x j)))
    (seeds (rankUpdate a ((determinize a).run x j).1
      (parent a ((determinize a).run x j).1 (x j))).1) _ = _
  rw [control_rank]
  rfl

private lemma control_spawn [Finite Q] {a : Automata.NA.Buchi Q A} {x : ωSequence A}
    {j : ℕ} {q : Q} (hq : q ∈ (rankRun a x j).1) :
    seed q ∈ ((determinize a).run x j).2.1.1 := by
  classical
  have hm : seed q ∈ seeds (rankRun a x j).1 := mem_seeds.mpr ⟨q, hq, rfl⟩
  cases j with
  | zero => exact (foldFresh_mem _ _ _).mpr (.inr hm)
  | succ j =>
    rw [control_monitor]
    exact (foldFresh_mem _ _ _).mpr (.inr (List.mem_append_right _ hm))

private lemma control_frontier [Finite Q] {a : Automata.NA.Buchi Q A} {x : ωSequence A}
    {j : ℕ} {u : Tracker Q} (hu : u ∈ ((determinize a).run x j).2.1.1) :
    u.1 ⊆ (rankRun a x j).1 := by
  classical
  cases j with
  | zero =>
    change u ∈ (seeds a.start).foldl appendFresh [] at hu
    have hm := (foldFresh_mem _ _ _).mp hu
    simp only [List.not_mem_nil, false_or] at hm
    obtain ⟨q, hq, rfl⟩ := mem_seeds.mp hm
    exact Set.singleton_subset_iff.mpr hq
  | succ j =>
    rw [control_monitor] at hu
    have hm := (foldFresh_mem _ _ _).mp hu
    simp only [List.not_mem_nil, false_or, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨v, _, rfl⟩ | hs
    · exact fun _ ⟨r, _, hr⟩ => ⟨r, hr⟩
    · obtain ⟨q, hq, rfl⟩ := mem_seeds.mp hs
      exact Set.singleton_subset_iff.mpr hq

private lemma frequently_property [Finite Q] {f : ωSequence Q} {P : Q → Prop} :
    (∃ᶠ j in atTop, P (f j)) ↔ ∃ q ∈ f.infOcc, P q := by
  simpa only [ωSequence.infOcc, Set.mem_ofPred_eq, and_comm] using
    (ωSequence.frequently_in_finite_type (xs := f) (s := {q | P q}))

private lemma accepts_determinize [Finite Q] (a : Automata.NA.Buchi Q A) (x : ωSequence A) :
    Accepts (determinize a) x ↔ Accepts a x := by
  classical
  let f := (determinize a).run x
  let M (j : ℕ) := (f j).2
  have hcond : Accepts (determinize a) x ↔
      ∃ k, (∃ᶠ j in atTop, Visits Green (M j) k) ∧ ∀ᶠ j in atTop, k ∉ (M j).2 := by
    change (∃ k, (∃ s ∈ f.infOcc, Visits Green s.2 k) ∧
      ∀ s ∈ f.infOcc, k ∉ s.2.2) ↔ _
    apply exists_congr
    intro k
    refine and_congr (frequently_property (f := f) (P := fun s => Visits Green s.2 k)).symm ?_
    rw [← not_frequently, frequently_property (f := f) (P := fun s => k ∈ s.2.2)]
    simp only [not_exists, not_and]
  rw [hcond]
  change _ ↔ ∃ r, a.Run x r ∧ ∃ᶠ j in atTop, r j ∈ a.accept
  constructor
  · rintro ⟨k, hk, hquiet⟩
    obtain ⟨i, u, hu, hP⟩ := stable_slot (M := M)
      (step := fun j => trackerStep a.accept (edge a x j))
      (spawn := fun j => seeds (rankRun a x j).1) (control_monitor a x) hk hquiet
    let v := orbit (fun j => trackerStep a.accept (edge a x j)) i u
    have hroot (q : Q) (hq : q ∈ (v i).1) :
        ∃ r ∈ a.start, Descends (edge a x) 0 r i q := by
      rw [show v i = u from orbit_at _ _ _] at hq
      exact active_from_start (control_frontier hu hq)
    obtain ⟨b, hb₀, hb, hacc⟩ := tracker_sound (u := v) (fun _ hj => orbit_succ hj) hroot hP
    exact ⟨b, ⟨hb₀, fun j => (parent_best (hb j)).2.1⟩, hacc⟩
  · rintro ⟨r, hr, hacc⟩
    obtain ⟨b, _, hb, hbF⟩ := accepting_branch hr hacc
    obtain ⟨i, hi⟩ := tracker_complete hb hbF
    have ha : b i ∈ (rankRun a x i).1 := edge_active (hb i)
    exact slot_of_orbit (M := M) (spawn := fun j => seeds (rankRun a x j).1)
      (control_monitor a x) (control_spawn ha) hi

private noncomputable def reindex {S T : Type*} (a : Automata.DA.Muller S A)
    (e : S ≃ T) : Automata.DA.Muller T A where
  start := e a.start
  tr q x := e (a.tr (e.symm q) x)
  accept := {L | e ⁻¹' L ∈ a.accept}

private lemma accepts_reindex {S T : Type*} (a : Automata.DA.Muller S A) (e : S ≃ T)
    (x : ωSequence A) : Accepts (reindex a e) x ↔ Accepts a x := by
  have hrun (j : ℕ) : (reindex a e).run x j = e (a.run x j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Automata.DA.run_succ, Automata.DA.run_succ]
      change e (a.tr (e.symm ((reindex a e).run x j)) (x j)) = _
      simp [ih]
  have hInf : e ⁻¹' ((reindex a e).run x).infOcc = (a.run x).infOcc := by
    ext q
    simp only [Set.mem_preimage, ωSequence.infOcc, Set.mem_ofPred_eq, hrun, Equiv.apply_eq_iff_eq]
  change e ⁻¹' ((reindex a e).run x).infOcc ∈ a.accept ↔ (a.run x).infOcc ∈ a.accept
  rw [hInf]

/-- Source: R. McNaughton, "Testing and generating infinite sequences by a
finite automaton", *Information and Control* 9 (1966), 521-530. -/
public theorem mcNaughton_wanted :
    ∀ (n k : ℕ) (a : Cslib.Automata.NA.Buchi (Fin n) (Fin k)),
      ∃ (m : ℕ) (d : Cslib.Automata.DA.Muller (Fin m) (Fin k)),
        language d = language a
    := by
  intro n k a
  let := Fintype.ofFinite (Control (Fin n))
  let e := Fintype.equivFin (Control (Fin n))
  refine ⟨Fintype.card (Control (Fin n)), reindex (determinize a) e, ?_⟩
  apply ωLanguage.mem_ext
  intro x
  exact (accepts_reindex _ e x).trans (accepts_determinize a x)

end Cslib.McNaughtonWanted
