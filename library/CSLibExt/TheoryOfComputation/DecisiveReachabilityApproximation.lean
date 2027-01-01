/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterMachineDecisiveness
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.FieldSimp

/-!
# Approximating reachability in decisive chains

Enumerate codes of lists of states *after* the given start. Keep a list only if it ends at the
first visit to the target or to a state from which the target cannot be reached. The two running
sums of cylinder probabilities bound the probability of success and of failure from below.
This enumeration does not need the successor lists to be free of repetitions, or even need the
lists themselves: a word containing an impossible step automatically has weight zero.
-/

noncomputable section

set_option autoImplicit false

namespace Cslib.ProbabilisticCounterMachinesWanted

open Cslib.Probabilistic MeasureTheory Encodable
open scoped ENNReal

namespace Exploration

local notation "RatCode" => NonnegativeRationalCode

/-! ## Exact rational arithmetic on codes -/

/-- A sum code with denominator the product of the two input denominators. -/
private def plus (x y : RatCode) : RatCode :=
  (x.1 * (y.2 + 1) + y.1 * (x.2 + 1), (x.2 + 1) * (y.2 + 1) - 1)

/-- A product code without reduction to lowest terms. -/
private def times (x y : RatCode) : RatCode :=
  (x.1 * y.1, (x.2 + 1) * (y.2 + 1) - 1)

/-- Test whether a code represents at least one. -/
private def enough (x : RatCode) : Bool := decide (x.2 + 1 ≤ x.1)

/-- Addition of codes is computable by natural number arithmetic. -/
private theorem plus_comp : Computable₂ plus := by
  apply Primrec₂.to_comp
  apply Primrec₂.mk
  have a : Primrec fun p : RatCode × RatCode ↦ p.1.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have b : Primrec fun p : RatCode × RatCode ↦ p.2.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) b)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) a)).pair
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp a b) (Primrec.const 1))

/-- Multiplication of codes is computable by natural number arithmetic. -/
private theorem times_comp : Computable₂ times := by
  apply Primrec₂.to_comp
  apply Primrec₂.mk
  exact (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 1))

/-- Comparing a code with one is computable. -/
private theorem enough_comp : Computable enough :=
  (Primrec.nat_le.decide.comp (Primrec.succ.comp Primrec.snd) Primrec.fst).to_comp

/-- Interpret a rational code in the codomain of the path measure. -/
private def mass (x : RatCode) := ENNReal.ofReal (x.value : ℝ)

/-- A code has nonnegative rational value. -/
private theorem value_nonneg (x : RatCode) : 0 ≤ x.value := by
  unfold NonnegativeRationalCode.value
  positivity

/-- The real value of a code is nonnegative. -/
private theorem cast_nonneg (x : RatCode) : 0 ≤ (x.value : ℝ) := by
  exact_mod_cast value_nonneg x

/-- Addition of codes represents addition in the rationals. -/
private theorem value_plus (x y : RatCode) : (plus x y).value = x.value + y.value := by
  have h : 1 ≤ (x.2 + 1) * (y.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  simp only [NonnegativeRationalCode.value, plus, Nat.sub_add_cancel h, Nat.cast_add, Nat.cast_mul]
  push_cast
  field_simp

/-- The interpretation as mass preserves sums. -/
private theorem mass_plus (x y : RatCode) : mass (plus x y) = mass x + mass y := by
  rw [mass, value_plus, Rat.cast_add, ENNReal.ofReal_add (cast_nonneg x) (cast_nonneg y)]
  rfl

/-- The interpretation as mass preserves products. -/
private theorem mass_times (x y : RatCode) : mass (times x y) = mass x * mass y := by
  have h : 1 ≤ (x.2 + 1) * (y.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have he : (times x y).value = x.value * y.value := by
    simp only [NonnegativeRationalCode.value, times, Nat.sub_add_cancel h, Nat.cast_mul,
      div_mul_div_comm]
  rw [mass, he, Rat.cast_mul, ENNReal.ofReal_mul (cast_nonneg x)]
  rfl

/-- The initial accumulator for sums has mass zero. -/
private theorem mass_zero : mass (0, 0) = 0 := by simp [mass, NonnegativeRationalCode.value]

/-- The initial accumulator for products has mass one. -/
private theorem mass_one : mass (1, 0) = 1 := by simp [mass, NonnegativeRationalCode.value]

/-- The comparison with one agrees with the ordering of masses. -/
private theorem enough_iff (x : RatCode) : enough x = true ↔ 1 ≤ mass x := by
  rw [enough, decide_eq_true_eq, mass, ENNReal.one_le_ofReal]
  have h : 0 < ((x.2 + 1 : ℕ) : ℝ) := by positivity
  rw [NonnegativeRationalCode.value, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    le_div_iff₀ h, one_mul, Nat.cast_le]

/-! ## The search -/

variable {ι S AP : Type*} [Countable S] [Primcodable ι] [Primcodable S]
    {D : ι → DTMC S AP} {A : ι → Set S} (e : EffectiveReachabilityFamilyData D A)

/-- Continue on `none`; stop with `true` on a hit and `false` on impossibility. -/
private def outcome (p : ι × S) : Option Bool :=
  cond (e.target p) (some true) (cond (e.canReach p) none (some false))

/-- Decode a list of states, using the empty list as a fallback. -/
private def word (S : Type*) [Primcodable S] (k : ℕ) : List S :=
  (decode (α := List S) k).getD []

/-- The state at time `j` in `s :: l`, with default `s` outside the word. -/
private def state (s : S) (l : List S) (j : ℕ) : S := ((s :: l)[j]?).getD s

/-- Product of the first `n` step weights, zeroed on leaving a stopping state. -/
private def weight (p : ι × S) (l : List S) (n : ℕ) : RatCode :=
  Nat.rec (motive := fun _ ↦ RatCode) (1, 0) (fun j w ↦
    let q := (p.1, state p.2 l j)
    cond (decide (outcome e q = none))
      (times w (e.probability (q, state p.2 l (j + 1)))) (0, 0)) n

/-- Contribution of code `k` to outcome `b`, rejecting noncanonical encodings. -/
private def term (p : ι × S) (b : Bool) (k : ℕ) : RatCode :=
  let l := word S k
  cond (decide (encode l = k))
    (cond (decide (outcome e (p.1, state p.2 l l.length) = some b))
      (weight e p l l.length) (0, 0)) (0, 0)

/-- The sum of the contributions to outcome `b` from codes strictly below `n`. -/
private def total (p : ι × S) (b : Bool) (n : ℕ) : RatCode :=
  Nat.rec (motive := fun _ ↦ RatCode) (0, 0) (fun k w ↦ plus w (term e p b k)) n

/-- Return bounds if the success and failure totals cover all but the tolerance. -/
private def attempt (x : (ι × S) × RatCode) (n : ℕ) : Option (RatCode × RatCode) :=
  let low := total e x.1 true n
  let up := plus low x.2
  cond (enough (plus up (total e x.1 false n))) (some (low, up)) none

/-- The target and reachability tests compute the stopping decision. -/
private theorem outcome_comp : Computable (outcome e) :=
  e.target_computable.cond (Computable.const (some true))
    (e.canReach_computable.cond (Computable.const none) (Computable.const (some false)))

omit [Countable S] in
/-- Decoding with an empty fallback is computable. -/
private theorem word_comp : Computable (word S) :=
  Computable.decode.option_getD (Computable.const [])

variable {X : Type*} [Primcodable X]

omit [Countable S] in
/-- Computable words and indices give computable state lookups. -/
private theorem state_comp {s : X → S} {l : X → List S} {j : X → ℕ}
    (hs : Computable s) (hl : Computable l) (hj : Computable j) :
    Computable fun x ↦ state (s x) (l x) (j x) :=
  (Computable.list_getElem?.comp (Computable.list_cons.comp hs hl) hj).option_getD hs

/-- The stopped product is computable uniformly in the input and step count. -/
private theorem weight_comp {p : X → ι × S} {l : X → List S} {n : X → ℕ}
    (hp : Computable p) (hl : Computable l) (hn : Computable n) :
    Computable fun x ↦ weight e (p x) (l x) (n x) := by
  refine Computable.nat_rec (h := fun x z ↦
    let q := ((p x).1, state (p x).2 (l x) z.1)
    cond (decide (outcome e q = none))
      (times z.2 (e.probability (q, state (p x).2 (l x) (z.1 + 1)))) (0, 0)) hn
    (Computable.const (1, 0)) ?_
  apply Computable₂.mk
  have hi := Computable.fst.comp (hp.comp (Computable.fst (β := ℕ × RatCode)))
  have hs := Computable.snd.comp (hp.comp (Computable.fst (β := ℕ × RatCode)))
  have hj := Computable.fst.comp (Computable.snd (α := X) (β := ℕ × RatCode))
  have hq := hi.pair (state_comp hs (hl.comp Computable.fst) hj)
  have ht := state_comp hs (hl.comp Computable.fst) (Computable.succ.comp hj)
  exact ((Primrec.eq.decide.to_comp.comp ((outcome_comp e).comp hq) (Computable.const none))).cond
    (times_comp.comp (Computable.snd.comp Computable.snd) (e.probability_computable.comp
      (hq.pair ht))) (Computable.const (0, 0))

/-- Each contribution is computable for a fixed outcome. -/
private theorem term_comp (b : Bool) {p : X → ι × S} {k : X → ℕ}
    (hp : Computable p) (hk : Computable k) : Computable fun x ↦ term e (p x) b (k x) := by
  have hl := (word_comp (S := S)).comp hk
  have hn := Computable.list_length.comp hl
  have hf := (Computable.fst.comp hp).pair (state_comp (Computable.snd.comp hp) hl hn)
  exact (Primrec.eq.decide.to_comp.comp (Computable.encode.comp hl) hk).cond
    ((Primrec.eq.decide.to_comp.comp ((outcome_comp e).comp hf) (Computable.const (some b))).cond
      (weight_comp e hp hl hn) (Computable.const (0, 0))) (Computable.const (0, 0))

/-- Finite summation preserves computability of the contributions. -/
private theorem total_comp (b : Bool) {p : X → ι × S} {n : X → ℕ}
    (hp : Computable p) (hn : Computable n) : Computable fun x ↦ total e (p x) b (n x) := by
  refine Computable.nat_rec (h := fun x z ↦ plus z.2 (term e (p x) b z.1)) hn
    (Computable.const (0, 0)) ?_
  apply Computable₂.mk
  exact plus_comp.comp (Computable.snd.comp Computable.snd)
    (term_comp e b (hp.comp Computable.fst) (Computable.fst.comp Computable.snd))

/-- A search stage is computable uniformly in the input and stage number. -/
private theorem attempt_comp : Computable₂ (attempt e) := by
  apply Computable₂.mk
  have hp : Computable fun x : ((ι × S) × RatCode) × ℕ ↦ x.1.1 :=
    Computable.fst.comp Computable.fst
  have lo := total_comp e true hp Computable.snd
  have up := plus_comp.comp lo (Computable.snd.comp Computable.fst)
  exact (enough_comp.comp (plus_comp.comp up (total_comp e false hp Computable.snd))).cond
    (Computable.option_some.comp (lo.pair up)) (Computable.const none)

/-! ## Finite words and the path measure -/

variable (i : ι) (s : S)

/-- The sequence first stops at time `n`, with outcome `b`. -/
private def first (f : ℕ → S) (n : ℕ) (b : Bool) : Prop :=
  outcome e (i, f n) = some b ∧ ∀ j < n, outcome e (i, f j) = none

/-- A sequence has at most one first stopping time and outcome. -/
private theorem first_unique {f : ℕ → S} {n m : ℕ} {b c : Bool}
    (h : first e i f n b) (g : first e i f m c) : n = m ∧ b = c := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact (Option.some_ne_none _ (h.1.symm.trans (g.2 n hlt))).elim
  · exact ⟨rfl, Option.some.inj (h.1.symm.trans g.1)⟩
  · exact (Option.some_ne_none _ (g.1.symm.trans (h.2 m hgt))).elim

/-- States at times one through `n` on an infinite path. -/
private def recordWord (ω : (D i).InfinitePath s) (n : ℕ) : List S :=
  List.ofFn fun j : Fin n ↦ ω.states (j.val + 1)

/-- Paths with outcome `b` and first stopping prefix encoded by `k`. -/
private def piece (b : Bool) (k : ℕ) : Set ((D i).InfinitePath s) :=
  {ω | ∃ n, first e i ω.states n b ∧ encode (recordWord i s ω n) = k}

/-- Agreement through time `n`, including for words with impossible transitions. -/
private def agrees (l : List S) (n : ℕ) : Set ((D i).InfinitePath s) :=
  {ω | ∀ j ≤ n, ω.states j = state s l j}

omit [Primcodable ι] [Primcodable S] in
/-- Matching the recorded word is equivalent to agreement from time zero. -/
private theorem recordWord_eq (ω : (D i).InfinitePath s) (l : List S) :
    recordWord i s ω l.length = l ↔ ω ∈ agrees i s l l.length := by
  have hs (j : ℕ) (hj : j < l.length) : state s l (j + 1) = l[j] := by
    simp [state, List.getElem?_eq_getElem hj]
  constructor
  · intro h j hj
    cases j with
    | zero => simpa [state] using ω.starts
    | succ j =>
      have hj' := Nat.lt_of_succ_le hj
      rw [hs j hj']
      have hh := congrArg (fun a : List S ↦ a[j]?) h
      simpa [recordWord, hj'] using hh
  · intro h
    apply List.ext_getElem
    · simp [recordWord]
    · intro j _ hj
      simpa [recordWord, hs j hj] using h (j + 1) hj

/-- A stopping prefix is determined by the canonical code of its recorded word. -/
private theorem mem_piece_iff (ω : (D i).InfinitePath s) (b : Bool) (k : ℕ) :
    ω ∈ piece e i s b k ↔
      encode (word S k) = k ∧ first e i (state s (word S k)) (word S k).length b ∧
        ω ∈ agrees i s (word S k) (word S k).length := by
  have transfer (l : List S) (h : ω ∈ agrees i s l l.length) :
      first e i ω.states l.length b ↔ first e i (state s l) l.length b := by
    unfold first
    rw [h l.length le_rfl]
    exact and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦ by
      rw [h j hj.le]
  constructor
  · rintro ⟨n, hf, rfl⟩
    have hw : word S (encode (recordWord i s ω n)) = recordWord i s ω n := by
      simp [word, encodek]
    rw [hw]
    have hn : (recordWord i s ω n).length = n := List.length_ofFn
    have ha := (recordWord_eq i s ω (recordWord i s ω n)).mp (by rw [hn])
    exact ⟨rfl, (transfer _ ha).mp (by rwa [hn]), ha⟩
  · rintro ⟨hk, hf, ha⟩
    exact ⟨_, (transfer _ ha).mpr hf, by rw [(recordWord_eq i s ω _).mpr ha, hk]⟩

/-- The product of the transition probabilities along the first `n` steps. -/
private def pathProduct (l : List S) (n : ℕ) : ℝ≥0∞ :=
  ∏ j : Fin n, (D i).transition (state s l j) (state s l (j.val + 1))

omit [Primcodable ι] [Primcodable S] in
/-- Prefix agreement has the product law, also when a transition is impossible. -/
private theorem agrees_measure (l : List S) (n : ℕ) :
    MeasurableSet (agrees (D := D) i s l n) ∧
      (D i).pathMeasure s (agrees i s l n) = pathProduct (D := D) i s l n := by
  by_cases h : ∀ j : Fin n, 0 < (D i).transition (state s l j) (state s l (j.val + 1))
  · let p : (D i).FinitePath s n :=
      ⟨fun j ↦ state s l j, by simp [state], h⟩
    have hp : agrees (D := D) i s l n = DTMC.cylinder p := by
      ext ω
      rw [DTMC.mem_cylinder_iff]
      exact ⟨fun hh j ↦ hh j (Nat.le_of_lt_succ j.isLt), fun hh j hj ↦
        hh ⟨j, Nat.lt_succ_of_le hj⟩⟩
    rw [hp]
    refine ⟨DTMC.measurableSet_cylinder p, (DTMC.pathMeasure_cylinder p).trans ?_⟩
    exact p.probability_eq_of_transitions (fun j ↦
      (D i).transition (state s l j) (state s l (j.val + 1))) (fun _ ↦ rfl)
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have he : agrees (D := D) i s l n = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hω
      apply hj
      rw [← hω j j.isLt.le, ← hω (j.val + 1) j.isLt]
      exact ω.step_pos j
    rw [he, measure_empty]
    exact ⟨MeasurableSet.empty, (Finset.prod_eq_zero (Finset.mem_univ j)
      (nonpos_iff_eq_zero.mp (not_lt.mp hj))).symm⟩

/-- The stopped product counts exactly the words with no earlier stop. -/
private theorem weight_mass (l : List S) (n : ℕ) :
    mass (weight e (i, s) l n) =
      (if ∀ j < n, outcome e (i, state s l j) = none then pathProduct (D := D) i s l n
       else 0) := by
  induction n with
  | zero =>
    change mass (1, 0) = _
    simp [mass_one, pathProduct]
  | succ n ih =>
    change mass (cond (decide (outcome e (i, state s l n) = none))
      (times (weight e (i, s) l n) (e.probability ((i, state s l n), state s l (n + 1))))
      (0, 0)) = _
    simp only [Nat.forall_lt_succ_right]
    by_cases hn : outcome e (i, state s l n) = none
    · simp only [hn, decide_true, Bool.cond_true, and_true, mass_times, ih]
      have ht : mass (e.probability ((i, state s l n), state s l (n + 1))) =
          (D i).transition (state s l n) (state s l (n + 1)) := e.probability_eq _ _ _
      rw [ht]
      split
      · exact (Fin.prod_univ_castSucc (fun j : Fin (n + 1) ↦
          (D i).transition (state s l j) (state s l (j.val + 1)))).symm
      · exact zero_mul _
    · simp [hn, mass_zero]

/-- The contribution of a code is the measure of its first-stop event. -/
private theorem piece_measure (b : Bool) (k : ℕ) :
    MeasurableSet (piece e i s b k) ∧
      (D i).pathMeasure s (piece e i s b k) = mass (term e (i, s) b k) := by
  classical
  let l := word S k
  have he : piece e i s b k =
      if encode l = k ∧ first e i (state s l) l.length b then agrees i s l l.length else ∅ := by
    ext ω
    rw [mem_piece_iff]
    change encode l = k ∧ first e i (state s l) l.length b ∧ ω ∈ agrees i s l l.length ↔ _
    rw [← and_assoc]
    split <;> simp_all
  rw [he]
  have ha := agrees_measure (D := D) i s l l.length
  constructor
  · split
    · exact ha.1
    · exact MeasurableSet.empty
  · change _ = mass (cond (decide (encode l = k))
      (cond (decide (outcome e (i, state s l l.length) = some b))
        (weight e (i, s) l l.length) (0, 0)) (0, 0))
    by_cases hc : encode l = k
    · by_cases hb : outcome e (i, state s l l.length) = some b
      · simp only [first, hc, hb, true_and, decide_true, Bool.cond_true, weight_mass]
        split
        · exact ha.2
        · exact measure_empty
      · simp [first, hb, mass_zero]
    · simp [hc, mass_zero]

/-! ## The two increasing families of disjoint unions -/

/-- Paths with outcome `b` and first stopping prefix code below `n`. -/
private def explored (b : Bool) (n : ℕ) : Set ((D i).InfinitePath s) :=
  {ω | ∃ k < n, ω ∈ piece e i s b k}

/-- Each running total is the measure of the corresponding explored paths. -/
private theorem explored_measure (b : Bool) (n : ℕ) :
    MeasurableSet (explored e i s b n) ∧
      (D i).pathMeasure s (explored e i s b n) = mass (total e (i, s) b n) := by
  induction n with
  | zero =>
    have he : explored e i s b 0 = ∅ := by ext; simp [explored]
    rw [he, measure_empty]
    exact ⟨MeasurableSet.empty, mass_zero.symm⟩
  | succ n ih =>
    have he : explored e i s b (n + 1) = explored e i s b n ∪ piece e i s b n := by
      ext ω
      simp only [explored, Set.mem_ofPred_eq, Set.mem_union, Nat.lt_succ_iff]
      constructor
      · rintro ⟨k, hk, h⟩
        rcases hk.eq_or_lt with rfl | hlt
        · exact Or.inr h
        · exact Or.inl ⟨_, hlt, h⟩
      · rintro (⟨k, hk, h⟩ | h)
        · exact ⟨_, hk.le, h⟩
        · exact ⟨_, le_rfl, h⟩
    have hd : Disjoint (explored e i s b n) (piece e i s b n) := by
      apply Set.disjoint_left.mpr
      rintro ω ⟨k, hk, m, hm, hm'⟩ ⟨j, hj, hj'⟩
      obtain rfl := (first_unique e i hm hj).1
      exact hk.ne (hm'.symm.trans hj')
    obtain ⟨hmeas, hmass⟩ := piece_measure e i s b n
    rw [he, measure_union hd hmeas, ih.2, hmass]
    exact ⟨ih.1.union hmeas, (mass_plus (total e (i, s) b n) (term e (i, s) b n)).symm⟩

/-- Every explored success is a path reaching the target. -/
private theorem success_subset (n : ℕ) :
    explored e i s true n ⊆ reachabilityEvent (D i) s (A i) := by
  rintro ω ⟨_, _, j, hj, _⟩
  refine ⟨j, (e.mem_target_iff _ _).mp ?_⟩
  have h := hj.1
  cases ht : e.target (i, ω.states j) <;> cases hc : e.canReach (i, ω.states j) <;>
    simp [outcome, ht, hc] at h ⊢

omit [Primcodable ι] [Primcodable S] in
/-- A path segment ending in the target witnesses reachability at its start. -/
private theorem reaches_of_later_hit (ω : (D i).InfinitePath s) {n m : ℕ}
    (hle : n ≤ m) (hm : ω.states m ∈ A i) : Reaches (D i) (ω.states n) (A i) := by
  let p : (D i).FinitePath (ω.states n) (m - n) :=
    ⟨fun j ↦ ω.states (n + j.val), rfl, fun j ↦ ω.step_pos (n + j.val)⟩
  refine ⟨m - n, p, ?_⟩
  change ω.states (n + (m - n)) ∈ A i
  rwa [Nat.add_sub_of_le hle]

/-- No path reaching the target belongs to the explored failures. -/
private theorem failure_disjoint (n : ℕ) :
    Disjoint (reachabilityEvent (D i) s (A i)) (explored e i s false n) := by
  apply Set.disjoint_left.mpr
  rintro ω ⟨m, hm⟩ ⟨_, _, j, hj, _⟩
  rcases lt_or_ge m j with h | h
  · have he := hj.2 m h
    simp [outcome, (e.mem_target_iff _ _).mpr hm] at he
  · have hr := (e.canReach_iff _ _).mpr (reaches_of_later_hit i s ω h hm)
    have he := hj.1
    cases ht : e.target (i, ω.states j) <;> simp [outcome, ht, hr] at he

/-- Paths accounted for by either of the two totals at stage `n`. -/
private def settled (n : ℕ) : Set ((D i).InfinitePath s) :=
  explored e i s true n ∪ explored e i s false n

/-- The settled mass is the sum of the two running masses. -/
private theorem settled_measure (n : ℕ) :
    (D i).pathMeasure s (settled e i s n) =
      mass (total e (i, s) true n) + mass (total e (i, s) false n) := by
  have hd := (failure_disjoint e i s n).mono_left (success_subset e i s n)
  rw [settled, measure_union hd (explored_measure e i s false n).1,
    (explored_measure e i s true n).2, (explored_measure e i s false n).2]

/-- Larger code cutoffs keep all the previously settled paths. -/
private theorem settled_mono : Monotone (settled e i s) := by
  intro n m h
  have hsub (b : Bool) : explored e i s b n ⊆ explored e i s b m := by
    rintro ω ⟨k, hk, hω⟩
    exact ⟨k, hk.trans_le h, hω⟩
  exact Set.union_subset_union (hsub true) (hsub false)

/-- Under decisiveness, almost every path has a coded first stop. -/
private theorem settled_full (hd : Decisive (D i) s (A i)) :
    (D i).pathMeasure s (⋃ n, settled e i s n) = 1 := by
  classical
  suffices h : ∀ᵐ ω ∂(D i).pathMeasure s, ω ∈ ⋃ n, settled e i s n by
    exact (measure_congr (ae_eq_univ.mpr h)).trans measure_univ
  filter_upwards [(decisive_iff_ae_eventually _ _ _).mp hd] with ω hω
  have ex : ∃ n, outcome e (i, ω.states n) ≠ none := by
    obtain ⟨n, hn⟩ := hω
    refine ⟨n, ?_⟩
    rcases hn with ht | hr
    · simp [outcome, (e.mem_target_iff _ _).mpr ht]
    · have hc : e.canReach (i, ω.states n) ≠ true := mt (e.canReach_iff _ _).mp hr
      cases ht : e.target (i, ω.states n) <;> simp [outcome, ht, Bool.eq_false_iff.mpr hc]
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec ex)
  have hf : first e i ω.states (Nat.find ex) b :=
    ⟨hb, fun j hj ↦ not_not.mp (Nat.find_min ex hj)⟩
  let k := encode (recordWord i s ω (Nat.find ex))
  have hex : ω ∈ explored e i s b (k + 1) := ⟨k, Nat.lt_succ_self _, _, hf, rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k + 1, ?_⟩
  cases b
  · exact Or.inr hex
  · exact Or.inl hex

/-! ## Termination and the two error bounds -/

/-- Positive tolerance guarantees a successful stage on decisive inputs. -/
private theorem attempt_exists (ε : RatCode) (hd : Decisive (D i) s (A i)) (hε : 0 < ε.value) :
    ∃ n a, a ∈ attempt e ((i, s), ε) n := by
  have hpos : 0 < mass ε := ENNReal.ofReal_pos.mpr (by exact_mod_cast hε)
  have hlt : 1 - mass ε < (D i).pathMeasure s (⋃ n, settled e i s n) := by
    rw [settled_full e i s hd]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  rw [(settled_mono e i s).measure_iUnion] at hlt
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
  have hc : enough (plus (plus (total e (i, s) true n) ε) (total e (i, s) false n)) = true := by
    rw [enough_iff, mass_plus, mass_plus, add_right_comm, ← settled_measure]
    exact tsub_le_iff_right.mp hn.le
  refine ⟨n, (total e (i, s) true n, plus (total e (i, s) true n) ε), ?_⟩
  simp [attempt, hc]

/-- Every successful stage returns valid bounds of the requested width. -/
private theorem attempt_bounds (ε : RatCode) (n : ℕ) (a : RatCode × RatCode)
    (ha : a ∈ attempt e ((i, s), ε) n) :
    a.1.value ≤ a.2.value ∧ mass a.1 ≤ reachabilityProbability (D i) s (A i) ∧
      reachabilityProbability (D i) s (A i) ≤ mass a.2 ∧ a.2.value - a.1.value ≤ ε.value := by
  let low := total e (i, s) true n
  let up := plus low ε
  let bad := total e (i, s) false n
  change cond (enough (plus up bad)) (some (low, up)) none = some a at ha
  cases hc : enough (plus up bad) with
  | false => simp [hc] at ha
  | true =>
    rw [hc, Bool.cond_true, Option.some.injEq] at ha
    subst a
    have hsum : reachabilityProbability (D i) s (A i) + mass bad ≤ 1 := by
      have hu : (D i).pathMeasure s
          (reachabilityEvent (D i) s (A i) ∪ explored e i s false n) ≤ 1 := prob_le_one
      rw [measure_union (failure_disjoint e i s n) (explored_measure e i s false n).1,
        (explored_measure e i s false n).2] at hu
      exact hu
    have hup := (enough_iff _).mp hc
    rw [mass_plus] at hup
    have hv : up.value = low.value + ε.value := value_plus _ _
    refine ⟨?_, ?_, ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hsum.trans hup), ?_⟩
    · exact hv.symm ▸ le_add_of_nonneg_right (value_nonneg ε)
    · exact (explored_measure e i s true n).2.symm.le.trans (measure_mono (success_subset e i s n))
    · exact le_of_eq (by change up.value - low.value = _; rw [hv, add_sub_cancel_left])

end Exploration

open Exploration

public section

/-- **Uniform finite exploration approximates decisive reachability.** Take a family of countable
Markov chains and target sets, indexed by a computably encoded type, with uniformly decidable
target membership and reachability, computable finite successor lists, and exact computable
rational transition probabilities. One partial computable procedure takes an index, an initial
state and a positive rational precision. Whenever the indexed chain is decisive with respect to
that initial state and the indexed target, the procedure halts with rational lower and upper
bounds, at most the precision apart, on the probability of eventually reaching the target from
that state. It need not halt on other inputs.

Source: [A. Finkel, S. Haddad, and L. Ye, *About decisiveness of dynamic probabilistic models*
(§2.2, Proposition 7 and Algorithm 1)][finkel2023decisiveness];
[P. A. Abdulla, N. Ben Henda, and R. Mayr, *Decisive Markov Chains*
(§7, Algorithm 1 and Lemmas 7.1–7.2)][abdulla2007decisive]. -/
def decisiveReachabilityApproximation {ι S AP : Type*} [Countable S] [Primcodable ι]
    [Primcodable S] (D : ι → DTMC S AP) (A : ι → Set S)
    (effective : EffectiveReachabilityFamilyData D A) :
    {approx : (ι × S) → NonnegativeRationalCode →.
        NonnegativeRationalCode × NonnegativeRationalCode //
      Partrec₂ approx ∧ ∀ i s ε, Decisive (D i) s (A i) → 0 < ε.value →
        ∃ bounds, approx (i, s) ε = Part.some bounds ∧
          let low := bounds.1.value
          let up := bounds.2.value
          low ≤ up ∧ ENNReal.ofReal (low : ℝ) ≤ reachabilityProbability (D i) s (A i) ∧
            reachabilityProbability (D i) s (A i) ≤ ENNReal.ofReal (up : ℝ) ∧
            up - low ≤ ε.value} := by
  refine ⟨fun p ε ↦ Nat.rfindOpt (attempt effective (p, ε)),
    (Partrec.rfindOpt (attempt_comp effective)).to₂, ?_⟩
  intro i s ε hd hε
  have hdom := Nat.rfindOpt_dom.mpr (attempt_exists effective i s ε hd hε)
  let a := (Nat.rfindOpt (attempt effective ((i, s), ε))).get hdom
  have ha : a ∈ Nat.rfindOpt (attempt effective ((i, s), ε)) := ⟨hdom, rfl⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec ha
  exact ⟨a, Part.eq_some_iff.mpr ha, attempt_bounds effective i s ε n a hn⟩

end

end Cslib.ProbabilisticCounterMachinesWanted
