/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplificationDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Data.Set.Card
import CSLibExt.Algorithms.SAT.TwoSAT.Basic
import CSLibExt.Algorithms.SAT.SchoeningTrial
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PathInP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArithMachine
import Mathlib.Data.List.Enum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import CSLibExt.Computability.Machines.Turing.MultiTape.BinaryStackCompiler
import CSLibExt.Computability.Complexity.EncodingConverters
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Boolean gap-2CSP in polynomial time

One polynomial-time exact satisfiability test separates promises on well-formed Boolean binary
constraint instances with satisfiable yes-instances and unsatisfiable no-instances, including the
gap promise when `0 < τ n` for every `n`. If every NP language has a polynomial-time nonadaptive
Boolean PCP verifier with at most two proof queries, logarithmic randomness, perfect completeness,
and a positive constant soundness gap, then P equals NP.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*
  (§9.3)][goldreich2008complexity] (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.BooleanGapTwoCSP

open MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory

@[expose] public section

/-- Well-formed binary constraint instances over the Boolean alphabet. -/
def boolean_instance (I : CSPInstance) : Prop :=
  CSPWellFormed I ∧ I.2.1 = 2

/-- A well-formed Boolean instance belongs to this set if some assignment satisfies every
constraint. With no constraints, every assignment has value one. -/
def satisfiable_instances : Set CSPInstance :=
  {I | boolean_instance I ∧ ∃ assign, cspVal I assign = 1}

/-- Boolean instances for which every assignment violates at least a `τ(n)` fraction
of the constraint entries, where `n` is the number of variables. -/
def gap_no_instances (τ : ℕ → ℝ) : Set CSPInstance :=
  {I | boolean_instance I ∧ ∀ assign, (cspVal I assign : ℝ) ≤ 1 - τ I.1}

/-- A language separates an instance promise when it accepts the canonical encoding
of each yes-instance and rejects the canonical encoding of each no-instance. -/
def separates (S : Set (List Bool)) (yes no : Set CSPInstance) : Prop :=
  (∀ I ∈ yes, bitEncode I ∈ S) ∧ (∀ I ∈ no, bitEncode I ∉ S)

/-- Promise polynomial time under the canonical encoding: the promise sets are disjoint
and separated by a language in multi-tape polynomial time. The sets need not be decidable. -/
def PromiseP (yes no : Set CSPInstance) : Prop :=
  Disjoint yes no ∧ ∃ S : Set (List Bool),
    S ∈ Cslib.Turing.MultiTapeTM.Classes.P ∧ separates S yes no

/-- Languages with nonadaptive Boolean PCPs using at most two proof queries, perfect
completeness, and a constant positive soundness gap. On inputs of length `n`, the verifier uses
exactly `c * (Nat.log2 (n + 1) + 1)` random bits. Query positions and verdicts are
polynomial-time computable under the canonical encodings. -/
def constant_gap_two_query_pcp : DecisionComplexityClass :=
  {L | ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℕ,
    ∃ queries : List Bool × List Bool → List ℕ,
    ∃ verdict : List Bool × List Bool × List Bool → Bool,
    IsPolyTime queries ∧ IsPolyTime verdict ∧
    (∀ x rand, (queries (x, rand)).length ≤ 2) ∧
    ∀ x,
      (L x = true → ∃ proof : ℕ → Bool,
        ∀ rand : Fin (c * (Nat.log2 (x.length + 1) + 1)) → Bool,
          verdict (x, List.ofFn rand, (queries (x, List.ofFn rand)).map proof) = true) ∧
      (L x = false → ∀ proof : ℕ → Bool,
        (Set.ncard {rand : Fin (c * (Nat.log2 (x.length + 1) + 1)) → Bool |
          verdict (x, List.ofFn rand, (queries (x, List.ofFn rand)).map proof) = true} : ℝ) ≤
            (1 - δ) * (2 : ℝ) ^ (c * (Nat.log2 (x.length + 1) + 1)))}

end

open Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.TwoSAT

private theorem value_one_iff (I : CSPInstance) (a : Fin I.1 → Fin I.2.1) :
    cspVal I a = 1 ↔ ∀ c ∈ I.2.2, cspConstraintSat I a c := by
  classical
  by_cases h : I.2.2 = []
  · simp [cspVal, h]
  have hn : (I.2.2.length : ℚ) ≠ 0 := by simpa using h
  rw [cspVal, ite_eq_right h, div_eq_iff hn, one_mul, Nat.cast_inj]
  simp

private abbrev Constraint := ℕ × ℕ × List (ℕ × ℕ)
-- Only the four Boolean label pairs are relevant, even when a table repeats entries.
private def choices : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

private theorem mem_choices (a b : Bool) : (a, b) ∈ choices := by
  cases a <;> cases b <;> decide

private def clauses (c : Constraint) : CNF :=
  ((choices.filter fun p => !c.2.2.contains (p.1.toNat, p.2.toNat)).map
    fun p => [(c.1, !p.1), (c.2.1, !p.2)])

private theorem clauses_width (c : Constraint) : IsTwoCNF (clauses c) := by
  intro C hC
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hC
  exact le_rfl

private theorem clauses_spec (c : Constraint) (s : ℕ → Bool) :
    (clauses c).Satisfies s ↔ ((s c.1).toNat, (s c.2.1).toNat) ∈ c.2.2 := by
  constructor
  · intro hs
    by_contra h
    let p := (s c.1, s c.2.1)
    have hp : p ∈ choices.filter (fun q => !c.2.2.contains (q.1.toNat, q.2.toNat)) := by
      simpa [p, mem_choices] using h
    have hc := hs _ (List.mem_map_of_mem (f := fun q : Bool × Bool =>
      [(c.1, !q.1), (c.2.1, !q.2)]) hp)
    simp [CNFClause.Satisfies, CNFLiteral.Satisfies, p] at hc
  · intro h C hC
    obtain ⟨⟨b, d⟩, hbd, rfl⟩ := List.mem_map.mp hC
    have hbad : (b.toNat, d.toNat) ∉ c.2.2 := by simpa using (List.mem_filter.mp hbd).2
    have : s c.1 ≠ b ∨ s c.2.1 ≠ d := by grind
    rcases this with hb | hd
    · exact ⟨_, List.mem_cons_self, Bool.eq_not_of_ne hb⟩
    · exact ⟨(c.2.1, !d), by simp, Bool.eq_not_of_ne hd⟩

private def formula (I : CSPInstance) : CNF := I.2.2.flatMap clauses

private theorem formula_two (I : CSPInstance) : IsTwoCNF (formula I) := by
  intro C hC
  obtain ⟨c, _, h⟩ := List.mem_flatMap.mp hC
  exact clauses_width c C h

private theorem formula_spec (I : CSPInstance) (s : ℕ → Bool) :
    (formula I).Satisfies s ↔ ∀ c ∈ I.2.2, ((s c.1).toNat, (s c.2.1).toNat) ∈ c.2.2 := by
  constructor
  · intro h c hc
    exact (clauses_spec c s).1 fun C hC => h C (List.mem_flatMap.mpr ⟨c, hc, hC⟩)
  · intro h C hC
    obtain ⟨c, hc, hC⟩ := List.mem_flatMap.mp hC
    exact (clauses_spec c s).2 (h c hc) C hC

private theorem solver_spec (I : CSPInstance) (hb : boolean_instance I) :
    decide2SAT (formula I) = true ↔ ∃ a, cspVal I a = 1 := by
  rw [decide2SAT_eq_true_iff (formula_two I), cnfSat_iff_exists_satisfies]
  obtain ⟨n, q, cs⟩ := I
  obtain ⟨hw, rfl⟩ := hb
  constructor
  · rintro ⟨s, hs⟩
    let a (i : Fin n) : Fin 2 := ⟨(s i).toNat, by cases s i <;> decide⟩
    refine ⟨a, (value_one_iff _ _).2 fun c hc => ?_⟩
    exact ⟨(hw c hc).1, (hw c hc).2.1, (formula_spec _ s).1 hs c hc⟩
  · rintro ⟨a, ha⟩
    let s := CNF.Schoening.extendAssignment (fun i : Fin n => decide ((a i).val = 1))
    have hs (u : ℕ) (hu : u < n) : (s u).toNat = (a ⟨u, hu⟩).val := by
      simp only [s, CNF.Schoening.extendAssignment, dite_eq_left hu]
      have h : (a ⟨u, hu⟩).val < 2 := (a ⟨u, hu⟩).isLt
      rcases (show (a ⟨u, hu⟩).val = 0 ∨ (a ⟨u, hu⟩).val = 1 by omega) with h | h <;> simp [h]
    refine ⟨s, (formula_spec _ _).2 fun c hc => ?_⟩
    obtain ⟨hu, hv, hp⟩ := (value_one_iff _ _).1 ha c hc
    simpa only [hs c.1 hu, hs c.2.1 hv] using hp

private def checkInstance (I : CSPInstance) : Bool :=
  decide (I.2.1 = 2) && I.2.2.all (fun c => decide (c.1 < I.1 ∧ c.2.1 < I.1) &&
    c.2.2.all (fun p => decide (p.1 < I.2.1 ∧ p.2 < I.2.1))) && decide2SAT (formula I)

private theorem checkInstance_spec (I : CSPInstance) :
    checkInstance I = true ↔ I ∈ satisfiable_instances := by
  have hv : (decide (I.2.1 = 2) && I.2.2.all (fun c => decide (c.1 < I.1 ∧ c.2.1 < I.1) &&
      c.2.2.all (fun p => decide (p.1 < I.2.1 ∧ p.2 < I.2.1)))) = true ↔ boolean_instance I := by
    simp [boolean_instance, CSPWellFormed, and_assoc, and_comm]
  rw [checkInstance, Bool.and_eq_true, hv]
  exact and_congr_right fun h => solver_spec I h

private def checkBits (w : List Bool) : Bool :=
  (bitDecode (α := CSPInstance) w).elim false checkInstance

private theorem checkBits_spec (w : List Bool) : checkBits w = true ↔
    ∃ I : CSPInstance, bitDecode w = some I ∧ I ∈ satisfiable_instances := by
  cases h : bitDecode (α := CSPInstance) w <;> simp [checkBits, h, checkInstance_spec]

private def language : Set (List Bool) := {w | checkBits w = true}

private theorem mem_language (I :
    CSPInstance) : bitEncode I ∈ language ↔ I ∈ satisfiable_instances := by
  change checkBits (bitEncode I) = true ↔ _
  simp [checkBits, checkInstance_spec]

private theorem separator (yes no : Set CSPInstance) (hy : yes ⊆ satisfiable_instances)
    (hn : ∀ I ∈ no, boolean_instance I ∧ ¬ ∃ a, cspVal I a = 1) :
    separates language yes no ∧ Disjoint yes no := by
  have reject (I : CSPInstance) (hi : I ∈ no) (h : I ∈ satisfiable_instances) : False :=
    (hn I hi).2 h.2
  exact ⟨⟨fun I h => (mem_language I).2 (hy h), fun I h => reject I h ∘ (mem_language I).1⟩,
    Set.disjoint_left.mpr fun _ hy' hn' => reject _ hn' (hy hy')⟩

private theorem gap_negative (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (I : CSPInstance)
    (h : I ∈ gap_no_instances τ) : boolean_instance I ∧ ¬ ∃ a, cspVal I a = 1 := by
  refine ⟨h.1, fun ⟨a, ha⟩ => ?_⟩
  have hb := h.2 a
  rw [ha, Rat.cast_one] at hb
  linarith [hτ I.1]

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.ComplexityTheory

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun q : α × β => p q.1 q.2)) : PolyRaw (fun x => (l x).filter (p x)) := by
  let f (x : α) (b : β) := if p x b then [b] else []
  have hf : PolyRaw (fun q : α × β => f q.1 q.2) :=
    PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil
  refine (PolyRaw.listFlatMap (f := f) hl hf).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons b bs ih => cases h : p x b <;> simp [f, h, ih]

private theorem rawAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun q : α × β => p q.1 q.2)) : PolyRaw (fun x => (l x).any (p x)) := by
  have hn := (rawFilter hl hp).comp PolyRaw.length
  exact ((PolyRaw.pair (PolyRaw.const 0) hn).comp PolyRaw.natLt).congr fun x => by
    apply Bool.eq_iff_iff.mpr
    simp [List.length_pos_iff]

private theorem rawNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw (fun a => !p a) :=
  PolyRaw.boolOp (fun u _ => !u) hp (PolyRaw.const false)

private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun q : α × β => p q.1 q.2)) : PolyRaw (fun x => (l x).all (p x)) :=
  (rawNot (rawAny (p := fun x b => !p x b) hl (rawNot hp))).congr fun x => by
    apply Bool.eq_iff_iff.mpr
    simp

private theorem rawFst {γ : Type} [BitstringEncoding γ] {f : α → β × γ} (h : PolyRaw f) :
    PolyRaw (fun x => (f x).1) := h.comp PolyRaw.fst
private theorem rawSnd {γ : Type} [BitstringEncoding γ] {f : α → β × γ} (h : PolyRaw f) :
    PolyRaw (fun x => (f x).2) := h.comp PolyRaw.snd
private theorem rawLt {f g : α → ℕ} (h : PolyRaw f) (k : PolyRaw g) :
    PolyRaw (fun x => decide (f x < g x)) := (h.pair k).comp PolyRaw.natLt
private theorem rawEq {f g : α → ℕ} (h : PolyRaw f) (k : PolyRaw g) :
    PolyRaw (fun x => decide (f x = g x)) := (h.pair k).comp PolyRaw.natEq
private theorem rawToNat {f : α → Bool} (h : PolyRaw f) : PolyRaw (fun x => (f x).toNat) :=
  (PolyRaw.ite h (PolyRaw.const 1) (PolyRaw.const 0)).congr fun x => by cases f x <;> rfl
private theorem rawAnd {f g : α → Bool} (h : PolyRaw f) (k : PolyRaw g) :
    PolyRaw (fun x => f x && g x) := h.boolOp (op := Bool.and) k

end

private theorem rawWellFormed : PolyRaw (fun I : CSPInstance =>
    decide (I.2.1 = 2) && I.2.2.all (fun c => decide (c.1 < I.1 ∧ c.2.1 < I.1) &&
      c.2.2.all (fun p => decide (p.1 < I.2.1 ∧ p.2 < I.2.1)))) := by
  simp only [Bool.decide_and]
  apply rawAnd (rawEq (rawFst PolyRaw.snd) (PolyRaw.const _))
  apply rawAll (rawSnd PolyRaw.snd)
  apply rawAnd (rawAnd (rawLt (rawFst PolyRaw.snd) (rawFst PolyRaw.fst))
    (rawLt (rawFst (rawSnd PolyRaw.snd)) (rawFst PolyRaw.fst)))
  apply rawAll (rawSnd (rawSnd PolyRaw.snd))
  apply rawAnd (rawLt (rawFst PolyRaw.snd) (rawFst (rawSnd (rawFst PolyRaw.fst))))
    (rawLt (rawSnd PolyRaw.snd) (rawFst (rawSnd (rawFst PolyRaw.fst))))

private theorem rawClauses : PolyRaw clauses := by
  let m (x : Constraint × (Bool × Bool)) (p : ℕ × ℕ) :=
    decide (x.2.1.toNat = p.1) && decide (x.2.2.toNat = p.2)
  have hm : PolyRaw (fun q : (Constraint × (Bool × Bool)) × (ℕ × ℕ) => m q.1 q.2) :=
    rawAnd (rawEq (rawToNat (rawFst (rawSnd PolyRaw.fst))) (rawFst PolyRaw.snd))
      (rawEq (rawToNat (rawSnd (rawSnd PolyRaw.fst))) (rawSnd PolyRaw.snd))
  have hm' := rawAny (p := m) (l := fun x : Constraint × (Bool × Bool) => x.1.2.2)
    (rawSnd (rawSnd PolyRaw.fst)) hm
  have hmem : PolyRaw fun x : Constraint × (Bool × Bool) =>
      !x.1.2.2.contains (x.2.1.toNat, x.2.2.toNat) := by
    apply (rawNot hm').congr
    intro x
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [m, eq_comm (a := x.2.1.toNat), eq_comm (a := x.2.2.toNat)]
  apply PolyRaw.listMap (h := fun c : Constraint => choices.filter fun p =>
    !c.2.2.contains (p.1.toNat, p.2.toNat)) (f := fun c p => [(c.1, !p.1), (c.2.1, !p.2)])
  · exact rawFilter (PolyRaw.const choices) hmem
  · exact PolyRaw.cons ((rawFst PolyRaw.fst).pair (rawNot (rawFst PolyRaw.snd)))
      (PolyRaw.singleton ((rawFst (rawSnd PolyRaw.fst)).pair (rawNot (rawSnd PolyRaw.snd))))

private theorem rawFormula : PolyRaw formula :=
  PolyRaw.listFlatMap (f := fun (_ : CSPInstance) c => clauses c)
    (rawSnd PolyRaw.snd) (PolyRaw.snd.comp rawClauses)

private theorem polyCheckBits_of_solver
    (h : PolyRaw (fun I : CSPInstance => decide2SAT (formula I))) : IsPolyTime checkBits := by
  apply PolyRaw.decodeElim _ _ (rawAnd rawWellFormed h)
  · repeat first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  · open Cslib.Complexity.PolynomialEncoding.FrameLoop in
    repeat first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat

private theorem random_count_bound (c n : ℕ) :
    2 ^ (c * (Nat.log2 (n + 1) + 1)) ≤ (2 * (n + 1)) ^ c := by
  rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_succ, Nat.mul_comm _ 2]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))) c

private def table (v : Bool × Bool → Bool) : List (ℕ × ℕ) :=
  (choices.filter v).map fun p => (p.1.toNat, p.2.toNat)

private theorem table_spec (v : Bool × Bool → Bool) (a b : Bool) :
    (a.toNat, b.toNat) ∈ table v ↔ v (a, b) = true := by
  constructor
  · intro h
    obtain ⟨⟨c, d⟩, hcd, he⟩ := List.mem_map.mp h
    have h₁ := congrArg (fun p : ℕ × ℕ => Bool.ofNat p.1) he
    have h₂ := congrArg (fun p : ℕ × ℕ => Bool.ofNat p.2) he
    simp only [Bool.ofNat_toNat] at h₁ h₂
    subst c
    subst d
    exact (List.mem_filter.mp hcd).2
  · intro h
    exact List.mem_map_of_mem (f := fun p : Bool × Bool => (p.1.toNat, p.2.toNat))
      (List.mem_filter.mpr ⟨mem_choices a b, h⟩)

private def row (qs : List ℕ) (v : List Bool → Bool) : Constraint :=
  (qs.headD 0, qs.getD 1 (qs.headD 0), table fun ab => v ([ab.1, ab.2].take qs.length))

private theorem row_spec (s : ℕ → Bool) (qs : List ℕ) (v : List Bool → Bool) (h : qs.length ≤ 2) :
    ((s (row qs v).1).toNat, (s (row qs v).2.1).toNat) ∈ (row qs v).2.2 ↔ v (qs.map s) := by
  rw [row, table_spec]
  cases qs with
  | nil => rfl
  | cons u qs => cases qs with
    | nil => rfl
    | cons w qs => cases qs with
      | nil => rfl
      | cons _ _ => simp at h

private theorem not_every_coin {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {p : (Fin n → Bool) → Prop}
    (h : (Set.ncard {r | p r} : ℝ) ≤ (1 - δ) * (2 : ℝ) ^ n) : ¬ ∀ r, p r := by
  intro hp
  have he : {r | p r} = Set.univ := Set.eq_univ_of_forall hp
  rw [he, Set.ncard_univ] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at h
  have := mul_pos hδ (pow_pos (by norm_num : (0 : ℝ) < 2) n)
  linarith

open Cslib.Complexity.Path

private abbrev Literal := ℕ × Bool
-- Number literal occurrences, not the interval of declared variables. Equal literals may have
-- several numbers; equality edges let a path pass freely between those copies.
private def nodes (φ : CNF) : List Literal := φ.flatten.flatMap fun l => [l, neg l]

private theorem nodes_spec (φ : CNF) (z : Literal) : z ∈ nodes φ ↔ z.1 ∈ φ.vars := by
  constructor
  · intro h
    obtain ⟨⟨u, b⟩, hu, hz⟩ := List.mem_flatMap.mp h
    obtain ⟨C, hC, hl⟩ := List.mem_flatten.mp hu
    rcases (by simpa using hz : z = (u, b) ∨ z = neg (u, b)) with rfl | rfl <;>
      exact CNF.mem_vars.mpr ⟨C, hC, b, hl⟩
  · intro h
    obtain ⟨C, hC, b, hl⟩ := CNF.mem_vars.mp h
    refine List.mem_flatMap.mpr ⟨(z.1, b), List.mem_flatten.mpr ⟨C, hC, hl⟩, ?_⟩
    obtain ⟨i, t⟩ := z
    cases b <;> cases t <;> simp [neg]

private def connectedStep (φ : CNF) (a b : Literal) : Bool := decide (a = b ∨ ImpEdge φ a b)

private def edges (φ : CNF) : List (ℕ × ℕ) :=
  (nodes φ).zipIdx.flatMap fun a => ((nodes φ).zipIdx.filter fun b =>
    connectedStep φ a.1 b.1).map fun b => (a.2, b.2)

private theorem edges_spec (φ : CNF) (i j : ℕ) : (i, j) ∈ edges φ ↔
    ∃ (hi : i < (nodes φ).length) (hj : j < (nodes φ).length),
      connectedStep φ ((nodes φ)[i]) ((nodes φ)[j]) := by
  constructor
  · intro h
    obtain ⟨⟨a, k⟩, hk, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨b, t⟩, hb, he⟩ := List.mem_map.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨ht, hs⟩ := List.mem_filter.mp hb
    have ha := List.mem_zipIdx hk
    have hb := List.mem_zipIdx ht
    simp only [Nat.zero_add, Nat.sub_zero] at ha hb
    exact ⟨ha.2.1, hb.2.1, ha.2.2 ▸ hb.2.2 ▸ hs⟩
  · rintro ⟨hi, hj, h⟩
    have hz (k : ℕ) (hk : k < (nodes φ).length) : ((nodes φ)[k], k) ∈ (nodes φ).zipIdx :=
      List.mem_iff_getElem.mpr ⟨k, by simpa, by simp⟩
    exact List.mem_flatMap.mpr ⟨_, hz i hi, List.mem_map.mpr ⟨_,
      List.mem_filter.mpr ⟨hz j hj, h⟩, rfl⟩⟩

private theorem numbered_paths (φ : CNF) (i j : ℕ) (hi : i < (nodes φ).length)
    (hj : j < (nodes φ).length) :
    Relation.ReflTransGen (arc (nodes φ).length (edges φ)) i j ↔
      ImpReach φ (nodes φ)[i] (nodes φ)[j] := by
  let V := nodes φ
  let read (k : ℕ) := V.getD k (0, false)
  have hr (k : ℕ) (hk : k < V.length) : read k = V[k] := by
    simp [read, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hedge (k t : ℕ) (hk : k < V.length) (ht : t < V.length)
      (h : V[k] = V[t] ∨ ImpEdge φ V[k] V[t]) : arc V.length (edges φ) k t :=
    ⟨(edges_spec _ _ _).2 ⟨hk, ht, decide_eq_true h⟩, hk, ht⟩
  constructor
  · intro h
    have lift (k t : ℕ) (h : Relation.ReflTransGen (arc V.length (edges φ)) k t) :
        ImpReach φ (read k) (read t) := by
      induction h with
      | refl => exact .refl
      | @tail b c _ h ih =>
        obtain ⟨hb, hc, he⟩ := (edges_spec _ _ _).1 h.1
        rw [hr _ hc]
        rw [hr _ hb] at ih
        rcases of_decide_eq_true he with he | he
        · exact he ▸ ih
        · exact ih.tail he
    simpa only [hr i hi, hr j hj] using lift _ _ h
  · intro h
    suffices ∀ z, ImpReach φ V[i] z → ∀ k (hk : k < V.length), V[k] = z →
        Relation.ReflTransGen (arc V.length (edges φ)) i k from this _ h j hj rfl
    intro z hz
    induction hz with
    | refl =>
      intro k hk hki
      exact .single (hedge _ _ hi hk (.inl hki.symm))
    | @tail b c _ he ih =>
      intro k hk hkc
      have hb : b ∈ V := (nodes_spec φ b).2 (mem_vars_of_impEdge (m := neg b) he.skew)
      obtain ⟨t, ht, ht'⟩ := List.mem_iff_getElem.mp hb
      exact (ih t ht ht').tail (hedge t k ht hk (.inr (ht' ▸ hkc ▸ he)))

private theorem encoded_path (φ : CNF) (i j : ℕ) (hi : i < (nodes φ).length)
    (hj : j < (nodes φ).length) :
    pathDec (encodeP i j (nodes φ).length (edges φ)) = true ↔
      ImpReach φ (nodes φ)[i] (nodes φ)[j] := by
  classical
  rw [pathDec, decide_eq_true_eq, ← numbered_paths φ i j hi hj]
  constructor
  · rintro ⟨s, t, n, es, h, _, _, hp⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := encodeP_inj h
    exact hp
  · exact fun h => ⟨_, _, _, _, rfl, hi, hj, h⟩

section
variable {α : Type} [BitstringEncoding α]

private theorem rawLitEq {f g : α → Literal} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x = g x)) := by
  have hb := PolyRaw.boolOp (· == ·) (rawSnd hf) (rawSnd hg)
  apply (rawAnd (rawEq (rawFst hf) (rawFst hg)) hb).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [Prod.ext_iff]

private theorem rawNeg {f : α → Literal} (hf : PolyRaw f) : PolyRaw (fun x => neg (f x)) :=
  (rawFst hf).pair (rawNot (rawSnd hf))

private theorem rawLitMem {f : α → Literal} {l : α → List Literal}
    (hf : PolyRaw f) (hl : PolyRaw l) :
    PolyRaw (fun x => decide (f x ∈ l x)) := by
  refine (rawAny (p := fun x z => decide (z = f x)) hl
    (rawLitEq PolyRaw.snd (PolyRaw.fst.comp hf))).congr ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

private theorem rawStep {f : α → CNF} {a b : α → Literal} (hf : PolyRaw f) (ha : PolyRaw a)
    (hb : PolyRaw b) : PolyRaw (fun x => connectedStep (f x) (a x) (b x)) := by
  have hna : PolyRaw (fun p : α × CNFClause => neg (a p.1)) := PolyRaw.fst.comp (rawNeg ha)
  have hbb : PolyRaw (fun p : α × CNFClause => b p.1) := PolyRaw.fst.comp hb
  have hall := rawAll (l := fun p : α × CNFClause => p.2) (p := fun p l => decide (l = b p.1))
    PolyRaw.snd (rawLitEq PolyRaw.snd (PolyRaw.fst.comp hbb))
  have hp := rawAnd (rawLitMem hna PolyRaw.snd) (rawAnd (rawLitMem hbb PolyRaw.snd)
    (PolyRaw.boolOp Bool.or (rawNot (rawLitEq hna hbb)) hall))
  have he := rawAny (p := fun x C => decide (neg (a x) ∈ C) && (decide (b x ∈ C) &&
    (!decide (neg (a x) = b x) || C.all fun z => decide (z = b x)))) hf hp
  apply (PolyRaw.boolOp Bool.or (rawLitEq ha hb) he).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  change _ ↔ decide (_ ∨ ImpEdge _ _ _) = true
  rw [decide_eq_true_eq]
  simp only [ImpEdge, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]

end

private theorem rawNodes : PolyRaw nodes := by
  apply PolyRaw.listFlatMap (f := fun (_ : CNF) l => [l, neg l]) PolyRaw.flatten
  exact PolyRaw.cons PolyRaw.snd (PolyRaw.singleton (rawNeg PolyRaw.snd))

private theorem rawEdges : PolyRaw edges := by
  have hzip := rawNodes.comp PolyRaw.zipIdx
  apply PolyRaw.listFlatMap (f := fun φ a => ((nodes φ).zipIdx.filter fun b =>
    connectedStep φ a.1 b.1).map fun b => (a.2, b.2)) hzip
  apply PolyRaw.listMap (f := fun (p : CNF × Literal × ℕ) (b : Literal × ℕ) => (p.2.2, b.2))
    (h := fun p => (nodes p.1).zipIdx.filter fun b => connectedStep p.1 p.2.1 b.1)
  · apply rawFilter (PolyRaw.fst.comp hzip)
    exact rawStep (rawFst PolyRaw.fst) (rawFst (rawSnd PolyRaw.fst)) (rawFst PolyRaw.snd)
  · exact (rawSnd (rawSnd PolyRaw.fst)).pair (rawSnd PolyRaw.snd)

-- Bound each unary PATH field by the number of literal occurrences, even on arbitrary arguments
-- to the raw map. On generated arcs and query endpoints this truncation does nothing.
private def unary (vs : List Literal) (i : ℕ) := List.replicate (min i vs.length) true ++ [false]

private theorem rawUnary : PolyRaw (fun p : List Literal × ℕ => unary p.1 p.2) := by
  have hl : PolyRaw (fun p : List Literal × ℕ => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hm : PolyRaw (fun p : List Literal × ℕ => min p.2 p.1.length) := by
    apply (PolyRaw.ite (rawLt PolyRaw.snd hl) PolyRaw.snd hl).congr
    intro p
    split <;> simp_all [min_def]
    omega
  have hr := PolyRaw.range hm Polynomial.X (fun p => by
    have h := PolyRaw.length_le_encode_list p.1
    simp only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit]
    omega)
  have hmap := PolyRaw.listMap (f := fun (_ : List Literal × ℕ) (_ : ℕ) => true) hr
    (PolyRaw.const true)
  exact (PolyRaw.append hmap (PolyRaw.const [false])).congr fun p => by simp [unary]

private def query (φ : CNF) (i j : ℕ) : List Bool :=
  let vs := nodes φ
  unary vs i ++ unary vs j ++ unary vs vs.length ++
    (edges φ).flatMap fun e => unary vs e.1 ++ unary vs e.2

private theorem rawQuery {α : Type} [BitstringEncoding α] {f : α → CNF} {i j : α → ℕ}
    (hf : PolyRaw f) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => query (f x) (i x) (j x)) := by
  have hv := hf.comp rawNodes
  have hv' := (PolyRaw.fst (β := ℕ × ℕ)).comp hv
  apply PolyRaw.append (PolyRaw.append (PolyRaw.append ((hv.pair hi).comp rawUnary)
    ((hv.pair hj).comp rawUnary)) ((hv.pair (hv.comp PolyRaw.length)).comp rawUnary))
  exact PolyRaw.listFlatMap (f := fun x e => unary (nodes (f x)) e.1 ++ unary (nodes (f x)) e.2)
    (hf.comp rawEdges) (PolyRaw.append ((hv'.pair (rawFst PolyRaw.snd)).comp rawUnary)
      ((hv'.pair (rawSnd PolyRaw.snd)).comp rawUnary))

private theorem query_eq (φ : CNF) (i j : ℕ) (hi : i < (nodes φ).length)
    (hj : j < (nodes φ).length) :
    query φ i j = encodeP i j (nodes φ).length (edges φ) := by
  have he : (edges φ).flatMap (fun e => unary (nodes φ) e.1 ++ unary (nodes φ) e.2) =
      (edges φ).flatMap (fun e => List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ [false])) := by
    apply List.flatMap_congr
    rintro ⟨a, b⟩ h
    obtain ⟨ha, hb, _⟩ := (edges_spec φ a b).1 h
    simp [unary, Nat.min_eq_left ha.le, Nat.min_eq_left hb.le]
  rw [query]
  dsimp only
  rw [he]
  simp [unary, Nat.min_eq_left hi.le, Nat.min_eq_left hj.le, encodeP, Cslib.Complexity.Karp.encodeE]

private noncomputable def conflict (φ : CNF) :=
  (nodes φ).zipIdx.any fun a => (nodes φ).zipIdx.any fun b =>
    decide (b.1 = neg a.1) && (pathDec (query φ a.2 b.2) && pathDec (query φ b.2 a.2))

private theorem indexed_reach (φ : CNF) {i j : ℕ}
    (hi : i < (nodes φ).length) (hj : j < (nodes φ).length) :
    pathDec (query φ i j) = true ↔ ImpReach φ (nodes φ)[i] (nodes φ)[j] := by
  rw [query_eq φ i j hi hj, encoded_path φ i j hi hj]

private theorem conflict_spec (φ : CNF) : conflict φ = true ↔
    ∃ x, ImpReach φ (x, true) (x, false) ∧ ImpReach φ (x, false) (x, true) := by
  simp only [conflict, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.exists_mem_zipIdx']
  constructor
  · rintro ⟨i, hi, j, hj, hn, ha, hb⟩
    have h₁ := (indexed_reach φ hi hj).1 ha
    have h₂ := (indexed_reach φ hj hi).1 hb
    rw [hn] at h₁ h₂
    generalize hv : (nodes φ)[i] = v at h₁ h₂
    obtain ⟨x, b⟩ := v
    cases b
    · exact ⟨x, h₂, h₁⟩
    · exact ⟨x, h₁, h₂⟩
  · rintro ⟨x, hf, hb⟩
    have hx := mem_vars_of_impReach_true_false hf
    obtain ⟨i, hi, h₁⟩ := List.mem_iff_getElem.mp ((nodes_spec φ (x, true)).2 hx)
    obtain ⟨j, hj, h₂⟩ := List.mem_iff_getElem.mp ((nodes_spec φ (x, false)).2 hx)
    exact ⟨i, hi, j, hj, by simp [h₁, h₂],
      (indexed_reach φ hi hj).2 (h₁ ▸ h₂ ▸ hf), (indexed_reach φ hj hi).2 (h₁ ▸ h₂ ▸ hb)⟩

private theorem rawConflict : PolyRaw conflict := by
  have hzip := rawNodes.comp PolyRaw.zipIdx
  apply rawAny (l := fun φ => (nodes φ).zipIdx) hzip
  apply rawAny (l := fun p : CNF × Literal × ℕ => (nodes p.1).zipIdx) (PolyRaw.fst.comp hzip)
  let A := (CNF × Literal × ℕ) × Literal × ℕ
  have hφ : PolyRaw fun x : A => x.1.1 := rawFst PolyRaw.fst
  have hi : PolyRaw fun x : A => x.1.2.2 := rawSnd (rawSnd PolyRaw.fst)
  have hj : PolyRaw fun x : A => x.2.2 := rawSnd PolyRaw.snd
  have hp := PolyRaw.of_bits pathDec_mem_P
  exact rawAnd (rawLitEq (rawFst PolyRaw.snd) (rawNeg (rawFst (rawSnd PolyRaw.fst))))
    (rawAnd ((rawQuery hφ hi hj).comp hp) ((rawQuery hφ hj hi).comp hp))

private theorem rawSolver : PolyRaw decide2SAT := by
  have hempty : PolyRaw (fun φ : CNF => φ.any (fun C => decide (C.length = 0))) :=
    rawAny (p := fun (_ : CNF) (C : CNFClause) => decide (C.length = 0)) PolyRaw.id
      (rawEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 0))
  refine (rawAnd (rawNot hempty) (rawNot rawConflict)).congr fun φ => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.length_eq_zero_iff, exists_eq_right,
    conflict_spec, not_exists, decide2SAT_eq_true_iff_aux]

private theorem polyCheckBits : IsPolyTime checkBits :=
  polyCheckBits_of_solver (rawFormula.comp rawSolver)

private abbrev Bits := List Bool
private def coinLength (c : ℕ) (x : Bits) := c * (Nat.log2 (x.length + 1) + 1)
private noncomputable def samplePoly (c : ℕ) : Polynomial ℕ := 2 * (2 * (Polynomial.X + 1)) ^ c
-- Positive binary encodings start with one after reversal. Dropping that bit enumerates each
-- coin word once, including the empty word; the fixed polynomial reaches every required index.
private noncomputable def sample (c : ℕ) (x : Bits) :=
  ((List.range ((samplePoly c).eval x.length)).map fun j => (bitEncode (j + 1)).reverse.tail).filter
    fun r => decide (r.length = coinLength c x)

private theorem sample_spec (c : ℕ) (x w : Bits) : w ∈ sample c x ↔ w.length = coinLength c x := by
  refine ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2, fun hw => ?_⟩
  let i := Computability.decodeNat (w.reverse ++ [true])
  have he : bitEncode i = w.reverse ++ [true] := by
    rw [BinaryNatEncoding.bitEncode_nat, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    simp [Cslib.Complexity.FramedCNF.normalizeNat]
  have hs := congrArg List.length he
  simp only [BinaryNatEncoding.length_bitEncode, List.length_append, List.length_reverse,
    List.length_singleton] at hs
  have hi := Nat.lt_size_self i
  rw [hs, hw, pow_succ] at hi
  have hb := Nat.mul_le_mul_right 2 (random_count_bound c x.length)
  have hpos : 0 < i := Nat.size_pos.mp (by omega)
  have hj : i - 1 + 1 = i := by omega
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i - 1, List.mem_range.mpr ?_, ?_⟩,
    decide_eq_true hw⟩
  · exact (Nat.sub_le _ _).trans_lt (by
      simpa [samplePoly, coinLength, Nat.mul_comm 2] using hi.trans_le hb)
  · simp [hj, he]

private theorem rawEncode {α : Type} [BitstringEncoding α] : PolyRaw (@bitEncode α _) :=
  ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩

private theorem rawCoinLength (c : ℕ) : PolyRaw (coinLength c) := by
  have hsize (n : ℕ) : (n + 1).size = Nat.log2 (n + 1) + 1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
      (Nat.lt_size.mpr (Nat.log2_self_le (by omega)))
  exact (PolyRaw.natMul (PolyRaw.const c) (((PolyRaw.length.comp PolyRaw.succ).comp rawEncode).comp
    PolyRaw.length)).congr fun x => by simp [coinLength, hsize]

private theorem rawSample (c : ℕ) : PolyRaw (sample c) := by
  have hr := (PolyRaw.of_bits (polyReplicate (samplePoly c))).comp (PolyRaw.rangeLength (α := Bool))
  have hi : PolyRaw (fun x : Bits => List.range ((samplePoly c).eval x.length)) :=
    hr.congr fun x => by simp
  have hb :=
    (PolyRaw.of_bits BinaryNatArith.isPolyTime_reverse).comp (PolyRaw.of_bits FrameLoop.polyTail)
  apply rawFilter (PolyRaw.listMap (f := fun (_ : Bits) (i : ℕ) =>
    (bitEncode (i + 1)).reverse.tail) hi (((PolyRaw.snd.comp PolyRaw.succ).comp rawEncode).comp hb))
  exact rawEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.fst.comp (rawCoinLength c))

private def HasReader (α : Type) [BitstringEncoding α] : Prop :=
  ∃ D : Bits → α, PolyRaw D ∧ ∀ a, D (bitEncode a) = a

private theorem readerBits : HasReader Bits :=
  ⟨StreamScan.unframeBits, PolyRaw.of_bits (StreamScan.polyBlocks [] (fun b => [b]) (fun _ => [])),
    StreamScan.unframeBits_encode⟩

private theorem readerPair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (ha : HasReader α) (hb : HasReader β) : HasReader (α × β) := by
  obtain ⟨A, hA, eA⟩ := ha
  obtain ⟨B, hB, eB⟩ := hb
  exact ⟨_, ((PolyRaw.of_bits FrameLoop.polyFirstFrame).comp hA).pair
    ((PolyRaw.of_bits FrameLoop.polyAfterFrame).comp hB), fun p => by
      simp [PolyRaw.encode_prod, eA, eB]⟩

private theorem rawRead {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {f : α → β}
    (ha : HasReader α) (hf : IsPolyTime f) : PolyRaw f := by
  obtain ⟨D, hD, he⟩ := ha
  exact PolyRaw.of_decoder hD.isPolyTime he hf

private theorem rawHead {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {d : α → β} (hl :
    PolyRaw l) (hd : PolyRaw d) : PolyRaw (fun x => (l x).headD (d x)) := by
  obtain ⟨F, hf, he⟩ := hl.append (PolyRaw.singleton hd)
  refine ⟨_, hf.comp FrameLoop.polyFirstFrame, fun x => ?_⟩
  change FrameLoop.firstFrame (F (bitEncode x)) = _
  rw [he]
  change FrameLoop.firstFrame (bitEncode (l x ++ [d x])) = bitEncode ((l x).headD (d x))
  cases l x <;> simp only [List.nil_append, List.headD_nil, List.cons_append, List.headD_cons,
    PolyRaw.encode_cons, FrameLoop.firstFrame_delimit]

private theorem rawAnswers {α : Type} [BitstringEncoding α] {qs : α → List ℕ} {a b : α → Bool}
    (hq : PolyRaw qs) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => [a x, b x].take (qs x).length) := by
  have hl := hq.comp PolyRaw.length
  have h := PolyRaw.ite (rawEq hl (PolyRaw.const 0)) PolyRaw.nil <|
    PolyRaw.ite (rawEq hl
      (PolyRaw.const 1)) (PolyRaw.singleton ha) (PolyRaw.cons ha (PolyRaw.singleton hb))
  apply h.congr
  intro x
  cases (qs x).length with
  | zero => rfl
  | succ n => cases n <;> simp

private theorem rawRows {Q : Bits × Bits → List ℕ} {V : Bits × Bits × Bits → Bool}
    (hQ : IsPolyTime Q) (hV : IsPolyTime V) : PolyRaw (fun p : Bits × Bits =>
      row (Q p) (fun a => V (p.1, p.2, a))) := by
  have hq := rawRead (readerPair readerBits readerBits) hQ
  have hv := rawRead (readerPair readerBits (readerPair readerBits readerBits)) hV
  have hu := rawHead hq (PolyRaw.const 0)
  have hw := rawHead ((hq.pair (PolyRaw.const 1)).comp PolyRaw.dropTakeOne) hu
  have hw' : PolyRaw (fun p => (Q p).getD 1 ((Q p).headD 0)) := hw.congr fun p => by
    cases Q p with
    | nil => rfl
    | cons u l => cases l <;> rfl
  apply hu.pair (hw'.pair ?_)
  let D := (Bits × Bits) × Bool × Bool
  have ha : PolyRaw (fun p : D => p.2.1) := rawFst PolyRaw.snd
  have hb : PolyRaw (fun p : D => p.2.2) := rawSnd PolyRaw.snd
  have ht := rawAnswers (PolyRaw.fst.comp hq) ha hb
  have hp := ((rawFst (PolyRaw.fst (β := Bool × Bool))).pair ((rawSnd PolyRaw.fst).pair ht)).comp hv
  exact PolyRaw.listMap (f := fun (_ : Bits × Bits) ab => (ab.1.toNat, ab.2.toNat))
    (rawFilter (p := fun p ab => V (p.1, p.2, [ab.1, ab.2].take (Q p).length))
      (PolyRaw.const choices) hp)
    ((rawToNat ha).pair (rawToNat hb))

private theorem pcp_subset : constant_gap_two_query_pcp ⊆ P := by
  rintro L ⟨δ, hδ, c, Q, V, hQ, hV, hlen, hcv⟩
  let F (x : Bits) : CNF := (sample c x).flatMap fun r =>
    clauses (row (Q (x, r)) (fun a => V (x, r, a)))
  have hF : PolyRaw F := PolyRaw.listFlatMap (f := fun x r =>
    clauses (row (Q (x, r)) (fun a => V (x, r, a))))
    (rawSample c) ((rawRows hQ hV).comp rawClauses)
  have width (x : Bits) : IsTwoCNF (F x) := by
    intro C hC
    obtain ⟨r, _, h⟩ := List.mem_flatMap.mp hC
    exact clauses_width _ C h
  have hspec (x : Bits) (s : ℕ → Bool) : (F x).Satisfies s ↔
      ∀ r : Fin (coinLength c x) → Bool,
        V (x, List.ofFn r, (Q (x, List.ofFn r)).map s) = true := by
    constructor
    · intro h r
      have hr := (sample_spec c x (List.ofFn r)).2 List.length_ofFn
      apply (row_spec s _ (fun a => V (x, List.ofFn r, a)) (hlen x (List.ofFn r))).1
      exact (clauses_spec _ s).1 (fun C hc => h C (List.mem_flatMap.mpr ⟨_, hr, hc⟩))
    · intro h C hC
      obtain ⟨w, hw, hm⟩ := List.mem_flatMap.mp hC
      apply (clauses_spec _ s).2 _ C hm
      apply (row_spec s _ _ (hlen x w)).2
      have hl := (sample_spec c x w).1 hw
      have eqw : List.ofFn (fun i : Fin (coinLength c x) => w.get (i.cast hl.symm)) = w := by
        apply List.ext_get <;> simp [hl]
      simpa only [eqw] using h (fun i => w.get (i.cast hl.symm))
  have eqL : (fun x => decide2SAT (F x)) = L := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decide2SAT_eq_true_iff (width x), cnfSat_iff_exists_satisfies]
    constructor
    · rintro ⟨s, hs⟩
      by_contra hn
      have hf : L x = false := by simpa using hn
      exact not_every_coin hδ ((hcv x).2 hf s) ((hspec x s).1 hs)
    · intro hy
      obtain ⟨s, hs⟩ := (hcv x).1 hy
      exact ⟨s, (hspec x s).2 hs⟩
  exact eqL ▸ (hF.comp rawSolver).isPolyTime

open _root_.Turing

private theorem monomialBound (p : Polynomial ℕ) : ∃ d a, ∀ n, 0 < n → p.eval n ≤ a * n ^ d := by
  induction p using Polynomial.induction_on' with
  | monomial d a => exact ⟨d, a, fun n _ => (Polynomial.eval_monomial ..).le⟩
  | add p q hp hq =>
    obtain ⟨i, a, ha⟩ := hp
    obtain ⟨j, b, hb⟩ := hq
    refine ⟨max i j, a + b, fun n hn => ?_⟩
    rw [Polynomial.eval_add, Nat.add_mul]
    exact Nat.add_le_add
      ((ha _ hn).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right hn (le_max_left i j))))
      ((hb _ hn).trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hn (le_max_right i j))))

private theorem tapeLanguage {f : List Bool → Bool} (hf : ComplexityTheory.IsPolyTime f) :
    {w | f w = true} ∈ Cslib.Turing.MultiTapeTM.Classes.P := by
  classical
  obtain ⟨mf⟩ := hf
  let m := TM2Composition.compComputable Cslib.Complexity.DenseSAT.EncodeBits.computable mf
  have hne : m.tm.k₁ ≠ m.tm.k₀ := by intro h; cases h
  obtain ⟨k, N, A, T, H⟩ := Cslib.Turing.MultiTapeTM.BinaryStackCompiler.compileBitDecider
    (f := f) m hne
  let p : Polynomial ℕ := Polynomial.C A * m.time + 2 * (Polynomial.X + 1) + 4
  obtain ⟨d, a, h⟩ := monomialBound p
  have bound (n : ℕ) : A * m.time.eval n + 2 * (n + 1) + 4 ≤ a * n ^ d + p.eval 0 := by
    have hp : p.eval n = A * m.time.eval n + 2 * (n + 1) + 4 := by simp [p]
    rw [← hp]
    cases n with
    | zero => omega
    | succ n => exact (h _ (by omega)).trans (Nat.le_add_right _ _)
  have ht : Cslib.Turing.MultiTapeTM.TimeBoundedBy T (fun n => a * n ^ d + p.eval 0) :=
    fun w => ((H w).2).mono (bound _)
  refine Set.mem_iUnion.mpr ⟨d, Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mpr
    ⟨a, p.eval 0, k, Fin N, inferInstance, T, ?_, ht, _, ht.spaceBoundedBy⟩⟩
  intro w
  have he : MultiTapeTM.indicator {x | f x = true} w = f w := by
    cases h : f w <;> simp [MultiTapeTM.indicator, h]
  rw [he]
  exact (H w).1

open Classical in
/-- **Boolean gap-2CSP is decidable in polynomial time.** One language `S` in deterministic
multi-tape polynomial time decides exact satisfiability of Boolean binary constraint graphs
and separates every promise with satisfiable yes-instances and unsatisfiable no-instances.
Thus every positive real threshold function gives a promise in `PromiseP`, with the same
separator, without any computability assumption on the threshold or promise sets.

Malformed bitstrings and malformed or non-Boolean instances are rejected. Constraints and
allowed-pair tables retain their list representation, including multiplicities and repeated
endpoints. Empty constraint lists have value one. Polynomial time is measured in encoded
bitstring length, with binary natural-number encoding, rather than the declared vertex count.

For the complexity-theoretic consequence, if all languages in `NP` have constant-gap,
logarithmic-randomness, Boolean PCPs with at most two queries and perfect completeness, then
`P = NP`. These classes use the canonical multi-stack model; polynomial-time computability
of the characteristic function of `S` is stated explicitly alongside multi-tape membership.

Source: O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge
University Press, 2008. -/
public theorem boolean_gap_two_csp_mem_promise_p :
    ∃ S : Set (List Bool),
      S ∈ Cslib.Turing.MultiTapeTM.Classes.P ∧
      IsPolyTime (fun w : List Bool => if w ∈ S then true else false) ∧
      (∀ w : List Bool, w ∈ S ↔ ∃ I : CSPInstance,
        bitDecode w = some I ∧ I ∈ satisfiable_instances) ∧
      (∀ yes no : Set CSPInstance,
        (∀ I ∈ yes, I ∈ satisfiable_instances) →
        (∀ I ∈ no, boolean_instance I ∧ ¬ ∃ assign, cspVal I assign = 1) →
        separates S yes no ∧ PromiseP yes no) ∧
      (∀ τ : ℕ → ℝ, (∀ n, 0 < τ n) →
        separates S satisfiable_instances (gap_no_instances τ) ∧
          PromiseP satisfiable_instances (gap_no_instances τ)) ∧
      (NP ⊆ constant_gap_two_query_pcp → P = NP) := by
  classical
  have hMT : language ∈ Cslib.Turing.MultiTapeTM.Classes.P := tapeLanguage polyCheckBits
  have hp : IsPolyTime (fun w : List Bool => if w ∈ language then true else false) := by
    convert polyCheckBits using 1
    funext w
    cases h : checkBits w <;> simp [language, h]
  have general (yes no : Set CSPInstance) (hy : yes ⊆ satisfiable_instances)
      (hn : ∀ I ∈ no, boolean_instance I ∧ ¬ ∃ a, cspVal I a = 1) :
      separates language yes no ∧ PromiseP yes no := by
    obtain ⟨hs, hd⟩ := separator yes no hy hn
    exact ⟨hs, hd, language, hMT, hs⟩
  exact ⟨language, hMT, hp, checkBits_spec, fun y n hy hn => general y n (fun {i} => hy i) hn,
    fun τ hτ => general _ _ Set.Subset.rfl (gap_negative τ hτ),
    fun h => Set.Subset.antisymm Cslib.Complexity.P_subset_NP (h.trans pcp_subset)⟩

end MetaMathlibExt.Complexity.BooleanGapTwoCSP
