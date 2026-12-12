/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.ZeroBasedPermutationCheck
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationPatternEligibility
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Complete pattern leaf adapter

Check the canonical row before treating it as a permutation, then run the eligibility
machine on the same stored bits. The proof recovers the mathematical permutation only
on the valid branch; no permutation representation is constructed by an uncharged step.
-/

namespace Cslib.Complexity.CompletePatternLeaf

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open PermutationOrbitMinimum (table unary)
open PermutationPatternShape.Wiring

/- The complete row is exactly the image table of some eligible permutation. -/
def IsEligible {k : ℕ} (xs : List (Fin k)) (block : Bool) (rad : ℕ) : Prop :=
  ∃ a : Equiv.Perm (Fin k), List.ofFn a = xs ∧ PermutationPatternEligibility.eligible block a rad

/- Declarative verdict; the actual program below uses the checked component calls. -/
noncomputable def verdict {k : ℕ} (xs : List (Fin k)) (block : Bool) (rad : ℕ) : Bool :=
  open scoped Classical in decide (IsEligible xs block rad)

/- When the row is already known to be a table, its unique permutation gives the verdict. -/
theorem verdict_table {k : ℕ} (xs : List (Fin k)) (a : Equiv.Perm (Fin k))
    (h : List.ofFn a = xs) (block : Bool) (rad : ℕ) :
    verdict xs block rad = PermutationPatternEligibility.eligible block a rad := by
  apply Bool.eq_iff_iff.mpr
  rw [show verdict xs block rad = true ↔ IsEligible xs block rad by simp [verdict]]
  unfold IsEligible
  constructor
  · rintro ⟨b, hb, he⟩
    have hEq : b = a := Equiv.ext fun i => congrFun (List.ofFn_inj.mp (hb.trans h.symm)) i
    exact hEq ▸ he
  · intro he
    exact ⟨a, h, he⟩

/- Invalid complete rows cannot witness an eligible pattern. -/
theorem verdict_invalid {k : ℕ} (xs : List (Fin k)) (h : ¬ xs.Perm (List.finRange k))
    (block : Bool) (rad : ℕ) : verdict xs block rad = false := by
  have hNo : ¬ IsEligible xs block rad := by
    rintro ⟨a, ha, _⟩
    exact h ((ZeroBasedPermutationCheck.perm_iff_complete xs).mpr ⟨a, ha⟩)
  simp [verdict, hNo]

/- The declared positive verdict is equivalent to the exact complete-candidate predicate. -/
theorem verdict_eq_true {k : ℕ} (xs : List (Fin k)) (block : Bool) (rad : ℕ) :
    verdict xs block rad = true ↔ IsEligible xs block rad := by
  simp [verdict]

/- Shared source, degree and radius plus private workspace for the two calls. -/
inductive K | row | degree | radius | validate (k : ZeroBasedPermutationCheck.K)
  | check (k : PermutationPatternEligibility.K)
  deriving DecidableEq, Fintype

/- Either exit halts locally and can be redirected to a caller's continuation. -/
inductive Lab | validate (l : ZeroBasedPermutationCheck.Lab)
  | check (l : PermutationPatternEligibility.Lab) | eligible | reject
  deriving DecidableEq, Fintype

/- The live return label for a Boolean verdict. -/
def exit (b : Bool) : Lab := if b then .eligible else .reject

/- Used by callers that need distinct eligible and rejected continuations. -/
theorem exit_injective : Injective exit := by
  intro b c
  cases b <;> cases c <;> simp [exit]

def valEmb : SEmb (fun _ : ZeroBasedPermutationCheck.K => Bool) (fun _ : K => Bool) :=
  let e := base K.validate (fun _ _ => K.validate.inj)
  let a := rekey e .degree .degree (by intro; simp [e, base])
  rekey a ZeroBasedPermutationCheck.source .row (apart (by intro; simp [e, base]) (by decide))

def checkEmb : SEmb (fun _ : PermutationPatternEligibility.K => Bool) (fun _ : K => Bool) :=
  let e := base K.check (fun _ _ => K.check.inj)
  let a := rekey e (.wire .row) .row (by intro; simp [e, base])
  let d := rekey a (.wire .degree) .degree (apart (by intro; simp [e, base]) (by decide))
  rekey d (.wire .radius) .radius
    (apart (apart (by intro; simp [e, base]) (by decide)) (by decide))

def valLabel : ZeroBasedPermutationCheck.Lab → Lab
  | .done true => .check (.support .copy)
  | .done false => .reject
  | l => .validate l

def checkLabel : PermutationPatternEligibility.Lab → Lab
  | .done b => exit b
  | .bad => .reject
  | l => .check l

/- Run the validator, rejecting immediately on a bad row; otherwise check eligibility. -/
def prog (block : Bool) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .validate l => mapS valEmb valLabel (ZeroBasedPermutationCheck.prog l)
  | .check l => mapS checkEmb checkLabel (PermutationPatternEligibility.prog block l)
  | .eligible | .reject => .halt

/- The caller may assign arbitrary continuations to these halting labels. -/
theorem halt_exit (block b : Bool) : prog block (exit b) = .halt := by
  cases b <;> rfl

private theorem embeds_val (b : Bool) :
    Embeds valEmb valLabel ZeroBasedPermutationCheck.prog (prog b) := by
  intro l
  cases l with
  | done b => exact .inr rfl
  | init | restore | loop | member | inc | incBack | clean => exact .inl rfl

private theorem embeds_check (b : Bool) :
    Embeds checkEmb checkLabel (PermutationPatternEligibility.prog b) (prog b) := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | support | card | count | cmp | shape | clean => exact .inl rfl

/- Only the untouched row, unary degree and unary radius are live between calls and at exit. -/
def boundary (row : List Bool) (k rad : ℕ) : K → List Bool
  | .row => row
  | .degree => unary k
  | .radius => unary rad
  | .validate _ | .check _ => []

private theorem agree_val (x : List Bool) (k rad : ℕ) :
    Agree valEmb (ZeroBasedPermutationCheck.boundary x k) (boundary x k rad) := by
  intro j
  cases j with
  | degree | clock | temp => simp [valEmb, rekey, base, boundary,
      ZeroBasedPermutationCheck.boundary, ZeroBasedPermutationCheck.st]
  | member j => cases j with
    | source | scan | copyTmp | splitTmp =>
      simp [valEmb, rekey, base, boundary, ZeroBasedPermutationCheck.boundary,
        ZeroBasedPermutationCheck.st, ClosestCanonicalMember.st]
    | order t =>
      change [] = (Cslib.Complexity.DensestKSubgraph.Internal.KeepOrder.st [] [] [] [] t).map id
      rw [List.map_id, keep_blank]

private theorem check_wire {k : ℕ} (a : Equiv.Perm (Fin k)) (rad : ℕ)
    (j : PermutationPatternEligibility.Wire) :
    PermutationPatternEligibility.boundary a rad (.wire j) =
      (match j with | .row => table a | .degree => unary k | .radius => unary rad | _ => []) := by
  cases j <;> rfl

private theorem agree_check {k : ℕ} (a : Equiv.Perm (Fin k)) (rad : ℕ) :
    Agree checkEmb (PermutationPatternEligibility.boundary a rad) (boundary (table a) k rad) := by
  intro j
  cases j with
  | wire j => cases j <;> simp [checkEmb, rekey, base, boundary, check_wire]
  | support | card | count | cmp | shape => rfl

/- Reinterpret a proven row as the canonical table without moving any bits. -/
theorem canonical_table {k : ℕ} (xs : List (Fin k)) (a : Equiv.Perm (Fin k))
    (h : List.ofFn a = xs) : bitEncode (xs.map Fin.val) = table a := by
  rw [← h]
  simp [table, List.map_ofFn, Function.comp_def]

/- Uniform polynomial bound; the eligibility term is not spent on invalid rows. -/
def time (block : Bool) (k bits rad : ℕ) : ℕ :=
  ZeroBasedPermutationCheck.time k bits k + PermutationPatternEligibility.time block k bits rad

/- Exact complete-pattern verdict. The original row and both unary parameters are
unchanged, and both subcomponents' private stacks are empty on either exit. -/
theorem run {k : ℕ} (xs : List (Fin k)) (hLen : xs.length = k) (block : Bool)
    (rad : ℕ) (v : Bool) :
    let row := bitEncode (xs.map Fin.val)
    RunLe (prog block) (time block k row.length rad)
      ⟨some (.validate .init), v, boundary row k rad⟩
      ⟨some (exit (verdict xs block rad)), false, boundary row k rad⟩ := by
  let row := bitEncode (xs.map Fin.val)
  let S := boundary row k rad
  have h₁ := ZeroBasedPermutationCheck.run_embedded (φ := valLabel) (embeds_val block)
    xs hLen v S (agree_val row k rad)
  by_cases h : xs.Perm (List.finRange k)
  · obtain ⟨a, ha⟩ := (ZeroBasedPermutationCheck.perm_iff_complete xs).mp h
    have hrow : row = table a := canonical_table xs a ha
    rw [show decide (xs.Perm (List.finRange k)) = true by simp [h]] at h₁
    have hA : Agree checkEmb (PermutationPatternEligibility.boundary a rad) S := by
      unfold S
      rw [hrow]
      exact agree_check a rad
    have h₂ := PermutationPatternEligibility.run_embedded (φ := checkLabel)
      (embeds_check block) a rad false S hA
    rw [verdict_table xs a ha block rad]
    refine (h₁.trans h₂).mono ?_
    change ZeroBasedPermutationCheck.time k row.length k +
      PermutationPatternEligibility.time block k (table a).length rad ≤ time block k row.length rad
    rw [← hrow]
    exact le_rfl
  · rw [show decide (xs.Perm (List.finRange k)) = false by simp [h]] at h₁
    rw [verdict_invalid xs h block rad]
    exact h₁.mono (Nat.le_add_right _ _)

/- A larger machine may redirect either exit, with all its stacks intact. -/
theorem run_embedded {J A : Type} [DecidableEq J]
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → A}
    {M : A → TM2.Stmt (fun _ : J => Bool) A Bool} {block : Bool} (hm : Embeds E φ (prog block) M)
    {k : ℕ} (xs : List (Fin k)) (hLen : xs.length = k) (rad : ℕ) (v : Bool)
    (S : J → List Bool) (hS : Agree E (boundary (bitEncode (xs.map Fin.val)) k rad) S) :
    RunLe M (time block k (bitEncode (xs.map Fin.val)).length rad)
      ⟨some (φ (.validate .init)), v, S⟩
      ⟨some (φ (exit (verdict xs block rad))), false, S⟩ :=
  ClosestValidityTools.embed_to hm (run xs hLen block rad v) hS hS (fun _ _ => rfl)

end Cslib.Complexity.CompletePatternLeaf
