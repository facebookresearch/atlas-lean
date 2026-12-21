/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.ModelTheory.Semantics

/-!
# Henkin quantifiers

A Henkin prefix quantifies over finitely many universal and existential variables, with a
specified set of universal arguments for each existential witness. We index the two lists
separately and take the witness functions before ranging over the universal assignment.

`Formula` extends Mathlib's bounded first-order formulas by a chosen family of these prefixes.
It allows a Henkin quantifier to occur under ordinary quantifiers and under another Henkin
quantifier. It also defines validity and what it means to decide it under a given encoding.

## References

* K. Zdanowski, *One Henkin quantifier in the empty vocabulary suffices for undecidability*,
  Fundamenta Informaticae 164 (2019), 375–386.
  [arXiv:1612.07154v1](https://arxiv.org/abs/1612.07154v1), Section 2, pp. 2–4
  (prefixes, their semantics and the $H$ and $E$ families).
-/

@[expose] public section

set_option autoImplicit false

universe u v w z

namespace Cslib.Logic.Henkin

open FirstOrder Computability

/-- **Henkin prefix.** The universal variables are indexed by `Fin n`, the existential
variables by `Fin k`, and `dependsOn i j` says that witness `j` can use universal variable `i`. -/
structure Prefix (n k : ℕ) where
  /-- The dependency relation, with the universal index first. -/
  dependsOn : Fin n → Fin k → Prop

namespace Prefix

variable {n k : ℕ} {M : Type w}

/-- **Henkin quantifier semantics.** Choose one function for each existential variable, with
arguments only from its permitted universal coordinates. The resulting assignment must satisfy
the matrix for every assignment to the universal variables. -/
def Realize (q : Prefix n k) (matrix : (Fin n → M) → (Fin k → M) → Prop) : Prop :=
  ∃ witnesses : (j : Fin k) → ({i : Fin n // q.dependsOn i j} → M) → M,
    ∀ xs : Fin n → M, matrix xs (fun j ↦ witnesses j (fun i ↦ xs i.val))

/-- A matrix realized with fewer allowed dependencies is realized with more: the new witnesses
ignore their extra arguments. -/
theorem realize_of_subrelation {q r : Prefix n k}
    (h : ∀ i j, q.dependsOn i j → r.dependsOn i j)
    {matrix : (Fin n → M) → (Fin k → M) → Prop} (hq : q.Realize matrix) : r.Realize matrix := by
  obtain ⟨witnesses, hw⟩ := hq
  refine ⟨fun j xs ↦ witnesses j (fun i ↦ xs ⟨i.val, h i.val j i.property⟩), ?_⟩
  exact hw

/-- The prefix in which existential variables may use none of the universal variables. -/
def independent (n k : ℕ) : Prefix n k := ⟨fun _ _ ↦ False⟩

/-- With no dependencies, a single existential assignment must work for every universal
assignment. -/
theorem realize_independent_iff {matrix : (Fin n → M) → (Fin k → M) → Prop} :
    (independent n k).Realize matrix ↔ ∃ ys : Fin k → M, ∀ xs : Fin n → M, matrix xs ys := by
  constructor
  · rintro ⟨witnesses, hw⟩
    refine ⟨fun j ↦ witnesses j (fun i ↦ False.elim i.property), fun xs ↦ ?_⟩
    have he : (fun j ↦ witnesses j (fun i ↦ xs i.val)) =
        (fun j ↦ witnesses j (fun i ↦ False.elim i.property)) := by
      funext j
      apply congrArg (witnesses j)
      funext i
      exact False.elim i.property
    exact he ▸ hw xs
  · rintro ⟨ys, h⟩
    exact ⟨fun j _ ↦ ys j, h⟩

/-- The prefix `Hₙ`: existential variable `j` depends only on universal variable `j`. -/
def H (n : ℕ) : Prefix n n := ⟨fun i j ↦ i = j⟩

/-- The prefix `Eₙ`: the first `n` existential variables depend only on the first universal
variable, and the next `n` depend only on the second. -/
def E (n : ℕ) : Prefix 2 (n + n) :=
  ⟨fun i j ↦ i.val = if j.val < n then 0 else 1⟩

end Prefix

/-- A Henkin prefix with both of its variable counts supplied. -/
abbrev Quantifier := Σ n : ℕ, Σ k : ℕ, Prefix n k

/-- The family `Hω`, containing `Hₙ` for every `n ≥ 2`. -/
def Hω : Set Quantifier := {q | ∃ n : ℕ, 2 ≤ n ∧ q = ⟨n, n, Prefix.H n⟩}

/-- The family `Eω`, containing `Eₙ` for every `n ≥ 2`. -/
def Eω : Set Quantifier := {q | ∃ n : ℕ, 2 ≤ n ∧ q = ⟨2, n + n, Prefix.E n⟩}

/-- Bounded formulas over `L` with the permitted Henkin quantifiers. The branch body has the
outer bound variables followed by the new universal variables and then the new existential ones. -/
inductive Formula (L : Language.{u, v}) (allowed : Set Quantifier) (α : Type w) :
    ℕ → Type (max u v w)
  | ordinary {n : ℕ} : L.BoundedFormula α n → Formula L allowed α n
  | falsum {n : ℕ} : Formula L allowed α n
  | imp {n : ℕ} : Formula L allowed α n → Formula L allowed α n → Formula L allowed α n
  | all {n : ℕ} : Formula L allowed α (n + 1) → Formula L allowed α n
  | branch {n a b : ℕ} (q : Prefix a b) :
      (⟨a, b, q⟩ : Quantifier) ∈ allowed → Formula L allowed α (n + a + b) →
        Formula L allowed α n

/-- The truth of a formula in a first-order structure under its free and bound assignments.
A nested prefix realizes its body by appending the two new assignments to the outer one. -/
def Formula.Realize {L : Language.{u, v}} {allowed : Set Quantifier} {α : Type w}
    {M : Type z} [L.Structure M] (free : α → M) :
    ∀ {n : ℕ}, Formula L allowed α n → (Fin n → M) → Prop
  | _, .ordinary φ, xs => φ.Realize free xs
  | _, .falsum, _ => False
  | _, .imp φ ψ, xs => Realize free φ xs → Realize free ψ xs
  | _, .all φ, xs => ∀ x : M, Realize free φ (Fin.snoc xs x)
  | _, .branch q _ φ, xs => q.Realize (fun ys zs ↦
      Realize free φ (Fin.append (Fin.append xs ys) zs))

/-- A sentence of the extended language has no free or outer bound variables. -/
abbrev Sentence (L : Language.{u, v}) (allowed : Set Quantifier) := Formula L allowed Empty 0

/-- A sentence is valid if it is true in every nonempty structure in the chosen model universe. -/
def Sentence.Valid.{u₁, v₁, z₁} {L : Language.{u₁, v₁}} {allowed : Set Quantifier}
    (φ : Sentence L allowed) : Prop :=
  ∀ (M : Type z₁) [L.Structure M], Nonempty M →
    φ.Realize (Empty.elim : Empty → M) Fin.elim0

/-- Decidability of validity for the extended language, with respect to a given primitive
recursive encoding of its sentences and a chosen model universe. -/
def HasDecidableValidity.{u₁, v₁, z₁} (L : Language.{u₁, v₁}) (allowed : Set Quantifier)
    [Primcodable (Sentence L allowed)] : Prop :=
  Cslib.Decidability.TM2Decidable (Sentence.Valid.{u₁, v₁, z₁} (L := L) (allowed := allowed))

end Cslib.Logic.Henkin
