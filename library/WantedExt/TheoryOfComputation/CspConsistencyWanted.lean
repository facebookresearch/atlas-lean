/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Data.Set.Function

/-! # Cycle-consistent, linked and irreducible CSP instances -/

@[expose] public section

namespace MetaMathlibExt.Complexity.CSP.Consistency

/-- An ordered scope of variable names and an explicitly listed relation. -/
abbrev Constraint := List ℕ × List (List ℕ)

/-- Variable names, domains indexed by variable name, and constraints. -/
abbrev Instance := List ℕ × List (List ℕ) × List Constraint

/-- The domain of a variable. -/
def domain (I : Instance) (x : ℕ) : List ℕ := I.2.1.getD x []

/-- Finite instances whose scopes and relation tuples respect the specified domains.
Empty domains and empty scopes are allowed at this representation level. -/
def WellFormed (I : Instance) : Prop :=
  I.1.Nodup ∧ (∀ x ∈ I.1, x < I.2.1.length) ∧
    ∀ C ∈ I.2.2, (∀ x ∈ C.1, x ∈ I.1) ∧
      ∀ t ∈ C.2, t.length = C.1.length ∧
        ∀ j, j < C.1.length → t.getD j 0 ∈ domain I (C.1.getD j 0)

/-- Every variable has at least one permitted value. -/
def NonemptyDomains (I : Instance) : Prop := ∀ x ∈ I.1, ∃ a, a ∈ domain I x

/-- Satisfaction of the whole relation on its ordered scope. -/
def Satisfies (C : Constraint) (f : ℕ → ℕ) : Prop := C.1.map f ∈ C.2

/-- A satisfying assignment on a constraint's entire scope, within its domains. -/
def LocalSolution (I : Instance) (C : Constraint) (f : ℕ → ℕ) : Prop :=
  (∀ x ∈ C.1, f x ∈ domain I x) ∧ Satisfies C f

/-- A full solution respects all variable domains and all constraints. -/
def Solution (I : Instance) (f : ℕ → ℕ) : Prop :=
  (∀ x ∈ I.1, f x ∈ domain I x) ∧ ∀ C ∈ I.2.2, Satisfies C f

/-- A variable occurring in at least one constraint scope. -/
def Occurs (I : Instance) (x : ℕ) : Prop := ∃ C ∈ I.2.2, x ∈ C.1

/-- Each value in each scope domain extends to a satisfying tuple of the constraint. -/
def SubdirectConstraint (I : Instance) (C : Constraint) : Prop :=
  ∀ x ∈ C.1, Set.SurjOn (fun f : ℕ → ℕ => f x)
    {f | LocalSolution I C f} {a | a ∈ domain I x}

/-- Binary projection, witnessed by one assignment satisfying the whole constraint. -/
def BinaryProjection (I : Instance) (C : Constraint) (x y a b : ℕ) : Prop :=
  x ∈ C.1 ∧ y ∈ C.1 ∧
    ∃ f : ℕ → ℕ, LocalSolution I C f ∧ f x = a ∧ f y = b

/-- A particular alternating sequence, including paths with no constraints. -/
structure Path where
  /-- Number of constraint occurrences. -/
  length : ℕ
  /-- Variables at each occurrence, including both endpoints. -/
  vertex : Fin (length + 1) → ℕ
  /-- The intervening constraints, with repetitions permitted. -/
  edge : Fin length → Constraint

/-- All path vertices are variables, and consecutive vertices lie in the intervening scope. -/
def IsPath (I : Instance) (p : Path) : Prop :=
  (∀ j, p.vertex j ∈ I.1) ∧
    ∀ j, p.edge j ∈ I.2.2 ∧ p.vertex j.castSucc ∈ (p.edge j).1 ∧
      p.vertex j.succ ∈ (p.edge j).1

/-- Values `v_j` in the domains of the path's variables with `v_0 = a` and `v_last = b`, where each
consecutive pair `(v_j, v_{j+1})` lies in the binary projection of the intervening constraint (one
local solution of it takes those two values). -/
def Connects (I : Instance) (p : Path) (a b : ℕ) : Prop :=
  ∃ v : Fin (p.length + 1) → ℕ,
    (∀ j, v j ∈ domain I (p.vertex j)) ∧ v 0 = a ∧ v (Fin.last p.length) = b ∧
      ∀ j, BinaryProjection I (p.edge j) (p.vertex j.castSucc) (p.vertex j.succ)
        (v j.castSucc) (v j.succ)

/-- Subdirect constraints and self-connection along every specified closed path. -/
def CycleConsistent (I : Instance) : Prop :=
  (∀ C ∈ I.2.2, SubdirectConstraint I C) ∧
    ∀ x ∈ I.1, ∀ a ∈ domain I x, ∀ p : Path, IsPath I p →
      p.vertex 0 = x → p.vertex (Fin.last p.length) = x → Connects I p a a

/-- Each pair of values at a constraint-occurring variable connects along some closed path. -/
def Linked (I : Instance) : Prop :=
  ∀ x ∈ I.1, Occurs I x → ∀ a ∈ domain I x, ∀ b ∈ domain I x,
    ∃ p : Path, IsPath I p ∧ p.vertex 0 = x ∧ p.vertex (Fin.last p.length) = x ∧
      Connects I p a b

/-- A disjoint bipartition with an occurring variable on each side and no crossing constraint. -/
def Fragmented (I : Instance) : Prop :=
  ∃ L R : Set ℕ, Disjoint L R ∧ L ∪ R = {x | x ∈ I.1} ∧
    (∃ x ∈ L, Occurs I x) ∧ (∃ x ∈ R, Occurs I x) ∧
      ∀ C ∈ I.2.2, (∀ x ∈ C.1, x ∈ L) ∨ (∀ x ∈ C.1, x ∈ R)

/-- Every value at every variable extends to a full solution. -/
def SubdirectSolutions (I : Instance) : Prop :=
  ∀ x ∈ I.1, Set.SurjOn (fun f : ℕ → ℕ => f x)
    {f | Solution I f} {a | a ∈ domain I x}

/-- Projection onto a sub-scope, using an extension satisfying the whole original constraint. -/
def ProjectionOf (I : Instance) (D C : Constraint) : Prop :=
  D.1.Nodup ∧ (∀ x ∈ D.1, x ∈ C.1) ∧
    ∀ f : ℕ → ℕ, Satisfies D f ↔
      ∃ g : ℕ → ℕ, LocalSolution I C g ∧ ∀ x ∈ D.1, g x = f x

/-- Any finite selection of projections on any subset of the variables, with unchanged domains. -/
def ProjectedSubinstance (I J : Instance) : Prop :=
  WellFormed J ∧ (∀ x ∈ J.1, x ∈ I.1) ∧
    (∀ x ∈ J.1, domain J x = domain I x) ∧
      ∀ D ∈ J.2.2, ∃ C ∈ I.2.2, ProjectionOf I D C

/-- Every projected subinstance is fragmented, linked, or has a subdirect solution set. -/
def Irreducible (I : Instance) : Prop :=
  ∀ J : Instance, ProjectedSubinstance I J →
    Fragmented J ∨ Linked J ∨ SubdirectSolutions J

/-- The weaker scope is contained in the stronger one; every assignment within the domains that
satisfies the stronger constraint satisfies the weaker one; and some such assignment satisfies the
weaker but not the stronger. -/
def StrictlyWeaker (I : Instance) (weak strong : Constraint) : Prop :=
  (∀ x ∈ weak.1, x ∈ strong.1) ∧
    (∀ f : ℕ → ℕ, (∀ x ∈ strong.1, f x ∈ domain I x) →
      Satisfies strong f → Satisfies weak f) ∧
    ∃ f : ℕ → ℕ, (∀ x ∈ strong.1, f x ∈ domain I x) ∧
      Satisfies weak f ∧ ¬ Satisfies strong f

/-- Restrict a relation to a new list of variable domains. -/
def restrictConstraint (domains : List (List ℕ)) (C : Constraint) : Constraint :=
  (C.1, C.2.filter fun t => (List.range C.1.length).all fun j =>
    (domains.getD (C.1.getD j 0) []).contains (t.getD j 0))

/-- Instances over the finite template, with nonempty domains. -/
def InstanceOver (A : FinRelStruct) (I : Instance) : Prop :=
  WellFormed I ∧ NonemptyDomains I ∧
    (∀ x ∈ I.1, ∀ a ∈ domain I x, a < A.2.1) ∧
    ∀ C ∈ I.2.2, ∃ s : ℕ, s < A.1.length ∧ C.1.length = A.1.getD s 0 ∧
      C = restrictConstraint I.2.1 (C.1, A.2.2.getD s [])

/-- Domain shrinking leaves variables and scopes unchanged and restricts the original relations. -/
def DomainReduction (I J : Instance) : Prop :=
  J.1 = I.1 ∧ J.2.1.length = I.2.1.length ∧
    (∀ x ∈ I.1, ∀ a ∈ domain J x, a ∈ domain I x) ∧
      J.2.2 = I.2.2.map (restrictConstraint J.2.1)

/-- An idempotent operation on the template whose single-exception values are position independent.
Its arity is required to be at least three in the primary statement. -/
def WeakNearUnanimity (A : FinRelStruct) (m : ℕ) (w : (Fin m → ℕ) → ℕ) : Prop :=
  (∀ v : Fin m → ℕ, (∀ k, v k < A.2.1) → w v < A.2.1) ∧
    (∀ a, a < A.2.1 → w (fun _ => a) = a) ∧
      ∀ a, a < A.2.1 → ∀ b, b < A.2.1 → ∀ i j : Fin m,
        w (fun k => if k = i then b else a) = w (fun k => if k = j then b else a)

/-- The operation preserves every template relation when applied coordinatewise. -/
def Polymorphism (A : FinRelStruct) (m : ℕ) (w : (Fin m → ℕ) → ℕ) : Prop :=
  ∀ s, s < A.1.length → ∀ ts : Fin m → List ℕ,
    (∀ k, ts k ∈ A.2.2.getD s []) →
      (List.ofFn fun j : Fin (A.1.getD s 0) => w (fun k => (ts k).getD j.val 0)) ∈
        A.2.2.getD s []

/-- The domains are subuniverses of the common WNU algebra. -/
def ClosedDomains (I : Instance) (m : ℕ) (w : (Fin m → ℕ) → ℕ) : Prop :=
  ∀ x ∈ I.1, ∀ v : Fin m → ℕ, (∀ k, v k ∈ domain I x) → w v ∈ domain I x

/-- **Polynomial-time enforcement of cycle-consistency and irreducibility.**
This is the wanted formulation of Zhuk's preprocessing claim.

Fix a finite relational template with nonempty carrier and relations of positive arity.
Fix an idempotent weak near-unanimity operation of arity at least three on the carrier
that preserves every template relation. The target is a polynomial-time map taking an
instance to a Boolean flag and an output instance, with the following guarantees.

The input must be a well-formed instance over the template. Its variable list has no
repetitions, every variable has a listed domain, and every constraint scope uses only
listed variables. Each listed tuple has the length of its scope and takes its values
in the corresponding domains. Each variable's domain is a nonempty subset of the
carrier, closed under the fixed operation. For each input constraint, its tuple list
must equal the result of filtering the tuple list of some template relation of the
same arity as its scope by the corresponding input domains.

If the flag is `true`, the input has no solution. If the flag is `false`, even on an
unsatisfiable input, the output must be well formed with nonempty variable domains.
It keeps the variable list and the number of listed domains and replaces each variable's
domain by a subset. Its constraint list must equal the list obtained by taking the input
constraints in order, keeping each scope and filtering its tuple list by the new domains.
The output in this case must be cycle-consistent and irreducible and have exactly the
same full solutions as the input. In the irreducibility condition, each projected scope
lists each chosen variable once.

Both filters keep exactly the tuples whose entries lie in the domains of the respective
scope variables. Equality is ordered list equality: filtering preserves the order and
multiplicity of the surviving tuples.

Time is measured using the canonical binary encodings of natural numbers, lists,
pairs and Booleans.

Sources:
- [D. Zhuk, *A Proof of the CSP Dichotomy Conjecture* (arXiv:1704.01914v11, 2020,
  §3, §§3.1, 3.6, 4.1, 4.4 and 5.2, Lemmas 5.2–5.4 and Corollary 5.2.1)][zhuk2020csparxiv].
- [D. Zhuk, *A Proof of the CSP Dichotomy Conjecture* (Journal of the ACM 67(5),
  2020)][zhuk2020cspjacm] (not read; unverified).
- [D. Zhuk, *A Proof of CSP Dichotomy Conjecture* (FOCS 2017, pp. 331–342)][zhuk2017cspfocs]
  (not read; unverified). -/
public theorem_wanted zhuk_consistency_preprocessing (A : FinRelStruct)
    (hA : TemplateWellFormed A) (m : ℕ) (hm : 3 ≤ m) (w : (Fin m → ℕ) → ℕ)
    (hwnu : WeakNearUnanimity A m w) (hpoly : Polymorphism A m w) :
    ∃ preprocess : Instance → Bool × Instance,
      Cslib.Complexity.IsPolyTime preprocess ∧
        ∀ I : Instance, InstanceOver A I → ClosedDomains I m w →
          let result := preprocess I
          (result.1 = true → ¬ ∃ f : ℕ → ℕ, Solution I f) ∧
            (result.1 = false → WellFormed result.2 ∧ NonemptyDomains result.2 ∧
              DomainReduction I result.2 ∧ CycleConsistent result.2 ∧ Irreducible result.2 ∧
                ∀ f : ℕ → ℕ, Solution result.2 f ↔ Solution I f)

end MetaMathlibExt.Complexity.CSP.Consistency
