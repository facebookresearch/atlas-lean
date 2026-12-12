/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.EqualityAtoms
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Order.Hom.Basic

/-!
# Relational structures, automorphisms, and quantifier-free register guards

This module defines relational structures (`RelStructure`), their automorphism groups (`RelAut`),
oligomorphicity (`Oligomorphic`), and quantifier-free formulas with partial register evaluation
(`QFFormula`) as used in register automata over arbitrary relational atom domains.

## Main definitions

* `Cslib.Automata.Register.RelStructure`, `RelAut`: relational structures over an arity-indexed
  signature `Sig` and their automorphism groups, with canonical instances `eqStructure Atom`
  (equality atoms) and `orderStructure Atom` (ordered atoms).
* `Cslib.Automata.Register.Oligomorphic`: oligomorphicity of a relational structure (finitely many
  automorphism orbits on `n`-tuples for every `n`).
* `Cslib.Automata.Register.QFFormula`: quantifier-free `Sig`-formulas over register variables and
  the current input atom, with partial evaluation (`evalPartial`) that fails when any referenced
  register is undefined (`none`).

## Main results

* `oligomorphic_eqStructure`: equality atoms on any infinite domain are oligomorphic.
* `QFFormula.evalPartial_aut`: partial formula evaluation is invariant under automorphisms of `M`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 2.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal
open scoped Pointwise

/-! ### Relational structures and automorphisms -/

/-- A relational structure on carrier `Atom` over an arity-indexed relational signature `Sig`. -/
structure RelStructure (Sig : ℕ → Type*) (Atom : Type*) where
  /-- Interpretation of each `k`-ary relation symbol on `k`-tuples of atoms. -/
  interp : ∀ {k : ℕ}, Sig k → (Fin k → Atom) → Prop

/-- The empty relational signature (equality only). -/
def eqSig : ℕ → Type := fun _ => PEmpty

/-- Equality atoms `(Atom, =)` as a relational structure over the empty signature. -/
def eqStructure (Atom : Type*) : RelStructure eqSig Atom where
  interp r := PEmpty.elim r

/-- The relational signature with a single binary order symbol `≤`. -/
inductive OrderSig : ℕ → Type
  | le : OrderSig 2

/-- An ordered atom domain `(Atom, ≤)` as a relational structure over `OrderSig`. -/
def orderStructure (Atom : Type*) [LE Atom] : RelStructure OrderSig Atom where
  interp
    | .le, v => v 0 ≤ v 1

/-- An automorphism of a relational structure `M`: a bijection of `Atom` preserving and reflecting
every relation symbol of `M`. -/
@[ext]
structure RelAut {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) where
  /-- The underlying bijection on atoms. -/
  toEquiv : Equiv.Perm Atom
  /-- Preservation and reflection of all relations in the signature. -/
  map_rel_iff' : ∀ {k : ℕ} (R : Sig k) (v : Fin k → Atom),
    M.interp R (toEquiv ∘ v) ↔ M.interp R v

namespace RelAut

variable {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}

instance : Group (RelAut M) where
  one := ⟨1, fun _ _ => Iff.rfl⟩
  mul π σ := ⟨π.toEquiv * σ.toEquiv, fun R v => by
    change M.interp R (π.toEquiv ∘ (σ.toEquiv ∘ v)) ↔ M.interp R v
    rw [π.map_rel_iff', σ.map_rel_iff']⟩
  inv π := ⟨π.toEquiv⁻¹, fun R v => by
    have h := π.map_rel_iff' R (π.toEquiv.symm ∘ v)
    have hcomp : π.toEquiv ∘ (π.toEquiv.symm ∘ v) = v := by
      funext i
      exact π.toEquiv.apply_symm_apply (v i)
    rw [hcomp] at h
    exact h.symm⟩
  mul_assoc _ _ _ := RelAut.ext (mul_assoc _ _ _)
  one_mul _ := RelAut.ext (one_mul _)
  mul_one _ := RelAut.ext (mul_one _)
  inv_mul_cancel _ := RelAut.ext (inv_mul_cancel _)

@[simp]
theorem one_toEquiv : (1 : RelAut M).toEquiv = 1 := rfl

@[simp]
theorem mul_toEquiv (π σ : RelAut M) : (π * σ).toEquiv = π.toEquiv * σ.toEquiv := rfl

@[simp]
theorem inv_toEquiv (π : RelAut M) : π⁻¹.toEquiv = π.toEquiv⁻¹ := rfl

instance : MulAction (RelAut M) Atom where
  smul π a := π.toEquiv a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
theorem smul_def (π : RelAut M) (a : Atom) : π • a = π.toEquiv a := rfl

theorem map_rel_iff (π : RelAut M) {k : ℕ} (R : Sig k) (v : Fin k → Atom) :
    M.interp R (fun i => π • v i) ↔ M.interp R v :=
  π.map_rel_iff' R v

/-- For equality atoms, `RelAut (eqStructure Atom)` is canonically isomorphic to `Equiv.Perm Atom`.
-/
def eqAutEquivPerm (Atom : Type*) : RelAut (eqStructure Atom) ≃* Equiv.Perm Atom where
  toFun π := π.toEquiv
  invFun π := ⟨π, fun r => PEmpty.elim r⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- For any preorder, `RelAut (orderStructure Atom)` is canonically isomorphic to `Atom ≃o Atom`.
-/
def orderAutEquivOrderIso (Atom : Type*) [Preorder Atom] :
    RelAut (orderStructure Atom) ≃* (Atom ≃o Atom) where
  toFun π :=
    { toEquiv := π.toEquiv
      map_rel_iff' := by
        intro a b
        have h := π.map_rel_iff' OrderSig.le (fun i : Fin 2 => if i = 0 then a else b)
        simpa [orderStructure] using h }
  invFun e :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        rintro _ ⟨⟩ v
        exact e.map_rel_iff }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end RelAut

/-- A relational structure `M` is *oligomorphic* if for every `n : ℕ`, the componentwise action of
`RelAut M` on `Fin n → Atom` has finitely many orbits. -/
def Oligomorphic {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) : Prop :=
  ∀ n : ℕ, Finite (MulAction.orbitRel.Quotient (RelAut M) (Fin n → Atom))

/-- Equality atoms on any infinite type are oligomorphic. -/
theorem oligomorphic_eqStructure (Atom : Type*) [Infinite Atom] :
    Oligomorphic (eqStructure Atom) := by
  intro n
  have horb := hasAtMostOrbits_fin_option Atom n
  have hfin : HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set (Fin n → Atom)) ((n + 1) ^ n) := by
    refine horb.of_injOn (f := fun v i => some (v i)) ?_ (fun _ _ => Set.mem_univ _) ?_
      (fun _ _ _ => Set.mem_univ _)
    · intro π v
      funext i
      rfl
    · intro v₁ _ v₂ _ hEq
      funext i
      exact Option.some.inj (congrFun hEq i)
  obtain ⟨reps, -, -, hcov⟩ := hfin
  refine Finite.of_surjective
    (f := fun r : ↥reps => (⟦r.1⟧ : MulAction.orbitRel.Quotient (RelAut (eqStructure Atom))
      (Fin n → Atom))) ?_
  intro q
  induction q using Quotient.inductionOn with
  | h v =>
    obtain ⟨r, hr, π, hπ⟩ := hcov v (Set.mem_univ v)
    refine ⟨⟨r, hr⟩, Quotient.sound ?_⟩
    refine ⟨(RelAut.eqAutEquivPerm Atom).symm π⁻¹, ?_⟩
    dsimp only at hπ ⊢
    funext i
    have hi := congrFun hπ i
    change π (r i) = v i at hi
    change π⁻¹ (v i) = r i
    rw [← hi]
    exact π.symm_apply_apply (r i)

/-! ### Quantifier-free formulas and partial register evaluation -/

/-- Quantifier-free `Sig`-formulas with free variables in `Option (Fin r)`, where `some i` denotes
register `i` and `none` denotes the current input atom `x`. -/
inductive QFFormula (Sig : ℕ → Type*) (r : ℕ) : Type _
  | top : QFFormula Sig r
  | bot : QFFormula Sig r
  | eq : Option (Fin r) → Option (Fin r) → QFFormula Sig r
  | rel : {k : ℕ} → Sig k → (Fin k → Option (Fin r)) → QFFormula Sig r
  | neg : QFFormula Sig r → QFFormula Sig r
  | and : QFFormula Sig r → QFFormula Sig r → QFFormula Sig r
  | or : QFFormula Sig r → QFFormula Sig r → QFFormula Sig r

namespace QFFormula

variable {Sig : ℕ → Type*} {Atom : Type*} {r : ℕ}

/-- The finite set of register indices referred to by a quantifier-free formula. -/
def usedRegs : QFFormula Sig r → Finset (Fin r)
  | .top | .bot => ∅
  | .eq u v => u.toFinset ∪ v.toFinset
  | .rel _ args => Finset.univ.biUnion fun j => (args j).toFinset
  | .neg φ => φ.usedRegs
  | .and φ ψ | .or φ ψ => φ.usedRegs ∪ ψ.usedRegs

/-- Evaluate a variable `Option (Fin r)` under a total register assignment `reg` and input `x`. -/
def evalVar (reg : Fin r → Atom) (x : Atom) : Option (Fin r) → Atom
  | none => x
  | some i => reg i

/-- Total satisfaction of a quantifier-free formula on `(reg, x)`. -/
def evalTotal (M : RelStructure Sig Atom) (reg : Fin r → Atom) (x : Atom) : QFFormula Sig r → Prop
  | .top => True
  | .bot => False
  | .eq u v => evalVar reg x u = evalVar reg x v
  | .rel R args => M.interp R fun j => evalVar reg x (args j)
  | .neg φ => ¬evalTotal M reg x φ
  | .and φ ψ => evalTotal M reg x φ ∧ evalTotal M reg x ψ
  | .or φ ψ => evalTotal M reg x φ ∨ evalTotal M reg x ψ

/-- Total evaluation depends only on the values of registers occurring in `φ.usedRegs`. -/
theorem evalTotal_congr (M : RelStructure Sig Atom) {reg₁ reg₂ : Fin r → Atom} {x : Atom}
    {φ : QFFormula Sig r} (h : ∀ i ∈ φ.usedRegs, reg₁ i = reg₂ i) :
    evalTotal M reg₁ x φ ↔ evalTotal M reg₂ x φ := by
  induction φ with
  | top | bot => rfl
  | eq u v =>
    have hvar : ∀ w, (∀ i ∈ w.toFinset, reg₁ i = reg₂ i) → evalVar reg₁ x w = evalVar reg₂ x w := by
      intro w hw
      cases w with
      | none => rfl
      | some i => exact hw i (by simp)
    simp only [evalTotal]
    rw [hvar u (fun i hi => h i (Finset.mem_union_left _ hi)),
      hvar v (fun i hi => h i (Finset.mem_union_right _ hi))]
  | rel R args =>
    have hargs : (fun j => evalVar reg₁ x (args j)) = (fun j => evalVar reg₂ x (args j)) := by
      funext j
      cases harg : args j with
      | none => rfl
      | some i =>
        exact h i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [harg]⟩)
    simp only [evalTotal, hargs]
  | neg φ ih =>
    simp only [evalTotal]
    exact not_congr (ih h)
  | and φ ψ ih₁ ih₂ =>
    simp only [evalTotal]
    exact and_congr
      (ih₁ fun i hi => h i (Finset.mem_union_left _ hi))
      (ih₂ fun i hi => h i (Finset.mem_union_right _ hi))
  | or φ ψ ih₁ ih₂ =>
    simp only [evalTotal]
    exact or_congr
      (ih₁ fun i hi => h i (Finset.mem_union_left _ hi))
      (ih₂ fun i hi => h i (Finset.mem_union_right _ hi))

/-- Total evaluation is invariant under automorphisms of `M`. -/
theorem evalTotal_aut (M : RelStructure Sig Atom) (π : RelAut M) (reg : Fin r → Atom) (x : Atom)
    (φ : QFFormula Sig r) :
    evalTotal M (π • reg) (π • x) φ ↔ evalTotal M reg x φ := by
  have hvar : ∀ w, evalVar (π • reg) (π • x) w = π • evalVar reg x w := by
    intro w
    cases w <;> rfl
  induction φ with
  | top | bot => rfl
  | eq u v =>
    change (evalVar (π • reg) (π • x) u = evalVar (π • reg) (π • x) v) ↔
      (evalVar reg x u = evalVar reg x v)
    rw [hvar u, hvar v, RelAut.smul_def, RelAut.smul_def]
    exact π.toEquiv.injective.eq_iff
  | rel R args =>
    simp only [evalTotal, hvar]
    exact π.map_rel_iff R (fun j => evalVar reg x (args j))
  | neg φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- Partial register evaluation `Atoms, (a, x) ⊨ φ`: holds iff every register referred to by `φ`
is defined in `a` and the resulting assignment satisfies `φ` in `M`. -/
def evalPartial (M : RelStructure Sig Atom) (a : Fin r → Option Atom) (x : Atom)
    (φ : QFFormula Sig r) : Prop :=
  (∀ i ∈ φ.usedRegs, (a i).isSome) ∧ evalTotal M (fun i => (a i).getD x) x φ

/-- Partial evaluation is invariant under automorphisms of `M`. -/
theorem evalPartial_aut (M : RelStructure Sig Atom) (π : RelAut M) (a : Fin r → Option Atom)
    (x : Atom) (φ : QFFormula Sig r) :
    evalPartial M (π • a) (π • x) φ ↔ evalPartial M a x φ := by
  have hdef : (∀ i ∈ φ.usedRegs, ((π • a) i).isSome) ↔ (∀ i ∈ φ.usedRegs, (a i).isSome) := by
    refine forall₂_congr fun i _ => ?_
    change ((a i).map (π • ·)).isSome ↔ (a i).isSome
    cases a i <;> simp
  have hget : (fun i => ((π • a) i).getD (π • x)) = π • (fun i => (a i).getD x) := by
    funext i
    change ((a i).map (π • ·)).getD (π • x) = π • (a i).getD x
    cases a i <;> rfl
  simp only [evalPartial, hdef, hget, evalTotal_aut]

/-- Satisfiability of a quantifier-free formula in `M`. -/
def Satisfiable (M : RelStructure Sig Atom) (φ : QFFormula Sig r) : Prop :=
  ∃ (reg : Fin r → Atom) (x : Atom), evalTotal M reg x φ

/-- If two formulas both hold on the same partial register valuation `(a, x)`, then their
conjunction is satisfiable in `M`. -/
theorem satisfiable_and_of_evalPartial {M : RelStructure Sig Atom} {a : Fin r → Option Atom}
    {x : Atom} {φ₁ φ₂ : QFFormula Sig r}
    (h₁ : evalPartial M a x φ₁) (h₂ : evalPartial M a x φ₂) :
    Satisfiable M (.and φ₁ φ₂) :=
  ⟨fun i => (a i).getD x, x, h₁.2, h₂.2⟩

/-- Finite conjunction of quantifier-free formulas. -/
def bigAnd : List (QFFormula Sig r) → QFFormula Sig r
  | [] => .top
  | φ :: l => .and φ (bigAnd l)

/-- Finite disjunction of quantifier-free formulas. -/
def bigOr : List (QFFormula Sig r) → QFFormula Sig r
  | [] => .bot
  | φ :: l => .or φ (bigOr l)

@[simp]
theorem evalTotal_bigAnd (M : RelStructure Sig Atom) (reg : Fin r → Atom) (x : Atom)
    (l : List (QFFormula Sig r)) :
    evalTotal M reg x (bigAnd l) ↔ ∀ φ ∈ l, evalTotal M reg x φ := by
  induction l with
  | nil => simp [bigAnd, evalTotal]
  | cons φ l ih => simp [bigAnd, evalTotal, ih]

@[simp]
theorem evalTotal_bigOr (M : RelStructure Sig Atom) (reg : Fin r → Atom) (x : Atom)
    (l : List (QFFormula Sig r)) :
    evalTotal M reg x (bigOr l) ↔ ∃ φ ∈ l, evalTotal M reg x φ := by
  induction l with
  | nil => simp [bigOr, evalTotal]
  | cons φ l ih => simp [bigOr, evalTotal, ih]

theorem usedRegs_bigAnd_subset {l : List (QFFormula Sig r)} {D : Finset (Fin r)}
    (h : ∀ φ ∈ l, φ.usedRegs ⊆ D) : (bigAnd l).usedRegs ⊆ D := by
  induction l with
  | nil => simp [bigAnd, usedRegs]
  | cons φ l ih =>
    simp only [bigAnd, usedRegs, Finset.union_subset_iff]
    exact ⟨h φ (by simp), ih fun ψ hψ => h ψ (by simp [hψ])⟩

theorem usedRegs_bigOr_subset {l : List (QFFormula Sig r)} {D : Finset (Fin r)}
    (h : ∀ φ ∈ l, φ.usedRegs ⊆ D) : (bigOr l).usedRegs ⊆ D := by
  induction l with
  | nil => simp [bigOr, usedRegs]
  | cons φ l ih =>
    simp only [bigOr, usedRegs, Finset.union_subset_iff]
    exact ⟨h φ (by simp), ih fun ψ hψ => h ψ (by simp [hψ])⟩

end QFFormula

end Cslib.Automata.Register
