/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Syntax

/-!
# Syntax and consistency of gradual types

The gradual type grammar uses the existing STLC type tree with optional base tags: `none`
represents the unknown type, and `some` carries a base type. Its terms add typed constants,
explicit annotations on abstractions, and source labels on applications. Variables are scoped
by de Bruijn indices but terms are not intrinsically typed.

## References

* Jeremy G. Siek, Michael M. Vitousek, Matteo Cimini, and John Tang Boyland,
  *Refined Criteria for Gradual Typing*, SNAPL 2015, LIPIcs 32, pp. 274–293,
  [§3 and Figure 3](https://doi.org/10.4230/LIPIcs.SNAPL.2015.274).
-/

public section

namespace Cslib.Languages.LambdaCalculus.GradualTyping

/-- **Base types.** The two GTLC base types are integers and booleans. -/
inductive BaseTy where
  | int
  | bool
  deriving DecidableEq

scoped notation "GTy" => Stlc.Ty (Option BaseTy)
scoped notation "⋆" => (Stlc.Ty.base none : GTy)

/-- **Static gradual types.** A base type is static, and an arrow is static exactly when both
its domain and its codomain are static. The unknown type is not static. -/
inductive IsStatic : GTy → Prop
  | base (b : BaseTy) : IsStatic (.base (some b))
  | arr {A B : GTy} : IsStatic A → IsStatic B → IsStatic (.arr A B)

/-- **Type consistency.** This is the least relation that relates the unknown type to every
type on either side, each base type to itself, and two arrows when their respective domains
and codomains are consistent (Siek et al., §3, Figure 3). -/
inductive Consistent : GTy → GTy → Prop
  | unknown_left (A : GTy) : Consistent ⋆ A
  | unknown_right (A : GTy) : Consistent A ⋆
  | base (b : BaseTy) : Consistent (.base (some b)) (.base (some b))
  | arr {A B C D : GTy} : Consistent A C → Consistent B D → Consistent (.arr A B) (.arr C D)

namespace Consistent

/-- **Reflexivity of consistency.** Every gradual type is consistent with itself. -/
theorem refl (A : GTy) : Consistent A A := by
  induction A with
  | base b => cases b with
    | none => exact unknown_left _
    | some b => exact base b
  | arr _ _ hA hB => exact arr hA hB

/-- **Symmetry of consistency.** If $A$ is consistent with $B$, then $B$ is consistent with $A$. -/
theorem symm {A B : GTy} (h : Consistent A B) : Consistent B A := by
  induction h with
  | unknown_left A => exact unknown_right A
  | unknown_right A => exact unknown_left A
  | base b => exact base b
  | arr _ _ h₁ h₂ => exact arr h₁ h₂

/-- **Failure of transitivity.** Consistency is not transitive: `int` is consistent with `?`
and `?` with `bool`, but `int` is not consistent with `bool`. -/
theorem not_transitive : ¬ (∀ ⦃A B C : GTy⦄, Consistent A B → Consistent B C → Consistent A C) := by
  intro h
  have hbad : Consistent (.base (some .int)) (.base (some .bool)) :=
    h (unknown_right _) (unknown_left _)
  cases hbad

/-- **Consistency is equality on static types.** If $A$ and $B$ are static, then $A$ is
consistent with $B$ exactly when $A=B$. -/
theorem iff_eq_of_static {A B : GTy} (hA : IsStatic A) (hB : IsStatic B) :
    Consistent A B ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ refl A⟩
  induction h with
  | unknown_left => cases hA
  | unknown_right => cases hB
  | base => rfl
  | arr _ _ ih₁ ih₂ =>
    cases hA with
    | arr hA hC =>
      cases hB with
      | arr hB hD => rw [ih₁ hA hB, ih₂ hC hD]

end Consistent

/-- **Function matching.** An arrow yields its domain and codomain; the unknown type yields
`(?, ?)`. Matching either base type fails (Siek et al., §3, Figure 3). -/
def funMatch : GTy → Option (GTy × GTy)
  | .arr A B => some (A, B)
  | .base none => some (⋆, ⋆)
  | .base (some _) => none

/-- **Matching an arrow.** Matching $A \to B$ returns the pair $(A, B)$. -/
@[simp] theorem funMatch_arr (A B : GTy) : funMatch (.arr A B) = some (A, B) := by
  rw [funMatch]

/-- **Matching the unknown type.** Matching `?` returns a pair of unknown types. -/
@[simp] theorem funMatch_unknown : funMatch ⋆ = some (⋆, ⋆) := by
  rw [funMatch]

/-- **Matching a base type fails.** For every base type $B$, function matching on $B$ returns
`none`. -/
@[simp] theorem funMatch_base (b : BaseTy) : funMatch (.base (some b)) = none := by
  rw [funMatch]

/-- **Base constants.** The constants at `int` are the integer literals, and those at `bool`
are the boolean literals. -/
inductive Literal : BaseTy → Type
  | int (value : Int) : Literal .int
  | bool (value : Bool) : Literal .bool

/-- **Signature of function constants.** For a family `Prim` of function constants indexed
by their input and output base types $A,B$, a signature assigns each constant a total function
from the literals of type $A$ to the literals of type $B$. -/
structure ConstSignature (Prim : BaseTy → BaseTy → Type) where
  /-- The total interpretation of each function constant on input literals. -/
  eval : {A B : BaseTy} → Prim A B → Literal A → Literal B

/-- **Constants of gradual types.** A literal has its own base type, and a constant from the
family `Prim` has the arrow type between its two base types. -/
inductive Const (Prim : BaseTy → BaseTy → Type) : GTy → Type
  | literal {B : BaseTy} : Literal B → Const Prim (.base (some B))
  | prim {A B : BaseTy} : Prim A B → Const Prim (.arr (.base (some A)) (.base (some B)))

/-- **Gradual λ-terms.** In scope size $n$, a term is a constant, a de Bruijn variable with
index less than $n$, an abstraction with a gradual annotation and body in scope size $n+1$,
or an application of two terms in scope size $n$ carrying a natural-number source label.
Index zero denotes the most recently bound variable. An omitted annotation stands for `?`.
Raw syntax admits repeated labels; the typing judgment excludes them. -/
inductive Tm (Prim : BaseTy → BaseTy → Type) : Nat → Type
  | const {n : Nat} {A : GTy} : Const Prim A → Tm Prim n
  | var {n : Nat} : Fin n → Tm Prim n
  | lam {n : Nat} (A : GTy) : Tm Prim (n + 1) → Tm Prim n
  | app {n : Nat} (label : Nat) : Tm Prim n → Tm Prim n → Tm Prim n

namespace Tm

/-- **Application labels.** A constant or variable contributes no labels, an abstraction
contributes its body's labels, and an application contributes its own label followed by the
labels of its function and then of its argument, without discarding repetitions. -/
def labels {Prim : BaseTy → BaseTy → Type} : {n : Nat} → Tm Prim n → List Nat
  | _, .const _ | _, .var _ => []
  | _, .lam _ body => body.labels
  | _, .app label f a => label :: (f.labels ++ a.labels)

variable {Prim : BaseTy → BaseTy → Type} {n : Nat} {A : GTy}

/-- **Labels of a constant.** A constant contributes no application labels. -/
@[simp] theorem labels_const (k : Const Prim A) : (const (n := n) k).labels = [] := by
  rw [labels]

/-- **Labels of a variable.** A variable contributes no application labels. -/
@[simp] theorem labels_var (i : Fin n) : (var (Prim := Prim) i).labels = [] := by
  rw [labels]

/-- **Labels of an abstraction.** An abstraction has exactly its body's list of labels. -/
@[simp] theorem labels_lam (A : GTy) (body : Tm Prim (n + 1)) :
    (lam A body).labels = body.labels := by
  rw [labels]

/-- **Labels of an application.** An application's label precedes the function's labels and
then the argument's labels. -/
@[simp] theorem labels_app (label : Nat) (f a : Tm Prim n) :
    (app label f a).labels = label :: (f.labels ++ a.labels) := by
  rw [labels]

end Tm

end Cslib.Languages.LambdaCalculus.GradualTyping
