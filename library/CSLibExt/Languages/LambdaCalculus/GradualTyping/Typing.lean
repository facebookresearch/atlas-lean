/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.GradualTyping.Syntax

/-!
# The gradually typed λ-calculus

The source calculus replaces equality at function application with consistency, and permits
an expression of unknown type in function position. It checks that each application label
occurs only once in the term being typed. Cast insertion and evaluation are separate.

## References

* Jeremy G. Siek, Michael M. Vitousek, Matteo Cimini, and John Tang Boyland,
  *Refined Criteria for Gradual Typing*, SNAPL 2015, LIPIcs 32, pp. 274–293,
  [§3 and Figure 3](https://doi.org/10.4230/LIPIcs.SNAPL.2015.274).
-/

public section

namespace Cslib.Languages.LambdaCalculus.GradualTyping

/-- **The gradually typed λ-calculus.** `HasType sig Γ e T` is the source typing judgment for
scope-correct terms, relative to a constant signature `sig` and a context `Γ` of gradual types.
Gradual types are `int`, `bool`, arrows, and the unknown type `?`; a type is static if it has
no `?`. A constant has its declared base type or base-to-base arrow type; each function
constant comes with a total interpretation from input to output literals. A variable has the
type at its de Bruijn index in `Γ`, starting at zero. An abstraction annotated by $A$ has type
$A \to B$ when its body has type $B$ with $A$ prepended to `Γ`; an omitted annotation means `?`.

The application $(f\;a)^\ell$ has type $D$ if $f$ has type $F$, $a$ has type $B$, function
matching on $F$ gives domain $C$ and codomain $D$, and $B$ is consistent with $C$, with no label
repeated anywhere in the application. Matching an arrow gives its two components, matching `?`
gives `(?, ?)`, and matching a base type fails. Consistency relates `?` to every type in either
direction, a base type only to itself or `?`, and arrows to each other componentwise; it is
reflexive and symmetric but not transitive, and agrees with equality on static types.

Source: Siek, Vitousek, Cimini, and Boyland, *Refined Criteria for Gradual Typing*, §3, Figure 3
(typing, not cast insertion or evaluation). -/
inductive HasType {Prim : BaseTy → BaseTy → Type} (sig : ConstSignature Prim) :
    (Γ : List GTy) → Tm Prim Γ.length → GTy → Prop
  /-- A constant has its declared type in any context. -/
  | const {Γ : List GTy} {A : GTy} (k : Const Prim A) : HasType sig Γ (.const k) A
  /-- A variable has its type from the context. -/
  | var {Γ : List GTy} (i : Fin Γ.length) : HasType sig Γ (.var i) Γ[i]
  /-- An abstraction extends the context at index zero with its parameter type. -/
  | lam {Γ : List GTy} {A B : GTy} {body : Tm Prim (Γ.length + 1)}
      (hbody : HasType sig (A :: Γ) body B) : HasType sig Γ (.lam A body) (.arr A B)
  /-- An application uses function matching and argument consistency, and has no repeated labels. -/
  | app {Γ : List GTy} {f a : Tm Prim Γ.length} {label : Nat} {F B C D : GTy}
      (hf : HasType sig Γ f F) (ha : HasType sig Γ a B) (hm : funMatch F = some (C, D))
      (hc : Consistent B C) (hl : (Tm.app label f a).labels.Nodup) :
      HasType sig Γ (.app label f a) D

end Cslib.Languages.LambdaCalculus.GradualTyping
