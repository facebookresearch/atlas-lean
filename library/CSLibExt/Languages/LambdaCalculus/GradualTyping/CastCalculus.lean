/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.GradualTyping.Typing
public import Mathlib.Logic.Relation

/-!
# The cast calculus and cast insertion

The dynamic semantics of the gradually typed λ-calculus (GTLC) translates its terms into an
internal cast calculus, in which explicit casts and blame replace the implicit consistency checks
of the GTLC. This file defines the cast calculus (ground types, terms, substitution, values and
results, typing, evaluation frames and one-step reduction), cast insertion from GTLC terms, and
evaluation and divergence of GTLC programs.

## Main definitions

* `IsGround`: the ground types, the base types and $? \to ?$.
* `CastCalculus.Tm`: terms of the cast calculus, scoped by de Bruijn indices.
* `CastCalculus.IsValue`, `CastCalculus.IsResult`: values and results.
* `CastCalculus.HasType`: typing of the cast calculus.
* `CastCalculus.Frame`, `CastCalculus.Frame.HasType`: evaluation frames and their typing.
* `CastCalculus.Step`: one step of reduction between closed terms.
* `CastInsertion`: the translation of GTLC terms into the cast calculus.
* `Evaluates`, `Diverges`: evaluation and divergence of closed GTLC terms.

## Implementation notes

Terms follow the conventions of the GTLC terms: de Bruijn indices bounded by the scope size, the
constants of the GTLC with their signature, and natural-number labels. Reduction is defined on
closed terms. The source has constants but no rule applying a function constant; the rule
`CastCalculus.Step.delta` evaluates one with the constant signature. Rule Fail of the source's
Figure 4 shows the label of the second cast on both casts; here, as in rule Succeed, the first
cast's label is arbitrary. Cast insertion, like the GTLC typing, requires the labels of each
application to be distinct.

## References

* [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual Typing*
  (§3, Figures 3 and 4)][siek2015refined]
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.GradualTyping

/-- **Ground types.** A gradual type is ground when it is a base type, $\mathrm{int}$ or
$\mathrm{bool}$, or the function type $? \to ?$ from the unknown type $?$ to itself.

Source: [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual
Typing* (§3, Figure 4)][siek2015refined]. -/
inductive IsGround : GTy → Prop
  /-- A base type is ground. -/
  | base (b : BaseTy) : IsGround (.base (some b))
  /-- The function type from the unknown type to itself is ground. -/
  | arr : IsGround (.arr ⋆ ⋆)

namespace CastCalculus

/-- **Terms of the cast calculus.** Fix a family of function constants indexed by their input and
output base types. The gradual types are the base types $\mathrm{int}$ and $\mathrm{bool}$, the
function types $A \to B$ between gradual types, and the unknown type $?$. In scope size $n$, a
term is a constant of a gradual type (a literal of a base type, or a function constant of the
family with its arrow type between base types, as in the GTLC); a variable, given by a de Bruijn
index less than $n$, where index zero denotes the most recently bound variable; an abstraction
$\lambda x{:}A.\, f$ with a gradual type annotation $A$ and a body $f$ in scope size $n+1$; an
application $f\, g$; a cast $f : A \Rightarrow^\ell B$ of a term $f$ from the gradual type $A$ to
the gradual type $B$, with a natural-number blame label $\ell$; or a blame term
$\mathrm{blame}_A\, \ell$ with a gradual type $A$ and a label $\ell$. Terms are not intrinsically
typed.

Source: [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual
Typing* (§3, Figure 4)][siek2015refined]. -/
inductive Tm (Prim : BaseTy → BaseTy → Type) : Nat → Type
  /-- A constant of a gradual type. -/
  | const {n : Nat} {A : GTy} : Const Prim A → Tm Prim n
  /-- A variable, given by its de Bruijn index. -/
  | var {n : Nat} : Fin n → Tm Prim n
  /-- An abstraction with a type annotation, whose body has one more variable in scope. -/
  | lam {n : Nat} (A : GTy) : Tm Prim (n + 1) → Tm Prim n
  /-- An application. -/
  | app {n : Nat} : Tm Prim n → Tm Prim n → Tm Prim n
  /-- A cast of a term from a source type to a target type, with a blame label. -/
  | cast {n : Nat} (f : Tm Prim n) (source : GTy) (label : Nat) (target : GTy) : Tm Prim n
  /-- Blame at a gradual type, with a label. -/
  | blame {n : Nat} (A : GTy) (label : Nat) : Tm Prim n

namespace Tm

variable {Prim : BaseTy → BaseTy → Type}

/-- **Renaming a cast-calculus term.** For a map $\rho$ from the indices below $n$ to the indices
below $m$, renaming a term in scope size $n$ by $\rho$ gives the term in scope size $m$ that
replaces each variable $i$ by $\rho(i)$. Under an abstraction it renames the body by the lift of
$\rho$, which sends $0$ to $0$ and $i+1$ to $\rho(i)+1$. Constants, type annotations, labels and
blame terms are unchanged.

Source: derived here. -/
def rename : {n m : Nat} → (Fin n → Fin m) → Tm Prim n → Tm Prim m
  | _, _, _, .const k => .const k
  | _, _, ρ, .var i => .var (ρ i)
  | _, _, ρ, .lam A body => .lam A (rename (fun i ↦ Fin.cases 0 (fun j ↦ (ρ j).succ) i) body)
  | _, _, ρ, .app f g => .app (rename ρ f) (rename ρ g)
  | _, _, ρ, .cast f A label B => .cast (rename ρ f) A label B
  | _, _, _, .blame A label => .blame A label

/-- **Substitution in a cast-calculus term.** For a map $\sigma$ from the indices below $n$ to the
terms in scope size $m$, substituting $\sigma$ into a term in scope size $n$ gives the term in
scope size $m$ that replaces each variable $i$ by $\sigma(i)$. Under an abstraction it substitutes
into the body the map that sends $0$ to the variable $0$ and $i+1$ to $\sigma(i)$ with every
index raised by one. Constants, type annotations, labels and blame terms are unchanged.

Source: derived here. -/
def subst : {n m : Nat} → (Fin n → Tm Prim m) → Tm Prim n → Tm Prim m
  | _, _, _, .const k => .const k
  | _, _, σ, .var i => σ i
  | _, _, σ, .lam A body =>
      .lam A (subst (fun i ↦ Fin.cases (.var 0) (fun j ↦ (σ j).rename Fin.succ) i) body)
  | _, _, σ, .app f g => .app (subst σ f) (subst σ g)
  | _, _, σ, .cast f A label B => .cast (subst σ f) A label B
  | _, _, _, .blame A label => .blame A label

/-- **Substitution for the innermost variable.** For a term $f$ in scope size $n+1$ and a term $v$
in scope size $n$, the term $[x := v]f$ in scope size $n$ replaces by $v$ each occurrence in $f$ of
the variable $x$ that index $0$ denotes at the top of $f$, raising the indices of $v$ by one under
each abstraction of $f$ around the occurrence, and lowers by one the index of every other variable
of $f$ that is bound outside $f$.

Source: derived here, for the substitution of rule Beta in [J. G. Siek, M. M. Vitousek,
M. Cimini and J. T. Boyland, *Refined Criteria for Gradual Typing* (§3, Figure 4)][siek2015refined].
-/
def instantiate {n : Nat} (body : Tm Prim (n + 1)) (v : Tm Prim n) : Tm Prim n :=
  body.subst fun i ↦ Fin.cases v (fun j ↦ .var j) i

end Tm

/-- **Values of the cast calculus.** A value is a constant, an abstraction $\lambda x{:}A.\, f$, a
wrapped function $v : A \to B \Rightarrow^\ell C \to D$ (a value $v$ cast from one function type
to another), or an injection $v : G \Rightarrow^\ell ?$ (a value $v$ cast from a ground type $G$
to the unknown type $?$). The ground types are $\mathrm{int}$, $\mathrm{bool}$ and $? \to ?$.

Source: [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual
Typing* (§3, Figure 4)][siek2015refined]. -/
inductive IsValue {Prim : BaseTy → BaseTy → Type} : {n : Nat} → Tm Prim n → Prop
  /-- A constant is a value. -/
  | const {n : Nat} {A : GTy} (k : Const Prim A) : IsValue (.const (n := n) k)
  /-- An abstraction is a value. -/
  | lam {n : Nat} (A : GTy) (body : Tm Prim (n + 1)) : IsValue (.lam A body)
  /-- A value cast from one function type to another is a value. -/
  | wrap {n : Nat} {v : Tm Prim n} (hv : IsValue v) (A B C D : GTy) (label : Nat) :
      IsValue (.cast v (.arr A B) label (.arr C D))
  /-- A value cast from a ground type to the unknown type is a value. -/
  | inject {n : Nat} {v : Tm Prim n} {G : GTy} (hv : IsValue v) (hG : IsGround G) (label : Nat) :
      IsValue (.cast v G label ⋆)

/-- **Results of the cast calculus.** A result is a value or a blame term $\mathrm{blame}_A\, \ell$.
The values are the constants, the abstractions, the values cast from one function type to
another, and the values cast from a ground type ($\mathrm{int}$, $\mathrm{bool}$ or $? \to ?$) to
the unknown type $?$.

Source: [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual
Typing* (§3, Figure 4)][siek2015refined]. -/
inductive IsResult {Prim : BaseTy → BaseTy → Type} : {n : Nat} → Tm Prim n → Prop
  /-- A value is a result. -/
  | value {n : Nat} {v : Tm Prim n} (hv : IsValue v) : IsResult v
  /-- A blame term is a result. -/
  | blame {n : Nat} (A : GTy) (label : Nat) : IsResult (.blame (Prim := Prim) (n := n) A label)

/-- **Typing of the cast calculus.** The judgment $\Gamma \vdash_C f : T$ says that the term $f$,
in the scope whose size is the length of the context $\Gamma$ (a list of gradual types), has the
gradual type $T$; the gradual types are $\mathrm{int}$, $\mathrm{bool}$, the function types
between gradual types, and the unknown type $?$. A constant has its declared type: a literal its
base type, and a function constant its arrow type between base types. A variable has the type at
its de Bruijn index in $\Gamma$, counting from zero. An abstraction annotated by $A$ has type
$A \to B$ when its body has type $B$ in $\Gamma$ with $A$ prepended. An application $f\, g$ has
type $B$ when $f$ has type $A \to B$ and $g$ has the same type $A$. A cast
$f : A \Rightarrow^\ell B$ has type $B$ when $f$ has type $A$ and $A$ is consistent with $B$. A
blame term $\mathrm{blame}_A\, \ell$ has type $A$, so blame is available at every type.
Consistency relates the unknown type $?$ to every type on either side, each base type to itself,
and two arrow types whose domains are consistent and whose codomains are consistent.

Source: [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual
Typing* (§3, Figure 4)][siek2015refined]: Figure 4 gives the rules for casts and blame, and §3
describes the calculus as an extension of the simply typed λ-calculus, whose rules the other
cases follow. -/
inductive HasType {Prim : BaseTy → BaseTy → Type} :
    (Γ : List GTy) → Tm Prim Γ.length → GTy → Prop
  /-- A constant has its declared type in any context. -/
  | const {Γ : List GTy} {A : GTy} (k : Const Prim A) : HasType Γ (.const k) A
  /-- A variable has its type from the context. -/
  | var {Γ : List GTy} (i : Fin Γ.length) : HasType Γ (.var i) Γ[i]
  /-- An abstraction extends the context at index zero with its annotation. -/
  | lam {Γ : List GTy} {A B : GTy} {body : Tm Prim (Γ.length + 1)}
      (hbody : HasType (A :: Γ) body B) : HasType Γ (.lam A body) (.arr A B)
  /-- An application needs the argument to have exactly the function's domain type. -/
  | app {Γ : List GTy} {f g : Tm Prim Γ.length} {A B : GTy} (hf : HasType Γ f (.arr A B))
      (hg : HasType Γ g A) : HasType Γ (.app f g) B
  /-- A cast between consistent types has its target type. -/
  | cast {Γ : List GTy} {f : Tm Prim Γ.length} {A B : GTy} {label : Nat} (hf : HasType Γ f A)
      (hc : Consistent A B) : HasType Γ (.cast f A label B) B
  /-- A blame term has its annotated type. -/
  | blame {Γ : List GTy} (A : GTy) (label : Nat) : HasType Γ (.blame A label) A

/-- **Evaluation frames.** A frame is a closed term with a hole $\square$ at which a step of
reduction may take place: $\square\, g$, the hole applied to a closed term $g$; $v\, \square$, a
closed value $v$ applied to the hole; or $\square : A \Rightarrow^\ell B$, the hole cast from the
gradual type $A$ to the gradual type $B$ with the label $\ell$. The values are the constants, the
abstractions, the values cast from one function type to another, and the values cast from a
ground type ($\mathrm{int}$, $\mathrm{bool}$ or $? \to ?$) to the unknown type $?$.

Source: [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual
Typing* (§3, Figure 4)][siek2015refined]; the restriction to closed terms is derived here. -/
inductive Frame (Prim : BaseTy → BaseTy → Type) : Type
  /-- The hole applied to a closed term. -/
  | appLeft (arg : Tm Prim 0)
  /-- A closed value applied to the hole. -/
  | appRight (fn : Tm Prim 0) (value : IsValue fn)
  /-- The hole under a cast. -/
  | cast (source : GTy) (label : Nat) (target : GTy)

namespace Frame

variable {Prim : BaseTy → BaseTy → Type}

/-- **Plugging a term into a frame.** For a frame $F$ and a closed term $f$, $F[f]$ is the closed
term that fills the hole of $F$ with $f$: $(\square\, g)[f] = f\, g$, $(v\, \square)[f] = v\, f$,
and $(\square : A \Rightarrow^\ell B)[f] = (f : A \Rightarrow^\ell B)$.

Source: derived here, for the notation $F[f]$ of rules Cong and Blame in [J. G. Siek,
M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual Typing* (§3,
Figure 4)][siek2015refined]. -/
def plug : Frame Prim → Tm Prim 0 → Tm Prim 0
  | .appLeft g, f => .app f g
  | .appRight v _, f => .app v f
  | .cast A label B, f => .cast f A label B

/-- **Typing of evaluation frames.** The judgment $\vdash F : T_1 \Rightarrow T_2$ says that the
frame $F$, with a hole of gradual type $T_1$, has gradual type $T_2$. The frame $\square\, g$ has
it when $T_1 = A \to T_2$ for a gradual type $A$ with $\vdash_C g : A$; the frame $v\, \square$
has it when $\vdash_C v : T_1 \to T_2$; and the frame $\square : A \Rightarrow^\ell B$ has it when
$T_1 = A$, $T_2 = B$ and $A$ is consistent with $B$. Here $\vdash_C g : A$ is the typing of the
cast calculus in the empty context, and consistency relates the unknown type $?$ to every type
on either side, each base type to itself, and two arrow types whose domains are consistent and
whose codomains are consistent.

Source: derived here, for the judgment $\vdash F : T_1 \Rightarrow T_2$ that rule Blame of
[J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual Typing*
(§3, Figure 4)][siek2015refined] uses without spelling out its rules. -/
inductive HasType : Frame Prim → GTy → GTy → Prop
  /-- The hole applied to an argument turns a function type into its codomain. -/
  | appLeft {g : Tm Prim 0} {A B : GTy} (hg : CastCalculus.HasType [] g A) :
      HasType (.appLeft g) (.arr A B) B
  /-- A function value applied to the hole turns its domain into its codomain. -/
  | appRight {v : Tm Prim 0} {hv : IsValue v} {A B : GTy}
      (hfn : CastCalculus.HasType [] v (.arr A B)) : HasType (.appRight v hv) A B
  /-- A cast between consistent types turns its source type into its target type. -/
  | cast {A B : GTy} {label : Nat} (hc : Consistent A B) : HasType (.cast A label B) A B

end Frame

/-- **Reduction in the cast calculus.** Fix a constant signature, which gives each function
constant $k : B_1 \to B_2$ between base types a total interpretation $\delta(k, \cdot)$ from the
literals of type $B_1$ to those of type $B_2$. The relation $f \longmapsto f'$ is one step of
reduction from the closed term $f$ to the closed term $f'$, given by the rules below. In them,
$v$, $v_1$, $v_2$ are values; $G$, $G_1$, $G_2$ are ground types; $T$, $T_1$, $T_2$, $T_3$, $T_4$
are gradual types; $\ell$, $\ell_1$, $\ell_2$ are labels; and
$v : T_1 \Rightarrow^{\ell_1} T_2 \Rightarrow^{\ell_2} T_3$ stands for
$(v : T_1 \Rightarrow^{\ell_1} T_2) : T_2 \Rightarrow^{\ell_2} T_3$.

* Beta: $(\lambda x{:}T.\, f)\, v \longmapsto [x := v]f$, the body $f$ with $v$ in place of $x$.
* Delta: $k\, k' \longmapsto \delta(k, k')$ for a function constant $k : B_1 \to B_2$ and a literal
  $k'$ of type $B_1$.
* IdBase: $v : B \Rightarrow^\ell B \longmapsto v$ for a base type $B$.
* IdStar: $v : ? \Rightarrow^\ell ? \longmapsto v$.
* Succeed: $v : G \Rightarrow^{\ell_1} ? \Rightarrow^{\ell_2} G \longmapsto v$.
* Fail: $v : G_1 \Rightarrow^{\ell_1} ? \Rightarrow^{\ell_2} G_2 \longmapsto
  \mathrm{blame}_{G_2}\, \ell_2$ if $G_1 \ne G_2$.
* AppCast: $(v_1 : T_1 \to T_2 \Rightarrow^\ell T_3 \to T_4)\, v_2 \longmapsto
  v_1\, (v_2 : T_3 \Rightarrow^\ell T_1) : T_2 \Rightarrow^\ell T_4$.
* Ground: $v : T \Rightarrow^\ell ? \longmapsto v : T \Rightarrow^\ell G \Rightarrow^\ell ?$ if
  $T \ne ?$, $T \ne G$ and $T \sim G$.
* Expand: $v : ? \Rightarrow^\ell T \longmapsto v : ? \Rightarrow^\ell G \Rightarrow^\ell T$ if
  $T \ne ?$, $T \ne G$ and $T \sim G$.
* Cong: $F[f] \longmapsto F[f']$ for every frame $F$ if $f \longmapsto f'$.
* Blame: $F[\mathrm{blame}_{T_1}\, \ell] \longmapsto \mathrm{blame}_{T_2}\, \ell$ for every frame
  $F$ with $\vdash F : T_1 \Rightarrow T_2$.

The values are the constants, the abstractions, the values cast from one function type to
another, and the values cast from a ground type to the unknown type $?$; the ground types are
$\mathrm{int}$, $\mathrm{bool}$ and $? \to ?$. The frames are $\square\, g$ for a closed term $g$,
$v\, \square$ for a closed value $v$, and $\square : T_1 \Rightarrow^\ell T_2$; $F[f]$ fills the
hole of $F$ with $f$; and $\vdash F : T_1 \Rightarrow T_2$ holds when $g$ has some type $T$ and
$T_1 = T \to T_2$ for $F = \square\, g$, when $v$ has type $T_1 \to T_2$ for $F = v\, \square$,
and when $T_1 \sim T_2$ for $F = \square : T_1 \Rightarrow^\ell T_2$, with the typing of the cast
calculus in the empty context. Consistency $\sim$ relates $?$ to every type on either side, each
base type to itself, and two arrow types whose domains are consistent and whose codomains are
consistent.

Source: [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual
Typing* (§3, Figure 4)][siek2015refined], except what is derived here: rule Delta, as the source
has constants but no rule applying a function constant; the cases of the frame typing
$\vdash F : T_1 \Rightarrow T_2$, which rule Blame uses without spelling them out; the arbitrary
first label $\ell_1$ of rule Fail, which Figure 4 writes with $\ell_2$ on both casts; and the
restriction of reduction and frames to closed terms. -/
inductive Step {Prim : BaseTy → BaseTy → Type} (sig : ConstSignature Prim) :
    Tm Prim 0 → Tm Prim 0 → Prop
  /-- Rule Beta: an abstraction applied to a value substitutes the value into its body. -/
  | beta {A : GTy} {body : Tm Prim 1} {v : Tm Prim 0} (hv : IsValue v) :
      Step sig (.app (.lam A body) v) (body.instantiate v)
  /-- Rule Delta: a function constant applied to a literal of its input type gives its
  interpretation. -/
  | delta {A B : BaseTy} (k : Prim A B) (lit : Literal A) :
      Step sig (.app (.const (.prim k)) (.const (.literal lit)))
        (.const (.literal (sig.eval k lit)))
  /-- Rule IdBase: an identity cast at a base type vanishes. -/
  | idBase {v : Tm Prim 0} (hv : IsValue v) (b : BaseTy) (label : Nat) :
      Step sig (.cast v (.base (some b)) label (.base (some b))) v
  /-- Rule IdStar: an identity cast at the unknown type vanishes. -/
  | idStar {v : Tm Prim 0} (hv : IsValue v) (label : Nat) : Step sig (.cast v ⋆ label ⋆) v
  /-- Rule Succeed: projecting an injection to its own ground type removes both casts. -/
  | succeed {v : Tm Prim 0} {G : GTy} (hv : IsValue v) (hG : IsGround G) (label₁ label₂ : Nat) :
      Step sig (.cast (.cast v G label₁ ⋆) ⋆ label₂ G) v
  /-- Rule Fail: projecting an injection to another ground type blames the projection's label. -/
  | fail {v : Tm Prim 0} {G₁ G₂ : GTy} (hv : IsValue v) (hG₁ : IsGround G₁) (hG₂ : IsGround G₂)
      (hne : G₁ ≠ G₂) (label₁ label₂ : Nat) :
      Step sig (.cast (.cast v G₁ label₁ ⋆) ⋆ label₂ G₂) (.blame G₂ label₂)
  /-- Rule AppCast: applying a wrapped function casts the argument and the result. -/
  | appCast {v₁ v₂ : Tm Prim 0} (hv₁ : IsValue v₁) (hv₂ : IsValue v₂) (A B C D : GTy)
      (label : Nat) :
      Step sig (.app (.cast v₁ (.arr A B) label (.arr C D)) v₂)
        (.cast (.app v₁ (.cast v₂ C label A)) B label D)
  /-- Rule Ground: a cast to the unknown type from a type that is not ground goes through the
  ground type consistent with it. -/
  | ground {v : Tm Prim 0} {T G : GTy} (hv : IsValue v) (hG : IsGround G) (hT : T ≠ ⋆)
      (hTG : T ≠ G) (hc : Consistent T G) (label : Nat) :
      Step sig (.cast v T label ⋆) (.cast (.cast v T label G) G label ⋆)
  /-- Rule Expand: a cast from the unknown type to a type that is not ground goes through the
  ground type consistent with it. -/
  | expand {v : Tm Prim 0} {T G : GTy} (hv : IsValue v) (hG : IsGround G) (hT : T ≠ ⋆)
      (hTG : T ≠ G) (hc : Consistent T G) (label : Nat) :
      Step sig (.cast v ⋆ label T) (.cast (.cast v ⋆ label G) G label T)
  /-- Rule Cong: reduction takes place in the hole of a frame. -/
  | cong {f f' : Tm Prim 0} (F : Frame Prim) (h : Step sig f f') :
      Step sig (F.plug f) (F.plug f')
  /-- Rule Blame: blame in the hole of a frame becomes blame at the frame's type. -/
  | blame {F : Frame Prim} {T₁ T₂ : GTy} (hF : F.HasType T₁ T₂) (label : Nat) :
      Step sig (F.plug (.blame T₁ label)) (.blame T₂ label)

end CastCalculus

/-- **Cast insertion.** The judgment $\Gamma \vdash e \rightsquigarrow f : T$ says that the GTLC
term $e$, in the scope whose size is the length of the context $\Gamma$ (a list of gradual types),
has the gradual type $T$ and translates to the cast-calculus term $f$ in the same scope. A
constant translates to itself at its declared type, and a variable to itself at the type at its
de Bruijn index in $\Gamma$, counting from zero. An abstraction $\lambda x{:}A.\, e$ translates to
$\lambda x{:}A.\, f$ at type $A \to B$ when its body $e$ translates to $f$ at type $B$ in $\Gamma$
with $A$ prepended. An application $(e_1\, e_2)^\ell$ with label $\ell$ translates to
$(f_1 : T_1 \Rightarrow^\ell T_{11} \to T_{12})\, (f_2 : T_2 \Rightarrow^\ell T_{11})$ at type
$T_{12}$ when $e_1$ translates to $f_1$ at type $T_1$, $e_2$ translates to $f_2$ at type $T_2$,
function matching sends $T_1$ to $T_{11} \to T_{12}$, $T_2$ is consistent with $T_{11}$, and no
label occurs twice in $(e_1\, e_2)^\ell$. Function matching sends an arrow type to itself and the
unknown type $?$ to $? \to ?$, and is undefined on base types; consistency relates $?$ to every
type on either side, each base type to itself, and two arrow types whose domains are consistent
and whose codomains are consistent.

Source: [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual
Typing* (§3, Figure 4)][siek2015refined] for the rule for applications; the rules for constants,
variables and abstractions, which Figure 4 elides, are derived here, and the distinct labels
encode the source's remark that labels are unique (§3), as the GTLC typing does. -/
inductive CastInsertion {Prim : BaseTy → BaseTy → Type} :
    (Γ : List GTy) → Tm Prim Γ.length → CastCalculus.Tm Prim Γ.length → GTy → Prop
  /-- A constant translates to itself at its declared type. -/
  | const {Γ : List GTy} {A : GTy} (k : Const Prim A) : CastInsertion Γ (.const k) (.const k) A
  /-- A variable translates to itself at its type from the context. -/
  | var {Γ : List GTy} (i : Fin Γ.length) : CastInsertion Γ (.var i) (.var i) Γ[i]
  /-- An abstraction translates its body in the context extended by its annotation. -/
  | lam {Γ : List GTy} {A B : GTy} {e : Tm Prim (Γ.length + 1)}
      {f : CastCalculus.Tm Prim (Γ.length + 1)} (h : CastInsertion (A :: Γ) e f B) :
      CastInsertion Γ (.lam A e) (.lam A f) (.arr A B)
  /-- An application casts its function to the matched arrow type and its argument to the
  domain, both with the application's label. -/
  | app {Γ : List GTy} {e₁ e₂ : Tm Prim Γ.length} {f₁ f₂ : CastCalculus.Tm Prim Γ.length}
      {label : Nat} {T₁ T₂ T₁₁ T₁₂ : GTy} (h₁ : CastInsertion Γ e₁ f₁ T₁)
      (h₂ : CastInsertion Γ e₂ f₂ T₂) (hm : funMatch T₁ = some (T₁₁, T₁₂))
      (hc : Consistent T₂ T₁₁) (hl : (Tm.app label e₁ e₂).labels.Nodup) :
      CastInsertion Γ (.app label e₁ e₂)
        (.app (.cast f₁ T₁ label (.arr T₁₁ T₁₂)) (.cast f₂ T₂ label T₁₁)) T₁₂

variable {Prim : BaseTy → BaseTy → Type}

/-- **Evaluation of the GTLC.** For a constant signature, which interprets the function constants,
and a closed GTLC term $e$, the relation $e \Downarrow r$ says that $r$ is a result of the cast
calculus and that $\emptyset \vdash e \rightsquigarrow f : T$ and $f \longmapsto^* r$ for some
closed cast-calculus term $f$ and gradual type $T$. Here $\emptyset$ is the empty context,
$\emptyset \vdash e \rightsquigarrow f : T$ is cast insertion, $f \longmapsto^* r$ means that $f$
reaches $r$ in zero or more steps of reduction of the cast calculus with that signature, and the
results are the blame terms and the values: the constants, the abstractions, the values cast from
one function type to another, and the values cast from a ground type ($\mathrm{int}$,
$\mathrm{bool}$ or $? \to ?$) to the unknown type $?$.

Source: [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual
Typing* (§3, Figure 3)][siek2015refined]. -/
def Evaluates (sig : ConstSignature Prim) (e : Tm Prim 0) (r : CastCalculus.Tm Prim 0) : Prop :=
  CastCalculus.IsResult r ∧ ∃ (f : CastCalculus.Tm Prim 0) (T : GTy),
    CastInsertion [] e f T ∧ Relation.ReflTransGen (CastCalculus.Step sig) f r

/-- **Divergence of the GTLC.** For a constant signature, which interprets the function constants,
and a closed GTLC term $e$, the property $e \Uparrow$ says that
$\emptyset \vdash e \rightsquigarrow f : T$ for some closed cast-calculus term $f$ and gradual type
$T$, and that the reduction of $f$ does not terminate: there are closed terms
$f_0 = f, f_1, f_2, \ldots$ with $f_i \longmapsto f_{i+1}$ for every $i$. Here
$\emptyset \vdash e \rightsquigarrow f : T$ is cast insertion in the empty context, and
$\longmapsto$ is one step of reduction of the cast calculus with that signature.

Source: [J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, *Refined Criteria for Gradual
Typing* (§4.2)][siek2015refined], which writes $e \Uparrow$ for the divergence of $e$; its
reading through cast insertion and an infinite sequence of steps is derived here. -/
def Diverges (sig : ConstSignature Prim) (e : Tm Prim 0) : Prop :=
  ∃ (f : CastCalculus.Tm Prim 0) (T : GTy), CastInsertion [] e f T ∧
    ∃ s : ℕ → CastCalculus.Tm Prim 0, s 0 = f ∧ ∀ i, CastCalculus.Step sig (s i) (s (i + 1))

/-- **Cast insertion is defined exactly on the well-typed terms.** For every constant signature,
context $\Gamma$, GTLC term $e$ in the scope whose size is the length of $\Gamma$, and gradual type
$T$, there is a cast-calculus term $f$ with $\Gamma \vdash e \rightsquigarrow f : T$ by cast
insertion if and only if $\Gamma \vdash e : T$ in the GTLC typing, whose application rule likewise
requires distinct labels.

Source: derived here. -/
theorem exists_castInsertion_iff_hasType (sig : ConstSignature Prim) {Γ : List GTy}
    {e : Tm Prim Γ.length} {T : GTy} : (∃ f, CastInsertion Γ e f T) ↔ HasType sig Γ e T := by
  constructor
  · rintro ⟨f, h⟩
    induction h with
    | const k => exact .const k
    | var i => exact .var i
    | lam _ ih => exact .lam ih
    | app _ _ hm hc hl ih₁ ih₂ => exact .app ih₁ ih₂ hm hc hl
  · intro h
    induction h with
    | const k => exact ⟨_, .const k⟩
    | var i => exact ⟨_, .var i⟩
    | lam _ ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨_, .lam hf⟩
    | app _ _ hm hc hl ih₁ ih₂ =>
      obtain ⟨f₁, h₁⟩ := ih₁
      obtain ⟨f₂, h₂⟩ := ih₂
      exact ⟨_, .app h₁ h₂ hm hc hl⟩

/-- **Cast insertion preserves types.** If $\Gamma \vdash e \rightsquigarrow f : T$ by cast
insertion, then the cast-calculus term $f$ has the same type in the same context,
$\Gamma \vdash_C f : T$.

Source: derived here. -/
theorem CastInsertion.hasType_castCalculus {Γ : List GTy} {e : Tm Prim Γ.length}
    {f : CastCalculus.Tm Prim Γ.length} {T : GTy} (h : CastInsertion Γ e f T) :
    CastCalculus.HasType Γ f T := by
  induction h with
  | const k => exact .const k
  | var i => exact .var i
  | lam _ ih => exact .lam ih
  | @app _ _ _ _ _ _ T₁ _ _ _ _ _ hm hc _ ih₁ ih₂ =>
    refine .app (.cast ih₁ ?_) (.cast ih₂ hc)
    cases T₁ with
    | base b =>
      cases b with
      | none =>
        rw [funMatch_unknown, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact .unknown_left _
      | some b =>
        rw [funMatch_base] at hm
        cases hm
    | arr A B =>
      rw [funMatch_arr, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact Consistent.refl _

end Cslib.Languages.LambdaCalculus.GradualTyping
