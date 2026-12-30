/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/ProgramVerification/CoCStrongNormalization.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e): the statement of `consistency`, problem
`coc_strong_normalization`.
Copyright 2026 Lean FRO, LLC.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Kim Morrison (submitter)

Attribution and modification notice (Apache License 2.0, Section 4): the statement comes unchanged
from `WantedExt.TheoryOfComputation.CoCStrongNormalizationWanted`, where ATLAS had placed it in the
namespace below with its own docstring. The proof is ATLAS's. lean-eval ships no `NOTICE` file.
-/

module

public import CSLibExt.Languages.LambdaCalculus.CoC.Typing
import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Untyped.GraphModel
import Mathlib.Logic.Relation
import Mathlib.Logic.Small.Set
import MathlibExt.Order.ScottContinuity.GraphModel

/-!
# Consistency of the calculus of constructions with universes

The calculus of constructions with universes of `CSLibExt.Languages.LambdaCalculus.CoC.Typing` is
consistent: no closed term has the type `Π (P : Prop). P` (`consistency`).
-/

namespace MathlibExt.TheoryOfComputation.CoCStrongNormalizationWanted
namespace ProgramVerification
namespace CoCStrongNormalization

noncomputable section

open Set MathlibExt.Order.ScottContinuity.GraphModel
open Cslib.LambdaCalculus.LocallyNameless.Untyped.GraphModel (consEnv scottContinuous_eval
  scottContinuous_consEnv_left scottContinuous_consEnv_right)

/-! ### Values and their points -/

/-- A code: a set of natural numbers, that is, an element of Scott's graph model. -/
private abbrev Code := Set Nat

/-- The values of the interpretation: a placeholder, the truth values of propositions, families of
pairs of a code and a value, and functions on such families. -/
private inductive Value : Type 1 where
  /-- The placeholder that stands where a proof would have a value. -/
  | star
  /-- The truth value of the proposition `p`. -/
  | truth (p : Prop)
  /-- The family `e` of pairs of a code and a value. -/
  | box (I : Type) (e : I → Code × Value)
  /-- A function on `A`, given by values `f i` at the members `e i` of the family `e`. No relation
  between `A`, `e` and `f` is required; `mkFn` gives the functions that the interpretation
  uses. -/
  | fn (A : Value) (I : Type) (e : I → Code × Value) (f : I → Value)

/-- The default value is `star`. -/
private instance instInhabitedValue : Inhabited Value := ⟨.star⟩

/-- A point: a pair of a code and a value, called the code and the value of the point. -/
private abbrev Point := Code × Value

/-- An environment: a point for each de Bruijn index. -/
private abbrev Env := Nat → Point

/-- The points of a value: for the truth value of $p$, all points with the value `star` if $p$ holds
and none otherwise; for a family, its members with a value other than `star`; for `star` and for a
function, none. -/
private def elems : Value → Set Point
  | .truth p => {x | p ∧ x.2 = .star}
  | .box _ e => {x | x ∈ range e ∧ x.2 ≠ .star}
  | _ => ∅

/-- The points of a value form a small set. -/
private instance instSmallElems (A : Value) : Small.{0} (elems A) := by
  cases A with
  | truth p =>
    apply small_subset (s := range (fun d : Code => (d, Value.star)))
    rintro ⟨x, v⟩ ⟨_, rfl⟩
    exact ⟨x, rfl⟩
  | box I e => exact small_subset (s := range e) fun _ h => h.1
  | star | fn => exact inferInstanceAs (Small.{0} (∅ : Set Point))

open scoped Classical in
/-- The encoding of a set of points: the family of its members if the set is small, and `star`
otherwise. -/
private def encode (s : Set Point) : Value :=
  if _ : Small.{0} s then .box (Shrink.{0} s) (fun i => ((equivShrink s).symm i).val) else .star

/-- A small set of points with values other than `star` is the set of points of its encoding. -/
private theorem elems_encode (s : Set Point) [Small.{0} s] (h : ∀ x ∈ s, x.2 ≠ .star) :
    elems (encode s) = s := by
  rw [encode, dite_eq_left (inferInstance : Small.{0} s)]
  ext x
  constructor
  · rintro ⟨⟨i, rfl⟩, _⟩
    exact Subtype.property _
  · intro hx
    exact ⟨⟨equivShrink s ⟨x, hx⟩, by simp⟩, h x hx⟩

/-- The encoding of a small set of points is not `star`. -/
private theorem encode_ne_star (s : Set Point) [Small.{0} s] : encode s ≠ .star := by
  rw [encode, dite_eq_left (inferInstance : Small.{0} s)]
  simp

/-- The restriction of the function $f$ to the points of $A$, as a value. -/
private def mkFn (A : Value) (f : Point → Value) : Value :=
  let e := fun i : Shrink.{0} (elems A) => ((equivShrink (elems A)).symm i).val
  .fn A _ e (fun i => f (e i))

/-- If `mkFn A f` and `mkFn B g` are equal, then $A = B$ and $f$ and $g$ agree on the points of
$A$. -/
private theorem mkFn_inj {A B : Value} {f g : Point → Value} (h : mkFn A f = mkFn B g) :
    A = B ∧ ∀ x ∈ elems A, f x = g x := by
  have ha : A = B := (Value.fn.inj h).1
  subst B
  refine ⟨rfl, fun x hx => ?_⟩
  have hh := eq_of_heq (Value.fn.inj h).2.2.2
  simpa using congrFun hh (equivShrink (elems A) ⟨x, hx⟩)

/-- If $f$ and $g$ agree on the points of $A$, then `mkFn A f` and `mkFn A g` are equal. -/
private theorem mkFn_congr {A : Value} {f g : Point → Value} (h : ∀ x ∈ elems A, f x = g x) :
    mkFn A f = mkFn A g := by
  unfold mkFn
  dsimp only
  congr 1
  funext i
  exact h _ (Subtype.property _)

/-- The values $F(f)$ for all functions $f$ with $f(x) \in T(x)$ at every point $x$ of $A$. -/
private def sectionImage (A : Value) (T : Point → Set Value) (F : (Point → Value) → Value) :
    Set Value :=
  {v | ∃ f, (∀ x ∈ elems A, f x ∈ T x) ∧ v = F f}

/-- If $T(x)$ is small for every point $x$ of $A$, and $F(f)$ depends only on the values of $f$ at
the points of $A$, then `sectionImage A T F` is small. -/
private theorem small_sectionImage (A : Value) (T : Point → Set Value) (F : (Point → Value) → Value)
    (hs : ∀ x ∈ elems A, Small.{0} (T x))
    (he : ∀ f g, (∀ x ∈ elems A, f x = g x) → F f = F g) : Small.{0} (sectionImage A T F) := by
  classical
  have : ∀ x : elems A, Small.{0} (T x.val) := fun x => hs x x.property
  let L := (x : elems A) → T x.val
  let liftF (f : L) (x : Point) : Value := if h : x ∈ elems A then (f ⟨x, h⟩).val else .star
  apply small_of_injective_of_exists (fun f : L => F (liftF f)) Subtype.val_injective
  rintro ⟨_, f, hf, rfl⟩
  exact ⟨fun x => ⟨f x, hf x x.property⟩, he _ _ fun x hx => by simp [liftF, hx]⟩

/-- The functions on $A$ that the code $d$ tracks, for a family $B$ of values: the values `mkFn A f`
for all $f$ such that, at every point $x$ of $A$ with code $c$, the pair of $d$ applied to $c$ and
of $f(x)$ is a point of $B(x)$. -/
private def trackedFns (A : Value) (B : Point → Value) (d : Code) : Set Value :=
  sectionImage A (fun x => {v | (app d x.1, v) ∈ elems (B x)}) (mkFn A)

/-- The functions that a code tracks form a small set. -/
private instance instSmallTrackedFns (A : Value) (B : Point → Value) (d : Code) :
    Small.{0} (trackedFns A B d) := by
  apply small_sectionImage
  · intro x _
    apply small_subset (s := Prod.snd '' elems (B x))
    exact fun v hv => ⟨(_, v), hv, rfl⟩
  · exact fun _ _ h => mkFn_congr h

/-- The pairs of a code and a function on $A$ that this code tracks, for the family $B$. -/
private def piSet (A : Value) (B : Point → Value) : Set Point :=
  {x | x.2 ∈ trackedFns A B x.1}

/-- The set `piSet A B` is small. -/
private instance instSmallPiSet (A : Value) (B : Point → Value) : Small.{0} (piSet A B) := by
  apply small_of_injective_of_exists
    (fun p : (d : Code) × trackedFns A B d => (p.1, p.2.val)) Subtype.val_injective
  exact fun x => ⟨⟨x.val.1, x.val.2, x.property⟩, rfl⟩

/-- The dependent product of the family $B$ over $A$, as a value: the encoding of `piSet A B`. -/
private def piValue (A : Value) (B : Point → Value) : Value := encode (piSet A B)

/-- The points of `piValue A B` are the members of `piSet A B`. -/
private theorem elems_piValue (A : Value) (B : Point → Value) :
    elems (piValue A B) = piSet A B := by
  apply elems_encode
  rintro ⟨d, v⟩ ⟨f, _, rfl⟩
  simp [mkFn]

/-- If the families $B$ and $C$ agree at the points of $A$, then their dependent products over $A$
are equal. -/
private theorem piValue_congr {A : Value} {B C : Point → Value} (h : ∀ x ∈ elems A, B x = C x) :
    piValue A B = piValue A C := by
  apply congrArg encode
  ext x
  simp only [piSet, mem_ofPred_eq, trackedFns, sectionImage]
  constructor <;> rintro ⟨f, hf, rfl'⟩ <;> refine ⟨f, ?_, rfl'⟩ <;> intro y hy
  · rw [← h y hy]
    exact hf y hy
  · rw [h y hy]
    exact hf y hy

/-! ### Codes of sorts, products and terms -/

/-- The rank of a sort: $0$ for $\mathrm{Prop}$ and $i + 1$ for $\mathrm{Type}_i$. -/
private def rank : Srt → Nat
  | .prop => 0
  | .type i => i + 1

/-- The code of a sort of rank $r$: the set $\{\langle 0, r\rangle\}$ if $r = 0$, and the set
$\{\langle 0, r\rangle, \langle 2, \langle 0, 0\rangle\rangle\}$ if $r > 0$, where
$\langle m, n\rangle$ is `Nat.pair m n`. -/
private def sortCode (s : Srt) : Code :=
  {n | n.unpair = (0, rank s) ∨ (0 < rank s ∧ n.unpair = (2, Nat.pair 0 0))}

/-- The default of a code $a$: the set of all $n$ with $\langle 2, n\rangle \in a$, where
$\langle m, n\rangle$ is `Nat.pair m n`. -/
private def defaultCode (a : Code) : Code := {n | Nat.pair 2 n ∈ a}

/-- The code of a product with domain $a$ and codomain $b$: all $\langle 1, n\rangle$ with
$n \in a$, all $\langle 3, n\rangle$ with $n \in b$, and all $\langle 2, \langle k, m\rangle\rangle$
with $\langle k, \langle 2, m\rangle\rangle \in b$, where $\langle m, n\rangle$ is
`Nat.pair m n`. -/
private def piCode (a b : Code) : Code :=
  {n | (n.unpair.1 = 1 ∧ n.unpair.2 ∈ a) ∨
    (n.unpair.1 = 3 ∧ n.unpair.2 ∈ b) ∨
    (n.unpair.1 = 2 ∧ Nat.pair n.unpair.2.unpair.1 (Nat.pair 2 n.unpair.2.unpair.2) ∈ b)}

/-- Different sorts have different codes. -/
private theorem sortCode_injective : Function.Injective sortCode := by
  intro s t h
  have hm : Nat.pair 0 (rank s) ∈ sortCode t :=
    h ▸ (by simp [sortCode, Nat.unpair_pair] : Nat.pair 0 (rank s) ∈ sortCode s)
  simp [sortCode, Nat.unpair_pair] at hm
  cases s <;> cases t <;> simp_all [rank]

/-- The code of a sort is not the code of a product. -/
private theorem sortCode_ne_piCode (s : Srt) (a b : Code) : sortCode s ≠ piCode a b := by
  intro h
  have hm : Nat.pair 0 (rank s) ∈ sortCode s := by simp [sortCode, Nat.unpair_pair]
  rw [h] at hm
  simp [piCode, Nat.unpair_pair] at hm

/-- The code of a product determines the codes of its domain and codomain. -/
private theorem piCode_inj {a b c d : Code} (h : piCode a b = piCode c d) : a = c ∧ b = d := by
  constructor
  · ext n
    simpa [piCode, Nat.unpair_pair] using Set.ext_iff.mp h (Nat.pair 1 n)
  · ext n
    simpa [piCode, Nat.unpair_pair] using Set.ext_iff.mp h (Nat.pair 3 n)

/-- The default of the code of a product with codomain $b$, applied to $x$, is the default of the
code `app b x`. -/
@[simp] private theorem app_defaultCode_piCode (a b x : Code) :
    app (defaultCode (piCode a b)) x = defaultCode (app b x) := by
  ext n
  simp [defaultCode, mem_app, piCode, Nat.unpair_pair]

/-- The default of the code of $\mathrm{Prop}$ is the empty code. -/
@[simp] private theorem defaultCode_sortCode_prop : defaultCode (sortCode .prop) = ∅ := by
  ext
  simp [defaultCode, sortCode, rank, Nat.unpair_pair]

/-- The default of the code of $\mathrm{Type}_i$ is the code of $\mathrm{Prop}$. -/
@[simp] private theorem defaultCode_sortCode_type (i : Nat) :
    defaultCode (sortCode (.type i)) = sortCode .prop := by
  ext n
  have h : n = Nat.pair 0 0 ↔ n.unpair = (0, 0) :=
    ⟨by rintro rfl; exact Nat.unpair_pair _ _, fun h => by
      simpa [h] using (Nat.pair_unpair n).symm⟩
  simp [defaultCode, sortCode, rank, Nat.unpair_pair, h]

/-- The active codes: the codes of sorts, and the codes of products whose codomain, applied to the
default of the domain, is active. All other codes are called inactive. -/
private inductive Active : Code → Prop
  | sort (s : Srt) : Active (sortCode s)
  | pi {a b : Code} : Active (app b (defaultCode a)) → Active (piCode a b)

/-- The code of a product is active if and only if its codomain, applied to the default of its
domain, is active. -/
private theorem active_piCode_iff {a b : Code} :
    Active (piCode a b) ↔ Active (app b (defaultCode a)) := by
  refine ⟨fun h => ?_, .pi⟩
  generalize he : piCode a b = d at h
  cases h with
  | sort s => exact (sortCode_ne_piCode s a b he.symm).elim
  | pi hx =>
    obtain ⟨rfl, rfl⟩ := piCode_inj he
    exact hx

/-- The empty code is not active. -/
private theorem not_active_empty : ¬ Active ∅ := by
  have h : ∀ a b, piCode a b = ∅ → b = ∅ := by
    intro a b e
    ext n
    simpa [piCode, Nat.unpair_pair] using Set.ext_iff.mp e (Nat.pair 3 n)
  intro ha
  generalize he : (∅ : Code) = d at ha
  induction ha with
  | sort s =>
    have := Set.ext_iff.mp he (Nat.pair 0 (rank s))
    simp [sortCode, Nat.unpair_pair] at this
  | @pi a b _ ih =>
    have hb := h a b he.symm
    apply ih
    rw [hb]
    ext
    simp [mem_app]

/-- A valuation by codes: a code for each de Bruijn index. -/
private abbrev CodeEnv := Nat → Code

/-- The code of a term under a valuation $\rho$ by codes. A variable has the code that $\rho$ gives
to it, and a sort the code `sortCode`. The code of an application is the application of the graph
model to the codes of the two terms. The code of an abstraction is the graph of the code of its body
as a function of the code of the bound variable; its type annotation is ignored. The code of a
product is `piCode` of the code of its domain and of the graph of the code of its codomain as a
function of the code of the bound variable. -/
private def code : Tm → CodeEnv → Code
  | .var i, ρ => ρ i
  | .srt s, _ => sortCode s
  | .app f a, ρ => app (code f ρ) (code a ρ)
  | .lam _ t, ρ => graph (fun x => code t (consEnv x ρ))
  | .pi A B, ρ => piCode (code A ρ) (graph (fun x => code B (consEnv x ρ)))

/-- The code of a product is a Scott-continuous function of the pair of its domain and codomain. -/
private theorem scottContinuous_piCode :
    ScottContinuous (fun p : Code × Code => piCode p.1 p.2) := by
  refine ScottContinuous.of_map_sSup fun d _ _ => ?_
  ext n
  simp [piCode, Prod.fst_sSup, Prod.snd_sSup]
  grind

/-- A map from a complete lattice into a power of $P(\omega)$ is Scott-continuous if all its
components are. -/
private theorem scottContinuous_pi {α ι : Type} [CompleteLattice α] {F : α → ι → Code}
    (hf : ∀ i, ScottContinuous fun x => F x i) : ScottContinuous F := by
  refine ScottContinuous.of_map_sSup fun d hn hd => ?_
  funext i
  simp only [(hf i).map_sSup hn hd, sSup_image, iSup_apply]

/-- The code of a term is a Scott-continuous function of the valuation of its variables. -/
private theorem scottContinuous_code (t : Tm) : ScottContinuous (code t) := by
  have bind (b : Tm) (hb : ScottContinuous (code b)) :
      ScottContinuous fun ρ : CodeEnv => graph fun x => code b (consEnv x ρ) := by
    have hg : ScottContinuous graph := ScottContinuous.of_map_sSup fun d _ _ => by
      rw [graph_sSup, sSup_eq_sUnion, sUnion_image]
    exact (scottContinuous_pi (F := fun ρ x => code b (consEnv x ρ))
      fun x => (scottContinuous_consEnv_right x).comp hb).comp hg
  induction t with
  | var i => exact scottContinuous_eval i
  | srt s => exact ScottContinuous.const (sortCode s)
  | app f a hf ha => exact (hf.prodMk ha).comp scottContinuous_app
  | lam A b _ hb => exact bind b hb
  | pi A B ha hb => exact (ha.prodMk (bind B hb)).comp scottContinuous_piCode

/-- The graph of the code of $t$ as a function of the code of the variable $0$, applied to $x$, is
the code of $t$ for the code $x$ of this variable. -/
@[simp] private theorem app_graph_code (t : Tm) (ρ : CodeEnv) (x : Code) :
    app (graph fun y => code t (consEnv y ρ)) x = code t (consEnv x ρ) :=
  congrFun (app_graph ((scottContinuous_consEnv_left ρ).comp (scottContinuous_code t))) x

/-! ### Shapes -/

/-- The encoding of the set of the points of $a$ whose code lies in $X$. -/
private def restrict (X : Set Code) (a : Value) : Value := encode {x | x ∈ elems a ∧ x.1 ∈ X}

/-- The points of a dependent product restricted to $X$ are the members of `piSet A B` whose code
lies in $X$. -/
private theorem elems_restrict_piValue (X : Set Code) (A : Value) (B : Point → Value) :
    elems (restrict X (piValue A B)) = {x | x ∈ piSet A B ∧ x.1 ∈ X} := by
  unfold restrict
  rw [elems_encode, elems_piValue]
  intro x hx
  have h := hx.1
  rw [elems_piValue] at h
  obtain ⟨f, _, hf⟩ := h
  rw [hf]
  simp [mkFn]

/-- A shape: a set of codes and a small set of values other than `star`, such that all points of
these values have their code in the given set. -/
private structure Shape where
  /-- The codes of the shape. -/
  carrier : Set Code
  /-- The values of the shape. -/
  values : Set Value
  small : Small.{0} values
  ne_star : ∀ a ∈ values, a ≠ .star
  fst_mem : ∀ a ∈ values, ∀ x ∈ elems a, x.1 ∈ carrier

attribute [instance] Shape.small

/-- The trivial shape: all codes, and the truth values. -/
private def trivialShape : Shape where
  carrier := univ
  values := range Value.truth
  small := inferInstance
  ne_star := by
    rintro _ ⟨p, rfl⟩
    simp
  fst_mem := by
    intros
    trivial

/-- The codes that, applied to any $x \in X$, give a code in $Y(x)$. -/
private def arrow (X : Set Code) (Y : Code → Set Code) : Set Code :=
  {f | ∀ x ∈ X, app f x ∈ Y x}

/-- The shape of a product, for a domain of shape $X$ and a codomain of shape $Y(c)$ at each code
$c$. Its codes are those that, applied to any code $c$ of $X$, give a code of $Y(c)$. Its values are
the dependent products, restricted to these codes, of the families that send every point of a value
of $X$, with code $c$, to a value of $Y(c)$. -/
private def prodShape (X : Shape) (Y : Code → Shape) : Shape :=
  let C := arrow X.carrier fun x => (Y x).carrier
  let G := fun a => sectionImage a (fun x => (Y x.1).values) (fun b => restrict C (piValue a b))
  { carrier := C
    values := ⋃ a ∈ X.values, G a
    small := by
      have h : ∀ a, Small.{0} (G a) := fun a => small_sectionImage _ _ _
        (fun _ _ => Shape.small _) (fun _ _ h => congrArg _ (piValue_congr h))
      infer_instance
    ne_star := by
      intro v hv
      obtain ⟨a, _, b, _, rfl⟩ := mem_iUnion₂.mp hv
      exact encode_ne_star _
    fst_mem := by
      intro v hv x hx
      obtain ⟨a, _, b, _, rfl⟩ := mem_iUnion₂.mp hv
      rw [elems_restrict_piValue] at hx
      exact hx.2 }

/-- If $Y$ and $Z$ agree at the codes of $X$, then `prodShape X Y` and `prodShape X Z` are equal. -/
private theorem prodShape_congr {X : Shape} {Y Z : Code → Shape} (h : ∀ x ∈ X.carrier, Y x = Z x) :
    prodShape X Y = prodShape X Z := by
  have hc : arrow X.carrier (fun x => (Y x).carrier) =
      arrow X.carrier (fun x => (Z x).carrier) := by
    ext f
    constructor <;> intro hf x hx <;> dsimp only
    · rw [← h x hx]
      exact hf x hx
    · rw [h x hx]
      exact hf x hx
  unfold prodShape
  dsimp only
  congr 1
  rw [hc]
  ext v
  simp only [mem_iUnion]
  constructor <;> rintro ⟨a, ha, b, hb, he⟩ <;> refine ⟨a, ha, b, ?_, he⟩ <;> intro x hx <;>
    dsimp only
  · rw [← h _ (X.fst_mem a ha x hx)]
    exact hb x hx
  · rw [h _ (X.fst_mem a ha x hx)]
    exact hb x hx

/-- The points of a relation $R$ between codes and shapes: the pairs of a code $d$ and a value of a
shape that $R$ relates to $d$. -/
private def shapePoints (R : Code → Shape → Prop) : Set Point :=
  {x | ∃ X, R x.1 X ∧ x.2 ∈ X.values}

/-- If $R$ relates every code to at most one shape, then its points form a small set. -/
private theorem small_shapePoints {R : Code → Shape → Prop} (h : ∀ d X Y, R d X → R d Y → X = Y) :
    Small.{0} (shapePoints R) := by
  let S := {d | ∃ X, R d X}
  let f (d : S) := d.property.choose
  apply small_of_injective_of_exists
    (fun p : (d : S) × (f d).values => (p.1.val, p.2.val)) Subtype.val_injective
  rintro ⟨⟨d, v⟩, X, hx, hv⟩
  let y : S := ⟨d, X, hx⟩
  have he : X = f y := h d _ _ hx y.property.choose_spec
  exact ⟨⟨y, v, he ▸ hv⟩, rfl⟩

/-- The shape of the universe given by a relation $R$ between codes and shapes that relates every
code to at most one shape: its codes are those that $R$ relates to some shape, and its only value is
the encoding of the points of $R$. -/
private def univShape (R : Code → Shape → Prop) (h : ∀ d X Y, R d X → R d Y → X = Y) : Shape :=
  have hs := small_shapePoints h
  { carrier := {d | ∃ X, R d X}
    values := {encode (shapePoints R)}
    small := inferInstance
    ne_star := by
      rintro _ rfl
      exact encode_ne_star _
    fst_mem := by
      rintro _ rfl x hx
      rw [elems_encode (shapePoints R) (fun _ ⟨X, _, hv⟩ => X.ne_star _ hv)] at hx
      obtain ⟨X, hx, _⟩ := hx
      exact ⟨X, hx⟩ }

/-- The code $d$ has the shape $X$ at level $n$, for given shapes $U$ of the sorts. An inactive code
has the trivial shape. The code of a sort $s$ of rank less than $n$ has the shape $U(s)$. An active
code of a product, with a domain of shape $X$ and a codomain that has the shape $Y(c)$ when applied
to any code $c$ of $X$, has the shape `prodShape X Y`. -/
private inductive HasShape (U : Srt → Shape) (n : Nat) : Code → Shape → Prop
  | base {d} : ¬ Active d → HasShape U n d trivialShape
  | sort {s} : rank s < n → HasShape U n (sortCode s) (U s)
  | pi {a b X Y} : Active (piCode a b) → HasShape U n a X →
      (∀ x ∈ X.carrier, HasShape U n (app b x) (Y x)) → HasShape U n (piCode a b) (prodShape X Y)

variable {U W : Srt → Shape} {n m : Nat} {d : Code} {X : Shape}

/-- For given shapes of the sorts, a code has at most one shape at each level. -/
private theorem HasShape.unique (h : HasShape U n d X) : ∀ Y, HasShape U n d Y → X = Y := by
  induction h with
  | base h =>
    rintro _ g
    cases g with
    | base => rfl
    | sort => exact (h (.sort _)).elim
    | pi ha => exact (h ha).elim
  | @sort s hs =>
    intro Y g
    generalize he : sortCode s = e at g
    cases g with
    | base h => exact (h (he ▸ Active.sort s)).elim
    | sort => rw [sortCode_injective he]
    | pi => exact (sortCode_ne_piCode _ _ _ he).elim
  | @pi a b A B ha _ _ ia ib =>
    intro Y g
    generalize he : piCode a b = e at g
    cases g with
    | base h => exact (h (he ▸ ha)).elim
    | sort => exact (sortCode_ne_piCode _ _ _ he.symm).elim
    | pi _ hA hB =>
      obtain ⟨rfl, rfl⟩ := piCode_inj he
      cases ia _ hA
      exact prodShape_congr fun x hx => ib x hx _ (hB x hx)

/-- A shape of a code at level $n$ is also its shape at every level $m \ge n$, for any shapes of the
sorts that agree with the given ones on the sorts of rank less than $n$. -/
private theorem HasShape.mono (h : HasShape U n d X) (le : n ≤ m)
    (eq : ∀ s, rank s < n → U s = W s) : HasShape W m d X := by
  induction h with
  | base h => exact .base h
  | @sort s h =>
    rw [eq s h]
    exact .sort (Nat.lt_of_lt_of_le h le)
  | pi h _ _ ia ib => exact .pi h ia ib

/-! ### The shapes of sorts -/

/-- The relation between the codes of the types in a sort of rank $n$ and their shapes, for given
shapes $U$ of the sorts: for $n = 0$ it relates every inactive code to the trivial shape, and for
$n > 0$ every active code to its shapes at level $n$. -/
private def LevelShape (U : Srt → Shape) (n : Nat) (d : Code) (X : Shape) : Prop :=
  if n = 0 then ¬ Active d ∧ X = trivialShape else Active d ∧ HasShape U n d X

/-- The relation `LevelShape` relates every code to at most one shape. -/
private theorem levelShape_unique (U : Srt → Shape) (n : Nat) :
    ∀ d X Y, LevelShape U n d X → LevelShape U n d Y → X = Y := by
  intro d X Y h g
  unfold LevelShape at h g
  split at h <;> rename_i e <;> simp only [e, ↓reduceIte] at g
  · exact h.2.trans g.2.symm
  · exact h.2.unique _ g.2

/-- The shapes of the sorts of rank less than $n$, by recursion on $n$: a sort of rank $k < n$ has
the shape of the universe given by `LevelShape` at $k$ for the shapes of the sorts of rank less than
$k$. All other sorts get the trivial shape. -/
private def sortShapes (n : Nat) : Srt → Shape :=
  match n with
  | 0 => fun _ => trivialShape
  | k + 1 => fun s =>
    if rank s = k then univShape (LevelShape (sortShapes k) k) (levelShape_unique _ _)
    else sortShapes k s

/-- The shape of a sort $s$ of rank $r$: the one given by `sortShapes` for $n = r + 1$. -/
private def sortShape (s : Srt) : Shape := sortShapes (rank s + 1) s

/-- If the rank of the sort $s$ is less than $n$, then `sortShapes n` gives $s$ its shape. -/
private theorem sortShapes_eq (s : Srt) (hn : rank s < n) : sortShapes n s = sortShape s := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : rank s = k
    · unfold sortShape
      rw [h]
    · simp only [sortShapes, ite_eq_right h]
      exact ih (by omega)

/-- At level $n$, the relation `LevelShape` is the same for the shapes `sortShapes n` as for the
shapes `sortShape` of all sorts. -/
private theorem levelShape_sortShapes (n : Nat) :
    LevelShape (sortShapes n) n = LevelShape sortShape n := by
  funext d X
  unfold LevelShape
  split
  · rfl
  · apply propext
    exact and_congr_right fun _ => ⟨fun h => h.mono le_rfl (fun s => sortShapes_eq s),
      fun h => h.mono le_rfl (fun s hs => (sortShapes_eq s hs).symm)⟩

/-- The value of a sort: the encoding of the points of `LevelShape` at its rank, for the shapes
`sortShape` of all sorts. -/
private def sortValue (s : Srt) : Value := encode (shapePoints (LevelShape sortShape (rank s)))

/-- The shape of a sort is that of the universe given by `LevelShape` at its rank, for the shapes
`sortShape` of all sorts. -/
private theorem sortShape_eq (s : Srt) :
    sortShape s = univShape (LevelShape sortShape (rank s)) (levelShape_unique _ _) := by
  change sortShapes (rank s + 1) s = _
  simp only [sortShapes, ↓reduceIte, levelShape_sortShapes]

/-- The codes of the shape of a sort are those that `LevelShape` at its rank, for the shapes
`sortShape` of all sorts, relates to some shape. -/
private theorem mem_carrier_sortShape (s : Srt) (d : Code) :
    d ∈ (sortShape s).carrier ↔ ∃ X, LevelShape sortShape (rank s) d X := by
  rw [sortShape_eq]
  rfl

/-- The only value in the shape of a sort is the value of the sort. -/
private theorem values_sortShape (s : Srt) : (sortShape s).values = {sortValue s} := by
  rw [sortShape_eq]
  rfl

/-- The points of the value of a sort are those of `LevelShape` at its rank, for the shapes
`sortShape` of all sorts. -/
private theorem elems_sortValue (s : Srt) :
    elems (sortValue s) = shapePoints (LevelShape sortShape (rank s)) := by
  have := small_shapePoints (levelShape_unique sortShape (rank s))
  exact elems_encode _ (fun _ ⟨X, _, hv⟩ => X.ne_star _ hv)

open scoped Classical in
/-- The shape of a code: a shape that it has at some level for the shapes `sortShape` of the sorts,
and the trivial shape if there is none. -/
private def shapeOf (d : Code) : Shape :=
  if h : ∃ X, ∃ n, HasShape sortShape n d X then h.choose else trivialShape

/-- The codes of the shape of $d$. -/
private abbrev carrierOf (d : Code) : Set Code := (shapeOf d).carrier

/-- If a code has the shape $X$ at some level, for the shapes `sortShape` of the sorts, then $X$ is
its shape. -/
private theorem HasShape.shapeOf_eq (h : HasShape sortShape n d X) : shapeOf d = X := by
  have e : ∃ X, ∃ n, HasShape sortShape n d X := ⟨X, n, h⟩
  rw [shapeOf, dite_eq_left e]
  obtain ⟨m, hm⟩ := e.choose_spec
  exact (hm.mono (le_max_left m n) (W := sortShape) (fun _ _ => rfl)).unique _
    (h.mono (le_max_right m n) (fun _ _ => rfl))

/-- The shape of the code of a sort is the shape of the sort. -/
@[simp] private theorem shapeOf_sortCode (s : Srt) : shapeOf (sortCode s) = sortShape s :=
  (HasShape.sort (U := sortShape) (Nat.lt_succ_self (rank s))).shapeOf_eq

/-- An inactive code has the trivial shape. -/
private theorem shapeOf_of_not_active (h : ¬ Active d) : shapeOf d = trivialShape :=
  (HasShape.base (U := sortShape) (n := 0) h).shapeOf_eq

/-- The code $a$ is in the sort $s$: it is one of the codes of the shape of $s$. -/
private abbrev HasSort (s : Srt) (a : Code) : Prop := a ∈ (sortShape s).carrier

variable {s t u : Srt} {a b : Code}

/-- A code in a sort of rank $n$ has its shape at level $n$, for the shapes `sortShape` of the
sorts. -/
private theorem hasShape_of_hasSort (h : HasSort s a) :
    HasShape sortShape (rank s) a (shapeOf a) := by
  obtain ⟨X, hx⟩ := (mem_carrier_sortShape s a).mp h
  have g : HasShape sortShape (rank s) a X := by
    unfold LevelShape at hx
    split at hx
    · rw [hx.2]
      exact .base hx.1
    · exact hx.2
  rw [g.shapeOf_eq]
  exact g

/-- The codes in $\mathrm{Prop}$ are the inactive codes. -/
private theorem hasSort_prop_iff : HasSort .prop a ↔ ¬ Active a := by
  change a ∈ (sortShape .prop).carrier ↔ _
  simp [mem_carrier_sortShape, LevelShape, rank]

/-- The codes in $\mathrm{Type}_i$ are the active codes that have a shape at level $i + 1$, for the
shapes `sortShape` of the sorts. -/
private theorem hasSort_type_iff {i : Nat} :
    HasSort (.type i) a ↔ Active a ∧ ∃ X, HasShape sortShape (i + 1) a X := by
  change a ∈ (sortShape (.type i)).carrier ↔ _
  simp [mem_carrier_sortShape, LevelShape, rank]

/-- If the sort $s$ has the type $t$ by `Ax`, then the code of $s$ is in the sort $t$. -/
private theorem hasSort_sortCode (h : Ax s t) : HasSort t (sortCode s) := by
  cases h
  · exact hasSort_type_iff.mpr ⟨.sort _, _, .sort (by simp [rank])⟩
  · exact hasSort_type_iff.mpr ⟨.sort _, _, .sort (by simp [rank])⟩

/-- The points of the value of a sort $s$ are the pairs of a code $d$ in $s$ and a value of the
shape of $d$. -/
private theorem mem_elems_sortValue_iff (s : Srt) (d : Code) (v : Value) :
    (d, v) ∈ elems (sortValue s) ↔ HasSort s d ∧ v ∈ (shapeOf d).values := by
  rw [elems_sortValue]
  unfold HasSort
  rw [mem_carrier_sortShape]
  have aux {X} (h : LevelShape sortShape (rank s) d X) : shapeOf d = X := by
    unfold LevelShape at h
    split at h
    · exact (shapeOf_of_not_active h.1).trans h.2.symm
    · exact h.2.shapeOf_eq
  constructor
  · rintro ⟨X, h, hv⟩
    exact ⟨⟨X, h⟩, by rw [aux h]; exact hv⟩
  · rintro ⟨⟨X, h⟩, hv⟩
    exact ⟨X, h, by rw [← aux h]; exact hv⟩

/-- If a code has the shape $X$ at some level, for the shapes `sortShape` of the sorts, then its
default is one of the codes of $X$. -/
private theorem HasShape.defaultCode_mem (h : HasShape sortShape n d X) :
    defaultCode d ∈ X.carrier := by
  induction h with
  | base => trivial
  | @sort s _ =>
    cases s with
    | prop =>
      rw [defaultCode_sortCode_prop]
      exact hasSort_prop_iff.mpr not_active_empty
    | type i =>
      rw [defaultCode_sortCode_type]
      exact hasSort_type_iff.mpr ⟨.sort _, _, .sort (by simp [rank])⟩
  | pi _ _ _ _ ih =>
    intro x hx
    rw [app_defaultCode_piCode]
    exact ih x hx

/-- Let $(s, t, u)$ be a product rule, let the code $a$ be in $s$, and let $b$ applied to any code
$x$ of the shape of $a$ be in $t$. Then the code `piCode a b` is in $u$. The codes of its shape are
those that, applied to any such $x$, give a code of the shape of $b$ applied to $x$. If it is
active, then its shape is the `prodShape` of the shapes of $a$ and of $b$ applied to codes. For any
such $x$, it is active if and only if $b$ applied to $x$ is active. -/
private theorem hasSort_piCode (r : Rl s t u) (ha : HasSort s a)
    (hb : ∀ x ∈ carrierOf a, HasSort t (app b x)) :
    HasSort u (piCode a b) ∧
    carrierOf (piCode a b) = arrow (carrierOf a) (fun x => carrierOf (app b x)) ∧
    (Active (piCode a b) →
      shapeOf (piCode a b) = prodShape (shapeOf a) (fun x => shapeOf (app b x))) ∧
    (∀ x ∈ carrierOf a, Active (app b x) ↔ Active (piCode a b)) := by
  have hd := (hasShape_of_hasSort ha).defaultCode_mem
  by_cases ht : t = .prop
  · subst t
    cases r
    have h (x) (hx : x ∈ carrierOf a) := hasSort_prop_iff.mp (hb x hx)
    have hp := mt active_piCode_iff.mp (h _ hd)
    refine ⟨hasSort_prop_iff.mpr hp, ?_, fun hh => (hp hh).elim,
      fun x hx => iff_of_false (h x hx) hp⟩
    ext f
    constructor
    · intro _ x hx
      change app f x ∈ (shapeOf (app b x)).carrier
      rw [shapeOf_of_not_active (h x hx)]
      trivial
    · intro _
      unfold carrierOf
      rw [shapeOf_of_not_active hp]
      trivial
  · obtain ⟨j, rfl⟩ : ∃ j, t = .type j := by cases t <;> simp_all
    obtain ⟨k, hu, le1, le2⟩ : ∃ k, u = .type k ∧ rank s ≤ k + 1 ∧ j + 1 ≤ k + 1 := by
      cases r <;> simp [rank]
    subst u
    have h (x) (hx : x ∈ carrierOf a) := (hasSort_type_iff.mp (hb x hx)).1
    have hp := active_piCode_iff.mpr (h _ hd)
    have gen : HasShape sortShape (k + 1) (piCode a b)
        (prodShape (shapeOf a) (fun x => shapeOf (app b x))) :=
      .pi hp ((hasShape_of_hasSort ha).mono le1 fun _ _ => rfl)
        (fun x hx => (hasShape_of_hasSort (hb x hx)).mono le2 fun _ _ => rfl)
    exact ⟨hasSort_type_iff.mpr ⟨hp, _, gen⟩, congrArg Shape.carrier gen.shapeOf_eq,
      fun _ => gen.shapeOf_eq, fun x hx => iff_of_true (h x hx) hp⟩

/-! ### Renaming and simultaneous substitution -/

/-- The sequence $x, \rho_0, \rho_1, \dots$, that is, $\rho$ extended by $x$. -/
private def push {α : Type*} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | i + 1 => ρ i

/-- A simultaneous substitution: a term for each de Bruijn index. -/
private abbrev Subst := Nat → Tm

/-- The renaming $f$ under a binder: it fixes $0$ and sends $i + 1$ to $f(i) + 1$. -/
private def liftRen (f : Nat → Nat) : Nat → Nat := push 0 (fun i => f i + 1)

/-- The term in which every free variable $i$ is renamed to $f(i)$. -/
private def rename (f : Nat → Nat) : Tm → Tm
  | .var i => .var (f i)
  | .srt s => .srt s
  | .app a b => .app (rename f a) (rename f b)
  | .lam a b => .lam (rename f a) (rename (liftRen f) b)
  | .pi a b => .pi (rename f a) (rename (liftRen f) b)

/-- The substitution $\sigma$ under a binder: it fixes the variable $0$ and sends $i + 1$ to
$\sigma(i)$ with all free variables raised by one. -/
private def liftSubst (σ : Subst) : Subst := push (.var 0) (fun i => rename Nat.succ (σ i))

/-- The term in which every free variable $i$ is replaced by $\sigma(i)$, for all $i$ at once. -/
private def substAll (σ : Subst) : Tm → Tm
  | .var i => σ i
  | .srt s => .srt s
  | .app a b => .app (substAll σ a) (substAll σ b)
  | .lam a b => .lam (substAll σ a) (substAll (liftSubst σ) b)
  | .pi a b => .pi (substAll σ a) (substAll (liftSubst σ) b)

/-- The substitution that sends the variable $0$ to $a$ and the variable $i + 1$ to the variable
$i$. -/
private def single (a : Tm) : Subst := push a Tm.var

/-- Renaming by $f$ and then by $g$ is renaming by $i \mapsto g(f(i))$. -/
private theorem rename_rename (t : Tm) (f g : Nat → Nat) :
    rename g (rename f t) = rename (fun i => g (f i)) t := by
  have h (f g : Nat → Nat) : (fun i => liftRen g (liftRen f i)) = liftRen (fun i => g (f i)) := by
    funext i
    cases i <;> rfl
  induction t generalizing f g <;> simp [rename, *]

/-- Renaming by $f$ and then substituting $\sigma$ is substituting $i \mapsto \sigma(f(i))$. -/
private theorem substAll_rename (t : Tm) (f : Nat → Nat) (σ : Subst) :
    substAll σ (rename f t) = substAll (fun i => σ (f i)) t := by
  have h (f : Nat → Nat) (σ : Subst) :
      (fun i => liftSubst σ (liftRen f i)) = liftSubst (fun i => σ (f i)) := by
    funext i
    cases i <;> rfl
  induction t generalizing f σ <;> simp [rename, substAll, *]

/-- Substituting $\sigma$ and then renaming by $f$ is substituting the terms $\sigma(i)$ renamed by
$f$. -/
private theorem rename_substAll (t : Tm) (σ : Subst) (f : Nat → Nat) :
    rename f (substAll σ t) = substAll (fun i => rename f (σ i)) t := by
  have h (σ : Subst) (f : Nat → Nat) :
      (fun i => rename (liftRen f) (liftSubst σ i)) = liftSubst (fun i => rename f (σ i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change rename _ (rename _ _) = rename _ (rename _ _)
      rw [rename_rename, rename_rename]
      rfl
  induction t generalizing σ f <;> simp [rename, substAll, *]

/-- Substituting $\sigma$ and then $\tau$ is substituting the terms $\sigma(i)$ in which $\tau$ is
substituted. -/
private theorem substAll_substAll (t : Tm) (σ τ : Subst) :
    substAll τ (substAll σ t) = substAll (fun i => substAll τ (σ i)) t := by
  have h (σ τ : Subst) :
      (fun i => substAll (liftSubst τ) (liftSubst σ i)) =
        liftSubst (fun i => substAll τ (σ i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change substAll _ (rename _ _) = rename _ (substAll _ _)
      rw [substAll_rename, rename_substAll]
      rfl
  induction t generalizing σ τ <;> simp [substAll, *]

/-- Substituting every variable for itself does not change a term. -/
@[simp] private theorem substAll_var (t : Tm) : substAll Tm.var t = t := by
  have h : liftSubst Tm.var = Tm.var := by
    funext i
    cases i <;> rfl
  induction t <;> simp [substAll, *]

/-- Substituting $a$ for the variable $0$ of $b$ and then substituting $\sigma$ is substituting, for
the variable $0$ of $b$ with $\sigma$ substituted under a binder, the term $a$ with $\sigma$
substituted. -/
private theorem substAll_single (σ : Subst) (a b : Tm) :
    substAll σ (substAll (single a) b) =
      substAll (single (substAll σ a)) (substAll (liftSubst σ) b) := by
  rw [substAll_substAll, substAll_substAll]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change substAll σ (.var i) = substAll _ (rename _ _)
    rw [substAll_rename]
    exact (substAll_var _).symm

/-- Substituting $a$ for the variable $0$ of $b$ and then renaming by $f$ is substituting, for the
variable $0$ of $b$ renamed by $f$ under a binder, the term $a$ renamed by $f$. -/
private theorem rename_single (f : Nat → Nat) (a b : Tm) :
    rename f (substAll (single a) b) = substAll (single (rename f a)) (rename (liftRen f) b) := by
  rw [rename_substAll, substAll_rename]
  congr 1
  funext i
  cases i <;> rfl

/-- Shifting by $k$ above the cutoff $c$ is the renaming that fixes every $i < c$ and sends every
other $i$ to $i + k$. -/
private theorem lift_eq_rename (t : Tm) (k c : Nat) :
    lift k c t = rename (fun i => if i < c then i else i + k) t := by
  have h (c : Nat) : liftRen (fun i => if i < c then i else i + k) =
      (fun i => if i < c + 1 then i else i + k) := by
    funext i
    cases i with
    | zero => simp [liftRen, push]
    | succ i =>
      simp only [liftRen, push, Nat.add_lt_add_iff_right]
      split <;> omega
  induction t generalizing c with
  | var i =>
    simp only [lift, rename]
    split <;> rfl
  | _ => simp [lift, rename, *]

/-- Substituting $a$ for the variable $0$ is the simultaneous substitution `single a`. -/
private theorem subst_eq_substAll (a t : Tm) : subst 0 a t = substAll (single a) t := by
  let σ (k i : Nat) := if i < k then Tm.var i else if i = k then lift k 0 a else .var (i - 1)
  have h (k : Nat) : liftSubst (σ k) = σ (k + 1) := by
    funext i
    cases i with
    | zero => simp [liftSubst, push, σ]
    | succ i =>
      by_cases h1 : i < k
      · simp [liftSubst, push, σ, h1, rename]
      by_cases h2 : i = k
      · subst i
        simp [liftSubst, push, σ, lift_eq_rename, rename_rename, Nat.add_assoc]
      · simp [liftSubst, push, σ, h1, h2, rename, Nat.sub_add_cancel (show 1 ≤ i by omega)]
  have he (k : Nat) : subst k a t = substAll (σ k) t := by
    induction t generalizing k with
    | var i => rfl
    | _ => simp [subst, substAll, *]
  have hr (u : Tm) : rename id u = u := by
    have hh : liftRen id = id := by
      funext i
      cases i <;> rfl
    induction u <;> simp [rename, *]
  have hi : σ 0 = single a := by
    funext i
    cases i with
    | zero => exact (lift_eq_rename a 0 0).trans (hr a)
    | succ i => rfl
  rw [he, hi]

/-- If $\tau(f(i)) = \rho(i)$ for all $i$, then the code under $\tau$ of $t$ renamed by $f$ is the
code of $t$ under $\rho$. -/
private theorem code_rename (t : Tm) {f : Nat → Nat} {ρ τ : CodeEnv} (h : ∀ i, τ (f i) = ρ i) :
    code (rename f t) τ = code t ρ := by
  induction t generalizing f ρ τ with
  | var i => exact h i
  | srt => rfl
  | app a b ia ib => simp only [rename, code, ia h, ib h]
  | lam a b ia ib | pi a b ia ib =>
    have e (x : Code) : code (rename (liftRen f) b) (consEnv x τ) = code b (consEnv x ρ) :=
      ib fun i => by
        cases i with
        | zero => rfl
        | succ i => exact h i
    simp only [rename, code, ia h, e]

/-- If $\sigma(i)$ has the code $\rho(i)$ under $\tau$ for all $i$, then the code under $\tau$ of
$t$ with $\sigma$ substituted is the code of $t$ under $\rho$. -/
private theorem code_substAll (t : Tm) {σ : Subst} {ρ τ : CodeEnv} (h : ∀ i, code (σ i) τ = ρ i) :
    code (substAll σ t) τ = code t ρ := by
  induction t generalizing σ ρ τ with
  | var i => exact h i
  | srt => rfl
  | app a b ia ib => simp only [substAll, code, ia h, ib h]
  | lam a b ia ib | pi a b ia ib =>
    have e (x : Code) : code (substAll (liftSubst σ) b) (consEnv x τ) = code b (consEnv x ρ) := by
      apply ib
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        exact (code_rename (σ i) (f := Nat.succ) (τ := consEnv x τ) (ρ := τ) fun _ => rfl).trans
          (h i)
    simp only [substAll, code, ia h, e]

/-- The code under $\rho$ of $b$ with $a$ substituted for the variable $0$ is the code of $b$ under
the valuation that extends $\rho$ by the code of $a$. -/
private theorem code_substAll_single (a b : Tm) (ρ : CodeEnv) :
    code (substAll (single a) b) ρ = code b (consEnv (code a ρ) ρ) :=
  code_substAll _ fun i => by cases i <;> rfl

/-! ### Parallel reduction -/

/-- Parallel beta reduction: any set of the beta redexes of a term is contracted at once. -/
private inductive Par : Tm → Tm → Prop
  | var (i : Nat) : Par (.var i) (.var i)
  | srt (s : Srt) : Par (.srt s) (.srt s)
  | app {a b c d : Tm} : Par a c → Par b d → Par (.app a b) (.app c d)
  | lam {a b c d : Tm} : Par a c → Par b d → Par (.lam a b) (.lam c d)
  | pi {a b c d : Tm} : Par a c → Par b d → Par (.pi a b) (.pi c d)
  | beta {A b a c d : Tm} : Par b c → Par a d → Par (.app (.lam A b) a) (substAll (single d) c)

variable {p q r : Tm}

/-- Every term reduces to itself by parallel reduction. -/
private theorem Par.refl (t : Tm) : Par t t := by
  induction t with
  | var => exact .var _
  | srt => exact .srt _
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

/-- If $p$ reduces to $q$ by parallel reduction, then $p$ renamed by $f$ reduces to $q$ renamed by
$f$ by parallel reduction. -/
private theorem Par.map_rename (h : Par p q) (f : Nat → Nat) : Par (rename f p) (rename f q) := by
  induction h generalizing f with
  | var => exact .var _
  | srt => exact .srt _
  | app _ _ i j => exact .app (i f) (j f)
  | lam _ _ i j => exact .lam (i f) (j (liftRen f))
  | pi _ _ i j => exact .pi (i f) (j (liftRen f))
  | beta _ _ i j =>
    rw [rename_single]
    exact .beta (i (liftRen f)) (j f)

/-- If $p$ reduces to $q$, and $\sigma(i)$ to $\tau(i)$ for all $i$, by parallel reduction, then $p$
with $\sigma$ substituted reduces to $q$ with $\tau$ substituted by parallel reduction. -/
private theorem Par.map_substAll (h : Par p q) {σ τ : Subst} (g : ∀ i, Par (σ i) (τ i)) :
    Par (substAll σ p) (substAll τ q) := by
  have liftg {σ τ : Subst} (g : ∀ i, Par (σ i) (τ i)) (i : Nat) :
      Par (liftSubst σ i) (liftSubst τ i) := by
    cases i with
    | zero => exact .var _
    | succ i => exact (g i).map_rename _
  induction h generalizing σ τ with
  | var => exact g _
  | srt => exact .srt _
  | app _ _ i j => exact .app (i g) (j g)
  | lam _ _ i j => exact .lam (i g) (j (liftg g))
  | pi _ _ i j => exact .pi (i g) (j (liftg g))
  | beta _ _ i j =>
    rw [substAll_single]
    exact .beta (i (liftg g)) (j g)

/-- If $p$ reduces to $q$ and $a$ to $b$ by parallel reduction, then $p$ with $a$ substituted for
the variable $0$ reduces to $q$ with $b$ substituted for it by parallel reduction. -/
private theorem Par.map_single {a b : Tm} (h : Par p q) (g : Par a b) :
    Par (substAll (single a) p) (substAll (single b) q) :=
  h.map_substAll fun i => by
    cases i with
    | zero => exact g
    | succ => exact .var _

/-- If $p$ reduces to $q$ and to $r$ by parallel reduction, then $q$ and $r$ both reduce to some
term $z$ by parallel reduction. -/
private theorem Par.diamond (h : Par p q) (g : Par p r) : ∃ z, Par q z ∧ Par r z := by
  induction h generalizing r with
  | var =>
    cases g
    exact ⟨_, .var _, .var _⟩
  | srt =>
    cases g
    exact ⟨_, .srt _, .srt _⟩
  | lam _ _ i j =>
    cases g with
    | lam a b =>
      obtain ⟨_, l, m⟩ := i a
      obtain ⟨_, n, o⟩ := j b
      exact ⟨_, .lam l n, .lam m o⟩
  | pi _ _ i j =>
    cases g with
    | pi a b =>
      obtain ⟨_, l, m⟩ := i a
      obtain ⟨_, n, o⟩ := j b
      exact ⟨_, .pi l n, .pi m o⟩
  | app h _ i j =>
    cases g with
    | app a b =>
      obtain ⟨_, l, m⟩ := i a
      obtain ⟨_, n, o⟩ := j b
      exact ⟨_, .app l n, .app m o⟩
    | @beta A _ _ _ _ hb ha =>
      obtain ⟨_, l, m⟩ := i (.lam (.refl A) hb)
      obtain ⟨_, n, o⟩ := j ha
      cases h
      cases m with
      | lam _ hm =>
        cases l with
        | lam _ hl => exact ⟨_, .beta hl n, hm.map_single o⟩
  | beta _ _ i j =>
    cases g with
    | app a b =>
      cases a with
      | lam _ c =>
        obtain ⟨_, l, m⟩ := i c
        obtain ⟨_, n, o⟩ := j b
        exact ⟨_, l.map_single n, .beta m o⟩
    | beta a b =>
      obtain ⟨_, l, m⟩ := i a
      obtain ⟨_, n, o⟩ := j b
      exact ⟨_, l.map_single n, m.map_single o⟩

/-- A step of beta reduction is a parallel reduction. -/
private theorem Step.par (h : Step p q) : Par p q := by
  induction h with
  | beta =>
    rw [subst_eq_substAll]
    exact .beta (.refl _) (.refl _)
  | appFun _ _ i => exact .app i (.refl _)
  | appArg _ _ i => exact .app (.refl _) i
  | lamTy _ _ i => exact .lam i (.refl _)
  | lamBody _ _ i => exact .lam (.refl _) i
  | piDom _ _ i => exact .pi i (.refl _)
  | piCod _ _ i => exact .pi (.refl _) i

/-- Convertible terms reduce to a common term by repeated parallel reduction. -/
private theorem Conv.join (h : Conv p q) : Relation.Join (Relation.ReflTransGen Par) p q := by
  induction h with
  | refl => exact ⟨_, .refl, .refl⟩
  | bwd _ h ih =>
    obtain ⟨z, l, m⟩ := ih
    exact ⟨z, l, m.head h.par⟩
  | fwd _ h ih =>
    obtain ⟨z, l, m⟩ := ih
    have hd : ∀ a b c, Par a b → Par a c →
        ∃ d, Relation.ReflGen Par b d ∧ Relation.ReflTransGen Par c d := by
      intro a b c i j
      obtain ⟨d, l, r⟩ := i.diamond j
      exact ⟨d, .single l, .single r⟩
    obtain ⟨w, f, g⟩ := Relation.church_rosser hd m (.single h.par)
    exact ⟨w, l.trans f, g⟩

/-- If $p$ reduces to $q$ by parallel reduction, then both have the same code under every
valuation. -/
private theorem Par.code_eq (h : Par p q) : code p = code q := by
  induction h with
  | var | srt => rfl
  | lam _ _ i j | pi _ _ i j | app _ _ i j =>
    funext ρ
    simp only [code, i, j]
  | beta _ _ i j =>
    funext ρ
    simp only [code, code_substAll_single, app_graph_code, i, j]

/-- Convertible terms have the same code under every valuation. -/
private theorem Conv.code_eq (h : Conv p q) : code p = code q := by
  induction h with
  | refl => rfl
  | fwd _ s ih => exact ih.trans s.par.code_eq
  | bwd _ s ih => exact ih.trans s.par.code_eq.symm

/-! ### Typing in the interpretation by codes -/

/-- Safe terms under a valuation $\rho$. Every term other than a product is safe. A product with
domain $A$ and codomain $B$ is safe if $A$ is safe under $\rho$, if $B$ is safe under $\rho$
extended by any code $x$ of the shape of $A$, and if the codes of the shape of the product are those
that, applied to any such $x$, give a code of the shape of $B$ under $\rho$ extended by $x$. Here
the shape of a term is the shape of its code. -/
private def Safe : Tm → CodeEnv → Prop
  | .pi A B, ρ =>
    carrierOf (code (.pi A B) ρ) =
        arrow (carrierOf (code A ρ)) (fun x => carrierOf (code B (consEnv x ρ))) ∧
      Safe A ρ ∧ ∀ x ∈ carrierOf (code A ρ), Safe B (consEnv x ρ)
  | _, _ => True

/-- If $p$ is safe under $\rho$ and $\tau(f(i)) = \rho(i)$ for all $i$, then $p$ renamed by $f$ is
safe under $\tau$. -/
private theorem Safe.map_rename {ρ τ : CodeEnv} {f : Nat → Nat} (h : Safe p ρ)
    (g : ∀ i, τ (f i) = ρ i) : Safe (rename f p) τ := by
  induction p generalizing f ρ τ with
  | pi A B ia ib =>
    have e (x : Code) (i : Nat) : consEnv x τ (liftRen f i) = consEnv x ρ i := by
      cases i with
      | zero => rfl
      | succ i => exact g i
    have hp := code_rename (.pi A B) g
    rw [rename] at hp
    rw [rename, Safe, hp, code_rename A g]
    simp only [fun x => code_rename B (e x)]
    rw [Safe] at h
    exact ⟨h.1, ia h.2.1 g, fun x hx => ib (h.2.2 x hx) (e x)⟩
  | _ => trivial

/-- If $p$ is safe under $\rho$ and, for all $i$, the term $\sigma(i)$ is safe under $\tau$ and has
the code $\rho(i)$ under $\tau$, then $p$ with $\sigma$ substituted is safe under $\tau$. -/
private theorem Safe.map_substAll {ρ τ : CodeEnv} {σ : Subst} (h : Safe p ρ)
    (g : ∀ i, code (σ i) τ = ρ i) (k : ∀ i, Safe (σ i) τ) : Safe (substAll σ p) τ := by
  induction p generalizing σ ρ τ with
  | var i => exact k i
  | pi A B ia ib =>
    have e (x : Code) (i : Nat) : code (liftSubst σ i) (consEnv x τ) = consEnv x ρ i := by
      cases i with
      | zero => rfl
      | succ i =>
        exact (code_rename (σ i) (f := Nat.succ) (τ := consEnv x τ) (ρ := τ) fun _ => rfl).trans
          (g i)
    have hp := code_substAll (.pi A B) g
    rw [substAll] at hp
    rw [substAll, Safe, hp, code_substAll A g]
    simp only [fun x => code_substAll B (e x)]
    rw [Safe] at h
    refine ⟨h.1, ia h.2.1 g k, fun x hx => ib (h.2.2 x hx) (e x) fun i => ?_⟩
    cases i with
    | zero => trivial
    | succ i => exact (k i).map_rename (f := Nat.succ) fun _ => rfl
  | _ => trivial

/-- The sequence $\rho$ without its first $k$ terms. -/
private def dropEnv {α : Type*} (ρ : Nat → α) (k : Nat) : Nat → α := fun i => ρ (i + k)

/-- The valuation $\rho$ satisfies the context $\Gamma$: if $A$ is the entry of $\Gamma$ at position
$i$, then $A$ is safe under $\rho$ without its first $i + 1$ terms, and $\rho(i)$ is a code of the
shape of the code of $A$ under that valuation. -/
private def CodeSatisfies (Γ : List Tm) (ρ : CodeEnv) : Prop :=
  ∀ i A, Γ[i]? = some A →
    Safe A (dropEnv ρ (i + 1)) ∧ ρ i ∈ carrierOf (code A (dropEnv ρ (i + 1)))

/-- If $\rho$ satisfies $\Gamma$, the term $A$ is safe under $\rho$, and $x$ is a code of the shape
of the code of $A$, then $\rho$ extended by $x$ satisfies $\Gamma$ extended by $A$. -/
private theorem CodeSatisfies.cons {Γ : List Tm} {ρ : CodeEnv} {A : Tm} {x : Code}
    (h : CodeSatisfies Γ ρ) (ha : Safe A ρ) (hx : x ∈ carrierOf (code A ρ)) :
    CodeSatisfies (A :: Γ) (consEnv x ρ) := by
  intro i B e
  cases i with
  | zero =>
    obtain rfl : A = B := by simpa using e
    exact ⟨ha, hx⟩
  | succ i => exact h i B e

/-- The term $p$ has the type $A$ in $\Gamma$ in the interpretation by codes: under every valuation
that satisfies $\Gamma$, the terms $p$ and $A$ are safe, and the code of $p$ is one of the codes of
the shape of the code of $A$. -/
private def CodeTyping (Γ : List Tm) (p A : Tm) : Prop :=
  ∀ ρ, CodeSatisfies Γ ρ → Safe p ρ ∧ Safe A ρ ∧ code p ρ ∈ carrierOf (code A ρ)

/-- If $A$ has the type $s$ in $\Gamma$ in the interpretation by codes, then the code of $A$ under
every valuation that satisfies $\Gamma$ is in the sort $s$. -/
private theorem CodeTyping.hasSort {Γ : List Tm} {A : Tm} (h : CodeTyping Γ A (.srt s))
    {ρ : CodeEnv} (g : CodeSatisfies Γ ρ) : HasSort s (code A ρ) := by
  have e := (h ρ g).2.2
  rw [code, carrierOf, shapeOf_sortCode] at e
  exact e

/-- If $\Gamma \vdash p : A$, then $p$ has the type $A$ in $\Gamma$ in the interpretation by
codes. -/
private theorem CodeTyping.of_typing {Γ : List Tm} {A : Tm} (h : Typing Γ p A) :
    CodeTyping Γ p A := by
  induction h using Typing.rec (motive_1 := fun _ _ => True) with
  | nil | cons => trivial
  | srt _ ax _ =>
    intro ρ g
    refine ⟨trivial, trivial, ?_⟩
    rw [code, code, carrierOf, shapeOf_sortCode]
    exact hasSort_sortCode ax
  | @var Γ i A _ e _ =>
    intro ρ g
    obtain ⟨h, k⟩ := g i A e
    simp only [lift_eq_rename, Nat.not_lt_zero, ↓reduceIte]
    refine ⟨trivial, h.map_rename fun _ => rfl, ?_⟩
    rw [code_rename A (f := fun j => j + (i + 1)) (τ := ρ) (ρ := dropEnv ρ (i + 1)) fun _ => rfl]
    exact k
  | @pi Γ A B s t u _ _ r ia ib =>
    intro ρ g
    have gb (x) (hx : x ∈ carrierOf (code A ρ)) := g.cons (ia ρ g).1 hx
    have hb (x) (hx : x ∈ carrierOf (code A ρ)) :
        HasSort t (app (graph fun y => code B (consEnv y ρ)) x) := by
      rw [app_graph_code]
      exact ib.hasSort (gb x hx)
    obtain ⟨hp, he, _⟩ := hasSort_piCode r (ia.hasSort g) hb
    refine ⟨⟨?_, (ia ρ g).1, fun x hx => (ib _ (gb x hx)).1⟩, trivial, ?_⟩
    · simpa only [code, app_graph_code] using he
    · rw [code, code, carrierOf, shapeOf_sortCode]
      exact hp
  | @lam Γ A B b s _ _ ip ib =>
    intro ρ g
    have hs := (ip ρ g).1
    refine ⟨trivial, hs, ?_⟩
    rw [Safe] at hs
    rw [hs.1]
    intro x hx
    rw [code, app_graph_code]
    exact (ib _ (g.cons hs.2.1 hx)).2.2
  | @app Γ f a A B _ _ i j =>
    intro ρ g
    obtain ⟨_, h, k⟩ := i ρ g
    obtain ⟨ha, _, ka⟩ := j ρ g
    rw [Safe] at h
    rw [h.1] at k
    rw [subst_eq_substAll]
    refine ⟨trivial, (h.2.2 _ ka).map_substAll (fun n => by cases n <;> rfl) fun n => ?_, ?_⟩
    · cases n with
      | zero => exact ha
      | succ => trivial
    · rw [code_substAll_single]
      exact k _ ka
  | conv _ _ c i j =>
    intro ρ g
    refine ⟨(i ρ g).1, (j ρ g).1, ?_⟩
    rw [← c.code_eq]
    exact (i ρ g).2.2

/-! ### Evaluation -/

/-- If an active code has the shape $X$ at some level, for the shapes `sortShape` of the sorts, then
no point of a value of $X$ has the value `star`. -/
private theorem HasShape.ne_star (g : HasShape sortShape n d X) (h : Active d) {v : Value}
    (hv : v ∈ X.values) : ∀ y ∈ elems v, y.2 ≠ .star := by
  cases g with
  | base he => exact (he h).elim
  | sort =>
    rw [values_sortShape, mem_singleton_iff] at hv
    subst v
    intro y hy
    rw [elems_sortValue] at hy
    obtain ⟨Y, _, hY⟩ := hy
    exact Y.ne_star _ hY
  | pi =>
    obtain ⟨a, _, b, _, rfl⟩ := mem_iUnion₂.mp hv
    intro y hy
    rw [elems_restrict_piValue] at hy
    obtain ⟨f, _, hf⟩ := hy.1
    rw [hf]
    simp [mkFn]

/-- The codes of the points of an environment. -/
private def envCodes (ρ : Env) : CodeEnv := fun i => (ρ i).1

/-- The code of a term in an environment: its code under the codes of the points. -/
private abbrev codeAt (ρ : Env) (t : Tm) : Code := code t (envCodes ρ)

/-- The codes of $\rho$ extended by a point $x$ are the codes of $\rho$ extended by the code of
$x$. -/
private theorem envCodes_push (x : Point) (ρ : Env) :
    envCodes (push x ρ) = consEnv x.1 (envCodes ρ) := by
  funext i
  cases i <;> rfl

open scoped Classical in
/-- The value of a product with code $d$, for the value $A$ of its domain and the value $B(x)$ of
its codomain at each point $x$: if $d$ is active, the dependent product of $B$ over $A$ restricted
to the codes of the shape of $d$; otherwise, the truth value of the statement that, for every point
$x$ of $A$, the pair of the empty code and `star` is a point of $B(x)$. -/
private def prodValue (d : Code) (A : Value) (B : Point → Value) : Value :=
  if Active d then restrict (carrierOf d) (piValue A B)
  else .truth (∀ x ∈ elems A, (∅, Value.star) ∈ elems (B x))

/-- If $B$ and $C$ agree at the points of $A$, then they give the same value of a product with code
$d$ over $A$. -/
private theorem prodValue_congr {A : Value} {B C : Point → Value} (d : Code)
    (h : ∀ x ∈ elems A, B x = C x) : prodValue d A B = prodValue d A C := by
  unfold prodValue
  split
  · rw [piValue_congr h]
  · congr 1
    apply propext
    constructor <;> intro k x hx
    · rw [← h _ hx]
      exact k x hx
    · rw [h _ hx]
      exact k x hx

/-- If some point of $A$ has the value `star`, then the pair of any code and `star` is a point of
$A$. -/
private theorem star_mem_elems {A : Value} {z : Point} (h : z ∈ elems A) (e : z.2 = .star)
    (d : Code) : (d, Value.star) ∈ elems A := by
  cases A with
  | truth => exact ⟨h.1, rfl⟩
  | box => exact (h.2 e).elim
  | _ => contradiction

/-- The condition, on the codes $a$ of a domain and $d$ of a product and on the values $A$ and $B$
of the domain and the codomain, that every point $x$ of $A$ has its code in the shape of $a$, and
that a point of $B(x)$ has the value `star` if and only if $d$ is not active. -/
private def PiCoherent (a d : Code) (A : Value) (B : Point → Value) : Prop :=
  ∀ x ∈ elems A, x.1 ∈ carrierOf a ∧ ∀ y ∈ elems (B x), y.2 = .star ↔ ¬ Active d

/-- Evaluation: the term has the given value in the environment $\rho$. -/
private inductive Eval : Env → Tm → Value → Prop
  /-- A variable has the value of its point, unless this is `star`. -/
  | var {ρ : Env} {i : Nat} : (ρ i).2 ≠ .star → Eval ρ (.var i) (ρ i).2
  /-- A sort has the value `sortValue`. -/
  | srt {ρ : Env} (s : Srt) : Eval ρ (.srt s) (sortValue s)
  /-- A product has the value `prodValue` for the value `A` of its domain and the values `B x` of
  its codomain in the environments extended by the points `x` of `A`, under the condition
  `PiCoherent`. -/
  | pi {ρ : Env} {a b : Tm} {A : Value} {B : Point → Value} :
      Eval ρ a A → (∀ x ∈ elems A, Eval (push x ρ) b (B x)) →
      PiCoherent (codeAt ρ a) (codeAt ρ (.pi a b)) A B →
      Eval ρ (.pi a b) (prodValue (codeAt ρ (.pi a b)) A B)
  /-- An abstraction has as its value the function on the value `A` of its type annotation that is
  given by the values of its body in the environments extended by the points of `A`. -/
  | lam {ρ : Env} {a b : Tm} {A : Value} {B : Point → Value} :
      Eval ρ a A → (∀ x ∈ elems A, Eval (push x ρ) b (B x)) → Eval ρ (.lam a b) (mkFn A B)
  /-- If `f` has as its value the function `F` on `A`, and `x` is a point of `A` whose code is that
  of `a` and whose value is `star` or the value of `a`, then `.app f a` has the value `F x`, unless
  `F x` is `star`. -/
  | app {ρ : Env} {f a : Tm} {A : Value} {F : Point → Value} {x : Point} :
      Eval ρ f (mkFn A F) → x ∈ elems A → codeAt ρ a = x.1 →
      (x.2 ≠ .star → Eval ρ a x.2) → F x ≠ .star → Eval ρ (.app f a) (F x)

variable {ρ τ : Env} {v w : Value}

/-- A term has at most one value in an environment. -/
private theorem Eval.unique (e : Eval ρ p v) (g : Eval ρ p w) : v = w := by
  induction e generalizing w with
  | var =>
    cases g
    rfl
  | srt =>
    cases g
    rfl
  | pi _ _ _ ia ib =>
    cases g with
    | pi ha hb _ =>
      cases ia ha
      exact prodValue_congr _ fun x hx => ib x hx (hb x hx)
  | lam _ _ ia ib =>
    cases g with
    | lam ha hb =>
      cases ia ha
      exact mkFn_congr fun x hx => ib x hx (hb x hx)
  | @app ρ f a A F x _ hx ex _ _ i j =>
    cases g with
    | @app _ _ _ C G y h hy ey ea _ =>
      obtain ⟨rfl, hfg⟩ := mkFn_inj (i h)
      have he : x = y := by
        apply Prod.ext (ex.symm.trans ey)
        by_cases h1 : x.2 = .star
        · cases A with
          | truth => exact h1.trans hy.2.symm
          | box => exact (hx.2 h1).elim
          | _ => contradiction
        · have h2 : y.2 ≠ .star := by
            cases A with
            | truth => exact (h1 hx.2).elim
            | box => exact hy.2
            | _ => contradiction
          exact j h1 (ea h2)
      subst y
      exact hfg x hx

/-- The substitution $\sigma$ matches the environments $\rho$ and $\tau$: for every $i$, the code of
$\sigma(i)$ in $\tau$ is that of the point $\rho(i)$, and $\sigma(i)$ has in $\tau$ the value of
$\rho(i)$, unless this is `star`. -/
private def Matches (σ : Subst) (ρ τ : Env) : Prop :=
  ∀ i, codeAt τ (σ i) = (ρ i).1 ∧ ((ρ i).2 ≠ .star → Eval τ (σ i) (ρ i).2)

/-- If $p$ has the value $v$ in $\rho$ and $\tau(f(i)) = \rho(i)$ for all $i$, then $p$ renamed by
$f$ has the value $v$ in $\tau$. -/
private theorem Eval.map_rename {f : Nat → Nat} (e : Eval ρ p v) (h : ∀ i, τ (f i) = ρ i) :
    Eval τ (rename f p) v := by
  have extH {f : Nat → Nat} {ρ τ : Env} (h : ∀ i, τ (f i) = ρ i) (x : Point) (i : Nat) :
      push x τ (liftRen f i) = push x ρ i := by
    cases i with
    | zero => rfl
    | succ i => exact h i
  have ec {f : Nat → Nat} {ρ τ : Env} (h : ∀ i, τ (f i) = ρ i) (a : Tm) :
      codeAt τ (rename f a) = codeAt ρ a :=
    code_rename _ fun i => congrArg Prod.fst (h i)
  induction e generalizing τ f with
  | @var ρ i ne =>
    rw [rename, ← h i]
    exact .var (by rw [h]; exact ne)
  | srt => exact .srt _
  | @pi ρ a b A B _ _ ok ia ib =>
    have hp := ec h (.pi a b)
    rw [rename] at hp
    rw [rename, ← hp]
    refine .pi (ia h) (fun x hx => ib x hx (extH h x)) ?_
    rw [hp, ec h]
    exact ok
  | lam _ _ ia ib => exact .lam (ia h) fun x hx => ib x hx (extH h x)
  | app _ hx ex _ ne i j => exact .app (i h) hx ((ec h _).trans ex) (fun he => j he h) ne

/-- If $\sigma$ matches $\rho$ and $\tau$, then $\sigma$ under a binder matches $\rho$ and $\tau$
both extended by the same point. -/
private theorem Matches.cons {σ : Subst} (h : Matches σ ρ τ) (x : Point) :
    Matches (liftSubst σ) (push x ρ) (push x τ) := by
  intro i
  cases i with
  | zero => exact ⟨rfl, fun he => .var he⟩
  | succ i =>
    refine ⟨?_, fun he => ((h i).2 he).map_rename (f := Nat.succ) fun _ => rfl⟩
    exact (code_rename (σ i) (f := Nat.succ) (τ := envCodes (push x τ)) (ρ := envCodes τ)
      fun _ => rfl).trans (h i).1

/-- If $\sigma$ matches $\rho$ and $\tau$, then the code in $\tau$ of $a$ with $\sigma$ substituted
is the code of $a$ in $\rho$. -/
private theorem Matches.codeAt_eq {σ : Subst} (h : Matches σ ρ τ) (a : Tm) :
    codeAt τ (substAll σ a) = codeAt ρ a :=
  code_substAll _ fun i => (h i).1

/-- If $p$ has the value $v$ in $\rho$ and $\sigma$ matches $\rho$ and $\tau$, then $p$ with
$\sigma$ substituted has the value $v$ in $\tau$. -/
private theorem Eval.map_substAll {σ : Subst} (e : Eval ρ p v) (h : Matches σ ρ τ) :
    Eval τ (substAll σ p) v := by
  induction e generalizing τ σ with
  | @var ρ i ne => exact (h i).2 ne
  | srt => exact .srt _
  | @pi ρ a b A B _ _ ok ia ib =>
    have hp := h.codeAt_eq (.pi a b)
    rw [substAll] at hp
    rw [substAll, ← hp]
    refine .pi (ia h) (fun x hx => ib x hx (h.cons x)) ?_
    rw [hp, h.codeAt_eq]
    exact ok
  | lam _ _ ia ib => exact .lam (ia h) fun x hx => ib x hx (h.cons x)
  | app _ hx ex _ ne i j => exact .app (i h) hx ((h.codeAt_eq _).trans ex) (fun he => j he h) ne

/-- If the point $x$ has the code of $a$ in $\rho$, and $a$ has the value of $x$ in $\rho$ unless
this is `star`, then the substitution of $a$ for the variable $0$ matches $\rho$ extended by $x$ and
$\rho$. -/
private theorem matches_single {a : Tm} {x : Point} (h : codeAt ρ a = x.1)
    (e : x.2 ≠ .star → Eval ρ a x.2) : Matches (single a) (push x ρ) ρ := by
  intro i
  cases i with
  | zero => exact ⟨h, e⟩
  | succ i => exact ⟨rfl, fun he => .var he⟩

/-- If $p$ reduces to $q$ by parallel reduction, then a value of $p$ in an environment is also the
value of $q$. -/
private theorem Eval.par (g : Par p q) (e : Eval ρ p v) : Eval ρ q v := by
  induction g generalizing ρ v with
  | var | srt => exact e
  | @pi a b c d ha hb i j =>
    cases e with
    | pi ea eb ok =>
      have hp := (Par.pi ha hb).code_eq
      unfold codeAt at *
      rw [hp]
      apply Eval.pi (i ea) fun x hx => j (eb x hx)
      unfold codeAt
      rw [← hp, ← ha.code_eq]
      exact ok
  | lam _ _ i j =>
    cases e with
    | lam ea eb => exact .lam (i ea) fun x hx => j (eb x hx)
  | app _ ha i j =>
    cases e with
    | app ef hx ex eh ne =>
      exact .app (i ef) hx ((congrFun ha.code_eq _).symm.trans ex) (fun h => j (eh h)) ne
  | beta _ ha i j =>
    cases e with
    | @app _ _ _ A F x ef hx ex eh _ =>
      generalize he : mkFn A F = z at ef
      cases ef with
      | lam _ eb =>
        obtain ⟨rfl, hfg⟩ := mkFn_inj he
        rw [hfg x hx]
        exact (i (eb x hx)).map_substAll
          (matches_single ((congrFun ha.code_eq _).symm.trans ex) fun h => j (eh h))

/-- If two convertible terms both have a value in an environment, then these values are equal. -/
private theorem Eval.eq_of_conv (c : Conv p q) (e : Eval ρ p v) (g : Eval ρ q w) : v = w := by
  have aux {a b : Tm} {x : Value} (h : Relation.ReflTransGen Par a b) (e : Eval ρ a x) :
      Eval ρ b x := by
    induction h with
    | refl => exact e
    | tail _ h i => exact Eval.par h i
  obtain ⟨_, l, r⟩ := c.join
  exact (aux l e).unique (aux r g)

/-! ### Typing in the interpretation by values -/

/-- The environment $\rho$ satisfies the context $\Gamma$: its codes satisfy $\Gamma$, and if $A$ is
the entry of $\Gamma$ at position $i$, then $A$ has a value in $\rho$ without its first $i + 1$
points, and $\rho(i)$ is a point of this value. -/
private def Satisfies (Γ : List Tm) (ρ : Env) : Prop :=
  CodeSatisfies Γ (envCodes ρ) ∧
    ∀ i A, Γ[i]? = some A → ∃ v, Eval (dropEnv ρ (i + 1)) A v ∧ ρ i ∈ elems v

variable {Γ : List Tm} {A B f z : Tm}

/-- If $\rho$ satisfies $\Gamma$, the term $A$ is safe under the codes of $\rho$ and has the value
$v$ in $\rho$, and $x$ is a point of $v$ whose code is one of the shape of the code of $A$, then
$\rho$ extended by $x$ satisfies $\Gamma$ extended by $A$. -/
private theorem Satisfies.cons (g : Satisfies Γ ρ) {x : Point} (ha : Safe A (envCodes ρ))
    (ea : Eval ρ A v) (hx : x ∈ elems v) (hc : x.1 ∈ carrierOf (codeAt ρ A)) :
    Satisfies (A :: Γ) (push x ρ) := by
  constructor
  · rw [envCodes_push]
    exact g.1.cons ha hc
  · intro i C hi
    cases i with
    | zero =>
      obtain rfl : A = C := by simpa using hi
      exact ⟨v, ea, hx⟩
    | succ i => exact g.2 i C hi

/-- The term $t$ has the type $A$ in $\Gamma$ in the interpretation by values: in every environment
that satisfies $\Gamma$, the type $A$ has a value, and for some value $v$ the pair of the code of
$t$ and $v$ is a point of it, and $t$ has the value $v$ unless $v$ is `star`. -/
private def SemTyping (Γ : List Tm) (t A : Tm) : Prop :=
  ∀ ρ, Satisfies Γ ρ →
    ∃ a v, Eval ρ A a ∧ (codeAt ρ t, v) ∈ elems a ∧ (v ≠ Value.star → Eval ρ t v)

/-- If $A$ has the type $s$ in $\Gamma$ in the interpretation by values, then in every environment
that satisfies $\Gamma$ it has a value that is one of the values of the shape of its code. -/
private theorem SemTyping.exists_value (h : SemTyping Γ A (.srt s)) (g : Satisfies Γ ρ) :
    ∃ v, Eval ρ A v ∧ v ∈ (shapeOf (codeAt ρ A)).values := by
  obtain ⟨_, v, hs, hv, e⟩ := h ρ g
  cases hs
  have m := ((mem_elems_sortValue_iff _ _ _).mp hv).2
  exact ⟨v, e ((shapeOf _).ne_star _ m), m⟩

/-- If $p$ has the type $A$ in $\Gamma$ in the interpretation by values, and $A$ has the value $v$
in an environment that satisfies $\Gamma$, then for some $w$ the pair of the code of $p$ and $w$ is
a point of $v$, and $p$ has the value $w$ unless $w$ is `star`. -/
private theorem SemTyping.exists_point (h : SemTyping Γ p A) (g : Satisfies Γ ρ)
    (ea : Eval ρ A v) : ∃ w, (codeAt ρ p, w) ∈ elems v ∧ (w ≠ .star → Eval ρ p w) := by
  obtain ⟨_, w, e, hv, k⟩ := h ρ g
  rw [← e.unique ea]
  exact ⟨w, hv, k⟩

/-- Let $(s, t, u)$ be a product rule. If $A$ has the type $s$ in $\Gamma$ and $B$ the type $t$ in
$\Gamma$ extended by $A$, both by the typing rules and in the interpretation by values, then the
product with domain $A$ and codomain $B$ has the type $u$ in $\Gamma$ in the interpretation by
values. -/
private theorem SemTyping.pi (ha : Typing Γ A (.srt s)) (hb : Typing (A :: Γ) B (.srt t))
    (r : Rl s t u) (ia : SemTyping Γ A (.srt s)) (ib : SemTyping (A :: Γ) B (.srt t)) :
    SemTyping Γ (.pi A B) (.srt u) := by
  intro ρ g
  let a := codeAt ρ A
  let b := graph (fun x => code B (consEnv x (envCodes ρ)))
  let d := piCode a b
  have et (x : Point) : codeAt (push x ρ) B = app b x.1 := by
    unfold codeAt b
    rw [envCodes_push, app_graph_code]
  have hsa := (CodeTyping.of_typing ha _ g.1).1
  have hfb (x) (hx : x ∈ carrierOf a) : HasSort t (app b x) := by
    unfold b
    rw [app_graph_code]
    exact (CodeTyping.of_typing hb).hasSort (g.1.cons hsa hx)
  obtain ⟨hp, _, shape, act⟩ := hasSort_piCode r ((CodeTyping.of_typing ha).hasSort g.1) hfb
  obtain ⟨v, ev, hv⟩ := ia.exists_value g
  have bound (x) (hx : x ∈ elems v) : x.1 ∈ carrierOf a := (shapeOf a).fst_mem v hv x hx
  have aux (x) (hx : x ∈ elems v) :
      ∃ w, Eval (push x ρ) B w ∧ w ∈ (shapeOf (app b x.1)).values := by
    rw [← et]
    exact ib.exists_value (g.cons hsa ev hx (bound x hx))
  choose! F hF using aux
  have ok : PiCoherent a d v F := by
    intro x hx
    have hX := bound x hx
    have hw := (hF x hx).2
    refine ⟨hX, fun y hy => ?_⟩
    by_cases hd : Active d
    · have hy' := (hasShape_of_hasSort (hfb x.1 hX)).ne_star ((act x.1 hX).mpr hd) hw y hy
      exact iff_of_false hy' (not_not.mpr hd)
    · rw [shapeOf_of_not_active (mt (act x.1 hX).mp hd)] at hw
      obtain ⟨p, he⟩ := hw
      rw [← he] at hy
      exact iff_of_true hy.2 hd
  have mem : prodValue d v F ∈ (shapeOf d).values := by
    unfold prodValue
    split
    next hd =>
      rw [shape hd]
      exact mem_iUnion₂.mpr ⟨v, hv, F, fun x hx => (hF x hx).2, by rw [carrierOf, shape hd]; rfl⟩
    next hd =>
      rw [shapeOf_of_not_active hd]
      exact ⟨_, rfl⟩
  exact ⟨_, _, .srt u, (mem_elems_sortValue_iff u d _).mpr ⟨hp, mem⟩,
    fun _ => .pi ev (fun x hx => (hF x hx).1) ok⟩

/-- If the product with domain $A$ and codomain $B$ has a sort as its type in $\Gamma$, and $p$ has
the type $B$ in $\Gamma$ extended by $A$, both by the typing rules and in the interpretation by
values, then the abstraction with type annotation $A$ and body $p$ has this product as its type in
$\Gamma$ in the interpretation by values. -/
private theorem SemTyping.lam (hp : Typing Γ (.pi A B) (.srt s)) (hb : Typing (A :: Γ) p B)
    (ip : SemTyping Γ (.pi A B) (.srt s)) (ib : SemTyping (A :: Γ) p B) :
    SemTyping Γ (.lam A p) (.pi A B) := by
  intro ρ g
  let d := codeAt ρ (.pi A B)
  have hs := (CodeTyping.of_typing hp _ g.1).1
  rw [Safe] at hs
  obtain ⟨_, ep, _⟩ := ip.exists_value g
  cases ep with
  | @pi _ _ _ v F ev ef ok =>
    have aux (x) (hx : x ∈ elems v) :
        ∃ w, (codeAt (push x ρ) p, w) ∈ elems (F x) ∧ (w ≠ .star → Eval (push x ρ) p w) :=
      ib.exists_point (g.cons hs.2.1 ev hx (ok x hx).1) (ef x hx)
    choose! G hG using aux
    have eg : Eval ρ (.pi A B) (prodValue d v F) := .pi ev ef ok
    by_cases hd : Active d
    · refine ⟨_, mkFn v G, eg, ?_, ?_⟩
      · rw [prodValue, ite_eq_left hd, elems_restrict_piValue]
        refine ⟨⟨G, ?_, rfl⟩, (CodeTyping.of_typing (Typing.lam hp hb) _ g.1).2.2⟩
        intro x hx
        have h := (hG x hx).1
        unfold codeAt at h
        rw [envCodes_push] at h
        change (app (graph fun y => code p (consEnv y (envCodes ρ))) x.1, G x) ∈ elems (F x)
        rw [app_graph_code]
        exact h
      · intro _
        refine .lam ev fun x hx => (hG x hx).2 fun he => ?_
        exact ((ok x hx).2 _ (hG x hx).1).mp he hd
    · refine ⟨_, .star, eg, ?_, fun he => (he rfl).elim⟩
      rw [prodValue, ite_eq_right hd]
      exact ⟨fun x hx => star_mem_elems (hG x hx).1 (((ok x hx).2 _ (hG x hx).1).mpr hd) _, rfl⟩

/-- If, in $\Gamma$ in the interpretation by values, $f$ has as its type the product with domain $A$
and codomain $B$, and $z$ has the type $A$, then the application of $f$ to $z$ has as its type $B$
with $z$ substituted for the variable $0$. -/
private theorem SemTyping.app (i : SemTyping Γ f (.pi A B)) (j : SemTyping Γ z A) :
    SemTyping Γ (.app f z) (subst 0 z B) := by
  intro ρ g
  rw [subst_eq_substAll]
  obtain ⟨_, v, ep, hv, ev⟩ := i ρ g
  cases ep with
  | @pi _ _ _ a F ea ef ok =>
    obtain ⟨w, hw, ew⟩ := j.exists_point g ea
    let x := (codeAt ρ z, w)
    have eB := (ef x hw).map_substAll (matches_single (ρ := ρ) (a := z) (x := x) rfl ew)
    unfold prodValue at hv
    split at hv
    next hd =>
      rw [elems_restrict_piValue] at hv
      obtain ⟨G, hG, he⟩ := hv.1
      change v = mkFn a G at he
      subst v
      exact ⟨_, G x, eB, hG x hw, fun ne => .app (ev (by simp [mkFn])) hw rfl ew ne⟩
    next hd =>
      have ht : (∅, Value.star) ∈ elems (F x) := hv.1 x hw
      exact ⟨_, .star, eB, star_mem_elems ht rfl _, fun he => (he rfl).elim⟩

/-- If $\Gamma \vdash p : A$, then $p$ has the type $A$ in $\Gamma$ in the interpretation by
values. -/
private theorem SemTyping.of_typing (h : Typing Γ p A) : SemTyping Γ p A := by
  induction h using Typing.rec (motive_1 := fun _ _ => True) with
  | nil | cons => trivial
  | @srt Γ s t _ ax _ =>
    intro ρ _
    refine ⟨_, sortValue s, .srt t, (mem_elems_sortValue_iff _ _ _).mpr ⟨hasSort_sortCode ax, ?_⟩,
      fun _ => .srt _⟩
    rw [codeAt, code, shapeOf_sortCode, values_sortShape]
    exact rfl
  | @var Γ i A _ he _ =>
    intro ρ g
    obtain ⟨v, e, hv⟩ := g.2 i A he
    simp only [lift_eq_rename, Nat.not_lt_zero, ↓reduceIte]
    exact ⟨v, (ρ i).2, e.map_rename fun _ => rfl, hv, fun ne => .var ne⟩
  | pi a b r i j => exact SemTyping.pi a b r i j
  | lam a b i j => exact SemTyping.lam a b i j
  | app _ _ i j => exact SemTyping.app i j
  | conv _ _ c i j =>
    intro ρ g
    obtain ⟨a, v, ea, hv, ev⟩ := i ρ g
    obtain ⟨b, eb, _⟩ := j.exists_value g
    rw [Eval.eq_of_conv c ea eb] at hv
    exact ⟨b, v, eb, hv, ev⟩

/-! ### Consistency -/

/-- A value of $\Pi (P : \mathrm{Prop}).\, P$ in an environment has no points. -/
private theorem notMem_elems_of_eval_falsity (h : Eval ρ (.pi (.srt .prop) (.var 0)) v) :
    ∀ x, x ∉ elems v := by
  cases h with
  | @pi _ _ _ a F ea ef ok =>
    cases ea
    have hn : ¬ Active (codeAt ρ (.pi (.srt .prop) (.var 0))) := by
      rw [codeAt, code, active_piCode_iff, app_graph_code, code, code, defaultCode_sortCode_prop]
      exact not_active_empty
    let x : Point := (∅, Value.truth False)
    have hx : x ∈ elems (sortValue .prop) := by
      refine (mem_elems_sortValue_iff _ _ _).mpr ⟨hasSort_prop_iff.mpr not_active_empty, ?_⟩
      rw [shapeOf_of_not_active not_active_empty]
      exact ⟨False, rfl⟩
    have he : F x = Value.truth False := (ef x hx).unique (.var (by simp [push, x]))
    rw [prodValue, ite_eq_right hn]
    intro y hy
    have hh := hy.1 x hx
    rw [he] at hh
    exact hh.1

end

/--
**Consistency of CCω.** No closed term has type $\Pi (P : \mathrm{Prop}).\, P$: there is no term
$t$ with $\vdash t : \Pi (P : \mathrm{Prop}).\, P$ in the empty context.

Source: Coquand and Huet, 'The calculus of constructions' (1988); Zhaohui Luo, 'An Extended
Calculus of Constructions' (1990); Bruno Barras, 'Sets in Coq, Coq in Sets' (2010). Via
leanprover/lean-eval@38361be, problem `coc_strong_normalization`.
-/
public theorem consistency : ¬ ∃ t : Tm, Typing [] t (.pi (.srt .prop) (.var 0)) := by
  rintro ⟨t, ht⟩
  obtain ⟨_, _, h, hv, _⟩ := SemTyping.of_typing ht (fun _ => (∅, .star))
    (by simp [Satisfies, CodeSatisfies])
  exact notMem_elems_of_eval_falsity h _ hv

end CoCStrongNormalization
end ProgramVerification
end MathlibExt.TheoryOfComputation.CoCStrongNormalizationWanted
