/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Algebra.Field.Basic
public import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
public import Mathlib.ModelTheory.Complexity
public import MathlibExt.ModelTheory.OrderedExponentialField.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The first-order language and theories of ordered exponential fields

This file defines the languages of ordered rings and of ordered exponential rings, the theory of
ordered exponential fields, the theory of the real exponential field with its existential and
universal parts, and the sentence `EXP` which says that an exponential is its own derivative.

## Main definitions

* `FirstOrder.Language.orderedRing`, `FirstOrder.Language.orderedExpRing`: the languages
  `{+, -, ·, 0, 1, <}` and `{+, -, ·, 0, 1, <, exp}`.
* `OrderedExponentialField.Exponential.toStructure`: an ordered exponential field as a structure
  for the language of ordered exponential rings.
* `OrderedExponentialField.theory`: the theory of ordered exponential fields.
* `OrderedExponentialField.realExpTheory`: the complete theory of the real exponential field.
* `FirstOrder.Language.existentialTheory`, `FirstOrder.Language.universalTheory`: the sets of
  existential and of universal sentences true in a structure.
* `OrderedExponentialField.expSentence`, `OrderedExponentialField.Exponential.IsEXP`: the sentence
  `EXP`, and the ordered exponential fields that satisfy it.
* `OrderedExponentialField.realExpExistsPolyTheory`,
  `OrderedExponentialField.realExpForallPolyTheory`: the existential and universal
  exponential-polynomial parts of the theory of the real exponential field.

## Main results

* `OrderedExponentialField.model_theory_iff`: the models of the theory of ordered exponential
  fields are exactly the ordered exponential fields.
* `OrderedExponentialField.realize_expSentence_iff`: the meaning of the sentence `EXP`.
* `OrderedExponentialField.isEXP_realExponential`: the real exponential field satisfies `EXP`.

## References

* [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
  (Chapter 2)][krapp2019thesis] (not read; unverified)
-/

@[expose] public section

/-! ### Languages -/

namespace FirstOrder

/-- **Relation symbols of the language of strict orders.** There is exactly one relation symbol, the
binary symbol $<$. -/
inductive strictOrderRel : ℕ → Type
  | lt : strictOrderRel 2
  deriving DecidableEq

/-- **Function symbols of the language of an exponential.** There is exactly one function symbol,
the unary symbol $\exp$. -/
inductive exponentialFunc : ℕ → Type
  | exp : exponentialFunc 1
  deriving DecidableEq

namespace Language

/-- **Language of strict orders.** The first-order language with a single relation symbol, the
binary symbol $<$, and no function symbols. -/
protected def strictOrder : Language := ⟨fun _ ↦ Empty, strictOrderRel⟩
  deriving IsRelational

/-- **Language of an exponential.** The first-order language with a single function symbol, the
unary symbol $\exp$, and no relation symbols. -/
protected def exponential : Language := ⟨exponentialFunc, fun _ ↦ Empty⟩
  deriving IsAlgebraic

/-- **Language of ordered rings.** The first-order language
$\mathcal{L}_{\mathrm{or}} = \{+, -, \cdot, 0, 1, <\}$, with binary function symbols $+$ and
$\cdot$, a unary function symbol $-$, constant symbols $0$ and $1$, and a binary relation symbol
$<$.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(Notation 2.2, p. 7)][krapp2019thesis] (not read; unverified). -/
abbrev orderedRing : Language := Language.ring.sum Language.strictOrder

/-- **Language of ordered exponential rings.** The first-order language
$\mathcal{L}_{\exp} = \{+, -, \cdot, 0, 1, <, \exp\}$, which is the language of ordered rings
$\{+, -, \cdot, 0, 1, <\}$ together with a unary function symbol $\exp$.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(Notation 2.2, p. 7)][krapp2019thesis] (not read; unverified). -/
abbrev orderedExpRing : Language := orderedRing.sum Language.exponential

/-- The inclusion of the language of rings into the language of ordered exponential rings. -/
abbrev ringToOrderedExpRing : Language.ring →ᴸ orderedExpRing :=
  (LHom.sumInl (L' := Language.exponential)).comp (LHom.sumInl (L' := Language.strictOrder))

/-! ### Existential and universal theories -/

section Theories

variable (L : Language) (M : Type*) [L.Structure M]

/-- **Existential theory of a structure.** For a first-order language $\mathcal{L}$ and an
$\mathcal{L}$-structure $\mathcal{M}$, the existential theory
$\operatorname{Th}_\exists(\mathcal{M})$ is the set of all existential $\mathcal{L}$-sentences that
are true in $\mathcal{M}$. A sentence is existential if it is a quantifier-free formula preceded by
finitely many (possibly no) existential quantifiers. -/
def existentialTheory : L.Theory := {φ | BoundedFormula.IsExistential φ ∧ M ⊨ φ}

/-- **Universal theory of a structure.** For a first-order language $\mathcal{L}$ and an
$\mathcal{L}$-structure $\mathcal{M}$, the universal theory $\operatorname{Th}_\forall(\mathcal{M})$
is the set of all universal $\mathcal{L}$-sentences that are true in $\mathcal{M}$. A sentence is
universal if it is a quantifier-free formula preceded by finitely many (possibly no) universal
quantifiers. -/
def universalTheory : L.Theory := {φ | BoundedFormula.IsUniversal φ ∧ M ⊨ φ}

theorem existentialTheory_subset_completeTheory :
    L.existentialTheory M ⊆ L.completeTheory M := fun _ h ↦ h.2

theorem universalTheory_subset_completeTheory :
    L.universalTheory M ⊆ L.completeTheory M := fun _ h ↦ h.2

instance instIsUniversalUniversalTheory : (L.universalTheory M).IsUniversal := ⟨fun _ h ↦ h.1⟩

variable {L} {α : Type*} {n : ℕ}

theorem BoundedFormula.IsExistential.exs {φ : L.BoundedFormula α n} (h : φ.IsExistential) :
    BoundedFormula.IsExistential φ.exs := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.ex

theorem BoundedFormula.IsUniversal.alls {φ : L.BoundedFormula α n} (h : φ.IsUniversal) :
    BoundedFormula.IsUniversal φ.alls := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.all

end Theories

end Language

/-! ### Terms and atomic formulas -/

namespace OrderedExpRing

open Language

variable {α : Type*}

instance instZeroTerm : Zero (orderedExpRing.Term α) :=
  ⟨Constants.term (Sum.inl (Sum.inl ringFunc.zero))⟩

instance instOneTerm : One (orderedExpRing.Term α) :=
  ⟨Constants.term (Sum.inl (Sum.inl ringFunc.one))⟩

instance instNegTerm : Neg (orderedExpRing.Term α) :=
  ⟨Functions.apply₁ (Sum.inl (Sum.inl ringFunc.neg))⟩

instance instAddTerm : Add (orderedExpRing.Term α) :=
  ⟨Functions.apply₂ (Sum.inl (Sum.inl ringFunc.add))⟩

instance instMulTerm : Mul (orderedExpRing.Term α) :=
  ⟨Functions.apply₂ (Sum.inl (Sum.inl ringFunc.mul))⟩

/-- The term $\exp(t)$ in the language of ordered exponential rings. -/
def expTerm (t : orderedExpRing.Term α) : orderedExpRing.Term α :=
  Functions.apply₁ (Sum.inr exponentialFunc.exp) t

/-- The atomic formula $s < t$ in the language of ordered exponential rings. -/
def ltFormula {n : ℕ} (s t : orderedExpRing.Term (α ⊕ Fin n)) : orderedExpRing.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := orderedExpRing) (Sum.inl (Sum.inr strictOrderRel.lt)) s t

variable (M : Type*) [Add M] [Mul M] [Neg M] [Zero M] [One M] [LT M]

/-- **Interpretation of the language of ordered exponential rings.** Let $M$ be a set with binary
operations $+$ and $\cdot$, a unary operation $-$, elements $0$ and $1$, a binary relation $<$ and a
function $e : M \to M$. This is the structure on $M$ for the language
$\{+, -, \cdot, 0, 1, <, \exp\}$ which interprets $\exp$ as $e$ and every other symbol as the
operation, element or relation of that name. -/
@[instance_reducible]
def interpretation (e : M → M) : orderedExpRing.Structure M :=
  letI := Ring.compatibleRingOfRing M
  letI : Language.strictOrder.Structure M := { RelMap := fun | .lt => fun x ↦ x 0 < x 1 }
  letI : Language.exponential.Structure M := { funMap := fun | .exp => fun x ↦ e (x 0) }
  inferInstance

/-- The interpretation of the language of ordered exponential rings extends the interpretation of
the language of rings by the operations of the same names. -/
theorem isExpansionOn_interpretation (e : M → M) :
    letI := Ring.compatibleRingOfRing M
    letI := interpretation M e
    ringToOrderedExpRing.IsExpansionOn M :=
  letI := Ring.compatibleRingOfRing M
  letI := interpretation M e
  ⟨fun _ _ ↦ rfl, fun r _ ↦ Empty.elim r⟩

section Realize

variable {M} (e : M → M) (v : α → M) (s t : orderedExpRing.Term α)

@[simp]
theorem realize_zero :
    letI := interpretation M e; (0 : orderedExpRing.Term α).realize v = 0 := rfl

@[simp]
theorem realize_one :
    letI := interpretation M e; (1 : orderedExpRing.Term α).realize v = 1 := rfl

@[simp]
theorem realize_neg :
    letI := interpretation M e; (-t).realize v = -t.realize v := rfl

@[simp]
theorem realize_add :
    letI := interpretation M e; (s + t).realize v = s.realize v + t.realize v := rfl

@[simp]
theorem realize_mul :
    letI := interpretation M e; (s * t).realize v = s.realize v * t.realize v := rfl

@[simp]
theorem realize_expTerm :
    letI := interpretation M e; (expTerm t).realize v = e (t.realize v) := rfl

@[simp]
theorem realize_ltFormula {n : ℕ} (s t : orderedExpRing.Term (α ⊕ Fin n)) (x : Fin n → M) :
    letI := interpretation M e
    (ltFormula s t).Realize v x ↔ s.realize (Sum.elim v x) < t.realize (Sum.elim v x) := Iff.rfl

end Realize

end OrderedExpRing

end FirstOrder

/-! ### The theory of ordered exponential fields -/

namespace OrderedExponentialField

open FirstOrder FirstOrder.Language FirstOrder.OrderedExpRing FirstOrder.Language.BoundedFormula

/-- **Ordered exponential field as a first-order structure.** An ordered exponential field
$(K, \exp)$ is a structure for the language $\{+, -, \cdot, 0, 1, <, \exp\}$, in which every symbol
is interpreted by the operation, element or relation of $K$ of that name. -/
@[instance_reducible]
def Exponential.toStructure {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E : Exponential K) : orderedExpRing.Structure K := interpretation K E.exp

/-- **Order and exponential axioms of ordered exponential fields.** The names of the axioms which
are added to the axioms of fields: $<$ is irreflexive, transitive and total, and compatible with
addition and with multiplication of positive elements; $\exp$ turns addition into multiplication, is
strictly increasing, has positive values, and has every positive element as a value. -/
inductive OrderExpAxiom : Type
  | ltIrrefl | ltTrans | ltTotal | addLt | mulPos | expAdd | expLt | expPos | expSurj

/-- The first-order sentence of each order or exponential axiom of ordered exponential fields. -/
def OrderExpAxiom.toSentence : OrderExpAxiom → orderedExpRing.Sentence
  | .ltIrrefl => ∀' ∼(ltFormula (&0) (&0))
  | .ltTrans => ∀' ∀' ∀' (ltFormula (&0) (&1) ⟹ ltFormula (&1) (&2) ⟹ ltFormula (&0) (&2))
  | .ltTotal => ∀' ∀' (ltFormula (&0) (&1) ⊔ (&0 =' &1) ⊔ ltFormula (&1) (&0))
  | .addLt => ∀' ∀' ∀' (ltFormula (&0) (&1) ⟹ ltFormula (&0 + &2) (&1 + &2))
  | .mulPos => ∀' ∀' (ltFormula 0 (&0) ⟹ ltFormula 0 (&1) ⟹ ltFormula 0 (&0 * &1))
  | .expAdd => ∀' ∀' (expTerm (&0 + &1) =' (expTerm (&0) * expTerm (&1)))
  | .expLt => ∀' ∀' (ltFormula (&0) (&1) ⟹ ltFormula (expTerm (&0)) (expTerm (&1)))
  | .expPos => ∀' (ltFormula 0 (expTerm (&0)))
  | .expSurj => ∀' (ltFormula 0 (&0) ⟹ ∃' (expTerm (&1) =' &0))

/-- The meaning of each order or exponential axiom of ordered exponential fields, in a set $M$ with
operations, a relation $<$ and a function $e : M \to M$. -/
def OrderExpAxiom.toProp (M : Type*) [Add M] [Mul M] [Zero M] [LT M] (e : M → M) :
    OrderExpAxiom → Prop
  | .ltIrrefl => ∀ x : M, ¬x < x
  | .ltTrans => ∀ x y z : M, x < y → y < z → x < z
  | .ltTotal => ∀ x y : M, (x < y ∨ x = y) ∨ y < x
  | .addLt => ∀ x y z : M, x < y → x + z < y + z
  | .mulPos => ∀ x y : M, 0 < x → 0 < y → 0 < x * y
  | .expAdd => ∀ x y : M, e (x + y) = e x * e y
  | .expLt => ∀ x y : M, x < y → e x < e y
  | .expPos => ∀ x : M, 0 < e x
  | .expSurj => ∀ y : M, 0 < y → ∃ x, e x = y

theorem OrderExpAxiom.realize_toSentence_iff {M : Type*} [Add M] [Mul M] [Neg M] [Zero M] [One M]
    [LT M] (e : M → M) (a : OrderExpAxiom) :
    letI := interpretation M e; M ⊨ a.toSentence ↔ a.toProp M e := by
  cases a <;>
    simp [toSentence, toProp, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- **Theory of ordered exponential fields.** The first-order theory $T_{\mathrm{oef}}$ in the
language $\{+, -, \cdot, 0, 1, <, \exp\}$ whose axioms are those of fields together with the
following ones: $<$ is irreflexive, transitive and total; $x < y$ implies $x + z < y + z$; $0 < x$
and $0 < y$ imply $0 < x y$; $\exp(x + y) = \exp(x) \exp(y)$; $x < y$ implies $\exp(x) < \exp(y)$;
$0 < \exp(x)$; and for every $y$ with $0 < y$ there is $x$ with $\exp(x) = y$.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(Chapter 2, pp. 7–13)][krapp2019thesis] (not read; unverified). -/
def theory : orderedExpRing.Theory :=
  ringToOrderedExpRing.onTheory Theory.field ∪ Set.range OrderExpAxiom.toSentence

/-- **Ordered exponential fields are models of their theory.** Every ordered exponential field
$(K, \exp)$, as a structure for the language $\{+, -, \cdot, 0, 1, <, \exp\}$, is a model of the
theory of ordered exponential fields. -/
theorem Exponential.model_theory {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E : Exponential K) : letI := E.toStructure; K ⊨ theory := by
  let := E.toStructure
  let := Ring.compatibleRingOfRing K
  have := isExpansionOn_interpretation K E.exp
  refine Theory.model_union_iff.2 ⟨(LHom.onTheory_model _ _).2 inferInstance, ?_⟩
  refine ⟨?_⟩
  rintro _ ⟨a, rfl⟩
  refine (OrderExpAxiom.realize_toSentence_iff E.exp a).2 ?_
  cases a with
  | ltIrrefl => exact lt_irrefl
  | ltTrans => exact fun _ _ _ ↦ lt_trans
  | ltTotal => exact fun x y ↦ or_assoc.2 (lt_trichotomy x y)
  | addLt => exact fun _ _ z h ↦ add_lt_add_left h z
  | mulPos => exact fun _ _ ↦ mul_pos
  | expAdd => exact E.exp_add
  | expLt => exact fun _ _ h ↦ E.exp_strictMono h
  | expPos => exact E.exp_pos
  | expSurj => exact fun _ ↦ E.exists_exp_eq

/-- **Models of the theory of ordered exponential fields.** A structure $M$ for the language
$\{+, -, \cdot, 0, 1, <, \exp\}$ is a model of the theory of ordered exponential fields if and only
if it is an ordered exponential field: $M$ has the structure of a linearly ordered field with an
exponential such that every symbol is interpreted by the operation, element or relation of that
name. -/
theorem model_theory_iff (M : Type*) [S : orderedExpRing.Structure M] :
    M ⊨ theory ↔ ∃ (_ : Field M) (_ : LinearOrder M) (_ : IsStrictOrderedRing M)
      (E : Exponential M), E.toStructure = S := by
  constructor
  · intro h
    obtain ⟨hF, hO⟩ := Theory.model_union_iff.1 h
    let : Language.ring.Structure M := ringToOrderedExpRing.reduct M
    have : ringToOrderedExpRing.IsExpansionOn M := LHom.isExpansionOn_reduct _ M
    have : M ⊨ Theory.field := (LHom.onTheory_model _ _).1 hF
    let F : Field M := Field.fieldOfModelField M
    let : LT M := ⟨fun x y ↦ S.RelMap (Sum.inl (Sum.inr strictOrderRel.lt)) ![x, y]⟩
    let e : M → M := fun x ↦ S.funMap (Sum.inr exponentialFunc.exp) ![x]
    have h1 (x : Fin 1 → M) : ![x 0] = x := by ext i; fin_cases i; rfl
    have h2 (x : Fin 2 → M) : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    have h0 (x : Fin 0 → M) : ![] = x := Subsingleton.elim _ _
    have hS : interpretation M e = S := by
      refine Structure.ext ?_ ?_
      · ext n f x
        rcases f with (f | f) | f
        · cases f
          · exact congrArg _ (h2 x)
          · exact congrArg _ (h2 x)
          · exact congrArg _ (h1 x)
          · exact congrArg _ (h0 x)
          · exact congrArg _ (h0 x)
        · exact f.elim
        · cases f
          exact congrArg _ (h1 x)
      · ext n r x
        rcases r with (r | r) | r
        · exact r.elim
        · cases r
          exact iff_of_eq (congrArg _ (h2 x))
        · exact r.elim
    have ax (a : OrderExpAxiom) : a.toProp M e := by
      have := hO.realize_of_mem _ ⟨a, rfl⟩
      rw [← hS] at this
      exact (OrderExpAxiom.realize_toSentence_iff e a).1 this
    classical
    have : IsStrictTotalOrder M (fun x y ↦ x < y) :=
      { irrefl := ax .ltIrrefl
        trans := ax .ltTrans
        trichotomous := fun x y hxy hyx ↦ ((ax .ltTotal x y).resolve_right hyx).resolve_left hxy }
    let O : LinearOrder M := linearOrderOfSTO (fun x y ↦ x < y)
    have : IsOrderedAddMonoid M :=
      { add_le_add_left := fun x y hxy z ↦
          hxy.elim (fun h ↦ h ▸ le_rfl) fun h ↦ Or.inr (ax .addLt x y z h) }
    have he : e 0 = 1 := by
      have h : e 0 * e 0 = e 0 * 1 := by rw [← ax .expAdd, add_zero, mul_one]
      exact mul_left_cancel₀ (ne_of_gt (ax .expPos 0)) h
    have : ZeroLEOneClass M := ⟨he ▸ le_of_lt (ax .expPos 0)⟩
    have I : IsStrictOrderedRing M := .of_mul_pos (ax .mulPos)
    exact ⟨F, O, I, .ofFun e (ax .expAdd) (ax .expLt) (ax .expPos) (ax .expSurj), hS⟩
  · rintro ⟨_, _, _, E, rfl⟩
    exact E.model_theory

/-! ### The theory of the real exponential field -/

/-- **Theory of the real exponential field.** The complete theory
$T_{\exp} = \operatorname{Th}(\mathbb{R}_{\exp})$ is the set of all sentences of the language
$\{+, -, \cdot, 0, 1, <, \exp\}$ that are true in the real exponential field
$\mathbb{R}_{\exp}$, the ordered field $\mathbb{R}$ with $\exp$ interpreted as $x \mapsto e^x$.
Its models are the models of real exponentiation. Its existential part
$T_{\exp}^{\exists}$ and its universal part $T_{\exp}^{\forall}$ are the existential theory and the
universal theory of $\mathbb{R}_{\exp}$.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(Chapter 2, pp. 7–13)][krapp2019thesis] (not read; unverified). -/
noncomputable def realExpTheory : orderedExpRing.Theory :=
  letI := realExponential.toStructure
  orderedExpRing.completeTheory ℝ

/-- **Existential theory of the real exponential field.** The set $T_{\exp}^{\exists}$ of all
existential sentences of the language $\{+, -, \cdot, 0, 1, <, \exp\}$ that are true in the real
exponential field. -/
noncomputable def realExpExistentialTheory : orderedExpRing.Theory :=
  letI := realExponential.toStructure
  orderedExpRing.existentialTheory ℝ

/-- **Universal theory of the real exponential field.** The set $T_{\exp}^{\forall}$ of all
universal sentences of the language $\{+, -, \cdot, 0, 1, <, \exp\}$ that are true in the real
exponential field. -/
noncomputable def realExpUniversalTheory : orderedExpRing.Theory :=
  letI := realExponential.toStructure
  orderedExpRing.universalTheory ℝ

/-- **The real exponential field satisfies the axioms.** Every axiom of the theory of ordered
exponential fields is in the complete theory of the real exponential field. -/
theorem theory_subset_realExpTheory : theory ⊆ realExpTheory := fun _ h ↦
  letI := realExponential.toStructure
  realExponential.model_theory.realize_of_mem _ h

/-! ### The sentence `EXP` -/

/-- **The sentence $\mathrm{EXP}$.** The first-order sentence in the language
$\{+, -, \cdot, 0, 1, <, \exp\}$ which says that for every $a$ and every $\varepsilon > 0$ there is
$\delta > 0$ such that $(\exp(a + h) - \exp(a) - \exp(a) h)^2 < (\varepsilon h)^2$ for every $h$
with $0 < h^2 < \delta^2$, and that $\exp(0) = 1$. In an ordered exponential field, the inequalities
between squares are $0 < |h| < \delta$ and $|\exp(a + h) - \exp(a) - \exp(a) h| < \varepsilon |h|$,
so the sentence says that $\exp$ is differentiable with $\exp' = \exp$ and that $\exp(0) = 1$.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(Chapter 2, pp. 7–13)][krapp2019thesis] (not read; unverified). -/
def expSentence : orderedExpRing.Sentence :=
  let r : orderedExpRing.Term (Empty ⊕ Fin 4) :=
    expTerm (&0 + &3) + -expTerm (&0) + -(expTerm (&0) * &3)
  (∀' ∀' (ltFormula 0 (&1) ⟹ ∃' (ltFormula 0 (&2) ⊓
    ∀' (ltFormula 0 (&3 * &3) ⟹ ltFormula (&3 * &3) (&2 * &2) ⟹
      ltFormula (r * r) (&1 * &3 * (&1 * &3)))))) ⊓ (expTerm 0 =' 1)

section EXP

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Meaning of the sentence $\mathrm{EXP}$.** An ordered exponential field $(K, \exp)$ satisfies
the sentence $\mathrm{EXP}$ if and only if $\exp$ is differentiable at every $x \in K$ with
derivative $\exp(x)$, in the sense of $\varepsilon$ and $\delta$ in $K$, and $\exp(0) = 1$. -/
theorem realize_expSentence_iff (E : Exponential K) :
    letI := E.toStructure
    K ⊨ expSentence ↔ (∀ x, HasDerivativeAt E.exp (E.exp x) x) ∧ E.exp 0 = 1 := by
  simp only [expSentence, Sentence.Realize, Formula.Realize, realize_inf]
  refine and_congr ?_ (by simp)
  simp only [hasDerivativeAt_iff, realize_all, realize_imp, realize_ex, realize_inf,
    realize_ltFormula]
  refine forall₂_congr fun a ε ↦ forall_congr' fun hε ↦ exists_congr fun δ ↦
    and_congr_right fun hδ ↦ forall_congr' fun h ↦ ?_
  have hε : 0 < ε := hε
  have hδ : 0 < δ := hδ
  have h1 : 0 < h * h ↔ 0 < |h| := by rw [mul_self_pos, abs_pos]
  have h2 : h * h < δ * δ ↔ |h| < δ := by rw [← sq, ← sq, sq_lt_sq, abs_of_pos hδ]
  have h3 (r : K) : r * r < ε * h * (ε * h) ↔ |r| < ε * |h| := by
    rw [← sq, ← sq, sq_lt_sq, abs_mul, abs_of_pos hε]
  rw [← h1, ← h2, ← h3, sub_eq_add_neg, sub_eq_add_neg]
  rfl

/-- **$\mathrm{EXP}$-field.** An ordered exponential field $(K, \exp)$ is an $\mathrm{EXP}$-field,
and $\exp$ is an $\mathrm{EXP}$-exponential, if $(K, \exp)$ satisfies the sentence $\mathrm{EXP}$.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(Chapter 2, pp. 7–13)][krapp2019thesis] (not read; unverified). -/
def Exponential.IsEXP (E : Exponential K) : Prop :=
  letI := E.toStructure
  K ⊨ expSentence

/-- **$\mathrm{EXP}$-fields by the derivative.** An ordered exponential field $(K, \exp)$ is an
$\mathrm{EXP}$-field if and only if $\exp$ is differentiable at every $x \in K$ with derivative
$\exp(x)$, in the sense of $\varepsilon$ and $\delta$ in $K$. The condition $\exp(0) = 1$ holds for
every exponential. -/
theorem Exponential.isEXP_iff (E : Exponential K) :
    E.IsEXP ↔ ∀ x, HasDerivativeAt E.exp (E.exp x) x :=
  (realize_expSentence_iff E).trans (and_iff_left E.exp_zero)

/-- **The real exponential field is an $\mathrm{EXP}$-field.** The ordered field $\mathbb{R}$ with
the exponential $x \mapsto e^x$ satisfies the sentence $\mathrm{EXP}$. -/
theorem isEXP_realExponential : realExponential.IsEXP :=
  realExponential.isEXP_iff.2 fun x ↦
    (hasDerivativeAt_iff_hasDerivAt _ _ _).2 (Real.hasDerivAt_exp x)

end EXP

/-! ### Exponential-polynomial sentences -/

section Poly

variable {n : ℕ}

/-- **Term of an exponential polynomial.** Let $p$ be a polynomial over $\mathbb{Z}$ in the
variables $x_1, \dots, x_n, y_1, \dots, y_n$. This is a term of the language
$\{+, -, \cdot, 0, 1, <, \exp\}$ in the variables $x_1, \dots, x_n$ which represents the exponential
polynomial $p(x_1, \dots, x_n, \exp(x_1), \dots, \exp(x_n))$: a term of the language of rings which
represents $p$ is chosen, and $\exp(x_i)$ is substituted for $y_i$. -/
noncomputable def polyTerm (p : MvPolynomial (Fin n ⊕ Fin n) ℤ) :
    orderedExpRing.Term (Empty ⊕ Fin n) :=
  (ringToOrderedExpRing.onTerm
    (Ring.termOfFreeCommRing ((freeCommRingEquivMvPolynomialInt _).symm p))).subst
    (Sum.elim (fun i ↦ &i) fun i ↦ expTerm (&i))

/-- **Value of the term of an exponential polynomial.** In an ordered exponential field $(K, \exp)$,
the term of a polynomial $p$ over $\mathbb{Z}$ in the variables $x_1, \dots, x_n, y_1, \dots, y_n$
has at $(x_1, \dots, x_n) \in K^n$ the value
$p(x_1, \dots, x_n, \exp(x_1), \dots, \exp(x_n))$. -/
theorem realize_polyTerm {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E : Exponential K) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ) (v : Empty → K) (x : Fin n → K) :
    letI := E.toStructure
    (polyTerm p).realize (Sum.elim v x) =
      MvPolynomial.aeval (Sum.elim x fun i ↦ E.exp (x i)) p := by
  let := Ring.compatibleRingOfRing K
  let := E.toStructure
  have := isExpansionOn_interpretation K E.exp
  have hv : (fun a : Fin n ⊕ Fin n ↦ ((Sum.elim (fun i ↦ &i) fun i ↦ expTerm (&i)) a :
      orderedExpRing.Term (Empty ⊕ Fin n)).realize (Sum.elim v x)) =
      Sum.elim x fun i ↦ E.exp (x i) := by
    ext (i | i) <;> rfl
  rw [polyTerm, Term.realize_subst, LHom.realize_onTerm, Ring.realize_termOfFreeCommRing, hv]
  obtain ⟨q, rfl⟩ := (freeCommRingEquivMvPolynomialInt _).surjective p
  rw [RingEquiv.symm_apply_apply]
  refine congrArg (fun f : FreeCommRing (Fin n ⊕ Fin n) →+* K ↦ f q) (?_ : _ = RingHom.comp
    (MvPolynomial.aeval (R := ℤ) (Sum.elim x fun i ↦ E.exp (x i))).toRingHom
    (freeCommRingEquivMvPolynomialInt (Fin n ⊕ Fin n)).toRingHom)
  ext a
  simp [freeCommRingEquivMvPolynomialInt]

/-- **Existential sentence of an exponential polynomial.** The sentence
$\exists x_1 \cdots \exists x_n\; p(x_1, \dots, x_n, \exp(x_1), \dots, \exp(x_n)) = 0$ for a
polynomial $p$ over $\mathbb{Z}$ in $2n$ variables. -/
noncomputable def existsPolySentence (p : MvPolynomial (Fin n ⊕ Fin n) ℤ) :
    orderedExpRing.Sentence :=
  (polyTerm p =' 0).exs

/-- **Universal sentence of an exponential polynomial.** The sentence
$\forall x_1 \cdots \forall x_n\; p(x_1, \dots, x_n, \exp(x_1), \dots, \exp(x_n)) > 0$ for a
polynomial $p$ over $\mathbb{Z}$ in $2n$ variables. -/
noncomputable def forallPolySentence (p : MvPolynomial (Fin n ⊕ Fin n) ℤ) :
    orderedExpRing.Sentence :=
  (ltFormula 0 (polyTerm p)).alls

section Realize

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (E : Exponential K)
  (p : MvPolynomial (Fin n ⊕ Fin n) ℤ)

theorem realize_existsPolySentence :
    letI := E.toStructure
    K ⊨ existsPolySentence p ↔
      ∃ x : Fin n → K, MvPolynomial.aeval (Sum.elim x fun i ↦ E.exp (x i)) p = 0 :=
  letI := E.toStructure
  realize_exs.trans <| exists_congr fun x ↦ by
    rw [realize_bdEqual, realize_polyTerm]
    rfl

theorem realize_forallPolySentence :
    letI := E.toStructure
    K ⊨ forallPolySentence p ↔
      ∀ x : Fin n → K, 0 < MvPolynomial.aeval (Sum.elim x fun i ↦ E.exp (x i)) p :=
  letI := E.toStructure
  realize_alls.trans <| forall_congr' fun x ↦ by
    rw [Exponential.toStructure, realize_ltFormula, realize_polyTerm]
    rfl

end Realize

/-- **Existential exponential-polynomial theory of the real exponential field.** The set
$T_{\exp}^{\exists}(\mathrm{pol})$ of the sentences
$\exists x_1 \cdots \exists x_n\; p(x_1, \dots, x_n) = 0$ that are true in the real exponential
field, where $n$ is a natural number and $p$ is an exponential polynomial of exponentiation depth
one over $\mathbb{Z}$ in $n$ variables.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(§4.2, pp. 70–74)][krapp2019thesis] (not read; unverified). -/
def realExpExistsPolyTheory : orderedExpRing.Theory :=
  {φ ∈ realExpTheory | ∃ (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ), φ = existsPolySentence p}

/-- **Universal exponential-polynomial theory of the real exponential field.** The set
$T_{\exp}^{\forall}(\mathrm{pol})$ of the sentences
$\forall x_1 \cdots \forall x_n\; p(x_1, \dots, x_n) > 0$ that are true in the real exponential
field, where $n$ is a natural number and $p$ is an exponential polynomial of exponentiation depth
one over $\mathbb{Z}$ in $n$ variables.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(§4.2, pp. 70–74)][krapp2019thesis] (not read; unverified). -/
def realExpForallPolyTheory : orderedExpRing.Theory :=
  {φ ∈ realExpTheory | ∃ (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ), φ = forallPolySentence p}

theorem realExpExistsPolyTheory_subset : realExpExistsPolyTheory ⊆ realExpExistentialTheory := by
  rintro _ ⟨h, n, p, rfl⟩
  exact ⟨((IsAtomic.equal _ _).isExistential).exs, h⟩

theorem realExpForallPolyTheory_subset : realExpForallPolyTheory ⊆ realExpUniversalTheory := by
  rintro _ ⟨h, n, p, rfl⟩
  exact ⟨((IsAtomic.rel _ _).isUniversal).alls, h⟩

end Poly

end OrderedExponentialField
