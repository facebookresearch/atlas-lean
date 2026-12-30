/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Field.Subfield
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Ordered exponential fields

An exponential on an ordered field `K` is an order-preserving isomorphism from the additive group
of `K` onto the multiplicative group of positive elements of `K`. This file defines exponentials,
exponentially closed subfields, the exponential of the real numbers, continuity and
differentiability over an arbitrary ordered field, and the ring of exponential polynomials of
depth one.

## Main definitions

* `OrderedExponentialField.Exponential`: an exponential on an ordered field, with its function
  `Exponential.exp` and its inverse `Exponential.log`.
* `OrderedExponentialField.Exponential.IsExponentiallyClosed`: exponentially closed subfields.
* `OrderedExponentialField.realExponential`: the exponential `x ↦ e ^ x` on `ℝ`.
* `OrderedExponentialField.IsContinuousAt`, `OrderedExponentialField.HasDerivativeAt`: continuity
  and differentiability over an ordered field, by `ε` and `δ` in the field.
* `OrderedExponentialField.ePolynomials`: the ring of `e`-polynomials over a subring.

## References

* [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
  (Chapter 2)][krapp2019thesis] (not read; unverified)
-/

@[expose] public section

namespace OrderedExponentialField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Exponentials -/

variable (K) in
/-- **Exponential on an ordered field.** Let $K$ be a linearly ordered field. An exponential on $K$
is a group isomorphism from the additive group of $K$ onto the multiplicative group $K^{>0}$ of
positive elements of $K$ that preserves and reflects the order. The field $K$ together with an
exponential on it is an ordered exponential field.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(Chapter 2, pp. 7–13)][krapp2019thesis] (not read; unverified). -/
abbrev Exponential : Type _ := Multiplicative K ≃*o {x : K // 0 < x}

namespace Exponential

/-- **The function of an exponential.** For an exponential on a linearly ordered field $K$, this is
the underlying function $\exp : K \to K$, whose values are positive. -/
def exp (E : Exponential K) (x : K) : K := (E (Multiplicative.ofAdd x) : K)

/-- **The logarithm of an exponential.** For an exponential $\exp$ on a linearly ordered field $K$,
the logarithm $\log : K^{>0} \to K$ is the inverse of $\exp : K \to K^{>0}$. -/
def log (E : Exponential K) (x : {x : K // 0 < x}) : K := (E.symm x).toAdd

variable (E : Exponential K)

theorem exp_pos (x : K) : 0 < E.exp x := (E (Multiplicative.ofAdd x)).2

theorem exp_ne_zero (x : K) : E.exp x ≠ 0 := (E.exp_pos x).ne'

theorem exp_add (x y : K) : E.exp (x + y) = E.exp x * E.exp y := by
  simp [exp, ofAdd_add]

@[simp]
theorem exp_zero : E.exp 0 = 1 := by simp [exp]

theorem exp_strictMono : StrictMono E.exp := fun _ _ h ↦
  (map_lt_map_iff E).2 h

theorem exp_lt_exp {x y : K} : E.exp x < E.exp y ↔ x < y := E.exp_strictMono.lt_iff_lt

theorem exp_injective : Function.Injective E.exp := E.exp_strictMono.injective

theorem exp_neg (x : K) : E.exp (-x) = (E.exp x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← exp_add, neg_add_cancel, exp_zero])

theorem exp_sub (x y : K) : E.exp (x - y) = E.exp x / E.exp y := by
  rw [sub_eq_add_neg, exp_add, exp_neg, div_eq_mul_inv]

@[simp]
theorem exp_log (x : {x : K // 0 < x}) : E.exp (E.log x) = x := by simp [exp, log]

@[simp]
theorem log_exp (x : K) : E.log ⟨E.exp x, E.exp_pos x⟩ = x := by simp [exp, log]

theorem exists_exp_eq {x : K} (hx : 0 < x) : ∃ y, E.exp y = x := ⟨E.log ⟨x, hx⟩, E.exp_log _⟩

@[ext]
theorem ext_exp {E F : Exponential K} (h : ∀ x, E.exp x = F.exp x) : E = F :=
  OrderMonoidIso.ext fun x ↦ Subtype.ext (h x.toAdd)

/-- **Exponentials from their functions.** Let $K$ be a linearly ordered field and let
$e : K \to K$ be strictly increasing with $e(x + y) = e(x) e(y)$ for all $x, y \in K$, such that
all values of $e$ are positive and every positive element of $K$ is a value of $e$. Then $e$ is the
function of an exponential on $K$. -/
noncomputable def ofFun (e : K → K) (add : ∀ x y, e (x + y) = e x * e y) (mono : StrictMono e)
    (pos : ∀ x, 0 < e x) (surj : ∀ y, 0 < y → ∃ x, e x = y) : Exponential K where
  toMulEquiv := MulEquiv.ofBijective
    (⟨fun x ↦ ⟨e x.toAdd, pos _⟩, fun x y ↦ Subtype.ext (add x.toAdd y.toAdd)⟩ :
      Multiplicative K →ₙ* {x : K // 0 < x})
    ⟨fun _ _ h ↦ mono.injective (congrArg Subtype.val h),
      fun y ↦ (surj y.1 y.2).imp fun _ h ↦ Subtype.ext h⟩
  map_le_map_iff' := mono.le_iff_le

@[simp]
theorem exp_ofFun (e : K → K) (add mono pos surj) (x : K) :
    (ofFun e add mono pos surj).exp x = e x := rfl

/-! ### Exponentially closed subfields -/

/-- **Exponentially closed subfield.** Let $\exp$ be an exponential on a linearly ordered field
$K$. A subfield $F \subseteq K$ is exponentially closed if the restriction of $\exp$ to $F$ is an
exponential on the ordered field $F$. -/
def IsExponentiallyClosed (F : Subfield K) : Prop :=
  ∃ E' : Exponential F, ∀ x : F, (E'.exp x : K) = E.exp x

/-- **Exponentially closed subfields by their images.** Let $\exp$ be an exponential on a linearly
ordered field $K$. A subfield $F \subseteq K$ is exponentially closed if and only if
$\exp(F) = F^{>0}$, the set of positive elements of $F$. -/
theorem isExponentiallyClosed_iff (F : Subfield K) :
    E.IsExponentiallyClosed F ↔ E.exp '' F = {x | x ∈ F ∧ 0 < x} := by
  constructor
  · rintro ⟨E', h⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h ⟨x, hx⟩ ▸ (E'.exp ⟨x, hx⟩).2, E.exp_pos x⟩
    · rintro ⟨hy, hy0⟩
      obtain ⟨x, hx⟩ := E'.exists_exp_eq (x := ⟨y, hy⟩) hy0
      exact ⟨x, x.2, by rw [← h, hx]⟩
  · intro h
    have hmem (x : F) : E.exp x ∈ F := (h.subset ⟨x, x.2, rfl⟩).1
    refine ⟨ofFun (fun x ↦ ⟨E.exp x, hmem x⟩) (fun x y ↦ Subtype.ext (E.exp_add x y))
      (fun _ _ hxy ↦ E.exp_strictMono hxy) (fun x ↦ E.exp_pos x) fun y hy ↦ ?_, fun _ ↦ rfl⟩
    obtain ⟨x, hx, hxy⟩ := h.superset ⟨y.2, hy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

end Exponential

/-- **The real exponential.** The function $x \mapsto e^x$ is an exponential on the ordered field
$\mathbb{R}$. Together with it, $\mathbb{R}$ is the real exponential field. -/
noncomputable def realExponential : Exponential ℝ :=
  .ofFun Real.exp Real.exp_add Real.exp_strictMono Real.exp_pos
    fun _ hy ↦ Real.range_exp.superset hy

@[simp]
theorem exp_realExponential (x : ℝ) : realExponential.exp x = Real.exp x := rfl

/-! ### Continuity and differentiability over an ordered field -/

section Calculus

variable {K : Type*} [Field K] [LinearOrder K]

/-- **Continuity at a point of an ordered field.** Let $K$ be a field with a linear order, let
$f : K \to K$ and let $a \in K$. The function $f$ is continuous at $a$ if for every positive
$\varepsilon \in K$ there is a positive $\delta \in K$ such that $|f(x) - f(a)| < \varepsilon$ for
every $x \in K$ with $|x - a| < \delta$. -/
def IsContinuousAt (f : K → K) (a : K) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, |x - a| < δ → |f x - f a| < ε

/-- **Continuous function on an ordered field.** A function $f : K \to K$ on a field $K$ with a
linear order is continuous on $K$ if it is continuous at every $a \in K$, in the sense of
$\varepsilon$ and $\delta$ in $K$. -/
def IsContinuous (f : K → K) : Prop := ∀ a, IsContinuousAt f a

/-- **Derivative at a point of an ordered field.** Let $K$ be a field with a linear order, let
$f : K \to K$ and let $a, b \in K$. The function $f$ is differentiable at $a$ with derivative $b$
if for every positive $\varepsilon \in K$ there is a positive $\delta \in K$ such that
$|(f(a + h) - f(a)) / h - b| < \varepsilon$ for every $h \in K$ with $0 < |h| < \delta$. -/
def HasDerivativeAt (f : K → K) (b a : K) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ h, 0 < |h| → |h| < δ → |(f (a + h) - f a) / h - b| < ε

/-- **Differentiability at a point of an ordered field.** A function $f : K \to K$ on a field $K$
with a linear order is differentiable at $a \in K$ if it has some derivative $b \in K$ at $a$, in
the sense of $\varepsilon$ and $\delta$ in $K$. -/
def IsDifferentiableAt (f : K → K) (a : K) : Prop := ∃ b, HasDerivativeAt f b a

/-- **Differentiable function on an ordered field.** A function $f : K \to K$ on a field $K$ with
a linear order is differentiable on $K$ if it is differentiable at every $a \in K$. -/
def IsDifferentiable (f : K → K) : Prop := ∀ a, IsDifferentiableAt f a

/-- **Derivatives without quotients.** Let $K$ be a linearly ordered field, let $f : K \to K$ and
let $a, b \in K$. The function $f$ is differentiable at $a$ with derivative $b$ if and only if for
every positive $\varepsilon \in K$ there is a positive $\delta \in K$ such that
$|f(a + h) - f(a) - b h| < \varepsilon |h|$ for every $h \in K$ with $0 < |h| < \delta$. -/
theorem hasDerivativeAt_iff [IsStrictOrderedRing K] (f : K → K) (b a : K) :
    HasDerivativeAt f b a ↔
      ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ h, 0 < |h| → |h| < δ →
        |f (a + h) - f a - b * h| < ε * |h| := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₃_congr fun h h0 _ ↦ ?_
  have hh : h ≠ 0 := abs_pos.1 h0
  rw [← mul_lt_mul_iff_of_pos_right h0, ← abs_mul, sub_mul, div_mul_cancel₀ _ hh]

/-- **Agreement with the derivative of real functions.** A function $f : \mathbb{R} \to \mathbb{R}$
is differentiable at $a$ with derivative $b$ in the sense of `HasDerivativeAt` if and only if it is
so in the usual sense. -/
theorem hasDerivativeAt_iff_hasDerivAt (f : ℝ → ℝ) (b a : ℝ) :
    HasDerivativeAt f b a ↔ HasDerivAt f b a := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun h ↦ ?_
  simp [Real.dist_eq, div_eq_inv_mul]

end Calculus

/-! ### Exponential polynomials of depth one -/

section Polynomials

variable {K : Type*} [CommRing K]

/-- **Ring of $e$-polynomials.** Let $K$ be a commutative ring, let $e : K \to K$ be a
function, let $A \subseteq K$ be a subring and let $n$ be a natural number. The ring of
$e$-polynomials over $A$ in $n$ variables consists of the functions
$(x_1, \dots, x_n) \mapsto p(x_1, \dots, x_n, e(x_1), \dots, e(x_n))$ from $K^n$ to $K$, where $p$
is a polynomial over $A$ in the variables $x_1, \dots, x_n, y_1, \dots, y_n$. When $K$ is
an ordered field and $e$ is an exponential on it, these are the exponential polynomials over $A$ of
exponentiation depth one. -/
noncomputable def ePolynomials (e : K → K) (A : Subring K) (n : ℕ) :
    Subring ((Fin n → K) → K) :=
  (RingHom.pi fun x : Fin n → K ↦
    (MvPolynomial.aeval (R := A) (Sum.elim x fun i ↦ e (x i)) :
      MvPolynomial (Fin n ⊕ Fin n) A →ₐ[A] K).toRingHom).range

theorem mem_ePolynomials_iff {e : K → K} {A : Subring K} {n : ℕ} {f : (Fin n → K) → K} :
    f ∈ ePolynomials e A n ↔ ∃ p : MvPolynomial (Fin n ⊕ Fin n) A,
      ∀ x, f x = MvPolynomial.aeval (Sum.elim x fun i ↦ e (x i)) p := by
  simp only [ePolynomials, RingHom.mem_range]
  exact exists_congr fun p ↦ ⟨fun h x ↦ (congrFun h x).symm, fun h ↦ funext fun x ↦ (h x).symm⟩

/-- **Exponential polynomials in no variables.** Let $K$ be a commutative ring, let
$e : K \to K$ be a function and let $A \subseteq K$ be a subring. The $e$-polynomials over $A$ in
$n = 0$ variables are the constants from $A$. -/
theorem mem_ePolynomials_zero_iff {e : K → K} {A : Subring K} {f : (Fin 0 → K) → K} :
    f ∈ ePolynomials e A 0 ↔ ∃ a ∈ A, ∀ x, f x = a := by
  rw [mem_ePolynomials_iff]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨f default, ?_, fun x ↦ by rw [Subsingleton.elim x default]⟩
    obtain ⟨a, rfl⟩ := MvPolynomial.C_surjective (R := A) (Fin 0 ⊕ Fin 0) p
    rw [hp default, MvPolynomial.aeval_C]
    exact a.2
  · rintro ⟨a, ha, h⟩
    exact ⟨MvPolynomial.C ⟨a, ha⟩, fun x ↦ by rw [h, MvPolynomial.aeval_C]; rfl⟩

end Polynomials

end OrderedExponentialField
