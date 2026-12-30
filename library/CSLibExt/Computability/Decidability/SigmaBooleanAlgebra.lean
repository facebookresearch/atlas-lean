/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import CSLibExt.Computability.Decidability.Degrees
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.Ideal
public import Mathlib.Order.SupClosed

/-!
# Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density

A Σ⁰ₙ-Boolean algebra is a structure `(ℕ; ∨, ∧, ¯; ≈)` with computable operations and a Σ⁰ₙ
congruence `≈` whose quotient is a Boolean algebra. It is effectively dense when some total
function computable relative to the `(n - 1)`-st Turing jump of `∅` sends every element `x ≉ 0`
to an element strictly between `0` and `x`. A Σ⁰ₙ-ideal is a Σ⁰ₙ set `J` of numbers such that
some ideal `I` of the quotient has `J = {x : [x]_≈ ∈ I}`, and `I(B)` is the set of the
Σ⁰ₙ-ideals of `B`, ordered by inclusion.

## Main definitions

* `Cslib.Decidability.SigmaBooleanAlgebra n`: the Σ⁰ₙ-Boolean algebras.
* `SigmaBooleanAlgebra.Quot`, `SigmaBooleanAlgebra.cls`: the quotient Boolean algebra and the class
  of a number.
* `SigmaBooleanAlgebra.Le`, `SigmaBooleanAlgebra.Lt`, `SigmaBooleanAlgebra.IsZero`: the relations
  `x ⪯ y` and `x ≺ y` on numbers, and the numbers in the class of the least element.
* `SigmaBooleanAlgebra.IsEffectivelyDense`: effective density.
* `SigmaBooleanAlgebra.IsSigmaIdeal`, `SigmaBooleanAlgebra.SigmaIdeals`: the Σ⁰ₙ-ideals and the set
  `I(B)` of them, ordered by inclusion.

## Main results

* `SigmaBooleanAlgebra.rel_iff_le_and_le`: `x ≈ y` exactly when `x ⪯ y` and `y ⪯ x`.
* `SigmaBooleanAlgebra.isZero_iff_cls_eq_bot`: the numbers of the class of the least element.
* `SigmaBooleanAlgebra.isIdeal_iff`: the ideals of the quotient are its nonempty subsets closed
  under joins and under passing to smaller elements.

## References

* B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
  primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074
  (not read; unverified); read in arXiv:2311.15253v1, titled there *A note on the degree
  structure of primitive recursive m-reducibility*: Section 2, with Definition 2.1 and
  Notation 2.2 (pp. 2–3).
-/

public section

open scoped Computability

namespace Cslib.Decidability

/-- **Σ⁰ₙ-Boolean algebras.** For a natural number `n` (the source takes `n ≥ 1`), a Σ⁰ₙ-Boolean
algebra `B = (ℕ; ∨, ∧, ¯; ≈)` consists of binary operations `∨` and `∧` and a unary operation `¯`
on `ℕ`, all computable, and a binary relation `≈` on `ℕ` such that:

* `≈` is Σ⁰ₙ, as the set of the codes `⟨x, y⟩` of its pairs;
* `≈` is a congruence of `(ℕ; ∨, ∧, ¯)`: an equivalence relation that the three operations
  respect;
* the quotient of `(ℕ; ∨, ∧, ¯)` by `≈` is a Boolean algebra: some Boolean algebra structure on the
  quotient has the operations induced by `∨`, `∧` and `¯` as its join, meet and complement.

As in Mathlib's `BooleanAlgebra`, the quotient may have a single element.

Source: the ATLAS roadmap page *Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density*;
B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074 (not
read; unverified); read in arXiv:2311.15253v1, titled there *A note on the degree structure of
primitive recursive m-reducibility*: Section 2 (p. 2). -/
structure SigmaBooleanAlgebra (n : ℕ) where
  /-- The operation `∨`. -/
  sup : ℕ → ℕ → ℕ
  /-- The operation `∧`. -/
  inf : ℕ → ℕ → ℕ
  /-- The operation `¯`. -/
  compl : ℕ → ℕ
  /-- The relation `≈`. -/
  rel : ℕ → ℕ → Prop
  /-- The operation `∨` is computable. -/
  computable_sup : Computable₂ sup
  /-- The operation `∧` is computable. -/
  computable_inf : Computable₂ inf
  /-- The operation `¯` is computable. -/
  computable_compl : Computable compl
  /-- The relation `≈` is Σ⁰ₙ. -/
  isSigma_rel : IsSigma n fun p ↦ rel p.unpair.1 p.unpair.2
  /-- The relation `≈` is an equivalence relation. -/
  equivalence_rel : Equivalence rel
  /-- The operation `∨` respects `≈`. -/
  rel_sup : ∀ {a b c d : ℕ}, rel a b → rel c d → rel (sup a c) (sup b d)
  /-- The operation `∧` respects `≈`. -/
  rel_inf : ∀ {a b c d : ℕ}, rel a b → rel c d → rel (inf a c) (inf b d)
  /-- The operation `¯` respects `≈`. -/
  rel_compl : ∀ {a b : ℕ}, rel a b → rel (compl a) (compl b)
  /-- The quotient by `≈` is a Boolean algebra whose join, meet and complement are induced by `∨`,
  `∧` and `¯`. -/
  exists_booleanAlgebra :
    ∃ inst : BooleanAlgebra (Quotient (Setoid.mk rel equivalence_rel)), letI := inst
      (∀ a b, Quotient.mk (Setoid.mk rel equivalence_rel) (sup a b) =
          Quotient.mk (Setoid.mk rel equivalence_rel) a ⊔
            Quotient.mk (Setoid.mk rel equivalence_rel) b) ∧
        (∀ a b, Quotient.mk (Setoid.mk rel equivalence_rel) (inf a b) =
          Quotient.mk (Setoid.mk rel equivalence_rel) a ⊓
            Quotient.mk (Setoid.mk rel equivalence_rel) b) ∧
        ∀ a, Quotient.mk (Setoid.mk rel equivalence_rel) (compl a) =
          (Quotient.mk (Setoid.mk rel equivalence_rel) a)ᶜ

namespace SigmaBooleanAlgebra

variable {n : ℕ} (B : SigmaBooleanAlgebra n)

/-- **The congruence of a Σ⁰ₙ-Boolean algebra as a setoid.** The relation `≈` of a Σ⁰ₙ-Boolean
algebra `B`, as an equivalence relation on `ℕ`.

Source: derived here, from the definition of Σ⁰ₙ-Boolean algebras. -/
abbrev setoid : Setoid ℕ :=
  Setoid.mk B.rel B.equivalence_rel

/-- **The quotient Boolean algebra.** The quotient of `(ℕ; ∨, ∧, ¯)` by the congruence `≈` of a
Σ⁰ₙ-Boolean algebra `B`.

Source: the ATLAS roadmap page *Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density*;
B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074 (not
read; unverified); read in arXiv:2311.15253v1: Section 2 (p. 2). -/
abbrev Quot : Type :=
  Quotient B.setoid

/-- **The class of a number.** The class `[x]_≈` of a number `x` in the quotient of a Σ⁰ₙ-Boolean
algebra `B`.

Source: derived here, from the definition of the quotient. -/
def cls (x : ℕ) : B.Quot :=
  Quotient.mk B.setoid x

/-- **The Boolean algebra of the quotient.** The quotient of a Σ⁰ₙ-Boolean algebra `B` carries a
Boolean algebra structure whose join, meet and complement are induced by `∨`, `∧` and `¯`; this
instance is one such structure (`cls_sup`, `cls_inf`, `cls_compl`).

Source: derived here, from the definition of Σ⁰ₙ-Boolean algebras. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra B.Quot :=
  Classical.choose B.exists_booleanAlgebra

/-- **The join of the quotient.** For numbers `a` and `b`, `[a ∨ b]_≈ = [a]_≈ ⊔ [b]_≈`.

Source: derived here, from the definition of Σ⁰ₙ-Boolean algebras. -/
theorem cls_sup (a b : ℕ) : B.cls (B.sup a b) = B.cls a ⊔ B.cls b :=
  (Classical.choose_spec B.exists_booleanAlgebra).1 a b

/-- **The meet of the quotient.** For numbers `a` and `b`, `[a ∧ b]_≈ = [a]_≈ ⊓ [b]_≈`.

Source: derived here, from the definition of Σ⁰ₙ-Boolean algebras. -/
theorem cls_inf (a b : ℕ) : B.cls (B.inf a b) = B.cls a ⊓ B.cls b :=
  (Classical.choose_spec B.exists_booleanAlgebra).2.1 a b

/-- **The complement of the quotient.** For a number `a`, `[ā]_≈` is the complement of `[a]_≈`.

Source: derived here, from the definition of Σ⁰ₙ-Boolean algebras. -/
theorem cls_compl (a : ℕ) : B.cls (B.compl a) = (B.cls a)ᶜ :=
  (Classical.choose_spec B.exists_booleanAlgebra).2.2 a

/-- **Equal classes.** For numbers `x` and `y`, `[x]_≈ = [y]_≈` exactly when `x ≈ y`.

Source: Mathlib's `Quotient.eq`, for the setoid of `≈`. -/
theorem cls_eq_cls {x y : ℕ} : B.cls x = B.cls y ↔ B.rel x y :=
  Quotient.eq (r := B.setoid)

/-- **Every element of the quotient is a class.** Every element of the quotient of a Σ⁰ₙ-Boolean
algebra `B` is `[x]_≈` for some number `x`.

Source: Mathlib's `Quotient.mk_surjective`, for the setoid of `≈`. -/
theorem cls_surjective : Function.Surjective B.cls :=
  Quotient.mk_surjective

/-- **The relation `x ⪯ y`.** In a Σ⁰ₙ-Boolean algebra `B`, `x ⪯ y` means `x ∨ y ≈ y`.

Source: the ATLAS roadmap page *Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density*;
B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074 (not
read; unverified); read in arXiv:2311.15253v1: Section 2 (p. 2). -/
def Le (x y : ℕ) : Prop :=
  B.rel (B.sup x y) y

/-- **The relation `x ≺ y`.** In a Σ⁰ₙ-Boolean algebra `B`, `x ≺ y` means `x ⪯ y` and not
`y ⪯ x`.

Source: the ATLAS roadmap page *Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density*;
B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074 (not
read; unverified); read in arXiv:2311.15253v1: Definition 2.1 (p. 2). -/
def Lt (x y : ℕ) : Prop :=
  B.Le x y ∧ ¬ B.Le y x

/-- **The numbers of the least element.** In a Σ⁰ₙ-Boolean algebra `B`, a number `z` is a number
`0_B` of the class of the least element when `z ⪯ x` for every number `x`
(`isZero_iff_cls_eq_bot`).

Source: the ATLAS roadmap page *Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density*;
B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074 (not
read; unverified); read in arXiv:2311.15253v1: Section 2 (p. 2). -/
def IsZero (z : ℕ) : Prop :=
  ∀ x, B.Le z x

/-- **The relation `x ⪯ y` unfolded.** In a Σ⁰ₙ-Boolean algebra `B`, `x ⪯ y` exactly when
`x ∨ y ≈ y`.

Source: derived here, from the definition. -/
theorem le_iff {x y : ℕ} : B.Le x y ↔ B.rel (B.sup x y) y := by
  rfl

/-- **The relation `x ≺ y` unfolded.** In a Σ⁰ₙ-Boolean algebra `B`, `x ≺ y` exactly when `x ⪯ y`
and not `y ⪯ x`.

Source: derived here, from the definition. -/
theorem lt_iff {x y : ℕ} : B.Lt x y ↔ B.Le x y ∧ ¬ B.Le y x := by
  rfl

/-- **The numbers of the least element, unfolded.** In a Σ⁰ₙ-Boolean algebra `B`, `z` is a number of
the class of the least element exactly when `z ⪯ x` for every `x`.

Source: derived here, from the definition. -/
theorem isZero_iff {z : ℕ} : B.IsZero z ↔ ∀ x, B.Le z x := by
  rfl

/-- **`x ⪯ y` in the quotient.** In a Σ⁰ₙ-Boolean algebra `B`, `x ⪯ y` exactly when
`[x]_≈ ≤ [y]_≈` in the quotient Boolean algebra.

Source: derived here. -/
theorem le_iff_cls_le {x y : ℕ} : B.Le x y ↔ B.cls x ≤ B.cls y := by
  rw [le_iff, ← cls_eq_cls, cls_sup, sup_eq_right]

/-- **`x ≺ y` in the quotient.** In a Σ⁰ₙ-Boolean algebra `B`, `x ≺ y` exactly when
`[x]_≈ < [y]_≈` in the quotient Boolean algebra.

Source: derived here. -/
theorem lt_iff_cls_lt {x y : ℕ} : B.Lt x y ↔ B.cls x < B.cls y := by
  rw [lt_iff, le_iff_cls_le, le_iff_cls_le, lt_iff_le_not_ge]

/-- **`≈` from `⪯`.** In a Σ⁰ₙ-Boolean algebra `B`, `x ≈ y` exactly when `x ⪯ y` and `y ⪯ x`.

Source: the ATLAS roadmap page *Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density*;
B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074 (not
read; unverified); read in arXiv:2311.15253v1: Section 2 (p. 2), which states it without a proof;
the proof is derived here. -/
theorem rel_iff_le_and_le {x y : ℕ} : B.rel x y ↔ B.Le x y ∧ B.Le y x := by
  rw [le_iff_cls_le, le_iff_cls_le, ← le_antisymm_iff, cls_eq_cls]

/-- **The numbers of the least element in the quotient.** In a Σ⁰ₙ-Boolean algebra `B`, a number
`z` has `z ⪯ x` for every `x` exactly when its class `[z]_≈` is the least element `⊥` of the
quotient Boolean algebra.

Source: derived here. -/
theorem isZero_iff_cls_eq_bot {z : ℕ} : B.IsZero z ↔ B.cls z = ⊥ := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := B.cls_surjective ⊥
    have hzw := B.le_iff_cls_le.1 (h w)
    rw [hw] at hzw
    exact le_bot_iff.1 hzw
  · intro h x
    rw [le_iff_cls_le, h]
    exact bot_le

/-- **Effectively dense Σ⁰ₙ-Boolean algebras.** A Σ⁰ₙ-Boolean algebra `B` is effectively dense when
some total function `F : ℕ → ℕ`, Turing reducible to the `(n - 1)`-fold Turing jump `∅^(n - 1)` of
the empty set (with `∅^(0) = ∅`), has `0_B ≺ F x ≺ x` for every number `x` with `x ≉ 0_B`, where
`0_B` is a number of the class of the least element. For `n = 0`, outside the source's range
`n ≥ 1`, the truncated difference `n - 1` is `0`, so `F` is then computable.

Source: the ATLAS roadmap page *Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density*;
B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074 (not
read; unverified); read in arXiv:2311.15253v1: Definition 2.1 (p. 2), which asks for a total
Δ⁰ₙ-computable function. -/
def IsEffectivelyDense : Prop :=
  ∃ F : ℕ → ℕ, (F : ℕ →. ℕ) ≤ᵀ charFun ((Jump)^[n - 1] fun _ ↦ False) ∧
    ∀ x z, B.IsZero z → ¬ B.rel x z → B.Lt z (F x) ∧ B.Lt (F x) x

/-- **Effective density unfolded.** A Σ⁰ₙ-Boolean algebra `B` is effectively dense exactly when some
total function `F`, Turing reducible to `∅^(n - 1)`, has `z ≺ F x ≺ x` for every `x` and every
number `z` of the class of the least element with `x ≉ z`.

Source: derived here, from the definition. -/
theorem isEffectivelyDense_iff :
    B.IsEffectivelyDense ↔
      ∃ F : ℕ → ℕ, (F : ℕ →. ℕ) ≤ᵀ charFun ((Jump)^[n - 1] fun _ ↦ False) ∧
        ∀ x z, B.IsZero z → ¬ B.rel x z → B.Lt z (F x) ∧ B.Lt (F x) x := by
  rfl

/-- **Ideals of the quotient.** A subset `I` of the quotient Boolean algebra of a Σ⁰ₙ-Boolean
algebra `B` is an ideal in Mathlib's sense `Order.IsIdeal` (nonempty, downward closed and
directed) exactly when it is nonempty, closed under joins and closed under passing to smaller
elements. Corollary of `IsLowerSet.supClosed_iff_directedOn`.

Source: the ATLAS roadmap page *Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density*, for
the second description; B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of
the degree structure of primitive recursive m-reducibility*, Journal of Logic and Computation 35(4)
(2025), exae074 (not read; unverified); read in arXiv:2311.15253v1: Section 2 (pp. 2–3); the
proof is derived here. -/
theorem isIdeal_iff (I : Set B.Quot) :
    Order.IsIdeal I ↔
      I.Nonempty ∧ (∀ a ∈ I, ∀ b ∈ I, a ⊔ b ∈ I) ∧ ∀ a ∈ I, ∀ b ≤ a, b ∈ I := by
  constructor
  · intro h
    exact ⟨h.Nonempty, fun a ha b hb ↦ h.IsLowerSet.supClosed_iff_directedOn.2 h.Directed ha hb,
      fun a ha b hba ↦ h.IsLowerSet hba ha⟩
  · rintro ⟨hne, hsup, hlow⟩
    have hI : IsLowerSet I := fun a b hba ha ↦ hlow a ha b hba
    exact ⟨hI, hne, hI.supClosed_iff_directedOn.1 fun a ha b hb ↦ hsup a ha b hb⟩

/-- **Σ⁰ₙ-ideals.** A set `J ⊆ ℕ` is a Σ⁰ₙ-ideal of a Σ⁰ₙ-Boolean algebra `B` when `J` is Σ⁰ₙ and
some ideal `I` of the quotient Boolean algebra has `J = {x : [x]_≈ ∈ I}`, an ideal being a
nonempty subset closed under joins and under passing to smaller elements (`isIdeal_iff`).

Source: the ATLAS roadmap page *Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density*;
B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074 (not
read; unverified); read in arXiv:2311.15253v1: Section 2 (pp. 2–3). -/
def IsSigmaIdeal (J : Set ℕ) : Prop :=
  IsSigma n (· ∈ J) ∧ ∃ I : Set B.Quot, Order.IsIdeal I ∧ J = B.cls ⁻¹' I

/-- **Σ⁰ₙ-ideals unfolded.** A set `J ⊆ ℕ` is a Σ⁰ₙ-ideal of a Σ⁰ₙ-Boolean algebra `B` exactly when
`J` is Σ⁰ₙ and some ideal `I` of the quotient has `J = {x : [x]_≈ ∈ I}`.

Source: derived here, from the definition. -/
theorem isSigmaIdeal_iff {J : Set ℕ} :
    B.IsSigmaIdeal J ↔ IsSigma n (· ∈ J) ∧ ∃ I : Set B.Quot, Order.IsIdeal I ∧ J = B.cls ⁻¹' I := by
  rfl

/-- **The Σ⁰ₙ-ideals `I(B)`.** For a Σ⁰ₙ-Boolean algebra `B`, `I(B)` is the set of the Σ⁰ₙ-ideals of
`B`, ordered by inclusion (`sigmaIdeals_le_iff`).

Source: the ATLAS roadmap page *Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density*;
B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074 (not
read; unverified); read in arXiv:2311.15253v1: Notation 2.2 (p. 3). -/
abbrev SigmaIdeals : Type :=
  {J : Set ℕ // B.IsSigmaIdeal J}

/-- **The order of `I(B)`.** For Σ⁰ₙ-ideals `J` and `K` of a Σ⁰ₙ-Boolean algebra, `J ≤ K` in `I(B)`
exactly when `J ⊆ K`. Corollary of `Subtype.coe_le_coe`.

Source: derived here, from the definition of `I(B)`. -/
theorem sigmaIdeals_le_iff {J K : B.SigmaIdeals} : J ≤ K ↔ (J : Set ℕ) ⊆ K :=
  (Subtype.coe_le_coe (x := J) (y := K)).symm

end SigmaBooleanAlgebra

end Cslib.Decidability
