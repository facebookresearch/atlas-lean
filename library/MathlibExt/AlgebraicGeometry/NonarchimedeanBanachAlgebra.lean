/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Algebra.Algebra.Hom

/-!
# Non-Archimedean Banach algebras

The defining contract of commutative unital non-Archimedean Banach algebras over a normed
field, bundled with the bounded and contractive `k`-algebra homomorphisms and the admissible
surjections between algebras carrying such norms.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.NonarchimedeanBanachAlgebraWanted

@[nolint docBlame]
public def BanachNormConds
    (k : Type) [NormedField k]
    (A : Type) [CommRing A] [Algebra k A] (norm : A → ℝ) : Prop :=
  (∀ f : A, 0 ≤ norm f) ∧
  (∀ f : A, norm f = 0 ↔ f = 0) ∧
  (∀ f g : A, norm (f + g) ≤ max (norm f) (norm g)) ∧
  (∀ f g : A, norm (f * g) ≤ norm f * norm g) ∧
  (Nontrivial A → norm 1 = 1) ∧
  (∀ (a : k) (f : A), norm (a • f) = ‖a‖ * norm f) ∧
  (∀ u : ℕ → A,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      norm (u m - u n) < ε) →
    ∃ a : A, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      norm (u n - a) < ε)

@[nolint docBlame]
public structure BanachDefData
    (k : Type) [NormedField k] where
  BanachNorm : ∀ (A : Type) [CommRing A] [Algebra k A], (A → ℝ) → Prop
  IsBounded : ∀ (A B : Type) [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (normA : A → ℝ) (normB : B → ℝ)
    (_ : BanachNormConds k A normA) (_ : BanachNormConds k B normB),
    (A →ₐ[k] B) → Prop
  IsContractive : ∀ (A B : Type) [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (normA : A → ℝ) (normB : B → ℝ)
    (_ : BanachNormConds k A normA) (_ : BanachNormConds k B normB),
    (A →ₐ[k] B) → Prop
  IsAdmissibleSurjection : ∀ (A B : Type) [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (normA : A → ℝ) (normB : B → ℝ)
    (_ : BanachNormConds k A normA) (_ : BanachNormConds k B normB),
    (A →ₐ[k] B) → Prop

attribute [nolint docBlame] BanachDefData.BanachNorm BanachDefData.IsBounded
  BanachDefData.IsContractive BanachDefData.IsAdmissibleSurjection

/-- **Non-Archimedean Banach algebras** over a valued field.

Let `(k, |·|)` be a valued field, i.e. a `NormedField`. The definitions below need no
further assumption on `k`. The source setting, a complete non-Archimedean valued field
(`IsUltrametricDist k`, so `‖a + b‖ ≤ max ‖a‖ ‖b‖` for all `a, b ∈ k`, and
`CompleteSpace k`), is the special case; over an Archimedean field only the zero algebra
admits such a norm. No nontriviality is assumed on the absolute value, so the trivially valued
case (`|a| = 1` for `a ≠ 0`) is included.

This bundles the four defining predicates of `BanachDefData k`, each pinned by
its stated equivalence, so the bundle merely names these notions and does not
assert that any algebra admits such a norm.

`data.BanachNorm A norm` holds exactly when `norm : A → ℝ` takes values in `ℝ≥0`
(`0 ≤ norm f` for all `f`) and, for all `f, g ∈ A` and `a ∈ k`:

1. `norm f = 0 ↔ f = 0`;
2. `norm (f + g) ≤ max (norm f) (norm g)`;
3. `norm (f * g) ≤ norm f * norm g`;
4. `norm 1 = 1` whenever `Nontrivial A`;
5. `norm (a • f) = ‖a‖ * norm f`;
6. `A` is complete for `d f g = norm (f - g)`: every Cauchy sequence converges.

A non-Archimedean `k`-Banach algebra is a commutative unital `k`-algebra `A`
equipped with a norm satisfying `data.BanachNorm`.

For commutative unital `k`-algebras `A`, `B` with norms `normA`, `normB`
satisfying `data.BanachNorm` (witnessed by `hA`, `hB`, so every value is
nonnegative and the quotient-norm `sInf` below is over nonnegative values), a
`k`-algebra homomorphism `φ : A →ₐ[k] B` is:

- **bounded** (`data.IsBounded`):
  `∃ C : ℝ, 0 < C ∧ ∀ f, normB (φ f) ≤ C * normA f`;
- **contractive** (`data.IsContractive`):
  `∀ f, normB (φ f) ≤ normA f`, i.e. bounded with constant `C = 1`;
- **an admissible surjection** (`data.IsAdmissibleSurjection`): `Function.Surjective φ`
  and, with the quotient norm `q g = sInf {r | ∃ f, φ f = g ∧ normA f = r}`,
  `∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ g, normB g ≤ C₁ * q g ∧ q g ≤ C₂ * normB g`.

Sources: Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over
Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American
Mathematical Society, 1990 (https://doi.org/10.1090/surv/033), Section 1.1,
pp. 10–12; Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert,
*Non-Archimedean Analysis*, Grundlehren der mathematischen Wissenschaften 261,
Springer, 1984 (https://doi.org/10.1007/978-3-642-52229-1), Chapter 1,
Sections 1.2–1.5, and Chapter 3, Section 3.1. -/
@[nolint defsWithUnderscore]
public def nonarchimedean_banach_algebra
    (k : Type) [NormedField k] :
    { data : BanachDefData k //
      (∀ (A : Type) [CommRing A] [Algebra k A] (norm : A → ℝ),
        data.BanachNorm A norm ↔ BanachNormConds k A norm) ∧
      (∀ (A B : Type) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
        (normA : A → ℝ) (normB : B → ℝ)
        (hA : BanachNormConds k A normA) (hB : BanachNormConds k B normB)
        (φ : A →ₐ[k] B),
        data.IsBounded A B normA normB hA hB φ ↔
          ∃ C : ℝ, 0 < C ∧ ∀ f : A, normB (φ f) ≤ C * normA f) ∧
      (∀ (A B : Type) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
        (normA : A → ℝ) (normB : B → ℝ)
        (hA : BanachNormConds k A normA) (hB : BanachNormConds k B normB)
        (φ : A →ₐ[k] B),
        data.IsContractive A B normA normB hA hB φ ↔
          ∀ f : A, normB (φ f) ≤ normA f) ∧
      (∀ (A B : Type) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
        (normA : A → ℝ) (normB : B → ℝ)
        (hA : BanachNormConds k A normA) (hB : BanachNormConds k B normB)
        (φ : A →ₐ[k] B),
        data.IsAdmissibleSurjection A B normA normB hA hB φ ↔
          Function.Surjective φ ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ g : B,
            normB g ≤ C₁ * sInf { r : ℝ | ∃ f : A, φ f = g ∧ normA f = r } ∧
            sInf { r : ℝ | ∃ f : A, φ f = g ∧ normA f = r } ≤ C₂ * normB g) } :=
  ⟨{ BanachNorm := fun A _ _ norm ↦ BanachNormConds k A norm
     IsBounded := fun A _B _ _ _ _ normA normB _ _ φ ↦
       ∃ C : ℝ, 0 < C ∧ ∀ f : A, normB (φ f) ≤ C * normA f
     IsContractive := fun A _B _ _ _ _ normA normB _ _ φ ↦
       ∀ f : A, normB (φ f) ≤ normA f
     IsAdmissibleSurjection := fun A B _ _ _ _ normA normB _ _ φ ↦
       Function.Surjective φ ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ g : B,
         normB g ≤ C₁ * sInf { r : ℝ | ∃ f : A, φ f = g ∧ normA f = r } ∧
         sInf { r : ℝ | ∃ f : A, φ f = g ∧ normA f = r } ≤ C₂ * normB g },
    fun _ _ _ _ ↦ Iff.rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ ↦ Iff.rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ ↦ Iff.rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ ↦ Iff.rfl⟩

end WantedExt.AlgebraicGeometry.NonarchimedeanBanachAlgebraWanted
