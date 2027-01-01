/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.SplitLimits

/-!
# K-injective row-prefix limits from actual finite-cone data

Suppose the empty row prefix is zero and each successor prefix is an actual
degreewise-split extension by the next K-injective row complex. Native finite
extension closure gives K-injectivity at every prefix. Its actual bonding
sections then give K-injectivity of the inverse limit. Applying this to an
existing limiting product-total prefix cone retains its original cone point
and needs no supplied model isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- Actual split row-extension data gives K-injectivity of every nonnegative finite prefix. -/
theorem isKInjective_rowPrefix (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (R : ℕ → CochainComplex C ℤ) [∀ n, (R n).IsKInjective]
    (ι : ∀ n, R n ⟶ T.obj (op (n + 1)))
    (w : ∀ n, ι n ≫ T.map (homOfLE (Nat.le_succ n)).op = 0)
    (σ : ∀ (n : ℕ) (q : ℤ), ((ShortComplex.mk (ι n)
      (T.map (homOfLE (Nat.le_succ n)).op) (w n)).map
        (HomologicalComplex.eval C (.up ℤ) q)).Splitting)
    (h₀ : IsZero (T.obj (op 0))) (n : ℕ) : (T.obj (op n)).IsKInjective := by
  induction n with
  | zero => exact isKInjective_of_isZero _ h₀
  | succ n hn =>
      letI := hn
      exact isKInjective_middle_of_degreewiseSplit
        (ShortComplex.mk (ι n) (T.map (homOfLE (Nat.le_succ n)).op) (w n)) (σ n)

/-- The same actual finite-prefix splittings provide the original degreewise bonding sections. -/
theorem isKInjective_limit_of_rowPrefixes (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]
    (R : ℕ → CochainComplex C ℤ) [∀ n, (R n).IsKInjective]
    (ι : ∀ n, R n ⟶ T.obj (op (n + 1)))
    (w : ∀ n, ι n ≫ T.map (homOfLE (Nat.le_succ n)).op = 0)
    (σ : ∀ (n : ℕ) (q : ℤ), ((ShortComplex.mk (ι n)
      (T.map (homOfLE (Nat.le_succ n)).op) (w n)).map
        (HomologicalComplex.eval C (.up ℤ) q)).Splitting)
    (h₀ : IsZero (T.obj (op 0))) : (limit T).IsKInjective := by
  letI (n : ℕ) : (T.obj (op n)).IsKInjective := isKInjective_rowPrefix T R ι w σ h₀ n
  exact isKInjective_limit_of_bondingSections T (fun n q => (σ n q).s)
    (fun n q => (σ n q).s_g)

/-- A computed native limiting row-prefix cone gives K-injectivity of its original point. -/
theorem isKInjective_of_rowPrefixLimitCone (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (s : Cone T) (hs : IsLimit s)
    (R : ℕ → CochainComplex C ℤ) [∀ n, (R n).IsKInjective]
    (ι : ∀ n, R n ⟶ T.obj (op (n + 1)))
    (w : ∀ n, ι n ≫ T.map (homOfLE (Nat.le_succ n)).op = 0)
    (σ : ∀ (n : ℕ) (q : ℤ), ((ShortComplex.mk (ι n)
      (T.map (homOfLE (Nat.le_succ n)).op) (w n)).map
        (HomologicalComplex.eval C (.up ℤ) q)).Splitting)
    (h₀ : IsZero (T.obj (op 0))) : s.pt.IsKInjective := by
  letI : HasLimit T := HasLimit.mk ⟨s, hs⟩
  have limitKInjective : (limit T).IsKInjective :=
    isKInjective_limit_of_rowPrefixes T R ι w σ h₀
  let toConePoint : limit T ≅ s.pt :=
    (IsLimit.conePointUniqueUpToIso hs (limit.isLimit T)).symm
  exact (isKInjective_iff_of_iso toConePoint).mp limitKInjective

end CochainComplex
