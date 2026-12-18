/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveCoefficientZeroProfiles
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Joint bounds for finite families of projective coefficient maps

A family of coefficient transformations indexed by \(i\) is tested at one
common small regular generator. Its actual generator arrows form a native
discrete Arrow diagram. The diagram's support is the union of the actual
finite-projective supports, and its strict bounds are uniform bounds for
all coefficient maps on all finite projective modules.

For finite \(i\), local generator bounds \(d_i\) give the explicit maximum
\(\sup_i d_i\), with empty maximum zero. Exact degree still requires an
actual nonzero component; an empty family supplies no boundary witness.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uI uR vM uE vE

namespace CategoryTheory.FunctorFamily

variable {I : Type uI} {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]

/-- **The actual joint generator Arrow family.** Degree \(n\) has arrow
\(\alpha_{n,i,\operatorname{Shrink}R}\) at each discrete index \(i\).

**Hypotheses.** \(F_{n,i},G_{n,i}\) are the displayed module functors and
\(\alpha_{n,i}\) their actual transformations. The ring is small in the
carrier universe; no finite-index or additive-functor assumption defines
this diagram.

Source: derived here. -/
def finiteProjectiveJointGeneratorArrows
    (F G : ℕ → I → ModuleCat.{vM} R ⥤ E)
    (α : ∀ n i, F n i ⟶ G n i) : ℕ → Discrete I ⥤ Arrow E :=
  fun n => Discrete.functor (fun i : I =>
    Arrow.mk ((α n i).app (ModuleCat.of R (Shrink.{vM} R))))

/-- **The joint support retains actual finite-projective witnesses.** A
degree lies in support when some index and some finite projective module
have a nonzero coefficient component.

**Hypotheses.** Only the displayed functors and coefficient maps are
required. The finite-projective support keeps each original module witness;
no common arbitrary module or nonzero outcome is assumed.

Source: derived here. -/
def finiteProjectiveJointCoefficientSupport
    (F G : ℕ → I → ModuleCat.{vM} R ⥤ E)
    (α : ∀ n i, F n i ⟶ G n i) : Set ℕ :=
  {n | ∃ i : I, n ∈ finiteProjectiveCoefficientNonzeroSupport
    (fun n => F n i) (fun n => G n i) (fun n => α n i)}

/-- **One generator detects the entire joint support.** The joint support
equals the native Arrow failure support of the actual discrete generator
diagram for the zero property.

**Hypotheses.** Every \(F_{n,i},G_{n,i}\) is additive, \(E\) is preadditive,
and \(R\) is small in the carrier universe. The index set may be infinite;
the common generator follows from finite-projective detection.

Source: derived here. -/
theorem finiteProjectiveJointCoefficientSupport_eq_generatorSupport
    (F G : ℕ → I → ModuleCat.{vM} R ⥤ E) (α : ∀ n i, F n i ⟶ G n i)
    [instF : ∀ n i, (F n i).Additive] [instG : ∀ n i, (G n i).Additive] :
    finiteProjectiveJointCoefficientSupport F G α =
      arrowFailureSupport (fun {X Y : E} (f : X ⟶ Y) => f = 0)
        (finiteProjectiveJointGeneratorArrows F G α) := by
  apply Set.ext
  intro n
  change (∃ i : I, n ∈ finiteProjectiveCoefficientNonzeroSupport
      (fun n => F n i) (fun n => G n i) (fun n => α n i)) ↔
    ∃ j : Discrete I, (α n j.as).app (ModuleCat.of R (Shrink.{vM} R)) ≠ 0
  constructor
  · rintro ⟨i, hi⟩
    letI : ∀ n, (F n i).Additive := fun n => instF n i
    letI : ∀ n, (G n i).Additive := fun n => instG n i
    exact ⟨⟨i⟩, (mem_finiteProjectiveCoefficientNonzeroSupport_iff
      (fun n => F n i) (fun n => G n i) (fun n => α n i) n).mp hi⟩
  · rintro ⟨j, hj⟩
    letI : ∀ n, (F n j.as).Additive := fun n => instF n j.as
    letI : ∀ n, (G n j.as).Additive := fun n => instG n j.as
    exact ⟨j.as, (mem_finiteProjectiveCoefficientNonzeroSupport_iff
      (fun n => F n j.as) (fun n => G n j.as) (fun n => α n j.as) n).mpr hj⟩

/-- **Joint strict bounds are actual generator bounds.** Vanishing of all
\(\alpha_{n,i,M}\) for \(n>d\) and finite projective \(M\) is equivalent
to the native strict Arrow bound on the joint generator diagram.

**Hypotheses.** Both coefficient families are additive, and \(R\) is small
in the carrier universe. The same generator is used for every index; no
finite-index assumption is needed for this equivalence.

Source: derived here. -/
theorem finiteProjectiveJointCoefficient_holdsAbove_iff
    (F G : ℕ → I → ModuleCat.{vM} R ⥤ E) (α : ∀ n i, F n i ⟶ G n i)
    [instF : ∀ n i, (F n i).Additive] [instG : ∀ n i, (G n i).Additive] (d : ℕ) :
    (∀ n : ℕ, d < n → ∀ i : I, ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → (α n i).app M = 0) ↔
      ArrowFailure.HoldsAbove (fun {X Y : E} (f : X ⟶ Y) => f = 0)
        (finiteProjectiveJointGeneratorArrows F G α) d := by
  constructor
  · intro h n hn j
    letI : (F n j.as).Additive := instF n j.as
    letI : (G n j.as).Additive := instG n j.as
    exact (NatTrans.zero_app_on_finite_projectives_iff
      (F n j.as) (G n j.as) (α n j.as)).mp (h n hn j.as)
  · intro h n hn i M hfin hproj
    letI : (F n i).Additive := instF n i
    letI : (G n i).Additive := instG n i
    letI : Module.Finite R M := hfin
    letI : Module.Projective R M := hproj
    exact NatTrans.zero_app_of_finite_projective
      (F n i) (G n i) (α n i) M (h n hn ⟨i⟩)

/-- **Finite local generator bounds give their explicit maximum.** If
\(\alpha_{n,i,\operatorname{Shrink}R}=0\) for \(n>d_i\), then the native
joint generator diagram has strict upper bound \(\sup_i d_i\).

**Hypotheses.** The index type is finite. Additivity is unnecessary for this
generator-diagram assertion; the empty supremum is zero and does not assert
an actual nonzero boundary.

Source: derived here. -/
theorem finiteProjectiveJointGenerator_holdsAbove_sup [Fintype I]
    (F G : ℕ → I → ModuleCat.{vM} R ⥤ E) (α : ∀ n i, F n i ⟶ G n i)
    (d : I → ℕ)
    (hbound : ∀ i n, d i < n → (α n i).app (ModuleCat.of R (Shrink.{vM} R)) = 0) :
    ArrowFailure.HoldsAbove (fun {X Y : E} (f : X ⟶ Y) => f = 0)
      (finiteProjectiveJointGeneratorArrows F G α) (Finset.univ.sup d) := by
  classical
  intro n hn j
  have hle : d j.as ≤ Finset.univ.sup d := Finset.le_sup (f := d) (Finset.mem_univ j.as)
  exact hbound j.as n (Nat.lt_of_le_of_lt hle hn)

/-- **Local generator bounds give uniform finite-projective bounds.**
The same finite maximum bounds all coefficient components on every finite
projective module.

**Hypotheses.** The index type is finite, both functor families are additive,
and the bounds are assumed only on the small regular generator. The proof
uses the native joint diagram and actual finite-projective detection.

Source: derived here. -/
theorem finiteProjectiveJointCoefficient_zeroAbove_sup [Fintype I]
    (F G : ℕ → I → ModuleCat.{vM} R ⥤ E) (α : ∀ n i, F n i ⟶ G n i)
    [instF : ∀ n i, (F n i).Additive] [instG : ∀ n i, (G n i).Additive]
    (d : I → ℕ)
    (hbound : ∀ i n, d i < n → (α n i).app (ModuleCat.of R (Shrink.{vM} R)) = 0) :
    ∀ n : ℕ, Finset.univ.sup d < n → ∀ i : I, ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → (α n i).app M = 0 := by
  exact (finiteProjectiveJointCoefficient_holdsAbove_iff F G α _).mpr
    (finiteProjectiveJointGenerator_holdsAbove_sup F G α d hbound)

/-- **An exact joint degree requires an actual nonzero coefficient.**
Under the local bounds, the joint generator diagram has some exact degree
precisely when an actual finite projective coefficient component is nonzero.

**Hypotheses.** The index type is finite, all functors are additive, and the
displayed local generator bounds hold. An empty family or failure-free family
has no exact degree; neither is assigned a fictitious degree zero.

Source: derived here. -/
theorem finiteProjectiveJointCoefficient_exists_hasDimension_iff [Fintype I]
    (F G : ℕ → I → ModuleCat.{vM} R ⥤ E) (α : ∀ n i, F n i ⟶ G n i)
    [instF : ∀ n i, (F n i).Additive] [instG : ∀ n i, (G n i).Additive]
    (d : I → ℕ)
    (hbound : ∀ i n, d i < n → (α n i).app (ModuleCat.of R (Shrink.{vM} R)) = 0) :
    (∃ e : ℕ, ArrowFailure.HasDimension (fun {X Y : E} (f : X ⟶ Y) => f = 0)
      (finiteProjectiveJointGeneratorArrows F G α) e) ↔
      ∃ i : I, ∃ n : ℕ, ∃ M : ModuleCat.{vM} R,
        Module.Finite R M ∧ Module.Projective R M ∧ (α n i).app M ≠ 0 := by
  rw [ArrowFailure.exists_hasDimension_iff]
  constructor
  · rintro ⟨_, n, hn⟩
    have hmem : n ∈ finiteProjectiveJointCoefficientSupport F G α := by
      rw [finiteProjectiveJointCoefficientSupport_eq_generatorSupport F G α]
      exact hn
    rcases hmem with ⟨i, M, hfin, hproj, hne⟩
    exact ⟨i, n, M, hfin, hproj, hne⟩
  · rintro ⟨i, n, M, hfin, hproj, hne⟩
    refine ⟨⟨Finset.univ.sup d, finiteProjectiveJointGenerator_holdsAbove_sup F G α d hbound⟩,
      n, ?_⟩
    rw [← finiteProjectiveJointCoefficientSupport_eq_generatorSupport F G α]
    exact ⟨i, M, hfin, hproj, hne⟩

end CategoryTheory.FunctorFamily
