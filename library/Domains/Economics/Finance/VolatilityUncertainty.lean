/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Actuarial.LundbergStockInvestment
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Stopping

/-!
# Volatility uncertainty and stability under pasting

The setting of dynamic superhedging under volatility uncertainty: the canonical space `Ω` of
continuous paths `[0, T] → ℝ^d` started at `0`, its raw filtration `𝔽°`, the set `𝒫_S` of laws
of stochastic integrals `∫ α^{1/2} dB` of the canonical process under Wiener measure, the classes
`L¹_𝒫` of random variables modulo quasi-sure equality for a set `𝒫 ⊆ 𝒫_S`, the sets `𝒫(A, P)` of
scenarios that agree with `P` on `A`, stability of `𝒫` under pasting, time consistency of `𝒫` on
a set of claims, the augmented filtration `𝔽`, and the standing assumption of the paper.

The generic notions (`L¹_𝒫`, essential suprema, pasting, time consistency) are
stated for an arbitrary measurable space and filtration; the canonical space and the
volatility scenarios are specialized below.

In the code the set of scenarios is written `𝔓`, because `𝒫` is Mathlib's notation for the
power set.

## References

* [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
  uncertainty* (§2, (2.1); §3, Definitions 3.1 and 3.2; §4, Assumption 4.1)][nutz2012superhedging]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal MatrixOrder

namespace Finance.VolatilityUncertainty

section Quasisure

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The representatives of the space `L¹_𝒫(m)`: the `m`-measurable real random variables `X` with
`sup_{P ∈ 𝒫} E_P |X| < ∞`, for `m` a sub-σ-algebra of the ambient `m0`. Otherwise the bound is on
lower integrals and need not give integrability.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, before Example 2.1)][nutz2012superhedging]. -/
def L1Rep (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (𝔓 : Set (Measure Ω)) :
    Set (Ω → ℝ) :=
  {X | Measurable[m] X ∧ ⨆ P ∈ 𝔓, ∫⁻ ω, ‖X ω‖ₑ ∂P < ∞}

/-- Two representatives of `L¹_𝒫(m)` are identified if they agree `𝒫`-quasi surely, that is, if
`{X ≠ Y}` is a null set for every `P ∈ 𝒫`.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, before Example 2.1)][nutz2012superhedging]. -/
def quasiSureSetoid (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (𝔓 : Set (Measure Ω)) :
    Setoid (L1Rep m 𝔓) where
  r X Y := ∀ P ∈ 𝔓, P {ω | X.1 ω ≠ Y.1 ω} = 0
  iseqv :=
    { refl := fun _ _ _ ↦ by simp
      symm := fun {X Y} h P hP ↦ by
        have hs : {ω | Y.1 ω ≠ X.1 ω} = {ω | X.1 ω ≠ Y.1 ω} := by
          ext ω
          simp [ne_comm]
        rw [hs]
        exact h P hP
      trans := fun {X Y Z} h₁ h₂ P hP ↦ by
        refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null (h₁ P hP) (h₂ P hP))
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
        exact hω (hcon.1.trans hcon.2) }

/-- The space `L¹_𝒫(m)`: `m`-measurable random variables with `sup_{P ∈ 𝒫} E_P |X| < ∞`,
modulo `𝒫`-quasi-sure equality, for `m` a sub-σ-algebra of the ambient `m0`. Otherwise the bound
is on lower integrals and need not give integrability.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, before Example 2.1)][nutz2012superhedging]. -/
def L1Class (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (𝔓 : Set (Measure Ω)) : Type _ :=
  Quotient (quasiSureSetoid m 𝔓)

/-- The class of a representative.

Source: derived here (the quotient map of the space `L¹_𝒫(m)`). -/
def L1Class.mk {m : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {𝔓 : Set (Measure Ω)}
    (X : L1Rep m 𝔓) : L1Class m 𝔓 :=
  Quotient.mk (quasiSureSetoid m 𝔓) X

end Quasisure

section Pasting

variable {Ω : Type*}

/-- The scenarios of `𝒫` that agree with `P` on the σ-algebra `m`,
`𝒫(A, P) = {P' ∈ 𝒫 : P' = P on A}`. For `m ≤ m0` this is equality of the restrictions of the two
laws to `m`; otherwise it is only equality of their outer values on the sets of `m`.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§3, before Definition 3.1)][nutz2012superhedging]. -/
def pastingSet (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (𝔓 : Set (Measure Ω))
    (P : Measure Ω) : Set (Measure Ω) :=
  {P' | P' ∈ 𝔓 ∧ ∀ A, MeasurableSet[m] A → P' A = P A}

/-- A scenario `P ∈ 𝒫` belongs to `𝒫(m, P)`.

Source: derived here. -/
theorem mem_pastingSet_self {m : MeasurableSpace Ω} {m0 : MeasurableSpace Ω}
    {𝔓 : Set (Measure Ω)} {P : Measure Ω} (hP : P ∈ 𝔓) : P ∈ pastingSet m 𝔓 P :=
  ⟨hP, fun _ _ ↦ rfl⟩

/-- `Z` is an **essential supremum** under `P` of the family `Y` of extended-real random
variables: it is `P`-almost measurable, `P`-almost surely above every `Y i`, and `P`-almost surely
below every other such random variable.

Source: derived here, as the standard definition of the essential supremum of a family of random
variables (see [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§3, Definition 3.1)][nutz2012superhedging], where `ess sup^P` is used). -/
def IsEssSup {ι : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) (Y : ι → Ω → EReal)
    (Z : Ω → EReal) : Prop :=
  AEMeasurable Z P ∧ (∀ i, Y i ≤ᵐ[P] Z) ∧
    ∀ Z' : Ω → EReal, AEMeasurable Z' P → (∀ i, Y i ≤ᵐ[P] Z') → Z ≤ᵐ[P] Z'

/-- An essential supremum under `P` of the family `Y`, chosen arbitrarily among the
(`P`-almost surely unique) ones when one exists, and the constant `⊥` otherwise.
An essential supremum of a family of measurable extended-real random variables always exists on a
σ-finite measure space; the choice affects only `P`-null sets.

Source: derived here (see [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under
volatility uncertainty* (§3, Definition 3.1)][nutz2012superhedging]). -/
noncomputable def essSupFamily {ι : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (Y : ι → Ω → EReal) : Ω → EReal := by
  classical
  exact if h : ∃ Z, IsEssSup P Y Z then h.choose else fun _ ↦ ⊥

/-- The upper conditional expectation
`ess sup^P_{P' ∈ 𝒫(m, P)} E_{P'}[X | m]` of `X` given `m`, with values in the extended reals.
The interpretation is for probability measures `P` and `P' ∈ 𝒫`, a sub-σ-algebra `m` of the ambient
one, and `X` integrable under every `P' ∈ 𝒫(m, P)`; otherwise this is a totalized formula.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§3, (3.1) and §4, (4.1))][nutz2012superhedging]. -/
noncomputable def upperExpectation (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω}
    (𝔓 : Set (Measure Ω)) (P : Measure Ω) (X : Ω → ℝ) : Ω → EReal :=
  essSupFamily P fun P' : pastingSet m 𝔓 P ↦ fun ω ↦ ((condExp m P'.1 X ω : ℝ) : EReal)

/-- The conditional probability `P(A | m)`, as the conditional expectation of the indicator.
The interpretation is for a probability measure `P`, a sub-σ-algebra `m` of the ambient one and a
measurable event `A`; otherwise this is a totalized formula.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§3, (3.2))][nutz2012superhedging]. -/
noncomputable def condProb (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (A : Set Ω) : Ω → ℝ :=
  condExp m P (A.indicator fun _ ↦ (1 : ℝ))

variable {m0 : MeasurableSpace Ω} (F : Filtration ℝ≥0 m0) (T : ℝ≥0)

/-- An `F`-stopping time taking finitely many values, all in the horizon `[0, T]`.
The set of these is the set `𝒯(𝔽°)` of the paper, when `F` is the raw filtration.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§3, before Definition 3.1)][nutz2012superhedging]. -/
structure FiniteStoppingTime where
  /-- The stopping time, with values in `ℝ≥0 ∪ {∞}`. -/
  toFun : Ω → WithTop ℝ≥0
  /-- It is a stopping time for `F`. -/
  isStoppingTime : IsStoppingTime F toFun
  /-- It takes finitely many values. -/
  finite_range : (Set.range toFun).Finite
  /-- Its values lie in the horizon. -/
  le_horizon : ∀ ω, toFun ω ≤ (T : WithTop ℝ≥0)

namespace FiniteStoppingTime

variable {F T}

/-- The σ-algebra `F_τ` of events determined up to the stopping time `τ`.

Source: derived here (Mathlib's σ-algebra of a stopping time, used in the paper's `ℱ°_τ`). -/
@[instance_reducible] def sigma (τ : FiniteStoppingTime F T) : MeasurableSpace Ω :=
  τ.isStoppingTime.measurableSpace

instance : LE (FiniteStoppingTime F T) :=
  ⟨fun σ τ ↦ ∀ ω, σ.toFun ω ≤ τ.toFun ω⟩

end FiniteStoppingTime

/-- `𝒫` is **stable under `F`-pasting**: for all `P ∈ 𝒫`, every stopping time `τ` that takes
finitely many values, all in `[0, T]`, every `Λ ∈ F_τ` and all `P₁, P₂ ∈ 𝒫(F_τ, P)`, every measure
`P̄` with
`P̄(A) = E_P[P₁(A | F_τ) 1_Λ + P₂(A | F_τ) 1_{Λᶜ}]` for all events `A` belongs to `𝒫`. The events
are those of the ambient σ-algebra: on the canonical space the Borel σ-algebra, which is the
source's `ℱ°_T`.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§3, Definition 3.2, (3.2))][nutz2012superhedging]. -/
def IsStableUnderPasting (𝔓 : Set (Measure Ω)) : Prop :=
  ∀ P ∈ 𝔓, ∀ τ : FiniteStoppingTime F T, ∀ Λ : Set Ω, MeasurableSet[τ.sigma] Λ →
    ∀ P₁ ∈ pastingSet τ.sigma 𝔓 P, ∀ P₂ ∈ pastingSet τ.sigma 𝔓 P, ∀ Pbar : Measure Ω,
      (∀ A, MeasurableSet A →
        Pbar A = ENNReal.ofReal
          (∫ ω, (condProb τ.sigma P₁ A ω * Λ.indicator (fun _ ↦ (1 : ℝ)) ω +
            condProb τ.sigma P₂ A ω * Λᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P)) →
      Pbar ∈ 𝔓

/-- `𝒫` is **`F`-time-consistent on `𝓗`**: for all `P ∈ 𝒫`, all claims `X ∈ 𝓗` (any representative
of a class in `𝓗`) and all finitely-valued stopping times `0 ≤ σ ≤ τ ≤ T`,
`ess sup^P_{P' ∈ 𝒫(F_σ, P)} E_{P'}[ess sup^{P'}_{P'' ∈ 𝒫(F_τ, P')} E_{P''}[X | F_τ] | F_σ] =
ess sup^P_{P' ∈ 𝒫(F_σ, P)} E_{P'}[X | F_σ]` `P`-almost surely.

The interpretation is for a family `𝒫` of probability measures; the claims in `𝓗` are integrable
under each of them, and `F_σ`, `F_τ` are sub-σ-algebras of the ambient one.
The inner essential supremum `Y` is bounded below by the integrable `E_{P'}[X | F_τ]` but need not
be integrable, and is extended-real valued. Its conditional expectation `E_{P'}[Y | F_σ]` is taken
as the increasing limit of `E_{P'}[Y ∧ n | F_σ]` as `n → ∞`, where `Y ∧ n` is read back as a real
random variable through `EReal.toReal`; this is derived here. For `Y` integrable the limit is
`E_{P'}[Y | F_σ]`.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§3, Definition 3.1, (3.1))][nutz2012superhedging]. -/
def IsTimeConsistent (𝔓 : Set (Measure Ω)) (𝓗 : Set (L1Class (F T) 𝔓)) : Prop :=
  ∀ P ∈ 𝔓, ∀ X : L1Rep (F T) 𝔓, L1Class.mk X ∈ 𝓗 →
    ∀ σ τ : FiniteStoppingTime F T, σ ≤ τ →
      (essSupFamily P fun P' : pastingSet σ.sigma 𝔓 P ↦ fun ω ↦
        ⨆ n : ℕ, ((condExp σ.sigma P'.1
          (fun ω' ↦ (min (upperExpectation τ.sigma 𝔓 P'.1 X.1 ω') (n : EReal)).toReal) ω : ℝ) :
            EReal)) =ᵐ[P]
        upperExpectation σ.sigma 𝔓 P X.1

/-- The **standing assumption** on `𝒫` and `𝓗`: `𝒫` is stable under pasting, and for every claim
`X ∈ 𝓗` and every time `t ∈ [0, T]` there is an `F_t`-measurable random variable `ℰ_t(X)` with
`ℰ_t(X) = ess sup^P_{P' ∈ 𝒫(F_t, P)} E_{P'}[X | F_t]` `P`-almost surely for every `P ∈ 𝒫`.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§4, Assumption 4.1, (4.1))][nutz2012superhedging]. -/
structure StandingAssumption (𝔓 : Set (Measure Ω)) (𝓗 : Set (L1Class (F T) 𝔓)) : Prop where
  /-- `𝒫` is stable under pasting. -/
  stable : IsStableUnderPasting F T 𝔓
  /-- Every claim has an aggregated conditional upper expectation at every time. -/
  exists_aggregate : ∀ X : L1Rep (F T) 𝔓, L1Class.mk X ∈ 𝓗 → ∀ t : ℝ≥0, t ≤ T →
    ∃ E : Ω → EReal, Measurable[F t] E ∧
      ∀ P ∈ 𝔓, E =ᵐ[P] upperExpectation (F t) 𝔓 P X.1

end Pasting

section Canonical

variable (T : ℝ≥0) (d : ℕ)

/-- The origin `0` of the time interval `[0, T]`.

Source: derived here. -/
def zeroTime : Set.Icc (0 : ℝ) T :=
  ⟨0, le_refl 0, T.2⟩

/-- The **canonical space** `Ω = {ω ∈ C([0, T]; ℝ^d) : ω₀ = 0}` of continuous paths started at the
origin, with the uniform topology and its Borel σ-algebra. The source takes `T > 0`; `T = 0` is
allowed here.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, first paragraph)][nutz2012superhedging]. -/
abbrev CanonicalSpace : Type :=
  {ω : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) // ω (zeroTime T) = 0}

instance : MeasurableSpace (CanonicalSpace T d) :=
  borel _

instance : BorelSpace (CanonicalSpace T d) :=
  ⟨rfl⟩

/-- The **canonical process** `B_t(ω) = ω_t`, indexed by all `t ≥ 0` and held constant at `ω_T`
after the horizon.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, first paragraph)][nutz2012superhedging]. -/
def canonicalProcess (t : ℝ≥0) (ω : CanonicalSpace T d) : EuclideanSpace ℝ (Fin d) :=
  ω.1 ⟨min (t : ℝ) T, le_min t.2 T.2, min_le_right _ _⟩

/-- The canonical process starts at the origin.

Source: derived here. -/
theorem canonicalProcess_zero (ω : CanonicalSpace T d) : canonicalProcess T d 0 ω = 0 := by
  have h : (⟨min ((0 : ℝ≥0) : ℝ) T, le_min (0 : ℝ≥0).2 T.2, min_le_right _ _⟩ :
      Set.Icc (0 : ℝ) T) = zeroTime T := Subtype.ext (by simp [zeroTime])
  rw [canonicalProcess, h]
  exact ω.2

/-- The canonical process is continuous in the path.

Source: derived here. -/
theorem continuous_canonicalProcess (t : ℝ≥0) : Continuous (canonicalProcess T d t) :=
  (continuous_eval_const _).comp continuous_subtype_val

/-- The canonical process is measurable.

Source: derived here. -/
theorem measurable_canonicalProcess (t : ℝ≥0) : Measurable (canonicalProcess T d t) :=
  (continuous_canonicalProcess T d t).measurable

/-- The **raw filtration** `𝔽° = (ℱ°_t)`, `ℱ°_t = σ(B_s, s ≤ t)`, generated by the canonical
process.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, first paragraph)][nutz2012superhedging]. -/
noncomputable def rawFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (CanonicalSpace T d)) :=
  Filtration.natural (canonicalProcess T d)
    fun t ↦ (measurable_canonicalProcess T d t).stronglyMeasurable

/-- The right-limit σ-algebra `ℱ°_{t+} = ⋂_{s > t} ℱ°_s`: Mathlib's right-continuous version
`Filtration.rightCont` of the raw filtration, at `t` (`Filtration.rightCont_eq`). Since the
canonical process is held constant after `T`, `ℱ°_{T+} = ℱ°_T`, which is the paper's convention at
the horizon.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§4.1, before Lemma 4.4)][nutz2012superhedging]. -/
noncomputable abbrev rawFiltrationPlus (t : ℝ≥0) : MeasurableSpace (CanonicalSpace T d) :=
  (rawFiltration T d).rightCont t

/-- The augmented filtration `𝔽 = (ℱ_t)`, `ℱ_t = ℱ°_{t+} ∨ 𝒩^𝒫`, where `𝒩^𝒫` is the collection of
`𝒫`-polar sets in `ℱ°_T`.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§4.1, before Lemma 4.4)][nutz2012superhedging]. -/
noncomputable def augmentedFiltration (𝔓 : Set (Measure (CanonicalSpace T d))) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (CanonicalSpace T d)) where
  seq t := rawFiltrationPlus T d t ⊔ MeasurableSpace.generateFrom
    {A | MeasurableSet[rawFiltration T d T] A ∧ ∀ P ∈ 𝔓, P A = 0}
  mono' s t hst := sup_le_sup_right ((rawFiltration T d).rightCont.mono hst) _
  le' t := by
    refine sup_le ?_ ?_
    · exact (rawFiltration T d).rightCont.le t
    · exact MeasurableSpace.generateFrom_le fun A hA ↦ (rawFiltration T d).le T _ hA.1

/-- After the horizon the canonical process is constant.

Source: derived here. -/
theorem canonicalProcess_of_ge {s : ℝ≥0} (hs : T ≤ s) (ω : CanonicalSpace T d) :
    canonicalProcess T d s ω = canonicalProcess T d T ω := by
  have h : min (s : ℝ) T = min (T : ℝ) T := by
    rw [min_eq_right (by exact_mod_cast hs), min_self]
  simp only [canonicalProcess, h]

/-- After the horizon the raw filtration is constant.

Source: derived here. -/
theorem rawFiltration_of_ge {s : ℝ≥0} (hs : T ≤ s) : rawFiltration T d s = rawFiltration T d T := by
  refine le_antisymm ?_ ((rawFiltration T d).mono hs)
  refine iSup₂_le fun j _ ↦ ?_
  by_cases hj : j ≤ T
  · exact le_iSup₂ (f := fun j (_ : j ≤ T) ↦ MeasurableSpace.comap (canonicalProcess T d j) _)
      j hj
  · have hTj : T ≤ j := (not_le.mp hj).le
    have : canonicalProcess T d j = canonicalProcess T d T :=
      funext (canonicalProcess_of_ge T d hTj)
    rw [this]
    exact le_iSup₂ (f := fun j (_ : j ≤ T) ↦ MeasurableSpace.comap (canonicalProcess T d j) _)
      T le_rfl

/-- At the horizon the right-limit σ-algebra is the raw one, `ℱ°_{T+} = ℱ°_T`, as in the paper.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§4.1, before Lemma 4.4)][nutz2012superhedging]. -/
theorem rawFiltrationPlus_horizon : rawFiltrationPlus T d T = rawFiltration T d T := by
  rw [rawFiltrationPlus, Filtration.rightCont_eq]
  refine le_antisymm ?_ ?_
  · exact (iInf₂_le (T + 1) (by simp)).trans (rawFiltration_of_ge T d (by simp)).le
  · exact le_iInf₂ fun s hs ↦ (rawFiltration T d).mono hs.le

/-- The Gaussian increment law `N(0, v · I_d)` on `ℝ^d`.

Source: derived here. -/
noncomputable def gaussianIncrement (v : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map fun x ↦ (NNReal.sqrt v : ℝ) • x

/-- `P₀` is **Wiener measure** on the canonical space: a probability measure under which the
canonical process is a `d`-dimensional standard Brownian motion on `[0, T]`, that is, each
increment `B_t - B_s` with `s ≤ t ≤ T` has the law `N(0, (t - s) I_d)` and is independent of `ℱ°_s`.
(The paths are continuous and start at `0` by definition of the canonical space; Wiener measure is
the unique such law.) The source only names `P₀` as the Wiener measure: the characterization by its
increments is the reading here.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, first paragraph)][nutz2012superhedging]. -/
structure IsWienerMeasure (P₀ : Measure (CanonicalSpace T d)) : Prop where
  /-- Wiener measure is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P₀
  /-- The increments are Gaussian with covariance equal to the elapsed time. -/
  hasLaw_increment : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
    HasLaw (fun ω ↦ canonicalProcess T d t ω - canonicalProcess T d s ω)
      (gaussianIncrement d (t - s)) P₀
  /-- The increments are independent of the past. -/
  indep_increment : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
    Indep (MeasurableSpace.comap
      (fun ω ↦ canonicalProcess T d t ω - canonicalProcess T d s ω) inferInstance)
      (rawFiltration T d s) P₀

/-- A **volatility process**: a matrix-valued process `α` that is progressively measurable for the
raw filtration, takes values in the strictly positive definite matrices, and satisfies
`∫₀ᵀ |α_t| dt < ∞` `P₀`-almost surely (with `|A|` the sum of the absolute values of the entries).

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, (2.1))][nutz2012superhedging]. -/
def IsVolatilityProcess (P₀ : Measure (CanonicalSpace T d))
    (α : ℝ≥0 → CanonicalSpace T d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, IsProgressive (rawFiltration T d) fun t ω ↦ α t ω i j) ∧
    (∀ t ω, (α t ω).PosDef) ∧
    ∀ᵐ ω ∂P₀, (∫⁻ t in Set.Icc (0 : ℝ) T, ∑ i, ∑ j, ‖α t.toNNReal ω i j‖ₑ) < ∞

/-- For Wiener measure `P₀` and `α` satisfying `IsVolatilityProcess`, the `i`-th coordinate of the
Itô integral `X^α_t = ∫₀ᵗ α_s^{1/2} dB_s` of the canonical process under `P₀`; otherwise this is a
totalized formula. Here `α^{1/2}` is the positive semidefinite square root. The integral is taken
coordinatewise, `X^α_{t,i} = ∑ⱼ ∫₀ᵗ (α^{1/2})_{ij} dB^j`, as a local Brownian integral on `[0, T]`
(the integrand is cut off after `T`). The source defines the integral as the Itô integral
under `P₀`: this coordinatewise construction through `localBrownianIntegral` is the reading here.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, (2.1))][nutz2012superhedging]. -/
noncomputable def volatilityIntegral (P₀ : Measure (CanonicalSpace T d))
    (α : ℝ≥0 → CanonicalSpace T d → Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (t : ℝ≥0)
    (ω : CanonicalSpace T d) : ℝ :=
  ∑ j, Actuarial.LundbergStockInvestment.localBrownianIntegral P₀ (rawFiltration T d)
    (fun s ω' ↦ canonicalProcess T d s ω' j)
    (fun s ω' ↦ if s ≤ T then CFC.sqrt (α s ω') i j else 0) t ω

/-- The path `t ↦ X^α_t(ω)` on `[0, T]` as a point of the canonical space.
Keep `X^α(ω)` if it is continuous and starts at `0`; otherwise use the zero path.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, (2.1))][nutz2012superhedging]. -/
noncomputable def volatilityPath (P₀ : Measure (CanonicalSpace T d))
    (α : ℝ≥0 → CanonicalSpace T d → Matrix (Fin d) (Fin d) ℝ) (ω : CanonicalSpace T d) :
    CanonicalSpace T d := by
  classical
  exact
    if h : Continuous (fun p : Set.Icc (0 : ℝ) T ↦
        (WithLp.toLp 2 fun i ↦ volatilityIntegral T d P₀ α i p.1.toNNReal ω :
          EuclideanSpace ℝ (Fin d))) ∧
      (WithLp.toLp 2 fun i ↦ volatilityIntegral T d P₀ α i (zeroTime T).1.toNNReal ω :
        EuclideanSpace ℝ (Fin d)) = 0
    then ⟨⟨_, h.1⟩, h.2⟩ else ⟨0, rfl⟩

/-- For Wiener measure `P₀` and `α` satisfying `IsVolatilityProcess`, the path law
`P^α = P₀ ∘ (X^α)⁻¹` of the coordinatewise local Itô integral `X^α = ∫ α^{1/2} dB`; otherwise this
is a totalized formula.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, (2.1))][nutz2012superhedging]. -/
noncomputable def volatilityLaw (P₀ : Measure (CanonicalSpace T d))
    (α : ℝ≥0 → CanonicalSpace T d → Matrix (Fin d) (Fin d) ℝ) : Measure (CanonicalSpace T d) :=
  P₀.map (volatilityPath T d P₀ α)

/-- Assuming `P₀` is Wiener measure, the set `𝒫_S` of laws `P^α = P₀ ∘ (X^α)⁻¹`, where
`X^α_t = ∫₀ᵗ α_s^{1/2} dB_s` and `α` ranges over the volatility processes.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, (2.1))][nutz2012superhedging]. -/
def volatilityScenarios (P₀ : Measure (CanonicalSpace T d)) : Set (Measure (CanonicalSpace T d)) :=
  {P | ∃ α, IsVolatilityProcess T d P₀ α ∧ P = volatilityLaw T d P₀ α}

/-- Assuming `P₀` is Wiener measure, `𝔓` is a **set of scenarios** on the canonical space
if it is a nonempty subset of `𝒫_S`.

Source: [M. Nutz and H. M. Soner, *Superhedging and dynamic risk measures under volatility
uncertainty* (§2, after (2.1))][nutz2012superhedging]. -/
def IsScenarioSet (P₀ : Measure (CanonicalSpace T d)) (𝔓 : Set (Measure (CanonicalSpace T d))) :
    Prop :=
  𝔓.Nonempty ∧ 𝔓 ⊆ volatilityScenarios T d P₀

end Canonical

end Finance.VolatilityUncertainty
