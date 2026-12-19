/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.List.OfFn
public import Domains.Biology.Biophysics.LtiTransferIdentifiabilityTransferDegreeBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Completeness of the LTI transfer-function invariants

This module defines the time-domain response of an LTI structure (`output`), equality of the
responses on `[0, τ]` for every admissible input (`SameOutput`), the indistinguishable set
(`indistinguishableSet`), the canonical-coefficient invariant vector (`transferInvariants`) and
its fiber (`invariantFiber`). It proves that the invariants are complete
(`transferInvariants_complete`): two parameters in the domain give the same responses on
`[0, τ]` for every admissible input exactly when their invariant vectors agree.

Both sides are compared through the moments `C Aʲ v` for `v = x₀` and for the columns of `B`.
Zero and constant basis inputs recover the moments from the responses, by differentiating at
interior times and letting the time tend to `0`; the exponential series rebuilds the responses
from the moments. A transfer entry `c (sI - A)⁻¹ w` is strictly proper and equals
`s⁻¹ (c w + (c A) (sI - A)⁻¹ w)`, so it determines its moments and is determined by them.
Strict properness and the general denominator bounds proved below keep every numerator and
denominator within the recorded degrees, so the coefficient blocks determine the transfer entries.

## References

* J. M. Whyte, "Model Structures and Structural Identifiability: What? Why? How?", MATRIX
  Book Series, Springer, 2021, pp. 185–213, https://doi.org/10.1007/978-3-030-62497-2_10;
  preprint arXiv:2101.06382, https://doi.org/10.48550/arXiv.2101.06382 (LTI structures,
  structural identifiability, transfer matrices and the identifiability-testing proposition).
-/

@[expose] public section

namespace WantedExt.Biology.LtiTransferIdentifiabilityWanted

open MeasureTheory
open scoped Matrix BigOperators

/-- Admissible inputs on the observation interval `[0, τ]`: the inputs `u : ℝ → ℝᵐ` continuous on
`[0, τ]`. -/
def AdmissibleInput {m : ℕ} (τ : ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 τ)

/-- The time-domain LTI response
`y(t) = C(θ) e^{t A(θ)} x₀(θ) + ∫₀ᵗ C(θ) e^{(t - r) A(θ)} B(θ) u(r) dr`, the initial-condition
response plus the input convolution. -/
noncomputable def output {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) : Fin k → ℝ :=
  (S.C θ).mulVec ((NormedSpace.exp (t • S.A θ)).mulVec (S.x0 θ)) +
    ∫ r in (0)..t,
      (S.C θ).mulVec
        ((NormedSpace.exp ((t - r) • S.A θ)).mulVec ((S.B θ).mulVec (u r)))

/-- Equality of output trajectories on `[0, τ]` for every admissible input. -/
def SameOutput {n m k p : ℕ} (S : LTIStructure n m k p) (τ : ℝ)
    (θ θ' : Fin p → ℝ) : Prop :=
  ∀ u : ℝ → Fin m → ℝ, AdmissibleInput τ u →
    ∀ t ∈ Set.Icc 0 τ, output S θ' u t = output S θ u t

/-- The indistinguishable set
`I(θ) = {θ' ∈ Θ | y(t, u; θ') = y(t, u; θ) for every admissible u and every t ∈ [0, τ]}`. -/
def indistinguishableSet {n m k p : ℕ} (S : LTIStructure n m k p)
    (τ : ℝ) (θ : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {θ' ∈ S.Theta | SameOutput S τ θ θ'}

/-- A fixed block of canonical coefficients of `f`: the coefficients of degrees `0, …, n` of the
numerator `RatFunc.num f`, then those of degrees `0, …, n` of the monic denominator
`RatFunc.denom f` (`f` in lowest terms); coefficients of degree above `n` are not recorded. -/
noncomputable def canonicalCoefficients (n : ℕ) (f : RatFunc ℝ) : List ℝ :=
  List.ofFn (fun d : Fin (n + 1) => f.num.coeff d) ++
    List.ofFn (fun d : Fin (n + 1) => f.denom.coeff d)

/-- The invariant vector `φ(θ)`: the canonical-coefficient blocks of the entries of `V` in output
order, followed by those of the entries of `W` in output-then-input order. -/
noncomputable def transferInvariants {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) : List ℝ :=
  (List.ofFn (fun i : Fin k => canonicalCoefficients n (transferV S θ i))).flatten ++
    (List.ofFn (fun i : Fin k =>
      (List.ofFn (fun j : Fin m =>
        canonicalCoefficients n (transferW S θ i j))).flatten)).flatten

/-- The invariant fiber `{θ' ∈ Θ | φ(θ') = φ(θ)}`, the solution set of the canonical-coefficient
test equations in `Θ`. -/
noncomputable def invariantFiber {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {θ' ∈ S.Theta | transferInvariants S θ' = transferInvariants S θ}

/-! ### Responses and moments -/

/-- The linear map `M ↦ C *ᵥ (M *ᵥ w)`. -/
private noncomputable def sandwich {n k : ℕ} (C : Matrix (Fin k) (Fin n) ℝ) (w : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin k → ℝ) where
  toFun M := C *ᵥ (M *ᵥ w)
  map_add' M N := by simp [Matrix.add_mulVec, Matrix.mulVec_add]
  map_smul' a M := by simp [Matrix.smul_mulVec, Matrix.mulVec_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_mulVec_exp {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (w : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => C *ᵥ (NormedSpace.exp (s • A) *ᵥ w))
      (C *ᵥ (NormedSpace.exp (t • A) *ᵥ (A *ᵥ w))) t := by
  open scoped Matrix.Norms.Operator in
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
  open scoped Matrix.Norms.Operator in
  have h2 := (LinearMap.toContinuousLinearMap (sandwich C w)).hasFDerivAt.comp_hasDerivAt t h
  simpa [sandwich, Function.comp_def, Matrix.mulVec_mulVec] using h2

set_option backward.isDefEq.respectTransparency false in
private theorem mulVec_exp_eq_tsum {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (w : Fin n → ℝ) (t : ℝ) :
    C *ᵥ (NormedSpace.exp (t • A) *ᵥ w) =
      ∑' j : ℕ, ((j.factorial : ℝ)⁻¹ * t ^ j) • (C *ᵥ (A ^ j *ᵥ w)) := by
  open scoped Matrix.Norms.Operator in
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • A)
  open scoped Matrix.Norms.Operator in
  have h2 := (LinearMap.toContinuousLinearMap (sandwich C w)).map_tsum hs
  rw [NormedSpace.exp_eq_tsum ℝ]
  simp only [LinearMap.coe_toContinuousLinearMap', sandwich, LinearMap.coe_mk,
    AddHom.coe_mk] at h2
  rw [h2]
  congr 1
  ext j i
  simp only [smul_pow, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, Pi.smul_apply,
    smul_eq_mul]

private theorem continuous_mulVec_exp {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (w : Fin n → ℝ) :
    Continuous (fun s : ℝ => C *ᵥ (NormedSpace.exp (s • A) *ᵥ w)) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_mulVec_exp A C w t).continuousAt

private theorem mulVec_exp_eq_of_moments {n k : ℕ} {A A' : Matrix (Fin n) (Fin n) ℝ}
    {C C' : Matrix (Fin k) (Fin n) ℝ} {w w' : Fin n → ℝ}
    (h : ∀ j : ℕ, C *ᵥ (A ^ j *ᵥ w) = C' *ᵥ (A' ^ j *ᵥ w')) (t : ℝ) :
    C *ᵥ (NormedSpace.exp (t • A) *ᵥ w) = C' *ᵥ (NormedSpace.exp (t • A') *ᵥ w') := by
  rw [mulVec_exp_eq_tsum, mulVec_exp_eq_tsum]
  simp_rw [h]

private theorem moments_eq_of_eqOn {n k : ℕ} {A A' : Matrix (Fin n) (Fin n) ℝ}
    {C C' : Matrix (Fin k) (Fin n) ℝ} {w w' : Fin n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ t ∈ Set.Ioo 0 τ,
      C *ᵥ (NormedSpace.exp (t • A) *ᵥ w) = C' *ᵥ (NormedSpace.exp (t • A') *ᵥ w'))
    (j : ℕ) :
    C *ᵥ (A ^ j *ᵥ w) = C' *ᵥ (A' ^ j *ᵥ w') := by
  have key : ∀ j : ℕ, ∀ t ∈ Set.Ioo 0 τ,
      C *ᵥ (NormedSpace.exp (t • A) *ᵥ (A ^ j *ᵥ w)) =
        C' *ᵥ (NormedSpace.exp (t • A') *ᵥ (A' ^ j *ᵥ w')) := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
      intro t ht
      have hev : (fun s : ℝ => C' *ᵥ (NormedSpace.exp (s • A') *ᵥ (A' ^ j *ᵥ w'))) =ᶠ[nhds t]
          (fun s : ℝ => C *ᵥ (NormedSpace.exp (s • A) *ᵥ (A ^ j *ᵥ w))) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => (ih s hs).symm
      have h1 := (hasDerivAt_mulVec_exp A C (A ^ j *ᵥ w) t).congr_of_eventuallyEq hev
      have h2 := h1.unique (hasDerivAt_mulVec_exp A' C' (A' ^ j *ᵥ w') t)
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
      exact h2
  have hEq := Set.EqOn.closure (key j) (continuous_mulVec_exp A C _)
    (continuous_mulVec_exp A' C' _)
  rw [closure_Ioo hτ.ne] at hEq
  simpa using hEq (Set.left_mem_Icc.2 hτ.le)

private theorem hasDerivAt_integral_mulVec_exp {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (w : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ r in (0 : ℝ)..t, C *ᵥ (NormedSpace.exp ((t - r) • A) *ᵥ w))
      (C *ᵥ (NormedSpace.exp (t • A) *ᵥ w)) t := by
  have hfun : (fun t : ℝ => ∫ r in (0 : ℝ)..t, C *ᵥ (NormedSpace.exp ((t - r) • A) *ᵥ w)) =
      fun t : ℝ => ∫ r in (0 : ℝ)..t, C *ᵥ (NormedSpace.exp (r • A) *ᵥ w) := by
    funext t
    simpa using intervalIntegral.integral_comp_sub_left
      (fun r : ℝ => C *ᵥ (NormedSpace.exp (r • A) *ᵥ w)) (a := 0) (b := t) t
  rw [hfun]
  exact ((continuous_mulVec_exp A C w).integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem sameOutput_iff_moments {n m k p : ℕ} (S : LTIStructure n m k p) {τ : ℝ}
    (hτ : 0 < τ) (θ θ' : Fin p → ℝ) :
    SameOutput S τ θ θ' ↔
      (∀ j : ℕ, S.C θ' *ᵥ (S.A θ' ^ j *ᵥ S.x0 θ') = S.C θ *ᵥ (S.A θ ^ j *ᵥ S.x0 θ)) ∧
        ∀ j : ℕ, S.C θ' * S.A θ' ^ j * S.B θ' = S.C θ * S.A θ ^ j * S.B θ := by
  constructor
  · intro hS
    have h0 : ∀ t ∈ Set.Icc 0 τ, S.C θ' *ᵥ (NormedSpace.exp (t • S.A θ') *ᵥ S.x0 θ') =
        S.C θ *ᵥ (NormedSpace.exp (t • S.A θ) *ᵥ S.x0 θ) := by
      intro t ht
      simpa [output] using hS (fun _ => 0) continuousOn_const t ht
    refine ⟨fun j => moments_eq_of_eqOn hτ (fun t ht => h0 t (Set.Ioo_subset_Icc_self ht)) j,
      fun j => ?_⟩
    ext i q
    have hq : ∀ t ∈ Set.Icc 0 τ,
        (∫ r in (0 : ℝ)..t,
          S.C θ' *ᵥ (NormedSpace.exp ((t - r) • S.A θ') *ᵥ (S.B θ' *ᵥ Pi.single q 1))) =
        ∫ r in (0 : ℝ)..t,
          S.C θ *ᵥ (NormedSpace.exp ((t - r) • S.A θ) *ᵥ (S.B θ *ᵥ Pi.single q 1)) := by
      intro t ht
      have h1 := hS (fun _ => Pi.single q 1) continuousOn_const t ht
      simp only [output] at h1
      rw [h0 t ht] at h1
      exact add_left_cancel h1
    have hker : ∀ t ∈ Set.Ioo 0 τ,
        S.C θ' *ᵥ (NormedSpace.exp (t • S.A θ') *ᵥ (S.B θ' *ᵥ Pi.single q 1)) =
          S.C θ *ᵥ (NormedSpace.exp (t • S.A θ) *ᵥ (S.B θ *ᵥ Pi.single q 1)) := by
      intro t ht
      have hev : (fun t : ℝ => ∫ r in (0 : ℝ)..t,
            S.C θ *ᵥ (NormedSpace.exp ((t - r) • S.A θ) *ᵥ (S.B θ *ᵥ Pi.single q 1))) =ᶠ[nhds t]
          (fun t : ℝ => ∫ r in (0 : ℝ)..t,
            S.C θ' *ᵥ (NormedSpace.exp ((t - r) • S.A θ') *ᵥ (S.B θ' *ᵥ Pi.single q 1))) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs =>
          (hq s (Set.Ioo_subset_Icc_self hs)).symm
      exact ((hasDerivAt_integral_mulVec_exp _ _ _ t).congr_of_eventuallyEq hev).unique
        (hasDerivAt_integral_mulVec_exp _ _ _ t)
    have h := congrFun (moments_eq_of_eqOn hτ hker j) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact h
  · rintro ⟨hV, hW⟩ u _ t _
    have hW' : ∀ (j : ℕ) (y : Fin m → ℝ),
        S.C θ' *ᵥ (S.A θ' ^ j *ᵥ (S.B θ' *ᵥ y)) = S.C θ *ᵥ (S.A θ ^ j *ᵥ (S.B θ *ᵥ y)) := by
      intro j y
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hW j]
    simp only [output]
    rw [mulVec_exp_eq_of_moments hV t]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    exact mulVec_exp_eq_of_moments (fun j => hW' j (u r)) (t - r)

/-! ### Transfer entries and moments -/

/-- `f = 0`, or `f` has degree at most `d`. -/
private def DegLE (d : ℤ) (f : RatFunc ℝ) : Prop := f = 0 ∨ f.intDegree ≤ d

private theorem DegLE.add {d : ℤ} {f g : RatFunc ℝ} (hf : DegLE d f) (hg : DegLE d g) :
    DegLE d (f + g) := by
  by_cases h : f + g = 0
  · exact Or.inl h
  refine Or.inr ?_
  rcases hf with rfl | hf
  · rcases hg with rfl | hg
    · simp at h
    · simpa using hg
  rcases hg with rfl | hg
  · simpa using hf
  exact (RatFunc.intDegree_add_le h).trans (max_le hf hg)

private theorem DegLE.neg {d : ℤ} {f : RatFunc ℝ} (hf : DegLE d f) : DegLE d (-f) := by
  rcases hf with rfl | hf
  · exact Or.inl neg_zero
  · exact Or.inr (by rwa [RatFunc.intDegree_neg])

private theorem DegLE.sub {d : ℤ} {f g : RatFunc ℝ} (hf : DegLE d f) (hg : DegLE d g) :
    DegLE d (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private theorem DegLE.C_mul {d : ℤ} {f : RatFunc ℝ} (a : ℝ) (hf : DegLE d f) :
    DegLE d (RatFunc.C a * f) := by
  by_cases ha : a = 0
  · left; simp [ha]
  by_cases hf0 : f = 0
  · left; simp [hf0]
  rcases hf with hf | hf
  · exact absurd hf hf0
  right
  rw [RatFunc.intDegree_mul (by simpa using ha) hf0, RatFunc.intDegree_C, zero_add]
  exact hf

private theorem DegLE.sum {d : ℤ} {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℝ)
    (h : ∀ i ∈ s, DegLE d (f i)) : DegLE d (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (DegLE d) (fun _ _ ha hb => ha.add hb) (Or.inl rfl) h

private theorem isUnit_det_sXA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit ((RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) -
      A.map RatFunc.C).det := by
  have hmap : (RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) -
      A.map RatFunc.C = (Matrix.charmatrix A).map (algebraMap (Polynomial ℝ) (RatFunc ℝ)) := by
    ext a b
    by_cases h : a = b
    · subst h
      simp [Matrix.charmatrix_apply_eq, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    · simp [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.one_apply_ne h, RatFunc.algebraMap_C]
  have hdet : ((Matrix.charmatrix A).map (algebraMap (Polynomial ℝ) (RatFunc ℝ))).det =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (Matrix.charpoly A) := by
    rw [Matrix.charpoly, RingHom.map_det]
    rfl
  rw [hmap, isUnit_iff_ne_zero, hdet]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ))).2
    (Matrix.charpoly_monic A).ne_zero

/-- The rational function `c (sI - A)⁻¹ w`. -/
private noncomputable def resolventForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c w : Fin n → ℝ) : RatFunc ℝ :=
  (RatFunc.C ∘ c) ⬝ᵥ (((RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) -
    A.map RatFunc.C)⁻¹ *ᵥ (RatFunc.C ∘ w))

private theorem inv_sXA_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) - A.map RatFunc.C)⁻¹ =
      (RatFunc.X : RatFunc ℝ)⁻¹ • (1 + A.map RatFunc.C *
        ((RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) -
          A.map RatFunc.C)⁻¹) := by
  set M := (RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) -
    A.map RatFunc.C with hM
  have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_sXA A)
  have h2 : (RatFunc.X : RatFunc ℝ) • M⁻¹ = 1 + A.map RatFunc.C * M⁻¹ := by
    calc (RatFunc.X : RatFunc ℝ) • M⁻¹ = M * M⁻¹ + A.map RatFunc.C * M⁻¹ := by
          rw [hM, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_add_cancel]
      _ = 1 + A.map RatFunc.C * M⁻¹ := by rw [h1]
  rw [← h2, smul_smul, inv_mul_cancel₀ RatFunc.X_ne_zero, one_smul]

private theorem resolventForm_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c w : Fin n → ℝ) :
    resolventForm A c w =
      (RatFunc.X : RatFunc ℝ)⁻¹ * (RatFunc.C (c ⬝ᵥ w) + resolventForm A (c ᵥ* A) w) := by
  unfold resolventForm
  conv_lhs => rw [inv_sXA_eq]
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, RingHom.map_dotProduct, smul_eq_mul]
  congr 3
  funext l
  exact (RingHom.map_vecMul RatFunc.C A c l).symm

private theorem resolvent_mulVec_degLE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (l : Fin n) :
    DegLE (-1) ((((RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) -
      A.map RatFunc.C)⁻¹ *ᵥ (RatFunc.C ∘ w)) l) := by
  classical
  set M := (RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) -
    A.map RatFunc.C with hM
  set v := M⁻¹ *ᵥ (RatFunc.C ∘ w) with hv
  have hMv : M *ᵥ v = RatFunc.C ∘ w := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_sXA A),
      Matrix.one_mulVec]
  have heq : ∀ l, RatFunc.X * v l = RatFunc.C (w l) + ∑ m, RatFunc.C (A l m) * v m := by
    intro l
    have h := congrFun hMv l
    rw [hM, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h
    rw [← h]
    simp [Matrix.mulVec, dotProduct]
  by_contra hcon
  have hne : (Finset.univ.filter fun l => v l ≠ 0).Nonempty :=
    ⟨l, by simpa using fun h => hcon (Or.inl h)⟩
  obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image _ (fun l => (v l).intDegree) hne
  have hl₀' : v l₀ ≠ 0 := (Finset.mem_filter.1 hl₀).2
  have hd : 0 ≤ (v l₀).intDegree := by
    have hvl : v l ≠ 0 := fun h => hcon (Or.inl h)
    have h1 : (v l).intDegree ≤ (v l₀).intDegree := hmax l (by simp [hvl])
    have h2 : ¬ (v l).intDegree ≤ -1 := fun h => hcon (Or.inr h)
    omega
  have hall : ∀ m, DegLE (v l₀).intDegree (v m) := by
    intro m
    by_cases hm : v m = 0
    · exact Or.inl hm
    · exact Or.inr (hmax m (by simp [hm]))
  have hrhs : DegLE (v l₀).intDegree
      (RatFunc.C (w l₀) + ∑ m, RatFunc.C (A l₀ m) * v m) := by
    refine DegLE.add ?_ (DegLE.sum _ _ fun m _ => (hall m).C_mul _)
    by_cases hw : w l₀ = 0
    · left; simp [hw]
    · right; simpa using hd
  rw [← heq] at hrhs
  rcases hrhs with h | h
  · exact mul_ne_zero RatFunc.X_ne_zero hl₀' h
  · rw [RatFunc.intDegree_mul RatFunc.X_ne_zero hl₀', RatFunc.intDegree_X] at h
    omega

private theorem resolventForm_degLE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c w : Fin n → ℝ) :
    DegLE (-1) (resolventForm A c w) := by
  unfold resolventForm
  simp only [dotProduct, Function.comp_apply]
  exact DegLE.sum _ _ fun l _ => (resolvent_mulVec_degLE A w l).C_mul (c l)

private theorem resolventForm_eq_iff {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℝ)
    (c w c' w' : Fin n → ℝ) :
    resolventForm A c w = resolventForm A' c' w' ↔
      ∀ j : ℕ, (c ᵥ* A ^ j) ⬝ᵥ w = (c' ᵥ* A' ^ j) ⬝ᵥ w' := by
  constructor
  · intro h
    have step : ∀ c c' : Fin n → ℝ, resolventForm A c w = resolventForm A' c' w' →
        c ⬝ᵥ w = c' ⬝ᵥ w' ∧ resolventForm A (c ᵥ* A) w = resolventForm A' (c' ᵥ* A') w' := by
      intro c c' hcc
      rw [resolventForm_eq A c w, resolventForm_eq A' c' w'] at hcc
      have hcc' := mul_left_cancel₀ (inv_ne_zero RatFunc.X_ne_zero) hcc
      have hdiff : RatFunc.C (c ⬝ᵥ w - c' ⬝ᵥ w') =
          resolventForm A' (c' ᵥ* A') w' - resolventForm A (c ᵥ* A) w := by
        rw [map_sub]
        linear_combination hcc'
      have hD := (resolventForm_degLE A' (c' ᵥ* A') w').sub (resolventForm_degLE A (c ᵥ* A) w)
      rw [← hdiff] at hD
      have hab : c ⬝ᵥ w = c' ⬝ᵥ w' := by
        rcases hD with h0 | h0
        · exact sub_eq_zero.1 (RatFunc.C_injective (by simpa using h0))
        · rw [RatFunc.intDegree_C] at h0
          omega
      refine ⟨hab, ?_⟩
      rw [hab] at hcc'
      exact add_left_cancel hcc'
    have hall : ∀ j : ℕ,
        resolventForm A (c ᵥ* A ^ j) w = resolventForm A' (c' ᵥ* A' ^ j) w' := by
      intro j
      induction j with
      | zero => simpa using h
      | succ j ih =>
        rw [pow_succ, pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
        exact (step _ _ ih).2
    exact fun j => (step _ _ (hall j)).1
  · intro h
    by_contra hne
    have hrec : ∀ j : ℕ, resolventForm A (c ᵥ* A ^ (j + 1)) w -
        resolventForm A' (c' ᵥ* A' ^ (j + 1)) w' =
        RatFunc.X * (resolventForm A (c ᵥ* A ^ j) w - resolventForm A' (c' ᵥ* A' ^ j) w') := by
      intro j
      rw [resolventForm_eq A (c ᵥ* A ^ j) w, resolventForm_eq A' (c' ᵥ* A' ^ j) w', h j,
        pow_succ, pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← mul_sub,
        ← mul_assoc, mul_inv_cancel₀ RatFunc.X_ne_zero, one_mul]
      ring
    have hpow : ∀ j : ℕ, resolventForm A (c ᵥ* A ^ j) w - resolventForm A' (c' ᵥ* A' ^ j) w' =
        RatFunc.X ^ j * (resolventForm A c w - resolventForm A' c' w') := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [hrec, ih, pow_succ]; ring
    have hne' : resolventForm A c w - resolventForm A' c' w' ≠ 0 := sub_ne_zero.2 hne
    have hX : ∀ j : ℕ, ((RatFunc.X : RatFunc ℝ) ^ j).intDegree = j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero,
          ih, RatFunc.intDegree_X]
        push_cast
        ring
    set d := (resolventForm A c w - resolventForm A' c' w').intDegree
    have hj := (resolventForm_degLE A (c ᵥ* A ^ (-d).toNat) w).sub
      (resolventForm_degLE A' (c' ᵥ* A' ^ (-d).toNat) w')
    rw [hpow] at hj
    rcases hj with h0 | h0
    · exact mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) hne' h0
    · rw [RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) hne', hX] at h0
      omega

private theorem transferV_eq_resolventForm {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (i : Fin k) :
    transferV S θ i = resolventForm (S.A θ) (S.C θ i) (S.x0 θ) := rfl

private theorem transferW_eq_resolventForm {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (i : Fin k) (q : Fin m) :
    transferW S θ i q = resolventForm (S.A θ) (S.C θ i) (fun l => S.B θ l q) := by
  simp only [transferW, resolventForm, Matrix.mul_assoc]
  rfl

private theorem transferV_eq_iff {n m k p : ℕ} (S : LTIStructure n m k p) (θ θ' : Fin p → ℝ) :
    (∀ i, transferV S θ' i = transferV S θ i) ↔
      ∀ j : ℕ, S.C θ' *ᵥ (S.A θ' ^ j *ᵥ S.x0 θ') = S.C θ *ᵥ (S.A θ ^ j *ᵥ S.x0 θ) := by
  simp only [transferV_eq_resolventForm, resolventForm_eq_iff]
  constructor
  · intro h j
    ext i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact h i j
  · intro h i j
    have hj := congrFun (h j) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hj
    exact hj

private theorem transferW_eq_iff {n m k p : ℕ} (S : LTIStructure n m k p) (θ θ' : Fin p → ℝ) :
    (∀ i q, transferW S θ' i q = transferW S θ i q) ↔
      ∀ j : ℕ, S.C θ' * S.A θ' ^ j * S.B θ' = S.C θ * S.A θ ^ j * S.B θ := by
  simp only [transferW_eq_resolventForm, resolventForm_eq_iff]
  constructor
  · intro h j
    ext i q
    exact h i q j
  · intro h i q j
    exact congrFun (congrFun (h j) i) q

private def transferVFreeze {n m k p : ℕ} (S : LTIStructure n m k p) (θ : Fin p → ℝ) :
    LTIStructure n 1 k 1 where
  Theta := Set.univ
  Theta_open := isOpen_univ
  A := fun _ => S.A θ
  B := fun _ => 0
  C := fun _ => S.C θ
  x0 := fun _ => S.x0 θ

private def transferWFreeze {n m k p : ℕ} (S : LTIStructure n m k p) (θ : Fin p → ℝ) :
    LTIStructure n m k 1 where
  Theta := Set.univ
  Theta_open := isOpen_univ
  A := fun _ => S.A θ
  B := fun _ => S.B θ
  C := fun _ => S.C θ
  x0 := fun _ => S.x0 θ

/-- Every reduced denominator of the initial-condition transfer `V = C(sI - A)⁻¹x₀` has
degree at most the state dimension `n`, for every parameter and output index.

Source: derived here by applying the characteristic-polynomial degree bound to the fixed
matrices at the given parameter. -/
theorem transferV_denom_natDegree_le {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (i : Fin k) : (transferV S θ i).denom.natDegree ≤ n := by
  by_cases hn : n = 0
  · subst n
    simp [transferV, Matrix.mulVec]
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
    let S' := transferVFreeze S θ
    have hbound := (transfer_degree_bounds n 1 k 1 hn' hk one_pos S' Set.univ_nonempty 1
      one_pos (by intro h; omega)).1 (0 : Fin 1 → ℝ) (Set.mem_univ _) i
    simpa [S', transferVFreeze, transferV, resolvent] using hbound

/-- Every reduced denominator of the input transfer `W = C(sI - A)⁻¹B` has degree at most the
state dimension `n`, for every parameter, output index and input index.

Source: derived here by applying the characteristic-polynomial degree bound to the fixed
matrices at the given parameter. -/
theorem transferW_denom_natDegree_le {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (i : Fin k) (j : Fin m) :
    (transferW S θ i j).denom.natDegree ≤ n := by
  by_cases hn : n = 0
  · subst n
    simp [transferW, Matrix.mul_apply]
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
    have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    let S' := transferWFreeze S θ
    have hbound := (transfer_degree_bounds n m k 1 hn' hk one_pos S' Set.univ_nonempty 1
      one_pos (by intro h; omega)).2.1 (0 : Fin 1 → ℝ) (Set.mem_univ _) i j
    simpa [S', transferWFreeze, transferW, resolvent] using hbound

/-! ### Canonical coefficients -/

private theorem length_flatten_ofFn {α : Type*} {N L : ℕ} (f : Fin N → List α)
    (hf : ∀ i, (f i).length = L) : (List.ofFn f).flatten.length = N * L := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append,
      ih (fun i => f i.succ) (fun i => hf _), hf]
    ring

private theorem flatten_ofFn_injective {α : Type*} {N L : ℕ} {f g : Fin N → List α}
    (hf : ∀ i, (f i).length = L) (hg : ∀ i, (g i).length = L)
    (h : (List.ofFn f).flatten = (List.ofFn g).flatten) : f = g := by
  induction N with
  | zero => funext i; exact i.elim0
  | succ N ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hf, hg])
    have h3 := ih (fun i => hf i.succ) (fun i => hg i.succ) h2
    funext i
    exact Fin.cases h1 (fun i => congrFun h3 i) i

private theorem length_canonicalCoefficients (n : ℕ) (f : RatFunc ℝ) :
    (canonicalCoefficients n f).length = 2 * (n + 1) := by
  simp only [canonicalCoefficients, List.length_append, List.length_ofFn]
  ring

private theorem eq_of_canonicalCoefficients_eq {n : ℕ} {f g : RatFunc ℝ}
    (hf₁ : f.num.natDegree ≤ n) (hf₂ : f.denom.natDegree ≤ n)
    (hg₁ : g.num.natDegree ≤ n) (hg₂ : g.denom.natDegree ≤ n)
    (h : canonicalCoefficients n f = canonicalCoefficients n g) : f = g := by
  unfold canonicalCoefficients at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  have key : ∀ {P Q : Polynomial ℝ}, P.natDegree ≤ n → Q.natDegree ≤ n →
      (fun d : Fin (n + 1) => P.coeff d) = (fun d : Fin (n + 1) => Q.coeff d) → P = Q := by
    intro P Q hP hQ hPQ
    ext d
    by_cases hd : d ≤ n
    · exact congrFun hPQ ⟨d, Nat.lt_succ_of_le hd⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g,
    key hf₁ hg₁ (List.ofFn_injective h1), key hf₂ hg₂ (List.ofFn_injective h2)]

private theorem num_natDegree_le_of_degLE {f : RatFunc ℝ} {n : ℕ} (hf : DegLE (-1) f)
    (hd : f.denom.natDegree ≤ n) : f.num.natDegree ≤ n := by
  rcases hf with rfl | hf
  · simp
  · unfold RatFunc.intDegree at hf
    omega

private theorem transferInvariants_eq_iff {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ θ' : Fin p → ℝ)
    (hV : ∀ i, canonicalCoefficients n (transferV S θ' i) =
      canonicalCoefficients n (transferV S θ i) → transferV S θ' i = transferV S θ i)
    (hW : ∀ i j, canonicalCoefficients n (transferW S θ' i j) =
      canonicalCoefficients n (transferW S θ i j) → transferW S θ' i j = transferW S θ i j) :
    transferInvariants S θ' = transferInvariants S θ ↔
      (∀ i, transferV S θ' i = transferV S θ i) ∧
        (∀ i j, transferW S θ' i j = transferW S θ i j) := by
  constructor
  · intro h
    unfold transferInvariants at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by
      rw [length_flatten_ofFn _ (fun i => length_canonicalCoefficients _ _),
        length_flatten_ofFn _ (fun i => length_canonicalCoefficients _ _)])
    have e1 := flatten_ofFn_injective (fun i => length_canonicalCoefficients _ _)
      (fun i => length_canonicalCoefficients _ _) h1
    have e2 := flatten_ofFn_injective
      (fun i => length_flatten_ofFn _ fun j => length_canonicalCoefficients _ _)
      (fun i => length_flatten_ofFn _ fun j => length_canonicalCoefficients _ _) h2
    refine ⟨fun i => hV i (congrFun e1 i), fun i j => hW i j ?_⟩
    have e3 := flatten_ofFn_injective (fun j => length_canonicalCoefficients _ _)
      (fun j => length_canonicalCoefficients _ _) (congrFun e2 i)
    exact congrFun e3 j
  · rintro ⟨hV', hW'⟩
    unfold transferInvariants
    simp only [hV', hW']

/-- **Output equality is exactly equality of transfer invariants.** For every LTI structure, every
positive observation horizon `τ` and all parameters `θ, θ'`, the outputs agree on `[0, τ]` for
every admissible input if and only if the canonical transfer-invariant vectors agree. Positivity of
the state, output and parameter dimensions, membership in the parameter domain, and the
non-equilibrium hypothesis are not needed for this identity.

Source: derived here from the time-domain moments and rational transfer entries. -/
theorem sameOutput_iff_transferInvariants_eq {n m k p : ℕ} (S : LTIStructure n m k p)
    {τ : ℝ} (hτ : 0 < τ) (θ θ' : Fin p → ℝ) :
    SameOutput S τ θ θ' ↔ transferInvariants S θ' = transferInvariants S θ := by
  have hVnum : ∀ θ i, (transferV S θ i).num.natDegree ≤ n := fun θ i =>
    num_natDegree_le_of_degLE
      (by rw [transferV_eq_resolventForm]; exact resolventForm_degLE _ _ _)
      (transferV_denom_natDegree_le S θ i)
  have hWnum : ∀ θ i j, (transferW S θ i j).num.natDegree ≤ n := fun θ i j =>
    num_natDegree_le_of_degLE
      (by rw [transferW_eq_resolventForm]; exact resolventForm_degLE _ _ _)
      (transferW_denom_natDegree_le S θ i j)
  rw [sameOutput_iff_moments S hτ, transferInvariants_eq_iff S θ θ'
    (fun i => eq_of_canonicalCoefficients_eq (hVnum θ' i)
      (transferV_denom_natDegree_le S θ' i) (hVnum θ i)
      (transferV_denom_natDegree_le S θ i))
    (fun i j => eq_of_canonicalCoefficients_eq (hWnum θ' i j)
      (transferW_denom_natDegree_le S θ' i j) (hWnum θ i j)
      (transferW_denom_natDegree_le S θ i j)),
    transferV_eq_iff, transferW_eq_iff]

/-- **The indistinguishable set is the invariant fiber.** For every LTI structure, positive
observation horizon `τ` and parameter `θ`, its time-domain indistinguishable set equals its
canonical transfer-invariant fiber. Positivity of the dimensions, membership of `θ` in the
parameter domain, and the non-equilibrium hypothesis are not needed for this identity.

Source: derived here from `sameOutput_iff_transferInvariants_eq`. -/
theorem indistinguishableSet_eq_invariantFiber {n m k p : ℕ} (S : LTIStructure n m k p)
    {τ : ℝ} (hτ : 0 < τ) (θ : Fin p → ℝ) :
    indistinguishableSet S τ θ = invariantFiber S θ := by
  ext θ'
  simp only [indistinguishableSet, invariantFiber, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hθ', h⟩
    exact ⟨hθ', (sameOutput_iff_transferInvariants_eq S hτ θ θ').1 h⟩
  · rintro ⟨hθ', h⟩
    exact ⟨hθ', (sameOutput_iff_transferInvariants_eq S hτ θ θ').2 h⟩

-- The source-facing theorem keeps the dimension, domain and non-equilibrium hypotheses of the
-- pinned statement; the general theorems above show that its conclusion does not need them.
set_option linter.unusedVariables false in
/-- **Transfer-function invariants are complete.** Let `n, k, p > 0`, let `Θ` be nonempty and
`τ > 0`, and let the admissible inputs be all inputs continuous on `[0, τ]`. For `θ, θ' ∈ Θ`,
the outputs agree on `[0, τ]` for every admissible input if and only if the invariant vectors
agree, `φ(θ') = φ(θ)`; hence the indistinguishable set `I(θ)` is the invariant fiber
`{θ' ∈ Θ | φ(θ') = φ(θ)}`. No minimality assumption is imposed: canonicalization cancels
pole-zero factors before comparison. Initial conditions, including known or parameter-dependent
ones, contribute through `V`. The hypotheses are those of the whole test: positive state, output
and parameter dimensions, a nonempty open parameter domain, a positive observation horizon `τ`,
and, when there are no inputs, an initial state that is not an equilibrium (`A(θ) x₀(θ) ≠ 0`)
for almost every parameter.

Source: J. M. Whyte, "Model Structures and Structural Identifiability: What? Why? How?", MATRIX
Book Series, Springer, 2021, pp. 185–213, https://doi.org/10.1007/978-3-030-62497-2_10; preprint
arXiv:2101.06382, https://doi.org/10.48550/arXiv.2101.06382 (LTI structures, structural
identifiability, transfer matrices and the identifiability-testing proposition). -/
theorem transferInvariants_complete (n m k p : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hp : 0 < p)
    (S : LTIStructure n m k p) (hΘ : S.Theta.Nonempty)
    (τ : ℝ) (hτ : 0 < τ)
    (heq : m = 0 → ∀ᵐ θ ∂(volume.restrict S.Theta),
      (S.A θ).mulVec (S.x0 θ) ≠ 0) :
    (∀ θ ∈ S.Theta, ∀ θ' ∈ S.Theta,
      SameOutput S τ θ θ' ↔ transferInvariants S θ' = transferInvariants S θ) ∧
    (∀ θ ∈ S.Theta, indistinguishableSet S τ θ = invariantFiber S θ) := by
  refine ⟨?_, ?_⟩
  · intro θ _ θ' _
    exact sameOutput_iff_transferInvariants_eq S hτ θ θ'
  · intro θ _
    exact indistinguishableSet_eq_invariantFiber S hτ θ

end WantedExt.Biology.LtiTransferIdentifiabilityWanted
