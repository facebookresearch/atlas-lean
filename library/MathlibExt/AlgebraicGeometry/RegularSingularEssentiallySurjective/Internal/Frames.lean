/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.LocalSystems
public import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.MatrixEntries
import MathlibExt.AlgebraicGeometry.RegularSingularSolutionSheaf
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Logarithmic frames of a local system

`SolvesAt ψ M x`: in the coordinates `ψ` on the stalks of a sheaf on `ℂ \ S`, the sections solve
`u' = M u` at `x`. `LogFrame U ψ`: over `U` this holds with a matrix that is holomorphic off `S` and
has at most simple poles at the points of `S`. Holomorphic invertible gauge changes keep logarithmic
frames, two of them over the same open set `U` differ by a holomorphic invertible matrix on `U \ S`,
and frames that agree on an overlap glue.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology Matrix
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

variable {S : Finset ℂ} {r : ℕ} {L : TopCat.Sheaf (ModuleCat.{0} ℂ) (puncturedLine S)}

/-- An injective linear map from an `r`-dimensional stalk to `ℂ^r` is bijective. -/
theorem bijective_of_injective (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r)
    {x : puncturedLine S} {f : L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ)} (hf : Function.Injective f) :
    Function.Bijective f := by
  have := stalk_finite hL x
  have hdim : Module.finrank ℂ (L.presheaf.stalk x) = Module.finrank ℂ (Fin r → ℂ) := by
    rw [hrank x, Module.finrank_fin_fun]
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hf⟩

/-- In the coordinates `ψ`, the sections of `L` solve `u' = M u` at `x`. -/
def SolvesAt (ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ))
    (M : Matrix (Fin r) (Fin r) ℂ) (x : puncturedLine S) : Prop :=
  ∀ (V : Opens (puncturedLine S)) (_ : x ∈ V) (t : ToType (L.presheaf.obj (op V))),
    ∃ u : ℂ → (Fin r → ℂ),
      (∀ᶠ y : puncturedLine S in 𝓝 x, ∃ hy : y ∈ V,
        ψ y (ConcreteCategory.hom (L.presheaf.germ V y hy) t) = u y.1) ∧
      HasDerivAt u (M *ᵥ u x.1) x.1

variable {ψ ψ' ψ₁ ψ₂ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ)}
  {M M' : Matrix (Fin r) (Fin r) ℂ} {x : puncturedLine S}

/-- Multiplying the coordinates by `F` changes `M` into `F'F⁻¹ + F M F⁻¹`. -/
theorem SolvesAt.gauge (h : SolvesAt ψ M x) {F : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x.1) (hdet : (F x.1).det ≠ 0)
    (he : ∀ᶠ y : puncturedLine S in 𝓝 x, ψ' y = (F y.1).mulVecLin.comp (ψ y)) :
    SolvesAt ψ' (derivEntries F x.1 * (F x.1)⁻¹ + F x.1 * M * (F x.1)⁻¹) x := by
  intro V hV t
  obtain ⟨u, hu, hd⟩ := h V hV t
  refine ⟨fun z => F z *ᵥ u z, ?_, ?_⟩
  · filter_upwards [hu, he] with y hy hey
    obtain ⟨hyV, e⟩ := hy
    refine ⟨hyV, ?_⟩
    rw [hey]
    change F y.1 *ᵥ ψ y _ = _
    rw [e]
  · have hinv : (F x.1)⁻¹ * F x.1 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
    have hval : (derivEntries F x.1 * (F x.1)⁻¹ + F x.1 * M * (F x.1)⁻¹) *ᵥ (F x.1 *ᵥ u x.1) =
        derivEntries F x.1 *ᵥ u x.1 + F x.1 *ᵥ (M *ᵥ u x.1) := by
      rw [Matrix.mulVec_mulVec, add_mul, mul_assoc, hinv, mul_one, mul_assoc, hinv, mul_one,
        Matrix.add_mulVec, Matrix.mulVec_mulVec]
    rw [hval]
    refine hasDerivAt_pi.2 fun i => ?_
    have hd' := hasDerivAt_pi.1 hd
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (x := x.1)
      fun j (_ : j ∈ Finset.univ) => (hF i j).hasDerivAt.mul (hd' j)
    refine (hs.congr_deriv ?_)
    rw [Finset.sum_add_distrib]
    rfl

/-- The matrix is determined when the coordinates are surjective. -/
theorem SolvesAt.unique (h : SolvesAt ψ M x) (h' : SolvesAt ψ M' x)
    (hs : Function.Surjective (ψ x)) : M = M' := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨g, rfl⟩ := hs v
  obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq L.presheaf g
  obtain ⟨u, hu, hd⟩ := h V hV t
  obtain ⟨u', hu', hd'⟩ := h' V hV t
  have hev : ∀ᶠ w in 𝓝 x.1, u w = u' w := by
    refine eventually_nhds_val ?_
    filter_upwards [hu, hu'] with y hy hy'
    obtain ⟨_, e⟩ := hy
    obtain ⟨_, e'⟩ := hy'
    rw [← e, ← e']
  obtain ⟨_, e⟩ := hu.self_of_nhds
  obtain ⟨_, e'⟩ := hu'.self_of_nhds
  have hder := hd.unique (hd'.congr_of_eventuallyEq hev)
  rw [← e, ← e'] at hder
  exact hder

/-- Injective coordinates over `U` whose connection matrix has at most simple poles, all in `S`. -/
structure LogFrame (U : Set ℂ)
    (ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ)) : Prop where
  /-- The coordinates are injective. -/
  injective : ∀ x : puncturedLine S, x.1 ∈ U → Function.Injective (ψ x)
  /-- The connection matrix is holomorphic off `S`. -/
  holomorphic : ∀ x : puncturedLine S, x.1 ∈ U → ∃ Ω : ℂ → Matrix (Fin r) (Fin r) ℂ,
    EntriesAnalyticAt Ω x.1 ∧ ∀ᶠ y : puncturedLine S in 𝓝 x, SolvesAt ψ (Ω y.1) y
  /-- The connection matrix has at most a simple pole at each point of `S`. -/
  simplePole : ∀ a ∈ S, a ∈ U → ∃ Θ : ℂ → Matrix (Fin r) (Fin r) ℂ, EntriesAnalyticAt Θ a ∧
    ∀ᶠ z in 𝓝[≠] a, ∀ y : puncturedLine S, y.1 = z → SolvesAt ψ ((z - a)⁻¹ • Θ z) y

/-- A logarithmic frame restricts to smaller sets. -/
theorem LogFrame.mono {U W : Set ℂ} (h : LogFrame W ψ) (hUW : U ⊆ W) : LogFrame U ψ where
  injective x hx := h.injective x (hUW hx)
  holomorphic x hx := h.holomorphic x (hUW hx)
  simplePole a ha haU := h.simplePole a ha (hUW haU)

/-- Logarithmic frames given by the same coordinates over two sets unite. -/
private theorem LogFrame.union {U W : Set ℂ} (h : LogFrame U ψ) (h' : LogFrame W ψ) :
    LogFrame (U ∪ W) ψ where
  injective x hx := hx.elim (h.injective x) (h'.injective x)
  holomorphic x hx := hx.elim (h.holomorphic x) (h'.holomorphic x)
  simplePole a ha haU := haU.elim (h.simplePole a ha) (h'.simplePole a ha)

/-- Holomorphic invertible gauge changes keep logarithmic frames. -/
theorem LogFrame.gauge {U : Set ℂ} (hU : IsOpen U) (h : LogFrame U ψ)
    {F : ℂ → Matrix (Fin r) (Fin r) ℂ} (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) U)
    (hdet : ∀ z ∈ U, (F z).det ≠ 0)
    (he : ∀ x : puncturedLine S, x.1 ∈ U → ψ' x = (F x.1).mulVecLin.comp (ψ x)) :
    LogFrame U ψ' := by
  have hFa : ∀ z ∈ U, EntriesAnalyticAt F z := fun z hz =>
    entriesAnalyticAt_of_differentiableOn hU hF hz
  have hev : ∀ x : puncturedLine S, x.1 ∈ U →
      ∀ᶠ y : puncturedLine S in 𝓝 x, ψ' y = (F y.1).mulVecLin.comp (ψ y) := fun x hx =>
    ((continuous_subtype_val.tendsto x).eventually (hU.mem_nhds hx)).mono he
  have hstep : ∀ x : puncturedLine S, x.1 ∈ U → ∀ M : Matrix (Fin r) (Fin r) ℂ, SolvesAt ψ M x →
      SolvesAt ψ' (derivEntries F x.1 * (F x.1)⁻¹ + F x.1 * M * (F x.1)⁻¹) x := fun x hx M hM =>
    hM.gauge (fun i j => (hFa x.1 hx i j).differentiableAt) (hdet x.1 hx) (hev x hx)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun a ha haU => ?_⟩
  · rw [he x hx]
    exact (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det (F x.1)).2
      (isUnit_iff_ne_zero.2 (hdet x.1 hx)))).comp (h.injective x hx)
  · obtain ⟨Ω, hΩa, hΩ⟩ := h.holomorphic x hx
    refine ⟨fun z => derivEntries F z * (F z)⁻¹ + F z * Ω z * (F z)⁻¹, ?_, ?_⟩
    · have hinv := (hFa x.1 hx).inv (hdet x.1 hx)
      exact ((hFa x.1 hx).deriv.mul hinv).add (((hFa x.1 hx).mul hΩa).mul hinv)
    · filter_upwards [hΩ, (continuous_subtype_val.tendsto x).eventually (hU.mem_nhds hx)]
        with y hy hyU
      exact hstep y hyU _ hy
  · obtain ⟨Θ, hΘa, hΘ⟩ := h.simplePole a ha haU
    refine ⟨fun z => (z - a) • (derivEntries F z * (F z)⁻¹) + F z * Θ z * (F z)⁻¹, ?_, ?_⟩
    · have hinv := (hFa a haU).inv (hdet a haU)
      exact (EntriesAnalyticAt.smul (analyticAt_id.sub analyticAt_const)
        ((hFa a haU).deriv.mul hinv)).add (((hFa a haU).mul hΘa).mul hinv)
    · filter_upwards [hΘ, nhdsWithin_le_nhds (hU.mem_nhds haU), self_mem_nhdsWithin]
        with z hz hzU hza y hy
      subst hy
      have h1 := hstep y hzU _ (hz y rfl)
      have hne : y.1 - a ≠ 0 := sub_ne_zero.2 hza
      have e : (y.1 - a)⁻¹ • ((y.1 - a) • (derivEntries F y.1 * (F y.1)⁻¹) +
          F y.1 * Θ y.1 * (F y.1)⁻¹) =
          derivEntries F y.1 * (F y.1)⁻¹ + F y.1 * ((y.1 - a)⁻¹ • Θ y.1) * (F y.1)⁻¹ := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, Matrix.mul_smul, Matrix.smul_mul]
      rw [e]
      exact h1

/-- Two logarithmic frames over open sets that agree on the overlap glue. -/
theorem LogFrame.glue {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (h₁ : LogFrame U₁ ψ₁)
    (h₂ : LogFrame U₂ ψ₂) (h : ∀ x : puncturedLine S, x.1 ∈ U₁ ∩ U₂ → ψ₁ x = ψ₂ x) :
    ∃ ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ), LogFrame (U₁ ∪ U₂) ψ ∧
      ∀ x : puncturedLine S, x.1 ∈ U₂ → ψ x = ψ₂ x := by
  classical
  let ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ) := fun x =>
    if x.1 ∈ U₁ then ψ₁ x else ψ₂ x
  have e₁ : ∀ x : puncturedLine S, x.1 ∈ U₁ → ψ x = ψ₁ x := fun x hx => ite_eq_left hx
  have e₂ : ∀ x : puncturedLine S, x.1 ∈ U₂ → ψ x = ψ₂ x := fun x hx => by
    by_cases hx1 : x.1 ∈ U₁
    · rw [e₁ x hx1, h x ⟨hx1, hx⟩]
    · exact ite_eq_right hx1
  have key : ∀ {W : Set ℂ} {φ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ)},
      IsOpen W → LogFrame W φ → (∀ x : puncturedLine S, x.1 ∈ W → ψ x = φ x) → LogFrame W ψ :=
    fun hW hφ he => hφ.gauge hW (F := fun _ => 1) (fun _ _ => differentiableOn_const _)
      (fun _ _ => by simp) fun x hx => by rw [he x hx, Matrix.mulVecLin_one, LinearMap.id_comp]
  exact ⟨ψ, (key hU₁ h₁ e₁).union (key hU₂ h₂ e₂), e₂⟩

private theorem LogFrame.exists_value {U : Set ℂ} (h : LogFrame U ψ) {x : puncturedLine S}
    (hx : x.1 ∈ U) (V : Opens (puncturedLine S)) (hV : x ∈ V)
    (t : ToType (L.presheaf.obj (op V))) : ∃ u : ℂ → (Fin r → ℂ), DifferentiableAt ℂ u x.1 ∧
      ∀ᶠ y : puncturedLine S in 𝓝 x, ∃ hy : y ∈ V,
        ψ y (ConcreteCategory.hom (L.presheaf.germ V y hy) t) = u y.1 := by
  obtain ⟨Ω, -, hΩ⟩ := h.holomorphic x hx
  obtain ⟨u, hu, hd⟩ := hΩ.self_of_nhds V hV t
  exact ⟨u, hd.differentiableAt, hu⟩

/-- Two logarithmic frames over `U` differ by a holomorphic invertible matrix on `U \ S`. -/
theorem LogFrame.exists_transition {U : Set ℂ}
    (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r)
    (h₁ : LogFrame U ψ₁) (h₂ : LogFrame U ψ₂) (hU : IsOpen U) :
    ∃ G : ℂ → Matrix (Fin r) (Fin r) ℂ,
      (∀ x : puncturedLine S, x.1 ∈ U → ψ₂ x = (G x.1).mulVecLin.comp (ψ₁ x)) ∧
      (∀ x : puncturedLine S, x.1 ∈ U → (G x.1).det ≠ 0) ∧
      ∀ x : puncturedLine S, x.1 ∈ U → ∀ i j, DifferentiableAt ℂ (fun w => G w i j) x.1 := by
  classical
  have hb₁ := fun (x : puncturedLine S) (hx : x.1 ∈ U) =>
    bijective_of_injective hL hrank (h₁.injective x hx)
  have hex : ∀ x : puncturedLine S, x.1 ∈ U → ∃ A : Matrix (Fin r) (Fin r) ℂ,
      ψ₂ x = A.mulVecLin.comp (ψ₁ x) := by
    intro x hx
    let e := LinearEquiv.ofBijective (ψ₁ x) (hb₁ x hx)
    refine ⟨LinearMap.toMatrix' ((ψ₂ x).comp e.symm.toLinearMap), ?_⟩
    ext g : 1
    change _ = LinearMap.toMatrix' ((ψ₂ x).comp e.symm.toLinearMap) *ᵥ ψ₁ x g
    rw [LinearMap.toMatrix'_mulVec]
    change _ = ψ₂ x (e.symm (e g))
    rw [e.symm_apply_apply]
  choose! A hA using hex
  let G : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z =>
    if h : z ∉ S then A (⟨z, h⟩ : {z : ℂ | z ∉ S}) else 0
  have hG : ∀ x : puncturedLine S, G x.1 = A x := fun x => dite_eq_left x.2
  have hrel : ∀ x : puncturedLine S, x.1 ∈ U → ∀ g, ψ₂ x g = G x.1 *ᵥ ψ₁ x g := fun x hx g => by
    rw [hG x]
    exact congrArg (fun F => F g) (hA x hx)
  refine ⟨G, fun x hx => LinearMap.ext (hrel x hx), fun x hx h0 => ?_, fun x hx i j => ?_⟩
  · obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨g, rfl⟩ := (hb₁ x hx).2 v
    have hg : g = 0 := h₂.injective x hx (by rw [hrel x hx g, hv, map_zero])
    exact hv0 (by rw [hg, map_zero])
  · obtain ⟨B, hxB, hB⟩ := exists_germ_bijective hL x
    have := stalk_finite hL x
    let b := Module.finBasisOfFinrankEq ℂ (L.presheaf.stalk x) (hrank x)
    choose t ht using fun k : Fin r => (hB x hxB).2 (b k)
    choose u₁ hu₁ hev₁ using fun k => h₁.exists_value hx B hxB (t k)
    choose u₂ hu₂ hev₂ using fun k => h₂.exists_value hx B hxB (t k)
    let Φ₁ : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => Matrix.of fun i k => u₁ k z i
    let Φ₂ : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => Matrix.of fun i k => u₂ k z i
    have hΦ₁d : ∀ i k, DifferentiableAt ℂ (fun w => Φ₁ w i k) x.1 := fun i k =>
      differentiableAt_pi.1 (hu₁ k) i
    have hΦ₂d : ∀ i k, DifferentiableAt ℂ (fun w => Φ₂ w i k) x.1 := fun i k =>
      differentiableAt_pi.1 (hu₂ k) i
    have hdet : (Φ₁ x.1).det ≠ 0 := by
      intro h0
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have h : ψ₁ x (∑ k, v k • b k) = 0 := by
        rw [map_sum, ← hv]
        funext i
        rw [Finset.sum_apply]
        change _ = ∑ k, u₁ k x.1 i * v k
        refine Finset.sum_congr rfl fun k _ => ?_
        obtain ⟨_, e⟩ := (hev₁ k).self_of_nhds
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, ← ht k, e]
      have h2 : ∑ k, v k • b k = 0 := (hb₁ x hx).1 (h.trans (map_zero _).symm)
      exact hv0 (funext fun k => Fintype.linearIndependent_iff.1 b.linearIndependent v h2 k)
    have hnear : ∀ᶠ w in 𝓝 x.1, G w * Φ₁ w = Φ₂ w := by
      refine eventually_nhds_val ?_
      have hUx : ∀ᶠ y : puncturedLine S in 𝓝 x, y.1 ∈ U :=
        (continuous_subtype_val.tendsto x).eventually (hU.mem_nhds hx)
      filter_upwards [eventually_all.2 hev₁, eventually_all.2 hev₂, hUx] with y hy₁ hy₂ hyU
      ext i k
      obtain ⟨hyB, e₁⟩ := hy₁ k
      obtain ⟨_, e₂⟩ := hy₂ k
      change ∑ l, G y.1 i l * u₁ k y.1 l = u₂ k y.1 i
      rw [← e₂, hrel y hyU, e₁]
      rfl
    have hdetn : ∀ᶠ w in 𝓝 x.1, (Φ₁ w).det ≠ 0 :=
      (DifferentiableAt.matrix_det hΦ₁d).continuousAt.eventually_ne hdet
    have hev : (fun w => G w i j) =ᶠ[𝓝 x.1] fun w => ∑ k, Φ₂ w i k * (Φ₁ w)⁻¹ k j := by
      filter_upwards [hnear, hdetn] with w hw hwd
      rw [← Matrix.mul_apply, ← hw,
        Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hwd)]
    exact (DifferentiableAt.fun_sum fun k _ =>
      (hΦ₂d i k).mul (differentiableAt_inv hΦ₁d hdet k j)).congr_of_eventuallyEq hev

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
