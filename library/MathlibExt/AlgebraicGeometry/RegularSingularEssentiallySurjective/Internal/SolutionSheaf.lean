/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.Frames
import MathlibExt.AlgebraicGeometry.RegularSingularSolutionSheaf
import MathlibExt.Analysis.Complex.RationalSingularities
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.Gronwall

/-!
# Local systems from rational frames

A sheaf on `ℂ \ S` with coordinates on its stalks in which its sections solve `u' = A u`, for one
rational matrix `A` with poles in `S`, is isomorphic to the solution sheaf of `A`
(`nonempty_iso_of_frame`). The comparison map is surjective on stalks because a solution is
determined near a point by its value there.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology Matrix
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

variable {S : Finset ℂ} {r : ℕ} {L : TopCat.Sheaf (ModuleCat.{0} ℂ) (puncturedLine S)}
  {ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ)}

private theorem notMem_of_mem_ambientOpen {V : Opens (puncturedLine S)} {z : ℂ}
    (h : z ∈ ambientOpen S V) : z ∉ S := by
  obtain ⟨w, -, rfl⟩ := h
  exact w.2

/-! ### The comparison map -/

/-- The values of a section in the coordinates `ψ`, extended by zero. -/
private def frameValue (ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ))
    (V : Opens (puncturedLine S)) (t : ToType (L.presheaf.obj (op V))) (z : ℂ) :
    EuclideanSpace ℂ (Fin r) :=
  open Classical in
  if h : z ∈ ambientOpen S V then
    WithLp.toLp 2 (ψ ⟨z, notMem_of_mem_ambientOpen h⟩
      (ConcreteCategory.hom (L.presheaf.germ V ⟨z, notMem_of_mem_ambientOpen h⟩
        (mem_of_mem_ambientOpen h)) t))
  else 0

private theorem frameValue_apply (ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ))
    {V : Opens (puncturedLine S)} (t : ToType (L.presheaf.obj (op V))) {x : puncturedLine S}
    (hx : x ∈ V) : frameValue ψ V t x.1 =
      WithLp.toLp 2 (ψ x (ConcreteCategory.hom (L.presheaf.germ V x hx) t)) := by
  unfold frameValue
  exact dite_eq_left (show x.1 ∈ ambientOpen S V from ⟨x, hx, rfl⟩)

private theorem frameValue_of_notMem
    (ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ))
    {V : Opens (puncturedLine S)} (t : ToType (L.presheaf.obj (op V))) {z : ℂ}
    (hz : z ∉ ambientOpen S V) : frameValue ψ V t z = 0 := by
  unfold frameValue
  exact dite_eq_right hz

private theorem frameValue_mem {A : Matrix (Fin r) (Fin r) RationalFunctions} (hA : PolesWithin S A)
    (hψ : ∀ x, SolvesAt ψ (evaluatedAt hA x.1) x)
    (V : Opens (puncturedLine S)) (t : ToType (L.presheaf.obj (op V))) :
    frameValue ψ V t ∈ solutionSections S A hA V := by
  refine ⟨fun z hz => frameValue_of_notMem ψ t hz, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ i
  obtain ⟨u, hu, hd⟩ := hψ x V hx t
  have hev : ∀ᶠ y : puncturedLine S in 𝓝 x, frameValue ψ V t y.1 = WithLp.toLp 2 (u y.1) := by
    filter_upwards [hu] with y hy
    obtain ⟨hyV, hyu⟩ := hy
    rw [frameValue_apply ψ t hyV, hyu]
  have hev' := eventually_nhds_val (p := fun w => frameValue ψ V t w = WithLp.toLp 2 (u w)) hev
  have h0 : frameValue ψ V t x.1 = WithLp.toLp 2 (u x.1) := hev'.self_of_nhds
  have hdi : HasDerivAt (fun w => u w i) ((evaluatedAt hA x.1).mulVec (u x.1) i) x.1 :=
    hasDerivAt_pi.1 hd i
  have hdf : HasDerivAt (fun w => frameValue ψ V t w i)
      ((evaluatedAt hA x.1).mulVec (u x.1) i) x.1 :=
    hdi.congr_of_eventuallyEq (hev'.mono fun w hw => by
      change frameValue ψ V t w i = u w i
      rw [hw])
  rw [h0]
  exact hdf.hasDerivWithinAt

private theorem restrict_apply {A : Matrix (Fin r) (Fin r) RationalFunctions}
    (hA : PolesWithin S A) {U V : Opens (puncturedLine S)} (h : V ≤ U)
    (v : solutionSections S A hA U) {z : ℂ} (hz : z ∈ ambientOpen S V) :
    (restrictSolution S A hA h v).1 z = v.1 z := by
  simp [restrictSolution, hz]

variable (S) in
/-- The solution presheaf, as a presheaf on the punctured line. -/
private abbrev solutions (A : Matrix (Fin r) (Fin r) RationalFunctions) (hA : PolesWithin S A) :
    TopCat.Presheaf (ModuleCat.{0} ℂ) (puncturedLine S) :=
  solutionPresheaf S A hA

/-- The map from `L` to the solutions of `A` given by the coordinates `ψ`. -/
private def frameHom {A : Matrix (Fin r) (Fin r) RationalFunctions} (hA : PolesWithin S A)
    (hψ : ∀ x, SolvesAt ψ (evaluatedAt hA x.1) x) :
    L.presheaf ⟶ solutions S A hA where
  app U := ModuleCat.ofHom
    { toFun := fun t => ⟨frameValue ψ U.unop t, frameValue_mem hA hψ U.unop t⟩
      map_add' := fun t t' => by
        apply Subtype.ext
        funext z
        by_cases hz : z ∈ ambientOpen S U.unop
        · obtain ⟨x, hx, rfl⟩ := hz
          change frameValue ψ U.unop (t + t') x.1 =
            frameValue ψ U.unop t x.1 + frameValue ψ U.unop t' x.1
          rw [frameValue_apply ψ _ hx, frameValue_apply ψ _ hx, frameValue_apply ψ _ hx, map_add,
            map_add]
          rfl
        · change frameValue ψ U.unop (t + t') z =
            frameValue ψ U.unop t z + frameValue ψ U.unop t' z
          rw [frameValue_of_notMem ψ _ hz, frameValue_of_notMem ψ _ hz,
            frameValue_of_notMem ψ _ hz, add_zero]
      map_smul' := fun c t => by
        apply Subtype.ext
        funext z
        by_cases hz : z ∈ ambientOpen S U.unop
        · obtain ⟨x, hx, rfl⟩ := hz
          change frameValue ψ U.unop (c • t) x.1 = c • frameValue ψ U.unop t x.1
          rw [frameValue_apply ψ _ hx, frameValue_apply ψ _ hx, map_smul, map_smul]
          rfl
        · change frameValue ψ U.unop (c • t) z = c • frameValue ψ U.unop t z
          rw [frameValue_of_notMem ψ _ hz, frameValue_of_notMem ψ _ hz, smul_zero] }
  naturality U W i := by
    ext t
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ ambientOpen S W.unop
    · obtain ⟨x, hx, rfl⟩ := hz
      change frameValue ψ W.unop (ConcreteCategory.hom (L.presheaf.map i) t) x.1 =
        (restrictSolution S A hA i.unop.le
          ⟨frameValue ψ U.unop t, frameValue_mem hA hψ U.unop t⟩).1 x.1
      rw [frameValue_apply ψ _ hx, restrict_apply hA i.unop.le _ ⟨x, hx, rfl⟩]
      change _ = frameValue ψ U.unop t x.1
      rw [frameValue_apply ψ t (i.unop.le hx)]
      have h1 := TopCat.Presheaf.germ_res_apply L.presheaf i.unop x hx t
      exact congrArg (fun g => WithLp.toLp 2 (ψ x g)) h1
    · change frameValue ψ W.unop (ConcreteCategory.hom (L.presheaf.map i) t) z =
        (restrictSolution S A hA i.unop.le
          ⟨frameValue ψ U.unop t, frameValue_mem hA hψ U.unop t⟩).1 z
      rw [frameValue_of_notMem ψ _ hz, (restrictSolution S A hA i.unop.le _).2.1 z hz]

/-! ### Its stalk maps -/

/-- The stalk maps of `frameHom` are injective when the coordinates are. -/
private theorem frameHom_stalk_injective {A : Matrix (Fin r) (Fin r) RationalFunctions}
    (hA : PolesWithin S A) (hψ : ∀ x, SolvesAt ψ (evaluatedAt hA x.1) x)
    (x : puncturedLine S) (hinj : Function.Injective (ψ x)) :
    Function.Injective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).map (frameHom hA hψ))) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  obtain ⟨V, hxV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq L.presheaf g
  have h1 : ConcreteCategory.hom ((solutions S A hA).germ V x hxV)
      (ConcreteCategory.hom ((frameHom hA hψ).app (op V)) t) =
        ConcreteCategory.hom ((solutions S A hA).germ V x hxV) 0 := by
    have h0 := (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV (frameHom hA hψ) t).symm
    exact (h0.trans hg).trans (map_zero _).symm
  obtain ⟨W, hxW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq _ x hxV hxV _ _ h1
  have h2 : (restrictSolution S A hA iU.le
      ⟨frameValue ψ V t, frameValue_mem hA hψ V t⟩).1 x.1 =
        (restrictSolution S A hA iV.le (0 : solutionSections S A hA V)).1 x.1 :=
    congrFun (congrArg Subtype.val hW) x.1
  rw [restrict_apply hA iU.le _ ⟨x, hxW, rfl⟩, map_zero] at h2
  have h3 : frameValue ψ V t x.1 = 0 := h2
  rw [frameValue_apply ψ t hxV] at h3
  have h4 : ψ x (ConcreteCategory.hom (L.presheaf.germ V x hxV) t) = 0 :=
    (WithLp.toLp_injective 2) (h3.trans (WithLp.toLp_zero 2).symm)
  exact hinj (h4.trans (map_zero _).symm)

open scoped Matrix.Norms.Operator in
/-- A solution of `u' = M u` that vanishes at a point vanishes near it, by Grönwall's inequality on
segments. -/
private theorem eventually_eq_zero_of_solution {u : ℂ → Fin r → ℂ}
    {M : ℂ → Matrix (Fin r) (Fin r) ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hu : ∀ z ∈ Metric.ball a ρ, HasDerivAt u (M z *ᵥ u z) z)
    (hM : ContinuousOn M (Metric.ball a ρ)) (h0 : u a = 0) : ∀ᶠ z in 𝓝 a, u z = 0 := by
  have hsub : Metric.closedBall a (ρ / 2) ⊆ Metric.ball a ρ :=
    Metric.closedBall_subset_ball (half_lt_self hρ)
  obtain ⟨K, hK⟩ := (isCompact_closedBall a (ρ / 2)).exists_bound_of_continuousOn (hM.mono hsub)
  filter_upwards [Metric.closedBall_mem_nhds a (half_pos hρ)] with z hz
  let γ : ℝ → ℂ := fun s => a + (s : ℂ) * (z - a)
  have hγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.closedBall a (ρ / 2) := fun s hs => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hz
  have hγd : ∀ s, HasDerivAt γ (z - a) s := fun s => by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (z - a)).const_add a
    have e : Complex.ofRealCLM 1 * (z - a) = z - a := by simp
    rw [e] at h
    exact h
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => u (γ s)) ((z - a) • (M (γ s) *ᵥ u (γ s))) s := fun s hs =>
    (hu _ (hsub (hγ s hs))).scomp s (hγd s)
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := (0 : ℝ)) (b := 1)
    (K := ‖z - a‖ * K) (f := fun s => u (γ s))
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (by simpa [γ] using h0)
    (fun s hs => by
      rw [norm_smul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (hK _ (hγ s ⟨hs.1, hs.2.le⟩)) (norm_nonneg _)))
    1 ⟨zero_le_one, le_rfl⟩
  simpa [γ] using h

private theorem continuousAt_evaluatedAt {A : Matrix (Fin r) (Fin r) RationalFunctions}
    (hA : PolesWithin S A) {z : ℂ} (hz : z ∉ S) : ContinuousAt (evaluatedAt hA) z :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
    (((A i j).analyticAt_eval_or_pole z).resolve_right fun h => hA z hz i j h.1).2.continuousAt

/-- The stalk maps of `frameHom` are surjective when the coordinates are. -/
private theorem frameHom_stalk_surjective {A : Matrix (Fin r) (Fin r) RationalFunctions}
    (hA : PolesWithin S A) (hψ : ∀ x, SolvesAt ψ (evaluatedAt hA x.1) x)
    (x : puncturedLine S) (hsurj : Function.Surjective (ψ x)) :
    Function.Surjective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).map (frameHom hA hψ))) := by
  intro g
  obtain ⟨V, hxV, v, rfl⟩ := TopCat.Presheaf.exists_germ_eq (solutions S A hA) g
  let v' : solutionSections S A hA V := v
  obtain ⟨g₀, hg₀⟩ := hsurj (WithLp.ofLp (v'.1 x.1))
  obtain ⟨W, hxW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq L.presheaf g₀
  let w : solutionSections S A hA W := ⟨frameValue ψ W t, frameValue_mem hA hψ W t⟩
  refine ⟨ConcreteCategory.hom (L.presheaf.germ W x hxW) t, ?_⟩
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW (frameHom hA hψ) t).trans ?_
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_ambientOpen S (V ⊓ W)) x.1
    ⟨x, ⟨hxV, hxW⟩, rfl⟩
  have hVm : ∀ z ∈ Metric.ball x.1 ρ, z ∈ ambientOpen S V := fun z hz =>
    ambientOpen_mono S inf_le_left (hball hz)
  have hWm : ∀ z ∈ Metric.ball x.1 ρ, z ∈ ambientOpen S W := fun z hz =>
    ambientOpen_mono S inf_le_right (hball hz)
  have hzero := eventually_eq_zero_of_solution (u := fun z i => w.1 z i - v'.1 z i)
    (M := evaluatedAt hA) hρ (fun z hz => hasDerivAt_pi.2 fun i => by
      have h1 := (w.2.2 z (hWm z hz) i).hasDerivAt ((isOpen_ambientOpen S W).mem_nhds (hWm z hz))
      have h2 := (v'.2.2 z (hVm z hz) i).hasDerivAt ((isOpen_ambientOpen S V).mem_nhds (hVm z hz))
      refine (h1.sub h2).congr_deriv ?_
      change _ = ((evaluatedAt hA z).mulVec ((w.1 z).ofLp - (v'.1 z).ofLp)) i
      rw [Matrix.mulVec_sub]
      rfl)
    (fun z hz => (continuousAt_evaluatedAt hA
      (notMem_of_mem_ambientOpen (hVm z hz))).continuousWithinAt) (by
      funext i
      have h1 : w.1 x.1 = WithLp.toLp 2 (WithLp.ofLp (v'.1 x.1)) := by
        change frameValue ψ W t x.1 = _
        rw [frameValue_apply ψ t hxW, hg₀]
      change w.1 x.1 i - v'.1 x.1 i = 0
      rw [h1]
      exact sub_self _)
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hzero
  let N : Opens (puncturedLine S) :=
    (V ⊓ W) ⊓ ⟨Subtype.val ⁻¹' O, hOo.preimage continuous_subtype_val⟩
  have hNV : N ≤ V := inf_le_left.trans inf_le_left
  have hNW : N ≤ W := inf_le_left.trans inf_le_right
  refine TopCat.Presheaf.germ_ext (solutions S A hA) N ⟨⟨hxV, hxW⟩, hxO⟩ (homOfLE hNW) (homOfLE hNV)
    ?_
  change restrictSolution S A hA hNW w = restrictSolution S A hA hNV v'
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ ambientOpen S N
  · rw [restrict_apply hA hNW w hz, restrict_apply hA hNV v' hz]
    obtain ⟨y, hy, rfl⟩ := hz
    ext i
    exact sub_eq_zero.1 (congrFun (hO y.1 hy.2) i)
  · rw [(restrictSolution S A hA hNW w).2.1 z hz, (restrictSolution S A hA hNV v').2.1 z hz]

/-- A sheaf whose sections solve `u' = A u` in bijective coordinates is the solution sheaf. -/
theorem nonempty_iso_of_frame {A : Matrix (Fin r) (Fin r) RationalFunctions}
    (hA : PolesWithin S A) (hψ : ∀ x, SolvesAt ψ (evaluatedAt hA x.1) x)
    (hbij : ∀ x, Function.Bijective (ψ x)) : Nonempty (solutionSheaf S A hA ≅ L) := by
  have hunit : IsIso (solutionUnit S A hA) := isIso_solutionUnit S hA
  let P : TopCat.Sheaf (ModuleCat.{0} ℂ) (puncturedLine S) :=
    ⟨solutionPresheaf S A hA, solutionPresheaf_isSheaf S hA⟩
  let e : P ≅ solutionSheaf S A hA :=
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (puncturedLine S))
      (ModuleCat.{0} ℂ)).preimageIso (asIso (solutionUnit S A hA))
  let Φ : L ⟶ P := ⟨frameHom hA hψ⟩
  have hst : ∀ x : puncturedLine S,
      IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).map Φ.1) := fun x =>
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨frameHom_stalk_injective hA hψ x (hbij x).1,
      frameHom_stalk_surjective hA hψ x (hbij x).2⟩
  have hΦ : IsIso Φ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso Φ
  exact ⟨((asIso Φ).trans e).symm⟩

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
