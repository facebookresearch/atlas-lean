/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.SmallCommutators
import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.HarmonicDimension
import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.HarmonicLimit
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Virtual characters from normalized harmonic functions

Normalized translations act isometrically in the supremum norm of the edge differences.
If the resulting virtually abelian image is finite, a nonzero harmonic function itself
provides a character on the kernel of the action.
-/

noncomputable section

namespace MathlibExt.GroupTheory.PolynomialGrowth

variable {G : Type} [Group G] {m : ℕ} (P : Group.Generators G (Fin m))

private theorem onto_int {A : Type} [CommGroup A] [Group.FG A] [Infinite A] :
    ∃ f : A →* Multiplicative ℤ, Function.Surjective f := by
  obtain ⟨ι, j, _, _, p, hp, e, ⟨E⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  rcases isEmpty_or_nonempty j with hj | hj
  · have := Finite.of_injective E E.injective
    exact (not_finite A).elim
  let i := Classical.choice hj
  let f : A →* Multiplicative ℤ :=
    { toFun := fun a => (E a).1 i
      map_one' := by simp
      map_mul' := by intros; simp }
  refine ⟨f, fun n => ⟨E.symm (fun _ => n, 1), ?_⟩⟩
  simp [f]

private theorem max_principle (u : harmonic P) (hu : (Set.range u.val).Finite) : u = 0 := by
  classical
  obtain ⟨y, hy, hm⟩ := hu.toFinset.exists_max_image id
    ⟨u.val 1, hu.mem_toFinset.mpr ⟨1, rfl⟩⟩
  obtain ⟨g, rfl⟩ := hu.mem_toFinset.mp hy
  have hmax (x : G) : u.val x ≤ u.val g := hm _ (hu.mem_toFinset.mpr ⟨x, rfl⟩)
  have path (l : List (Fin m × Bool)) (x : G) (hx : u.val x = u.val g) :
      u.val (x * P.wordProd l) = u.val g := by
    induction l generalizing x with
    | nil => simpa
    | cons a l ih =>
      obtain ⟨i, b⟩ := a
      have hs : ∀ s ∈ ball P 1, u.val (x * s) - u.val x ≤ 0 :=
        fun s _ => sub_nonpos.mpr ((hmax _).trans_eq hx.symm)
      have he := (Finset.sum_eq_zero_iff_of_nonpos hs).mp (u.property.2.1 x)
      rw [P.wordProd_cons, ← mul_assoc]
      exact ih _ ((sub_eq_zero.mp (he _ (letter_mem P i b))).trans hx)
  have const (z : G) : u.val z = u.val g := by
    obtain ⟨l, hl⟩ := P.wordProd_surjective (g⁻¹ * z)
    simpa [hl] using path l g rfl
  ext x
  exact (const x).trans ((const 1).symm.trans u.property.1)

private theorem kernel_character (K : Subgroup G) [K.FiniteIndex] [Group.FG G]
    (u : harmonic P) (hu : u ≠ 0) (hk : ∀ g ∈ K, ∀ x, u.val (g * x) = u.val g + u.val x) :
    ∃ f : K →* Multiplicative ℤ, Function.Surjective f := by
  let f : K →* Multiplicative ℝ :=
    { toFun := fun g => Multiplicative.ofAdd (u.val g)
      map_one' := congrArg Multiplicative.ofAdd u.property.1
      map_mul' := fun g h => congrArg Multiplicative.ofAdd (hk _ g.property h) }
  have := Group.fg_of_surjective f.rangeRestrict_surjective
  rcases finite_or_infinite f.range with hfin | hinf
  · let v (p : f.range × (G ⧸ K)) := p.1.val.toAdd + u.val p.2.out⁻¹
    apply (hu (max_principle P u ((Set.finite_range v).subset ?_))).elim
    rintro _ ⟨x, rfl⟩
    let q : G ⧸ K := ↑(x⁻¹ : G)
    have hx : x * q.out ∈ K := by
      simpa using (QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm : (x⁻¹)⁻¹ * q.out ∈ K)
    refine ⟨(f.rangeRestrict ⟨_, hx⟩, q), ?_⟩
    change u.val (x * q.out) + u.val q.out⁻¹ = u.val x
    rw [← hk _ hx, mul_inv_cancel_right]
  obtain ⟨g, hg⟩ := onto_int (A := f.range)
  exact ⟨g.comp f.rangeRestrict, hg.comp f.rangeRestrict_surjective⟩

private theorem character_of_representation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : G →* (V →L[ℝ] V)) (hi : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hp : P.HasPolynomialGrowth) (u : harmonic P) (hu : u ≠ 0)
    (hk : ∀ g, ρ g = 1 → ∀ x, u.val (g * x) = u.val g + u.val x) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f := by
  have := P.fg
  obtain ⟨H, hH, hc⟩ := virtually_commute ρ hi P hp
  let ψ := ρ.toHomUnits.comp H.subtype
  have := Group.fg_of_surjective ψ.rangeRestrict_surjective
  rcases finite_or_infinite ψ.range with hfin | hinf
  · let K := ψ.ker.map H.subtype
    have hK : K.FiniteIndex := by
      constructor
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero (Subgroup.finiteIndex_ker ψ).index_ne_zero hH.index_ne_zero
    refine ⟨K, hK, kernel_character P K u hu ?_⟩
    intro g hg
    obtain ⟨x, hx, rfl⟩ := hg
    exact hk _ (congrArg Units.val (MonoidHom.mem_ker.mp hx))
  have hcomm (x y : ψ.range) : x * y = y * x := by
    obtain ⟨a, rfl⟩ := ψ.rangeRestrict_surjective x
    obtain ⟨b, rfl⟩ := ψ.rangeRestrict_surjective y
    exact Subtype.ext (Units.ext (hc a b).eq)
  let _ : CommGroup ψ.range := { (inferInstance : Group ψ.range) with mul_comm := hcomm }
  obtain ⟨f, hf⟩ := onto_int (A := ψ.range)
  exact ⟨H, hH, f.comp ψ.rangeRestrict, hf.comp ψ.rangeRestrict_surjective⟩

private def translate (g : G) : harmonic P →ₗ[ℝ] harmonic P where
  toFun u := ⟨fun x => u.val (g⁻¹ * x) - u.val g⁻¹, by
    obtain ⟨M, hM, hm⟩ := u.property.2.2
    refine ⟨by simp, fun x => ?_, M, hM, fun x s hs => ?_⟩
    · simpa only [laplace, sub_sub_sub_cancel_right, mul_assoc] using u.property.2.1 (g⁻¹ * x)
    · simpa only [sub_sub_sub_cancel_right, mul_assoc] using hm (g⁻¹ * x) s hs⟩
  map_add' := by intros; ext; simp only [Submodule.coe_add, Pi.add_apply, add_sub_add_comm]
  map_smul' := by intros; ext; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul, mul_sub, RingHom.id_apply]

section

variable [TopologicalSpace G] [DiscreteTopology G]

private def gradient : harmonic P →ₗ[ℝ] BoundedContinuousFunction (G × (ball P 1)) ℝ where
  toFun u := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : G × (ball P 1) => u.val (p.1 * p.2.val) - u.val p.1) continuous_of_discreteTopology
    u.property.2.2.choose (fun p => by
      rw [Real.norm_eq_abs]
      exact u.property.2.2.choose_spec.2 _ _ p.2.property)
  map_add' := by
    intro u v
    ext p
    exact add_sub_add_comm _ _ _ _
  map_smul' := by
    intro c u
    ext p
    exact (mul_sub c _ _).symm

private lemma gradient_injective : Function.Injective (gradient P) := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro u hu
  have h x s (hs : s ∈ ball P 1) : |u.val (x * s) - u.val x| ≤ 0 := by
    have h : u.val (x * s) - u.val x = 0 :=
      congrArg (fun f : BoundedContinuousFunction (G × (ball P 1)) ℝ => f (x, ⟨s, hs⟩)) hu
    simp [h]
  ext x
  have hx := along_word P u.val h 1 x
  simpa [u.property.1] using hx

private theorem translate_norm (g : G) (u : harmonic P) :
    ‖gradient P (translate P g u)‖ ≤ ‖gradient P u‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro p
    have he : gradient P (translate P g u) p = gradient P u (g⁻¹ * p.1, p.2) := by
      change (u.val (g⁻¹ * (p.1 * p.2.val)) - u.val g⁻¹) -
        (u.val (g⁻¹ * p.1) - u.val g⁻¹) = u.val (g⁻¹ * p.1 * p.2.val) - u.val (g⁻¹ * p.1)
      rw [sub_sub_sub_cancel_right, mul_assoc]
    rw [he]
    exact BoundedContinuousFunction.norm_coe_le_norm _ _

end

private theorem character_of_induced {W V : Type} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : W →ₗ[ℝ] V) (hd : Function.Injective D) (T : G →* (W →ₗ[ℝ] W))
    (ht : ∀ g w, ‖D (T g w)‖ ≤ ‖D w‖) (hp : P.HasPolynomialGrowth)
    (u : harmonic P) (hu : u ≠ 0)
    (hk : ∀ g, T g = 1 → ∀ x, u.val (g * x) = u.val g + u.val x) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f := by
  let _ := NormedAddCommGroup.induced W V D hd
  let _ := NormedSpace.induced ℝ W V D
  let ρ : G →* (W →L[ℝ] W) :=
    { toFun := fun g => LinearMap.toContinuousLinearMap (T g)
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro g h; rw [map_mul]; rfl }
  have hi (g : G) (w : W) : ‖ρ g w‖ = ‖w‖ := by
    apply le_antisymm (ht _ _)
    have h := ht g⁻¹ (T g w)
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
    exact h
  refine character_of_representation P ρ hi hp u hu (fun g hg => hk g ?_)
  exact LinearMap.toContinuousLinearMap.injective hg

/-- An infinite finitely generated group of polynomial growth has a finite-index subgroup
surjecting onto the infinite cyclic group. -/
public theorem virtual_character [Infinite G] (hp : P.HasPolynomialGrowth) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have := harmonic_finite P hp
  let ρ : G →* (harmonic P →ₗ[ℝ] harmonic P) :=
    { toFun := translate P
      map_one' := by
        ext u x
        change u.val (1⁻¹ * x) - u.val 1⁻¹ = u.val x
        simp [u.property.1]
      map_mul' := by
        intro a b
        ext u x
        change u.val ((a * b)⁻¹ * x) - u.val (a * b)⁻¹ =
          (u.val (b⁻¹ * (a⁻¹ * x)) - u.val b⁻¹) - (u.val (b⁻¹ * a⁻¹) - u.val b⁻¹)
        rw [mul_inv_rev, mul_assoc, sub_sub_sub_cancel_right] }
  have := harmonic_nontrivial P hp
  obtain ⟨u, hu⟩ := exists_ne (0 : harmonic P)
  apply character_of_induced P (gradient P) (gradient_injective P) ρ (translate_norm P) hp u hu
  intro g hg x
  have h : (ρ g u).val (g * x) = u.val (g * x) := by rw [hg]; rfl
  have h' : (ρ g u).val g = u.val g := by rw [hg]; rfl
  change u.val (g⁻¹ * (g * x)) - u.val g⁻¹ = _ at h
  change u.val (g⁻¹ * g) - u.val g⁻¹ = _ at h'
  rw [inv_mul_cancel_left] at h
  rw [inv_mul_cancel, u.property.1] at h'
  rw [← h, ← h', zero_sub, sub_eq_neg_add]

end MathlibExt.GroupTheory.PolynomialGrowth
