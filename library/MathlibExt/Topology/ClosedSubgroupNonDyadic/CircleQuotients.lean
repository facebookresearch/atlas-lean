/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ClosedSubgroupNonDyadic.LargeFamily
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import MathlibExt.LinearAlgebra.Eigenspace.SimultaneousDiagonalization
import MathlibExt.Topology.Algebra.PeterWeyl

/-!
# Circle interpolation for compact abelian groups

Peter–Weyl gives separating matrix representations. Simultaneous diagonalization gives
separating characters, and the classification of closed subgroups of the line controls the
proper closed subgroups of the circle.
-/

open Cardinal Set TopologicalSpace Matrix
open scoped Real

namespace ClosedSubgroupNonDyadic

private lemma circle_subgroup (D : Subgroup Circle) (hc : IsClosed (D : Set Circle))
    (hne : D ≠ ⊤) : (D : Set Circle).Finite ∧
      ∃ n : ℤ, D = Subgroup.zpowers (Circle.exp (2 * π / n)) := by
  let K := (Subgroup.toAddSubgroup D).comap Circle.expHom
  have hK : IsClosed (K : Set ℝ) := hc.preimage Circle.exp.continuous
  have hnd : ¬ Dense (K : Set ℝ) := by
    intro hd
    apply hne
    apply top_unique
    intro z _
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    change x ∈ K
    rw [← SetLike.mem_coe, ← hK.closure_eq, hd.closure_eq]
    exact mem_univ _
  obtain ⟨r, hr⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq K).mp
    ((AddSubgroup.dense_or_isCyclic K).resolve_left hnd)
  have hperiod : 2 * π ∈ K := by
    change Circle.exp (2 * π) ∈ D
    rw [Circle.exp_two_pi]
    exact D.one_mem
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hr.symm ▸ hperiod :
    2 * π ∈ AddSubgroup.zmultiples r)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hn
    exact (by positivity : (0 : ℝ) < 2 * π).ne hn
  have hpow : Circle.exp r ^ n = 1 := by rw [← Circle.exp_zsmul, hn, Circle.exp_two_pi]
  have he : D = Subgroup.zpowers (Circle.exp r) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨x, rfl⟩ := Circle.exp_surjective z
      have hx : x ∈ K := hz
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hr.symm ▸ hx :
        x ∈ AddSubgroup.zmultiples r)
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, (Circle.exp_zsmul _ _).symm⟩
    · apply Subgroup.zpowers_le.mpr
      change r ∈ K
      rw [← hr]
      exact AddSubgroup.mem_zmultiples _
  constructor
  · rw [he]
    exact finite_coe_iff.mp (isOfFinOrder_iff_zpow_eq_one.mpr ⟨n, hn0, hpow⟩).finite_zpowers
  · have heq : r = 2 * π / n := by
      rw [eq_div_iff (by exact_mod_cast hn0), mul_comm]
      simpa only [zsmul_eq_mul] using hn
    exact ⟨n, heq ▸ he⟩

private lemma diagonalizable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hu : M ∈ unitaryGroup (Fin n) ℂ) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ (Fin n → ℂ))) ℂ (Fin n → ℂ),
      (LinearMap.toMatrix b b (toLin' M)).IsDiag := by
  rw [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨P, hp, d, hd⟩ := exists_unitary_diagonal_of_isStarNormal (isStarNormal_of_mem_unitary hu)
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinearMap (toLin' P) (toLin' (star P))
    (by rw [← toLin'_mul, mem_unitaryGroup_iff.mp hp, toLin'_one])
    (by rw [← toLin'_mul, mem_unitaryGroup_iff'.mp hp, toLin'_one])
  let b := Pi.basisFun ℂ (Fin n)
  refine ⟨b.map e, ?_⟩
  have he : LinearMap.toMatrix (b.map e) (b.map e) (toLin' M) = diagonal d := by
    calc
      _ = LinearMap.toMatrix b b (toLin' (star P) ∘ₗ toLin' M ∘ₗ toLin' P) := by
        ext i j
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_repr,
          Module.Basis.map_apply]
        rfl
      _ = diagonal d := by
        rw [← toLin'_mul, ← toLin'_mul, ← Matrix.mul_assoc, hd]
        rw [show b = Pi.basisFun ℂ (Fin n) from rfl, LinearMap.toMatrix_eq_toMatrix',
          LinearMap.toMatrix'_toLin']
  rw [he]
  exact isDiag_diagonal _

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]

private lemma norm_character (f : G → ℂ) (hf : Continuous f) (ho : f 1 = 1)
    (hm : ∀ x y, f (x * y) = f x * f y) (x : G) : ‖f x‖ = 1 := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨1, mem_univ _⟩ hf.norm.continuousOn
  have hpos : 0 < ‖f y‖ := lt_of_lt_of_le (by simp [ho] : 0 < ‖f 1‖) (hy (mem_univ _))
  have hle (g : G) : ‖f g‖ ≤ 1 := by
    apply (mul_le_iff_le_one_left hpos).mp
    rw [← norm_mul, ← hm]
    exact hy (mem_univ _)
  apply le_antisymm (hle x)
  calc
    1 = ‖f x‖ * ‖f x⁻¹‖ := by rw [← norm_mul, ← hm, mul_inv_cancel, ho, norm_one]
    _ ≤ ‖f x‖ := mul_le_of_le_one_right (norm_nonneg _) (hle _)

variable [IsTopologicalGroup G] [T2Space G]

private lemma character_separates (hcomm : ∀ a b : G, a * b = b * a) (x : G) (hx : x ≠ 1) :
    ∃ f : G →ₜ* Circle, f x ≠ 1 := by
  obtain ⟨n, -, ρ, hc, ho, hm, hu, hne⟩ :=
    MathlibExt.Topology.Algebra.PeterWeylWanted.peter_weyl_point_separation hx
  let T (g : G) := toLin' (ρ g)
  have ht (g h : G) : Commute (T g) (T h) := by
    change toLin' (ρ g) ∘ₗ toLin' (ρ h) = toLin' (ρ h) ∘ₗ toLin' (ρ g)
    rw [← toLin'_mul, ← toLin'_mul, ← hm, ← hm, hcomm]
  obtain ⟨b, hb⟩ := (Module.End.exists_basis_forall_isDiag_toMatrix_iff_forall_commute T
    (fun g => diagonalizable _ (hu g))).mpr ht
  let A (g : G) := LinearMap.toMatrix b b (T g)
  have he (g : G) : diagonal (A g).diag = A g := (hb g).diagonal_diag
  have hdiag : (A x).diag ≠ (A 1).diag := by
    intro h
    apply hne
    apply toLin'.injective
    apply (LinearMap.toMatrix b b).injective
    exact (he x).symm.trans ((congrArg diagonal h).trans (he 1))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hdiag
  let f (g : G) := (A g).diag i
  have hf : Continuous f := by
    simp only [f, A, T, diag_apply, LinearMap.toMatrix_apply, toLin'_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp
      (hc.matrix_mulVec (continuous_const (y := b i)))
  have hf1 : f 1 = 1 := by
    have hT1 : T 1 = 1 := by unfold T; rw [ho, toLin'_one]; rfl
    simp [f, A, hT1, LinearMap.toMatrix_one]
  have hmul (g h : G) : f (g * h) = f g * f h := by
    have hmul' : A (g * h) = A g * A h := by
      simp only [A, T, hm, toLin'_mul]
      exact LinearMap.toMatrix_comp b b b _ _
    have he' : A (g * h) = diagonal (fun j => (A g).diag j * (A h).diag j) := by
      rw [hmul', ← diagonal_mul_diagonal, he, he]
    simp only [f, he', diag_diagonal]
  have hfmem (g : G) : f g ∈ Submonoid.unitSphere ℂ := by
    change f g ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_character f hf hf1 hmul g
  let χ : G →ₜ* Circle :=
    { toFun := fun g => ⟨f g, hfmem g⟩
      map_one' := Circle.ext hf1
      map_mul' := fun g h => Circle.ext (hmul g h)
      continuous_toFun := hf.subtype_mk hfmem }
  exact ⟨χ, fun h => hi ((congrArg Subtype.val h : f x = 1).trans hf1.symm)⟩

/-- **Circle interpolation.** If a compact Hausdorff abelian group has weight greater than
an infinite cardinal `c`, it has continuous characters indexed by any well-ordered set of
size at most `c` whose joint image contains the full power of a nontrivial circle subgroup. -/
public theorem circle_interpolation {I : Type} [LinearOrder I] [WellFoundedLT I] {c : Cardinal.{0}}
    (hc : ℵ₀ ≤ c) (hi : #I ≤ c) (hw : ∀ B : Set (Set G), IsTopologicalBasis B → c < #B)
    (hcomm : ∀ a b : G, a * b = b * a) :
    ∃ D : Subgroup Circle, Nontrivial D ∧
      ∃ χ : I → G →ₜ* Circle, ∀ d : I → D, ∃ x, ∀ i, χ i x = (d i).val := by
  have hcnt : {D : Subgroup Circle | IsClosed (D : Set Circle) ∧ D ≠ ⊤}.Countable := by
    refine Set.Countable.mono ?_ (countable_range fun n : ℤ =>
      Subgroup.zpowers (Circle.exp (2 * π / n)))
    intro D hD
    obtain ⟨n, hn⟩ := (circle_subgroup D hD.1 hD.2).2
    exact ⟨n, hn.symm⟩
  obtain ⟨_, h⟩ := exists_interpolating_family (fun _ => Circle) hc hi hw
    (fun x hx => ⟨0, character_separates hcomm x hx⟩) (fun _ => hcnt)
    (fun _ D hD hne => (circle_subgroup D hD hne).1)
  exact h

end ClosedSubgroupNonDyadic
