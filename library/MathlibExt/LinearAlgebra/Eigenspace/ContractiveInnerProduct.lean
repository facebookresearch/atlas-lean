/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Algebra.DirectSum.Decomposition
import MathlibExt.Analysis.Normed.Operator.PowerBoundedEigenvectorRange

/-!
# When a complex endomorphism is contractive for some inner product

The stable part may contain nilpotent Jordan terms. An inner product can make these terms small,
but it cannot make a nontrivial Jordan chain at a boundary eigenvalue contractive.

## Main results

* `Module.End.exists_contractive_inner_iff`: a spectral criterion for the existence of the metric.
-/

public section

open Module WithLp

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private abbrev ContractiveInner (T : End ℂ V) :=
  ∃ G : InnerProductSpace.Core ℂ V, ∀ x, (G.inner (T x) (T x)).re ≤ (G.inner x x).re

@[instance_reducible]
private def pullInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : V →ₗ[ℂ] H) (he : Function.Injective e) : InnerProductSpace.Core ℂ V where
  inner x y := inner ℂ (e x) (e y)
  conj_inner_symm := fun _ _ ↦ inner_conj_symm ..
  re_inner_nonneg := fun _ ↦ inner_self_nonneg
  add_left := by simp [inner_add_left]
  smul_left := by simp [inner_smul_left]
  definite x hx := he (by simpa using (inner_self_eq_zero.mp hx : e x = 0))

private theorem contractive_of_embedding {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : End ℂ V) (e : V →ₗ[ℂ] H) (he : Function.Injective e)
    (h : ∀ x, ‖e (T x)‖ ≤ ‖e x‖) : ContractiveInner T := by
  refine ⟨pullInner e he, fun x ↦ ?_⟩
  change RCLike.re (inner ℂ (e (T x)) (e (T x))) ≤ RCLike.re (inner ℂ (e x) (e x))
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2

private noncomputable def coord (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
  (finBasis ℂ V).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm

private theorem primary_contractive [FiniteDimensional ℂ V] (S : End ℂ V) (a : ℂ) (ha : ‖a‖ < 1)
    (hn : IsNilpotent (S - a • 1)) : ContractiveInner S := by
  let r : ℝ := 1 - ‖a‖
  have hr : 0 < r := sub_pos.mpr ha
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let B : End ℂ V := (r : ℂ)⁻¹ • (S - a • 1)
  obtain ⟨k, hk⟩ := hn
  have hBk : B ^ k = 0 := by simp [B, smul_pow, hk]
  -- Recording the iterates of the rescaled nilpotent part turns its action into a shift.
  let H := EuclideanSpace ℂ (Fin (finrank ℂ V))
  let e : V →ₗ[ℂ] PiLp 2 (fun _ : Fin (k + 1) ↦ H) :=
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp <|
      LinearMap.pi fun j ↦ (coord V).toLinearMap.comp (B ^ (j : ℕ))
  have he (x : V) (j : Fin (k + 1)) : (e x) j = coord V ((B ^ (j : ℕ)) x) := rfl
  have hinj : Function.Injective e := by
    intro x y h
    apply (coord V).injective
    have h₀ := congrArg (fun z : PiLp 2 (fun _ : Fin (k + 1) ↦ H) ↦ z 0) h
    simpa only [he, Fin.val_zero, pow_zero, one_apply_eq_self] using h₀
  have hshift (x : V) : ‖e (B x)‖ ≤ ‖e x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2, he, ← mul_apply_eq_comp, ← pow_succ]
    rw [Fin.sum_univ_castSucc (fun j : Fin (k + 1) ↦ ‖coord V ((B ^ ((j : ℕ) + 1)) x)‖ ^ 2),
      Fin.sum_univ_succ (fun j : Fin (k + 1) ↦ ‖coord V ((B ^ (j : ℕ)) x)‖ ^ 2)]
    simp [pow_succ B k, hBk, add_comm]
  apply contractive_of_embedding S e hinj
  intro x
  have hS : S x = a • x + (r : ℂ) • B x := by
    change S x = a • x + (r : ℂ) • (r : ℂ)⁻¹ • (S x - a • x)
    rw [smul_inv_smul₀ hr']; abel
  rw [hS, map_add, map_smul, map_smul]
  calc
    _ ≤ ‖a • e x‖ + ‖(r : ℂ) • e (B x)‖ := norm_add_le ..
    _ ≤ ‖a‖ * ‖e x‖ + r * ‖e x‖ := by
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      gcongr
      exact hshift x
    _ = ‖e x‖ := by dsimp [r]; ring

private theorem necessary (T : End ℂ V) (h : ContractiveInner T) :
    (∀ a, T.HasEigenvalue a → ‖a‖ ≤ 1) ∧
      ∀ a : ℂ, ‖a‖ = 1 → T.maxGenEigenspace a = T.eigenspace a := by
  obtain ⟨G, hG⟩ := h
  let : NormedAddCommGroup V := G.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore G.toCore
  have hnorm (x : V) : ‖T x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact hG x
  constructor
  · intro a ha
    obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
    have h := hnorm x
    rw [hx.apply_eq_smul, norm_smul] at h
    exact (le_of_mul_le_mul_right (by simpa using h : ‖a‖ * ‖x‖ ≤ 1 * ‖x‖) (norm_pos_iff.mpr hx.2))
  · intro a ha
    apply le_antisymm _ ((T.genEigenspace a).monotone (show (1 : ℕ∞) ≤ ⊤ from le_top))
    have hb (y : V) : ∃ C : ℝ, ∀ n : ℕ, ‖T^[n] y‖ ≤ C := by
      refine ⟨‖y‖, fun n ↦ ?_⟩
      induction n with
      | zero => exact le_rfl
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hnorm _).trans ih
    intro x hx
    obtain ⟨n, hn⟩ := (T.mem_maxGenEigenspace a x).mp hx
    clear hx
    induction n generalizing x with
    | zero =>
      have hx : x = 0 := by simpa using hn
      simp [hx]
    | succ n ih =>
      let y := (T - a • 1) x
      have hy : y ∈ T.eigenspace a := ih (by simpa only [pow_succ, mul_apply_eq_comp, y] using hn)
      have hz := T.eq_zero_of_mem_range_sub_smul_of_bounded_orbits hb a ha y
        (mem_eigenspace_iff.mp hy) ⟨x, rfl⟩
      exact mem_eigenspace_iff.mpr (sub_eq_zero.mp hz)

private theorem glue_primary {ι : Type*} [Finite ι] [DecidableEq ι] (U : ι → Submodule ℂ V)
    (hdir : DirectSum.IsInternal U) (T : End ℂ V) (hU : ∀ i, Set.MapsTo T (U i) (U i))
    (hc : ∀ i, ContractiveInner (T.restrict (hU i))) : ContractiveInner T := by
  classical
  let _ := Fintype.ofFinite ι
  choose G hG using hc
  let _ (i : ι) : NormedAddCommGroup (U i) := (G i).toNormedAddCommGroup
  let _ (i : ι) : InnerProductSpace ℂ (U i) := InnerProductSpace.ofCore (G i).toCore
  let _ := hdir.chooseDecomposition U
  let d := (DirectSum.decomposeLinearEquiv U).trans
    (DirectSum.linearEquivFunOnFintype ℂ ι (fun i ↦ ↥(U i)))
  let e := d.trans (WithLp.linearEquiv 2 ℂ _).symm
  have hd (i : ι) (x : U i) : d (x : V) = Pi.single i x := by
    simp [d, DirectSum.decomposeLinearEquiv_apply_coe]
  -- In these coordinates T acts on each component by its own restriction.
  have hinter (i : ι) (x : V) : d (T x) i = T.restrict (hU i) (d x i) := by
    let f := (LinearMap.proj i).comp d.toLinearMap
    suffices h : f.comp T = (T.restrict (hU i)).comp f from LinearMap.congr_fun h x
    apply DirectSum.decompose_lhom_ext U
    intro j
    apply LinearMap.ext
    intro y
    change d ((T.restrict (hU j) y : U j) : V) i = T.restrict (hU i) (d (y : V) i)
    rw [hd, hd]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  apply contractive_of_embedding T e.toLinearMap e.injective
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  change ‖d (T x) i‖ ^ 2 ≤ ‖d x i‖ ^ 2
  rw [hinter]
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact hG i (d x i)

/-- **Spectral criterion for contractivity in a suitable inner product.** An endomorphism of a
finite-dimensional complex vector space is norm-nonincreasing for some positive definite Hermitian
inner product if and only if every eigenvalue has modulus at most one and the generalized
eigenspace of each scalar of modulus one equals its ordinary eigenspace.

Source: N. Gillis, M. Karow and P. Sharma, “Approximating the nearest stable discrete-time system,”
*Linear Algebra and its Applications* **573** (2019), 37–53,
[DOI](https://doi.org/10.1016/j.laa.2019.03.014); read in
[arXiv:1802.08033v3](https://arxiv.org/pdf/1802.08033v3), §1, p. 1 (spectral definition),
§2, Theorem 1, p. 3 and Remark 3, p. 4 (complex similarity to a contraction). The formulation
by an inner product on an abstract vector space, including dimension zero, is derived here. -/
theorem exists_contractive_inner_iff [FiniteDimensional ℂ V] (T : End ℂ V) :
    (∃ G : InnerProductSpace.Core ℂ V, ∀ x, (G.inner (T x) (T x)).re ≤ (G.inner x x).re) ↔
      (∀ a, T.HasEigenvalue a → ‖a‖ ≤ 1) ∧
      ∀ a : ℂ, ‖a‖ = 1 → T.maxGenEigenspace a = T.eigenspace a := by
  classical
  refine ⟨necessary T, ?_⟩
  rintro ⟨hdisc, hboundary⟩
  let U (i : T.Eigenvalues) := T.maxGenEigenspace (i : ℂ)
  let _ := Fintype.ofFinite T.Eigenvalues
  have ht : iSup U = ⊤ := by
    apply top_unique
    rw [← T.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun a ↦ ?_
    by_cases ha : T.HasEigenvalue a
    · exact le_iSup U ⟨a, ha⟩
    · have hb : T.maxGenEigenspace a = ⊥ := by
        by_contra h
        exact ha ((show T.HasUnifEigenvalue a ⊤ from h).lt zero_lt_one)
      simp [hb]
  have hdir := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (T.independent_maxGenEigenspace.comp Subtype.val_injective) ht
  have hU (i : T.Eigenvalues) : Set.MapsTo T (U i) (U i) :=
    mapsTo_maxGenEigenspace_of_comm (Commute.refl T) i
  apply glue_primary U hdir T hU
  intro i
  let S : End ℂ (U i) := T.restrict (hU i)
  rcases (hdisc i i.property).lt_or_eq with hlt | heq
  · apply primary_contractive S (i : ℂ) hlt
    convert T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (i : ℂ) using 1
    exact LinearMap.ext fun x ↦ Subtype.ext rfl
  · apply contractive_of_embedding S (coord (U i)).toLinearMap (coord (U i)).injective
    intro x
    have hx : (x : V) ∈ T.eigenspace (i : ℂ) := hboundary i heq ▸ x.property
    have hS : S x = (i : ℂ) • x := Subtype.ext (mem_eigenspace_iff.mp hx)
    simp [hS, norm_smul, heq]

end Module.End
