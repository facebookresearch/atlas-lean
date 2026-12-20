/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Schur
import MathlibExt.LinearAlgebra.Matrix.OrthogonalCompact
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lyapunov inertia of a complex matrix

A strict Lyapunov inequality relates the half-plane root counts of an arbitrary complex matrix
to the ordinary inertia of its Hermitian certificate. Multiplicity is retained on both sides.

## Main results

* `Matrix.lyapunov_inertia`: the positive and negative indices of the certificate count the roots
  in the open right and left half-planes; neither matrix has a boundary eigenvalue.
-/

public section

namespace Matrix

open Set Filter Topology Polynomial
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem schur_roots [LinearOrder n] (M : Matrix n n ℂ) (U : unitaryGroup n ℂ)
    (T : Matrix n n ℂ) (he : T = star (U : Matrix n n ℂ) * (M * U)) (ht : T.IsUpperTriangular) :
    M.charpoly.roots = Finset.univ.val.map (fun i ↦ T i i) := by
  have hc : T.charpoly = M.charpoly := by
    have hUU : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
    rw [he, charpoly_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [← hc, charpoly_of_isUpperTriangular T ht]
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i ↦ T i i))

-- Along an axis-free path, work on the compact space of pairs (parameter, Schur basis).
-- Upstairs the diagonal entries are continuous and their sign counts are locally constant.
-- The count depends only on the parameter, so it descends through the compact quotient map.
private theorem count_along_path [LinearOrder n] (B : unitInterval → Matrix n n ℂ)
    (hb : Continuous B) (g : ℂ → ℝ) (hg : Continuous g)
    (hn : ∀ t z, z ∈ (B t).charpoly.roots → g z ≠ 0) :
    (B 0).charpoly.roots.countP (fun z ↦ 0 < g z) =
      (B 1).charpoly.roots.countP (fun z ↦ 0 < g z) := by
  classical
  let T (w : unitInterval × unitaryGroup n ℂ) :=
    star (w.2 : Matrix n n ℂ) * (B w.1 * (w.2 : Matrix n n ℂ))
  have hu : Continuous (fun w : unitInterval × unitaryGroup n ℂ ↦ (w.2 : Matrix n n ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hT : Continuous T := hu.star.mul ((hb.comp continuous_fst).mul hu)
  let S := {w : unitInterval × unitaryGroup n ℂ | (T w).IsUpperTriangular}
  have hclosed : IsClosed S := by
    have he : S = ⋂ i : n, ⋂ j : n, ⋂ (_h : j < i), {w | T w i j = 0} := by
      ext w; simp [S, IsUpperTriangular, BlockTriangular]
    rw [he]; exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hT.matrix_elem i j) continuous_const
  let _ := isCompact_iff_compactSpace.mp hclosed.isCompact
  let π (v : S) := v.val.1
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  have honto : Function.Surjective π := by
    intro t
    obtain ⟨U, F, hF, he⟩ := exists_unitaryGroup_isUpperTriangular (B t)
    have hrewrite : T (t, U) = F := by
      change star (U : Matrix n n ℂ) * (B t * U) = F
      have hUU : star (U : Matrix n n ℂ) * U = 1 := Unitary.coe_star_mul_self U
      rw [he, Matrix.mul_assoc ((U : Matrix n n ℂ) * F) _ _, hUU, Matrix.mul_one,
        ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    exact ⟨⟨(t, U), by change (T (t, U)).IsUpperTriangular; rwa [hrewrite]⟩, rfl⟩
  let c (t : unitInterval) := (B t).charpoly.roots.countP (fun z ↦ 0 < g z)
  have roots (v : S) : (B (π v)).charpoly.roots = Finset.univ.val.map (fun i ↦ T v.val i i) :=
    schur_roots _ v.val.2 _ rfl v.property
  have hc : Continuous c := by
    apply (hπ.isClosedMap.isQuotientMap hπ honto).continuous_iff.mpr
    have he : c ∘ π = fun v : S ↦ ∑ i : n, if 0 < g (T v.val i i) then 1 else 0 := by
      funext v
      change (B (π v)).charpoly.roots.countP _ = _
      rw [roots, Multiset.countP_map]
      exact Finset.card_filter _ _
    rw [he]; apply continuous_finsetSum; intro i _
    let f (v : S) := g (T v.val i i)
    have hf : Continuous f := hg.comp ((hT.matrix_elem i i).comp continuous_subtype_val)
    apply continuous_iff_continuousAt.mpr; intro v
    have hne : f v ≠ 0 := hn _ _ (by rw [roots v]; exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)
    rcases lt_or_gt_of_ne hne with h | h
    · apply (continuousAt_const (y := (0 : ℕ))).congr_of_eventuallyEq
      filter_upwards [hf.continuousAt.eventually_lt continuousAt_const h] with w hw
      exact ite_eq_right (not_lt.mpr hw.le)
    · apply (continuousAt_const (y := (1 : ℕ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_const.eventually_lt hf.continuousAt h] with w hw
      exact ite_eq_left hw
  exact hc.isConst_of_preconnectedSpace 0 1

omit [DecidableEq n] in
private theorem quad_lyapunov (A H : Matrix n n ℂ) (hH : H.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (Aᴴ * H + H * A) *ᵥ x).re = 2 * (star x ⬝ᵥ H *ᵥ (A *ᵥ x)).re := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (star x) Aᴴ, ← star_mulVec, ← hH.star_dotProduct_mulVec_comm x (A *ᵥ x)]
  simp; ring

private theorem no_axis {A H : Matrix n n ℂ} (hH : H.IsHermitian) (hp : (Aᴴ * H + H * A).PosDef)
    (z : ℂ) (hz : z ∈ A.charpoly.roots) : z.re ≠ 0 := by
  have ev : Module.End.HasEigenvalue A.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin']
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz
  obtain ⟨x, hx, nx⟩ := ev.exists_hasEigenvector
  have hax : A *ᵥ x = z • x := Module.End.mem_eigenspace_iff.mp hx
  have hq := hp.re_dotProduct_pos nx
  change 0 < (star x ⬝ᵥ (Aᴴ * H + H * A) *ᵥ x).re at hq
  have hi : (star x ⬝ᵥ H *ᵥ x).im = 0 := hH.im_star_dotProduct_mulVec_self x
  intro he
  rw [quad_lyapunov _ _ hH, hax, mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re, he,
    hi] at hq
  linarith

/-- **Lyapunov inertia theorem.** For complex square matrices $A,H$ with $H$ Hermitian, suppose
$A^*H+HA$ is positive definite. Then $H$ is invertible and $A$ has no eigenvalue on the imaginary
axis. The positive and negative eigenvalue counts of $H$ equal the numbers of eigenvalues of $A$
in the open right and left half-planes, respectively, counted with algebraic multiplicity.

Source: A. Ostrowski and H. Schneider, *Some theorems on the inertia of general matrices*,
J. Math. Anal. Appl. 4 (1962), 72–84, [DOI](https://doi.org/10.1016/0022-247X(62)90030-6),
§1.3, p. 73, and Theorem 1, p. 76
([author-hosted copy](https://people.math.wisc.edu/hans/ostr_s62.pdf)). The source uses the
Hermitian part of $AH$; replacing $A$ by $A^*$ gives the orientation here without changing the
half-plane counts. -/
theorem lyapunov_inertia {A H : Matrix n n ℂ} (hH : H.IsHermitian) (hp : (Aᴴ * H + H * A).PosDef) :
    IsUnit H ∧ (∀ z ∈ A.charpoly.roots, z.re ≠ 0) ∧
    (Finset.univ.filter (fun i ↦ 0 < hH.eigenvalues i)).card =
      A.charpoly.roots.countP (fun z ↦ 0 < z.re) ∧
    (Finset.univ.filter (fun i ↦ hH.eigenvalues i < 0)).card =
      A.charpoly.roots.countP (fun z ↦ z.re < 0) := by
  classical
  have hker : Function.Injective H.mulVec := by
    change Function.Injective H.mulVecLin
    apply LinearMap.ker_eq_bot.mp; apply le_antisymm _ bot_le
    intro x hx
    change H *ᵥ x = 0 at hx
    change x = 0
    by_contra nx
    have hq := hp.re_dotProduct_pos nx
    change 0 < (star x ⬝ᵥ (Aᴴ * H + H * A) *ᵥ x).re at hq
    rw [quad_lyapunov _ _ hH, ← hH.star_dotProduct_mulVec_comm (A *ᵥ x) x, hx, dotProduct_zero,
      star_zero] at hq
    simp at hq
  refine ⟨mulVec_injective_iff_isUnit.mp hker, no_axis hH hp, ?_⟩
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  let B (t : unitInterval) : Matrix n n ℂ := (1 - (t : ℝ)) • A + (t : ℝ) • H
  have hb : Continuous B := by dsimp [B]; fun_prop
  have hHH : (Hᴴ * H + H * H).PosDef := by
    have h := PosDef.conjTranspose_mul_self H hker
    have hdup := h.add_posSemidef h.posSemidef
    simpa only [hH.eq] using hdup
  have hpath (t : unitInterval) : ((B t)ᴴ * H + H * B t).PosDef := by
    have he : (B t)ᴴ * H + H * B t = (1 - (t : ℝ)) • (Aᴴ * H + H * A) +
        (t : ℝ) • (Hᴴ * H + H * H) := by
      simp only [B, conjTranspose_add, conjTranspose_smul, star_trivial, add_mul, mul_add, smul_mul,
        mul_smul_comm, smul_add]; abel
    rw [he]
    rcases lt_or_eq_of_le t.property.2 with ht | ht
    · exact (hp.smul (sub_pos.mpr ht)).add_posSemidef (hHH.posSemidef.smul t.property.1)
    · simpa [ht] using hHH
  have hn (t : unitInterval) := no_axis hH (hpath t)
  have h0 : B 0 = A := by simp [B]
  have h1 : B 1 = H := by simp [B]
  have p := count_along_path B hb Complex.re Complex.continuous_re hn
  have q := count_along_path B hb (fun z ↦ -z.re) Complex.continuous_re.neg
    (fun t z hz ↦ neg_ne_zero.mpr (hn t z hz))
  rw [h0, h1, hH.roots_charpoly_eq_eigenvalues, Multiset.countP_map] at p q
  exact ⟨by simpa [Finset.card_def, Finset.filter_val] using p.symm,
    by simpa [Finset.card_def, Finset.filter_val] using q.symm⟩

end Matrix
