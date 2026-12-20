/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import MathlibExt.Geometry.Manifold.InvarianceOfDomain
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Homotopy.SphereSimplyConnected

/-!
# Hopf's classification of commutative real division products

The normalized square on the unit sphere has precisely antipodal fibers. Applied on small
open sets, invariance of domain makes it a local homeomorphism; compactness then makes it a
covering. Such a covering cannot have two-point fibers over a simply connected sphere. This
bounds the dimension by two, even without a unit. In dimension two, the presence of a unit
lets one choose a second basis vector whose square is minus the unit.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.B,
  Theorem 2B.5 and the remark following its proof, pp. 173–174. Page numbers here are those
  of that edition.
-/

public section

open Set Function Metric Topology NormedSpace
open MathlibExt.Geometry.Manifold.InvarianceOfDomainWanted

namespace EuclideanSpace

private noncomputable abbrev UnitSphere (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

private theorem covering_of_antipodal_fibers {n : ℕ} (f : UnitSphere n → UnitSphere n)
    (hf : Continuous f) (hsep : ∀ x y, f x = f y → x = y ∨ x = -y) : IsCoveringMap f := by
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨u, v, hu, hv, hx, hx', hd⟩ := t2_separation (ne_neg_of_mem_unit_sphere ℝ x)
  let U : TopologicalSpace.Opens (UnitSphere n) := ⟨u ∩ (fun z => -z) ⁻¹' v,
    hu.inter (hv.preimage continuous_neg)⟩
  refine ⟨U, U.isOpen.mem_nhds (show x ∈ U from ⟨hx, hx'⟩), ?_⟩
  let g : U → UnitSphere n := fun z => f z
  have hc : Continuous g := hf.comp continuous_subtype_val
  have hi : Injective g := by
    intro a b hab
    rcases hsep a b hab with h | h
    · exact Subtype.ext h
    · exact (Set.disjoint_left.mp hd a.property.1 (h ▸ b.property.2)).elim
  let E := EuclideanSpace ℝ (Fin n)
  have ho := invarianceOfDomain_chartedSpace (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E)
    rfl rfl g hc hi
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ho

/-- **In dimension at least two an even sphere self-map cannot separate antipodal pairs.**
Let $n\ge2$ and let $f:S^n\to S^n$ be continuous with $f(-x)=f(x)$ for every $x$.
There are points $x,y$ with $f(x)=f(y)$ and $x\ne y$, $x\ne-y$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, proof of Theorem 2B.5, pp. 173–174, for the normalized squaring map.
The obstruction is stated here for any continuous even map. -/
theorem exists_collision_of_even_sphere_map {n : ℕ} (hn : 2 ≤ n)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hf : Continuous f)
    (he : ∀ x, f (-x) = f x) : ∃ x y, f x = f y ∧ x ≠ y ∧ x ≠ -y := by
  classical
  by_contra! h
  have hc := covering_of_antipodal_fibers f hf fun x y e => or_iff_not_imp_left.mpr (h x y e)
  have : SimplyConnectedSpace (UnitSphere n) := simplyConnectedSpace_sphere_of_three_le_finrank
    (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨x⟩ := (inferInstance : Nonempty (UnitSphere n))
  exact ne_neg_of_mem_unit_sphere ℝ x (hc.injective_of_simplyConnectedSpace (he x).symm)

end EuclideanSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (m : E →ₗ[ℝ] E →ₗ[ℝ] E) (hn : ∀ x y, m x y = 0 → x = 0 ∨ y = 0)

omit [FiniteDimensional ℝ E] in
include hn in
private theorem sq_ne_zero (x : sphere (0 : E) 1) : m x x ≠ 0 := by
  have hx : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
  exact fun h => (hn x x h).elim hx hx

private noncomputable def normalizedSquare : sphere (0 : E) 1 → sphere (0 : E) 1 := fun x =>
  ⟨normalize (m x x), mem_sphere_zero_iff_norm.mpr (norm_normalize (sq_ne_zero m hn x))⟩

private theorem continuous_normalizedSquare : Continuous (normalizedSquare m hn) := by
  have hc : Continuous fun x : sphere (0 : E) 1 => m x x :=
    m.toContinuousBilinearMap.continuous₂.comp
      (continuous_subtype_val.prodMk continuous_subtype_val)
  exact (hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (sq_ne_zero m hn x)) |>.smul hc).subtype_mk _

omit [FiniteDimensional ℝ E] in
private theorem normalizedSquare_fiber (hs : ∀ x y, m x y = m y x) (x y : sphere (0 : E) 1)
    (h : normalizedSquare m hn x = normalizedSquare m hn y) : x = y ∨ x = -y := by
  have he : normalize (m x x) = normalize (m y y) := congrArg Subtype.val h
  obtain ⟨r, hr, hrxy⟩ := (SameRay.of_normalize_eq he).exists_pos_right
    (sq_ne_zero m hn x) (sq_ne_zero m hn y)
  let a := Real.sqrt r
  have ha : 0 < a := Real.sqrt_pos.mpr hr
  let z := a • (y : E)
  have hsq : m x x = m z z := by
    simpa [z, smul_smul, a, Real.mul_self_sqrt hr.le] using hrxy
  have hprod : m ((x : E) + z) ((x : E) - z) = 0 := by
    rw [m.map_add]
    change m x ((x : E) - z) + m z ((x : E) - z) = 0
    rw [map_sub, map_sub, hs z (x : E), hsq]
    abel
  rcases hn _ _ hprod with hneg | hpos
  · have hx : (x : E) = -z := eq_neg_of_add_eq_zero_left hneg
    have ha1 : 1 = a := by
      simpa [z, norm_smul, abs_of_pos ha, norm_eq_of_mem_sphere] using congrArg norm hx
    exact Or.inr (Subtype.ext (by simpa [z, ← ha1] using hx))
  · have hx := sub_eq_zero.mp hpos
    have ha1 : 1 = a := by
      simpa [z, norm_smul, abs_of_pos ha, norm_eq_of_mem_sphere] using congrArg norm hx
    exact Or.inl (Subtype.ext (by simpa [z, ← ha1] using hx))

/-- **A finite-dimensional commutative real division product has dimension at most two.**
Let $V$ be a finite-dimensional real vector space with a symmetric bilinear product
$m:V\times V\to V$. If $m(x,y)=0$ forces $x=0$ or $y=0$, then $\dim_{\mathbb R} V\le2$.
No identity, associative law, or norm on $V$ is assumed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Theorem 2B.5 and the remark following its proof, pp. 173–174. -/
theorem finrank_le_two_of_symmetric_division {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (b : V →ₗ[ℝ] V →ₗ[ℝ] V) (hs : ∀ x y, b x y = b y x)
    (hz : ∀ x y, b x y = 0 → x = 0 ∨ y = 0) : Module.finrank ℝ V ≤ 2 := by
  by_contra! h
  obtain ⟨n, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show Module.finrank ℝ V ≠ 0 by omega)
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let e : V ≃ₗ[ℝ] F := LinearEquiv.ofFinrankEq _ _ (by rw [hd, finrank_euclideanSpace_fin])
  let m := ((b.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap)
  have hm (x y : F) : m x y = e (b (e.symm x) (e.symm y)) := rfl
  have hc (x y : F) : m x y = m y x := by rw [hm, hm, hs]
  have hn (x y : F) (h : m x y = 0) : x = 0 ∨ y = 0 := by
    have h' := hz _ _ (e.map_eq_zero_iff.mp (hm x y ▸ h))
    simpa using h'
  obtain ⟨x, y, he, hxy, hneg⟩ := EuclideanSpace.exists_collision_of_even_sphere_map
    (n := n) (by omega) (normalizedSquare m hn) (continuous_normalizedSquare m hn)
    (fun x => Subtype.ext (by simp [normalizedSquare]))
  exact (normalizedSquare_fiber m hn hc x y he).elim hxy hneg

section Identity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (b : V →ₗ[ℝ] V →ₗ[ℝ] V) (hs : ∀ x y, b x y = b y x)
  (hz : ∀ x y, b x y = 0 → x = 0 ∨ y = 0) (u : V) (hu : ∀ x, b u x = x)

omit [FiniteDimensional ℝ V] in
include hs hz hu in
private theorem exists_imaginary_unit (hd : Module.finrank ℝ V = 2) (h0 : u ≠ 0) :
    ∃ j, b j j = -u := by
  have hdim : 1 < Module.finrank ℝ V := by omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_pair_of_one_lt_finrank hdim h0
  let B := basisOfLinearIndependentOfCardEqFinrank hv (by simp [hd])
  have hB : ⇑B = ![u, v] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let a := B.repr (b v v) 0
  let c := B.repr (b v v) 1 / 2
  have hsq : b v v = a • u + (2 * c) • v := by
    have h2 : 2 * c = B.repr (b v v) 1 := by dsimp [c]; ring
    simpa [a, h2, Fin.sum_univ_two, hB] using (B.sum_repr (b v v)).symm
  let w := v - c • u
  let k := a + c ^ 2
  have hww : b w w = k • u := by
    change b (v - c • u) (v - c • u) = _
    simp only [b.map_sub₂, b.map_smul₂]
    simp only [map_sub, map_smul, hsq, hu, hs v u]
    unfold k
    module
  have hneg : k < 0 := by
    by_contra! hk
    let s := Real.sqrt k
    have hss : s * s = k := Real.mul_self_sqrt hk
    have hprod : b (w + s • u) (w - s • u) = 0 := by
      simp only [b.map_add₂, b.map_smul₂]
      simp only [map_sub, map_smul, hww, hu, hs w u, smul_sub, smul_smul, hss]
      abel
    have hcoord : ∀ t : ℝ, v ≠ t • u := by
      intro t e
      have he : B 1 = t • B 0 := by simpa [hB] using e
      have h := congrArg (fun z => B.repr z 1) he
      simp at h
    rcases hz _ _ hprod with e | e
    · apply hcoord (c - s)
      change v - c • u + s • u = 0 at e
      calc v = (v - c • u + s • u) + (c - s) • u := by module
           _ = _ := by rw [e, zero_add]
    · apply hcoord (c + s)
      change v - c • u - s • u = 0 at e
      calc v = (v - c • u - s • u) + (c + s) • u := by module
           _ = _ := by rw [e, zero_add]
  let t := Real.sqrt (-k)
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have htt : t * t = -k := Real.mul_self_sqrt (by linarith)
  refine ⟨t⁻¹ • w, ?_⟩
  have hcoef : t⁻¹ * (t⁻¹ * k) = -1 := by field_simp; nlinarith [htt]
  simp [hww, smul_smul, hcoef]

omit [FiniteDimensional ℝ V] in
include hs hu in
private theorem complex_multiplication (j : V) (hj : b j j = -u) (z w : ℂ) :
    (z * w).re • u + (z * w).im • j = b (z.re • u + z.im • j) (w.re • u + w.im • j) := by
  simp only [b.map_add₂, b.map_smul₂]
  simp only [map_add, map_smul, hu, hs j u, hj, Complex.mul_re, Complex.mul_im]
  module

/-- **A commutative real division algebra with identity is real or complex.**
Let $V$ be a nonzero finite-dimensional real vector space with a symmetric bilinear product
and an identity $u$. If no product of two nonzero vectors vanishes, there is a real-linear
bijection from $\mathbb R$ or $\mathbb C$ onto $V$ preserving multiplication and sending
$1$ to $u$. Associativity is not assumed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Theorem 2B.5, pp. 173–174. -/
theorem exists_real_or_complex_equiv_of_symmetric_division [Nontrivial V]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V) (hs : ∀ x y, b x y = b y x)
    (hz : ∀ x y, b x y = 0 → x = 0 ∨ y = 0) (u : V) (hu : ∀ x, b u x = x) :
    (∃ e : ℝ ≃ₗ[ℝ] V, e 1 = u ∧ ∀ x y, e (x * y) = b (e x) (e y)) ∨
      ∃ e : ℂ ≃ₗ[ℝ] V, e 1 = u ∧ ∀ x y, e (x * y) = b (e x) (e y) := by
  have h0 : u ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    rintro rfl
    exact hx (by simpa using (hu x).symm)
  have hdim := b.finrank_le_two_of_symmetric_division hs hz
  have hpos := Module.finrank_pos (R := ℝ) (M := V)
  rcases (show Module.finrank ℝ V = 1 ∨ Module.finrank ℝ V = 2 by omega) with hd | hd
  · left
    let p := LinearMap.toSpanSingleton ℝ V u
    have hi : Injective p := by
      intro x y h
      exact (smul_left_injective ℝ h0) h
    refine ⟨p.linearEquivOfInjective hi ((Module.finrank_self ℝ).trans hd.symm), ?_, ?_⟩
    · exact one_smul ℝ u
    · intro x y
      change (x * y) • u = b (x • u) (y • u)
      simp [smul_smul, hu, mul_comm]
  · right
    obtain ⟨j, hj⟩ := exists_imaginary_unit b hs hz u hu hd h0
    let p := Complex.reLm.smulRight u + Complex.imLm.smulRight j
    have h1 : p 1 = u := by simp [p]
    have hm (z w : ℂ) : p (z * w) = b (p z) (p w) := complex_multiplication b hs u hu j hj z w
    have hi : Injective p := by
      apply (LinearMap.ker_eq_bot).mp
      apply le_antisymm _ bot_le
      intro z hz
      change z = 0
      by_contra h
      apply h0
      have e := hm z z⁻¹
      rw [mul_inv_cancel₀ h, h1, show p z = 0 from hz] at e
      simpa using e
    exact ⟨p.linearEquivOfInjective hi (Complex.finrank_real_complex.trans hd.symm), h1, hm⟩

end Identity

end LinearMap
