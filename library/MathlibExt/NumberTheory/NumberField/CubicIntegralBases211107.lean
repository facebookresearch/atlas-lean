/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.FieldTheory.PrimitiveElement

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases


/-!
# Integral bases of two cubic fields

For the cubic with polynomial $X^3-X-4$, change to the half-sum generator before computing
the index. For each of the two resulting power orders the polynomial discriminant is
squarefree, hence the field discriminant is the same and the order is maximal.

## References

* M. Baker, *Algebraic Number Theory Course Notes*, rev. February 23, 2022, Exercise 2.8,
  p. 36, Chapter 2 §5 Exercise 2(c),(d), p. 55,
  <https://sites.google.com/view/mattbakermath/publications>.
-/

open Module Polynomial NumberField
open scoped IntermediateField

namespace NumberField
namespace CubicIntegralBasis

/-- **Discriminant of a sublattice.** Let `b` be a $\mathbb Z$-basis of `B` and `c` a basis of a
submodule `N`, indexed by the same type. The discriminant of `c`, read in `B`, is the square of
the index of `N` times the discriminant of `b`. -/
public theorem discr_eq_index_sq_mul {B ι : Type*} [CommRing B] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ B) (N : Submodule ℤ B) (c : Basis ι ℤ N) :
    Algebra.discr ℤ (fun i ↦ (c i : B)) =
      (N.toAddSubgroup.index : ℤ) ^ 2 * Algebra.discr ℤ b := by
  let v : ι → B := fun i ↦ c i
  have h : N.toAddSubgroup.index = (b.det v).natAbs :=
    AddSubgroup.index_eq_natAbs_det b N.toAddSubgroup c
  rw [h, Int.natCast_natAbs, sq_abs, Basis.det_apply]
  change Algebra.discr ℤ v = _
  conv_lhs => rw [← b.toMatrix_map_vecMul v]
  exact Algebra.discr_of_matrix_vecMul b _

/-- **Discriminant as a resultant.** For a monic polynomial $f$ of positive degree $n$,
$\operatorname{disc} f=(-1)^{n(n-1)/2}\operatorname{Res}(f,f')$, the resultant taken with
degrees $n$ and $n-1$. -/
public theorem discr_as_resultant {R : Type*} [CommRing R] {f : R[X]} (hm : f.Monic)
    (hd : 0 < f.degree) : f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      f.resultant f.derivative f.natDegree (f.natDegree - 1) := by
  rw [resultant_deriv hd, hm.leadingCoeff, mul_one, ← mul_assoc, ← mul_pow]
  simp

/-- **Discriminants of monic polynomials commute with ring maps.** For a ring map $\varphi$ to a
nontrivial ring and a monic $f$ of positive degree, $\varphi(\operatorname{disc} f)$ is the
discriminant of the image of $f$. -/
public theorem map_monic_discr {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hm : f.Monic) (hd : 0 < f.natDegree) :
    φ f.discr = (f.map φ).discr := by
  rw [discr_as_resultant hm (natDegree_pos_iff_degree_pos.mp hd),
    discr_as_resultant (hm.map φ) (natDegree_pos_iff_degree_pos.mp (by rwa [hm.natDegree_map])),
    hm.natDegree_map, derivative_map, resultant_map_map, map_mul, map_pow, map_neg, map_one]

/-- **Discriminant of a power basis.** For a finite separable field extension with a power basis,
the discriminant of the minimal polynomial of the generator equals the discriminant of the
power basis. -/
public theorem discr_minpoly_powerBasis {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] (pb : PowerBasis F L) :
    (minpoly F pb.gen).discr = Algebra.discr F pb.basis := by
  classical
  let E := AlgebraicClosure F
  let p := minpoly F pb.gen
  have hm : p.Monic := minpoly.monic pb.isIntegral_gen
  have hd : 0 < p.natDegree := minpoly.natDegree_pos pb.isIntegral_gen
  have hn : p.natDegree = finrank F L := pb.natDegree_minpoly.trans pb.finrank.symm
  rw [discr_as_resultant hm (natDegree_pos_iff_degree_pos.mp hd), Algebra.discr_powerBasis_eq_norm,
    ← hn]
  congr 1
  apply (algebraMap F E).injective
  rw [← resultant_map_map, Algebra.norm_eq_prod_embeddings _ E,
    ← hm.natDegree_map (algebraMap F E)]
  rw [resultant_eq_prod_eval _ _ _ (by
    simpa only [natDegree_map] using p.natDegree_derivative_le) (IsAlgClosed.splits _),
    (hm.map _).leadingCoeff, one_pow, one_mul]
  let g := p.derivative.map (algebraMap F E)
  change ((p.aroots E).map g.eval).prod = ∏ σ : L →ₐ[F] E, σ (aeval pb.gen p.derivative)
  rw [Fintype.prod_equiv pb.liftEquiv' _ (fun r ↦ g.eval r.1) (by
    intro σ; simp [g, eval_map_algebraMap, aeval_algHom_apply])]
  rw [Finset.prod_mem_multiset _ _ g.eval (fun _ ↦ rfl), Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots
      (Separable.map (Algebra.IsSeparable.isSeparable F pb.gen)))]

variable {K : Type*} [Field K] [NumberField K]

/-- **The index formula.** Let $\alpha$ be an algebraic integer of a number field $K$ with
$\mathbb Q(\alpha)=K$. The discriminant of its minimal polynomial over $\mathbb Z$ is the square of
the index of $\mathbb Z[\alpha]$ in the ring of integers times the discriminant of $K$. -/
public theorem discr_minpoly_eq_index_sq_mul_discr (α : 𝓞 K) (hα : ℚ⟮(α : K)⟯ = ⊤) :
    (minpoly ℤ α).discr = ((Algebra.adjoin ℤ {α}).toSubmodule.toAddSubgroup.index : ℤ) ^ 2 *
      discr K := by
  classical
  let A := Algebra.adjoin ℤ {α}
  let c := Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := ℤ) α)
  let b := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (α : K))
    (IntermediateField.adjoin_eq_top_iff.mp hα)
  have hmin : (minpoly ℤ α).map (algebraMap ℤ ℚ) = minpoly ℚ b.gen := by
    rw [PowerBasis.ofAdjoinEqTop_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ α.isIntegral_coe]
    congr 1
    exact α.minpoly_coe.symm
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℤ) α)
  have hc : c.dim = b.dim := by
    rw [← b.natDegree_minpoly, ← hmin, hm.natDegree_map]; rfl
  let z := Module.finBasisOfFinrankEq ℤ (𝓞 K)
    ((RingOfIntegers.rank K).trans (b.finrank.trans hc.symm))
  rw [← discr_eq_discr K z, ← discr_eq_index_sq_mul z A.toSubmodule c.basis]
  apply (Int.cast_injective (α := ℚ))
  change algebraMap ℤ ℚ _ = algebraMap ℤ ℚ _
  rw [map_monic_discr _ hm (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)), hmin,
    discr_minpoly_powerBasis, ← Algebra.discr_reindex ℚ b.basis (finCongr hc.symm)]
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Function.comp_apply,
    PowerBasis.basis_eq_pow, Matrix.map_apply, RingHom.mapMatrix_apply,
    Subalgebra.coe_pow, c, Algebra.adjoin.powerBasis'_gen, b, PowerBasis.ofAdjoinEqTop_gen]
  exact (Algebra.coe_trace_int (α ^ (i : ℕ) * α ^ (j : ℕ))).symm

/-- **A squarefree discriminant gives a monogenic ring of integers.** Let $\alpha$ be an algebraic
integer of a number field $K$ with $\mathbb Q(\alpha)=K$. If the discriminant of its minimal
polynomial over $\mathbb Z$ is squarefree, then $\mathbb Z[\alpha]$ is the whole ring of
integers. -/
public theorem adjoin_eq_top_of_squarefree_discr_minpoly (α : 𝓞 K) (hα : ℚ⟮(α : K)⟯ = ⊤)
    (hs : Squarefree (minpoly ℤ α).discr) : Algebra.adjoin ℤ {α} = ⊤ := by
  let H := (Algebra.adjoin ℤ {α}).toSubmodule.toAddSubgroup
  have hu : IsUnit (H.index : ℤ) := hs _ <| by
    rw [discr_minpoly_eq_index_sq_mul_discr α hα, pow_two]
    exact dvd_mul_right _ _
  have hi : H.index = 1 := by simpa using Int.natAbs_of_isUnit hu
  have ht := AddSubgroup.index_eq_one.mp hi
  exact Algebra.eq_top_iff.mpr fun x ↦ show x ∈ H from ht ▸ AddSubgroup.mem_top x

private theorem discr_and_integralClosure_of_root (α : K) (hgen : ℚ⟮α⟯ = ⊤) {f : ℤ[X]}
    (hm : f.Monic) (hirr : Irreducible f) (hr : aeval α f = 0) {d : ℤ}
    (hd : f.discr = d) (hs : Squarefree d) :
    discr K = d ∧ integralClosure ℤ K = Algebra.adjoin ℤ {α} := by
  let β : 𝓞 K := ⟨α, f, hm, hr⟩
  have hmin : minpoly ℤ β = f := by
    apply map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K (Algebra.IsIntegral.isIntegral β)]
    exact (minpoly.eq_of_irreducible_of_monic
      (hm.irreducible_iff_irreducible_map_fraction_map.mp hirr)
      (by rw [aeval_map_algebraMap]; exact hr) (hm.map _)).symm
  have htop := adjoin_eq_top_of_squarefree_discr_minpoly β hgen (by rwa [hmin, hd])
  constructor
  · simpa [hmin, hd, htop] using (discr_minpoly_eq_index_sq_mul_discr β hgen).symm
  · let v : 𝓞 K →ₐ[ℤ] K := (integralClosure ℤ K).val
    calc integralClosure ℤ K = v.range := (Subalgebra.range_val _).symm
      _ = (⊤ : Subalgebra ℤ (𝓞 K)).map v := (Algebra.map_top v).symm
      _ = (Algebra.adjoin ℤ {β}).map v := congrArg (Subalgebra.map v) htop.symm
      _ = Algebra.adjoin ℤ {α} := v.map_adjoin_singleton β


private noncomputable abbrev f : ℤ[X] := X ^ 3 - 2 * X + 3
private noncomputable abbrev g : ℤ[X] := X ^ 3 - X ^ 2 - 3 * X - 2

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private lemma basis_f (x : K) (hx : ℚ⟮x⟯ = ⊤) (hr : aeval x f = 0) :
    discr K = -211 ∧ integralClosure ℤ K = Algebra.adjoin ℤ {x} := by
  have hm : f.Monic := by dsimp [f]; monicity!
  refine discr_and_integralClosure_of_root x hx hm ?_ hr ?_ ?_
  · apply hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 11))
    have hmap : f.map (Int.castRingHom (ZMod 11)) = X ^ 3 - 2 * X + 3 := by
      simp [f, Polynomial.map_ofNat]
    rw [hmap]; apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X ^ 3 - 2 * X + 3 : (ZMod 11)[X]).natDegree = 3 by compute_degree!]; decide
    · intro z; simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat]
      fin_cases z <;> decide
  · rw [discr_of_degree_eq_three (by dsimp [f]; compute_degree!)]
    norm_num [f, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_mul_X]
  · rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 211 by decide +kernel).squarefree

private lemma basis_g (x : K) (hx : ℚ⟮x⟯ = ⊤) (hr : aeval x g = 0) :
    discr K = -107 ∧ integralClosure ℤ K = Algebra.adjoin ℤ {x} := by
  have hm : g.Monic := by dsimp [g]; monicity!
  refine discr_and_integralClosure_of_root x hx hm ?_ hr ?_ ?_
  · apply hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 11))
    have hmap : g.map (Int.castRingHom (ZMod 11)) = X ^ 3 - X ^ 2 - 3 * X - 2 := by
      simp [g, Polynomial.map_ofNat]
    rw [hmap]; apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X ^ 3 - X ^ 2 - 3 * X - 2 : (ZMod 11)[X]).natDegree = 3 by compute_degree!]; decide
    · intro z; simp only [IsRoot, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat]
      fin_cases z <;> decide
  · rw [discr_of_degree_eq_three (by dsimp [g]; compute_degree!)]
    norm_num [g, coeff_sub, coeff_X_pow, coeff_X, coeff_mul_X]
  · rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 107 by decide).squarefree

end CubicIntegralBasis

variable {K : Type*} [Field K] [NumberField K]

/-- **Integral power basis of the cubic of discriminant $-211$.** For a generator satisfying
$\theta^3-2\theta+3=0$, the integer ring is $\mathbb Z[\theta]$ and the field discriminant is
$-211$.

Source: posed as an exercise in M. Baker, *Algebraic Number Theory Course Notes*, rev. February 23,
2022, Exercise
2.8(a), p. 36, <https://sites.google.com/view/mattbakermath/publications>. The explicit
solution is derived here. -/
public theorem cubic_minus_211_integral_basis (θ : K) (hg : ℚ⟮θ⟯ = ⊤)
    (h : θ ^ 3 - 2 * θ + 3 = 0) :
    discr K = -211 ∧ integralClosure ℤ K = Algebra.adjoin ℤ {θ} :=
  CubicIntegralBasis.basis_f θ hg (by simpa [CubicIntegralBasis.f, map_ofNat] using h)

/-- **Integral power basis of the cubic of discriminant $-107$.** For a generator satisfying
$\theta^3-\theta-4=0$, put $\beta=(\theta^2+\theta)/2$. Then $\theta=\beta^2-\beta-2$,
$\beta^3-\beta^2-3\beta-2=0$, and the full integer ring is $\mathbb Z[\beta]$.

Source: posed as an exercise in M. Baker, *Algebraic Number Theory Course Notes*, rev. February 23,
2022, Exercise
2.8(b), p. 36, <https://sites.google.com/view/mattbakermath/publications>. The generator,
its polynomial and the field discriminant are derived here. -/
public theorem cubic_minus_107_integral_basis (θ : K) (hg : ℚ⟮θ⟯ = ⊤)
    (h : θ ^ 3 - θ - 4 = 0) :
    let β := (θ ^ 2 + θ) / 2
    θ = β ^ 2 - β - 2 ∧ β ^ 3 - β ^ 2 - 3 * β - 2 = 0 ∧
      discr K = -107 ∧ integralClosure ℤ K = Algebra.adjoin ℤ {β} := by
  let β := (θ ^ 2 + θ) / 2
  have hb : θ = β ^ 2 - β - 2 := by dsimp [β]; linear_combination -(θ+2)/4*h
  have hr : β ^ 3 - β ^ 2 - 3 * β - 2 = 0 := by
    dsimp [β]; linear_combination (θ^3+3*θ^2+2*θ+4)/8*h
  have hβ : β ∈ ℚ⟮β⟯ := IntermediateField.mem_adjoin_simple_self ℚ β
  have hg' : ℚ⟮β⟯ = ⊤ := by
    apply top_unique; rw [← hg]; apply IntermediateField.adjoin_simple_le_iff.mpr
    rw [hb]; exact sub_mem (sub_mem (pow_mem hβ _) hβ) (IntermediateField.natCast_mem _ 2)
  exact ⟨hb, hr, CubicIntegralBasis.basis_g β hg' (by
    simpa [CubicIntegralBasis.g, map_ofNat] using hr)⟩

end NumberField
