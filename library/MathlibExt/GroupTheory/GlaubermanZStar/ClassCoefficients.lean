/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.CyclotomicScalars

/-!
# Class coefficients in a local group algebra

Conjugacy-class coordinates describe the center before and after reduction. In particular,
changing the coefficient ring by a surjection is surjective on centers as well.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra BurnsidePaqb

variable {G R S : Type*} [Group G] [CommRing R] [CommRing S]

/-- **Central coefficients agree on conjugates.** For a central element $a$ of a group algebra
$R[G]$ over a commutative ring, its coefficients at conjugate elements of $G$ coincide.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.5))][dade1971blocknotes]. -/
public theorem center_coeff_eq_of_isConj (a : Subalgebra.center R (MonoidAlgebra R G))
    {x y : G} (h : IsConj x y) : a.val.coeff x = a.val.coeff y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  have he := congrArg (fun v : MonoidAlgebra R G ↦ v.coeff (g * x))
    (Subalgebra.mem_center_iff.mp a.property (single g 1))
  simpa only [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
    inv_mul_cancel_left] using he

private theorem central_of_conj (a : MonoidAlgebra R G)
    (hi : ∀ x y : G, IsConj x y → a.coeff x = a.coeff y) :
    a ∈ Subalgebra.center R (MonoidAlgebra R G) := by
  apply Subalgebra.mem_center_iff.mpr
  intro w
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  | single g r =>
    ext x
    rw [coeff_single_mul_apply, coeff_mul_single_apply,
      hi (g⁻¹ * x) (x * g⁻¹) (isConj_iff.mpr ⟨g, by group⟩), mul_comm]

/-- **Surjectivity of coefficient reduction on centers.** For a finite group $G$ and a
surjection of commutative rings $R\to S$, every central element of $S[G]$ is the image
of a central element of $R[G]$. One chooses a common preimage for each coefficient value.

Source: Class-sum description in [E. C. Dade, *Character Theory Pertaining to Finite Simple
Groups* (§11, (11.5))][dade1971blocknotes]. -/
public theorem exists_center_preimage [Finite G] (φ : R →+* S) (hs : Function.Surjective φ)
    (z : Subalgebra.center S (MonoidAlgebra S G)) : ∃ a : Subalgebra.center R (MonoidAlgebra R G),
      mapRingHom G φ a.val = z.val := by
  classical
  let instG : Fintype G := Fintype.ofFinite G
  let a : MonoidAlgebra R G := ofCoeff (Finsupp.equivFunOnFinite.symm
    (fun g : G ↦ (hs (z.val.coeff g)).choose))
  have ha (x : G) : a.coeff x = (hs (z.val.coeff x)).choose := rfl
  refine ⟨⟨a, central_of_conj a (fun x y h ↦ ?_)⟩, ?_⟩
  · rw [ha, ha, center_coeff_eq_of_isConj z h]
  · ext x
    rw [coeff_mapRingHom, ha]
    exact (hs _).choose_spec

open Classical in
private theorem coeff_of_class_sum [Fintype G] (c : ConjClasses G) (g : G) :
    (classSum c.carrier.toFinset).coeff g = if ConjClasses.mk g = c then 1 else 0 := by
  simp [classSum, of_apply, coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply,
    ConjClasses.mem_carrier_iff_mk_eq]

open Classical in
/-- **Ordinary expansion in class sums.** For a finite group $G$, a ring map $f:R\to\mathbb C$
transports a central element of $R[G]$ to the sum of the ordinary class sums weighted by the
images of its coefficients, one representative per conjugacy class.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.5))][dade1971blocknotes]. -/
public theorem center_map_eq_class_expansion [Fintype G] (φ : R →+* ℂ)
    (a : Subalgebra.center R (MonoidAlgebra R G)) : mapRingHom G φ a.val =
      ∑ c : ConjClasses G, φ (a.val.coeff (classRep c)) • classSum c.carrier.toFinset := by
  classical
  ext g
  simp only [coeff_mapRingHom, coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply,
    coeff_of_class_sum, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  apply congrArg φ
  exact center_coeff_eq_of_isConj a (ConjClasses.mk_eq_mk_iff_isConj.mp (classRep_spec _).symm)

end MathlibExt.GroupTheory.GlaubermanZStar
