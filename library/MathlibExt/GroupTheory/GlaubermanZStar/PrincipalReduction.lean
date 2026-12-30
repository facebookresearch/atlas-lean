/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.IntegralCharacters
import MathlibExt.GroupTheory.GlaubermanZStar.PolynomialLifting

/-!
# Reduction of the principal idempotent

Lift the modular principal idempotent by class coefficients, then correct the lift by
polynomial interpolation on the integral central characters. Minimality identifies the
reduction without requiring that the local ring be complete.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra IsLocalRing NumberField

private theorem augment_coeff_map {G R S : Type*} [Group G] [CommRing R] [CommRing S]
    (φ : R →+* S) (a : MonoidAlgebra R G) : lift S S G 1 (mapRingHom G φ a) =
      φ (lift R R G 1 a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g r => simp

/-- **Reduction of a split principal idempotent.** Let $R$ be a commutative Noetherian local
ring with residue field $k$ and $G$ a finite group. If a finite family of $R$-valued algebra
maps separates the integral center, coefficient reduction takes the principal idempotent of
$R[G]$ to the principal idempotent of $k[G]$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.14) and Proposition 11.15)][dade1971blocknotes]. -/
public theorem principal_reduction_of_split {R G ι : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Group G] [Finite G] [Finite ι]
    (f : ι → Subalgebra.center R (MonoidAlgebra R G) →ₐ[R] R)
    (hf : Function.Injective (fun a ↦ fun i ↦ f i a)) :
    mapRingHom G (residue R) (principalIdempotent R G).val =
      (principalIdempotent (ResidueField R) G).val := by
  let k := ResidueField R
  let Z := Subalgebra.center R (MonoidAlgebra R G)
  let π := (mapAlgHom G (Algebra.ofId R k)).comp Z.val
  let e := principalIdempotent R G
  let d := principalIdempotent k G
  obtain ⟨hd, hda, hdm⟩ := principal_spec k G
  obtain ⟨he, hea, hem⟩ := principal_spec R G
  obtain ⟨a, ha⟩ := exists_center_preimage (residue R) residue_surjective d
  change π a = d.val at ha
  have hdd : IsIdempotentElem (π a) := ha.symm ▸ (hd.map (Subalgebra.center k _).val)
  obtain ⟨u, hu, hπ⟩ := exists_idempotent_lift_of_split f hf π a hdd
  have hud := hπ.trans ha
  have haug (v : Z) : lift k k G 1 (π v) = residue R (lift R R G 1 v.val) :=
    augment_coeff_map (residue R) v.val
  have hau : lift R R G 1 u.val = 1 := by
    apply (IsIdempotentElem.iff_eq_one_of_isUnit _).mp (hu.map ((lift R R G 1).comp Z.val))
    apply (residue_ne_zero_iff_isUnit _).mp
    change residue R (lift R R G 1 u.val) ≠ 0
    rw [← haug u, hud]
    exact (show lift k k G 1 d.val = 1 from hda).trans_ne one_ne_zero
  let v : Subalgebra.center k (MonoidAlgebra k G) := ⟨π e, map_central (residue R) e.property⟩
  have hv : IsIdempotentElem v := Subtype.ext (he.map π).eq
  have h1 : v * d = v := by
    apply Subtype.ext
    change π e * d.val = π e
    rw [← hud, ← map_mul, hem u hu hau]
  have h2 := hdm v hv ((haug e).trans (by rw [hea, map_one]))
  exact congrArg Subtype.val (h1.symm.trans ((mul_comm v d).trans h2))

/-- **Principal idempotent after cyclotomic reduction.** Suppose that every element of a
finite group $G$ has order dividing $n>0$. At any prime of the integers of the $n$th
cyclotomic field, the local principal idempotent reduces to the residue-field principal
idempotent.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.14) and Proposition 11.15)][dade1971blocknotes]. -/
public theorem cyclotomic_principal_reduction (G : Type) [Group G] [Finite G] {n : ℕ} [NeZero n]
    (hn : ∀ g : G, orderOf g ∣ n) (p : Ideal (𝓞 (CyclotomicField n ℚ))) [p.IsPrime] :
    let R := Localization.AtPrime p
    mapRingHom G (residue R) (principalIdempotent R G).val =
      (principalIdempotent (ResidueField R) G).val := by
  let instG : Fintype G := Fintype.ofFinite G
  obtain ⟨f, hs⟩ := cyclotomic_separating_characters G hn p
  exact principal_reduction_of_split f hs

end MathlibExt.GroupTheory.GlaubermanZStar
