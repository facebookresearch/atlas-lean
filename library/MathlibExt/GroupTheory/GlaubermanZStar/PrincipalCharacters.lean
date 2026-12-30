/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.OrdinaryIdempotent
public import MathlibExt.GroupTheory.GlaubermanZStar.PrincipalSummand

/-!
# Ordinary characters of the principal summand

Extending coefficients embeds the principal summand into the ordinary group algebra. Its
ordinary constituents are the simple representations on which its identity acts as one.
Their common kernel is exactly the largest odd normal subgroup in residue characteristic two.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra BurnsidePaqb IsLocalRing

variable {R S G : Type*} [CommRing R] [CommRing S] [Group G]

private theorem map_of_basis (φ : R →+* S) (g : G) :
    mapRingHom G φ (of R G g) = of S G g := by simp [of_apply]

/-- **Centrality under change of group-algebra coefficients.** For a group $G$ and a map
of commutative rings $R\to S$, the image of each central element of $R[G]$ is central in
$S[G]$, even when the coefficient map is not surjective.

Source: Class-sum description in [E. C. Dade, *Character Theory Pertaining to Finite Simple
Groups* (§11, (11.5))][dade1971blocknotes]. -/
public theorem map_central (φ : R →+* S) {a : MonoidAlgebra R G}
    (ha : a ∈ Subalgebra.center R (MonoidAlgebra R G)) :
    mapRingHom G φ a ∈ Subalgebra.center S (MonoidAlgebra S G) := by
  apply Subalgebra.mem_center_iff.mpr
  intro w
  induction w using MonoidAlgebra.induction_on with
  | of g =>
    simpa only [map_mul, map_of_basis] using
      congrArg (mapRingHom G φ) (Subalgebra.mem_center_iff.mp ha (of R G g))
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

/-- **Principal idempotent of the integral group algebra.** For a finite group $G$ and a
commutative Noetherian ring $R$, this is the unique central idempotent $e\in R[G]$ of
augmentation one such that $ed=e$ for every central idempotent $d$ of augmentation one.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.14); §13, proof of Proposition 13.28)][dade1971blocknotes]. -/
public noncomputable def principalIdempotent (R G : Type*) [CommRing R] [IsNoetherianRing R]
    [Group G] [Finite G] : Subalgebra.center R (MonoidAlgebra R G) :=
  Classical.choose (exists_principal_summand R G)

/-- **Defining properties of the principal idempotent.** For a finite group $G$ and a
commutative Noetherian ring $R$, the principal central idempotent $e$ satisfies $e^2=e$,
has augmentation one, and satisfies $ed=e$ for every central idempotent $d$ of augmentation one.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.14); §13, proof of Proposition 13.28)][dade1971blocknotes]. -/
public theorem principal_spec (R G : Type*) [CommRing R] [IsNoetherianRing R] [Group G]
    [Finite G] : IsIdempotentElem (principalIdempotent R G) ∧
      lift R R G 1 (principalIdempotent R G).val = 1 ∧
      ∀ d : Subalgebra.center R (MonoidAlgebra R G), IsIdempotentElem d →
        lift R R G 1 d.val = 1 → principalIdempotent R G * d = principalIdempotent R G :=
  Classical.choose_spec (exists_principal_summand R G)

section Ordinary

variable {G : Type} [Group G] [Fintype G] [IsNoetherianRing R]

/-- **Ordinary characters of the principal block.** Given a finite group $G$, a commutative
Noetherian coefficient ring $R$, and a ring map $f:R\to\mathbb C$, select exactly the simple
complex representation classes on which the image of the least normalized central idempotent
of $R[G]$ acts as the identity.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.8) and (11.14))][dade1971blocknotes]. -/
public noncomputable def principalBlock (G : Type) [Group G] [Fintype G] (φ : R →+* ℂ) :
    Finset (Irr G) := ordinarySupport (mapRingHom G φ (principalIdempotent R G).val)

/-- **Principal-block membership by the integral projection.** Let $G$ be finite and $R$ a
commutative Noetherian ring with a ring map $f:R\to\mathbb C$. An irreducible character belongs
to the ordinary principal block for $R$ exactly when the image of the principal idempotent acts
as the identity operator in its representation.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.14))][dade1971blocknotes]. -/
public theorem mem_principalBlock_iff {φ : R →+* ℂ} {i : Irr G} :
    i ∈ principalBlock G φ ↔ Representation.asAlgebraHom (Irr.repBundle G i).val.ρ
      (mapRingHom G φ (principalIdempotent R G).val) = 1 := mem_ordinarySupport_iff

omit [Fintype G] in
private theorem principal_map_idem [Finite G] (φ : R →+* ℂ) :
    IsIdempotentElem (mapRingHom G φ (principalIdempotent R G).val) := by
  change mapRingHom G φ _ * mapRingHom G φ _ = _
  rw [← map_mul]
  exact congrArg (mapRingHom G φ) (congrArg Subtype.val (principal_spec R G).1.eq)

/-- **Integral principal-block expansion.** For a finite group $G$, a commutative Noetherian
ring $R$, a ring map $f:R\to\mathbb C$, and $h\in G$, the coefficient of $h$ in the
integral principal idempotent maps to $|G|^{-1}\sum_{\chi\in B_0}\chi(1)\chi(h^{-1})$,
where $B_0$ selects the ordinary constituents of that idempotent.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.17); §11, (11.8))][dade1971blocknotes]. -/
public theorem principal_coeff_eq_sum (φ : R →+* ℂ) (h : G) :
    φ ((principalIdempotent R G).val.coeff h) = (Nat.card G : ℂ)⁻¹ *
      ∑ i ∈ principalBlock G φ, Irr.charFun G i 1 * Irr.charFun G i h⁻¹ := by
  have hv := coeff_central_idempotent (map_central φ (principalIdempotent R G).property)
    (principal_map_idem φ) h
  rw [coeff_mapRingHom] at hv
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ (NeZero.ne (Nat.card G : ℂ))]
  exact hv.symm

/-- **Ordinary kernel theorem for the principal $2$-block.** Let $G$ be finite and embed a
commutative Noetherian local ring $R$ of residue characteristic two in $\mathbb C$. The
intersection of the kernels of the ordinary irreducible representations in the principal
block is normal of odd order and contains every normal subgroup of odd order.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Proposition 13.28)][dade1971blocknotes]. -/
public theorem principal_kernel_intersection [IsLocalRing R] [CharP (ResidueField R) 2]
    (φ : R →+* ℂ) (hinj : Function.Injective φ) :
    ∃ N : Subgroup G, (∀ g, g ∈ N ↔ ∀ i ∈ principalBlock G φ, (Irr.repBundle G i).val.ρ g = 1) ∧
      N.Normal ∧ Odd (Nat.card N) ∧ ∀ H : Subgroup G, H.Normal → Odd (Nat.card H) → H ≤ N := by
  let e := principalIdempotent R G
  obtain ⟨_, haug, hleast⟩ := principal_spec R G
  obtain ⟨hn, ho⟩ := normal_odd_leftStabilizer e.property haug
  refine ⟨leftStabilizer e.val, fun g ↦ ?_, hn, ho, fun H _ ↦ odd_normal_le_principal_stabilizer
    hleast H⟩
  change of R G g * e.val = e.val ↔ ∀ i ∈ ordinarySupport (mapRingHom G φ e.val),
    (Irr.repBundle G i).val.ρ g = 1
  rw [← fixes_iff_forall_ordinarySupport (g := g) (map_central φ e.property) (principal_map_idem φ)]
  have hfaith : Function.Injective (mapRingHom G φ) := by
    intro a b hab
    ext x
    apply hinj
    simpa only [coeff_mapRingHom] using congrArg (fun v : MonoidAlgebra ℂ G ↦ v.coeff x) hab
  rw [← map_of_basis φ g, ← map_mul, hfaith.eq_iff]

/-- **The principal block contains the trivial character.** Let $G$ be finite and let $R$
be a commutative Noetherian coefficient ring with a ring map $f:R\to\mathbb C$. The ordinary
trivial character belongs to the support of the integral principal idempotent.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, (13.14))][dade1971blocknotes]. -/
public theorem trivial_mem_principalBlock (φ : R →+* ℂ) : Irr.triv G ∈ principalBlock G φ := by
  apply trivial_mem_ordinarySupport (map_central φ (principalIdempotent R G).property)
    (principal_map_idem φ)
  classical
  have haug := (principal_spec R G).2.1
  have hv := congrArg φ haug
  simpa [lift_apply, Finsupp.sum_fintype] using hv

end Ordinary

end MathlibExt.GroupTheory.GlaubermanZStar
