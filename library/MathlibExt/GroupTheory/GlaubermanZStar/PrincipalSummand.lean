/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.BlockKernel
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Basic
import MathlibExt.GroupTheory.GlaubermanZStar.BlockInterpolation

/-!
# The principal summand of a finite group algebra

A maximal annihilator gives a least central idempotent of augmentation one.
Averaging over an odd normal subgroup is another such normalized idempotent, so that
subgroup fixes the principal summand. The coefficient pairing gives the reverse inclusion.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra IsLocalRing

private theorem exists_least_normalized {A R : Type*} [CommRing A] [CommRing R]
    [IsNoetherianRing A] (f : A →+* R) : ∃ e : A, IsIdempotentElem e ∧ f e = 1 ∧
      ∀ d : A, IsIdempotentElem d → f d = 1 → e * d = e := by
  let ann (a : A) : Ideal A := LinearMap.ker (LinearMap.mulLeft A a)
  let S : Set (Ideal A) := {I | ∃ a, IsIdempotentElem a ∧ f a = 1 ∧ I = ann a}
  have hS : S.Nonempty := ⟨ann 1, 1, by simp [IsIdempotentElem], map_one f, rfl⟩
  obtain ⟨I, ⟨e, he, hfe, hI⟩, hm⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) S hS
  subst I
  refine ⟨e, he, hfe, fun d hd hfd ↦ ?_⟩
  have hmem : ann (e * d) ∈ S := ⟨e * d, he.mul_of_commute (Commute.all ..) hd,
    by rw [map_mul, hfe, hfd, one_mul], rfl⟩
  have hle : ann e ≤ ann (e * d) := by
    intro x hx
    change e * x = 0 at hx
    change e * d * x = 0
    rw [mul_right_comm, hx, zero_mul]
  have heq := eq_of_le_of_not_lt hle (hm _ hmem)
  have hx : 1 - d ∈ ann (e * d) := by
    change e * d * (1 - d) = 0
    rw [mul_assoc, mul_sub, mul_one, hd.eq, sub_self, mul_zero]
  rw [← heq] at hx
  change e * (1 - d) = 0 at hx
  simpa only [mul_sub, mul_one, sub_eq_zero, eq_comm] using hx

/-- **Least central idempotent of augmentation one.** Let $R$ be a Noetherian commutative
ring and $G$ a finite group. In the center of $R[G]$ there exists an idempotent $e$ of
augmentation one such that $ed=e$ for every central idempotent $d$ of augmentation one.

Source: Principal summand construction related to [E. C. Dade, *Character Theory Pertaining
to Finite Simple Groups* (§13, proof of Proposition 13.28)][dade1971blocknotes]. -/
public theorem exists_principal_summand (R G : Type*) [CommRing R] [IsNoetherianRing R]
    [Group G] [Finite G] :
    ∃ e : Subalgebra.center R (MonoidAlgebra R G), IsIdempotentElem e ∧
      lift R R G 1 e.val = 1 ∧ ∀ d : Subalgebra.center R (MonoidAlgebra R G),
        IsIdempotentElem d → lift R R G 1 d.val = 1 → e * d = e := by
  let A := Subalgebra.center R (MonoidAlgebra R G)
  have instN : IsNoetherian R A := isNoetherian_of_injective A.val.toLinearMap Subtype.val_injective
  have instNA : IsNoetherianRing A := isNoetherian_of_tower R instN
  exact exists_least_normalized ((lift R R G 1).comp A.val).toRingHom

private theorem exists_normal_average {R G : Type*} [CommRing R] [Group G] (H : Subgroup G)
    [H.Normal] [Fintype H] (hunit : IsUnit (Fintype.card H : R)) :
    ∃ d : Subalgebra.center R (MonoidAlgebra R G), IsIdempotentElem d ∧
      lift R R G 1 d.val = 1 ∧ ∀ h : H, of R G h.val * d.val = d.val := by
  classical
  let s := ∑ h : H, of R G h.val
  have hfix (h : H) : of R G h.val * s = s := by
    simp only [s, Finset.mul_sum, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl
  have hc : s ∈ Subalgebra.center R (MonoidAlgebra R G) := by
    apply Subalgebra.mem_center_iff.mpr
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      simp only [s, Finset.mul_sum, Finset.sum_mul, ← map_mul]
      apply Fintype.sum_equiv (MulAut.conjNormal (H := H) g).toEquiv
      intro h
      change of R G (g * h.val) = of R G (g * h.val * g⁻¹ * g)
      rw [inv_mul_cancel_right]
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]
  obtain ⟨v, hv⟩ := hunit
  let d : Subalgebra.center R (MonoidAlgebra R G) :=
    ⟨(↑v⁻¹ : R) • s, (Subalgebra.center _ _).smul_mem hc _⟩
  have hd (h : H) : of R G h.val * d.val = d.val := by
    change _ * ((↑v⁻¹ : R) • s) = _
    rw [mul_smul_comm, hfix]
  refine ⟨d, ?_, ?_, hd⟩
  · apply Subtype.ext
    change ((↑v⁻¹ : R) • s) * d.val = d.val
    simp only [smul_mul_assoc, s, Finset.sum_mul, hd, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← hv, Units.inv_mul, one_smul]
  · change lift R R G 1 ((↑v⁻¹ : R) • s) = 1
    simp [s, ← hv]

/-- **Odd normal subgroups fix the principal summand.** Let $G$ be finite and $R$ a
commutative local ring of residue characteristic two. If a central element $e$ is fixed by
multiplication by every central idempotent of augmentation one, then every element of
every odd normal subgroup $H$ of $G$ fixes $e$ under left multiplication.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, proof of Proposition 13.28, (13.29))][dade1971blocknotes]. -/
public theorem odd_normal_le_principal_stabilizer {R G : Type*} [CommRing R] [IsLocalRing R]
    [CharP (ResidueField R) 2] [Group G] [Finite G] {e : Subalgebra.center R (MonoidAlgebra R G)}
    (hleast : ∀ d : Subalgebra.center R (MonoidAlgebra R G),
        IsIdempotentElem d → lift R R G 1 d.val = 1 → e * d = e)
    (H : Subgroup G) [H.Normal] (hord : Odd (Nat.card H)) : H ≤ leftStabilizer e.val := by
  classical
  let instH : Fintype H := Fintype.ofFinite H
  have hunit : IsUnit (Fintype.card H : R) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast, ne_eq, CharP.cast_eq_zero_iff (ResidueField R) 2, ← Nat.card_eq_fintype_card]
    exact hord.not_two_dvd_nat
  obtain ⟨d, hd, had, hfix⟩ := exists_normal_average H hunit
  have heq : d.val * e.val = e.val := congrArg Subtype.val ((mul_comm d e).trans (hleast d hd had))
  intro g hg
  change of R G g * e.val = e.val
  calc
    of R G g * e.val = of R G g * (d.val * e.val) := congrArg _ heq.symm
    _ = e.val := by rw [← mul_assoc, hfix ⟨g, hg⟩, heq]

/-- **Kernel of the principal summand.** Let $G$ be finite and $R$ a commutative Noetherian
local ring of residue characteristic two. There is a central idempotent $e$ of augmentation
one whose stabilizer under left multiplication is the largest normal subgroup of odd order:
it is normal of odd order and contains every normal subgroup of odd order. One can take the
least central idempotent of augmentation one.

Source: Group-algebra form of [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Proposition 13.28)][dade1971blocknotes]. -/
public theorem exists_principal_odd_kernel (R G : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CharP (ResidueField R) 2] [Group G] [Finite G] :
    ∃ e : Subalgebra.center R (MonoidAlgebra R G), IsIdempotentElem e ∧ lift R R G 1 e.val = 1 ∧
      (leftStabilizer e.val).Normal ∧ Odd (Nat.card (leftStabilizer e.val)) ∧
      ∀ H : Subgroup G, H.Normal → Odd (Nat.card H) → H ≤ leftStabilizer e.val := by
  obtain ⟨e, he, haug, hleast⟩ := exists_principal_summand R G
  obtain ⟨hn, ho⟩ := normal_odd_leftStabilizer e.property haug
  exact ⟨e, he, haug, hn, ho, fun H _ ↦ odd_normal_le_principal_stabilizer hleast H⟩

/-- **Central character values of the principal idempotent.** Let $R$ be a commutative local
ring, $A=Z(R[G])$ the center of a group algebra, and $(f_i:A\to R)$ a finite separating
family of $R$-algebra maps including augmentation $f_j$. Let $e$ be an idempotent of
augmentation one satisfying $ed=e$ for every idempotent $d$ of augmentation one. Then
$f_i(e)$ is one if $f_i$ and $f_j$ have the same reduction modulo the maximal ideal, and
zero otherwise.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, equation (11.14) and Proposition 11.15)][dade1971blocknotes]. -/
public theorem principal_idempotent_values {R G ι : Type*} [CommRing R] [IsLocalRing R]
    [Group G] [Finite ι] (f : ι → Subalgebra.center R (MonoidAlgebra R G) →ₐ[R] R) (j : ι)
    (hj : ∀ a, f j a = lift R R G 1 a.val) (hsep : Function.Injective (fun a ↦ fun i ↦ f i a))
    (e : Subalgebra.center R (MonoidAlgebra R G)) (he : IsIdempotentElem e)
    (ha : lift R R G 1 e.val = 1) (hleast : ∀ d : Subalgebra.center R (MonoidAlgebra R G),
      IsIdempotentElem d → lift R R G 1 d.val = 1 → e * d = e) (i : ι) :
    ((∀ a, residue R (f i a) = residue R (f j a)) → f i e = 1) ∧
      ((¬ ∀ a, residue R (f i a) = residue R (f j a)) → f i e = 0) := by
  constructor
  · intro hi
    have hu : IsUnit (f i e) := (residue_ne_zero_iff_isUnit _).mp <| by
      rw [hi e, hj, ha, map_one]
      exact one_ne_zero
    exact (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp <| by
      change f i e * f i e = f i e
      rw [← map_mul, he.eq]
  · intro hi
    obtain ⟨d, hd, hv⟩ := exists_residue_class_idempotent f j hsep
    have had : lift R R G 1 d.val = 1 := (hj d).symm.trans ((hv j).1 fun _ ↦ rfl)
    have h := congrArg (f i) (hleast d hd had).symm
    simpa only [map_mul, (hv i).2 hi, mul_zero] using h

end MathlibExt.GroupTheory.GlaubermanZStar
