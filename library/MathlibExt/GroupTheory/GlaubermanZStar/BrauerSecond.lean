/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.IntegralSignLift
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup

/-!
# The trace of a summand with zero Brauer projection

An integral sign lift can be averaged over the odd part and compressed to the given
idempotent. This gives a unit conjugating the projected action to its negative. The
argument works in every ordinary representation and uses no integral model for it.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra IsLocalRing Subgroup

variable {R G : Type*} [CommRing R] [IsLocalRing R] [Group G]

private noncomputable def act (R G : Type*) [CommRing R] [Group G] :
    G →* MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R G :=
  (domCongrAut (R := R) (A := R)).comp (MulAut.conj : G →* MulAut G)

omit [IsLocalRing R] in
private theorem act_mul (g : G) (a : MonoidAlgebra R G) :
    act R G g a * of R G g = of R G g * a := by
  induction a using MonoidAlgebra.induction_on with
  | of x =>
    change domCongr R R (MulAut.conj g) (of R G x) * of R G g = _
    rw [of_apply, domCongr_single]
    change of R G (g * x * g⁻¹) * of R G g = of R G g * of R G x
    rw [← map_mul, inv_mul_cancel_right, map_mul]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | smul r x hx => rw [map_smul, smul_mul_assoc, mul_smul_comm, hx]

omit [IsLocalRing R] in
private theorem act_fixed {g : G} {a : MonoidAlgebra R G} (hc : Commute (of R G g) a) :
    act R G g a = a := by
  apply (Group.isUnit g |>.map (of R G)).mul_right_cancel
  exact (act_mul g a).trans hc.eq

private theorem red_act (g : G) (a : MonoidAlgebra R G) :
    mapRingHom G (residue R) (act R G g a) =
      act (ResidueField R) G g (mapRingHom G (residue R) a) := by
  ext x
  change (mapRingHom G (residue R) (domCongr R R (MulAut.conj g) a)).coeff x =
    (domCongr (ResidueField R) (ResidueField R) (MulAut.conj g) _).coeff x
  simp only [coeff_mapRingHom, coeff_domCongr]

private theorem exists_twisted_lift [Finite G] [CharP (ResidueField R) 2] (z y : G)
    (hz : z ^ 4 = 1) (hy : Odd (orderOf y)) (hzy : Commute z y) (a : MonoidAlgebra R G)
    (hzA : Commute (of R G z) a) (hyA : Commute (of R G y) a)
    (hfix : ∀ g, MulAut.conj z g = g → residue R (a.coeff g) = 0) :
    ∃ b : MonoidAlgebra R G, mapRingHom G (residue R) b = mapRingHom G (residue R) a ∧
      of R G (z * y) * b = -(b * of R G (z * y)) := by
  classical
  have hcoeff (g : G) : a.coeff (MulAut.conj z g) = a.coeff g := by
    have h := congrArg (fun v : MonoidAlgebra R G ↦ v.coeff (MulAut.conj z g)) (act_fixed hzA).symm
    change _ = (domCongr R R (MulAut.conj z) a).coeff ((MulAut.conj z) g) at h
    simpa only [coeff_domCongr, MulEquiv.symm_apply_apply] using h
  obtain ⟨b, hb, hneg⟩ := exists_anti_lift z hz a hcoeff hfix
  change act R G z b = -b at hneg
  let H := zpowers y
  let instH : Fintype H := Fintype.ofFinite H
  let c := ∑ v : H, act R G v.val b
  have hc (v : H) : act R G v.val c = c := by
    rw [show c = _ from rfl, map_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft v)
    intro w
    change (act R G v.val * act R G w.val) b = act R G (v.val * w.val) b
    rw [map_mul]
  have hcy := hc ⟨y, mem_zpowers y⟩
  have hcz : act R G z c = -c := by
    simp only [c, map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp v.property
    have hv : Commute z v.val := hn ▸ hzy.zpow_right n
    have hh := congrArg (fun f : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R G ↦ f b)
      (hv.map (act R G)).eq
    exact hh.trans (by change act R G v.val (act R G z b) = _; rw [hneg, map_neg])
  refine ⟨c, ?_, ?_⟩
  · have hred (v : H) : mapRingHom G (residue R) (act R G v.val b) =
        mapRingHom G (residue R) a := by
      rw [red_act, hb, ← red_act]
      obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr v.property
      change y ^ n = v.val at hn
      rw [← hn, act_fixed (by rw [map_pow]; exact hyA.pow_left n)]
    rw [show c = _ from rfl, map_sum]
    simp only [hred, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, H,
      Nat.card_zpowers]
    obtain ⟨k, hk⟩ := hy
    have hzero (d : MonoidAlgebra (ResidueField R) G) : d + d = 0 := by
      ext x
      exact CharTwo.add_self_eq_zero (d.coeff x)
    rw [hk, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, hzero, smul_zero, zero_add]
  · have h := act_mul (z * y) c
    rw [map_mul (act R G)] at h
    change act R G z (act R G y c) * _ = _ at h
    rw [hcy, hcz, neg_mul] at h
    exact h.symm

/-- **Trace vanishing on the Brauer kernel at an element of order dividing four.** Let $R$
be a commutative local ring of residue characteristic two mapping to $\mathbb C$, and $G$ finite.
Suppose $z^4=1$, $y$ has odd order and commutes with $z$, and the idempotent $a\in R[G]$
commutes with both $z$ and $y$. If every coefficient of $a$ on $C_G(z)$ vanishes after
reduction, then the operator representing $zya$ has ordinary trace zero in every
finite-dimensional complex representation of $G$. The formal statement also allows spaces
with no finite basis: Lean defines the trace of every endomorphism of such a space to be zero.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Theorem 13.11, vanishing (13.13))][dade1971blocknotes]. -/
public theorem trace_zero_of_brauer_kernel [Finite G] [CharP (ResidueField R) 2]
    (φ : R →+* ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (z y : G) (hz : z ^ 4 = 1) (hy : Odd (orderOf y)) (hzy : Commute z y)
    (a : MonoidAlgebra R G) (ha : a * a = a) (hzA : Commute (of R G z) a)
    (hyA : Commute (of R G y) a) (hf : ∀ g, MulAut.conj z g = g → residue R (a.coeff g) = 0) :
    LinearMap.trace ℂ V (ρ (z * y) * ρ.asAlgebraHom (mapRingHom G φ a)) = 0 := by
  obtain ⟨b, hb, hflip⟩ := exists_twisted_lift z y hz hy hzy a hzA hyA hf
  let U := a * b * a + (1 - a)
  let F := mapRingHom G (residue R)
  have hU : IsUnit U := isUnit_of_reduction_one _ (by
    change F U = 1
    have hred : F b = F a := hb
    simp only [U, map_add, map_mul, hred, map_sub, map_one]
    rw [← map_mul, ha, ← map_mul, ha, add_sub_cancel])
  let X := of R G (z * y)
  have hX : Commute X a := by simpa only [X, map_mul] using hzA.mul_left hyA
  have hUA : U * a = a * b * a := by simp [U, add_mul, sub_mul, mul_assoc, ha]
  have hAU : a * U = a * b * a := by simp [U, mul_add, mul_sub, ← mul_assoc, ha]
  have hUX : U * (X * a) = -((X * a) * U) := by
    rw [hX.eq, ← mul_assoc, hUA, mul_assoc (a * b), hX.symm.eq, ← mul_assoc (a * b),
      mul_assoc a b X, show b * X = -(X * b) from neg_eq_iff_eq_neg.mp hflip.symm,
      mul_neg, neg_mul, mul_assoc X a U, hAU, ← mul_assoc a X, hX.symm.eq]
    simp only [mul_assoc]
  let L := ρ.asAlgebraHom.toRingHom.comp (mapRingHom G φ)
  let M := L (X * a)
  obtain ⟨u, hu⟩ := hU.map L
  have hcon : (u : Module.End ℂ V) * M * (↑u⁻¹ : Module.End ℂ V) = -M := by
    have h := congrArg L hUX
    simp only [map_mul, map_neg] at h
    change (u : Module.End ℂ V) * L (X * a) * (↑u⁻¹ : Module.End ℂ V) = -L (X * a)
    rw [hu, map_mul, h, ← hu, neg_mul, mul_assoc, Units.mul_inv, mul_one]
  have htr := LinearMap.trace_conj ℂ M u
  rw [hcon, map_neg] at htr
  have hzero : LinearMap.trace ℂ V M = 0 := by
    have ht : (2 : ℂ) * LinearMap.trace ℂ V M = 0 := by
      rw [two_mul, ← neg_eq_iff_add_eq_zero, htr]
    exact (mul_eq_zero.mp ht).resolve_left two_ne_zero
  simpa only [M, L, X, map_mul, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, of_apply, mapRingHom_single, map_one, Representation.asAlgebraHom_single,
    one_smul] using hzero

end MathlibExt.GroupTheory.GlaubermanZStar
