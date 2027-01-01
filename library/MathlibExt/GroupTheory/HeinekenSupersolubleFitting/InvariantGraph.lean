/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.LiftableQuotient
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakFixed

/-!
# Sylow-invariant copies in full preimages
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key
open Subgroup hiding commutator
open scoped Pointwise
variable {U : Type*} [CommGroup U]
private instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The graph of a homomorphism from `P` into the abelian factor. -/
abbrev graph (f : P →* U) := ((MonoidHom.id P).prod f).range
/-- The first coordinate subgroup in the product of `P` and a central factor. -/
abbrev first (U : Type*) [CommGroup U] := (MonoidHom.inl P U).range
/-- The automorphism orbit of the first coordinate subgroup in `P × U`. -/
abbrev graphs (U : Type*) [CommGroup U] := MulAction.orbit (MulAut (P × U)) (first U)

private def shear (f : P →* U) : MulAut (P × U) where
  toFun x := (x.1, f x.1 * x.2)
  invFun x := (x.1, (f x.1)⁻¹ * x.2)
  left_inv x := Prod.ext rfl (inv_mul_cancel_left _ _)
  right_inv x := Prod.ext rfl (mul_inv_cancel_left _ _)
  map_mul' x y := Prod.ext rfl (by change f (x.1 * y.1) * (x.2 * y.2) = _; rw [map_mul]; change _ =
    (f x.1 * x.2) * (f y.1 * y.2); ac_rfl)

private theorem in_orbit (f : P →* U) : graph f ∈ graphs U := by
  refine ⟨shear f, ?_⟩
  ext x; constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, Prod.ext rfl (mul_one _).symm⟩
  · rintro ⟨p, rfl⟩; exact ⟨(p, 1), ⟨p, rfl⟩, Prod.ext rfl (mul_one _)⟩

private theorem orbit_graph (S : graphs U) : ∃ f : P →* U, graph f = S.val := by
  obtain ⟨a, ha⟩ := S.property
  obtain ⟨e, _, he⟩ := projected_exact a
  let s := (MonoidHom.snd P U).comp (a.toMonoidHom.comp (MonoidHom.inl P U))
  let f := s.comp e.symm.toMonoidHom
  refine ⟨f, ?_⟩; rw [← ha]
  ext x; constructor
  · rintro ⟨p, rfl⟩; refine ⟨(e.symm p, 1), ⟨_, rfl⟩,
      Prod.ext ((he _).symm.trans (e.apply_symm_apply p)) rfl⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; refine ⟨e p, Prod.ext (he p) ?_⟩
    change s (e.symm (e p)) = _; rw [e.symm_apply_apply]; rfl

private theorem graph_eqv : Nonempty ((P →* U) ≃ graphs U) := by
  let g (f : P →* U) : graphs U := ⟨graph f, in_orbit f⟩
  refine ⟨Equiv.ofBijective g ⟨?_, fun S => (orbit_graph S).imp (fun _ h => Subtype.ext h)⟩⟩
  intro f t ht; apply MonoidHom.ext; intro p
  have he : graph f = graph t := congrArg Subtype.val ht
  have hm : (p, f p) ∈ graph t := he ▸ (show (p, f p) ∈ graph f from ⟨p, rfl⟩)
  obtain ⟨x, hx⟩ := hm; exact (congrArg Prod.snd hx).symm.trans (congrArg t (congrArg Prod.fst hx))

/-- The orbit of the first factor consists of graphs of homomorphisms into the elementary
central factor. Its order is an eleven-power, so a five-group fixes an actual graph. -/
theorem invariant_graph [Finite U] (hU : ∀ x : U, x ^ 11 = 1) {Q : Type*} [Group Q]
    (hQ : IsPGroup 5 Q) (a : Q →* MulAut (P × U)) : ∃ f : P →* U, ∀ g :
      Q, (graph f).map (a g).toMonoidHom = graph f := by
  let instAct : MulAction Q (graphs U) := MulAction.compHom _ a
  have hp : IsPGroup 11 (P →* U) := fun f => ⟨1, MonoidHom.ext (fun p => hU (f p))⟩
  have finHom : Finite (P →* U) := Finite.of_injective (fun f : P →* U => (f :
    P → U)) DFunLike.coe_injective
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have hc := (Nat.card_congr (graph_eqv (U := U)).some).symm.trans hn
  obtain ⟨x, hx⟩ := hQ.nonempty_fixed_point_of_prime_not_dvd_card (graphs U) (by
    rw [hc]; intro h; exact (by decide : ¬5 ∣ 11) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h))
  obtain ⟨f, hf⟩ := orbit_graph x
  exact ⟨f, fun g => hf.symm ▸ (congrArg Subtype.val (hx g) : (a g) • x.val = x.val)⟩

end HeinekenWitness.Copies
