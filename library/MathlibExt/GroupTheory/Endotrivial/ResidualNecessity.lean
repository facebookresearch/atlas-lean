/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.ProjectiveComplement
public import MathlibExt.GroupTheory.Endotrivial.ResidualFlags
import MathlibExt.GroupTheory.Endotrivial.NormRestriction

/-!
# A necessary condition on the normalizer character

For a finite group and a field of prime characteristic p, the restriction
splitting at the normalizer of a nontrivial Sylow p-subgroup suffices to
annihilate the filtration. We take the matrix coefficient of the character
line and show that it composes on transports between nontrivial subgroups.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

/-- The one-dimensional `kN`-module `L` on which `g ∈ N` acts by the scalar `χ g`. -/
noncomputable def characterRep {k N : Type} [Field k] [Group N] (χ : N →* kˣ) : Rep k N :=
  Rep.of ((Algebra.lsmul k k k).toMonoidHom.comp ((Units.coeHom k).comp χ))

local notation:73 g:74 " ◃ " D:73 => Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj g)) D
local notation:max "N " D:max => Subgroup.normalizer (SetLike.coe (D : Subgroup _))

variable {G k : Type} [Group G] [Field k] {S D : Subgroup G} {p : ℕ}

private theorem kill_norm [Fintype G] (M : Rep.{0} k G)
    (A : Module.End k M) (hA : A ∈ LinearMap.range (M.ρ.linHom M.ρ).norm)
    (u : M) (v : M →ₗ[k] k) (hu : ∀ g, M.ρ g u = u)
    (hv : ∀ g x, v (M.ρ g x) = v x) (hc : (Fintype.card G : k) = 0) : v (A u) = 0 := by
  obtain ⟨T, rfl⟩ := hA
  simp [Representation.norm, LinearMap.sum_apply, Representation.linHom_apply, hu, hv,
    nsmul_eq_mul, hc]

variable [Fact p.Prime] [CharP k p]

/-- In characteristic `p` for a prime `p`, every character of the normalizer
of a p-subgroup into the field's units takes the value one on the subgroup. -/
theorem character_trivial (hs : IsPGroup p S) (χ : N S →* kˣ) (a : N S) (ha : (a : G) ∈ S) :
    χ a = 1 := by
  obtain ⟨i, hi⟩ := hs ⟨a, ha⟩
  have e : a ^ p ^ i = 1 := Subtype.ext (congrArg S.subtype hi)
  exact Endotrivial.unit_eq_one (p := p) (i := i) (by rw [← map_pow, e, map_one])


private theorem coefficient_mul (hs : IsPGroup p S) (M : Rep.{0} k G)
    [Fintype (N S)] (u : k →ₗ[k] M) (v : M →ₗ[k] k)
    (hu : ∀ a ∈ S, M.ρ a (u 1) = u 1) (hv : ∀ a ∈ S, ∀ x, v (M.ρ a x) = v x)
    (ht : LinearMap.id - u ∘ₗ v ∈ LinearMap.range
      (Representation.linHom (M.ρ.comp (N S).subtype) (M.ρ.comp (N S).subtype)).norm)
    (hd : D ≤ S) (hc : 1 < Nat.card D) (g h : G) (hg : g ◃ D ≤ S) (hh : (h * g) ◃ D ≤ S) :
    v (M.ρ (h * g) (u 1)) = v (M.ρ h (u 1)) * v (M.ρ g (u 1)) := by
  classical
  let E := g ◃ D
  let L := E.subgroupOf (N S)
  have hle : E ≤ N S := hg.trans Subgroup.le_normalizer
  have hcL : (Fintype.card L : k) = 0 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
      Endotrivial.card_conj, CharP.cast_eq_zero_iff k p]
    exact (hs.to_le hd).card_eq_or_dvd.resolve_left hc.ne'
  let T := Rep.res L.subtype (Rep.res (N S).subtype M)
  have hu' (a : L) : T.ρ a (M.ρ g (u 1)) = M.ρ g (u 1) := by
    have ha : (a.val : G) ∈ E := a.2
    obtain ⟨b, hb, he⟩ := ha
    change g * b * g⁻¹ = (a.val : G) at he
    change M.ρ (a.val : G) (M.ρ g (u 1)) = _
    rw [← he, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, map_mul,
      mul_apply_eq_comp, hu b (hd hb)]
  have hv' (a : L) (x : M) : v (M.ρ h (T.ρ a x)) = v (M.ρ h x) := by
    have ha : (a.val : G) ∈ E := a.2
    have he : h ◃ E ≤ S := (Endotrivial.conj_mul h g D).ge.trans hh
    have hmem : h * a.val.val * h⁻¹ ∈ S := he (Subgroup.mem_map_of_mem _ ha)
    have e := hv _ hmem (M.ρ h x)
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, map_mul, mul_apply_eq_comp] at e
    exact e
  have hl := Endotrivial.norm_restrict
    (Representation.linHom (M.ρ.comp (N S).subtype) (M.ρ.comp (N S).subtype)) L ht
  have e := kill_norm T (LinearMap.id - u ∘ₗ v) hl (M.ρ g (u 1)) (v ∘ₗ M.ρ h) hu' hv' hcL
  change v (M.ρ h (M.ρ g (u 1) - u (v (M.ρ g (u 1))))) = 0 at e
  rw [map_sub, map_sub, sub_eq_zero] at e
  rw [map_mul, mul_apply_eq_comp, e, mul_comm]
  simpa using (v ∘ₗ M.ρ h ∘ₗ u).map_smul (v (M.ρ g (u 1))) (1 : k)

/-- Suppose `S` is a nontrivial p-subgroup of a finite group and `k` is a
field of prime characteristic `p`. If a representation restricts to the
normalizer of `S` as a character line plus a projective object, then the
character kills `rhoInfty p S`. -/
theorem necessary [Finite G] (hs : IsPGroup p S) (hs' : S ≠ ⊥) (χ : N S →* kˣ)
    (M : Rep.{0} k G)
    (h : ∃ P : Rep.{0} k (N S), CategoryTheory.Projective P ∧
      Nonempty (Rep.res (N S).subtype M ≅ CategoryTheory.Limits.biprod (characterRep χ) P)) :
    rhoInfty p S ≤ χ.ker.map (N S).subtype := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨u, v, hu, hv, hid, ht⟩ := (Endotrivial.complement_iff _ _).mp h
  change k →ₗ[k] M at u
  change M →ₗ[k] k at v
  change ∀ a : N S, ∀ y : k, u ((χ a : k) * y) = M.ρ a (u y) at hu
  change ∀ a : N S, ∀ x : M, v (M.ρ a x) = (χ a : k) * v x at hv
  change ∀ y : k, v (u y) = y at hid
  have hu' (a : G) (ha : a ∈ S) : M.ρ a (u 1) = u 1 := by
    let n : N S := ⟨a, Subgroup.le_normalizer ha⟩
    have e := hu n 1
    rw [character_trivial hs χ n ha, Units.val_one, one_mul] at e
    exact e.symm
  have hv' (a : G) (ha : a ∈ S) (x : M) : v (M.ρ a x) = v x := by
    let n : N S := ⟨a, Subgroup.le_normalizer ha⟩
    have e := hv n x
    rw [character_trivial hs χ n ha, Units.val_one, one_mul] at e
    exact e
  let b (g : G) := v (M.ρ g (u 1))
  have mul : Endotrivial.TransportLaw S 1 b :=
    fun _ hd hc => coefficient_mul hs M u v hu' hv' ht hd hc
  have he (n : N S) : b n = (χ n : k) := by
    dsimp only [b]
    rw [hv, hid, mul_one]
  let w (g : G) := if h : b g = 0 then (1 : kˣ) else Units.mk0 (b g) h
  have val (D : Subgroup G) (hd : D ≤ S) (hc : 1 < Nat.card D) (g : G) (hg : g ◃ D ≤ S) :
      (w g : k) = b g := by
    have e := mul D hd hc g g⁻¹ hg (by rw [inv_mul_cancel, Endotrivial.conj_one]; exact hd)
    rw [inv_mul_cancel, show b 1 = 1 by simp [b, hid]] at e
    have hn : b g ≠ 0 := fun hz => one_ne_zero (e.trans (by rw [hz, mul_zero]))
    simp [w, hn]
  refine transport_kills_rho hs' w ?_ χ ?_
  · intro D hd hc g h hg hh
    have hmid : h ◃ g ◃ D ≤ S := (Endotrivial.conj_mul h g D).ge.trans hh
    apply Units.ext
    rw [Units.val_mul, val D hd hc _ hh, val D hd hc _ hg,
      val _ hg (by rw [Endotrivial.card_conj]; exact hc) h hmid, mul D hd hc g h hg hh]
  · intro n
    apply Units.ext
    exact (val S le_rfl (S.one_lt_card_iff_ne_bot.mpr hs') _
      (Subgroup.conjAct_pointwise_smul_iff.mpr n.2).le).trans (he n)

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
