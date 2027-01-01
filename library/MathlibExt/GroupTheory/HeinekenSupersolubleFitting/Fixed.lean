/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Generate
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Five-subgroups of automorphisms acting trivially on the center
-/

@[expose] public section

namespace HeinekenWitness

private def Long (K : Subgroup (MulAut P)) (h : ∀ g : K, g.val (zP 1) = zP 1) :
    SubMulAction K P where
  carrier := {v | v ^ 11 = zP 1}
  smul_mem' g v hv := by
    change (g.val v) ^ 11 = zP 1
    rw [← map_pow, show v ^ 11 = zP 1 from hv, h]

private def Short (K : Subgroup (MulAut P)) (h : ∀ g : K, g.val (zP 1) = zP 1)
    (v : P) (hfix : ∀ g : K, g.val v = v) : SubMulAction K P where
  carrier := {u | u ^ 11 = 1 ∧ diffWord (diffWord (diffWord u v) v) v = zP 1}
  smul_mem' g u hu := by
    obtain ⟨h₁, h₂⟩ := hu
    change (g.val u) ^ 11 = 1 ∧ diffWord (diffWord (diffWord (g.val u) v) v) v = zP 1
    constructor
    · rw [← map_pow, h₁, map_one]
    · simpa only [hom_diffWord, hfix g, h g] using congrArg g.val h₂

private theorem long_card (K : Subgroup (MulAut P)) (h : ∀ g : K, g.val (zP 1) = zP 1) :
    Nat.card (Long K h) = 11 ^ 4 := by
  let e : Long K h ≃ F × F × F × {t : R // red t = 1} :=
    ⟨fun v => (v.val.b, v.val.d, v.val.e, ⟨v.val.t, (long_iff (v := v.val)).mp v.property⟩),
      fun w => ⟨⟨w.1, w.2.1, w.2.2.1, w.2.2.2.val⟩, long_iff.mpr w.2.2.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hf : Nat.card F = 11 := by simp [F]
  have ht : Nat.card {t : R // red t = 1} = 11 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  rw [Nat.card_congr e]; simp only [Nat.card_prod, hf, ht]; decide

private theorem short_card (K : Subgroup (MulAut P)) (h : ∀ g : K, g.val (zP 1) = zP 1)
    (v : P) (hv : red v.t = 1) (hfix : ∀ g : K, g.val v = v) :
    Nat.card (Short K h v hfix) = 11 ^ 3 := by
  let e : Short K h v hfix ≃ F × F × {t : R // red t = 0} :=
    ⟨fun u => (u.val.d, u.val.e, ⟨u.val.t, ((short_iff (u := u) v hv).mp u.property).1⟩),
      fun w => ⟨⟨2, w.1, w.2.1, w.2.2.val⟩, (short_iff v hv).mpr ⟨w.2.2.property, rfl⟩⟩,
      fun u => Subtype.ext (P.ext ((short_iff (u := u) v hv).mp u.property).2.symm rfl rfl rfl),
      fun _ => rfl⟩
  have hf : Nat.card F = 11 := by simp [F]
  have ht : Nat.card {t : R // red t = 0} = 11 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  rw [Nat.card_congr e]; simp only [Nat.card_prod, hf, ht]; decide

private instance instFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A five-group of automorphisms fixing the central generator fixes a generating pair. -/
theorem five_subgroup_fix_z (K : Subgroup (MulAut P)) (hp : IsPGroup 5 K)
    (hz : ∀ g : K, g.val (zP 1) = zP 1) : K = ⊥ := by
  obtain ⟨v, hf⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (Long K hz)
    (by rw [long_card]; decide)
  have hv := (long_iff (v := v.val)).mp v.property
  have hvf (g : K) : g.val v.val = v.val := congrArg Subtype.val (hf g)
  obtain ⟨u, hf'⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (Short K hz v hvf)
    (by rw [short_card _ _ _ hv]; decide)
  obtain ⟨hu, hb⟩ := (short_iff (u := u) v hv).mp u.property
  apply eq_bot_iff.mpr
  intro g hg
  change g = 1
  let a : K := ⟨g, hg⟩
  have huf : a.val u.val = u.val := congrArg Subtype.val (hf' a)
  let E := g.toMonoidHom.eqLocus (MonoidHom.id P)
  have hE : E = ⊤ := normalized_generate hu hb hv E huf (hvf a)
  apply MulEquiv.ext
  intro x
  exact (show x ∈ E from hE.symm ▸ Subgroup.mem_top x)

end HeinekenWitness
