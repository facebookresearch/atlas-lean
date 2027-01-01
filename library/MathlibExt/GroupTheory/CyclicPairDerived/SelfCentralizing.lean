/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicPairDerived.CyclicLine
public import MathlibExt.GroupTheory.CyclicPairDerived.Solvability
import Mathlib.Tactic

/-!
# Self-centralizing normal abelian subgroups

In a finite group satisfying `PairPowers`, a minimal nontrivial
normal subgroup is abelian by solvability and has prime exponent by
minimality. It contains a nontrivial cyclic subgroup normal in the
ambient group. Applying this argument in a quotient shows that a
maximal normal abelian subgroup is its own centralizer.
-/

open scoped IsMulCommutative
open Subgroup

namespace MathlibExt.GroupTheory.CyclicPairDerived

variable {G : Type*} [Group G]

/-- In a finite group satisfying `PairPowers` each nontrivial normal
subgroup contains a nontrivial cyclic subgroup normal in the whole group. -/
public theorem normal_cyclic [Finite G] (h : PairPowers G) (M : Subgroup G) [M.Normal]
    (hM : M ≠ ⊥) : ∃ K : Subgroup G, K ≤ M ∧ K ≠ ⊥ ∧ K.Normal ∧ IsCyclic K := by
  let S := {A : Subgroup G | A ≤ M ∧ A ≠ ⊥ ∧ A.Normal}
  obtain ⟨A, ⟨hle, hA, hn⟩, hmin⟩ := S.toFinite.exists_minimal ⟨M, le_rfl, hM, inferInstance⟩
  have := h.solvable
  have hc : A ≤ centralizer A := by
    have hd := Group.IsSolvable.commutator_lt_of_ne_bot hA
    rw [← commutator_eq_bot_iff_le_centralizer]
    by_contra he
    exact hd.not_ge (hmin ⟨hd.le.trans hle, he, inferInstance⟩ hd.le)
  have := le_centralizer_iff_isMulCommutative.mp hc
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ((A.one_lt_card_iff_ne_bot.mpr hA).ne')
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) p hd
  let B : Subgroup G :=
    { carrier := {a | a ∈ A ∧ a ^ p = 1}
      one_mem' := ⟨A.one_mem, one_pow p⟩
      inv_mem' := fun {a} ha ↦ ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩
      mul_mem' := fun {a b} ha hb ↦ by
        have hab : Commute a b := mem_centralizer_iff.mp (hc hb.1) a ha.1
        exact ⟨A.mul_mem ha.1 hb.1, by rw [hab.mul_pow, ha.2, hb.2, one_mul]⟩ }
  have hB : B.Normal := by
    constructor
    rintro a ⟨ha, he⟩ g
    exact ⟨Normal.conj_mem a ha g, by rw [conj_pow, he, mul_one, mul_inv_cancel]⟩
  have hb : B ≠ ⊥ := by
    have hm : x.val ∈ B := ⟨x.property, by
      rw [← hx]; exact congrArg Subtype.val (pow_orderOf_eq_one x)⟩
    intro he
    rw [he, mem_bot] at hm
    exact hp.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr (Subtype.ext hm)))
  have hAB : A ≤ B := hmin ⟨fun _ hy ↦ hle hy.1, hb, hB⟩ (fun _ hy ↦ hy.1)
  have := A.nontrivial_iff_ne_bot.mpr hA
  have ha (a : Additive A) : (p : ℤ) • a = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact congrArg Additive.ofMul (show a.toMul ^ p = 1 from
      Subtype.ext (hAB a.toMul.property).2)
  obtain ⟨K, hk, hrest⟩ := prime_cyclic h A hp ha
  exact ⟨K, hk.trans hle, hrest⟩

private theorem abelian_preimage (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (K : Subgroup (G ⧸ A)) [IsCyclic K]
    (hk : K ≤ (centralizer A).map (QuotientGroup.mk' A)) :
    IsMulCommutative (K.comap (QuotientGroup.mk' A)) := by
  let f := QuotientGroup.mk' A
  have hc : f.ker ≤ centralizer A := by
    rw [QuotientGroup.ker_mk']; exact le_centralizer_iff_isMulCommutative.mpr inferInstance
  have hl : K.comap f ≤ centralizer A :=
    (comap_mono hk).trans (comap_map_eq_self hc).le
  have hker : (f.subgroupComap K).ker ≤ center (K.comap f) := by
    intro z hz
    have hz' : z.val ∈ f.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hz)
    rw [QuotientGroup.ker_mk'] at hz'
    exact mem_center_iff.mpr fun g ↦
      Subtype.ext (mem_centralizer_iff.mp (hl g.property) _ hz').symm
  exact isMulCommutative_iff.mpr (commGroupOfCyclicCenterQuotient _ hker).mul_comm

/-- Every finite group satisfying `PairPowers` has a normal abelian
subgroup equal to its centralizer. -/
public theorem self_centralizing [Finite G] (h : PairPowers G) :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ centralizer A = A := by
  let S := {A : Subgroup G | A.Normal ∧ IsMulCommutative A}
  obtain ⟨A, ⟨hn, ha⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨⊥, inferInstance, inferInstance⟩
  refine ⟨A, hn, ha, le_antisymm ?_ (le_centralizer_iff_isMulCommutative.mpr ha)⟩
  let f := QuotientGroup.mk' A
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective A
  have he : f.ker = A := QuotientGroup.ker_mk' A
  suffices (centralizer A).map f = ⊥ from ((Subgroup.map_eq_bot_iff _).mp this).trans he.le
  have : ((centralizer A).map f).Normal := normal_centralizer.map _ hf
  by_contra hne
  obtain ⟨K, hk, hK, hnK, hcK⟩ := normal_cyclic (h.quotient A) _ hne
  have hl : K.comap f ≤ A := hmax ⟨normal_comap f, abelian_preimage A K hk⟩
    (he.ge.trans (ker_le_comap f K))
  exact hK ((map_comap_eq_self_of_surjective hf K).symm.trans
    ((Subgroup.map_eq_bot_iff _).mpr (hl.trans he.ge)))

end MathlibExt.GroupTheory.CyclicPairDerived
