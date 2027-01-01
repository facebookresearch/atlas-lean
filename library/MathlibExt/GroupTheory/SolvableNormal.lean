/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimalNormal
public import MathlibExt.GroupTheory.CentreDerivedRankExtensionKourovka21Problem150
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Normal subgroups in finite solvable groups

A minimal nontrivial normal subgroup is abelian because its commutator subgroup is strictly
smaller. We apply this both to the group itself and to its nontrivial quotients.
-/

open Subgroup
open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted
  (IsMinimalNormal)
open MathlibExt.GroupTheory.CentreDerivedRankExtensionKourovka21Problem150Wanted
  (IsElementaryAbelian)

private theorem commutative_of_minimal {G : Type*} [Group G] [Group.IsSolvable G]
    {N : Subgroup G} (h : Minimal (fun K : Subgroup G => K.Normal ∧ K ≠ ⊥) N) :
    IsMulCommutative N := by
  have := h.prop.1
  apply commutator_self_eq_bot_iff.mp
  by_contra hn
  exact (Group.IsSolvable.commutator_lt_of_ne_bot h.prop.2).not_ge
    (h.le_of_le ⟨inferInstance, hn⟩ (commutator_le_self N))

open scoped IsMulCommutative in
/-- **Minimal normal subgroups of finite solvable groups are elementary abelian.**
Let $G$ be a finite solvable group. If $N$ is minimal among the nontrivial normal subgroups
of $G$, then $N$ is abelian of prime exponent and isomorphic to a direct product of $k$ cyclic
groups of order $p$ for some prime $p$ and $k\ge 1$. Such an $N$ already forces $G$ nontrivial.

See also P. J. Cameron, Notes on finite group theory, October 2013 (not read; unverified).
See also M. Kompatscher, Some notes on extended equation solvability and identity checking for
groups, arXiv:1808.07776v1 (not read; unverified).
See also K. Conrad, Subgroup series II (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem Subgroup.isElementaryAbelian_and_exists_equiv_of_isMinimalNormal
    {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (N : Subgroup G)
    (hN : IsMinimalNormal N) : IsElementaryAbelian N ∧
      ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ Nonempty (N ≃* (Fin k → Multiplicative (ZMod p))) := by
  have := hN.1
  have : Nontrivial N := (N.nontrivial_iff_ne_bot).mpr hN.2.1
  have : IsMulCommutative N := commutative_of_minimal ⟨⟨hN.1, hN.2.1⟩,
    fun K hK hle => ((hN.2.2 K hK.1 hle).resolve_left hK.2).ge⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show Nat.card N ≠ 1 from
    fun h => hN.2.1 (card_eq_one.mp h))
  have : Fact p.Prime := ⟨hp⟩
  -- The kernel of the power map is characteristic in N and nontrivial by Cauchy's theorem.
  let K := (powMonoidHom p : N →* N).ker
  have : K.Characteristic := characteristic_iff_le_comap.mpr fun e x hx => by
    change e x ^ p = 1
    rw [← map_pow, show x ^ p = 1 from hx, map_one]
  have hK : K ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
    have h : x ∈ K := show x ^ p = 1 from hx ▸ pow_orderOf_eq_one x
    intro he
    rw [he, mem_bot] at h
    rw [h, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have htop : K = ⊤ := by
    apply map_subtype_inj.mp
    rw [map_top, range_subtype]
    exact (hN.2.2 _ inferInstance (map_subtype_le K)).resolve_left
      (fun h => hK ((K.map_eq_bot_iff_of_injective N.subtype_injective).mp h))
  have hpow (x : N) : x ^ p = 1 := show x ∈ K from htop.symm ▸ mem_top x
  refine ⟨⟨fun x hx y hy => congrArg N.subtype (mul_comm (⟨x, hx⟩ : N) ⟨y, hy⟩),
    p, hp, fun x hx => congrArg N.subtype (hpow ⟨x, hx⟩)⟩, ?_⟩
  let : Module (ZMod p) (Additive N) := AddCommGroup.zmodModule (n := p) fun x =>
    congrArg Additive.ofMul (hpow x.toMul)
  have : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  let e := (Module.finBasis (ZMod p) (Additive N)).equivFun.toAddEquiv
  exact ⟨p, Module.finrank (ZMod p) (Additive N), hp,
    (Module.finrank_pos_iff_of_free ..).mpr inferInstance,
    ⟨e.toMultiplicativeRight.trans (MulEquiv.piMultiplicative fun _ => ZMod p)⟩⟩

/-- **A quotient criterion for solvability.**
A finite group $G$ is solvable if and only if for every proper normal subgroup $N$ of $G$,
$G/N$ has a nontrivial abelian normal subgroup. The abelian subgroup may be the entire quotient.
For nontrivial $G$ this includes $N=1$. For trivial $G$ there are no proper normal subgroups.

See also K. Conrad, Subgroup series I (not read; unverified).
See also K. Conrad, Subgroup series II (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem Group.isSolvable_iff_nontrivial_quotient_has_abelian_normal
    (G : Type*) [Group G] [Finite G] :
    Group.IsSolvable G ↔ ∀ (N : Subgroup G) [N.Normal], N ≠ ⊤ →
      ∃ A : Subgroup (G ⧸ N), A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  constructor
  · intro h N _ hn
    have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hn
    obtain ⟨A, ha⟩ := Set.Finite.exists_minimal
      (s := {A : Subgroup (G ⧸ N) | A.Normal ∧ A ≠ ⊥}) (Set.toFinite _)
      ⟨⊤, inferInstance, top_ne_bot⟩
    exact ⟨A, ha.prop.1, ha.prop.2, commutative_of_minimal ha⟩
  · intro h
    obtain ⟨N, hn⟩ := Set.Finite.exists_maximal
      (s := {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}) (Set.toFinite _)
      ⟨⊥, inferInstance, inferInstance⟩
    have := hn.prop.1
    have := hn.prop.2
    by_cases ht : N = ⊤
    · exact Group.isSolvable_of_surjective (MonoidHom.range_eq_top.mp
        (N.range_subtype.trans ht))
    obtain ⟨A, hA, ha, hc⟩ := h N ht
    let q := QuotientGroup.mk' N
    have hlt : N < A.comap q := by
      have hl := (comap_lt_comap_of_surjective (QuotientGroup.mk'_surjective N)).mpr
        (bot_lt_iff_ne_bot.mpr ha)
      rwa [MonoidHom.comap_bot, QuotientGroup.ker_mk'] at hl
    refine (hlt.not_ge (hn.le_of_ge ⟨inferInstance, ?_⟩ hlt.le)).elim
    apply Group.isSolvable_of_ker_le_range (inclusion hlt.le) (q.subgroupComap A)
    intro x hx
    have hx' : q (x : G) = 1 := congrArg A.subtype (MonoidHom.mem_ker.mp hx)
    exact ⟨⟨x, (QuotientGroup.eq_one_iff _).mp hx'⟩, rfl⟩
