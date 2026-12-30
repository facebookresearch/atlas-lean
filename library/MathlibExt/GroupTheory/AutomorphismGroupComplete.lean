/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# The automorphism group of a nonabelian simple group is complete

Conjugating the inner automorphism of `g` by an automorphism `α` gives the inner automorphism of
`α g`. If a group has trivial center, an automorphism is therefore determined by its action by
conjugation on the inner automorphisms. For a nonabelian simple group `S`, the inner automorphisms
and their image under an automorphism of `Aut(S)` are normal subgroups that do not commute, so they
meet, and simplicity gives that they are equal. An automorphism of `Aut(S)` then induces an
automorphism `α` of `S`, and it is the conjugation by `α`.
-/

namespace MulAut

/- Conjugating an inner automorphism by an automorphism applies the automorphism to the element. -/
private theorem mul_conj_mul_inv {G : Type*} [Group G] (α : MulAut G) (g : G) :
    α * conj g * α⁻¹ = conj (α g) := by
  ext x
  simp

/- If the center is trivial, conjugation is injective. -/
private theorem conj_injective {G : Type*} [Group G] (h : Subgroup.center G = ⊥) :
    Function.Injective (conj : G →* MulAut G) := by
  refine (injective_iff_map_eq_one _).mpr fun g hg => ?_
  rw [← Subgroup.mem_bot, ← h, Subgroup.mem_center_iff]
  exact fun x => (mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun hg x)).symm

/- The center of a nonabelian simple group is trivial. -/
private theorem center_eq_bot_of_isSimpleGroup {S : Type*} [Group S] [IsSimpleGroup S]
    (h : ∃ a b : S, a * b ≠ b * a) : Subgroup.center S = ⊥ := by
  obtain ⟨a, b, hab⟩ := h
  refine (Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center S)).resolve_right fun ht => hab ?_
  exact Subgroup.mem_center_iff.mp (ht ▸ Subgroup.mem_top b) a

/-- **The centralizer of the inner automorphisms of a centerless group.** Let $G$ be a group with
trivial center. In $\operatorname{Aut}(G)$, only the identity commutes with every inner
automorphism. In particular, $\operatorname{Aut}(G)$ has trivial center.

See also R. J. Apon, Aspects of automorphism towers, master's thesis, University of Leiden (2016)
(not read; unverified). This formalization makes no claim of independence or priority. -/
public theorem centralizer_range_conj_eq_bot {G : Type*} [Group G] (h : Subgroup.center G = ⊥) :
    Subgroup.centralizer ((conj : G →* MulAut G).range : Set (MulAut G)) = ⊥ ∧
      Subgroup.center (MulAut G) = ⊥ := by
  have h1 : Subgroup.centralizer ((conj : G →* MulAut G).range : Set (MulAut G)) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun α hα => MulEquiv.ext fun g => ?_
    apply conj_injective h
    rw [← mul_conj_mul_inv, ← Subgroup.mem_centralizer_iff.mp hα (conj g) ⟨g, rfl⟩,
      mul_inv_cancel_right]
    rfl
  exact ⟨h1, le_bot_iff.mp (h1 ▸ Subgroup.center_le_centralizer _)⟩

/-- **The inner automorphisms of a nonabelian simple group form a characteristic subgroup.** Let $S$
be a nonabelian simple group. Then every automorphism of $\operatorname{Aut}(S)$ maps the subgroup
$\operatorname{Inn}(S)$ of inner automorphisms onto itself.

See also R. J. Apon, Aspects of automorphism towers, master's thesis, University of Leiden (2016)
(not read; unverified). This formalization makes no claim of independence or priority. -/
public theorem characteristic_range_conj_of_isSimpleGroup {S : Type*} [Group S] [IsSimpleGroup S]
    (h : ∃ a b : S, a * b ≠ b * a) : (conj : S →* MulAut S).range.Characteristic := by
  have hZ := center_eq_bot_of_isSimpleGroup h
  have hN : (conj : S →* MulAut S).range.Normal := by
    refine ⟨?_⟩
    rintro _ ⟨g, rfl⟩ α
    exact ⟨α g, (mul_conj_mul_inv α g).symm⟩
  refine Subgroup.characteristic_iff_le_map.mpr fun φ => ?_
  have hN' : ((conj : S →* MulAut S).range.map φ.toMonoidHom).Normal := hN.map _ φ.surjective
  rcases Subgroup.Normal.eq_bot_or_eq_top
    (((conj : S →* MulAut S).range.map φ.toMonoidHom).comap conj) with h1 | h1
  · -- The two subgroups would commute, so the image would be trivial.
    exfalso
    have hd : Disjoint (conj : S →* MulAut S).range
        ((conj : S →* MulAut S).range.map φ.toMonoidHom) := by
      refine Subgroup.disjoint_def.mpr ?_
      rintro _ ⟨g, rfl⟩ hg
      rw [show g = 1 from (Subgroup.eq_bot_iff_forall _).mp h1 g hg, map_one]
    obtain ⟨g, hg⟩ := exists_ne (1 : S)
    refine hg (conj_injective hZ (φ.injective ?_))
    rw [map_one, map_one, ← Subgroup.mem_bot, ← (centralizer_range_conj_eq_bot hZ).1]
    refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
    exact Subgroup.commute_of_normal_of_disjoint _ _ hN hN' hd x _ hx ⟨_, ⟨g, rfl⟩, rfl⟩
  · rintro _ ⟨g, rfl⟩
    exact (h1 ▸ Subgroup.mem_top g : g ∈ Subgroup.comap conj _)

/-- **The automorphism group of a nonabelian simple group is complete.** Let $S$ be a nonabelian
simple group. Then $\operatorname{Aut}(S)$ has trivial center, and every automorphism of
$\operatorname{Aut}(S)$ is inner.

See also J. S. Milne, Group Theory, version 4.01 (2025) (not read; unverified), and R. J. Apon,
Aspects of automorphism towers, master's thesis, University of Leiden (2016) (not read;
unverified). This formalization makes no claim of independence or priority. -/
public theorem complete_mulAut_of_isSimpleGroup {S : Type*} [Group S] [IsSimpleGroup S]
    (h : ∃ a b : S, a * b ≠ b * a) :
    Subgroup.center (MulAut S) = ⊥ ∧ ∀ φ : MulAut (MulAut S), ∃ α : MulAut S, φ = conj α := by
  have hZ := center_eq_bot_of_isSimpleGroup h
  refine ⟨(centralizer_range_conj_eq_bot hZ).2, fun φ => ?_⟩
  -- The automorphism `α` of `S` that `φ` induces through `S ≃* Inn(S)`.
  let e := MonoidHom.ofInjective (conj_injective hZ)
  let α : MulAut S := e.trans <| (φ.subgroupMap _).trans <| (MulEquiv.subgroupCongr
    (Subgroup.characteristic_iff_map_eq.mp (characteristic_range_conj_of_isSimpleGroup h) φ)).trans
      e.symm
  have hα (g : S) : conj (α g) = φ (conj g) := congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨α, MulEquiv.ext fun β => MulEquiv.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := α.surjective x
  apply conj_injective hZ
  rw [← mul_conj_mul_inv, hα, ← map_inv, ← map_mul, ← map_mul, mul_conj_mul_inv, ← hα]
  simp

end MulAut
