/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import MathlibExt.GroupTheory.FrobeniusAction

/-!
# Frobenius actions and point stabilizers

The stabilizer of `g • x` is the conjugate by `g` of the stabilizer of `x`. In a transitive
action, to test whether the stabilizers of distinct points intersect trivially it suffices to
compare the stabilizer of one point with its conjugates.
-/

namespace MulAction

universe u v

/- In a transitive action, transport the intersection condition at one point to every pair. -/
private theorem frobenius_iff_stabilizer {G X : Type*} [Group G] [MulAction G X]
    [IsPretransitive G X] (x : X) :
    IsFrobenius G X ↔ stabilizer G x ≠ ⊥ ∧ stabilizer G x ≠ ⊤ ∧
      ∀ g : G, g ∉ stabilizer G x →
        stabilizer G x ⊓ (stabilizer G x).map (MulAut.conj g).toMonoidHom = ⊥ := by
  rw [isFrobenius_iff_stabilizer_inf_eq_bot]
  constructor
  · rintro ⟨hX, -, hs, hd⟩
    refine ⟨hs x, ?_, fun g hg => ?_⟩
    · obtain ⟨y, hy⟩ := exists_ne x
      obtain ⟨g, rfl⟩ := exists_smul_eq G x y
      exact fun he => hy (mem_stabilizer_iff.mp (he ▸ Subgroup.mem_top g))
    · rw [← stabilizer_smul_eq_stabilizer_map_conj]
      exact hd _ _ fun he => hg (mem_stabilizer_iff.mpr he.symm)
  rintro ⟨h₀, h₁, h⟩
  refine ⟨?_, inferInstance, ?_, ?_⟩
  · by_contra! hs
    exact h₁ ((Subgroup.eq_top_iff' _).mpr fun g => mem_stabilizer_iff.mpr (Subsingleton.elim _ _))
  · intro y
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact fun he => h₀ ((Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective).mp he)
  · intro y z hyz
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    obtain ⟨k, he⟩ := exists_smul_eq G x (g⁻¹ • z)
    rw [show z = g • k • x by rw [he, smul_inv_smul]] at hyz ⊢
    have hk : k ∉ stabilizer G x := fun e => hyz (by rw [mem_stabilizer_iff.mp e])
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj g,
      ← Subgroup.map_inf _ _ _ (MulAut.conj g).injective, stabilizer_smul_eq_stabilizer_map_conj,
      h k hk, Subgroup.map_bot]

/-- **The conjugate-intersection criterion for a Frobenius action.** A group $G$ admits a
Frobenius action if and only if it has a subgroup $1 < H < G$ such that $H ∩ gHg^{-1} = 1$ for
every $g$ outside $H$. Every point stabilizer of a Frobenius action has this property. Conversely,
the action on the left cosets of such an $H$ is Frobenius with stabilizer $H$ at the coset $H$.
The page states the criterion for finite groups, but the argument does not need finiteness.

See also P. Perumal, On the Theory of the Frobenius Groups, MSc thesis, University of
KwaZulu-Natal (2012) (not read; unverified), and D. A. Craven, Finite Group Theory, Hilary Term
2012 (not read; unverified). This formalization makes no claim of independence or priority. -/
public theorem isFrobenius_iff_exists_complement (G : Type u) [Group G] :
    let C := fun H : Subgroup G => H ≠ ⊥ ∧ H ≠ ⊤ ∧
      ∀ g : G, g ∉ H → H ⊓ H.map (MulAut.conj g).toMonoidHom = ⊥
    ((∃ (X : Type u) (_ : MulAction G X), IsFrobenius G X) ↔ ∃ H, C H) ∧
    (∀ (X : Type v) [MulAction G X], IsFrobenius G X → ∀ x : X, C (stabilizer G x)) ∧
    ∀ H, C H → IsFrobenius G (G ⧸ H) ∧ stabilizer G ((1 : G) : G ⧸ H) = H := by
  intro C
  have rev (H : Subgroup G) (h : C H) : IsFrobenius G (G ⧸ H) := by
    rw [frobenius_iff_stabilizer ((1 : G) : G ⧸ H), stabilizer_quotient]
    exact h
  refine ⟨⟨?_, ?_⟩, ?_, fun H h => ⟨rev H h, stabilizer_quotient H⟩⟩
  · rintro ⟨X, _, h⟩
    obtain ⟨x⟩ := h.1.to_nonempty
    have := h.2.1
    exact ⟨_, (frobenius_iff_stabilizer x).mp h⟩
  · rintro ⟨H, h⟩
    exact ⟨G ⧸ H, inferInstance, rev H h⟩
  · intro X _ h x
    have := h.2.1
    exact (frobenius_iff_stabilizer x).mp h

/-- **A Frobenius complement is self-normalizing.** In a Frobenius action the normalizer of each
point stabilizer is the stabilizer itself. The usual finite group hypothesis is unnecessary.

See also P. Perumal, On the Theory of the Frobenius Groups, MSc thesis, University of
KwaZulu-Natal (2012) (not read; unverified). This formalization makes no claim of independence
or priority. -/
public theorem IsFrobenius.normalizer_stabilizer {G X : Type*} [Group G] [MulAction G X]
    (h : IsFrobenius G X) (x : X) :
    Subgroup.normalizer (stabilizer G x : Set G) = stabilizer G x := by
  obtain ⟨-, -, hs, hd⟩ := isFrobenius_iff_stabilizer_inf_eq_bot.mp h
  refine le_antisymm (fun g hg => mem_stabilizer_iff.mpr ?_) Subgroup.le_normalizer
  by_contra hn
  have he : stabilizer G (g • x) = stabilizer G x :=
    (stabilizer_smul_eq_stabilizer_map_conj g x).trans
      (Subgroup.mem_normalizer_iff_map_conj_eq.mp hg)
  exact hs x (by simpa only [he, inf_idem] using hd _ _ hn)

/-- **Normal subgroups disjoint from a Frobenius complement.** In a Frobenius action, any normal
subgroup meeting a point stabilizer trivially lies in the Frobenius kernel: each of its elements
other than the identity fixes no point. As in the finite group case, only transitivity is needed.

See also P. Perumal, On the Theory of the Frobenius Groups, MSc thesis, University of
KwaZulu-Natal (2012) (not read; unverified). This formalization makes no claim of independence
or priority. -/
public theorem IsFrobenius.subset_kernel_of_disjoint_stabilizer {G X : Type*} [Group G]
    [MulAction G X] (h : IsFrobenius G X) (x : X) (L : Subgroup G) [L.Normal]
    (hL : L ⊓ stabilizer G x = ⊥) : (L : Set G) ⊆ {1} ∪ {g : G | ∀ y : X, g • y ≠ y} := by
  have := h.2.1
  intro l hl
  by_cases he : l = 1
  · exact .inl he
  refine .inr fun y hy => ?_
  obtain ⟨g, rfl⟩ := exists_smul_eq G x y
  have hm : g⁻¹ * l * g ∈ L ⊓ stabilizer G x := by
    refine ⟨Subgroup.Normal.conj_mem' ‹_› l hl g, mem_stabilizer_iff.mpr ?_⟩
    rw [mul_smul, mul_smul, hy, inv_smul_smul]
  rw [hL, Subgroup.mem_bot, mul_assoc, inv_mul_eq_one] at hm
  exact he (mul_right_cancel (hm.symm.trans (one_mul g).symm))

end MulAction
