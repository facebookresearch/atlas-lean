/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.Complement

/-!
# Frobenius groups with kernel and complement

The subgroup-based definition of a Frobenius group in Kourovka Notebook Problem 6.53 does not
assume finiteness. It also serves Problem 6.54 on infinite finitely generated Frobenius groups.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FrobeniusGroupShared

/-- **Frobenius group with given kernel and complement.** For subgroups $F$ and $H$ of a group $G$,
$G$ is a Frobenius group with kernel $F$ and complement $H$ (Kourovka 6.53) if $G = F \rtimes H$
(that is, $F$ is normal in $G$, $F \cap H = 1$ and $FH = G$), $F \ne 1$, $H \ne 1$,
$H \cap gHg^{-1} = 1$ for every $g \in G \setminus H$, and the non-trivial elements of $F$ are
exactly the elements of $G$ that lie in no conjugate $gHg^{-1}$ of $H$. -/
def IsFrobeniusGroup {G : Type*} [Group G] (F H : Subgroup G) : Prop :=
  F.Normal ∧ F ⊓ H = ⊥ ∧ F ⊔ H = ⊤ ∧ F ≠ ⊥ ∧ H ≠ ⊥ ∧
    (∀ g : G, g ∉ H → H ⊓ H.map (MulAut.conj g).toMonoidHom = ⊥) ∧
    ∀ x : G, (x ∈ F ∧ x ≠ 1) ↔ ∀ g : G, x ∉ H.map (MulAut.conj g).toMonoidHom

/-- **Frobenius groups from unique kernel conjugators.** Let `F` be a nontrivial normal subgroup
with nontrivial complement `H`. If each element outside `F` can be conjugated into `H` by a unique
element of `F`, then `F` and `H` are the kernel and complement of a Frobenius group. -/
theorem IsFrobeniusGroup.of_unique_kernel_conjugator {G : Type*} [Group G] {F H : Subgroup G}
    (hF : F.Normal) (hFH : F.IsComplement' H) (hF₀ : F ≠ ⊥) (hH₀ : H ≠ ⊥)
    (huniq : ∀ x ∉ F, ∃! f : F, (f : G)⁻¹ * x * f ∈ H) : IsFrobeniusGroup F H := by
  have hinf : F ⊓ H = ⊥ := hFH.disjoint.eq_bot
  have eq_one {x : G} (hxF : x ∈ F) (hxH : x ∈ H) : x = 1 := by
    have hx : x ∈ F ⊓ H := ⟨hxF, hxH⟩
    rwa [hinf, Subgroup.mem_bot] at hx
  refine ⟨hF, hinf, hFH.sup_eq_top, hF₀, hH₀, ?_, ?_⟩
  · intro g hg
    refine le_antisymm (fun x hx => ?_) bot_le
    apply Subgroup.mem_bot.mpr
    by_contra hx₁
    obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx.2
    change g * y * g⁻¹ = x at he
    obtain ⟨⟨f, k⟩, hfk, -⟩ := (Subgroup.isComplement'_def.mp hFH).existsUnique g
    change (f : G) * k = g at hfk
    have hfx : (f : G)⁻¹ * x * f ∈ H := by
      rw [← he, ← hfk, mul_inv_rev]
      have h : (f : G)⁻¹ * ((f : G) * k * y * ((k : G)⁻¹ * (f : G)⁻¹)) * f =
          (k : G) * y * (k : G)⁻¹ := by
        simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
      rw [h]
      exact H.mul_mem (H.mul_mem k.property hy) (H.inv_mem k.property)
    obtain ⟨f₀, _, hf₀⟩ := huniq x (fun hxF => hx₁ (eq_one hxF hx.1))
    have h1 : (1 : F) = f₀ := hf₀ 1 (by simpa using hx.1)
    have hff : f = 1 := (hf₀ f hfx).trans h1.symm
    exact hg (by rw [← hfk, hff]; simp)
  · intro x
    constructor
    · rintro ⟨hx, hx₁⟩ g h
      obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp h
      change g * y * g⁻¹ = x at he
      have hyF : y ∈ F := by
        have he' : g⁻¹ * x * (g⁻¹)⁻¹ = y := by
          rw [← he]
          simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
        exact he' ▸ hF.conj_mem x hx g⁻¹
      exact hx₁ (by simpa [eq_one hyF hy] using he.symm)
    · intro hx
      refine ⟨?_, ?_⟩
      · by_contra h
        obtain ⟨f, hf, -⟩ := huniq x h
        apply hx f
        refine ⟨(f : G)⁻¹ * x * f, hf, ?_⟩
        change (f : G) * ((f : G)⁻¹ * x * f) * (f : G)⁻¹ = x
        simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
      · rintro rfl
        exact hx 1 (Subgroup.one_mem _)

end MathlibExt.GroupTheory.FrobeniusGroupShared
