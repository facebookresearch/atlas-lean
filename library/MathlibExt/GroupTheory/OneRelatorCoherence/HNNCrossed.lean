/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.FinitePresentation

/-!
# The crossed homomorphism of an HNN extension
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.Approx

open RelationModule

section Dedupe

universe u v

variable (K : Type u) [Field K] [CharZero K] {L : Type} [Group L] {E : Type v} [MulAction L E]

-- Variant of the crossed homomorphism criterion where edges may share an orbit, provided every
-- element moving one chosen edge to another lies in the vertex subgroup.
theorem isFinitelyPresented_of_crossed' [hLfg : Group.FG L] (c : L → FreeGroup E)
    (hc : ∀ a b, c (a * b) = c a * actHom a (c b))
    (L₀ : Subgroup L) (hL₀ : ∀ g, g ∈ L₀ ↔ c g = 1)
    (Λ : Set L) (hΛ : Λ.Finite) (ε : L → E) (hl : ∀ x ∈ Λ, c x = FreeGroup.of (ε x))
    (hmove : ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ g : L, g • ε x = ε y → g ∈ L₀)
    (hgen : Subgroup.closure ((L₀ : Set L) ∪ Λ) = ⊤)
    (hcoh : ∀ Q : Subgroup L, Q ≤ L₀ → Q.FG → Group.IsFinitelyPresented Q)
    (hfp : Module.FinitePresentation (MonoidAlgebra K L) (augIdeal K L)) :
    Group.IsFinitelyPresented L := by
  classical
  -- representatives of the orbits
  let orb : L → MulAction.orbitRel.Quotient L E := fun x => Quotient.mk _ (ε x)
  let O : Set (MulAction.orbitRel.Quotient L E) := orb '' Λ
  have hO : Finite O := hΛ.image _
  let N := Fintype.card (Fintype.ofFinite O).1.1
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin O
  choose rep hrep hrepo using fun o : O => o.2
  let l : Fin n → L := fun i => rep (eqv.symm i)
  have hlΛ : ∀ i, l i ∈ Λ := fun i => hrep _
  have hc1 : c 1 = 1 := (hL₀ 1).mp L₀.one_mem
  refine isFinitelyPresented_of_crossed K l (fun i => ε (l i)) c hc (fun i => hl _ (hlΛ i)) ?_ L₀
    hL₀ (fun i g hg => hmove _ (hlΛ i) _ (hlΛ i) g hg) ?_ hcoh hfp
  · intro i j g hg
    have h1 : orb (l i) = orb (l j) := by
      apply Quotient.sound
      change ε (l i) ∈ MulAction.orbit L (ε (l j))
      exact ⟨g⁻¹, by change g⁻¹ • ε (l j) = _; rw [← hg, inv_smul_smul]⟩
    have h2 : eqv.symm i = eqv.symm j := by
      apply Subtype.ext
      rw [← hrepo (eqv.symm i), ← hrepo (eqv.symm j)]
      exact h1
    exact eqv.symm.injective h2
  · rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro x (hx | hx)
    · exact Subgroup.subset_closure (Or.inl hx)
    · -- `x` is in the double coset of its representative
      let o : O := ⟨orb x, x, hx, rfl⟩
      let y := rep o
      have hy : y ∈ Λ := hrep o
      have hyr : y ∈ Set.range l := ⟨eqv o, by simp [l, y]⟩
      have horb : orb y = orb x := hrepo o
      obtain ⟨g, hg⟩ : ε x ∈ MulAction.orbit L (ε y) := by
        have h := Quotient.exact horb.symm
        exact h
      have hg' : g • ε y = ε x := hg
      have hgL : g ∈ L₀ := hmove y hy x hx g hg'
      have hxg : x⁻¹ * (g * y) ∈ L₀ := by
        rw [hL₀, hc, hc, (hL₀ g).mp hgL, one_mul, hl y hy, actHom_of, hg', ← hl x hx, ← hc,
          inv_mul_cancel, hc1]
      have hxeq : x = g * y * (x⁻¹ * (g * y))⁻¹ := by group
      rw [hxeq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl hgL))
        (Subgroup.subset_closure (Or.inr hyr)))
        (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl hxg)))

end Dedupe

section HNN

variable {H : Type*} [Group H] {A B : Subgroup H} (φ : A ≃* B)

-- The associated subgroup in the HNN extension, indexed by a single edge orbit.
def edgeSub (_ : Unit) : Subgroup (HNNExtension H A B φ) := B.map HNNExtension.of

-- Record the edge word alongside the element of the extension.
def hnnΘ : HNNExtension H A B φ →*
    SD (HNNExtension H A B φ) (Edge (edgeSub φ)) :=
  HNNExtension.lift ((SemidirectProduct.inr).comp HNNExtension.of)
    ⟨FreeGroup.of ⟨(), ((1 : HNNExtension H A B φ) : HNNExtension H A B φ ⧸ edgeSub φ ())⟩,
      HNNExtension.t⟩ (fun a => by
    simp only [MonoidHom.comp_apply]
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, mul_one, one_mul,
        actAut_apply, actHom_of,
        smul_one_coset (edgeSub φ) () _ (Subgroup.mem_map_of_mem _ (φ a).2)]
    · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
        SemidirectProduct.right_inr]
      exact HNNExtension.t_mul_of a)

private theorem hnnΘ_of (h : H) :
    hnnΘ φ (HNNExtension.of h) = SemidirectProduct.inr (HNNExtension.of h) := by
  simp [hnnΘ]

-- The stable letter records the edge based at the identity coset.
theorem hnnΘ_t : hnnΘ φ HNNExtension.t =
    ⟨FreeGroup.of ⟨(), ((1 : HNNExtension H A B φ) : HNNExtension H A B φ ⧸ edgeSub φ ())⟩,
      HNNExtension.t⟩ := by
  simp [hnnΘ]

private theorem hnnΘ_right (g : HNNExtension H A B φ) : (hnnΘ φ g).right = g := by
  have h : (SemidirectProduct.rightHom).comp (hnnΘ φ) = MonoidHom.id _ := by
    apply HNNExtension.hom_ext
    · apply MonoidHom.ext
      intro h
      simp [hnnΘ_of]
    · simp [hnnΘ_t]
  exact congrArg (fun F => F g) h

-- The crossed homomorphism given by the first component.
def hnnC (g : HNNExtension H A B φ) : FreeGroup (Edge (edgeSub φ)) := (hnnΘ φ g).left

-- The edge word of a product satisfies the crossed homomorphism identity.
theorem hnnC_mul (a b : HNNExtension H A B φ) :
    hnnC φ (a * b) = hnnC φ a * actHom a (hnnC φ b) := by
  rw [hnnC, map_mul, SemidirectProduct.mul_left, hnnΘ_right, actAut_apply]
  rfl

-- Elements coming from the base group have trivial edge word.
theorem hnnC_of (h : H) : hnnC φ (HNNExtension.of h) = 1 := by
  rw [hnnC, hnnΘ_of, SemidirectProduct.left_inr]

-- The elements with trivial edge word are exactly the image of the base group.
theorem mem_range_of_iff (g : HNNExtension H A B φ) :
    g ∈ (HNNExtension.of : H →* HNNExtension H A B φ).range ↔ hnnC φ g = 1 := by
  constructor
  · rintro ⟨h, rfl⟩
    exact hnnC_of φ h
  · intro hg
    set Q := (HNNExtension.of : H →* HNNExtension H A B φ).range
    have hBQ : ∀ i, ∀ b ∈ edgeSub φ i, b ∈ Q := by
      rintro _ _ ⟨b, _, rfl⟩
      exact ⟨b, rfl⟩
    have hconj : ∀ b : B, (HNNExtension.t : HNNExtension H A B φ)⁻¹ * HNNExtension.of (b : H) *
        HNNExtension.t = HNNExtension.of ((φ.symm b : A) : H) := by
      intro b
      have h := HNNExtension.t_mul_of (φ := φ) (φ.symm b)
      rw [MulEquiv.apply_symm_apply] at h
      rw [mul_assoc, ← h, inv_mul_cancel_left]
    have hBQ' : ∀ i, ∀ b ∈ edgeSub φ i, (HNNExtension.t)⁻¹ * b * HNNExtension.t ∈ Q := by
      rintro _ _ ⟨b, hb, rfl⟩
      exact ⟨_, (hconj ⟨b, hb⟩).symm⟩
    obtain ⟨q, W, hqW⟩ := exists_ev (I := Unit) Q Q.subtype (fun _ => HNNExtension.t) (by
      rw [eq_top_iff]
      rintro x -
      induction x using HNNExtension.induction_on with
      | of h => exact Subgroup.subset_closure (Or.inl ⟨⟨_, h, rfl⟩, rfl⟩)
      | t => exact Subgroup.subset_closure (Or.inr ⟨(), rfl⟩)
      | mul a b ha hb => exact Subgroup.mul_mem _ ha hb
      | inv a ha => exact Subgroup.inv_mem _ ha) g
    obtain ⟨q', hq'⟩ := exists_eq_of_left (fun _ : Unit => (HNNExtension.t : HNNExtension H A B φ))
      Q (edgeSub φ) Q.subtype (fun _ => HNNExtension.t) (hnnΘ φ)
      (by
        rintro ⟨_, h, rfl⟩
        exact hnnΘ_of φ h) (fun _ => hnnΘ_t φ) hBQ hBQ' (fun i b hb => by
          simp only [Subgroup.coe_subtype]
          group) W q (by rw [← hqW]; exact hg)
    rw [hqW, hq']
    exact q'.2

end HNN

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.Approx
