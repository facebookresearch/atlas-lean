/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Twist
import Mathlib.Tactic

/-!
# Chains in a power quotient

For a full stage with `EScale`, finite balls and `128 ∣ n`, `ChainSix` passes to the power
quotient.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {G Q : Type} [Group G] [Group Q] {n : ℕ}

private theorem Chart.old_middle {A U V : Subgroup Q} [Finite A] {π : G →* Q}
    (D : Chart π n A) (hu : U ≤ A) (hv : V ≤ A)
    (ho : ∀ x ∈ U, Old π x) (ho' : ∀ x ∈ V, Old π x) {x y : Q} (hx : x ∈ U) (hy : y ∈ V) :
    ∃ F : Subgroup Q, Finite F ∧ U ⊓ V ≤ F ∧ EndOf F x ∧ EndOf F y ∧ ∀ z ∈ F, Old π z := by
  have hle : D.core ≤ A := fun z hz => (D.mem_core.mp hz).1
  have hfin : Finite D.core := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  have old : ∀ z ∈ D.core, Old π z := fun z hz => (D.old_iff (hle hz)).mpr
    (.inl (D.mem_core.mp hz).2)
  by_cases he : U ⊓ V ≤ D.core
  · exact ⟨D.core, hfin, he, D.end_core (hu hx) (ho x hx), D.end_core (hv hy) (ho' y hy), old⟩
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp (show ¬ ((U ⊓ V : Subgroup Q) : Set Q) ⊆ D.core from he)
  have hzu : z ∈ U := hz.1
  have hzv : z ∈ V := hz.2
  have hza := hu hzu
  have hz1 : D.tag z ≠ 1 := fun h => hz' (D.mem_core.mpr ⟨hza, h⟩)
  have hzold := ho z hzu
  have hend := D.end_core hza hzold
  obtain ⟨T, ht, hct, hzt, hT⟩ := two_cosets hend.act hend.sq
  have sub : ∀ W : Subgroup Q, W ≤ A → (∀ t ∈ W, Old π t) → z ∈ W → W ≤ T := by
    intro W hw hwo hzw t htw
    by_cases h0 : D.tag t = 1
    · exact hct (D.mem_core.mpr ⟨hw htw, h0⟩)
    have e := D.same (hw htw) hza (hwo _ htw) hzold (hwo _ (W.mul_mem htw hzw)) h0 hz1
    have hc : t * z⁻¹ ∈ D.core := by
      refine D.mem_core.mpr ⟨A.mul_mem (hw htw) (A.inv_mem hza), ?_⟩
      rw [D.mul (hw htw) (A.inv_mem hza), D.inv hza, e, mul_inv_cancel]
    simpa using T.mul_mem (hct hc) hzt
  have inside : ∀ t ∈ T, EndOf T t := fun t h => ⟨fun _ h' => T.mul_mem (T.mul_mem h h')
    (T.inv_mem h), T.mul_mem h h⟩
  have hut := sub U hu ho hzu
  have hvt := sub V hv ho' hzv
  refine ⟨T, ht, inf_le_left.trans hut, inside _ (hut hx), inside _ (hvt hy), ?_⟩
  intro t h
  rcases hT t h with h' | ⟨v, hv', rfl⟩
  · exact old t h'
  · rw [D.old_iff (A.mul_mem hza (hle hv')), D.mul hza (hle hv'), (D.mem_core.mp hv').2, mul_one]
    exact (D.old_iff hza).mp hzold

private theorem ShiftSix.law {A : Subgroup Q} {g x a b c d y : Q} (h : ShiftSix g x a b c d y)
    (ht : IsTame n A) (hg : g ∈ A) (ha : a ∈ A) : d = b * a⁻¹ * c := by
  have e : g ^ 3 * a * (g ^ 3)⁻¹ = (g * a * g⁻¹) * a⁻¹ * (g ^ 2 * a * (g ^ 2)⁻¹) :=
    congrArg Subtype.val (ht.conj_three ⟨a, ha⟩ ⟨g, hg⟩)
  have e2 : g ^ 2 * a * (g ^ 2)⁻¹ = c := by
    rw [← h.third, ← h.second]; simp [pow_two, mul_assoc]
  have e3 : g ^ 3 * a * (g ^ 3)⁻¹ = d := by
    rw [← h.fourth, ← e2, pow_succ' g 2, mul_inv_rev]; group
  rwa [e3, e2, h.second] at e

namespace EStageFull

variable {m : ℕ} {d : G → G → ℝ} {L Δ τ ρ : ℝ}
  (hS : EStageFull n L Δ τ d) (hC : EScale n L Δ τ ρ) [(rel d n L).Normal]
local notation "π" => QuotientGroup.mk' (rel d n L)
local notation "B" => G ⧸ rel d n L
include hS hC

private theorem chain_in_class (hn : n = 128 * m) (hchain : ChainSix G)
    {E : EAxisId d n L} [Finite (E.1.map π)] {g x a b c u y : B} (h : ShiftSix g x a b c u y)
    (hx : x ∈ E.1.map π) (ha : a ∈ E.1.map π) (hb : b ∈ E.1.map π) (hc : c ∈ E.1.map π)
    (hu : u ∈ E.1.map π) (hy : y ∈ E.1.map π) : u = b * a⁻¹ * c := by
  let A := E.1.map π
  obtain ⟨D⟩ := hS.chart_for hC (by omega) E
  by_cases hg : g ∈ A
  · exact h.law D.tame hg ha
  let e := MulAut.conj g
  let U := A ⊓ A.comap e.toMonoidHom
  let V := A ⊓ A.comap e.symm.toMonoidHom
  have pair : ∀ p q, p ∈ A → q ∈ A → g * p * g⁻¹ = q → p ∈ U ∧ q ∈ V := by
    intro p q hp hq eq
    change e p = q at eq
    exact ⟨⟨hp, show e p ∈ A by rwa [eq]⟩, hq, show e.symm q ∈ A by rwa [← eq, e.symm_apply_apply]⟩
  have h1 := pair _ _ hx ha h.first
  have h2 := pair _ _ ha hb h.second
  have h3 := pair _ _ hb hc h.third
  have h4 := pair _ _ hc hu h.fourth
  have h5 := pair _ _ hu hy h.last
  have ho : ∀ t ∈ U, Old π t := by
    rintro t ⟨ht, ht'⟩
    by_contra hn'
    have hm := hS.mem_class_of_not_old hC.toESConst (E := E) (g := g⁻¹) ht hn'
      (by rw [inv_inv]; exact ht')
    exact hg (inv_mem_iff.mp hm)
  have ho' : ∀ t ∈ V, Old π t := by
    rintro t ⟨ht, ht'⟩
    by_contra hn'
    exact hg (hS.mem_class_of_not_old hC.toESConst (E := E) (g := g) ht hn' ht')
  obtain ⟨F, hf, hle, hX, hY, hO⟩ := D.old_middle (U := U) (V := V) inf_le_left inf_le_left
    ho ho' h1.1 h5.2
  exact hS.chain_old_middle hC hn hchain h (hle ⟨h2.1, h1.2⟩) (hle ⟨h3.1, h2.2⟩)
    (hle ⟨h4.1, h3.2⟩) (hle ⟨h5.1, h4.2⟩) hX hY hO

/-- When `128 ∣ n` and balls are finite, the six-term chain condition passes to the quotient. -/
theorem chainSix_quotient (hn : n = 128 * m) (hproper : FiniteBalls d) (hchain : ChainSix G) :
    ChainSix B := by
  intro F hfin g x a b c u y h ha hb hc hu hx hy
  by_cases ho : ∀ z ∈ F, Old π z
  · exact hS.chain_old_middle hC hn hchain h ha hb hc hu hx hy ho
  obtain ⟨E, hE⟩ := hS.class_of_new hC ho
  obtain ⟨δ, -, he, -⟩ := hS.next_estage hC.toESConst hC.small
  have := hS.finite_class_image hC.toESConst he hproper E.2
  push Not at ho
  obtain ⟨z, hz, hne⟩ := ho
  have aux : ∀ t, EndOf F t → t ∈ E.1.map π := by
    intro t ht
    obtain ⟨T, hT, hft, htt, -⟩ := two_cosets ht.act ht.sq
    exact hS.le_of_new hC (E := E) (hft hz) (hE hz) hne htt
  exact hS.chain_in_class hC hn hchain (E := E) h (aux _ hx) (hE ha) (hE hb) (hE hc) (hE hu)
    (aux _ hy)

end EStageFull
end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
