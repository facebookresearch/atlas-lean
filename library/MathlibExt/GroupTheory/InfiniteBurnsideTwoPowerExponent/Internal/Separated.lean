/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Proper
import Mathlib.Tactic

/-!
# Separation of the two generators from the elementary subgroups

The two free generators witness `SeparatedPair`. In a full stage with `ESConst`, `SeparatedPair`
passes to the rescaled power quotient.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside DihedralGroup
open MathlibExt.GroupTheory.BoundedBurnsideProblem (wd)

variable {G : Type} [Group G] {n : ℕ} {d : G → G → ℝ} {L Δ τ ρ : ℝ}

/-- The third identity of a tame group evaluated at two elements. -/
def RelationThree (x y : G) : Prop :=
  y ^ 3 * x * (y ^ 3)⁻¹ = (y * x * y⁻¹) * x⁻¹ * (y ^ 2 * x * (y ^ 2)⁻¹)

/-- A pair in the unit ball witnessing failure of the third identity. -/
def SeparatedPair (d : G → G → ℝ) : Prop :=
  ∃ x y, d 1 x ≤ 1 ∧ d 1 y ≤ 1 ∧ ¬ RelationThree x y

/-- A canonical group satisfies the third identity. -/
private theorem IsCanonical.relationThree {E : Subgroup G} (hE : IsCanonical n E) {x y : G}
    (hx : x ∈ E) (hy : y ∈ E) : RelationThree x y := by
  obtain ⟨θ, -, P, _, ψ, hP, hψ⟩ := hE
  have di : ∀ a b : DihedralGroup 0, RelationThree a b := by
    rintro (i | i) (j | j) <;>
      simp only [RelationThree, pow_succ, pow_zero, one_mul, r_mul_r, r_mul_sr, sr_mul_r,
        sr_mul_sr, inv_r, inv_sr] <;> congr 1 <;> ring
  have h : RelationThree (⟨x, hx⟩ : E) ⟨y, hy⟩ := by
    unfold RelationThree
    apply mul_inv_eq_one.mp
    apply hψ
    · simp only [map_mul, map_inv, map_pow]
      exact mul_inv_eq_one.mpr (di _ _)
    · simp only [map_mul, map_inv, map_pow]
      exact mul_inv_eq_one.mpr (hP.conj_three _ _)
  exact congrArg Subtype.val h

/-- A separated pair cannot lie in any common canonical class. -/
theorem SeparatedPair.nonelem (h : SeparatedPair d)
    (hc : ∀ E : Subgroup G, IsEClass d n L E → IsCanonical n E) :
    ∃ a b : G, d 1 a ≤ 1 ∧ d 1 b ≤ 1 ∧ ∀ E : Subgroup G, IsEClass d n L E → a ∉ E ∨ b ∉ E := by
  obtain ⟨a, b, ha, hb, hn⟩ := h
  exact ⟨a, b, ha, hb, fun E hE => or_iff_not_imp_left.mpr fun h' h'' =>
    hn ((hc E hE).relationThree (not_not.mp h') h'')⟩

/-- The free generators are a separated pair. -/
theorem free_separatedPair : SeparatedPair wd := by
  have hgen (i : Fin 2) : wd 1 (FreeGroup.of i) ≤ 1 := by
    rw [wd, inv_one, one_mul, Nat.cast_le_one]
    exact (Group.Generators.wordLength_le_iff _ _).2
      ⟨[(i, true)], le_rfl, by simp [Group.Generators.wordProd]⟩
  refine ⟨FreeGroup.of 0, FreeGroup.of 1, hgen _, hgen _, ?_⟩
  intro h
  unfold RelationThree at h
  have := congrArg FreeGroup.toWord h
  revert this
  decide

/-- The free group admits both kinds of finite-subgroup realisations. -/
theorem free_realisations (n : ℕ) : Realisations n (FreeGroup (Fin 2)) := by
  have inj : ∀ F : Subgroup (FreeGroup (Fin 2)), Finite F → Function.Injective (1 : F →* Unit) := by
    intro F hF
    have key : ∀ x : F, x = 1 := by
      intro x
      obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
      apply Subtype.ext
      apply pow_left_injective hm.ne'
      simpa using congrArg Subtype.val he
    exact fun a b _ => (key a).trans (key b).symm
  exact ⟨fun F hF _ _ => ⟨Unit, _, 1, 1, IsTame.of_subsingleton, inj F hF,
    fun _ _ _ => Subsingleton.elim _ _⟩,
    fun F hF _ _ _ _ _ _ => ⟨Unit, _, 1, 1, 1, IsTame.of_subsingleton, inj F hF,
      fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ) [(rel d n L).Normal]
  {δ : G ⧸ rel d n L → G ⧸ rel d n L → ℝ}
  (he : ∀ x y : G, δ (QuotientGroup.mk x) (QuotientGroup.mk y) = edq d n L ρ x y / (10 * ρ))
include hS hC he

/-- Separation of a pair persists under a power quotient. -/
theorem separatedPair_quotient (h : SeparatedPair d) : SeparatedPair δ := by
  have H := hS.lhyp
  have hp : 1 < ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  have h0 : 0 ≤ ρ := by linarith
  let π := QuotientGroup.mk' (rel d n L)
  have short : ∀ x, d 1 x ≤ 1 → δ 1 (π x) ≤ 1 := by
    intro x hx
    rw [← map_one π, show δ (π 1) (π x) = _ from he 1 x, div_le_iff₀ (by linarith : 0 < 10 * ρ)]
    have hle := (edq_le_edc (n := n) (L := L) H h0 1 x).trans (df_le H h0 1 x)
    linarith
  obtain ⟨x, y, hx, hy, hn⟩ := h
  refine ⟨π x, π y, short x hx, short y hy, ?_⟩
  intro hπ
  let a := y ^ 3 * x * (y ^ 3)⁻¹
  let b := y * x * y⁻¹ * x⁻¹ * (y ^ 2 * x * (y ^ 2)⁻¹)
  have hk : a * b⁻¹ ∈ rel d n L := by
    apply (QuotientGroup.eq_one_iff _).1
    change π (a * b⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one]
    simp only [a, b, map_mul, map_inv, map_pow]; exact hπ
  have hfar := hS.rel_far hC 1 hk (fun e => hn (mul_inv_eq_one.mp e))
  rw [mul_one] at hfar
  have prod : ∀ u v, d 1 (u * v) ≤ d 1 u + d 1 v := by
    intro u v
    have t := H.hyp.tri 1 u (u * v)
    have e := H.inv u 1 v
    rw [mul_one] at e
    linarith
  have inv : ∀ u, d 1 u⁻¹ = d 1 u := by
    intro u
    have e := H.inv u 1 u⁻¹
    rwa [mul_one, mul_inv_cancel, H.hyp.symm, eq_comm] at e
  have h₂ : d 1 (y ^ 2) ≤ 2 := by rw [pow_two]; linarith [prod y y]
  have h₃ : d 1 (y ^ 3) ≤ 3 := by rw [pow_succ]; linarith [prod (y ^ 2) y]
  have ha : d 1 a ≤ 7 := by
    unfold a
    linarith [prod (y ^ 3) x, prod (y ^ 3 * x) (y ^ 3)⁻¹, inv (y ^ 3)]
  have hb : d 1 b ≤ 9 := by
    unfold b
    linarith [prod y x, prod (y * x) y⁻¹, prod (y * x * y⁻¹) x⁻¹, inv y, inv x,
      prod (y ^ 2) x, prod (y ^ 2 * x) (y ^ 2)⁻¹, inv (y ^ 2),
      prod (y * x * y⁻¹ * x⁻¹) (y ^ 2 * x * (y ^ 2)⁻¹)]
  linarith [prod a b⁻¹, inv b]

/-- The image of a class is finite if the original distance has finite balls. -/
theorem finite_class_image (h : FiniteBalls d) {E : Subgroup G} (hE : IsEClass d n L E) :
    Finite (E.map (QuotientGroup.mk' (rel d n L))) := by
  have H := hS.lhyp
  have hρ : 0 < ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  have hb := hS.finiteBalls_quotient hC he h
  let π := QuotientGroup.mk' (rel d n L)
  obtain ⟨p, hp⟩ := hS.cax_nonempty hC.toEConst hE
  have hfin : {g | δ (π p) (g * π p) ≤ 1}.Finite :=
    (hb (π p) 1).preimage (f := fun g => g * π p) (fun _ _ _ _ e => mul_right_cancel e)
  refine (hfin.subset (show (E.map π : Set _) ⊆ _ from ?_)).to_subtype
  rintro _ ⟨g, hg, rfl⟩
  change δ (π p) (π g * π p) ≤ 1
  rw [← map_mul, show δ (π p) (π (g * p)) = _ from he p (g * p), div_le_iff₀ (by positivity)]
  have hp' := (cax_conjS_iff (n := n) H (g := g)).2 hp
  rw [conjS_eq_of_mem hg] at hp'
  refine (edq_le_edc H hρ.le p (g * p)).trans ?_
  exact (df_le_cone H hρ.le (C := econes d n L) ⟨E, hE, rfl⟩ (hS.ax_of_cax hC.pos hp)
    (hS.ax_of_cax hC.pos hp')).trans (by linarith)

end EStageFull
end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
