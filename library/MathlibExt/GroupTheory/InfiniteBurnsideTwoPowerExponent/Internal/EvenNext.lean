/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenStrong
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# The quotient stage, exponent `2 ^ k`: the parity-free conditions

The rescaled distance uses the cones on `elemOf h` and makes no odd-exponent torsion assumption.

The stage estimates use `EStageFull` and `ESConst` unless otherwise indicated.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- For a chain of cost `c` and `0 ≤ t ≤ c`, some point has coned-off distances from the two ends
at most `t + 1` and `c - t + 2 * ρ + 2`, respectively. -/
private theorem split_chain {x z : Γ} {c t : ℝ} (hc : Chain d ρ (econes d n L) x z c)
    (ht : 0 ≤ t) (htc : t ≤ c) : ∃ m, edc d n L ρ x m ≤ t + 1 ∧
    edc d n L ρ m z ≤ c - t + 2 * ρ + 2 := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  induction hc with
  | nil =>
    refine ⟨x, ?_, ?_⟩ <;> unfold edc <;> rw [df_self H hρ] <;> linarith
  | @step y c z hc ih =>
    by_cases h : t ≤ c
    · obtain ⟨m, h1, h2⟩ := ih h
      refine ⟨m, h1, ?_⟩
      linarith [edc_tri (n := n) (L := L) H hρ m y z,
        df_le (C := econes d n L) H hρ y z]
    obtain ⟨m, h1, h2⟩ := hS.geo y z (t - c) (by linarith) (by linarith)
    rw [abs_le] at h1
    refine ⟨m, ?_, ?_⟩
    · linarith [df_le_of_chain H hρ hc, edc_tri (n := n) (L := L) H hρ x y m,
        df_le (C := econes d n L) H hρ y m]
    · linarith [df_le (C := econes d n L) H hρ m z]
  | @cone y z c E hE hy hz hc ih =>
    have h1 := df_le_cone (C := econes d n L) H hρ hE hy hz
    by_cases h : t ≤ c
    · obtain ⟨m, h2, h3⟩ := ih h
      exact ⟨m, h2, by linarith [edc_tri (n := n) (L := L) H hρ m y z]⟩
    exact ⟨y, by linarith [df_le_of_chain H hρ hc], by linarith⟩

/-- Coarse geodesics for the quotient distance. -/
theorem edq_geo {x y : Γ} {t : ℝ} (ht : 0 ≤ t) (hty : t ≤ edq d n L ρ x y) :
    ∃ m, |edq d n L ρ x m - t| ≤ 3 * ρ ∧
      edq d n L ρ x m + edq d n L ρ m y ≤ edq d n L ρ x y + 3 * ρ := by
  have H := hS.lhyp
  have hρ1 : 10 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  have hρ : 0 ≤ ρ := by linarith
  obtain ⟨k, hk, h1⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) x y one_pos
  obtain ⟨c, hc, h2⟩ := exists_lt_of_csInf_lt
    (s := {c | Chain d ρ (econes d n L) x (k * y) c}) ⟨_, .single x _⟩
    (show sInf _ < edc d n L ρ x (k * y) + 1 by unfold edc df; linarith)
  obtain ⟨m, h3, h4⟩ := hS.split_chain hC hc ht
    (hty.trans ((edq_le H hρ hk).trans (df_le_of_chain H hρ hc)))
  have h5 := edq_le_edc (n := n) (L := L) H hρ x m
  have h6 := edq_le (x := m) (z := y) H hρ hk
  have h7 := edq_tri (n := n) (L := L) H hρ x m y
  refine ⟨m, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · linarith

omit hC in
/-- The rescaled quotient distance descends to the quotient group. -/
private theorem descends (hρ : 0 ≤ ρ) [hN : (rel d n L).Normal] :
    ∃ δ : Γ ⧸ rel d n L → Γ ⧸ rel d n L → ℝ,
      ∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) = edq d n L ρ x y / (10 * ρ) := by
  have H := hS.lhyp
  let f := QuotientGroup.mk' (rel d n L)
  have hs : Function.Surjective f := QuotientGroup.mk_surjective
  let s := Function.surjInv hs
  have he : ∀ x, s (f x) * x⁻¹ ∈ rel d n L := by
    intro x
    apply (QuotientGroup.eq_one_iff _).1
    change f (s (f x) * x⁻¹) = 1
    rw [map_mul, map_inv, show f (s (f x)) = f x from Function.surjInv_eq hs _, mul_inv_cancel]
  refine ⟨fun x y => edq d n L ρ (s x) (s y) / (10 * ρ), fun x y => ?_⟩
  have a := edq_rel_left H hρ (he x) x (s (f y))
  have b := edq_rel_right H hρ (he y) x y
  rw [inv_mul_cancel_right] at a b
  exact congrArg (· / (10 * ρ)) (a.trans b)

/-- **The parity-free part of the step.** The rescaled quotient distance on the quotient by the
relators satisfies the conditions of `EStage`, and the quotient map contracts distances by `1 / 2`,
given scales with `τ (10 ρ) ≤ L / 4`. -/
theorem next_estage (hsmall : τ * (10 * ρ) ≤ L / 4) [hN : (rel d n L).Normal] :
    ∃ δ : Γ ⧸ rel d n L → Γ ⧸ rel d n L → ℝ, EStage n L Δ τ δ ∧
      (∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) = edq d n L ρ x y / (10 * ρ)) ∧
      ∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ d x y / 2 := by
  have H := hS.lhyp
  have hρ1 : 10 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  have hρ : 0 ≤ ρ := by linarith
  have hp : 0 < 10 * ρ := by linarith
  have hQ := hS.edq_hyp hC
  obtain ⟨δ, hδ⟩ := hS.descends (n := n) (L := L) hρ
  let f := QuotientGroup.mk' (rel d n L)
  have hf : Function.Surjective f := QuotientGroup.mk_surjective
  have he : ∀ x y, δ (f x) (f y) = edq d n L ρ x y / (10 * ρ) := hδ
  have hle : ∀ x y, δ (f x) (f y) ≤ d x y / 2 := by
    intro x y
    rw [he]
    exact (div_le_div_of_nonneg_right ((edq_le_edc H hρ x y).trans (df_le H hρ x y)) hp.le).trans
      (div_le_div_of_nonneg_left (H.hyp.nonneg x y) (by norm_num) (by linarith))
  refine ⟨δ, ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩, hδ, hle⟩
  · rintro x; obtain ⟨x, rfl⟩ := hf x; rw [he, hQ.self, zero_div]
  · intro x y; obtain ⟨x, rfl⟩ := hf x; obtain ⟨y, rfl⟩ := hf y; rw [he, he, hQ.symm]
  · intro x y z; obtain ⟨x, rfl⟩ := hf x; obtain ⟨y, rfl⟩ := hf y; obtain ⟨z, rfl⟩ := hf z
    rw [he, he, he, ← add_div]; exact div_le_div_of_nonneg_right (hQ.tri _ _ _) hp.le
  · intro a b c e
    obtain ⟨a, rfl⟩ := hf a; obtain ⟨b, rfl⟩ := hf b
    obtain ⟨c, rfl⟩ := hf c; obtain ⟨e, rfl⟩ := hf e
    simp only [he, ← add_div, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    rcases hQ.four a b c e with h | h
    · left; linarith
    · right; linarith
  · intro g x y
    obtain ⟨g, rfl⟩ := hf g; obtain ⟨x, rfl⟩ := hf x; obtain ⟨y, rfl⟩ := hf y
    rw [← map_mul, ← map_mul, he, he, edq_mul H hρ]
  · intro x y t ht hty
    obtain ⟨x, rfl⟩ := hf x; obtain ⟨y, rfl⟩ := hf y
    rw [he, le_div_iff₀ hp] at hty
    obtain ⟨m, a, b⟩ := hS.edq_geo hC (mul_nonneg ht hp.le) hty
    refine ⟨f m, ?_, ?_⟩
    · rw [he, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
      rw [abs_le] at a
      constructor <;> linarith
    · rw [he, he, he, ← add_div, div_add_one hp.ne']
      exact div_le_div_of_nonneg_right (by linarith) hp.le
  · intro R
    obtain ⟨g, hg⟩ := hS.edq_unbounded hC (R * (10 * ρ))
    refine ⟨f g, ?_⟩
    rw [← map_one f, he, lt_div_iff₀ hp]; exact hg
  · obtain ⟨a, b, ha, hb, hc⟩ := hS.exists_commutator hC
    refine ⟨f a, f b, ?_, ?_, fun h => hc ?_⟩
    · rw [← map_one f]; linarith [hle 1 a]
    · rw [← map_one f]; linarith [hle 1 b]
    · apply (QuotientGroup.eq_one_iff _).1
      change f (a * b * a⁻¹ * b⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, h.eq]; group
  · intro h; obtain ⟨g, rfl⟩ := hf h
    rcases hS.lox_quotient hC g with a | a
    · left; rw [← map_pow]; exact QuotientGroup.eq_one_iff _ |>.2 a
    right; intro q m; obtain ⟨q, rfl⟩ := hf q
    rw [← map_pow, ← map_mul, he, le_div_iff₀ hp]
    linarith [a q m, mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
