/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Conjugation on a common orbit of two permutation groups -/

open scoped Pointwise
open MulAction

namespace Equiv.Perm

/-- **Conjugation and pointwise fixers.** Let $G$ be the symmetric or alternating group on
$n \ge 3$ points. Let $H,K \le G$ with $K$ normalizing $H$, and let $\Gamma$ be a common
orbit of $H$ and $K$ with at least three points. Suppose $Y \subseteq H$ has size $r \ge 1$
and generates a group transitive on ordered pairs of distinct points of $\Gamma$.
For every $B \subseteq K$, either $b c^{-1}$ fixes $\Gamma$ pointwise for some distinct
$b,c \in B$, or $|B|^{1/r} \le |(B^{-1} Y B) \cap H|$.

The hypotheses on $n$ and the choice of $G$ specify the ambient setting; the proof uses
the size bound on the orbit rather than on $n$, and does not distinguish the two groups.

Source: [H. A. Helfgott and Á. Seress, *On the diameter of permutation groups*
(§6, Lemma 6.1)][helfgottSeress2014diameter] (not read; unverified). -/
public theorem conjugation_creation_dichotomy {n : ℕ} (_hn : 3 ≤ n)
    {G : Subgroup (Perm (Fin n))} (_hG : G = ⊤ ∨ G = alternatingGroup (Fin n))
    {H K : Subgroup G} (hnorm : K ≤ Subgroup.normalizer H) {Γ : Set (Fin n)}
    (horbit : ∃ a, Γ = orbit H a ∧ Γ = orbit K a) (hΓ : 3 ≤ Γ.ncard)
    {Y : Set G} (hY : Y ⊆ H) {r : ℕ} (hcard : Y.ncard = r) (hr : 1 ≤ r)
    (hpairs : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → ∀ u ∈ Γ, ∀ v ∈ Γ, u ≠ v →
      ∃ g ∈ Subgroup.closure Y, g • x = u ∧ g • y = v) {B : Set G} (hB : B ⊆ K) :
    (∃ b ∈ B, ∃ c ∈ B, b ≠ c ∧ b * c⁻¹ ∈ fixingSubgroup G Γ) ∨
      (B.ncard : ℝ) ^ (1 / (r : ℝ)) ≤ ((B⁻¹ * Y * B ∩ (H : Set G)).ncard : ℝ) := by
  let X := B⁻¹ * Y * B ∩ (H : Set G)
  let f : B → Y → X := fun b y =>
    ⟨b.val⁻¹ * y.val * b.val,
      Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr b.property) y.property) b.property,
      (Subgroup.mem_normalizer_iff''.mp (hnorm (hB b.property)) y.val).mp (hY y.property)⟩
  by_cases hf : Function.Injective f
  · right
    have h : B.ncard ≤ X.ncard ^ r := by
      simpa only [Nat.card_fun, Nat.card_coe_set_eq, hcard] using Nat.card_le_card_of_injective f hf
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity)
      (by exact_mod_cast hr : (0 : ℝ) < r), Real.rpow_natCast]
    exact_mod_cast h
  left
  obtain ⟨b, c, heq, hne⟩ := Function.not_injective_iff.mp hf
  let d := b.val * c.val⁻¹
  refine ⟨b.val, b.property, c.val, c.property, fun h => hne (Subtype.ext h),
    (mem_fixingSubgroup_iff G).mpr ?_⟩
  have hcent : d ∈ Subgroup.centralizer (Subgroup.closure Y : Set G) := by
    rw [Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
    intro y hy
    have he : b.val⁻¹ * y * b.val = c.val⁻¹ * y * c.val :=
      congrArg Subtype.val (congrFun heq ⟨y, hy⟩)
    simpa only [d, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using
      congrArg (fun t => b.val * t * c.val⁻¹) he
  intro x hx
  have hdx : d • x ∈ Γ := by
    obtain ⟨a, -, ha⟩ := horbit
    rw [ha] at hx ⊢
    have hd : d ∈ K := K.mul_mem (hB b.property) (K.inv_mem (hB c.property))
    exact mem_orbit_of_mem_orbit (⟨d, hd⟩ : K) hx
  change d • x = x
  by_contra hmoved
  obtain ⟨z, hz, hout⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show ({d • x, x} : Set (Fin n)).ncard < Γ.ncard by rw [Set.ncard_pair hmoved]; exact hΓ)
  obtain ⟨g, hg, hmove, hfix⟩ := hpairs _ hdx _ hx hmoved _ hz _ hx (fun h => hout (Or.inr h))
  apply hout
  left
  rw [← hmove, ← mul_smul, Subgroup.mem_centralizer_iff.mp hcent g hg, mul_smul, hfix]

end Equiv.Perm
