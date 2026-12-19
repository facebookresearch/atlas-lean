/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Extrema of products of nonnegative real sets

The factors need not be intervals or contain their endpoints. Multiplication is continuous,
so products of limiting endpoints lie in the closure of the product set. Actual attainment
requires a separate argument because a zero factor can mask an unattained endpoint.
-/

public section

open Set Bornology
open scoped Pointwise

namespace Real

variable {s t : Set ℝ}

/-- **Supremum and infimum of products of nonnegative real sets.**
Let $S$ and $T$ be nonempty bounded sets of nonnegative real numbers. Their pointwise
product $P=\{xy:x\in S,\ y\in T\}$ is bounded, with $\sup P=(\sup S)(\sup T)$ and
$\inf P=(\inf S)(\inf T)$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.2, Exercise 1.2.10, p. 35, https://www.jirka.org/ra/. -/
theorem bounded_and_extrema_mul_of_nonneg (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : IsBounded s) (bt : IsBounded t) (sp : ∀ x ∈ s, 0 ≤ x) (tp : ∀ y ∈ t, 0 ≤ y) :
    IsBounded (s * t) ∧ sSup (s * t) = sSup s * sSup t ∧ sInf (s * t) = sInf s * sInf t := by
  have hlow : sInf s * sInf t ∈ lowerBounds (s * t) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_le_mul (csInf_le bs.bddBelow ha) (csInf_le bt.bddBelow hb) (le_csInf ht tp) (sp _ ha)
  have hhigh : sSup s * sSup t ∈ upperBounds (s * t) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_le_mul (le_csSup bs.bddAbove ha) (le_csSup bt.bddAbove hb) (tp _ hb)
      ((sp _ ha).trans (le_csSup bs.bddAbove ha))
  have bd : IsBounded (s * t) := isBounded_iff_bddBelow_bddAbove.mpr ⟨⟨_, hlow⟩, ⟨_, hhigh⟩⟩
  have corners {a b : ℝ} (ha : a ∈ closure s) (hb : b ∈ closure t) : a * b ∈ closure (s * t) :=
    map_mem_closure₂ (f := (· * ·)) continuous_mul ha hb (fun _ h₁ _ h₂ ↦ mul_mem_mul h₁ h₂)
  have hclup : closure (s * t) ⊆ Iic (sSup (s * t)) :=
    closure_minimal (fun _ h ↦ le_csSup bd.bddAbove h) isClosed_Iic
  have hcllo : closure (s * t) ⊆ Ici (sInf (s * t)) :=
    closure_minimal (fun _ h ↦ csInf_le bd.bddBelow h) isClosed_Ici
  have hi := corners (csSup_mem_closure hs bs.bddAbove) (csSup_mem_closure ht bt.bddAbove)
  have lo := corners (csInf_mem_closure hs bs.bddBelow) (csInf_mem_closure ht bt.bddBelow)
  exact ⟨bd, le_antisymm (csSup_le (hs.mul ht) hhigh) (hclup hi),
    le_antisymm (hcllo lo) (le_csInf (hs.mul ht) hlow)⟩

/-- **When a pointwise product contains its supremum.**
Let $S,T$ be nonempty bounded sets of nonnegative reals and $P$ their pointwise product.
Then $\sup P\in P$ if and only if either $\sup P=0$ or both $\sup S\in S$ and $\sup T\in T$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.2, Exercise 1.2.10, p. 35, https://www.jirka.org/ra/. The exercise asks for the supremum
formula, not its attainment. The attainment criterion and its zero case are derived here. -/
theorem sSup_mem_mul_iff_of_nonneg (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : IsBounded s) (bt : IsBounded t) (sp : ∀ x ∈ s, 0 ≤ x) (tp : ∀ y ∈ t, 0 ≤ y) :
    sSup (s * t) ∈ s * t ↔ sSup (s * t) = 0 ∨ sSup s ∈ s ∧ sSup t ∈ t := by
  obtain ⟨bd, he, _⟩ := bounded_and_extrema_mul_of_nonneg hs ht bs bt sp tp
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    by_cases hz : sSup (s * t) = 0
    · exact Or.inl hz
    · have hp : 0 < a * b := lt_of_le_of_ne (mul_nonneg (sp _ ha) (tp _ hb))
        (by simpa [hab] using Ne.symm hz)
      have ha' : 0 < a := lt_of_le_of_ne (sp _ ha) (by rintro rfl; simp at hp)
      have hb' : 0 < b := lt_of_le_of_ne (tp _ hb) (by rintro rfl; simp at hp)
      have hau := le_csSup bs.bddAbove ha
      have hbu := le_csSup bt.bddAbove hb
      have has : a = sSup s := by
        apply hau.eq_of_not_lt
        intro hlt
        exact ((mul_lt_mul_of_pos_right hlt hb').trans_le
          (mul_le_mul_of_nonneg_left hbu (ha'.le.trans hau))).ne (hab.trans he)
      have hbs : b = sSup t := by
        rw [has] at hab
        exact (mul_right_inj' (has ▸ ha'.ne')).mp (hab.trans he)
      exact Or.inr ⟨has ▸ ha, hbs ▸ hb⟩
  · rintro (hz | ⟨ha, hb⟩)
    · obtain ⟨z, hz'⟩ := hs.mul ht
      have hle := le_csSup bd.bddAbove hz'
      obtain ⟨a, ha, b, hb, rfl⟩ := hz'
      have hEq : a * b = sSup (s * t) := le_antisymm hle (hz ▸ mul_nonneg (sp _ ha) (tp _ hb))
      exact hEq ▸ mul_mem_mul ha hb
    · rw [he]; exact mul_mem_mul ha hb

/-- **When a pointwise product contains its infimum.**
Let $S,T$ be nonempty bounded sets of nonnegative reals and $P$ their pointwise product.
Then $\inf P\in P$ if and only if $0\in S$, $0\in T$, or both factor infima are attained:
$\inf S\in S$ and $\inf T\in T$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.2, Exercise 1.2.10, p. 35, https://www.jirka.org/ra/. The infimum formula is the exercise;
this characterization of attainment is derived here. -/
theorem sInf_mem_mul_iff_of_nonneg (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : IsBounded s) (bt : IsBounded t) (sp : ∀ x ∈ s, 0 ≤ x) (tp : ∀ y ∈ t, 0 ≤ y) :
    sInf (s * t) ∈ s * t ↔ 0 ∈ s ∨ 0 ∈ t ∨ sInf s ∈ s ∧ sInf t ∈ t := by
  obtain ⟨bd, _, he⟩ := bounded_and_extrema_mul_of_nonneg hs ht bs bt sp tp
  have hn : 0 ≤ sInf (s * t) := by rw [he]; exact mul_nonneg (le_csInf hs sp) (le_csInf ht tp)
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    by_cases hza : a = 0
    · exact Or.inl (hza ▸ ha)
    by_cases hzb : b = 0
    · exact Or.inr (.inl (hzb ▸ hb))
    have hb' := lt_of_le_of_ne (tp _ hb) (Ne.symm hzb)
    have has : sInf s = a := by
      apply (csInf_le bs.bddBelow ha).eq_of_not_lt
      intro hlt
      exact ((mul_le_mul_of_nonneg_left (csInf_le bt.bddBelow hb) (le_csInf hs sp)).trans_lt
        (mul_lt_mul_of_pos_right hlt hb')).ne (hab.trans he).symm
    have hbs : sInf t = b := by
      rw [has] at he
      exact (mul_right_inj' hza).mp (hab.trans he).symm
    exact Or.inr (.inr ⟨has ▸ ha, hbs ▸ hb⟩)
  · rintro (hz | hz | ⟨h₁, h₂⟩)
    · obtain ⟨b, hb⟩ := ht
      have hm : (0 : ℝ) ∈ s * t := by simpa using mul_mem_mul hz hb
      exact (le_antisymm (csInf_le bd.bddBelow hm) hn).symm ▸ hm
    · obtain ⟨a, ha⟩ := hs
      have hm : (0 : ℝ) ∈ s * t := by simpa using mul_mem_mul ha hz
      exact (le_antisymm (csInf_le bd.bddBelow hm) hn).symm ▸ hm
    · rw [he]; exact mul_mem_mul h₁ h₂

end Real
