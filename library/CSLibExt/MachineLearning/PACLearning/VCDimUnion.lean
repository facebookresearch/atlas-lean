/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.Growth
import CSLibExt.MachineLearning.PACLearning.TraceCard
import Mathlib.Data.Nat.Choose.Sum

/-!
# The VC dimension of a union of two concept classes

For binary concept classes `C₁` and `C₂`, the union `C₁ ∪ C₂` has finite VC dimension if and only
if both classes do, and `vcDim (C₁ ∪ C₂) ≤ vcDim C₁ + vcDim C₂ + 1` (`vcDim_union_le`). The bound
is attained by the two constant classes (see the tests).

## Implementation notes

* Let `d₁ = vcDim C₁`, `d₂ = vcDim C₂` and `m = d₁ + d₂ + 2`. If the union shattered a set of at
  least `m` points, it would shatter a set `s` of exactly `m` points, so its trace family on `s`
  would contain all `2 ^ m` subsets of `s` (`setShatters_iff_card_traceFamily`). That trace
  family is contained in the union of the two trace families, so by Sauer's lemma
  (`card_traceFamily_le_sum_vcDim`) it has at most `∑_{k ≤ d₁} C(m, k) + ∑_{k ≤ d₂} C(m, k)`
  elements. By `C(m, k) = C(m, m - k)`, the second sum is
  `∑_{d₁ + 2 ≤ k ≤ m} C(m, k)`, so the total is `2 ^ m - C(m, d₁ + 1) < 2 ^ m`
  (`sum_choose_add_sum_choose_lt`).
* `vcDim` is a supremum in `ℕ`: it is `0` both when arbitrarily large finite sets are shattered and
  when no set is shattered (for example by the empty class). When one of the classes has infinite
  VC dimension, so does the union, and the bound holds because its left side is then `0`.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

variable {α : Type*}

-- `∑_{k ≤ d₁} C(m, k) + ∑_{k ≤ d₂} C(m, k) < 2 ^ m` for `m = d₁ + d₂ + 2`.
private theorem sum_choose_add_sum_choose_lt (d₁ d₂ : ℕ) :
    ∑ k ∈ Finset.Iic d₁, (d₁ + d₂ + 2).choose k + ∑ k ∈ Finset.Iic d₂, (d₁ + d₂ + 2).choose k <
      2 ^ (d₁ + d₂ + 2) := by
  set m := d₁ + d₂ + 2 with hm
  have hIic : ∀ d : ℕ, Finset.Iic d = Finset.range (d + 1) := fun d => by
    ext k; simp
  rw [hIic, hIic]
  -- split `range (m + 1)` at `d₁ + 1` and `d₁ + 2`
  have htot : ∑ k ∈ Finset.range (m + 1), m.choose k = 2 ^ m := Nat.sum_range_choose m
  have hsplit : ∑ k ∈ Finset.range (m + 1), m.choose k =
      ∑ k ∈ Finset.range (d₁ + 1), m.choose k + m.choose (d₁ + 1) +
        ∑ k ∈ Finset.Ico (d₁ + 2) (m + 1), m.choose k := by
    rw [← Finset.sum_range_add_sum_Ico _ (show d₁ + 1 ≤ m + 1 by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show d₁ + 1 < m + 1 by omega)]
    ring
  -- the upper tail is the reflected lower sum
  have htail : ∑ k ∈ Finset.Ico (d₁ + 2) (m + 1), m.choose k =
      ∑ k ∈ Finset.range (d₂ + 1), m.choose k := by
    rw [Finset.sum_Ico_eq_sum_range, show m + 1 - (d₁ + 2) = d₂ + 1 by omega,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < d₂ + 1 := Finset.mem_range.1 hk
    rw [show d₁ + 2 + (d₂ + 1 - 1 - k) = m - k by omega, Nat.choose_symm (by omega)]
  have hpos : 0 < m.choose (d₁ + 1) := Nat.choose_pos (by omega)
  omega

open scoped Classical in
-- The trace family of a union is contained in the union of the trace families.
private theorem traceFamily_union_subset (C₁ C₂ : ConceptClass α Bool) (s : Finset α) :
    traceFamily (C₁ ∪ C₂) s ⊆ traceFamily C₁ s ∪ traceFamily C₂ s := by
  classical
  intro t ht
  obtain ⟨c, hc, hct⟩ := mem_traceFamily.1 ht
  rcases hc with hc | hc
  · exact Finset.mem_union_left _ (mem_traceFamily.2 ⟨c, hc, hct⟩)
  · exact Finset.mem_union_right _ (mem_traceFamily.2 ⟨c, hc, hct⟩)

-- Every finite set shattered by the union of two finite-VC classes has at most
-- `vcDim C₁ + vcDim C₂ + 1` points.
private theorem card_le_of_setShatters_union {C₁ C₂ : ConceptClass α Bool}
    (h₁ : HasFiniteVCDim C₁) (h₂ : HasFiniteVCDim C₂) {W : Finset α}
    (hW : SetShatters (C₁ ∪ C₂) ↑W) : W.card ≤ vcDim C₁ + vcDim C₂ + 1 := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hsW, hs⟩ := Finset.exists_subset_card_eq (show vcDim C₁ + vcDim C₂ + 2 ≤ W.card by
    omega)
  have hss : SetShatters (C₁ ∪ C₂) ↑s := hW.subset (Finset.coe_subset.2 hsW)
  have hcard := setShatters_iff_card_traceFamily.1 hss
  have hle : (traceFamily (C₁ ∪ C₂) s).card ≤
      (traceFamily C₁ s).card + (traceFamily C₂ s).card :=
    (Finset.card_le_card (traceFamily_union_subset C₁ C₂ s)).trans (Finset.card_union_le _ _)
  have hS₁ := card_traceFamily_le_sum_vcDim h₁ s
  have hS₂ := card_traceFamily_le_sum_vcDim h₂ s
  rw [hs] at hS₁ hS₂ hcard
  have := sum_choose_add_sum_choose_lt (vcDim C₁) (vcDim C₂)
  omega

/-- **The VC dimension of a union of two concept classes.** Let $C_1$ and $C_2$ be binary
concept classes on a set $X$. A class $C$ shatters a set $W \subseteq X$ if every subset of $W$ is
the intersection of $W$ with the positive set of some concept in $C$; write $\mathrm{VC}(C)$ for the
largest size of a finite set shattered by $C$. Then:

1. $C_1 \cup C_2$ has finite VC dimension (the sizes of the finite sets it shatters are bounded) if
   and only if $C_1$ and $C_2$ both do;
2. $\mathrm{VC}(C_1 \cup C_2) \le \mathrm{VC}(C_1) + \mathrm{VC}(C_2) + 1$.

In Lean the VC dimension is a supremum in $\mathbb{N}$: it is $0$ both when arbitrarily large finite
sets are shattered and when no set is shattered (for example by the empty class). With this
convention item 2 holds for all classes.

Source: derived here. Background: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine
Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (not read; unverified). -/
theorem vcDim_union_le (C₁ C₂ : ConceptClass α Bool) :
    (HasFiniteVCDim (C₁ ∪ C₂) ↔ HasFiniteVCDim C₁ ∧ HasFiniteVCDim C₂) ∧
      vcDim (C₁ ∪ C₂) ≤ vcDim C₁ + vcDim C₂ + 1 := by
  have hmono : ∀ {C C' : ConceptClass α Bool}, C ⊆ C' → HasFiniteVCDim C' → HasFiniteVCDim C :=
    fun hCC' hC' => by
      obtain ⟨N, hN⟩ := hasFiniteVCDim_iff.1 hC'
      exact hasFiniteVCDim_iff.2 ⟨N, fun W hW => hN W (hW.superset hCC')⟩
  have hiff : HasFiniteVCDim (C₁ ∪ C₂) ↔ HasFiniteVCDim C₁ ∧ HasFiniteVCDim C₂ := by
    refine ⟨fun h => ⟨hmono Set.subset_union_left h, hmono Set.subset_union_right h⟩,
      fun ⟨h₁, h₂⟩ => hasFiniteVCDim_iff.2 ⟨_, fun W hW => card_le_of_setShatters_union h₁ h₂ hW⟩⟩
  refine ⟨hiff, ?_⟩
  by_cases h : HasFiniteVCDim C₁ ∧ HasFiniteVCDim C₂
  · refine csSup_le' ?_
    rintro _ ⟨W, rfl, hW⟩
    exact card_le_of_setShatters_union h.1 h.2 hW
  · have hu : ¬ HasFiniteVCDim (C₁ ∪ C₂) := fun hu => h (hiff.1 hu)
    rw [vcDim, Nat.sSup_of_not_bddAbove hu]
    exact Nat.zero_le _

end Cslib.MachineLearning.PACLearning
