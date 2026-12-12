/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.NumberTheory.BinomidAverage
public import MathlibExt.NumberTheory.BinomidPartialSum
import MathlibExt.NumberTheory.BinomidIndexBinomidUpperAverageEqISup
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Init
import Mathlib.Data.Rat.Cast.Order

/-!
# Lex-minimal extensions satisfy the Average Condition

`IsLexMinimalExtension.binomidAverageCondition` shows every lex-minimal extension satisfies
the Average Condition.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Lemma 3
(`integers-2024-A53-lem-3`).
-/

namespace MetaMathlibExt

private theorem average_le_max_of_sum {η : ℕ → ℕ} {n a b : ℕ}
    (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = n)
    (hsum : ∑ i ∈ Finset.range n, η i
      = ∑ i ∈ Finset.range a, η i + ∑ i ∈ Finset.range b, η i) :
    binomidAverage η n ≤ max (binomidAverage η a) (binomidAverage η b) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha' : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb' : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  have hab' : (a : ℚ) + b = n := by exact_mod_cast hab
  set M : ℚ := max (binomidAverage η a) (binomidAverage η b) with hM
  have haM : binomidAverage η a ≤ M := le_max_left _ _
  have hbM : binomidAverage η b ≤ M := le_max_right _ _
  have h1 : ((∑ i ∈ Finset.range a, η i : ℕ) : ℚ) ≤ M * a := by
    have := (div_le_iff₀ ha').mp haM
    simpa [binomidAverage, mul_comm] using this
  have h2 : ((∑ i ∈ Finset.range b, η i : ℕ) : ℚ) ≤ M * b := by
    have := (div_le_iff₀ hb').mp hbM
    simpa [binomidAverage, mul_comm] using this
  have h3 : ((∑ i ∈ Finset.range n, η i : ℕ) : ℚ) ≤ M * n := by
    have hsum' : ((∑ i ∈ Finset.range n, η i : ℕ) : ℚ)
        = ((∑ i ∈ Finset.range a, η i : ℕ) : ℚ)
          + ((∑ i ∈ Finset.range b, η i : ℕ) : ℚ) := by
      exact_mod_cast hsum
    rw [hsum']
    calc ((∑ i ∈ Finset.range a, η i : ℕ) : ℚ)
          + ((∑ i ∈ Finset.range b, η i : ℕ) : ℚ)
        ≤ M * a + M * b := add_le_add h1 h2
      _ = M * n := by rw [← mul_add, ← hab']
  have := (div_le_iff₀ hn').mpr (by simpa [mul_comm] using h3)
  simpa [binomidAverage] using this

private theorem average_le_max_prefix {η : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hη : IsLexMinimalExtensionOf η m) {i₀ : ℕ}
    (hi₀max : ∀ x ∈ Finset.Icc 1 m, binomidAverage η x ≤ binomidAverage η i₀)
    (n : ℕ) (hn : 1 ≤ n) : binomidAverage η n ≤ binomidAverage η i₀ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hle : n ≤ m
    · exact hi₀max n (Finset.mem_Icc.mpr ⟨hn, hle⟩)
    · push Not at hle
      have hmn : m < n := hle
      have hrec := (isBinomidIndex_iff_partialSum η).2 m hη n hmn
      have hne : (Finset.Ico 1 n).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨k, hk_mem, hk_eq⟩ :=
        Finset.exists_mem_eq_sup (Finset.Ico 1 n) hne
          (fun k => ∑ i ∈ Finset.range (n - k), η i + ∑ i ∈ Finset.range k, η i)
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk_mem).1
      have hkn : k < n := (Finset.mem_Ico.mp hk_mem).2
      have hkn_le : k ≤ n := hkn.le
      have hnk_pos : 1 ≤ n - k := by omega
      have hnk_lt : n - k < n := by omega
      have hsum : ∑ i ∈ Finset.range n, η i
          = ∑ i ∈ Finset.range (n - k), η i + ∑ i ∈ Finset.range k, η i := by
        rw [hrec, hk_eq]
      have hab : (n - k) + k = n := Nat.sub_add_cancel hkn_le
      have hbound : binomidAverage η n
          ≤ max (binomidAverage η (n - k)) (binomidAverage η k) :=
        average_le_max_of_sum hn hnk_pos hk1 hab hsum
      have ih1 : binomidAverage η (n - k) ≤ binomidAverage η i₀ :=
        ih (n - k) hnk_lt hnk_pos
      have ih2 : binomidAverage η k ≤ binomidAverage η i₀ := ih k hkn hk1
      calc binomidAverage η n
          ≤ max (binomidAverage η (n - k)) (binomidAverage η k) := hbound
        _ ≤ binomidAverage η i₀ := max_le ih1 ih2

@[expose] public section

/-- **Lex-minimal extensions satisfy the Average Condition.** Every lex-minimal extension
satisfies the Average Condition.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Lemma 3
(`integers-2024-A53-lem-3`). -/
public theorem IsLexMinimalExtension.binomidAverageCondition {η : ℕ → ℕ}
    (hη : IsLexMinimalExtension η) : BinomidAverageCondition η := by
  obtain ⟨m, hηm⟩ := hη
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : IsBinomidIndex (fun _ => 0) := isBinomidIndex_const 0
    have hagree : ∀ i < 0, (fun _ => 0) i = η i := fun i hi => by omega
    rcases hηm.2 (fun _ => 0) hzero hagree with heq | ⟨j, _, hlt⟩
    · rw [heq]
      exact binomidAverageCondition_const 0
    · have hlt0 : η j < 0 := hlt
      omega
  · have hm : 1 ≤ m := by omega
    have hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    obtain ⟨i₀, hi₀mem, hi₀max⟩ :=
      Finset.exists_max_image (Finset.Icc 1 m) (binomidAverage η) hne
    have hi₀1 : 1 ≤ i₀ := (Finset.mem_Icc.mp hi₀mem).1
    have hub : ∀ n, 1 ≤ n → binomidAverage η n ≤ binomidAverage η i₀ :=
      fun n hn => average_le_max_prefix hm hηm hi₀max n hn
    refine ⟨i₀, hi₀1, ?_⟩
    rw [hηm.1.binomidUpperAverage_eq_iSup]
    exact le_antisymm (iSup₂_le fun n hn => EReal.coe_le_coe (Rat.cast_le.mpr (hub n hn)))
      (le_iSup₂ (f := fun i (_ : 1 ≤ i) => ((binomidAverage η i : ℝ) : EReal)) i₀ hi₀1)

end

end MetaMathlibExt
