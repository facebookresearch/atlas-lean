/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A counterexample to the Boolean factor-pair count bound

The support of the product of two Boolean polynomials is the sumset of their supports.
With the first support fixed to `{0, 1}`, adding it to a union of two separated intervals
can add exactly two elements. Holding the last endpoint fixed still leaves three
independently variable endpoints, giving a cubic-size family.
-/

open Finset Pointwise

namespace AdditiveCombinatorics.BooleanFactorPairs

private abbrev Indices := Fin 16384 × Fin 16384 × Fin 16384

private def leftStart (t : Indices) : ℕ := t.1
private def leftEnd (t : Indices) : ℕ := 16384 + t.2.1
private def rightStart (t : Indices) : ℕ := 32769 + t.2.2

private def support (t : Indices) : Finset ℕ :=
  Icc (leftStart t) (leftEnd t) ∪ Icc (rightStart t) 65535

private theorem endpoints (t : Indices) :
    leftStart t < 16384 ∧ 16384 ≤ leftEnd t ∧ leftEnd t < 32768 ∧
      32769 ≤ rightStart t ∧ rightStart t ≤ 65535 := by
  have ha := t.1.isLt
  have hb := t.2.1.isLt
  have hc := t.2.2.isLt
  dsimp [leftStart, leftEnd, rightStart]
  omega

private theorem support_injective : Function.Injective support := by
  intro s t h
  obtain ⟨hs₁, hs₂, hs₃, hs₄, hs₅⟩ := endpoints s
  obtain ⟨ht₁, ht₂, ht₃, ht₄, ht₅⟩ := endpoints t
  have mem (a : ℕ) :
      ((leftStart s ≤ a ∧ a ≤ leftEnd s) ∨ (rightStart s ≤ a ∧ a ≤ 65535)) ↔
      ((leftStart t ≤ a ∧ a ≤ leftEnd t) ∨ (rightStart t ≤ a ∧ a ≤ 65535)) := by
    simpa only [support, Finset.mem_union, Finset.mem_Icc] using
      (Iff.of_eq (congrArg (fun B : Finset ℕ => a ∈ B) h))
  have ha₁ := (mem (leftStart s)).mp (Or.inl ⟨le_rfl, by omega⟩)
  have ha₂ := (mem (leftStart t)).mpr (Or.inl ⟨le_rfl, by omega⟩)
  have hb₁ := (mem (leftEnd s)).mp (Or.inl ⟨by omega, le_rfl⟩)
  have hb₂ := (mem (leftEnd t)).mpr (Or.inl ⟨by omega, le_rfl⟩)
  have hc₁ := (mem (rightStart s)).mp (Or.inr ⟨le_rfl, hs₅⟩)
  have hc₂ := (mem (rightStart t)).mpr (Or.inr ⟨le_rfl, ht₅⟩)
  have ha : leftStart s = leftStart t := by omega
  have hb : leftEnd s = leftEnd t := by omega
  have hc : rightStart s = rightStart t := by omega
  refine Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · dsimp [leftEnd] at hb; omega
  · dsimp [rightStart] at hc; omega

private theorem add_zero_one_Icc {a b : ℕ} (h : a ≤ b) :
    ({0, 1} : Finset ℕ) + Icc a b = Icc a (b + 1) := by
  ext j
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases hx with rfl | rfl <;> omega
  · intro hj
    by_cases hb : j ≤ b
    · exact ⟨0, Or.inl rfl, j, ⟨hj.1, hb⟩, zero_add _⟩
    · exact ⟨1, Or.inr rfl, b, ⟨h, le_rfl⟩, by omega⟩

private theorem disjoint_Icc_of_lt {a b c d : ℕ} (h : b < c) :
    Disjoint (Icc a b : Finset ℕ) (Icc c d) := by
  rw [Finset.disjoint_left]
  simp only [Finset.mem_Icc]
  intro x hx hy
  omega

private theorem support_add_card (t : Indices) :
    (({0, 1} : Finset ℕ) + support t).card = (support t).card + 2 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := endpoints t
  rw [support, Finset.add_union, add_zero_one_Icc (show leftStart t ≤ leftEnd t by omega),
    add_zero_one_Icc h₅, Finset.card_union_of_disjoint (disjoint_Icc_of_lt (show
      leftEnd t + 1 < rightStart t by omega)),
    Finset.card_union_of_disjoint (disjoint_Icc_of_lt (show leftEnd t < rightStart t by omega))]
  simp only [Nat.card_Icc]
  omega

private def family (t : Indices) : Finset ℕ × Finset ℕ := ({0, 1}, support t)

private def qualifying : Set (Finset ℕ × Finset ℕ) :=
  {p | 0 ∈ p.1 ∧ 1 ∈ p.1 ∧ (∀ x ∈ p.1, x ≤ 1) ∧ 65535 ∈ p.2 ∧
    (∀ y ∈ p.2, y ≤ 65535) ∧ ((p.1 + p.2).card : ℝ) ≤ p.1.card + p.2.card + 1 / 4}

private theorem family_mem (t : Indices) : family t ∈ qualifying := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := endpoints t
  refine ⟨by simp [family], by simp [family], ?_, ?_, ?_, ?_⟩
  · change ∀ x ∈ ({0, 1} : Finset ℕ), x ≤ 1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) <;> decide
  · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨h₅, le_rfl⟩)
  · intro x hx
    change x ∈ support t at hx
    simp only [support, Finset.mem_union, Finset.mem_Icc] at hx
    omega
  · change ((({0, 1} : Finset ℕ) + support t).card : ℝ) ≤
        (({0, 1} : Finset ℕ).card : ℝ) + (support t).card + 1 / 4
    rw [support_add_card t, show ({0, 1} : Finset ℕ).card = 2 by decide]
    push_cast
    linarith

private theorem qualifying_finite : qualifying.Finite := by
  refine (Finset.finite_toSet ((Icc 0 1).powerset ×ˢ (Icc 0 65535).powerset)).subset ?_
  intro p hp
  obtain ⟨_, _, hA, _, hB, _⟩ := hp
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_Icc, Nat.zero_le, true_and]
  exact ⟨hA, hB⟩

private theorem claimed_rhs : (65536 : ℝ) ^ (2 * (1 / 4 : ℝ) + 2) * 2 ^ (1 : ℕ) =
    2199023255552 := by
  have he : (2 * (1 / 4 : ℝ) + 2) = 5 / 2 := by norm_num
  have hp : (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) := by norm_num
  rw [he, hp, ← Real.rpow_natCast (2 : ℝ) 16, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
  rw [show (↑(16 : ℕ) : ℝ) * (5 / 2) = (↑(40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- **A counterexample to the small-sumset bound for Boolean factor pairs.** Let $n = 65536$
    and $d = 1/4$. Consider pairs $(A,B)$ of finite sets of natural numbers such that $0,1 \in A$,
    every element of $A$ is at most $1$, $n-1 \in B$, every element of $B$ is at most $n-1$,
    and $|A+B|\le |A|+|B|+d$. Their number exceeds $2n^{2d+2}$.

    This refutes the $k=1$ case of Lemma 19 of Baily et al. The construction is derived here:
    fix $A=\{0,1\}$ and take $B$ to be the union of two intervals separated by a gap. Choose
    the first start, first end and second start independently in three disjoint ranges of
    $16384$ values each, keeping the second end at $65535$. Then $A+B$ has two more elements
    than $B$, and there are at least $2^{42}$ such pairs, whereas the bound is $2^{41}$.

    Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg,
    *Indecomposability Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025),
    [Article 25.2.7, Lemma 19](https://cs.uwaterloo.ca/journals/JIS/VOL28/Jackson/jackson5.pdf). -/
public theorem card_gt_claimed_bound : (65536 : ℝ) ^ (2 * (1 / 4 : ℝ) + 2) * 2 ^ (1 : ℕ) <
    ({p : Finset ℕ × Finset ℕ | 0 ∈ p.1 ∧ 1 ∈ p.1 ∧ (∀ x ∈ p.1, x ≤ 1) ∧
       65535 ∈ p.2 ∧ (∀ y ∈ p.2, y ≤ 65535) ∧
       ((p.1 + p.2).card : ℝ) ≤ p.1.card + p.2.card + 1 / 4}.ncard : ℝ) := by
  change _ < (qualifying.ncard : ℝ)
  have hsub : Set.range family ⊆ qualifying := by
    rintro _ ⟨t, rfl⟩
    exact family_mem t
  have hinj : Function.Injective family := fun _ _ h =>
    support_injective (congrArg Prod.snd h)
  have hn := Set.ncard_le_ncard hsub qualifying_finite
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card] at hn
  have hcount : Fintype.card Indices = 4398046511104 := by
    simp only [Indices, Fintype.card_prod, Fintype.card_fin]
  rw [hcount] at hn
  rw [claimed_rhs]
  exact lt_of_lt_of_le (by norm_num : (2199023255552 : ℝ) < 4398046511104) (by exact_mod_cast hn)

end AdditiveCombinatorics.BooleanFactorPairs
