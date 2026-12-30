/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.TwoBlock
import Mathlib.Tactic

namespace SimpleGraph

open Finset Real

variable {V : Type*} [DecidableEq V]

private abbrev Outside (P : Finset (Finset V)) := Σ B : P, B.val
private abbrev Copies (P : Finset (Finset V)) := Σ A : P, Option A.val × Outside P
private def remainder (A : Finset V) : Option A → Finset V
  | none => A
  | some v => A.erase v.val
private def valid {P : Finset (Finset V)} (w : Copies P) (G : SimpleGraph V) :=
  w.1.val ≠ w.2.2.1.val ∧ G.IsIndepSet (remainder w.1.val w.2.1 ∪ {w.2.2.2.val} : Finset V)

/-- **Almost-complete block witnesses.** In a simple graph $G$ with a finite block family $P$,
count tuples consisting of distinct blocks $A,B\in P$, a vertex $v\in B$, and a choice of deleting
zero or one vertices from $A$ such that the remainder together with $v$ is independent in $G$.
The blocks need not be disjoint: the adjoined vertex may already be in the remainder.
Different tuples are counted separately even when they specify the same independent set.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
The formula above defines the version used here. -/
@[expose] public noncomputable def almostBlockCount (P : Finset (Finset V))
    (G : SimpleGraph V) : ℕ :=
  Nat.card {w : (Σ A : P, Option A.val × (Σ B : P, B.val)) // w.1.val ≠ w.2.2.1.val ∧
    G.IsIndepSet ((w.2.1.elim w.1.val (fun x => w.1.val.erase x.val)) ∪ {w.2.2.2.val} : Finset V)}

private theorem count_eq (P : Finset (Finset V)) (G : SimpleGraph V) :
    almostBlockCount P G = Nat.card {w : Copies P // valid w G} := by
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro w
  rcases w with ⟨A, y, B, x⟩
  cases y <;> rfl

private noncomputable abbrev invrate (A : Finset V) : ℝ := 2 / (2 : ℝ)^A.card

private theorem rate_bound [Finite V] (P : Finset (Finset V))
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (w : Copies P) :
    let I := {G : SimpleGraph V // ∀ A ∈ P, G.IsIndepSet A}
    (Nat.card {G : I // valid w G.val} : ℝ) / Nat.card I ≤ invrate w.1.val := by
  intro I
  obtain ⟨A, y, B, x⟩ := w
  by_cases h : A.val = B.val
  · have hem : IsEmpty {G : I // valid (⟨A, y, B, x⟩ : Copies P) G.val} :=
      ⟨fun G => G.property.1 h⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]; positivity
  let S := remainder A.val y
  have hsub : S ⊆ A.val := by cases y <;> simp [S, remainder, erase_subset]
  have hc : A.val.card ≤ S.card + 1 := by
    cases y with
    | none => simp [S, remainder]
    | some v => simp only [S, remainder, card_erase_of_mem v.property]; omega
  have he := conditional_two_block_independent P hd A.property B.property h hsub
    (singleton_subset_iff.mpr x.property)
  have eqr (G : I) : valid (⟨A, y, B, x⟩ : Copies P) G.val ↔
      G.val.IsIndepSet (S ∪ {x.val} : Finset V) := ⟨And.right, fun hg => ⟨h, hg⟩⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight eqr)]
  change _ / (Nat.card I : ℝ) ≤ invrate A.val
  have hprob : ((Nat.card {G : I // G.val.IsIndepSet (S ∪ {x.val} : Finset V)} : ℝ) / Nat.card I) =
      ((2 : ℝ) ^ S.card)⁻¹ := by
    simp only [card_singleton, mul_one] at he
    convert! he
  rw [hprob, invrate, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  simpa [pow_succ, mul_comm] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc

open scoped Classical in
/-- **Conditional mean of almost-complete block witnesses.** Let $P$ be a pairwise disjoint family
of blocks on a finite vertex set. Condition the uniform graph on all blocks being independent.
With $v=\sum_{B\in P}|B|$, the mean number of almost-complete block witnesses is at most
$v\sum_{A\in P}2(|A|+1)2^{-|A|}$. A witness consists of all but at most one vertex of $A$ and
one vertex of a distinct block, together independent; the choice of blocks and vertices is counted.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
Here witnesses are counted by choices of blocks, vertex and deletion. -/
public theorem almostBlock_conditional_mean [Fintype V] (P : Finset (Finset V))
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) :
    let I := {G : SimpleGraph V // ∀ A ∈ P, G.IsIndepSet A}
    (∑ G : I, (almostBlockCount P G.val : ℝ)) / Nat.card I ≤
      (∑ B ∈ P, (B.card : ℝ)) * ∑ A ∈ P, (A.card + 1 : ℕ) * (2 / (2 : ℝ)^A.card) := by
  classical
  intro I
  let D := (Nat.card I : ℝ)
  have hswap : (∑ G : I, Nat.card {w : Copies P // valid w G.val}) =
      ∑ w : Copies P, Nat.card {G : I // valid w G.val} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]; rw [sum_comm]
  simp_rw [count_eq]
  rw [← Nat.cast_sum, hswap, Nat.cast_sum, sum_div]
  have hv : (Fintype.card (Outside P) : ℝ) = ∑ B ∈ P, (B.card : ℝ) := by
    simp only [Fintype.card_sigma, Nat.cast_sum, Fintype.card_coe, sum_coe_sort]
  calc
    _ ≤ ∑ w : Copies P, invrate w.1.val := sum_le_sum fun w _ => rate_bound P hd w
    _ = _ := by
      rw [Fintype.sum_sigma (fun w : Copies P => invrate w.1.val), Finset.mul_sum]
      rw [← sum_coe_sort P (fun A => (∑ B ∈ P, (B.card : ℝ)) *
        ((A.card + 1 : ℕ) * (2 / (2 : ℝ)^A.card)))]
      apply sum_congr rfl
      intro A hA
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_mul, hv, invrate]; ring

private theorem count_anti (P : Finset (Finset V)) {G H : SimpleGraph V} (h : G ≤ H) :
    almostBlockCount P H ≤ almostBlockCount P G := by
  rw [count_eq, count_eq]
  let f (x : {w : Copies P // valid w H}) : {w : Copies P // valid w G} :=
    ⟨x.val, x.property.1, fun _ hx _ hy he hadj => x.property.2 hx hy he (h hadj)⟩
  exact Nat.card_le_card_of_injective f (fun x y he => Subtype.ext (Subtype.mk.inj he))

private theorem finite_markov {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℕ) {d : ℕ}
    (hd : 0 < d) :
    (Nat.card {x // d ≤ f x} : ℝ) / Nat.card Ω ≤
      ((∑ x, (f x : ℝ)) / Nat.card Ω) / d := by
  classical
  have h : d * Nat.card {x // d ≤ f x} ≤ ∑ x, f x := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, mul_sum]
    exact sum_le_sum fun x _ => by split_ifs with h <;> simp_all
  have hden : (0 : ℝ) < Nat.card Ω := by exact_mod_cast Nat.card_pos
  apply (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)).mpr
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hden, mul_comm]
  exact_mod_cast h

open scoped Classical in
/-- **Tail transfer for almost-complete witnesses in a planted cocoloring.** Let $P$ be a family
of pairwise disjoint blocks, each of size at least two, on a finite vertex set. Condition a
uniform graph $G$ on every block being independent or complete. Write $Y(G)$ for the number of
almost-complete independent witnesses, comprising all but at most one vertex of one block and a
single vertex of another, counted with their specifying choices; let $v=\sum_{B\in P}|B|$. For
any positive integer $d$, the conditional probability of $Y(G)+Y(\overline G)\ge2d$ is at most
$(2v/d)\sum_{A\in P}2(|A|+1)2^{-|A|}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
Here witnesses are counted by choices of blocks, vertex and deletion. -/
public theorem almostBlock_conditional_tail [Finite V] (P : Finset (Finset V)) {d : ℕ} (hd : 0 < d)
    (hP : (P : Set (Finset V)).PairwiseDisjoint id) (hsize : ∀ A ∈ P, 2 ≤ A.card) :
    let C := {G : SimpleGraph V // ∀ A ∈ P, G.IsIndepSet A ∨ G.IsClique A}
    (Nat.card {G : C // 2 * d ≤ almostBlockCount P G.val + almostBlockCount P G.valᶜ} : ℝ) /
        Nat.card C ≤ 2 * ((∑ B ∈ P, (B.card : ℝ)) * ∑ A ∈ P,
          (A.card + 1 : ℕ) * (2 / (2 : ℝ)^A.card)) / d := by
  classical
  intro C
  let instV := Fintype.ofFinite V
  let I := {G : SimpleGraph V // ∀ A ∈ P, G.IsIndepSet A}
  let f (G : I) := almostBlockCount P G.val
  let q (G : SimpleGraph V) := d ≤ almostBlockCount P G
  have hsub (G : C) (hg : 2 * d ≤ almostBlockCount P G.val + almostBlockCount P G.valᶜ) :
      q G.val ∨ q G.valᶜ := by dsimp only [q]; omega
  let inc (x : {G : C // 2 * d ≤ almostBlockCount P G.val + almostBlockCount P G.valᶜ}) :
      {G : C // q G.val ∨ q G.valᶜ} := ⟨x.val, hsub x.val x.property⟩
  have hi := Nat.card_le_card_of_injective inc (fun _ _ he => Subtype.ext (Subtype.mk.inj he))
  have hco := conditional_bad_homogeneous_le P hP hsize q
    (fun _ _ h hq => hq.trans (count_anti P h))
  have instI : Nonempty I := ⟨⟨⊥, fun _ _ _ _ _ _ _ he => he⟩⟩
  have hm := finite_markov f hd
  have he := almostBlock_conditional_mean P hP
  have hden := (Nat.cast_nonneg (α := ℝ) (Nat.card C))
  refine ((div_le_div_of_nonneg_right (by exact_mod_cast hi) hden).trans hco).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact hm.trans (div_le_div_of_nonneg_right he (Nat.cast_nonneg _))

end SimpleGraph
