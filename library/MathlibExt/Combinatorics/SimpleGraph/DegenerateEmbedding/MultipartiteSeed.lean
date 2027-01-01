/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import MathlibExt.Combinatorics.Words.WordCounting
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Multipartite seeds in one colour of a graph

Count injective lists of a fixed Ramsey length. Every such list contains the required
seed in some positions, in one of the two colours. Averaging over all lists gives a
positive lower bound for the density of seeds, uniform in the size of the host.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding

open _root_.SimpleGraph

variable {I X : Type*} {s R : ℕ}

/-- All pairs of entries from different rows are adjacent. Repetitions within one
row are allowed. -/
def Cross (G : SimpleGraph X) (z : I → Fin s → X) : Prop :=
  ∀ i j, i ≠ j → ∀ b c, G.Adj (z i b) (z j c)

open Classical in
/-- Indicator of the event that all cross edges between different rows are present. -/
def seedWeight (G : SimpleGraph X) (z : I → Fin s → X) : ℝ := if Cross G z then 1 else 0

private lemma seed_nonneg (G : SimpleGraph X) (z : I → Fin s → X) :
    0 ≤ seedWeight G z := by unfold seedWeight; split <;> simp

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Pull a Ramsey clique back along an injective list using `SimpleGraph.comap_adj`. -/
private lemma clique_positions (hR : classicalRamsey (Fintype.card (I × Fin s))
    (Fintype.card (I × Fin s)) R) (G : SimpleGraph X) (f : Fin R → X) (hf : Injective f) :
    ∃ e : Fin (Fintype.card (I × Fin s)) ↪ Fin R,
      Cross G (fun i b => f (e (Fintype.equivFin _ (i, b)))) ∨
      Cross Gᶜ (fun i b => f (e (Fintype.equivFin _ (i, b)))) := by
  let d := Fintype.equivFin (I × Fin s)
  rcases hR (G.comap f) with h | h <;> obtain ⟨g⟩ := h
  · refine ⟨g.toEmbedding, Or.inl ?_⟩
    intro i j hij b c
    have h : d (i, b) ≠ d (j, c) := fun e => hij (congrArg Prod.fst (d.injective e))
    exact g.toHom.map_adj h
  · refine ⟨g.toEmbedding, Or.inr ?_⟩
    intro i j hij b c
    have h : d (i, b) ≠ d (j, c) := fun e => hij (congrArg Prod.fst (d.injective e))
    obtain ⟨hne, hna⟩ := (compl_adj _ _ _).mp (g.toHom.map_adj h)
    exact (compl_adj _ _ _).mpr ⟨hf.ne hne, hna⟩

variable [Fintype X] [Nonempty X]

open Classical in
/-- For lists of length at most half the host size, `Fintype.card_embedding_eq` and
`Nat.pow_sub_le_descFactorial` give injectivity probability at least `2⁻ᴿ`. -/
private lemma distinct_lower (hn : 2 * R ≤ Fintype.card X) :
    (1 / 2 : ℝ) ^ R ≤ 𝔼 f : Fin R → X, if Injective f then (1 : ℝ) else 0 := by
  classical
  rw [expect_eq_sum_div_card, sum_boole, ← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, card_univ, Fintype.card_fun, Fintype.card_fin]
  have hp : (0 : ℝ) < Fintype.card X := by positivity
  rw [Nat.cast_pow, le_div_iff₀ (by positivity), ← mul_pow]
  apply le_trans _ (Nat.cast_le.mpr (Nat.pow_sub_le_descFactorial (Fintype.card X) R))
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  have : Fintype.card X ≤ 2 * (Fintype.card X + 1 - R) := by omega
  linarith [show (Fintype.card X : ℝ) ≤ 2 * (↑(Fintype.card X + 1 - R) : ℝ) by exact_mod_cast this]

/-- The union bound over injections and the two colours, using the clique Ramsey
property at length `R` and `MetaMathlibExt.WordCounting.expect_comp_embedding`
to average over the selected positions. -/
private lemma seed_count (hR : classicalRamsey (Fintype.card (I × Fin s))
    (Fintype.card (I × Fin s)) R) (hn : 2 * R ≤ Fintype.card X) (G : SimpleGraph X) :
    (1 / 2 : ℝ) ^ R ≤ (Fintype.card (Fin (Fintype.card (I × Fin s)) ↪ Fin R) : ℝ) *
      ((𝔼 z : I → Fin s → X, seedWeight G z) + 𝔼 z : I → Fin s → X, seedWeight Gᶜ z) := by
  classical
  let b := ((Fintype.equivFin (I × Fin s)).symm.arrowCongr (Equiv.refl X)).trans
    (Equiv.curry _ _ _)
  let F := fun f : Fin (Fintype.card (I × Fin s)) → X =>
    seedWeight G (b f) + seedWeight Gᶜ (b f)
  have hF (f) : 0 ≤ F f := add_nonneg (seed_nonneg _ _) (seed_nonneg _ _)
  apply (distinct_lower hn).trans
  calc
    _ ≤ 𝔼 f : Fin R → X, ∑ e : Fin (Fintype.card (I × Fin s)) ↪ Fin R, F (f ∘ e) := by
      refine expect_le_expect fun f _ => ?_
      split_ifs with h
      · obtain ⟨e, he⟩ := clique_positions hR G f h
        refine le_trans ?_ (single_le_sum (f := fun e : Fin (Fintype.card (I × Fin s)) ↪ Fin R =>
          F (f ∘ e)) (fun _ _ => hF _) (mem_univ e))
        rcases he with he | he
        · refine le_add_of_le_of_nonneg ?_ (seed_nonneg _ _)
          unfold seedWeight
          split
          · exact le_rfl
          · contradiction
        · refine le_add_of_nonneg_of_le (seed_nonneg _ _) ?_
          unfold seedWeight
          split
          · exact le_rfl
          · contradiction
      · exact sum_nonneg fun _ _ => hF _
    _ = _ := by
      rw [expect_sum_comm]
      simp_rw [MetaMathlibExt.WordCounting.expect_comp_embedding, sum_const, card_univ,
        nsmul_eq_mul]
      rw [← expect_add_distrib]
      exact congrArg (_ * ·) (Fintype.expect_equiv b F _ fun _ => rfl)

/-- For a finite row type `I` and natural row length `s`, there are a size threshold
and a positive lower bound depending only on `I` and `s`. In every nonempty finite host
of at least that size, the mean cross-edge indicator over all arrays is at least the
bound in the graph or its complement. Uses `RamseyErdosLowerBound.exists_classicalRamsey`. -/
theorem seed_density (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) :
    ∃ N : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ {Y : Type*} [Fintype Y] [Nonempty Y],
      N ≤ Fintype.card Y → ∀ G : SimpleGraph Y,
        c ≤ (𝔼 z : I → Fin s → Y, seedWeight G z) ∨
        c ≤ (𝔼 z : I → Fin s → Y, seedWeight Gᶜ z) := by
  obtain ⟨R, hr⟩ := RamseyErdosLowerBound.exists_classicalRamsey
    (Fintype.card (I × Fin s)) (Fintype.card (I × Fin s))
  let m : ℝ := Fintype.card (Fin (Fintype.card (I × Fin s)) ↪ Fin R)
  have hm : 0 ≤ m := by unfold m; positivity
  let c := (1 / 2 : ℝ) ^ R / (2 * (m + 1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨2 * R, c, hc, ?_⟩
  intro Y _ _ hn G
  have h := seed_count hr hn G
  have he : c * (2 * (m + 1)) = (1 / 2 : ℝ) ^ R :=
    div_mul_cancel₀ _ (by positivity)
  by_contra! h'
  have ht := add_lt_add h'.1 h'.2
  nlinarith only [h, he, hc, mul_le_mul_of_nonneg_left ht.le hm]

end MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
