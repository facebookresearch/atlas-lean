/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.BettiMonotonicity
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Betti monotonicity

## Main results

`DomainsTest.Biology.Neuroscience.BettiMonotonicity.betti_values` and
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.triangle_filtration` use a triangle with edge
weights `1`, `2`, and `3`. They compute the Betti curves at thresholds `0`, `1`, `2`, and `3` and
apply the filtration theorem to check cycle deletion and bridge deletion.

## Supporting declarations

`DomainsTest.Biology.Neuroscience.BettiMonotonicity.graph`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.graph_decidableRel`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.cycle_decidablePred`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.cycle_coefficients`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.coefficient`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.coefficient_injective`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.cycle_rank`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.triangle_betti_one`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.weight`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.weight_positive`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.weight_injective`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.binary_eq_graph`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.orderFun`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.order`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.level`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.level_strict`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.order_levels`,
`DomainsTest.Biology.Neuroscience.BettiMonotonicity.graph_deletions`
provide the finite graphs, cycle calculations, weights, and filtration hypotheses.

Source: M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo,
“Exact topological inference of the resting-state brain networks in twins”,
Network Neuroscience 3(3) (2019), 674–694, section “Betti numbers”,
Theorem 1 and its proof. https://doi.org/10.1162/netn_a_00091
-/

namespace DomainsTest.Biology.Neuroscience.BettiMonotonicity

open WantedExt.Biology.GraphFiltrationWanted MathlibExt.Topology.TDA
open Domains.Biology.Neuroscience.BettiMonotonicity

private def graph (k : ℕ) : SimpleGraph (Fin 3) where
  Adj a b := a ≠ b ∧ k < a.val + b.val
  symm := ⟨by intro a b h; exact ⟨h.1.symm, by simpa [Nat.add_comm] using h.2⟩⟩
  loopless := ⟨by intro a; simp⟩

private instance graph_decidableRel (k : ℕ) : DecidableRel (graph k).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private instance cycle_decidablePred (k d : ℕ) :
    DecidablePred (fun c => c ∈ cycles (graphComplex (graph k)) d) := by
  intro c
  change Decidable ((∀ s, c s ≠ 0 →
    (s.Nonempty ∧ s.card ≤ 2 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (graph k).Adj x y) ∧
    s.card = d + 1) ∧ boundary c = 0)
  infer_instance

private theorem cycle_coefficients (k : ℕ)
    (c : cycles (graphComplex (graph k)) 1) :
    c.val {0, 1} = c.val {0, 2} ∧ c.val {0, 1} = c.val {1, 2} := by
  have hzero := congrFun c.property.2 {0}
  have hone := congrFun c.property.2 {1}
  have hs0 : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  have hs1 : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide
  norm_num [boundary, hs0, hs1] at hzero hone
  rw [Finset.pair_comm (1 : Fin 3) 0, Finset.pair_comm (2 : Fin 3) 0] at hzero
  rw [Finset.pair_comm (2 : Fin 3) 1] at hone
  exact ⟨CharTwo.add_eq_zero.mp hzero, CharTwo.add_eq_zero.mp hone⟩

private def coefficient (k : ℕ) : cycles (graphComplex (graph k)) 1 →ₗ[ZMod 2] ZMod 2 where
  toFun c := c.val {0, 1}
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coefficient_injective (k : ℕ) : Function.Injective (coefficient k) := by
  intro c d h
  have hc := cycle_coefficients k c
  have hd := cycle_coefficients k d
  change c.val {0, 1} = d.val {0, 1} at h
  have h02 := hc.1.symm.trans (h.trans hd.1)
  have h12 := hc.2.symm.trans (h.trans hd.2)
  apply Subtype.ext
  funext s
  by_cases hs : s.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    fin_cases a <;> fin_cases b
    all_goals first
      | exact (hab rfl).elim
      | exact h
      | exact h02
      | exact h12
      | rw [Finset.pair_comm]; first | exact h | exact h02 | exact h12
  · have hcs : c.val s = 0 := by by_contra hn; exact hs (c.property.1 s hn).2
    have hds : d.val s = 0 := by by_contra hn; exact hs (d.property.1 s hn).2
    exact hcs.trans hds.symm

private theorem cycle_rank (k : ℕ) :
    Module.finrank (ZMod 2) (cycles (graphComplex (graph k)) 1) = if k = 0 then 1 else 0 := by
  have hle := LinearMap.finrank_le_finrank_of_injective (coefficient_injective k)
  rw [Module.finrank_self] at hle
  split_ifs with hk
  · subst k
    have hc : (fun s : Finset (Fin 3) => if s.card = 2 then (1 : ZMod 2) else 0) ∈
        cycles (graphComplex (graph 0)) 1 := by decide +kernel
    have hn : cycles (graphComplex (graph 0)) 1 ≠ ⊥ := by
      intro heq
      rw [heq, Submodule.mem_bot] at hc
      have h := congrFun hc {0, 1}
      norm_num at h
    have hpos : 0 < Module.finrank (ZMod 2) (cycles (graphComplex (graph 0)) 1) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)
    omega
  · apply Submodule.finrank_eq_zero.mpr
    apply le_antisymm ?_ bot_le
    intro c hc
    have hz : c {0, 1} = 0 := by
      by_contra hn
      have h := (hc.1 {0, 1} hn).1.2.2 0 (by simp) 1 (by simp) (by decide)
      change 0 ≠ (1 : Fin 3) ∧ k < 0 + 1 at h
      omega
    change c = 0
    have heq := coefficient_injective k (a₁ := ⟨c, hc⟩) (a₂ := 0) hz
    exact congrArg Subtype.val heq

private theorem triangle_betti_one (k : ℕ) :
    betti (graphComplex (graph k)) 1 = if k = 0 then 1 else 0 := by
  rw [betti, cycle_rank]
  have hb : boundaries (graphComplex (graph k)) 1 = ⊥ := by
    apply le_antisymm ?_ bot_le
    rintro _ ⟨c, hc, rfl⟩
    change boundary c = 0
    have hz : c = 0 := by
      funext s
      by_contra hn
      obtain ⟨hs, hcard⟩ := hc s hn
      have hle := hs.2.1
      omega
    rw [hz, map_zero]
  rw [hb]
  simp

private def weight : Sym2 (Fin 3) → ℝ :=
  Sym2.lift ⟨fun a b => ((a.val + b.val : ℕ) : ℝ), fun a b => by simp [Nat.add_comm]⟩

private theorem weight_positive (e : Sym2 (Fin 3)) (he : ¬e.IsDiag) : 0 < weight e := by
  induction e using Sym2.inductionOn with
  | hf a b => fin_cases a <;> fin_cases b <;> simp_all [weight, Sym2.IsDiag] <;> norm_num

private theorem weight_injective : Set.InjOn weight {e | ¬e.IsDiag} := by
  intro e he f hf hw
  induction e using Sym2.inductionOn with
  | hf a b =>
    induction f using Sym2.inductionOn with
    | hf c d =>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp_all [weight, Sym2.IsDiag]

private theorem binary_eq_graph (k : ℕ) : binaryNetwork weight k = graph k := by
  ext a b
  simp only [binaryNetwork, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  change ((k : ℝ) < ((a.val + b.val : ℕ) : ℝ) ∧ a ≠ b) ↔
    (a ≠ b ∧ k < a.val + b.val)
  rw [Nat.cast_lt]
  exact and_comm

private theorem betti_values (k : Fin 4) :
    bettiCurve weight 0 k.val = (if k = 0 then 1 else k.val) ∧
    bettiCurve weight 1 k.val = (if k = 0 then 1 else 0) := by
  have hEuler := (euler_characteristic_and_betti_monotonicity
    weight weight_positive weight_injective).1 k.val (Nat.cast_nonneg _)
  have hc : Nat.card (graph k.val).edgeSet = 3 - k.val := by
    fin_cases k <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel
  simp only [bettiCurve, binary_eq_graph] at hEuler ⊢
  rw [triangle_betti_one, hc] at hEuler
  rw [triangle_betti_one]
  fin_cases k <;> simp_all <;> omega

private def orderFun (k : Fin 3) : {e : Sym2 (Fin 3) // ¬e.IsDiag} :=
  ⟨if k = 0 then s(0, 1) else if k = 1 then s(0, 2) else s(1, 2), by
    fin_cases k <;> decide⟩

private noncomputable def order : Fin 3 ≃ {e : Sym2 (Fin 3) // ¬e.IsDiag} :=
  Equiv.ofBijective orderFun (by decide +kernel)

private def level (k : Fin 4) : ℝ := k.val

private theorem level_strict : StrictMono level := by
  intro i j hij
  change (i.val : ℝ) < (j.val : ℝ)
  exact_mod_cast hij

private theorem order_levels (k : Fin 3) : level k.succ = weight (order k).val := by
  fin_cases k <;> norm_num [level, order, orderFun, weight]

private theorem graph_deletions (k : Fin 3) :
    (orderFun k).val ∈ (graph k.val).edgeSet ∧
      graph (k.val + 1) = (graph k.val).deleteEdges {(orderFun k).val} := by
  fin_cases k <;> constructor
  all_goals first
    | decide +kernel
    | (ext a b; fin_cases a <;> fin_cases b <;> decide +kernel)

/-- `DomainsTest.Biology.Neuroscience.BettiMonotonicity.triangle_filtration` checks both Betti
changes for the triangle with edge weights `1`, `2`, and `3`, and the monotonicity
conclusions of the filtration theorem. -/
public theorem triangle_filtration :
    let w : Sym2 (Fin 3) → ℝ :=
      Sym2.lift ⟨fun a b => ((a.val + b.val : ℕ) : ℝ),
        fun a b => by simp [Nat.add_comm]⟩
    let l : Fin 4 → ℝ := fun k => k.val
    (∀ k : Fin 3,
      (bettiCurve w 0 (l k.succ) : ℤ) -
        (bettiCurve w 0 (l k.castSucc) : ℤ) = if k = 0 then 0 else 1) ∧
    (∀ k : Fin 3,
      (bettiCurve w 1 (l k.succ) : ℤ) -
        (bettiCurve w 1 (l k.castSucc) : ℤ) = if k = 0 then -1 else 0) ∧
    Monotone (fun k => bettiCurve w 0 (l k)) ∧
    Antitone (fun k => bettiCurve w 1 (l k)) := by
  change
    (∀ k : Fin 3,
      (bettiCurve weight 0 (level k.succ) : ℤ) -
        (bettiCurve weight 0 (level k.castSucc) : ℤ) = if k = 0 then 0 else 1) ∧
    (∀ k : Fin 3,
      (bettiCurve weight 1 (level k.succ) : ℤ) -
        (bettiCurve weight 1 (level k.castSucc) : ℤ) = if k = 0 then -1 else 0) ∧
    Monotone (fun k => bettiCurve weight 0 (level k)) ∧
    Antitone (fun k => bettiCurve weight 1 (level k))
  have hanti : Antitone (fun k => binaryNetwork weight (level k)) := by
    intro i j hij
    simp only [level, binary_eq_graph]
    intro a b hab
    exact ⟨hab.1, lt_of_le_of_lt hij hab.2⟩
  have hdelete (k : Fin 3) :
      (order k).val ∈ (binaryNetwork weight (level k.castSucc)).edgeSet ∧
        binaryNetwork weight (level k.succ) =
          (binaryNetwork weight (level k.castSucc)).deleteEdges {(order k).val} := by
    simpa only [level, binary_eq_graph, Fin.val_succ, Fin.val_castSucc, order,
      Equiv.ofBijective_apply] using graph_deletions k
  have h := (euler_characteristic_and_betti_monotonicity
    weight weight_positive weight_injective).2 order level (by norm_num [level])
      level_strict order_levels hanti hdelete
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2⟩
  · intro k
    have hnext := betti_values k.succ
    have hprev := betti_values k.castSucc
    fin_cases k <;> simp_all [level]
  · intro k
    have hnext := betti_values k.succ
    have hprev := betti_values k.castSucc
    fin_cases k <;> simp_all [level]

end DomainsTest.Biology.Neuroscience.BettiMonotonicity
