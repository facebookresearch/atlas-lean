/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsIntegralFlowHomologousArcsMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-- The membership theorem unpacked: a polynomial certificate bound and a polynomial-time
verifier that accept exactly the yes-instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ x, integralFlowHomologousArcsDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  integralFlowHomologousArcs_mem_NP

/-- The path `0 → 1 → 2` with capacities `2`, source `0`, sink `2`, requirement `1`, and its two
arcs homologous. -/
private abbrev chain : IntegralFlowHomologousArcsInstance :=
  (3, [(0, 1, 2), (1, 2, 2)], 0, 2, 1, [((0, 1), (1, 2))])

/-- One unit along the path meets the requirement and agrees on the homologous pair. -/
private theorem chain_feasible : IntegralFlowHomologousArcsFeasible chain := by
  let f : Fin 3 → Fin 3 → ℕ := fun u v => if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 1 else 0
  have hcap : ∀ u v : Fin 3, f u v ≤ capacity chain u v := by decide
  have hcons : (∑ u, f u 1) = ∑ w, f 1 w := by decide
  refine ⟨by decide, by decide, f, ⟨fun _ _ => Nat.cast_nonneg _,
    fun u v => Nat.cast_le.mpr (hcap u v), ?_⟩, ?_, ?_⟩
  · rintro ⟨v, hv⟩ h0 h2
    simp only [ne_eq, Fin.mk.injEq] at h0 h2
    change v < 3 at hv
    obtain rfl : v = 1 := by omega
    change (∑ u, (f u 1 : ℝ)) = ∑ w, (f 1 w : ℝ)
    exact_mod_cast hcons
  · intro h hh u v u' v' e e'
    rw [List.mem_singleton] at hh
    subst hh
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 1 := by
      simp only [Prod.mk.injEq] at e
      exact ⟨Fin.ext e.1, Fin.ext e.2⟩
    obtain ⟨rfl, rfl⟩ : u' = 1 ∧ v' = 2 := by
      simp only [Prod.mk.injEq] at e'
      exact ⟨Fin.ext e'.1, Fin.ext e'.2⟩
    decide
  · simp [f]

/-- The path instance is well formed. -/
private theorem chain_wellFormed : WellFormed chain := by
  unfold WellFormed arcs
  decide

/-- Every polynomial-time verifier from the theorem has a short accepted certificate for the
path instance. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode chain).length ∧
      R (bitEncode chain, w) = true := by
  obtain ⟨p, R, hR, h⟩ := integralFlowHomologousArcs_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_⟩
  simp [integralFlowHomologousArcsDec, bitDecode_bitEncode, chain_wellFormed, chain_feasible]

/-- Arcs `0 → 2` and `0 → 1` of capacity `1`, source `0`, sink `2`, requirement `1`, with the
arc into the sink homologous to the dead-end arc `0 → 1`. -/
private abbrev fork : IntegralFlowHomologousArcsInstance :=
  (3, [(0, 2, 1), (0, 1, 1)], 0, 2, 1, [((0, 2), (0, 1))])

/-- The homologous pair forces zero flow into the sink, so the fork is infeasible. -/
private theorem fork_infeasible : ¬ IntegralFlowHomologousArcsFeasible fork := by
  rintro ⟨hs, ht, f, ⟨-, hcap, hcons⟩, hhom, hR⟩
  have c : ∀ u v : Fin 3, f u v ≤ capacity fork u v :=
    fun u v => Nat.cast_le.mp (hcap u v)
  have c10 : f 1 0 ≤ 0 := c 1 0
  have c11 : f 1 1 ≤ 0 := c 1 1
  have c12 : f 1 2 ≤ 0 := c 1 2
  have c22 : f 2 2 ≤ 0 := c 2 2
  have h1 := hcons 1 (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
  simp only [Fin.sum_univ_three] at h1 hR
  have h1' : f 0 1 + f 1 1 + f 2 1 = f 1 0 + f 1 1 + f 1 2 := by exact_mod_cast h1
  have heq : f 0 2 = f 0 1 := hhom _ (List.mem_singleton_self _) 0 2 0 1 rfl rfl
  have hz : f 0 2 + f 1 2 + f 2 2 = 0 := by omega
  have hR' : (1 : ℝ) ≤ (f 0 2 + f 1 2 + f 2 2 : ℕ) - (f 2 0 + f 2 1 + f 2 2 : ℕ) := by
    push_cast
    simp only [Nat.cast_one] at hR
    exact hR
  rw [hz] at hR'
  simp only [Nat.cast_zero, zero_sub] at hR'
  linarith [(Nat.cast_nonneg (f 2 0 + f 2 1 + f 2 2) : (0 : ℝ) ≤ _)]

/-- No verifier from the theorem accepts any short certificate for the infeasible fork. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode fork).length →
      R (bitEncode fork, w) = false := by
  obtain ⟨p, R, hR, h⟩ := integralFlowHomologousArcs_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  have hno : integralFlowHomologousArcsDec (bitEncode fork) = false := by
    simp [integralFlowHomologousArcsDec, bitDecode_bitEncode, fork_infeasible]
  cases hv : R (bitEncode fork, w)
  · rfl
  · have := (h _).mpr ⟨w, hw, hv⟩
    rw [hno] at this
    exact absurd this Bool.false_ne_true

/-- No verifier from the theorem accepts any short certificate for an undecodable bitstring. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hR, h⟩ := integralFlowHomologousArcs_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  have hd : bitDecode (α := IntegralFlowHomologousArcsInstance) [true] = none := rfl
  have hno : integralFlowHomologousArcsDec [true] = false := by
    simp [integralFlowHomologousArcsDec, hd]
  cases hv : R ([true], w)
  · rfl
  · have := (h [true]).mpr ⟨w, hw, hv⟩
    rw [hno] at this
    exact absurd this Bool.false_ne_true

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs
