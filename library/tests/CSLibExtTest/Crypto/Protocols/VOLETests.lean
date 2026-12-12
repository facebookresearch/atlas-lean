/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.VOLE
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

namespace Cslib.Crypto.Protocols.VOLE

open scoped BigOperators ENNReal

-- Exhaust the eight coin triples. The expected q flips v just when u and Δ are both 1.
-- Read each role twice, interleaved, from the same sample.
example (u v Δ : ZMod 2) :
    let c := Correlation.ofCoins (fun _ : Fin 1 => u) (fun _ => v) Δ
    let q := if u = 1 ∧ Δ = 1 then 1 - v else v
    [(c.sender.1 0, c.sender.2 0), (c.receiver.1, c.receiver.2 0),
      (c.sender.1 0, c.sender.2 0), (c.receiver.1, c.receiver.2 0)] =
        [(u, v), (Δ, q), (u, v), (Δ, q)] := by
  dsimp only
  simp only [Correlation.ofCoins_sender, Correlation.ofCoins_receiver]
  fin_cases u <;> fin_cases v <;> fin_cases Δ <;> decide

-- Flatten the two one-coordinate vectors and the key in lexicographic coin order.
private def coinOrder : Fin 8 ≃ (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) × ZMod 2 :=
  (finProdFinEquiv (m := 2) (n := 4)).symm.trans <|
    Equiv.prodCongr (Equiv.funUnique (Fin 1) (ZMod 2)).symm <|
      (finProdFinEquiv (m := 2) (n := 2)).symm.trans <|
        Equiv.prodCongr (Equiv.funUnique (Fin 1) (ZMod 2)).symm (Equiv.refl (ZMod 2))

-- In coin order 000, 001, ..., 111, each row is ((u, v), (Δ, q)). Each weighs 1/8.
private def jointOutcomes : Fin 8 → (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
  ![((0, 0), (0, 0)), ((0, 0), (1, 0)), ((0, 1), (0, 1)), ((0, 1), (1, 1)),
    ((1, 0), (0, 0)), ((1, 0), (1, 1)), ((1, 1), (0, 1)), ((1, 1), (1, 0))]

-- Check both roles jointly: the other eight pairs of views have mass zero.
example (view : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    ((Correlation.sample (ZMod 2) 1).map fun c =>
      ((c.sender.1 0, c.sender.2 0), (c.receiver.1, c.receiver.2 0))) view =
      ∑ i : Fin 8, if view = jointOutcomes i then (8 : ℝ≥0∞)⁻¹ else 0 := by
  rw [Correlation.sample_eq_map_uniform, PMF.map_comp,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv coinOrder, PMF.map_comp]
  have h : ((fun c : Correlation (ZMod 2) 1 =>
      ((c.sender.1 0, c.sender.2 0), (c.receiver.1, c.receiver.2 0))) ∘
      (fun t => Correlation.ofCoins t.1 t.2.1 t.2.2)) ∘ coinOrder = jointOutcomes := by
    funext i
    simp only [Function.comp_apply, Correlation.ofCoins_sender, Correlation.ofCoins_receiver]
    fin_cases i <;> decide
  rw [h, PMF.map_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]

-- No vector coordinates are sampled at length zero.
example (Δ : ZMod 2) :
    let empty : Fin 0 → ZMod 2 := 0
    let c := Correlation.ofCoins empty empty Δ
    c.sender = (empty, empty) ∧ c.receiver = (Δ, empty) := by
  dsimp only
  simp only [Correlation.ofCoins_sender, Correlation.ofCoins_receiver, Prod.mk.injEq, true_and]
  exact Subsingleton.elim _ _

-- The global key is still uniform when both vector factors are singletons.
example (Δ : ZMod 2) :
    ((Correlation.sample (ZMod 2) 0).map fun c => c.receiver.1) Δ = (2 : ℝ≥0∞)⁻¹ := by
  let e : ((Fin 0 → ZMod 2) × (Fin 0 → ZMod 2) × ZMod 2) ≃ ZMod 2 :=
    (Equiv.uniqueProd _ (Fin 0 → ZMod 2)).trans (Equiv.uniqueProd _ (Fin 0 → ZMod 2))
  rw [Correlation.sample_eq_map_uniform, PMF.map_comp]
  have h : (fun c : Correlation (ZMod 2) 0 => c.receiver.1) ∘
      (fun t : (Fin 0 → ZMod 2) × (Fin 0 → ZMod 2) × ZMod 2 =>
        Correlation.ofCoins t.1 t.2.1 t.2.2) = (e : _ → _) := by
    funext t
    simp only [Function.comp_apply, Correlation.ofCoins_receiver, e, Equiv.trans_apply,
      Equiv.uniqueProd_apply]
  rw [h, Cslib.Probability.PMF.uniformOfFintype_map_equiv,
    Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat]

private def u₅ : Fin 2 → ZMod 5 := ![1, 3]
private def v₅ : Fin 2 → ZMod 5 := ![2, 1]
private def x₅ : Fin 2 → ZMod 5 := ![4, 2]
private def q₅ : Fin 2 → ZMod 5 := ![1, 3]
private def k₅ : Fin 2 → ZMod 5 := ![3, 4]
private def weights : Fin 2 → ZMod 5 := ![1, 2]

-- q = (2 + 4, 1 + 12) mod 5. Check both views before any correction.
example : (Correlation.ofCoins u₅ v₅ 4).sender = (u₅, v₅) ∧
    (Correlation.ofCoins u₅ v₅ 4).receiver = (4, q₅) := by
  simp only [Correlation.ofCoins_sender, Correlation.ofCoins_receiver, Prod.mk.injEq, true_and]
  funext i
  fin_cases i <;> decide

-- d = (3, -1) and q + 4 • d = (1 + 12, 3 - 4) mod 5.
-- These exact key values are checked without the correction correctness theorem.
example : correctedKey (4 : ZMod 5) q₅ (x₅ - u₅) = k₅ := by
  funext i
  rw [correctedKey_apply]
  fin_cases i <;> decide

-- Directly check the two openings, then the opening of the combination (3, 4, 1).
example (i : Fin 2) : IsAuthenticated 4 (x₅ i) (v₅ i) (k₅ i) := by
  rw [isAuthenticated_iff]
  fin_cases i <;> decide

example :
    (∑ i, weights i • x₅ i) = 3 ∧ (∑ i, weights i • v₅ i) = 4 ∧
    (∑ i, weights i • k₅ i) = 1 ∧ IsAuthenticated (4 : ZMod 5) 3 4 1 := by
  rw [isAuthenticated_iff]
  simp only [Fin.sum_univ_two]
  decide

example : ¬ IsAuthenticated (4 : ZMod 5) 2 4 1 := by
  rw [isAuthenticated_iff]
  decide

-- An empty combination authenticates the zero value with zero tag and zero key.
example (a x m k : Fin 0 → ZMod 5) :
    IsAuthenticated 4 (∑ i, a i • x i) (∑ i, a i • m i) (∑ i, a i • k i) := by
  simp [isAuthenticated_iff]

-- Client: apply the two public laws to a whole witness and then open its weighted sum.
example :
    let c := Correlation.ofCoins u₅ v₅ 4
    let k := correctedKey c.receiver.1 c.receiver.2 (x₅ - c.sender.1)
    IsAuthenticated c.receiver.1 (∑ i, weights i • x₅ i) (∑ i, weights i • c.sender.2 i)
      (∑ i, weights i • k i) := by
  dsimp only
  exact isAuthenticated_sum_smul Finset.univ _ x₅ _ _ weights fun i _ =>
    Correlation.isAuthenticated_correctedKey (Correlation.ofCoins u₅ v₅ 4) x₅ i

end Cslib.Crypto.Protocols.VOLE
