/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.LimitShadows
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Finite binary shadows with an infinite reconstructed compact set -/

public noncomputable section

open Set Function Topology TopologicalSpace

namespace VietorisLimit

local notation "res" => (fun i j (h : i ≤ j) (v : Fin j → ℝ) (k : Fin i) ↦ v (Fin.castLE h k))
local notation "L" => InverseLimit.carrier res
local notation "bit(" b ")" => ite (b = true) (1 : ℝ) 0

private def wordMap (n : ℕ) (b : Fin n → Bool) (i : Fin n) : ℝ := bit(b i)

private lemma word_inj (n : ℕ) : Injective (wordMap n) := by
  intro b c eq; funext i; have h := congrFun eq i
  change bit(b i) = bit(c i) at h; cases hb : b i <;> cases hc : c i <;> simp_all

private def thread (b : ℕ → Bool) : L := ⟨fun n ↦ wordMap n (fun i ↦ b i.val),fun _ _ _ ↦ rfl⟩

private lemma thread_cont : Continuous thread := by
  apply Continuous.subtype_mk; apply continuous_pi; intro n; apply continuous_pi; intro i
  have hc : Continuous (fun t : Bool ↦ bit(t)) := continuous_of_discreteTopology
  exact hc.comp (continuous_apply i.val)

private lemma thread_inj : Injective thread := by
  intro a b h; funext n
  exact congrFun (word_inj (n+1) (congrArg (fun x : L ↦ x.val (n+1)) h)) ⟨n,Nat.lt_succ_self n⟩

/-- **Finite prefix shadows can reconstruct the entire Cantor space.**

Take the inverse system of real coordinate spaces $\mathbb R^n$ with the truncation maps.
There is a compact set of threads homeomorphic to the product of countably many two-point
spaces. At length $n$ its shadow is exactly the binary words, of cardinality $2^n$. Thus the
reconstructed compact set is infinite although every coordinate image is finite. The
homeomorphism records each bit in its corresponding real coordinate.

Source: Binary-prefix example derived here to distinguish stagewise finite from uniformly bounded
finite shadows in the compact Vietoris comparison. D. Hofmann, R. Neves and P. Nora, [*Limits in
categories of Vietoris coalgebras*](https://arxiv.org/pdf/1612.03318v2), arXiv:1612.03318v2 (2017),
Theorem 3.39, p. 17, states the general preservation theorem. -/
theorem binary_shadows : ∃ K : Compacts L,
    (∃ e : (ℕ → Bool) ≃ₜ K, ∀ b n (j : Fin n), (e b).val.val n j = bit(b j.val)) ∧
    (K : Set L).Infinite ∧ ∀ n : ℕ, let A := (fun x : L ↦ x.val n) '' (K : Set L)
      A = {v : Fin n → ℝ | ∀ j, v j = 0 ∨ v j = 1} ∧ A.encard = (2 : ℕ∞)^n := by
  classical
  let K : Compacts L := ⟨range thread,isCompact_range thread_cont⟩
  let e := Equiv.ofInjective thread thread_inj
  have he : Continuous e := thread_cont.subtype_mk _
  refine ⟨K,⟨he.homeoOfEquivCompactToT2 (f := e),fun _ _ _ ↦ rfl⟩,?_,?_⟩
  · exact infinite_range_of_injective thread_inj
  · intro n; dsimp only
    have eq : (fun x : L ↦ x.val n) '' (K : Set L) = range (wordMap n) := by
      ext v; constructor
      · rintro ⟨_,⟨b,rfl⟩,rfl⟩; exact mem_range_self (fun i : Fin n ↦ b i.val)
      · rintro ⟨w,rfl⟩; let b (i : ℕ) := if hi : i < n then w ⟨i,hi⟩ else false
        exact ⟨thread b,mem_range_self b,by funext i; simp [thread,wordMap,b,i.prop]⟩
    rw [eq]; constructor
    · ext v; constructor
      · rintro ⟨w,rfl⟩ j; by_cases hb : w j = true <;> simp [wordMap,hb]
      · intro h; let w (j : Fin n) := decide (v j = 1)
        exact ⟨w,funext fun j ↦ by rcases h j with h | h <;> simp [wordMap,w,h]⟩
    · rw [(word_inj n).encard_range,ENat.card_eq_coe_fintype_card]; simp

end VietorisLimit
