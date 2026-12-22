/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Affinity testing with an anchored query.** Read a sign function at the all-positive
input, at independent uniform inputs $x,y$, and at their coordinatewise product. Test whether
the product of the first three replies equals the fourth. Signed parity functions always pass.
If the acceptance probability is at least $1-\varepsilon$, some signed parity differs from
the function on at most an $\varepsilon$ fraction of inputs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 1.29(d), p. 38, asks for an affinity test with three uniform query
points and one fixed point. Theorem 1.30, p. 32, states the BLR proximity bound for linearity.
The anchored test, its completeness and its distance guarantee for signed parities are proved
here. -/
theorem anchored_affinity_test {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    let c := f (fun _ => true)
    let acc := 𝔼 x, 𝔼 y, if c*f x*f y = f (cubeMul x y) then (1 : ℝ) else 0
    ((∃ S : Finset (Fin n), f = fun x => c * cubeChi n S x) → acc = 1) ∧
      ∀ ε : ℝ, 1-ε ≤ acc → ∃ S : Finset (Fin n), boolDist f (fun x => c * cubeChi n S x) ≤ ε := by
  intro c acc
  have hc : c = 1 ∨ c = -1 := hf _
  have square : c*c = 1 := mul_self_eq_one_iff.mpr hc
  constructor
  · rintro ⟨S,repr⟩
    have ok x y : c*f x*f y = f (cubeMul x y) := by
      rw [congrFun repr x,congrFun repr y,congrFun repr _,cubeChi_cubeMul]
      rcases hc with eq|eq <;> rw [eq] <;> ring
    simp [acc,ok]
  · intro ε h
    let g x := c*f x
    have sg x : g x = 1 ∨ g x = -1 := by
      rcases hc with a|a <;> rcases hf x with b|b <;> simp [g,a,b]
    have same x y : g x * g y = g (cubeMul x y) ↔ c*f x*f y = f (cubeMul x y) := by
      rcases hc with e|e <;> simp [g,e,neg_eq_iff_add_eq_zero,eq_neg_iff_add_eq_zero]
    have rate : blrAcceptProb g = acc := by simp only [blrAcceptProb,acc,same]
    obtain ⟨S,hs⟩ := blr_test sg (rate ▸ h)
    refine ⟨S,hs.trans_eq' ?_⟩
    unfold boolDist; apply expect_congr rfl; intro x _
    rcases hc with e|e <;> simp [g,e,eq_neg_iff_add_eq_zero,neg_eq_iff_add_eq_zero]

end BooleanCube
