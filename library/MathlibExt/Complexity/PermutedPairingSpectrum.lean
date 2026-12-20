/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A permuted Walsh pairing has an explicit spectrum and is flat for sign amplitudes.**
Use subsets of the $n$ coordinates to encode the second word and cube points for the
first. At $(x,y)$ the score is $g(y)\chi_{\pi(y)}(x)$, where $\pi$ permutes the subsets.
Its coefficient at $(A,z)$ is $2^{-n}g(\pi^{-1}A)\chi_{\pi^{-1}A}(z)$. In particular all
coefficients have magnitude $2^{-n}$ when every amplitude has magnitude one; conversely
flatness at that magnitude forces every amplitude to be a sign.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.18, p. 165, which asks for bentness after permuting the
second argument of the inner-product sign and multiplying by an arbitrary sign on that argument.
The signed coefficient formula and its extension to real amplitudes are proved here. -/
theorem permuted_pairing_spectrum {n : ℕ} (π : Equiv.Perm (Finset (Fin n)))
    (g : Finset (Fin n) → ℝ) :
    let c := fun (A : Finset (Fin n)) (z : BoolCube n) =>
      𝔼 y : Finset (Fin n), 𝔼 x : BoolCube n,
        (g y * cubeChi n (π y) x) * (cubeChi n A x * cubeChi n y z)
    (∀ A z, c A z = g (π.symm A) * cubeChi n (π.symm A) z / 2^n) ∧
      ((∀ A z, |c A z| = 1 / 2^n) ↔ ∀ y, |g y| = 1) := by
  intro c
  have val A z : c A z = g (π.symm A) * cubeChi n (π.symm A) z / 2^n := by
    have sectionValue y : (𝔼 x : BoolCube n,
        (g y * cubeChi n (π y) x) * (cubeChi n A x * cubeChi n y z)) =
        if y = π.symm A then g y * cubeChi n y z else 0 := by
      have eq x : (g y * cubeChi n (π y) x) * (cubeChi n A x * cubeChi n y z) =
          (g y * cubeChi n y z) * (cubeChi n (π y) x * cubeChi n A x) := by ring
      simp_rw [eq, ← mul_expect, ← boolFourierCoeff_eq_expect,boolFourierCoeff_cubeChi]
      by_cases h : y = π.symm A
      · subst y; simp
      · simp [h, show π y ≠ A from fun e => h (π.eq_symm_apply.mpr e)]
    dsimp only [c]; simp_rw [sectionValue]; rw [Fintype.expect_eq_sum_div_card]; simp
  refine ⟨val,?_⟩
  have absval (A : Finset (Fin n)) (z : BoolCube n) : |c A z| = |g (π.symm A)| / 2^n := by
    rw [val,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
    rcases mul_self_eq_one_iff.mp (cubeChi_mul_self n (π.symm A) z) with h|h <;> simp [h]
  constructor
  · intro h y; have e := h (π y) (fun _ => true); rw [absval,π.symm_apply_apply] at e
    exact (div_left_inj₀ (by positivity : (2:ℝ)^n ≠ 0)).mp e
  · intro h A z; rw [absval,h]

end BooleanCube
