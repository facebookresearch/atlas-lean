/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.InformationMeasures
public import MathlibExt.InformationTheory.EntropyReduction
public import MathlibExt.InformationTheory.ConditionalEntropy
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset
open scoped ENNReal

/-- **Empirical entropy of word differences is a translation-invariant pseudometric.**
On words of positive length $n$ over a finite abelian group, define $d(x,y)$ to be $n$
times the Shannon entropy in bits of $x_i-y_i$ at a uniformly drawn position $i$. This
quantity is nonnegative and symmetric, obeys the triangle inequality, and is invariant
under adding the same word to both arguments. Its value is zero exactly when the two words
differ by one fixed group element at every position. Thus only constant shifts are identified.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.10(a), p. 463, asks for symmetry and the triangle
inequality of the type-entropy norm and a metric modulo zero distance. The finite word
pseudometric in bits, including its explicit constant-shift criterion, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem empirical_difference_entropy {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 0 < n) :
    let U := PMF.ofFintype (fun _ : Fin n => (n : ℝ≥0∞)⁻¹) (by
      simp [nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (by simp)])
    let d := fun (x y : Fin n → G) => (n : ℝ) * shannonEntropy (U.map (fun i => x i - y i))
    (∀ x y, 0 ≤ d x y ∧ d x y = d y x ∧ (d x y = 0 ↔ ∃ c, ∀ i, x i - y i = c)) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧ ∀ x y z, d (x + z) (y + z) = d x y := by
  classical
  intro U d
  have n0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have mem i : i ∈ U.support := by simp [U]
  refine ⟨?_,?_,?_⟩
  · intro x y; refine ⟨mul_nonneg n0.le (shannonEntropy_nonneg _),?_,?_⟩
    · have h := shannonEntropy_map_of_injective (U.map fun i => x i-y i)
        (fun k : G => -k) neg_injective
      rw [PMF.map_comp] at h; simpa [d,Function.comp_def] using congrArg (fun v => (n:ℝ)*v) h.symm
    · dsimp only [d]; rw [mul_eq_zero]; simp only [n0.ne',false_or,shannonEntropy_eq_zero_iff]
      constructor
      · rintro ⟨c,hc⟩; refine ⟨c,?_⟩; intro i
        have z : x i-y i ∈ (U.map (fun i => x i-y i)).support := by
          rw [PMF.mem_support_map_iff]; exact ⟨i,mem i,rfl⟩
        simpa [hc] using z
      · rintro ⟨c,h⟩; refine ⟨c,?_⟩
        rw [show (fun i => x i-y i)=Function.const _ c from funext h,PMF.map_const]
  · intro x y z
    let f := fun i => (x i-y i,y i-z i)
    let J := U.map f
    have g := shannonEntropy_map_le J (fun p : G × G => p.1+p.2)
    have h := shannonEntropy_le_add J
    dsimp only [J] at g h; rw [PMF.map_comp] at g; simp only [PMF.map_comp] at h
    have sumEq : (fun i => (f i).1+(f i).2) = fun i => x i-z i := by funext; dsimp [f]; abel
    dsimp only [Function.comp_def] at g h; rw [sumEq] at g
    dsimp only [d]; rw [← mul_add]; exact mul_le_mul_of_nonneg_left (g.trans h) n0.le
  · intro x y z; dsimp only [d]; simp only [Pi.add_apply,add_sub_add_right_eq_sub]

end InformationTheory
