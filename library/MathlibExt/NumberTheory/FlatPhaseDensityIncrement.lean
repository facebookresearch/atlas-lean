/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite density increment from a nearly constant phase on each cell

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §1.4, Lemma 1.6.
-/

namespace Finset

/-- **Density increment on a partition with small phase oscillation.**
Let a nonempty finite set be partitioned into nonempty cells $X_i$ indexed by a finite set
$I$, and let $A_i\subseteq X_i$. Write $N=\sum_i|X_i|$ and let $\alpha=\sum_i|A_i|/N$.
Let $u$ be a complex function of modulus at most one whose values differ by at most
$\varepsilon$ in each cell. If the absolute value of the sum of $(1_{A_i}(x)-\alpha)u(x)$
over all cells and elements is at least $\delta N$, with $0\le\varepsilon<\delta$, some
cell has density at least $\alpha+(\delta-\varepsilon)/2$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §1.4, Lemma 1.6 and proof, pp. 9–10. The general finite-partition version with explicit oscillation is derived here. -/
public theorem density_increment_of_flat_phase_partition {I : Type*} [Fintype I] [Nonempty I]
    (X : I → Type*) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    (A : ∀ i, Finset (X i)) (u : ∀ i, X i → ℂ) {α ε δ : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hδ : ε < δ) (hu : ∀ i x, ‖u i x‖ ≤ 1)
    (hosc : ∀ i x y, ‖u i x - u i y‖ ≤ ε)
    (hmean : ∑ i, ((A i).card : ℝ) = α * ∑ i, (Fintype.card (X i) : ℝ))
    (hcorr : δ * ∑ i, (Fintype.card (X i) : ℝ) ≤
      ‖∑ i, ∑ x : X i, (((if x ∈ A i then 1 else 0 : ℝ) - α : ℝ) : ℂ) * u i x‖) :
    ∃ i, (α + (δ - ε) / 2) * Fintype.card (X i) ≤ (A i).card := by
  classical
  let c (i : I) := (Fintype.card (X i) : ℝ)
  let w (i : I) (x : X i) : ℝ := (if x ∈ A i then 1 else 0) - α
  let d (i : I) := ((A i).card : ℝ) - α*c i
  have hd (i : I) : ∑ x, w i x = d i := by simp [w,d,c,sum_sub_distrib,mul_comm]
  have hzero : ∑ i, d i = 0 := by simp only [d,sum_sub_distrib,←mul_sum,hmean,c,sub_self]
  have bound (i : I) : ‖∑ x, (w i x : ℂ) * u i x‖ ≤ |d i| + c i * ε := by
    let z := u i (Classical.choice (inferInstance : Nonempty (X i)))
    have H : ∑ x, (w i x : ℂ)*u i x = (d i : ℂ)*z + ∑ x, (w i x : ℂ)*(u i x - z) := by
      rw [← hd,Complex.ofReal_sum,sum_mul,←sum_add_distrib]; apply sum_congr rfl
      intro x _; ring
    rw [H]; apply (norm_add_le ..).trans; apply add_le_add
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hu i _) (abs_nonneg _)).trans_eq (mul_one _)
    · apply (norm_sum_le ..).trans
      calc ∑ x, ‖(w i x : ℂ) * (u i x-z)‖ ≤ ∑ _ : X i, ε := by
             apply sum_le_sum; intro x _; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
             have hw : |w i x| ≤ 1 := by
               dsimp [w]; split <;> rw [abs_le] <;> constructor <;> linarith
             exact (mul_le_mul hw (hosc i x _) (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
           _ = _ := by simp [c]
  have htot : δ*(∑ i, c i) ≤ (∑ i, |d i|) + (∑ i, c i)*ε := calc
    _ ≤ ‖∑ i, ∑ x, (w i x : ℂ)*u i x‖ := hcorr
    _ ≤ ∑ i, ‖∑ x, (w i x : ℂ)*u i x‖ := norm_sum_le ..
    _ ≤ ∑ i, (|d i|+c i*ε) := sum_le_sum (fun i _ => bound i)
    _ = _ := by rw [sum_add_distrib,sum_mul]
  by_contra! h
  have H (i : I) : |d i| + d i < (δ-ε)*c i := by
    have := h i; have hi : 0 < c i := by dsimp [c]; exact_mod_cast Fintype.card_pos (α := X i)
    have hh := mul_pos (sub_pos.mpr hδ) hi
    change (A i).card < (α+(δ-ε)/2)*c i at this
    rcases le_or_gt 0 (d i) with hd' | hd'
    · rw [abs_of_nonneg hd']; dsimp [d]; linarith
    · rw [abs_of_neg hd']; linarith
  have HH := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => H i)
  rw [sum_add_distrib,hzero,add_zero,←mul_sum] at HH; linarith

/-- **A density increment from a large finite Fourier coefficient.**
Let $G$ be a finite abelian group partitioned into nonempty cells $X_i$ by a bijection $e$
from their disjoint union to $G$. Let $A_i\subseteq X_i$ have overall density $\alpha$ and
let $\chi:G\to\mathbb C$ be a circle-valued additive character. If $\chi$ oscillates by
at most $\varepsilon$ within each cell and the magnitude of the unnormalized Fourier sum
of the balanced indicator against $\chi$ is at least $\delta|G|$, where $\delta>\varepsilon$,
some cell has density at least $\alpha+(\delta-\varepsilon)/2$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §1.4, Lemma 1.6, pp. 9–10. The finite-group form is derived here; the Fourier sum uses the character without conjugation. -/
public theorem density_increment_of_character {G I : Type*} [AddCommGroup G]
    [Fintype I] [Nonempty I]
    (X : I → Type*) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    (e : (Σ i, X i) ≃ G) (χ : AddChar G Circle) (A : ∀ i, Finset (X i)) {α ε δ : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hδ : ε < δ)
    (hosc : ∀ i x y, ‖(χ (e ⟨i, x⟩) : ℂ) - χ (e ⟨i, y⟩)‖ ≤ ε)
    (hmean : ∑ i, ((A i).card : ℝ) = α * ∑ i, (Fintype.card (X i) : ℝ))
    (hcorr : δ * ∑ i, (Fintype.card (X i) : ℝ) ≤ ‖∑ i, ∑ x : X i,
      (((if x ∈ A i then 1 else 0 : ℝ) - α : ℝ) : ℂ) * (χ (e ⟨i, x⟩) : ℂ)‖) :
    ∃ i, (α + (δ - ε) / 2) * Fintype.card (X i) ≤ (A i).card :=
  density_increment_of_flat_phase_partition X A (fun i x => (χ (e ⟨i, x⟩) : ℂ)) hα hα' hδ
    (fun _ _ => (Circle.norm_coe _).le) hosc hmean hcorr

end Finset
