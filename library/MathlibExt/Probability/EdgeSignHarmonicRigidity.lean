/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Persistent real scores under signed walk transitions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan treats finite walk matrices. The signed update,
energy and one-dimensional rigidity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.EdgeSignHarmonicRigidity
open Finset
variable {I : Type*} [Fintype I]

/-- **Signed propagation of a vertex score.** Multiply the successor score by
the sign painted on the traversed edge before averaging over the next state.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan models finite walks with transition
probabilities. This signed propagation is defined here. -/
def step (P e : I → I → ℝ) (f : I → ℝ) (i : I) := ∑ j,P i j*(e i j*f j)

/-- **Persistent signed scores on directed walk support.** With a strictly positive
stationary weight and signs of modulus one, the stationary quadratic defect equals half the
sum of squared edge disagreements weighted by $w_i P_{ij}$. On nonempty strongly connected
support a nonzero persistent reading
exists exactly when the signs come from vertex signs. Once one such reading is fixed every
other persistent reading is its scalar multiple. The transition rows must be stochastic,
but they need not be reversible and the positive stationary weights need not sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan describes walks on directed multigraphs. The
signed energy and classification of persistent scores are proved here. -/
theorem rigidity (P e : I → I → ℝ) (w : I → ℝ) (nn : ∀ i j, 0 ≤ P i j)
    (row : ∀ i, (∑ j, P i j) = 1) (pos : ∀ i, 0 < w i)
    (stat : ∀ j, (∑ i, w i * P i j) = w j) (sign : ∀ i j, e i j ^ 2 = 1)
    (conn : ∀ i j, Relation.ReflTransGen (fun a b ↦ 0 < P a b) i j) (root : I) :
    let ok := fun f : I → ℝ ↦ step P e f=f
    (∀ f,2*(∑ i,w i*f i*(f i-step P e f i))=∑ i,∑ j,w i*P i j*(f i-e i j*f j)^2) ∧
      ((∃ f,ok f ∧ f root≠0) ↔ ∃ s : I → ℝ,(∀ i,s i^2=1) ∧
        ∀ i j,0 < P i j → e i j=s i*s j) ∧
      (∀ f g,ok f → ok g → f root≠0 → ∀ i,g i=(g root/f root)*f i) := by
  classical
  intro ok
  have energy (f : I → ℝ) : 2*(∑ i,w i*f i*(f i-step P e f i))=
      ∑ i,∑ j,w i*P i j*(f i-e i j*f j)^2 := by
    have cell i j : w i*P i j*(f i-e i j*f j)^2=(w i*f i^2)*P i j-
        (2*w i*f i)*(P i j*(e i j*f j))+(w i*P i j)*(f j)^2 := by
      linear_combination w i*P i j*(f j)^2*sign i j
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,← mul_sum,row,mul_one]
    rw [sum_comm (f := fun i j ↦ w i*P i j*f j^2)]
    simp_rw [← sum_mul,stat]; dsimp only [step]; simp_rw [mul_sub,sum_sub_distrib,mul_sum]
    ring_nf; simp only [sum_mul]
  have edge {f} (h : ok f) {i j} (p : 0 < P i j) : f i=e i j*f j := by
    have en := energy f; change step P e f=f at h
    simp only [h,sub_self,mul_zero,sum_const_zero] at en
    have nn' a b := mul_nonneg (mul_nonneg (pos a).le (nn a b)) (sq_nonneg (f a-e a b*f b))
    have hit := (sum_eq_zero_iff_of_nonneg (fun a _ ↦ sum_nonneg (fun b _ ↦ nn' a b))).mp en.symm
    have z := (sum_eq_zero_iff_of_nonneg (fun b _ ↦ nn' i b)).mp (hit i (mem_univ i)) j (mem_univ j)
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp
      ((mul_eq_zero.mp z).resolve_left (mul_pos (pos _) p).ne'))
  have spread (F : I → ℝ) (eq : ∀ i j,0 < P i j → F i=F j) j : F root=F j := by
    induction conn root j with
    | refl => rfl
    | tail _ h ih => exact ih.trans (eq _ _ h)
  refine ⟨energy,⟨?_,?_⟩,?_⟩
  · rintro ⟨f,h,nz⟩; have sq i : f root^2=f i^2 := spread (fun j ↦ f j^2)
      (fun a b p ↦ by rw [edge h p,mul_pow,sign,one_mul]) i
    refine ⟨fun i ↦ f i/f root,fun i ↦ by rw [div_pow,← sq,div_self (pow_ne_zero _ nz)],?_⟩
    intro i j p; dsimp; rw [edge h p]; field_simp [nz]; linear_combination e i j*sq j
  · rintro ⟨s,sq,lab⟩; refine ⟨s,?_,fun z ↦ by have q := sq root; rw [z] at q; norm_num at q⟩
    funext i; dsimp [step]; have cell j : P i j*(e i j*s j)=P i j*s i := by
      rcases (nn i j).eq_or_lt with z|p; · rw [← z,zero_mul,zero_mul]
      rw [lab _ _ p]; linear_combination (P i j*s i)*sq j
    simp_rw [cell]; rw [← sum_mul,row,one_mul]
  · intro f g hf hg nz i
    have prop (k : I) : g k*f root=g root*f k := by
      induction conn root k with
      | refl => ring
      | @tail a b path p ih =>
        have ef := edge hf p; have eg := edge hg p
        have ne : e a b≠0 := fun z ↦ by have q := sign a b; rw [z] at q; norm_num at q
        apply mul_left_cancel₀ ne; linear_combination ih-f root*eg+g root*ef
    field_simp [nz]; linarith only [prop i]

end MathlibExt.Probability.EdgeSignHarmonicRigidity
