/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped BigOperators

/-- **Uniform amplitude bound for a product test's exact coordinate interaction.**
A real score is evaluated on $n$ independent letters from one positive probability law
on a nonempty finite alphabet. At a fixed word $x$, keep the letters in $T$ from $x$ and
redraw the rest to obtain the conditional mean $m_T(x)$. For any set $S$ of coordinates,
the component $\sum_{T\subseteq S}(-1)^{|S|-|T|}m_T(x)$ has absolute value at most
$2^{|S|}$ times the largest absolute score on any word.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.19, p. 237, stated for a finite probability space with full
support, per Definition 8.1, p. 207 (not read; unverified), where the sup norm is the maximum over
words. The component is $f^{=S}$ as defined in the proof of Theorem 8.35, p. 218, from the
projections of Definition 8.17 (not read; unverified). The proof, and the case of a one-letter
alphabet, are derived here. -/
theorem product_interaction_amplitude {A : Type*} [Fintype A] [Nonempty A]
    (w : A → ℝ) (pos : ∀ a, 0 < w a) (law : (∑ a, w a) = 1) (n : ℕ)
    (f : (Fin n → A) → ℝ) (S : Finset (Fin n)) (x : Fin n → A) :
    let m := fun T : Finset (Fin n) => ∑ y : Fin n → A,
      (∏ i, w (y i))*f (fun i => if i ∈ T then x i else y i)
    |∑ T ∈ S.powerset, (-1 : ℝ)^(S.card-T.card)*m T| ≤
      2^S.card * univ.sup' univ_nonempty (fun y => |f y|) := by
  classical
  intro m; let M := univ.sup' univ_nonempty (fun y => |f y|)
  have weight : (∑ y : Fin n → A, ∏ i, w (y i))=1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : A) => w a)]; simp [law]
  have bound T : |m T|≤M := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ y : Fin n → A, (∏ i,w (y i))*M := by
        apply sum_le_sum; intro y _; rw [abs_mul,abs_of_nonneg (prod_nonneg fun _ _ => (pos _).le)]
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => (pos _).le)
        exact le_sup' (fun z => |f z|) (mem_univ _)
      _ = M := by rw [← sum_mul,weight,one_mul]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ ∈ S.powerset,M := by
      apply sum_le_sum; intro T _
      simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using bound T
    _ = _ := by simp [M]

end MathlibExt.Complexity
