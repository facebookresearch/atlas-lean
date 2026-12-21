/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset Set

/-- **Conditional mutual information is the closest Markov-chain divergence.**
Fix a strictly positive joint law $p(x,y,z)$ on three finite nonempty alphabets. Among
positive Markov laws of the form $q(x,y)K(z\mid y)$, the smallest $D(p\Vert qK)$ is
$I(X;Z\mid Y)$ in nats. It is attained with $q=p_{XY}$ and $K=p_{Z\mid Y}$. Relative to
this optimum, any competitor pays exactly $D(p_{XY}\Vert q)$ plus the $p_Y$-average of
$D(p_{Z\mid Y}\Vert K)$. Here conditional information is the expectation of the log ratio
$p(x,y,z)p_Y(y)/(p_{XY}(x,y)p_{YZ}(y,z))$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §4.1, (4.6) and its decomposition, p. 69, for positive finite laws.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem markov_family_kl_projection {X Y Z : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Fintype Z] [Nonempty Z] (p : X → Y → Z → ℝ) (hp : ∀ x y z, 0 < p x y z)
    (pn : ∑ x, ∑ y, ∑ z, p x y z = 1) :
    let a := fun x y => ∑ z, p x y z
    let b := fun y z => ∑ x, p x y z
    let m := fun y => ∑ z, b y z
    let L := fun y z => b y z / m y
    let I := ∑ x, ∑ y, ∑ z, p x y z * log (p x y z * m y / (a x y * b y z))
    let D := fun q K => ∑ x, ∑ y, ∑ z, p x y z * log (p x y z / (q x y * K y z))
    let feasible := fun (q : X → Y → ℝ) (K : Y → Z → ℝ) => (∀ x y, 0 < q x y) ∧
      (∑ x, ∑ y, q x y) = 1 ∧ (∀ y z, 0 < K y z) ∧ ∀ y, ∑ z, K y z = 1
    IsLeast {v | ∃ q K, feasible q K ∧ v = D q K} I ∧ ∀ q K, feasible q K →
      D q K = I + (∑ x, ∑ y, a x y * log (a x y / q x y)) +
        ∑ y, m y * ∑ z, L y z * log (L y z / K y z) := by
  classical
  intro a b m L I D feasible
  have ap x y : 0<a x y := sum_pos (fun z _ => hp _ _ z) univ_nonempty
  have bp y z : 0<b y z := sum_pos (fun x _ => hp x _ _) univ_nonempty
  have mp y : 0<m y := sum_pos (fun z _ => bp y z) univ_nonempty
  have lp y z : 0<L y z := div_pos (bp y z) (mp y)
  have ln y : ∑ z, L y z=1 := by dsimp only [L]; rw [← sum_div]; exact div_self (mp y).ne'
  have e q K (h : feasible q K) : D q K = I + (∑ x, ∑ y, a x y*log (a x y/q x y))+
      ∑ y, m y*∑ z, L y z*log (L y z/K y z) := by
    have atom x y z : p x y z * log (p x y z/(q x y*K y z)) =
        p x y z*log (p x y z*m y/(a x y*b y z)) + p x y z*log (a x y/q x y) +
        p x y z*log (L y z/K y z) := by
      dsimp only [L]
      rw [log_div (hp _ _ _).ne' (mul_pos (h.1 _ _) (h.2.2.1 _ _)).ne',
        log_mul (h.1 _ _).ne' (h.2.2.1 _ _).ne',
        log_div (mul_pos (hp _ _ _) (mp _)).ne' (mul_pos (ap _ _) (bp _ _)).ne',
        log_mul (hp _ _ _).ne' (mp _).ne',log_mul (ap _ _).ne' (bp _ _).ne',
        log_div (ap _ _).ne' (h.1 _ _).ne',
        log_div (div_pos (bp _ _) (mp _)).ne' (h.2.2.1 _ _).ne',log_div (bp _ _).ne' (mp _).ne']
      ring
    dsimp only [D,I]; simp_rw [atom,sum_add_distrib,← sum_mul]; congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [← sum_mul,← mul_assoc]
    congr 1
    exact (mul_div_cancel₀ _ (mp y).ne').symm
  have ok : feasible a L := ⟨ap,pn,lp,ln⟩
  have opt : D a L=I := by rw [e a L ok]; simp
  refine ⟨⟨⟨a,L,ok,opt.symm⟩,?_⟩,e⟩; rintro _ ⟨q,K,h,rfl⟩; rw [e q K h]
  have joint := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ
    (fun t : X × Y => a t.1 t.2) (fun t => q t.1 t.2) (fun t _ => (ap _ _).le) (fun t _ => h.1 _ _)
  have norm : ∑ x, ∑ y, a x y=1 := pn
  simp only [Fintype.sum_prod_type,norm,h.2.1,div_one,log_one,mul_zero] at joint
  have rows y := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ (L y) (K y)
    (fun z _ => (lp _ _).le) (fun z _ => h.2.2.1 _ _)
  simp only [ln,h.2.2.2,div_one,log_one,mul_zero] at rows
  linarith [sum_nonneg (s := univ) fun y _ => mul_nonneg (mp y).le (rows y)]

end InformationTheory
