/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Stability of affine parallel-route equilibria under toll changes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ParallelTollStability

open Finset

/-- **Variational residual for a tolled flow.** At loads $x_i$ the perceived time on route
$i$ is $a_ix_i+b_i+p_i$. A candidate flow $x$ has residual at most $e$ on a feasible set $K$
if $x\in K$ and no feasible rerouting $y\in K$ saves more than $e$ at the times evaluated at
$x$: $\sum_i(x_i-y_i)(a_ix_i+b_i+p_i)\le e$. Zero residual is the Wardrop variational
inequality. No derivative of the delay is used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 8.1.7, p. 152, proves the unpriced equilibrium
inequality. The finite affine version with tolls and an explicit residual is defined here. -/
def Cert {I : Type*} [Fintype I] (K : Set (I → ℝ)) (a b p x : I → ℝ) (e : ℝ) :=
  x ∈ K ∧ ∀ y ∈ K, (∑ i, (x i - y i) * (a i * x i + b i + p i)) ≤ e

/-- **Toll perturbations control the weighted load displacement.** Fix one finite route set,
common affine delays and the same feasible set. Suppose $x,y$ have variational residuals $e,f$
under tolls $p,q$, respectively. Their slope-weighted squared displacement is bounded by the
work of the toll change plus $e+f$. With equal total demand, subtracting any constant from the
toll difference leaves this bound unchanged. The bound permits zero slopes; strictly positive
slopes suffice for uniqueness at fixed demand and unchanged tolls with zero residuals, as in
`common_shift`.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 8.1.7, p. 152, gives a one-flow variational
comparison. The two-toll estimate, common-offset cancellation and residual term are proved here. -/
theorem displacement {I : Type*} [Fintype I] (K : Set (I → ℝ)) (a b p q x y : I → ℝ)
    (e f : ℝ) (hx : Cert K a b p x e) (hy : Cert K a b q y f)
    (mass : (∑ i, x i) = ∑ i, y i) (c : ℝ) :
    (∑ i, a i * (x i - y i) ^ 2) ≤ (∑ i, (q i - p i - c) * (x i - y i)) + e + f := by
  have u := hx.2 y hy.1; have v := hy.2 x hx.1
  have z : (∑ i, c * (x i - y i))=0 := by rw [← mul_sum, sum_sub_distrib, mass, sub_self, mul_zero]
  have eq : (∑ i, (x i - y i) * (a i * x i + b i + p i))+
      (∑ i, (y i - x i) * (a i * y i + b i + q i)) =
      (∑ i, a i * (x i - y i) ^ 2) - (∑ i, (q i - p i - c) * (x i - y i))-
        (∑ i, c * (x i - y i)) := by
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  linarith

/-- **An exact equilibrium is invariant to a common toll shift.** Suppose two feasible flows
on the same finite network have equal total demand, strictly positive affine delay slopes,
and zero variational residuals. If every toll changes by the same real number, all route
loads coincide, not just their total latency.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 8.1.7, p. 152, gives the base variational
inequality. The invariance under a common toll shift is proved here. -/
theorem common_shift {I : Type*} [Fintype I] (K : Set (I → ℝ)) (a b p x y : I → ℝ)
    (c : ℝ) (ha : ∀ i, 0 < a i) (hx : Cert K a b p x 0)
    (hy : Cert K a b (fun i => p i + c) y 0) (mass : (∑ i, x i) = ∑ i, y i) : x=y := by
  have h := displacement K a b p _ x y 0 0 hx hy mass c
  simp only [add_sub_cancel_left, sub_self, zero_mul, sum_const_zero, add_zero] at h
  funext i
  have le := single_le_sum (s := univ)
    (fun j _ => mul_nonneg (ha j).le (sq_nonneg (x j - y j))) (mem_univ i)
  have z : (x i - y i) ^ 2 = 0 := (mul_eq_zero.mp (le_antisymm (le.trans h)
    (mul_nonneg (ha i).le (sq_nonneg _)))).resolve_left (ha i).ne'
  exact sub_eq_zero.mp (by simpa using z)

/-- **Sharpness on two parallel routes.** With unit demand, two delays $\ell_i(u)=u$ (unit
slopes, zero intercepts) and zero initial tolls, tolling only the second route by $t∈[0,1]$
changes its equilibrium load from $1/2$ to $(1-t)/2$. Both flows satisfy the exact variational
inequalities over the full feasible simplex. The displacement sum and the work of the toll change
are both $t²/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 8.1.7, p. 152, concerns equilibrium flows.
The two-link equality family for the perturbation estimate is proved here. -/
theorem two_links (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let K := {z : Bool → ℝ | (∀ i, 0 ≤ z i) ∧ z false + z true=1}
    let x := fun _ : Bool => (1 / 2 : ℝ)
    let y := fun i : Bool => if i then (1 - t) / 2 else (1 + t) / 2
    let q := fun i : Bool => if i then t else 0
    Cert K (fun _ => 1) (fun _ => 0) (fun _ => 0) x 0 ∧
      Cert K (fun _ => 1) (fun _ => 0) q y 0 ∧
      (∑ i, (x i - y i) ^ 2)=t ^ 2 / 2 ∧ (∑ i, q i * (x i - y i))=t ^ 2 / 2 := by
  intro K x y q; refine ⟨⟨?_, ?_⟩,⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨fun _ => by norm_num [x], by norm_num [x]⟩
  · rintro z ⟨_, hz⟩; simp [x]; linarith
  · refine ⟨?_, by dsimp [y]; ring⟩; intro i; cases i <;> dsimp [y] <;> linarith [ht.1, ht.2]
  · rintro z ⟨_, hz⟩; simp [y, q]; nlinarith [congrArg (fun v : ℝ => v * t) hz]
  · simp [x, y]; ring
  · simp [x, y, q]; ring

end MathlibExt.GameTheory.ParallelTollStability
