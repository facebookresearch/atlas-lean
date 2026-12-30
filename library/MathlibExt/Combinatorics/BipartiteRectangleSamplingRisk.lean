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
# Variance of a random bipartite rectangle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.3, Lemma 4.15 on counts between vertex sets, pp. 89–90; §3.5.4, variance expansion, pp.
68–69. Vadhan bounds edge discrepancies on fixed vertex sets from spectral information. This
fluctuation identity instead randomizes the two sets and keeps the edge table fixed; no expansion
is assumed.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BipartiteRectangleSamplingRisk
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

-- Application: with zero-one selectors `x`, `y` saying which vertices were included on each side,
-- `edges w x y` is the weighted edge mass of the sampled rectangle.
/-- **Bilinear weighted edge sum.** For real edge weights $w_{ij}$ ($i\in I$, $j\in J$, both
finite) and real vectors $x$ on $I$ and $y$ on $J$, `edges w x y` is
$\sum_i x_i\sum_j w_{ij}y_j$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.3, Lemma 4.15 on counts between vertex sets, pp. 89–90; §3.5.4, variance expansion, pp.
68–69. Vadhan measures edge mass between prescribed sets. -/
noncomputable def edges (w : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) := ∑ i,x i*(∑ j,w i j*y j)

private theorem first {X : Type*} [Fintype X] (p : X → ℝ) (u : X → I → ℝ) (m c : I → ℝ)
    (h : ∀ i, (∑ x, p x * u x i) = m i) : (∑ x, p x * (∑ i, c i * u x i)) = ∑ i, c i * m i := by
  simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [← h, mul_sum]
  apply sum_congr rfl; intro x _; ring

private theorem second {X : Type*} [Fintype X] [DecidableEq I] (p : X → ℝ) (u : X → I → ℝ)
    (m d c : I → ℝ)
    (h : ∀ i k, (∑ x, p x * (u x i * u x k)) = m i * m k + if i = k then d i else 0) :
    (∑ x,p x*(∑ i,c i*u x i)^2)=(∑ i,c i*m i)^2+∑ i,c i^2*d i := by
  classical
  have pt x : (∑ i,c i*u x i)^2=∑ i,∑ k,c i*c k*(u x i*u x k) := by
    rw [sq,sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]
    apply sum_congr rfl; intro k _; ring
  simp_rw [pt,mul_sum]; rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset I))]
  have inner i k : (∑ x,p x*(c i*c k*(u x i*u x k)))=c i*c k*(m i*m k+if i=k then d i else 0) := by
    rw [← h,mul_sum]; apply sum_congr rfl; intro x _; ring
  simp_rw [inner,mul_add,sum_add_distrib,mul_ite,mul_zero]; rw [sq,sum_mul]
  simp only [sum_ite_eq,mem_univ,ite_true]; congr 1
  · apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intro k _; ring
  · apply sum_congr rfl; intro i _; ring

/-- **Weighted moment identities for a bilinear edge sum.** Let $I,J,X,Y$ be finite, let
$p:X\to\mathbb{R}$ and $q:Y\to\mathbb{R}$ be arbitrary real weights, and for $x\in X$, $y\in Y$
let $u_x:I\to\mathbb{R}$, $v_y:J\to\mathbb{R}$; let $w_{ij}$ be real edge weights and
$a,d:I\to\mathbb{R}$, $b,e:J\to\mathbb{R}$. Assume, for all $i,k\in I$ and $j,l\in J$,
$\sum_x p(x)u_x(i)=a_i$, $\sum_x p(x)u_x(i)u_x(k)=a_ia_k+[i=k]\,d_i$,
$\sum_y q(y)v_y(j)=b_j$ and $\sum_y q(y)v_y(j)v_y(l)=b_jb_l+[j=l]\,e_j$.
Write $E(x,y)=\sum_i u_x(i)\sum_j w_{ij}v_y(j)$, $\mu=\sum_i a_i\sum_j w_{ij}b_j$,
$R_i=\sum_j w_{ij}b_j$ and $C_j=\sum_i w_{ij}a_i$. Then
$\sum_y q(y)\sum_x p(x)E(x,y)=\mu$ and
$$\sum_y q(y)\sum_x p(x)E(x,y)^2-\mu^2
=\sum_i R_i^2d_i+\sum_j C_j^2e_j+\sum_i\sum_j w_{ij}^2d_ie_j.$$
When $p$ and $q$ are nonnegative and each sums to one, the hypotheses say that the selectors on
each side have means $a$, $b$, variances $d$, $e$ and are pairwise uncorrelated, and the two
identities are the mean and the variance of $E$ under the product law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.3, Lemma 4.15 on counts between vertex sets, pp. 89–90; §3.5.4, variance expansion, pp.
68–69. Vadhan bounds discrepancy of fixed edge sets and expands sampling variance. Here the
random rectangle has an exact second moment rather than a spectral bound. -/
theorem moments {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq J]
    (p : X → ℝ) (q : Y → ℝ) (u : X → I → ℝ) (v : Y → J → ℝ) (w : I → J → ℝ)
    (a d : I → ℝ) (b e : J → ℝ)
    (hu : ∀ i, (∑ x, p x * u x i) = a i) (hv : ∀ j, (∑ y, q y * v y j) = b j)
    (uu : ∀ i k, (∑ x, p x * (u x i * u x k)) = a i * a k + if i = k then d i else 0)
    (vv : ∀ j k, (∑ y, q y * (v y j * v y k)) = b j * b k + if j = k then e j else 0) :
    let row := fun i ↦ ∑ j,w i j*b j
    let col := fun j ↦ ∑ i,w i j*a i
    let μ := edges w a b
    (∑ y,q y*(∑ x,p x*edges w (u x) (v y)))=μ ∧
    (∑ y,q y*(∑ x,p x*(edges w (u x) (v y))^2))-μ^2=
      (∑ i,(row i)^2*d i)+(∑ j,(col j)^2*e j)+∑ i,∑ j,(w i j)^2*d i*e j := by
  classical
  intro row col μ
  let z := fun y i ↦ ∑ j,w i j*v y j
  have atY y x : edges w (u x) (v y)=∑ i,z y i*u x i := by
    unfold edges; simp only [mul_comm (u x _),z]
  have transpose (s : J → ℝ) : (∑ i,(∑ j,w i j*s j)*a i)=∑ j,col j*s j := by
    simp only [col,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _; ring
  have zMom y : (∑ i,z y i*a i)=∑ j,col j*v y j := transpose _
  have target : (∑ j,col j*b j)=μ := by
    rw [← transpose]; dsimp [μ,edges]; simp_rw [mul_comm _ (a _)]
  constructor
  · simp_rw [atY,first p u a _ hu,zMom]; exact (first q v b _ hv).trans target
  · simp_rw [atY,second p u a d _ uu,zMom,mul_add,sum_add_distrib]; rw [second q v b e _ vv,target]
    have zr i : (∑ y,q y*(z y i)^2)=(row i)^2+∑ j,(w i j)^2*e j := second q v b e _ vv
    have term : (∑ y,q y*(∑ i,(z y i)^2*d i))=(∑ i,(row i)^2*d i)+∑ i,∑ j,(w i j)^2*d i*e j := by
      simp_rw [mul_sum]; rw [sum_comm,← sum_add_distrib]; apply sum_congr rfl; intro i _
      rw [show (∑ y,q y*((z y i)^2*d i))=(∑ y,q y*(z y i)^2)*d i by
        rw [sum_mul]; apply sum_congr rfl; intro y _; ring,zr,add_mul,sum_mul]; congr 1
      apply sum_congr rfl; intro j _; ring
    rw [term]; ring

end MathlibExt.Combinatorics.BipartiteRectangleSamplingRisk
