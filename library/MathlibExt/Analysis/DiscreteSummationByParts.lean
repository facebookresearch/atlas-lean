/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Module

/-! # Weighted summation by parts on a rectangle -/

namespace Finset

/-- **Summation by parts on a rectangle.** Let $u$ take values in a left module over a ring,
let $X,Y$ be scalar weights, and let $R=\{0,\ldots,m-1\}\times\{0,\ldots,n-1\}$ for natural
numbers $m,n$. Write $\Delta_x,\Delta_y$ for the forward differences in the two coordinates.
The weighted gradient sum on $R$ satisfies
$$
\sum_R (X_{i+1,j}\Delta_x u_{ij}+Y_{i,j+1}\Delta_y u_{ij})
=\sum_{j<n}(X_{mj}u_{mj}-X_{0j}u_{0j})+\sum_{i<m}(Y_{in}u_{in}-Y_{i0}u_{i0})
-\sum_R (\Delta_x X_{ij}+\Delta_y Y_{ij})u_{ij}.
$$
Thus the boundary uses normal weights only; the far corner $(m,n)$ is not used. The formula
also holds when either side length is zero. -/
public theorem sum_range_gradient_by_parts {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (m n : ℕ) (X Y : ℕ → ℕ → A) (u : ℕ → ℕ → E) :
    (∑ i ∈ range m, ∑ j ∈ range n,
        (X (i + 1) j • (u (i + 1) j - u i j) + Y i (j + 1) • (u i (j + 1) - u i j))) =
      (∑ j ∈ range n, (X m j • u m j - X 0 j • u 0 j)) +
      (∑ i ∈ range m, (Y i n • u i n - Y i 0 • u i 0)) -
      ∑ i ∈ range m, ∑ j ∈ range n,
        ((X (i + 1) j - X i j) + (Y i (j + 1) - Y i j)) • u i j := by
  let F i j := X i j • u i j
  let G i j := Y i j • u i j
  let d i j := ((X (i + 1) j - X i j) + (Y i (j + 1) - Y i j)) • u i j
  have hx : (∑ i ∈ range m, ∑ j ∈ range n, (F (i + 1) j - F i j)) =
      ∑ j ∈ range n, (F m j - F 0 j) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_range_sub (fun i ↦ F i j) m
  have hy : (∑ i ∈ range m, ∑ j ∈ range n, (G i (j + 1) - G i j)) =
      ∑ i ∈ range m, (G i n - G i 0) :=
    sum_congr rfl fun i _ ↦ sum_range_sub (G i) n
  calc
    _ = ∑ i ∈ range m, ∑ j ∈ range n,
          ((F (i + 1) j - F i j) + (G i (j + 1) - G i j) - d i j) := by
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      simp only [F, G, d, smul_sub, add_smul, sub_smul]
      abel
    _ = (∑ i ∈ range m, ∑ j ∈ range n, (F (i + 1) j - F i j)) +
          (∑ i ∈ range m, ∑ j ∈ range n, (G i (j + 1) - G i j)) -
          ∑ i ∈ range m, ∑ j ∈ range n, d i j := by
      simp only [sum_sub_distrib, sum_add_distrib]
    _ = _ := by rw [hx, hy]

/-- **Gradient cancellation for a divergence-free rectangle flux.** Let $u$ be a function
valued in a left module over a ring, and $X,Y$ ring-valued weights. On the rectangle
$0\le i<m$, $0\le j<n$, suppose that $\Delta_x X+\Delta_y Y=0$, where both differences are
forward differences. Suppose the products $Xu$ agree on opposite vertical faces at each $j$,
and $Yu$ agree on opposite horizontal faces at each $i$. Then the sum of
$X_{i+1,j}\Delta_x u_{ij}+Y_{i,j+1}\Delta_y u_{ij}$ is zero. In particular, vanishing normal
weights suffice; neither directional sum has to vanish separately. Empty rectangles are allowed. -/
public theorem sum_range_gradient_eq_zero_of_divergence_eq_zero {A E : Type*}
    [Ring A] [AddCommGroup E] [Module A E] (m n : ℕ) (X Y : ℕ → ℕ → A) (u : ℕ → ℕ → E)
    (hdiv : ∀ i < m, ∀ j < n, (X (i + 1) j - X i j) + (Y i (j + 1) - Y i j) = 0)
    (hx : ∀ j < n, X m j • u m j = X 0 j • u 0 j)
    (hy : ∀ i < m, Y i n • u i n = Y i 0 • u i 0) :
    (∑ i ∈ range m, ∑ j ∈ range n,
        (X (i + 1) j • (u (i + 1) j - u i j) + Y i (j + 1) • (u i (j + 1) - u i j))) = 0 := by
  rw [sum_range_gradient_by_parts]
  have h₁ := sum_eq_zero (s := range n) fun j hj ↦ sub_eq_zero.mpr (hx j (mem_range.mp hj))
  have h₂ := sum_eq_zero (s := range m) fun i hi ↦ sub_eq_zero.mpr (hy i (mem_range.mp hi))
  rw [h₁, h₂, zero_add, zero_sub, neg_eq_zero]
  refine sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ?_
  rw [hdiv i (mem_range.mp hi) j (mem_range.mp hj), zero_smul]

end Finset
