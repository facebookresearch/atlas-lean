/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Polynomial.NewtonInterpolation
public import MathlibExt.Analysis.Polynomial.InterpolationError

/-!
# Divided differences and derivatives

Let `n ≥ 1`, and let `f` be of class `Cⁿ` on the closed interval from the least to the greatest of
`n + 1` distinct real nodes. Then the divided difference of `f` at the nodes equals its `n`-th
derivative at some point strictly between the least and the greatest node, divided by `n!`. For
`n = 1` this is the mean value theorem.

The nodes are indexed by `Fin (n + 1)`, and the divided difference is the last coefficient of
`Lagrange.dividedDifferences`. The proof follows the page and its source.
`MathlibExt.Analysis.Polynomial.interpolate_prefix_eq_newton` writes the interpolant on all the
nodes as the interpolant on the first `n` of them plus the last divided difference times the nodal
product. Evaluated at the last node, where the interpolant equals the function, this expresses the
interpolation error of the first `n` nodes at that node.
`MathlibExt.Analysis.Numerical.exists_lagrange_interpolation_error_eq`, which applies because `f`
is of class `Cⁿ` on that interval, expresses the same quantity through the `n`-th derivative, and
the nodal product is not zero because the nodes are distinct.
-/

@[expose] public section

open Finset Polynomial

namespace Lagrange

/-- **Divided differences and derivatives.** Let $n \ge 1$, and let $x_0, \dots, x_{n-1}, x$ be
$n + 1$ distinct real numbers, indexed by $\{0, \dots, n\}$ with $x$ last. Write $a$ and $b$ for
the least and the greatest of them, and suppose that $f$ has $n$ continuous derivatives on
$[a, b]$. Then for some $\xi \in (a, b)$ the divided difference of $f$ at these nodes satisfies

$$f[x_0, \dots, x_{n-1}, x] = \frac{f^{(n)}(\xi)}{n!}.$$

Source: [D. Levy, *Introduction to Numerical Analysis* (§3.7, Lemma 3.10 and its proof,
p. 33)][levy2021numerical]. The hypothesis is taken on $[a, b]$, as the source's proof needs: its
statement asks for a continuous $n$-th derivative on $(a, b)$, while its proof applies its
Theorem 3.9, which, applied there to the $n$ nodes $x_0, \dots, x_{n-1}$, assumes $n$ continuous
derivatives on $[a, b]$. -/
theorem exists_dividedDifferences_last_eq_iteratedDeriv {n : ℕ} (hn : 1 ≤ n)
    (y : Fin (n + 1) → ℝ) (hy : Function.Injective y) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc (univ.inf' univ_nonempty y) (univ.sup' univ_nonempty y))) :
    ∃ ξ ∈ Set.Ioo (univ.inf' univ_nonempty y) (univ.sup' univ_nonempty y),
      (dividedDifferences y hy f).val (Fin.last n) = iteratedDeriv n f ξ / (n.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set a := univ.inf' univ_nonempty y
  set b := univ.sup' univ_nonempty y
  have hmem : ∀ i, y i ∈ Set.Icc a b := fun i =>
    ⟨inf'_le _ (mem_univ i), le_sup' _ (mem_univ i)⟩
  have hab : a < b := by
    have hne : y 0 ≠ y (Fin.last (m + 1)) := fun h =>
      (Fin.castSucc_lt_last (0 : Fin (m + 1))).ne (hy h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt (hmem 0).1 (lt_of_lt_of_le h (hmem _).2)
    · exact lt_of_le_of_lt (hmem _).1 (lt_of_lt_of_le h (hmem 0).2)
  -- The first `m + 1` nodes, and the last node `x`.
  set y' : Fin (m + 1) → ℝ := fun i => y (Fin.castSucc i)
  have hy' : Function.Injective y' := hy.comp (Fin.castSucc_injective _)
  set x := y (Fin.last (m + 1))
  obtain ⟨ξ, hξ, herr⟩ := MathlibExt.Analysis.Numerical.exists_lagrange_interpolation_error_eq
    (n := m) hab (f := f) (by exact_mod_cast hf) y' hy' (fun i => hmem _)
    (hmem (Fin.last (m + 1)))
  refine ⟨ξ, hξ, ?_⟩
  obtain ⟨hQ, hstep⟩ := MathlibExt.Analysis.Polynomial.interpolate_prefix_eq_newton y hy f
  set A := (dividedDifferences y hy f).val
  have hstep' := hstep (Fin.last m)
  simp only [Fin.succ_last, Nat.succ_eq_add_one] at hstep'
  -- The interpolant on all the nodes equals `f` at the last node.
  have heval : (interpolate (Iic (Fin.last (m + 1))) y (f ∘ y)).eval x = f x :=
    (hQ (Fin.last (m + 1))).2.2.1 (Fin.last (m + 1)) le_rfl
  -- The interpolant on the first `m + 1` nodes is `evalInterpolant y' f`.
  have hprefix : interpolate (Iic (Fin.castSucc (Fin.last m))) y (f ∘ y) =
      interpolate univ y' (fun i => f (y' i)) := by
    symm
    apply (hQ (Fin.castSucc (Fin.last m))).2.2.2
    · have := degree_interpolate_le (s := (univ : Finset (Fin (m + 1)))) (fun i => f (y' i))
        hy'.injOn
      simpa [Fin.val_last] using this
    · intro i hi
      have hi' : i.val < m + 1 := by
        have := Fin.le_iff_val_le_val.mp hi
        simp at this
        omega
      have := eval_interpolate_at_node (s := (univ : Finset (Fin (m + 1)))) (fun j => f (y' j))
        hy'.injOn (mem_univ ⟨i.val, hi'⟩)
      simpa [y', Fin.castSucc] using this
  have hL : (interpolate (Iic (Fin.castSucc (Fin.last m))) y (f ∘ y)).eval x =
      evalInterpolant y' f x := by
    rw [hprefix, eval_interpolate_univ_eq_evalInterpolant]
  have hnodal : (nodal (Iio (Fin.last (m + 1))) y).eval x = ∏ i, (x - y' i) := by
    rw [eval_nodal, Fin.Iio_last_eq_map, prod_map]
    rfl
  have hprod : ∏ i, (x - y' i) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro i _ h
    exact (Fin.castSucc_lt_last i).ne' (hy (sub_eq_zero.mp h))
  have hnewton : f x = evalInterpolant y' f x + A (Fin.last (m + 1)) * ∏ i, (x - y' i) := by
    rw [← heval, hstep', eval_add, eval_mul, eval_C, hL, hnodal]
  have h2 : A (Fin.last (m + 1)) * ∏ i, (x - y' i) =
      iteratedDeriv (m + 1) f ξ / ((m + 1).factorial : ℝ) * ∏ i, (x - y' i) := by
    rw [← herr]
    linarith
  exact mul_right_cancel₀ hprod h2

end Lagrange
