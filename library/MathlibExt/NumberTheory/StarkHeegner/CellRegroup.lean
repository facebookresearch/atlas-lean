/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.CellContinuity
public import MathlibExt.NumberTheory.StarkHeegner.EpsteinBlock
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Complete row blocks as partial sums of cells

There is no interchange of conditionally convergent sums: first reindex each absolutely convergent
row; then use only finite addition in the height variable.
-/

namespace MetaMathlibExt.StarkHeegner

private lemma row_residues {k : ℕ} [NeZero k] (f : ℤ → ℝ) (hf : Summable f) :
    ∀ a : Fin k, Summable (fun i : ℤ ↦ f (i * k + a.val)) := by
  intro a
  apply hf.comp_injective
  intro x y he
  change x * (k : ℤ) + a.val = y * k + a.val at he
  exact mul_right_cancel₀ (by exact_mod_cast NeZero.ne k : (k : ℤ) ≠ 0) (add_right_cancel he)

private lemma sum_row_residues {k : ℕ} [NeZero k] (f : ℤ → ℝ) (hf : Summable f) :
    (∑' i : ℤ, ∑ a : Fin k, f (i * k + a.val)) = ∑' x : ℤ, f x := by
  let e := (Int.divModEquiv k).symm
  have hs : Summable (fun z : ℤ × Fin k ↦ f (e z)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, hs.tsum_prod]
  simp [e, tsum_fintype]

/-- **Complete row blocks and cell strips.** At a real exponent $t$ at which each positive row
converges absolutely, the sum through $y=kN$ equals the sum of the first $N$ horizontal strips
of complete cells. This holds before any limit in height.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§5, (17.22)–(17.23))][openmaths2026classnumbersi]. -/
public theorem cell_prefix_eq_rows {k c : ℕ} [NeZero k] {t : ℝ}
    (hr : ∀ n : ℕ, Summable fun x : ℤ ↦ upperTerm c k t x (n + 1)) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑' i : ℤ, epsteinCell c k (i, j) t) =
      ∑ n ∈ Finset.range (k * N), ∑' x : ℤ, upperTerm c k t x (n + 1) := by
  let S (n : ℕ) := ∑' x : ℤ, upperTerm c k t x (n + 1)
  have hstrip (j : ℕ) : (∑' i : ℤ, epsteinCell c k (i, j) t) =
      ∑ b : Fin k, S (j * k + b.val) := by
    let G (b : Fin k) (x : ℤ) := upperTerm c k t x ((j : ℤ) * k + 1 + b.val)
    have hrow (b : Fin k) : Summable (G b) := by
      simpa only [G, Nat.cast_add, Nat.cast_mul, add_right_comm] using hr (j*k + b.val)
    have hinner (b : Fin k) : Summable fun i : ℤ ↦ ∑ a : Fin k, G b (i * k + a.val) :=
      summable_sum fun a _ ↦ row_residues _ (hrow b) a
    change (∑' i : ℤ, ∑ b : Fin k, ∑ a : Fin k, G b (i * k + a.val)) = _
    rw [Summable.tsum_finsetSum (fun b _ ↦ hinner b)]
    apply Finset.sum_congr rfl
    intro b hb
    rw [sum_row_residues _ (hrow b)]
    simp only [S, G, Nat.cast_add, Nat.cast_mul, add_right_comm]
  change _ = ∑ n ∈ Finset.range (k * N), S n
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add, hstrip,
      Fin.sum_univ_eq_sum_range (fun b ↦ S (N * k + b))]
    simp only [Nat.mul_comm]

/-- **Convergence of the horizontal blocks of cells.** When the cell weights are absolutely
summable and the individual positive rows are absolutely summable, the row blocks through $kN$
converge to the full sum of the cells as $N\to\infty$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§§5–6, (17.23)–(17.29))][openmaths2026classnumbersi]. -/
public theorem tendsto_row_blocks {k c : ℕ} [NeZero k] {t : ℝ}
    (hr : ∀ n : ℕ, Summable fun x : ℤ ↦ upperTerm c k t x (n + 1))
    (hs : Summable fun z ↦ epsteinCell c k z t) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (k * N), ∑' x : ℤ, upperTerm c k t x (n + 1))
      Filter.atTop (nhds (∑' z, epsteinCell c k z t)) := by
  have he : (∑' z : ℕ × ℤ, epsteinCell c k z.swap t) = _ :=
    (Equiv.prodComm ℕ ℤ).tsum_eq (fun z ↦ epsteinCell c k z t)
  rw [hs.prod_symm.tsum_prod] at he
  rw [← he]
  apply hs.prod_symm.prod.hasSum.tendsto_sum_nat.congr
  intro N
  exact cell_prefix_eq_rows hr N

end MetaMathlibExt.StarkHeegner
