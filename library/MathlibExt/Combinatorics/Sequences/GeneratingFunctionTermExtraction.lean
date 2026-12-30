/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-! # Term extraction from generating function values
-/

/--
**Recovering a sequence term from its generating function.** Let $t_0, t_1, t_2, \dots$ be
natural numbers and let $c$, $m$, $N$ be natural numbers with $c \ge 2$ and $2 \le m \le N$.
Suppose that the real series $\sum_{k \ge 0} t_k \, (c^{-N})^k$ is summable and that
$t_j < c^{j-2}$ for every $j \ge m$. Then

$$t_N = \Bigl\lfloor c^{N^2} \sum_{k \ge 0} t_k \, (c^{-N})^k \Bigr\rfloor \bmod c^N.$$

Source: M. Prunescu and J. M. Shunia, "On Modular Representations of
C-Recursive Integer Sequences", Journal of Integer Sequences 28 (2025),
Article 25.5.3, Theorem `ThmExtraction1`, source lines 169–173,
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Prunescu/prunescu3.tex>.
The paper attributes the result to Prunescu and Sauras-Altuzarra.
Only the first representation (for `N ≥ m ≥ 2` with `t j < c ^ (j - 2)`)
is recorded, not the `c ≥ 8` variant for all `n ≥ 1`.

Proves `Wanted` entry `generating_function_term_extraction`.
-/
theorem generating_function_term_extraction
    (t : ℕ → ℕ) (c m N : ℕ)
    (hc : 2 ≤ c) (hm : 2 ≤ m) (hmN : m ≤ N)
    (hconv : Summable (fun k : ℕ => (t k : ℝ) * (((c : ℝ) ^ N)⁻¹) ^ k))
    (hbound : ∀ j, m ≤ j → t j < c ^ (j - 2)) :
    t N = Nat.floor ((c : ℝ) ^ (N ^ 2) *
      (∑' k : ℕ, (t k : ℝ) * (((c : ℝ) ^ N)⁻¹) ^ k)) % c ^ N := by
  have hN : 2 ≤ N := le_trans hm hmN
  have hcpos : 0 < c := by omega
  have hBpos : (0 : ℝ) < (c : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr hcpos) N
  have hC : (c : ℝ) ^ (N ^ 2) = ((c : ℝ) ^ N) ^ N := by rw [pow_two, pow_mul]
  let g (k : ℕ) := (c : ℝ) ^ (N ^ 2) * ((t k : ℝ) * (((c : ℝ) ^ N)⁻¹) ^ k)
  have hg : Summable g := hconv.mul_left _
  -- Through index N the scaled terms are integers, and the earlier ones vanish modulo c^N.
  have hhead : (∑ k ∈ Finset.range (N + 1), g k) =
      ((∑ k ∈ Finset.range (N + 1), t k * (c ^ N) ^ (N - k) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    dsimp only [g]
    rw [hC, inv_pow, mul_left_comm (((c : ℝ) ^ N) ^ N) (t k : ℝ), ← pow_sub₀ _ hBpos.ne' hkN,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hfactor : c ^ N ∣ ∑ k ∈ Finset.range N, t k * (c ^ N) ^ (N - k) :=
    Finset.dvd_sum fun k hk =>
      (dvd_pow_self _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne').mul_left _
  let tail (i : ℕ) := g (i + (N + 1))
  have htail (i : ℕ) : tail i = (t (i + (N + 1)) : ℝ) / ((c : ℝ) ^ N) ^ (1 + i) := by
    dsimp only [tail, g]
    rw [hC, inv_pow, mul_left_comm (((c : ℝ) ^ N) ^ N) (t (i + (N + 1)) : ℝ),
      mul_comm (((c : ℝ) ^ N) ^ N), ← inv_pow_sub₀ hBpos.ne' (by omega : N ≤ i + (N + 1)),
      show i + (N + 1) - N = 1 + i by omega, inv_pow, div_eq_mul_inv]
  have htail_nonneg (i : ℕ) : 0 ≤ tail i := by
    rw [htail]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hBpos.le _)
  have htail_bound (i : ℕ) : tail i < (1 / 2 : ℝ) ^ (1 + i) := by
    rw [htail, div_pow, one_pow, div_lt_div_iff₀ (pow_pos hBpos _) (pow_pos (by norm_num) _),
      one_mul, ← pow_mul]
    norm_cast
    calc
      _ < c ^ (i + (N + 1) - 2) * c ^ (1 + i) :=
        Nat.mul_lt_mul_of_lt_of_le (hbound _ (by omega)) (Nat.pow_le_pow_left hc _)
          (Nat.pow_pos hcpos)
      _ ≤ c ^ (N * (1 + i)) := by
        rw [← pow_add, mul_add, mul_one]
        apply Nat.pow_le_pow_right hcpos
        have hi : 2 * i ≤ N * i := Nat.mul_le_mul_right i hN
        omega
  have hUb : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (1 + i)) 1 := by
    convert hasSum_geometric_two' (1 : ℝ) using 2 with i
    rw [div_pow, one_pow, Nat.add_comm, pow_succ', div_div]
  have hTlt : (∑' i, tail i) < 1 :=
    (Summable.tsum_lt_tsum_of_nonneg htail_nonneg (fun i => (htail_bound i).le)
      (htail_bound 0) hUb.summable).trans_eq hUb.tsum_eq
  have hfloor : Nat.floor (∑' k, g k) = ∑ k ∈ Finset.range (N + 1), t k * (c ^ N) ^ (N - k) := by
    rw [← hg.sum_add_tsum_nat_add (N + 1), hhead, add_comm,
      Nat.floor_add_natCast (tsum_nonneg htail_nonneg), Nat.floor_eq_zero.mpr hTlt, zero_add]
  have htNlt : t N < c ^ N :=
    (hbound N hmN).trans_le (Nat.pow_le_pow_right hcpos (Nat.sub_le _ _))
  rw [← hconv.tsum_mul_left, hfloor, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd hfactor, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt htNlt]

end MetaMathlibExt
