/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Bounds on finite differences of products and compositions

For a real sequence `u : ℕ → ℝ`, write `Δʲ u` for its order-`j` forward difference
`(fwdDiff 1)^[j] u`. Let `B ≥ 2` and `a ≥ 0`, and suppose that on the window of times
`t, …, t + n` the finite differences of some sequences decay like `ε aʲ j^{B j}`. Then the order-`n`
finite difference at `t` of their product decays like `aⁿ n^{B n}` (`abs_fwdDiff_iter_prod_le`).
So does that of their composition with a power series `∑ₖ cₖ yᵏ`, `|cₖ| ≤ Q Rᵏ`, that converges
for `|y| ≤ ρ`, when `n ≥ 1`, `ε ≤ ρ` and `24 R ε ≤ 5` (`abs_fwdDiff_iter_comp_le`; there no sign
condition on `a`, `R` or `ε` is needed). These are the forms of the product rule and of the
boundedness chain rule of Daskalakis, Fishelson and Golowich that their bound on the finite
differences of the loss sequences of Optimistic Hedge needs. The forms with `B ≥ 3`, and with
`6 R ε ≤ 1` and `a, R, ε ≥ 0`, are special cases.

## Implementation notes

* The discrete Leibniz rule `Δⁿ (f g) (t) = ∑_{i + j = n} (n choose i) Δⁱ f (t) Δʲ g (t + i)`
  gives, by induction on the number of factors, a bound by a recursively defined sum. That sum is
  at most `∏ᵣ (βᵣ + 2 εᵣ) aⁿ n^{B n}` when `B ≥ 2`, because `(n choose i) iⁱ jʲ ≤ nⁿ` (a term of
  the binomial expansion of `(i + j)ⁿ`) and
  `i^{(B - 1) i} j^{(B - 1) j} ≤ n^{(B - 1) n} (4⁻ⁱ + 4⁻ʲ)` for `i, j ≥ 1`. The latter is the
  `(B - 1)`-th power of `iⁱ jʲ 4^{min(i, j)} ≤ nⁿ`, which follows from the convexity of
  `x ↦ x log x`.
* For the composition, `Δⁿ (f ∘ u) (t) = ∑ₖ cₖ Δⁿ (uᵏ) (t)`, and `uᵏ` is a product of `k` factors.
  The linear term is bounded directly by `|c₁| |Δⁿ u (t)| ≤ Q R ε aⁿ n^{B n}`, which allows
  `24 R ε ≤ 5`.

## References

* C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General
  Games*, NeurIPS 2021; numbering of arXiv:2108.06924v2 (the version read), Lemmas 4.5 and 4.6 and
  Appendix B.
-/

@[expose] public section

namespace MathlibExt.Analysis.FiniteDifferenceChainRule

open Finset

private theorem fwdDiff_iter_succ_apply (f : ℕ → ℝ) (n t : ℕ) :
    (fwdDiff 1)^[n + 1] f t = (fwdDiff 1)^[n] f (t + 1) - (fwdDiff 1)^[n] f t := by
  rw [Function.iterate_succ_apply']
  rfl

private theorem fwdDiff_iter_const_succ (c : ℝ) (n t : ℕ) :
    (fwdDiff 1)^[n + 1] (fun _ : ℕ => c) t = 0 := by
  rw [Function.iterate_succ_apply, fwdDiff_const]
  simp [fwdDiff_iter_eq_sum_shift]

-- The discrete Leibniz rule.
private theorem fwdDiff_iter_mul (f g : ℕ → ℝ) (n t : ℕ) :
    (fwdDiff 1)^[n] (fun τ => f τ * g τ) t =
      ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) *
        ((fwdDiff 1)^[ij.1] f t * (fwdDiff 1)^[ij.2] g (t + ij.1)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [fwdDiff_iter_succ_apply, ih, ih,
      Finset.sum_antidiagonal_choose_succ_mul
        (fun i j => (fwdDiff 1)^[i] f t * (fwdDiff 1)^[j] g (t + i)) n,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    have hc : n.choose ij.2 = n.choose ij.1 := by
      rw [mem_antidiagonal] at hij
      rw [← hij, Nat.choose_symm_add]
    have e1 : (fwdDiff 1)^[ij.1] f (t + 1) =
        (fwdDiff 1)^[ij.1] f t + (fwdDiff 1)^[ij.1 + 1] f t := by
      rw [fwdDiff_iter_succ_apply]
      ring
    have e2 : (fwdDiff 1)^[ij.2] g (t + 1 + ij.1) =
        (fwdDiff 1)^[ij.2] g (t + ij.1) + (fwdDiff 1)^[ij.2 + 1] g (t + ij.1) := by
      rw [fwdDiff_iter_succ_apply, show t + ij.1 + 1 = t + 1 + ij.1 by ring]
      ring
    have e3 : (fwdDiff 1)^[ij.2] g (t + (ij.1 + 1)) =
        (fwdDiff 1)^[ij.2] g (t + ij.1) + (fwdDiff 1)^[ij.2 + 1] g (t + ij.1) := by
      rw [fwdDiff_iter_succ_apply, show t + ij.1 + 1 = t + (ij.1 + 1) by ring]
      ring
    rw [hc, e1, e2, e3]
    ring

private theorem abs_fwdDiff_iter_mul_le {f g : ℕ → ℝ} {F G : ℕ → ℝ} {n t : ℕ}
    (hf : ∀ j ≤ n, |(fwdDiff 1)^[j] f t| ≤ F j)
    (hg : ∀ j s, j + s ≤ n → |(fwdDiff 1)^[j] g (t + s)| ≤ G j) :
    |(fwdDiff 1)^[n] (fun τ => f τ * g τ) t| ≤
      ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * (F ij.1 * G ij.2) := by
  rw [fwdDiff_iter_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ij hij => ?_)
  rw [mem_antidiagonal] at hij
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have h1 := hf ij.1 (by omega)
  have h2 := hg ij.2 ij.1 (by omega)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) (Nat.cast_nonneg _)

-- The recursive bound on the finite differences of a product of `k` sequences.
private noncomputable def leib : (k : ℕ) → (Fin k → ℕ → ℝ) → ℕ → ℝ
  | 0, _, n => if n = 0 then 1 else 0
  | k + 1, M, n => ∑ ij ∈ antidiagonal n,
      (n.choose ij.1 : ℝ) * (M 0 ij.1 * leib k (fun r => M r.succ) ij.2)

private theorem abs_fwdDiff_iter_prod_le_leib : ∀ (k : ℕ) (f : Fin k → ℕ → ℝ) (M : Fin k → ℕ → ℝ)
    (n t : ℕ), (∀ r j s, j + s ≤ n → |(fwdDiff 1)^[j] (f r) (t + s)| ≤ M r j) →
    |(fwdDiff 1)^[n] (fun τ => ∏ r, f r τ) t| ≤ leib k M n
  | 0, f, M, n, t, _ => by
    simp only [univ_eq_empty, prod_empty, leib]
    cases n with
    | zero => simp
    | succ n => simp [fwdDiff_iter_const_succ]
  | k + 1, f, M, n, t, hyp => by
    have hsplit : (fun τ => ∏ r, f r τ) = fun τ => f 0 τ * ∏ r : Fin k, f r.succ τ := by
      funext τ
      exact Fin.prod_univ_succ _
    rw [hsplit, leib]
    refine abs_fwdDiff_iter_mul_le (F := M 0) (G := fun j => leib k (fun r => M r.succ) j)
      (fun j hj => by simpa using hyp 0 j 0 (by omega)) (fun j s hjs => ?_)
    exact abs_fwdDiff_iter_prod_le_leib k (fun r => f r.succ) (fun r => M r.succ) j (t + s)
      fun r j' s' h' => by simpa [add_assoc] using hyp r.succ j' (s + s') (by omega)

private theorem choose_mul_pow_le (i j : ℕ) :
    ((i + j).choose i : ℝ) * ((i : ℝ) ^ i * (j : ℝ) ^ j) ≤ ((i + j : ℕ) : ℝ) ^ (i + j) := by
  have h := add_pow (i : ℝ) (j : ℝ) (i + j)
  push_cast
  rw [h]
  have hmem : i ∈ range (i + j + 1) := mem_range.2 (by omega)
  refine le_trans (le_of_eq ?_) (single_le_sum (fun m _ => by positivity) hmem)
  rw [show i + j - i = j by omega]
  ring

private theorem pow_mul_pow_le_aux {D i j : ℕ} (hD : 1 ≤ D) (hij : 2 * i ≤ i + j) :
    (i : ℝ) ^ (D * i) * (j : ℝ) ^ (D * j) ≤
      ((i + j : ℕ) : ℝ) ^ (D * (i + j)) * (1 / 4 : ℝ) ^ i := by
  -- `iⁱ jʲ 4ⁱ ≤ (i + j)^(i + j)` for `i ≤ j`, by convexity of `x ↦ x log x`
  have hc : (i : ℝ) ^ i * (j : ℝ) ^ j * 4 ^ i ≤ ((i + j : ℕ) : ℝ) ^ (i + j) := by
    rcases Nat.eq_zero_or_pos i with h0 | hi
    · subst h0
      simp
    have hj : 0 < j := by omega
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hijR : (i : ℝ) ≤ j := by exact_mod_cast (by omega : i ≤ j)
    have hconv := Real.convexOn_mul_log
    set l : ℝ := ((j : ℝ) - i) / j with hl
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hj'.le
    have hl1 : l ≤ 1 := (div_le_one hj').2 (by linarith)
    have hn : ((i + j : ℕ) : ℝ) = i + j := by push_cast; ring
    have e1 : l * (i : ℝ) + (1 - l) * (i + j) = 2 * i := by rw [hl]; field_simp; ring
    have e2 : (1 - l) * (i : ℝ) + l * (i + j) = j := by rw [hl]; field_simp; ring
    have h1 := hconv.2 (x := (i : ℝ)) (y := (i : ℝ) + j) (Set.mem_Ici.2 hi'.le)
      (Set.mem_Ici.2 (by positivity)) hl0 (by linarith : 0 ≤ 1 - l) (by ring)
    have h2 := hconv.2 (x := (i : ℝ)) (y := (i : ℝ) + j) (Set.mem_Ici.2 hi'.le)
      (Set.mem_Ici.2 (by positivity)) (by linarith : 0 ≤ 1 - l) hl0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [e1] at h1
    rw [e2] at h2
    have hlog2 : Real.log (2 * i) = Real.log 2 + Real.log i := Real.log_mul (by norm_num) hi'.ne'
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog2] at h1
    rw [hn]
    have hpos : 0 < (i : ℝ) ^ i * (j : ℝ) ^ j * 4 ^ i := by positivity
    rw [← Real.log_le_log_iff hpos (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, hlog4]
    push_cast
    linarith
  have h4 : (i : ℝ) ^ i * (j : ℝ) ^ j ≤ ((i + j : ℕ) : ℝ) ^ (i + j) * (1 / 4 : ℝ) ^ i := by
    rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    exact hc
  calc (i : ℝ) ^ (D * i) * (j : ℝ) ^ (D * j) = ((i : ℝ) ^ i * (j : ℝ) ^ j) ^ D := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i D, mul_comm j D]
    _ ≤ (((i + j : ℕ) : ℝ) ^ (i + j) * (1 / 4 : ℝ) ^ i) ^ D :=
        pow_le_pow_left₀ (by positivity) h4 D
    _ = ((i + j : ℕ) : ℝ) ^ (D * (i + j)) * ((1 / 4 : ℝ) ^ i) ^ D := by
        rw [mul_pow, ← pow_mul, mul_comm (i + j) D]
    _ ≤ ((i + j : ℕ) : ℝ) ^ (D * (i + j)) * (1 / 4 : ℝ) ^ i := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
          (by omega)

private theorem pow_mul_pow_le {D i j : ℕ} (hD : 1 ≤ D) :
    (i : ℝ) ^ (D * i) * (j : ℝ) ^ (D * j) ≤
      ((i + j : ℕ) : ℝ) ^ (D * (i + j)) * ((1 / 4 : ℝ) ^ i + (1 / 4 : ℝ) ^ j) := by
  rcases le_total i j with h | h
  · refine (pow_mul_pow_le_aux hD (by omega)).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have := pow_mul_pow_le_aux (i := j) (j := i) hD (by omega)
    rw [show j + i = i + j by ring, mul_comm ((j : ℝ) ^ (D * j))] at this
    refine this.trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)

private theorem sum_geom_quarter_le (n : ℕ) :
    ∑ i ∈ range n, (1 / 4 : ℝ) ^ (i + 1) ≤ 1 / 3 := by
  have h := geom_sum_eq (show (1 / 4 : ℝ) ≠ 1 by norm_num) n
  have : ∑ i ∈ range n, (1 / 4 : ℝ) ^ (i + 1) = 1 / 4 * ∑ i ∈ range n, (1 / 4 : ℝ) ^ i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [this, h]
  have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  rw [div_eq_mul_inv]
  norm_num
  nlinarith

-- The key estimate: `∑_{i + j = n, i ≥ 1} C(n, i) i^{B i} j^{B j} ≤ 2 n^{B n}`.
private theorem sum_choose_pow_le {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    ∑ i ∈ range (n + 1), (if i = 0 then 0 else
      (n.choose i : ℝ) * ((i : ℝ) ^ (B * i) * ((n - i : ℕ) : ℝ) ^ (B * (n - i)))) ≤
      2 * (n : ℝ) ^ (B * n) := by
  obtain ⟨D, rfl⟩ : ∃ D, B = D + 1 := ⟨B - 1, by omega⟩
  have hD : 1 ≤ D := by omega
  -- each term
  have hterm : ∀ i ∈ range (n + 1), (if i = 0 then 0 else
      (n.choose i : ℝ) * ((i : ℝ) ^ ((D + 1) * i) * ((n - i : ℕ) : ℝ) ^ ((D + 1) * (n - i)))) ≤
      (n : ℝ) ^ ((D + 1) * n) * ((if i = n then 1 else 0) +
        (if 1 ≤ i ∧ i < n then (1 / 4 : ℝ) ^ i + (1 / 4 : ℝ) ^ (n - i) else 0)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp only [↓reduceIte]
      refine mul_nonneg (by positivity) (add_nonneg (by split_ifs <;> norm_num) ?_)
      split_ifs <;> positivity
    rcases Nat.lt_or_ge i n with hlt | hge
    · have hne : i ≠ 0 := by omega
      have hnn : i ≠ n := by omega
      simp only [hne, hnn, ↓reduceIte, zero_add, show 1 ≤ i ∧ i < n from ⟨h0, hlt⟩, and_self]
      obtain ⟨j, hj⟩ : ∃ j, n = i + j := ⟨n - i, by omega⟩
      rw [show n - i = j by omega]
      subst hj
      have hc := choose_mul_pow_le i j
      have hp := pow_mul_pow_le (i := i) (j := j) hD
      have e : ∀ m : ℕ, (m : ℝ) ^ ((D + 1) * m) = (m : ℝ) ^ m * (m : ℝ) ^ (D * m) := fun m => by
        rw [← pow_add]; ring_nf
      rw [e i, e j, e (i + j)]
      calc ((i + j).choose i : ℝ) * ((i : ℝ) ^ i * (i : ℝ) ^ (D * i) *
            ((j : ℝ) ^ j * (j : ℝ) ^ (D * j)))
          = (((i + j).choose i : ℝ) * ((i : ℝ) ^ i * (j : ℝ) ^ j)) *
              ((i : ℝ) ^ (D * i) * (j : ℝ) ^ (D * j)) := by ring
        _ ≤ ((i + j : ℕ) : ℝ) ^ (i + j) * (((i + j : ℕ) : ℝ) ^ (D * (i + j)) *
              ((1 / 4 : ℝ) ^ i + (1 / 4 : ℝ) ^ j)) :=
            mul_le_mul hc hp (by positivity) (by positivity)
        _ = _ := by ring
    · have hni : i = n := by omega
      subst hni
      simp [show i ≠ 0 by omega]
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [sum_add_distrib]
  have h1 : ∑ i ∈ range (n + 1), (if i = n then (1 : ℝ) else 0) = 1 := by
    rw [sum_ite_eq']
    simp
  have h2 : ∑ i ∈ range (n + 1), (if 1 ≤ i ∧ i < n then (1 / 4 : ℝ) ^ i + (1 / 4 : ℝ) ^ (n - i)
      else 0) ≤ ∑ i ∈ range n, (1 / 4 : ℝ) ^ (i + 1) + ∑ i ∈ range n, (1 / 4 : ℝ) ^ (i + 1) := by
    calc ∑ i ∈ range (n + 1), (if 1 ≤ i ∧ i < n then (1 / 4 : ℝ) ^ i + (1 / 4 : ℝ) ^ (n - i)
          else 0)
        ≤ ∑ i ∈ range (n + 1), ((if 1 ≤ i then (1 / 4 : ℝ) ^ i else 0) +
            (if i < n then (1 / 4 : ℝ) ^ (n - i) else 0)) := by
          refine sum_le_sum fun i _ => ?_
          split_ifs <;> first | omega | simp
      _ = ∑ i ∈ range n, (1 / 4 : ℝ) ^ (i + 1) + ∑ i ∈ range n, (1 / 4 : ℝ) ^ (i + 1) := by
          rw [sum_add_distrib]
          congr 1
          · rw [sum_range_succ']
            simp
          · rw [sum_range_succ]
            simp only [lt_irrefl, ↓reduceIte, add_zero]
            rw [← sum_range_reflect]
            refine sum_congr rfl fun i hi => ?_
            have := mem_range.1 hi
            simp only [show n - 1 - i < n by omega, ↓reduceIte,
              show n - (n - 1 - i) = i + 1 by omega]
  linarith [sum_geom_quarter_le n]

private theorem leib_le {B : ℕ} (hB : 2 ≤ B) {a : ℝ} (ha : 0 ≤ a) :
    ∀ (k : ℕ) (M : Fin k → ℕ → ℝ) (β ε : Fin k → ℝ), (∀ r j, 0 ≤ M r j) →
      (∀ r, M r 0 ≤ β r) → (∀ r j, 1 ≤ j → M r j ≤ ε r * (a ^ j * (j : ℝ) ^ (B * j))) →
      (∀ r, 0 ≤ ε r) → ∀ n, leib k M n ≤ (∏ r, (β r + 2 * ε r)) * (a ^ n * (n : ℝ) ^ (B * n))
  | 0, M, β, ε, _, _, _, _, n => by
    simp only [leib, univ_eq_empty, prod_empty, one_mul]
    split_ifs with h
    · subst h
      simp
    · positivity
  | k + 1, M, β, ε, hM, hβ, hε, hε0, n => by
    set K := ∏ r : Fin k, (β r.succ + 2 * ε r.succ)
    have hK : 0 ≤ K := prod_nonneg fun r _ => by
      have := (hM r.succ 0).trans (hβ r.succ)
      have := hε0 r.succ
      linarith
    have ih := fun j => leib_le hB ha k (fun r => M r.succ) (fun r => β r.succ)
      (fun r => ε r.succ) (fun r j => hM r.succ j) (fun r => hβ r.succ)
      (fun r j hj => hε r.succ j hj) (fun r => hε0 r.succ) j
    rw [leib, Fin.prod_univ_succ]
    calc ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) *
          (M 0 ij.1 * leib k (fun r => M r.succ) ij.2)
        ≤ ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) *
            (M 0 ij.1 * (K * (a ^ ij.2 * (ij.2 : ℝ) ^ (B * ij.2)))) := by
          refine sum_le_sum fun ij _ => ?_
          gcongr
          · exact hM 0 _
          · exact ih ij.2
      _ = K * ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
            (M 0 i * (a ^ (n - i) * ((n - i : ℕ) : ℝ) ^ (B * (n - i)))) := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ K * ((β 0 + 2 * ε 0) * (a ^ n * (n : ℝ) ^ (B * n))) := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          rw [sum_range_succ', add_comm]
          have hfirst : (n.choose 0 : ℝ) * (M 0 0 * (a ^ (n - 0) *
              ((n - 0 : ℕ) : ℝ) ^ (B * (n - 0)))) ≤ β 0 * (a ^ n * (n : ℝ) ^ (B * n)) := by
            simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
            exact mul_le_mul_of_nonneg_right (hβ 0) (by positivity)
          have hrest : ∑ i ∈ range n, (n.choose (i + 1) : ℝ) * (M 0 (i + 1) *
              (a ^ (n - (i + 1)) * ((n - (i + 1) : ℕ) : ℝ) ^ (B * (n - (i + 1))))) ≤
              ε 0 * a ^ n * ∑ i ∈ range (n + 1), (if i = 0 then 0 else
                (n.choose i : ℝ) * ((i : ℝ) ^ (B * i) *
                  ((n - i : ℕ) : ℝ) ^ (B * (n - i)))) := by
            rw [sum_range_succ']
            simp only [↓reduceIte, add_zero]
            rw [mul_sum]
            refine sum_le_sum fun i hi => ?_
            have hin : i + 1 ≤ n := by have := mem_range.1 hi; omega
            simp only [show i + 1 ≠ 0 by omega, ↓reduceIte]
            have hb := hε 0 (i + 1) (by omega)
            calc (n.choose (i + 1) : ℝ) * (M 0 (i + 1) * (a ^ (n - (i + 1)) *
                  ((n - (i + 1) : ℕ) : ℝ) ^ (B * (n - (i + 1)))))
                ≤ (n.choose (i + 1) : ℝ) * ((ε 0 * (a ^ (i + 1) *
                    ((i + 1 : ℕ) : ℝ) ^ (B * (i + 1)))) * (a ^ (n - (i + 1)) *
                    ((n - (i + 1) : ℕ) : ℝ) ^ (B * (n - (i + 1))))) := by
                  gcongr
              _ = ε 0 * a ^ n * ((n.choose (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) ^ (B * (i + 1)) *
                    ((n - (i + 1) : ℕ) : ℝ) ^ (B * (n - (i + 1))))) := by
                  rw [show a ^ n = a ^ (i + 1) * a ^ (n - (i + 1)) by
                    rw [← pow_add, show i + 1 + (n - (i + 1)) = n by omega]]
                  ring
          have hkey := sum_choose_pow_le hB n
          have hε00 := hε0 0
          calc (n.choose 0 : ℝ) * (M 0 0 * (a ^ (n - 0) * ((n - 0 : ℕ) : ℝ) ^ (B * (n - 0)))) +
                ∑ i ∈ range n, (n.choose (i + 1) : ℝ) * (M 0 (i + 1) *
                  (a ^ (n - (i + 1)) * ((n - (i + 1) : ℕ) : ℝ) ^ (B * (n - (i + 1)))))
              ≤ β 0 * (a ^ n * (n : ℝ) ^ (B * n)) + ε 0 * a ^ n * (2 * (n : ℝ) ^ (B * n)) := by
                refine add_le_add hfirst (hrest.trans ?_)
                exact mul_le_mul_of_nonneg_left hkey (by positivity)
            _ = (β 0 + 2 * ε 0) * (a ^ n * (n : ℝ) ^ (B * n)) := by ring
      _ = (β 0 + 2 * ε 0) * K * (a ^ n * (n : ℝ) ^ (B * n)) := by ring

/-- **Finite differences of a product.** Let $\Delta$ be the unit forward difference.
Fix $k,n,t,B\in\mathbb N$ with $B\ge2$ and real $a\ge0$. Put $w_j=a^j j^{Bj}$, with $0^0=1$.
For each $0\le r<k$, take $f_r:\mathbb N\to\mathbb R$ and real $\beta_r,\varepsilon_r$
with $\varepsilon_r\ge0$. Assume $|f_r(t+s)|\le\beta_r$ for $s\in\mathbb N$ with $s\le n$,
and $|\Delta^j f_r(t+s)|\le\varepsilon_r w_j$ for $j,s\in\mathbb N$ with $j\ge1$ and $j+s\le n$.
Then $|\Delta^n(\prod_r f_r)(t)|\le w_n\prod_r(\beta_r+2\varepsilon_r)$.
The case $B\ge3$ is a special case.

Source: C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General
Games*, NeurIPS 2021; numbering of arXiv:2108.06924v2 (the version read), Lemmas B.2, 4.6 and B.4
(a product rule for finite differences and a bound on the resulting sum); this form and its
constants are derived here. -/
theorem abs_fwdDiff_iter_prod_le {k n t B : ℕ} (hB : 2 ≤ B) {a : ℝ} (ha : 0 ≤ a)
    (f : Fin k → ℕ → ℝ) {β ε : Fin k → ℝ} (hε : ∀ r, 0 ≤ ε r)
    (h0 : ∀ r s, s ≤ n → |f r (t + s)| ≤ β r)
    (hd : ∀ r j s, 1 ≤ j → j + s ≤ n →
      |(fwdDiff 1)^[j] (f r) (t + s)| ≤ ε r * (a ^ j * (j : ℝ) ^ (B * j))) :
    |(fwdDiff 1)^[n] (fun τ => ∏ r, f r τ) t| ≤
      (∏ r, (β r + 2 * ε r)) * (a ^ n * (n : ℝ) ^ (B * n)) := by
  have hβ : ∀ r, 0 ≤ β r := fun r => (abs_nonneg _).trans (by simpa using h0 r 0 (Nat.zero_le _))
  set M : Fin k → ℕ → ℝ := fun r j => if j = 0 then β r else ε r * (a ^ j * (j : ℝ) ^ (B * j))
  refine (abs_fwdDiff_iter_prod_le_leib k f M n t fun r j s hjs => ?_).trans
    (leib_le hB ha k M β ε (fun r j => ?_) (fun r => by simp [M]) (fun r j hj => ?_) hε n)
  · rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      simpa [M] using h0 r s (by omega)
    · simpa [M, show j ≠ 0 by omega] using hd r j s h hjs
  · simp only [M]
    split_ifs
    · exact hβ r
    · exact mul_nonneg (hε r) (by positivity)
  · simp [M, show j ≠ 0 by omega]

/-- **Finite differences of a composition with a power series.** Let $n,t,B\in\mathbb N$,
$n\ge1$ and $B\ge2$. For real $a$, put $w_j=a^j j^{Bj}$, with $0^0=1$.
Let $\rho,Q,R,\varepsilon$ be real with $\varepsilon\le\rho$ and $24R\varepsilon\le5$.
Suppose the real series $\sum_{k=0}^\infty c_k y^k$ converges to $f(y)$ for $|y|\le\rho$,
where $f:\mathbb R\to\mathbb R$ and $|c_k|\le QR^k$ for every $k\in\mathbb N$.
Let $\Delta$ be the unit forward difference. If $u:\mathbb N\to\mathbb R$ satisfies
$|\Delta^j u(t+s)|\le\varepsilon w_j$ for $j,s\in\mathbb N$ with $j+s\le n$,
then $|\Delta^n(f\circ u)(t)|\le6QR\varepsilon w_n$.

No sign conditions are needed: the hypotheses force $\varepsilon\ge0$ (take $j=s=0$), and the
bound reduces to $0\le0$ when $a<0$ (then $\varepsilon=0$) or $R<0$ (then $Q=0$). The form with
$B\ge3$, $a\ge0$, $R\ge0$, $0\le\varepsilon\le\rho$ and $6R\varepsilon\le1$ is a special case.

Source: C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General
Games*, NeurIPS 2021; numbering of arXiv:2108.06924v2 (the version read), Lemma 4.5 (the
boundedness chain rule, for functions of several variables with bounded Taylor coefficients); this
one-variable form and its constants are derived here. -/
theorem abs_fwdDiff_iter_comp_le {c : ℕ → ℝ} {f : ℝ → ℝ} {ρ Q R ε a : ℝ} {B n t : ℕ}
    (hB : 2 ≤ B) (hερ : ε ≤ ρ) (hsmall : 24 * R * ε ≤ 5)
    (hc : ∀ k, |c k| ≤ Q * R ^ k) (hf : ∀ y, |y| ≤ ρ → HasSum (fun k => c k * y ^ k) (f y))
    {u : ℕ → ℝ} (hn : 1 ≤ n)
    (hu : ∀ j s, j + s ≤ n → |(fwdDiff 1)^[j] u (t + s)| ≤ ε * (a ^ j * (j : ℝ) ^ (B * j))) :
    |(fwdDiff 1)^[n] (fun τ => f (u τ)) t| ≤ 6 * Q * R * ε * (a ^ n * (n : ℝ) ^ (B * n)) := by
  have hε : 0 ≤ ε := by simpa using (abs_nonneg _).trans (hu 0 0 (by omega))
  -- reduce `a < 0` to `a = 0`: then `ε = 0`
  wlog ha : 0 ≤ a generalizing a with H
  · have h1 : 0 ≤ ε * a := by simpa using (abs_nonneg _).trans (hu 1 0 (by omega))
    have ha' : a < 0 := lt_of_not_ge ha
    have hε0 : ε = 0 := le_antisymm (by nlinarith) hε
    subst hε0
    have h := H (a := 0) (fun j s hjs => by simpa using hu j s hjs) le_rfl
    simpa using h
  -- reduce `R < 0` to `R = 0`: then `Q = 0`
  wlog hR : 0 ≤ R generalizing R Q with H
  · have hQ : 0 ≤ Q := by simpa using (abs_nonneg _).trans (hc 0)
    have h1 : 0 ≤ Q * R := by simpa using (abs_nonneg _).trans (hc 1)
    have hR' : R < 0 := lt_of_not_ge hR
    have hQ0 : Q = 0 := le_antisymm (by nlinarith) hQ
    subst hQ0
    have hc' : ∀ k, |c k| ≤ 0 * (0 : ℝ) ^ k := fun k => by simpa using hc k
    have h := H (R := 0) (Q := 0) (by norm_num) hc' le_rfl
    simpa using h
  have hQ : 0 ≤ Q := by simpa using (abs_nonneg _).trans (hc 0)
  set A := a ^ n * (n : ℝ) ^ (B * n) with hA
  have hA0 : 0 ≤ A := by positivity
  have hu0 : ∀ s, s ≤ n → |u (t + s)| ≤ ε := fun s hs => by simpa using hu 0 s (by omega)
  -- the monomials
  have hmono : ∀ k, |(fwdDiff 1)^[n] (fun τ => u τ ^ k) t| ≤ (3 * ε) ^ k * A := by
    intro k
    have e : (fun τ => u τ ^ k) = fun τ => ∏ _r : Fin k, u τ := by
      funext τ
      simp
    rw [e]
    have := abs_fwdDiff_iter_prod_le (k := k) (n := n) (t := t) hB ha (fun _ => u)
      (β := fun _ => ε) (ε := fun _ => ε) (fun _ => hε) (fun _ s hs => hu0 s hs)
      (fun _ j s _ hjs => hu j s hjs)
    simpa [show ε + 2 * ε = 3 * ε by ring] using this
  have hmono0 : (fwdDiff 1)^[n] (fun _ => (1 : ℝ)) t = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact fwdDiff_iter_const_succ 1 m t
  -- the expansion
  have hS : HasSum (fun k => c k * (fwdDiff 1)^[n] (fun τ => u τ ^ k) t)
      ((fwdDiff 1)^[n] (fun τ => f (u τ)) t) := by
    rw [fwdDiff_iter_eq_sum_shift]
    have h := hasSum_sum (s := range (n + 1)) fun s hs => by
      have hsn : s ≤ n := by have := mem_range.1 hs; omega
      have hus : |u (t + s • 1)| ≤ ρ := by simpa using (hu0 s hsn).trans hερ
      exact (hf (u (t + s • 1)) hus).mul_left ((((-1 : ℤ) ^ (n - s) * (n.choose s : ℤ)) : ℤ) : ℝ)
    convert h using 1
    · funext k
      rw [fwdDiff_iter_eq_sum_shift, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [zsmul_eq_mul]
      push_cast
      ring
    · refine sum_congr rfl fun s _ => ?_
      simp only [zsmul_eq_mul]
  -- the bound: the `k = 1` term is bounded by `|c 1| |Δⁿ u t| ≤ Q R ε A`, the others by
  -- `Q A xᵏ` with `x = 3 R ε ≤ 5 / 8`
  set x := 3 * R * ε with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 5 / 8 := by rw [hx]; linarith
  have hlin : |(fwdDiff 1)^[n] u t| ≤ ε * A := by simpa [hA] using hu n 0 (by omega)
  have hg : HasSum (fun k => Q * A * x ^ k - (if k = 0 then Q * A else 0) -
      (if k = 1 then Q * A * x else 0) + (if k = 1 then Q * R * ε * A else 0))
      (Q * A * (1 - x)⁻¹ - Q * A - Q * A * x + Q * R * ε * A) :=
    ((((hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (Q * A)).sub
      (hasSum_ite_eq 0 _)).sub (hasSum_ite_eq 1 _)).add (hasSum_ite_eq 1 _)
  have hle := hS.norm_le_of_bounded hg fun k => by
    rcases k with _ | _ | k
    · simp [hmono0]
    · simp only [zero_add, one_ne_zero, ↓reduceIte, sub_zero, pow_one, sub_self, zero_add]
      rw [Real.norm_eq_abs, abs_mul]
      have hc1 : |c 1| ≤ Q * R := by simpa using hc 1
      calc |c 1| * |(fwdDiff 1)^[n] u t| ≤ (Q * R) * (ε * A) :=
            mul_le_mul hc1 hlin (abs_nonneg _) (mul_nonneg hQ hR)
        _ = Q * R * ε * A := by ring
    · simp only [show k + 1 + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 1 by omega, ↓reduceIte, sub_zero,
        add_zero]
      rw [Real.norm_eq_abs, abs_mul]
      calc |c (k + 1 + 1)| * |(fwdDiff 1)^[n] (fun τ => u τ ^ (k + 1 + 1)) t|
          ≤ (Q * R ^ (k + 1 + 1)) * ((3 * ε) ^ (k + 1 + 1) * A) :=
            mul_le_mul (hc _) (hmono _) (abs_nonneg _) (by positivity)
        _ = Q * A * x ^ (k + 1 + 1) := by rw [hx, mul_pow, mul_pow, mul_pow]; ring
  rw [Real.norm_eq_abs] at hle
  refine hle.trans ?_
  have h1x : 0 < 1 - x := by linarith
  have hQA : 0 ≤ Q * A := mul_nonneg hQ hA0
  have : Q * A * (1 - x)⁻¹ - Q * A - Q * A * x + Q * R * ε * A =
      Q * A * x ^ 2 / (1 - x) + Q * R * ε * A := by field_simp; ring
  rw [this]
  have hk : Q * A * x ^ 2 / (1 - x) ≤ 5 * (Q * R * ε * A) := by
    rw [div_le_iff₀ h1x]
    have : Q * R * ε * A = Q * A * x / 3 := by rw [hx]; ring
    rw [this]
    nlinarith [mul_nonneg hQA hx0]
  linarith

end MathlibExt.Analysis.FiniteDifferenceChainRule
