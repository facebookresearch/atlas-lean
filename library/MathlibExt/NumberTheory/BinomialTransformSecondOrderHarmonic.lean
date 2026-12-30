/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

namespace MetaMathlibExt

private theorem key_prod (s : ℂ) (n m : ℕ) :
    (Finset.range (m + 1)).prod (fun j => s + (n : ℂ) - (j : ℂ))
      = (s + (n : ℂ)) * (Finset.range m).prod (fun j => s + (n : ℂ) - 1 - (j : ℂ)) := by
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring

private theorem partial_alt_sum (s : ℂ) (n m : ℕ) :
    (∑ k ∈ Finset.Icc 0 m,
      (-1 : ℂ) ^ k * ((Finset.range k).prod (fun j => s + (n : ℂ) - (j : ℂ)) / (Nat.factorial k : ℂ)))
      = (-1 : ℂ) ^ m * ((Finset.range m).prod (fun j => s + (n : ℂ) - 1 - (j : ℂ)) / (Nat.factorial m : ℂ)) := by
  induction m with
  | zero =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 0 ≤ m + 1)
      (fun k => (-1 : ℂ) ^ k * ((Finset.range k).prod (fun j => s + (n : ℂ) - (j : ℂ)) / (Nat.factorial k : ℂ)))]
    rw [ih, key_prod s n m]
    have hB : (Finset.range (m + 1)).prod (fun j => s + (n : ℂ) - 1 - (j : ℂ))
        = ((Finset.range m).prod (fun j => s + (n : ℂ) - 1 - (j : ℂ))) * (s + (n : ℂ) - 1 - (m : ℂ)) := by
      exact Finset.prod_range_succ (fun j => s + (n : ℂ) - 1 - (j : ℂ)) m
    rw [hB, Nat.factorial_succ]
    push_cast
    have hfact : ((Nat.factorial m : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [pow_succ]
    field_simp
    ring

private theorem tri_swap (a b : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, a k * (∑ j ∈ Finset.Icc 1 k, b j))
      = ∑ j ∈ Finset.Icc 1 n, b j * (∑ k ∈ Finset.Icc j n, a k) := by
  simp only [Finset.mul_sum]
  simp only [mul_comm (b _)]
  apply Finset.sum_comm'
  intro k j
  simp only [Finset.mem_Icc]
  omega

/-- For `a ≤ m + 1` and `m ≤ b`, the sums of `f` over `[a, m]` and `[m + 1, b]` add up to its
sum over `[a, b]`. -/
private theorem sum_Icc_add_sum_Icc (f : ℕ → ℂ) {a m b : ℕ} (ham : a ≤ m + 1) (hmb : m ≤ b) :
    (∑ k ∈ Finset.Icc a m, f k) + (∑ k ∈ Finset.Icc (m + 1) b, f k)
      = ∑ k ∈ Finset.Icc a b, f k := by
  simpa only [Finset.Ico_add_one_right_eq_Icc] using
    Finset.sum_Ico_consecutive f ham (Nat.add_le_add_right hmb 1)

private theorem icc1_to_range (t : ℕ) (g : ℕ → ℂ) :
    (∑ k ∈ Finset.Icc 1 t, g k) = ∑ i ∈ Finset.range t, g (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc 1 t, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]

/-- For `k ≤ m`, the relation `C(m, k + 1) (k + 1) = C(m, k) (m - k)`, cast to `ℂ`. -/
private theorem choose_succ_mul_cast {m k : ℕ} (hkm : k ≤ m) :
    (m.choose (k + 1) : ℂ) * ((k : ℂ) + 1) = (m.choose k : ℂ) * ((m : ℂ) - (k : ℂ)) := by
  rw [← Nat.cast_sub hkm]
  exact_mod_cast Nat.choose_succ_right_eq m k

private theorem add_ne_zero_of_hs (s : ℂ) (n : ℕ) (hn : 0 < n)
    (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) : s + (n : ℂ) ≠ 0 := by
  have hns := hs (n - 1)
  have hn1 : n = (n - 1) + 1 := by omega
  rw [hn1] at hns ⊢
  push_cast at hns ⊢
  intro h
  apply hns
  linear_combination h

private theorem ratio_term (s : ℂ) (n j : ℕ) (hsn : s + (n : ℂ) ≠ 0) (hj : 1 ≤ j) :
    (1 : ℂ) / (j : ℂ) ^ 2 * ((-1 : ℂ) ^ (j - 1) *
      ((Finset.range (j - 1)).prod (fun i => s + (n : ℂ) - 1 - (i : ℂ)) / ((Nat.factorial (j - 1) : ℕ) : ℂ)))
    = 1 / (s + (n : ℂ)) * ((-1 : ℂ) ^ (j - 1) *
      (((Finset.range j).prod (fun i => s + (n : ℂ) - (i : ℂ))) / ((Nat.factorial j : ℕ) : ℂ)) / (j : ℂ)) := by
  have hkey := key_prod s n (j - 1)
  rw [Nat.sub_add_cancel hj] at hkey
  have hB : (Finset.range (j - 1)).prod (fun i => s + (n : ℂ) - 1 - (i : ℂ))
      = ((Finset.range j).prod (fun i => s + (n : ℂ) - (i : ℂ))) / (s + (n : ℂ)) := by
    rw [eq_div_iff hsn]
    linear_combination -hkey
  rw [hB]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have es : t.succ = t + 1 := rfl
  rw [es, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have hfact : ((Nat.factorial t : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  have ht1 : ((t : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  field_simp

private theorem alt_sum_range_choose_eq_zero (m : ℕ) (hm : m ≠ 0) :
    (∑ u ∈ Finset.range (m + 1), (-1 : ℂ) ^ u * ((m.choose u : ℕ) : ℂ)) = 0 := by
  have h := Int.alternating_sum_range_choose_of_ne hm
  exact_mod_cast h

private theorem alt_tail_eq_one (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℂ) ^ i * (((n + 1).choose (i + 1) : ℕ) : ℂ)) = 1 := by
  have hfull := alt_sum_range_choose_eq_zero (n + 1) (by omega : n + 1 ≠ 0)
  rw [Finset.sum_range_succ'] at hfull
  have h0 : (-1 : ℂ) ^ (0 : ℕ) * ((((n + 1).choose 0 : ℕ)) : ℂ) = 1 := by simp
  rw [h0] at hfull
  have h2 : (∑ u ∈ Finset.range (n + 1), (-1 : ℂ) ^ (u + 1) * (((n + 1).choose (u + 1) : ℕ) : ℂ))
      + (∑ i ∈ Finset.range (n + 1), (-1 : ℂ) ^ i * (((n + 1).choose (i + 1) : ℕ) : ℂ)) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro u _
    rw [pow_succ]
    ring
  linear_combination h2 - hfull

private theorem second_piece (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 (n + 1), (-1 : ℂ) ^ (j - 1) * ((n.choose (j - 1) : ℕ) : ℂ) / (j : ℂ))
      = 1 / ((n : ℂ) + 1) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [icc1_to_range, eq_div_iff hn1, Finset.sum_mul]
  refine (Finset.sum_congr rfl ?_).trans (alt_tail_eq_one n)
  intro i _
  have hi1 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have hnatC := congrArg (Nat.cast : ℕ → ℂ) (Nat.add_one_mul_choose_eq n i)
  push_cast at hnatC
  rw [Nat.add_sub_cancel, Nat.cast_add_one, div_mul_eq_mul_div, div_eq_iff hi1]
  linear_combination (-1 : ℂ) ^ i * hnatC

/-- For `m ≤ n`, the sum `∑ j ∈ [1, n], (-1) ^ (j - 1) C(m, j) / j` stops at `j = m`, since
`C(m, j) = 0` for `j > m`. -/
private theorem alt_choose_div_sum_eq_of_le {m n : ℕ} (hmn : m ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * ((m.choose j : ℕ) : ℂ) / (j : ℂ))
      = ∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (j - 1) * ((m.choose j : ℕ) : ℂ) / (j : ℂ) := by
  rw [← sum_Icc_add_sum_Icc _ (Nat.le_add_left 1 m) hmn, add_eq_left]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Nat.choose_eq_zero_of_lt (Finset.mem_Icc.mp hj).1]
  simp

private theorem classical_order_one (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (j - 1) * ((N.choose j : ℕ) : ℂ) / (j : ℂ))
      = ∑ i ∈ Finset.Icc 1 N, (1 : ℂ) / (i : ℂ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) (fun i => (1 : ℂ) / (i : ℂ)), ← ih,
      ← alt_choose_div_sum_eq_of_le n.le_succ, Nat.cast_add_one, ← second_piece,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.choose_succ_left n j (Finset.mem_Icc.mp hj).1]
    push_cast
    ring

private theorem hockey (r t : ℕ) :
    (∑ j ∈ Finset.range (t + 1), (((r + j).choose j : ℕ) : ℂ))
      = (((r + t + 1).choose t : ℕ) : ℂ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (r + t + 1) t
    exact_mod_cast h.symm

private theorem m_sum_eq (n t : ℕ) (htn : t + 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 t, (((n - k).choose (t - k) : ℕ) : ℂ) / ((t + 1 - k : ℕ) : ℂ))
      = ((((n.choose t : ℕ)) : ℂ) - 1) / ((n : ℂ) - (t : ℂ)) := by
  have hntC : ((n : ℂ) - (t : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ t))
  have hh := hockey (n - t - 1) t
  rw [show n - t - 1 + t + 1 = n by omega, Finset.sum_range_succ'] at hh
  rw [icc1_to_range, ← Finset.sum_range_reflect, eq_div_iff hntC, Finset.sum_mul, ← hh]
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hi1 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have hchoose := choose_succ_mul_cast (Nat.le_add_left i (n - t))
  rw [show n - (t - 1 - i + 1) = n - t + i by omega, show t - (t - 1 - i + 1) = i by omega,
    show t + 1 - (t - 1 - i + 1) = i + 1 by omega, show n - t - 1 + (i + 1) = n - t + i by omega,
    Nat.cast_add_one, div_mul_eq_mul_div, div_eq_iff hi1, hchoose, Nat.cast_add,
    Nat.cast_sub (by omega : t ≤ n)]
  ring

private theorem t_identity_step (n t : ℕ) (htn : t + 1 ≤ n)
    (ih : (∑ k ∈ Finset.Icc 1 t, (((n - k).choose (t - k) : ℕ) : ℂ) / (k : ℂ))
      = (((n.choose t : ℕ)) : ℂ) * (∑ i ∈ Finset.Icc (n - t + 1) n, (1 : ℂ) / (i : ℂ))) :
    (∑ k ∈ Finset.Icc 1 (t + 1), (((n - k).choose (t + 1 - k) : ℕ) : ℂ) / (k : ℂ))
      = (((n.choose (t + 1) : ℕ)) : ℂ)
        * (∑ i ∈ Finset.Icc (n - (t + 1) + 1) n, (1 : ℂ) / (i : ℂ)) := by
  have ht1 : ((t : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  have per_k : ∀ k ∈ Finset.Icc 1 t,
      ((((n - k).choose (t + 1 - k) : ℕ)) : ℂ) / (k : ℂ)
        = (((n : ℂ) - (t : ℂ)) / ((t : ℂ) + 1)) *
          (((((n - k).choose (t - k) : ℕ)) : ℂ) / (k : ℂ)
            + ((((n - k).choose (t - k) : ℕ)) : ℂ) / (((t + 1 - k : ℕ)) : ℂ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have htkC : (t : ℂ) - (k : ℂ) + 1 ≠ 0 := by
      rw [← Nat.cast_sub hk.2]
      exact_mod_cast Nat.succ_ne_zero (t - k)
    have hchoose := choose_succ_mul_cast (by omega : t - k ≤ n - k)
    rw [Nat.cast_sub hk.2, Nat.cast_sub (by omega : k ≤ n)] at hchoose
    rw [show t + 1 - k = t - k + 1 by omega, Nat.cast_add_one, Nat.cast_sub hk.2]
    field_simp
    linear_combination ((t : ℂ) + 1) * hchoose
  have habsC : ((((n.choose (t + 1) : ℕ))) : ℂ)
      = ((((n.choose t : ℕ))) : ℂ) * ((n : ℂ) - (t : ℂ)) / ((t : ℂ) + 1) := by
    rw [eq_div_iff ht1, choose_succ_mul_cast (by omega : t ≤ n)]
  have hntC : ((n : ℂ) - (t : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ t))
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), Finset.sum_congr rfl per_k,
    ← Finset.mul_sum, Finset.sum_add_distrib, ih, m_sum_eq n t htn, Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, Nat.cast_add_one, habsC,
    show n - (t + 1) + 1 = n - t by omega, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.sub_le n t),
    Finset.Icc_add_one_left_eq_Ioc, Nat.cast_sub (by omega : t ≤ n)]
  field_simp
  ring

private theorem t_identity_nat (n t : ℕ) (htn : t ≤ n) :
    (∑ k ∈ Finset.Icc 1 t, (((n - k).choose (t - k) : ℕ) : ℂ) / (k : ℂ))
      = (((n.choose t : ℕ)) : ℂ) * (∑ i ∈ Finset.Icc (n - t + 1) n, (1 : ℂ) / (i : ℂ)) := by
  induction t with
  | zero => simp
  | succ t ih => exact t_identity_step n t htn (ih (by omega))

private theorem prod_div_factorial_eq_choose (m j : ℕ) :
    (Finset.range j).prod (fun i => (m : ℂ) - (i : ℂ)) / ((Nat.factorial j : ℕ) : ℂ)
      = (((m.choose j : ℕ)) : ℂ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]

private theorem t_identity_div (n t : ℕ) (h1 : 1 ≤ t) (htn : t ≤ n) :
    (∑ k ∈ Finset.Icc 1 t,
        ((((t - 1).choose (k - 1) : ℕ)) : ℂ) / ((k : ℂ) ^ 2 * (((n.choose k : ℕ)) : ℂ)))
      = (1 / (t : ℂ)) * (∑ i ∈ Finset.Icc (n - t + 1) n, (1 : ℂ) / (i : ℂ)) := by
  have hT : (t : ℂ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hCt : ((((n.choose t : ℕ))) : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega : t ≤ n)))
  have hterm : ∀ k ∈ Finset.Icc 1 t,
      ((((t - 1).choose (k - 1) : ℕ)) : ℂ)
        / ((k : ℂ) ^ 2 * (((n.choose k : ℕ)) : ℂ))
      = (1 / ((t : ℂ) * ((((n.choose t : ℕ))) : ℂ)))
        * (((((n - k).choose (t - k) : ℕ)) : ℂ) / (k : ℂ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have ha := Nat.add_one_mul_choose_eq (t - 1) (k - 1)
    have e1 : t - 1 + 1 = t := by omega
    have e2 : k - 1 + 1 = k := by omega
    rw [e1, e2] at ha
    have hb : n.choose t * t.choose k = n.choose k * (n - k).choose (t - k) :=
      Nat.choose_mul (by omega : k ≤ t)
    have hnat : t * (t - 1).choose (k - 1) * n.choose t
        = k * (n.choose k * (n - k).choose (t - k)) := by
      linear_combination k * hb + n.choose t * ha
    have hnatC := congrArg (Nat.cast : ℕ → ℂ) hnat
    push_cast at hnatC
    have hK : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hCn : ((((n.choose k : ℕ))) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega : k ≤ n)))
    have hrhs : (1 / ((t : ℂ) * ((((n.choose t : ℕ))) : ℂ)))
          * (((((n - k).choose (t - k) : ℕ)) : ℂ) / (k : ℂ))
        = ((((n - k).choose (t - k) : ℕ)) : ℂ)
          / (((t : ℂ) * (((n.choose t : ℕ))) : ℂ) * (k : ℂ)) := by
      field_simp
    have hD1 : ((k : ℂ) ^ 2 * ((((n.choose k : ℕ))) : ℂ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hK) hCn
    have hD2 : (((t : ℂ) * (((n.choose t : ℕ))) : ℂ) * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hT hCt) hK
    rw [hrhs, div_eq_div_iff hD1 hD2]
    linear_combination (k : ℂ) * hnatC
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, t_identity_nat n t htn]
  field_simp

private theorem neg_one_pow_mul (k : ℕ) (hk : 1 ≤ k) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k - 1) = -1 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
  have hsq : (-1 : ℂ) ^ u * (-1 : ℂ) ^ u = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination -hsq

private theorem btilde_neg_le (t k : ℕ) (hk1 : 1 ≤ k) (hkt : k ≤ t) :
    (Finset.range (k - 1)).prod (fun i => (-(t : ℂ)) + (k : ℂ) - 1 - (i : ℂ))
      / ((((Nat.factorial (k - 1) : ℕ))) : ℂ)
      = (-1 : ℂ) ^ (k - 1) * ((((t - 1).choose (k - 1) : ℕ)) : ℂ) := by
  have hfactor : ∀ i ∈ Finset.range (k - 1),
      (-(t : ℂ)) + (k : ℂ) - 1 - ((k - 1 - 1 - i : ℕ) : ℂ)
        = (-1) * (((t - 1 : ℕ) : ℂ) - (i : ℂ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show k - 1 - 1 - i = k - (i + 2) by omega, Nat.cast_sub (by omega : i + 2 ≤ k),
      Nat.cast_sub (by omega : 1 ≤ t)]
    push_cast
    ring
  rw [← Finset.prod_range_reflect, Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, mul_div_assoc, prod_div_factorial_eq_choose]

private theorem btilde_neg_gt (t k : ℕ) (h1 : 1 ≤ t) (hkt : t + 1 ≤ k) :
    (Finset.range (k - 1)).prod (fun i => (-(t : ℂ)) + (k : ℂ) - 1 - (i : ℂ)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : k - 1 - t < k - 1))
  rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + t ≤ k)]
  push_cast
  ring

private theorem stilde_neg (n t : ℕ) (h1 : 1 ≤ t) (htn : t ≤ n) :
    (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k
          * ((Finset.range (k - 1)).prod (fun i => (-(t : ℂ)) + (k : ℂ) - 1 - (i : ℂ))
            / ((((Nat.factorial (k - 1) : ℕ))) : ℂ))
          / ((k : ℂ) ^ 2 * ((((n.choose k : ℕ))) : ℂ)))
      = -((∑ i ∈ Finset.Icc (n - t + 1) n, (1 : ℂ) / (i : ℂ)) / (t : ℂ)) := by
  rw [← sum_Icc_add_sum_Icc _ (Nat.le_add_left 1 t) htn,
    Finset.sum_eq_zero (s := Finset.Icc (t + 1) n), add_zero, div_eq_inv_mul, ← one_div,
    ← t_identity_div n t h1 htn, ← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [btilde_neg_le t k hk.1 hk.2, ← mul_assoc, neg_one_pow_mul k hk.1]
    ring
  · intro k hk
    rw [btilde_neg_gt t k h1 (Finset.mem_Icc.mp hk).1, zero_div, mul_zero, zero_div]

private noncomputable def H1 (n : ℕ) : ℂ := ∑ i ∈ Finset.Icc 1 n, (1 : ℂ) / (i : ℂ)

private noncomputable def LHSstar (n : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1)
    * ((Finset.range j).prod (fun i => s + (n : ℂ) - (i : ℂ))
      / ((((Nat.factorial j : ℕ))) : ℂ)) / (j : ℂ)

private noncomputable def Sstar (n : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, ((-1 : ℂ) ^ k
    * ((Finset.range (k - 1)).prod (fun i => s + (k : ℂ) - 1 - (i : ℂ))
      / ((((Nat.factorial (k - 1) : ℕ))) : ℂ)))
    / ((k : ℂ) ^ 2 * ((((n.choose k : ℕ))) : ℂ))

private noncomputable def Qpoly (n j : ℕ) : Polynomial ℂ :=
  Polynomial.C (((-1 : ℂ) ^ (j - 1)) / (j : ℂ))
    * ((Finset.range j).prod (fun i => Polynomial.X + Polynomial.C ((n : ℂ) - (i : ℂ)))
      * Polynomial.C ((((Nat.factorial j : ℕ)) : ℂ)⁻¹))

private noncomputable def Rpoly (n k : ℕ) : Polynomial ℂ :=
  Polynomial.C (((-1 : ℂ) ^ k) / ((k : ℂ) ^ 2 * ((((n.choose k : ℕ))) : ℂ)))
    * ((Finset.range (k - 1)).prod
        (fun i => Polynomial.X + Polynomial.C ((k : ℂ) - 1 - (i : ℂ)))
      * Polynomial.C ((((Nat.factorial (k - 1) : ℕ)) : ℂ)⁻¹))

private noncomputable def Presid (n : ℕ) : Polynomial ℂ :=
  (∑ j ∈ Finset.Icc 1 n, Qpoly n j)
    + Polynomial.X * (∑ k ∈ Finset.Icc 1 n, Rpoly n k)
    - Polynomial.C (H1 n)

private theorem Qpoly_eval (n j : ℕ) (s : ℂ) :
    (Qpoly n j).eval s = (-1 : ℂ) ^ (j - 1)
      * ((Finset.range j).prod (fun i => s + (n : ℂ) - (i : ℂ))
        / ((((Nat.factorial j : ℕ))) : ℂ)) / (j : ℂ) := by
  unfold Qpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_congr rfl (fun i _ => by ring : ∀ i ∈ Finset.range j,
    s + ((n : ℂ) - (i : ℂ)) = s + (n : ℂ) - (i : ℂ))]
  ring

private theorem Rpoly_eval (n k : ℕ) (s : ℂ) :
    (Rpoly n k).eval s = ((-1 : ℂ) ^ k
      * ((Finset.range (k - 1)).prod (fun i => s + (k : ℂ) - 1 - (i : ℂ))
        / ((((Nat.factorial (k - 1) : ℕ))) : ℂ)))
      / ((k : ℂ) ^ 2 * ((((n.choose k : ℕ))) : ℂ)) := by
  unfold Rpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_congr rfl (fun i _ => by ring : ∀ i ∈ Finset.range (k - 1),
    s + ((k : ℂ) - 1 - (i : ℂ)) = s + (k : ℂ) - 1 - (i : ℂ))]
  ring

private theorem Presid_eval (n : ℕ) (s : ℂ) :
    (Presid n).eval s = LHSstar n s + s * Sstar n s - H1 n := by
  unfold Presid LHSstar Sstar
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_X, Polynomial.eval_C, Qpoly_eval, Rpoly_eval]

/-- A polynomial `C a * ((∏ i ∈ range m, (X + C (c i))) * C d)` over `ℂ` has natural degree at
most `m`, for any scalars `a`, `d` and any constants `c i`. -/
private theorem natDegree_C_mul_prod_X_add_C_mul_C_le (a d : ℂ) (c : ℕ → ℂ) (m : ℕ) :
    (Polynomial.C a * ((Finset.range m).prod (fun i => Polynomial.X + Polynomial.C (c i))
      * Polynomial.C d)).natDegree ≤ m :=
  calc _ ≤ ((Finset.range m).prod (fun i => Polynomial.X + Polynomial.C (c i))
        * Polynomial.C d).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ ≤ ((Finset.range m).prod (fun i => Polynomial.X + Polynomial.C (c i))).natDegree :=
        Polynomial.natDegree_mul_C_le _ _
    _ ≤ ∑ i ∈ Finset.range m, (Polynomial.X + Polynomial.C (c i)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ = m := by simp

private theorem qdeg (n j : ℕ) : (Qpoly n j).natDegree ≤ j := by
  unfold Qpoly
  exact natDegree_C_mul_prod_X_add_C_mul_C_le _ _ (fun i => (n : ℂ) - (i : ℂ)) j

private theorem rdeg (n k : ℕ) : (Rpoly n k).natDegree ≤ k - 1 := by
  unfold Rpoly
  exact natDegree_C_mul_prod_X_add_C_mul_C_le _ _ (fun i => (k : ℂ) - 1 - (i : ℂ)) (k - 1)

private theorem Presid_natDegree_le (n : ℕ) (_hn : 1 ≤ n) : (Presid n).natDegree ≤ n := by
  have hQ : ∀ j ∈ Finset.Icc 1 n, (Qpoly n j).natDegree ≤ n := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact le_trans (qdeg n j) (by omega)
  have hR : ∀ k ∈ Finset.Icc 1 n, (Polynomial.X * Rpoly n k).natDegree ≤ n := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have e1 : (Polynomial.X * Rpoly n k).natDegree ≤ 1 + (k - 1) := by
      have h := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial ℂ)) (q := Rpoly n k)
      rw [Polynomial.natDegree_X] at h
      exact le_trans h (Nat.add_le_add_left (rdeg n k) 1)
    omega
  have hS1 : (∑ j ∈ Finset.Icc 1 n, Qpoly n j).natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ hQ
  have hS2 : (∑ k ∈ Finset.Icc 1 n, Polynomial.X * Rpoly n k).natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ hR
  have eP : Presid n
      = (∑ j ∈ Finset.Icc 1 n, Qpoly n j)
        + (∑ k ∈ Finset.Icc 1 n, Polynomial.X * Rpoly n k)
        - Polynomial.C (H1 n) := by
    unfold Presid
    rw [Finset.mul_sum]
  rw [eP]
  have hadd := Polynomial.natDegree_add_le (∑ j ∈ Finset.Icc 1 n, Qpoly n j)
    (∑ k ∈ Finset.Icc 1 n, Polynomial.X * Rpoly n k)
  have hC0 : (Polynomial.C (H1 n)).natDegree = 0 := Polynomial.natDegree_C _
  have hsub := Polynomial.natDegree_sub_le
    ((∑ j ∈ Finset.Icc 1 n, Qpoly n j)
      + (∑ k ∈ Finset.Icc 1 n, Polynomial.X * Rpoly n k))
    (Polynomial.C (H1 n))
  omega

/-- For `t ≤ n`, the value of `LHSstar n` at `-t` is the harmonic sum `∑ i ∈ [1, n - t], 1 / i`. -/
private theorem LHSstar_neg {n t : ℕ} (htn : t ≤ n) :
    LHSstar n (-(t : ℂ)) = ∑ i ∈ Finset.Icc 1 (n - t), (1 : ℂ) / (i : ℂ) := by
  rw [← classical_order_one, ← alt_choose_div_sum_eq_of_le (Nat.sub_le n t)]
  unfold LHSstar
  simp only [← prod_div_factorial_eq_choose, Nat.cast_sub htn, neg_add_eq_sub]

private theorem Presid_eval_zero (n : ℕ) : (Presid n).eval 0 = 0 := by
  have hL : LHSstar n 0 = H1 n := by simpa [H1] using LHSstar_neg n.zero_le
  rw [Presid_eval n 0, hL]
  ring

private theorem Presid_eval_neg (n t : ℕ) (h1 : 1 ≤ t) (htn : t ≤ n) :
    (Presid n).eval (-(t : ℂ)) = 0 := by
  have hH : H1 n = (∑ i ∈ Finset.Icc 1 (n - t), (1 : ℂ) / (i : ℂ))
      + (∑ i ∈ Finset.Icc (n - t + 1) n, (1 : ℂ) / (i : ℂ)) :=
    (sum_Icc_add_sum_Icc _ (Nat.le_add_left 1 _) (Nat.sub_le n t)).symm
  have hT : (t : ℂ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hS : Sstar n (-(t : ℂ))
      = -((∑ i ∈ Finset.Icc (n - t + 1) n, (1 : ℂ) / (i : ℂ)) / (t : ℂ)) :=
    stilde_neg n t h1 htn
  rw [Presid_eval n (-(t : ℂ)), LHSstar_neg htn, hS, hH]
  field_simp
  ring

private theorem Presid_eq_zero (n : ℕ) (hn : 1 ≤ n) : Presid n = 0 := by
  have hfinj : Function.Injective (fun i : Fin (n + 1) => -((((i.val : ℕ))) : ℂ)) := by
    intro a b hab
    simp only [neg_inj] at hab
    have hcast : a.val = b.val := Nat.cast_injective hab
    exact Fin.ext hcast
  have hroots : ∀ i : Fin (n + 1), (Presid n).eval (-((((i.val : ℕ))) : ℂ)) = 0 := by
    intro i
    by_cases hi0 : i.val = 0
    · rw [hi0]
      simp only [Nat.cast_zero, neg_zero]
      exact Presid_eval_zero n
    · exact Presid_eval_neg n (i.val) (by omega) (by have h := i.isLt; omega)
  have hcard : (Presid n).natDegree < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    have h := Presid_natDegree_le n hn
    omega
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hfinj hroots hcard

private theorem resid_eq (n : ℕ) (hn : 1 ≤ n) (s : ℂ) :
    LHSstar n s = H1 n - s * Sstar n s := by
  have hP0 := Presid_eq_zero n hn
  have heval : (Presid n).eval s = 0 := by
    rw [hP0]
    simp
  rw [Presid_eval n s] at heval
  linear_combination heval

/--
**Alternating binomial transform of second-order harmonic numbers.** For a natural number
$m$ let $H_m = \sum_{j=1}^{m} 1/j$ and $H_m^{(2)} = \sum_{j=1}^{m} 1/j^2$, and for
$z \in \mathbb{C}$ and a natural number $r$ let $\binom{z}{r} = z(z-1)\cdots(z-r+1)/r!$, the
empty product for $r = 0$ being $1$. Let $s \in \mathbb{C}$ with $s \ne -m$ for every positive
integer $m$, and let $n \ge 1$. Then
$$\sum_{k=1}^{n} (-1)^k \binom{s+n}{k} H_k^{(2)} =
(-1)^n \binom{s+n-1}{n} H_n^{(2)} -
\frac{1}{s+n} \Bigl(H_n -
s \sum_{k=1}^{n} \frac{(-1)^k \binom{s+k-1}{k-1}}{k^2 \binom{n}{k}}\Bigr).$$

Source: Necdet Batır, "Finite Binomial Sum Identities with Harmonic Numbers,"
Journal of Integer Sequences 24 (2021), Article 21.4.3, Proposition 6 (label
`Proposition6`), equation (2.8), lines 260–267,
https://cs.uwaterloo.ca/journals/JIS/VOL24/Batir2/batir13.tex
Proves `Wanted` entry `binomial_transform_second_order_harmonic_numbers`.
-/
theorem binomial_transform_second_order_harmonic_numbers
    (s : ℂ) (n : ℕ) (hn : 0 < n)
    (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) :
    (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k *
          ((Finset.range k).prod (fun j => s + (n : ℂ) - (j : ℂ)) /
            (Nat.factorial k : ℂ)) *
          (∑ j ∈ Finset.Icc 1 k, (1 : ℂ) / (j : ℂ) ^ 2)) =
      (-1 : ℂ) ^ n *
          ((Finset.range n).prod (fun j => s + (n : ℂ) - 1 - (j : ℂ)) /
            (Nat.factorial n : ℂ)) *
          (∑ j ∈ Finset.Icc 1 n, (1 : ℂ) / (j : ℂ) ^ 2) -
        1 / (s + (n : ℂ)) *
          ((∑ j ∈ Finset.Icc 1 n, (1 : ℂ) / (j : ℂ)) -
            s * ∑ k ∈ Finset.Icc 1 n,
              ((-1 : ℂ) ^ k *
                  ((Finset.range (k - 1)).prod
                      (fun j => s + (k : ℂ) - 1 - (j : ℂ)) /
                    (Nat.factorial (k - 1) : ℂ))) /
                ((k : ℂ) ^ 2 * (n.choose k : ℂ))) := by
  have hsn : s + (n : ℂ) ≠ 0 := add_ne_zero_of_hs s n hn hs
  have hinner : ∀ j ∈ Finset.Icc 1 n,
      (1 : ℂ) / (j : ℂ) ^ 2 * (∑ k ∈ Finset.Icc j n,
        ((-1 : ℂ) ^ k * ((Finset.range k).prod (fun j => s + (n : ℂ) - (j : ℂ))
          / (Nat.factorial k : ℂ))))
      = (-1 : ℂ) ^ n * ((Finset.range n).prod (fun j => s + (n : ℂ) - 1 - (j : ℂ))
          / (Nat.factorial n : ℂ)) * ((1 : ℂ) / (j : ℂ) ^ 2)
        - 1 / (s + (n : ℂ)) * ((-1 : ℂ) ^ (j - 1)
          * ((Finset.range j).prod (fun i => s + (n : ℂ) - (i : ℂ))
            / (Nat.factorial j : ℂ)) / (j : ℂ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hsplit := sum_Icc_add_sum_Icc (fun k => (-1 : ℂ) ^ k
      * ((Finset.range k).prod (fun j => s + (n : ℂ) - (j : ℂ)) / (Nat.factorial k : ℂ)))
      (Nat.zero_le (j - 1 + 1)) (by omega : j - 1 ≤ n)
    rw [Nat.sub_add_cancel hj.1, partial_alt_sum, partial_alt_sum] at hsplit
    rw [← ratio_term s n j hsn hj.1, ← hsplit]
    ring
  rw [tri_swap, Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  exact congrArg (fun x => _ - 1 / (s + (n : ℂ)) * x) (resid_eq n hn s)

end MetaMathlibExt
