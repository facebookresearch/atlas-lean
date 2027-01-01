/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Rotate
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.MultipleZeta.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemmas for the cyclic sum formulas

Lemmas shared by the proofs of the cyclic sum formulas for multiple zeta values and for
multiple zeta-star values: rotations of a list of exponents, a partial fraction identity, the
harmonic tail weight, products over `Fin.cons`, the telescoping series
`∑ m, 1 / ((A + 1 + m) * (A + 1 + m - c)) = 1 / c * ∑ d ∈ Finset.range c, 1 / (A - d)` for
natural numbers `1 ≤ c ≤ A`, with truncated subtraction in `ℕ`
(`tsum_inv_mul_inv_sub_eq_inv_mul_sum`), and the decomposition of a list of positive integers at
its leading ones.
-/

@[expose] public section

open scoped ENNReal BigOperators
open Topology

namespace MetaMathlibExt.CyclicSum

/-- The rotation of `k` by `j` is `k.get j` followed by the tail of that rotation. -/
lemma rotate_eq_get_cons_tail (k : List ℕ) (j : Fin k.length) :
    k.rotate j.1 = k.get j :: (k.rotate j.1).tail := by
  have hhead : (k.rotate j.1).head? = some (k.get j) := by
    rw [List.head?_rotate j.2, List.getElem?_eq_getElem j.2, List.get_eq_getElem]
  have hne : k.rotate j.1 ≠ [] := by
    intro h
    rw [h] at hhead
    simp at hhead
  obtain ⟨b, l', hcons⟩ := List.exists_cons_of_ne_nil hne
  have hb : b = k.get j := by
    have h1 : (b :: l').head? = some b := rfl
    rw [hcons] at hhead
    rw [h1] at hhead
    exact Option.some_inj.mp hhead
  rw [hcons, List.tail_cons, hb]

lemma rotate_tail_append_get (k : List ℕ) (j : Fin k.length) :
    (k.rotate j.1).tail ++ [k.get j] = k.rotate (j.1 + 1) := by
  conv_rhs => rw [← List.rotate_rotate, rotate_eq_get_cons_tail k j]
  rw [List.rotate_cons_succ, List.rotate_zero]

/-- The sum of `f` over the rotations of `k` by `j + 1`, for `j < k.length`, equals its sum
over the rotations by `j`. -/
lemma sum_rotate_succ (k : List ℕ) (f : List ℕ → ℝ≥0∞) :
    ∑ j : Fin k.length, f (k.rotate (j.1 + 1)) = ∑ j : Fin k.length, f (k.rotate j.1) := by
  rcases eq_or_ne k [] with rfl | hne
  · simp
  · have hne0 : k.length ≠ 0 := fun h => hne (List.length_eq_zero_iff.mp h)
    have hpos : 0 < k.length := Nat.pos_of_ne_zero hne0
    have hlen : ∃ m, k.length = m + 1 := ⟨k.length - 1, by omega⟩
    obtain ⟨m, hm⟩ := hlen
    rw [Fin.sum_univ_eq_sum_range (fun n => f (k.rotate (n + 1))) k.length,
      Fin.sum_univ_eq_sum_range (fun n => f (k.rotate n)) k.length,
      hm, Finset.sum_range_succ, Finset.sum_range_succ']
    congr 1
    rw [← hm, List.rotate_length, List.rotate_zero]

/-- A partial fraction identity: for `0 < c < x`,
`1 / (x ^ (n + 1) * (x - c)) + ∑ i ∈ Finset.Icc 1 n, 1 / (x ^ (n + 1 - i + 1) * c ^ i)` equals
`1 / (x * c ^ n * (x - c))`. -/
lemma partial_fraction_real (x c : ℝ) (n : ℕ) (hx : 0 < x) (hc : 0 < c) (hcx : c < x) :
    1 / (x ^ (n + 1) * (x - c)) + ∑ i ∈ Finset.Icc 1 n, 1 / (x ^ (n + 1 - i + 1) * c ^ i)
      = 1 / (x * c ^ n * (x - c)) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hcx)
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [Finset.sum_Icc_succ_top h1 (fun i => 1 / (x ^ (n + 1 + 1 - i + 1) * c ^ i))]
    have hS : (∑ i ∈ Finset.Icc 1 n, 1 / (x ^ (n + 1 + 1 - i + 1) * c ^ i))
        = (1 / x) * (∑ i ∈ Finset.Icc 1 n, 1 / (x ^ (n + 1 - i + 1) * c ^ i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have him : i ≤ n := (Finset.mem_Icc.mp hi).2
      have hexp : n + 1 + 1 - i + 1 = (n + 1 - i + 1) + 1 := by omega
      rw [hexp, pow_succ]
      field_simp
    have hT : (1 : ℝ) / (x ^ (n + 1 + 1 - (n + 1) + 1) * c ^ (n + 1))
        = 1 / (x ^ 2 * c ^ (n + 1)) := by
      have hexp2 : n + 1 + 1 - (n + 1) + 1 = 2 := by omega
      rw [hexp2]
    have hA : (1 : ℝ) / (x ^ (n + 1 + 1) * (x - c))
        = (1 / x) * (1 / (x ^ (n + 1) * (x - c))) := by
      rw [pow_succ]
      field_simp
    have hB : (1 : ℝ) / (x * c ^ (n + 1) * (x - c))
        = (1 / x) * (1 / (x * c ^ n * (x - c))) + 1 / (x ^ 2 * c ^ (n + 1)) := by
      field_simp
      ring
    rw [hS, hT, hA, hB]
    linear_combination (1 / x) * ih

-- Transfer the partial fraction identity to the extended nonnegative reals.
lemma partial_fraction_cyclic (x c L : ℕ) (hc : 1 ≤ c) (hcx : c < x) (hL : 1 ≤ L) :
    ((x : ℝ≥0∞) ^ L)⁻¹ * (((x - c : ℕ) : ℝ≥0∞))⁻¹
      + ∑ i ∈ Finset.Icc 1 (L - 1),
        ((x : ℝ≥0∞) ^ (L - i + 1))⁻¹ * ((c : ℝ≥0∞) ^ i)⁻¹
      = (x : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) ^ (L - 1))⁻¹ * (((x - c : ℕ) : ℝ≥0∞))⁻¹ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Nat.add_sub_cancel]
  have hx : (x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hsub : ((x - c : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega : x - c ≠ 0))
  have hA := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.pow_ne_zero hx (n + 1))) hsub
  have hS : ∀ i ∈ Finset.Icc 1 n,
      ((x : ℝ≥0∞) ^ (n + 1 - i + 1))⁻¹ * ((c : ℝ≥0∞) ^ i)⁻¹ ≠ ⊤ := fun i _ =>
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.pow_ne_zero hx _))
      (ENNReal.inv_ne_top.mpr (ENNReal.pow_ne_zero hc' i))
  have hB := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hx)
    (ENNReal.inv_ne_top.mpr (ENNReal.pow_ne_zero hc' n))) hsub
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hA, ENNReal.sum_ne_top.mpr hS⟩) hB,
    ENNReal.toReal_add hA (ENNReal.sum_ne_top.mpr hS), ENNReal.toReal_sum hS]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    Nat.cast_sub hcx.le, one_div, mul_inv] using
    partial_fraction_real x c n (by exact_mod_cast (by omega : 0 < x))
      (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast hcx)

/-- The harmonic tail weight `∑ c ∈ Finset.range y, 1 / (x - c)` in `ℝ≥0∞`, with truncated
subtraction in `ℕ`. -/
noncomputable def harmTail (x y : ℕ) : ℝ≥0∞ :=
  ∑ c ∈ Finset.range y, (((x - c : ℕ) : ℝ≥0∞))⁻¹

-- Split a decreasing chain at its head, with `<` for strict values and `≤` for star values.
lemma chain_cons_iff (r : ℕ → ℕ → Prop) {n : ℕ} (y : ℕ) (n' : Fin n → ℕ) :
    (∀ a b : Fin (n + 1), a < b →
      r (Fin.cons (α := fun _ => ℕ) y n' b) (Fin.cons (α := fun _ => ℕ) y n' a)) ↔
      (∀ a b : Fin n, a < b → r (n' b) (n' a)) ∧ (∀ i, r (n' i) y) := by
  simp [Fin.forall_fin_succ, and_comm]

/-- All entries of `Fin.cons y n'` are positive if and only if `y` and all entries of `n'`
are. This is `Fin.le_cons` for the constant tuple `1`, since `0 < t` is `1 ≤ t` for natural
numbers. -/
lemma pos_cons_iff (n y : ℕ) (n' : Fin n → ℕ) :
    (∀ a : Fin (n + 1), 0 < Fin.cons (α := fun _ => ℕ) y n' a) ↔ (0 < y ∧ ∀ a, 0 < n' a) :=
  Fin.le_cons (α := fun _ => ℕ) (q := fun _ => 1) (x := y) (p := n')

/-- In `ℝ≥0∞`, the product of `((Fin.cons y n' a) ^ (h :: tl).get a)⁻¹` over `a` is
`(y ^ h)⁻¹` times the product of `(n' a' ^ tl.get a')⁻¹` over `a'`: `Fin.prod_univ_succ`
splits off the factor at `0`. -/
lemma prod_cons_split (h : ℕ) (tl : List ℕ) (y : ℕ) (n' : Fin tl.length → ℕ) :
    (∏ a : Fin (tl.length + 1), ((Fin.cons (α := fun _ => ℕ) y n' a : ℝ≥0∞) ^ (h :: tl).get a)⁻¹)
    = ((y : ℝ≥0∞) ^ h)⁻¹ * ∏ a', ((n' a' : ℝ≥0∞) ^ tl.get a')⁻¹ := by
  have hget0 : (h :: tl).get (0 : Fin (tl.length + 1)) = h := rfl
  have hgetS : ∀ i : Fin tl.length, (h :: tl).get i.succ = tl.get i := fun i => rfl
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hget0, hgetS]

/-- A telescoping sum: `∑ d ∈ Finset.range c, ((y - d)⁻¹ - (y + 1 - d)⁻¹)` equals
`(y + 1 - c)⁻¹ - (y + 1)⁻¹`. -/
private lemma tele_inv_sub (y : ℝ) (c : ℕ) :
    ∑ d ∈ Finset.range c, (((y - d : ℝ))⁻¹ - ((y + 1 - d : ℝ))⁻¹)
      = ((y + 1 - c : ℝ))⁻¹ - ((y + 1 : ℝ))⁻¹ := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih]
    have harg : (y : ℝ) - (c : ℝ) = y + 1 - ((c : ℝ) + 1) := by ring
    have hcc : ((((c + 1 : ℕ))) : ℝ) = (c : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcc, harg]
    ring

/-- For `1 ≤ c ≤ A`, the partial sums of `1 / ((A + 1 + m) * (A + 1 + m - c))` over `m < N`
are `1 / c` times the difference of the two sums `∑ d ∈ Finset.range c, 1 / (A - d)` and
`∑ d ∈ Finset.range c, 1 / (A + N - d)`, with truncated subtraction in `ℕ`. -/
private lemma N6_partial (c A : ℕ) (hc : 1 ≤ c) (hca : c ≤ A) (N : ℕ) :
    ∑ m ∈ Finset.range N, ((A + 1 + m : ℝ))⁻¹ * ((((A + 1 + m - c : ℕ)) : ℝ))⁻¹
      = (c : ℝ)⁻¹ * ((∑ d ∈ Finset.range c, ((((A - d : ℕ)) : ℝ))⁻¹)
        - ∑ d ∈ Finset.range c, ((((A + N - d : ℕ)) : ℝ))⁻¹) := by
  have hcast : ∀ u v : ℕ, v ≤ u → ((((u - v : ℕ)) : ℝ)) = (u : ℝ) - (v : ℝ) := by
    intro u v h
    rw [Nat.cast_sub h]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have htele : (∑ d ∈ Finset.range c, ((((A + N - d : ℕ)) : ℝ))⁻¹)
          - ∑ d ∈ Finset.range c, ((((A + N + 1 - d : ℕ)) : ℝ))⁻¹
        = ((((A + N + 1 - c : ℕ)) : ℝ))⁻¹ - ((((A + N + 1 : ℕ)) : ℝ))⁻¹ := by
      have e : ∀ d ∈ Finset.range c,
            ((((A + N - d : ℕ)) : ℝ))⁻¹ - ((((A + N + 1 - d : ℕ)) : ℝ))⁻¹
            = (((A:ℝ) + N - d))⁻¹ - (((A:ℝ) + N + 1 - d))⁻¹ := by
        intro d hd
        have hdc : d < c := Finset.mem_range.mp hd
        have h1 : d ≤ A + N := by omega
        have h2 : d ≤ A + N + 1 := by omega
        have hAN : ((((A + N : ℕ))) : ℝ) = (A : ℝ) + (N : ℝ) := by
          rw [Nat.cast_add]
        have hAN1 : ((((A + N + 1 : ℕ))) : ℝ) = (A : ℝ) + (N : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
        rw [hcast _ _ h1, hcast _ _ h2, hAN, hAN1]
      rw [← Finset.sum_sub_distrib]
      trans ∑ d ∈ Finset.range c, ((((A:ℝ) + N - d))⁻¹ - (((A:ℝ) + N + 1 - d))⁻¹)
      · exact Finset.sum_congr rfl (fun d hd => e d hd)
      · have eT1 : ((((A + N + 1 - c : ℕ)) : ℝ)) = (A:ℝ) + N + 1 - (c : ℝ) := by
          have hle : c ≤ A + N + 1 := by omega
          have hAN1 : ((((A + N + 1 : ℕ))) : ℝ) = (A : ℝ) + (N : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
          rw [hcast _ _ hle, hAN1]
        have eT2 : ((((A + N + 1 : ℕ)) : ℝ)) = (A:ℝ) + N + 1 := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
        rw [eT1, eT2]
        exact tele_inv_sub _ _
    have hterm : ((A + 1 + N : ℝ))⁻¹ * ((((A + 1 + N - c : ℕ)) : ℝ))⁻¹
        = (c : ℝ)⁻¹ * ((((A + N + 1 - c : ℕ)) : ℝ))⁻¹
          - (c : ℝ)⁻¹ * ((((A + N + 1 : ℕ)) : ℝ))⁻¹ := by
      have hle : c ≤ A + 1 + N := by omega
      have hle2 : c ≤ A + N + 1 := by omega
      have hAN1 : ((((A + 1 + N : ℕ))) : ℝ) = (A : ℝ) + 1 + (N : ℝ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hAN1' : ((((A + N + 1 : ℕ))) : ℝ) = (A : ℝ) + (N : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hnorm : (A : ℝ) + (N : ℝ) + 1 = (A : ℝ) + 1 + (N : ℝ) := by ring
      have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      have hx0 : (A : ℝ) + 1 + (N : ℝ) ≠ 0 := by positivity
      have hxc0 : (A : ℝ) + 1 + (N : ℝ) - (c : ℝ) ≠ 0 := by
        have hcA : (c : ℝ) ≤ (A : ℝ) := by exact_mod_cast hca
        have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
        have hpos : (0:ℝ) < (A:ℝ) + 1 + (N:ℝ) - (c:ℝ) := by linarith
        exact ne_of_gt hpos
      rw [hcast _ _ hle, hAN1, hcast _ _ hle2, hAN1', hnorm]
      field_simp
      ring
    rw [hterm]
    linear_combination (c : ℝ)⁻¹ * htele.symm

/-- Substituting `x = A + 1 + m`, the sum over `x > A` of `1 / (x * (x - c))` is the sum over
`m` of `1 / ((A + 1 + m) * (A + 1 + m - c))`, with truncated subtraction in `ℕ`. -/
lemma tsum_inv_mul_inv_sub_reindex (c A : ℕ) :
    (∑' x : ℕ, (if A < x then ((x : ℝ))⁻¹ * ((((x - c : ℕ)) : ℝ))⁻¹ else 0))
      = ∑' m : ℕ, ((A + 1 + m : ℝ))⁻¹ * ((((A + 1 + m - c : ℕ)) : ℝ))⁻¹ := by
  have hinj : Function.Injective (fun m : ℕ => A + 1 + m) := by
    intro a b h
    simp only [] at h
    omega
  have hsupp : Function.support
        (fun x : ℕ => (if A < x then ((x : ℝ))⁻¹ * ((((x - c : ℕ)) : ℝ))⁻¹ else 0))
        ⊆ Set.range (fun m : ℕ => A + 1 + m) := by
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    have hAx : A < x := by
      by_contra hcon
      apply hx
      exact ite_eq_right hcon
    refine ⟨x - (A + 1), ?_⟩
    change A + 1 + (x - (A + 1)) = x
    omega
  have h := Function.Injective.tsum_eq hinj hsupp
  rw [← h]
  apply tsum_congr
  intro m
  rw [ite_eq_left (by omega : A < A + 1 + m)]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]

/-- For `c ≤ A`, `∑ d ∈ Finset.range c, 1 / (A + N - d)` tends to `0` as `N` tends to
infinity. -/
private lemma N6_tendsto (c A : ℕ) (hca : c ≤ A) :
    Filter.Tendsto (fun N : ℕ => ∑ d ∈ Finset.range c, ((((A + N - d : ℕ)) : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
  have hcast : ∀ u v : ℕ, v ≤ u → ((((u - v : ℕ)) : ℝ)) = (u : ℝ) - (v : ℝ) := by
    intro u v h
    rw [Nat.cast_sub h]
  have hshift : Filter.Tendsto (fun N : ℕ => N + 1) Filter.atTop Filter.atTop :=
    StrictMono.tendsto_atTop (fun _ b h => Nat.succ_lt_succ h)
  have hglim : Filter.Tendsto (fun N : ℕ => (c : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have hcomp := (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).comp hshift
    apply Filter.Tendsto.congr _ hcomp
    intro N
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have hbound : ∀ N : ℕ,
      (∑ d ∈ Finset.range c, ((((A + N - d : ℕ)) : ℝ))⁻¹) ≤ (c : ℝ) / ((N : ℝ) + 1) := by
    intro N
    have hNN : ∀ d ∈ Finset.range c,
        ((((A + N - d : ℕ)) : ℝ))⁻¹ ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
      intro d hd
      have hdc : d < c := Finset.mem_range.mp hd
      have hle : d ≤ A + N := by omega
      have hdA1 : (d : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ A)
      have hAN : ((((A + N : ℕ))) : ℝ) = (A : ℝ) + (N : ℝ) := by
        rw [Nat.cast_add]
      have hle2 : (N : ℝ) + 1 ≤ (A : ℝ) + (N : ℝ) - (d : ℝ) := by
        have hNp : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
        linarith
      have hNp1 : (0:ℝ) < (N : ℝ) + 1 := by
        have hNp : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
        linarith
      rw [hcast _ _ hle, hAN, inv_eq_one_div]
      exact one_div_le_one_div_of_le hNp1 hle2
    calc ∑ d ∈ Finset.range c, ((((A + N - d : ℕ)) : ℝ))⁻¹
        ≤ ∑ _d ∈ Finset.range c, (1 : ℝ) / ((N : ℝ) + 1) := Finset.sum_le_sum hNN
      _ = (c : ℝ) / ((N : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hnn : ∀ N : ℕ,
      0 ≤ ∑ d ∈ Finset.range c, ((((A + N - d : ℕ)) : ℝ))⁻¹ := by
    intro N
    exact Finset.sum_nonneg (fun d _ => by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglim hnn hbound

/-- For `1 ≤ c ≤ A`, the series of `1 / ((A + 1 + m) * (A + 1 + m - c))` over `m` has sum
`1 / c * ∑ d ∈ Finset.range c, 1 / (A - d)`, with truncated subtraction in `ℕ`. -/
private lemma N6_hasSum (c A : ℕ) (hc : 1 ≤ c) (hca : c ≤ A) :
    HasSum (fun m : ℕ => ((A + 1 + m : ℝ))⁻¹ * ((((A + 1 + m - c : ℕ)) : ℝ))⁻¹)
      ((c : ℝ)⁻¹ * ∑ d ∈ Finset.range c, ((((A - d : ℕ)) : ℝ))⁻¹) := by
  have hnonneg : ∀ m : ℕ,
      0 ≤ ((A + 1 + m : ℝ))⁻¹ * ((((A + 1 + m - c : ℕ)) : ℝ))⁻¹ := by
    intro m
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart := N6_partial c A hc hca
  have hfun : (fun N : ℕ => ∑ m ∈ Finset.range N,
        ((A + 1 + m : ℝ))⁻¹ * ((((A + 1 + m - c : ℕ)) : ℝ))⁻¹)
      = (fun N : ℕ => (c : ℝ)⁻¹ * ((∑ d ∈ Finset.range c, ((((A - d : ℕ)) : ℝ))⁻¹)
        - ∑ d ∈ Finset.range c, ((((A + N - d : ℕ)) : ℝ))⁻¹)) :=
    funext hpart
  rw [hfun]
  have hR := N6_tendsto c A hca
  have hlim : Filter.Tendsto
      (fun N : ℕ => (c : ℝ)⁻¹ * ((∑ d ∈ Finset.range c, ((((A - d : ℕ)) : ℝ))⁻¹)
        - ∑ d ∈ Finset.range c, ((((A + N - d : ℕ)) : ℝ))⁻¹))
      Filter.atTop
      (nhds ((c : ℝ)⁻¹ * ((∑ d ∈ Finset.range c, ((((A - d : ℕ)) : ℝ))⁻¹) - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hR)
  simpa using hlim

/-- For `1 ≤ c ≤ A`, the sum of `1 / ((A + 1 + m) * (A + 1 + m - c))` over `m` is
`1 / c * ∑ d ∈ Finset.range c, 1 / (A - d)`, with truncated subtraction in `ℕ`. -/
lemma tsum_inv_mul_inv_sub_eq_inv_mul_sum (c A : ℕ) (hc : 1 ≤ c) (hca : c ≤ A) :
    (∑' m : ℕ, ((A + 1 + m : ℝ))⁻¹ * ((((A + 1 + m - c : ℕ)) : ℝ))⁻¹)
      = (c : ℝ)⁻¹ * ∑ d ∈ Finset.range c, ((((A - d : ℕ)) : ℝ))⁻¹ :=
  HasSum.tsum_eq (N6_hasSum c A hc hca)

-- Both sides have the same positive real projection, so neither can be infinite.
lemma tsum_inv_mul_inv_sub_eq (c A : ℕ) (hc : 1 ≤ c) (hca : c ≤ A) :
    (∑' x : ℕ, (if A < x then (x : ℝ≥0∞)⁻¹ * (((x - c : ℕ) : ℝ≥0∞))⁻¹ else 0))
      = (c : ℝ≥0∞)⁻¹ * harmTail A c := by
  let s := (c : ℝ)⁻¹ * ∑ d ∈ Finset.range c, ((A - d : ℕ) : ℝ)⁻¹
  have hpos : ∀ d ∈ Finset.range c, 0 < A - d := fun d hd =>
    Nat.sub_pos_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hd) hca)
  have hs : 0 < s := by
    refine mul_pos (inv_pos.mpr (by exact_mod_cast (by omega : 0 < c))) ?_
    exact Finset.sum_pos (fun d hd => inv_pos.mpr (by exact_mod_cast hpos d hd))
      (Finset.nonempty_range_iff.mpr (by omega))
  have hL : (∑' x : ℕ,
      if A < x then (x : ℝ≥0∞)⁻¹ * ((x - c : ℕ) : ℝ≥0∞)⁻¹ else 0).toReal = s := by
    rw [ENNReal.tsum_toReal_eq]
    · simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [tsum_inv_mul_inv_sub_reindex c A]
      exact tsum_inv_mul_inv_sub_eq_inv_mul_sum c A hc hca
    · intro x
      split_ifs with hx
      · apply ENNReal.mul_ne_top <;> rw [ENNReal.inv_ne_top] <;> norm_cast <;> omega
      · exact bot_ne_top
  have hR : ((c : ℝ≥0∞)⁻¹ * harmTail A c).toReal = s := by
    rw [ENNReal.toReal_mul, harmTail, ENNReal.toReal_sum]
    · simp only [s, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · intro d hd
      rw [ENNReal.inv_ne_top]
      exact_mod_cast (hpos d hd).ne'
  exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.toReal_ne_zero.mp (hL.trans_ne hs.ne')).2
    (ENNReal.toReal_ne_zero.mp (hR.trans_ne hs.ne')).2).mp (hL.trans hR.symm)

/-- In `ℝ≥0∞`, for `1 ≤ L` and `1 ≤ c`, `(c ^ (L - 1))⁻¹ * c⁻¹ = (c ^ L)⁻¹`. -/
lemma inv_pow_pred_mul_inv (L c : ℕ) (hL : 1 ≤ L) (hc : 1 ≤ c) :
    ((c : ℝ≥0∞) ^ (L - 1))⁻¹ * (c : ℝ≥0∞)⁻¹ = ((c : ℝ≥0∞) ^ L)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Nat.add_sub_cancel]
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    have hc0' : c ≠ 0 := by omega
    exact_mod_cast hc0'
  have hcT : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
  have ha : ((c : ℝ≥0∞) ^ k) ≠ 0 ∨ (c : ℝ≥0∞) ≠ ⊤ := Or.inr hcT
  have hb : ((c : ℝ≥0∞) ^ k) ≠ ⊤ ∨ (c : ℝ≥0∞) ≠ 0 := Or.inr hc0
  rw [pow_succ, ENNReal.mul_inv ha hb]

/-- A list of positive integers with an entry other than `1` is `replicate p 1 ++ L :: s`
with `2 ≤ L` and all entries of `s` positive. -/
lemma decomp_leading_ones (l : List ℕ) :
    (∀ x ∈ l, 1 ≤ x) → (∃ x ∈ l, x ≠ 1) →
    ∃ p L s, l = List.replicate p 1 ++ L :: s ∧ 2 ≤ L ∧ (∀ x ∈ s, 1 ≤ x) := by
  induction l with
  | nil =>
    intro hpos hne
    obtain ⟨x, hx, _⟩ := hne
    simp at hx
  | cons h t ih =>
    intro hpos hne
    by_cases hh : h = 1
    · subst hh
      have hpos_t : ∀ x ∈ t, 1 ≤ x :=
        fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      obtain ⟨x, hx, hx1⟩ := hne
      rw [List.mem_cons] at hx
      have hne_t : ∃ x ∈ t, x ≠ 1 := by
        rcases hx with rfl | hx
        · exact absurd rfl hx1
        · exact ⟨x, hx, hx1⟩
      obtain ⟨p, L, s, hl, hL, hs⟩ := ih hpos_t hne_t
      refine ⟨p + 1, L, s, ?_, hL, hs⟩
      rw [hl, List.replicate_succ, List.cons_append]
    · have h2 : 2 ≤ h := by
        have h1 := hpos h List.mem_cons_self
        omega
      exact ⟨0, h, t, rfl, h2,
        fun x hx => hpos x (List.mem_cons_of_mem _ hx)⟩

end MetaMathlibExt.CyclicSum
