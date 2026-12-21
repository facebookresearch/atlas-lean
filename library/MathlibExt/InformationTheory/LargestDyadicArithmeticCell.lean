/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ArithmeticCoding
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Set Finset MathlibExt.InformationTheory MathlibExt.InformationTheory.ArithmeticCoding

/-- **The shallowest dyadic cell in an arithmetic-coding interval needs at most one extra level.**
Let disjoint half-open cells $[l_i,l_i+p_i)$ in $[0,1)$ have positive widths summing to one.
Put $h_i=\lceil\log_2(1/p_i)\rceil$. The smallest usable binary depth is $h_i$ if the
leftmost candidate at that depth fits, and $h_i+1$ otherwise. At the chosen depth $k_i$ the
leftmost numerator is $\lceil 2^{k_i}l_i\rceil$. Its padded binary words form a prefix code,
and their expected length is between the entropy in bits and that entropy plus two bits.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §13.1, (13.1)–(13.2), pp. 245–246, defines the largest contained dyadic
cell with a leftmost tie break. Exercise II.13(c,f), p. 268, asks to verify prefix coding and
the length bounds. The explicit two-depth test for real disjoint cells is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem largest_dyadic_arithmetic_cell {X : Type*} [Fintype X] (l p : X → ℝ)
    (hp : ∀ i, 0 < p i) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, l i + p i ≤ 1)
    (hd : ∀ i j, i ≠ j → Disjoint (Ico (l i) (l i + p i)) (Ico (l j) (l j + p j)))
    (pn : ∑ i, p i = 1) :
    let h := fun i => ⌈logb 2 (p i)⁻¹⌉₊
    let m := fun i (k : ℕ) => ⌈l i * (2:ℝ)^k⌉₊
    let fits := fun i (k a : ℕ) => l i ≤ (a:ℝ)/2^k ∧ ((a:ℝ)+1)/2^k ≤ l i + p i
    let k := fun i => if fits i (h i) (m i (h i)) then h i else h i+1
    let code := fun i => Nat.toBitsBE (k i) (m i (k i))
    (∀ i, fits i (k i) (m i (k i)) ∧
      (∀ d a, fits i d a → k i ≤ d) ∧ (∀ a, fits i (k i) a → m i (k i) ≤ a)) ∧
      IsPrefixFree code ∧ let H := ∑ i,p i*logb 2 (p i)⁻¹
        H ≤ ∑ i,p i*(code i).length ∧ (∑ i,p i*(code i).length) ≤ H+2 := by
  classical
  intro h m fits k code
  have pos (d : ℕ) : 0<(2:ℝ)^d := by positivity
  have pow_iff (i : X) (d : ℕ) : h i ≤ d ↔ 1 ≤ p i*(2:ℝ)^d := by
    dsimp only [h]
    rw [Nat.ceil_le,logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (inv_pos.mpr (hp i)),rpow_natCast,inv_le_iff_one_le_mul₀ (hp i),mul_comm (2^d:ℝ)]
  have first i d a (f : fits i d a) : m i d≤a := Nat.ceil_le.mpr ((le_div_iff₀ (pos d)).mp f.1)
  have lo i d : l i≤(m i d:ℝ)/2^d := (le_div_iff₀ (pos d)).mpr (Nat.le_ceil _)
  have more i : fits i (h i+1) (m i (h i+1)) := by
    refine ⟨lo _ _,(div_le_iff₀ (pos _)).mpr ?_⟩
    have z := Nat.ceil_lt_add_one (mul_nonneg (hl i) (pos (h i+1)).le)
    have lb := (pow_iff i (h i)).mp le_rfl
    dsimp only [m];rw [pow_succ] at *;nlinarith
  have fk i : fits i (k i) (m i (k i)) := by
    dsimp only [k];split <;> first | assumption | exact more i
  have lower i d a (f : fits i d a) : h i≤d := by
    apply (pow_iff i d).mpr
    have a := (le_div_iff₀ (pos d)).mp f.1;have b := (div_le_iff₀ (pos d)).mp f.2;nlinarith
  have ik i : m i (k i)<2^(k i) := by
    have b := (div_le_iff₀ (pos _)).mp ((fk i).2.trans (hr i))
    exact_mod_cast (by linarith : (m i (k i):ℝ)<(2:ℝ)^(k i))
  have lengths i : (code i).length=k i := Nat.length_toBitsBE ..
  have val i : (fracVal (code i):ℝ)=(m i (k i):ℝ)/(2:ℝ)^k i := by
    rw [fracVal_eq_ofBitsBE,lengths];dsimp only [code]
    rw [Nat.ofBitsBE_toBitsBE_of_lt (ik i)];push_cast;ring
  refine ⟨fun i => ⟨fk i,?_,fun a f => first i _ a f⟩,?_,?_⟩
  · intro d a f;have b := lower i d a f;dsimp only [k];split_ifs with c
    · exact b
    · by_contra! z;have eq : h i=d := by omega
      subst d;apply c;refine ⟨lo _ _,?_⟩
      exact (div_le_div_of_nonneg_right (add_le_add_left
        (Nat.cast_le.mpr (first i _ a f)) 1) (pos _).le).trans f.2
  · intro i j ne pref
    obtain ⟨le,lt⟩ := fracVal_mem_dyadic_of_isPrefix _ _ pref
    have L : (fracVal (code i):ℝ) ≤ (fracVal (code j):ℝ) := by exact_mod_cast le
    have U : (fracVal (code j):ℝ) < (fracVal (code i):ℝ)+1/(2:ℝ)^(code i).length := by
      have z := (Rat.cast_lt (K := ℝ)).mpr lt
      push_cast at z;exact z
    rw [val i,val j] at L;rw [val i,val j,lengths] at U
    have mem a : (m a (k a):ℝ)/(2:ℝ)^k a ∈ Ico (l a) (l a+p a) := ⟨(fk a).1,
      (div_lt_div_of_pos_right (by linarith : (m a (k a):ℝ)<m a (k a)+1) (pos _)).trans_le (fk a).2⟩
    apply Set.disjoint_left.mp (hd i j ne) _ (mem j)
    refine ⟨(fk i).1.trans L,?_⟩;apply U.trans_le;rw [← add_div];exact (fk i).2
  · intro H
    have h0 i : 0≤logb 2 (p i)⁻¹ := logb_nonneg (by norm_num)
      ((one_le_inv₀ (hp i)).mpr (by linarith [hl i,hr i]))
    constructor
    · apply sum_le_sum;intro i _;rw [lengths];apply mul_le_mul_of_nonneg_left _ (hp i).le
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (lower i _ _ (fk i)))
    · have one i : (k i:ℝ) ≤ logb 2 (p i)⁻¹+2 := by
        have e := Nat.ceil_lt_add_one (h0 i);dsimp only [k,h];split_ifs <;> push_cast <;> linarith
      have b := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (one i) (hp i).le
      simpa only [lengths,mul_add,sum_add_distrib,← sum_mul,pn,one_mul,H] using b

end InformationTheory
