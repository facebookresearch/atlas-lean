/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BinomialModTwoRunLength
public import MathlibExt.NumberTheory.PadovanSequence
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.NumberTheory.RunLengthTransformLinearRecurrence
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Shifted Padovan run length transform of a signed binomial parity sum

The residue of each binomial product is counted using Lucas's theorem with a signed upper
carry. Three live count classes satisfy the binary recurrence of the run length transform
of `shiftedPadovanSequence (i + 2)`; the public linear representation identifies the result.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73 (arXiv:2309.04012), Theorem 12.
-/

namespace MetaMathlibExt

private def parityTerm (n k : ℕ) (u : ℤ) (v : ℕ) : ℕ :=
  ((if 7 * (k : ℤ) - (n : ℤ) + u < 0 then 0
    else (7 * (k : ℤ) - (n : ℤ) + u).toNat.choose (n + k + v)) * n.choose k) % 2

private theorem parityTerm_step (n k : ℕ) (u : ℤ) (v a b : ℕ)
    (ha : a < 2) (hb : b < 2) :
    parityTerm (2 * n + a) (2 * k + b) u v =
      if b ≤ a ∧ (v + a + b) % 2 ≤ ((u + 7 * (b : ℤ) - (a : ℤ)) % 2).toNat then
        parityTerm n k ((u + 7 * (b : ℤ) - (a : ℤ)) / 2) ((v + a + b) / 2)
      else 0 := by
  let p : ℤ := u + 7 * (b : ℤ) - (a : ℤ)
  let q := v + a + b
  let x : ℤ := 7 * ((2 * k + b : ℕ) : ℤ) - ((2 * n + a : ℕ) : ℤ) + u
  let y := (2 * n + a) + (2 * k + b) + v
  have hx : x = 2 * (7 * (k : ℤ) - (n : ℤ)) + p := by
    dsimp [x, p]
    ring
  have hy : y = 2 * (n + k) + q := by omega
  have ht : (if x < 0 then 0 else x.toNat.choose y) ≡
      (x % 2).toNat.choose (y % 2) *
        (if x / 2 < 0 then 0 else (x / 2).toNat.choose (y / 2)) [MOD 2] := by
    by_cases hneg : x < 0
    · have hdiv : x / 2 < 0 := by omega
      simp [hneg, hdiv, Nat.ModEq.refl]
    · have hdiv : ¬x / 2 < 0 := by omega
      have hr : (x % 2).toNat = x.toNat % 2 := by omega
      have hd : (x / 2).toNat = x.toNat / 2 := by omega
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      simpa only [ite_eq_right hneg, ite_eq_right hdiv, hr, hd] using
        (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := x.toNat) (k := y))
  rw [show x % 2 = p % 2 by omega, show y % 2 = q % 2 by omega,
    show x / 2 = 7 * (k : ℤ) - (n : ℤ) + p / 2 by omega,
    show y / 2 = n + k + q / 2 by omega] at ht
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
    (n := 2 * n + a) (k := 2 * k + b)
  rw [show (2 * n + a) % 2 = a by omega, show (2 * k + b) % 2 = b by omega,
    show (2 * n + a) / 2 = n by omega, show (2 * k + b) / 2 = k by omega] at hi
  change ((if x < 0 then 0 else x.toNat.choose y) *
    (2 * n + a).choose (2 * k + b)) % 2 =
    if b ≤ a ∧ q % 2 ≤ (p % 2).toNat then parityTerm n k (p / 2) (q / 2) else 0
  rw [show _ % 2 = _ % 2 from ht.mul hi]
  by_cases h : b ≤ a ∧ q % 2 ≤ (p % 2).toNat
  · have hi₁ : a.choose b = 1 := Nat.choose_eq_one_iff.mpr (by
      have := h.1
      omega)
    have ht₁ : (p % 2).toNat.choose (q % 2) = 1 := Nat.choose_eq_one_iff.mpr (by
      have := h.2
      omega)
    simp [h, hi₁, ht₁, parityTerm]
  · rw [ite_eq_right h]
    by_cases hba : b ≤ a
    · have hlt : (p % 2).toNat < q % 2 := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hba)]

private def parityCount (n : ℕ) (u : ℤ) (v : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), parityTerm n k u v

private theorem parityCount_step (n : ℕ) (u : ℤ) (v a : ℕ) (ha : a < 2) :
    parityCount (2 * n + a) u v =
      (if (v + a) % 2 ≤ ((u - (a : ℤ)) % 2).toNat then
        parityCount n ((u - (a : ℤ)) / 2) ((v + a) / 2) else 0) +
      (if a = 1 ∧ (v + a + 1) % 2 ≤ ((u + 7 - (a : ℤ)) % 2).toNat then
        parityCount n ((u + 7 - (a : ℤ)) / 2) ((v + a + 1) / 2) else 0) := by
  let f := fun k => parityTerm (2 * n + a) k u v
  have hpad : (∑ k ∈ Finset.range (2 * n + a + 1), f k) =
      ∑ k : Fin ((n + 1) * 2), f k := by
    rw [Fin.sum_univ_eq_sum_range]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    have hk' : 2 * n + a < k := by simpa using hk
    simp [f, parityTerm, Nat.choose_eq_zero_of_lt hk']
  change (∑ k ∈ Finset.range (2 * n + a + 1), f k) = _
  let e : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2) := finProdFinEquiv
  rw [hpad, ← e.sum_comp (fun k => f k), Fintype.sum_prod_type]
  simp only [e, finProdFinEquiv_apply_val, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.add_comm 1, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (2 * k)),
    Fin.sum_univ_eq_sum_range (fun k => f (2 * k + 1))]
  have h₀ (k : ℕ) := parityTerm_step n k u v a 0 ha (by decide)
  have h₁ (k : ℕ) := parityTerm_step n k u v a 1 ha (by decide)
  have h : 1 ≤ a ↔ a = 1 := by omega
  simp only [Nat.zero_le, true_and, Nat.cast_zero, mul_zero, add_zero] at h₀
  simp only [f, h₀, h₁, Nat.cast_one, mul_one, h, Finset.sum_ite_irrel,
    Finset.sum_const_zero, parityCount]

private theorem parityCount_reductions (n : ℕ) :
    parityCount n (-1) 0 = 0 ∧ parityCount n (-1) 1 = 0 ∧
    parityCount n 0 1 = 0 ∧ parityCount n 2 1 = 0 ∧
    parityCount n 1 0 = parityCount n 0 0 ∧
    parityCount n 1 1 = parityCount n 0 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    have hm : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
    obtain ⟨h10, h11, h01, h21, _, _⟩ := ih (n / 2) hm
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
    · rw [show n = 2 * (n / 2) + 0 from by omega]
      simp only [parityCount_step (n / 2) _ _ 0 (by decide)]
      norm_num [h10, h11, h01, h21]
    · rw [show n = 2 * (n / 2) + 1 from by omega]
      simp only [parityCount_step (n / 2) _ _ 1 (by decide)]
      norm_num [h10, h11, h01, h21]

private def counts (n : ℕ) : ℕ × ℕ × ℕ :=
  (parityCount n 0 0, parityCount n 3 1, parityCount n 4 1)

private theorem counts_step (n a : ℕ) (ha : a < 2) :
    counts (2 * n + a) =
      if a = 1 then ((counts n).2.1, (counts n).1 + (counts n).2.2, (counts n).1)
      else ((counts n).1, (counts n).1, 0) := by
  obtain ⟨h10, _, _, _, h₀, h₁⟩ := parityCount_reductions n
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simp only [counts, parityCount_step n _ _ 0 (by decide)]
    norm_num [h₀]
  · simp only [counts, parityCount_step n _ _ 1 (by decide)]
    norm_num [h10, h₁]

private def runWeight (c : ℕ) : ℤ := shiftedPadovanSequence (c + 2)

private def runCoeffs (i : Fin 3) : ℤ := if (i : ℕ) = 0 then 0 else 1

private theorem runWeight_recurrence (m : ℕ) (hm : 2 ≤ m) :
    runWeight (m + 1) = ∑ i : Fin 3, runCoeffs i * runWeight (m - i) := by
  rw [Fin.sum_univ_three]
  simp only [runCoeffs, runWeight]
  norm_num
  rw [show m + 1 + 2 = m + 3 by omega, shiftedPadovanSequence_add_three]
  rw [show m - 1 + 2 = m + 1 by omega, show m - 2 + 2 = m by omega, Nat.cast_add]

private theorem runWeight_step (c : ℕ) :
    runWeight (c + 3) = runWeight (c + 1) + runWeight c := by
  simp only [runWeight]
  rw [show c + 3 + 2 = (c + 2) + 3 by omega, shiftedPadovanSequence_add_three, Nat.cast_add,
    show c + 2 + 1 = c + 1 + 2 by omega]

private def runColumn (c : ℕ) (i : Fin 3) : ℤ := runWeight (c + i)

open Matrix in
private def runMatrix (b : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  if b = 0 then Matrix.of fun i j => if j = 0 then runWeight i else 0
  else Matrix.of fun i j =>
    if (i : ℕ) < 2 then (if (j : ℕ) = i + 1 then 1 else 0) else runCoeffs (Fin.rev j)

open Matrix in
private theorem runMatrix_zero (c : ℕ) :
    runMatrix 0 *ᵥ runColumn c = runWeight c • runColumn 0 := by
  funext i
  simp [runMatrix, runColumn, mulVec_apply_eq_sum, mul_comm]

open Matrix in
private theorem runMatrix_one (c : ℕ) : runMatrix 1 *ᵥ runColumn c = runColumn (c + 1) := by
  funext i
  fin_cases i <;> norm_num [runMatrix, runColumn, mulVec_apply_eq_sum, Fin.sum_univ_three,
    runCoeffs, Fin.rev, Nat.add_assoc, Nat.add_left_comm, runWeight_step, add_comm]

private def output (n c : ℕ) : ℤ :=
  (shiftedPadovanSequence c : ℤ) * (counts n).1 +
    (runWeight c - shiftedPadovanSequence c) * (counts n).2.1 +
    ((shiftedPadovanSequence (c + 1) : ℤ) - runWeight c + shiftedPadovanSequence c) *
      (counts n).2.2

private theorem output_zero (c : ℕ) : output 0 c = runWeight c := by
  have hzero : counts 0 = (1, 1, 0) := by decide
  simp [output, hzero]

private theorem output_even (n c : ℕ) : output (2 * n) c = runWeight c * output n 0 := by
  have h := counts_step n 0 (by decide)
  simp only [add_zero, zero_ne_one, ite_false] at h
  simp [output, h, runWeight]
  ring

private theorem output_odd (n c : ℕ) : output (2 * n + 1) c = output n (c + 1) := by
  simp only [output, counts_step n 1 (by decide), ite_true, runWeight]
  rw [show c + 1 + 2 = c + 3 by omega, shiftedPadovanSequence_add_three]
  simp only [Nat.cast_add]
  ring

open Matrix in
private theorem output_eq_linearRep (n c : ℕ) :
    output n c = Pi.single 0 1 ⬝ᵥ
      (((Nat.digits 2 n).reverse.map runMatrix).prod *ᵥ runColumn c) := by
  simp only [single_one_dotProduct]
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [output_zero, runColumn]
    let a := n % 2
    let m := n / 2
    have hm : m < n := Nat.div_lt_self (by omega) (by decide)
    have hn' : 2 * m + a = n := by omega
    have hd : Nat.digits 2 n = a :: Nat.digits 2 m := Nat.digits_def' (by decide) (by omega)
    rw [hd]
    conv_lhs => rw [← hn']
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mulVec_mulVec]
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · rw [h, add_zero, output_even, runMatrix_zero, mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, ← ih m hm 0]
    · rw [h, output_odd, runMatrix_one, ← ih m hm (c + 1)]

@[expose] public section

/-- **Rampersad–Wiebe Theorem 12.** Let $(p_j)_{j \ge 0}$ be the shifted Padovan sequence,
$p_0 = 1$, $p_1 = 0$, $p_2 = 1$ and $p_{j+3} = p_{j+1} + p_j$, and let $T$ be the run length
transform of $S(i) = p_{i+2}$, i.e. of $1, 1, 1, 2, 2, 3, 4, 5, \dots$ (the Padovan numbers,
OEIS A000931, from offset $5$). Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{7k - n}{n + k} \binom{n}{k} \bmod 2\right) = T(n)$, where a binomial
coefficient $\binom{a}{b}$ with $a < 0$ is $0$.

Equivalently, a negative top entry $7k - n$ may be replaced by $0$, since the bottom entry $n + k$
is then positive.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 12. -/
public theorem runLengthTransform_choose_seven_mul_sub_padovan_five (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((7 * k - n).choose (n + k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (shiftedPadovanSequence (i + 2) : ℤ)) n := by
  have hsum : (∑ k ∈ Finset.range (n + 1), ((7 * k - n).choose (n + k) * n.choose k) % 2) =
      parityCount n 0 0 := by
    unfold parityCount
    apply Finset.sum_congr rfl
    intro k _
    simp only [parityTerm, add_zero]
    have ht : (7 * (k : ℤ) - (n : ℤ)).toNat = 7 * k - n := by omega
    rw [ht]
    split_ifs with h
    · have htop : 7 * k - n = 0 := by omega
      have hbottom : 0 < n + k := by omega
      simp [htop, Nat.choose_eq_zero_of_lt hbottom]
    · rfl
  change _ = runLengthTransform runWeight n
  rw [hsum, runLengthTransform_linearRecurrence_eq_linearRep 2 runCoeffs runWeight
    (by decide) runWeight_recurrence n]
  have h := output_eq_linearRep n 0
  unfold runMatrix at h
  have hcolumn : runColumn 0 = fun i : Fin 3 => runWeight i := by
    funext i
    simp [runColumn]
  rw [hcolumn] at h
  simpa [output, counts, runWeight] using h

end

end MetaMathlibExt
