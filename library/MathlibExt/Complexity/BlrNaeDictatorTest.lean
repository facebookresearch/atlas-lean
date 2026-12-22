/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private abbrev Seed := Fin 3 × Bool
private def bit (j : Fin 3) (r : Seed) := if r.1 = j then !r.2 else r.2
private def view {n : ℕ} (j : Fin 3) (r : Fin n → Seed) : BoolCube n := fun i => bit j (r i)

/-- **Failure probability of the not-all-equal test.** Independently at each coordinate, choose
one exceptional position among three and one common bit; negate that bit at the exceptional
position. The test rejects when the function has the same value on all three resulting inputs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, §7.1, pp. 175–177, describes the NAE test using uniform not-all-equal
triples and proves a guarantee for its mixture with BLR in Theorems 7.6–7.7. The
exceptional-position and common-bit representation of the rejection probability is defined
here. -/
noncomputable def naeReject {n : ℕ} (f : BoolCube n → ℝ) : ℝ :=
  𝔼 r : Fin n → Fin 3 × Bool,
    let a := fun (j : Fin 3) => f (fun i => if (r i).1 = j then !(r i).2 else (r i).2)
    if a 0 = a 1 ∧ a 1 = a 2 then 1 else 0

private lemma gram {n : ℕ} (j k : Fin 3) (ne : j ≠ k) (S T : Finset (Fin n)) :
    (𝔼 r, cubeChi n S (view j r) * cubeChi n T (view k r)) =
      if S = T then (-1 / 3 : ℝ)^S.card else 0 := by
  let m (i : Fin n) (r : Seed) := (if i ∈ S then cubeVal (bit j r) else 1) *
    (if i ∈ T then cubeVal (bit k r) else 1)
  have eq (r : Fin n → Seed) : cubeChi n S (view j r) * cubeChi n T (view k r) =
      ∏ i, m i (r i) := by simp only [m,prod_mul_distrib,prod_ite_mem_eq,cubeChi,view]
  have fac : (𝔼 r : Fin n → Seed, ∏ i, m i (r i)) = ∏ i, 𝔼 u, m i u := by
    simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]
  have single (v : Fin 3) : (𝔼 u : Seed, cubeVal (bit v u)) = 0 := by
    fin_cases v <;> norm_num [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
      Fin.sum_univ_three,Fintype.sum_bool,bit,cubeVal]
  have pair : (𝔼 u : Seed, cubeVal (bit j u) * cubeVal (bit k u)) = -1 / 3 := by
    fin_cases j <;> fin_cases k <;> first | exact (ne rfl).elim | norm_num
      [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool,
        bit,cubeVal]
  simp_rw [eq]; rw [fac]; split_ifs with h
  · subst T
    have e i : (𝔼 u, m i u) = if i ∈ S then -1 / 3 else 1 := by
      by_cases hi : i ∈ S <;> simp [m,hi,pair]
    simp_rw [e]; simp [div_pow]
  · obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by by_contra! eq; exact h (Finset.ext eq)
    apply prod_eq_zero (mem_univ i); by_cases a : i ∈ S <;> by_cases b : i ∈ T <;>
      simp_all [m]

private lemma corr {n : ℕ} (f : BoolCube n → ℝ) (j k : Fin 3) (ne : j ≠ k) :
    (𝔼 r, f (view j r) * f (view k r)) = ∑ S, (-1 / 3 : ℝ)^S.card * boolFourierCoeff n f S ^ 2 := by
  let a := boolFourierCoeff n f
  have exp (r) : f (view j r) * f (view k r) = ∑ S, ∑ T, (a S * a T) *
      (cubeChi n S (view j r) * cubeChi n T (view k r)) := by
    conv_lhs => rw [← sum_boolFourierCoeff_mul_cubeChi f (view j r),
      ← sum_boolFourierCoeff_mul_cubeChi f (view k r),sum_mul]
    simp_rw [mul_sum]; apply sum_congr rfl; intro S _; apply sum_congr rfl; intro T _
    dsimp [a]; ring
  simp_rw [exp,expect_sum_comm, ← mul_expect,gram j k ne]
  apply sum_congr rfl; intro S _; simp [mul_ite,a]; ring

/-- **Rejection probability of the not-all-equal test.** For a $\pm1$-valued function $f$ on the
cube, the test `naeReject` rejects with probability
$\frac{1}{4}\left(1 + 3 \sum_S (-1/3)^{|S|} \hat f(S)^2\right)$. -/
theorem naeReject_eq {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    naeReject f = (1 + 3 * ∑ S, (-1 / 3 : ℝ)^S.card * boolFourierCoeff n f S ^ 2) / 4 := by
  let v (j : Fin 3) (r : Fin n → Seed) := f (view j r)
  have eq (r) : (if v 0 r = v 1 r ∧ v 1 r = v 2 r then (1 : ℝ) else 0) =
      (1 + v 0 r * v 1 r + v 1 r * v 2 r + v 2 r * v 0 r) / 4 := by
    rcases hf (view 0 r) with a|a <;> rcases hf (view 1 r) with b|b <;>
      rcases hf (view 2 r) with c|c <;> norm_num [v,a,b,c]
  change (𝔼 r, if v 0 r = v 1 r ∧ v 1 r = v 2 r then (1 : ℝ) else 0) = _
  simp_rw [eq, ← expect_div,expect_add_distrib,Fintype.expect_const]
  simp only [v,corr f 0 1 (by decide),corr f 1 2 (by decide),corr f 2 0 (by decide)]; ring

/-- **Three queries suffice to test for a coordinate dictator.** Choose equally between the
BLR parity test and the not-all-equal test. Every dictator passes. For a $\pm1$-valued function
on the cube and $0\leq\varepsilon\leq1$, acceptance probability at least $1-\varepsilon/20$
guarantees agreement with one coordinate on a fraction at least $1-\varepsilon$ of the cube.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §7.1, Theorems 7.6–7.7, pp. 175–177. -/
theorem blr_nae_dictator_test {n : ℕ} :
    let accept := fun (f : BoolCube n → ℝ) => (blrAcceptProb f + (1 - naeReject f)) / 2
    (∀ i : Fin n, accept (fun x => cubeVal (x i)) = 1) ∧
      ∀ (f : BoolCube n → ℝ), (∀ x, f x = 1 ∨ f x = -1) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        1 - ε / 20 ≤ accept f → ∃ i, boolDist f (fun x => cubeVal (x i)) ≤ ε := by
  intro accept
  constructor
  · intro i
    have no (r : Fin n → Seed) : ¬(cubeVal (view 0 r i) = cubeVal (view 1 r i) ∧
        cubeVal (view 1 r i) = cubeVal (view 2 r i)) := by
      change ¬(cubeVal (bit 0 (r i)) = cubeVal (bit 1 (r i)) ∧
        cubeVal (bit 1 (r i)) = cubeVal (bit 2 (r i)))
      generalize r i = u
      obtain ⟨k,b⟩ := u; fin_cases k <;> cases b <;> norm_num [bit,cubeVal]
    have nzero : naeReject (fun x => cubeVal (x i)) = 0 := by
      change (𝔼 r, if cubeVal (view 0 r i) = cubeVal (view 1 r i) ∧
        cubeVal (view 1 r i) = cubeVal (view 2 r i) then (1 : ℝ) else 0) = 0
      simp [no]
    simp [accept,nzero,blrAcceptProb,cubeMul,cubeVal_beq]
  · intro f hf ε hε h1 hacc
    have bmax : blrAcceptProb f ≤ 1 := by
      unfold blrAcceptProb; apply expect_le univ_nonempty; intro x _
      apply expect_le univ_nonempty; intro y _; split <;> norm_num
    have nn : 0 ≤ naeReject f := by
      unfold naeReject; apply expect_nonneg; intro r _; dsimp only; split <;> norm_num
    dsimp [accept] at hacc
    obtain ⟨S,hs⟩ := blr_test hf (ε := ε/10) (by linarith)
    have one : S.card = 1 := by
      by_contra ne
      let a := boolFourierCoeff n f
      have norm : ∑ U, a U ^ 2 = 1 := by
        rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
        have sq x : f x ^ 2 = 1 := by rcases hf x with h|h <;> simp [h]
        simp [sq]
      have bound (d : ℕ) (hd : 2 ≤ d) : -1/9 ≤ (-1/3 : ℝ)^d := by
        have h := pow_le_pow_of_le_one (a := (1/3 : ℝ)) (by norm_num) (by norm_num) hd
        have b := neg_abs_le ((-1/3 : ℝ)^d); rw [abs_pow] at b; norm_num at h b ⊢; linarith
      have oneTerm U : (if U = S then (2/9 : ℝ) * a S ^ 2 else 0) - (1/3) * a U ^ 2 ≤
          (-1/3 : ℝ)^U.card * a U ^ 2 := by
        by_cases same : U = S
        · subst U; simp only [ite_true]
          have q : (-1/9 : ℝ) ≤ (-1/3 : ℝ)^S.card := by
            by_cases z : S.card = 0
            · norm_num [z]
            · exact bound _ (by omega)
          nlinarith only [mul_le_mul_of_nonneg_right q (sq_nonneg (a S))]
        · simp only [same,ite_false]
          have q : (-1/3 : ℝ) ≤ (-1/3 : ℝ)^U.card := by
            rcases Nat.lt_or_ge U.card 2 with sm|lg
            · have h : U.card = 0 ∨ U.card = 1 := by omega
              rcases h with h|h <;> norm_num [h]
            · linarith [bound _ lg]
          nlinarith only [mul_le_mul_of_nonneg_right q (sq_nonneg (a U))]
      have summed := sum_le_sum (s := univ) (fun U _ => oneTerm U)
      rw [sum_sub_distrib, ← mul_sum,norm] at summed
      simp only [sum_ite_eq',mem_univ,ite_true] at summed
      have rej := naeReject_eq f hf
      change naeReject f = (1 + 3 * ∑ U, (-1/3:ℝ)^U.card * a U ^ 2) / 4 at rej
      rw [boolDist_cubeChi_eq hf] at hs
      change 1/2 - 1/2 * a S ≤ _ at hs
      nlinarith only [hs,hacc,bmax,h1,summed,rej,sq_nonneg (a S - 4/5)]
    obtain ⟨i,rfl⟩ := card_eq_one.mp one
    have eq : cubeChi n {i} = fun x => cubeVal (x i) := funext (cubeChi_singleton n i)
    rw [eq] at hs; exact ⟨i,hs.trans (by linarith)⟩

end BooleanCube
