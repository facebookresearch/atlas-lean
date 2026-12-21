/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field



open scoped BigOperators

namespace InformationTheory
namespace BiasBudget

private abbrev Bias := Set.Icc (0 : ℝ) 1

private noncomputable def cost {n : ℕ} (w : Fin n → Bias) : ℝ :=
  ∑ i, |(w i).val - 1 / 2|

private noncomputable def atom (q : Bias) (b : Bool) : ℝ := if b then q.val else 1-q.val

private noncomputable def wordMass {n : ℕ} (w : Fin n → Bias) (y : Fin n → Bool) : ℝ :=
  ∏ i, atom (w i) (y i)

private theorem sum_wordMass {n : ℕ} (w : Fin n → Bias) :
    (∑ y, wordMass w y) = 1 := by
  classical
  have h (q : Bias) : (∑ b : Bool, atom q b) = 1 := by
    rw [Fintype.sum_bool]
    simp [atom]
  unfold wordMass
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => atom (w i) b)]
  simp only [h, Finset.prod_const_one]

private def Achievable (n : ℕ) (B : ℝ) (M : ℕ) : Prop :=
  ∃ (enc : Fin M → Fin n → Bias) (dec : (Fin n → Bool) → Fin M),
    (∀ m, cost (enc m) ≤ B) ∧
    ∀ m y, 0 < wordMass (enc m) y → dec y = m

open Classical in
private noncomputable def free {n : ℕ} (w : Fin n → Bias) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < (w i).val ∧ (w i).val < 1

private theorem endpoint_of_not_free {n : ℕ} (w : Fin n → Bias) {i : Fin n}
    (hi : i ∉ free w) : (w i).val = 0 ∨ (w i).val = 1 := by
  classical
  have h : ¬ (0 < (w i).val ∧ (w i).val < 1) := by
    simpa [free] using hi
  by_cases hz : (w i).val = 0
  · exact Or.inl hz
  · refine Or.inr (le_antisymm (w i).property.2 (le_of_not_gt ?_))
    intro hlt
    exact h ⟨lt_of_le_of_ne (w i).property.1 (Ne.symm hz), hlt⟩

private theorem many_free {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (w : Fin n → Bias) (hw : cost w ≤ B) :
    n - min n ⌊2 * B⌋₊ ≤ (free w).card := by
  classical
  let s := free w
  have hterm (i : Fin n) (hi : i ∈ sᶜ) :
      2 * |(w i).val - 1 / 2| = 1 := by
    have hnot : i ∉ free w := by simpa [s] using hi
    rcases endpoint_of_not_free w hnot with h | h <;> norm_num [h]
  have hcost : (((sᶜ).card : ℕ) : ℝ) ≤ 2 * B := by
    calc
      (((sᶜ).card : ℕ) : ℝ) = ∑ _i ∈ sᶜ, (1 : ℝ) := by simp
      _ = ∑ i ∈ sᶜ, 2 * |(w i).val - 1 / 2| :=
        Finset.sum_congr rfl fun i hi => (hterm i hi).symm
      _ ≤ ∑ i, 2 * |(w i).val - 1 / 2| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
      _ = 2 * cost w := by rw [cost, Finset.mul_sum]
      _ ≤ 2 * B := by linarith
  have hfloor : (sᶜ).card ≤ ⌊2 * B⌋₊ :=
    (Nat.le_floor_iff (by positivity : 0 ≤ 2 * B)).mpr hcost
  have hn : (sᶜ).card ≤ n := by simpa using (Finset.card_le_univ sᶜ)
  have hK := le_min hn hfloor
  rw [Finset.card_compl, Fintype.card_fin] at hK
  change n - min n ⌊2 * B⌋₊ ≤ s.card
  omega

-- Complete any assignment of bits on the free positions to an output
-- of positive probability, filling each other position by its forced bit.
open Classical in
private noncomputable def fill {n : ℕ} (w : Fin n → Bias)
    (f : ↥(free w) → Bool) (i : Fin n) : Bool :=
  if h : i ∈ free w then f ⟨i, h⟩ else decide ((w i).val = 1)

private theorem fill_positive {n : ℕ} (w : Fin n → Bias) (f : ↥(free w) → Bool) :
    0 < wordMass w (fill w f) := by
  classical
  apply Finset.prod_pos
  intro i _
  by_cases hi : i ∈ free w
  · have h : 0 < (w i).val ∧ (w i).val < 1 := by simpa [free] using hi
    have hb (b : Bool) : 0 < atom (w i) b := by
      cases b with
      | false => exact sub_pos.mpr h.2
      | true => exact h.1
    exact hb _
  · rcases endpoint_of_not_free w hi with h | h <;>
      norm_num [fill, hi, h, atom]

private theorem converse {n M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : Achievable n B M) : M ≤ 2 ^ min n ⌊2 * B⌋₊ := by
  classical
  obtain ⟨enc, dec, hc, hd⟩ := h
  let K := min n ⌊2 * B⌋₊
  have hKn : K ≤ n := min_le_left _ _
  let D := Σ m : Fin M, (↥(free (enc m)) → Bool)
  let F : D → (Fin n → Bool) := fun z => fill (enc z.1) z.2
  have hF : Function.Injective F := by
    rintro ⟨m, f⟩ ⟨m', g⟩ heq
    have hm := congrArg dec heq
    change dec (fill (enc m) f) = dec (fill (enc m') g) at hm
    rw [hd m _ (fill_positive _ f), hd m' _ (fill_positive _ g)] at hm
    subst m'
    have hfg : f = g := by
      funext i
      have hi := congrFun heq i.val
      simpa [F, fill, i.property] using hi
    cases hfg
    rfl
  have hcount :
      (∑ m : Fin M, 2 ^ (free (enc m)).card) ≤ (2 : ℕ) ^ n := by
    simpa [D, Fintype.card_sigma, Fintype.card_fun] using
      Fintype.card_le_of_injective F hF
  have hbig : M * 2 ^ (n - K) ≤ 2 ^ n := by
    calc
      M * 2 ^ (n - K) = ∑ _m : Fin M, 2 ^ (n - K) := by simp
      _ ≤ ∑ m : Fin M, 2 ^ (free (enc m)).card :=
        Finset.sum_le_sum fun m _ =>
          Nat.pow_le_pow_right (by decide) (many_free hB (enc m) (hc m))
      _ ≤ _ := hcount
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (n - K)) _ (by positivity)
  calc
    M * 2 ^ (n - K) ≤ 2 ^ n := hbig
    _ = 2 ^ K * 2 ^ (n - K) := by
      rw [← pow_add, show K + (n - K) = n by omega]

private def hard : Bool → Bias
  | false => ⟨0, by norm_num, by norm_num⟩
  | true => ⟨1, by norm_num, by norm_num⟩

private noncomputable def fair : Bias := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem hard_cost (b : Bool) : |(hard b).val - 1 / 2| = 1 / 2 := by
  cases b <;> norm_num [hard]

private theorem hard_pos_iff (b y : Bool) : 0 < atom (hard b) y ↔ y = b := by
  cases b <;> cases y <;> norm_num [hard, atom]

private noncomputable def program {k : ℕ} (bits : Fin k → Bool) (l : ℕ) :
    Fin (k + l) → Bias :=
  Fin.append (fun i => hard (bits i)) (fun _ : Fin l => fair)

private theorem program_cost {k : ℕ} (bits : Fin k → Bool) (l : ℕ) :
    cost (program bits l) = (k : ℝ) / 2 := by
  rw [cost, Fin.sum_univ_add]
  simp only [program, Fin.append_left, Fin.append_right, hard_cost, fair, sub_self, abs_zero,
    Finset.sum_const_zero, add_zero, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]; ring

private theorem atom_positive {n : ℕ} {w : Fin n → Bias} {y : Fin n → Bool}
    (hy : 0 < wordMass w y) (i : Fin n) : 0 < atom (w i) (y i) := by
  classical
  have hn : 0 ≤ atom (w i) (y i) := by
    cases h : y i with
    | false => exact sub_nonneg.mpr (w i).property.2
    | true => exact (w i).property.1
  apply lt_of_le_of_ne hn
  intro hz
  have hprod : wordMass w y = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz.symm
  exact hy.ne' hprod

private theorem attain (k l : ℕ) {B : ℝ} (hk : (k : ℝ) / 2 ≤ B) :
    Achievable (k + l) B (2 ^ k) := by
  classical
  let e : Fin (2 ^ k) ≃ (Fin k → Bool) :=
    Fintype.equivOfCardEq (by simp)
  refine ⟨fun m => program (e m) l,
    fun y => e.symm (fun i => y (Fin.castAdd l i)), ?_, ?_⟩
  · intro m
    rw [program_cost]
    exact hk
  · intro m y hy
    have hbits : (fun i => y (Fin.castAdd l i)) = e m := by
      funext i
      apply (hard_pos_iff (e m i) _).mp
      simpa only [program, Fin.append_left] using atom_positive hy (Fin.castAdd l i)
    exact (congrArg e.symm hbits).trans (e.symm_apply_apply m)

end BiasBudget

/-- **Zero-error message count under an absolute bit-bias budget.**
For each
message, choose $n$ parameters in $[0,1]$ whose absolute deviations from
$1/2$ sum to at most $B\ge0$. Conditional on the message, draw the output
bits independently with these one-probabilities. The largest message count
decodable without error is $2^{\min(n,\lfloor2B\rfloor)}$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.27, p. 467, asks for a reliable embedding rate and
a simple scheme under an average absolute-bias budget. The fixed-block zero-error maximum
is proved here, not a converse allowing vanishing nonzero error.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bias_budget_zero_error_code (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    let possible := fun M : ℕ => ∃ (enc : Fin M → Fin n → Set.Icc (0:ℝ) 1)
      (dec : (Fin n → Bool) → Fin M),
      (∀ m, (∑ i, |(enc m i).val-1/2|) ≤ B) ∧ ∀ m y,
        0 < (∏ i, if y i then (enc m i).val else 1-(enc m i).val) → dec y = m
    IsGreatest {M : ℕ | possible M} (2 ^ min n ⌊2 * B⌋₊) := by
  intro possible
  let K := min n ⌊2 * B⌋₊
  have hKn : K ≤ n := min_le_left _ _
  have hKf : K ≤ ⌊2 * B⌋₊ := min_le_right _ _
  have hKr : (K : ℝ) ≤ (⌊2 * B⌋₊ : ℕ) := by exact_mod_cast hKf
  have hf := Nat.floor_le (show 0 ≤ 2 * B by positivity)
  have hcost : (K : ℝ) / 2 ≤ B := by linarith
  have hcode := BiasBudget.attain K (n - K) hcost
  rw [show K + (n - K) = n by omega] at hcode
  exact ⟨hcode, fun _ hm => BiasBudget.converse hB hm⟩

end InformationTheory
