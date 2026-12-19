/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.Combinatorics.RelativePositionBinaryWordsPrimitiveRelativePositionDivTendstoOneIff
import Mathlib.Data.List.GetD
import MathlibExt.Combinatorics.Words.FibonacciDeletion
/-!
# Tests for the primitive relative-position criterion
The Fibonacci fixed point gives the positive case. The alternating fixed point of
the substitution sending both letters to `ab` gives the negative case.
Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position
in Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5,
Lemma 41 (`jis-2025-25.1.5-lem-41`).
-/
namespace MathlibExtTest.Combinatorics
namespace RelativePositionBinaryWordsPrimitiveRelativePositionDivTendstoOneIff
open MetaMathlibExt Filter Topology
private def fibonacciSubstitution (x : Bool) : List Bool :=
  if x then [true, false] else [true]
private theorem fibonacci_image (u : List Bool) :
    (u.map (!·)).flatMap fibonacciSubstitution = (fibMorph u).map (!·) := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [fibMorph, fibSubst, fibonacciSubstitution, ih]
private theorem fibonacci_fixed :
    IsSubstitutionImage fibonacciSubstitution (fun i => !fibInf i) (fun i => !fibInf i) := by
  have himage (n : ℕ) :
      ((List.ofFn fun j : Fin n => !fibInf j).flatMap fibonacciSubstitution) =
        (fibMorph (List.ofFn fun j : Fin n => fibInf j)).map (!·) := by
    simpa only [List.map_ofFn, Function.comp_def] using
      fibonacci_image (List.ofFn fun j : Fin n => fibInf j)
  constructor
  · intro N
    refine ⟨N, ?_⟩
    rw [himage, List.length_map]
    simpa only [List.length_ofFn] using
      fibMorph_length_ge (List.ofFn fun j : Fin N => fibInf j)
  · intro n i hi
    let u := List.ofFn fun j : Fin n => fibInf j
    have hp : u <+: fibWord n := by
      rw [List.prefix_iff_getElem]
      refine ⟨by simpa [u] using (fibWord_length n).trans' (Nat.le_succ n), ?_⟩
      intro j hj
      have hj' : j < (fibWord n).length := by
        have := fibWord_length n
        simp only [u, List.length_ofFn] at hj
        omega
      simpa [u, hj'] using (fibInf_agrees n j hj').symm
    obtain ⟨v, hv⟩ := hp
    have hprefix : (fibMorph u).map (!·) <+: (fibWord (n + 1)).map (!·) := by
      refine ⟨(fibMorph v).map (!·), ?_⟩
      simp only [← List.map_append, ← fibMorph_append, hv, fibWord]
    rw [himage] at hi ⊢
    have hlen : i < (fibWord (n + 1)).length := by
      simpa only [List.length_map] using hi.trans_le hprefix.length_le
    rw [List.getD_eq_getElem _ _ hi, hprefix.getElem hi]
    simpa only [List.getElem_map] using
      congrArg (!·) ((List.getD_eq_getElem _ _ hlen).symm.trans
        (fibInf_agrees (n + 1) i hlen)).symm
private theorem fibonacci_both : BothLettersInfinite (fun i => !fibInf i) := by
  classical
  have hinf (α : Bool)
      (hgap : ∀ n, 1 ≤ n →
        0 < letterPosition (fun i => !fibInf i) α (n + 1) -
          letterPosition (fun i => !fibInf i) α n) :
      {i | (!fibInf i) = α}.Infinite := by
    by_contra h
    have hf := Set.not_infinite.mp h
    let n := hf.toFinset.card + 1
    have hzero (k : ℕ) (hk : hf.toFinset.card + 1 ≤ k) :
        letterPosition (fun i => !fibInf i) α k = 0 := by
      exact Nat.nth_of_card_le hf (by omega)
    have hg := hgap n (by dsimp [n]; omega)
    rw [hzero n le_rfl, hzero (n + 1) (by dsimp [n]; omega)] at hg
    omega
  constructor
  · apply hinf true
    intro n hn
    rw [fibonacciWord_letterPosition_diff.1 n hn]
    split <;> omega
  · apply hinf false
    intro n hn
    rw [fibonacciWord_letterPosition_diff.2.1 n hn]
    split <;> omega
private theorem fibonacci_primitive :
    ∃ p, ∀ i j, 0 < ((!![(fibonacciSubstitution true).count true,
      (fibonacciSubstitution false).count true; (fibonacciSubstitution true).count false,
      (fibonacciSubstitution false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j := by
  refine ⟨2, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fibonacciSubstitution, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
example : Tendsto (fun n : ℕ => (relativePosition (fun i => !fibInf i) n : ℝ) / n)
    atTop (𝓝 1) := by
  apply (primitive_relativePosition_div_tendsto_one_iff fibonacciSubstitution
    fibonacci_primitive fibonacci_both fibonacci_fixed).mpr
  refine ⟨Real.goldenRatio, ?_⟩
  ext i
  fin_cases i <;>
    simp [fibonacciSubstitution, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [Real.goldenRatio_sq]
private def alternating (n : ℕ) : Bool :=
  if n % 2 = 0 then true else false
private theorem alternating_both : BothLettersInfinite alternating := by
  have ha : Set.Infinite (Set.range fun n : ℕ => 2 * n) :=
    Set.infinite_range_of_injective (by intro n m h; dsimp at h; omega)
  have hb : Set.Infinite (Set.range fun n : ℕ => 2 * n + 1) :=
    Set.infinite_range_of_injective (by intro n m h; dsimp at h; omega)
  constructor
  · exact ha.mono (by rintro _ ⟨n, rfl⟩; simp [alternating])
  · exact hb.mono (by rintro _ ⟨n, rfl⟩; simp [alternating, Nat.add_mod])
private theorem alternating_image (n : ℕ) :
    (List.ofFn fun j : Fin n => alternating j).flatMap (fun _ => [true, false]) =
      List.ofFn fun j : Fin (2 * n) => alternating j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.flatMap_append, List.flatMap_singleton,
      Fin.val_castSucc, ih]
    have h : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h, List.ofFn_add]
    simp only [Fin.val_natAdd]
    congr 1
    simp [alternating, Nat.add_mod]
private theorem alternating_fixed :
    IsSubstitutionImage (fun _ => [true, false]) alternating alternating := by
  constructor
  · intro N
    refine ⟨N, ?_⟩
    rw [alternating_image, List.length_ofFn]
    omega
  · intro n i hi
    rw [alternating_image, List.length_ofFn] at hi
    rw [alternating_image]
    simp [hi]
private theorem alternating_primitive :
    ∃ p, ∀ i j, 0 < ((!![([true, false] : List Bool).count true,
      ([true, false] : List Bool).count true; ([true, false] : List Bool).count false,
      ([true, false] : List Bool).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j := by
  refine ⟨1, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num
example : ¬ Tendsto (fun n : ℕ => (relativePosition alternating n : ℝ) / n)
    atTop (𝓝 1) := by
  rw [primitive_relativePosition_div_tendsto_one_iff (fun _ => [true, false])
    alternating_primitive alternating_both alternating_fixed]
  rintro ⟨k, hk⟩
  have ha := congrFun hk 0
  have hb := congrFun hk 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at ha hb
  have hφ := Real.goldenRatio_sq
  have hφ₁ := Real.one_lt_goldenRatio
  nlinarith
end RelativePositionBinaryWordsPrimitiveRelativePositionDivTendstoOneIff
end MathlibExtTest.Combinatorics
