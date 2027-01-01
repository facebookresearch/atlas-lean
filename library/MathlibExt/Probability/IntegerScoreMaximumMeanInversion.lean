/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Inversion from means of iid score maxima

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling finite oracle scores, p. 24; §2.2.3, independent repetitions, pp. 22–23. Vadhan
averages finite oracle scores on independent reads. Here only the expectation of the maximum at
each batch size is available.
-/

@[expose] public section
namespace MathlibExt.Probability.IntegerScoreMaximumMeanInversion
open Finset

/-- **Mean maximum from ordered cumulative probabilities.** For scores on the
integer levels zero through $d$, a batch maximum exceeds threshold $i<d$ unless every
iid draw is at most $i$. Sum these tail probabilities to obtain its mean. The zero-read
convention gives mean zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling finite oracle scores, p. 24; §2.2.3, independent repetitions, pp. 22–23. Vadhan
samples finite oracle scores independently. The expected maximum, rather than the mean of the
observations, is retained by this readout. -/
noncomputable def maximumMean {d : ℕ} (F : Fin d → ℝ) (k : ℕ) := ∑ i,(1-(F i)^k)

/-- **Finite identification by expected maxima.** On a known equally spaced scale zero through $d$,
two score laws whose batches of independent, identically distributed scores have identical expected
maxima at batch sizes one through $2d$ have identical cumulative probabilities at every threshold.
Flat stretches of the cumulative function are allowed. The mean readout agrees with the actual
weighted mean of any finite maximum law having the iid maximum's threshold probabilities. The
identification argument only uses that both coefficient lists are nondecreasing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling finite oracle scores, p. 24; §2.2.3, independent repetitions, pp. 22–23. Vadhan
uses repeated independent draws of a bounded score. Reconstruction from finitely many expected
maxima is proved here. -/
theorem identify {d : ℕ} (F G : Fin d → ℝ) (ordF : Monotone F) (ordG : Monotone G) :
    (∀ (m : Fin (d+1) → ℝ) (k : ℕ), (∑ j,m j)=1 →
      (∀ i : Fin d,(∑ j : Fin (d+1) with j.val ≤ i.val,m j)=(F i)^k) →
      (∑ j,m j*(j.val:ℝ))=maximumMean F k) ∧
      ((∀ k,0<k → k≤2*d → maximumMean F k=maximumMean G k) ↔ F=G) := by
  classical
  constructor
  · intro m k unit cdf
    have decomp (j : Fin (d+1)) : (j.val:ℝ)=∑ i : Fin d,if i.val<j.val then 1 else 0 := by
      rw [← sum_filter]; simp only [sum_const,nsmul_eq_mul,mul_one]
      have ct : (univ.filter (fun i : Fin d ↦ i.val<j.val)).card=j.val := by
        conv_rhs => rw [← card_range j.val]
        apply card_bij (fun (i : Fin d) (_ : i ∈ _) ↦ i.val) (t := range j.val)
        · intro i h; exact mem_range.mpr (mem_filter.mp h).2
        · intro i _ z _ eq; exact Fin.ext eq
        · intro z hz; have lt := mem_range.mp hz; have bound := j.isLt
          exact ⟨⟨z,by omega⟩,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩
      exact_mod_cast ct.symm
    simp_rw [decomp,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    have split := sum_filter_add_sum_filter_not univ (fun j : Fin (d+1) ↦ j.val ≤ i.val) m
    rw [unit,cdf] at split; simp only [not_le] at split
    simp_rw [mul_ite,mul_one,mul_zero,← sum_filter]; linarith only [split]
  · constructor
    · intro obs; let T := univ.image F ∪ univ.image G
      let N := fun (A : Fin d → ℝ) (t : ℝ) ↦ (univ.filter (fun i ↦ A i=t)).card
      have group (A : Fin d → ℝ) (inc : ∀ i,A i ∈ T) (f : ℝ → ℝ) :
          (∑ i,f (A i))=∑ t ∈ T,(N A t:ℝ)*f t := by
        have pick i : (∑ t ∈ T,if A i=t then f t else 0)=f (A i) := by simp [inc i]
        rw [sum_congr rfl (fun i _ ↦ (pick i).symm),sum_comm]
        apply sum_congr rfl; intro t _; rw [← sum_filter]; simp [N]
      have fs i : F i ∈ T := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
      have gs i : G i ∈ T := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
      have bound : T.card≤2*d := by
        have h := card_union_le (univ.image F) (univ.image G)
        have a := card_image_le (s := univ) (f := F); have b := card_image_le (s := univ) (f := G)
        change (univ.image F ∪ univ.image G).card≤2*d
        simp only [card_univ,Fintype.card_fin] at a b; omega
      have pw k (h : k≤2*d) : (∑ i,(F i)^k)=∑ i,(G i)^k := by
        by_cases zero : k=0; · simp [zero]
        have eq := obs k (by omega) h; dsimp only [maximumMean] at eq
        simp_rw [sum_sub_distrib] at eq; linarith
      let eqv := Fintype.equivFin (↥T); let z := fun t : T ↦ (N F t:ℝ)-N G t
      have moments (k : Fin (Fintype.card T)) : (∑ j,z (eqv.symm j)*(eqv.symm j).val^k.val)=0 := by
        rw [Equiv.sum_comp eqv.symm (fun t ↦ z t*t.val^k.val)]
        have hk : k.val<T.card := by simpa using k.isLt
        have e := pw k.val (by omega)
        rw [group F fs (·^k.val),group G gs (·^k.val),← sub_eq_zero,
          ← sum_sub_distrib,← sum_attach] at e
        simpa [z,sub_mul] using e
      have inj : Function.Injective (fun j ↦ (eqv.symm j).val) :=
        Subtype.val_injective.comp eqv.symm.injective
      have vanish := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj moments
      have counts t (ht : t ∈ T) : N F t=N G t := by
        have e := congrFun vanish (eqv ⟨t,ht⟩); change z (eqv.symm (eqv ⟨t,ht⟩))=0 at e
        rw [eqv.symm_apply_apply] at e; change (N F t:ℝ)-N G t=0 at e
        exact_mod_cast sub_eq_zero.mp e
      have leCount t : (univ.filter (fun i ↦ F i≤t)).card=(univ.filter (fun i ↦ G i≤t)).card := by
        let f := fun x : ℝ ↦ if x≤t then (1:ℝ) else 0
        have eq : (∑ i,f (F i))=∑ i,f (G i) := by
          rw [group F fs f,group G gs f]; exact sum_congr rfl (fun j hj ↦ by rw [counts j hj])
        dsimp [f] at eq; simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at eq
        exact_mod_cast eq
      have ordered (A B : Fin d → ℝ) (oa : Monotone A) (ob : Monotone B)
          (eq : ∀ t,(univ.filter (fun i ↦ A i≤t)).card=(univ.filter (fun i ↦ B i≤t)).card) i :
          B i≤A i := by
        by_contra! bad; let t := A i
        have l : Iic i ⊆ univ.filter (fun j ↦ A j≤t) := by
          intro j hj; exact mem_filter.mpr ⟨mem_univ _,oa (mem_Iic.mp hj)⟩
        have r : univ.filter (fun j ↦ B j≤t) ⊆ Iio i := by
          intro j hj; apply mem_Iio.mpr; by_contra! b
          exact (not_le.mpr bad) ((ob b).trans (mem_filter.mp hj).2)
        have h := (card_le_card l).trans ((eq t).le.trans (card_le_card r)); simp at h
      funext i; exact le_antisymm (ordered G F ordG ordF (fun t ↦ (leCount t).symm) i)
        (ordered F G ordF ordG leCount i)
    · rintro rfl _ _ _; rfl

end MathlibExt.Probability.IntegerScoreMaximumMeanInversion
