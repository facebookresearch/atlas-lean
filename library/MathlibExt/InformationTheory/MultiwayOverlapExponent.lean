/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real Filter
open scoped Topology

/-- **Multiway testing inherits the slowest pairwise overlap exponent.**
Fix finitely many labels with at least two distinct choices. At each sample size take finite
nonempty observations and positive joint masses for label and observation, summing to one.
Use a decoder that picks a label of greatest joint mass. Its error is least among deterministic
decoders. It lies between the largest pair overlap and the sum of all ordered distinct pair
overlaps; an overlap sums the smaller of the two weighted masses at each observation.
If each overlap has a limiting negative log per sample, the same limit for the decoder's error
is the smallest of those limits. All logarithms are natural; the observation type may vary
with sample size.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.29(a), (III.13), p. 337, asks for the least pairwise
Chernoff exponent for iid tests. The finite overlap bounds and the limit transfer below for
positive joint tables with given pair exponents are proved here; no binary exponent formula
is assumed to follow from the exercise.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem multiway_overlap_exponent {I : Type*} [Fintype I] [DecidableEq I]
    (X : ℕ → Type*) [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    (p : ∀ n, I → X n → ℝ) (hp : ∀ n i x, 0 < p n i x) (pn : ∀ n, (∑ x, ∑ i, p n i x) = 1)
    (g : ∀ n, X n → I) (best : ∀ n x i, p n i x ≤ p n (g n x) x) :
    let S := (univ : Finset (I × I)).filter fun e => e.1 ≠ e.2
    let O := fun (e : I × I) n => ∑ x, min (p n e.1 x) (p n e.2 x)
    let err := fun n (f : X n → I) => ∑ x, ∑ i, if i = f x then 0 else p n i x
    ∀ hs : S.Nonempty,
      (∀ n, (∀ f, err n (g n) ≤ err n f) ∧ err n (g n) ≤ 1 ∧
        S.sup' hs (fun e => O e n) ≤ err n (g n) ∧ err n (g n) ≤ ∑ e ∈ S, O e n) ∧
      ∀ C : I × I → ℝ, (∀ e ∈ S, Tendsto (fun n => -log (O e n) / n) atTop (𝓝 (C e))) →
        Tendsto (fun n => -log (err n (g n)) / n) atTop (𝓝 (S.inf' hs C)) := by
  classical
  intro S O err hs
  have pos e n : 0 < O e n := sum_pos (fun x _ => lt_min (hp _ _ _) (hp _ _ _)) univ_nonempty
  have bd n : (∀ f, err n (g n) ≤ err n f) ∧ err n (g n) ≤ 1 ∧
      S.sup' hs (fun e => O e n) ≤ err n (g n) ∧ err n (g n) ≤ ∑ e ∈ S,O e n := by
    let a := fun x (i : I) => p n i x
    let r := fun (f : X n → I) x => ∑ i,if i=f x then 0 else a x i
    have total f x : r f x + a x (f x) = ∑ i,a x i := by
      have e i : (if i=f x then 0 else a x i)+(if i=f x then a x (f x) else 0)=a x i := by
        by_cases h : i=f x <;> simp [h]
      simpa only [r,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using
        sum_congr (s₁ := univ) rfl fun i _ => e i
    refine ⟨fun f => sum_le_sum (fun x _ => by
      change r _ _ ≤ r _ _; linarith [total f x,total (g n) x,best n x (f x)]),?_,?_,?_⟩
    · rw [← pn n]; apply sum_le_sum; intro x _; change r _ _ ≤ _
      linarith [total (g n) x,hp n (g n x) x]
    · apply sup'_le; intro e he; apply sum_le_sum; intro x _
      have single i (ne : i≠g n x) : a x i ≤ r (g n) x := by
        have hh := single_le_sum (s := univ) (f := fun i => if i=g n x then 0 else a x i)
          (fun j _ => by split <;> first | rfl | exact (hp _ _ _).le) (mem_univ i)
        simpa only [ite_eq_right ne] using hh
      have neq := (mem_filter.mp he).2; by_cases h : e.1=g n x
      · exact (min_le_right _ _).trans (single _ (fun hh => neq (h.trans hh.symm)))
      · exact (min_le_left _ _).trans (single _ h)
    · dsimp only [O]; rw [sum_comm]; apply sum_le_sum; intro x _
      dsimp only [S]; rw [sum_filter,Fintype.sum_prod_type]; apply sum_le_sum; intro i _
      let f := fun j : I => if i≠j then min (p n i x) (p n j x) else 0
      have lb j : 0≤f j := by
        dsimp [f]; split <;> first | exact le_min (hp _ _ _).le (hp _ _ _).le | rfl
      have h := single_le_sum (s := univ) (fun j _ => lb j) (mem_univ (g n x))
      by_cases e : i=g n x
      · simpa only [ite_eq_left e] using sum_nonneg (s := univ) fun j _ => lb j
      · simpa only [f,ite_eq_right e,ite_eq_left e,min_eq_left (best n x i)] using h
  refine ⟨bd,?_⟩; intro C lim
  let m := fun n => S.sup' hs (fun e => O e n)
  let v := fun n => -(log (m n))/(n:ℝ)
  have m0 n : 0<m n := by
    obtain ⟨e,he⟩ := hs; exact (pos e n).trans_le (le_sup' (fun z => O z n) he)
  have k0 : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have ex n : (∑ e ∈ S, O e n) ≤ S.card*m n := by
    calc _ ≤ ∑ _ ∈ S,m n := sum_le_sum fun e he => le_sup' _ he
         _ = _ := by simp
  have rate n : v n = S.inf' hs (fun e => -log (O e n)/(n:ℝ)) := by
    obtain ⟨e,he,hm⟩ := exists_mem_eq_sup' hs (fun e => O e n)
    apply le_antisymm
    · apply le_inf'; intro i hi; exact div_le_div_of_nonneg_right (neg_le_neg
        (log_le_log (pos i n) (le_sup' (fun z => O z n) hi))) (Nat.cast_nonneg _)
    · dsimp only [v,m]; rw [hm]; exact inf'_le _ he
  have vv : Tendsto v atTop (𝓝 (S.inf' hs C)) := by
    simpa only [funext rate] using Tendsto.finset_inf'_nhds_apply hs lim
  have vl := vv.sub (tendsto_const_div_atTop_nhds_zero_nat (log (S.card:ℝ)))
  simp only [sub_zero] at vl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le vl vv
  · intro n; have z := (bd n).2.2; have ep := (m0 n).trans_le z.1
    have h := log_le_log ep (z.2.trans (ex n)); rw [log_mul k0.ne' (m0 n).ne'] at h
    change -log (m n)/n-log (S.card:ℝ)/n ≤ _; rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro n; exact div_le_div_of_nonneg_right (neg_le_neg
      (log_le_log (m0 n) (bd n).2.2.1)) (Nat.cast_nonneg _)

end InformationTheory
