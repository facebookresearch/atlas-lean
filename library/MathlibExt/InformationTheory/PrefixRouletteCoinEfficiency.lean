/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **Optimal random prefix lengths for inverse-weighted coin-run totals.**
Probe independent flips of a coin with success chance $0<p<1$. Stop at the first failure or
at a random budget independent of the coin flips, with at most $N>0$ probes. Let $s_i$ be
the chance the budget allows probe $i+1$, with $s_0=1$ and each $s_i>0$. Each fully successful
prefix contributes $1/s_i$.
Expected work is $\sum_{i<N}p^i s_i$. The product of work and the estimator's second moment
is uniquely minimized by $s_i=\sqrt{a_i/a_0}$, where $a_i=p(1+2\sum_{j=1}^{N-1-i}p^j)$.
This schedule is nonincreasing and so is realizable by a single prefix budget. The minimum
product is $(\sum_{i<N}p^i\sqrt{a_i})^2$. This optimizes second moment, not centered variance.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.28, p. 337, studies reweighting samples to estimate an
expectation under a different law. Proved here: the work–second-moment frontier for random
prefixes of a coin run.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem prefix_roulette_coin_efficiency (N : ℕ) (hn : 0 < N) (p : ℝ) (hp : 0 < p) :
    let I := range N; let a := fun i => p*(1+2*∑ j∈range (N-1-i),p^(j+1))
    let h := fun i => sqrt (a i); let opt := fun i => h i/h 0
    let C := fun (s : ℕ → ℝ) => ∑ i∈I,p^i*s i
    let M := fun (s : ℕ → ℝ) => ∑ i∈I,(p^(i+1)+2*∑ j∈range (N-1-i),p^(i+j+2))/s i
    let B := ∑ i∈I,p^i*h i
    Antitone opt ∧ opt 0=1 ∧ C opt*M opt=B^2 ∧
      ∀ s : ℕ → ℝ,(∀ i∈I,0<s i) → s 0=1 →
        B^2≤C s*M s ∧ (C s*M s=B^2 ↔ ∀ i∈I,s i=opt i) := by
  intro I a h opt C M B
  have mem : 0∈I := mem_range.mpr hn
  have an i : 0<a i := by dsimp only [a]; positivity
  have hs i : 0<h i := sqrt_pos.mpr (an i)
  have sq i : (h i)^2=a i := sq_sqrt (an i).le
  have raw i : p^(i+1)+2*(∑ j∈range (N-1-i),p^(i+j+2))=p^i*a i := by
    dsimp only [a]
    have row j : p^(i+j+2)=p^i*p*p^(j+1) := by
      rw [show i+j+2=i+1+(j+1) by omega,pow_add,pow_succ]
    simp_rw [row]; rw [←mul_sum,pow_succ]; ring
  have moment s : M s=∑ i∈I,p^i*(h i)^2/s i := by
    dsimp only [M]; apply sum_congr rfl; intro i _; rw [raw,sq]
  have mono : Antitone opt := by
    intro i j le; apply (div_le_div_iff_of_pos_right (hs 0)).mpr; apply sqrt_le_sqrt; dsimp only [a]
    have z : range (N-1-j) ⊆ range (N-1-i) := range_mono (by omega)
    have v := sum_le_sum_of_subset_of_nonneg z (fun k _ _ => (pow_pos hp (k+1)).le)
    exact mul_le_mul_of_nonneg_left (by linarith only [v]) hp.le
  have opt0 : opt 0=1 := div_self (hs 0).ne'
  have op i : 0<opt i := div_pos (hs i) (hs 0)
  have main (s : ℕ → ℝ) (pos : ∀ i∈I,0<s i) (one : s 0=1) :
      B^2≤C s*M s ∧ (C s*M s=B^2 ↔ ∀ i∈I,s i=opt i) := by
    have cp : 0<C s := sum_pos (fun i m => mul_pos (pow_pos hp i) (pos i m)) ⟨0,mem⟩
    let l := B/C s
    let g := fun i => p^i*(h i-l*s i)^2/s i
    have gn i (hi : i∈I) : 0≤g i :=
      div_nonneg (mul_nonneg (pow_pos hp i).le (sq_nonneg _)) (pos i hi).le
    have row i (hi : i∈I) : g i=p^i*(h i)^2/s i-(2*l)*(p^i*h i)+l^2*(p^i*s i) := by
      dsimp only [g]; field_simp [(pos i hi).ne']; ring
    have ex : C s*M s-B^2=C s*(∑ i∈I,g i) := by
      rw [sum_congr rfl row,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←moment]
      change _=C s*(M s-2*l*B+l^2*C s); dsimp only [l]; field_simp; ring
    refine ⟨sub_nonneg.mp (ex ▸ mul_nonneg cp.le (sum_nonneg gn)),⟨?_,?_⟩⟩
    · intro eq; rw [eq,sub_self] at ex
      have z := (sum_eq_zero_iff_of_nonneg gn).mp ((mul_eq_zero.mp ex.symm).resolve_left cp.ne')
      have atI i (hi : i∈I) : h i=l*s i := by
        have t := (div_eq_zero_iff.mp (z i hi)).resolve_right (pos i hi).ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((mul_eq_zero.mp t).resolve_left (pow_pos hp i).ne'))
      have at0 := atI 0 mem; rw [one,mul_one] at at0
      intro i hi; apply (eq_div_iff (hs 0).ne').mpr; rw [at0,atI i hi]; ring
    · intro eq; have first : C s=B/h 0 := by
        dsimp only [C,B]; rw [sum_div]; apply sum_congr rfl; intro i hi
        rw [eq i hi]; dsimp only [opt]; ring
      have l₀ : l=h 0 := by
        dsimp only [l]; apply (div_eq_iff cp.ne').mpr; rw [first]; field_simp [(hs 0).ne']
      have z : (∑ i∈I,g i)=0 := sum_eq_zero (fun i hi => by
        dsimp only [g]; rw [l₀,eq i hi]; dsimp only [opt]; field_simp [(hs 0).ne']; ring)
      rw [z,mul_zero] at ex; exact sub_eq_zero.mp ex
  exact ⟨mono,opt0,((main opt (fun i _ => op i) opt0).2.mpr (fun _ _ => rfl)),main⟩

end InformationTheory
