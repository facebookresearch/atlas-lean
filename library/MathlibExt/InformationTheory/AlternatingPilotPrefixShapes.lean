/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace InformationTheory

/-- **An alternating training sequence can keep switching the optimal four-letter code forever.**
One of four equally likely hidden sources gives its own letter relative weight $k>1$ and gives
every other letter weight one. Letters are drawn independently conditional on the source. Train
on an alternating sequence of two named letters. For the next letter use either a balanced full
binary prefix tree (all lengths two) or the tree with lengths one, two, three, three, assigning
the short words optimally. These exhaust the full binary shapes. After any number of complete
pairs and any number of extra copies of the first letter, those two named letters are optimal in
the two short positions, in that order. The skew tree is strictly better after $n$ complete
pairs exactly when $(k-3)k^n>2k$, and after one further first letter exactly when
$(k^2-2k-1)k^n>2k$. Eventually every complete pair favors the balanced tree strictly while every
odd prefix favors the skew tree strictly if and only if $1+\sqrt 2<k\le3$. At $k=3$ the even
prefixes never tie at any finite depth.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §10.3, (10.12), p. 209, minimizes mean prefix-code length.
Proved here: the sharp persistent tree-shape oscillation under alternating pilot evidence.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem alternating_pilot_prefix_shapes (k : ℝ) (hot : 1 < k) :
    let length:=fun (n : ℕ) (j : ℕ) (i l : Fin 4) =>
      let w:Fin 4 → ℝ:=![k^(n+j),k^n,1,1]; let T:=k^(n+j)+k^n+2
      let p:=fun i => (T+(k-1)*w i)/((k+3)*T)
      3-2*p i-p l
    let best:=fun n j => length n j 0 1
    (∀ n j,∀ i l : Fin 4,i≠l → best n j≤length n j i l) ∧
      (∀ n,best n 0<2 ↔ (k-3)*k^n>2*k) ∧ (∀ n,best n 1<2 ↔ (k^2-2*k-1)*k^n>2*k) ∧
      ((∃ N : ℕ,∀ n≥N,2<best n 0 ∧ best n 1<2) ↔ 1+Real.sqrt 2<k ∧ k≤3) := by
  intro len best; have kp : 0<k := zero_lt_one.trans hot
  let T:=fun n j : ℕ=>k^(n+j)+k^n+2
  have dp n j : 0<(k+3)*T n j := by dsimp [T]; positivity
  have gap n j : (2-best n j)*((k+3)*T n j)=((k-2)*k^j-1)*k^n-2*k := by
    dsimp [best,len,T]; field_simp; rw [pow_add]; ring
  have cmp n j : best n j<2 ↔ 2*k<((k-2)*k^j-1)*k^n := by
    rw [←sub_pos,←mul_pos_iff_of_pos_right (dp n j),gap]; constructor <;> intro h <;> linarith
  have gt n j : 2<best n j ↔ ((k-2)*k^j-1)*k^n<2*k := by
    have e:=gap n j; constructor <;> intro h
    · nlinarith only [e,mul_neg_of_neg_of_pos (sub_neg.mpr h) (dp n j)]
    · by_contra! bad; nlinarith only [e,h,mul_nonneg (sub_nonneg.mpr bad) (dp n j).le]
  have ev n := cmp n 0; simp only [pow_zero,mul_one] at ev
  have odd n := cmp n 1; simp only [pow_one] at odd
  have E : k-2-1=k-3 := by ring
  have O : (k-2)*k-1=k^2-2*k-1 := by ring
  have grows (z : ℝ) (zp : 0<z) : ∃ N : ℕ,∀ n≥N,2*k<z*k^n := by
    obtain ⟨N,h⟩:=pow_unbounded_of_one_lt (2*k/z) hot
    refine ⟨N,fun n hn=>?_⟩; have le:=pow_le_pow_right₀ hot.le hn
    exact (div_lt_iff₀ zp).mp (h.trans_le le) |> fun v=>by linarith only [v,mul_comm z (k^n)]
  have sqrt := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have pos:=Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have crit : 0<k^2-2*k-1 ↔ 1+Real.sqrt 2<k := by
    constructor <;> intro h <;> by_contra! rev
    · nlinarith only [h,sqrt,
        mul_self_le_mul_self (sub_nonneg.mpr hot.le) (by linarith : k-1≤Real.sqrt 2)]
    · nlinarith only [rev,sqrt,
        mul_pos (show 0<k-1-Real.sqrt 2 by linarith) (show 0<k-1+Real.sqrt 2 by linarith)]
  refine ⟨?_,fun n=>by rw [ev,E],fun n=>by rw [odd,O],?_⟩
  · intro n j i l ne; have h0 : (1:ℝ)≤k^n := one_le_pow₀ hot.le
    have h1 : k^n≤k^(n+j) := pow_le_pow_right₀ hot.le (by omega)
    have ord1:=mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hot.le)
    have ord2:=mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hot.le)
    dsimp [best,len]; fin_cases i <;> fin_cases l <;> simp at ne ⊢ <;> field_simp <;> linarith
  · constructor
    · rintro ⟨N,h⟩; have o:=(cmp N 1).mp (h N le_rfl).2; rw [pow_one,O] at o
      have z:=pos_of_mul_pos_left ((mul_pos (by norm_num : (0:ℝ)<2) kp).trans o) (pow_pos kp N).le
      refine ⟨crit.mp z,?_⟩; by_contra! bad; obtain ⟨m,hm⟩:=grows _ (sub_pos.mpr bad)
      have e:=(gt (max m N) 0).mp (h _ (le_max_right ..)).1; rw [pow_zero,mul_one,E] at e
      exact (not_lt.mpr e.le) (hm _ (le_max_left ..))
    · rintro ⟨lo,hi⟩; obtain ⟨N,h⟩:=grows _ (crit.mpr lo); refine ⟨N,?_⟩; intro n hn
      constructor
      · apply (gt n 0).mpr; rw [pow_zero,mul_one,E]
        exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (pow_pos kp n).le).trans_lt
          (by positivity)
      · apply (cmp n 1).mpr; rw [pow_one,O]; exact h n hn

end InformationTheory
