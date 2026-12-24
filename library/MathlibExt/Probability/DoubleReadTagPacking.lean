/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Packing distinguishable levels of a repeated binary tag

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical
distance and relates it to the half-norm. The optimization over a common binary tag calibration is
local.
-/

@[expose] public section

namespace MathlibExt.Probability.DoubleReadTagPacking

/-- **Variation distance between two independent reads of two binary tag levels.**
At level $p$ the two reads are independent Bernoulli trials of rate $p$. Add the
absolute differences of the four ordered outcome probabilities at levels $p,q$ and
divide by two. For probabilities in the unit interval this is their statistical distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan gives the
half-norm formula for statistical distance. The binary two-read law is defined here. -/
noncomputable def distance (p q : ℝ) :=
  (|(1-p)^2-(1-q)^2| + 2*|p*(1-p)-q*(1-q)| + |p^2-q^2|)/2

private def gap (p q : ℝ) := max (q^2-p^2) ((1-p)^2-(1-q)^2)

private theorem ordered {p q : ℝ} (p0 : 0 ≤ p) (le : p ≤ q) (q1 : q ≤ 1) :
    distance p q = gap p q := by
  unfold distance gap
  have g₁ : 0 ≤ (1-p)^2-(1-q)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ 2-p-q by linarith)
    nlinarith only [h]
  have g₂ : p^2-q^2 ≤ 0 := by
    have h := mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ q+p by linarith)
    nlinarith only [h]
  rw [abs_of_nonneg g₁, abs_of_nonpos g₂]
  rcases le_total (p*(1-p)) (q*(1-q)) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (by linarith)]; ring

private theorem right {p q : ℝ} (u : 0 ≤ p) (h : p < q) (v : q ≤ 1) (a : ℝ) :
    gap a p < gap a q := by
  apply max_lt_max
  · nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < q+p)]
  · nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < 2-p-q)]

private theorem reflect (p q : ℝ) : gap (1-q) (1-p) = gap p q := by
  unfold gap; rw [sub_sub_cancel,sub_sub_cancel,max_comm]

private theorem left {p q : ℝ} (u : 0 ≤ p) (h : p < q) (v : q ≤ 1) (a : ℝ) :
    gap q a < gap p a := by
  rw [← reflect q a,← reflect p a]; apply right <;> linarith

private theorem fits {N : ℕ} {s : ℝ} (a x : ℕ → ℝ) (az : a 0 = 0) (atop : a N = 1)
    (ab : ∀ i ≤ N, a i ∈ Set.Icc 0 1) (xb : ∀ i ≤ N, x i ∈ Set.Icc 0 1)
    (e : ∀ i < N, gap (a i) (a (i + 1)) = s) (h : ∀ i < N, s ≤ gap (x i) (x (i + 1))) :
    ∀ i ≤ N, x i = a i := by
  have fw (i : ℕ) (hi : i ≤ N) : a i ≤ x i := by
    induction i with
    | zero => rw [az]; exact (xb 0 hi).1
    | succ i ih =>
      have m := ih (by omega); by_contra! small
      have r := right (xb _ hi).1 small (ab _ hi).2 (x i)
      have l : gap (x i) (a (i+1)) ≤ gap (a i) (a (i+1)) := by
        rcases m.eq_or_lt with eq | lt
        · rw [eq]
        · exact (left (ab _ (by omega)).1 lt (xb _ (by omega)).2 _).le
      linarith only [r,l,h i (by omega),e i (by omega)]
  have bw (j : ℕ) (hj : j ≤ N) : x (N-j) ≤ a (N-j) := by
    induction j with
    | zero => rw [Nat.sub_zero,atop]; exact (xb _ le_rfl).2
    | succ j ih =>
      let i := N-(j+1); have ii : i<N := by dsimp [i]; omega
      have id : N-j = i+1 := by dsimp [i]; omega
      have next := ih (by omega); rw [id] at next
      change x i ≤ a i; by_contra! lt
      have l := left (ab i ii.le).1 lt (xb i ii.le).2 (x (i+1))
      have r : gap (a i) (x (i+1)) ≤ gap (a i) (a (i+1)) := by
        rcases next.eq_or_lt with eq | strict
        · rw [eq]
        · exact (right (xb _ (by omega)).1 strict (ab _ (by omega)).2 _).le
      linarith only [l,r,h i ii,e i ii]
  intro i hi; have rev := bw (N-i) (by omega); rw [show N-(N-i)=i by omega] at rev
  exact le_antisymm rev (fw i hi)

/-- **The best even roster has a single gap across one half.**
For $m≥1$ choose $2m+2$ ordered probabilities in $[0,1]$, allowing repeated levels.
Write $s=\sqrt{(2m+1)^2+3}-(2m+1)$. The unique roster with every adjacent two-read
variation distance at least $s$ has the first $m+1$ levels $1-\sqrt{1-is}$ for
$i=0,\ldots,m$; its other half is their reversed complement. All its adjacent distances
equal $s>0$, so the spacing is sharp. Values outside the displayed ranks are immaterial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan
characterizes statistical distance. This optimal two-read packing and the central spacing are
proved here. -/
theorem packing (m : ℕ) (hm : 1 ≤ m) :
    let N := 2*m+1
    let s := Real.sqrt ((2*(m:ℝ)+1)^2+3) - (2*m+1)
    let l := fun i : ℕ ↦ 1 - Real.sqrt (1-(i:ℝ)*s)
    let a := fun i ↦ if i ≤ m then l i else 1-l (N-i)
    0 < s ∧ (∀ i ≤ N, a i ∈ Set.Icc 0 1) ∧
      (∀ i<N, a i ≤ a (i+1) ∧ distance (a i) (a (i+1)) = s) ∧
      ∀ x : ℕ → ℝ, (∀ i ≤ N, x i ∈ Set.Icc 0 1) → (∀ i<N,x i ≤ x (i+1)) →
        ((∀ i<N,s ≤ distance (x i) (x (i+1))) ↔ ∀ i ≤ N,x i = a i) := by
  dsimp only
  let N := 2*m+1; let c := 2*(m:ℝ)+1; let s := Real.sqrt (c^2+3)-c
  let l := fun i : ℕ ↦ 1-Real.sqrt (1-(i:ℝ)*s)
  let a := fun i ↦ if i ≤ m then l i else 1-l (N-i)
  have cp : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg m (α := ℝ)]
  have sq := Real.sq_sqrt (by positivity : 0 ≤ c^2+3)
  have pos : 0 < s := by
    dsimp [s]; have := Real.sqrt_nonneg (c^2+3)
    by_contra! z; nlinarith [mul_nonneg (by linarith : 0 ≤ c-Real.sqrt (c^2+3))
      (by linarith : 0 ≤ c+Real.sqrt (c^2+3))]
  have poly : s^2+2*c*s=3 := by dsimp [s]; nlinarith only [sq]
  have small : s < 1 := by
    have big : 3 ≤ c := by dsimp [c]; exact_mod_cast (by omega : 3 ≤ 2*m+1)
    nlinarith [mul_nonneg (sub_nonneg.mpr big) pos.le, sq_nonneg s]
  have cap : 1-(m:ℝ)*s=((1+s)/2)^2 := by dsimp [c] at poly; nlinarith only [poly]
  have mid : l m = (1-s)/2 := by dsimp [l]; rw [cap,Real.sqrt_sq (by linarith)]; ring
  have lz : l 0 = 0 := by simp [l]
  have inc {i j : ℕ} (ij : i ≤ j) : l i ≤ l j := by
    dsimp [l]; apply sub_le_sub_left; apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast ij) pos.le) _
  have lb (i : ℕ) (hi : i ≤ m) : l i ∈ Set.Icc (0:ℝ) (1/2) := by
    have low := inc (Nat.zero_le i); rw [lz] at low; have high := inc hi; rw [mid] at high
    exact ⟨low,by linarith⟩
  have aB (i : ℕ) (hi : i ≤ N) : a i ∈ Set.Icc 0 1 := by
    by_cases h : i ≤ m
    · rw [show a i=l i from ite_eq_left h]; have v := lb i h; exact ⟨v.1,by linarith [v.2]⟩
    · have t : N-i ≤ m := by dsimp [N]; omega
      rw [show a i=1-l (N-i) from ite_eq_right h]
      have v := lb _ t
      constructor <;> linarith [v.1,v.2]
  have lval (i : ℕ) (hi : i ≤ m) : (1-l i)^2 = 1-(i:ℝ)*s := by
    have cmp : (i:ℝ)*s ≤ (m:ℝ)*s := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) pos.le
    dsimp [l]; rw [sub_sub_cancel,Real.sq_sqrt (by nlinarith [sq_nonneg ((1+s)/2)])]
  have before (i : ℕ) (hi : i<m) : gap (l i) (l (i+1)) = s := by
    have v := lb i hi.le; have w := lb (i+1) hi; have le := inc (Nat.le_succ i)
    have hsum : 0 ≤ 1-l i-l (i+1) := by linarith [v.2,w.2]
    have prod := mul_nonneg (sub_nonneg.mpr le) hsum
    unfold gap; rw [max_eq_right (by nlinarith only [prod])]
    rw [lval i hi.le,lval (i+1) hi,Nat.cast_add_one]; ring
  have stepA (i : ℕ) (hi : i<N) : a i ≤ a (i+1) ∧ gap (a i) (a (i+1)) = s := by
    rcases lt_trichotomy i m with h | rfl | h
    · simp only [a,ite_eq_left h.le,ite_eq_left (show i+1 ≤ m by omega)]
      exact ⟨inc (Nat.le_succ i), before i h⟩
    · have a0 : a i=l i := ite_eq_left le_rfl
      have a1 : a (i+1)=1-l i := by
        dsimp [a,N]
        rw [ite_eq_right (by omega),show 2*i+1-(i+1)=i by omega]
      rw [a0,a1,mid]; unfold gap; constructor
      · linarith
      · apply le_antisymm
        · apply max_le <;> nlinarith
        · exact (show s ≤ (1-(1-s)/2)^2 - ((1-s)/2)^2 by nlinarith).trans (le_max_left _ _)
    · let j := N-(i+1); have js : N-i = j+1 := by dsimp [j]; omega
      have jm : j<m := by dsimp [j,N]; dsimp [N] at hi; omega
      simp only [a,ite_eq_right (not_le_of_gt h),ite_eq_right (show ¬ i+1 ≤ m by omega),js]
      change 1-l (j+1) ≤ 1-l j ∧ gap (1-l (j+1)) (1-l j) = s
      rw [reflect]; exact ⟨sub_le_sub_left (inc (Nat.le_succ j)) _,before j jm⟩
  have stepD (i) (hi : i<N) : distance (a i) (a (i+1)) = s := by
    rw [ordered (aB _ hi.le).1 (stepA _ hi).1 (aB _ (by omega)).2,(stepA _ hi).2]
  refine ⟨pos,aB,fun i hi ↦ ⟨(stepA i hi).1,stepD i hi⟩,?_⟩
  intro x xb xo; constructor
  · intro good; apply fits a x (by dsimp [a]; simpa using lz) (by
      dsimp [a]; rw [ite_eq_right (by dsimp [N]; omega),Nat.sub_self,lz]; ring) aB xb
      (fun i hi ↦ (stepA i hi).2)
    intro i hi; rw [← ordered (xb _ hi.le).1 (xo i hi) (xb _ (by omega)).2]; exact good i hi
  · intro eq i hi; rw [eq i hi.le,eq (i+1) (by omega),stepD i hi]

end MathlibExt.Probability.DoubleReadTagPacking
