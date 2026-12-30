/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# When a changing one-bit table loses its initial preference

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10, membership data structures and one-bit probes, pp. 126–127. Vadhan asks about
one-bit probes in a membership data structure. The sequence of changing lookup workloads, rewrite
penalties and sharp memory threshold are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OneBitRewriteMemoryThreshold

/-- **Ending costs for a one-bit lookup history.** Start from two initial cost
penalties and add each workload's loss for the chosen bit. Keeping the previous bit is free;
changing it costs $c$. The pair records the least cost at each possible ending bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10, membership data structures and one-bit probes, pp. 126–127. Vadhan asks about
lookup using one probed bit. This evolving storage and rewrite-cost recurrence is defined here.
-/
noncomputable def costs (c : ℝ) (a b : ℕ → ℝ) (x y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x,y)
  | n+1 => let p := costs c a b x y n
           (a n+min p.1 (p.2+c),b n+min p.2 (p.1+c))

private theorem clipStep (c l h s : ℝ) (nn : 0 ≤ c) (span : h - l ≤ 2 * c) (lh : l ≤ h) :
    let clip := fun v ↦ max (-c) (min c v); let L := clip (-c+s-l); let H := clip (c+s-h)
    let m := min l s; let M := max h s
    (M-m ≤ 2*c → L= -c+s-m ∧ H=c+s-M) ∧ (2*c ≤ M-m → L=H) := by
  intro clip L H m M
  dsimp [L,H,clip,m,M]; rcases le_total s l with low|low
  · rw [min_eq_right low,max_eq_left (low.trans lh)]
    rw [min_eq_right (by linarith : -c+s-l ≤ c),max_eq_left (by linarith : -c+s-l≤ -c),
      min_eq_right (by linarith : c+s-h ≤ c)]
    constructor
    · intro v; rw [max_eq_right (by linarith)]; constructor <;> ring
    · intro v; rw [max_eq_left (by linarith)]
  · rcases le_total h s with high|high
    · rw [min_eq_left low,max_eq_right high]
      rw [min_eq_left (by linarith : c ≤ c+s-h),max_eq_right (by linarith : -c ≤ c)]
      constructor
      · intro v; rw [min_eq_right (by linarith),max_eq_right (by linarith)]; constructor <;> ring
      · intro v; rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    · rw [min_eq_left low,max_eq_left high,min_eq_right (by linarith : -c+s-l ≤ c),
        min_eq_right (by linarith : c+s-h ≤ c),max_eq_right (by linarith : -c≤ -c+s-l),
        max_eq_right (by linarith : -c ≤ c+s-h)]
      constructor; · intros; exact ⟨rfl,rfl⟩
      intro v; linarith

/-- **Exact loss of initial preference in a changing bit table.** At each time let
$a,b$ be the losses for storing zero and one and charge $c≥0$ for a rewrite. The projected
ending preference is the difference of ending costs clipped to $[-c,c]$, the part that can
affect another step. Among all initial cost pairs its spread after $n$ steps equals the
positive part of $2c$ minus the range of cumulative differences $b-a$ over prefixes through
$n$, including the empty prefix. Both extremes are attained. All starting preferences agree
exactly when the prefix range reaches twice the price, not merely when the final cumulative
difference has a prescribed sign.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10, membership data structures and one-bit probes, pp. 126–127. Vadhan studies
membership using one bit probe. Dynamic workload losses and the sharp rewrite-memory threshold
are proved here. -/
theorem memory (c : ℝ) (nn : 0 ≤ c) (a b : ℕ → ℝ) :
    let clip := fun x : ℝ ↦ max (-c) (min c x)
    let pref := fun x y n ↦ clip ((costs c a b x y n).2-(costs c a b x y n).1)
    let S : ℕ → ℝ := Nat.rec 0 (fun i z ↦ z+(b i-a i))
    let low : ℕ → ℝ := Nat.rec 0 (fun i z ↦ min z (S (i+1)))
    let high : ℕ → ℝ := Nat.rec 0 (fun i z ↦ max z (S (i+1)))
    ∀ n,(∀ x y,pref 0 (-c) n ≤ pref x y n ∧ pref x y n ≤ pref 0 c n) ∧
      pref 0 c n-pref 0 (-c) n=max 0 (2*c-(high n-low n)) ∧
      ((∀ x y,pref x y n=pref 0 c n) ↔ 2*c ≤ high n-low n) := by
  intro clip pref S low high
  have bound z : -c ≤ clip z ∧ clip z ≤ c := ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have bot : clip (-c)= -c := by simp [clip,show -c ≤ c by linarith]
  have top : clip c=c := by simp [clip,show -c ≤ c by linarith]
  have mono : Monotone clip := fun x y h ↦ max_le_max_left _ (min_le_min_left _ h)
  have next x y n : pref x y (n+1)=clip (pref x y n+(b n-a n)) := by
    let p := costs c a b x y n
    suffices e : min p.2 (p.1+c)-min p.1 (p.2+c)=clip (p.2-p.1) by
      apply congrArg clip; change (b n+min p.2 (p.1+c))-(a n+min p.1 (p.2+c))=
        clip (p.2-p.1)+(b n-a n)
      rw [← e]; ring
    dsimp only [clip]; simp only [min_def,max_def]; split_ifs <;> linarith
  have range n : low n ≤ S n ∧ S n ≤ high n := by cases n with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ j => exact ⟨min_le_right ..,le_max_right ..⟩
  have ends n : (high n-low n ≤ 2*c → pref 0 (-c) n= -c+S n-low n ∧ pref 0 c n=c+S n-high n) ∧
      (2*c ≤ high n-low n → pref 0 (-c) n=pref 0 c n) := by
    induction n with
    | zero =>
      change (_ → clip (-c-0)= -c+0-0 ∧ clip (c-0)=c+0-0) ∧ (2*c ≤ 0-0 → clip (-c-0)=clip (c-0))
      simp only [sub_zero,add_zero,bot,top]; constructor
      · simp
      · intro h; linarith
    | succ n ih =>
      have l : low (n+1) ≤ low n := min_le_left ..; have h : high n ≤ high (n+1) := le_max_left ..
      by_cases small : high n-low n ≤ 2*c
      · obtain ⟨z,o⟩ := ih.1 small; rw [next,next,z,o]
        have H := clipStep c (low n) (high n) (S (n+1)) nn small ((range n).1.trans (range n).2)
        have d : S (n+1)=S n+(b n-a n) := rfl
        rw [show -c+S n-low n+(b n-a n)= -c+S (n+1)-low n by rw [d]; ring,
          show c+S n-high n+(b n-a n)=c+S (n+1)-high n by rw [d]; ring]; exact H
      · have old := ih.2 (by linarith); constructor
        · intro sm; linarith only [sm,small,l,h]
        · intro _; rw [next,next,old]
  intro n; have cover n x y : pref 0 (-c) n ≤ pref x y n ∧ pref x y n ≤ pref 0 c n := by
    induction n with
    | zero =>
      change clip (-c-0) ≤ clip (y-x) ∧ clip (y-x) ≤ clip (c-0)
      simpa only [sub_zero,bot,top] using bound (y-x)
    | succ n ih =>
      simp only [next]; exact ⟨mono (by linarith only [ih.1]),mono (by linarith only [ih.2])⟩
  have width : pref 0 c n-pref 0 (-c) n=max 0 (2*c-(high n-low n)) := by
    rcases le_total (high n-low n) (2*c) with sm|big
    · obtain ⟨x,y⟩ := (ends n).1 sm; rw [x,y,max_eq_right (by linarith)]; ring
    · rw [(ends n).2 big,sub_self,max_eq_left (by linarith)]
  refine ⟨cover n,width,?_⟩; constructor
  · intro all; have z := all 0 (-c); rw [z,sub_self] at width
    have h := le_max_right 0 (2*c-(high n-low n)); linarith
  · intro big x y; exact le_antisymm (cover _ _ _).2 (((ends n).2 big) ▸ (cover n x y).1)

end MathlibExt.Combinatorics.OneBitRewriteMemoryThreshold
