/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Robust preparation of a ternary law under selective retention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan measures statistical difference by the maximum event
discrepancy. This pre-retention design question for a prescribed target is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.TernaryRetentionPrecompensation
open Finset

/-- **Protection of a target event band against bounded selective retention.** The
proposal has three labels. For singleton $i$, $a$ is its retention weight and $b$
is the mean weight on its complement, arbitrary when $q_i=1$. All $a,b$ in $[1,R]$ can
occur by giving the complement constant weight, up to a common scaling. Controlling all singleton
discrepancies controls all events on a ternary alphabet: other nontrivial events
are complements of singletons.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan measures statistical distance using events. The robust
proposal test against independent bounded retention weights is defined here. -/
def safe (q L H : Fin 3 → ℝ) (R : ℝ) : Prop :=
  (∀ i,q i∈Set.Icc (0:ℝ) 1) ∧ (∑ i,q i)=1 ∧ ∀ i a b,a∈Set.Icc 1 R → b∈Set.Icc 1 R →
    q i*a/(q i*a+(1-q i)*b)∈Set.Icc (L i) (H i)

private theorem guards (x l h R : ℝ) (xx : x ∈ Set.Icc (0 : ℝ) 1)
    (lh : 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ h ∧ h ≤ 1)
    (one : 1 ≤ R) :
    (∀ a b : ℝ,a∈Set.Icc 1 R → b∈Set.Icc 1 R →
      x*a/(x*a+(1-x)*b)∈Set.Icc l h) ↔
      R*l/(1-l+R*l)≤x ∧ x≤h/(h+R*(1-h)) := by
  have pos (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : 0<x*a+(1-x)*b := by
    nlinarith only [mul_nonneg xx.1 (sub_nonneg.mpr ha),
      mul_nonneg (sub_nonneg.mpr xx.2) (sub_nonneg.mpr hb)]
  have pl : 0<1-l+R*l := by nlinarith only [mul_nonneg (sub_nonneg.mpr one) lh.1]
  have ph : 0<h+R*(1-h) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr lh.2.2.2)]
  rw [div_le_iff₀ pl,le_div_iff₀ ph]; constructor
  · intro good
    have lo := (le_div_iff₀ (pos 1 R le_rfl one)).mp ((good 1 R ⟨le_rfl,one⟩ ⟨one,le_rfl⟩).1)
    have hi := (div_le_iff₀ (pos R 1 one le_rfl)).mp ((good R 1 ⟨one,le_rfl⟩ ⟨le_rfl,one⟩).2)
    exact ⟨by linarith only [lo],by linarith only [hi]⟩
  · rintro ⟨lo,hi⟩ a b ha hb; constructor
    · apply (le_div_iff₀ (pos a b ha.1 hb.1)).mpr
      nlinarith only [lo,mul_nonneg (mul_nonneg lh.1 (sub_nonneg.mpr xx.2)) (sub_nonneg.mpr hb.2),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr lh.2.1) xx.1) (sub_nonneg.mpr ha.1)]
    · apply (div_le_iff₀ (pos a b ha.1 hb.1)).mpr
      nlinarith only [hi,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr lh.2.2.2) xx.1) (sub_nonneg.mpr ha.2),
        mul_nonneg (mul_nonneg lh.2.2.1 (sub_nonneg.mpr xx.2)) (sub_nonneg.mpr hb.1)]

/-- **Exact proposal feasibility for a fixed ternary target and retention range.**
Fix $R\ge1$ and supply desired lower and upper singleton bounds in $[0,1]$, for example a common
variation radius around a target with the endpoints clipped to $[0,1]$. Transform
the lower and upper bounds by the two displayed inverse odds tilts. A robust
proposal exists exactly when each transformed interval is nonempty and the sums
of its endpoints bracket one. In the example, the shifted proposal meets radius
$7/50$ about $(7/10,3/20,3/20)$ for all twofold tilts; the target itself does not.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines variation distance as the largest event
discrepancy. The feasibility test designs the input before retention for a prescribed target,
rather than bounding tilt loss from that input. -/
theorem feasible (L H : Fin 3 → ℝ) (R : ℝ) (one : 1 ≤ R)
    (band : ∀ i, 0 ≤ L i ∧ L i ≤ 1 ∧ 0 ≤ H i ∧ H i ≤ 1) :
    let l := fun i ↦ R*L i/(1-L i+R*L i); let h := fun i ↦ H i/(H i+R*(1-H i))
    ((∃ q,safe q L H R) ↔ (∀ i,l i≤h i) ∧ (∑ i,l i)≤1 ∧ 1≤∑ i,h i) ∧
      (let t : Fin 3 → ℝ := ![7/10,3/20,3/20]; let p : Fin 3 → ℝ := ![18/25,7/50,7/50]
       let low := fun i ↦ t i-7/50; let high := fun i ↦ t i+7/50
       safe p low high 2 ∧ ¬safe t low high 2) := by
  intro l h; constructor
  · constructor
    · rintro ⟨q,box,mass,robust⟩
      have bounds i := (guards (q i) (L i) (H i) R (box i) (band i) one).mp (robust i)
      exact ⟨fun i ↦ (bounds i).1.trans (bounds i).2,mass ▸ sum_le_sum (fun i _ ↦ (bounds i).1),
        mass ▸ sum_le_sum (fun i _ ↦ (bounds i).2)⟩
    · rintro ⟨room,lo,hi⟩
      have pos i : 0≤l i := by
        have v := (band i).1
        have z : 0<1-L i+R*L i := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr one) v]
        exact div_nonneg (mul_nonneg (zero_le_one.trans one) v) z.le
      have cap i : h i≤1 := by
        have v := (band i).2.2.2
        have z : 0<H i+R*(1-H i) := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr v)]
        apply (div_le_iff₀ z).mpr
        nlinarith only [mul_nonneg (zero_le_one.trans one) (sub_nonneg.mpr v)]
      rw [Fin.sum_univ_three] at lo hi
      let a := min (h 0) (1-l 1-l 2); let b := min (h 1) (1-a-l 2)
      let p : Fin 3 → ℝ := ![a,b,1-a-b]
      have good i : l i≤p i ∧ p i≤h i := by
        have u := room 0; have v := room 1; have w := room 2
        fin_cases i <;> dsimp [p,a,b] <;> grind
      have box i : p i∈Set.Icc (0:ℝ) 1 := ⟨(pos i).trans (good i).1,(good i).2.trans (cap i)⟩
      refine ⟨p,box,?_,fun i ↦ (guards _ _ _ _ (box i) (band i) one).mpr (good i)⟩
      rw [Fin.sum_univ_three]; dsimp [p]; ring
  · intro t p low high; have box i : p i∈Set.Icc (0:ℝ) 1 := by fin_cases i <;> norm_num [p]
    refine ⟨⟨box,by norm_num [Fin.sum_univ_three,p],?_⟩,?_⟩
    · intro i
      apply (guards _ _ _ _ (box i) (by fin_cases i <;> norm_num [low,high,t]) (by norm_num)).mpr
      fin_cases i <;> norm_num [p,low,high,t]
    · intro h; have z := (h.2.2 0 1 2 (by norm_num) (by norm_num)).1; norm_num [low,t] at z

end MathlibExt.InformationTheory.TernaryRetentionPrecompensation
