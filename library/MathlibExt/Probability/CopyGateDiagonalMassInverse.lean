/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Copy-gate inference after suppressing unequal pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan uses
independent finite observations and finite probability masses. The copy gate and its
agreement-only inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CopyGateDiagonalMassInverse
open Finset

/-- **Raw mass of an announced agreement.** Copy the first categorical draw with
the same chance $c$ conditional on each first label, otherwise draw independently from the
same law. Announce a label only when both
labels coincide. For a label of original mass $x$, the two branches give this total mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan considers
independent finite samples. The unmarked copy gate and its agreement report are defined here. -/
def agree (c x : ℝ) := c*x+(1-c)*x^2

/-- **Complete feasibility and uniqueness from agreement masses.** On a finite alphabet of
at least two labels, assume every label in the alphabet has strictly positive raw agreement
mass. A normalized positive source
and a copy probability in the closed unit interval exist exactly when the raw masses sum
to at most one and their square roots sum to at least one. When feasible the source and
the copy probability are both unique. In particular, the total rejection mass need not
be divided into separate ordered discordance cells to calibrate the gate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan studies
finite source probabilities and iid draws. This agreement-only feasibility and uniqueness theorem
is proved here. -/
theorem infer {I : Type*} [Fintype I] [Nontrivial I] (r : I → ℝ) (pos : ∀ i, 0 < r i) :
    let fit := fun (c : ℝ) (p : I → ℝ) ↦ c∈Set.Icc (0:ℝ) 1 ∧ (∑ i,p i)=1 ∧
      ∀ i,0 < p i ∧ agree c (p i)=r i
    ((∃ c p,fit c p) ↔ (∑ i,r i) ≤ 1 ∧ 1 ≤ ∑ i,Real.sqrt (r i)) ∧
      ∀ c d p q,fit c p → fit d q → c=d ∧ p=q := by
  classical
  intro fit
  have limit {c p} (h : fit c p) i : p i < 1 := by
    obtain ⟨j,ne⟩ := exists_ne i; have m := h.2.1
    let a := fun k ↦ if k=i then p i else 0
    have le k (_ : k∈(univ : Finset I)) : a k ≤ p k := by
      by_cases e : k=i <;> simp [a,e,(h.2.2 k).1.le]
    have lt := sum_lt_sum le ⟨j,mem_univ j,by simpa [a,ne] using (h.2.2 j).1⟩
    simpa [a,m] using lt
  have inc (c x y : ℝ) (hc : c∈Set.Icc (0:ℝ) 1) (px : 0 < x) (py : x < y) :
      agree c x < agree c y := by
    have factor : agree c y-agree c x=(y-x)*(c+(1-c)*(x+y)) := by dsimp [agree]; ring
    apply sub_pos.mp; rw [factor]; apply mul_pos (sub_pos.mpr py)
    rcases hc.1.eq_or_lt with z|z
    · rw [← z]; nlinarith
    · exact add_pos_of_pos_of_nonneg z (mul_nonneg (sub_nonneg.mpr hc.2) (by linarith))
  have gate (c d x : ℝ) (px : 0 < x) (lt : x < 1) (cd : c < d) : agree c x < agree d x := by
    dsimp [agree]; nlinarith only [mul_pos (sub_pos.mpr cd) (mul_pos px (sub_pos.mpr lt))]
  have no {c d p q} (hp : fit c p) (hq : fit d q) (cd : c < d) : False := by
    have lt i : q i < p i := by
      by_contra! le; have a := gate c d (p i) (hp.2.2 i).1 (limit hp i) cd
      rcases le.eq_or_lt with e|e
      · have b := (hq.2.2 i).2; rw [← e] at b
        linarith only [a,(hp.2.2 i).2,b]
      · have b := inc d _ _ hq.1 (hp.2.2 i).1 e; linarith only [a,b,(hp.2.2 i).2,(hq.2.2 i).2]
    have h := sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ lt i); linarith only [h,hq.2.1,hp.2.1]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨c,p,h⟩; have bound i : r i ≤ p i ∧ p i ≤ Real.sqrt (r i) := by
      have z := (h.2.2 i).2; dsimp [agree] at z
      have k := mul_nonneg (h.2.2 i).1.le (sub_nonneg.mpr (limit h i).le)
      refine ⟨by nlinarith only [z,mul_nonneg (sub_nonneg.mpr h.1.2) k],?_⟩
      exact (Real.le_sqrt (h.2.2 i).1.le (pos i).le).mpr (by nlinarith only [z,mul_nonneg h.1.1 k])
    rw [← h.2.1]; exact ⟨sum_le_sum (fun i _ ↦ (bound i).1),sum_le_sum (fun i _ ↦ (bound i).2)⟩
  · rintro ⟨small,large⟩
    let D := fun c i ↦ c^2+4*(1-c)*r i
    let p := fun c i ↦ 2*r i/(c+Real.sqrt (D c i))
    have dp c (hc : c∈Set.Icc (0:ℝ) 1) i : 0 < D c i := by
      dsimp [D]; rcases hc.2.lt_or_eq with l|e
      · have h := sub_pos.mpr l; have z := pos i; positivity
      · rw [e]; norm_num
    have den c (hc : c∈Set.Icc (0:ℝ) 1) i : 0 < c+Real.sqrt (D c i) :=
      add_pos_of_nonneg_of_pos hc.1 (Real.sqrt_pos_of_pos (dp _ hc i))
    have positive c hc i : 0 < p c i := div_pos (mul_pos (by norm_num) (pos i)) (den c hc i)
    have solves c (hc : c∈Set.Icc (0:ℝ) 1) i : agree c (p c i)=r i := by
      dsimp [p,agree]; field_simp [(den c hc i).ne']; have eq := Real.sq_sqrt (dp c hc i).le
      dsimp [D] at eq; linear_combination -r i*eq
    let F := fun c ↦ ∑ i,p c i
    have cont : ContinuousOn F (Set.Icc 0 1) := by
      apply continuousOn_finsetSum; intro i _
      apply ContinuousOn.div continuousOn_const _ (fun c hc ↦ (den c hc i).ne')
      dsimp [D]; fun_prop
    have at1 : F 1=∑ i,r i := by dsimp [F,p,D]; simp; ring_nf
    have at0 : F 0=∑ i,Real.sqrt (r i) := by
      apply sum_congr rfl; intro i _; have e := solves 0 (show 0∈Set.Icc (0:ℝ) 1 by norm_num) i
      dsimp [agree] at e; have hi := positive 0 (show 0∈Set.Icc (0:ℝ) 1 by norm_num) i
      have sq : p 0 i^2=r i := by linarith only [e]
      rw [← sq,Real.sqrt_sq_eq_abs,abs_of_pos hi]
    obtain ⟨c,hc,m⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) cont
      (show (1:ℝ)∈Set.Icc (F 1) (F 0) by simpa [at1,at0] using And.intro small large)
    exact ⟨c,p c,hc,m,fun i ↦ ⟨positive _ hc i,solves _ hc i⟩⟩
  · intro c d p q hp hq; rcases lt_trichotomy c d with lt|eq|gt
    · exact (no hp hq lt).elim
    · subst d; refine ⟨rfl,?_⟩; funext i
      rcases lt_trichotomy (p i) (q i) with l|e|l
      · have := inc c _ _ hp.1 (hp.2.2 i).1 l; linarith only [this,(hp.2.2 i).2,(hq.2.2 i).2]
      · exact e
      · have := inc c _ _ hp.1 (hq.2.2 i).1 l; linarith only [this,(hp.2.2 i).2,(hq.2.2 i).2]
    · exact (no hq hp gt).elim

end MathlibExt.Probability.CopyGateDiagonalMassInverse
