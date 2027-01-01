/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Unsigned forced-versus-forbidden quota probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2, p. 169. Vadhan compares laws using event tests. Here tests have fixed
cardinality, and only changes when a label is forced or forbidden are observed.
-/

@[expose] public section
namespace MathlibExt.Probability.UnsignedQuotaHingeRuler

/-- **Ratio of unsigned forced-versus-forbidden label contrasts at adjacent quotas.**
Center the strictly ordered scores at the pivot between the quotas and take
the upper adjacent gap as unit. Write $t>0$ for the lower gap in these units.
Above the pivot the two contrast magnitudes are $z,z+t$; below it they are
$1-z,-z$. At the pivot they are $1,t$. A positive label-specific multiplier
shared by its two measurements cancels. These formulas concern the best sum
of exactly the quota size, not the sum of all scores after removing a label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2, p. 169. Vadhan measures distinguishability with event tests. This readout
instead compares two constrained event-score sums at adjacent cardinalities. -/
noncomputable def ratio (t z : ℝ) := if z=0 then t else if 0<z then 1+t/z else z/(z-1)

private theorem low (t z : ℝ) (neg : z < 0) : ratio t z < 1 := by
  simp only [ratio,ite_eq_right neg.ne,ite_eq_right (not_lt.mpr neg.le)]
  apply (div_lt_iff_of_neg (by linarith : z-1<0)).mpr; linarith

private theorem high (t z : ℝ) (pt : 0 < t) (p : 0 < z) : 1 < ratio t z := by
  simp [ratio,p,p.ne',div_pos pt p]

private theorem distinguish (t z Z : ℝ) (pt : 0 < t) (nz : z ≠ 0) (nZ : Z ≠ 0)
    (eq : ratio t z = ratio t Z) : z=Z := by
  rcases lt_or_gt_of_ne nz with l|l <;> rcases lt_or_gt_of_ne nZ with h|h
  · simp only [ratio,ite_eq_right nz,ite_eq_right nZ,ite_eq_right (not_lt.mpr
      l.le),ite_eq_right (not_lt.mpr h.le)] at eq
    field_simp [show z-1≠0 by linarith,show Z-1≠0 by linarith] at eq; linear_combination -eq
  · linarith only [eq,low t z l,high t Z pt h]
  · linarith only [eq,high t z pt l,low t Z h]
  · simp only [ratio,ite_eq_right nz,ite_eq_right nZ,ite_eq_left l,ite_eq_left h,add_right_inj]
      at eq
    field_simp [nz,nZ] at eq; exact eq.symm

/-- **The upper extreme calibrates the ruler; at most two labeled profiles remain.**
Both normalized score rows are injective over the same labels, with positive
lower gap sizes. Each has a named zero pivot and a named label at one. Every
other score is at least one or at most minus that row's lower gap. Equal ratio
reports identify the gap ratio. The scores then agree except for exchanging
the two proposed pivots; their observed ratios must coincide. Besides the
reference pivot, at most one label can have its ratio. The four-label case
below gives two different profiles with identical reports. The algebra also
allows the lower gap to be a bound when no label lies at its lower endpoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2, p. 169. Vadhan compares test scores over events. This inverse uses unsigned
changes under forced inclusion and exclusion, not the original signed scores. -/
theorem identify {I : Type*} [DecidableEq I] (o O a A : I) (x X : I → ℝ) (t T : ℝ)
    (pos : 0 < t ∧ 0 < T) (inj : Function.Injective x ∧ Function.Injective X)
    (anchors : x o = 0 ∧ X O = 0 ∧ x a = 1 ∧ X A = 1)
    (regions : ∀ i, (x i ≤ -t ∨ x i = 0 ∨ 1 ≤ x i) ∧ (X i ≤ -T ∨ X i = 0 ∨ 1 ≤ X i)) :
    ((∀ i,ratio t (x i)=ratio T (X i)) ↔ t=T ∧ ratio t (x O)=t ∧
      ∀ i,X i=x (Equiv.swap o O i)) ∧
    (∀ i j,i≠o → j≠o → ratio t (x i)=t → ratio t (x j)=t → i=j) ∧
    (let f : Fin 4 → ℝ := ![2,1,0,-2]; let g : Fin 4 → ℝ := ![0,1,2,-2]
     f≠g ∧ ∀ i,ratio 2 (f i)=ratio 2 (g i)) := by
  have cap (t z : ℝ) (pt : 0<t) (reg : z≤ -t ∨ z=0 ∨ 1≤z) : ratio t z≤1+t := by
    rcases reg with h|h|h
    · have e := low t z (by linarith only [pt,h]); linarith
    · simp [ratio,h]
    · have pz : 0<z := by linarith
      simp only [ratio,ite_eq_right pz.ne',ite_eq_left pz]
      have m := mul_nonneg pt.le (sub_nonneg.mpr h)
      have e : t / z ≤ t := (div_le_iff₀ pz).mpr (by nlinarith only [m])
      linarith only [e]
  have neq i (n : i≠o) : x i≠0 := fun e ↦ n (inj.1 (e.trans anchors.1.symm))
  have Neq i (n : i≠O) : X i≠0 := fun e ↦ n (inj.2 (e.trans anchors.2.1.symm))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro eq
    have h := cap T (X a) pos.2 (regions a).2; rw [←eq,anchors.2.2.1] at h
    have k := cap t (x A) pos.1 (regions A).1; rw [eq,anchors.2.2.2] at k
    have atOne (z : ℝ) : ratio z 1 = 1 + z := by simp [ratio]
    rw [atOne] at h k
    have same : t = T := by linarith only [h,k]
    subst T; have atO : ratio t (x O)=t := by rw [eq,anchors.2.1]; simp [ratio]
    refine ⟨rfl,atO,?_⟩; intro i; by_cases h : i=O
    · subst i; simp [anchors.2.1,anchors.1]
    by_cases j : i=o
    · subst i
      rw [Equiv.swap_apply_left]
      apply distinguish t _ _ pos.1 (Neq _ h) (neq _ (Ne.symm h))
      rw [←eq,anchors.1,atO]; simp [ratio]
    · rw [Equiv.swap_apply_of_ne_of_ne j h]
      exact (distinguish _ _ _ pos.1 (neq i j) (Neq i h) (eq i)).symm
  · rintro ⟨rfl,atO,e⟩ i
    rw [e]
    by_cases l : i=o <;> by_cases r : i=O <;> simp_all [Equiv.swap_apply_def,ratio]
  · intro i j hi hj l r
    exact inj.1 (distinguish _ _ _ pos.1 (neq i hi) (neq j hj) (l.trans r.symm))
  · intro f g; refine ⟨?_,?_⟩
    · intro e; have h := congrFun e 0; norm_num [f,g] at h
    · intro i; fin_cases i <;> norm_num [f,g,ratio]

end MathlibExt.Probability.UnsignedQuotaHingeRuler
