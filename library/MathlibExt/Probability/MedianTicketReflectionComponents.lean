/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Anonymous ordering from three-draw median tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan combines independent repetitions by a majority
decision. At an ordered cutoff this is the median-of-three comparison used to assign named tickets
here.
-/

@[expose] public section
namespace MathlibExt.Probability.MedianTicketReflectionComponents

/-- **Triple-median tickets assigned to an interval in an integer rank table.**
Uniform ranks are drawn independently three times from $0$ through $n-1$.
An atom of size $w$ occupies the half-open interval beginning at $a$.
The number of ordered triples with median in this interval is the change
in $3nz^2-2z^3$ across it. Dividing by $n^3$ gives the probability when
$n>0$. The integer expression is also defined outside these ranges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan combines independent repetitions by majority.
Applying majority to the three threshold indicators gives the cumulative median count used here.
-/
def tickets (n w a : ℤ) : ℤ :=
  (3*n*(a+w)^2-2*(a+w)^3)-(3*n*a^2-2*a^3)

private theorem fiber (n w a b : ℤ) (pw : 0 < w) : tickets n w a = tickets n w b ↔ b = a ∨ b =
    n - a - w := by
  constructor
  · intro h; have e : 6*w*((a-b)*(n-a-b-w))=0 := by unfold tickets at h; linear_combination h
    rcases mul_eq_zero.mp (mul_left_cancel₀ (by omega : 6*w≠0) (e.trans (mul_zero _).symm)) with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (rfl|rfl) <;> unfold tickets <;> ring

/-- **All valid alternatives reflect labels coherently across mirrored rank overlaps.**
Fix positive integer rank count and positive integer atom sizes. Each original
interval lies inside the table and a supplied owner function agrees with its
membership at every in-range integer, giving a partition. A competing set of
integer left endpoints with the same named sizes gives the same median tickets
and covers each rank exactly once if and only if it is obtained by reflecting
selected original intervals. The selection must agree for the original owners
of every two mirror ranks. Thus connected chains of those pairs must move
together. A centered interval may describe the same placement either way.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan uses independent repetitions of a decision.
The result concerns the additional compatibility needed to invert named three-draw median
frequencies on one ordered table. -/
theorem alternatives {I : Type*} (n : ℤ) (posN : 0 < n) (w a b : I → ℤ) (own : ℤ → I)
    (sizes : ∀ i, 0 < w i) (inside : ∀ i, 0 ≤ a i ∧ a i + w i ≤ n)
    (table : ∀ x, 0 ≤ x → x < n → ∀ i, (a i ≤ x ∧ x < a i + w i) ↔ own x = i) :
    let good := fun (b : I → ℤ) ↦ ∀ x,0≤x → x<n → ∃! i,b i≤x ∧ x<b i+w i
    ((∀ i,tickets n (w i) (a i)=tickets n (w i) (b i)) ∧ good b ∧ 0<n ∧
      ∀ i,0≤b i ∧ b i+w i≤n) ↔
      ∃ flip : I → Bool,(∀ i,b i=if flip i then n-a i-w i else a i) ∧
        ∀ x,0≤x → x<n → flip (own x)=flip (own (n-1-x)) := by
  classical
  intro good
  have rule (f : I → Bool) (h : ∀ i,b i=if f i then n-a i-w i else a i) (x : ℤ) (lo : 0≤x) (hi
      : x<n) (i : I) :
      (b i≤x ∧ x<b i+w i) ↔ if f i then own (n-1-x)=i else own x=i := by
    rw [h]; cases e : f i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact table x lo hi i
    · rw [←table (n-1-x) (by omega) (by omega) i]; omega
  have cover (f : I → Bool) (h : ∀ i,b i=if f i then n-a i-w i else a i) :
      good b ↔ ∀ x,0≤x → x<n → f (own x)=f (own (n-1-x)) := by
    constructor
    · intro valid x lo hi; obtain ⟨j,hj,unique⟩ := valid x lo hi; have mem := rule f h x lo hi
      cases l : f (own x) <;> cases r : f (own (n-1-x))
      · rfl
      · have a := unique (own x) ((mem (own x)).mpr (by simp [l]))
        have b := unique (own (n-1-x)) ((mem (own (n-1-x))).mpr (by simp [r]))
        have e := a.trans b.symm; rw [e,r] at l; contradiction
      · have v := (mem j).mp hj
        cases e : f j
        · simp only [e,Bool.false_eq_true,ite_false] at v; rw [v,e] at l; contradiction
        · simp only [e,ite_true] at v; rw [v,e] at r; contradiction
      · rfl
    · intro coh x lo hi; have mem := rule f h x lo hi; have eq := coh x lo hi
      cases l : f (own x)
      · have r : f (own (n-1-x))=false := eq.symm.trans l
        refine ⟨own x,(mem _).mpr (by simp [l]),?_⟩
        intro j hj; have v := (mem j).mp hj; cases t : f j
        · simp only [t,Bool.false_eq_true,ite_false] at v; exact v.symm
        · simp only [t,ite_true] at v; rw [v,t] at r; contradiction
      · have r : f (own (n-1-x))=true := eq.symm.trans l
        refine ⟨own (n-1-x),(mem _).mpr (by simp [r]),?_⟩
        intro j hj; have v := (mem j).mp hj; cases t : f j
        · simp only [t,Bool.false_eq_true,ite_false] at v; rw [v,t] at l; contradiction
        · simp only [t,ite_true] at v; exact v.symm
  constructor
  · rintro ⟨eq,valid,_⟩; let f := fun i ↦ decide (b i≠a i)
    have choose i : b i=if f i then n-a i-w i else a i := by
      rcases (fiber n _ _ _ (sizes i)).mp (eq i) with e|e
      · simp [f,e]
      · by_cases a : b i=a i <;> simp [f,a,e]
    exact ⟨f,choose,(cover f choose).mp valid⟩
  · rintro ⟨f,choose,ok⟩; refine ⟨fun i ↦ ?_,(cover f choose).mpr ok,posN,fun i ↦ ?_⟩
    · apply (fiber n _ _ _ (sizes i)).mpr; rw [choose]; cases f i <;> simp
    · rw [choose]; have h := inside i; cases f i <;> simp <;> omega

end MathlibExt.Probability.MedianTicketReflectionComponents
