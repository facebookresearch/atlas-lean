/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Opposed energy shifts in a cross-bank sign sketch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, frequency moment exercise, p. 76. Vadhan treats squared frequency mass in streams. The
pair-specific correlation faults and the second- and fourth-cumulant inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CrossBankSketchFaultInterval
open Filter Topology

/-- **Variance and fourth-cumulant changes at a named sign-correlation fault.**
The two item contributions have signed magnitudes $x,y$. Their balanced signs,
independent before the intervention, acquire correlation $r$. Unchanged independent
terms cancel. The first register is the change in the second moment; the second
is the change in the centered fourth moment less three times the variance squared.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, frequency moment exercise, p. 76. Vadhan studies frequency energy from streams. These fault
registers compare two balanced-sign sketches on one cross-bank pair. -/
def fault (x y r : ℝ) := (2*r*x*y,-8*r*x*y*(x^2+y^2)-12*(r*x*y)^2)

/-- **Feasible squared-weight transfers form an interval cut out by the fault limits.**
Both banks are finite and nonempty; match the two readings from separate single-pair faults for
every row-column pair. Assume no item has zero weight, and faults have positive strength at most
one. Choose the global sign of a rival by fixing one row to have the reference sign. Every
squared row weight moves by the same transfer $s$ and every squared column weight by $-s$.
Precisely the displayed transfers can be realized, with each new correlation forced by its
variance change. The set is an interval, and contains a neighborhood of zero if all original
strengths are strictly below one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, frequency moment exercise, p. 76. Vadhan discusses a second-frequency-moment sketch. This
inverse uses both the second and fourth changes with unknown strength on every cross-bank edge.
-/
theorem transfers {I J : Type*} [Finite I] [Finite J] (i₀ : I) (j₀ : J) (x : I → ℝ)
    (y : J → ℝ) (r : I → J → ℝ) (nx : ∀ i, x i ≠ 0) (ny : ∀ j, y j ≠ 0)
    (valid : ∀ i j, r i j ∈ Set.Ioc (0 : ℝ) 1) :
    let fit := fun (X : I → ℝ) (Y : J → ℝ) (R : I → J → ℝ) ↦
      ∀ i j,R i j∈Set.Ioc (0:ℝ) 1 ∧ fault (x i) (y j) (r i j)=fault (X i) (Y j) (R i j)
    let good := fun s : ℝ ↦ (∀ i,0<(x i)^2+s) ∧ (∀ j,0<(y j)^2-s) ∧
      ∀ i j,(r i j*x i*y j)^2≤((x i)^2+s)*((y j)^2-s)
    (∀ X Y R,fit X Y R → ∃ s,good s ∧ (∀ i,(X i)^2=(x i)^2+s) ∧ (∀ j,(Y j)^2=(y j)^2-s) ∧
      ∀ i j,R i j*(X i*Y j)=r i j*(x i*y j) ∧ 0<(X i*x i)*(Y j*y j)) ∧
      (∀ s,good s ↔ ∃ X Y R,fit X Y R ∧ (∀ i,0<X i*x i) ∧ ∀ i,(X i)^2=(x i)^2+s) ∧
      (∀ l t u : ℝ,l≤t → t≤u → good l → good u → good t) ∧
      ((∀ i j,r i j<1) → ∀ᶠ t in 𝓝 (0:ℝ),good t) := by
  classical
  intro fit good; have classify X Y R (h : fit X Y R) : ∃ s,good s ∧ (∀ i,(X i)^2=(x i)^2+s) ∧
      (∀ j,(Y j)^2=(y j)^2-s) ∧ ∀ i j,R i j*(X i*Y j)=r i j*(x i*y j) ∧ 0<(X i*x i)*(Y j*y j) := by
    have pair i j := congrArg Prod.fst (h i j).2; have fourth i j := congrArg Prod.snd (h i j).2
    have prod i j : R i j*(X i*Y j)=r i j*(x i*y j) := by
      have e := pair i j; dsimp only [fault] at e; linear_combination -e/2
    have en i j : (X i)^2+(Y j)^2=(x i)^2+(y j)^2 := by
      have w := fourth i j; dsimp only [fault] at w
      apply mul_left_cancel₀ (mul_ne_zero (valid i j).1.ne' (mul_ne_zero (nx i) (ny j)))
      linear_combination (w/8)-((X i)^2+(Y j)^2+(3/2)*(r i j*(x i*y j)+R i j*(X i*Y j)))*prod i j
    let s := (X i₀)^2-(x i₀)^2
    have yy j : (Y j)^2=(y j)^2-s := by dsimp only [s]; linear_combination en i₀ j
    have xx i : (X i)^2=(x i)^2+s := by linear_combination en i j₀-yy j₀
    have non i j : X i*Y j≠0 := by
      intro e; have a := prod i j; rw [e,mul_zero] at a
      exact (mul_ne_zero (valid i j).1.ne' (mul_ne_zero (nx i) (ny j))) a.symm
    have gg : good s := by
      refine ⟨fun i ↦ xx i ▸ sq_pos_of_ne_zero (left_ne_zero_of_mul (non i j₀)),
        fun j ↦ yy j ▸ sq_pos_of_ne_zero (right_ne_zero_of_mul (non i₀ j)),?_⟩
      intro i j; rw [←xx,←yy]; have e := congrArg (fun z : ℝ ↦ z^2) (prod i j)
      nlinarith only [e,mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (h i j).1.1.le (h i j).1.2 (n:=2)))
        (sq_nonneg (X i*Y j))]
    have signs i j : 0<(X i*x i)*(Y j*y j) := by
      apply pos_of_mul_pos_right (a:=(R i j)) _ (h i j).1.1.le
      have e := mul_pos (valid i j).1 (sq_pos_of_ne_zero (mul_ne_zero (nx i) (ny j)))
      nlinarith only [e,show R i j*((X i*x i)*(Y j*y j))=r i j*(x i*y j)^2 by
        linear_combination (x i*y j)*prod i j]
    exact show ∃ s,good s ∧ (∀ i,(X i)^2=(x i)^2+s) ∧ (∀ j,(Y j)^2=(y j)^2-s) ∧ _ from
      ⟨s,gg,xx,yy,fun i j ↦ And.intro (prod i j) (signs i j)⟩
  refine ⟨classify,?_,?_,?_⟩
  · intro s; constructor
    · rintro ⟨l,u,bound⟩
      let A := fun i ↦ Real.sqrt (((x i)^2+s)/(x i)^2)
      let B := fun j ↦ Real.sqrt (((y j)^2-s)/(y j)^2)
      have pA i : 0<A i := Real.sqrt_pos.mpr (div_pos (l i) (sq_pos_of_ne_zero (nx i)))
      have pB j : 0<B j := Real.sqrt_pos.mpr (div_pos (u j) (sq_pos_of_ne_zero (ny j)))
      have ex i : (A i*x i)^2=(x i)^2+s := by
        rw [mul_pow,Real.sq_sqrt (div_nonneg (l i).le (sq_nonneg _)),
          div_mul_cancel₀ _ (pow_ne_zero 2 (nx i))]
      have ey j : (B j*y j)^2=(y j)^2-s := by
        rw [mul_pow,Real.sq_sqrt (div_nonneg (u j).le (sq_nonneg _)),
          div_mul_cancel₀ _ (pow_ne_zero 2 (ny j))]
      refine ⟨fun i ↦ A i*x i,fun j ↦ B j*y j,fun i j ↦ r i j/(A i*B j),?_,
        fun i ↦ by nlinarith only [mul_pos (pA i) (sq_pos_of_ne_zero (nx i))],ex⟩
      intro i j; have pb := mul_pos (pA i) (pB j); have eq := bound i j; rw [←ex,←ey] at eq
      have le : r i j≤A i*B j := by
        by_contra! no
        have strict := mul_pos (mul_pos (sub_pos.mpr no) (add_pos (valid i j).1 pb))
          (sq_pos_of_ne_zero (mul_ne_zero (nx i) (ny j)))
        nlinarith only [strict,eq]
      refine ⟨⟨div_pos (valid i j).1 pb,(div_le_one pb).mpr le⟩,?_⟩
      dsimp only [fault]; rw [ex,ey]
      ext <;> dsimp <;> field_simp [(pA i).ne',(pB j).ne']; ring
    · rintro ⟨X,Y,R,h,_,xx⟩; obtain ⟨u,g,L,_,_⟩ := classify X Y R h
      have e : u=s := by linarith only [L i₀,xx i₀]
      rwa [←e]
  · rintro l t u lt tu ⟨a,b,c⟩ ⟨d,e,f⟩
    refine ⟨fun i ↦ by linarith only [a i,lt],fun j ↦ by linarith only [e j,tu],?_⟩
    intro i j; rcases lt.eq_or_lt with eq|ls
    · simpa only [←eq] using c i j
    · have lu := ls.trans_le tu; by_contra! no
      nlinarith only [mul_nonneg (sub_nonneg.mpr tu) (sub_nonneg.mpr (c i j)),
        mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr (f i j)),
        mul_pos (sub_pos.mpr lu) (sub_pos.mpr no),
        mul_nonneg (sub_nonneg.mpr lu.le) (mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr tu))]
  · intro strict; apply Filter.Eventually.and <;> try apply Filter.eventually_all.mpr
    · intro i
      exact (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
        (by simpa using sq_pos_of_ne_zero (nx i))
    · apply Filter.Eventually.and
      · apply Filter.eventually_all.mpr; intro j
        exact (isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds
          (by simpa using sq_pos_of_ne_zero (ny j))
      · apply Filter.eventually_all.mpr; intro i; apply Filter.eventually_all.mpr; intro j
        have z := (isOpen_lt continuous_const
          ((continuous_const.add continuous_id).mul (continuous_const.sub continuous_id))).mem_nhds
          (x:=(0:ℝ))
          (show (r i j*x i*y j)^2<((x i)^2+0)*((y j)^2-0) by
            nlinarith only [mul_pos (mul_pos (sub_pos.mpr (strict i j))
              (by linarith only [(valid i j).1] : 0<1+r i j))
              (sq_pos_of_ne_zero (mul_ne_zero (nx i) (ny j)))])
        exact Filter.Eventually.mono z fun _ h ↦ le_of_lt h

end MathlibExt.Probability.CrossBankSketchFaultInterval
