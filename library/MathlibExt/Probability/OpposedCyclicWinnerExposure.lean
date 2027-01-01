/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Opposite scans of an active directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan motivates fast lookup in a stored directory. In this experiment an active
entry is returned according to a random cyclic starting priority.
-/

@[expose] public section
namespace MathlibExt.Probability.OpposedCyclicWinnerExposure
open Finset

/-- **Forward and backward crossing balances for a random-start priority scan.**
On $n\ge1$ sites, with $f$ the successor around one cycle, use exposures $u_i=1/p_i$ for
independent activations with $0<p_i<1$. Choose the uniform start independently of the
activation vector and scan once from it to the first active site, or stop after $n$ misses.
Discard silent laps
and scale each directional winner histogram to have mean one. The visit weight at $i$
is $n$ times the unconditional probability of reaching $i$, divided by the probability
of a nonsilent lap. In the forward direction this weight is $x_i u_i$. Subtracting
silent laps from fresh starts leaves one net unit per site, so the next site receives
$x_i u_i+1-x_i$.
Backward traffic obeys the same balance in reverse. This definition compares
the two directional balances without using the probability of silence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan studies membership lookup. These balance equations describe a directory
scanned cyclically for its first active key rather than a hash collision bound. -/
def balances {I : Type*} (f : I → I) (x y u : I → ℝ) : Prop :=
  ∀ i,x (f i)*u (f i)-x i*u i=1-x i ∧ y i*u i-y (f i)*u (f i)=1-y (f i)

private theorem constant {I : Type*} (f : I → I) (o : I) (reach : ∀ i, ∃ k : ℕ, f^[k] o = i)
    (v : I → ℝ) (stay : ∀ i, v (f i) = v i) (i : I) : v i = v o := by
  obtain ⟨k,rfl⟩ := reach i; induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',stay,ih]

/-- **Only identical alternating winner loads allow a nonzero reciprocal-exposure shift.**
On a finite nonempty roster take a successor permutation whose forward orbit
from the named origin covers every site. The two supplied winner histograms
are positive and have equal total. A reference vector of reciprocal activation
probabilities strictly above one satisfies both balances. Among competitors
strictly above one, all and only the fits add a common scalar divided by each
forward load. A nonzero scalar requires the two histograms to coincide, in
which case neighboring loads sum to two. Conversely when the histograms do
coincide every positive scalar gives another physical fit with unchanged
forward and backward winners. No independent silence measurement is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan considers answering membership queries. Here opposite scan directions
constrain the unobserved incoming traffic between successive keys. -/
theorem recover {I : Type*} [Fintype I] (f : Equiv.Perm I) (o : I)
    (reach : ∀ i, ∃ k : ℕ, f^[k] o = i) (x y u : I → ℝ)
    (positive : ∀ i, 0 < x i ∧ 0 < y i) (total : (∑ i, x i) = (∑ i, y i))
    (live : ∀ i, 1 < u i) (ref : balances f x y u) :
    (∀ v : I → ℝ,(∀ i,1<v i) → (balances f x y v ↔
      ∃ c : ℝ,(c=0 ∨ x=y) ∧ ∀ i,v i=u i+c/x i)) ∧
      (x=y → (∀ i,x i+x (f i)=2) ∧ ∀ c>0,let v := fun i ↦ u i+c/x i
        (∀ i,1<v i ∧ v i≠u i) ∧ balances f x y v) := by
  have fit (v : I → ℝ) : balances f x y v ↔ ∃ c : ℝ,(c=0 ∨ x=y) ∧ ∀ i,v i=u i+c/x i := by
    constructor
    · intro ok; let c := x o*(v o-u o); let d := y o*(v o-u o)
      have F (i : I) : x i*(v i-u i)=c := by
        apply constant f o reach (fun i ↦ x i*(v i-u i)) _ i
        intro j; linear_combination (ok j).1-(ref j).1
      have G (i : I) : y i*(v i-u i)=d := by
        apply constant f o reach (fun i ↦ y i*(v i-u i)) _ i
        intro j; linear_combination (ref j).2-(ok j).2
      have ratio i : y i*c=x i*d := by linear_combination x i*G i-y i*F i
      have cd : c=d := by
        have e := sum_congr (s₁:=(univ:Finset I)) rfl (fun i _ ↦ ratio i)
        rw [←sum_mul,←sum_mul,←total] at e
        have large := single_le_sum (f:=x) (fun i _ ↦ (positive i).1.le) (mem_univ o)
        exact mul_left_cancel₀ (lt_of_lt_of_le (positive o).1 large).ne' e
      refine ⟨c,?_,?_⟩
      · by_cases z : c=0
        · exact Or.inl z
        · right
          funext i
          have e := ratio i
          rw [←cd] at e
          exact mul_right_cancel₀ z e.symm
      · intro i; have e := F i; field_simp [(positive i).1.ne']; linear_combination e
    · rintro ⟨c,eq,form⟩; intro i; have a := form i; have b := form (f i)
      have changeX j : x j*v j=x j*u j+c := by rw [form]; field_simp [(positive j).1.ne']
      refine ⟨by rw [changeX,changeX]; linarith only [(ref i).1],?_⟩
      rcases eq with rfl|rfl
      · simp only [zero_div,add_zero] at a b; rw [a,b]; exact (ref i).2
      · rw [changeX,changeX]; linarith only [(ref i).2]
  refine ⟨fun v _ ↦ fit v,?_⟩; rintro rfl
  refine ⟨fun i ↦ by linarith only [(ref i).1,(ref i).2],?_⟩
  intro c pc v; have good i : 0<c/x i := div_pos pc (positive i).1
  exact ⟨fun i ↦ ⟨(live i).trans (lt_add_of_pos_right _ (good i)),(lt_add_of_pos_right _ (good
      i)).ne'⟩,
    (fit v).mpr ⟨c,Or.inr rfl,fun _ ↦ rfl⟩⟩

end MathlibExt.Probability.OpposedCyclicWinnerExposure
