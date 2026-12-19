/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Dependence invariance for a two-input seed test

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.3, Definition 6.13, p. 176. Vadhan defines
extraction and distance for random inputs. This classification varies the joint law while fixing
its two marginals and does not assert an extractor construction.
-/

@[expose] public section
namespace MathlibExt.Probability.CouplingInvariantSeedTests
open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Tables with fixed marginals.** A finite nonnegative joint table has prescribed row
and column sums. Unit mass of the marginals makes each such table a probability coupling.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.3, Definition 6.13, p. 176. Vadhan introduces
tests on random inputs. This fixed-marginal constraint varies their dependence. -/
def Coupled (p : X → ℝ) (q : Y → ℝ) (P : X → Y → ℝ) :=
  (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = p x) ∧ ∀ y, ∑ x, P x y = q y

/-- **Score against a joint law.** For a real table $P$ and a real test $f$ on a finite input
pair, the value is the weighted sum $\sum_x\sum_y P(x,y)\,f(x,y)$; the entries of $P$ may be
arbitrary reals. When $P$ is nonnegative with total mass one, this is the expectation of $f$
under the joint law $P$, and for $f$ with values in $\{0,1\}$ it is the probability of the
event $f=1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.3, Definition 6.13, p. 176. The source uses events
to test statistical distance. This real-valued score notation is local. -/
noncomputable def value (P f : X → Y → ℝ) := ∑ x, ∑ y, P x y*f x y

private noncomputable def diff {A : Type*} [DecidableEq A] (i j k : A) : ℝ :=
  (if k=i then 1 else 0)-(if k=j then 1 else 0)

private lemma contrast {A : Type*} [Fintype A] [DecidableEq A] (i j : A) (g : A → ℝ) :
    (∑ k, diff i j k*g k) = g i-g j := by
  unfold diff; simp_rw [sub_mul,ite_mul]; simp [sum_sub_distrib]

/-- **Only additive tests are insensitive to every coupling.** On two finite nonempty
alphabets with strictly positive probability marginals, all couplings give the same mean
for a real score iff it is the sum of a row-only term and a column-only term. For necessity,
perturb the independent table on four cells while preserving both marginals. Strictly
positive atoms make a nonzero perturbation feasible at every rectangle.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.3, Definition 6.13, p. 176. The source gives
statistical closeness and seeded extraction criteria. The classification under arbitrary
fixed-marginal dependence is derived here. -/
theorem characterize [Nonempty X] [Nonempty Y] (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) (sp : ∑ x, p x = 1) (sq : ∑ y, q y = 1)
    (f : X → Y → ℝ) :
    (∀ P Q, Coupled p q P → Coupled p q Q → value P f = value Q f) ↔
      ∃ a : X → ℝ, ∃ b : Y → ℝ, ∀ x y, f x y = a x+b y := by
  classical
  let x₀ := Classical.arbitrary X; let y₀ := Classical.arbitrary Y
  let P := fun x y ↦ p x*q y
  have base : Coupled p q P := ⟨fun x y ↦ (mul_pos (hp x) (hq y)).le,
    fun x ↦ by dsimp [P]; rw [← mul_sum,sq,mul_one],fun y ↦ by dsimp [P]; rw [← sum_mul,sp,one_mul]⟩
  constructor
  · intro same; refine ⟨fun i ↦ f i y₀,fun j ↦ f x₀ j-f x₀ y₀,?_⟩; intro i j
    let ε := univ.inf' univ_nonempty (fun t : X × Y ↦ P t.1 t.2)
    have pos : 0 < ε := (lt_inf'_iff ..).mpr (fun t _ ↦ mul_pos (hp _) (hq _))
    let d := diff i x₀; let e := diff j y₀
    let Q := fun x y ↦ P x y + ε*d x*e y
    have zeroD : ∑ x, d x = 0 := by simpa [d] using contrast i x₀ (fun _ ↦ 1)
    have zeroE : ∑ y, e y = 0 := by simpa [e] using contrast j y₀ (fun _ ↦ 1)
    have fit : Coupled p q Q := by
      refine ⟨?_,?_,?_⟩
      · intro x y; have le : ε ≤ P x y := inf'_le _ (mem_univ (x,y))
        dsimp only [Q,d,e,diff]; split_ifs <;> nlinarith
      · intro x; dsimp only [Q]; rw [sum_add_distrib,base.2.1,← mul_sum,zeroE,mul_zero,add_zero]
      · intro y; dsimp only [Q]
        rw [sum_add_distrib,base.2.2,← sum_mul,← mul_sum,zeroD,mul_zero,zero_mul,add_zero]
    have h := same Q P fit base
    have eq : value Q f = value P f + ε*((f i j-f i y₀)-(f x₀ j-f x₀ y₀)) := by
      unfold value; dsimp only [Q]; simp_rw [add_mul,sum_add_distrib]
      congr 1
      have row x : (∑ y, ε*d x*e y*f x y) = ε*(d x*(f x j-f x y₀)) := by
        simp_rw [mul_assoc,← mul_sum]; rw [show (∑ y, e y*f x y) = _ from contrast j y₀ (f x)]
      simp_rw [row,← mul_sum]; rw [show (∑ x,d x*(f x j-f x y₀)) = _ from
        contrast i x₀ (fun x ↦ f x j-f x y₀)]
    rw [eq] at h; have z : ε*((f i j-f i y₀)-(f x₀ j-f x₀ y₀)) = 0 := by linarith
    have v := (mul_eq_zero.mp z).resolve_left pos.ne'; linarith
  · rintro ⟨a,b,eq⟩ P Q hP hQ
    have ev (S : X → Y → ℝ) (h : Coupled p q S) : value S f = (∑ x,p x*a x) + ∑ y,q y*b y := by
      unfold value; simp_rw [eq,mul_add,sum_add_distrib,← sum_mul,h.2.1]; congr 1
      rw [sum_comm]; simp_rw [← sum_mul,h.2.2]
    rw [ev P hP,ev Q hQ]

/-- **A coupling-invariant Boolean test ignores one input.** If a binary-valued rule on two
finite nonempty full-support probability marginals has a coupling-independent success rate,
then either every row is constant across columns or all rows are identical. Additive real
scores can genuinely depend on both sides; this dichotomy uses the binary output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.3, Definition 6.13, p. 176. Definition 6.1
specifies deterministic extractors. This structural consequence concerns dependence invariance
rather than small error for an independent seed. -/
theorem binary [Nonempty X] [Nonempty Y] (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) (sp : ∑ x, p x = 1) (sq : ∑ y, q y = 1)
    (f : X → Y → Bool) (h : ∀ P Q, Coupled p q P → Coupled p q Q →
      value P (fun x y ↦ if f x y then 1 else 0) = value Q (fun x y ↦ if f x y then 1 else 0)) :
    (∀ x j k, f x j=f x k) ∨ ∀ x z j, f x j=f z j := by
  obtain ⟨a,b,eq⟩ := (characterize p q hp hq sp sq _).mp h
  by_cases same : ∀ j k, b j=b k
  · left; intro x j k; have u := eq x j; have v := eq x k; rw [same j k] at u
    cases e : f x j <;> cases g : f x k <;> simp [e,g] at * <;> linarith
  · push Not at same; obtain ⟨j,k,ne⟩ := same; right; intro x z l
    have az : a x=a z := by
      have e := eq x j; have g := eq x k; have u := eq z j; have v := eq z k
      cases h1 : f x j <;> cases h2 : f x k <;> cases h3 : f z j <;> cases h4 : f z k <;>
        simp [h1,h2,h3,h4] at * <;> grind
    have u := eq x l; have v := eq z l; rw [az] at u
    cases h1 : f x l <;> cases h2 : f z l <;> simp [h1,h2] at * <;> grind

end MathlibExt.Probability.CouplingInvariantSeedTests
