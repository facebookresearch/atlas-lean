/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Omission-energy readouts of a closed hybrid loop

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, hybrid telescoping sum, p. 226. Vadhan telescopes changes in a test along hybrid
distributions. The closed even loop, single-checkpoint energy and its full ambiguity
classification are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ClosedHybridOmissionEnergyTwins
open Finset

/-- **Squared-change energy before and after skipping a checkpoint.** Alternating
changes are stored in the two banks $x,y$ of a $2n$-step loop. The two omissions at
pair $i$ merge $x_i,y_i$ or $y_i,x_{i+1}$, with the last pair wrapping around.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, hybrid telescoping sum, p. 226. Vadhan telescopes test changes along hybrids. The energy
and two cyclic omission registers are defined here. -/
def audit (n : ℕ) (x y : ℕ → ℝ) (i : ℕ) :=
  let E := (∑ k∈range n,(x k)^2)+(∑ k∈range n,(y k)^2)
  let z := x ((i+1)%n)
  (E,E-(x i)^2-(y i)^2+(x i+y i)^2,E-(y i)^2-z^2+(y i+z)^2)

/-- **Closure and energy collapse a reciprocal scaling family to at most four fits.**
Assume a closed reference loop of $2n$ steps with $n>0$ and every step nonzero.
Equal registers on a closed rival loop force a
single nonzero scale $s$ on the even changes and its reciprocal on the odd ones.
Apart from $s=\pm1$, equality is possible exactly when both parity totals vanish
and $s^2$ is the odd-to-even energy ratio. Every scale satisfying these conditions
works. The final four-step example has equal readings at scale two, not just sign.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, hybrid telescoping sum, p. 226. Vadhan uses the endpoint identity for a hybrid path. The
omission-energy ambiguity and the closed-loop exceptional scale are derived here. -/
theorem twins (n : ℕ) (x y X Y : ℕ → ℝ) (pn : 0 < n)
    (nz : ∀ i < n, x i ≠ 0 ∧ y i ≠ 0) (closed : (∑ i ∈ range n, x i) + (∑ i ∈ range n, y i) = 0) :
    (let A := ∑ i∈range n,(x i)^2; let B := ∑ i∈range n,(y i)^2
     ((∑ i∈range n,X i)+(∑ i∈range n,Y i)=0 ∧ ∀ i<n,audit n x y i=audit n X Y i) ↔
       ∃ s : ℝ,s≠0 ∧ (∀ i<n,X i=s*x i ∧ s*Y i=y i) ∧
         (s^2=1 ∨ (∑ i∈range n,x i)=0 ∧ s^2*A=B)) ∧
      (let z := fun i : ℕ ↦ if i=0 then (1:ℝ) else -1
       ∀ i<2,audit 2 z (fun i ↦ 2*z i) i=audit 2 (fun i ↦ 2*z i) z i) := by
  constructor
  · intro A B
    let C := ∑ i∈range n,(X i)^2; let D := ∑ i∈range n,(Y i)^2
    let u := ∑ i∈range n,x i; let v := ∑ i∈range n,y i
    let U := ∑ i∈range n,X i; let V := ∑ i∈range n,Y i
    change u+v=0 at closed
    have totals s (sc : ∀ i<n,X i=s*x i ∧ s*Y i=y i) :
        U=s*u ∧ s*V=v ∧ C=s^2*A ∧ s^2*D=B := by
      dsimp only [U,u,V,v,C,A,D,B]; simp only [mul_sum]
      refine ⟨sum_congr rfl (fun i hi ↦ (sc i (mem_range.mp hi)).1),
        sum_congr rfl (fun i hi ↦ (sc i (mem_range.mp hi)).2),?_,?_⟩
      · apply sum_congr rfl; intro i hi; rw [(sc i (mem_range.mp hi)).1,mul_pow]
      · apply sum_congr rfl; intro i hi; rw [←mul_pow,(sc i (mem_range.mp hi)).2]
    constructor
    · rintro ⟨endp,read⟩; change U+V=0 at endp
      have energy : A+B=C+D := congrArg Prod.fst (read 0 pn)
      have pairs i (hi : i<n) : x i*y i=X i*Y i ∧ y i*x ((i+1)%n)=Y i*X ((i+1)%n) := by
        have e := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (read i hi)
        have f := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (read i hi)
        change A+B-_-_+_=C+D-_-_+_ at e f
        constructor <;> first | linear_combination (e-energy)/2 | linear_combination (f-energy)/2
      let s := X 0/x 0
      have seed : X 0=s*x 0 := (div_mul_cancel₀ _ (nz 0 pn).1).symm
      have sn : s≠0 := by
        intro h; have e := (pairs 0 pn).1; rw [seed,h,zero_mul,zero_mul] at e
        exact mul_ne_zero (nz 0 pn).1 (nz 0 pn).2 e
      have odd i (hi : i<n) (e : X i=s*x i) : s*Y i=y i := by
        apply mul_left_cancel₀ (nz i hi).1
        have z := (pairs i hi).1; rw [e] at z; linear_combination -z
      have ev i (hi : i<n) : X i=s*x i := by
        induction i with
        | zero => exact seed
        | succ j ih =>
          have hj : j<n := by omega
          have o := odd j hj (ih hj); have z := (pairs j hj).2
          rw [Nat.mod_eq_of_lt hi] at z; apply mul_left_cancel₀ (nz j hj).2
          linear_combination -X (j+1)*o-s*z
      have sc i hi := And.intro (ev i hi) (odd i hi (ev i hi))
      obtain ⟨h1,h2,h3,h4⟩ := totals s sc
      have p : (s^2-1)*u=0 := by linear_combination s*endp-s*h1-h2-closed
      have q : (s^2-1)*(s^2*A-B)=0 := by linear_combination -s^2*energy-s^2*h3-h4
      refine ⟨s,sn,sc,?_⟩; by_cases h : s^2=1
      · exact .inl h
      · exact .inr ⟨(mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr h),
          sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr h))⟩
    · rintro ⟨s,sn,sc,alt⟩; obtain ⟨h1,h2,h3,h4⟩ := totals s sc
      have p : (s^2-1)*u=0 := by
        rcases alt with h|h
        · rw [h]; ring
        · have zero : u=0 := h.1; rw [zero,mul_zero]
      have q : (s^2-1)*(s^2*A-B)=0 := by
        rcases alt with h|h <;> first | rw [h]; ring | rw [h.2]; ring
      have e : A+B=C+D := by
        apply mul_left_cancel₀ (pow_ne_zero 2 sn); linear_combination -q-s^2*h3-h4
      refine ⟨?_,?_⟩
      · change U+V=0; apply mul_left_cancel₀ sn; linear_combination p+s*h1+h2+closed
      · intro i hi; obtain ⟨a,b⟩ := sc i hi; have z := (sc ((i+1)%n) (Nat.mod_lt _ pn)).1
        apply Prod.ext e; apply Prod.ext
        · change A+B-(x i)^2-(y i)^2+(x i+y i)^2=C+D-(X i)^2-(Y i)^2+(X i+Y i)^2
          rw [a,←e]; linear_combination -2*x i*b
        · let j := (i+1)%n
          change A+B-(y i)^2-(x j)^2+(y i+x j)^2=C+D-(Y i)^2-(X j)^2+(Y i+X j)^2
          change X j=s*x j at z; rw [z,←e]; linear_combination -2*x j*b
  · intro z i hi; interval_cases i <;> norm_num [audit,z,sum_range_succ]

end MathlibExt.Probability.ClosedHybridOmissionEnergyTwins
