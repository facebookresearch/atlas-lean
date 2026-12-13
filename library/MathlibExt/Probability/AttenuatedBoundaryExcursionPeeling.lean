/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Boundary return moments under unknown attenuation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan models walks through transitions. The truncated
excursion hierarchy, geometric attenuation and budget-calibrated recovery are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.AttenuatedBoundaryExcursionPeeling
open Finset

/-- **Return hierarchy for paths with holding and nested nearest-neighbor excursions.**
At level $i$ a hold costs one tick with weight $a_i$. A matched down/up pair costs
two ticks with product weight $b_i$, surrounds a return at the next level, and is
followed by another return at the current level. Each tick contributes the same
positive measurement factor $g$. The index $k$ of $R_{i,k}$ is elapsed time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walks by local transitions. The
attenuated boundary-return hierarchy with holding and nested excursions is defined here. -/
def hierarchy (a b : ℕ → ℝ) (g : ℝ) (R : ℕ → ℕ → ℝ) :=
  (∀ i,R i 0=1) ∧ (∀ i,R i 1=g*a i) ∧ ∀ i k,R i (k+2)=g*a i*R i (k+1)+
    g^2*b i*∑ j∈range (k+1),(R (i+1) j*R i (k-j))

/-- **Twice-depth boundary observations recover the scale and the entire priced prefix.**
Compare two return hierarchies with positive gains and positive excursion products.
Only at level zero and through $2n$ ticks are the moments recorded. For $n>0$ assume
the two sums of unattenuated excursion products over the first $n$ levels agree.
Equality of boundary moments then is equivalent to equal gain and equal holding
and excursion parameters at each of those levels. No equality of deeper parameters is
required; excursion products are assumed positive at all levels. Outward and inward
weights are not identified separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses transitions to evolve walks. The
finite-horizon inverse from a single boundary with a common attenuation and a product budget is
derived here. -/
theorem identify (n : ℕ) (a b A B : ℕ → ℝ) (g G : ℝ) (R S : ℕ → ℕ → ℝ)
    (rH : hierarchy a b g R) (sH : hierarchy A B G S) (depth : 0 < n)
    (pos : 0 < g ∧ 0 < G ∧ ∀ i, 0 < b i ∧ 0 < B i)
    (budget : (∑ i ∈ range n, b i) = ∑ i ∈ range n, B i) :
    (∀ k≤2*n,R 0 k=S 0 k) ↔ g=G ∧ ∀ i<n,a i=A i ∧ b i=B i := by
  obtain ⟨r0,r1,recR⟩ := rH; obtain ⟨s0,s1,recS⟩ := sH; obtain ⟨pg,pG,pb⟩ := pos
  have peel (d i : ℕ) : (∀ k≤2*d,R i k=S i k) ↔
      ∀ j<d,g*a (i+j)=G*A (i+j) ∧ g^2*b (i+j)=G^2*B (i+j) := by
    induction d generalizing i with
    | zero => simp [r0,s0]
    | succ d ih =>
      constructor
      · intro h; have u : g*a i=G*A i := by simpa only [r1,s1] using h 1 (by omega)
        have v := h 2 (by omega); rw [recR i 0,recS i 0] at v; simp only [r1,s1,u] at v
        have w : g^2*b i=G^2*B i := by simpa [r0,s0,u] using v
        have nz : g^2*b i≠0 := mul_ne_zero (pow_ne_zero _ pg.ne') (pb i).1.ne'
        have tail k (hk : k≤2*d) : R (i+1) k=S (i+1) k := by
          induction k using Nat.strong_induction_on with
          | ind k hyp =>
            have e := h (k+2) (by omega); rw [recR,recS,←u,←w,h (k+1) (by omega)] at e
            have eq := mul_left_cancel₀ nz (add_left_cancel e)
            rw [sum_range_succ,sum_range_succ,Nat.sub_self,r0,s0,mul_one,mul_one] at eq
            have prev : (∑ j∈range k,(R (i+1) j*R i (k-j)))=∑ j∈range k,(S (i+1) j*S i (k-j)) := by
              apply sum_congr rfl; intro j hj; have lt := mem_range.mp hj
              rw [hyp j lt (by omega),h (k-j) (by omega)]
            exact add_left_cancel (prev ▸ eq)
        intro j hj; cases j with
        | zero => simpa using And.intro u w
        | succ j =>
          simpa only [Nat.add_assoc,Nat.add_comm 1 j] using (ih (i+1)).mp tail j (by omega)
      · intro h; obtain ⟨u,w⟩ := h 0 (by omega); simp only [Nat.add_zero] at u w
        have tail := (ih (i+1)).mpr (fun j hj ↦ by
          simpa only [Nat.add_assoc,Nat.add_comm 1 j] using h (j+1) (by omega))
        intro k hk; induction k using Nat.strong_induction_on with
        | ind k hyp =>
          rcases k with _|k
          · rw [r0,s0]
          rcases k with _|k
          · rw [r1,s1,u]
          rw [recR i k,recS i k,u,w,hyp (k+1) (by omega) (by omega)]
          congr 1; apply congrArg (G^2*B i*·); apply sum_congr rfl; intro j hj
          have lt := mem_range.mp hj; rw [tail j (by omega),hyp (k-j) (by omega) (by omega)]
  constructor
  · intro h; have keys := (peel n 0).mp h; simp only [Nat.zero_add] at keys
    have e : g^2*(∑ i∈range n,b i)=G^2*(∑ i∈range n,B i) := by
      rw [mul_sum,mul_sum]; exact sum_congr rfl (fun i hi ↦ (keys i (mem_range.mp hi)).2)
    rw [←budget] at e
    have nz : 0<∑ i∈range n,b i := sum_pos (fun j _ ↦ (pb j).1) (nonempty_range_iff.mpr depth.ne')
    have eq := mul_right_cancel₀ nz.ne' e
    have gain := (pow_left_inj₀ pg.le pG.le (by decide : 2≠0)).mp eq
    subst G; exact ⟨rfl,fun i hi ↦ ⟨mul_left_cancel₀ pg.ne' (keys i hi).1,
      mul_left_cancel₀ (pow_ne_zero 2 pg.ne') (keys i hi).2⟩⟩
  · rintro ⟨rfl,h⟩; apply (peel n 0).mpr; intro j hj
    simp only [Nat.zero_add,(h j hj).1,(h j hj).2,and_self]

end MathlibExt.Probability.AttenuatedBoundaryExcursionPeeling
