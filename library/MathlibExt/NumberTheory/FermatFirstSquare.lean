/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The first square found by Fermat's factorization method

## References

* B. Green, *Part A Number Theory 2019*, Oxford, §5.2.
-/

namespace Nat

/-- **The first square hit comes from the closest factor pair.**
For an odd positive integer $N$, choose the largest divisor $a\le\sqrt N$ and put $b=N/a$.
Starting from $s=1+\lfloor\sqrt{N-1}\rfloor=\lceil\sqrt N\rceil$, the least nonnegative
offset $j$ at which $(s+j)^2-N$ is a square is $(a+b)/2-s$. The square root at that hit is
$(b-a)/2$, so subtracting it from and adding it to the midpoint recovers $a$ and $b$.

Source: B. Green, [*Part A Number Theory 2019*](https://people.maths.ox.ac.uk/greenbj/papers/numbertheory-2019.pdf), Oxford (2019), §5.2, pp. 29–30. The least-offset characterization is derived here from the factor-pair description. -/
public theorem fermat_first_square_closest_factors (N : ℕ) (hN : Odd N) :
    ∃ a b : ℕ, IsGreatest {c : ℕ | c ∣ N ∧ c ^ 2 ≤ N} a ∧ a * b = N ∧
      let s := (N - 1).sqrt + 1
      let x := (a + b) / 2
      let y := (b - a) / 2
      x - y = a ∧ x + y = b ∧ x ^ 2 = N + y ^ 2 ∧
        IsLeast {j : ℕ | ∃ k : ℕ, (s + j) ^ 2 = N + k ^ 2} (x - s) := by
  have hp : 0 < N := by obtain ⟨n,hn⟩ := hN; omega
  let D := N.divisors.filter fun c => c^2 ≤ N
  have hex : D.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨one_mem_divisors.mpr hp.ne',by simpa⟩⟩
  let a := D.max' hex
  have ha := Finset.mem_filter.mp (D.max'_mem hex)
  have had := (Nat.mem_divisors.mp ha.1).1
  have hmax {c : ℕ} (hc : c ∣ N) (hc' : c^2 ≤ N) : c ≤ a :=
    D.le_max' c (Finset.mem_filter.mpr ⟨mem_divisors.mpr ⟨hc,hp.ne'⟩,hc'⟩)
  obtain ⟨b,hab⟩ := had
  change N = a*b at hab
  have had : a ∣ N := ⟨b,hab⟩
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos had hp
  have hab' : a ≤ b := by
    have h := ha.2; rw [hab,pow_two] at h; exact Nat.le_of_mul_le_mul_left h ha0
  have ho : N % 2 = 1 := Nat.odd_iff.mp hN
  rw [hab,Nat.mul_mod] at ho
  have ha1 : a % 2 = 1 ∧ b % 2 = 1 := by
    constructor
    · by_contra! h; have e : a%2=0 := by omega
      simp [e] at ho
    · by_contra! h; have e : b%2=0 := by omega
      simp [e] at ho
  let s := (N-1).sqrt+1; let x := (a+b)/2; let y := (b-a)/2
  have A : x = a+y := by dsimp [x,y]; omega
  have B : x+y=b := by dsimp [x,y]; omega
  have H : x^2=N+y^2 := by rw [hab,←B,A]; ring
  have hs : s ≤ x := by
    have hlt : N-1 < x^2 := by omega
    exact Nat.succ_le_of_lt (Nat.sqrt_lt'.mpr hlt)
  refine ⟨a,b,⟨⟨had,ha.2⟩,fun c h => hmax h.1 h.2⟩,hab.symm,?_,B,H,?_,?_⟩
  · change x-y=a; omega
  · exact ⟨y,by change (s+(x-s))^2 = _; rwa [Nat.add_sub_of_le hs]⟩
  · rintro j ⟨k,hk⟩
    let X := s+j; change X^2=N+k^2 at hk
    have hkX : k < X := by nlinarith
    let c := X-k; let d := X+k
    have hc : c+k=X := Nat.sub_add_cancel hkX.le
    have hprod : N=c*d := by dsimp [d]; rw [←hc] at hk ⊢; nlinarith
    have hcd : c≤d := by dsimp [d]; omega
    have hca : c ≤ a := hmax ⟨d,hprod⟩ (by rw [hprod,pow_two]; gcongr)
    have hcomp : c*(a+b) ≤ c*(c+d) := by
      have hh := Nat.mul_le_mul_right (b-c) hca
      have hbc : b-c+c=b := Nat.sub_add_cancel (hca.trans hab')
      nlinarith [congrArg (fun v : ℕ => a*v) hbc, congrArg (fun v : ℕ => c*v) hbc]
    have hcpos : 0<c := by dsimp [c]; omega
    have hle := Nat.le_of_mul_le_mul_left hcomp hcpos
    change x-s ≤ j; dsimp [d,X] at *; omega

end Nat
