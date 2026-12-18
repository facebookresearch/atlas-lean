/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Oriented progressions in a finite integer interval

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §1.3, proof of Lemma 1.4.
-/

namespace Int
open Finset

private def starts (N t : ℕ) (d : ℤ) :=
  if 0 ≤ d then Icc (1 : ℤ) (N-t*d) else Icc (1-t*d) N

private lemma starts_iff {N t : ℕ} {x d : ℤ} : x ∈ starts N t d ↔
    ∀ j : ℕ, j ≤ t → x+j*d ∈ Set.Icc (1 : ℤ) N := by
  have term (j : ℕ) (h : j ≤ t) : (j : ℤ) ≤ t := by exact_mod_cast h
  constructor
  · intro h j hj; unfold starts at h; split at h
    · obtain ⟨lo,hi⟩ := mem_Icc.mp h
      exact ⟨by nlinarith [mul_nonneg (Int.natCast_nonneg j) ‹0 ≤ d›],
        by linarith [mul_le_mul_of_nonneg_right (term j hj) ‹0 ≤ d›]⟩
    · obtain ⟨lo,hi⟩ := mem_Icc.mp h
      have hd : d ≤ 0 := by omega
      exact ⟨by linarith [mul_le_mul_of_nonpos_right (term j hj) hd],
        by linarith [mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg j) hd]⟩
  · intro h; have h0 := h 0 (Nat.zero_le _); have ht := h t le_rfl
    simp only [Set.mem_Icc, Nat.cast_zero, zero_mul, add_zero] at h0 ht
    unfold starts; split <;> apply mem_Icc.mpr <;> omega

private lemma symm_sum (f : ℤ → ℕ) (D : ℕ) :
    ∑ d ∈ Icc (-(D : ℤ)) D, f d = f 0 + ∑ j ∈ range D, (f (j+1) + f (-(j+1))) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have eqn : Icc (-(D+1 : ℤ)) (D+1) =
        insert (D+1 : ℤ) (insert (-(D+1 : ℤ)) (Icc (-(D : ℤ)) D)) := by
      ext x; simp; omega
    rw [Nat.cast_succ, eqn, sum_insert (by simp; omega), sum_insert (by simp), ih,
      sum_range_succ]; omega

/-- **Exact count of oriented progressions in an interval.**
For natural numbers $N,t$ with $t>0$, count ordered pairs of integers $(x,d)$ whose $t+1$
terms $x,x+d,\ldots,x+td$ all lie in $[1,N]$. Both orientations and the $N$ constant
progressions are included. Put $D=\lfloor(N-1)/t\rfloor$, taking $D=0$ for $N=0$. The count
is $N+2\sum_{j=1}^{D}(N-tj)$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §1.3, proof of Lemma 1.4, p. 8, for triples. The general length is derived here by counting the possible starts for each signed step. -/
public theorem card_oriented_progressions_interval (N t : ℕ) (ht : 0 < t) :
    Nat.card {p : ℤ × ℤ // ∀ j : ℕ, j ≤ t → p.1 + j * p.2 ∈ Set.Icc (1 : ℤ) N} =
      N + 2 * ∑ j ∈ range ((N-1)/t), (N-t*(j+1)) := by
  let D := (N-1)/t
  let steps := Icc (-(D : ℤ)) D
  have bound {x d : ℤ} (h : x ∈ starts N t d) : d ∈ steps := by
    have hx := (starts_iff.mp h) 0 (Nat.zero_le _)
    have hy := (starts_iff.mp h) t le_rfl
    simp only [Set.mem_Icc, Nat.cast_zero, zero_mul, add_zero] at hx hy
    have hl : t*d.natAbs ≤ N-1 := by
      rcases le_or_gt 0 d with hd | hd
      · have e := Int.natCast_natAbs d; rw [abs_of_nonneg hd] at e
        have hh : (t : ℤ)*d.natAbs + 1 ≤ N := by rw [e]; omega
        omega
      · have e := Int.natCast_natAbs d; rw [abs_of_neg hd] at e
        have hh : (t : ℤ)*d.natAbs + 1 ≤ N := by rw [e, mul_neg]; omega
        omega
    have e : d.natAbs ≤ D := (Nat.le_div_iff_mul_le ht).mpr (by simpa [mul_comm] using hl)
    change d ∈ Icc (-(D : ℤ)) D; rw [mem_Icc]; omega
  let P := {p : ℤ × ℤ // ∀ j : ℕ, j ≤ t → p.1+j*p.2 ∈ Set.Icc (1 : ℤ) N}
  let e : P ≃ (d : steps) × (starts N t d) := {
    toFun := fun p => ⟨⟨p.1.2,bound (starts_iff.mpr p.2)⟩,⟨p.1.1,starts_iff.mpr p.2⟩⟩
    invFun := fun ⟨d,x⟩ => ⟨(x,d), starts_iff.mp x.2⟩
    left_inv := by rintro ⟨⟨x,d⟩,h⟩; rfl
    right_inv := by rintro ⟨⟨d,h⟩,⟨x,hx⟩⟩; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  change (∑ d ∈ steps.attach, (starts N t (d : ℤ)).card) = _
  rw [sum_attach steps (fun i => (starts N t i).card)]
  dsimp only [steps]
  rw [symm_sum]; simp only [starts, le_refl, ite_true, mul_zero, sub_zero, Int.card_Icc]
  have h0 : (↑N + 1 - 1 : ℤ).toNat = N := by omega
  rw [h0, Finset.mul_sum]; congr 1
  apply sum_congr rfl; intro j _
  simp only [show (0 : ℤ) ≤ (j : ℤ)+1 by omega, show ¬ (0 : ℤ) ≤ -((j : ℤ)+1) by omega,
    ite_true,ite_false,Int.card_Icc,mul_neg]
  have e' : (↑t : ℤ)*(↑j+1) = ↑(t*(j+1)) := by push_cast; rfl
  rw [e']; omega

private lemma twice_sum (N t r : ℕ) (hr : t * r ≤ N) :
    2 * (∑ j ∈ range r, (N-t*(j+1))) + t*r*(r+1) = 2*r*N := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := ih (by nlinarith)
    rw [sum_range_succ]; have he := Nat.sub_add_cancel hr; nlinarith

/-- **The exact interval count of oriented triples.**
For each natural number $N$, there are $\lceil N^2/2\rceil$ ordered integer pairs $(x,d)$
with $x,x+d,x+2d\in[1,N]$. This counts each nonconstant progression in both directions and
each constant one once.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §1.3, proof of Lemma 1.4, p. 8. -/
public theorem card_oriented_triples_interval (N : ℕ) :
    Nat.card {p : ℤ × ℤ // ∀ j : ℕ, j ≤ 2 → p.1 + j * p.2 ∈ Set.Icc (1 : ℤ) N} =
      (N^2+1)/2 := by
  rw [card_oriented_progressions_interval N 2 (by decide)]
  rcases N with _ | n
  · simp
  simp only [Nat.succ_sub_one]
  have h := twice_sum (n+1) 2 (n/2) (by omega)
  have he : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  generalize hm : n / 2 = m at *
  rcases he with he | he <;> rw [he] at h ⊢
  · have eqn : (2*m+1)^2+1 = 2*((2*m+1)+2*(∑ j ∈ range m, (2*m+1-2*(j+1)))) := by
      nlinarith only [h]
    rw [eqn]; omega
  · have eqn : (2*m+1+1)^2+1 = 2*((2*m+1+1)+2*(∑ j ∈ range m, (2*m+1+1-2*(j+1))))+1 := by
      nlinarith only [h]
    rw [eqn]; omega

end Int
