/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Two block profiles force a geometric count law when one block length is odd.**
On $2m$ consecutive count values, every aligned pair of masses has the same positive
within-pair ratio. The second half of the mass table is a positive multiple of its first
half, as when a block indicator and its within-block position are independent. If $m$ is
odd then the whole table is geometric with the within-pair ratio: the second profile
forces even the increments that cross pair boundaries. Conversely the half-block factor
is the $m$th power of the pair ratio. Even half-lengths do not suffice: for every positive
even length a positive two-level table has both profiles but no common successive ratio.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.4, p. 175 (the geometric count law).
Proved here: rigidity from incommensurate block reports and the parity counterexample.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem incommensurate_block_profile_rigidity (m : ℕ) (r s : ℝ) (ps : 0 < s)
    (p : ℕ → ℝ) (p0 : 0 < p 0) :
    let profile := (∀ j<m,p (2*j+1)=r*p (2*j)) ∧ (∀ j<m,p (m+j)=s*p j)
    (Odd m → (profile ↔ s=r^m ∧ ∀ i<2*m,p i=p 0*r^i)) ∧
      (∀ n : ℕ,let M := 2*(n+1); let q := fun i : ℕ => if i<M then (1:ℝ) else 2
        (∀ j<M,q (2*j+1)=q (2*j)) ∧ (∀ i<M,q (M+i)=2*q i) ∧
          ¬∃ z : ℝ,∀ i<2*M,q i=q 0*z^i) := by
  intro prof
  refine ⟨?_,?_⟩
  · intro odd; obtain ⟨k,hk⟩ := odd; have mp : 0<m := by omega
    constructor
    · rintro ⟨pairs,halves⟩
      have first i (hi : i+1<m) : p (i+1)=r*p i := by
        by_cases ev : i%2=0
        · have index : 2*(i/2)=i := by omega
          simpa only [index] using pairs (i/2) (by omega)
        · have index : 2*((m+i)/2)=m+i := by omega
          have h := pairs ((m+i)/2) (by omega)
          rw [index,Nat.add_assoc,halves _ hi,halves i (by omega)] at h
          apply mul_left_cancel₀ ps.ne'; calc s*p (i+1)=r*(s*p i) := h
            _=s*(r*p i) := by ring
      have lower i (hi : i<m) : p i=p 0*r^i := by
        induction i with
        | zero => simp
        | succ j ih => rw [first j hi,ih (by omega),pow_succ]; ring
      have last : 2*k<m := by omega
      have crossing := pairs k (by omega); rw [←hk,lower _ last] at crossing
      have hm : p m=s*p 0 := by simpa using halves 0 mp
      have scale : s=r^m := by
        apply mul_right_cancel₀ p0.ne'; rw [←hm,crossing,hk,pow_succ]; ring
      refine ⟨scale,fun i hi => ?_⟩; by_cases a : i<m
      · exact lower i a
      · have id : i=m+(i-m) := by omega
        conv_lhs => rw [id,halves _ (by omega),lower _ (by omega),scale]
        conv_rhs => rw [id,pow_add]
        ring
    · rintro ⟨ss,rows⟩; constructor
      · intro j hj; rw [rows (2*j+1) (by omega),rows (2*j) (by omega),pow_succ]; ring
      · intro j hj; rw [rows (m+j) (by omega),rows j (by omega),ss,pow_add]; ring
  · intro n M q; have pos : 1<M := by dsimp only [M]; omega
    refine ⟨?_,?_,?_⟩
    · intro j _; dsimp only [q,M]; split_ifs <;> first | rfl | omega
    · intro j hj; dsimp only [q]; rw [ite_eq_right (show ¬ M+j<M by omega),ite_eq_left hj]; ring
    · rintro ⟨z,rows⟩; have a := rows 1 (by omega); have b := rows M (by omega)
      simp [q,pos,show 0<M by omega] at a b; subst z; norm_num at b

end InformationTheory
