/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic

/-!
# Coupling at the last two sampler leaves

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41. Vadhan asks how sampling a uniform integer compares with reading random
bits. Here one bit-reading schedule serves two requested output events.
-/

@[expose] public section
namespace MathlibExt.Probability.LastLeafDyadicCoupling

/-- **Binary count of the early stopping tickets, listed from lightest to heaviest.**
In a finite fair-bit sampler with one continuing prefix, each earlier stop
has twice the final leaf mass or a successive doubling of it. In units of
twice a last leaf, an early binary request therefore has these place values.
The two equally weighted last leaves are not part of this list.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41. Vadhan asks how to sample finite choices from fair bits. Here two
requests must use one stopping schedule and may differ on their output bits. -/
abbrev digits : List Bool → ℕ := MetaMathlibExt.TM2Recursive.bitsVal

private theorem unique {s t : List Bool} (len : s.length = t.length) (eq : digits s = digits t)
    : s = t := by
  induction s generalizing t with
  | nil => simpa using len.symm
  | cons b s ih =>
    cases t with
    | nil => simp at len
    | cons c t =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      cases b <;> cases c <;>
        simp only [digits, MetaMathlibExt.TM2Recursive.bitsVal, List.foldr_cons,
          cond_false, cond_true] at eq <;>
        first
        | exact congrArg _ (ih len (by unfold digits MetaMathlibExt.TM2Recursive.bitsVal; omega))
        | omega

/-- **Odd dyadic marginals leave exactly two adjacent joint-success counts.**
Fix two equally long lists of early success bits. Prescribe the named success
counts as twice their binary values plus one, in units of a final leaf. A
competitor has that same number of early stops and a single joint bit pair
at each of the last two leaves. Matching the named counts forces both early
lists individually and exactly one final success for each request. Across all
such couplings the joint-success count is twice the binary value of the
early coordinatewise conjunction, with either zero or one further ticket.
Both endpoints occur, also when the early lists are empty. No independence
of the requests' output bits is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41. Vadhan compares sources of random choices. This characterization
imposes common early stopping and exact odd marginals, not just a target law for one output. -/
theorem twoCounts (a b : List Bool) (ab : a.length = b.length) :
    let count := fun (s : List Bool) (l r : Bool) ↦ 2*digits s+l.toNat+r.toNat
    let joint := fun (u v : List Bool) (l r L R : Bool) ↦ count (List.zipWith (· && ·) u v) (l
        && L) (r && R)
    let base := 2*digits (List.zipWith (· && ·) a b)
    (∀ (u v : List Bool) (l r L R : Bool),u.length=a.length → v.length=u.length →
      count u l r=2*digits a+1 → count v L R=2*digits b+1 → u=a ∧ v=b ∧ l≠r ∧ L≠R) ∧
    ∀ z : ℕ,(∃ (u v : List Bool) (l r L R : Bool),u.length=a.length ∧ v.length=u.length ∧
      count u l r=2*digits a+1 ∧ count v L R=2*digits b+1 ∧ joint u v l r L R=z) ↔ z=base ∨
          z=base+1 := by
  intro count joint base
  have one (s t : List Bool) (l r : Bool) (size : s.length=t.length) (h : count s l r=2*digits
      t+1) :
      s=t ∧ l≠r := by
    cases l <;> cases r <;> simp only [count,Bool.toNat_false,Bool.toNat_true] at h <;>
      first | exact ⟨unique size (by omega),by decide⟩ | omega
  have both (u v : List Bool) (l r L R : Bool) (h : u.length=a.length) (k : v.length=u.length)
      (c : count u l r=2*digits a+1) (d : count v L R=2*digits b+1) :=
    And.intro (one u a l r h c) (one v b L R (k.trans (h.trans ab)) d)
  constructor
  · intro u v l r L R h k c d; obtain ⟨⟨s,x⟩,⟨t,y⟩⟩ := both u v l r L R h k c d
    exact ⟨s,t,x,y⟩
  · intro z; constructor
    · rintro ⟨u,v,l,r,L,R,h,k,c,d,j⟩; obtain ⟨⟨rfl,x⟩,⟨rfl,y⟩⟩ := both u v l r L R h k c d
      subst z
      cases l <;> cases r <;> cases L <;> cases R <;> first | contradiction | simp
          [joint,base,count]
    · rintro (rfl|rfl)
      · exact ⟨a,b,true,false,false,true,rfl,ab.symm,by simp [count],by simp [count],by simp
          [joint,count,base]⟩
      · exact ⟨a,b,true,false,true,false,rfl,ab.symm,by simp [count],by simp [count],by simp
          [joint,count,base]⟩

/-- **The same odd marginal can require three unresolved prefixes for the joint output.**
Take four joint leaf counts $M-1,M-2,M-2,M+5$ in a tree with $4M$ leaves,
where $M$ is a power of two in the sampler interpretation. Both binary
marginals then have success count $2M-3$ if success names the first row or
column. At every cutoff with block size $D$ dividing $M$ and $D>5$, the
joint law leaves three full blocks' worth of tickets outside the per-cell
whole-block quotas; the single marginal leaves only one. Thus at least two
extra prefixes must still be live at every such cutoff, not just at the
final split. The integer identity does not require powers of two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41. Vadhan asks about drawing finite choices from bits. A prescribed
dependence can defeat simultaneous early stopping across many depths despite unchanged marginal
counts. -/
theorem backlog (D k : ℕ) (width : 5 < D) (scale : 0 < k) :
    let M := D*k
    (M-1)%D+(M-2)%D+(M-2)%D+(M+5)%D=3*D ∧
      (2*M-3)%D+(2*M+3)%D=D := by
  intro M
  have shift (a : ℕ) (ha : 0<a) (lt : a<D) (j : ℕ) (pj : 0<j) : (D*j-a)%D=D-a := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pj.ne'
    rw [Nat.mul_succ,show D*l+D-a=D*l+(D-a) by omega,Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have add (a j : ℕ) (lt : a<D) : (D*j+a)%D=a := by
    rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lt]
  dsimp [M]
  rw [shift 1 (by decide) (by omega) k scale,shift 2 (by decide) (by omega) k scale,add 5 k width,
    show 2*(D*k)=D*(2*k) by ring,shift 3 (by decide) (by omega) (2*k) (by omega),
    add 3 _ (by omega)]
  omega

end MathlibExt.Probability.LastLeafDyadicCoupling
