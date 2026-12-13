/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Minority-bucket reports across sample sizes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers collisions in static hashing. The
role-blind rare-label detector and its three-versus-four arity identifiability threshold are
derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FourArityMinorityBucketReads

/-- **Arity-normalized minority report masses for a named unordered bucket pair.**
For $n=3,4,5,6$, draw $n$ addresses independently with replacement from a common law
assigning the two distinct addresses probabilities $x$ and $y$. Put $s=x+y$ and $p=xy$.
Retain the sample when
one address occurs once and the other $n-1$ times. The common reporting gain is $g$.
After dividing by $n$ the report is $gp(x^{n-2}+y^{n-2})$. The four outputs are
written in terms of the unordered masses, not the unknown majority role.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes collisions in static hash addressing. The
role-blind minority reports at four arities are defined here. -/
def scan (s p g : ℝ) := (g*p*s,g*p*(s^2-2*p),g*p*(s^3-3*s*p),g*p*(s^4-4*s^2*p+2*p^2))

/-- **The fourth arity separates the two branches left by three minority reads.**
Use positive sums, products and gains with nonnegative mass discriminants. The two
ratios $c,d$ of the second and third reads to the first determine at most two candidate
sums, subject to feasibility:
the reference sum and $3c-s$. At either sum the product is forced and the first read
fixes the gain. A fourth reading always decides, including for two equal masses.
The last clause exhibits two interior sum/product pairs that agree on the first three
reads with different gains, so the shorter experiment is genuinely ambiguous.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses collisions between addresses. The finite-arity
calibration, exact twin relation and failure of three arities are derived here. -/
theorem distinguish (s p g S P G : ℝ) (left : 0 < s ∧ 0 < p ∧ 0 < g ∧ 4 * p ≤ s ^ 2)
    (right : 0 < S ∧ 0 < P ∧ 0 < G ∧ 4 * P ≤ S ^ 2) :
    let first := fun s p g ↦ let z := scan s p g; (z.1,z.2.1,z.2.2.1)
    let c := (s^2-2*p)/s; let d := s^2-3*p
    (first S P G=first s p g ↔ G*P*S=g*p*s ∧ S^2-3*P=d ∧ (S=s ∨ S=3*c-s)) ∧
      (scan S P G=scan s p g ↔ S=s ∧ P=p ∧ G=g) ∧
      first (2/5) (3/100) (49/100)=first (7/20) (7/400) (24/25) := by
  intro first c d; obtain ⟨ps,pp,pg,bound⟩ := left; obtain ⟨pS,pP,pG,bound'⟩ := right
  have ch : c*s=s^2-2*p := div_mul_cancel₀ _ ps.ne'
  have root : s^2-3*c*s+2*d=0 := by dsimp [d]; linear_combination -3*ch
  have fit : first S P G=first s p g ↔ G*P*S=g*p*s ∧ S^2-3*P=d ∧ (S=s ∨ S=3*c-s) := by
    simp only [first,scan,Prod.mk.injEq]; constructor
    · rintro ⟨h,k,v⟩
      have r : c*S=S^2-2*P := by
        apply mul_left_cancel₀ (mul_ne_zero pG.ne' pP.ne'); linear_combination c*h-k+g*p*ch
      have t : S^2-3*P=d := by
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero pG.ne' pP.ne') pS.ne')
        dsimp only [d]; linear_combination v-(s^2-3*p)*h
      have twin : (S-s)*(S-(3*c-s))=0 := by linear_combination -3*r-2*t-root
      refine ⟨h,t,?_⟩; rcases mul_eq_zero.mp twin with z|z
      · exact .inl (sub_eq_zero.mp z)
      · exact .inr (sub_eq_zero.mp z)
    · rintro ⟨h,k,branch⟩
      have twin : (S-s)*(S-(3*c-s))=0 := by rcases branch with e|e <;> rw [e] <;> ring
      have r : c*S=S^2-2*P := by linear_combination -(twin+root+2*k)/3
      refine ⟨h,?_,?_⟩
      · linear_combination c*h-G*P*r+g*p*ch
      · dsimp only [d] at k; linear_combination (s^2-3*p)*h+G*P*S*k
  refine ⟨fit,?_,by norm_num [first,scan]⟩
  constructor
  · intro obs; have z := obs; simp only [scan,Prod.mk.injEq] at z; obtain ⟨h,k,t,v⟩ := z
    have f : first S P G=first s p g := by simpa [first,scan] using And.intro h (And.intro k t)
    obtain ⟨_,dS,branch⟩ := fit.mp f
    have cS : c*S=S^2-2*P := by
      apply mul_left_cancel₀ (mul_ne_zero pG.ne' pP.ne'); linear_combination c*h-k+g*p*ch
    have rela (x y : ℝ) (e : c*x=x^2-2*y) (f : x^2-3*y=d) :
        x^4-4*x^2*y+2*y^2=x*((d-c^2)*x+c*d) := by
      linear_combination (c*x+y)*e+(x^2+c*x)*f
    have e := rela s p ch rfl; have E := rela S P cS dS; rw [e,E] at v
    have sep : (d-c^2)*(S-s)=0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero pG.ne' pP.ne') pS.ne')
      linear_combination v-((d-c^2)*s+c*d)*h
    have sum : S=s := by
      rcases mul_eq_zero.mp sep with flat|same
      · rcases branch with same|same
        · exact same
        · have disc : p*(s^2-4*p)=0 := by
            dsimp only [d] at flat; linear_combination s^2*flat+(c*s+s^2-2*p)*ch
          have eq := (mul_eq_zero.mp disc).resolve_left pp.ne'
          have center : 2*c=s := by apply mul_right_cancel₀ ps.ne'; linear_combination 2*ch+eq
          nlinarith only [same,center,cS,pP]
      · exact sub_eq_zero.mp same
    subst S; have pr : P=p := by dsimp [d] at dS; linarith only [dS]
    subst P; exact ⟨rfl,rfl,mul_right_cancel₀ pp.ne' (mul_right_cancel₀ ps.ne' h)⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Combinatorics.FourArityMinorityBucketReads
