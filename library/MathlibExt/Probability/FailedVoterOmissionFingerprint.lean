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
# Reliability identification from optimal omission under a named fault

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent votes, pp. 22–23. Vadhan uses majority voting with independent repetitions.
The four-voter omission design, named fault and inverse from its optimum are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FailedVoterOmissionFingerprint

/-- **Guaranteed success after omitting one voter and suffering one named fault.**
There are two voters of reliability $p$ and two of reliability $q$. The omission
law assigns them probabilities $a,b,c,d$ in order. The adversary forces one voter
to be wrong before the omitted name is drawn. The omission draw is independent of
the honest votes, so conditional on the omission their success probabilities remain
$p$ or $q$. For each possible fault, condition on the omittee and take the majority
of the three remaining independent voters.
The minimum of the four conditional success probabilities is the guarantee.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent votes, pp. 22–23. Vadhan uses majority of independent answers. The
precommitted named fault and random four-to-three omission game are defined here. -/
def guarantee (p q a b c d : ℝ) :=
  let row := fun p q x y z : ℝ ↦ (x+y)*q^2+z*p*q+x*(2*p*q*(1-q))
  min (min (row p q a b (c+d)) (row p q b a (c+d)))
    (min (row q p c d (a+b)) (row q p d c (a+b)))

private theorem curve (p q P Q z : ℝ) (pos : p ∈ Set.Ioo (0 : ℝ) 1 ∧ q ∈ Set.Ioo (0 : ℝ) 1)
    (other : P ∈ Set.Ioo (0 : ℝ) 1 ∧ Q ∈ Set.Ioo (0 : ℝ) 1) (pz : z ∈ Set.Ioo (0 : ℝ) 1)
    (one : z * (q ^ 2 * (1 - p)) = (1 - z) * (p ^ 2 * (1 - q)))
    (two : z * (Q ^ 2 * (1 - P)) = (1 - z) * (P ^ 2 * (1 - Q)))
    (lt : p < P) : p * q + z * q ^ 2 * (1 - p) < P * Q + z * Q ^ 2 * (1 - P) := by
  have sq := sq_lt_sq' (by linarith only [pos.1.1,other.1.1] : -P<p) lt
  have qq : q<Q := by
    by_contra! le
    have cmp := sq_le_sq' (by linarith only [pos.2.1,other.2.1] : -q≤Q) le
    have left := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left (sub_lt_sub_left lt 1) (sq_pos_of_pos other.2.1)) pz.1
    have weak := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right cmp (sub_nonneg.mpr pos.1.2.le)) pz.1.le
    have high := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right sq.le (sub_nonneg.mpr pos.2.2.le))
      (sub_nonneg.mpr pz.2.le)
    have high' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left le 1) (sq_nonneg P))
      (sub_nonneg.mpr pz.2.le)
    nlinarith only [one,two,left,weak,high,high']
  have factor : 0<q*(1-z*q) := mul_pos pos.2.1
    (by nlinarith only [mul_pos pz.1 (sub_pos.mpr pos.2.2),pz.2])
  have a := mul_pos (sub_pos.mpr lt) factor
  have b := mul_pos other.1.1 (sub_pos.mpr qq)
  have c := mul_pos (mul_pos pz.1 (sub_pos.mpr other.1.2))
    (sub_pos.mpr (sq_lt_sq' (by linarith only [pos.2.1,other.2.1]) qq))
  nlinarith only [a,b,c]

/-- **The best omission lottery is unique. Its first-bank mass and its value together
identify the ordered reliabilities.**
Each bank has two equally reliable voters and the reliabilities are interior. The
unique optimal lottery gives half of $z$ to each first-bank voter and half of
$1-z$ to each second-bank voter, with $z$ as displayed. If another pair of
reliabilities has the same optimizing bank mass and the same guaranteed success,
it is the original ordered pair. No isolated voter-success rates are observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent votes, pp. 22–23. Vadhan amplifies by independent repetition. The four-voter
robust omission optimizer and its inverse policy-and-value fingerprint are derived here. -/
theorem fingerprint (p q : ℝ) (pos : p ∈ Set.Ioo (0 : ℝ) 1 ∧ q ∈ Set.Ioo (0 : ℝ) 1) :
    let x := fun p q : ℝ ↦ p^2*(1-q)/(p^2*(1-q)+q^2*(1-p))
    let V := fun p q : ℝ ↦ p*q+x p q*q^2*(1-p)
    let z := x p q; let hit := V p q
    (0<z ∧ z<1 ∧ guarantee p q (z/2) (z/2) ((1-z)/2) ((1-z)/2)=hit) ∧
      (∀ a b c d : ℝ,0≤a → 0≤b → 0≤c → 0≤d → a+b+c+d=1 → guarantee p q a b c d≤hit ∧
        (guarantee p q a b c d=hit ↔ a=z/2 ∧ b=z/2 ∧ c=(1-z)/2 ∧ d=(1-z)/2)) ∧
      ∀ P Q : ℝ,P∈Set.Ioo (0:ℝ) 1 → Q∈Set.Ioo (0:ℝ) 1 →
        (x P Q=z ∧ V P Q=hit ↔ P=p ∧ Q=q) := by
  intro x V z hit
  have balance p q (ok : p∈Set.Ioo (0:ℝ) 1 ∧ q∈Set.Ioo (0:ℝ) 1) :
      x p q∈Set.Ioo (0:ℝ) 1 ∧ x p q*(q^2*(1-p))=(1-x p q)*(p^2*(1-q)) := by
    have a := mul_pos (sq_pos_of_pos ok.1.1) (sub_pos.mpr ok.2.2)
    have b := mul_pos (sq_pos_of_pos ok.2.1) (sub_pos.mpr ok.1.2); have den := add_pos a b
    refine ⟨⟨div_pos a den,(div_lt_one den).mpr (by linarith only [b])⟩,?_⟩
    dsimp only [x]; field_simp; ring
  obtain ⟨pz,bal⟩ := balance p q pos; change z*(q^2*(1-p))=(1-z)*(p^2*(1-q)) at bal
  have val : hit=p*q+z*(q^2*(1-p)) := by dsimp only [hit,V,z]; ring
  have best : guarantee p q (z/2) (z/2) ((1-z)/2) ((1-z)/2)=hit := by
    dsimp only [guarantee]; rw [min_self,min_self]; apply min_eq_iff.mpr
    have l : (z/2+z/2)*q^2+((1-z)/2+(1-z)/2)*p*q+z/2*(2*p*q*(1-q))=hit := by linear_combination -val
    have r : ((1-z)/2+(1-z)/2)*p^2+(z/2+z/2)*q*p+(1-z)/2*(2*q*p*(1-p))=hit := by
      linear_combination -val-bal
    rw [l,r]; simp
  refine ⟨⟨pz.1,pz.2,best⟩,?_,?_⟩
  · intro a b c d _ _ _ _ norm
    have uniq (e : hit≤guarantee p q a b c d) : a=z/2 ∧ b=z/2 ∧ c=(1-z)/2 ∧ d=(1-z)/2 := by
      dsimp only [guarantee] at e; simp only [le_min_iff] at e
      obtain ⟨⟨ea,eb⟩,ec,ed⟩ := e
      have gA : z*(q^2*(1-p))≤(a+b)*(q^2*(1-p)) := by
        nlinarith only [ea,eb,val,congrArg (fun t : ℝ ↦ t*p*q) norm]
      have gB : (1-z)*(p^2*(1-q))≤(c+d)*(p^2*(1-q)) := by
        nlinarith only [ec,ed,val,bal,congrArg (fun t : ℝ ↦ t*p*q) norm]
      have la := le_of_mul_le_mul_right gA (mul_pos (sq_pos_of_pos pos.2.1) (sub_pos.mpr pos.1.2))
      have lb := le_of_mul_le_mul_right gB (mul_pos (sq_pos_of_pos pos.1.1) (sub_pos.mpr pos.2.2))
      have ha : a+b=z := by linarith only [la,lb,norm]
      have hb : c+d=1-z := by linarith only [la,lb,norm]
      rw [add_comm b a] at eb; rw [add_comm d c] at ed
      rw [ha,hb] at ea eb ec ed
      have low s (e : hit≤z*q^2+(1-z)*p*q+s*(2*p*q*(1-q))) : z/2≤s := by
        apply le_of_mul_le_mul_right (a:=2*p*q*(1-q)) _ (by
          have := pos.1.1; have := pos.2.1
          have h := sub_pos.mpr pos.2.2; positivity)
        linarith only [e,val]
      have high s (e : hit≤(1-z)*p^2+z*q*p+s*(2*q*p*(1-p))) : (1-z)/2≤s := by
        apply le_of_mul_le_mul_right (a:=2*q*p*(1-p)) _ (by
          have := pos.1.1; have := pos.2.1
          have h := sub_pos.mpr pos.1.2; positivity)
        linarith only [e,val,bal]
      exact ⟨by linarith only [low a ea,low b eb,ha],by linarith only [low a ea,low b eb,ha],
        by linarith only [high c ec,high d ed,hb],by linarith only [high c ec,high d ed,hb]⟩
    refine ⟨le_of_not_gt (fun e ↦ ?_),fun e ↦ uniq e.ge,?_⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := uniq e.le; exact e.ne best.symm
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact best
  · intro P Q pp qq; constructor
    · rintro ⟨pol,eq⟩; have b := (balance P Q ⟨pp,qq⟩).2; rw [pol] at b
      change P*Q+x P Q*Q^2*(1-P)=p*q+z*q^2*(1-p) at eq; rw [pol] at eq
      rcases lt_trichotomy p P with lt|rfl|gt
      · exact ((curve p q P Q z pos ⟨pp,qq⟩ pz bal b lt).ne eq.symm).elim
      · have same : q=Q := by
          rcases lt_trichotomy q Q with lt|rfl|gt
          · have sq := sq_lt_sq' (by linarith only [pos.2.1,qq.1]) lt
            nlinarith only [b,bal,mul_pos (mul_pos pz.1 (sub_pos.mpr pp.2)) (sub_pos.mpr sq),
              mul_pos (mul_pos (sub_pos.mpr pz.2) (sq_pos_of_pos pp.1)) (sub_pos.mpr lt)]
          · rfl
          · have sq := sq_lt_sq' (by linarith only [pos.2.1,qq.1]) gt
            nlinarith only [b,bal,mul_pos (mul_pos pz.1 (sub_pos.mpr pp.2)) (sub_pos.mpr sq),
              mul_pos (mul_pos (sub_pos.mpr pz.2) (sq_pos_of_pos pp.1)) (sub_pos.mpr gt)]
        exact ⟨rfl,same.symm⟩
      · exact ((curve P Q p q z ⟨pp,qq⟩ pos pz b bal gt).ne eq).elim
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Probability.FailedVoterOmissionFingerprint
