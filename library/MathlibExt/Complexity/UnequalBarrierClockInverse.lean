/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private def hit (p : ℝ) : ℕ → ℕ → ℕ → ℝ
  | _,0,_ => 1
  | _,_+1,0 => 1
  | 0,_+1,_+1 => 0
  | n+1,a+1,b+1 => p*hit p n a (b+2)+(1-p)*hit p n (a+2) b

/-- **An exit clock identifies unequal barriers without observing the direction of exit.**
A nearest-neighbor walk takes independent steps toward the initially nearer boundary
with fixed probability $0<p<1$ and toward the other boundary otherwise. The exit-time
distribution alone identifies $p$ and the two
ordered positive distances, provided that they differ. Moving the far boundary outward
has no effect before that boundary can first be reached. At its first possible step
the exact change in the exit CDF is a straight-run probability, even when the nearer
boundary has already been accessible for many steps.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.22, p. 374, asks about the mean duration to either barrier
for a fair walk. The stopped-walk clock inverse for unequal barriers is proved here. -/
theorem unequal_barrier_clock_inverse (a b : ℕ) (p : ℝ) (pa : 0 < a) (ab : a < b)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    let F := Nat.rec (motive := fun _ => ℕ → ℕ → ℝ)
      (fun i j : ℕ => if i=0 ∨ j=0 then (1:ℝ) else 0)
      (fun _ f i j => if i=0 ∨ j=0 then 1 else p*f (i-1) (j+1)+(1-p)*f (i+1) (j-1))
    (∀ n<a,F n a b=0) ∧ F a a b=p^a ∧
      (∀ B>b,(∀ n<b,F n a b=F n a B) ∧ F b a b-F b a B=(1-p)^b) ∧
      ∀ A B : ℕ,0<A → A<B → ∀ q∈Ioo (0:ℝ) 1,
        let G := Nat.rec (motive := fun _ => ℕ → ℕ → ℝ)
          (fun i j : ℕ => if i=0 ∨ j=0 then (1:ℝ) else 0)
          (fun _ f i j => if i=0 ∨ j=0 then 1 else q*f (i-1) (j+1)+(1-q)*f (i+1) (j-1))
        (∀ n,F n a b=G n A B) ↔ a=A ∧ b=B ∧ p=q := by
  intro F
  let C (q : ℝ) := Nat.rec (motive := fun _ => ℕ → ℕ → ℝ)
      (fun i j : ℕ => if i=0 ∨ j=0 then (1:ℝ) else 0)
    (fun _ f i j => if i=0 ∨ j=0 then 1 else q*f (i-1) (j+1)+(1-q)*f (i+1) (j-1))
  have recEq q n i j : C q n i j=hit q n i j := by
    induction n generalizing i j with
    | zero => cases i <;> cases j <;> simp [C,hit]
    | succ n ih =>
      cases i with
      | zero => simp [C,hit]
      | succ i => cases j with
        | zero => simp [C,hit]
        | succ j => change q*C q n i (j+2)+(1-q)*C q n (i+2) j=_; rw [ih,ih,hit]
  have zero (q : ℝ) n i j (hi : n < i) (hj : n < j) : hit q n i j=0 := by
    induction n generalizing i j with
    | zero => cases i <;> cases j <;> simp_all [hit]
    | succ n ih => cases i <;> cases j <;> try omega
                   rw [hit,ih _ _ (by omega) (by omega),ih _ _ (by omega) (by omega)]; ring
  have first q n j (le : n < j) : hit q n n j=q^n := by
    induction n generalizing j with
    | zero => simp [hit]
    | succ n ih => cases j with
      | zero => omega
      | succ j => rw [hit,ih _ (by omega),zero _ _ _ _ (by omega) (by omega),pow_succ]; ring
  have far q n i j B (l : n < j) (r : n<B) : hit q n i j=hit q n i B := by
    induction n generalizing i j B with
    | zero => cases i <;> cases j <;> cases B <;> simp_all [hit]
    | succ n ih => cases i with
      | zero => simp [hit]
      | succ i => cases j <;> cases B <;> try omega
                  rw [hit,hit]; congr 1 <;> congr 1 <;> apply ih <;> omega
  have border q j i B (pi : 0 < i) (lt : j<B) : hit q j i j-hit q j i B=(1-q)^j := by
    induction j generalizing i B with
    | zero => cases i <;> cases B <;> simp_all [hit]
    | succ j ih => cases i with
      | zero => omega
      | succ i => cases B with
        | zero => omega
        | succ B => rw [hit,hit,far _ j i (j+2) (B+2) (by omega) (by omega)]
                    linear_combination (1-q)*(ih (i+2) B (by omega) (by omega))
  change (∀ n<a,C p n a b=0) ∧ C p a a b=p^a ∧ _
  refine ⟨fun n h => (recEq ..).trans (zero p n a b h (h.trans ab)),
    (recEq ..).trans (first p a b ab),?_,?_⟩
  · intro B h; change (∀ n<b,C p n a b=C p n a B) ∧ C p b a b-C p b a B=_
    simp_rw [recEq]; exact ⟨fun n l => far _ _ _ _ _ l (l.trans h),border _ _ _ _ pa h⟩
  · intro A B pos lt q pq G; constructor
    · intro equal; have h n : hit p n a b=hit q n A B := by rw [←recEq,←recEq]; exact equal n
      have dist : a=A := by
        rcases lt_trichotomy a A with l|e|l
        · have E := h a; rw [first p a b ab,zero _ _ _ _ l (l.trans lt)] at E
          exact ((pow_pos hp.1 _).ne' E).elim
        · exact e
        · have E := h A; rw [first q A B lt,zero _ _ _ _ l (l.trans ab)] at E
          exact ((pow_pos pq.1 _).ne' E.symm).elim
      subst A; have rates := h a; rw [first _ _ _ ab,first _ _ _ lt] at rates
      have eqp : p=q := (pow_left_inj₀ hp.1.le pq.1.le pa.ne').mp rates
      subst q; refine ⟨rfl,?_,rfl⟩; rcases lt_trichotomy b B with l|e|l
      · have E := border p b a B pa l; rw [h b,sub_self] at E
        exact ((pow_pos (sub_pos.mpr hp.2) _).ne' E.symm).elim
      · exact e
      · have E := border p B a b pa l; rw [←h B,sub_self] at E
        exact ((pow_pos (sub_pos.mpr hp.2) _).ne' E.symm).elim
    · rintro ⟨rfl,rfl,rfl⟩; exact fun _ => rfl

end MathlibExt.Probability
