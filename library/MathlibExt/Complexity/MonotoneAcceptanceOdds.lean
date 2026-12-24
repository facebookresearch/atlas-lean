/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private def mass {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) :=
  ∑ x : Fin n → Bool, (∏ i, if x i then p else 1-p) * (if f x then 1 else 0)

private lemma split_mass {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (p : ℝ) :
    mass f p = (1-p)*mass (fun x => f (Fin.cons false x)) p +
      p*mass (fun x => f (Fin.cons true x)) p := by
  unfold mass; let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← e.sum_comp, Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Bool.false_eq_true,ite_false,ite_true,mul_assoc, ← mul_sum]; exact add_comm ..

private lemma mass_zero (f : (Fin 0 → Bool) → Bool) (q : ℝ) :
    mass f q = if f default then 1 else 0 := by
  rw [mass,Fintype.sum_unique]; simp only [Fin.prod_univ_zero,one_mul]
  exact congrArg (fun x => if f x then (1:ℝ) else 0) (Subsingleton.elim _ _)

private lemma sandwich {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    mass f p ∈ Set.Icc 0 1 := by
  induction n with
  | zero => rw [mass_zero]; cases f default <;> norm_num
  | succ n ih =>
    rw [split_mass]; have H := ih (fun x => f (Fin.cons false x))
    have J := ih (fun x => f (Fin.cons true x))
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) H.1) (mul_nonneg hp.1 J.1),by
      linarith [mul_le_mul_of_nonneg_left H.2 (sub_nonneg.mpr hp.2),
        mul_le_mul_of_nonneg_left J.2 hp.1]⟩

private lemma slope {n : ℕ} (f : (Fin n → Bool) → Bool) (mono : Monotone f) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) : ∃ d, HasDerivAt (mass f) d p ∧
      mass f p*(1-mass f p) ≤ p*(1-p)*d := by
  induction n with
  | zero =>
    let a : ℝ := if f default then 1 else 0
    have eq : mass f=fun _ => a := by funext q; exact mass_zero f q
    refine ⟨0,eq ▸ hasDerivAt_const p a,?_⟩; rw [eq]; change a*(1-a)≤_; dsimp only [a]
    cases f default <;> norm_num
  | succ n ih =>
    let lo x := f (Fin.cons false x); let hi x := f (Fin.cons true x)
    have mono' b : Monotone (fun x => f (Fin.cons b x)) := fun x y h =>
      mono (Fin.cons_le_cons.mpr ⟨le_rfl,h⟩)
    obtain ⟨d0,H0,J0⟩ := ih lo (mono' false); obtain ⟨d1,H1,J1⟩ := ih hi (mono' true)
    let a := mass lo p; let b := mass hi p
    have diff : 0 ≤ b-a := by
      apply sub_nonneg.mpr; apply sum_le_sum; intro x _
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => by split <;> linarith [hp.1,hp.2])
      have le : lo x ≤ hi x := mono (Fin.cons_le_cons.mpr ⟨by decide,le_rfl⟩)
      cases u : lo x <;> cases v : hi x <;> norm_num
      exact absurd (u ▸ v ▸ le) (by decide)
    have diff1 : 0≤1-(b-a) := by linarith [(sandwich lo p hp).1,(sandwich hi p hp).2]
    have eq : mass f=fun q => (1-q)*mass lo q+q*mass hi q := funext (split_mass f)
    have idd : HasDerivAt (fun q : ℝ => q) 1 p := hasDerivAt_id p
    have H := (((hasDerivAt_const p (1:ℝ)).sub idd).mul H0).add (idd.mul H1)
    rw [eq]; refine ⟨_,H,?_⟩
    change ((1-p)*a+p*b)*(1-((1-p)*a+p*b)) ≤ p*(1-p)*(((0-1)*a+(1-p)*d0)+(1*b+p*d1))
    change a*(1-a)≤p*(1-p)*d0 at J0; change b*(1-b)≤p*(1-p)*d1 at J1
    nlinarith only [mul_le_mul_of_nonneg_left J0 (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left J1 hp.1,
      mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (mul_nonneg diff diff1)]

/-- **Acceptance odds of a monotone rule grow at least as fast as the input odds.**
Let a Boolean rule on $n$ bits be monotone in every coordinate, with false below true.
Let $F(p)$ be its probability of accepting when the bits are independent and each is
true with probability $p$. Then $F(p)(1-F(p))\le p(1-p)F'(p)$ for $0<p<1$.
For $0<p\le q<1$, the ratio of acceptance odds to input odds cannot decrease between
$p$ and $q$. The conclusion uses cross multiplication, so constant rules are included.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Exercise 8.29(a), displayed differential inequality, pp. 238–239. The
exercise asks for the displayed differential inequality for a nonconstant monotone function. The
integrated, cross-multiplied odds comparison including constant rules is proved here. -/
theorem monotone_acceptance_odds {n : ℕ} (f : (Fin n → Bool) → Bool) (mono : Monotone f) :
    let F := fun (p : ℝ) => ∑ x : Fin n → Bool,
      (∏ i, if x i then p else 1-p) * (if f x then 1 else 0)
    (∀ p ∈ Set.Ioo 0 1, F p*(1-F p) ≤ p*(1-p)*deriv F p) ∧
      ∀ p q : ℝ, 0 < p → p ≤ q → q < 1 →
        F p*(1-F q)*(1-p)*q ≤ F q*(1-F p)*(1-q)*p := by
  intro F
  constructor
  · intro p hp; obtain ⟨d,H,h⟩ := slope f mono p ⟨hp.1.le,hp.2.le⟩
    change _≤_*deriv (mass f) p; rw [H.deriv]; exact h
  let num p := (1-p)*F p; let den p := num p+p*(1-F p)
  have pos p (hp : p ∈ Set.Ioo 0 1) : 0<den p := by
    have I := sandwich f p ⟨hp.1.le,hp.2.le⟩; change 0≤F p ∧ F p≤1 at I
    dsimp only [den,num]; by_cases z : F p=0
    · simpa [z] using hp.1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hp.2) (lt_of_le_of_ne I.1 (Ne.symm z)))
        (mul_nonneg hp.1.le (sub_nonneg.mpr I.2))
  have good p (hp : p ∈ Set.Ioo 0 1) : ∃ v, HasDerivAt (fun t => num t/den t) v p ∧ 0 ≤ v := by
    obtain ⟨d,H,rate⟩ := slope f mono p ⟨hp.1.le,hp.2.le⟩; change HasDerivAt F d p at H
    change F p*(1-F p)≤p*(1-p)*d at rate
    have I : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id p
    have J := ((hasDerivAt_const p (1:ℝ)).sub I).mul H
    have K := J.add (I.mul ((hasDerivAt_const p (1:ℝ)).sub H))
    refine ⟨_,J.div K (pos p hp).ne',div_nonneg ?_ (sq_nonneg _)⟩
    change 0 ≤ ((0-1)*F p+(1-p)*d)*((1-p)*F p+p*(1-F p)) -
      (1-p)*F p*(((0-1)*F p+(1-p)*d)+(1*(1-F p)+p*(0-d)))
    nlinarith only [rate]
  have inc : MonotoneOn (fun t => num t/den t) (Set.Ioo (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo ..)
    · exact fun p hp => (good p hp).choose_spec.1.continuousAt.continuousWithinAt
    · intro p hp
      exact (good p (interior_subset hp)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro p hp; obtain ⟨v,H,h⟩ := good p (interior_subset hp); rw [H.deriv]; exact h
  intro p q hP le hQ; have pa : p∈Set.Ioo 0 1 := ⟨hP,le.trans_lt hQ⟩
  have qa : q∈Set.Ioo 0 1 := ⟨hP.trans_le le,hQ⟩
  have h := (div_le_div_iff₀ (pos p pa) (pos q qa)).mp (inc pa qa le)
  dsimp only [num,den] at h; linarith only [h]

end MathlibExt.Complexity
