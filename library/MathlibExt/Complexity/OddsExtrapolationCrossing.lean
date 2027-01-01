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
open Finset
open scoped BigOperators

/-- **A two-stratum odds fit switches bounding direction at its calibration exposure.**
There are finitely many latent strata, each starting with positive odds. Record its pooled mean
odds, mean reciprocal odds and no-event share at one positive odds multiplier. If these agree
with a proposed two-stratum fit, that fit bounds every extrapolated no-event share, in opposite
directions below and above the measured multiplier. Equality even once off calibration forces
all positive-mass strata onto the fitted pair. The exact error prices dispersion away from both
fitted odds. A single failed extrapolation certifies positive source mass in all three gaps cut
out by the fitted pair.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies averaging over a finite population. The
two-stratum extrapolation certificate is proved here. -/
theorem odds_extrapolation_crossing {I : Type*} [Fintype I] (p x : I → ℝ)
    (pos : ∀ i, 0 < p i ∧ 0 < x i) (unit : ∑ i, p i = 1) (a b w s : ℝ)
    (pa : 0 < a) (ab : a < b) (ps : 0 < s) :
    let E := fun (f : ℝ → ℝ) => ∑ i,p i*f (x i)
    let H := fun (f : ℝ → ℝ) => w*f a+(1-w)*f b
    let Z := fun t y : ℝ => 1/(1+t*y)
    E id=H id → E (fun y => 1/y)=H (fun y => 1/y) → E (Z s)=H (Z s) →
      ∀ t>0,(E (Z t)-H (Z t))*((1+t*a)*(1+t*b))^2=
        t^2*(s-t)*E (fun y => ((y-a)*(y-b))^2/(y*(1+s*y)*(1+t*y))) ∧
          (s≠t → (E (Z t)=H (Z t) ↔ ∀ i,x i=a ∨ x i=b)) ∧
          (E (Z t)≠H (Z t) → (∃ i,x i<a) ∧ (∃ j,a<x j ∧ x j<b) ∧ ∃ k,b<x k) := by
  intro E H Z mean reci base t pt; have pb := pa.trans ab
  let L := fun (f : ℝ → ℝ) => E f-H f
  let v := fun y : ℝ => 1/(y*(1+s*y))
  have add (f g : ℝ → ℝ) : L (fun y => f y+g y)=L f+L g := by
    dsimp only [L,E,H]; simp_rw [mul_add,sum_add_distrib]; ring
  have mul c (f : ℝ → ℝ) : L (fun y => c*f y)=c*L f := by
    dsimp only [L,E,H]
    simp_rw [show ∀ i,p i*(c*f (x i))=c*(p i*f (x i)) from fun _ => by ring,←mul_sum]; ring
  have congr (f g : ℝ → ℝ) (h : ∀ y>0,f y=g y) : L f=L g := by
    dsimp only [L,E,H]; rw [h a pa,h b pb]; congr 1; apply sum_congr rfl; intro i _
    rw [h _ (pos i).2]
  have cn : L (fun _ => 1)=0 := by dsimp only [L,E,H]; simp [unit]
  let M := fun (j : ℕ) => L fun y => v y*y^j
  have m1 : M 1=0 := by
    exact (congr (fun y => v y*y^1) (Z s) (fun y py => by dsimp only [v,Z]; field_simp)).trans
      (sub_eq_zero.mpr base)
  have m0 : M 0=0 := by
    have h := congr (fun y => v y*y^0+s*(v y*y)) (fun y => 1/y) (by
      intro y py; dsimp only [v]; field_simp)
    rw [add (fun y => v y*y^0) (fun y => s*(v y*y)),mul s (fun y => v y*y)] at h
    have zr : L (fun y => 1/y)=0 := sub_eq_zero.mpr reci
    rw [zr] at h
    have n : L (fun y => v y*y)=0 := by simpa only [M,pow_one] using m1
    simpa only [n,mul_zero,add_zero,M] using h
  have m2 : M 2=0 := by
    have h := congr (fun y => v y*y^1+s*(v y*y^2)) (fun _ => 1) (by
      intro y py; dsimp only [v]; field_simp)
    rw [add (fun y => v y*y^1) (fun y => s*(v y*y^2)),mul s (fun y => v y*y^2),cn] at h
    change M 1+s*M 2=0 at h; rw [m1,zero_add] at h; exact (mul_eq_zero.mp h).resolve_left ps.ne'
  have m3 : M 3=0 := by
    have h := congr (fun y => v y*y^2+s*(v y*y^3)) id (by intro y py; dsimp only [v,id]; field_simp)
    rw [add (fun y => v y*y^2) (fun y => s*(v y*y^3)),mul s (fun y => v y*y^3)] at h
    have zm : L id=0 := sub_eq_zero.mpr mean
    rw [zm] at h; change M 2+s*M 3=0 at h; rw [m2,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left ps.ne'
  let T := fun (j : ℕ) => L fun y => v y*y^j*Z t y
  have step j : T j+t*T (j+1)=M j := by
    dsimp only [T,M]; simp_rw [←mul,←add]
    apply congr (fun y => v y*y^j*Z t y+t*(v y*y^(j+1)*Z t y)) (fun y => v y*y^j)
    intro y py; dsimp only [Z]; field_simp; rw [pow_succ]; ring
  have read : L (Z t)=T 1+s*T 2 := by
    dsimp only [T]; simp_rw [←mul,←add]
    apply congr (Z t) (fun y => v y*y^1*Z t y+s*(v y*y^2*Z t y))
    intro y py; dsimp only [v,Z]; field_simp
  let g := fun y => ((y-a)*(y-b))^2/(y*(1+s*y)*(1+t*y))
  have poly : L g=T 4+(-2*(a+b))*T 3+(a^2+4*a*b+b^2)*T 2+(-2*a*b*(a+b))*T 1+(a*b)^2*T 0 := by
    dsimp only [T]; simp_rw [←mul,←add]
    apply congr g (fun y => v y*y^4*Z t y+(-2*(a+b))*(v y*y^3*Z t y)+
      (a^2+4*a*b+b^2)*(v y*y^2*Z t y)+(-2*a*b*(a+b))*(v y*y^1*Z t y)+(a*b)^2*(v y*y^0*Z t y))
    intro y py; dsimp only [g,Z,v]; field_simp; ring
  have hg : L g=E g := by dsimp only [L,H,g]; simp
  have h0 := step 0; have h1 := step 1; have h2 := step 2; have h3 := step 3
  rw [m0] at h0; rw [m1] at h1; rw [m2] at h2; rw [m3] at h3
  have powers : T 3= -t*T 4 ∧ T 2=t^2*T 4 ∧ T 1= -t^3*T 4 ∧ T 0=t^4*T 4 := by
    refine ⟨by linear_combination h3,by linear_combination h2-t*h3,
      by linear_combination h1-t*h2+t^2*h3,by linear_combination h0-t*h1+t^2*h2-t^3*h3⟩
  rw [powers.1,powers.2.1,powers.2.2.1,powers.2.2.2,hg] at poly
  rw [powers.2.2.1,powers.2.1] at read
  have id : L (Z t)*((1+t*a)*(1+t*b))^2=t^2*(s-t)*E g := by rw [read,poly]; ring
  let f := fun x => (x-a)*(x-b)
  have moments : E (fun y => v y*f y)=0 ∧ E (fun y => v y*y*f y)=0 := by
    have test (j : ℕ) (h0 : M j=0) (h1 : M (j+1)=0) (h2 : M (j+2)=0) :
        E (fun y => v y*y^j*f y)=0 := by
      have q : L (fun y => v y*y^j*f y)=M (j+2) - (a+b)*M (j+1) + (a*b)*M j := by
        dsimp only [M]; rw [sub_eq_add_neg,←neg_mul]; simp_rw [←mul,←add]
        apply congr (fun y => v y*y^j*f y)
          (fun y => v y*y^(j+2) + -(a+b)*(v y*y^(j+1)) + a*b*(v y*y^j))
        intro y _; dsimp only [f]; rw [pow_succ y (j+1),pow_succ y j]; ring
      rw [h0,h1,h2] at q; dsimp only [L,H,f] at q; simpa using q
    exact ⟨by simpa using test 0 m0 m1 m2,by simpa using test 1 m1 m2 m3⟩
  have centered (c : ℝ) : E (fun y => v y*f y*(y-c))=0 := by
    have id i : p i*(v (x i)*f (x i)*(x i-c))=
        p i*(v (x i)*x i*f (x i))-c*(p i*(v (x i)*f (x i))) := by ring
    dsimp only [E]; simp_rw [id,sum_sub_distrib,←mul_sum]
    change E (fun y => v y*y*f y)-c*E (fun y => v y*f y)=0; rw [moments.2,moments.1]; ring
  have certify (off : E (Z t)≠H (Z t)) : (∃ i,x i<a) ∧ (∃ j,a<x j ∧ x j<b) ∧ ∃ k,b<x k := by
    have anomaly : ∃ i,x i≠a ∧ x i≠b := by
      by_contra! all; have eg : E g=0 := sum_eq_zero fun i _ => by
        by_cases h : x i=a
        · simp [g,h]
        · rw [all i h]; simp [g]
      rw [eg,mul_zero] at id
      exact off (sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_right (by positivity)))
    obtain ⟨i,ia,ib⟩ := anomaly
    have posw j : 0<p j*v (x j) := by
      have h := (pos j).2; exact mul_pos (pos j).1 (one_div_pos.mpr (by positivity))
    have contradiction (g : ℝ → ℝ) (zero : E g=0) (nn : ∀ l,0≤p l*g (x l)) (good : 0<p i*g
      (x i)) : False := by
      have q := single_le_sum (s := univ) (fun j _ => nn j) (mem_univ i); change _≤E g at q
      rw [zero] at q; exact good.not_ge q
    refine ⟨?_,?_,?_⟩
    · by_contra! all; apply contradiction (fun y => v y*f y*(y-b)) (centered b)
      · intro j; dsimp only [f]
        convert mul_nonneg (mul_nonneg (posw j).le (sub_nonneg.mpr (all j))) (sq_nonneg (x j-b))
          using 1
        ring
      · dsimp only [f]
        convert mul_pos (mul_pos (posw i) (sub_pos.mpr (lt_of_le_of_ne (all i) (Ne.symm ia))))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr ib)) using 1
        ring
    · by_contra! all; apply contradiction (fun y => v y*f y) moments.1
      · intro j; dsimp only [f]; rw [←mul_assoc]; apply mul_nonneg (posw j).le
        rcases le_or_gt (x j) a with l|l
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr (l.trans ab.le))
        · exact mul_nonneg (sub_pos.mpr l).le (sub_nonneg.mpr (all j l))
      · dsimp only [f]; rw [←mul_assoc]; apply mul_pos (posw i)
        rcases lt_or_gt_of_ne ia with l|l
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr l) (sub_neg.mpr (l.trans ab))
        · exact mul_pos (sub_pos.mpr l) (sub_pos.mpr (lt_of_le_of_ne (all i l) (Ne.symm ib)))
    · by_contra! all
      have eg : E (fun y => -(v y*f y*(y-a)))=0 := by
        dsimp only [E]; simp_rw [mul_neg,sum_neg_distrib]; change -(E (fun y => v y*f y*(y-a)))=0
        rw [centered,neg_zero]
      apply contradiction (fun y => -(v y*f y*(y-a))) eg
      · intro j; dsimp only [f]
        convert mul_nonneg (mul_nonneg (posw j).le (sub_nonneg.mpr (all j))) (sq_nonneg (x j-a))
          using 1
        ring
      · dsimp only [f]
        convert mul_pos (mul_pos (posw i) (sub_pos.mpr (lt_of_le_of_ne (all i) ib)))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr ia)) using 1
        ring
  refine ⟨id,?_,certify⟩; intro ne; constructor
  · intro eq; change (E (Z t)-H (Z t))*_= _ at id; rw [eq,sub_self,zero_mul] at id
    have e := (mul_eq_zero.mp id.symm).resolve_left (mul_ne_zero (pow_ne_zero _ pt.ne')
      (sub_ne_zero.mpr ne))
    have nn i : 0≤p i*g (x i) := by
      have h := (pos i).2; exact mul_nonneg (pos i).1.le (div_nonneg (sq_nonneg _) (by positivity))
    intro i; have l := single_le_sum (s := univ) (fun j _ => nn j) (mem_univ i)
    change _≤E g at l; rw [e] at l
    have z := (mul_eq_zero.mp (le_antisymm l (nn i))).resolve_left (pos i).1.ne'
    have denom : 0<x i*(1+s*x i)*(1+t*x i) := by have := (pos i).2; positivity
    have zero := (div_eq_zero_iff.mp z).resolve_right denom.ne'
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp zero) with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  · intro support; have e : E g=0 := sum_eq_zero fun i _ => by
      rcases support i with h|h <;> simp [g,h]
    rw [e,mul_zero] at id; exact sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_right (by positivity))

end MathlibExt.Probability
