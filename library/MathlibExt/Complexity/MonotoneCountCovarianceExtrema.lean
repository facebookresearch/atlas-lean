/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Endpoint masses and the best cut bound covariance sharply for increasing unit-range scores.**
On an ordered support of at least two points, give every point positive probability. Two
nondecreasing real scores each start at zero and end at one. Their covariance is at least
the product of the first and last masses and at most the largest variance of an upper-tail
indicator. The bottom and top cuts together attain the minimum. Both scores jumping at the
same maximizing cut attain the maximum, and these are all maximizing pairs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks for identities comparing moments using an
independent copy. The sharp covariance extrema for increasing scores on a finite ordered law are
proved here. -/
theorem monotone_count_covariance_extrema (n : ℕ) (p : Fin (n + 2) → ℝ)
    (pos : ∀ k, 0 < p k) (unit : ∑ k, p k = 1) :
    let E := fun f : Fin (n+2) → ℝ => ∑ k,p k*f k
    let C := fun f g => E (fun k => f k*g k)-E f*E g
    let H := fun (i : Fin (n+1)) (k : Fin (n+2)) => if i.val<k.val then (1:ℝ) else 0
    let ok := fun f : Fin (n+2) → ℝ => Monotone f ∧ f 0=0 ∧ f (Fin.last (n+1))=1
    let M := univ.sup' univ_nonempty (fun i => C (H i) (H i))
    C (H 0) (H (Fin.last n))=p 0*p (Fin.last (n+1)) ∧
      (∃ i,ok (H i) ∧ C (H i) (H i)=M) ∧ (∀ i,ok (H i)) ∧ ∀ f g,ok f → ok g →
        p 0*p (Fin.last (n+1))≤C f g ∧ C f g≤M ∧
          (C f g=M ↔ ∃ i,C (H i) (H i)=M ∧ f=H i ∧ g=H i) := by
  classical
  intro E C H ok M
  let D := fun (f : Fin (n+2) → ℝ) (i : Fin (n+1)) => f i.succ-f i.castSucc
  have repr f (hf : ok f) k : f k=∑ i,H i k*D f i := by
    induction k using Fin.induction with
    | zero => simp [H,hf.2.1]
    | succ k ih =>
      have step i : H i k.succ=H i k.castSucc+(if i=k then 1 else 0) := by
        dsimp only [H]; by_cases eq : i=k
        · subst i; simp
        · have ne : i.val≠k.val := fun e => eq (Fin.ext e)
          change (if i.val<k.val+1 then _ else _)=(if i.val<k.val then _ else _)+_
          split_ifs <;> norm_num <;> omega
      simp_rw [step,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
      change f k.succ=_+(f k.succ-f k.castSucc); linarith only [ih]
  have sumD f (hf : ok f) : (∑ i,D f i)=1 := by
    have all i : H i (Fin.last (n+1))=1 := ite_eq_left i.isLt
    have eq := repr f hf (Fin.last (n+1)); simpa only [all,one_mul,hf.2.2] using eq.symm
  have nn f (hf : ok f) i : 0≤D f i := sub_nonneg.mpr (hf.1 (Fin.castSucc_lt_succ ..).le)
  have good i : ok (H i) := by
    refine ⟨?_,by simp [H],by simp [H,i.isLt]⟩
    intro k l le; dsimp only [H]; split_ifs <;> norm_num; omega
  let K := fun i j => C (H i) (H j)
  have sym f g : C f g=C g f := by
    dsimp only [C]; rw [mul_comm (E f)]; congr 1; congr 1; funext x; ring
  have upper i j (le : i≤j) : K i j=(1-E (H i))*E (H j) := by
    have prod k : H i k*H j k=H j k := by
      dsimp only [H]; by_cases h : j.val<k.val
      · simp [h,lt_of_le_of_lt (show i.val≤j.val from le) h]
      · simp [h]
    dsimp only [K,C]; simp_rw [prod]; ring
  have tail : StrictAnti (fun i => E (H i)) := by
    intro i j lt; apply sum_lt_sum
    · intro k _; apply mul_le_mul_of_nonneg_left _ (pos k).le
      dsimp only [H]; split_ifs <;> norm_num; omega
    · exact ⟨j.castSucc,mem_univ _,by simp [H,show i.val<j.val from lt,pos]⟩
  have last : E (H (Fin.last n))=p (Fin.last (n+1)) := by
    dsimp only [E]; rw [sum_eq_single (Fin.last (n+1))]
    · simp [H]
    · intro k _ ne; have h := Fin.val_lt_last ne; simp [H,show ¬n<k.val by omega]
    · simp
  have first : E (H 0)=1-p 0 := by
    have pt k : p k*H 0 k=p k-(if k=0 then p 0 else 0) := by
      by_cases e : k=0
      · simp [e,H]
      · simp [e,H,Fin.pos_iff_ne_zero.mpr e]
    dsimp only [E]; simp_rw [pt,sum_sub_distrib]; simp [unit]
  have lo i j (le : i≤j) : p 0*p (Fin.last (n+1))≤K i j := by
    rw [upper i j le]; have a := tail.antitone (Fin.zero_le i); rw [first] at a
    have b := tail.antitone (Fin.le_last j); rw [last] at b
    exact mul_le_mul (by linarith only [a]) b (pos _).le (by linarith only [a,pos 0])
  have off i j (lt : i<j) : K i j<M := by
    have a := tail.antitone (Fin.zero_le i); rw [first] at a
    have d := mul_lt_mul_of_pos_left (tail lt) (by linarith only [a,pos 0] : 0<1-E (H i))
    rw [←upper i j lt.le,←upper i i le_rfl] at d
    exact d.trans_le (le_sup' (fun i => C (H i) (H i)) (mem_univ i))
  have lower i j : p 0*p (Fin.last (n+1))≤K i j := by
    rcases le_total i j with h|h; · exact lo _ _ h
    rw [show K i j=K j i from sym ..]; exact lo _ _ h
  have small i j (ne : i≠j) : K i j<M := by
    rcases lt_or_gt_of_ne ne with h|h; · exact off i j h
    rw [show K i j=K j i from sym ..]; exact off j i h
  have leK i j : K i j≤M := by
    by_cases e : i=j
    · subst j; exact le_sup' (fun t => C (H t) (H t)) (mem_univ i)
    · exact (small i j e).le
  have half f g (hf : ok f) : C f g=∑ i,D f i*C (H i) g := by
    have expand (v : Fin (n+2) → ℝ) : (∑ k,v k*f k)=∑ i,D f i*∑ k,v k*H i k := by
      conv_lhs => arg 2; ext k; rw [repr f hf k]
      simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro k _; ring
    have e := expand (fun k => p k*g k); have b := expand p; dsimp only [C,E]
    simp_rw [mul_sub,←mul_assoc,sum_sub_distrib,←sum_mul]; rw [b];
    simp_rw [mul_assoc] at e
    simpa only [mul_assoc,mul_comm (g _) (f _),mul_comm (g _) (H _ _)]
      using congrArg (fun t => t-(∑ i,D f i*∑ k,p k*H i k)*(∑ k,p k*g k)) e
  have bot : C (H 0) (H (Fin.last n))=p 0*p (Fin.last (n+1)) := by
    change K _ _=_; rw [upper _ _ (Fin.zero_le _),first,last]; ring
  obtain ⟨i,_,eq⟩ := exists_mem_eq_sup' univ_nonempty (fun i => C (H i) (H i))
  refine ⟨bot,⟨i,good i,eq.symm⟩,good,?_⟩; intro f g hf hg
  have mix : C f g=∑ i,∑ j,D f i*D g j*K i j := by
    rw [half f g hf]; apply sum_congr rfl; intro i _; rw [sym,half g (H i) hg,mul_sum]
    apply sum_congr rfl; intro j _; rw [sym (H j) (H i)]; dsimp only [K]; ring
  have unit (c : ℝ) : (∑ i,∑ j,D f i*D g j*c)=c := by
    simp_rw [←sum_mul,←mul_sum,sumD g hg,mul_one,sumD f hf,one_mul]
  have wt i j := mul_nonneg (nn f hf i) (nn g hg j)
  have low := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (lower i j) (wt i j)
  have high := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (leK i j) (wt i j)
  rw [unit,←mix] at low; rw [unit,←mix] at high
  refine ⟨low,high,⟨?_,?_⟩⟩
  · intro z; have nnG i j := mul_nonneg (wt i j) (sub_nonneg.mpr (leK i j))
    have zero : (∑ i,∑ j,D f i*D g j*(M-K i j))=0 := by
      simp_rw [mul_sub,sum_sub_distrib]; rw [unit,←mix,z,sub_self]
    have same i j (a : 0<D f i) (b : 0<D g j) : i=j := by
      by_contra ne
      have all := sum_eq_zero_iff_of_nonneg (s := univ)
        (fun i _ => sum_nonneg (s := univ) (fun j _ => nnG i j))
      have e := all.mp zero i (mem_univ _)
      exact (mul_pos (mul_pos a b) (sub_pos.mpr (small i j ne))).ne'
        ((sum_eq_zero_iff_of_nonneg (fun j _ => nnG i j)).mp e j (mem_univ _))
    have active h (okh : ok h) : ∃ i,0<D h i := by
      by_contra! no; have t := sum_nonpos (s := univ) (fun i _ => no i)
      rw [sumD h okh] at t; norm_num at t
    obtain ⟨j,pf⟩ := active f hf; obtain ⟨k,pg⟩ := active g hg; obtain rfl := same j k pf pg
    have single h (okh : ok h) (only : ∀ i,0<D h i → i=j) : h=H j := by
      have offD i (ne : i≠j) : D h i=0 := le_antisymm
        (le_of_not_gt (fun p => ne (only i p))) (nn h okh i)
      have one := sumD h okh; rw [sum_eq_single j (fun i _ ne => offD i ne) (by simp)] at one
      funext k; rw [repr h okh,sum_eq_single j]; · rw [one,mul_one]
      · intro i _ ne; rw [offD i ne,mul_zero]
      · simp
    have sf := single f hf (fun i a => same i j a pg)
    have sg := single g hg (fun i b => (same j i pf b).symm)
    exact ⟨j,by simpa only [sf,sg] using z,sf,sg⟩
  · rintro ⟨j,z,rfl,rfl⟩; exact z

end MathlibExt.Probability
