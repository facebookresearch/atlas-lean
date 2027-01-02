/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Anonymous baselines in short-circuit scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated randomized decisions, pp. 22–23. Vadhan discusses repeated decisions. These order
contrasts charge a different toll and continuation probability to each inspection.
-/

@[expose] public section
namespace MathlibExt.Probability.ShortCircuitScanTollFibers

/-- **Expected bill of a scan that stops at its first rejection.** Visiting site
$i$ incurs its toll $c_i$. With probability $p_i$ inspection continues through
the tail. The instrument need not share a baseline between different sets of
sites; only differences between two orderings of the same distinct sites count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated randomized decisions, pp. 22–23. Vadhan studies repetition of randomized
decisions. The heterogeneous continuation, site tolls and same-set cost comparisons are
introduced here. -/
def cost {I : Type*} (p c : I → ℝ) : List I → ℝ
  | [] => 0
  | i::l => c i+p i*cost p c l

private theorem credit {I : Type*} (p c : I → ℝ) (t : ℝ) (l : List I) :
    cost p (fun i ↦ c i+t*(1-p i)) l=cost p c l+t*(1-(l.map p).prod) := by
  induction l with
  | nil => simp [cost]
  | cons i l ih => simp only [cost,List.map_cons,List.prod_cons,ih]; ring

/-- **Two adjacent lengths suffice; one exceptional toll ratio hides its continuation.**
Assume at least two sites and that each reference continuation is strictly below one.
Suppose that outside every site there are two different sites with different tolls per
unit of stopping probability. All order comparisons on arbitrary lengths then identify
every continuation, leaving precisely an additive common credit per stop in the tolls.
In the exceptional family displayed below, holding all ordinary-site continuations fixed
between models, all ordinary ratios are the same. The exceptional continuation and both
common credits may vary freely; exactly the excess exceptional toll remains observable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated randomized decisions, pp. 22–23. Vadhan considers repeated randomized decisions.
This inverse for anonymously based scan bills and its exceptional family are derived here. -/
theorem comparisons {I : Type*} [DecidableEq I] (p P c C : I → ℝ) (o q : I) (oq : o ≠ q)
    (live : ∀ i, p i < 1) :
    let obs := fun p c P C : I → ℝ ↦ ∀ l m : List I,l.Nodup → l.Perm m →
      cost p c l-cost p c m=cost P C l-cost P C m
    let delta := fun (p c : I → ℝ) i j ↦ c i*(1-p j)-c j*(1-p i)
    ((∀ k,∃ i j,k≠i ∧ k≠j ∧ i≠j ∧ delta p c i j≠0) →
      ((∀ i j,i≠j → delta p c i j=delta P C i j) ∧
        (∀ k i j,k≠i → k≠j → i≠j → p k*delta p c i j=P k*delta P C i j) ↔ obs p c P C) ∧
      (obs p c P C ↔ p=P ∧ ∃ t : ℝ,∀ i,C i=c i+t*(1-p i))) ∧
      ∀ v V s S : ℝ,(∀ i,i≠o → P i=p i) →
        let mark := fun (v : ℝ) i ↦ if i=o then v else 0
        (obs p (fun i ↦ mark v i+s*(1-p i)) P (fun i ↦ mark V i+S*(1-P i)) ↔ v=V) := by
  classical
  intro obs delta
  have pair p c i j : cost p c [i,j]-cost p c [j,i]=delta p c i j := by dsimp [cost,delta]; ring
  have pref p c k i j : cost p c [k,i,j]-cost p c [k,j,i]=p k*delta p c i j := by
    dsimp [cost,delta]; ring
  have localize (h : obs p c P C) := by
    exact show (∀ i j,i≠j → delta p c i j=delta P C i j) ∧
      (∀ k i j,k≠i → k≠j → i≠j → p k*delta p c i j=P k*delta P C i j) from
      ⟨fun i j ne ↦ by simpa only [pair] using h [i,j] [j,i] (by simp [ne]) (List.Perm.swap ..),
       fun k i j ki kj ij ↦ by
         simpa only [pref] using h [k,i,j] [k,j,i] (by simp [ki,kj,ij])
           ((List.Perm.swap ..).cons k)⟩
  have ord p c C (t : ℝ) (eq : ∀ i,C i=c i+t*(1-p i)) : obs p c p C := by
    intro l m _ perm; rw [funext eq,credit,credit,(perm.map p).prod_eq]; ring
  constructor
  · intro sep
    have recover (h : (∀ i j,i≠j → delta p c i j=delta P C i j) ∧
        (∀ k i j,k≠i → k≠j → i≠j → p k*delta p c i j=P k*delta P C i j)) :
        p=P ∧ ∃ t : ℝ,∀ i,C i=c i+t*(1-p i) := by
      have eq : p=P := funext fun k ↦ by
        obtain ⟨i,j,ki,kj,ij,nz⟩ := sep k; have e := h.2 k i j ki kj ij; rw [←h.1 i j ij] at e
        exact mul_right_cancel₀ nz e
      refine ⟨eq,(C o-c o)/(1-p o),?_⟩; intro i; by_cases e : i=o
      · subst i; rw [div_mul_cancel₀ _ (sub_pos.mpr (live o)).ne']; ring
      · have d := h.1 i o e; rw [←eq] at d; dsimp only [delta] at d
        field_simp [(sub_pos.mpr (live o)).ne']; linear_combination -d
    refine ⟨⟨?_,localize⟩,⟨fun h ↦ recover (localize h),?_⟩⟩
    · intro h; obtain ⟨rfl,t,e⟩ := recover h; exact ord _ _ _ t e
    · rintro ⟨rfl,t,e⟩; exact ord _ _ _ t e
  · intro v V s S same mark
    have zero (p : I → ℝ) w (l : List I) (h : o∉l) : cost p (mark w) l=0 := by
      induction l with
      | nil => rfl
      | cons i l ih => simp only [List.mem_cons,not_or] at h; simp [cost,mark,Ne.symm h.1,ih h.2]
    have hidden w l (ok : l.Nodup) : cost p (mark w) l=cost P (mark w) l := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        obtain ⟨ni,rest⟩ := List.nodup_cons.mp ok; by_cases z : i=o
        · subst i; rw [cost,cost,zero _ _ l ni,zero _ _ l ni]; simp
        · rw [cost,cost,same i z,ih rest]
    constructor
    · intro h; have e := h [o,q] [q,o] (by simp [oq]) (List.Perm.swap ..)
      rw [credit,credit,credit,credit] at e; dsimp only [cost,mark] at e
      simp [Ne.symm oq,same q (Ne.symm oq)] at e
      apply mul_right_cancel₀ (sub_pos.mpr (live q)).ne'; linear_combination e
    · rintro rfl l m ok perm
      rw [credit,credit,credit,credit,(perm.map p).prod_eq,
        (perm.map P).prod_eq,hidden _ _ ok,hidden _ _ (perm.nodup_iff.mp ok)]
      ring

end MathlibExt.Probability.ShortCircuitScanTollFibers
