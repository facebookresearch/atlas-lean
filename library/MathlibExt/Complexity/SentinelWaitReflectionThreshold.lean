/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Sentinel first-hit surveys have an exact probe threshold for detecting count reflection.**
Pair possible counts $x$ and $N-x$, with $x<N/2$. For integer $h\ge 1$, add $h-1$ certain
hits and shuffle uniformly, counting no hit as position $N+h$. The mean first-hit position
divided by $N+h$ is $1/(x+h)$. Compare first-success and first-failure means with the same
sentinels. With $r+1$ possible
mirror pairs, agreement at any $r+1$ distinct positive settings forces equal weights
in every pair. For any $r$ distinct settings a strictly positive asymmetric law can
pass at exactly the prescribed settings and fail at every other positive setting.
The algebra allows any positive real settings, including integer ones.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies finite expectation, used here to
average a conditional waiting time over count layers. The count-reflection threshold for
sentinel-augmented first-hit surveys is proved here. -/
theorem sentinel_wait_reflection_threshold (r : ℕ) (N : ℝ) (x h : Fin (r + 1) → ℝ)
    (px : ∀ i, 0 ≤ x i ∧ 2 * x i < N) (ix : Function.Injective x)
    (ph : ∀ i, 0 < h i) (ih : Function.Injective h) :
    let gap := fun (a b : Fin (r+1) → ℝ) s =>
      ∑ i,(a i-b i)*(1/(s+x i)-1/(s+(N-x i)))
    (∀ a b,(∀ j,gap a b (h j)=0) ↔ a=b) ∧
      ∀ g : Fin r → ℝ, (∀ i, 0 < g i) → Function.Injective g →
        ∃ a b : Fin (r+1) → ℝ,(∀ i,0<a i ∧ 0<b i) ∧
        (∑ i,(a i+b i))=1 ∧ a≠b ∧ ∀ s>0,(gap a b s=0 ↔ ∃ j,g j=s) := by
  classical
  intro gap
  have detect (h : Fin (r+1) → ℝ) (ph : ∀ i,0<h i) (ih : Function.Injective h) :
      ∀ a b,(∀ j,gap a b (h j)=0) ↔ a=b := by
    let X := fun i => x i*(N-x i); let Y := fun j => h j*(N+h j)
    have pn : 0<N := by linarith only [(px 0).1,(px 0).2]
    have sepX : Function.Injective X := by
      intro i j eq; apply ix; dsimp only [X] at eq
      have fact : (x i-x j)*(N-x i-x j)=0 := by linear_combination eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right
        (ne_of_gt (by linarith only [(px i).2,(px j).2])))
    have sepY : Function.Injective Y := by
      intro i j eq; apply ih; dsimp only [Y] at eq
      have fact : (h i-h j)*(N+h i+h j)=0 := by linear_combination eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right
        (ne_of_gt (by linarith only [pn,ph i,ph j])))
    have den i j : 0<X i+Y j := by
      have d : 0<N-x i := by linarith only [(px i).1,(px i).2]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (px i).1 d.le) (mul_pos (ph j) (add_pos pn (ph j)))
    have unique (S : Finset (Fin (r+1))) (d : Fin (r+1) → ℝ)
        (zero : ∀ j∈S,∑ i∈S,d i/(X i+Y j)=0) : ∀ i∈S,d i=0 := by
      induction S using Finset.induction_on generalizing d with
      | empty => simp
      | insert t S nt ind =>
        let D := fun i => d i*(X i-X t)/(X i+Y t)
        have eliminate j (nj : j∈S) : ∑ i∈S,D i/(X i+Y j)=0 := by
          have ej := zero j (mem_insert_of_mem nj); have et := zero t (mem_insert_self ..)
          rw [sum_insert nt] at ej et
          have ne : Y j-Y t≠0 := sub_ne_zero.mpr (sepY.ne (ne_of_mem_of_not_mem nj nt))
          apply (mul_eq_zero.mp (show (∑ i∈S,D i/(X i+Y j))*(Y j-Y t)=0 from ?_)).resolve_right ne
          rw [sum_mul]; have dif i : D i/(X i+Y j)*(Y j-Y t)=
              d i/(X i+Y j)*(X t+Y j)-d i/(X i+Y t)*(X t+Y t) := by
            dsimp only [D]; field_simp [(den i j).ne',(den i t).ne']; ring
          simp_rw [dif]; rw [sum_sub_distrib,←sum_mul,←sum_mul]
          have a := congrArg (·*(X t+Y j)) ej; have b := congrArg (·*(X t+Y t)) et
          simp only [add_mul,div_mul_cancel₀ _ (den t j).ne',
            div_mul_cancel₀ _ (den t t).ne',zero_mul] at a b
          linarith only [a,b]
        have zz := ind D eliminate
        have dd i (mem : i∈S) : d i=0 := by
          have n := zz i mem; have u := (div_eq_zero_iff.mp n).resolve_right (den i t).ne'
          exact (mul_eq_zero.mp u).resolve_right
            (sub_ne_zero.mpr (sepX.ne (ne_of_mem_of_not_mem mem nt)))
        intro i mem; rcases mem_insert.mp mem with eq|yes
        · subst i; have e := zero t (mem_insert_self ..); rw [sum_insert nt] at e
          have z : (∑ i∈S,d i/(X i+Y t))=0 := sum_eq_zero fun i hi => by rw [dd i hi,zero_div]
          rw [z,add_zero] at e; exact (div_eq_zero_iff.mp e).resolve_right (den t t).ne'
        · exact dd i yes
    intro a b; constructor
    · intro all; have conv i j : 1/(h j+x i)-1/(h j+(N-x i))=(N-2*x i)/(X i+Y j) := by
        have u : 0<h j+x i := add_pos_of_pos_of_nonneg (ph j) (px i).1
        have v : 0<h j+(N-x i) := by linarith only [(ph j),(px i).2,(px i).1]
        field_simp [u.ne',v.ne',(den i j).ne']; dsimp only [X,Y]; ring
      have z := unique univ (fun i => (a i-b i)*(N-2*x i)) (by
        intro j _; have e := all j; dsimp only [gap] at e; simpa only [conv,mul_div_assoc] using e)
      funext i; exact sub_eq_zero.mp ((mul_eq_zero.mp (z i (mem_univ _))).resolve_right
        (sub_ne_zero.mpr (px i).2.ne'))
    · rintro rfl j; simp [gap]
  refine ⟨detect h ph ih,?_⟩
  · intro g pg ig; let C := fun i j => 1/(g j+x i)-1/(g j+(N-x i))
    let M : (Fin (r+1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := fun d j => ∑ i,d i*C i j
        map_add' := by intro f g; funext j; simp [add_mul,sum_add_distrib]
        map_smul' := by intro a f; funext j; simp [mul_assoc,mul_sum] }
    have no : ¬Function.Injective M := by
      intro inj; have z := LinearMap.finrank_le_finrank_of_injective inj
      rw [Module.finrank_fin_fun,Module.finrank_fin_fun] at z; omega
    obtain ⟨f,l,eq,ne⟩ := Function.not_injective_iff.mp no
    let d := fun i => f i-l i; let A := fun i => 1+|d i|+d i; let B := fun i => 1+|d i|
    let T := ∑ i,(A i+B i); have pa i : 0<A i := by dsimp only [A]; linarith only [neg_abs_le (d i)]
    have pb i : 0<B i := by dsimp only [B]; linarith only [abs_nonneg (d i)]
    have pt : 0<T := sum_pos (fun i _ => add_pos (pa i) (pb i)) univ_nonempty
    let a := fun i => A i/T; let b := fun i => B i/T
    have pass j : gap a b (g j)=0 := by
      have u := congrFun eq j
      change (∑ i,f i*C i j)=∑ i,l i*C i j at u
      have t i : (A i/T-B i/T)*C i j=(f i*C i j-l i*C i j)/T := by dsimp only [A,B,d]; ring
      change (∑ i,(A i/T-B i/T)*C i j)=0; simp_rw [t]
      rw [←sum_div,sum_sub_distrib,u,sub_self,zero_div]
    have different : a≠b := by
      intro same; apply ne; funext i; have n := congrFun same i
      change A i/T=B i/T at n; have en := (div_left_inj₀ pt.ne').mp n
      dsimp only [A,B,d] at en; linarith only [en]
    refine ⟨a,b,fun i => ⟨div_pos (pa i) pt,div_pos (pb i) pt⟩,?_,different,?_⟩
    · dsimp only [a,b]; simp_rw [←add_div,←sum_div]; exact div_self pt.ne'
    · intro s ps; constructor
      · intro blind; by_contra! avoid
        let H : Fin (r+1) → ℝ := Fin.lastCases s g
        have posH i : 0<H i := Fin.lastCases (by simpa [H] using ps)
          (fun j => by simpa [H] using pg j) i
        have sepH : Function.Injective H := by
          intro i; induction i using Fin.lastCases with
          | last =>
            intro j; induction j using Fin.lastCases with
            | last => simp
            | cast i => simp [H,(avoid i).symm]
          | cast i =>
            intro j; induction j using Fin.lastCases with
            | last => simp [H,avoid i]
            | cast j => simpa [H] using (show g i=g j → i=j from fun e => ig e)
        exact different ((detect H posH sepH a b).mp (fun i => Fin.lastCases
          (by simpa [H] using blind) (fun j => by simpa [H] using pass j) i))
      · rintro ⟨j,rfl⟩; exact pass j


end MathlibExt.Probability
