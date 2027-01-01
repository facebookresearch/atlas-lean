/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.InitialSeg
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

private lemma window_overlap {N k : ℕ} (i j : ℕ) (hi : i + k ≤ N) (hj : j + k ≤ N) :
    let S := fun a : ℕ => univ.filter fun x : Fin N => a ≤ x.val ∧ x.val < a+k
    ((S i) ∩ (S j)).card = k-(max i j-min i j) := by
  intro S
  have e : ((S i) ∩ (S j)).card=(Ico (max i j) (min (i+k) (j+k))).card := by
    apply card_bij (fun x _ => x.val)
    · intro x hx; simp only [S,mem_inter,mem_filter,mem_univ,true_and,mem_Ico] at hx ⊢; omega
    · intro x _ y _ eq; exact Fin.ext eq
    · intro x hx; rw [mem_Ico] at hx; refine ⟨⟨x,by omega⟩,?_,rfl⟩
      simp only [S,mem_inter,mem_filter,mem_univ,true_and]; omega
  rw [e,Nat.card_Ico]; omega

/-- **Pearson divergence of a mixture over overlapping runs of changed Bernoulli biases.** Take
independent null bits of bias $p$ with $0<p<1$. Under each alternative all bits stay independent,
and the bias changes to $q\in[0,1]$ on a contiguous run of $k$ sites, one alternative per admissible
start. For starts $i,j$, the null expectation of the two likelihood ratios multiplied is
$\rho^{(k-|i-j|)_+}$, where $\rho=1+(q-p)^2/[p(1-p)]$. Thus the Pearson divergence of any
probability mixture of starts is its prior-weighted double sum of these powers minus one. No
circular wrap or independence of overlapping windows is assumed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.48(a), p. 185, for the mixture identity. Here we apply it to a
contiguous run with random start and compute the overlap kernel for the sliding windows.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sliding_signal_overlap_divergence (M k : ℕ) (p q : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (a : Fin M → ℝ) (norm : ∑ i, a i = 1) :
    let N := M+k-1
    let w := fun b : Bool => if b then p else 1-p
    let l := fun b : Bool => if b then q/p else (1-q)/(1-p)
    let S := fun i : Fin M => univ.filter fun x : Fin N => i.val ≤ x.val ∧ x.val < i.val+k
    let L := fun (i : Fin M) (x : Fin N → Bool) => ∏ j,if j ∈ S i then l (x j) else 1
    let E := fun F : (Fin N → Bool) → ℝ => ∑ x,(∏ j,w (x j))*F x
    let mix := fun x => ∑ i,a i*L i x
    let r := 1+(q-p)^2/(p*(1-p))
    E mix=1 ∧ (∀ i j,E (fun x => L i x*L j x)=r^(k-(max i.val j.val-min i.val j.val))) ∧
      E (fun x => (mix x-1)^2)=(∑ i,∑ j,a i*a j*r^(k-(max i.val j.val-min i.val j.val)))-1 := by
  classical
  intro N w l S L E mix r
  have cell (u v : Prop) [Decidable u] [Decidable v] :
      (∑ b,w b*((if u then l b else 1)*(if v then l b else 1)))=if u∧v then r else 1 := by
    by_cases hu : u <;> by_cases hv : v <;> simp [hu,hv,w,l,r] <;>
      field_simp [hp.1.ne',(sub_pos.mpr hp.2).ne'] <;> ring
  let F := fun (s : Finset (Fin N)) (x : Fin N → Bool) => ∏ j,if j∈s then l (x j) else 1
  have pair (s t : Finset (Fin N)) : E (fun x => F s x*F t x)=r^(s ∩ t).card := by
    dsimp only [E,F]; simp_rw [←prod_mul_distrib]
    rw [←Fintype.prod_sum (fun j (b : Bool) => w b*
      ((if j ∈ s then l b else 1)*(if j ∈ t then l b else 1)))]; simp_rw [cell]
    simp only [←mem_inter,prod_ite_mem,univ_inter,prod_const]
  have mean i : E (L i)=1 := by simpa [F,L] using pair (S i) ∅
  have one : E (fun _ => 1)=1 := by simpa [F] using pair ∅ ∅
  have prod i j : E (fun x => L i x*L j x)=r^(k-(max i.val j.val-min i.val j.val)) := by
    rw [←window_overlap (N:=N) i.val j.val (by dsimp [N]; omega) (by dsimp [N]; omega)]
    exact pair _ _
  have lin {T : Type} [Fintype T] (b : T → ℝ) (f : T → (Fin N → Bool) → ℝ) :
      E (fun x => ∑ i,b i*f i x)=∑ i,b i*E (f i) := by
    dsimp only [E]; simp_rw [mul_sum,mul_left_comm _ (b _)]; rw [sum_comm]
  have avg : E mix=1 := by dsimp only [mix]; rw [lin]; simp_rw [mean,mul_one]; exact norm
  have square x : (mix x)^2=∑ i,a i*(∑ j,a j*(L i x*L j x)) := by
    dsimp only [mix]; rw [sq,sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum,mul_sum]
    apply sum_congr rfl; intro j _; ring
  have second : E (fun x => (mix x)^2)=∑ i,∑ j,a i*a j*r^(k-(max i.val j.val-min i.val j.val)) := by
    simp_rw [square]; rw [lin]; simp_rw [lin,prod,mul_sum,mul_assoc]
  refine ⟨avg,prod,?_⟩
  have pt x : (∏ j,w (x j))*(mix x-1)^2 =
      (∏ j,w (x j))*(mix x)^2-2*((∏ j,w (x j))*mix x)+(∏ j,w (x j))*1 := by ring
  dsimp only [E]; simp_rw [pt]; rw [sum_add_distrib,sum_sub_distrib,←mul_sum]
  change E (fun x => (mix x)^2)-2*E mix+E (fun _ => 1)=_; rw [second,avg,one]; ring

end InformationTheory
