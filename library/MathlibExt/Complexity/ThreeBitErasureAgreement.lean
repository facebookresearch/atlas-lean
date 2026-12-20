/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private abbrev Word := Fin 3 → Bool
private abbrev Obs := Fin 3 → Option Bool
private def watch (x mask : Word) (i : Fin 3) : Option Bool := if mask i then some (x i) else none
private def pop (x : Word) := (univ.filter fun i => x i=true).card
private def maj (x : Word) := decide (2 ≤ pop x)
private def vote (v : Obs) := decide ((univ.filter fun i => v i=some false).card <
  (univ.filter fun i => v i=some true).card)
private def count (f : Word → Bool) (mask : Word) (o : Obs) (b : Bool) :=
  (univ.filter fun x => watch x mask=o ∧ f x=b).card
private lemma goodMaj : ∀ m o b, count maj m o b ≤ count maj m o (vote o) := by decide
private lemma goodOne : ∀ m o b, count (fun x => x 0) m o b ≤
    count (fun x => x 0) m o ((o 0).getD false) := by decide
private def correct (f : Word → Bool) (g : Obs → Bool) (m : Word) :=
  (univ.filter fun x => f x=g (watch x m)).card
private lemma optimal (f : Word → Bool) (g h : Obs → Bool) (m : Word)
    (ok : ∀ o b, count f m o b ≤ count f m o (g o)) : correct f h m ≤ correct f g m := by
  have split (D : Obs → Bool) : correct f D m = ∑ o,count f m o (D o) := by
    dsimp [correct,count]; rw [card_eq_sum_card_fiberwise (f := fun x => watch x m) (t := univ)
      (fun _ _ => mem_univ _)]
    apply sum_congr rfl; intro o _; congr 1; ext x; simp only [mem_filter,mem_univ,true_and]; grind
  rw [split,split]; exact sum_le_sum fun o _ => ok o _

/-- **Three-bit majority outperforms a single coordinate under heavy erasure.**
One party sees three independent fair bits. The other sees each bit independently with
retention probability $p\in[0,1]$, with an erasure symbol otherwise. Without exchanging
messages they try to agree. If the first party outputs majority, the best agreement
probability is $1/2+3p/4-3p^2/4+p^3/2$, attained by majority of the visible bits (ties
false). If the first party uses coordinate zero, the best is $(1+p)/2$, attained by using
the visible bit and defaulting to false on erasure. Both first-party outputs are unbiased,
and the majority strategy strictly improves on the coordinate for $0<p<1/2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 2.56(c–d), pp. 66–67, poses optimization and non-dictatorship
questions for erasure observations. The optimal decoder values for the two specified three-bit
encoders, their exact polynomials and their finite comparison are proved here. -/
theorem three_bit_erasure_agreement (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    let q := fun (f : (Fin 3 → Bool) → Bool) (g : (Fin 3 → Option Bool) → Bool) =>
      ∑ m : Fin 3 → Bool, let k := (univ.filter fun i => m i=true).card
        p^k*(1-p)^(3-k)*
          ((univ.filter fun x => f x=g (fun i => if m i then some (x i) else none)).card:ℝ)/8
    let M := fun x : Fin 3 → Bool => decide (2 ≤ (univ.filter fun i => x i=true).card)
    let D := fun o : Fin 3 → Option Bool => decide ((univ.filter fun i => o i=some false).card <
      (univ.filter fun i => o i=some true).card)
    let B := fun o : Fin 3 → Option Bool => (o 0).getD false
    q M D = 1/2+3*p/4-3*p^2/4+p^3/2 ∧ q (fun x => x 0) B = (1+p)/2 ∧
      (∀ g, q M g ≤ q M D ∧ q (fun x => x 0) g ≤ q (fun x => x 0) B) ∧
      (0<p → p<1/2 → q (fun x => x 0) B < q M D) := by
  intro q M D B
  let wt (k : ℕ) := p^k*(1-p)^(3-k)/8
  have value f g : q f g = ∑ k : Fin 4, wt k *
      ((∑ m : Word with pop m=k.val,correct f g m : ℕ):ℝ) := by
    let size (m : Word) : Fin 4 := ⟨pop m,by
      have := card_le_univ (univ.filter fun i => m i=true); simp [pop] at *; omega⟩
    let V m := wt (pop m)*(correct f g m:ℝ)
    have as_sum : q f g = ∑ m,V m := by
      apply sum_congr rfl; intro m _
      change (p^(pop m)*(1-p)^(3-pop m))*(correct f g m:ℝ)/8=wt (pop m)*(correct f g m:ℝ)
      dsimp only [wt]; ring
    rw [as_sum, ← sum_fiberwise_of_maps_to (t := univ) (g := size) (fun _ _ => mem_univ _) V]
    apply sum_congr rfl; intro k _; push_cast; rw [mul_sum]; apply sum_congr
    · ext m; simp [size,Fin.ext_iff]
    · intro m hm; have e : pop m=k.val := by
        exact (mem_filter.mp hm).2
      simp [V,e]
  have mc : ∀ k : Fin 4, (∑ m : Word with pop m=k.val,correct maj vote m) =
      ![4,18,18,8] k := by decide
  have bc : ∀ k : Fin 4, (∑ m : Word with pop m=k.val,
      correct (fun x => x 0) (fun o => (o 0).getD false) m) = ![4,16,20,8] k := by decide
  have mval : q M D = 1/2+3*p/4-3*p^2/4+p^3/2 := by
    rw [value]; change (∑ k : Fin 4,wt k*((∑ m : Word with pop m=k.val,correct maj vote m:ℕ):ℝ)) = _
    simp_rw [mc]; norm_num [Fin.sum_univ_four,wt]; ring
  have bval : q (fun x => x 0) B = (1+p)/2 := by
    rw [value]; simp_rw [show B = (fun o : Obs => (o 0).getD false) from rfl,bc]
    norm_num [Fin.sum_univ_four,wt]; ring
  refine ⟨mval,bval,fun g => ?_,fun pos lt => ?_⟩
  · have up f h (ok : ∀ m o b,count f m o b ≤ count f m o (h o)) : q f g ≤ q f h := by
      rw [value,value]; apply sum_le_sum; intro k _
      apply mul_le_mul_of_nonneg_left _ (by
        dsimp [wt]; apply div_nonneg _ (by norm_num)
        exact mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _))
      exact_mod_cast sum_le_sum (s := univ.filter fun m : Word => pop m=k.val) fun m _ =>
        optimal f h g m (ok m)
    exact ⟨up _ _ goodMaj,up _ _ goodOne⟩
  · rw [mval,bval]
    nlinarith only [mul_pos (mul_pos pos (show 0<1-p by linarith)) (show 0<1-2*p by linarith)]

end MathlibExt.Complexity
