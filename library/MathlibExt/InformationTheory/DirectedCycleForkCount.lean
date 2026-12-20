/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **The directed triangle count of a finite digraph is at most its sum of squared outdegrees.**
For a decidable edge relation on a finite vertex set, count ordered triples $(x,y,z)$ with
edges $x\to y$, $y\to z$ and $z\to x$. Their number is at most $\sum_x d(x)^2$, where $d(x)$ is
the number of vertices $y$ with an edge $x\to y$. The triples are ordered and the vertices need
not be distinct; the relation may have loops.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.60, p. 189, asks to compare the directed triangle count
with the number of ordered triples $(x,y,z)$ with edges $x\to y$ and $x\to z$, and hints at an
entropy bound. The theorem here uses the sum of squared outdegrees as the right-hand side.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem directed_cycle_fork_count {V : Type*} [Fintype V] (E : V → V → Prop)
    [DecidableRel E] :
    let d := fun x => (univ.filter (E x)).card
    let tri := fun x y z => E x y ∧ E y z ∧ E z x
    (∑ x, ∑ y, ∑ z, if tri x y z then 1 else 0) ≤ ∑ x, (d x) ^ 2 := by
  classical
  intro d tri
  let t := fun x y z => if tri x y z then (1:ℝ) else 0
  let w := fun x y z => if tri x y z then (d x:ℝ)/d y else 0
  let tot := fun (v : V → V → V → ℝ) => ∑ x,∑ y,∑ z,v x y z
  have rot (v : V → V → V → ℝ) : tot (fun x y z => v y z x)=tot v := by
    dsimp [tot]; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
  have dp x y (e : E x y) : 0<(d x:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  have pt x y z : 3*t x y z ≤ w x y z+w y z x+w z x y := by
    by_cases h : tri x y z
    · obtain ⟨xy,yz,zx⟩ := h
      have a := dp _ _ xy;have b := dp _ _ yz;have c := dp _ _ zx
      simp [t,w,tri,xy,yz,zx]
      have s := log_le_sub_one_of_pos (div_pos a b);have u := log_le_sub_one_of_pos (div_pos b c)
      have v := log_le_sub_one_of_pos (div_pos c a)
      rw [log_div a.ne' b.ne'] at s;rw [log_div b.ne' c.ne'] at u;rw [log_div c.ne' a.ne'] at v
      linarith
    · have n₁ : ¬tri y z x := fun ⟨a,b,c⟩ => h ⟨c,a,b⟩
      have n₂ : ¬tri z x y := fun ⟨a,b,c⟩ => h ⟨b,c,a⟩
      simp [t,w,h,n₁,n₂]
  have z := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    sum_le_sum (s := univ) fun z _ => pt x y z
  simp only [sum_add_distrib,← mul_sum] at z
  change 3*tot t≤tot w+tot (fun x y z => w y z x)+tot (fun x y z => w z x y) at z
  have r₂ := rot (fun x y z => w y z x);rw [rot w] at r₂ z;rw [r₂] at z
  have bound x y : (∑ z,w x y z) ≤ if E x y then (d x:ℝ) else 0 := by
    by_cases xy : E x y
    · simp only [xy,ite_true]; by_cases pos : 0<d y
      · have h := sum_le_sum (s := univ) (f := fun z => w x y z)
          (g := fun z => if E y z then (d x:ℝ)/d y else 0) (fun z _ => by
            by_cases yz : E y z
            · by_cases zx : E z x <;> simp [w,tri,xy,yz,zx,div_nonneg]
            · simp [w,tri,xy,yz])
        have eq : (∑ z,if E y z then (d x:ℝ)/d y else 0) = d x := by
          rw [← sum_filter]; simp only [sum_const,nsmul_eq_mul];change (d y:ℝ)*_=d x
          field_simp [Nat.cast_ne_zero.mpr pos.ne']
        exact h.trans_eq eq
      · have e := Nat.eq_zero_of_not_pos pos; simp [w,e]
    · simp [w,tri,xy]
  have ub := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => bound x y
  have eq x : (∑ y,if E x y then (d x:ℝ) else 0)=(d x:ℝ)^2 := by
    rw [← sum_filter]; simp [d,sq]
  simp_rw [eq] at ub
  have h : tot t ≤ ∑ x,(d x:ℝ)^2 := (show tot t ≤ tot w by linarith).trans ub
  dsimp only [tot,t] at h; exact_mod_cast h

end InformationTheory
