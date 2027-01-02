/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **Beating a fair dither switch depends only on the worst threshold pairs.**
Use a finite nonempty set of comparison edges between sites. A site's Bernoulli threshold
lies strictly between zero and one half. In a paired audit use one uniform seed, read either
directly or reflected at each site according to a fixed binary coloring. At the second site
reverse that convention with probability $1/2-e$, where $0\le e\le1/2$. Choose the reversal
independently of the uniform seed. For thresholds $p,q$, aligned seeds give joint success
$\min(p,q)$ and opposed seeds give none. Measure
the largest absolute excess over the independent joint success $pq$. Let $B$ be this error
at the fair switch ($e=0$). A coloring admits a strict improvement for some positive bias
exactly when it separates every edge attaining $B$ at the fair switch. That same coloring
then improves every edge's error below $B$ for all sufficiently small positive biases,
regardless of odd cycles outside the worst-edge subgraph.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.35, p. 181, compares joint and product laws of binary variables.
Proved here: the worst-edge cut criterion for improving a shared threshold randomizer.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shared_dither_active_cut {V E : Type*} [Finite E] (l r : E → V)
    (p : V → ℝ) (rates : ∀ j, p j ∈ Ioo (0 : ℝ) (1 / 2)) (B : ℝ) :
    let w := fun i => min (p (l i)) (p (r i)); let h := fun i => max (p (l i)) (p (r i))
    let K := fun i => w i*(1/2-h i)
    let loss := fun (c : V → Bool) (x : ℝ) (i : E) =>
      |w i*((if c (l i)=c (r i) then 1/2+x else 1/2-x)-h i)|
    IsGreatest (range K) B → ∀ c : V → Bool,
      let cuts := ∀ i,K i=B → c (l i)≠c (r i)
      (cuts ↔ ∃ x∈Ioc (0:ℝ) (1/2),∀ i,loss c x i<B) ∧
        (cuts → ∃ t∈Ioc (0:ℝ) (1/2),∀ x∈Ioo (0:ℝ) t,∀ i,loss c x i<B) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  intro w h K loss top c cuts
  have wp i : 0<w i := lt_min (rates _).1 (rates _).1
  have hu i : h i<1/2 := max_lt (rates _).2 (rates _).2
  have base i : K i≤B := top.2 ⟨i,rfl⟩
  have local' (cut : cuts) i : ∃ t>0,∀ x∈Ioo (0:ℝ) t,loss c x i<B := by
    by_cases same : c (l i)=c (r i)
    · have slack : K i<B := (base i).lt_of_ne (fun hit => cut i hit same)
      refine ⟨(B-K i)/w i,div_pos (sub_pos.mpr slack) (wp i),?_⟩
      intro x hx; dsimp only [loss]; simp only [same,ite_true]
      rw [abs_of_pos (mul_pos (wp i) (by linarith [hu i,hx.1]))]
      have budget := (lt_div_iff₀ (wp i)).mp hx.2; dsimp only [K] at budget; linarith only [budget]
    · refine ⟨1/2-h i,sub_pos.mpr (hu i),?_⟩; intro x hx; dsimp only [loss]
      simp only [same,ite_false]
      rw [abs_of_pos (mul_pos (wp i) (by linarith [hx.2]))]
      have b := base i; dsimp only [K] at b; linarith only [b,mul_pos (wp i) hx.1]
  have near (cut : cuts) : ∃ t∈Ioc (0:ℝ) (1/2),∀ x∈Ioo (0:ℝ) t,∀ i,loss c x i<B := by
    have gen (S : Finset E) : ∃ t∈Ioc (0:ℝ) (1/2),∀ x∈Ioo (0:ℝ) t,∀ i∈S,loss c x i<B := by
      induction S using Finset.induction_on with
      | empty => exact ⟨1/2,⟨by norm_num,le_rfl⟩,by simp⟩
      | insert j S _ ih =>
        obtain ⟨a,ai,all⟩ := ih; obtain ⟨b,bp,one⟩ := local' cut j
        refine ⟨min a b,⟨lt_min ai.1 bp,(min_le_left ..).trans ai.2⟩,?_⟩
        intro x hx i mem; rcases mem_insert.mp mem with rfl|old
        · exact one x ⟨hx.1,hx.2.trans_le (min_le_right ..)⟩
        · exact all x ⟨hx.1,hx.2.trans_le (min_le_left ..)⟩ i old
    obtain ⟨t,ti,ok⟩ := gen univ; exact ⟨t,ti,fun x hx i => ok x hx i (mem_univ i)⟩
  refine ⟨⟨?_,?_⟩,near⟩
  · intro cut; obtain ⟨t,ti,all⟩ := near cut; exact ⟨t/2,⟨by linarith [ti.1],by linarith [ti.2]⟩,
      all _ ⟨by linarith [ti.1],by linarith [ti.1]⟩⟩
  · rintro ⟨x,xi,all⟩ i hit same; have le := (le_abs_self _).trans_lt (all i)
    change w i*((if c (l i)=c (r i) then 1/2+x else 1/2-x)-h i)<B at le
    simp only [same,ite_true] at le; dsimp only [K] at hit
    linarith only [le,hit,mul_pos (wp i) xi.1]

end InformationTheory
