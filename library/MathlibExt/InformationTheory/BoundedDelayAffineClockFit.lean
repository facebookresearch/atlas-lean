/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **The minimum one-way jitter budget for fitting an affine clock.**
At a finite set of at least two distinct send times $t_i$, the arrival stamps $y_i$ are
an affine clock with unrestricted real slope $b$ plus unknown delays in $[0,d]$.
For each increasing pair write $T=t_j-t_i$, $Y=y_j-y_i$. A budget is
feasible exactly when $YT'-Y'T\le d(T+T')$ for every two such pairs. Thus the greatest
of the pairwise discrepancy ratios is the least feasible budget. At a feasible slope $b$ the
offset may be taken as the minimum of $y_i-bt_i$ over $i$. No distributional or independence
assumption on the delays is required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear observation design).
Proved here: the finite deterministic clock-feasibility criterion and sharp jitter budget.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bounded_delay_affine_clock_fit {I : Type*} [Fintype I]
    (t y : I → ℝ) (inj : Function.Injective t) (i₀ j₀ : I) (lt : t i₀ < t j₀) :
    let T := fun p : I × I => t p.2-t p.1; let Y := fun p : I × I => y p.2-y p.1
    let pairs := (univ : Finset (I × I)).filter (fun p => 0<T p)
    let val := fun p q => (Y p*T q-Y q*T p)/(T p+T q)
    let fits := fun (d a b : ℝ) => ∀ i,y i-(a+b*t i)∈Set.Icc 0 d
    (∀ d : ℝ,(∃ a b,fits d a b) ↔ ∀ p∈pairs,∀ q∈pairs,val p q≤d) ∧
      ∃ p∈pairs,∃ q∈pairs,IsLeast {d : ℝ | ∃ a b,fits d a b} (val p q) := by
  classical
  intro T Y pairs val fits
  have member p : p∈pairs ↔ 0<T p := by simp [pairs]
  have non : pairs.Nonempty := ⟨(i₀,j₀),(member _).mpr (sub_pos.mpr lt)⟩
  have crit d : (∃ a b,fits d a b) ↔ ∀ p∈pairs,∀ q∈pairs,val p q≤d := by
    let lower := fun p => (Y p-d)/T p
    let upper := fun p => (Y p+d)/T p
    have compare p (hp : p∈pairs) q (hq : q∈pairs) : lower p≤upper q ↔ val p q≤d := by
      dsimp only [lower,upper,val]; rw [div_le_div_iff₀ ((member _).mp hp) ((member _).mp hq),
        div_le_iff₀ (add_pos ((member _).mp hp) ((member _).mp hq))]; constructor <;> intro e <;>
        linarith only [e]
    constructor
    · rintro ⟨a,b,fit⟩ p hp q hq; apply (compare _ hp _ hq).mp
      have bounds k (hk : k∈pairs) : lower k≤b ∧ b≤upper k := by
        dsimp only [lower,upper]; rw [div_le_iff₀ ((member _).mp hk),le_div_iff₀ ((member _).mp hk)]
        dsimp only [T,Y]; constructor <;>
          linarith only [(fit k.1).1,(fit k.1).2,(fit k.2).1,(fit k.2).2]
      exact (bounds p hp).1.trans (bounds q hq).2
    · intro data; obtain ⟨p,hp,mx⟩ := exists_max_image pairs lower non
      let b := lower p; have bounds k (hk : k∈pairs) : lower k≤b ∧ b≤upper k :=
        ⟨mx k hk,(compare _ hp _ hk).mpr (data p hp k hk)⟩
      let v := fun i => y i-b*t i
      have dn : 0≤d := by have e := data p hp p hp; simpa [val] using e
      have gap i j : v j-v i≤d := by
        rcases lt_trichotomy (t i) (t j) with e|e|e
        · have pos : 0<T (i,j) := sub_pos.mpr e
          have z := (div_le_iff₀ pos).mp (bounds (i,j) ((member _).mpr pos)).1
          dsimp only [T,Y,Prod.fst,Prod.snd] at z; dsimp only [v]; linarith only [z]
        · have eq := inj e; subst j; simpa using dn
        · have pos : 0<T (j,i) := sub_pos.mpr e
          have z := (le_div_iff₀ pos).mp (bounds (j,i) ((member _).mpr pos)).2
          dsimp only [T,Y,Prod.fst,Prod.snd] at z; dsimp only [v]; linarith only [z]
      obtain ⟨i,_,mn⟩ := exists_min_image univ v ⟨i₀,mem_univ _⟩
      refine ⟨v i,b,?_⟩; intro j; have a := mn j (mem_univ j); have z := gap i j
      dsimp only [v] at a z ⊢; exact ⟨by linarith only [a],by linarith only [z]⟩
  refine ⟨crit,?_⟩
  obtain ⟨k,hk,mx⟩ := exists_max_image (pairs ×ˢ pairs) (fun k => val k.1 k.2) (non.product non)
  obtain ⟨hp,hq⟩ := mem_product.mp hk
  refine ⟨k.1,hp,k.2,hq,(crit _).mpr (fun p p₁ q q₁ => mx (p,q) (mem_product.mpr ⟨p₁,q₁⟩)),?_⟩
  intro z hz; exact (crit z).mp hz _ hp _ hq

end InformationTheory
