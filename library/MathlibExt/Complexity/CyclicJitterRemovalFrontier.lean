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
open Finset Set

/-- **Backward geometric jitter strictly lowers the forward limit along a concave frontier.**
On a periodic label array, undo each one-sided geometric smoother by a first
difference. Feasibility of the resulting latent histogram requires every cell to
be nonnegative. At a smallest forward ratio followed by a larger one, both losses
are strict: the forward capacity decreases with the backward parameter and lies
strictly above every chord between distinct feasible parameter settings. Only
strictly rising ratio pairs are needed to compute its exact lower envelope.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives background on finite product probability
spaces with full support. The random-shift model and the two-directional jitter feasibility
frontier are developed here. -/
theorem cyclic_jitter_removal_frontier {I : Type*} [Finite I] (next : Equiv.Perm I)
    (w : I → ℝ) (pw : ∀ i, 0 < w i) (o : I) :
    let r := fun i => w i/w (next.symm i)
    (∀ i,r o≤r i) → r o<r (next o) →
      let dom := {b : ℝ | 0≤b ∧ ∀ i,b*r i<1}
      let live := fun i => r i<r (next i)
      let f := fun i b => r i*(1-b*r (next i))/(1-b*r i)
      ∃ F : ℝ → ℝ,(∀ b∈dom,(∃ i,live i ∧ F b=f i b) ∧ (∀ i,F b≤f i b) ∧
        ∀ a : ℝ,(0≤a ∧ ∀ i,0≤(1+a*b)*w i-a*w (next.symm i)-b*w (next i)) ↔
          0≤a ∧ a≤F b) ∧ F 0=r o ∧ StrictAntiOn F dom ∧
          ∀ x∈dom,∀ y∈dom,x<y → ∀ t∈Ioo (0:ℝ) 1,
            (1-t)*F x+t*F y<F ((1-t)*x+t*y) := by
  classical
  let _ := Fintype.ofFinite I
  intro r low rise dom live f
  let H := univ.filter live; have mem : o∈H := mem_filter.mpr ⟨mem_univ _,rise⟩
  have ne : H.Nonempty := ⟨o,mem⟩
  let F := fun b => (H.image fun i => f i b).min' (ne.image _)
  have wins b : ∃ i,live i ∧ F b=f i b := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp (min'_mem (H.image fun i => f i b) (ne.image _))
    exact ⟨i,(mem_filter.mp hi).2,eq.symm⟩
  have cut b i (h : live i) : F b≤f i b :=
    min'_le _ _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  have p i : 0<r i := div_pos (pw _) (pw _)
  have den b (h : b∈dom) i : 0<1-b*r i := sub_pos.mpr (h.2 i)
  have e i b (hb : b∈dom) : f i b*(1-b*r i)=r i*(1-b*r (next i)) :=
    div_mul_cancel₀ _ (den _ hb i).ne'
  have comp i b (hb : b∈dom) : f i b-r i=b*r i*(r i-r (next i))/(1-b*r i) := by
    apply (eq_div_iff (den _ hb i).ne').mpr; linear_combination e i b hb
  have all b (hb : b∈dom) i : F b≤f i b := by
    by_cases li : live i
    · exact cut _ _ li
    have oLess : f o b≤r o := sub_nonpos.mp (comp o b hb ▸ div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.1 (p _).le) (sub_nonpos.mpr rise.le))
      (den b hb o).le)
    have ge : r i≤f i b := sub_nonneg.mp (comp i b hb ▸ div_nonneg
      (mul_nonneg (mul_nonneg hb.1 (p _).le) (sub_nonneg.mpr (le_of_not_gt li))) (den b hb i).le)
    exact (cut b o rise).trans (oLess.trans ((low i).trans ge))
  refine ⟨F,?_,?_,?_,?_⟩
  · intro b hb; refine ⟨wins b,all b hb,?_⟩; intro a
    have cell i : 0≤(1+a*b)*w i-a*w (next.symm i)-b*w (next i) ↔ a≤f i b := by
      have id : w (next.symm i)*(r i*(1-b*r (next i))-a*(1-b*r i))=
          (1+a*b)*w i-a*w (next.symm i)-b*w (next i) := by
        dsimp only [r]; rw [next.symm_apply_apply]; field_simp [(pw _).ne']; ring
      rw [←id,mul_nonneg_iff_of_pos_left (pw _),sub_nonneg]; exact (le_div_iff₀ (den b hb i)).symm
    constructor
    · rintro ⟨nn,h⟩; obtain ⟨i,_,eq⟩ := wins b; exact ⟨nn,eq ▸ (cell i).mp (h i)⟩
    · rintro ⟨nn,h⟩; exact ⟨nn,fun i => (cell i).mpr (h.trans (all _ hb i))⟩
  · obtain ⟨i,_,eq⟩ := wins 0; have a := cut 0 o rise; simp [f] at eq a; linarith only [eq,a,low i]
  · intro x hx y hy xy; obtain ⟨i,li,eq⟩ := wins x
    have id : (f i x-f i y)*((1-x*r i)*(1-y*r i))=r i*(r (next i)-r i)*(y-x) := by
      linear_combination (1-y*r i)*e i x hx-(1-x*r i)*e i y hy
    have gt := mul_pos (mul_pos (p i) (sub_pos.mpr li)) (sub_pos.mpr xy)
    rw [←id] at gt
    exact (all _ hy i).trans_lt (eq ▸ sub_pos.mp (pos_of_mul_pos_left gt
      (mul_pos (den _ hx i) (den _ hy i)).le))
  · intro x hx y hy xy t ht; let z := (1-t)*x+t*y; have pt := ht.1; have qt := sub_pos.mpr ht.2
    have hz : z∈dom := by
      refine ⟨add_nonneg (mul_nonneg qt.le hx.1) (mul_nonneg pt.le hy.1),fun i => ?_⟩
      dsimp only [z]; nlinarith only [mul_pos qt (den _ hx i),mul_pos pt (den _ hy i)]
    obtain ⟨i,li,eq⟩ := wins z
    let P := (1-z*r i)*(1-x*r i)*(1-y*r i)
    have pp : 0<P := mul_pos (mul_pos (den _ hz _) (den _ hx _)) (den _ hy _)
    have id : (f i z-((1-t)*f i x+t*f i y))*P=t*(1-t)*(r i)^2*(r (next i)-r i)*(y-x)^2 := by
      dsimp only [P]; have cx := e i x hx; have cy := e i y hy; have cz := e i z hz
      dsimp only [z] at cz ⊢
      linear_combination (1-x*r i)*(1-y*r i)*cz-(1-t)*(1-z*r i)*(1-y*r i)*cx
        -t*(1-z*r i)*(1-x*r i)*cy
    have pos := mul_pos (mul_pos (mul_pos (mul_pos pt qt) (sq_pos_of_pos (p i)))
      (sub_pos.mpr li)) (sq_pos_of_pos (sub_pos.mpr xy))
    rw [←id] at pos; change _<F z; rw [eq]
    exact (add_le_add (mul_le_mul_of_nonneg_left (all _ hx i) qt.le)
      (mul_le_mul_of_nonneg_left (all _ hy i) pt.le)).trans_lt
        (sub_pos.mp (pos_of_mul_pos_left pos pp.le))

end MathlibExt.Probability
