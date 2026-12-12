/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Non-two-colourability characterizes identification of positive sign reliabilities.**
Given a finite connected observation graph, measure products of positive reliabilities strictly
below one at the endpoints of every edge. Such a product $r_ir_j$ is the uncentred moment
$\mathbb E[X_iX_j]$ of two fresh readings of one latent sign, also on a loop $i=j$: each reading
multiplies the sign by its own noise sign, and the noise signs are independent of each other and
of the latent sign, with means $r_i$ and $r_j$.
The reliabilities are unique exactly when the vertices cannot be two-colored with
opposite colors on every edge. For any such coloring, every other fit multiplies one
class by a positive scale and divides the other by the same scale, subject only to
staying strictly below one. Even an isolated single vertex is covered.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.7(a), pp. 134–135, asks for the correlation of a Boolean
summary with one received bit in a paired-sign model. The agreement-graph criterion is proved
here. -/
theorem graph_agreement_reliability {V : Type*} [Finite V] (o : V) (E : V → V → Prop)
    (reach : ∀ i, Relation.ReflTransGen E o i) (r : V → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) :
    let color := fun c : V → Bool => ∀ i j,E i j → c i≠c j
    let fit := fun q : V → ℝ => (∀ i,q i∈Set.Ioo (0:ℝ) 1) ∧ ∀ i j,E i j → q i*q j=r i*r j
    let adjust := fun (c : V → Bool) (t : ℝ) i => if c i=c o then t*r i else r i/t
    ((∀ q,fit q → q=r) ↔ ¬∃ c,color c) ∧
      ∀ c,color c → ∀ q,fit q ↔ (∀ i,q i∈Set.Ioo (0:ℝ) 1) ∧ ∃ t>0,q=adjust c t := by
  classical
  let := Fintype.ofFinite V
  intro color fit adjust
  have flip {q} (h : fit q) {i j} (edge : E i j) : (q i/r i)*(q j/r j)=1 := by
    rw [div_mul_div_comm,h.2 _ _ edge,div_self (mul_pos (hr _).1 (hr _).1).ne']
  have positive {q} (h : fit q) i := div_pos (h.1 i).1 (hr i).1
  have form c (hc : color c) q : fit q ↔ (∀ i,q i∈Set.Ioo (0:ℝ) 1) ∧ ∃ t>0,q=adjust c t := by
    constructor
    · intro h; let t := q o/r o; have pt : 0<t := positive h o
      refine ⟨h.1,t,pt,?_⟩
      have ratios i : q i/r i=if c i=c o then t else 1/t := by
        induction reach i with
        | refl => simp [t]
        | @tail i j _ edge ih =>
          have e := flip h edge; rw [ih] at e; have ne := hc _ _ edge
          by_cases b : c i=c o
          · have b' : c j≠c o := fun m => ne (b.trans m.symm)
            simp only [b,b',ite_true,ite_false] at e ⊢
            apply (eq_div_iff pt.ne').mpr; linarith only [e]
          · have b' : c j=c o := by cases a : c i <;> cases z : c j <;> cases y : c o <;> simp_all
            simp only [b,b',ite_false,ite_true] at e ⊢; field_simp [pt.ne'] at e; linarith only [e]
      funext i; have h' := (div_eq_iff (hr i).1.ne').mp (ratios i); dsimp only [adjust]
      split_ifs at h' ⊢ <;> rw [h']; ring
    · rintro ⟨ok,t,pt,rfl⟩; refine ⟨ok,?_⟩; intro i j edge; have ne := hc _ _ edge
      dsimp only [adjust]; split_ifs with a b b
      · exact (ne (a.trans b.symm)).elim
      · field_simp
      · field_simp
      · exfalso; cases x : c i <;> cases y : c j <;> cases z : c o <;> simp_all
  refine ⟨⟨?_,?_⟩,form⟩
  · rintro unique ⟨c,hc⟩; let : Nonempty V := ⟨o⟩
    obtain ⟨a,_,maximal⟩ := exists_max_image univ r univ_nonempty
    let t := (1+1/r a)/2
    have big : 1<t := by
      dsimp only [t]
      have h : 1<1/r a := (lt_div_iff₀ (hr a).1).mpr (by simpa using (hr a).2)
      linarith
    have pt := zero_lt_one.trans big; have tr : t*r a<1 := by
      dsimp only [t]; field_simp [(hr a).1.ne']; nlinarith only [(hr a).2,(hr a).1]
    have ok i : adjust c t i∈Set.Ioo (0:ℝ) 1 := by
      dsimp only [adjust]; split_ifs
      · exact ⟨mul_pos pt (hr i).1,
          (mul_le_mul_of_nonneg_left (maximal i (mem_univ _)) pt.le).trans_lt tr⟩
      · exact ⟨div_pos (hr i).1 pt,(div_lt_one pt).mpr ((hr i).2.trans big)⟩
    have v := congrFun (unique _ ((form c hc _).mpr ⟨ok,t,pt,rfl⟩)) o
    simp only [adjust,ite_true] at v; nlinarith only [v,mul_pos (sub_pos.mpr big) (hr o).1]
  · intro none q h; by_contra ne
    let z := fun i => q i/r i
    have existsDiff : ∃ i,z i≠1 := by
      by_contra! no; apply ne; funext i; exact (div_eq_one_iff_eq (hr i).1.ne').mp (no i)
    have allOrNone i : z i=1 ↔ z o=1 := by
      induction reach i with
      | refl => rfl
      | @tail i j _ edge ih =>
        have e : z i*z j=1 := flip h edge; constructor
        · intro h; apply ih.mp; simpa [h] using e
        · intro h; simpa [ih.mpr h] using e
    obtain ⟨a,ea⟩ := existsDiff
    have no i : z i≠1 := fun e => ea ((allOrNone a).mpr ((allOrNone i).mp e))
    apply none; refine ⟨fun i => decide (z i<1),?_⟩; intro i j edge
    have e : z i*z j=1 := flip h edge; have pi : 0<z i := positive h i
    have flip' : z i<1 ↔ ¬z j<1 := by
      constructor
      · intro l less; have v := mul_lt_mul_of_pos_left less pi; linarith
      · intro l; have gt := lt_of_le_of_ne (le_of_not_gt l) (no j).symm
        have v := mul_lt_mul_of_pos_left gt pi; linarith
    by_cases less : z j<1 <;> simp [flip',less]

end MathlibExt.Probability
