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

/-- **Sparse unordered top-two race reports identify all normalized weights.**
Draw an item proportionally to its weight and remove it, then draw again using the
remaining weights. Each strictly interior normalized mass vector gives an unordered
pair probability $p_i p_j/(1-p_i)+p_j p_i/(1-p_j)$ for distinct items. It suffices to
observe pairs along an odd closed walk and paths from its starting point to every
item. Equality of these edge probabilities for two mass vectors forces the vectors
to agree. Edges need not be directed and no ordering of the two finishers is used.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes positive masses on a finite alphabet.
Identification from unordered pairs in two successive size-weighted draws is proved here. -/
theorem sparse_unordered_race_pairs {I : Type*} (E : I → I → Prop) (a : I)
    (cycle : ∃ n : ℕ, Odd n ∧ ∃ f : ℕ → I, f 0 = a ∧ f n = a ∧ ∀ k < n, E (f k) (f (k + 1)))
    (conn : ∀ i, ∃ n : ℕ, ∃ f : ℕ → I, f 0 = a ∧ f n = i ∧ ∀ k < n, E (f k) (f (k + 1)))
    (p q : I → ℝ) (hp : ∀ i, p i ∈ Set.Ioo 0 1) (hq : ∀ i, q i ∈ Set.Ioo 0 1) :
    let P := fun (w : I → ℝ) i j => w i*w j/(1-w i)+w j*w i/(1-w j)
    (∀ i j,E i j → P p i j=P q i j) ↔ p=q := by
  intro P; refine ⟨fun eq => ?_,by rintro rfl; simp⟩
  have inc (x y u v : ℝ) (hx : x∈Set.Ioo 0 1) (hy : y∈Set.Ioo 0 1)
      (hu : u∈Set.Ioo 0 1) (hv : v∈Set.Ioo 0 1) (xu : x<u) (yv : y≤v) :
      x*y/(1-x)+y*x/(1-y)<u*v/(1-u)+v*u/(1-v) := by
    have prod : x*y<u*v :=
      (mul_lt_mul_of_pos_right xu hy.1).trans_le (mul_le_mul_of_nonneg_left yv hu.1.le)
    have one := div_lt_div_of_pos_right prod (sub_pos.mpr hx.2)
    have two := div_lt_div_of_pos_right prod (sub_pos.mpr hy.2)
    have d1 := div_le_div_of_nonneg_left (mul_pos hu.1 hv.1).le (sub_pos.mpr hu.2)
      (by linarith : 1-u≤1-x)
    have d2 := div_le_div_of_nonneg_left (mul_pos hu.1 hv.1).le (sub_pos.mpr hv.2)
      (by linarith : 1-v≤1-y)
    rw [mul_comm y x,mul_comm v u]; exact add_lt_add (one.trans_le d1) (two.trans_le d2)
  have flip i j (edge : E i j) :
      (p i<q i → q j<p j) ∧ (q i<p i → p j<q j) ∧ (p i=q i → p j=q j) := by
    have val := eq i j edge; dsimp only [P] at val
    refine ⟨fun l => lt_of_not_ge (fun r => ?_),fun l => lt_of_not_ge (fun r => ?_),fun e => ?_⟩
    · exact (inc _ _ _ _ (hp i) (hp j) (hq i) (hq j) l r).ne val
    · exact (inc _ _ _ _ (hq i) (hq j) (hp i) (hp j) l r).ne val.symm
    · rcases lt_trichotomy (p j) (q j) with l|l|l
      · have h := inc _ _ _ _ (hp j) (hp i) (hq j) (hq i) l e.le; linarith only [h,val]
      · exact l
      · have h := inc _ _ _ _ (hq j) (hq i) (hp j) (hp i) l e.ge; linarith only [h,val]
  obtain ⟨n,⟨m,hm⟩,f,start,stop,path⟩ := cycle
  have visit k (bound : 2*k≤n) : (p a<q a → p (f (2*k))<q (f (2*k))) ∧
      (q a<p a → q (f (2*k))<p (f (2*k))) := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have h := ih (by omega); have e := flip _ _ (path (2*k) (by omega))
      have g := flip _ _ (path (2*k+1) (by omega)); simpa only [Nat.mul_succ] using
        And.intro (fun x => g.2.1 (e.1 (h.1 x))) (fun x => g.1 (e.2.1 (h.2 x)))
  have last := flip _ _ (path (2*m) (by omega)); rw [←hm,stop] at last
  have v := visit m (by omega); have same : p a=q a := by
    rcases lt_trichotomy (p a) (q a) with l|e|r
    · exact False.elim ((last.1 (v.1 l)).not_gt l)
    · exact e
    · exact False.elim ((last.2.1 (v.2 r)).not_gt r)
  funext i; obtain ⟨d,g,s,t,path⟩ := conn i
  have walk k (h : k≤d) : p (g k)=q (g k) := by
    induction k with
    | zero => simpa [s] using same
    | succ k ih => exact (flip _ _ (path k (by omega))).2.2 (ih (by omega))
  simpa [t] using walk d le_rfl

end MathlibExt.Probability
