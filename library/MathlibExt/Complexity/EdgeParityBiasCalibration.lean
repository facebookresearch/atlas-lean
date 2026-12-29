/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Logic.Relation
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset

/-- **A nonbipartite connected measurement graph identifies all positive interior bit biases.**
Let $m$ take values in $(0,1)$ on a nonempty finite vertex set, and let `edge` be a relation
whose equivalence closure relates every pair of vertices. Call $a$ with values in $(0,1)$ a fit
if $a_i a_j = m_i m_j$ for every edge $i\,j$. Then for every fit and every pair $i, j$, the
ratios $a_i/m_i$ and $a_j/m_j$ are equal or multiply to one. Also, $m$ is the only fit exactly
when no two-coloring gives the two ends of every edge different colors (a loop rules out every
such coloring). Read probabilistically, $m_i$ is the bias of a sign reading at vertex $i$ and
$m_i m_j$ is the mean of the product of independent readings at the ends of an edge; the
theorem proves the statement above, not this model.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.2, p. 23, expresses a parity as a product of signs. For
positive interior biases the graph criterion for identifying all biases from pair-parity means,
and the reciprocal scaling ambiguity on a connected bipartite observation graph, are proved
here. -/
theorem edge_parity_bias_calibration {n : ℕ} [NeZero n] (edge : Fin n → Fin n → Prop)
    (connected : ∀ i j, Relation.EqvGen edge i j) (m : Fin n → ℝ)
    (hm : ∀ i, m i ∈ Set.Ioo (0 : ℝ) 1) :
    let fits := fun a : Fin n → ℝ => (∀ i,a i∈Set.Ioo (0:ℝ) 1) ∧ ∀ i j,edge i j → a i*a j=m i*m j
    let bip := ∃ c : Fin n → Bool,∀ i j,edge i j → c i≠c j
    (∀ a,fits a → ∀ i j,(a i/m i=a j/m j ∨ (a i/m i)*(a j/m j)=1)) ∧
      ((∀ a,fits a → a=m) ↔ ¬bip) := by
  classical
  intro fits bip
  have ratio a (hf : fits a) i j (ij : edge i j) : (a i/m i)*(a j/m j)=1 := by
    rw [div_mul_div_comm,(hf.2 i j ij),div_self (mul_ne_zero (hm i).1.ne' (hm j).1.ne')]
  have rel (a : Fin n → ℝ) (hf : fits a) i j (path : Relation.EqvGen edge i j) :
      a i/m i=a j/m j ∨ (a i/m i)*(a j/m j)=1 := by
    induction path with
    | rel i j ij => exact Or.inr (ratio a hf i j ij)
    | refl => exact Or.inl rfl
    | symm i j _ h =>
      rcases h with e|e
      · exact Or.inl e.symm
      · exact Or.inr ((mul_comm ..).trans e)
    | trans i j k _ _ l r =>
      rcases l with x|x <;> rcases r with y|y
      · exact Or.inl (x.trans y)
      · exact Or.inr (x ▸ y)
      · exact Or.inr (y ▸ x)
      · left; apply mul_right_cancel₀ (div_pos (hf.1 j).1 (hm j).1).ne'
        rw [x,mul_comm (a k/m k),y]
  refine ⟨fun a hf i j => rel a hf _ _ (connected i j),⟨?_,?_⟩⟩
  · rintro unique ⟨color,diff⟩; obtain ⟨j,_,largest⟩ := exists_max_image univ m univ_nonempty
    let t := (1+(m j)⁻¹)/2
    have upper : 1<(m j)⁻¹ := (one_lt_inv₀ (hm j).1).mpr (hm j).2
    have gt : 1<t := by dsimp [t]; linarith
    have small : t*m j<1 := by
      dsimp only [t]; field_simp [(hm j).1.ne']
      nlinarith only [(hm j).1,(hm j).2,mul_pos (hm j).1 (sub_pos.mpr (hm j).2)]
    let a := fun i => if color i then t*m i else m i/t
    have good : fits a := by
      constructor
      · intro i; dsimp only [a]; split_ifs
        · exact ⟨mul_pos (by linarith only [gt]) (hm i).1,
            (mul_le_mul_of_nonneg_left (largest i (mem_univ _))
              (by linarith only [gt])).trans_lt small⟩
        · exact ⟨div_pos (hm i).1 (by linarith only [gt]),
            (div_lt_one (by linarith only [gt])).mpr ((hm i).2.trans gt)⟩
      · intro i k eq; have split := diff i k eq; dsimp only [a]
        cases x : color i <;> cases y : color k <;> simp_all <;> field_simp
    have same := congrFun (unique a good) 0; dsimp only [a] at same
    cases flag : color 0 <;> simp only [flag,Bool.false_eq_true,ite_false,ite_true] at same
    · have e := (div_eq_iff (by linarith only [gt] : t≠0)).mp same
      nlinarith only [e,mul_pos (hm 0).1 (sub_pos.mpr gt)]
    · nlinarith only [same,mul_pos (hm 0).1 (sub_pos.mpr gt)]
  · intro notB a hf; by_contra ne; obtain ⟨o,mis⟩ := Function.ne_iff.mp ne
    let R := fun i => a i/m i
    have no i : R i≠1 := by
      intro eq; have e := rel a hf o i (connected o i); change R o=R i ∨ R o*R i=1 at e
      rw [eq,mul_one,or_self] at e; exact mis ((div_eq_one_iff_eq (hm o).1.ne').mp e)
    apply notB; refine ⟨fun i => decide (1<R i),?_⟩
    intro i j ij; have e : R i*R j=1 := ratio a hf i j ij
    have pi : 0<R i := div_pos (hf.1 i).1 (hm i).1
    have pj : 0<R j := div_pos (hf.1 j).1 (hm j).1
    rcases lt_or_gt_of_ne (no i) with lo|hi <;> rcases lt_or_gt_of_ne (no j) with l|h
    · nlinarith only [e,mul_lt_mul_of_pos_right lo pj,l]
    · simp [lo.not_gt,h]
    · simp [hi,l.not_gt]
    · nlinarith only [e,mul_lt_mul_of_pos_right hi pj,h]

end BooleanCube
