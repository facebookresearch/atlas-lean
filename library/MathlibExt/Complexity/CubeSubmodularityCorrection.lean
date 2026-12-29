/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

private theorem localGlobal {n : ℕ} (g : Finset (Fin n) → ℝ) :
    (∀ A B,g (A∪B)+g (A∩B)≤g A+g B) ↔ ∀ S i j,i∉S → j∉S → i≠j →
      g (insert i (insert j S))-g (insert j S)≤g (insert i S)-g S := by
  classical
  let Δ := fun (g : Finset (Fin n) → ℝ) i S => g (insert i S)-g S
  change _ ↔ ∀ S i j,i∉S → j∉S → i≠j → Δ g i (insert j S)≤Δ g i S
  constructor
  · intro hg S i j ni nj ne
    have un : insert i S∪insert j S=insert i (insert j S) := by ext; simp; tauto
    have it : insert i S∩insert j S=S := by
      ext x; by_cases xi : x=i <;> by_cases xj : x=j <;> simp_all
    have h := hg (insert i S) (insert j S); rw [un,it] at h; dsimp only [Δ]; linarith only [h]
  · intro loc
    have dr (S U : Finset (Fin n)) i (hi : i∉S∪U) : Δ g i (S∪U)≤Δ g i S := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert j U nj ih =>
        rw [union_insert]
        have smaller : i∉S∪U := fun h => hi (union_subset_union_right (subset_insert j U) h)
        by_cases inS : j∈S
        · rw [insert_eq_of_mem (mem_union_left _ inS)]; exact ih smaller
        · exact (loc _ i j smaller (by simp [inS,nj])
            (fun e => hi (mem_union_right _ (e ▸ mem_insert_self ..)))).trans (ih smaller)
    have extend (base U W : Finset (Fin n)) (dis : Disjoint U (base∪W)) :
        g ((base∪W)∪U)-g (base∪W)≤g (base∪U)-g base := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert i U ni ih =>
        have du := (Finset.disjoint_insert_left.mp dis); have prev := ih du.2
        have fresh : i∉(base∪U)∪W := by simpa [union_assoc,union_comm,union_left_comm,ni] using du.1
        have marginal := dr (base∪U) W i fresh
        dsimp only [Δ] at marginal; rw [show (base∪U)∪W=(base∪W)∪U by ac_rfl] at marginal
        simp only [union_insert]; linarith only [marginal,prev]
    intro A B
    have i₁ : (A∩B)∪(B\A)=B := by ext; simp; tauto
    have i₂ : (A∩B)∪(A\B)=A := by ext; simp
    have i₃ : B∪(A\B)=A∪B := by ext; simp; tauto
    have h := extend (A∩B) (A\B) (B\A) (by rw [i₁]; exact sdiff_disjoint)
    rw [i₁,i₂,i₃] at h; linarith only [h]

/-- **The largest positive square increment prices a sharp quadratic submodularity correction.**
For a real table on subsets, subtract $t|S|(|S|-1)/2$ at site $S$. The least nonnegative
$t$ making the result submodular is the largest mixed increment over elementary squares,
with zero included. For arbitrary sets $A,B$ the union-intersection violation of the
original table is at most $t|A\setminus B||B\setminus A|$ at this optimal price.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.26, p. 49, describes the coordinate difference calculus on
the cube. The exact smallest uniform quadratic correction making a real set table submodular and
its global rectangle slack control are proved here. -/
theorem cube_submodularity_correction {n : ℕ} (f : Finset (Fin n) → ℝ) :
    let square := fun S i j => f (insert i (insert j S))-f (insert i S)-f (insert j S)+f S
    let triples := univ.filter fun u : Finset (Fin n) × Fin n × Fin n =>
      u.2.1∉u.1 ∧ u.2.2∉u.1 ∧ u.2.1≠u.2.2
    let vals := insert 0 (triples.image fun u => square u.1 u.2.1 u.2.2)
    let price := vals.max' (insert_nonempty ..)
    let q := fun S : Finset (Fin n) => (S.card:ℝ)*(S.card-1:ℝ)/2
    let sub := fun g : Finset (Fin n) → ℝ => ∀ A B,g (A∪B)+g (A∩B)≤g A+g B
    IsLeast {t : ℝ | 0≤t ∧ sub (fun S => f S-t*q S)} price ∧
      ∀ A B,f (A∪B)+f (A∩B)-f A-f B≤price*((A\B).card:ℝ)*((B\A).card:ℝ) := by
  classical
  intro square triples vals price q sub
  let Δ := fun (g : Finset (Fin n) → ℝ) i S => g (insert i S)-g S
  have eq t : sub (fun S => f S-t*q S) ↔ ∀ z∈triples,square z.1 z.2.1 z.2.2≤t := by
    dsimp only [sub]; rw [localGlobal (fun S => f S-t*q S)]
    have delta S i (ni : i∉S) : q (insert i S)-q S=S.card := by
      dsimp only [q]; rw [card_insert_of_notMem ni]; push_cast; ring
    have cell S i j (ni : i∉S) (nj : j∉S) (ne : i≠j) :
        Δ (fun S => f S-t*q S) i (insert j S)≤Δ (fun S => f S-t*q S) i S ↔ square S i j≤t := by
      have d := delta (insert j S) i (by simp [ni,ne])
      rw [card_insert_of_notMem nj,Nat.cast_add,Nat.cast_one] at d
      have d' := delta S i ni; dsimp only [Δ,square]
      constructor <;> intro h <;> nlinarith only [h,congrArg (t*·) d,congrArg (t*·) d']
    constructor
    · rintro h ⟨S,i,j⟩ hz; obtain ⟨ni,nj,ne⟩ := (mem_filter.mp hz).2
      exact (cell S i j ni nj ne).mp (h _ _ _ ni nj ne)
    · intro h S i j ni nj ne
      exact (cell S i j ni nj ne).mpr (h (S,i,j) (mem_filter.mpr ⟨mem_univ _,ni,nj,ne⟩))
  have opt : sub (fun S => f S-price*q S) := by
    apply (eq price).mpr; intro z hz
    have key : square z.1 z.2.1 z.2.2 ∈ vals := mem_insert_of_mem (mem_image_of_mem _ hz)
    exact le_max' vals _ key
  refine ⟨⟨⟨le_max' _ _ (mem_insert_self ..),opt⟩,?_⟩,?_⟩
  · rintro t ⟨nn,valid⟩; apply max'_le; intro y hy; rcases mem_insert.mp hy with rfl|h
    · exact nn
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h; exact (eq t).mp valid _ hz
  · intro A B; have u : (A∪B).card+(A∩B).card=A.card+B.card := card_union_add_card_inter ..
    have m := card_sdiff_add_card_inter A B; have r := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at r
    have cu : ((A∪B).card:ℝ)+(A∩B).card=A.card+B.card := by exact_mod_cast u
    have cm : ((A\B).card:ℝ)+(A∩B).card=A.card := by exact_mod_cast m
    have cr : ((B\A).card:ℝ)+(A∩B).card=B.card := by exact_mod_cast r
    have priceEq : q (A∪B)+q (A∩B)-q A-q B=((A\B).card:ℝ)*(B\A).card := by
      dsimp only [q]
      rw [show ((A∪B).card:ℝ)=A.card+B.card-(A∩B).card by linarith only [cu],←cm,←cr]; ring
    have h := opt A B; dsimp only at h; nlinarith only [h,congrArg (price*·) priceEq]

end BooleanCube
