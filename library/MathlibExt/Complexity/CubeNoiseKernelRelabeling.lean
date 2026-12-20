/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped symmDiff

/-- **A permutation preserving one interior cube noise kernel is a signed coordinate permutation.**
Encode a bit string by its set of ones. At error odds $0<t<1$, two strings a Hamming
distance $d$ apart have transition probability $t^d/(1+t)^n$. A bijection preserves this
kernel precisely when it permutes the coordinates and toggles a fixed set of bits. Both the
coordinate permutation and the toggle set are unique, even in dimension zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.25, p. 63, asks for the Fourier representation of bit noise.
The classification of vertex permutations preserving the transition probabilities at one
correlation strictly between 0 and 1 as coordinate permutations followed by translations is
proved here. -/
theorem cube_noise_kernel_relabeling {n : ℕ} (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (F : Equiv.Perm (Finset (Fin n))) :
    let K := fun S T : Finset (Fin n) => t^(S ∆ T).card/(1+t)^n
    let isom := ∀ S T, (F S ∆ F T).card=(S ∆ T).card
    let acts := fun (u : Finset (Fin n) × Equiv.Perm (Fin n)) =>
      ∀ S, F S = S.map u.2.toEmbedding ∆ u.1
    ((∀ S T,K (F S) (F T)=K S T) ↔ isom) ∧ (isom ↔ ∃! u,acts u) := by
  classical
  intro K isom acts
  have cancel (A B C : Finset (Fin n)) : (A ∆ C) ∆ (B ∆ C)=A ∆ B := by
    rw [symmDiff_symmDiff_symmDiff_comm]; simp
  have detect (A : Finset (Fin n)) i : i∈A ↔ (A ∆ {i}).card<A.card := by
    by_cases h : i∈A
    · have e : A ∆ {i}=A.erase i := by ext j; by_cases q : j=i <;> simp [symmDiff,h,q]
      rw [e]; exact iff_of_true h (card_erase_lt_of_mem h)
    · have e : A ∆ {i}=insert i A := by ext j; by_cases q : j=i <;> simp [symmDiff,h,q]
      rw [e,card_insert_of_notMem h]; simp [h]
  refine ⟨?_,⟨?_,?_⟩⟩
  · have pos := ht.1; dsimp only [K,isom]; simp only [div_left_inj₀ (by positivity : (1+t)^n≠0),
      (pow_right_injective₀ ht.1 ht.2.ne).eq_iff]
  · intro h; let Z := F ∅; let G := fun S => F S ∆ Z
    have dist S T : (G S ∆ G T).card=(S ∆ T).card := by rw [cancel,h]
    have count S : (G S).card=S.card := by simpa [G,Z,symmDiff] using h S ∅
    have single i : ∃ j : Fin n,G {i}={j} := card_eq_one.mp ((count {i}).trans (card_singleton _))
    choose p hp using single
    have inj : Function.Injective p := by
      intro i j eq; have a : G {i}=G {j} := by rw [hp,hp,eq]
      exact singleton_injective (F.injective ((symmDiff_left_injective Z) a))
    let e := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
    have image S : G S=S.map e.toEmbedding := by
      ext j; obtain ⟨i,rfl⟩ := e.surjective j
      have d := dist S {i}; rw [hp] at d
      change e i∈G S ↔ e i∈S.map e.toEmbedding
      rw [Finset.mem_map_equiv]; simp only [Equiv.symm_apply_apply]
      rw [detect,detect S,count]; exact d ▸ Iff.rfl
    have ok : acts (Z,e) := fun S => by rw [←image]; simp [G]
    refine ⟨(Z,e),ok,?_⟩; rintro ⟨W,π⟩ how
    have base := how ∅; have eqW : W=Z := by simpa [Z,symmDiff] using base.symm
    subst W; congr 1; apply Equiv.ext; intro i
    have a := (how {i}).symm.trans (ok {i})
    simp only [map_singleton,Equiv.coe_toEmbedding,symmDiff_left_inj,singleton_inj] at a; exact a
  · rintro ⟨⟨Z,π⟩,h,_⟩ S T; rw [h,h,cancel]
    change ((S.map π.toEmbedding) ∆ (T.map π.toEmbedding)).card=_
    have e : S.map π.toEmbedding ∆ T.map π.toEmbedding=(S ∆ T).map π.toEmbedding := by
      ext j; obtain ⟨i,rfl⟩ := π.surjective j; simp [symmDiff]
    rw [e,card_map]

end BooleanCube
