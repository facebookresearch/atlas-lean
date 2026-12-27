/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators symmDiff

/-- **Independently biased bits make any overlap of two parity blocks detectable.**
If every coordinate mean has magnitude strictly between zero and one, uncorrelated parity
outputs have disjoint supports, and conversely. For a finite family $T_1, \dots, T_k$ of
labels, this pairwise condition is equivalent to
$\mathbb E[\prod_{j \in J} \chi_{T_j}] = \prod_{j \in J} \mathbb E[\chi_{T_j}]$ for every
$J \subseteq \{1, \dots, k\}$. Empty labels are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, pp. 237–238, considers a general product of biased binary
coordinate laws. The equivalence of pairwise uncorrelated parities, pairwise disjoint label
supports and factorization of all their joint sign moments when all coordinate means are nonzero
and strictly between minus and plus one is proved here. -/
theorem biased_parity_independence_criterion {n : ℕ} (m : Fin n → ℝ)
    (bias : ∀ i, 0 < |m i| ∧ |m i| < 1) :
    let p := fun i b => (1+m i*cubeVal b)/2
    let E := fun (f : BoolCube n → ℝ) => ∑ x : BoolCube n,(∏ i,p i (x i))*f x
    (∀ A B : Finset (Fin n),E (fun x => cubeChi n A x*cubeChi n B x)=
      E (cubeChi n A)*E (cubeChi n B) ↔ Disjoint A B) ∧
      ∀ {k : ℕ} (T : Fin k → Finset (Fin n)),
        (∀ i j,i≠j → E (fun x => cubeChi n (T i) x*cubeChi n (T j) x)=
          E (cubeChi n (T i))*E (cubeChi n (T j))) ↔
        ∀ J : Finset (Fin k),E (fun x => ∏ j∈J,cubeChi n (T j) x)=∏ j∈J,E (cubeChi n (T j)) := by
  classical
  intro p E
  let M := fun A : Finset (Fin n) => ∏ i∈A,m i
  have mean A : E (cubeChi n A)=M A := by
    have exp x : cubeChi n A x=∏ i,if i∈A then cubeVal (x i) else 1 := by simp [cubeChi]
    dsimp only [E]; simp_rw [exp,←prod_mul_distrib]
    rw [←Fintype.prod_sum (fun i b => p i b*(if i∈A then cubeVal b else 1))]
    have bit i : (∑ b,p i b*(if i∈A then cubeVal b else 1))=if i∈A then m i else 1 := by
      by_cases h : i∈A <;> simp [p,h] <;> ring
    simp_rw [bit]; simp [M]
  have mult A B (dis : Disjoint A B) : M (A∪B)=M A*M B := prod_union dis
  have nz A : M A≠0 := prod_ne_zero_iff.mpr (fun i _ => abs_pos.mp (bias i).1)
  have lt A (ne : A.Nonempty) : |M A|<1 := by
    dsimp [M]; rw [abs_prod]
    simpa using prod_lt_prod_of_nonempty₀ (fun i _ => (bias i).1) (fun i _ => (bias i).2) ne
  have pair A B : E (fun x => cubeChi n A x*cubeChi n B x)=
      E (cubeChi n A)*E (cubeChi n B) ↔ Disjoint A B := by
    have chi x : cubeChi n A x*cubeChi n B x=cubeChi n (A ∆ B) x := by
      have e T : cubeChi n T x=∏ i,if i∈T then cubeVal (x i) else 1 := by simp [cubeChi]
      simp_rw [e]; rw [←prod_mul_distrib]; apply prod_congr rfl; intro i _
      by_cases l : i∈A <;> by_cases r : i∈B <;> simp [l,r,mem_symmDiff]
    rw [funext chi,mean,mean,mean]; have decomp C D : M C=M (C \ D)*M (C∩D) := by
      have e := mult (C \ D) (C∩D) (by
        exact disjoint_left.mpr (fun i a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2))
      rwa [sdiff_union_inter] at e
    have dj : Disjoint (A \ B) (B \ A) :=
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
    rw [show A ∆ B=(A \ B)∪(B \ A) from rfl,mult _ _ dj,decomp A B,decomp B A,inter_comm B A]
    by_cases dis : Disjoint A B
    · simp [dis,disjoint_iff_inter_eq_empty.mp dis,M]
    · have h := lt (A∩B)
        (nonempty_iff_ne_empty.mpr (fun e => dis (disjoint_iff_inter_eq_empty.mpr e)))
      have z := mul_ne_zero (nz (A \ B)) (nz (B \ A)); simp only [dis,iff_false]; intro eq
      have zero : (M (A \ B)*M (B \ A))*(1-(M (A∩B))^2)=0 := by linarith only [eq]
      have v := (mul_eq_zero.mp zero).resolve_left z
      nlinarith only [v,(abs_lt.mp h).1,(abs_lt.mp h).2,sq_abs (M (A∩B)),
        mul_pos (sub_pos.mpr h) (by positivity : 0<1+|M (A∩B)|)]
  refine ⟨pair,?_⟩; intro k T; constructor
  · intro pairs J
    have dis : (↑J : Set (Fin k)).PairwiseDisjoint T := fun i _ j _ ne =>
      (pair ..).mp (pairs i j ne)
    have e x : (∏ j∈J,cubeChi n (T j) x)=cubeChi n (J.biUnion T) x := by
      simp [cubeChi,prod_biUnion dis]
    rw [funext e,mean]; simp_rw [mean]; exact prod_biUnion dis
  · intro all i j ne; simpa [ne] using all {i,j}

end BooleanCube
