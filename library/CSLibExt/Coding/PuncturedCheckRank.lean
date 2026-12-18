/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic

namespace InformationTheory

open LinearMap Submodule Module

/-- **Hidden syndrome rank counts the checks removed by puncturing.**
Over a field, let finite-dimensional visible and hidden coordinate spaces $V,H$ have parity
maps $A,B$ into a syndrome space $S$ of any dimension. A transmitted word $v$ is valid if
some hidden $h$ solves $Av+Bh=0$. This happens exactly when $Av$ vanishes modulo the range
of $B$. The dimension of the transmitted code plus the rank of the full check equals
$\dim V+\operatorname{rank} B$. In particular, if the full check is onto and $B$ is
injective, the code dimension plus $\dim S$ equals $\dim V+\dim H$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), online version 7.2, §49.5, (49.2)–(49.4), p. 585, defines codes by
generalized parity-check matrices with punctured columns and counts their dimension as
$K = L - M'$ when the checks are independent; the last clause is that count. V. Guruswami,
A. Rudra and M. Sudan, *Essential Coding Theory*,
<https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>,
August 26, 2025, Exercise 2.34, p. 50, defines puncturing as deletion of a fixed set of
coordinates in every codeword. The characterization of valid words as the kernel of $A$
modulo the range of $B$, and the dimension identity for arbitrary ranks, are derived here. -/
public theorem punctured_check_rank {K V H S : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup S] [Module K S] (A : V →ₗ[K] S) (B : H →ₗ[K] S) :
    let visible := ker ((range B).mkQ.comp A)
    let full := A.coprod B
    (∀ v, v ∈ visible ↔ ∃ h, full (v, h) = 0) ∧
      finrank K visible + finrank K (range full) = finrank K V + finrank K (range B) ∧
      (Function.Surjective full → Function.Injective B →
        finrank K visible + finrank K S = finrank K V + finrank K H) := by
  classical
  intro visible full
  have mem v : v ∈ visible ↔ A v ∈ range B := by
    change (range B).mkQ (A v) = 0 ↔ _; exact Submodule.Quotient.mk_eq_zero _
  have eq v : v ∈ visible ↔ ∃ h, full (v,h) = 0 := by
    rw [mem]; constructor
    · rintro ⟨h,hh⟩; exact ⟨-h,by simp [full,hh]⟩
    · rintro ⟨h,hh⟩; refine ⟨-h,?_⟩; change A v+B h=0 at hh
      rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hh).symm
  let L := (range B).mkQ.domRestrict (range full)
  have rb : range B ≤ range full := by dsimp only [full]; rw [range_coprod]; exact le_sup_right
  have rk : finrank K (ker L) = finrank K (range B) := by
    have same : ker L = (range B).comap (range full).subtype := by
      ext x; change (range B).mkQ (x:S)=0 ↔ _; exact Submodule.Quotient.mk_eq_zero _
    rw [same]; exact (Submodule.comapSubtypeEquivOfLe rb).finrank_eq
  have ran : range L = range ((range B).mkQ.comp A) := by
    rw [LinearMap.range_domRestrict,LinearMap.range_comp,
      show range full = range A ⊔ range B from range_coprod A B,Submodule.map_sup]
    simp
  have dim := L.finrank_range_add_finrank_ker
  rw [ran,rk] at dim
  have vs := ((range B).mkQ.comp A).finrank_range_add_finrank_ker
  change _ + finrank K visible = _ at vs
  have e : finrank K visible + finrank K (range full) = finrank K V + finrank K (range B) := by
    omega
  refine ⟨eq,e,?_⟩; intro onto inj
  rwa [range_eq_top.mpr onto,finrank_top,LinearMap.finrank_range_of_inj inj] at e

end InformationTheory
