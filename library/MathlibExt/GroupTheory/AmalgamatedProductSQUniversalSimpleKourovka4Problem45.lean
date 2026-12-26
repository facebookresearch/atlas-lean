/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SQUniversalShared
public import Mathlib.GroupTheory.PushoutI
import MathlibExt.GroupTheory.AmalgamSQ.Enlargement
import MathlibExt.GroupTheory.HNNEmbedding

/-!
# SQ-universality of amalgams over finite subgroups

Use the Higman–Neumann–Neumann embedding theorem to reduce to adjoining a
two-generator group. In the enlarged amalgam, two long periodic lines give
relations expressing its generators in the original image. The normal closure
acts with unbounded powers away from the identity, so the extra group survives
in the quotient.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.45 (P. M.
Neumann). UnsolvedMath record UM-00700252 (`KOU-4.45`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamatedProductSQUniversalSimpleKourovka4Problem45Wanted

open MathlibExt.GroupTheory.SQUniversalShared

/-- Kourovka 4.45(a) (P. M. Neumann): let `G` be the free product of the countable groups
`A = G₀`, `B = G₁` amalgamating proper finite subgroups `H ≅ K` (`H = φ₀(C) ≤ A`,
`K = φ₁(C) ≤ B` for injective `φᵢ` from a finite group `C`; the amalgamated product is Mathlib's
pushout `Monoid.PushoutI φ`) with `|A : H| > 2` and `|B : K| ≥ 2` (indices may be infinite). Then
`G` is SQ-universal. -/
def finiteAmalgamSQUniversal : Prop :=
  ∀ (G : Fin 2 → Type) [∀ i, Group (G i)] [∀ i, Countable (G i)] (C : Type) [Group C] [Finite C]
    (φ : ∀ i, C →* G i), (∀ i, Function.Injective (φ i)) → (∀ i, (φ i).range ≠ ⊤) →
    (φ 0).range.index ≠ 2 → IsSQUniversal (Monoid.PushoutI φ)

/--
Resolved true: Lossov proves that a free product of countable groups `A`, `B` amalgamating finite
proper subgroups `H`, `K` with `|A : H| > 2` and `|B : K| ≥ 2` is SQ-universal.
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in
Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved
Problems, Problem 4.45 (P. M. Neumann); resolution: K. I. Lossov, SQ-universality of free products
with amalgamated finite subgroups, Siberian Math. J. 27 (1986), no. 6, 890-899; M. Burger and S.
Mozes, Lattices in product of trees, Publ. Math. IHÉS 92 (2000), 151-194, Lossov's main theorem (O.
V. Belegradek's zbMATH review, Zbl 0611.20021: `A *_C B` with `C` finite, `|A : C| ≥ 2`, `|B : C| ≥
3` is SQ-universal, answering P. M. Neumann's question); Burger-Mozes, Introduction and Theorem
5.5(5) (their simple groups are amalgams `F *_E F` of finitely generated free groups over a subgroup
of finite index, answering Problem 4.45); Kourovka Archive of Solved Problems, Problem 4.45,
https://doi.org/10.1007/BF00970007.
-/
public theorem finiteAmalgamSQUniversal_holds : finiteAmalgamSQUniversal := by
  classical
  intro G instG countG C instC finC φ hφ hp hi J instJ countJ
  rcases subsingleton_or_nontrivial J with h | h
  · exact ⟨Monoid.PushoutI φ, inferInstance, MonoidHom.id _, Function.surjective_id,
      1, fun x y _ => h.elim x y⟩
  obtain ⟨D, instD, a, b, f, hf, hgen⟩ :=
    MathlibExt.GroupTheory.HNNEmbeddingWanted.higman_neumann_neumann_embedding (G := J)
  obtain ⟨x, hx⟩ := exists_ne (1 : J)
  have hfx : f x ≠ 1 := fun e => hx (hf (e.trans (map_one f).symm))
  let d (i : Bool) : D := if (if i then a else b) = 1 then f x else (if i then a else b)
  have hne (i : Bool) : d i ≠ 1 := by
    unfold d
    split <;> split <;> assumption
  have hspan (K : Subgroup D) (hk : ∀ i, d i ∈ K) : K = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply (Subgroup.closure_le K).mpr
    have hmem (i : Bool) : (if i then a else b) ∈ K := by
      by_cases he : (if i then a else b) = 1
      · rw [he]
        exact K.one_mem
      · simpa only [d, ite_eq_right he] using hk i
    rintro y (rfl | hy)
    · exact hmem true
    · exact (show y = b from hy).symm ▸ hmem false
  obtain ⟨Q, instQ, q, hq, j, hj⟩ :=
    (MathlibExt.GroupTheory.AmalgamSQ.Enlargement.action D hφ hp hi).quotient d hne hspan
  exact ⟨Q, instQ, q, hq, j.comp f, hj.comp hf⟩

end MathlibExt.GroupTheory.AmalgamatedProductSQUniversalSimpleKourovka4Problem45Wanted
