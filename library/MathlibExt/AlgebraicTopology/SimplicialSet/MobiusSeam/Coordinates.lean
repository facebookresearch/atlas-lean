/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.MobiusSeam.Triangles
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Normalized chains on the bands and their seam
-/

public noncomputable section
open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial BigOperators

namespace MobiusSeam

variable (A : Type) [AddCommGroup A]
abbrev coeff := ModuleCat.of ℤ A
abbrev chains (T : Set Bool) := (K T).normalizedChainComplex (coeff A)

variable (T : Set Bool)
abbrev entries (n : ℕ) := Cell T n →₀ A

private abbrev coord₀ (n : ℕ) :=
  ((K T).isColimitCofanNormalizedChainComplex (coeff A) n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℤ A ((K T).nonDegenerate n))

def coords (n : ℕ) : (chains A T).X n ≃ₗ[ℤ] entries A T n :=
  (coord₀ A T n).toLinearEquiv.trans (Finsupp.domLCongr (cells T n).symm)

abbrev gen (n : ℕ) (i : Cell T n) : A →ₗ[ℤ] (chains A T).X n :=
  ((K T).ιNormalizedChainComplex (R := coeff A) (cell T n i)).hom

/-- **Reading the generators of the normalized Möbius-band chains.** For the seam circle,
either band, or their double, the normalized chains identify with finitely supported tuples
of coefficients on the cell labels. A coefficient carried by a marked nondegenerate simplex
reads as the tuple supported at exactly that label.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for the two bands and
seam. The normalized simplicial coordinates with arbitrary abelian coefficients are derived here. -/
lemma coords_gen (n : ℕ) (i : Cell T n) (x : A) : coords A T n (gen A T n i x) =
    Finsupp.single i x := by
  let nd := cells T n i
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((K T).isColimitCofanNormalizedChainComplex (coeff A) n)
    (ModuleCat.finsuppCoconeIsColimit ℤ A ((K T).nonDegenerate n)) ⟨nd⟩
  have he : (coord₀ A T n).hom (gen A T n i x) = Finsupp.single nd x :=
    ConcreteCategory.congr_hom h x
  change Finsupp.domLCongr (R := ℤ) (cells T n).symm ((coord₀ A T n).hom _) = _
  rw [he, Finsupp.domLCongr_single, Equiv.symm_apply_apply]

private lemma simplex_d (n : ℕ) (i : Cell T (n + 1)) (x : A) :
    (chains A T).d (n+1) n (gen A T _ i x) = ∑ j : Fin (n+2), (-1 : ℤ)^j.val •
      ((K T).ιNormalizedChainComplex (R := coeff A) ((K T).δ j (cell T _ i))) x := by
  have h := ConcreteCategory.congr_hom ((K T).ιNormalizedChainComplex_d (R := coeff A)
    (cell T (n+1) i)) x
  refine h.trans ?_
  let q (j : Fin (n+2)) := (K T).ιNormalizedChainComplex (R := coeff A) ((K T).δ j (cell T _ i))
  change (∑ j : Fin (n+2), (-1 : ℤ)^j.val • q j).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]; apply Finset.sum_congr rfl
  intro j _; rw [ModuleCat.hom_zsmul]; rfl

lemma edge_d (i : Cell T 1) (x : A) : (chains A T).d 1 0 (gen A T 1 i x) = 0 := by
  rw [simplex_d]; have he (j : Fin 2) : (K T).δ j (cell T 1 i) = cell T 0 () :=
    Subtype.ext (only_pt _)
  simp [he,Fin.sum_univ_succ]

/-- **The signed boundary of a Möbius triangle is twice its core minus its seam.**
Orient both short edges from vertex zero towards vertex two, identifying them in that
order. For any coefficient $x$, the normalized boundary of either band's triangle is the
sum of two copies of its core edge with coefficient $x$ minus the common seam with that
coefficient. The sign is the alternating middle-face sign.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for the boundary circle
wrapping twice round the core. The oriented triangle formula is derived here. -/
theorem triangle_d (b : T) (x : A) : (chains A T).d 2 1 (gen A T 2 b x) =
    gen A T 1 (some b) x + gen A T 1 (some b) x - gen A T 1 none x := by
  rw [simplex_d]; obtain ⟨h₀,h₁,h₂⟩ := face_read b.val
  have e₀ : (K T).δ 0 (cell T 2 b) = cell T 1 (some b) := Subtype.ext h₀
  have e₁ : (K T).δ 1 (cell T 2 b) = cell T 1 none := Subtype.ext h₁
  have e₂ : (K T).δ 2 (cell T 2 b) = cell T 1 (some b) := Subtype.ext h₂
  simp [Fin.sum_univ_succ, e₀, e₁, e₂, gen]; abel

lemma d_one : (chains A T).d 1 0 = 0 := by
  apply (K T).normalizedChainComplex_hom_ext; intro x hx
  obtain ⟨i,hi⟩ := (cells T 1).surjective ⟨x,hx⟩
  have he : cell T 1 i = x := congrArg Subtype.val hi
  rw [← he]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rw [comp_zero]
  exact edge_d A T i v

lemma upper_zero (n : ℕ) : IsZero ((chains A T).X (n+3)) := by
  rw [IsZero.iff_id_eq_zero]; apply (K T).normalizedChainComplex_hom_ext; intro x hx
  exact ((cells T (n+3)).symm ⟨x,hx⟩ : Empty).elim

lemma pieces_mono {V : Set Bool} (h : T ⊆ V) : pieces T ≤ pieces V := by
  intro n z hz; obtain a | ⟨b,a⟩ := (mem_pieces T z).mp hz
  · exact (mem_pieces V _).mpr (Or.inl a)
  · exact (mem_pieces V _).mpr (Or.inr ⟨⟨b.val,h b.property⟩,a⟩)

abbrev incl {V : Set Bool} (h : T ⊆ V) : K T ⟶ K V := SSet.Subcomplex.homOfLE (pieces_mono T h)

lemma map_gen {V : Set Bool} (h : T ⊆ V) (n : ℕ) (i : Cell T n) (j : Cell V n)
    (e : raw n i = raw n j) (x : A) :
    (SSet.normalizedChainComplexMap (incl T h) (coeff A)).f n (gen A T n i x) = gen A V n j x := by
  have he : (incl T h).app _ (cell T n i) = cell V n j := Subtype.ext e
  have H := SSet.ι_normalizedChainComplexMap_f (incl T h) (coeff A) (cell T n i)
  rw [he] at H; exact ConcreteCategory.congr_hom H x

end MobiusSeam
