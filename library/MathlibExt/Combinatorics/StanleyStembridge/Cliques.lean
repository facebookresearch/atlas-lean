/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.ColoringModular
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Coloring a clique with a finite palette

The product of vertex weights for an injective coloring depends only on its image. The number
of colorings realizing any fixed image is the factorial of the number of vertices.
-/

namespace StanleyStembridge

open MvPolynomial

private noncomputable def imageFiber {V K : Type*} [Fintype V] (s : Finset K) :
    {f : V ↪ K // Finset.univ.map f = s} ≃ (V ≃ ↥s) where
  toFun f := by
    let g (v : V) : s :=
      ⟨f.val v, f.property.subset (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)⟩
    apply Equiv.ofBijective g
    refine ⟨fun _ _ he => f.val.injective (congrArg Subtype.val he), fun k => ?_⟩
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp (f.property.symm.subset k.property)
    exact ⟨v, Subtype.ext hv⟩
  invFun g := by
    refine ⟨g.toEmbedding.trans (Function.Embedding.subtype _), Finset.ext fun k => ?_⟩
    constructor
    · rintro hk
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hk
      exact (g v).property
    · intro hk
      exact Finset.mem_map.mpr ⟨g.symm ⟨k, hk⟩, Finset.mem_univ _, congrArg Subtype.val
        (g.apply_symm_apply ⟨k, hk⟩)⟩
  left_inv _ := rfl
  right_inv _ := Equiv.ext fun _ => rfl

/-- Summing the vertex monomial over all injections of a finite vertex set into a finite color
palette gives the vertex factorial times the elementary symmetric polynomial of that degree. -/
public theorem sum_injective_coloring_monomials (V K R : Type*) [Fintype V] [Fintype K]
    [CommSemiring R] : ∑ f : V ↪ K, (∏ v, X (f v) : MvPolynomial K R) =
      (Fintype.card V).factorial * esymm K R (Fintype.card V) := by
  classical
  let S := {s : Finset K // s.card = Fintype.card V}
  let img (f : V ↪ K) : S := ⟨Finset.univ.map f, by simp⟩
  have hcard (s : S) : (Finset.univ.filter fun f : V ↪ K => img f = s).card =
      (Fintype.card V).factorial := by
    rw [← Fintype.card_coe]
    let e : ↥(Finset.univ.filter fun f : V ↪ K => img f = s) ≃
        {f : V ↪ K // Finset.univ.map f = s.val} := Equiv.subtypeEquivRight fun f => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change img f = s ↔ (img f).val = s.val
          exact Subtype.ext_iff
    exact (Fintype.card_congr (e.trans (imageFiber s.val))).trans
      (Fintype.card_equiv (Fintype.equivOfCardEq (by simp [s.property])))
  rw [esymm_eq_sum_subtype, Finset.mul_sum, ← Finset.sum_fiberwise Finset.univ img]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = ∑ _f ∈ Finset.univ.filter (fun f : V ↪ K => img f = s),
          (∏ i ∈ s.val, X i : MvPolynomial K R) := by
        apply Finset.sum_congr rfl
        intro f hf
        have he : Finset.univ.map f = s.val := congrArg Subtype.val (Finset.mem_filter.mp hf).2
        rw [← he, Finset.prod_map]
    _ = _ := by simp [hcard s, nsmul_eq_mul]

private def blockEquiv {ι K : Type*} {B : ι → Type*} (G : SimpleGraph (Sigma B))
    (hG : ∀ x y, G.Adj x y ↔ x.1 = y.1 ∧ x ≠ y) :
    {k : Sigma B → K // ∀ x y, G.Adj x y → k x ≠ k y} ≃ ((i : ι) → B i ↪ K) where
  toFun k i := ⟨fun v => k.val ⟨i, v⟩, fun {v w} h => by
    by_contra hn
    have hne : (⟨i, v⟩ : Sigma B) ≠ ⟨i, w⟩ := fun he => hn (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    exact k.property ⟨i, v⟩ ⟨i, w⟩ ((hG _ _).mpr ⟨rfl, hne⟩) h⟩
  invFun f := ⟨fun x => f x.1 x.2, by
    rintro ⟨i, v⟩ ⟨j, w⟩ h
    obtain ⟨rfl, hn⟩ := (hG _ _).mp h
    exact fun he => hn (congrArg (Sigma.mk i) ((f i).injective he))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- With any finite palette, the coloring polynomial of a disjoint union of cliques indexed
by `ι` is the product of a factorial times the corresponding elementary symmetric polynomial
for each vertex block. Empty blocks and palettes smaller than a block are allowed. -/
public theorem disjoint_cliques_polynomial {ι : Type*} [Fintype ι] (B : ι → Type*)
    [∀ i, Fintype (B i)]
    (K R : Type*) [Fintype K] [CommSemiring R] (G : SimpleGraph (Sigma B))
    (hG : ∀ x y, G.Adj x y ↔ x.1 = y.1 ∧ x ≠ y) :
    G.properColoringWeightSum (fun k : Sigma B → K => (∏ v, X (k v) : MvPolynomial K R)) =
      ∏ i, (Fintype.card (B i)).factorial * esymm K R (Fintype.card (B i)) := by
  classical
  let vertexDecEq : DecidableEq (Sigma B) := Classical.decEq _
  let C := {k : Sigma B → K // ∀ x y, G.Adj x y → k x ≠ k y}
  calc
    _ = ∑ k : C, (∏ v, X (k.val v) : MvPolynomial K R) := by
      unfold SimpleGraph.properColoringWeightSum
      apply Finset.sum_bij (fun f hf => (⟨f, (Finset.mem_filter.mp hf).2⟩ : C))
      · exact fun _ _ => Finset.mem_univ _
      · exact fun _ _ _ _ he => congrArg Subtype.val he
      · intro f _
        exact ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩, rfl⟩
      · exact fun _ _ => rfl
    _ = ∑ t : (i : ι) → B i ↪ K, (∏ i, ∏ v, X (t i v) : MvPolynomial K R) := by
      apply Fintype.sum_equiv (blockEquiv G hG)
      intro k
      exact Fintype.prod_sigma _
    _ = ∏ i, ∑ f : B i ↪ K, (∏ v, X (f v) : MvPolynomial K R) :=
      (Fintype.prod_sum (fun (i : ι) (f : B i ↪ K) => (∏ v, X (f v) : MvPolynomial K R))).symm
    _ = _ := by simp_rw [sum_injective_coloring_monomials]

end StanleyStembridge
