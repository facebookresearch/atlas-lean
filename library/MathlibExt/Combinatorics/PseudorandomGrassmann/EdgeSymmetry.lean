/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.GrassmannGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-!
# Symmetries of ordered Grassmann edges

An ordered adjacent pair has an adapted frame: a basis of the intersection followed by one
extra direction in each endpoint. An isomorphism between the spans of two such frames extends
to an automorphism of the whole ambient space.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap

local notation "𝔽₂" => ZMod 2
local notation "Vec" n:arg => (Fin n → 𝔽₂)

private def firstSide (r : ℕ) : (Vec r × 𝔽₂) →ₗ[𝔽₂] Vec r × (𝔽₂ × 𝔽₂) :=
  LinearMap.id.prodMap (LinearMap.inl 𝔽₂ 𝔽₂ 𝔽₂)

private def secondSide (r : ℕ) : (Vec r × 𝔽₂) →ₗ[𝔽₂] Vec r × (𝔽₂ × 𝔽₂) :=
  LinearMap.id.prodMap (LinearMap.inr 𝔽₂ 𝔽₂ 𝔽₂)

/-- **Vertex symmetry of the Grassmann graph.** For any two $\ell$-dimensional subspaces
$L,M$ of $\mathbb F_2^k$, an invertible linear map of $\mathbb F_2^k$ takes $L$ onto $M$.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemma 3.6; symmetry derived here)][barak2018shortcode]. -/
theorem exists_linearEquiv_map_vertex {k ℓ : ℕ} (L M : GrVertex k ℓ) :
    ∃ g : Vec k ≃ₗ[𝔽₂] Vec k, L.val.map g.toLinearMap = M.val := by
  let j := LinearEquiv.ofFinrankEq (R := 𝔽₂) L.val M.val (L.property.trans M.property.symm)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq j
  refine ⟨g, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change g x ∈ M.val
    exact hg ⟨x, hx⟩ ▸ (j ⟨x, hx⟩).property
  · intro y hy
    refine ⟨j.symm ⟨y, hy⟩, (j.symm ⟨y, hy⟩).property, ?_⟩
    simpa using (hg (j.symm ⟨y, hy⟩)).symm

private lemma adapted_frame {r k : ℕ} (L M : GrVertex k (r + 1)) (h : (Gr k (r + 1)).Adj L M) :
    ∃ f : (Vec r × (𝔽₂ × 𝔽₂)) →ₗ[𝔽₂] Vec k, Function.Injective f ∧
      range (f.comp (firstSide r)) = L.val ∧ range (f.comp (secondSide r)) = M.val := by
  have hne := (Gr k (r + 1)).ne_of_adj h
  let I := L.val ⊓ M.val
  have hd : finrank 𝔽₂ I = r := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, hdim | hdim⟩
    · simpa [I] using hdim
    · change finrank 𝔽₂ (L.val ⊓ M.val : Submodule 𝔽₂ (Vec k)) = r
      rw [inf_comm L.val M.val]
      simpa using hdim
  have hn (A B : GrVertex k (r + 1)) (hne' : A ≠ B) : ¬A.val ≤ B.val := fun hle ↦
    hne' (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (A.property.trans B.property.symm)))
  obtain ⟨u, hu, hum⟩ := IsConcreteLE.not_le_iff_exists.mp (hn L M hne)
  obtain ⟨v, hv, hvl⟩ := IsConcreteLE.not_le_iff_exists.mp (hn M L hne.symm)
  let e := LinearEquiv.ofFinrankEq (R := 𝔽₂) (Vec r) I (by rw [hd, finrank_fin_fun])
  let f := (I.subtype.comp e.toLinearMap).coprod
    ((toSpanSingleton 𝔽₂ (Vec k) u).coprod (toSpanSingleton 𝔽₂ (Vec k) v))
  have hf : Function.Injective f := by
    apply ker_eq_bot.mp (ker_eq_bot'.mpr ?_)
    rintro ⟨x, s, t⟩ hz
    change (e x : Vec k) + (s • u + t • v) = 0 at hz
    have hs : s = 0 := by
      by_contra hs'
      apply hum ((M.val.smul_mem_iff hs').mp ?_)
      have he : s • u = -((e x : Vec k) + t • v) :=
        eq_neg_of_add_eq_zero_left (by simpa only [add_left_comm] using hz)
      rw [he]
      exact M.val.neg_mem (M.val.add_mem (e x).property.2 (M.val.smul_mem _ hv))
    subst s
    simp only [zero_smul, zero_add] at hz
    have ht : t = 0 := by
      by_contra ht'
      apply hvl ((L.val.smul_mem_iff ht').mp ?_)
      rw [eq_neg_of_add_eq_zero_right hz]
      exact L.val.neg_mem (e x).property.1
    subst t
    simp only [zero_smul, add_zero] at hz
    have hx : x = 0 := e.injective (by simpa using (Subtype.ext hz : e x = 0))
    simp [hx]
  refine ⟨f, hf, ?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨⟨x, s⟩, rfl⟩
      change (e x : Vec k) + (s • u + (0 : 𝔽₂) • v) ∈ L.val
      simpa using L.val.add_mem (e x).property.1 (L.val.smul_mem s hu)
    · have hi : Function.Injective (firstSide r) :=
        fun _ _ hh ↦ congrArg (fun z : Vec r × (𝔽₂ × 𝔽₂) ↦ (z.1, z.2.1)) hh
      rw [finrank_range_of_inj (f := f.comp (firstSide r)) (hf.comp hi), L.property]
      simp [finrank_prod]
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨⟨x, t⟩, rfl⟩
      change (e x : Vec k) + ((0 : 𝔽₂) • u + t • v) ∈ M.val
      simpa using M.val.add_mem (e x).property.2 (M.val.smul_mem t hv)
    · have hi : Function.Injective (secondSide r) :=
        fun _ _ hh ↦ congrArg (fun z : Vec r × (𝔽₂ × 𝔽₂) ↦ (z.1, z.2.2)) hh
      rw [finrank_range_of_inj (f := f.comp (secondSide r)) (hf.comp hi), M.property]
      simp [finrank_prod]

/-- **Ordered edge symmetry of the Grassmann graph.** Given two ordered adjacent pairs
$(L,M)$ and $(L',M')$ of $(r+1)$-dimensional subspaces in $\mathbb F_2^k$, there is one
invertible linear map of the ambient space taking $L$ onto $L'$ and $M$ onto $M'$.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.2, adapted basis in the proof of Lemma 3.8)][barak2018shortcode]. -/
theorem exists_linearEquiv_map_edge {k r : ℕ} {L M L' M' : GrVertex k (r + 1)}
    (h : (Gr k (r + 1)).Adj L M) (h' : (Gr k (r + 1)).Adj L' M') :
    ∃ g : Vec k ≃ₗ[𝔽₂] Vec k,
      L.val.map g.toLinearMap = L'.val ∧ M.val.map g.toLinearMap = M'.val := by
  obtain ⟨f, hf, hL, hM⟩ := adapted_frame L M h
  obtain ⟨f', hf', hL', hM'⟩ := adapted_frame L' M' h'
  let j := LinearEquiv.ofInjective f hf
  let j' := LinearEquiv.ofInjective f' hf'
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (j.symm.trans j')
  have he : g.toLinearMap.comp f = f' := by
    apply LinearMap.ext
    intro x
    simpa [j, j'] using (hg (j x)).symm
  have hs (i : (Vec r × 𝔽₂) →ₗ[𝔽₂] Vec r × (𝔽₂ × 𝔽₂)) :
      (range (f.comp i)).map g.toLinearMap = range (f'.comp i) := by
    rw [← range_comp, ← comp_assoc, he]
  exact ⟨g, hL ▸ hL' ▸ hs (firstSide r), hM ▸ hM' ▸ hs (secondSide r)⟩

private def vertexPerm {k ℓ : ℕ} (g : Vec k ≃ₗ[𝔽₂] Vec k) : GrVertex k ℓ ≃ GrVertex k ℓ :=
  (Submodule.orderIsoMapComap g).toEquiv.subtypeEquiv fun L ↦ by
    change finrank 𝔽₂ L = ℓ ↔ finrank 𝔽₂ (L.map g.toLinearMap) = ℓ
    rw [g.finrank_map_eq]

private def grIso {k ℓ : ℕ} (g : Vec k ≃ₗ[𝔽₂] Vec k) : Gr k ℓ ≃g Gr k ℓ where
  toEquiv := vertexPerm g
  map_rel_iff' {L M} := by
    simp only [Gr, SimpleGraph.fromRel_adj, (vertexPerm g).injective.ne_iff]
    change (_ ∧ (finrank 𝔽₂ (L.val.map g.toLinearMap ⊓ M.val.map g.toLinearMap :
      Submodule 𝔽₂ (Vec k)) = _ ∨ finrank 𝔽₂ (M.val.map g.toLinearMap ⊓ L.val.map g.toLinearMap :
      Submodule 𝔽₂ (Vec k)) = _)) ↔ _
    rw [← Submodule.map_inf _ g.injective, ← Submodule.map_inf _ g.injective,
      g.finrank_map_eq, g.finrank_map_eq]

open Classical in
/-- **Regularity of the binary Grassmann graph.** Any two $\ell$-dimensional subspaces of
$\mathbb F_2^k$ have the same number of neighbors, including the case of an edgeless graph.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemma 3.6; regularity derived here)][barak2018shortcode]. -/
theorem gr_degree_eq {k ℓ : ℕ} (L M : GrVertex k ℓ) : (Gr k ℓ).degree L = (Gr k ℓ).degree M := by
  obtain ⟨g, hg⟩ := exists_linearEquiv_map_vertex L M
  have h : grIso g L = M := Subtype.ext hg
  subst M
  exact ((grIso g).degree_eq L).symm

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
