/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Order.Minimal
public import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finiteness

/-!
# Maximal families with pairwise rank-one differences

Two nonzero rank-one maps with different kernels and different images have a difference of rank
at least two. Consequently a family containing zero must share an image line or a kernel
hyperplane. Translate back to classify the maximal families in matrix coordinates.
-/

namespace Matrix.RankOneClique

open Module LinearMap Submodule

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

private noncomputable abbrev rk (f : V →ₗ[K] W) := finrank K (range f)
private abbrev diam (S : Set (V →ₗ[K] W)) := ∀ f ∈ S, ∀ g ∈ S, rk (f - g) ≤ 1
private abbrev colFamily (L : Submodule K W) : Set (V →ₗ[K] W) := {f | range f ≤ L}
private abbrev rowFamily (H : Submodule K V) : Set (V →ₗ[K] W) := {f | H ≤ ker f}

omit [FiniteDimensional K W] in
private theorem rank_one {f : V →ₗ[K] W} (hf : f ≠ 0) (h : rk f ≤ 1) : rk f = 1 := by
  by_contra! hn
  have hz : rk f = 0 := by omega
  exact hf (range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))

omit [FiniteDimensional K W] in
private theorem pair {f g : V →ₗ[K] W} (hf : rk f = 1) (hg : rk g = 1) (h : rk (f - g) ≤ 1) :
    range f = range g ∨ ker f = ker g := by
  classical
  by_contra! bad
  have hk : finrank K (ker f) = finrank K (ker g) := by
    have := f.finrank_range_add_finrank_ker; have := g.finrank_range_add_finrank_ker
    change finrank K (range f) = 1 at hf; change finrank K (range g) = 1 at hg; omega
  have hfg : ¬ker f ≤ ker g := fun le => bad.2 (Submodule.eq_of_le_of_finrank_le le hk.ge)
  have hgf : ¬ker g ≤ ker f := fun le => bad.2 (Submodule.eq_of_le_of_finrank_le le hk.le).symm
  obtain ⟨u, hu, hfu⟩ := Set.not_subset.mp hgf
  obtain ⟨v, hv, hgv⟩ := Set.not_subset.mp hfg
  change g u = 0 at hu; change f u ≠ 0 at hfu
  change f v = 0 at hv; change g v ≠ 0 at hgv
  have h₁ : f u ∈ range (f - g) := ⟨u, by simp [hu]⟩
  have h₂ : g v ∈ range (f - g) := ⟨-v, by simp [hv]⟩
  have hr := rank_one (f := f - g) (by intro he; simp [he, hfu] at h₁) h
  have hfl := eq_span_singleton_of_mem_of_finrank_eq_one hf (mem_range_self f u) hfu
  have hgl := eq_span_singleton_of_mem_of_finrank_eq_one hg (mem_range_self g v) hgv
  exact bad.1 (hfl.trans ((eq_span_singleton_of_mem_of_finrank_eq_one hr h₁ hfu).symm.trans
    ((eq_span_singleton_of_mem_of_finrank_eq_one hr h₂ hgv).trans hgl.symm)))

private theorem cover {S : Set (V →ₗ[K] W)} (h₀ : 0 ∈ S) (hS : diam S) (hW : 2 ≤ finrank K W) :
    (∃ L : Submodule K W, finrank K L = 1 ∧ S ⊆ colFamily L) ∨
    (∃ H : Submodule K V, finrank K (V ⧸ H) = 1 ∧ S ⊆ rowFamily H) := by
  classical
  have hr (f) (hf : f ∈ S) (hne : f ≠ 0) : rk f = 1 :=
    rank_one hne (by simpa using hS f hf 0 h₀)
  by_cases ex : ∃ f ∈ S, f ≠ 0
  · obtain ⟨f,hf,hf₀⟩ := ex
    by_cases same : ∀ g ∈ S, g ≠ 0 → range g = range f
    · refine Or.inl ⟨range f, hr _ hf hf₀, fun g hg => ?_⟩
      by_cases h : g = 0
      · simp [colFamily, h]
      · exact (same _ hg h).le
    · push Not at same
      obtain ⟨g,hg,hg₀,hd⟩ := same
      have hker := (pair (hr g hg hg₀) (hr f hf hf₀) (hS g hg f hf)).resolve_left hd
      refine Or.inr ⟨ker f, f.quotKerEquivRange.finrank_eq.trans (hr _ hf hf₀), fun a ha => ?_⟩
      by_cases h : a = 0
      · simp [rowFamily, h]
      · rcases pair (hr a ha h) (hr f hf hf₀) (hS a ha f hf) with him | hker'
        · have hdiff : range a ≠ range g := fun he => hd (he.symm.trans him)
          have he := (pair (hr a ha h) (hr g hg hg₀) (hS a ha g hg)).resolve_left hdiff
          exact (he.trans hker).ge
        · exact hker'.ge
  · obtain ⟨w,hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := W)).mp (by omega)
    refine Or.inl ⟨K ∙ w, finrank_span_singleton hw, fun f hf => ?_⟩
    have he : f = 0 := by_contra fun hn => ex ⟨f,hf,hn⟩
    simp [he, colFamily]

omit [FiniteDimensional K V] in
private theorem col_diam {L : Submodule K W} (hL : finrank K L = 1) :
    diam (colFamily (V := V) L) := by
  intro f hf g hg
  apply le_trans (Submodule.finrank_mono (show range (f - g) ≤ L from ?_)) hL.le
  rintro _ ⟨v,rfl⟩; exact L.sub_mem (hf (mem_range_self f v)) (hg (mem_range_self g v))

omit [FiniteDimensional K W] in
private theorem row_diam {H : Submodule K V} (hH : finrank K (V ⧸ H) = 1) :
    diam (rowFamily (W := W) H) := by
  intro f hf g hg
  have h : H ≤ ker (f - g) := fun x hx => by simp [mem_ker.mp (hf hx), mem_ker.mp (hg hx)]
  have := Submodule.finrank_mono h
  have := H.finrank_quotient_add_finrank
  have := (f - g).finrank_range_add_finrank_ker
  dsimp only [rk]; omega

private theorem col_card (L : Submodule K W) (hL : finrank K L = 1) :
    (colFamily (V := V) L).ncard = Nat.card K ^ finrank K V := by
  let e : ↥(colFamily (V := V) L) ≃ (V →ₗ[K] L) := {
    toFun := fun f => f.val.codRestrict L fun v => f.prop (mem_range_self f.val v)
    invFun := fun f => ⟨L.subtype.comp f, fun _ ⟨v,hv⟩ => hv ▸ (f v).prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  change Nat.card _ = _
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap,
    hL, mul_one]

private theorem row_card (H : Submodule K V) (hH : finrank K (V ⧸ H) = 1) :
    (rowFamily (W := W) H).ncard = Nat.card K ^ finrank K W := by
  let e : ↥(rowFamily (W := W) H) ≃ ((V ⧸ H) →ₗ[K] W) := {
    toFun := fun f => H.liftQ f.val f.prop
    invFun := fun g => ⟨g.comp H.mkQ, fun x hx => by
      change g (H.mkQ x) = 0; rw [show H.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero H).mpr hx,
        map_zero]⟩
    left_inv := fun _ => rfl
    right_inv := fun g => LinearMap.ext fun x => by obtain ⟨v,rfl⟩ := H.mkQ_surjective x; rfl }
  change Nat.card _ = _
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap,
    hH, one_mul]

omit [FiniteDimensional K W] in
private theorem cross (hV : 2 ≤ finrank K V) (hW : 2 ≤ finrank K W) {H : Submodule K V}
    (hH : finrank K (V ⧸ H) = 1) {L : Submodule K W} (hL : finrank K L = 1) :
    (¬colFamily L ⊆ rowFamily H) ∧ (¬rowFamily H ⊆ colFamily L) := by
  classical
  obtain ⟨w,hw,hwn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show L ≠ ⊥ by
    rintro rfl; simp at hL)
  obtain ⟨x,hx,hxn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show H ≠ ⊥ by
    intro he; have h := H.finrank_quotient_add_finrank; rw [hH, he, finrank_bot] at h; omega)
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hxn
  have hy : L ≠ ⊤ := by rintro rfl; rw [finrank_top] at hL; omega
  obtain ⟨y,_,hy⟩ := Set.not_subset.mp (show ¬(⊤ : Submodule K W) ≤ L by simpa using hy)
  obtain ⟨z,hz⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := V ⧸ H)).mp (by omega)
  obtain ⟨v,rfl⟩ := H.mkQ_surjective z
  obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one K hz
  constructor
  · intro inc
    have he := inc (show f.smulRight w ∈ colFamily L from fun _ ⟨v,hv⟩ => hv ▸ L.smul_mem _ hw) hx
    exact hwn (by simpa [hf] using (mem_ker.mp he))
  · intro inc
    let F := (g.smulRight y).comp H.mkQ
    have he : F ∈ rowFamily H := by
      intro a ha; change g (H.mkQ a) • y = 0
      rw [show H.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero H).mpr ha, map_zero, zero_smul]
    have hyL := inc he (mem_range_self F v)
    change g (H.mkQ v) • y ∈ L at hyL
    rw [hg, one_smul] at hyL; exact hy hyL

private theorem centered [Finite K] {S : Set (V →ₗ[K] W)} (h₀ : 0 ∈ S) (hV : 2 ≤ finrank K V)
    (hW : 2 ≤ finrank K W) : Maximal diam S ↔
    (∃ L : Submodule K W, finrank K L = 1 ∧ S = colFamily L) ∨
    (∃ H : Submodule K V, finrank K (V ⧸ H) = 1 ∧ S = rowFamily H) := by
  have : Finite (V →ₗ[K] W) := Module.finite_of_finite K
  constructor
  · intro hm
    rcases cover h₀ hm.1 hW with ⟨L,hL,hl⟩ | ⟨H,hH,hh⟩
    · exact Or.inl ⟨L,hL,hm.eq_of_subset (col_diam hL) hl⟩
    · exact Or.inr ⟨H,hH,hm.eq_of_subset (row_diam hH) hh⟩
  · rintro (⟨L,hL,rfl⟩ | ⟨H,hH,rfl⟩)
    · refine ⟨col_diam hL, fun T hT inc => ?_⟩
      rcases cover (inc h₀) hT hW with ⟨L',hL',sub⟩ | ⟨H,hH,sub⟩
      · have he := Set.eq_of_subset_of_ncard_le (inc.trans sub) (by
          rw [col_card _ hL', col_card _ hL])
        exact he ▸ sub
      · exact False.elim ((cross hV hW hH hL).1 (inc.trans sub))
    · refine ⟨row_diam hH, fun T hT inc => ?_⟩
      rcases cover (inc h₀) hT hW with ⟨L,hL,sub⟩ | ⟨H',hH',sub⟩
      · exact False.elim ((cross hV hW hH hL).2 (inc.trans sub))
      · have he := Set.eq_of_subset_of_ncard_le (inc.trans sub) (by
          rw [row_card _ hH', row_card _ hH])
        exact he ▸ sub


private abbrev Mat (K : Type*) (d e : ℕ) := Matrix (Fin d) (Fin e) K
private abbrev Space (K : Type*) (d : ℕ) := Fin d → K

section Coordinates

variable {K : Type*} [Field K] {d e : ℕ}

private def chart (O : Mat K d e) : Mat K d e ≃ (Space K e →ₗ[K] Space K d) :=
  (Equiv.subRight O).trans Matrix.toLin'.toEquiv

private theorem diff_chart (O A B : Mat K d e) : chart O A - chart O B = toLin' (A - B) := by
  change toLin' (A - O) - toLin' (B - O) = _
  rw [← map_sub, sub_sub_sub_cancel_right]

private abbrev clique (S : Set (Mat K d e)) := S.Pairwise (fun A B => (A - B).rank = 1)

private theorem diam_image (O : Mat K d e) (S : Set (Mat K d e)) :
    diam (chart O '' S) ↔ clique S := by
  constructor
  · intro h A hA B hB hn
    have hr := h _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
    rw [diff_chart] at hr
    have he : toLin' (A - B) ≠ 0 := by
      intro hz; exact hn (sub_eq_zero.mp (Matrix.toLin'.injective (hz.trans (map_zero _).symm)))
    exact rank_one he hr
  · rintro h _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
    rw [diff_chart]; change (A - B).rank ≤ 1
    by_cases hh : A = B
    · simp [hh]
    · exact (h hA hB hh).le

private theorem max_image (O : Mat K d e) (S : Set (Mat K d e)) :
    Maximal diam (chart O '' S) ↔ Maximal clique S := by
  let f := chart O
  constructor
  · rintro ⟨hm,hm'⟩
    refine ⟨(diam_image O S).mp hm, fun T ht inc x hx => ?_⟩
    have hsub := hm' ((diam_image O T).mpr ht) (Set.image_mono inc)
    obtain ⟨y,hy,he⟩ := hsub ⟨x,hx,rfl⟩
    exact (f.injective he) ▸ hy
  · rintro ⟨hm,hm'⟩
    refine ⟨(diam_image O S).mpr hm, fun T ht inc y hy => ?_⟩
    have he : f '' (f ⁻¹' T) = T := Set.image_preimage_eq _ f.surjective
    have hd : diam (f '' (f ⁻¹' T)) := by rw [he]; exact ht
    have hs := hm' ((diam_image O _).mp hd) (fun x hx => inc ⟨x,hx,rfl⟩)
    exact ⟨f.symm y, hs (by change f (f.symm y) ∈ T; simpa using hy), f.apply_symm_apply _⟩

end Coordinates
end Matrix.RankOneClique

namespace Matrix

open Module LinearMap RankOneClique

/-- **Maximal cliques of the bilinear forms graph.** Fix a finite field of order $q$ and dimensions
$d,e\ge2$. A family of $d\times e$ matrices is inclusion-maximal among families whose distinct
members differ by rank one precisely when it is a translate of one of the following two families:
all maps with image contained in a fixed line, or all maps vanishing on a fixed hyperplane.
No ordering on $d,e$ is needed; when $d=e$ the two kinds of families remain distinct.

Source: A. L. Gavrilyuk and J. H. Koolen, *A characterization of the graphs of bilinear
$(d\times d)$-forms over $\mathbb F_2$*, Combinatorica 39 (2019), no. 2, 289–321,
[DOI](https://doi.org/10.1007/s00493-017-3573-4), read in
[arXiv:1511.09435v2](https://arxiv.org/pdf/1511.09435v2#page=3),
§1, pp. 2–3. For $e\ge d\ge2$ they identify the matrix graph with the graph on $d$-subspaces
disjoint from a fixed $e$-space. On p. 3 they give the two maximal families, through a fixed
$(d-1)$-subspace or inside a fixed $(d+1)$-subspace, and their respective sizes $q^e$ and $q^d$.
The matrix-coordinate formulation without a dimension ordering is given here. -/
public theorem maximal_pairwise_rank_sub_one_iff {K : Type*} [Field K] [Finite K] {d e : ℕ}
    (hd : 2 ≤ d) (he : 2 ≤ e) (S : Set (Matrix (Fin d) (Fin e) K)) :
    Maximal (fun T : Set (Matrix (Fin d) (Fin e) K) => T.Pairwise (fun A B => (A - B).rank = 1)) S ↔
      (∃ O, ∃ L : Submodule K (Fin d → K), finrank K L = 1 ∧
        S = {A | range (A - O).toLin' ≤ L}) ∨
      (∃ O, ∃ H : Submodule K (Fin e → K), finrank K ((Fin e → K) ⧸ H) = 1 ∧
        S = {A | H ≤ ker (A - O).toLin'}) := by
  classical
  have hv : 2 ≤ finrank K (Space K e) := by simpa [Space] using he
  have hw : 2 ≤ finrank K (Space K d) := by simpa [Space] using hd
  have hor (O : Mat K d e) : chart O O = 0 := by change toLin' (O - O) = 0; simp
  constructor
  · intro hm
    obtain ⟨O,hO⟩ : S.Nonempty := by
      by_contra! h
      have hc : clique ({0} : Set (Mat K d e)) := Set.pairwise_singleton ..
      have hle := hm.2 hc (by simp [h])
      simpa [h] using hle (Set.mem_singleton (0 : Mat K d e))
    let f := chart O
    have h0 : 0 ∈ f '' S := ⟨O,hO,hor O⟩
    have hc := (centered h0 hv hw).mp ((max_image O S).mpr hm)
    have pre (T) (ht : f '' S = T) : S = f ⁻¹' T := by
      rw [← ht, Set.preimage_image_eq _ f.injective]
    rcases hc with ⟨L,hL,hl⟩ | ⟨H,hH,hh⟩
    · exact Or.inl ⟨O,L,hL,pre _ hl⟩
    · exact Or.inr ⟨O,H,hH,pre _ hh⟩
  · rintro (⟨O,L,hL,rfl⟩ | ⟨O,H,hH,rfl⟩)
    · apply (max_image O _).mp
      change Maximal diam (chart O '' (chart O ⁻¹' colFamily L))
      rw [Set.image_preimage_eq _ (chart O).surjective]
      exact (centered (by simp [colFamily] : 0 ∈ colFamily (V := Space K e) L) hv hw).mpr
        (Or.inl ⟨L,hL,rfl⟩)
    · apply (max_image O _).mp
      change Maximal diam (chart O '' (chart O ⁻¹' rowFamily H))
      rw [Set.image_preimage_eq _ (chart O).surjective]
      exact (centered (by simp [rowFamily] : 0 ∈ rowFamily (W := Space K d) H) hv hw).mpr
        (Or.inr ⟨H,hH,rfl⟩)

/-- **Sizes of the two rank-one clique families.** For $d\times e$ matrices over $\mathbb F_q$ and
any center $O$, the differences $A-O$ with image in a fixed line give $q^e$ choices; those
vanishing on a fixed domain hyperplane give $q^d$ choices. Both counts include $A=O$.

Source: A. L. Gavrilyuk and J. H. Koolen,
*A characterization of the graphs of bilinear $(d\times d)$-forms over $\mathbb F_2$*,
Combinatorica 39 (2019), no. 2, 289–321,
[DOI](https://doi.org/10.1007/s00493-017-3573-4), read in
[arXiv:1511.09435v2](https://arxiv.org/pdf/1511.09435v2#page=3),
§1, p. 3 (in the subspace model for $e\ge d\ge2$). The formulas below in matrix coordinates
also hold in smaller dimensions whenever the stated subspaces exist. -/
public theorem ncard_rank_one_clique_families {K : Type*} [Field K] [Fintype K] {d e : ℕ}
    (O : Matrix (Fin d) (Fin e) K) :
    (∀ L : Submodule K (Fin d → K), finrank K L = 1 →
      Set.ncard {A | range (A - O).toLin' ≤ L} = Fintype.card K ^ e) ∧
    (∀ H : Submodule K (Fin e → K), finrank K ((Fin e → K) ⧸ H) = 1 →
      Set.ncard {A | H ≤ ker (A - O).toLin'} = Fintype.card K ^ d) := by
  let f := chart O
  have hc (T : Set (Space K e →ₗ[K] Space K d)) : (f ⁻¹' T).ncard = T.ncard := by
    rw [← Set.ncard_image_of_injective _ f.injective, Set.image_preimage_eq _ f.surjective]
  constructor
  · intro L hL; change (f ⁻¹' colFamily L).ncard = _
    rw [hc, col_card _ hL, Nat.card_eq_fintype_card]; simp [Space]
  · intro H hH; change (f ⁻¹' rowFamily H).ncard = _
    rw [hc, row_card _ hH, Nat.card_eq_fintype_card]; simp [Space]

end Matrix
