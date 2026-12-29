/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleIntermediateGrowth.Generation

/-!
# Tiles of different sizes, and the permutations of the blocks

## Main definitions

* `tileEmb`: an embedding of tiles, applied to all the tiles of the line.
* `blockGroup e`: the permutations of a block of eight tiles which belong to the tile group when
  they act in the same way on all the blocks.

## Main results

* `viaEmbedding_mem_tileGroup`: an embedding of tiles which respects the ends maps the tile group
  into the tile group.
* `exists_tri_mem_blockGroup`: if the tile has at least eight points, then the block group contains
  a 3-cycle.
* `tri_innerPerm_mem_blockGroup`: the inner connectors normalize the set of 3-cycles of the block
  group which fix the outer ends of the block.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleIntermediateGrowth

open Equiv

/-! ### Embeddings of tiles -/

section Embeddings

variable {W W' : Type*}

private lemma viaEmbedding_viaEmbedding {α β γ : Type*} (σ : Perm α) (f : α ↪ β) (g : β ↪ γ) :
    (σ.viaEmbedding f).viaEmbedding g = σ.viaEmbedding (f.trans g) := by
  ext c : 1
  by_cases hc : c ∈ Set.range g
  · obtain ⟨b, rfl⟩ := hc
    rw [Perm.viaEmbedding_apply]
    by_cases hb : b ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hb
      rw [Perm.viaEmbedding_apply]
      exact (Perm.viaEmbedding_apply σ (f.trans g) a).symm
    · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hb,
        Perm.viaEmbedding_apply_of_notMem σ (f.trans g)]
      rintro ⟨a, ha⟩
      exact hb ⟨a, g.injective ha⟩
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hc, Perm.viaEmbedding_apply_of_notMem]
    rintro ⟨a, ha⟩
    exact hc ⟨f a, ha⟩

/-- An embedding of tiles, applied to all the tiles of `T × W`. -/
def tileEmb (T : Type*) (f : W ↪ W') : T × W ↪ T × W' := (Function.Embedding.refl T).prodMap f

/-- Extending a diagonal action along a tile embedding gives the diagonal of the extended action. -/
lemma viaEmbedding_diag (T : Type*) (f : W ↪ W') (a : Perm W) :
    (diag T a).viaEmbedding (tileEmb T f) = diag T (a.viaEmbedding f) := by
  ext x : 1
  obtain ⟨t, w⟩ := x
  rw [diag_apply]
  by_cases hw : w ∈ Set.range f
  · obtain ⟨w, rfl⟩ := hw
    rw [Perm.viaEmbedding_apply]
    exact Perm.viaEmbedding_apply (diag T a) (tileEmb T f) (t, w)
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hw, Perm.viaEmbedding_apply_of_notMem]
    rintro ⟨y, hy⟩
    exact hw ⟨y.2, congrArg Prod.snd hy⟩

private lemma viaEmbedding_connPerm (f : W ↪ W') (e : Bool ↪ W) (u : Conn) :
    (connPerm e u).viaEmbedding (tileEmb ℕ f) = connPerm (e.trans f) u :=
  viaEmbedding_viaEmbedding _ _ _

/-- Extending permutations along a tile embedding commutes with regrouping tiles into blocks. -/
lemma viaEmbedding_blockIso (f : W ↪ W') (σ : Perm (ℕ × (Fin 8 × W))) :
    (blockIso W σ).viaEmbedding (tileEmb ℕ f) =
      blockIso W' (σ.viaEmbedding (tileEmb ℕ (tileEmb (Fin 8) f))) := by
  ext x : 1
  obtain ⟨⟨q, p, w⟩, rfl⟩ := (blockEquiv W').surjective x
  rw [blockIso_apply]
  by_cases hw : w ∈ Set.range f
  · obtain ⟨w, rfl⟩ := hw
    have h1 : blockEquiv W' (q, (p, f w)) = tileEmb ℕ f (blockEquiv W (q, (p, w))) := rfl
    have h2 : (q, (p, f w)) = tileEmb ℕ (tileEmb (Fin 8) f) (q, (p, w)) := rfl
    rw [h1, h2, Perm.viaEmbedding_apply, Perm.viaEmbedding_apply, blockIso_apply]
    rfl
  · rw [Perm.viaEmbedding_apply_of_notMem, Perm.viaEmbedding_apply_of_notMem]
    · rintro ⟨y, hy⟩
      exact hw ⟨y.2.2, congrArg (fun z => z.2.2) hy⟩
    · rintro ⟨y, hy⟩
      exact hw ⟨y.2, congrArg Prod.snd hy⟩

/-- Extending a permutation along an embedding of finite sets preserves its sign. -/
lemma sign_viaEmbedding [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] (f : W ↪ W')
    (a : Perm W) : Perm.sign (a.viaEmbedding f) = Perm.sign a := by
  classical
  rw [← Perm.sign_extendDomain a (Equiv.ofInjective f.1 f.2)]
  congr 1
  unfold Perm.viaEmbedding
  congr!

end Embeddings

section TileGroup

variable {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- Extending along a tile embedding sends the tile group into that for the embedded ends. -/
lemma viaEmbedding_mem_tileGroup (e : Bool ↪ W) (f : W ↪ W') {σ : Perm (ℕ × W)}
    (hσ : σ ∈ tileGroup e) : σ.viaEmbedding (tileEmb ℕ f) ∈ tileGroup (e.trans f) := by
  have h : tileGroup e ≤ (tileGroup (e.trans f)).comap (Perm.viaEmbeddingHom (tileEmb ℕ f)) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨⟨u, a, ha⟩, rfl⟩
    have h1 : (connPerm e u * diag ℕ a * (connPerm e u)⁻¹).viaEmbedding (tileEmb ℕ f) =
        connPerm (e.trans f) u * diag ℕ (a.viaEmbedding f) * (connPerm (e.trans f) u)⁻¹ := by
      rw [← viaEmbedding_diag, ← viaEmbedding_connPerm]
      simp only [← Perm.viaEmbeddingHom_apply, map_mul, map_inv]
    change (connPerm e u * diag ℕ a * (connPerm e u)⁻¹).viaEmbedding (tileEmb ℕ f) ∈
      tileGroup (e.trans f)
    rw [h1]
    refine conj_diag_mem _ _ ?_
    rw [Perm.mem_alternatingGroup, sign_viaEmbedding]
    exact Perm.mem_alternatingGroup.1 ha
  exact h hσ

omit [DecidableEq W] in
/- A tile with at least eight points contains the smallest tile. -/
private lemma exists_emb (e : Bool ↪ W) (hW : 8 ≤ Fintype.card W) :
    ∃ f : Fin 8 ↪ W, baseEnds.trans f = e := by
  classical
  obtain ⟨g⟩ : Nonempty (Fin 8 ↪ W) := Function.Embedding.nonempty_of_card_le (by simpa using hW)
  let g₁ := g.trans (swap (g 0) (e false)).toEmbedding
  have h1 : g₁ 0 = e false := by simp [g₁]
  let g₂ := g₁.trans (swap (g₁ 7) (e true)).toEmbedding
  refine ⟨g₂, ?_⟩
  ext b
  cases b
  · change swap (g₁ 7) (e true) (g₁ 0) = e false
    rw [swap_apply_of_ne_of_ne (g₁.injective.ne (by decide)) (by rw [h1]; simp), h1]
  · change swap (g₁ 7) (e true) (g₁ 7) = e true
    simp

/-- Block permutations whose diagonal action on the line belongs to the tile group. -/
noncomputable def blockGroup (e : Bool ↪ W) : Subgroup (Perm (Fin 8 × W)) :=
  (tileGroup e).comap ((blockIso W).toMonoidHom.comp (diag ℕ))

private lemma mem_blockGroup {e : Bool ↪ W} {k : Perm (Fin 8 × W)} :
    k ∈ blockGroup e ↔ blockIso W (diag ℕ k) ∈ tileGroup e := Iff.rfl

/-- The diagonal action of an even tile permutation belongs to the block group. -/
lemma diag_mem_blockGroup (e : Bool ↪ W) {a : Perm W} (ha : a ∈ alternatingGroup W) :
    diag (Fin 8) a ∈ blockGroup e := by
  rw [mem_blockGroup, blockIso_diag_diag]; exact diag_mem e ha

/-- With at least eight points per tile, the block group has a 3-cycle meeting tiles 0, 1 and 2. -/
lemma exists_tri_mem_blockGroup (e : Bool ↪ W) (hW : 8 ≤ Fintype.card W) :
    ∃ x, x ≠ e false ∧ x ≠ e true ∧
      tri ((2 : Fin 8), e true) ((1 : Fin 8), e true) ((0 : Fin 8), x) ∈ blockGroup e := by
  obtain ⟨f, rfl⟩ := exists_emb e hW
  refine ⟨f 3, f.injective.ne (by decide), f.injective.ne (by decide), ?_⟩
  have h := viaEmbedding_mem_tileGroup baseEnds f evLine_detWord_mem
  rw [evLine_detWord, viaEmbedding_blockIso, viaEmbedding_diag, viaEmbedding_tri] at h
  exact h

/-- Conjugation by inner connectors keeps in the block group its 3-cycles off the outer ends. -/
lemma tri_innerPerm_mem_blockGroup (e : Bool ↪ W) (u : Conn) {x y z : Fin 8 × W}
    (hx : ∀ b, x ≠ outerEnds e b) (hy : ∀ b, y ≠ outerEnds e b) (hz : ∀ b, z ≠ outerEnds e b)
    (h : tri x y z ∈ blockGroup e) :
    tri (innerPerm e u x) (innerPerm e u y) (innerPerm e u z) ∈ blockGroup e := by
  have hi : ∀ x, (∀ b, x ≠ outerEnds e b) → ∀ b, innerPerm e u x ≠ outerEnds e b := by
    intro x hx b hb
    refine hx b ((innerPerm e u).injective ?_)
    rw [hb, outerEnds_apply, innerPerm_outerTile]
  rw [mem_blockGroup] at h ⊢
  have h1 := conj_mem_tileGroup e u h
  rw [← blockIso_connPerm] at h1
  rw [← map_inv, ← map_mul, ← map_mul] at h1
  convert h1 using 2
  rw [mul_inv_rev, ← map_inv (diag ℕ)]
  rw [show connPerm (outerEnds e) u * diag ℕ (innerPerm e u) * diag ℕ (tri x y z) *
      (diag ℕ (innerPerm e u)⁻¹ * (connPerm (outerEnds e) u)⁻¹) = connPerm (outerEnds e) u *
        diag ℕ (innerPerm e u * tri x y z * (innerPerm e u)⁻¹) * (connPerm (outerEnds e) u)⁻¹ by
      simp only [map_mul, mul_assoc], conj_tri, eq_mul_inv_iff_mul_eq]
  have hfix : ∀ b, tri (innerPerm e u x) (innerPerm e u y) (innerPerm e u z) (outerEnds e b) =
      outerEnds e b := fun b => tri_apply_of_ne (hi x hx b).symm (hi y hy b).symm (hi z hz b).symm
  generalize tri (innerPerm e u x) (innerPerm e u y) (innerPerm e u z) = k at hfix
  ext v : 1
  obtain ⟨t, w⟩ := v
  rw [Perm.mul_apply, Perm.mul_apply, diag_apply, diag_apply]
  by_cases hw : ∃ b, w = outerEnds e b
  · obtain ⟨b, rfl⟩ := hw
    rw [connPerm, Matching.lift_end, hfix, hfix, Matching.lift_end]
  · push Not at hw
    have hw' : ∀ b, k w ≠ outerEnds e b := fun b hb => hw b (k.injective (by rw [hb, hfix]))
    rw [connPerm, Matching.lift_of_notMem _ _ _ _ hw, Matching.lift_of_notMem _ _ _ _ hw']

end TileGroup

end MathlibExt.GroupTheory.SimpleIntermediateGrowth
