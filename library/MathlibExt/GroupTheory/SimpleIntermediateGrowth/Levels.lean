/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleIntermediateGrowth.Blocks
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# The alternating groups of all levels

The tiles of level `k` consist of `8 ^ k` consecutive tiles of the line. If the tile `W` has at
least eight points, then the tile group contains the alternating groups of the tiles of all levels.

## Main definitions

* `levelAlt k W`: the alternating group of the tiles of level `k`, acting in the same way on all the
  tiles of level `k`.
* `selfHom e`: an injective endomorphism of the group of permutations of the line of tiles, which
  comes from an embedding of a tile in a block.

## Main results

* `alternatingGroup_le_blockGroup`: the block group contains the alternating group of the block.
* `blockIso_mem_tileGroup`: the tile group of the blocks is contained in the tile group.
* `levelAlt_le_tileGroup`: the tile group contains the alternating groups of all levels.
* `levelAlt_le_of_normalized`: a subgroup which is normalized by the alternating group of level `k`
  and contains one of its nontrivial elements contains it.
* `selfHom_mul_injective`: a product of an element of the image of `selfHom` and of a conjugate by
  `shiftElt` of such an element determines its two factors.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleIntermediateGrowth

open Equiv

universe v

/-! ### Alternating groups of blocks -/

section Blocks

variable {W : Type*} [Fintype W] [DecidableEq W]

/- The alternating group of a set with at least four elements is doubly transitive. -/
private lemma exists_alternating_map (hW : 4 ≤ Fintype.card W) {u v x y : W}
    (huv : u ≠ v) (hxy : x ≠ y) :
    ∃ a ∈ alternatingGroup W, a u = x ∧ a v = y := by
  obtain ⟨σ, hx, hy⟩ : ∃ σ : Perm W, σ u = x ∧ σ v = y := by
    have hv : swap u x v ≠ x := by
      intro h
      refine huv ((swap u x).injective ?_)
      rw [h, swap_apply_left]
    refine ⟨swap (swap u x v) y * swap u x, ?_, ?_⟩
    · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hv.symm hxy]
    · rw [Perm.mul_apply, swap_apply_left]
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h
  · exact ⟨σ, Perm.mem_alternatingGroup.2 h, hx, hy⟩
  · obtain ⟨w, hw, w', hw', hww'⟩ : ∃ w ∈ ({x, y}ᶜ : Finset W), ∃ w' ∈ ({x, y}ᶜ : Finset W),
        w ≠ w' := by
      refine Finset.one_lt_card.1 ?_
      have := Finset.card_le_two (a := x) (b := y)
      rw [Finset.card_compl]; omega
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hw hw'
    refine ⟨swap w w' * σ, ?_, ?_, ?_⟩
    · rw [Perm.mem_alternatingGroup, map_mul, h, Perm.sign_swap hww']; rfl
    · rw [Perm.mul_apply, hx, swap_apply_of_ne_of_ne (Ne.symm hw.1) (Ne.symm hw'.1)]
    · rw [Perm.mul_apply, hy, swap_apply_of_ne_of_ne (Ne.symm hw.2) (Ne.symm hw'.2)]

omit [DecidableEq W] in
private lemma exists_ne_ne (hW : 4 ≤ Fintype.card W) (x y z : W) : ∃ w, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  classical
  obtain ⟨w, hw⟩ : (({x, y, z} : Finset W)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have := Finset.card_le_three (a := x) (b := y) (c := z)
    omega
  exact ⟨w, by simpa using hw⟩

variable (e : Bool ↪ W)

/- If one point of the tile `p` is linked with a different point of the tile `q`, then all the
points of these two tiles are linked. -/
private lemma linked_tiles (hW : 4 ≤ Fintype.card W) {p q : Fin 8} {u v : W} (huv : u ≠ v)
    (h : Linked (blockGroup e) (p, u) (q, v)) (x y : W) :
    Linked (blockGroup e) (p, x) (q, y) := by
  have h1 : ∀ x y, x ≠ y → Linked (blockGroup e) (p, x) (q, y) := by
    intro x y hxy
    obtain ⟨a, ha, rfl, rfl⟩ := exists_alternating_map hW huv hxy
    exact h.conj (diag_mem_blockGroup e ha)
  rcases eq_or_ne x y with rfl | hxy
  · obtain ⟨z, hz, -⟩ := exists_ne_ne hW x x x
    obtain ⟨z', hz', hz'', -⟩ := exists_ne_ne hW x z z
    exact ((h1 x z hz.symm).trans (h1 z' z hz'').symm).trans (h1 z' x hz')
  · exact h1 x y hxy

/- An inner connector links the points of the two tiles which it joins. -/
private lemma linked_tiles_of_innerEdge (hW : 8 ≤ Fintype.card W) {p p' : Fin 8}
    {b b' : Bool} {l : Fin 4}
    (hp : innerEdge p b = some (l, p', b'))
    (h : ∀ x y, Linked (blockGroup e) (p, x) (p, y)) (x y : W) :
    Linked (blockGroup e) (p, x) (p', y) := by
  obtain ⟨u, hu⟩ : ∃ u, chi l u = true := by clear hp; revert l; decide
  obtain ⟨s, hs1, hs2, -⟩ := exists_ne_ne (by omega) (e false) (e true) (e true)
  obtain ⟨t, ht1, ht2, hts⟩ := exists_ne_ne (by omega) (e false) (e true) s
  have hs : ∀ b, s ≠ e b := by rintro (_ | _) <;> assumption
  have ht : ∀ b, t ≠ e b := by rintro (_ | _) <;> assumption
  have hb : ∀ c, ((p, e b) : Fin 8 × W) ≠ outerEnds e c := by
    intro c hc
    have h1 : p = outerTile c := congrArg Prod.fst hc
    have h2 : b = c := e.injective (congrArg Prod.snd hc)
    subst h2; subst h1
    rw [innerEdge_outerTile] at hp; exact absurd hp (by simp)
  have h1 : tri (p, s) (p, t) (p, e b) ∈ blockGroup e :=
    tri_mem_of_linked (by simpa using hts.symm) (by simpa using ht b) (by simpa using hs b)
      (h _ _) (h _ _)
  have h2 := tri_innerPerm_mem_blockGroup e u (fun c hc => hs c (congrArg Prod.snd hc))
    (fun c hc => ht c (congrArg Prod.snd hc)) hb h1
  rw [innerPerm, Matching.lift_of_notMem _ _ _ _ hs, Matching.lift_of_notMem _ _ _ _ ht,
    Matching.lift_end, innerMatching.crossFun_of_some (x := (p, b)) hp, ite_eq_left hu] at h2
  have hpp : ((p, s) : Fin 8 × W) ≠ (p, t) := by simpa using hts.symm
  have h3 : ((p, t) : Fin 8 × W) ≠ (p', e b') := fun h => ht b' (congrArg Prod.snd h)
  have h4 : ((p, s) : Fin 8 × W) ≠ (p', e b') := fun h => hs b' (congrArg Prod.snd h)
  rw [tri_rot hpp h4] at h2
  exact linked_tiles e (by omega) (ht b') (Or.inr ⟨(p, s), h3, h4.symm, hpp.symm, h2⟩) x y

/- The block group contains the alternating group of the block. -/
private theorem alternatingGroup_le_blockGroup (hW : 8 ≤ Fintype.card W) :
    alternatingGroup (Fin 8 × W) ≤ blockGroup e := by
  obtain ⟨x, hx1, hx2, hx⟩ := exists_tri_mem_blockGroup e hW
  have h21 : ((2 : Fin 8), e true) ≠ ((1 : Fin 8), e true) := by simp
  have h10 : ((1 : Fin 8), e true) ≠ ((0 : Fin 8), x) := by simp
  have h20 : ((2 : Fin 8), e true) ≠ ((0 : Fin 8), x) := by simp
  -- the first three tiles are linked
  have t20 : ∀ y z, Linked (blockGroup e) ((2 : Fin 8), y) ((0 : Fin 8), z) := by
    refine linked_tiles e (by omega) hx2.symm (Or.inr ⟨_, h20, h10.symm, h21, ?_⟩)
    have h1 := tri_mem_inv hx
    rwa [tri_rot h10.symm h20.symm, tri_rot h21.symm h10] at h1
  have t10 : ∀ y z, Linked (blockGroup e) ((1 : Fin 8), y) ((0 : Fin 8), z) := by
    refine linked_tiles e (by omega) hx2.symm (Or.inr ⟨_, h10, h20.symm, h21.symm, ?_⟩)
    rwa [tri_rot h21 h20] at hx
  have self : ∀ {p q : Fin 8}, (∀ y z, Linked (blockGroup e) (p, y) (q, z)) →
      ∀ y z, Linked (blockGroup e) (q, y) (q, z) :=
    fun h y z => (h x y).symm.trans (h x z)
  have t22 : ∀ y z, Linked (blockGroup e) ((2 : Fin 8), y) ((2 : Fin 8), z) :=
    self fun y z => (t20 z y).symm
  have t23 := linked_tiles_of_innerEdge e hW (p := 2) (b := false) (p' := 3) rfl t22
  have t34 := linked_tiles_of_innerEdge e hW (p := 3) (b := true) (p' := 4) rfl (self t23)
  have t45 := linked_tiles_of_innerEdge e hW (p := 4) (b := false) (p' := 5) rfl (self t34)
  have t56 := linked_tiles_of_innerEdge e hW (p := 5) (b := true) (p' := 6) rfl (self t45)
  have t67 := linked_tiles_of_innerEdge e hW (p := 6) (b := false) (p' := 7) rfl (self t56)
  have t30 : ∀ y z, Linked (blockGroup e) ((3 : Fin 8), y) ((0 : Fin 8), z) :=
    fun y z => (t23 x y).symm.trans (t20 x z)
  have t40 : ∀ y z, Linked (blockGroup e) ((4 : Fin 8), y) ((0 : Fin 8), z) :=
    fun y z => (t34 x y).symm.trans (t30 x z)
  have t50 : ∀ y z, Linked (blockGroup e) ((5 : Fin 8), y) ((0 : Fin 8), z) :=
    fun y z => (t45 x y).symm.trans (t40 x z)
  have t60 : ∀ y z, Linked (blockGroup e) ((6 : Fin 8), y) ((0 : Fin 8), z) :=
    fun y z => (t56 x y).symm.trans (t50 x z)
  have t70 : ∀ y z, Linked (blockGroup e) ((7 : Fin 8), y) ((0 : Fin 8), z) :=
    fun y z => (t67 x y).symm.trans (t60 x z)
  have key : ∀ (p : Fin 8) (y z : W), Linked (blockGroup e) (p, y) ((0 : Fin 8), z) := by
    intro p
    fin_cases p
    exacts [self t10, t10, t20, t30, t40, t50, t60, t70]
  refine alternatingGroup_le_of_linked fun y z => ?_
  exact (key y.1 y.2 x).trans (key z.1 z.2 x).symm

private lemma sign_innerMatching_cross : ∀ u : Conn, Perm.sign (innerMatching.cross u) = 1 := by
  decide +kernel

/- The tile group of the next level is contained in the tile group. -/
private theorem blockIso_mem_tileGroup (hW : 8 ≤ Fintype.card W) {σ : Perm (ℕ × (Fin 8 × W))}
    (hσ : σ ∈ tileGroup (outerEnds e)) : blockIso W σ ∈ tileGroup e := by
  have h : tileGroup (outerEnds e) ≤ (tileGroup e).comap (blockIso W).toMonoidHom := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨⟨u, k, hk⟩, rfl⟩
    have h1 : blockIso W (diag ℕ k) ∈ tileGroup e := alternatingGroup_le_blockGroup e hW hk
    have h2 : blockIso W (diag ℕ (innerPerm e u)) ∈ tileGroup e := by
      refine alternatingGroup_le_blockGroup e hW ?_
      rw [Perm.mem_alternatingGroup]
      exact (sign_viaEmbedding _ _).trans (sign_innerMatching_cross u)
    have h3 := conj_mem_tileGroup e u (mul_mem (mul_mem (inv_mem h2) h1) h2)
    have h4 : blockIso W (connPerm (outerEnds e) u) =
        connPerm e u * (blockIso W (diag ℕ (innerPerm e u)))⁻¹ := by
      rw [← blockIso_connPerm e u, map_mul]; group
    change blockIso W (connPerm (outerEnds e) u * diag ℕ k * (connPerm (outerEnds e) u)⁻¹) ∈
      tileGroup e
    rw [map_mul, map_mul, map_inv, h4]
    simpa [mul_assoc] using h3
  exact h hσ

end Blocks

/-! ### The alternating groups of all levels -/

/-- The alternating group acting diagonally on blocks of `8 ^ k` consecutive tiles. -/
def levelAlt : ℕ → (W : Type v) → [Fintype W] → [DecidableEq W] → Subgroup (Perm (ℕ × W))
  | 0, W, _, _ => (alternatingGroup W).map (diag ℕ)
  | k + 1, W, _, _ => (levelAlt k (Fin 8 × W)).map (blockIso W).toMonoidHom

section Levels

variable {W W' : Type v} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- Diagonal even permutations of a tile belong to the level-zero alternating group. -/
lemma diag_mem_levelAlt_zero {a : Perm W} (ha : a ∈ alternatingGroup W) :
    diag ℕ a ∈ levelAlt 0 W :=
  ⟨a, ha, rfl⟩

private lemma blockIso_mem_levelAlt_succ {k : ℕ} {σ : Perm (ℕ × (Fin 8 × W))}
    (hσ : σ ∈ levelAlt k (Fin 8 × W)) : blockIso W σ ∈ levelAlt (k + 1) W :=
  ⟨σ, hσ, rfl⟩

omit [DecidableEq W] in
private lemma card_le_card_block (hW : 8 ≤ Fintype.card W) : 8 ≤ Fintype.card (Fin 8 × W) := by
  rw [Fintype.card_prod, Fintype.card_fin]; omega

/-- For tiles of size at least eight, the tile group contains every level's alternating group. -/
theorem levelAlt_le_tileGroup (hW : 8 ≤ Fintype.card W) (e : Bool ↪ W) (k : ℕ) :
    levelAlt k W ≤ tileGroup e := by
  induction k generalizing W with
  | zero => rintro _ ⟨a, ha, rfl⟩; exact diag_mem e ha
  | succ k ih =>
    rintro _ ⟨σ, hσ, rfl⟩
    exact blockIso_mem_tileGroup e hW (ih (card_le_card_block hW) (outerEnds e) hσ)

private lemma diag_mem_alternatingGroup {a : Perm W} (ha : a ∈ alternatingGroup W) :
    diag (Fin 8) a ∈ alternatingGroup (Fin 8 × W) := by
  rw [Perm.mem_alternatingGroup] at ha ⊢
  have h : diag (Fin 8) a = prodCongrRight fun _ : Fin 8 => a := rfl
  rw [h, Perm.sign_prodCongrRight, Finset.prod_congr rfl fun _ _ => ha, Finset.prod_const_one]

private lemma levelAlt_le_succ (k : ℕ) : levelAlt k W ≤ levelAlt (k + 1) W := by
  induction k generalizing W with
  | zero =>
    rintro _ ⟨a, ha, rfl⟩
    have := blockIso_mem_levelAlt_succ (diag_mem_levelAlt_zero (diag_mem_alternatingGroup ha))
    rwa [blockIso_diag_diag] at this
  | succ k ih => exact Subgroup.map_mono ih

/-- The level alternating groups increase under inclusion. -/
lemma levelAlt_mono : Monotone fun k => levelAlt k W := monotone_nat_of_le_succ levelAlt_le_succ

private lemma viaEmbedding_mem_levelAlt (f : W ↪ W') (k : ℕ) {σ : Perm (ℕ × W)}
    (hσ : σ ∈ levelAlt k W) :
    σ.viaEmbedding (tileEmb ℕ f) ∈ levelAlt k W' := by
  induction k generalizing W W' with
  | zero =>
    obtain ⟨a, ha, rfl⟩ := hσ
    rw [viaEmbedding_diag]
    refine diag_mem_levelAlt_zero ?_
    rw [Perm.mem_alternatingGroup, sign_viaEmbedding]
    exact Perm.mem_alternatingGroup.1 ha
  | succ k ih =>
    obtain ⟨σ, hσ, rfl⟩ := hσ
    change (blockIso W σ).viaEmbedding (tileEmb ℕ f) ∈ _
    rw [viaEmbedding_blockIso]
    exact blockIso_mem_levelAlt_succ (ih _ hσ)

/-- For `|W| ≥ 8`, if a level group normalizes `N` and meets it nontrivially, it lies in `N`. -/
theorem levelAlt_le_of_normalized (hW : 8 ≤ Fintype.card W) (k : ℕ) (N : Subgroup (Perm (ℕ × W)))
    (hN : ∀ g ∈ levelAlt k W, ∀ x ∈ N, g * x * g⁻¹ ∈ N) {x : Perm (ℕ × W)} (hx : x ∈ levelAlt k W)
    (hx1 : x ≠ 1) (hxN : x ∈ N) : levelAlt k W ≤ N := by
  induction k generalizing W with
  | zero =>
    obtain ⟨a, ha, rfl⟩ := hx
    have : IsSimpleGroup (alternatingGroup W) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card]; omega)
    let N₀ : Subgroup (alternatingGroup W) := N.comap ((diag ℕ).comp (alternatingGroup W).subtype)
    have hN₀ : N₀.Normal := ⟨fun x hx g => by
      have := hN (diag ℕ (g : Perm W)) (diag_mem_levelAlt_zero g.2) _ hx
      change diag ℕ ((g * x * g⁻¹ : alternatingGroup W) : Perm W) ∈ N
      simpa using this⟩
    rcases hN₀.eq_bot_or_eq_top with h | h
    · refine absurd ?_ hx1
      have h1 : (⟨a, ha⟩ : alternatingGroup W) ∈ N₀ := hxN
      rw [h, Subgroup.mem_bot] at h1
      have h2 : a = 1 := congrArg Subtype.val h1
      rw [h2, map_one]
    · rintro _ ⟨b, hb, rfl⟩
      have : (⟨b, hb⟩ : alternatingGroup W) ∈ N₀ := by rw [h]; trivial
      exact this
  | succ k ih =>
    obtain ⟨x, hx, rfl⟩ := hx
    have h := ih (card_le_card_block hW) (N.comap (blockIso W).toMonoidHom) (fun g hg y hy => by
      have := hN _ (blockIso_mem_levelAlt_succ hg) _ hy
      change blockIso W (g * y * g⁻¹) ∈ N
      simpa using this) hx (by rintro rfl; exact hx1 (map_one _)) hxN
    rintro _ ⟨g, hg, rfl⟩
    exact h hg

/-! ### Self-similarity of the tile group -/

/-- The embedding of a tile in a block, which respects the outer ends. -/
def intoBlock (e : Bool ↪ W) : W ↪ Fin 8 × W :=
  ⟨fun w => (if w = e true then 7 else 0, w), fun _ _ h => congrArg Prod.snd h⟩

omit [Fintype W] in
private lemma intoBlock_apply (e : Bool ↪ W) (w : W) :
    intoBlock e w = (if w = e true then 7 else 0, w) := rfl

omit [Fintype W] in
private lemma trans_intoBlock (e : Bool ↪ W) : e.trans (intoBlock e) = outerEnds e := by
  ext b : 1
  change intoBlock e (e b) = (outerTile b, e b)
  cases b <;> simp [intoBlock_apply, outerTile]

/-- The endomorphism of line permutations induced by embedding each tile into a block. -/
noncomputable def selfHom (e : Bool ↪ W) : Perm (ℕ × W) →* Perm (ℕ × W) :=
  (blockIso W).toMonoidHom.comp (Perm.viaEmbeddingHom (tileEmb ℕ (intoBlock e)))

/-- For tiles of size at least eight, `selfHom` maps the tile group into itself. -/
lemma selfHom_mem_tileGroup (hW : 8 ≤ Fintype.card W) (e : Bool ↪ W) {σ : Perm (ℕ × W)}
    (hσ : σ ∈ tileGroup e) : selfHom e σ ∈ tileGroup e := by
  have := viaEmbedding_mem_tileGroup e (intoBlock e) hσ
  rw [trans_intoBlock] at this
  exact blockIso_mem_tileGroup e hW this

/-- The map `selfHom` sends level `k` alternating permutations to level `k + 1`. -/
lemma selfHom_mem_levelAlt (e : Bool ↪ W) (k : ℕ) {σ : Perm (ℕ × W)}
    (hσ : σ ∈ levelAlt k W) : selfHom e σ ∈ levelAlt (k + 1) W :=
  blockIso_mem_levelAlt_succ (viaEmbedding_mem_levelAlt (intoBlock e) k hσ)

/-- The permutation that swaps tiles 0 and 1 and tiles 7 and 6 within every block. -/
noncomputable def shiftElt (W : Type v) : Perm (ℕ × W) :=
  blockIso W (diag ℕ (prodCongr (swap 0 1 * swap 7 6) (Equiv.refl W)))

/-- The permutation `shiftElt` belongs to the alternating group at level one. -/
lemma shiftElt_mem : shiftElt W ∈ levelAlt 1 W := by
  refine blockIso_mem_levelAlt_succ (diag_mem_levelAlt_zero ?_)
  have h : prodCongr (swap 0 1 * swap 7 6) (Equiv.refl W) =
      prodCongrLeft fun _ : W => (swap 0 1 * swap 7 6 : Perm (Fin 8)) := rfl
  have h1 : Perm.sign (swap 0 1 * swap 7 6 : Perm (Fin 8)) = 1 := by decide
  rw [Perm.mem_alternatingGroup, h, Perm.sign_prodCongrLeft,
    Finset.prod_congr rfl fun _ _ => h1, Finset.prod_const_one]

omit [Fintype W] in
/-- Multiplying a `selfHom` image by a `shiftElt` conjugate of another determines both inputs. -/
lemma selfHom_mul_injective (e : Bool ↪ W) {σ σ' τ τ' : Perm (ℕ × W)}
    (h : selfHom e σ * (shiftElt W * selfHom e τ * (shiftElt W)⁻¹) =
      selfHom e σ' * (shiftElt W * selfHom e τ' * (shiftElt W)⁻¹)) : σ = σ' ∧ τ = τ' := by
  set j := tileEmb ℕ (intoBlock e) with hj
  set c : Perm (Fin 8 × W) := prodCongr (swap 0 1 * swap 7 6) (Equiv.refl W) with hc
  have h1 : ∀ σ : Perm (ℕ × W), selfHom e σ = blockIso W (σ.viaEmbedding j) := fun _ => rfl
  have h2 : shiftElt W = blockIso W (diag ℕ c) := rfl
  simp only [h1, h2, ← map_inv, ← map_mul] at h
  have h3 := (blockIso W).injective h
  have h4 : ∀ x : ℕ × W, (diag ℕ c⁻¹) (j x) ∉ Set.range j := by
    rintro ⟨t, w⟩ ⟨⟨t', w'⟩, hx⟩
    have h5 : (intoBlock e w').1 = (c⁻¹ (intoBlock e w)).1 := congrArg (fun z => z.2.1) hx
    have h6 : ∀ i : Fin 8, i = 0 ∨ i = 7 → ∀ i', i' = 0 ∨ i' = 7 →
        i' ≠ (swap 0 1 * swap 7 6 : Perm (Fin 8))⁻¹ i := by decide
    refine h6 (intoBlock e w).1 ?_ (intoBlock e w').1 ?_ h5
    · rw [intoBlock_apply]; split_ifs <;> simp
    · rw [intoBlock_apply]; split_ifs <;> simp
  have h5 : ∀ (τ : Perm (ℕ × W)) (x : ℕ × W),
      (diag ℕ c * τ.viaEmbedding j * diag ℕ c⁻¹) (j x) = j x := by
    intro τ x
    rw [Perm.mul_apply, Perm.mul_apply, Perm.viaEmbedding_apply_of_notMem _ _ _ (h4 x),
      ← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Perm.one_apply]
  have h6 : σ = σ' := by
    ext x : 1
    have := congrArg (fun π : Perm (ℕ × (Fin 8 × W)) => π (j x)) h3
    simp only [Perm.mul_apply (σ.viaEmbedding j), Perm.mul_apply (σ'.viaEmbedding j), h5,
      Perm.viaEmbedding_apply] at this
    exact j.injective this
  subst h6
  refine ⟨rfl, ?_⟩
  have h7 : τ.viaEmbedding j = τ'.viaEmbedding j := by simpa [mul_assoc] using h3
  exact Perm.viaEmbeddingHom_injective j h7

end Levels

end MathlibExt.GroupTheory.SimpleIntermediateGrowth
