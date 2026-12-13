/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.LatticeLib.Basic
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.LatticeLib.Jigsaw

/-!
# Lifting a tile from `X × G₀` to `X × ℤ^ι`

Let `π₀ : ℤ^ι → G₀` be a surjective homomorphism onto a finite abelian group with kernel `L₀`.
Following T. Meyerovitch, S. Sanadhya and Y. Solomon, *A note on reduction of tiling problems*
(arXiv:2211.07140), Theorem 1.1 with one tile, a finite tile `F ⊆ X × G₀` containing `0` is
lifted to the finite tile
`F̃ = ⋃_{f ∈ F} (f.1, N σ₀(f.2)) + {0} × T_f ⊆ X × ℤ^ι`,
where `σ₀` is a section of `π₀` and `T_f` is a jigsaw tile (see `Jigsaw`): the jigsaw for `f = 0`
carries extra dominoes that force invariance under `N L₀`. Only the `ℤ^ι` directions are made
rigid; the group `X` is carried along fibrewise.

This file sets up the data and proves the rigidity statements for tilings by `F̃`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.LatticeLib

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture
open Jigsaw

/-- The data of the lifting construction: a surjection `π₀ : ℤ^ι → G₀` with a section `σ₀`
sending `0` to `0`, two distinct directions `i₀ ≠ i₁`, and `K` non-zero domino offsets `w k`.
Every unit vector `± e_i` occurs among the first `n₁` offsets; the others lie in the kernel of
`π₀`, are closed under negation and generate that kernel. -/
structure LiftData (ι G₀ : Type*) [DecidableEq ι] [AddCommGroup G₀] where
  /-- The direction of the line carrying the dominoes. -/
  i₀ : ι
  /-- A second direction. -/
  i₁ : ι
  hi : i₁ ≠ i₀
  /-- The surjection onto `G₀`. -/
  π₀ : (ι → ℤ) →+ G₀
  /-- A section of `π₀`. -/
  σ₀ : G₀ → ι → ℤ
  hσ : ∀ g, π₀ (σ₀ g) = g
  hσ0 : σ₀ 0 = 0
  /-- The number of dominoes of the special jigsaw. -/
  K : ℕ
  /-- The number of dominoes of the ordinary jigsaw. -/
  n₁ : ℕ
  hn₁ : n₁ ≤ K
  /-- The domino offsets. -/
  w : ℕ → ι → ℤ
  hw : ∀ k < K, w k ≠ 0
  hpos : ∀ i, ∃ k < n₁, w k = Pi.single i 1
  hneg : ∀ i, ∃ k < n₁, w k = -Pi.single i 1
  hL : ∀ k, n₁ ≤ k → k < K → π₀ (w k) = 0
  hLneg : ∀ k, n₁ ≤ k → k < K → ∃ k', n₁ ≤ k' ∧ k' < K ∧ w k' = -w k
  hgen : ∀ ℓ, π₀ ℓ = 0 → ℓ ∈ AddSubgroup.closure {v | ∃ k, n₁ ≤ k ∧ k < K ∧ w k = v}

namespace LiftData

variable {ι G₀ X : Type*} [DecidableEq ι] [AddCommGroup G₀] [AddCommGroup X]
variable (S : LiftData ι G₀)

/-- The side length of the jigsaw boxes. -/
def N : ℤ := side S.K

open Classical in
/-- The number of dominoes of the jigsaw attached to `f`: `K` for `f = 0`, else `n₁`. -/
noncomputable def typ (f : X × G₀) : ℕ := if f = 0 then S.K else S.n₁

/-- The jigsaw attached to `f`. -/
noncomputable def T (f : X × G₀) : Set (ι → ℤ) := tile S.i₀ S.K S.w (S.typ f)

/-- The cell of `f`: the position of its jigsaw inside the lifted tile. -/
def cellOf (f : X × G₀) : X × (ι → ℤ) := (f.1, S.N • S.σ₀ f.2)

/-- The lifted tile `F̃ = ⋃_{f ∈ F} cellOf f + {0} × T_f`. -/
noncomputable def lift (F : Set (X × G₀)) : Set (X × (ι → ℤ)) :=
  {z | ∃ f ∈ F, ∃ τ ∈ S.T f, z = S.cellOf f + (0, τ)}

variable {S}

/-- A jigsaw has at most `K` dominoes. -/
theorem typ_le (f : X × G₀) : S.typ f ≤ S.K := by
  unfold typ; split_ifs <;> simp [S.hn₁]

/-- A jigsaw has at least `n₁` dominoes. -/
theorem n₁_le_typ (f : X × G₀) : S.n₁ ≤ S.typ f := by
  unfold typ; split_ifs <;> simp [S.hn₁]

/-- The jigsaw of `0` has `K` dominoes. -/
@[simp] theorem typ_zero : S.typ (0 : X × G₀) = S.K := by simp [typ]

/-- Only the jigsaw of `0` has a domino of index at least `n₁`. -/
theorem eq_zero_of_lt_typ {f : X × G₀} {k : ℕ} (hk : S.n₁ ≤ k) (hk' : k < S.typ f) : f = 0 := by
  by_contra h
  simp only [typ, h, ite_false] at hk'
  omega

/-- The cell of `0` is `0`. -/
@[simp] theorem cellOf_zero : S.cellOf (0 : X × G₀) = 0 := by simp [cellOf, S.hσ0]

/-- The side length is positive. -/
theorem N_pos : 0 < S.N := side_pos _

/-- The section `σ₀` is injective. -/
theorem σ₀_injective : Function.Injective S.σ₀ := fun g g' h => by
  rw [← S.hσ g, ← S.hσ g', h]

/-- Multiplication by `N` is injective on `ℤ^ι`. -/
theorem smul_injective {u u' : ι → ℤ} (h : S.N • u = S.N • u') : u = u' :=
  smul_right_injective _ S.N_pos.ne' h

/-- The origin lies in the box. -/
theorem zero_mem_box : (0 : ι → ℤ) ∈ box S.N := fun _ => ⟨le_rfl, S.N_pos⟩

/-- Decomposition of a point of the jigsaw of `f` (see `Jigsaw.decomp`). -/
theorem decompT {f : X × G₀} {τ : ι → ℤ} (hτ : τ ∈ S.T f) :
    ∃ u r, r ∈ box S.N ∧ τ = S.N • u + r ∧
      ((u = 0 ∧ r ∉ dents S.i₀ S.K (S.typ f)) ∨
        ∃ k < S.typ f, u = S.w k ∧ r ∈ cell S.i₀ S.K k) :=
  decomp (typ_le f) hτ

/-- An element of the lifted tile determines its summand `f` and the jigsaw point `τ`. -/
theorem lift_unique {f f' : X × G₀} {τ τ' : ι → ℤ} (hτ : τ ∈ S.T f) (hτ' : τ' ∈ S.T f')
    (h : S.cellOf f + (0, τ) = S.cellOf f' + (0, τ')) : f = f' ∧ τ = τ' := by
  have h1 : f.1 = f'.1 := by simpa [cellOf] using congrArg Prod.fst h
  have h2 : S.N • S.σ₀ f.2 + τ = S.N • S.σ₀ f'.2 + τ' := by
    simpa [cellOf] using congrArg Prod.snd h
  obtain ⟨u, r, hr, rfl, hc⟩ := decompT hτ
  obtain ⟨u', r', hr', rfl, hc'⟩ := decompT hτ'
  have h3 : S.N • (S.σ₀ f.2 + u) + r = S.N • (S.σ₀ f'.2 + u') + r' := by
    rw [smul_add, smul_add, add_assoc, add_assoc]; exact h2
  obtain ⟨e1, rfl⟩ := eq_of_smul_add_eq hr hr' h3
  have fin : S.σ₀ f.2 = S.σ₀ f'.2 → u = u' → f = f' ∧ S.N • u + r = S.N • u' + r := by
    intro hs hu
    exact ⟨Prod.ext h1 (σ₀_injective hs), by rw [hu]⟩
  have hK : ∀ g : X × G₀, S.typ g ≤ S.K := typ_le
  rcases hc with ⟨rfl, hd⟩ | ⟨k, hk, rfl, hck⟩ <;>
    rcases hc' with ⟨rfl, hd'⟩ | ⟨k', hk', rfl, hck'⟩
  · exact fin (by simpa using e1) rfl
  · exfalso
    by_cases hkn : k' < S.n₁
    · exact hd (mem_dents_iff.mpr ⟨k', lt_of_lt_of_le hkn (n₁_le_typ f), hck'⟩)
    · have hf' := eq_zero_of_lt_typ (not_lt.mp hkn) hk'
      subst hf'
      have hσ : S.σ₀ f.2 = S.w k' := by simpa [S.hσ0] using e1
      have hg : f.2 = 0 := by
        rw [← S.hσ f.2, hσ, S.hL k' (not_lt.mp hkn) (lt_of_lt_of_le hk' (hK _))]
      have hf : f = 0 := Prod.ext (by simpa using h1) hg
      subst hf
      exact hd (mem_dents_iff.mpr ⟨k', by simpa using hk', hck'⟩)
  · exfalso
    by_cases hkn : k < S.n₁
    · exact hd' (mem_dents_iff.mpr ⟨k, lt_of_lt_of_le hkn (n₁_le_typ f'), hck⟩)
    · have hf := eq_zero_of_lt_typ (not_lt.mp hkn) hk
      subst hf
      have hσ : S.σ₀ f'.2 = S.w k := by simpa [S.hσ0] using e1.symm
      have hg : f'.2 = 0 := by
        rw [← S.hσ f'.2, hσ, S.hL k (not_lt.mp hkn) (lt_of_lt_of_le hk (hK _))]
      have hf : f' = 0 := Prod.ext (by simpa using h1.symm) hg
      subst hf
      exact hd' (mem_dents_iff.mpr ⟨k, by simpa using hk, hck⟩)
  · have hkk := eq_of_mem_cell (lt_of_lt_of_le hk (hK _)) (lt_of_lt_of_le hk' (hK _)) hck hck'
    subst hkk
    exact fin (by simpa using e1) rfl

variable {F : Set (X × G₀)} {A : Set (X × (ι → ℤ))}

/-- In a tiling by the lifted tile, every point is covered by a jigsaw copy. -/
theorem copies_cover (h : IsTiling (S.lift F) A) (z : X × (ι → ℤ)) :
    ∃ a ∈ A, ∃ f ∈ F, ∃ τ ∈ S.T f, z = a + S.cellOf f + (0, τ) := by
  obtain ⟨a, ha, _, ⟨f, hf, τ, hτ, rfl⟩, he⟩ := (isTiling_iff.mp h).1 z
  exact ⟨a, ha, f, hf, τ, hτ, by rw [← he, add_assoc]⟩

/-- In a tiling by the lifted tile, the jigsaw copies are disjoint. -/
theorem copies_unique (h : IsTiling (S.lift F) A) {a a' : X × (ι → ℤ)} (ha : a ∈ A)
    (ha' : a' ∈ A) {f f' : X × G₀} (hf : f ∈ F) (hf' : f' ∈ F) {τ τ' : ι → ℤ}
    (hτ : τ ∈ S.T f) (hτ' : τ' ∈ S.T f')
    (he : a + S.cellOf f + (0, τ) = a' + S.cellOf f' + (0, τ')) :
    a = a' ∧ f = f' ∧ τ = τ' := by
  obtain ⟨e1, e2⟩ := (isTiling_iff.mp h).2 a ha a' ha' _ ⟨f, hf, τ, hτ, rfl⟩ _
    ⟨f', hf', τ', hτ', rfl⟩ (by rw [← add_assoc, ← add_assoc]; exact he)
  exact ⟨e1, lift_unique hτ hτ' e2⟩

/-- **Forcing** (Meyerovitch–Sanadhya–Solomon, Lemma 2.1). In a tiling by the lifted tile, the
hole at the `k`-th domino of a jigsaw copy is filled by the matching bump, so there is a jigsaw
copy with at least `k + 1` dominoes whose cell is shifted by `-N w k`. -/
theorem forcing (h : IsTiling (S.lift F) A) {a : X × (ι → ℤ)} (ha : a ∈ A) {f : X × G₀}
    (hf : f ∈ F) {k : ℕ} (hk : k < S.typ f) :
    ∃ a' ∈ A, ∃ f' ∈ F, k < S.typ f' ∧
      a' + S.cellOf f' = a + S.cellOf f - (0, S.N • S.w k) := by
  obtain ⟨a', ha', f', hf', τ', hτ', he⟩ := copies_cover h (a + S.cellOf f + (0, dent S.i₀ S.K k))
  by_cases hm : τ' = side S.K • S.w k + dent S.i₀ S.K k ∧ k < S.typ f'
  · refine ⟨a', ha', f', hf', hm.2, ?_⟩
    rw [hm.1] at he
    have : a + S.cellOf f - (0, S.N • S.w k) =
        a + S.cellOf f + (0, dent S.i₀ S.K k) - (0, side S.K • S.w k + dent S.i₀ S.K k) := by
      ext <;> simp [N]
    rw [this, he]; ext <;> simp
  · exfalso
    obtain ⟨y, hy1, hy2⟩ := exists_witness S.hi (typ_le f) (typ_le f') hk hτ' hm
    obtain ⟨-, hff, e⟩ := copies_unique h ha ha' hf hf' hy1 hy2 (by
      have e2 : a' + S.cellOf f' + (0, τ' + y) = a' + S.cellOf f' + (0, τ') + (0, y) := by
        ext <;> simp [add_assoc]
      rw [e2, ← he]; ext <;> simp [add_assoc])
    subst hff
    exact dent_notMem_tile (typ_le f) hk S.hw (by
      have : dent S.i₀ S.K k = τ' := add_right_cancel e
      rw [this]; exact hτ')

/-- In a tiling by the lifted tile containing `0`, the tiling set is invariant under
`{0} × N L₀`. -/
theorem mem_iff_of_ker (h : IsTiling (S.lift F) A) (h0 : (0 : X × G₀) ∈ F) {ℓ : ι → ℤ}
    (hℓ : S.π₀ ℓ = 0) (a : X × (ι → ℤ)) : a ∈ A ↔ a + (0, S.N • ℓ) ∈ A := by
  have step : ∀ k, S.n₁ ≤ k → k < S.K → ∀ b ∈ A, b - (0, S.N • S.w k) ∈ A := by
    intro k hk1 hk2 b hb
    obtain ⟨a', ha', f', -, hk', he⟩ := forcing h hb h0 (by simpa using hk2)
    have hf' := eq_zero_of_lt_typ hk1 hk'
    subst hf'
    have e : a' = b - (0, S.N • S.w k) := by simpa using he
    exact e ▸ ha'
  have key : ∀ ℓ ∈ AddSubgroup.closure {v | ∃ k, S.n₁ ≤ k ∧ k < S.K ∧ S.w k = v},
      ∀ a, a ∈ A ↔ a + (0, S.N • ℓ) ∈ A := by
    intro ℓ hmem
    induction hmem using AddSubgroup.closure_induction with
    | mem v hv =>
      intro a
      obtain ⟨k, hk1, hk2, rfl⟩ := hv
      obtain ⟨k', hk1', hk2', hk'⟩ := S.hLneg k hk1 hk2
      constructor
      · intro ha
        convert step k' hk1' hk2' a ha using 1
        rw [hk']; ext <;> simp
      · intro ha
        convert step k hk1 hk2 _ ha using 1
        ext <;> simp
    | zero =>
      intro a
      rw [smul_zero, show ((0 : X), (0 : ι → ℤ)) = 0 from rfl, add_zero]
    | add u v _ _ hu hv =>
      intro a
      rw [hu a, hv (a + (0, S.N • u))]
      constructor <;> intro hh <;> convert hh using 1 <;> ext <;> simp [add_assoc]
    | neg u _ hu =>
      intro a
      rw [hu (a + (0, S.N • -u))]
      constructor <;> intro hh <;> convert hh using 1 <;> ext <;> simp
  exact key ℓ (S.hgen ℓ hℓ) a

end LiftData

end MathlibExt.Combinatorics.PeriodicTiling.LatticeLib
