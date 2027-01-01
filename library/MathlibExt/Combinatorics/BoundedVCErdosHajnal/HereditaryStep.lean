/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.OneRowStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Passing sparsification estimates to subsets

Bipartite pattern exclusion is hereditary, and the row-error and cardinality bounds for a
subtype transport back to the corresponding vertex set without changing their denominators.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- Compatibility for a monochromatic union: the blocks are disjoint and all cross entries
in the indicated direction have the specified color. -/
@[expose] public def Joined {V : Type*} (R : V → V → Bool) (c : Bool) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, R x y = c

/-- Shrinking both sides preserves a monochromatic join. -/
public theorem Joined.mono {V : Type*} {R : V → V → Bool} {c : Bool} {A B S T : Finset V}
    (h : Joined R c A B) (hs : S ⊆ A) (ht : T ⊆ B) : Joined R c S T :=
  ⟨h.1.mono hs ht, fun x hx y hy => h.2 x (hs hx) y (ht hy)⟩

/-- A monochromatic join in a symmetric relation is symmetric. -/
public theorem Joined.symm {V : Type*} {R : V → V → Bool} (sym : ∀ x y, R x y = R y x)
    {c : Bool} {A B : Finset V} (h : Joined R c A B) : Joined R c B A :=
  ⟨h.1.symm, fun x hx y hy => (sym x y).trans (h.2 y hy x hx)⟩

/-- A pattern absent from a table is also absent after pullback by an injective reindexing. -/
public theorem free_pullback {V W I J : Type*} {H : I → J → Bool} {R : V → V → Bool}
    (hf : ¬ BiCopy H R) (e : W ↪ V) : ¬ BiCopy H (fun i j => R (e i) (e j)) := by
  rintro ⟨f, g, fg, h⟩
  exact hf ⟨f.trans e, g.trans e, fun i j => e.injective.ne (fg i j), h⟩

/-- Restriction to a mapped set is equivalent to restriction in the injected coordinates. -/
public theorem restricted_map {V W : Type*} {e : W ↪ V} {R : V → V → Bool} {q : ℕ} {c : Bool}
    {A : Finset W} : Restricted R c q (A.map e) ↔ Restricted (fun x y => R (e x) (e y)) c q A := by
  have he (x : W) : (A.map e).filter (fun y => R (e x) y ≠ c) =
      (A.filter fun y => R (e x) (e y) ≠ c).map e := filter_map ..
  constructor
  · intro h x hx
    simpa only [he, card_map] using h _ (mem_map_of_mem e hx)
  · rintro h _ hx
    obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
    simpa only [he, card_map] using h _ hx'

/-- An injectively reindexed homogeneous set maps to a homogeneous set. -/
public theorem hom_map {V W : Type*} (e : W ↪ V) {R : V → V → Bool} {c : Bool} {A : Finset W}
    (h : Hom (fun x y => R (e x) (e y)) c A) : Hom R c (A.map e) := by
  rintro _ hx _ hy ne
  obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
  obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
  exact h _ hx' _ hy' (fun eq => ne (congrArg e eq))

/-- Suppose deleting the first row of `H` gives a pattern with reciprocal Erdős–Hajnal exponent
`a > 0`. In a symmetric table omitting `H`, let `S` be restricted at denominator `z`. For
`z, q > 0` and `k ≥ 2` with `z ≤ k`, `2q ≤ k`, `card J < k`, and `z * (2 * q) ^ a ≤ k`,
`S` contains either a subset restricted at denominator `q` or a monochromatic pair in its
original restricted color. The subset or first block has size at least `|S|/k^b` for a constant
`b ≥ 1`; the second block omits at most `3|S|/z` vertices of `S`. -/
public theorem hereditary_step {J : Type} [Fintype J] {m a : ℕ} (H : Fin (m + 1) → J → Bool)
    (ih : PatternEH (fun i : Fin m => H i.succ) a) (ha : 0 < a) : ∃ b : ℕ, 1 ≤ b ∧
    ∀ {V : Type} (R : V → V → Bool), (∀ x y, R x y = R y x) → ¬ BiCopy H R → ∀ S : Finset V,
    ∀ (c : Bool) (z q k : ℕ), Restricted R c z S → 0 < z → 0 < q →
      2 ≤ k → z ≤ k → 2 * q ≤ k → Fintype.card J < k → z * (2 * q) ^ a ≤ k →
      (∃ U ⊆ S, ∃ c', Restricted R c' q U ∧ S.card ≤ U.card * k ^ b) ∨
      ∃ A ⊆ S, ∃ B ⊆ S, Joined R c A B ∧ S.card ≤ A.card * k ^ b ∧
        z * (S.card - B.card) ≤ 3 * S.card := by
  classical
  obtain ⟨b, hb, step⟩ := one_row_step H ih ha
  refine ⟨b, hb, ?_⟩
  intro V R sym hf S c z q k hr hz hq hk zk qk jk mult
  let e := Function.Embedding.subtype (· ∈ S)
  have sub (A : Finset S) : A.map e ⊆ S := by
    rintro _ hx
    obtain ⟨x, _, rfl⟩ := mem_map.mp hx
    exact x.property
  have he : univ.map e = S := by ext x; simp [e]
  have h₀ := (restricted_map (e := e)).mp (he.symm ▸ hr)
  rcases step (fun i j => R (e i) (e j)) (fun i j => sym _ _) (free_pullback hf e) c z q k h₀
      hz hq hk zk qk jk mult with ⟨U, c', hU, hu⟩ | ⟨A, B, hd, hh, hw, hl⟩
  · exact Or.inl ⟨_, sub U, c', (restricted_map (e := e)).mpr hU, by simpa using hu⟩
  · refine Or.inr ⟨_, sub A, _, sub B, ⟨((disjoint_map e).mpr hd), ?_⟩, by simpa using hw,
      by simpa using hl⟩
    rintro _ hx _ hy
    obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
    exact hh _ hx' _ hy'

end MathlibExt.Combinatorics.PureBlocks
