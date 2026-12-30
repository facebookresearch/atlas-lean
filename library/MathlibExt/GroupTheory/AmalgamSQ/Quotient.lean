/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Relations
public import MathlibExt.GroupTheory.AmalgamSQ.RigidSegment
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A quotient containing a prescribed two-generator group

The ordinary groups act by turns of two types. The extra group acts by turns
of the first type and centralizes the stabilizer of the origin. This last
property lets us obtain rigidity using only ordinary turns. The two relations
then express the extra generators in the ordinary image, while the bounded
orbit of the extra group gives injectivity.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

open MulAction Subgroup

/-- Data for the enlarged action. The two ordinary subgroups lie in the image
of the source. Together with the extra group they generate the acting group. -/
structure Enlarged (J D G V : Type) [Group J] [Group D] [Group G] [MulAction G V] where
  /-- The homomorphism from the original group. -/
  source : J →* G
  /-- The homomorphism from the extra group. -/
  extra : D →* G
  /-- Ordinary subgroup of type zero. -/
  A : Subgroup G
  /-- Ordinary subgroup of type one. -/
  B : Subgroup G
  /-- The first subgroup comes from the source. -/
  left : A ≤ source.range
  /-- The second subgroup comes from the source. -/
  right : B ≤ source.range
  /-- The three images generate. -/
  span : ∀ K : Subgroup G, A ≤ K → B ≤ K → extra.range ≤ K → K = ⊤
  /-- System of turns. -/
  F : Turns V (Fin 2)
  /-- Any two edges can be joined. -/
  conn : F.Connected
  /-- There is no closed gallery. -/
  tree : F.Acyclic
  /-- The action preserves types of turns. -/
  act : F.Preserves G
  /-- The base edge. -/
  o : V
  /-- Every edge is a translate of the base edge. -/
  trans : ∀ y, ∃ g : G, g • o = y
  /-- The base edge has finite stabilizer. -/
  finite : Finite (stabilizer G o)
  /-- First-factor elements moving the base edge make turns of type zero. -/
  turnA : ∀ a ∈ A, a • o ≠ o → F.step o 0 (a • o)
  /-- Second-factor elements moving the base edge make turns of type one. -/
  turnB : ∀ b ∈ B, b • o ≠ o → F.step o 1 (b • o)
  /-- Two choices in the first factor are distinct in both directions. -/
  pair : ∃ a ∈ A, ∃ a' ∈ A, a • o ≠ o ∧ a' • o ≠ o ∧ a • o ≠ a' • o ∧ a⁻¹ • o ≠ a'⁻¹ • o
  /-- There is a nontrivial second-factor turn. -/
  second : ∃ b ∈ B, b • o ≠ o
  /-- Extra turns commute with the edge stabilizer. -/
  central : ∀ (d : D) (g : G), g • o = o → g * extra d = extra d * g
  /-- Every nonidentity extra element makes a turn of type zero and reaches
  an edge outside the ordinary first-factor orbit. -/
  special : ∀ d : D, d ≠ 1 → F.step o 0 (extra d • o) ∧ ∀ a ∈ A, a • o ≠ extra d • o

namespace Enlarged

variable {J D G V : Type} [Group J] [Group D] [Group G] [MulAction G V]
    (E : Enlarged J D G V)

private theorem ordinary (K : Subgroup G)
    (hp : E.F.positive E.source.range E.o ⊆ (K : Set G)) : E.A ≤ K ∧ E.B ≤ K := by
  obtain ⟨a, ha, a', ha', he, he', _, hne⟩ := E.pair
  obtain ⟨b, hb, hb'⟩ := E.second
  have pairs : ∀ u ∈ E.B, u • E.o ≠ E.o → ∀ v ∈ E.A, v • E.o ≠ E.o → u * v ∈ K :=
    fun u hu h v hv h' => hp (Turns.pair_mem E.act (E.right hu) (E.left hv)
      (E.turnB u hu h) (E.turnA v hv h'))
  have hl : E.A ≤ K := by
    intro x hx
    obtain ⟨v, hv, hn, hn'⟩ :
        ∃ v ∈ E.A, v • E.o ≠ E.o ∧ x • E.o ≠ v⁻¹ • E.o := by
      by_cases h : x • E.o = a⁻¹ • E.o
      · exact ⟨a', ha', he', by rw [h]; exact hne⟩
      · exact ⟨a, ha, he, h⟩
    have h1 := pairs b hb hb' v hv hn
    have h2 := pairs b hb hb' (v * x) (E.A.mul_mem hv hx) (by
      rw [mul_smul, ne_eq, smul_eq_iff_eq_inv_smul]
      exact hn')
    rw [← mul_assoc] at h2
    simpa only [inv_mul_cancel_left] using K.mul_mem (K.inv_mem h1) h2
  have hr (u : G) (hu : u ∈ E.B) (hne : u • E.o ≠ E.o) : u ∈ K := by
    simpa only [mul_inv_cancel_right] using
      K.mul_mem (pairs u hu hne a ha he) (K.inv_mem (hl ha))
  refine ⟨hl, ?_⟩
  intro x hx
  by_cases h : x • E.o = E.o
  · have := hr (b * x) (E.B.mul_mem hb hx) (by rw [mul_smul, h]; exact hb')
    simpa only [inv_mul_cancel_left] using K.mul_mem (K.inv_mem (hr b hb hb')) this
  · exact hr x hx h

private theorem step_dist {x y : V} {i : Fin 2} (h : E.F.step x i y) :
    (E.conn.tree E.tree).dist x y = 1 :=
  E.conn.dist_eq E.tree (.one h)

private theorem make_break {L : ℤ} (M : Model (E.conn.tree E.tree) G L)
    {a z : G} (hx : M.path 0 = E.o) (hy : M.path (-1) = a⁻¹ • E.o)
    (ha : E.F.step E.o 0 (a • E.o)) (hz : E.F.step E.o 0 (z • E.o))
    (hne : a • E.o ≠ z • E.o) (hinv : a⁻¹ • E.o ≠ z⁻¹ • E.o) : M.Break (a⁻¹ * z) := by
  have inv (g : G) (h : E.F.step E.o 0 (g • E.o)) : E.F.step E.o 0 (g⁻¹ • E.o) := by
    simpa using E.act g⁻¹ (E.F.flip h)
  have iso := E.act.iso E.conn E.tree
  apply Model.break_of_dist
  · rw [hx, mul_smul, ← iso a E.o, smul_inv_smul]
    exact E.step_dist ((E.F.fold (E.F.flip ha) hz).resolve_left hne)
  · rw [hy, mul_smul, iso, ← iso z⁻¹ E.o, inv_smul_smul]
    exact E.step_dist ((E.F.fold (E.F.flip (inv z hz)) (inv a ha)).resolve_left hinv.symm)
  · rw [hx, hy, mul_smul, iso]
    exact E.step_dist hz

variable [FaithfulSMul G V]

private theorem trivial (K : Subgroup G) (hle : K ≤ stabilizer G E.o)
    (h : E.F.positive E.source.range E.o ⊆ ↑(normalizer (K : Set G))) : K = ⊥ := by
  obtain ⟨hl, hr⟩ := E.ordinary _ h
  have hn : K.Normal := by
    apply normalizer_eq_top_iff.mp
    apply E.span _ hl hr
    rintro _ ⟨d, rfl⟩
    apply Subgroup.centralizer_le_normalizer
    exact fun g hg => E.central d g (hle hg)
  apply (K.eq_bot_iff_forall).mpr
  intro g hg
  apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
  intro y
  obtain ⟨a, rfl⟩ := E.trans y
  have h1 : (a⁻¹ * g * a) • E.o = E.o :=
    hle (by simpa using hn.conj_mem g hg a⁻¹)
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h1
  rwa [one_smul]

private theorem impose (d : Bool → D) (hne : ∀ i, d i ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ (∀ g ∈ N, (E.conn.tree E.tree).Bounded g → g = 1) ∧
      ∀ i, ∃ h ∈ E.source.range, h * E.extra (d i) ∈ N := by
  obtain ⟨a, ha, a', ha', he, he', hn, hn'⟩ := E.pair
  obtain ⟨b, hb, hb'⟩ := E.second
  have hA := E.turnA a ha he
  obtain ⟨L, M, hm, hx, hy⟩ := Turns.model E.act E.conn E.tree E.finite E.trivial
    (E.left ha) (E.right hb) hA (E.turnB b hb hb')
  refine Model.relations hm (E.left (E.A.mul_mem (E.A.inv_mem ha) ha'))
    (E.make_break M hx hy hA (E.turnA a' ha' he') hn hn') (E.left (E.A.inv_mem ha))
    (fun i => E.extra (d i)) ?_
  intro i
  obtain ⟨ht, hu⟩ := E.special (d i) (hne i)
  apply E.make_break M hx hy hA ht (hu a ha)
  simpa only [map_inv] using (E.special (d i)⁻¹ (inv_ne_one.mpr (hne i))).2 _ (E.A.inv_mem ha)

include E
/-- For a faithful enlarged action, two nonidentity generators of the extra group
give an embedding of that group into a quotient of the source. -/
theorem quotient (d : Bool → D) (hne : ∀ i, d i ≠ 1)
    (gen : ∀ K : Subgroup D, (∀ i, d i ∈ K) → K = ⊤) :
    ∃ (Q : Type) (_ : Group Q) (q : J →* Q), Function.Surjective q ∧
      ∃ f : D →* Q, Function.Injective f := by
  obtain ⟨N, hn, hfree, hrel⟩ := E.impose d hne
  let π := QuotientGroup.mk' N
  let q := π.comp E.source
  refine ⟨G ⧸ N, inferInstance, q, ?_, π.comp E.extra, ?_⟩
  · let K := q.range.comap π
    have hk : E.source.range ≤ K := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j, rfl⟩
    have hd : K.comap E.extra = ⊤ := by
      apply gen
      intro i
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hrel i
      refine ⟨j⁻¹, ?_⟩
      change (↑(E.source j⁻¹) : G ⧸ N) = ↑(E.extra (d i))
      rwa [QuotientGroup.eq, map_inv, inv_inv]
    have top := E.span K (E.left.trans hk) (E.right.trans hk) (by
      rintro _ ⟨x, rfl⟩
      exact (show x ∈ K.comap E.extra by rw [hd]; exact mem_top _))
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    exact (show g ∈ K by rw [top]; exact mem_top _)
  · apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have hg := hfree (E.extra x) ((QuotientGroup.eq_one_iff _).mp hx)
    have hb : (E.conn.tree E.tree).Bounded (E.extra x) := by
      refine ⟨E.o, 1, fun n => ?_⟩
      rw [← map_pow]
      by_cases he : x ^ n = 1
      · simp [he]
      · exact (E.step_dist (E.special _ he).1).le
    by_contra h
    exact (E.special x h).2 1 E.A.one_mem (by rw [hg hb])

end Enlarged
end MathlibExt.GroupTheory.AmalgamSQ
