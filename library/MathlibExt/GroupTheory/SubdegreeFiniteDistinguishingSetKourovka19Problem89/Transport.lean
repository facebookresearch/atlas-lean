/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Persistence
public import MathlibExt.GroupTheory.Permutation.PointwiseTopology
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Ideal

/-!
# Excluding permutations by finite colorings

Assume that all finite members of classes with witnesses are trivial. Let a
closed, subdegree-finite permutation group act with infinite motion on a
countably infinite set. For each pair of distinct points, we construct a finite
coloring outside any prescribed finite set that rules out every group element
sending the first point to the second.

The transporter sends each orbit of the first point stabilizer to a common
image. If some orbit differs from its image and both avoid the prescribed set,
we separate them by color. Otherwise the transporter generates a group with
finite orbits. Compactness in a product of finite sets then supplies the finite
detection property used in `force_point`. A countable family of cofinal sets
of partial colorings gives a single distinguishing subset.
-/

namespace DistinguishingSet

variable {Ω : Type} {G J : Subgroup (Equiv.Perm Ω)}

-- On a finite orbit an injective self-map is onto. This step ensures that
-- functions in the compact set below really do represent permutations.
private lemma orbit_surjective (hJ : ∀ x : Ω, (MulAction.orbit J x).Finite)
    (f : Ω → Ω) (hi : Function.Injective f) (hf : ∀ x, f x ∈ MulAction.orbit J x) :
    Function.Surjective f := by
  intro x
  let S := MulAction.orbit J x
  have sub : f '' S ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    change f y ∈ MulAction.orbit J x
    rw [← MulAction.orbit_eq_iff.mpr hy]
    exact hf y
  have eq := Set.eq_of_subset_of_ncard_le sub (Set.ncard_image_of_injective S hi).ge (hJ x)
  obtain ⟨y, _, e⟩ := (show x ∈ f '' S by rw [eq]; exact MulAction.mem_orbit_self _)
  exact ⟨y, e⟩

private lemma detect (hc : @IsClosed _ Equiv.Perm.pointwiseTopology
      (G : Set (Equiv.Perm Ω)))
    (hm : ∀ g ∈ G, g ≠ 1 → {x : Ω | g x ≠ x}.Infinite)
    (hj : J ≤ G) (hJ : ∀ x : Ω, (MulAction.orbit J x).Finite)
    (D E : Set Ω) (hD : D.Finite) (hE : E.Finite) :
    ∃ T : Set Ω, T.Finite ∧ Disjoint T D ∧
      ∀ g ∈ J, (∀ x ∈ T, g x = x) → ∀ x ∈ E, g x = x := by
  let _ : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  have eval (x : Ω) : Continuous (fun f : Ω → Ω => f x) := continuous_apply x
  obtain ⟨A, hA, ha⟩ := isClosed_induced_iff.mp hc
  let box := {f : Ω → Ω | ∀ x, f x ∈ MulAction.orbit J x}
  have hb : IsCompact box := isCompact_pi_infinite (fun x => (hJ x).isCompact)
  have hi : IsClosed {f : Ω → Ω | Function.Injective f} := by
    change IsClosed {f : Ω → Ω | ∀ x y : Ω, f x = f y → x = y}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact (isClosed_discrete {p : Ω × Ω | p.1 = p.2 → x = y}).preimage
      ((eval x).prodMk (eval y))
  let K := box ∩ (A ∩ {f : Ω → Ω | Function.Injective f})
  have hk : IsCompact K := hb.inter_right (hA.inter hi)
  let fixes := ⋂ x : E, {f : Ω → Ω | f x = x.val}
  have ho : IsOpen fixes := by
    have : Finite E := hE
    exact isOpen_iInter_of_finite fun x =>
      (isOpen_discrete {x.val}).preimage (eval x.val)
  let U (x : ↥Dᶜ) := {f : Ω → Ω | f x ≠ x.val}
  have cover : K \ fixes ⊆ ⋃ x, U x := by
    rintro f ⟨⟨hf, hfa, hfi⟩, hn⟩
    let g := Equiv.ofBijective f ⟨hfi, orbit_surjective hJ f hfi hf⟩
    have hg : g ∈ G := by
      change g ∈ (G : Set (Equiv.Perm Ω))
      rw [← ha]
      exact hfa
    have hne : g ≠ 1 := by
      intro e
      apply hn
      refine Set.mem_iInter.mpr fun x => ?_
      change g x = x.val
      rw [e]
      rfl
    obtain ⟨x, hx, hd⟩ := (hm g hg hne).exists_notMem_finite hD
    exact Set.mem_iUnion.mpr ⟨⟨x, hd⟩, hx⟩
  obtain ⟨t, ht⟩ := (hk.diff ho).elim_finite_subcover U
    (fun x => isOpen_ne_fun (eval x.val) continuous_const) cover
  refine ⟨Subtype.val '' (t : Set ↥Dᶜ), t.finite_toSet.image _, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ ⟨x, _, e⟩ => e ▸ x.property
  intro g hg h x hx
  have hga : (⇑g : Ω → Ω) ∈ A := by
    change g ∈ (fun σ : Equiv.Perm Ω => ⇑σ) ⁻¹' A
    rw [ha]
    exact hj hg
  have hgk : (⇑g : Ω → Ω) ∈ K := ⟨fun _ => ⟨⟨g, hg⟩, rfl⟩, hga, g.injective⟩
  by_contra hne
  have hn : (⇑g : Ω → Ω) ∉ fixes := fun hf => hne (Set.mem_iInter.mp hf ⟨x, hx⟩)
  obtain ⟨y, hy, he⟩ := Set.mem_iUnion₂.mp (ht ⟨hgk, hn⟩)
  exact he (h y (Set.mem_image_of_mem _ hy))

-- The images of any one stabilizer orbit agree throughout the transporter.
private lemma orbit_image {a : Ω} {g k : Equiv.Perm Ω} (hg : g ∈ G) (hk : k ∈ G)
    (he : k a = g a) (x : Ω) :
    let H := G ⊓ MulAction.stabilizer (Equiv.Perm Ω) a
    k '' MulAction.orbit H x = g '' MulAction.orbit H x := by
  intro H
  have hm : g⁻¹ * k ∈ H := by
    refine ⟨G.mul_mem (G.inv_mem hg) hk, ?_⟩
    change g.symm (k a) = a
    rw [he, g.symm_apply_apply]
  have fs : (g⁻¹ * k) '' MulAction.orbit H x = MulAction.orbit H x :=
    MulAction.smul_orbit (⟨g⁻¹ * k, hm⟩ : H) x
  calc
    k '' MulAction.orbit H x = g '' ((g⁻¹ * k) '' MulAction.orbit H x) := by
      rw [Set.image_image]
      change k '' MulAction.orbit H x = (g * (g⁻¹ * k)) '' MulAction.orbit H x
      rw [mul_inv_cancel_left]
    _ = _ := by rw [fs]

private lemma finite_generated_orbit (A : Set (Equiv.Perm Ω)) (x : Ω) (S : Set Ω)
    (hs : S.Finite) (hx : x ∈ S) (ha : ∀ k ∈ A, k '' S = S) :
    (MulAction.orbit (Subgroup.closure A) x).Finite := by
  have sub : Subgroup.closure A ≤
      @MulAction.stabilizer (Equiv.Perm Ω) (Set Ω) _ Set.mulActionSet S :=
    (Subgroup.closure_le _).mpr fun k hk => ha k hk
  apply hs.subset
  rintro _ ⟨k, rfl⟩
  have h : k.val '' S = S := sub k.property
  exact h ▸ Set.mem_image_of_mem k.val hx

-- If all orbits away from a finite union E are fixed by the transporter,
-- each point stays either in E or in a single finite orbit.
private lemma finite_orbits (A : Set (Equiv.Perm Ω)) (H : Subgroup (Equiv.Perm Ω))
    (hH : ∀ x : Ω, (MulAction.orbit H x).Finite) {E : Set Ω} (hE : E.Finite)
    (sat : ∀ x ∈ E, MulAction.orbit H x ⊆ E)
    (stable : ∀ x ∉ E, ∀ k ∈ A, k '' MulAction.orbit H x = MulAction.orbit H x)
    (x : Ω) : (MulAction.orbit (Subgroup.closure A) x).Finite := by
  by_cases hx : x ∈ E
  · refine finite_generated_orbit A x E hE hx ?_
    intro k hk
    refine Set.eq_of_subset_of_ncard_le ?_ (Set.ncard_image_of_injective E k.injective).ge hE
    rintro _ ⟨y, hy, rfl⟩
    by_contra hky
    have hm : k y ∈ k '' MulAction.orbit H (k y) := by
      rw [stable _ hky _ hk]
      exact MulAction.mem_orbit_self _
    obtain ⟨z, hz, e⟩ := hm
    obtain rfl := k.injective e
    exact hky (sat _ hy (MulAction.mem_orbit_symm.mp hz))
  · exact finite_generated_orbit A x _ (hH x) (MulAction.mem_orbit_self x) (stable x hx)

private def Excludes (A : Set (Equiv.Perm Ω)) (D : Set Ω) : Prop :=
  ∃ S B : Set Ω, S.Finite ∧ Disjoint S D ∧ B ⊆ S ∧
    ∀ X : Set Ω, X ∩ S = B → ∀ k ∈ A, k '' X ≠ X

-- Color the entire orbit black and its image outside the orbit white.
private lemma moved_orbit (A : Set (Equiv.Perm Ω)) (D O : Set Ω)
    (g : Equiv.Perm Ω) (ho : O.Finite) (hd : Disjoint O (D ∪ g ⁻¹' D))
    (hm : g '' O ≠ O) (he : ∀ k ∈ A, k '' O = g '' O) : Excludes A D := by
  refine ⟨O ∪ g '' O, O, ho.union (ho.image _), ?_, Set.subset_union_left, ?_⟩
  · refine Set.disjoint_union_left.mpr ⟨(Set.disjoint_union_right.mp hd).1, ?_⟩
    apply Set.disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ h
    exact Set.disjoint_left.mp hd hy (.inr h)
  intro X hx k hk h
  apply hm
  refine Set.eq_of_subset_of_ncard_le ?_ (Set.ncard_image_of_injective O g.injective).ge ho
  have sub : O ⊆ X := hx ▸ Set.inter_subset_left
  have incl : g '' O ⊆ X := by
    rw [← he k hk]
    exact (Set.image_mono sub).trans h.le
  exact fun y hy => hx ▸ (show y ∈ X ∩ (O ∪ g '' O) from ⟨incl hy, .inr hy⟩)

private lemma exclude_pair
    (h : ∀ C : (K : Type) → [Group K] → Prop, HasWitnesses C →
      ∀ (F : Type) [Group F] [Finite F], C F → Subsingleton F)
    (hc : @IsClosed _ Equiv.Perm.pointwiseTopology (G : Set (Equiv.Perm Ω)))
    (hs : ∀ a b : Ω, {c : Ω | ∃ g ∈ G, g a = a ∧ g b = c}.Finite)
    (hm : ∀ g ∈ G, g ≠ 1 → {x : Ω | g x ≠ x}.Infinite)
    {a b : Ω} (hne : a ≠ b) (D : Set Ω) (hD : D.Finite) :
    Excludes {k | k ∈ G ∧ k a = b} D := by
  let A : Set (Equiv.Perm Ω) := {k | k ∈ G ∧ k a = b}
  change Excludes A D
  obtain hA | ⟨g, hg, he⟩ := A.eq_empty_or_nonempty
  · exact ⟨∅, ∅, Set.finite_empty, Set.empty_disjoint _, Set.Subset.rfl,
      fun _ _ k hk => (Set.notMem_empty k (hA ▸ hk)).elim⟩
  let H := G ⊓ MulAction.stabilizer (Equiv.Perm Ω) a
  have hH (x : Ω) : (MulAction.orbit H x).Finite := by
    apply (hs a x).subset
    rintro _ ⟨k, rfl⟩
    exact ⟨k.val, k.property.1, k.property.2, rfl⟩
  let D' := D ∪ g ⁻¹' D
  let E := ⋃ x ∈ D', MulAction.orbit H x
  have hE : E.Finite :=
    (hD.union (hD.preimage g.injective.injOn)).biUnion fun x _ => hH x
  have sat (x : Ω) (hx : x ∈ E) : MulAction.orbit H x ⊆ E := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
    rw [MulAction.orbit_eq_iff.mpr hxy]
    exact fun _ h' => Set.mem_iUnion₂.mpr ⟨y, hy, h'⟩
  have same (x : Ω) (k : Equiv.Perm Ω) (hk : k ∈ A) :
      k '' MulAction.orbit H x = g '' MulAction.orbit H x :=
    orbit_image hg hk.1 (hk.2.trans he.symm) x
  by_cases stable : ∀ x ∉ E, g '' MulAction.orbit H x = MulAction.orbit H x
  · let J := Subgroup.closure A
    have hj : J ≤ G := (Subgroup.closure_le _).mpr (fun _ hk => hk.1)
    have hJ := finite_orbits A H hH hE sat
      (fun x hx k hk => (same x k hk).trans (stable x hx))
    obtain ⟨S, B, hS, hd, hb, inv, fix⟩ :=
      force_point h hJ (detect hc hm hj hJ) a D hD
    refine ⟨S, B, hS, hd, hb, ?_⟩
    intro X e k hk ek
    have hkj : k ∈ J := Subgroup.subset_closure hk
    apply hne
    refine (fix k hkj ?_).symm.trans hk.2
    rw [← e, Set.image_inter k.injective, ek, inv k hkj]
  · push Not at stable
    obtain ⟨x, hx, hmove⟩ := stable
    apply moved_orbit A D _ g (hH x) _ hmove (same x)
    exact Set.disjoint_left.mpr fun y hy hd =>
      hx (Set.mem_iUnion₂.mpr ⟨y, hd, MulAction.mem_orbit_symm.mp hy⟩)

-- A condition names two finite disjoint sets, respectively black and white.
-- The subtype inherits the componentwise inclusion order.
private abbrev Condition (Ω : Type) :=
  {p : Set Ω × Set Ω // p.1.Finite ∧ p.2.Finite ∧ Disjoint p.1 p.2}

private def compatible (p : Condition Ω) (X : Set Ω) : Prop :=
  p.val.1 ⊆ X ∧ Disjoint X p.val.2

private lemma cofinal (A : Set (Equiv.Perm Ω))
    (h : ∀ D : Set Ω, D.Finite → Excludes A D) :
    IsCofinal {p : Condition Ω | ∀ X, compatible p X → ∀ g ∈ A, g '' X ≠ X} := by
  intro p
  obtain ⟨S, B, hs, hd, hb, ht⟩ :=
    h (p.val.1 ∪ p.val.2) (p.property.1.union p.property.2.1)
  have disj : Disjoint (p.val.1 ∪ B) (p.val.2 ∪ (S \ B)) := by
    have hp := p.property.2.2
    rw [Set.disjoint_left] at hp hd ⊢
    rintro x (hx | hx) (hy | hy)
    · exact hp hx hy
    · exact hd hy.1 (.inl hx)
    · exact hd (hb hx) (.inr hy)
    · exact hy.2 hx
  let q : Condition Ω := ⟨(p.val.1 ∪ B, p.val.2 ∪ (S \ B)),
    p.property.1.union (hs.subset hb), p.property.2.1.union hs.sdiff, disj⟩
  refine ⟨q, ?_, Set.subset_union_left, Set.subset_union_left⟩
  intro X hx
  apply ht
  refine Set.Subset.antisymm ?_ (fun x h' => ⟨hx.1 (.inr h'), hb h'⟩)
  intro x h'
  by_contra hn
  exact Set.disjoint_left.mp hx.2 h'.1 (.inr ⟨h'.2, hn⟩)

private lemma assemble [Countable Ω]
    (h : ∀ a b : Ω, a ≠ b → ∀ D : Set Ω, D.Finite → Excludes {k | k ∈ G ∧ k a = b} D) :
    ∃ X : Set Ω, ∀ g ∈ G, g '' X = X → g = 1 := by
  let I := {p : Ω × Ω // p.1 ≠ p.2}
  let _ : Encodable I := Encodable.ofCountable _
  let p : Condition Ω := ⟨(∅, ∅), Set.finite_empty, Set.finite_empty, Set.empty_disjoint _⟩
  let d : I → Order.Cofinal (Condition Ω) := fun i =>
    ⟨_, cofinal _ (h i.val.1 i.val.2 i.property)⟩
  let L := Order.idealOfCofinals p d
  let X := {x : Ω | ∃ q ∈ L, x ∈ q.val.1}
  have holds (q : Condition Ω) (hq : q ∈ L) : compatible q X := by
    refine ⟨fun _ hx => ⟨q, hq, hx⟩, Set.disjoint_left.mpr ?_⟩
    rintro x ⟨r, hr, hx⟩ hy
    obtain ⟨s, _, hrs, hqs⟩ := L.directed r hr q hq
    exact Set.disjoint_left.mp s.property.2.2 (hrs.1 hx) (hqs.2 hy)
  refine ⟨X, ?_⟩
  intro g hg he
  apply Equiv.ext
  intro a
  change g a = a
  by_contra hn
  obtain ⟨q, hq, hqL⟩ :=
    Order.cofinal_meets_idealOfCofinals p d (⟨(a, g a), Ne.symm hn⟩ : I)
  exact hq X (holds q hqL) g ⟨hg, rfl⟩ he

/-- If every class with witnesses consists of trivial finite groups on finite inputs,
every closed subdegree-finite group of infinite motion on a countably infinite set
has a subset with trivial setwise stabilizer. The infinitude assumption matches
the distinguishing set theorem. The reduction itself only uses countability. -/
public theorem compact_reduction
    (h : ∀ C : (G : Type) → [Group G] → Prop, HasWitnesses C →
      ∀ (F : Type) [Group F] [Finite F], C F → Subsingleton F) :
    ∀ (Ω : Type) [Countable Ω] [_infinite : Infinite Ω] (G : Subgroup (Equiv.Perm Ω)),
      @IsClosed _ Equiv.Perm.pointwiseTopology (G : Set (Equiv.Perm Ω)) →
      (∀ a b : Ω, {c : Ω | ∃ g ∈ G, g a = a ∧ g b = c}.Finite) →
      (∀ g ∈ G, g ≠ 1 → {x : Ω | g x ≠ x}.Infinite) →
      ∃ X : Set Ω, ∀ g ∈ G, g '' X = X → g = 1 := by
  intro Ω _ _ G hc hs hm
  exact assemble fun _ _ hne => exclude_pair h hc hs hm hne

end DistinguishingSet
