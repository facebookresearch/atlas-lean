/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Lifting the CW structure of a graph through a covering map

The preimage of a CW graph is a CW graph with its existing subspace topology. Index cells over
a given base cell by the points over its characteristic centre. The entire lifted closed-cell
map, not just its restriction to the cell interior, projects to the original characteristic map.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.A,
  Lemma 1A.3 and its proof, p. 85. Page numbers here are those of that edition.
-/

open Topology Set Function Metric

noncomputable section

namespace Topology.CWComplex.GraphLift

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
  {C : Set X} [CWComplex C] {p : E → X} (hp : IsCoveringMap p)

private abbrev Disk (n : ℕ) := (closedBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ))

private abbrev OpenDisk (n : ℕ) := (ball (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ))

private abbrev ctr (n : ℕ) : Disk n := ⟨0, by simp [Disk]⟩

private def diskMap {n} (i : cell C n) : C(Disk n, X) :=
    ⟨_, (RelCWComplex.continuousOn n i).domRestrict⟩

private abbrev Fbr {n} (i : cell C n) := p ⁻¹' {RelCWComplex.map n i 0}

private abbrev Idx (p : E → X) (C : Set X) [CWComplex C] (n : ℕ) := Σ i : cell C n, Fbr (p := p) i

include hp in
private lemma lifts {n} (i : cell C n) (s : Disk n) (e : E) (he : p e = diskMap i s) :
    ∃! g : C(Disk n, E), g s = e ∧ p ∘ g = diskMap i := by
  have cv : Convex ℝ (Disk n) := convex_closedBall _ _
  have := cv.contractibleSpace ⟨ctr n, (ctr n).2⟩
  have := cv.locallyPathConnectedSpace
  exact hp.existsUnique_continuousMap_lifts _ _ _ he

private def lift {n} (k : Idx p C n) : C(Disk n, E) := (lifts hp k.1 (ctr n) k.2.val k.2.2).choose

private lemma lift_center {n} (k : Idx p C n) : lift hp k (ctr n) = k.2.val :=
  (lifts hp k.1 (ctr n) k.2.val k.2.2).choose_spec.1.1

private lemma lift_over {n} (k : Idx p C n) (t : Disk n) : p (lift hp k t) = diskMap k.1 t :=
  congrFun (lifts hp k.1 (ctr n) k.2.val k.2.2).choose_spec.1.2 t

private lemma through {n} (i : cell C n) (s : Disk n) (e : E) (he : p e = diskMap i s) :
    ∃ k : Fbr (p := p) i, lift hp ⟨i, k⟩ s = e := by
  obtain ⟨g, ⟨hg, hg'⟩, _⟩ := lifts hp i s e he
  let k : Fbr (p := p) i := ⟨g (ctr n), congrFun hg' (ctr n)⟩
  refine ⟨k, ?_⟩
  have eqg := (lifts hp i (ctr n) k.val k.2).choose_spec.2 g ⟨rfl, hg'⟩
  exact (congrArg (fun z : C(Disk n, E) ↦ z s) eqg).symm.trans hg

open scoped Classical in
private def extLift {n} (k : Idx p C n) (t : Fin n → ℝ) :=
  if ht : t ∈ Disk n then lift hp k ⟨t, ht⟩ else k.2.val

open scoped Classical in
private lemma extLift_in {n} (k : Idx p C n) {t} (h : t ∈ Disk n) :
    extLift hp k t = lift hp k ⟨t, h⟩ := dite_eq_left h

private lemma extLift_over {n} (k : Idx p C n) {t} (h : t ∈ Disk n) :
    p (extLift hp k t) = RelCWComplex.map n k.1 t :=
  (congrArg p (extLift_in hp k h)).trans (lift_over hp k _)

private lemma extLift_cont {n} (k : Idx p C n) : ContinuousOn (extLift hp k) (Disk n) :=
  continuousOn_iff_continuous_domRestrict.mpr <|
    (lift hp k).continuous.congr (fun t ↦ (extLift_in hp k t.2).symm)

private def liftedCell {n} (k : Idx p C n) : PartialEquiv (Fin n → ℝ) E where
  toFun := extLift hp k
  invFun y := (RelCWComplex.map n k.1).symm (p y)
  source := OpenDisk n
  target := extLift hp k '' OpenDisk n
  map_source' _ ht := mem_image_of_mem _ ht
  map_target' := by
    rintro _ ⟨t, ht, rfl⟩
    rw [extLift_over hp k (ball_subset_closedBall ht),
      (RelCWComplex.map n k.1).left_inv (source_eq n k.1 ▸ ht)]
    exact ht
  left_inv' := by
    intro t ht
    rw [extLift_over hp k (ball_subset_closedBall ht)]
    exact (RelCWComplex.map n k.1).left_inv (source_eq n k.1 ▸ ht)
  right_inv' := by
    rintro _ ⟨t, ht, rfl⟩
    rw [extLift_over hp k (ball_subset_closedBall ht),
      (RelCWComplex.map n k.1).left_inv (source_eq n k.1 ▸ ht)]

private lemma liftedCell_inv_cont {n} (k : Idx p C n) :
    ContinuousOn (liftedCell hp k).symm (liftedCell hp k).target := by
  apply (RelCWComplex.continuousOn_symm n k.1).comp hp.continuous.continuousOn
  rintro _ ⟨t, ht, rfl⟩
  rw [extLift_over hp k (ball_subset_closedBall ht)]
  exact (RelCWComplex.map n k.1).map_source (source_eq n k.1 ▸ ht)

private lemma distinct {n m} (k : Idx p C n) (k' : Idx p C m) {s t}
    (hs : s ∈ OpenDisk n) (ht : t ∈ OpenDisk m)
    (h : extLift hp k s = extLift hp k' t) : (⟨n, k⟩ : Σ n, Idx p C n) = ⟨m, k'⟩ := by
  have hst : RelCWComplex.map n k.1 s = RelCWComplex.map m k'.1 t :=
    (extLift_over hp k (ball_subset_closedBall hs)).symm.trans
      ((congrArg p h).trans (extLift_over hp k' (ball_subset_closedBall ht)))
  have he := eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr
    (show ∃ x ∈ openCell n k.1, x ∈ openCell m k'.1 from ⟨_, ⟨s, hs, hst⟩, ⟨t, ht, rfl⟩⟩))
  rcases k with ⟨i, e⟩
  rcases k' with ⟨j, f⟩
  change (⟨n, i⟩ : Σ n, cell C n) = ⟨m, j⟩ at he
  cases he
  obtain rfl : s = t := (RelCWComplex.map n i).injOn (source_eq n i ▸ hs) (source_eq n i ▸ ht) hst
  let w : Disk n := ⟨s, ball_subset_closedBall hs⟩
  have hsame : lift hp ⟨i, e⟩ w = lift hp ⟨i, f⟩ w := by
    rw [← extLift_in hp ⟨i, e⟩ w.2, ← extLift_in hp ⟨i, f⟩ w.2]
    exact h
  have huniq := lifts hp i w (lift hp ⟨i, e⟩ w) (lift_over hp ⟨i, e⟩ w)
  have hl := huniq.unique (y₁ := lift hp ⟨i, e⟩) (y₂ := lift hp ⟨i, f⟩)
    ⟨rfl, funext (lift_over hp _)⟩ ⟨hsame.symm, funext (lift_over hp _)⟩
  have hctr := congrArg (fun z : C(Disk n, E) ↦ z (ctr n)) hl
  have hef : e = f :=
    Subtype.ext ((lift_center hp ⟨i, e⟩).symm.trans (hctr.trans (lift_center hp _)))
  subst f
  rfl

private lemma image_closedBall {n} (k : Idx p C n) :
    extLift hp k '' Disk n = range (lift hp k) := by
  ext e
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (extLift_in hp k ht).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, extLift_in hp k t.2⟩

-- The weak topology downstairs detects relatively open sets on the parameter disks.
private lemma base_weak [T2Space X] (B' : Set X)
    (h : ∀ n (i : cell C n), IsOpen ((diskMap i) ⁻¹' B')) : IsClosed (C \ B') := by
  apply (CWComplex.closed C _ sdiff_subset).mpr
  intro n i
  have hEq : (C \ B') ∩ closedCell n i = (diskMap i) '' ((diskMap i) ⁻¹' B')ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, ⟨t, ht, rfl⟩⟩
      exact ⟨⟨t, ht⟩, hx.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have hx : diskMap i t ∈ closedCell n i := ⟨t.val, t.2, rfl⟩
      exact ⟨⟨closedCell_subset_complex n i hx, ht⟩, hx⟩
  rw [hEq]
  exact (diskMap i).continuous.isClosedMap _ (h n i).isClosed_compl

private lemma lifts_weak [T2Space X] (A : Set E) (hAC : A ⊆ p ⁻¹' C)
    (h : ∀ n (k : Idx p C n), IsClosed (A ∩ extLift hp k '' Disk n)) : IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro e he
  obtain ⟨c, hu, peq⟩ := hp.isLocalHomeomorph e
  let U := c.source
  have hU : IsOpen U := c.open_source
  have inj : U.InjOn p := peq ▸ c.injOn
  -- Inside an injective sheet we can test the complement of A by its projected image.
  let W := p '' (U ∩ Aᶜ)
  have hw : IsClosed (C \ W) := base_weak W fun n i ↦ by
    apply isOpen_iff_forall_mem_open.mpr
    rintro t ⟨v, ⟨hv, hvA⟩, hvp⟩
    obtain ⟨b, hb⟩ := through hp i t v hvp
    let g := lift hp (⟨i, b⟩ : Idx p C n)
    have hpre : IsClosed (g ⁻¹' A) := by
      have hh := h n ⟨i, b⟩
      rw [image_closedBall] at hh
      simpa [preimage_inter, g] using hh.preimage g.continuous
    refine ⟨g ⁻¹' U ∩ (g ⁻¹' A)ᶜ, fun t' ht' ↦ ?_,
      (hU.preimage g.continuous).inter hpre.isOpen_compl, ?_⟩
    · exact ⟨g t', ht', lift_over hp _ t'⟩
    · change g t ∈ U ∧ g t ∉ A
      change g t = v at hb
      rw [hb]
      exact ⟨hv, hvA⟩
  refine ⟨U ∩ p ⁻¹' (C \ W)ᶜ, ?_, hU.inter (hw.isOpen_compl.preimage hp.continuous), hu, ?_⟩
  · intro a ha hA
    have hmem : p a ∈ W := by
      by_contra hh
      exact ha.2 ⟨hAC hA, hh⟩
    obtain ⟨y, ⟨hy, hyA⟩, hyq⟩ := hmem
    exact hyA (inj hy ha.1 hyq ▸ hA)
  · exact fun hh ↦ hh.2 ⟨e, ⟨hu, he⟩, rfl⟩

private lemma lifted_closedCells_cover :
    (⋃ (n : ℕ) (k : Idx p C n), extLift hp k '' Disk n) = p ⁻¹' C := by
  ext e
  constructor
  · simp only [mem_iUnion]
    rintro ⟨n, k, t, ht, rfl⟩
    change p (extLift hp k t) ∈ C
    rw [extLift_over hp k ht]
    exact closedCell_subset_complex n k.1 ⟨t, ht, rfl⟩
  · intro he
    obtain ⟨n, hh⟩ := mem_iUnion.mp ((CWComplex.union (C := C)).ge he)
    obtain ⟨i, t, ht, he⟩ := mem_iUnion.mp hh
    obtain ⟨b, hb⟩ := through hp i ⟨t, ht⟩ e he.symm
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨i, b⟩, t, ht, (extLift_in hp _ ht).trans hb⟩⟩

-- Use centres upstairs as the index type, so the two ambient universes can be independent.
private def mid (p : E → X) (C : Set X) [CWComplex C] (n : ℕ) (k : Idx p C n) : E := k.2.val

omit [TopologicalSpace E] in
private lemma mid_inj (n : ℕ) : Injective (mid p C n) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hij : RelCWComplex.map n i 0 = RelCWComplex.map n j 0 :=
    a.2.symm.trans ((congrArg p h).trans b.2)
  have h0 : (0 : Fin n → ℝ) ∈ OpenDisk n := by simp [OpenDisk]
  have hcell := eq_of_not_disjoint_openCell
    (Set.not_disjoint_iff.mpr (show ∃ x ∈ openCell n i, x ∈ openCell n j from
    ⟨_, ⟨0, h0, hij⟩, ⟨0, h0, rfl⟩⟩))
  obtain rfl : i = j := sigma_mk_injective hcell
  obtain rfl : a = b := Subtype.ext h
  rfl

private abbrev Center (p : E → X) (C : Set X) [CWComplex C] (n : ℕ) := range (mid p C n)

private def indexEqv (n : ℕ) : Center p C n ≃ Idx p C n :=
    (Equiv.ofInjective _ (mid_inj (p := p) (C := C) n)).symm

private lemma boundary_vertex (k : Idx p C 1) (s : Fin 1 → ℝ) (hs : s ∈ sphere 0 1) :
    ∃ j : Center p C 0, extLift hp k s ∈ extLift hp (indexEqv 0 j) '' Disk 0 := by
  let y := extLift hp k s
  have hy : p y ∈ cellFrontier 1 k.1 :=
    ⟨s, hs, (extLift_over hp k (sphere_subset_closedBall hs)).symm⟩
  obtain ⟨a, b, hab⟩ := exists_cellFrontier_one_eq k.1
  have hex : ∃ v : cell C 0, p y ∈ closedCell 0 v := by
    rw [hab] at hy
    exact hy.elim (fun h ↦ ⟨a, h⟩) (fun h ↦ ⟨b, h⟩)
  obtain ⟨v, hv⟩ := hex
  rw [closedCell_zero_eq_singleton] at hv
  let z : Idx p C 0 := ⟨v, ⟨y, show p y = RelCWComplex.map 0 v 0 from
    hv.trans (congrArg _ (Subsingleton.elim _ _))⟩⟩
  refine ⟨(indexEqv 0).symm z, 0, (ctr 0).2, ?_⟩
  rw [Equiv.apply_symm_apply, extLift_in hp z (ctr 0).2]
  exact lift_center hp z

private lemma finite_boundary_interval : (sphere (0 : Fin 1 → ℝ) 1).Finite := by
  apply (Set.toFinite ({-1, 1} : Set (Fin 1 → ℝ))).subset
  intro f hf
  have h : |f 0| = 1 := by simpa [mem_sphere_iff_norm, Pi.norm_def] using hf
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h
  · right
    funext i
    fin_cases i
    exact h
  · left
    funext i
    fin_cases i
    exact h

private lemma finite_frontier (hd : ∀ n, IsEmpty (cell C (n + 2))) (n) (k : Idx p C n) :
    ∃ J : ∀ m, Finset (Center p C m), MapsTo (extLift hp k) (sphere 0 1)
      (⋃ m, ⋃ (_ : m < n), ⋃ j ∈ J m, extLift hp (indexEqv m j) '' Disk m) := by
  classical
  match n with
  | 0 => exact ⟨fun _ ↦ ∅, by simp [sphere_eq_empty_of_subsingleton (one_ne_zero : (1 : ℝ) ≠ 0)]⟩
  | n + 2 => exact ((hd n).false k.1).elim
  | 1 =>
    let S := sphere (0 : Fin 1 → ℝ) 1
    let v (s : S) := (boundary_vertex hp k s s.2).choose
    have hv (s : S) := (boundary_vertex hp k s s.2).choose_spec
    let : Fintype S := finite_boundary_interval.fintype
    let J : ∀ m, Finset (Center p C m) := fun m ↦ match m with
      | 0 => Finset.univ.image v
      | _ + 1 => ∅
    refine ⟨J, fun t ht ↦ ?_⟩
    exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨Nat.zero_lt_succ _, mem_iUnion.mpr
      ⟨v ⟨t, ht⟩, mem_iUnion.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ _), hv ⟨t, ht⟩⟩⟩⟩⟩

@[instance_reducible] private def upstairs [T2Space X] (hd : ∀ n, IsEmpty (cell C (n + 2))) :
    CWComplex (p ⁻¹' C) where
  cell := fun n ↦ ↥(Center p C n)
  map n j := liftedCell hp (indexEqv n j)
  source_eq _ _ := rfl
  continuousOn _ _ := extLift_cont hp _
  continuousOn_symm _ _ := liftedCell_inv_cont hp _
  pairwiseDisjoint' := by
    rintro ⟨n, k⟩ _ ⟨m, k'⟩ _ hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
    have eqn := distinct hp (indexEqv n k) (indexEqv m k') hs ht he.symm
    have := congrArg
      (fun z : Σ n, Idx p C n ↦ (⟨z.1, (indexEqv z.1).symm z.2⟩ : Σ n, Center p C n))
      eqn
    exact hne (by simpa using this)
  mapsTo' n k := finite_frontier hp hd n (indexEqv n k)
  closed' A hAC h := lifts_weak hp A hAC fun n k ↦ by
    have hh := h n ((indexEqv n).symm k)
    change IsClosed (A ∩ extLift hp (indexEqv n ((indexEqv n).symm k)) '' Disk n) at hh
    simpa using hh
  union' := by
    change (⋃ n, ⋃ j, extLift hp (indexEqv n j) '' Disk n) = _
    simp_rw [(indexEqv _).surjective.iUnion_comp (fun k ↦ extLift hp k '' Disk _)]
    exact lifted_closedCells_cover hp

include hp in
/-- **The preimage of a CW graph under a covering map is a CW graph.** Let $p:E\to X$ be a
covering map and $C\subseteq X$ a CW complex in a Hausdorff space, with no cells in dimensions
two or higher. The preimage $p^{-1}(C)$ has a CW structure in its existing subspace topology,
again with no cells above dimension one. Over each cell with characteristic map $f$, there is
one cell for each $y\in p^{-1}(f(0))$. Its characteristic map sends the centre to $y$ and,
on the entire closed parameter ball, its composite with $p$ is $f$. In dimension zero this
indexes the lifted vertices; in dimension one it specifies edges including their two endpoints.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=94),
online edition, §1.A, Lemma 1A.3 and its proof, p. 85, for a covering of a graph. Here the graph
may be a CW subspace of the base; fibres over some components may be empty. -/
public theorem _root_.IsCoveringMap.exists_cwComplex_preimage_of_graph [T2Space X]
    (hd : ∀ n, IsEmpty (cell C (n + 2))) :
    ∃ c : CWComplex (p ⁻¹' C), ∃ e : ∀ n, c.cell n ≃
      (Σ i : cell C n, p ⁻¹' {RelCWComplex.map n i 0}),
      (∀ n, IsEmpty (c.cell (n + 2))) ∧ ∀ (n) (j : c.cell n),
        c.map n j 0 = ((e n j).2 : E) ∧ ∀ t ∈ closedBall (0 : Fin n → ℝ) 1,
          p (c.map n j t) = RelCWComplex.map n (e n j).1 t := by
  refine ⟨upstairs hp hd, indexEqv, fun n ↦ ⟨fun j ↦ (hd n).false ((indexEqv (n + 2) j).1)⟩,
    fun n j ↦ ⟨?_, ?_⟩⟩
  · exact (extLift_in hp _ (ctr n).2).trans (lift_center hp _)
  · exact fun _ h ↦ extLift_over hp _ h

end Topology.CWComplex.GraphLift

end
