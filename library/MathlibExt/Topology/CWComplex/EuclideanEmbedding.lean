/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean embeddings of finite CW complexes

Coordinates for an open cell vanish on its attaching sphere. They can therefore be glued
without requiring an injective attaching map. A prescribed Euclidean embedding on a
subcomplex can be retained in the first coordinates, with every additional coordinate zero
on the subcomplex.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Appendix,
  proof of Corollary A.10, pp. 527–528, for the embedding step, not the ENR conclusion.
  Page numbers here are those of that edition.
-/

public noncomputable section
open Set Metric Function Topology ContinuousMap

universe u
namespace Topology.CWComplex.EuclideanEmbedding
open RelCWComplex
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
local notation "C₀" => (univ : Set X)
private abbrev Labels (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  Σ n, RelCWComplex.cell (univ : Set X) n
private abbrev O (k : Labels X) := RelCWComplex.openCell k.1 k.2
private abbrev D (k : Labels X) := RelCWComplex.closedCell k.1 k.2
private abbrev m (k : Labels X) := RelCWComplex.map k.1 k.2

-- Height plus rescaled disk coordinates. The height is positive on the open disk and
-- the whole block is zero on the sphere, regardless of its identifications in X.
private def code {n : ℕ} (a : Option (Fin n)) (z : Fin n → ℝ) : ℝ :=
  (1 - ‖z‖) * a.elim 1 z
private theorem code_cont {n : ℕ} (a : Option (Fin n)) : Continuous (code a) := by
  cases a with
  | none => exact (continuous_const.sub continuous_norm).mul continuous_const
  | some j => exact (continuous_const.sub continuous_norm).mul (continuous_apply j)
private def raw (k : Labels X) (a : Option (Fin k.1)) (x : X) : ℝ := by
  classical exact if x ∈ O k then code a ((m k).symm x) else 0
omit [T2Space X] in
private theorem raw_on_open (k : Labels X) (a : Option (Fin k.1)) {z : Fin k.1 → ℝ}
    (hz : z ∈ ball 0 1) : raw k a (m k z) = code a z := by
  have hin : m k z ∈ O k := mem_image_of_mem _ hz
  have hs : z ∈ (m k).source := (RelCWComplex.source_eq (C := C₀) k.1 k.2) ▸ hz
  simp [raw, hin, (m k).left_inv hs]
private theorem raw_on_disk (k : Labels X) (a : Option (Fin k.1)) {z : Fin k.1 → ℝ}
    (hz : z ∈ closedBall 0 1) : raw k a (m k z) = code a z := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with h | h
  · exact raw_on_open k a (mem_ball_zero_iff.mpr h)
  · have hf : m k z ∈ RelCWComplex.cellFrontier k.1 k.2 :=
      mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr h)
    have hout : m k z ∉ O k :=
      (RelCWComplex.disjoint_skeletonLT_openCell (C := C₀) (j := k.2) le_rfl).notMem_of_mem_left
        (RelCWComplex.cellFrontier_subset_skeletonLT _ _ hf)
    simp [raw, hout, code, h]

private theorem raw_cont_cell (k : Labels X) (a : Option (Fin k.1)) :
    ContinuousOn (raw k a) (D k) := by
  let q : C(closedBall (0 : Fin k.1 → ℝ) 1, D k) := ⟨fun z ↦ ⟨m k z.val, mem_image_of_mem _ z.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn k.1 k.2)).subtype_mk _⟩
  have hq : Surjective q := by rintro ⟨_, z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr
  exact ((code_cont a).comp continuous_subtype_val).congr fun z ↦ (raw_on_disk k a z.2).symm

private theorem other_disjoint {l k : Labels X} (hn : l.1 ≤ k.1) (hne : l ≠ k) :
    Disjoint (D l) (O k) := by
  rw [show D l = RelCWComplex.cellFrontier l.1 l.2 ∪ O l from
    (RelCWComplex.cellFrontier_union_openCell_eq_closedCell _ _).symm, disjoint_union_left]
  exact ⟨(RelCWComplex.disjoint_skeletonLT_openCell (C := C₀) (j := k.2)
    (ENat.natCast_le_natCast.mpr hn)).mono_left (RelCWComplex.cellFrontier_subset_skeletonLT ..),
    RelCWComplex.disjoint_openCell_of_ne hne⟩

-- On the chosen cell closure the block descends along its compact disk quotient. On all
-- other closed cells of at most this dimension and on A it is identically zero.
private abbrev stage (A : Set X) (n : ℕ) := A ∪ ⋃ l : {l : Labels X // l.1 ≤ n}, D l.val

private theorem extend_block [_root_.Finite (Labels X)] [NormalSpace X] {A : Set X}
    (hA : IsClosed A) (k : Labels X) (hk : Disjoint A (O k)) (a : Option (Fin k.1)) :
    ∃ g : C(X, ℝ), EqOn g (raw k a) (stage A k.1) := by
  classical
  have closed (l : {l : Labels X // l.1 ≤ k.1}) : IsClosed (D l.val) :=
    RelCWComplex.isClosed_closedCell
  have c (l : {l : Labels X // l.1 ≤ k.1}) : ContinuousOn (raw k a) (D l.val) := by
    rcases l with ⟨l, hl⟩; by_cases h : l = k
    · subst l; exact raw_cont_cell k a
    · exact continuousOn_const.congr fun x hx ↦
        ite_eq_right ((other_disjoint hl h).notMem_of_mem_left hx)
  have ca : ContinuousOn (raw k a) A := continuousOn_const.congr fun x hx ↦
    ite_eq_right (hk.notMem_of_mem_left hx)
  have cu := (locallyFinite_of_finite _).continuousOn_iUnion closed c
  have cs := ca.union_of_isClosed cu hA (isClosed_iUnion_of_finite closed)
  let f : C(stage A k.1, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp cs⟩
  obtain ⟨g, hg⟩ := f.exists_restrict_eq (hA.union (isClosed_iUnion_of_finite closed))
  exact ⟨g, fun x hx ↦ DFunLike.congr_fun hg ⟨x, hx⟩⟩

omit [T2Space X] in
private theorem raw_separates (k : Labels X) {x y : X} (hx : x ∈ O k)
    (h : ∀ a, raw k a x = raw k a y) : x = y := by
  classical
  obtain ⟨z, hz, rfl⟩ := hx
  have pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  by_cases hy : y ∈ O k
  · obtain ⟨v, hv, rfl⟩ := hy
    have eq a := (raw_on_open k a hz).symm.trans ((h a).trans (raw_on_open k a hv))
    have same : 1 - ‖z‖ = 1 - ‖v‖ := by simpa [code] using eq none
    congr 1; funext i; apply mul_left_cancel₀ pos.ne'
    simpa only [code, Option.elim_some, ← same] using eq (some i)
  · have eq := h none; rw [raw_on_open k none hz] at eq
    simp [raw, hy, code, pos.ne'] at eq

private abbrev NewCoord (A : Set X) :=
  Σ k : {k : Labels X // Disjoint A (O k)}, Option (Fin k.val.1)

omit [T2Space X] in
private theorem open_cover (x : X) : ∃ k : Labels X, x ∈ O k := by
  have hu := CWComplex.iUnion_openCell_eq_complex (C := C₀)
  have := hu.symm ▸ (mem_univ x)
  obtain ⟨n, i, hi⟩ := mem_iUnion₂.mp this; exact ⟨⟨n, i⟩, hi⟩

variable [RelCWComplex.Finite (univ : Set X)]

omit [T2Space X] in
private theorem compact_ambient : CompactSpace X := by
  have := RelCWComplex.finite_cells_of_finite (C := C₀)
  have cov : ⋃ i : Labels X, D i = C₀ := by simpa [iUnion_sigma] using CWComplex.union (C := C₀)
  exact isCompact_univ_iff.mp (cov ▸ isCompact_iUnion fun i : Labels X ↦
    (RelCWComplex.isCompact_closedCell (C := C₀) (i := i.2)))

private theorem relative_blocks {A : Set X} (hA : IsClosed A)
    (hc : ∀ k : Labels X, O k ⊆ A ∨ Disjoint A (O k)) {d : ℕ} (b : C(A, Fin d → ℝ))
    (hb : Injective b) : ∃ F : C(X, (Fin d → ℝ) × (NewCoord A → ℝ)),
      IsClosedEmbedding F ∧ (∀ a : A, F a.val = (b a, 0)) ∧
      ∀ x, (F x).2 = 0 ↔ x ∈ A := by
  classical
  have : _root_.Finite (Labels X) := RelCWComplex.finite_cells_of_finite (C := C₀)
  have : CompactSpace X := compact_ambient
  obtain ⟨g, hg⟩ := b.exists_restrict_eq hA
  choose f hf using fun j : NewCoord A ↦ extend_block hA j.1.val j.1.2 j.2
  let F := g.prodMk (ContinuousMap.pi f)
  have fa (a : A) : F a.val = (b a, 0) := by
    apply Prod.ext (DFunLike.congr_fun hg a); funext j
    exact (hf j (Or.inl a.2)).trans (ite_eq_right (j.1.2.notMem_of_mem_left a.2))
  have separate {x y : X} (eq : F x = F y) (k : Labels X) (hx : x ∈ O k) (hxa : x ∉ A)
      (hy : y ∈ stage A k.1) : x = y := by
    have dis := (hc k).resolve_left (fun h ↦ hxa (h hx))
    apply raw_separates k hx
    intro a
    let j : NewCoord A := ⟨⟨k, dis⟩, a⟩
    have xs : x ∈ stage A k.1 := Or.inr (mem_iUnion.mpr ⟨⟨k, le_rfl⟩,
      RelCWComplex.openCell_subset_closedCell _ _ hx⟩)
    exact (hf j xs).symm.trans ((congrArg (fun z ↦ z.2 j) eq).trans (hf j hy))
  have zero (x : X) : (F x).2 = 0 ↔ x ∈ A := by
    refine ⟨fun he ↦ ?_, fun h ↦ congrArg Prod.snd (fa ⟨x, h⟩)⟩
    by_contra hx
    obtain ⟨k, hk⟩ := open_cover x
    let j : NewCoord A := ⟨⟨k, (hc k).resolve_left (fun h ↦ hx (h hk))⟩, none⟩
    have xs : x ∈ stage A k.1 := Or.inr (mem_iUnion.mpr ⟨⟨k, le_rfl⟩,
      RelCWComplex.openCell_subset_closedCell _ _ hk⟩)
    have eq := (hf j xs).symm.trans (congrFun he j)
    obtain ⟨z, hz, rfl⟩ := hk
    change raw k none (m k z) = 0 at eq
    rw [raw_on_open k none hz] at eq
    simp [code, (sub_pos.mpr (mem_ball_zero_iff.mp hz)).ne'] at eq
  refine ⟨F, F.continuous.isClosedEmbedding (fun {x y} eq ↦ ?_), fa, zero⟩
  obtain ⟨k, hx⟩ := open_cover x; obtain ⟨l, hy⟩ := open_cover y
  by_cases ax : x ∈ A
  · by_cases ay : y ∈ A
    · have e : b ⟨x, ax⟩ = b ⟨y, ay⟩ := congrArg Prod.fst ((fa ⟨x, ax⟩).symm.trans
        (eq.trans (fa ⟨y, ay⟩)))
      exact congrArg Subtype.val (hb e)
    · exact (separate eq.symm l hy ay (Or.inl ax)).symm
  · by_cases ay : y ∈ A
    · exact separate eq k hx ax (Or.inl ay)
    · rcases le_total l.1 k.1 with h | h
      · exact separate eq k hx ax (Or.inr (mem_iUnion.mpr ⟨⟨l, h⟩,
          RelCWComplex.openCell_subset_closedCell _ _ hy⟩))
      · exact (separate eq.symm l hy ay (Or.inr (mem_iUnion.mpr ⟨⟨k, h⟩,
          RelCWComplex.openCell_subset_closedCell _ _ hx⟩))).symm

private theorem relative_finite_coords {A : Set X} (hA : IsClosed A)
    (hc : ∀ k : Labels X, O k ⊆ A ∨ Disjoint A (O k)) {d : ℕ} (b : C(A, Fin d → ℝ))
    (hb : Injective b) : ∃ n : ℕ, ∃ F : C(X, (Fin d → ℝ) × (Fin n → ℝ)),
      IsClosedEmbedding F ∧ (∀ a : A, F a.val = (b a, 0)) ∧
      ∀ x, (F x).2 = 0 ↔ x ∈ A := by
  classical
  have : _root_.Finite (Labels X) := RelCWComplex.finite_cells_of_finite (C := C₀)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (NewCoord A)
  obtain ⟨F, hF, ha, hz⟩ := relative_blocks hA hc b hb
  let p : (NewCoord A → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.piCongrLeft (Y := fun _ : Fin n ↦ ℝ) e
  let q := (Homeomorph.refl (Fin d → ℝ)).prodCongr p
  have p0 : p 0 = 0 := by
    funext j; obtain ⟨i, rfl⟩ := e.surjective j
    exact Homeomorph.piCongrLeft_apply_apply (Y := fun _ : Fin n ↦ ℝ) e (fun _ ↦ 0) i
  refine ⟨n, (ContinuousMap.ofClass q).comp F, q.isClosedEmbedding.comp hF, ?_, ?_⟩
  · intro a; change q (F a.val) = _; rw [ha]; exact Prod.ext rfl p0
  · intro x; change p (F x).2 = 0 ↔ _; rw [← p0, p.injective.eq_iff]; exact hz x

/-- **Extending a Euclidean embedding of a finite CW subcomplex.** Let $A$ be a subcomplex
of a finite Hausdorff CW complex $X$, and prescribe a continuous injection $b:A\to\mathbb R^d$.
There is a closed embedding of $X$ into $\mathbb R^d\times\mathbb R^n$ for some $n$ whose
value on $a\in A$ is $(b(a),0)$. The inverse image of the coordinate plane
$\mathbb R^d\times\{0\}$ is exactly $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, proof of Corollary A.10, p. 528, for extending a given
embedding when one disk is attached. The formulation for an arbitrary subcomplex and the
exact coordinate-plane inverse image are derived here. -/
theorem exists_relative_closedEmbedding (A : RelCWComplex.Subcomplex C₀) {d : ℕ}
    (b : C(A, Fin d → ℝ)) (hb : Injective b) :
    ∃ n : ℕ, ∃ F : C(X, (Fin d → ℝ) × (Fin n → ℝ)), IsClosedEmbedding F ∧
      (∀ a : A, F a.val = (b a, 0)) ∧ ∀ x, (F x).2 = 0 ↔ x ∈ A := by
  apply relative_finite_coords A.closed _ b hb
  intro k; by_cases hk : k.2 ∈ A.I k.1
  · exact Or.inl (A.openCell_subset_of_mem hk)
  · exact Or.inr (A.disjoint_openCell_subcomplex_of_notMem hk).symm

/-- **A finite CW complex embeds as a closed subset of Euclidean space.** For a Hausdorff
space with a finite CW structure there is a continuous map to some finite-dimensional
real Euclidean space that is a homeomorphism onto its closed image. The attaching maps
on the cell boundaries need not be injective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, proof of Corollary A.10, pp. 527–528, for the existence
of a Euclidean embedding. Closedness of the image is deduced here by compactness. -/
theorem exists_closedEmbedding (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] :
    ∃ n : ℕ, ∃ F : C(X, EuclideanSpace ℝ (Fin n)), IsClosedEmbedding F := by
  let b : C((∅ : Set X), Fin 0 → ℝ) := .const _ 0
  obtain ⟨n, F, hF, _⟩ := relative_finite_coords isClosed_empty (fun _ ↦ Or.inr disjoint_bot_left)
    b (fun x ↦ x.2.elim)
  let p := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toHomeomorph
  let G := ContinuousMap.snd.comp F
  have : CompactSpace X := compact_ambient
  have hG : Injective G := fun x y h ↦ hF.injective (Prod.ext (Subsingleton.elim _ _) h)
  exact ⟨n, (ContinuousMap.ofClass p).comp G,
    p.isClosedEmbedding.comp (G.continuous.isClosedEmbedding hG)⟩

end Topology.CWComplex.EuclideanEmbedding
