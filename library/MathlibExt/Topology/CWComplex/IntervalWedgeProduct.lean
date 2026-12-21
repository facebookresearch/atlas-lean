/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import MathlibExt.Topology.CWComplex.CompactGeneration
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval

/-!
# The product of two interval wedges need not be compactly generated

Distinct intervals in the wedge meet only at their initial point. The weak topology
allows a different neighborhood size on every interval. In the ordinary product of a wedge
indexed by sequences and a countable wedge, one point in each product square makes a set
which every compact probe sees as closed, although the pair of vertices lies in its closure.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Appendix,
  example after Theorem A.6, pp. 524–525. Page numbers here are those of that edition.
-/

public noncomputable section
open Topology Set Filter Function
open scoped unitInterval

namespace Topology

-- Zero is shared; a positive point retains its arm label.
inductive IntervalWedge (ι : Type*) where
  | vertex
  | point (i : ι) (t : Ioc (0 : ℝ) 1)

namespace IntervalWedge
variable {ι : Type*}

def arm (i : ι) (t : I) : IntervalWedge ι :=
  if h : t = 0 then vertex else point i ⟨t.val, lt_of_le_of_ne t.2.1
    (unitInterval.coe_ne_zero.mpr h).symm, t.2.2⟩

@[simp] theorem arm_zero (i : ι) : arm i 0 = vertex := by simp [arm]

theorem arm_pos (i : ι) (t : Ioc (0 : ℝ) 1) : arm i ⟨t.val, t.2.1.le, t.2.2⟩ = point i t := by
  rw [arm, dite_eq_right]; exact fun e ↦ t.2.1.ne' (congrArg Subtype.val e)

theorem arm_eq_arm_iff {i j : ι} {t u : I} :
    arm i t = arm j u ↔ t = u ∧ (t = 0 ∨ i = j) := by
  constructor
  · intro h; by_cases ht : t = 0 <;> by_cases hu : u = 0
    · exact ⟨ht.trans hu.symm, Or.inl ht⟩
    · simp [arm, ht, hu] at h
    · simp [arm, ht, hu] at h
    · simp only [arm, dite_eq_right ht, dite_eq_right hu, point.injEq] at h
      exact ⟨Subtype.ext (congrArg (fun p : Ioc (0 : ℝ) 1 ↦ p.val) h.2), Or.inr h.1⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> simp

instance instTopologicalSpace : TopologicalSpace (IntervalWedge ι) :=
  ⨆ i : ι, TopologicalSpace.coinduced (arm i) inferInstance

theorem isClosed_iff (S : Set (IntervalWedge ι)) : IsClosed S ↔ ∀ i, IsClosed (arm i ⁻¹' S) := by
  change IsClosed[⨆ i, TopologicalSpace.coinduced (arm i) _] S ↔ _
  simp only [isClosed_iSup_iff, isClosed_coinduced]

theorem continuous_arm (i : ι) : Continuous (arm i) := by
  rw [continuous_iff_coinduced_le]; exact le_iSup (fun j ↦ TopologicalSpace.coinduced (arm j) _) i

private def coord (i : ι) : IntervalWedge ι → ℝ := by
  classical exact fun x ↦ match x with
    | vertex => 0
    | point j t => if j = i then t.val else 0
private theorem coord_arm (i j : ι) (t : I) [Decidable (j = i)] :
    coord i (arm j t) = if j = i then t.val else 0 := by
  by_cases h : t = 0 <;> by_cases e : j = i <;> simp [arm, coord, h, e]
private theorem continuous_coord (i : ι) : Continuous (coord i) := by
  classical
  change Continuous[⨆ j, TopologicalSpace.coinduced (arm j) _, _] _
  rw [continuous_iSup_dom]; intro j; rw [continuous_coinduced_dom]
  by_cases e : j = i
  · simpa only [comp_def, coord_arm, ite_eq_left e] using
      (continuous_subtype_val : Continuous ((↑) : I → ℝ))
  · simpa only [comp_def, coord_arm, ite_eq_right e] using
      (continuous_const : Continuous (fun _ : I ↦ (0 : ℝ)))

instance instT2Space : T2Space (IntervalWedge ι) := by
  classical
  apply T2Space.of_injective_continuous (f := fun x i ↦ coord i x) _
    (continuous_pi continuous_coord)
  rintro (_ | ⟨i, t⟩) (_ | ⟨j, s⟩) h
  · rfl
  · exact (s.2.1.ne' (by simpa [coord] using (congrFun h j).symm)).elim
  · exact (t.2.1.ne' (by simpa [coord] using congrFun h i)).elim
  · by_cases e : i = j
    · subst j; have ht : t = s := Subtype.ext (by simpa [coord] using congrFun h i)
      cases ht; rfl
    · exact (t.2.1.ne' (by simpa [coord, Ne.symm e] using congrFun h i)).elim

-- A compact set can meet only finitely many arms away from the common vertex.
@[expose] def support (K : Set (IntervalWedge ι)) := {i : ι | ∃ t, point i t ∈ K}

private theorem closed_sparse {K : Set (IntervalWedge ι)} (hv : vertex ∉ K)
    (hs : ∀ i t s, point i t ∈ K → point i s ∈ K → t = s) : IsClosed K := by
  classical
  apply (isClosed_iff _).mpr; intro i
  apply Set.Subsingleton.isClosed
  intro t ht s hS
  by_cases h : t = 0
  · subst t; exact (hv (by simpa using ht)).elim
  by_cases k : s = 0
  · subst s; exact (hv (by simpa using hS)).elim
  simp only [mem_preimage, arm, dite_eq_right h, dite_eq_right k] at ht hS
  exact Subtype.ext (congrArg (fun p : Ioc (0 : ℝ) 1 ↦ p.val) (hs i _ _ ht hS))

theorem finite_support {K : Set (IntervalWedge ι)} (hK : IsCompact K) : (support K).Finite := by
  classical
  choose t ht using (fun i : support K ↦ i.2)
  let f (i : support K) : IntervalWedge ι := point i.val (t i)
  have labels {i : support K} {j : ι} {s} (e : f i = point j s) : i.val = j :=
    (point.inj e).1
  have sparse {S : Set (IntervalWedge ι)} (sub : S ⊆ range f) : IsClosed S := by
    apply closed_sparse
    · rintro hv; obtain ⟨i, hi⟩ := sub hv; cases hi
    · intro j a b ha hb; obtain ⟨i, hi⟩ := sub ha; obtain ⟨k, hk⟩ := sub hb
      obtain rfl : i = k := Subtype.ext ((labels hi).trans (labels hk).symm)
      exact (point.inj (hi.symm.trans hk)).2
  have incl : range f ⊆ K := by rintro _ ⟨i, rfl⟩; exact ht i
  have comp : IsCompact (range f) := hK.of_isClosed_subset (sparse Subset.rfl) incl
  have discr : IsDiscrete (range f) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx; exact ⟨(range f \ {x})ᶜ, (sparse sdiff_subset).isOpen_compl, by grind⟩
  have : Finite (range f) := (comp.finite discr).to_subtype
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective (fun i ↦ (⟨f i, mem_range_self i⟩ : range f)) (by
    intro i j e; exact Subtype.ext (labels (congrArg Subtype.val e)))

section Cells

-- Characteristic disks in dimension one use [-1, 1]; position changes this to [0, 1].
private abbrev Line := Fin 1 → ℝ
private def position (x : Line) : I := projIcc 0 1 zero_le_one ((x 0 + 1) / 2)
private def parameter (t : I) : Line := fun _ ↦ 2 * (t : ℝ) - 1
private theorem norm_line (x : Line) : ‖x‖ = |x 0| := by
  simp [Pi.norm_def, Finset.univ_unique, Real.norm_eq_abs]
private theorem onDisk {x : Line} (hx : x ∈ Metric.closedBall 0 1) :
    (position x : ℝ) = (x 0 + 1) / 2 := by
  have h := abs_le.mp (norm_line x ▸ mem_closedBall_zero_iff.mp hx)
  unfold position; rw [projIcc_of_mem (hx := (show (x 0 + 1) / 2 ∈ Icc 0 1 from
    ⟨by linarith [h.1], by linarith [h.2]⟩))]
private theorem inDisk (t : I) : parameter t ∈ Metric.closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, norm_line, abs_le]; dsimp [parameter]; constructor <;>
    linarith [t.2.1, t.2.2]
private theorem pos_param (t : I) : position (parameter t) = t := by
  apply Subtype.ext; rw [onDisk (inDisk t)]; dsimp [parameter]; ring
private theorem inEdge {x : Line} (hx : x ∈ Metric.ball 0 1) :
    0 < (position x : ℝ) ∧ (position x : ℝ) < 1 := by
  rw [onDisk (Metric.ball_subset_closedBall hx)]
  have h := abs_lt.mp (norm_line x ▸ mem_ball_zero_iff.mp hx)
  constructor <;> linarith [h.1, h.2]

private def coordInverse (i : ι) (w : IntervalWedge ι) : Line := fun _ ↦ 2 * coord i w - 1
private theorem recover (i : ι) {x : Line} (hx : x ∈ Metric.ball 0 1) :
    coordInverse i (arm i (position x)) = x := by
  classical
  funext n; rw [Fin.eq_zero n]; simp only [coordInverse, coord_arm, ite_true,
    onDisk (Metric.ball_subset_closedBall hx)]; ring

private def edge (i : ι) : PartialEquiv Line (IntervalWedge ι) where
  toFun x := arm i (position x)
  invFun := coordInverse i
  source := Metric.ball 0 1
  target := (fun x ↦ arm i (position x)) '' Metric.ball 0 1
  map_source' x hx := mem_image_of_mem _ hx
  map_target' := by rintro _ ⟨x, hx, rfl⟩; rwa [recover i hx]
  left_inv' _ hx := recover i hx
  right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [recover i hx]

private def vert : Option ι → IntervalWedge ι
  | none => vertex
  | some i => point i ⟨1, zero_lt_one, le_rfl⟩
private theorem vert_inj : Injective (vert (ι := ι)) := by
  rintro (_ | i) (_ | j) h <;> simp_all [vert]
private abbrev Cell (ι : Type*) : ℕ → Type _
  | 0 => Option ι
  | 1 => ι
  | _ + 2 => PEmpty
private def cellMap : (n : ℕ) → Cell ι n → PartialEquiv (Fin n → ℝ) (IntervalWedge ι)
  | 0, j => PartialEquiv.single ![] (vert j)
  | 1, i => edge i
  | _ + 2, h => h.elim

private theorem vert_image (j : Option ι) : cellMap 0 j '' Metric.ball 0 1 = {vert j} := by
  ext w; constructor
  · rintro ⟨x, _, rfl⟩; rfl
  · rintro rfl; exact ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
private theorem vert_closed (j : Option ι) : cellMap 0 j '' Metric.closedBall 0 1 = {vert j} := by
  ext w; constructor
  · rintro ⟨x, _, rfl⟩; rfl
  · rintro rfl; exact ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
private theorem edge_image (i : ι) : cellMap 1 i '' Metric.ball 0 1 =
    {w | ∃ t : Ioc (0 : ℝ) 1, t.val < 1 ∧ w = point i t} := by
  ext w; constructor
  · rintro ⟨x, hx, rfl⟩; have h := inEdge hx
    let t : Ioc (0 : ℝ) 1 := ⟨(position x).val, h.1, h.2.le⟩
    exact ⟨t, h.2, arm_pos i t⟩
  · rintro ⟨t, ht, rfl⟩; let a : I := ⟨t.val, t.2.1.le, t.2.2⟩
    refine ⟨parameter a, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_line, abs_lt]; dsimp [parameter, a]
      constructor <;> linarith [t.2.1]
    · change arm i (position (parameter a)) = _; rw [pos_param]; exact arm_pos i t
private theorem edge_closed (i : ι) : cellMap 1 i '' Metric.closedBall 0 1 = range (arm i) := by
  ext w; constructor
  · rintro ⟨x, _, rfl⟩; exact mem_range_self (position x)
  · rintro ⟨t, rfl⟩; exact ⟨parameter t, inDisk t, congrArg (arm i) (pos_param t)⟩

private theorem vert_not_in_edge (v : Option ι) (i : ι) :
    vert v ∉ cellMap 1 i '' Metric.ball 0 1 := by
  rw [edge_image]; rintro ⟨t, ht, e⟩; cases v with
  | none => cases e
  | some j => exact ht.ne (congrArg (fun t : Ioc (0 : ℝ) 1 ↦ t.val) (point.inj e).2).symm

/-- **The weak wedge of intervals is a CW graph.** Its vertices are the common initial
point and the far endpoint of each interval. There is one one-cell for each interval and
no cells of higher dimension. The topology is the one tested on each closed arm, not a
metric topology that imposes a uniform bound on all the arms at once.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, example after Theorem A.6, pp. 524–525, for the two interval
wedges as graphs. The construction here takes an arbitrary index type. -/
@[instance_reducible] def graphCW (ι : Type*) : CWComplex (univ : Set (IntervalWedge ι)) where
  cell := Cell ι
  map := cellMap
  source_eq n := by
    rcases n with _ | (_ | n)
    · intro i; simp [cellMap, PartialEquiv.single, Metric.ball, Matrix.empty_eq, eq_univ_iff_forall]
    · intro i; rfl
    · intro h; exact h.elim
  continuousOn n := by
    rcases n with _ | (_ | n)
    · intro _; exact continuousOn_const
    · intro i; exact ((continuous_arm i).comp (continuous_projIcc.comp
        (((continuous_apply 0).add continuous_const).div_const 2))).continuousOn
    · intro h; exact h.elim
  continuousOn_symm n := by
    rcases n with _ | (_ | n)
    · intro _; exact continuousOn_const
    · intro i; exact (continuous_pi fun _ ↦ (continuous_const.mul (continuous_coord i)).sub
        continuous_const).continuousOn
    · intro h; exact h.elim
  pairwiseDisjoint' := by
    rintro ⟨(_ | (_ | n)), i⟩ _ ⟨(_ | (_ | m)), j⟩ _ h <;> try first | exact i.elim | exact j.elim
    · change Disjoint (cellMap 0 i '' _) (cellMap 0 j '' _)
      rw [vert_image, vert_image, disjoint_singleton_left, mem_singleton_iff]
      exact fun e ↦ h (congrArg (Sigma.mk 0) (vert_inj e))
    · change Disjoint (cellMap 0 i '' _) (cellMap 1 j '' _)
      rw [vert_image, disjoint_singleton_left]; exact vert_not_in_edge _ _
    · change Disjoint (cellMap 1 i '' _) (cellMap 0 j '' _)
      rw [vert_image, disjoint_singleton_right]; exact vert_not_in_edge _ _
    · change Disjoint (cellMap 1 i '' _) (cellMap 1 j '' _)
      rw [edge_image, edge_image, disjoint_left]
      rintro _ ⟨t, _, rfl⟩ ⟨s, _, he⟩; exact h (congrArg (Sigma.mk 1) (point.inj he).1)
  mapsTo' := by
    classical
    rintro (_ | (_ | n)) i
    · exact ⟨fun _ ↦ ∅, by simp [Metric.sphere_eq_empty_of_subsingleton]⟩
    · let V : ∀ m, Finset (Cell ι m) := fun m ↦ match m with
        | 0 => {none, some i}
        | _ + 1 => ∅
      refine ⟨V, fun x hx ↦ ?_⟩; simp only [mem_iUnion, exists_prop]
      have absx := mem_sphere_zero_iff_norm.mp hx; rw [norm_line, abs_eq zero_le_one] at absx
      have ep := onDisk (Metric.sphere_subset_closedBall hx)
      rcases absx with plus | minus
      · refine ⟨0, zero_lt_one, some i, by simp [V], ?_⟩
        rw [vert_closed]; change arm i (position x) = vert (some i)
        have e : position x = 1 := Subtype.ext (by
          change (position x : ℝ) = 1; rw [ep, plus]; norm_num)
        rw [e]; exact arm_pos i ⟨1, zero_lt_one, le_rfl⟩
      · refine ⟨0, zero_lt_one, none, by simp [V], ?_⟩
        rw [vert_closed]; change arm i (position x) = vertex
        have e : position x = 0 := Subtype.ext (by
          change (position x : ℝ) = 0; rw [ep, minus]; norm_num)
        rw [e, arm_zero]
    · exact i.elim
  closed' F _ hf := (isClosed_iff _).mpr fun i ↦ by
    have h := hf 1 i; rw [edge_closed] at h
    simpa [preimage_inter] using h.preimage (continuous_arm i)
  union' := by
    apply eq_univ_of_forall; rintro (_ | ⟨i, t⟩)
    · exact mem_iUnion₂.mpr ⟨0, none, vert_closed (ι := ι) none ▸ mem_singleton _⟩
    · exact mem_iUnion₂.mpr ⟨1, i, edge_closed i ▸ ⟨⟨t.val, t.2.1.le, t.2.2⟩, arm_pos _ _⟩⟩

instance instCompactlyGeneratedSpace : CompactlyGeneratedSpace (IntervalWedge ι) := by
  let := graphCW ι
  exact CWComplex.uCompactlyGeneratedSpace_of_classicalCW _

-- The indexing data of this particular CW structure, in each dimension.
theorem graphCW_cells (ι : Type*) :
    Nonempty ((graphCW ι).cell 0 ≃ Option ι) ∧ Nonempty ((graphCW ι).cell 1 ≃ ι) ∧
    ∀ n, IsEmpty ((graphCW ι).cell (n + 2)) := by
  exact ⟨⟨Equiv.refl _⟩, ⟨Equiv.refl _⟩, fun _ ↦ inferInstanceAs (IsEmpty PEmpty)⟩

def edgeLabels (ι : Type*) : ι ≃ (graphCW ι).cell 1 := by exact Equiv.refl _

theorem closedCell_edge (i : ι) :
    letI := graphCW ι
    RelCWComplex.closedCell (C := (univ : Set (IntervalWedge ι))) 1 (edgeLabels ι i) =
      range (arm i) := by exact edge_closed i

end Cells

private theorem compact_arm_cover [Nonempty ι] {K : Set (IntervalWedge ι)} (hK : IsCompact K) :
    ∃ A : Finset ι, ∀ x ∈ K, ∃ i ∈ A, x ∈ range (arm i) := by
  classical
  let a : ι := Classical.choice (inferInstance : Nonempty ι)
  let F := (finite_support hK).toFinset
  refine ⟨insert a F, ?_⟩; rintro (_ | ⟨i, t⟩) hx
  · exact ⟨a, Finset.mem_insert_self .., 0, arm_zero a⟩
  · have hi : i ∈ F := (finite_support hK).mem_toFinset.mpr ⟨t, hx⟩
    exact ⟨i, Finset.mem_insert_of_mem hi, ⟨t.val, t.2.1.le, t.2.2⟩, arm_pos i t⟩

/-- **The compactly generated product of interval wedges is tested on closed squares.**
For two nonempty families of intervals wedged at zero, a subset of the product is closed
in its compactly generated topology exactly when its inverse image on each closed arm
square is closed. Both endpoints of each arm are included in the test.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, proof of Theorem A.6, p. 524, for the closed-cell product test,
specialized here to interval wedges. -/
theorem compactlyGenerated_isClosed_iff {ι κ : Type} [Nonempty ι] [Nonempty κ]
    (S : Set (IntervalWedge ι × IntervalWedge κ)) :
    IsClosed[TopologicalSpace.compactlyGenerated.{0} (IntervalWedge ι × IntervalWedge κ)] S ↔
      ∀ i j, IsClosed (Prod.map (arm i) (arm j) ⁻¹' S) := by
  rw [TopologicalSpace.compactlyGenerated, isClosed_coinduced, isClosed_sigma_iff]
  constructor
  · intro h i j
    let f := (⟨arm i, continuous_arm i⟩ : C(I, IntervalWedge ι)).prodMap
      (⟨arm j, continuous_arm j⟩ : C(I, IntervalWedge κ))
    exact h ⟨CompHaus.of (I × I), f⟩
  · rintro h ⟨T, f⟩
    obtain ⟨A, hA⟩ := compact_arm_cover (isCompact_range (continuous_fst.comp f.continuous))
    obtain ⟨B, hB⟩ := compact_arm_cover (isCompact_range (continuous_snd.comp f.continuous))
    let patch (ij : ι × κ) := Prod.map (arm ij.1) (arm ij.2) ''
      (Prod.map (arm ij.1) (arm ij.2) ⁻¹' S)
    have hpatch (ij : ι × κ) : IsClosed (patch ij) := ((h _ _).isCompact.image
      ((continuous_arm _).prodMap (continuous_arm _))).isClosed
    have eq : f ⁻¹' S = f ⁻¹' ⋃ ij ∈ A ×ˢ B, patch ij := by
      ext x; constructor
      · intro hx
        obtain ⟨i, hi, t, ht⟩ := hA (f x).1 ⟨x, rfl⟩
        obtain ⟨j, hj, s, hs⟩ := hB (f x).2 ⟨x, rfl⟩
        have e : Prod.map (arm i) (arm j) (t, s) = f x := Prod.ext ht hs
        have hp : Prod.map (arm i) (arm j) (t, s) ∈ S := e.symm ▸ (show f x ∈ S from hx)
        exact mem_iUnion₂.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, (t, s), hp, e⟩
      · intro hx; obtain ⟨ij, _, z, hz, he⟩ := mem_iUnion₂.mp hx
        change f x ∈ S; rw [← he]; exact hz
    change IsClosed (f ⁻¹' S); rw [eq]
    exact ((A ×ˢ B).finite_toSet.isClosed_biUnion fun ij _ ↦ hpatch ij).preimage f.continuous

section Product

abbrev ProductSpace := IntervalWedge (ℕ → ℕ) × IntervalWedge ℕ

-- Indexing by naturals starting at zero, use denominators n+2 so that every mark is
-- strictly inside its square, including those selected by a zero coordinate.
private def step (n : ℕ) : Ioc (0 : ℝ) 1 := ⟨1 / ((n : ℝ) + 1 + 1), by positivity,
  (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
def markTime (n : ℕ) : I := ⟨(step n).val, (step n).2.1.le, (step n).2.2⟩
private theorem tendsto_time : Tendsto markTime atTop (𝓝 0) := by
  apply tendsto_subtype_rng.mpr
  simpa [comp_def, markTime, step, Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

private def mark (s : ℕ → ℕ) (j : ℕ) : ProductSpace :=
  (point s (step (s j)), point j (step (s j)))

theorem markTime_val (n : ℕ) : (markTime n : ℝ) = 1 / ((n : ℝ) + 1 + 1) := by rfl

def marks : Set ProductSpace := range (fun z : (ℕ → ℕ) × ℕ ↦ mark z.1 z.2)

-- The trace on any one pair of intervals is precisely one point, not just a closed set.
theorem square_preimage_marks (s : ℕ → ℕ) (j : ℕ) :
    Prod.map (arm s) (arm j) ⁻¹' marks = {(markTime (s j), markTime (s j))} := by
  ext ⟨a, b⟩; constructor
  · rintro ⟨⟨p, q⟩, h⟩
    change (point p (step (p q)), point q (step (p q))) = (arm s a, arm j b) at h
    by_cases ha : a = 0
    · subst a; simp [arm_zero] at h
    by_cases hb : b = 0
    · subst b; simp [arm_zero] at h
    simp only [arm, dite_eq_right ha, dite_eq_right hb, Prod.mk.injEq, point.injEq] at h
    obtain ⟨⟨rfl, e⟩, ⟨rfl, f⟩⟩ := h
    exact Prod.ext (Subtype.ext (congrArg (fun x : Ioc (0 : ℝ) 1 ↦ x.val) e.symm))
      (Subtype.ext (congrArg (fun x : Ioc (0 : ℝ) 1 ↦ x.val) f.symm))
  · intro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (a, b) = (markTime (s j), markTime (s j)) from he)
    exact ⟨(s, j), Prod.ext (arm_pos s _).symm (arm_pos j _).symm⟩

/-- **The marked set accumulates at the pair of wedge vertices.** Put one interval in the
first wedge for every sequence of naturals and one in the second wedge for every natural.
In square $(s, j)$ mark the point whose two interval coordinates both equal $1/(s(j)+2)$.
Every ordinary product neighborhood of the vertices contains a mark, but the vertex pair
is not itself marked.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, example following Theorem A.6, pp. 524–525. The indices here
start at zero and the denominators are shifted so all marks lie in open two-cells. -/
theorem vertex_mem_closure_sdiff : (vertex, vertex) ∈ closure marks \ marks := by
  constructor
  · apply mem_closure_iff_nhds.mpr; intro O hO
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hO
    have tail {ι : Type} {V : Set (IntervalWedge ι)} (hV : V ∈ 𝓝 vertex) (i : ι) :
        ∃ N, ∀ n ≥ N, point i (step n) ∈ V := by
      have lim := ((continuous_arm i).tendsto 0).comp tendsto_time
      rw [arm_zero] at lim
      have := eventually_atTop.mp (lim hV)
      simpa only [comp_def, markTime, arm_pos] using this
    choose N hN using tail hV
    let s (n : ℕ) := max n (N n)
    obtain ⟨j, hj⟩ := tail hU s
    exact ⟨mark s j, hUV ⟨hj _ (le_max_left ..), hN j _ (le_max_right ..)⟩, (s, j), rfl⟩
  · rintro ⟨⟨s, j⟩, h⟩; cases h

-- On each compact set, only finitely many pairs of nonzero arms are present.
theorem finite_inter_marks {K : Set ProductSpace} (hK : IsCompact K) : (marks ∩ K).Finite := by
  let A := support (Prod.fst '' K)
  let B := support (Prod.snd '' K)
  have ha : A.Finite := finite_support (hK.image continuous_fst)
  have hb : B.Finite := finite_support (hK.image continuous_snd)
  refine ((ha.prod hb).image (fun z ↦ mark z.1 z.2)).subset ?_
  rintro z ⟨⟨⟨s, j⟩, rfl⟩, hz⟩
  exact ⟨(s, j), ⟨⟨_, mem_image_of_mem Prod.fst hz⟩, ⟨_, mem_image_of_mem Prod.snd hz⟩⟩, rfl⟩

/-- **The product of two interval wedges is not compactly generated.** Take a wedge
indexed by sequences of naturals and a wedge indexed by the naturals. The ordinary
product topology on their Cartesian product differs from its compactly generated topology:
the marked set is closed in the latter topology and is not closed in the former.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, example after Theorem A.6, pp. 524–525, for the difference between
the product and the compactly generated CW topology. -/
theorem marks_closed_only_after_compact_generation :
    IsClosed[TopologicalSpace.compactlyGenerated.{0} ProductSpace] marks ∧ ¬ IsClosed marks := by
  constructor
  · exact (compactlyGenerated_isClosed_iff marks).mpr fun i j ↦
      square_preimage_marks i j ▸ isClosed_singleton
  · intro h; exact vertex_mem_closure_sdiff.2 ((h.closure_eq ▸ vertex_mem_closure_sdiff.1) : _)

theorem not_compactlyGeneratedSpace : ¬ CompactlyGeneratedSpace ProductSpace := by
  intro h
  have eq := eq_compactlyGenerated (X := ProductSpace)
  exact marks_closed_only_after_compact_generation.2
    (eq.symm ▸ marks_closed_only_after_compact_generation.1)

-- In particular no CW structure can induce the ordinary product topology, even using
-- completely different cells. This is stronger than failure of the proposed product cells.
theorem no_cw_structure : ¬ Nonempty (CWComplex (univ : Set ProductSpace)) := by
  rintro ⟨c⟩
  exact not_compactlyGeneratedSpace (CWComplex.uCompactlyGeneratedSpace_of_classicalCW ProductSpace)

end Product
end IntervalWedge
end Topology
