/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ProjectiveSpace.CellAttachment
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.CategoryTheory.Functor.OfSequence
import MathlibExt.Topology.CWComplex.DiskAttachmentChart

/-!
# Classical finite CW structures on complex projective spaces

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Example 0.6, printed pp. 6–7; §2.2, the complex projective
  space calculation following Theorem 2.35, printed p. 140.
-/

public noncomputable section

open CategoryTheory Limits Topology Metric Set Function
open scoped LinearAlgebra.Projectivization

namespace Projectivization.CellStructure

abbrev lines (n : ℕ) := TopCat.of (ℙ ℂ (Fin n → ℂ))
private abbrev step (n : ℕ) : lines n ⟶ lines (n + 1) :=
  TopCat.ofHom (CellAttachment.skeletonInclusion n)

/-- **Inclusions of coordinate subspaces in complex projective space.**
For $k\le N$, append $N-k$ zeros to the coordinates of a line in $\mathbb C^k$. This gives
the inclusion of the $k$-coordinate projective stage in the $N$-coordinate stage. The space
of lines in zero coordinates is empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the nested coordinate projective spaces. -/
def inclusion {k N : ℕ} (h : k ≤ N) : lines k ⟶ lines N := Functor.OfSequence.map step k N h

@[simp] lemma inclusion_refl (k : ℕ) : inclusion (le_refl k) = 𝟙 _ := Functor.OfSequence.map_id ..
@[simp] lemma inclusion_succ (k : ℕ) : inclusion (Nat.le_succ k) =
    TopCat.ofHom (CellAttachment.skeletonInclusion k) := Functor.OfSequence.map_le_succ ..
lemma inclusion_comp {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    inclusion h ≫ inclusion h' = inclusion (h.trans h') := (Functor.OfSequence.map_comp ..).symm

private lemma step_inj (k : ℕ) : Injective (step k) := by
  obtain ⟨a, c, sq⟩ := CellAttachment.exists_isPushout_diskBoundaryInclusion k
  exact Types.pushoutCocone_inr_injective_of_isColimit (sq.flip.map (forget TopCat)).isColimit
    ((TopCat.mono_iff_injective (TopCat.diskBoundaryInclusion (2 * k))).mp inferInstance)

/-- **Coordinate projective stages are closed embedded subspaces.**
For $k\le N$, inclusion of the lines in the first $k$ coordinates is a closed embedding into
the space of complex lines in $N$ coordinates, with the projective quotient topologies.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the coordinate filtration. Closed
embeddedness for the iterated inclusion follows here. -/
lemma isClosedEmbedding_inclusion {k N : ℕ} (h : k ≤ N) : IsClosedEmbedding (inclusion h) := by
  have : CompactSpace (lines k) := inferInstanceAs (CompactSpace (ℙ ℂ (Fin k → ℂ)))
  have : T2Space (lines N) := inferInstanceAs (T2Space (ℙ ℂ (Fin N → ℂ)))
  apply (inclusion h).hom.continuous.isClosedEmbedding
  induction N, h using Nat.le_induction with
  | base => rw [inclusion_refl]; exact injective_id
  | succ N h ih =>
    rw [← inclusion_comp h (Nat.le_succ N), inclusion_succ]
    exact (step_inj N).comp (ih (inferInstanceAs (T2Space (ℙ ℂ (Fin N → ℂ)))))

abbrev flag {N k : ℕ} (h : k ≤ N) : Set (lines N) := range (inclusion h)
abbrev stratum {N : ℕ} (i : Fin N) : Set (lines N) := flag i.isLt \ flag i.isLt.le

private def pad {k : ℕ} (N : ℕ) (v : Fin k → ℂ) (j : Fin N) : ℂ :=
  if h : j.val < k then v ⟨j.val, h⟩ else 0

private lemma pad_ne {k N : ℕ} (h : k ≤ N) (v : Fin k → ℂ) (hv : v ≠ 0) : pad N v ≠ 0 := by
  intro he; apply hv; ext j
  simpa [pad, j.isLt] using congrFun he (j.castLE h)

private lemma pad_snoc {k N : ℕ} (h : k ≤ N) (v : Fin k → ℂ) :
    Fin.snoc (pad N v) 0 = pad (N + 1) v := by
  ext j; cases j using Fin.lastCases with
  | last => simp [pad, Nat.not_lt.mpr h]
  | cast j => rw [Fin.snoc_castSucc]; rfl

private lemma inclusion_mk {k N : ℕ} (h : k ≤ N) (v : Fin k → ℂ) (hv : v ≠ 0) :
    inclusion h (mk ℂ v hv) = mk ℂ (pad N v) (pad_ne h v hv) := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [inclusion_refl]; apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨1, by ext j; simp [pad, j.isLt]⟩
  | succ N h ih =>
    rw [← inclusion_comp h (Nat.le_succ N), inclusion_succ, ConcreteCategory.comp_apply, ih]
    exact (CellAttachment.skeletonInclusion_mk _ _ _).trans
      ((mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, (one_smul ℂ _).trans (pad_snoc h v).symm⟩)

/-- **Homogeneous coordinates of a projective flag member.**
The line of a nonzero vector in complex $N$-space belongs to the $k$-coordinate projective
stage if and only if all its coordinates of index at least $k$ vanish, indexing from zero.
This holds for $0\le k\le N$, including the empty and full stages.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the coordinate hyperplane filtration;
the criterion for all nested stages is derived here. -/
theorem mk_mem_flag_iff {k N : ℕ} (h : k ≤ N) (v : Fin N → ℂ) (hv : v ≠ 0) :
    mk ℂ v hv ∈ flag h ↔ ∀ j : Fin N, k ≤ j.val → v j = 0 := by
  constructor
  · rintro ⟨p, he⟩; induction p using Projectivization.ind with
    | h w hw =>
      rw [inclusion_mk] at he
      obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp he.symm
      intro j hj; rw [← ht]; simp [pad, Nat.not_lt.mpr hj]
  · intro vanish
    let w (j : Fin k) := v (j.castLE h)
    have he : pad N w = v := by
      ext j; by_cases hj : j.val < k
      · simp [pad, hj, w]
      · simp [pad, hj, vanish j (Nat.le_of_not_lt hj)]
    have hw : w ≠ 0 := by
      intro hz; apply hv; rw [← he, hz]; ext j; simp [pad]
    exact ⟨mk ℂ w hw, (inclusion_mk h w hw).trans
      ((mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, (one_smul ℂ _).trans he.symm⟩)⟩

private lemma flag_mono {i j N : ℕ} (h : i ≤ j) (h' : j ≤ N) :
    flag (h.trans h') ⊆ flag h' := by
  rintro _ ⟨x, rfl⟩; exact ⟨inclusion h x, ConcreteCategory.congr_hom (inclusion_comp h h') x⟩

private lemma image_step {N : ℕ} (i : Fin N) :
    inclusion i.isLt '' range (step i) = flag i.isLt.le := by
  rw [← range_comp]
  change range (step i ≫ inclusion i.isLt) = _
  rw [show step i = inclusion (Nat.le_succ i.val) from (inclusion_succ _).symm]
  exact congrArg (fun f : lines i ⟶ lines N => range f) (inclusion_comp (Nat.le_succ _) i.isLt)

private lemma strata_disjoint {N : ℕ} {i j : Fin N} (h : i < j) :
    Disjoint (stratum i) (stratum j) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    hy.2 (flag_mono (show i.val + 1 ≤ j.val from h) j.isLt.le hx.1)

private lemma lower_covered {N k : ℕ} (hk : k ≤ N) {x : lines N} (hx : x ∈ flag hk) :
    ∃ i : Fin N, i.val < k ∧ x ∈ stratum i := by
  induction k with
  | zero => obtain ⟨y, _⟩ := hx; exact (y.rep_ne_zero (Subsingleton.elim ..)).elim
  | succ k ih =>
    by_cases h : x ∈ flag (show k ≤ N by omega)
    · obtain ⟨i, hi, hxi⟩ := ih (by omega) h; exact ⟨i, by omega, hxi⟩
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self _, hx, h⟩

-- The equality in this subtype is the dimension constraint, not an extra copy of the cell.
abbrev Label (N d : ℕ) := {i : Fin N // 2 * i.val = d}

private structure CellData (N d : ℕ) (l : Label N d) where
  e : PartialEquiv (Fin d → ℝ) (lines N)
  src : e.source = ball 0 1
  tgt : e.target = stratum l.val
  cont : ContinuousOn e (closedBall 0 1)
  contInv : ContinuousOn e.symm e.target
  bdry : MapsTo e (sphere 0 1) (flag l.val.isLt.le)

private def data {N d : ℕ} (l : Label N d) : CellData N d l := by
  obtain ⟨i, rfl⟩ := l
  let H := CellAttachment.exists_isPushout_diskBoundaryInclusion i.val
  let sq := H.choose_spec.choose_spec
  let hEmb := (isClosedEmbedding_inclusion (Nat.le_succ i.val)).isClosed_range
  rw [inclusion_succ] at hEmb
  let chart := TopCat.CellAttachmentChart.exists_chart (2 * i.val) sq hEmb (inclusion i.isLt)
    (isClosedEmbedding_inclusion i.isLt).isEmbedding
  let e := chart.choose
  obtain ⟨hs, ht, hc, hi, hb, _⟩ := chart.choose_spec
  refine ⟨e, hs, ?_, hc, hi, ?_⟩
  · rw [ht, image_compl_eq_range_sdiff_image (isClosedEmbedding_inclusion i.isLt).injective,
      image_step i]
  · exact image_step i ▸ hb

private lemma disk_open {N d : ℕ} (l : Label N d) :
    (data l).e '' ball 0 1 = stratum l.val := by
  rw [← (data l).src, PartialEquiv.image_source_eq_target, (data l).tgt]

private lemma index_inj (N : ℕ) : Injective (fun l : Σ d, Label N d => l.2.val) := by
  rintro ⟨_, ⟨i, rfl⟩⟩ ⟨_, ⟨j, rfl⟩⟩ (rfl : i = j); rfl

private lemma eventually_empty (N : ℕ) : ∀ᶠ d in Filter.atTop, IsEmpty (Label N d) := by
  apply Filter.eventually_atTop.mpr; refine ⟨2 * N, ?_⟩; intro d hd
  exact ⟨fun ⟨i, hi⟩ => by have := i.isLt; omega⟩

/-- **A finite cell structure on the space of complex lines.**
For $N>0$, the space of complex lines in $\mathbb C^N$ has a CW structure with exactly one
cell in each real dimension $0,2,\ldots,2(N-1)$ and none in the other dimensions. The open
cell of dimension $2i$ consists of the lines in the first $i+1$ coordinates that do not lie
in the first $i$ coordinates. When $N=0$ the space and the family of cells are both empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the finite projective cell structure. The
empty zero-coordinate space is the starting convention here. -/
@[instance_reducible] def complex (N : ℕ) : CWComplex (univ : Set (lines N)) :=
  CWComplex.mkFinite _ (Label N) (fun _ l => (data l).e) (eventually_empty N)
    (fun _ => inferInstance) (fun _ l => (data l).src) (fun _ l => (data l).cont)
    (fun _ l => (data l).contInv) (by
      intro p _ q _ hpq
      change Disjoint ((data p.2).e '' ball 0 1) ((data q.2).e '' ball 0 1)
      rw [disk_open, disk_open]
      rcases lt_or_gt_of_ne (fun h => hpq (index_inj N h)) with h | h
      · exact strata_disjoint h
      · exact (strata_disjoint h).symm) (by
      intro d l x hx
      obtain ⟨j, hj, hy⟩ := lower_covered l.val.isLt.le ((data l).bdry hx)
      let v : Label N (2 * j.val) := ⟨j, rfl⟩
      apply mem_iUnion.mpr; refine ⟨2 * j.val, mem_iUnion.mpr ⟨by have := l.property; omega, ?_⟩⟩
      apply mem_iUnion.mpr; refine ⟨v, ?_⟩
      exact image_mono ball_subset_closedBall ((disk_open v).symm ▸ hy)) (by
      apply eq_univ_of_forall; intro x
      have hx : x ∈ flag (le_refl N) := ⟨x, by rw [inclusion_refl]; rfl⟩
      obtain ⟨j, _, hy⟩ := lower_covered (le_refl N) hx
      let v : Label N (2 * j.val) := ⟨j, rfl⟩
      exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨v,
        image_mono ball_subset_closedBall ((disk_open v).symm ▸ hy)⟩⟩)

-- Use a local instance rather than assigning a default CW structure to projective space.
attribute [local instance] complex

/-- **Labels for the cells of a finite complex projective space.**
For the coordinate CW structure on the lines in $\mathbb C^N$, the cells of dimension $d$
are in bijection with the integers $0\le i<N$ satisfying $2i=d$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7. -/
def cellEquiv (N d : ℕ) : Label N d ≃ RelCWComplex.cell (univ : Set (lines N)) d := Equiv.refl _

/-- **Finiteness of the coordinate projective cell structure.**
The coordinate CW structure on lines in complex $N$-space is finite; this includes the
empty structure on the space of lines in zero coordinates.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for finite projective space. -/
theorem finite_complex (N : ℕ) : CWComplex.Finite (univ : Set (lines N)) where
  eventually_isEmpty_cell := eventually_empty N
  finite_cell d := Finite.of_equiv _ (cellEquiv N d)

/-- **Open cells in the complex projective flag.**
The open cell labelled by $i$ in the finite coordinate CW structure consists of precisely the
lines in the first $i+1$ coordinates that are not in the first $i$. Its real dimension is $2i$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7. -/
theorem openCell_eq {N d : ℕ} (l : Label N d) :
    CWComplex.openCell d (cellEquiv N d l) = stratum l.val := disk_open l

private lemma dense_top (k : ℕ) : Dense ((range (step k))ᶜ : Set (lines (k + 1))) := by
  let W := Fin (k + 1) → ℂ
  let u : {v : W // v ≠ 0} → ℂ := fun v => v.val (Fin.last k)
  have ho : IsOpenMap u := (isOpenMap_eval (Fin.last k)).comp
    (isOpen_compl_singleton (x := (0 : W))).isOpenEmbedding_subtypeVal.isOpenMap
  have hd := (dense_compl_singleton (0 : ℂ)).preimage ho
  apply (isOpenQuotientMap_mk' (K := ℂ) (V := W)).dense_preimage_iff.mp
  apply hd.mono; intro v h hmem
  have ht : mk ℂ v.val v.property ∈ flag (Nat.le_succ k) := by
    change mk ℂ v.val v.property ∈ range (inclusion (Nat.le_succ k)); rw [inclusion_succ]
    exact hmem
  exact h ((mk_mem_flag_iff _ v.val v.property).mp ht (Fin.last k) le_rfl)

/-- **Closed projective cells are coordinate projective subspaces.**
In the coordinate CW structure on complex lines in $N$ coordinates, the closure of the
open $2i$-cell, equivalently the image of its closed characteristic disk, is the entire
projective space of lines in the first $i+1$ coordinates.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the disk model and its image at each
stage of the projective filtration. -/
theorem closedCell_eq {N d : ℕ} (l : Label N d) :
    CWComplex.closedCell d (cellEquiv N d l) = flag l.val.isLt := by
  have : T2Space (lines N) := inferInstanceAs (T2Space (ℙ ℂ (Fin N → ℂ)))
  rw [← CWComplex.closure_openCell_eq_closedCell, openCell_eq]
  let i := l.val
  have h : stratum i = inclusion i.isLt '' (range (step i))ᶜ := by
    rw [image_compl_eq_range_sdiff_image (isClosedEmbedding_inclusion i.isLt).injective, image_step]
  rw [h, (isClosedEmbedding_inclusion i.isLt).closure_image_eq, (dense_top i).closure_eq,
    image_univ]

/-- **Number of cells of each dimension in complex projective space.**
For the space of lines in $\mathbb C^N$, the coordinate structure has one $d$-cell when
$d$ is even and $d/2<N$, and zero otherwise.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7. That the empty starting stage has no cells is
derived here. -/
theorem card_cell (N d : ℕ) : Nat.card (RelCWComplex.cell (univ : Set (lines N)) d) =
    if d % 2 = 0 ∧ d / 2 < N then 1 else 0 := by
  rw [← Nat.card_congr (cellEquiv N d)]
  split_ifs with h
  · have : Subsingleton (Label N d) := ⟨fun x y => Subtype.ext (Fin.ext (by
      have := x.property; have := y.property; omega))⟩
    exact Nat.card_of_subsingleton ⟨⟨d / 2, h.2⟩, by change 2 * (d / 2) = d; omega⟩
  · have : IsEmpty (Label N d) := ⟨fun ⟨i, hi⟩ => by have := i.isLt; omega⟩
    exact Nat.card_of_isEmpty

/-- **The skeleta of finite complex projective space.**
In the coordinate CW structure on lines in complex $N$-space, the $d$-skeleton consists of
the lines in the first $\min(N,\lfloor d/2\rfloor+1)$ coordinates. Thus passing from even
dimension to the following odd dimension does not enlarge the skeleton.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the projective filtration with one cell in
each even dimension. The formula accounts for all indices, including those above the top cell. -/
theorem skeleton_eq (N d : ℕ) : (CWComplex.skeleton (univ : Set (lines N)) (d : ℕ∞) : Set _) =
    flag (min_le_left N (d / 2 + 1)) := by
  ext x; change x ∈ CWComplex.skeleton (univ : Set (lines N)) (d : ℕ∞) ↔ _
  rw [CWComplex.mem_skeleton_iff]
  constructor
  · rintro ⟨m, hm, j, hx⟩
    obtain ⟨l, rfl⟩ := (cellEquiv N m).surjective j
    rw [openCell_eq] at hx
    have h := ENat.natCast_le_natCast.mp hm
    have hl := l.property; have hi := l.val.isLt
    exact flag_mono (show l.val.val + 1 ≤ min N (d / 2 + 1) by omega) (min_le_left ..) hx.1
  · intro hx
    obtain ⟨i, hi, hxi⟩ := lower_covered (min_le_left ..) hx
    let l : Label N (2 * i.val) := ⟨i, rfl⟩
    refine ⟨2 * i.val, ENat.natCast_le_natCast.mpr (by omega), cellEquiv N _ l, ?_⟩
    exact (openCell_eq l).symm ▸ hxi

/-- **Coordinate projective inclusions preserve every skeleton.**
Appending zero coordinates is a cellular map for these finite CW structures: for every
nonnegative $d$, the image of the $d$-skeleton of the smaller projective space lies in
the $d$-skeleton of the larger space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the nested filtration by projective
subspaces. The all-indices map statement is the consequence used here. -/
theorem cellular_inclusion {k N : ℕ} (h : k ≤ N) (d : ℕ) :
    MapsTo (inclusion h) (CWComplex.skeleton (univ : Set (lines k)) (d : ℕ∞) : Set _)
      (CWComplex.skeleton (univ : Set (lines N)) (d : ℕ∞) : Set _) := by
  rw [skeleton_eq, skeleton_eq]; rintro _ ⟨z, rfl⟩
  apply flag_mono (min_le_min_right (d / 2 + 1) h) (min_le_left ..)
  exact ⟨z, (ConcreteCategory.congr_hom (inclusion_comp (min_le_left ..) h) z).symm⟩

lemma cellular_inclusion_lt {k N : ℕ} (h : k ≤ N) (d : ℕ) :
    MapsTo (inclusion h) (CWComplex.skeletonLT (univ : Set (lines k)) (d : ℕ∞) : Set _)
      (CWComplex.skeletonLT (univ : Set (lines N)) (d : ℕ∞) : Set _) := by
  cases d with
  | zero =>
    rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, CWComplex.skeletonLT_zero_eq_empty]; simp
  | succ d => exact_mod_cast cellular_inclusion h d

end Projectivization.CellStructure
