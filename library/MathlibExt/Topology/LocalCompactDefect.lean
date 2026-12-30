/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! # Where a subspace fails to have compact neighborhoods -/

public section

open Set Filter Metric Topology TopologicalSpace

namespace LocalCompactDefect

variable {X : Type*} [TopologicalSpace X]

/-- **Points without a compact relative neighborhood.**
The defect of local compactness of a subspace $A$ is the set of points of $A$ for which
no neighborhood in the subspace topology is compact. Points outside $A$ are not included.

Source: An example of two locally compact subsets of the real line whose union is not locally
compact is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.3x, p. 101. The pointwise defect set is defined here. -/
@[expose]
def defect (A : Set X) : Set X :=
  Subtype.val '' {a : A | ¬ ∃ K : Set A, IsCompact K ∧ K ∈ 𝓝 a}

/-- **A compact relative neighborhood is equivalent to local closedness at the point.**
Let $A$ be a subset of a locally compact Hausdorff space and $a\in A$. The point $a$ has a
compact neighborhood in $A$ if and only if $A$ agrees with a closed subset of the ambient
space on some ambient neighborhood of $a$.

Source: The real-line example request is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.3x, p. 101. The pointwise criterion is derived here. -/
theorem compact_nhds_iff [T2Space X] [LocallyCompactSpace X] {A : Set X} (a : A) :
    (∃ K : Set A, IsCompact K ∧ K ∈ 𝓝 a) ↔ IsLocallyClosedAt A a.val := by
  rw [isLocallyClosedAt_iff_exists_inter_closure_subset]
  constructor
  · rintro ⟨K, hk, hn⟩
    obtain ⟨U, ho, eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := K))
    have hx : a.val ∈ U := (show a ∈ Subtype.val ⁻¹' U from
      eq.symm ▸ mem_interior_iff_mem_nhds.mpr hn)
    have sub : U ∩ A ⊆ Subtype.val '' K := fun x h ↦ ⟨⟨x, h.2⟩, interior_subset
      (eq ▸ (show (⟨x, h.2⟩ : A) ∈ Subtype.val ⁻¹' U from h.1)), rfl⟩
    refine ⟨U, ho.mem_nhds hx, ho.inter_closure.trans ?_⟩
    exact (closure_minimal sub (hk.image continuous_subtype_val).isClosed).trans
      (fun _ ⟨z, _, e⟩ ↦ e ▸ z.property)
  · rintro ⟨U, hu, hUA⟩
    obtain ⟨K, hn, sub, hk⟩ := local_compact_nhds hu
    let L := K ∩ closure A
    have hL : L ⊆ range (Subtype.val : A → X) := by
      rw [Subtype.range_val]; exact (inter_subset_inter_left _ sub).trans hUA
    refine ⟨Subtype.val ⁻¹' L, IsInducing.subtypeVal.isCompact_preimage'
      (hk.inter_right isClosed_closure) hL, ?_⟩
    exact mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hn)
      fun z hz ↦ ⟨hz, subset_closure z.property⟩

/-- **The local compactness defect is detected by missing limit points.**
For any subset $A$ of a locally compact Hausdorff space, its defect of local compactness is
$A\cap\overline{\overline A\setminus A}$. Both closures are taken in the ambient space.

Source: The example request is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, [*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.3x, p. 101. The formula is derived here. -/
theorem defect_eq [T2Space X] [LocallyCompactSpace X] (A : Set X) :
    defect A = A ∩ closure (closure A \ A) := by
  classical
  ext x
  have aux (a : A) : (¬ ∃ K : Set A, IsCompact K ∧ K ∈ 𝓝 a) ↔ a.val ∈ closure (closure A \ A) := by
    rw [compact_nhds_iff, isLocallyClosedAt_iff_coborder_mem_nhds, coborder,
      ← mem_interior_iff_mem_nhds, interior_compl]; simp
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.property, (aux a).mp ha⟩
  · rintro ⟨ha, hx⟩; exact ⟨⟨x, ha⟩, (aux ⟨x, ha⟩).mpr hx, rfl⟩

private lemma necessary [T2Space X] [LocallyCompactSpace X] {U C : Set X}
    (hu : IsOpen U) (hc : IsClosed C) :
    IsClosed (defect (U ∪ C)) ∧ IsNowhereDense (defect (U ∪ C)) := by
  let M := closure (U ∪ C) \ (U ∪ C)
  have hu' : closure M ⊆ Uᶜ := closure_minimal (fun _ h hx ↦ h.2 (Or.inl hx)) hu.isClosed_compl
  have hc' : closure M ⊆ (interior C)ᶜ := closure_minimal
    (fun _ h hx ↦ h.2 (Or.inr (interior_subset hx))) isOpen_interior.isClosed_compl
  have eq : defect (U ∪ C) = C ∩ closure M := by
    rw [defect_eq]; change (U ∪ C) ∩ closure M = C ∩ closure M
    ext x; exact ⟨fun h ↦ ⟨h.1.resolve_left (hu' h.2), h.2⟩, fun h ↦ ⟨Or.inr h.1, h.2⟩⟩
  rw [eq]
  have hcl := hc.inter (isClosed_closure (s := M))
  refine ⟨hcl, hcl.isNowhereDense_iff.mpr (eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)⟩
  exact hc' (interior_subset hx).2 (interior_mono inter_subset_left hx)

/-- **Countably many holes with a prescribed set of accumulation points.**
Every closed nowhere dense separable subset $F$ of a metric space is the set of accumulation
points of a countable set $D$ disjoint from $F$.

Source: The example request for local compactness on the line is posed as an exercise in
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.3x, p. 101. The prescribed accumulation set construction is derived here. -/
theorem exists_holes {E : Type*} [MetricSpace E] {F : Set E} [SeparableSpace F]
    (hf : IsClosed F) (hn : IsNowhereDense F) :
    ∃ D : Set E, D.Countable ∧ Disjoint D F ∧ derivedSet D = F := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, countable_empty, by simp, subset_empty_iff.mp
      (by simpa using derivedSet_subset_closure (∅ : Set E))⟩
  have := hne.to_subtype
  obtain ⟨a, ha⟩ := exists_dense_seq F
  let c (n : ℕ) := (a (Nat.unpair n).1).val
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have anti : Antitone r := fun i j hij ↦ one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hd := (isClosed_isNowhereDense_iff_compl.mp ⟨hf, hn⟩).2
  choose d hout hdist using fun n ↦ hd.exists_dist_lt (c n) (hr n)
  have dis : Disjoint (range d) F := disjoint_left.mpr fun _ ⟨n, e⟩ ↦ e ▸ hout n
  refine ⟨range d, countable_range _, dis, le_antisymm ?_ ?_⟩
  · -- Off F, a sufficiently small ball sees only finitely many early holes.
    intro x hx; by_contra hxF
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hf.isOpen_compl.mem_nhds hxF)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
    let P := d '' Iio N
    have hp : P.Finite := (finite_lt_nat N).image d
    have hcut : range d \ {x} ⊆ (P \ {x}) ∪ (ball x (δ / 2))ᶜ := by
      rintro _ ⟨⟨n, rfl⟩, hn'⟩
      by_cases he : n < N
      · exact Or.inl ⟨⟨n, he, rfl⟩, hn'⟩
      · right; intro hb
        have small := (hdist n).trans ((anti (le_of_not_gt he)).trans_lt hN)
        have hcx : dist (c n) x < δ := lt_of_le_of_lt (dist_triangle _ (d n) _) (by
          have := mem_ball.mp hb; linarith)
        exact hball (mem_ball.mpr hcx) (a (Nat.unpair n).1).property
    have hxc : x ∈ closure (range d \ {x}) := mem_closure_iff_clusterPt.mpr
      (accPt_principal_iff_clusterPt.mp hx)
    have hP : (P \ {x}).Finite := hp.sdiff
    have bad := closure_minimal hcut (hP.isClosed.union isOpen_ball.isClosed_compl) hxc
    exact bad.elim (fun h ↦ h.2 rfl) (fun h ↦ h (mem_ball_self (half_pos hδ)))
  · intro x hx
    have mem : x ∈ closure (range d) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨i, hi⟩ := ha.exists_dist_lt (⟨x, hx⟩ : F) (half_pos hε)
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
      let n := Nat.pair i j
      have e : (c n) = (a i).val := by simp [c, n]
      have small := (hdist n).trans ((anti (Nat.right_le_pair i j)).trans_lt hj)
      refine ⟨d n, mem_range_self _, lt_of_le_of_lt (dist_triangle _ (c n) _) ?_⟩
      rw [e] at *; change dist x (a i).val < ε / 2 at hi; linarith
    rw [closure_eq_self_union_derivedSet] at mem
    exact mem.resolve_left (fun h ↦ disjoint_left.mp dis h hx)

/-- **Dense realization of a prescribed defect by an open set and the defect itself.**
For any closed nowhere dense subset $F$ of the real line there is an open set $U$ disjoint
from $F$ such that $U\cup F$ is dense, has countable complement, and has local compactness
defect exactly $F$.

Source: The example request is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, [*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.3x, p. 101. The prescribed dense realization is derived here. -/
theorem realize_dense {F : Set ℝ} (hf : IsClosed F) (hn : IsNowhereDense F) :
    ∃ U : Set ℝ, IsOpen U ∧ Disjoint U F ∧ Dense (U ∪ F) ∧ (U ∪ F)ᶜ.Countable ∧
      defect (U ∪ F) = F := by
  obtain ⟨D, hcount, hd, he⟩ := exists_holes hf hn
  have eq : closure D = D ∪ F := by rw [closure_eq_self_union_derivedSet D, he]
  let U := (closure D)ᶜ
  have hU : U = (D ∪ F)ᶜ := congrArg compl eq
  have hY : U ∪ F = Dᶜ := by
    rw [hU]; ext x
    have h : x ∈ D → x ∉ F := fun hx ↦ disjoint_left.mp hd hx
    simp only [mem_union, mem_compl_iff]; tauto
  refine ⟨U, isClosed_closure.isOpen_compl, ?_, hY ▸ hcount.dense_compl ℝ, ?_, ?_⟩
  · rw [hU]; exact disjoint_left.mpr fun _ h hx ↦ h (Or.inr hx)
  · simpa only [hY, compl_compl] using hcount
  · rw [hY, defect_eq, (hcount.dense_compl ℝ).closure_eq]
    rw [show (univ \ Dᶜ) = D by ext; simp, eq]
    ext x
    have h : x ∈ D → x ∉ F := fun hx ↦ disjoint_left.mp hd hx
    simp only [mem_inter_iff, mem_compl_iff, mem_union]; tauto

/-- **Which local compactness defects occur for an open set united with a closed set.**
A subset $F$ of the real line is the set of points without compact relative neighborhoods in
some union of an open set and a closed set if and only if $F$ is closed and nowhere dense.

Source: An example of two locally compact subsets of the line whose union is not locally compact
is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.3x, p. 101. The classification of all such defects for open–closed unions
is derived here. -/
theorem realizable_iff (F : Set ℝ) :
    (∃ U C : Set ℝ, IsOpen U ∧ IsClosed C ∧ defect (U ∪ C) = F) ↔
      IsClosed F ∧ IsNowhereDense F := by
  constructor
  · rintro ⟨U, C, hu, hc, rfl⟩; exact necessary hu hc
  · rintro ⟨hf, hn⟩
    obtain ⟨U, hu, _, _, _, hdef⟩ := realize_dense hf hn
    exact ⟨U, F, hu, hf, hdef⟩

end LocalCompactDefect
