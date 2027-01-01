/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.CWComplex.CellularCompactHomotopies
public import MathlibExt.Topology.CWComplex.CharacteristicRecognition
public import MathlibExt.Topology.Covering.CompactCellCarriers
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Compact carriers of lifted CW characteristic disks

The index of a lifted cell is a base cell together with a lift of its entire characteristic
disk. Its image can have boundary identifications. A sheet is determined by the disk center;
we make no embedding assumption on the closed disk and do not count lifts of boundary points
as additional cells.
-/

public noncomputable section

open Topology Set Metric
open Topology.CWComplex.Characteristic (Disk)
namespace CoverCochains.CW

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [CWComplex (univ : Set X)]
variable {p : E → X}

abbrev Label (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] (n : ℕ) :=
  RelCWComplex.cell (univ : Set X) n
abbrev origin (n : ℕ) : Disk n := ⟨0,by simp⟩

@[expose] def characteristic {n : ℕ} (i : Label X n) : C(Disk n, X) :=
  (ContinuousMap.mk Subtype.val continuous_subtype_val).comp (CWContraction.characteristicDiskMap i)

abbrev DiskLift (p : E → X) {n : ℕ} (i : Label X n) :=
  {F : C(Disk n, E) // p ∘ F = characteristic i}

/-- **Lifts of a characteristic disk are indexed by the fiber at its center.** For a
covering map, evaluation at zero gives a bijection from lifts of the entire closed CW
characteristic disk to the fiber over its center. No injectivity of its attaching map is
needed, including in dimension zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for the lifted
cell structure. The disk-center bijection is derived here by unique lifting. -/
def centerEquiv (hp : IsCoveringMap p) {n : ℕ} (i : Label X n) : DiskLift p i ≃
    p ⁻¹' {characteristic i (origin n)} := by
  have : ContractibleSpace (Disk n) := contractibleSpace_closedBall zero_le_one
  have : LocallyPathConnectedSpace (Disk n) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).locallyPathConnectedSpace
  let f (F : DiskLift p i) : p ⁻¹' {characteristic i (origin n)} :=
    ⟨F.val (origin n), congrFun F.property (origin n)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h; apply Subtype.ext
    exact (hp.existsUnique_continuousMap_lifts (characteristic i) (origin n) _
      (f a).property).unique ⟨rfl,a.property⟩ ⟨(congrArg Subtype.val h).symm,b.property⟩
  · intro e
    obtain ⟨F,h,-⟩ := hp.existsUnique_continuousMap_lifts (characteristic i) (origin n)
      e.val e.property
    exact ⟨⟨F,h.2⟩, Subtype.ext h.1⟩

lemma centerEquiv_apply (hp : IsCoveringMap p) {n : ℕ} (i : Label X n) (F : DiskLift p i) :
    (centerEquiv hp i F).val = F.val (origin n) := by rfl

variable {G : Type*} [Group G] [MulAction G E] (hp : IsQuotientCoveringMap p G)

-- Choose one reference lift for each characteristic disk.
def reference {n : ℕ} (i : Label X n) : DiskLift p i :=
  (centerEquiv hp.isCoveringMap i).symm
    ⟨_, (hp.surjective (characteristic i (origin n))).choose_spec⟩

-- Left translation on maps, point by point on the closed disk.
@[expose] def sheetLift {n : ℕ} {i : Label X n} (F : DiskLift p i) (g : G) : DiskLift p i := by
  have := hp.toContinuousConstSMul
  exact ⟨⟨fun t => g • F.val t, (continuous_const_smul g).comp F.val.continuous⟩, by
    funext t; exact (hp.map_smul g).trans (congrFun F.property t)⟩

/-- **A regular cover labels every lifted characteristic disk by one group element.**
Fix one lift of the disk of a CW cell. Translating that lift by $g$ gives a bijection from
the sheet group onto all lifts, not just onto the lifts of an interior point.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5, printed pp. 334–335, for the deck translates
of each chosen cell. The parametrized-disk statement is derived here. -/
def liftEquiv {n : ℕ} {i : Label X n} (F : DiskLift p i) : G ≃ DiskLift p i := by
  let c := centerEquiv hp.isCoveringMap i
  let e := hp.fiberEquivGroup (c F)
  refine Equiv.ofBijective (sheetLift hp F) ?_
  have h : (fun g => c (sheetLift hp F g)) = e.symm := by
    funext g; apply e.injective; rw [Equiv.apply_symm_apply]
    apply (hp.fiberEquivGroup_eq_iff _ _ _).mpr; rfl
  apply (Function.Bijective.of_comp_iff' c.bijective _).mp
  change Function.Bijective (fun g => c (sheetLift hp F g)); rw [h]; exact e.symm.bijective

lemma liftEquiv_apply {n : ℕ} {i : Label X n} (F : DiskLift p i) (g : G) (t : Disk n) :
    ((liftEquiv hp F g).val t) = g • F.val t := by rfl

lemma range_liftEquiv {n : ℕ} {i : Label X n} (F : DiskLift p i) (g : G) :
    range (liftEquiv hp F g).val = (g • ·) '' range F.val := by rw [← range_comp]; rfl

/-- **Compact support on actual lifted CW disks.** In a quotient covering of a Hausdorff
CW base with finitely many cells in degree $n$, an integer cochain on the translated cells
has finite support exactly when a compact subset upstairs meets the image of every lifted
characteristic disk on which its value is nonzero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5, printed pp. 334–335, for the finite cellular
support criterion on the universal cover. The quotient-cover formulation is derived here. -/
theorem disk_support [T2Space X] {n : ℕ} [Finite (Label X n)] (a : ∀ i : Label X n, DiskLift p i)
    (w : Label X n × G → ℤ) : (Function.support w).Finite ↔ ∃ K : Set E, IsCompact K ∧
      ∀ i g, w (i,g) ≠ 0 → (range (liftEquiv hp (a i) g).val ∩ K).Nonempty := by
  have : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : Nonempty (Disk n) := ⟨origin n⟩
  simp only [range_liftEquiv]
  exact compact_support_iff hp (fun i => isCompact_range (a i).val.continuous)
    (fun i => range_nonempty _) w

end CoverCochains.CW
