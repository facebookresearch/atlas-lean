/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# Compactness of finite CW complexes

A finite CW complex is covered by finitely many compact characteristic images. For a relative
complex the same cover has one additional piece, its base; the base need not be compact.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Appendix,
  “Topology of Cell Complexes”, p. 520, immediately before Proposition A.1.
  Page numbers here are those of that edition.
-/

@[expose] public section

open Set

namespace Topology

variable {X : Type*} [TopologicalSpace X] {C D : Set X}

-- The relative statement keeps the base separate: finiteness counts only the attached cells.
theorem RelCWComplex.isCompact_iff_base_of_finite [RelCWComplex C D] [RelCWComplex.Finite C] :
    IsCompact C ↔ IsCompact D := by
  constructor
  · intro hC
    exact hC.of_isClosed_subset (isClosedBase C) base_subset_complex
  · intro hD
    have : _root_.Finite (Σ n, cell C n) := finite_cells_of_finite (C := C)
    have hcells : IsCompact (⋃ p : Σ n, cell C n, closedCell p.1 p.2) :=
      isCompact_iUnion fun _ ↦ isCompact_closedCell
    rw [iUnion_sigma] at hcells
    rw [← RelCWComplex.union (C := C)]
    exact hD.union hcells

/-- **Finite CW complexes are compact.** If $C$ is a CW complex with finitely many cells in
total, then $C$ is compact. No separation hypothesis on the ambient space is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, p. 520, immediately before Proposition A.1, for the compactness of
finite CW complexes. -/
theorem CWComplex.isCompact_of_finite [CWComplex C] [CWComplex.Finite C] : IsCompact C :=
  (RelCWComplex.isCompact_iff_base_of_finite (C := C)).mpr isCompact_empty

instance CWComplex.instCompactSpaceOfFinite [CWComplex C] [CWComplex.Finite C] : CompactSpace C :=
  isCompact_iff_compactSpace.mp CWComplex.isCompact_of_finite

end Topology
