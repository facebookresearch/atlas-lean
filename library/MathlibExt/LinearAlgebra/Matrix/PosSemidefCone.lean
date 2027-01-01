/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# The positive semidefinite cone is a proper self-dual cone

Let `Sⁿ` be the real vector space of symmetric `n × n` matrices, with the topology it inherits
from the matrices, and `Sⁿ₊` the set of positive semidefinite matrices in it. This file proves
that `Sⁿ₊` is a closed convex cone containing no line, that its interior in `Sⁿ` is the set `Sⁿ₊₊`
of positive definite matrices (so it is nonempty), and that it is self-dual for the trace pairing
`⟪X, Y⟫ = tr (X * Y)`: `tr (X * Y) ≥ 0` for every positive semidefinite `X` if and only if `Y` is
positive semidefinite. The index type `n` is any finite type, possibly empty.

The interior and the dual cone are taken inside `Sⁿ`, as in the source, not inside the space of all
square matrices. The dual cone is Mathlib's `PointedCone.dual` for the trace pairing `traceForm`.

## Main definitions

* `symmetricMatrices n`: the real vector space `Sⁿ` of symmetric matrices.
* `posSemidefCone n`: the positive semidefinite cone `Sⁿ₊ ⊆ Sⁿ`.
* `posDefSet n`: the positive definite matrices `Sⁿ₊₊ ⊆ Sⁿ`.
* `traceForm n`: the trace pairing `⟪X, Y⟫ = tr (X * Y)` on `Sⁿ`.

## Main results

* `isClosed_posSemidefCone`, `convex_posSemidefCone`, `smul_mem_posSemidefCone`,
  `add_mem_posSemidefCone` and `eq_zero_of_mem_of_neg_mem`: `Sⁿ₊` is a closed convex cone
  containing no line.
* `interior_posSemidefCone`: the interior of `Sⁿ₊` in `Sⁿ` is `Sⁿ₊₊`.
* `dual_posSemidefCone`: `(Sⁿ₊)* = Sⁿ₊` for `PointedCone.dual (traceForm n)`.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  Section 2.2.5, Example 2.15 (the cone is proper and its interior in `Sⁿ` consists of the positive
  definite matrices) and Example 2.24 (self-duality).
-/

open Matrix Topology Filter

namespace MathlibExt.LinearAlgebra.Matrix.PosSemidefCone

variable (n : Type*) [Fintype n]

/-- The real vector space `Sⁿ` of symmetric `n × n` matrices.

Source: Boyd–Vandenberghe, *Convex Optimization*, Section 2.2.5. -/
def symmetricMatrices : Submodule ℝ (Matrix n n ℝ) where
  carrier := {X | Xᵀ = X}
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [transpose_add, hX, hY]
  zero_mem' := transpose_zero
  smul_mem' := by
    intro c X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [transpose_smul, hX]

/-- The positive semidefinite cone `Sⁿ₊` inside the symmetric matrices.

Source: Boyd–Vandenberghe, *Convex Optimization*, Section 2.2.5. -/
def posSemidefCone : Set (symmetricMatrices n) := {X | X.1.PosSemidef}

/-- The set `Sⁿ₊₊` of positive definite matrices inside the symmetric matrices.

Source: Boyd–Vandenberghe, *Convex Optimization*, Section 2.2.5. -/
def posDefSet : Set (symmetricMatrices n) := {X | X.1.PosDef}

/-- The trace pairing `⟪X, Y⟫ = tr (X * Y)` on the space `Sⁿ` of symmetric matrices: the product of
matrices, as a bilinear map, followed by the trace and restricted to `Sⁿ` in both arguments.

Source: Boyd–Vandenberghe, *Convex Optimization*, Example 2.24 (the standard inner product
`tr (X * Y)` on `Sⁿ`). -/
noncomputable def traceForm : symmetricMatrices n →ₗ[ℝ] symmetricMatrices n →ₗ[ℝ] ℝ :=
  ((LinearMap.mul ℝ (Matrix n n ℝ)).compr₂ (Matrix.traceLinearMap n ℝ ℝ)).domRestrict₁₂
    (symmetricMatrices n) (symmetricMatrices n)

/-- The trace pairing of two symmetric matrices is the trace of their product.

Source: Boyd–Vandenberghe, *Convex Optimization*, Example 2.24. -/
@[simp]
theorem traceForm_apply (X Y : symmetricMatrices n) : traceForm n X Y = (X.1 * Y.1).trace := rfl

variable {n}

omit [Fintype n] in
private theorem isHermitian_symmetricMatrices (X : symmetricMatrices n) : X.1.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact X.2

/-- A symmetric real matrix is positive semidefinite iff its quadratic form is nonnegative.

Source: Boyd–Vandenberghe, *Convex Optimization*, Appendix A.5.2 (definition of positive
semidefinite). -/
theorem mem_posSemidefCone_iff (X : symmetricMatrices n) :
    X ∈ posSemidefCone n ↔ ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ X.1 *ᵥ v := by
  simp only [posSemidefCone, Set.mem_ofPred_eq, posSemidef_iff_dotProduct_mulVec,
    star_trivial]
  exact ⟨fun h => h.2, fun h => ⟨isHermitian_symmetricMatrices X, h⟩⟩

/-- A symmetric real matrix is positive definite iff its quadratic form is positive off zero.

Source: Boyd–Vandenberghe, *Convex Optimization*, Appendix A.5.2 (definition of positive
definite). -/
theorem mem_posDefSet_iff (X : symmetricMatrices n) :
    X ∈ posDefSet n ↔ ∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ X.1 *ᵥ v := by
  simp only [posDefSet, Set.mem_ofPred_eq, posDef_iff_dotProduct_mulVec, star_trivial]
  exact ⟨fun h => h.2, fun h => ⟨isHermitian_symmetricMatrices X, h⟩⟩

omit [Fintype n] in
/-- `Sⁿ₊` is closed in `Sⁿ`.

Source: Boyd–Vandenberghe, *Convex Optimization*, Example 2.15 (the cone is proper). The proof is
derived here: `Sⁿ₊` is the preimage, under the inclusion `Sⁿ → Matrix n n ℝ`, of the set of
positive semidefinite matrices, which is closed by Mathlib. -/
theorem isClosed_posSemidefCone : IsClosed (posSemidefCone n) := by
  have hpre : posSemidefCone n = Subtype.val ⁻¹' {A : Matrix n n ℝ | A.PosSemidef} := rfl
  rw [hpre]
  exact IsClosed.preimage continuous_subtype_val isClosed_setOfPred_posSemidef

omit [Fintype n] in
/-- `Sⁿ₊` is closed under nonnegative scalar multiples.

Source: Boyd–Vandenberghe, *Convex Optimization*, Section 2.2.5 (`Sⁿ₊` is a convex cone). -/
theorem smul_mem_posSemidefCone {c : ℝ} (hc : 0 ≤ c) {X : symmetricMatrices n}
    (hX : X ∈ posSemidefCone n) : c • X ∈ posSemidefCone n := by
  change (c • X.1).PosSemidef
  exact PosSemidef.smul hX hc

omit [Fintype n] in
/-- `Sⁿ₊` is closed under addition.

Source: Boyd–Vandenberghe, *Convex Optimization*, Section 2.2.5 (`Sⁿ₊` is a convex cone). -/
theorem add_mem_posSemidefCone {X Y : symmetricMatrices n} (hX : X ∈ posSemidefCone n)
    (hY : Y ∈ posSemidefCone n) : X + Y ∈ posSemidefCone n := by
  change (X.1 + Y.1).PosSemidef
  exact PosSemidef.add hX hY

omit [Fintype n] in
/-- `Sⁿ₊` is convex.

Source: Boyd–Vandenberghe, *Convex Optimization*, Example 2.7. -/
theorem convex_posSemidefCone : Convex ℝ (posSemidefCone n) := by
  intro X hX Y hY a b ha hb _
  exact add_mem_posSemidefCone (smul_mem_posSemidefCone ha hX) (smul_mem_posSemidefCone hb hY)

omit [Fintype n] in
/-- `Sⁿ₊` contains no line: a matrix `X` with `X` and `-X` both positive semidefinite is zero.

Source: Boyd–Vandenberghe, *Convex Optimization*, Example 2.15 (the cone is pointed); the
proof is derived here. -/
theorem eq_zero_of_mem_of_neg_mem [Finite n] {X : symmetricMatrices n} (hX : X ∈ posSemidefCone n)
    (hX' : -X ∈ posSemidefCone n) : X = 0 := by
  have := Fintype.ofFinite n
  classical
  rw [mem_posSemidefCone_iff] at hX hX'
  have hq : ∀ v : n → ℝ, v ⬝ᵥ X.1 *ᵥ v = 0 := fun v => by
    have h1 := hX v
    have h2 := hX' v
    have h3 : v ⬝ᵥ (-X : symmetricMatrices n).1 *ᵥ v = -(v ⬝ᵥ X.1 *ᵥ v) := by
      simp [neg_mulVec]
    linarith
  have hpsd : X.1.PosSemidef := (mem_posSemidefCone_iff X).mpr hX
  have hz : ∀ v : n → ℝ, X.1 *ᵥ v = 0 := fun v => by
    exact (hpsd.dotProduct_mulVec_zero_iff (x := v)).mp (by simpa using hq v)
  apply Subtype.ext
  ext i j
  have := congrFun (hz (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

/-- The trace pairing of two positive semidefinite matrices is nonnegative.

Source: Boyd–Vandenberghe, *Convex Optimization*, Example 2.24. -/
theorem trace_mul_nonneg {X Y : symmetricMatrices n} (hX : X ∈ posSemidefCone n)
    (hY : Y ∈ posSemidefCone n) : 0 ≤ (X.1 * Y.1).trace := by
  obtain ⟨k, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.mp (show X.1.PosSemidef from hX)
  rw [hv, Finset.sum_mul, trace_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [vecMulVec_mul, trace_vecMulVec, star_trivial, dotProduct_comm, ← dotProduct_mulVec]
  exact (mem_posSemidefCone_iff Y).mp hY (v i)

private theorem trace_vecMulVec_mul (v : n → ℝ) (Y : Matrix n n ℝ) :
    (vecMulVec v v * Y).trace = v ⬝ᵥ Y *ᵥ v := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]

omit [Fintype n] in
private theorem vecMulVec_mem_symmetricMatrices (v : n → ℝ) :
    vecMulVec v v ∈ symmetricMatrices n := by
  change (vecMulVec v v)ᵀ = vecMulVec v v
  ext i j
  simp [vecMulVec_apply, mul_comm]

/-- **The positive semidefinite cone is self-dual.** Inside the space `Sⁿ` of symmetric matrices
with the trace pairing `⟪X, Y⟫ = tr (X * Y)`, the dual cone of `Sⁿ₊` (the set of `Y ∈ Sⁿ` with
`0 ≤ tr (X * Y)` for every `X ∈ Sⁿ₊`) is `Sⁿ₊`: `tr (X * Y) ≥ 0` for every positive semidefinite
`X` if and only if `Y` is positive semidefinite.

Source: Boyd–Vandenberghe, *Convex Optimization*, Example 2.24. -/
theorem dual_posSemidefCone :
    (PointedCone.dual (traceForm n) (posSemidefCone n) : Set (symmetricMatrices n)) =
      posSemidefCone n := by
  ext Y
  refine ⟨fun hY => ?_, fun hY X hX => trace_mul_nonneg hX hY⟩
  rw [mem_posSemidefCone_iff]
  intro v
  let X : symmetricMatrices n := ⟨vecMulVec v v, vecMulVec_mem_symmetricMatrices v⟩
  have hX : X ∈ posSemidefCone n := by
    change (vecMulVec v v).PosSemidef
    simpa using posSemidef_vecMulVec_self_star v
  have := hY hX
  rwa [traceForm_apply, show X.1 = vecMulVec v v from rfl, trace_vecMulVec_mul] at this

private theorem continuous_quadratic_pair :
    Continuous fun z : symmetricMatrices n × (n → ℝ) => z.2 ⬝ᵥ z.1.1 *ᵥ z.2 := by
  have hs : Continuous fun z : symmetricMatrices n × (n → ℝ) => z.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hc : ∀ i j, Continuous fun z : symmetricMatrices n × (n → ℝ) => z.1.1 i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hs)
  have hv : ∀ i, Continuous fun z : symmetricMatrices n × (n → ℝ) => z.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  simp only [dotProduct, mulVec]
  exact continuous_finsetSum _ fun i _ => (hv i).mul
    (continuous_finsetSum _ fun j _ => (hc i j).mul (hv j))

omit [Fintype n] in
/-- `Sⁿ₊₊` is open in `Sⁿ`.

Source: derived here (used for the interior of the cone, Example 2.15 of Boyd–Vandenberghe,
*Convex Optimization*). -/
theorem isOpen_posDefSet [Finite n] : IsOpen (posDefSet n) := by
  have := Fintype.ofFinite n
  rw [isOpen_iff_mem_nhds]
  intro X₀ hX₀
  have hK : IsCompact (Metric.sphere (0 : n → ℝ) 1) := isCompact_sphere 0 1
  have hev : ∀ᶠ X in 𝓝 X₀, ∀ v ∈ Metric.sphere (0 : n → ℝ) 1, 0 < v ⬝ᵥ X.1 *ᵥ v := by
    refine hK.eventually_forall_of_forall_eventually
      (P := fun (X : symmetricMatrices n) (v : n → ℝ) => 0 < v ⬝ᵥ X.1 *ᵥ v) ?_
    intro v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    exact (isOpen_lt continuous_const continuous_quadratic_pair).mem_nhds
      ((mem_posDefSet_iff X₀).mp hX₀ v hv0)
  filter_upwards [hev] with X hX
  refine (mem_posDefSet_iff X).mpr fun w hw => ?_
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : n → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h := hX _ hu
  have h2 : (‖w‖⁻¹ • w) ⬝ᵥ X.1 *ᵥ (‖w‖⁻¹ • w) = (‖w‖⁻¹) ^ 2 * (w ⬝ᵥ X.1 *ᵥ w) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [h2] at h
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h

omit [Fintype n] in
/-- **The interior of `Sⁿ₊` in `Sⁿ` is the set `Sⁿ₊₊` of positive definite matrices.**

Source: Boyd–Vandenberghe, *Convex Optimization*, Example 2.15. -/
theorem interior_posSemidefCone [Finite n] : interior (posSemidefCone n) = posDefSet n := by
  have := Fintype.ofFinite n
  refine Set.Subset.antisymm (fun X hX => ?_)
    (interior_maximal (fun X hX => hX.posSemidef) isOpen_posDefSet)
  have hpsd : X ∈ posSemidefCone n := interior_subset hX
  by_contra hnot
  rw [mem_posDefSet_iff] at hnot
  push Not at hnot
  obtain ⟨v, hv0, hv⟩ := hnot
  have hq : v ⬝ᵥ X.1 *ᵥ v = 0 :=
    le_antisymm hv ((mem_posSemidefCone_iff X).mp hpsd v)
  let Y : symmetricMatrices n := ⟨vecMulVec v v, vecMulVec_mem_symmetricMatrices v⟩
  have hcont : Continuous fun t : ℝ => X - t • Y := by fun_prop
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), X - t • Y ∈ posSemidefCone n := by
    have h : (fun t : ℝ => X - t • Y) ⁻¹' interior (posSemidefCone n) ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hX)
    exact Filter.mem_of_superset h fun t ht =>
      (interior_subset (s := posSemidefCone n) ht : X - t • Y ∈ posSemidefCone n)
  obtain ⟨t, ht, htpos⟩ :=
    ((hmem.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and
      self_mem_nhdsWithin).exists
  have h1 := (mem_posSemidefCone_iff _).mp ht v
  have hvv : 0 < v ⬝ᵥ v := by
    rcases (dotProduct_self_star_nonneg v).lt_or_eq with h | h
    · simpa using h
    · exact absurd (dotProduct_star_self_eq_zero.mp (by simpa using h.symm)) hv0
  have h3 : v ⬝ᵥ (X - t • Y).1 *ᵥ v = -(t * (v ⬝ᵥ v) ^ 2) := by
    change v ⬝ᵥ (X.1 - t • vecMulVec v v) *ᵥ v = _
    simp only [sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, op_smul_eq_smul, hq]
    ring
  have ht0 : 0 < t := htpos
  have : 0 < t * (v ⬝ᵥ v) ^ 2 := mul_pos ht0 (pow_pos hvv 2)
  linarith

omit [Fintype n] in
/-- **`Sⁿ₊` has nonempty interior in `Sⁿ`.**

Source: Boyd–Vandenberghe, *Convex Optimization*, Example 2.15. -/
theorem interior_posSemidefCone_nonempty [Finite n] :
    (interior (posSemidefCone n)).Nonempty := by
  have := Fintype.ofFinite n
  classical
  exact ⟨⟨1, transpose_one⟩, by
    rw [interior_posSemidefCone]
    exact PosDef.one⟩

end MathlibExt.LinearAlgebra.Matrix.PosSemidefCone
