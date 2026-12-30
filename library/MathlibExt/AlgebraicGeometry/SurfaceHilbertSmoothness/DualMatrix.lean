/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TraceCentralizer
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Abel

/-!
# Tangent vectors of commuting triples

Reading off the infinitesimal parts over the dual numbers gives the kernel
of the linearized commutator together with a free vector for the generator.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.MatrixTriple

open Matrix TrivSqZeroExt

universe u

variable {k : Type u} [Field k] {n : ℕ}

local notation "E" => Matrix (Fin n) (Fin n) k
local notation "D" => DualNumber k

/-- The infinitesimal part of a triple over the dual numbers. -/
def direction (w : MatrixTriple D n) : (E × E) × (Fin n → k) :=
  ((w.X.map snd, w.Y.map snd), snd ∘ w.v)

/-- A triple over the dual numbers is determined by its scalar reduction
and its infinitesimal part. -/
lemma ext_direction {v w : MatrixTriple D n}
    (h : v.map (fstHom k k k).toRingHom = w.map (fstHom k k k).toRingHom)
    (hd : v.direction = w.direction) : v = w := by
  refine MatrixTriple.ext ?_ ?_ ?_
  · refine Matrix.ext fun i j ↦ ?_
    exact TrivSqZeroExt.ext (congrArg (fun t ↦ t.X i j) h)
      (congrArg (fun e ↦ e.1.1 i j) hd)
  · refine Matrix.ext fun i j ↦ ?_
    exact TrivSqZeroExt.ext (congrArg (fun t ↦ t.Y i j) h)
      (congrArg (fun e ↦ e.1.2 i j) hd)
  · funext i
    exact TrivSqZeroExt.ext (congrArg (fun t ↦ t.v i) h) (congrArg (fun e ↦ e.2 i) hd)

/-- The product rule for matrices over the dual numbers, from
`TrivSqZeroExt.snd_mul` applied under each finite sum. -/
private lemma snd_product (X Y : Matrix (Fin n) (Fin n) D) :
    (X * Y).map snd = X.map fst * Y.map snd + X.map snd * Y.map fst := by
  ext i j
  change (sndHom k k) ((X * Y) i j) = _
  rw [Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ rfl

/-- For a dual-number triple over a commuting pair, commutativity is
equivalent to the first-order change lying in the kernel of the variation. -/
lemma commute_iff_direction (t : MatrixTriple k n) (ht : Commute t.X t.Y)
    (w : MatrixTriple D n) (hw : w.map (fstHom k k k).toRingHom = t) :
    Commute w.X w.Y ↔ w.direction.1 ∈ t.variation.ker := by
  have hx : w.X.map fst = t.X := congrArg MatrixTriple.X hw
  have hy : w.Y.map fst = t.Y := congrArg MatrixTriple.Y hw
  have h0 : (fstHom k k k).toRingHom.mapMatrix (w.X * w.Y) =
      (fstHom k k k).toRingHom.mapMatrix (w.Y * w.X) := by
    rw [map_mul, map_mul]
    change w.X.map fst * w.Y.map fst = w.Y.map fst * w.X.map fst
    rw [hx, hy, ht.eq]
  have he : Commute w.X w.Y ↔ (w.X * w.Y).map snd = (w.Y * w.X).map snd := by
    refine ⟨fun h ↦ congrArg (fun Z ↦ Z.map snd) h.eq, fun h ↦ ?_⟩
    apply Matrix.ext
    intro i j
    exact TrivSqZeroExt.ext (congrArg (fun Z ↦ Z i j) h0) (congrArg (fun Z ↦ Z i j) h)
  rw [he, snd_product, snd_product, hx, hy, LinearMap.mem_ker, ← sub_eq_zero]
  have heq : t.variation w.direction.1 =
      t.X * w.Y.map snd + w.X.map snd * t.Y - (t.Y * w.X.map snd + w.Y.map snd * t.X) := by
    change (w.X.map snd * t.Y - t.Y * w.X.map snd) +
      (t.X * w.Y.map snd - w.Y.map snd * t.X) = _
    abel
  rw [heq]

/-- Every triple of infinitesimal entries comes from a dual-number triple
over the fixed scalar one, including in size zero. -/
lemma exists_direction (t : MatrixTriple k n) (d : (E × E) × (Fin n → k)) :
    ∃ w : MatrixTriple D n, w.map (fstHom k k k).toRingHom = t ∧ w.direction = d := by
  exact ⟨⟨Matrix.of fun i j ↦ (t.X i j, d.1.1 i j), Matrix.of fun i j ↦ (t.Y i j, d.1.2 i j),
    fun i ↦ (t.v i, d.2 i)⟩, rfl, rfl⟩

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.MatrixTriple
