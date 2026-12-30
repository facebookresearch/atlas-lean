/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePencilSections

@[expose] public noncomputable section

/-!
# Pencils with expansion on the fibres
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.LinearAlgebra.SectionPencil.Internal

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsProperCurve f] [SmoothOfRelativeDimension 1 f] (T : PointCharts X)
  [Algebra k X.functionField] (hf : algebraMap k X.functionField = kK f)

-- An integer `m ≥ 0`, a generated `r × r` chart matrix `M` with an expanding space of sections
-- whose glued bundle has degree `d + m r`, an integer `q ≥ 0`, and rational functions
-- `b, c, d₁, d₂` satisfying `ScalarPencil` for `τ ^ q`.
structure Presentation (r : ℕ) (d : ℤ) where
  -- The twist.
  m : ℕ
  -- The transition of the underlying rank `r` bundle.
  M : Matrix (Fin r) (Fin r) X.functionField
  -- The auxiliary line has degree `q`.
  q : ℕ
  -- Second member of the initial pencil.
  b : X.functionField
  -- Shift coefficient.
  c : X.functionField
  -- Diagonal coefficient.
  d₁ : X.functionField
  -- Mixed coefficient.
  d₂ : X.functionField
  gen : Generated (T.rings f hf) M
  expands : Expands X.functionField ((T.rings f hf).sections M)
  deg : bundleDegree f _ r (T.transition_of_generated f hf gen).bundle = d + m * r
  scalar : ScalarPencil (T.rings f hf) (T.τ ^ q) b c d₁ d₂

-- On a smooth proper integral curve of genus at least three over an algebraically closed field,
-- such presentations exist for every rank `r > 0` and every degree `d` coprime to `r`.
theorem nonempty_presentation (hg : 3 ≤ genus f) (r : ℕ) (hr : 0 < r) (d : ℤ)
    (hc : r.gcd d.natAbs = 1) : Nonempty (T.Presentation f hf r d) := by
  have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
  let s := (d % r).toNat
  have hs : (s : ℤ) = d % r := Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
  have hsr : s ≤ r := by
    have := Int.emod_lt_of_pos d hr'
    omega
  have hc' : r.gcd s = 1 := by
    rw [← Int.gcd_natCast_natCast, hs, Int.gcd_comm, Int.gcd_emod, Int.gcd_comm]
    exact hc
  obtain ⟨m, hm, M, hM, hg'⟩ := T.exists_expanding f hf hg hsr hc' (d / r).toNat
  obtain ⟨q, b, c, d₁, d₂, hsc⟩ := T.exists_scalarPencil f hf hg
  let a := (m - d / (r : ℤ)).toNat
  have ha : (a : ℤ) = m - d / (r : ℤ) := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨a, M, q, b, c, d₁, d₂, hM.toGenerated, hM.expands, ?_, hsc⟩⟩
  rw [T.degree_of_generated f hf hM.toGenerated, hM.dim, ha]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add,
    Nat.cast_one, hs, Int.emod_def]
  ring

namespace Presentation

variable {f T hf} {r n : ℕ} {d : ℤ} (P : T.Presentation f hf r d)

omit [SmoothOfRelativeDimension 1 f]

omit [IsAlgClosed k] in
-- The inverse gluing matrix of the presentation is invertible on the overlap.
theorem transition : T.Transition P.M := T.transition_of_generated f hf P.gen

-- Dimension of the initial space of sections.
theorem dim : (Module.finrank k ((T.rings f hf).sections P.M) : ℤ) =
    d + ((P.m : ℤ) + 1 - genus f) * r := by
  have he := T.degree_of_generated f hf P.gen P.transition.bundle
  rw [P.deg] at he
  linarith

-- Let `k` have characteristic zero, `r > 0`, `n > 1` and `ζ` a primitive `n`-th root of unity.
-- There is a nonzero polynomial `p` in two variables such that, whenever `p(u, z) ≠ 0`, every
-- `k`-space `W` of `n`-tuples of pairs of sections for `τ ^ q M` that is killed by the pencil at
-- `(u, z)` and whose `K`-span has dimension `s` with `0 < s < n r` satisfies `r · dim_k W < h · s`,
-- where `h` is the dimension of the space of sections for `M`.
theorem open_expansion [CharZero k] (hr : 0 < r) (hn : 1 < n) {ζ : k}
    (hζ : IsPrimitiveRoot ζ n) :
    ∃ p : MvPolynomial (Fin 2) k, p ≠ 0 ∧ ∀ u z : k, MvPolynomial.eval ![u, z] p ≠ 0 →
      ∀ W : Submodule k (Fin n → (Fin r → X.functionField) × (Fin r → X.functionField)),
      (∀ v ∈ W, ∀ i, (v i).1 ∈ (T.rings f hf).sections (T.τ ^ P.q • P.M) ∧
        (v i).2 ∈ (T.rings f hf).sections (T.τ ^ P.q • P.M)) →
      (∀ v ∈ W, pencilMap ζ u z P.b P.c P.d₁ P.d₂ v = 0) →
      0 < Set.finrank X.functionField (SetLike.coe (W)) →
      Set.finrank X.functionField (SetLike.coe (W)) < n * r →
      r * Module.finrank k W < Module.finrank k ((T.rings f hf).sections P.M) *
        Set.finrank X.functionField (SetLike.coe (W)) := by
  have h₁ := finite_sectionEquiv f hf P.transition.bundle
  have ht : T.Transition (T.τ ^ P.q • P.M) := by
    have h := P.transition.pow (P.q : ℤ)
    rwa [zpow_natCast] at h
  have h₂ := finite_sectionEquiv f hf ht.bundle
  have H := exists_pencil_open (P.gen.pencil hr P.expands P.scalar) hn hζ
  simpa only [Module.finrank_pi, Fintype.card_fin] using H

end Presentation

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts
