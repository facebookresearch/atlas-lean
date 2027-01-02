/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.SectionLines
public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.PencilOpen
public import Mathlib.LinearAlgebra.Trace

@[expose] public noncomputable section

/-!
# The trace obstruction for pencils of generated charts
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module Matrix

universe u

local notation "Πₛ[" t "] " D:arg =>
  Submodule.pi Set.univ (fun _ : Fin t ↦ Subalgebra.toSubmodule D)
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {n : ℕ}
  {X : Charts k K} {M : Matrix (Fin n) (Fin n) K}
  {a b c d e : K}

-- Scalar sections with transition factor `a`.
def Charts.scalars (X : Charts k K) (a : K) : Submodule k K :=
  X.B.toSubmodule ⊓ X.A.toSubmodule.comap (LinearMap.mulLeft k a)

-- Criterion for a scalar to be a section.
theorem Charts.mem_scalars (x : K) : x ∈ X.scalars a ↔ x ∈ X.B ∧ a * x ∈ X.A := Iff.rfl

-- The trace of a map integral on a generating family is integral.
private theorem Tests.trace_mem {D : Subalgebra k K} {P : Submodule k (Fin n → K)}
    (h : Tests D P) (f : (Fin n → K) →ₗ[K] (Fin n → K)) (hf : ∀ x ∈ P, f x ∈ Πₛ[n] D) :
    LinearMap.trace K _ f ∈ D := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n))]
  change (LinearMap.toMatrix' f).trace ∈ D
  rw [Matrix.trace]
  apply D.sum_mem
  intro i _
  rw [diag_apply, LinearMap.toMatrix'_apply]
  apply h ((LinearMap.proj i).comp f) (fun x hx ↦ hf x hx i trivial)
  intro j _
  rw [Pi.single_apply]
  split <;> simp

-- The trace of a map to a scalar twist is a section with the same scalar twist.
private theorem Generated.trace_mem (h : Generated X M) (F : (Fin n → K) →ₗ[K] (Fin n → K))
    (hf : ∀ x ∈ X.sections M, F x ∈ X.sections (a • M)) :
    LinearMap.trace K _ F ∈ X.scalars a := by
  rw [Charts.mem_scalars]
  refine ⟨h.testB.trace_mem F (fun x hx ↦ (hf x hx).1), ?_⟩
  obtain ⟨N, hN, -, -⟩ := h.inverse
  let G := M.mulVecLin * F * N.mulVecLin
  have he : LinearMap.trace K _ G = LinearMap.trace K _ F := by
    rw [show G = M.mulVecLin * F * N.mulVecLin from rfl, LinearMap.trace_mul_comm, ← mul_assoc]
    have hn : N.mulVecLin * M.mulVecLin = 1 := by
      change N.mulVecLin.comp M.mulVecLin = LinearMap.id
      rw [← mulVecLin_mul, hN, mulVecLin_one]
    rw [hn, one_mul]
  rw [← he, ← smul_eq_mul, ← map_smul]
  apply h.testA.trace_mem
  rintro _ ⟨v, hv, rfl⟩
  change a • M.mulVec (F (N.mulVec (M.mulVec v))) ∈ Πₛ[n] X.A
  rw [mulVec_mulVec, hN, one_mulVec, ← Matrix.smul_mulVec]
  exact (hf v hv).2

-- Scalars `a ∈ A` and `b, c, d, e ∈ {x ∈ B | a x ∈ A}` such that every `v ∈ K` with `a v ∈ A` and
-- `a b v ∈ A` lies in `A`, and such that `u + b v = x c d + y c e` with `u, v ∈ {x ∈ B | a x ∈ A}`
-- and `x, y ∈ k` forces `x = y = 0`.
structure ScalarPencil (X : Charts k K) (a b c d e : K) : Prop where
  integral : a ∈ X.A
  sec : b ∈ X.scalars a ∧ c ∈ X.scalars a ∧ d ∈ X.scalars a ∧ e ∈ X.scalars a
  base : ∀ v, a * v ∈ X.A → a * (b * v) ∈ X.A → v ∈ X.A
  independent : ∀ u ∈ X.scalars a, ∀ v ∈ X.scalars a, ∀ x y : k,
    u + b * v = x • (c * d) + y • (c * e) → x = 0 ∧ y = 0

private theorem sections_smul {s : K} (hs : s ∈ X.scalars a) {x : Fin n → K}
    (hx : x ∈ X.sections M) : s • x ∈ X.sections (a • M) := by
  obtain ⟨h1, h2⟩ := (Charts.mem_scalars s).mp hs
  rw [Charts.mem_sections, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  rw [Charts.mem_sections] at hx
  exact ⟨fun i ↦ X.B.mul_mem h1 (hx.1 i), fun i ↦ X.A.mul_mem h2 (hx.2 i)⟩

-- Let `k` have characteristic zero and `n > 0`. If `M` is a generated `n × n` chart matrix whose
-- space of sections is expanding and `a, b, c, d, e` satisfy `ScalarPencil`, then `b, c, d, e` with
-- the spaces of sections for `M` and `a M` satisfy `Pencil`.
theorem Generated.pencil [CharZero k] (g : Generated X M) (hn : 0 < n)
    (h : Expands K (X.sections M)) (p : ScalarPencil X a b c d e) :
    Pencil (X.sections M) (X.sections (a • M)) b c d e := by
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Charts.mem_sections, Matrix.smul_mulVec]
    rw [Charts.mem_sections] at hx
    exact ⟨hx.1, fun j ↦ X.A.mul_mem p.integral (hx.2 j)⟩
  · intro x hx
    obtain ⟨hb, hc, hd, he⟩ := p.sec
    exact ⟨sections_smul hb hx, sections_smul hc hx, sections_smul hd hx, sections_smul he hx⟩
  · intro x hx hy
    rw [Charts.mem_sections, Matrix.smul_mulVec] at hx hy
    rw [Matrix.mulVec_smul] at hy
    rw [Charts.mem_sections]
    exact ⟨hx.1, fun j ↦ p.base _ (hx.2 j) (hy.2 j)⟩
  · intro A B hAB x y he
    have hmap : A + b • B = (x • (c * d) + y • (c * e)) • (LinearMap.id : Module.End K (Fin n →
      K)) := by
      apply LinearMap.ext
      intro v
      have hv : v ∈ Submodule.span K ((X.sections M) : Set (Fin n → K)) := by rw [h.full]; trivial
      exact LinearMap.eqOn_span_iff.mpr (fun z hz ↦ he z hz) hv
    have htr := congrArg (LinearMap.trace K _) hmap
    rw [map_add, map_smul, map_smul, LinearMap.trace_id, finrank_pi, Fintype.card_fin] at htr
    simp only [smul_eq_mul] at htr
    have hxy := p.independent _ (g.trace_mem A (fun v hv ↦ (hAB v hv).1))
      _ (g.trace_mem B (fun v hv ↦ (hAB v hv).2)) (n * x) (n * y) (by
        rw [htr]
        simp only [Algebra.smul_def, map_mul, map_natCast]
        ring)
    exact ⟨(mul_eq_zero.mp hxy.1).resolve_left (Nat.cast_ne_zero.mpr hn.ne'),
      (mul_eq_zero.mp hxy.2).resolve_left (Nat.cast_ne_zero.mpr hn.ne')⟩

end MathlibExt.LinearAlgebra.SectionPencil.Internal
