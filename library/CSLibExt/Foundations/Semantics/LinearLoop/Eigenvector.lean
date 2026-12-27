/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-!
# Eigenvector witnesses for homogeneous linear loops

## References

* [A. Tiwari, *Termination of Linear Programs*
  (§2, Theorems 1–2 and Corollary 2)][tiwari2004termination]
-/

set_option autoImplicit false

namespace HomogeneousLinearLoop

/-- The simultaneous update `x := Ax` satisfies every strict guard inequality at every
iteration, including iteration zero. -/
@[expose] public def RunsForever {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, ∀ i : Fin m, 0 < (B.mulVec ((A.toLin' ^ k) x)) i

/-- Failure of termination from every initial state: some initial state runs forever. -/
@[expose] public def Nonterminating {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ x : Fin n → ℝ, RunsForever A B x

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- A nonvanishing map into the cone gives a fixed direction by normalization on its unit ball.
private theorem fixed_direction (C : ProperCone ℝ E) (g : E → E) (hg : Continuous g)
    (h : ∀ x ∈ C, ‖x‖ ≤ 1 → g x ∈ C ∧ g x ≠ 0) :
    ∃ v ∈ C, ‖v‖ = 1 ∧ g v = ‖g v‖ • v := by
  let K := Metric.closedBall (0 : E) 1 ∩ (C : Set E)
  have hK {x : E} : x ∈ K ↔ ‖x‖ ≤ 1 ∧ x ∈ C := by simp [K, Metric.mem_closedBall]
  have hne {x : E} (hx : x ∈ K) := (h x (hK.mp hx).2 (hK.mp hx).1).2
  have hc : ContinuousOn (fun x => NormedSpace.normalize (g x)) K :=
    (hg.norm.continuousOn.inv₀ fun _ hx => norm_ne_zero_iff.mpr (hne hx)).smul hg.continuousOn
  have hm : Set.MapsTo (fun x => NormedSpace.normalize (g x)) K K := by
    intro x hx
    exact hK.mpr ⟨(NormedSpace.norm_normalize (hne hx)).le,
      C.smul_mem (h x (hK.mp hx).2 (hK.mp hx).1).1 (inv_nonneg.mpr (norm_nonneg _))⟩
  obtain ⟨v, hv, he⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    ((isCompact_closedBall _ _).inter_right C.isClosed) ((convex_closedBall _ _).inter C.convex)
    ⟨0, hK.mpr ⟨by simp, C.zero_mem⟩⟩ hc hm
  exact ⟨v, (hK.mp hv).2, he ▸ NormedSpace.norm_normalize (hne hv),
    by simpa only [he] using (NormedSpace.norm_smul_normalize (g v)).symm⟩

-- Inside the ball the added direction prevents cancellation. On the sphere it vanishes,
-- so a fixed direction there is an eigenvector of the original map.
private theorem eigenvector_in_cone (T : Module.End ℝ E) (C : ProperCone ℝ E)
    (hT : Set.MapsTo T C C) (hker : ∀ x ∈ C, T x = 0 → x = 0)
    {w : E} (hw : w ∈ C) (hn : -w ∉ C) :
    ∃ μ v, 0 < μ ∧ T.HasEigenvector μ v ∧ v ∈ C := by
  let g (x : E) := T x + (1 - ‖x‖) • w
  have hg : Continuous g := T.continuous_of_finiteDimensional.add
    ((continuous_const.sub continuous_norm).smul continuous_const)
  have h {x : E} (hx : x ∈ C) (hx1 : ‖x‖ ≤ 1) : g x ∈ C ∧ g x ≠ 0 := by
    refine ⟨C.add_mem (hT hx) (C.smul_mem hw (sub_nonneg.mpr hx1)), ?_⟩
    rcases hx1.eq_or_lt with he | hl
    · simpa [g, he] using fun hz => (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)) (hker x hx hz)
    · intro hz
      have he : T x = (1 - ‖x‖) • (-w) := by
        rw [smul_neg, eq_neg_iff_add_eq_zero]
        exact hz
      exact hn ((PointedCone.smul_mem_iff C.toPointedCone (sub_pos.mpr hl)).mp (he ▸ hT hx))
  obtain ⟨v, hv, h1, he⟩ := fixed_direction C g hg fun _ => h
  have hgv : g v = T v := by simp [g, h1]
  have hv0 := norm_ne_zero_iff.mp (h1.trans_ne one_ne_zero)
  exact ⟨‖T v‖, v, norm_pos_iff.mpr (fun hz => hv0 (hker v hv hz)),
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa only [hgv] using he), hv0⟩, hv⟩

-- Intersect the stable range with the inverse images of the nonnegative orthant.
private noncomputable def orbitCone {m : ℕ} (T : Module.End ℝ E)
    (G : E →ₗ[ℝ] (Fin m → ℝ)) (d : ℕ) : ProperCone ℝ E :=
  let R := LinearMap.range (T ^ d)
  (⟨PointedCone.ofSubmodule R, R.isClosed_of_finiteDimensional⟩ : ProperCone ℝ E) ⊓
    ⨅ k : ℕ, (ProperCone.positive ℝ (Fin m → ℝ)).comap (G.comp (T ^ k)).toContinuousLinearMap

private theorem mem_orbitCone {m : ℕ} {T : Module.End ℝ E} {G : E →ₗ[ℝ] (Fin m → ℝ)}
    {d : ℕ} {y : E} : y ∈ orbitCone T G d ↔
      y ∈ LinearMap.range (T ^ d) ∧ ∀ k : ℕ, 0 ≤ G ((T ^ k) y) := by
  simp only [orbitCone, ClosedSubmodule.mem_inf, ClosedSubmodule.mem_iInf, ProperCone.mem_comap,
    ProperCone.mem_positive]
  rfl

private theorem eigenvector_of_strict_orbit {m : ℕ} (T : Module.End ℝ E)
    (G : E →ₗ[ℝ] (Fin m → ℝ)) (i₀ : Fin m) {x : E} (hx : ∀ k : ℕ, ∀ i, 0 < G ((T ^ k) x) i) :
    ∃ μ v, 0 < μ ∧ T.HasEigenvector μ v ∧ 0 ≤ G v := by
  obtain ⟨d, _, hd⟩ := T.exists_ker_pow_eq_ker_pow_succ
  let C := orbitCone T G d
  have hT : Set.MapsTo T C C := by
    intro y hy
    obtain ⟨⟨z, rfl⟩, h⟩ := mem_orbitCone.mp hy
    refine mem_orbitCone.mpr ⟨⟨T z, ?_⟩, fun k => ?_⟩
    · exact DFunLike.congr_fun (Commute.self_pow T d).eq.symm z
    · simpa only [pow_succ, mul_apply_eq_comp] using h (k + 1)
  have hker : ∀ y ∈ C, T y = 0 → y = 0 := by
    intro y hy hz
    obtain ⟨z, rfl⟩ := (mem_orbitCone.mp hy).1
    change z ∈ LinearMap.ker (T ^ d)
    rw [hd, pow_succ']
    exact hz
  have hw : (T ^ d) x ∈ C := mem_orbitCone.mpr ⟨⟨x, rfl⟩, fun k i => by
    simpa only [Pi.zero_apply, pow_add, mul_apply_eq_comp] using (hx (k + d) i).le⟩
  have hn : -((T ^ d) x) ∉ C := by
    intro h
    have hi := (mem_orbitCone.mp h).2 0 i₀
    exact (hx d i₀).not_ge (by simpa using hi)
  obtain ⟨μ, v, hμ, hv, hC⟩ := eigenvector_in_cone T C hT hker hw hn
  exact ⟨μ, v, hμ, hv, by simpa using (mem_orbitCone.mp hC).2 0⟩

end

set_option linter.style.longLine false in
/-- For the real homogeneous loop `while (Bx > 0) {x := Ax}`, nontermination yields a
nonzero real eigenvector for a positive eigenvalue whose guard components are nonnegative.
If every such eigenvector has strictly positive guard components, nontermination is
equivalent to an infinite run starting from an eigenvector.

The guard conjunction is nonempty (`0 < m`); with an empty guard, even `A = 0` runs forever
and need not have a positive eigenvalue.

Source: A. Tiwari, "Termination of linear programs", CAV 2004, LNCS 3114, pp. 70–82,
Section 2, Theorems 1–2 and Corollary 2. In Section 2.1 the guard matrix `B` has rational entries;
here `A` and `B` are real matrices. -/
public theorem nonterminating_eigenvector_witness {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) :
    (Nonterminating A B →
      ∃ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ ∧ Module.End.HasEigenvector A.toLin' μ v ∧ (∀ i : Fin m, 0 ≤ (B.mulVec v) i)) ∧
    ((∀ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ → Module.End.HasEigenvector A.toLin' μ v →
          (∀ i : Fin m, 0 ≤ (B.mulVec v) i) → (∀ i : Fin m, 0 < (B.mulVec v) i)) →
      (Nonterminating A B ↔
        ∃ (μ : ℝ) (v : Fin n → ℝ), Module.End.HasEigenvector A.toLin' μ v ∧ RunsForever A B v)) := by
  have witness (h : Nonterminating A B) :=
    Exists.elim h fun _ hx => eigenvector_of_strict_orbit A.toLin' B.toLin' ⟨0, hm⟩ hx
  refine ⟨witness, fun hstrict => ⟨fun h => ?_, fun ⟨_, v, _, hv⟩ => ⟨v, hv⟩⟩⟩
  obtain ⟨μ, v, hμ, hv, hG⟩ := witness h
  refine ⟨μ, v, hv, fun k i => ?_⟩
  rw [hv.pow_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (pow_pos hμ _) (hstrict μ v hμ hv hG i)

end HomogeneousLinearLoop
