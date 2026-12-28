/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.AbelianSandpile
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Finite termination of legal sandpile topplings

The weights in the potential solve the Dirichlet problem with right-hand side one and
zero boundary value at the sink. A minimum principle gives their nonnegativity without
requiring the sign of every entry of the inverse.
-/

open Matrix MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

namespace MathlibExt.Dynamics.AbelianSandpileWanted

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (s : V) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)

/-- A legal step topples one unstable non-sink vertex using the sandpile rule. -/
@[expose] public def IsLegalToppling (c d : SandpileConfig s) : Prop :=
  ∃ v, (abelianSandpile G s hconn hcard).1 c v = d

local notation "Δ" => Matrix.map (reducedLaplacian G s) (Int.castRingHom ℝ)

/-- The real potential $\mathbf{1}^\top \Delta_s^{-1} c$ for a configuration `c`,
where the reduced Laplacian at the sink `s` is viewed over the reals. -/
@[expose] public noncomputable def topplingPotential (c : SandpileConfig s) : ℝ :=
  (1 ᵥ* Δ⁻¹) ⬝ᵥ fun v => (c v : ℝ)

include hconn in
private theorem topplingWeights_equation : Δ *ᵥ (1 ᵥ* Δ⁻¹) = 1 := by
  have hpos : 0 < numSpanningTrees G := by
    rw [numSpanningTrees_eq_card_trees]
    obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
    exact Nat.card_pos_iff.mpr ⟨⟨⟨T, hle, hT⟩⟩, inferInstance⟩
  have hdet : IsUnit (Δ).det := by
    change IsUnit ((Int.castRingHom ℝ).mapMatrix (reducedLaplacian G s)).det
    rw [← RingHom.map_det, kirchhoff_matrix_tree_of_root, isUnit_iff_ne_zero]
    simpa using hpos.ne'
  have hsymm : (Δ).IsSymm := by
    rw [reducedLaplacian_eq_lapMatrix_submatrix]
    exact ((G.isSymm_lapMatrix ℤ).submatrix _).map _
  rw [← vecMul_transpose, hsymm.eq, vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]

include hconn in
private theorem topplingWeights_nonneg (v : {v : V // v ≠ s}) : 0 ≤ (1 ᵥ* Δ⁻¹) v := by
  let w := 1 ᵥ* Δ⁻¹
  let x : V → ℝ := fun u => if h : u ≠ s then w ⟨u, h⟩ else 0
  have hx (u : {u : V // u ≠ s}) : x u = w u := by simp [x, u.property]
  have hs : x s = 0 := by simp [x]
  obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image x ⟨s, Finset.mem_univ _⟩
  by_contra! hneg
  have hi : i ≠ s := by
    intro his
    have h := hmin v (Finset.mem_univ _)
    rw [his, hs, hx] at h
    exact hneg.not_ge h
  have hle : (G.lapMatrix ℝ *ᵥ x) i ≤ 0 := by
    rw [SimpleGraph.lapMatrix_mulVec_apply']
    exact Finset.sum_nonpos fun j _ => sub_nonpos.mpr (hmin j (Finset.mem_univ _))
  have heq : (G.lapMatrix ℝ *ᵥ x) i = (Δ *ᵥ w) ⟨i, hi⟩ := by
    rw [mulVec, dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ s, hs, mul_zero, zero_add,
      mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx, reducedLaplacian_eq_lapMatrix_submatrix, Matrix.map_apply, submatrix_apply]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, diagonal_apply, SimpleGraph.adjMatrix_apply]
  rw [heq, show Δ *ᵥ w = 1 from topplingWeights_equation G s hconn, Pi.one_apply] at hle
  exact one_pos.not_ge hle

include hconn in
/-- On a connected graph the toppling potential is nonnegative at every configuration. -/
public theorem topplingPotential_nonneg (c : SandpileConfig s) : 0 ≤ topplingPotential G s c := by
  exact Finset.sum_nonneg fun v _ => mul_nonneg (topplingWeights_nonneg G s hconn v)
    (Nat.cast_nonneg (c v))

/-- A legal toppling decreases the real potential by exactly one. -/
public theorem IsLegalToppling.potential_eq_sub_one {c d : SandpileConfig s}
    (h : IsLegalToppling G s hconn hcard c d) :
    topplingPotential G s d = topplingPotential G s c - 1 := by
  obtain ⟨v, rfl⟩ := h
  have hd : (fun u => ((abelianSandpile G s hconn hcard).1 c v u : ℝ)) =
      (fun u => (c u : ℝ)) - (Δ).row v.1 := by
    funext u
    change (_ : ℝ) = (c u : ℝ) - ((reducedLaplacian G s v.1 u : ℤ) : ℝ)
    exact_mod_cast (abelianSandpile G s hconn hcard).2 c v u
  unfold topplingPotential
  rw [hd, dotProduct_sub, dotProduct_comm _ ((Δ).row v.1), ← mulVec_apply,
    topplingWeights_equation G s hconn, Pi.one_apply]

/-- **Finite termination of legal sandpile topplings.** On a finite connected simple graph with
at least two vertices and sink `s`, consider any sequence of nonnegative configurations `c`.
Every legal prefix has length at most $\lfloor \mathbf{1}^\top \Delta_s^{-1} c(0) \rfloor$.
If each legal prefix ending at an unstable configuration is extended by a legal step, some
legal prefix ends at a stable configuration. Values after that point are immaterial.
The quantitative bound is derived here; the references are for termination with a sink.

Source: [C. J. Klivans, *The Mathematics of Chip-Firing* (Chapter 2, Proposition 2.5.2)
(not read; unverified)][klivans2018chipfiring]; [R. Cori and D. Rossin, *On the sandpile group
of dual graphs* (Lemma 1) (not read; unverified)][cori2000sandpile]. -/
public theorem sandpile_finite_termination (c : ℕ → SandpileConfig s) :
    (∀ k : ℕ, (∀ n < k, IsLegalToppling G s hconn hcard (c n) (c (n + 1))) →
      k ≤ ⌊topplingPotential G s (c 0)⌋₊) ∧
    ((∀ n, (∀ m < n, IsLegalToppling G s hconn hcard (c m) (c (m + 1))) →
      (∃ v, IsUnstable G s (c n) v) → IsLegalToppling G s hconn hcard (c n) (c (n + 1))) →
      ∃ k ≤ ⌊topplingPotential G s (c 0)⌋₊,
        (∀ n < k, IsLegalToppling G s hconn hcard (c n) (c (n + 1))) ∧
        ∀ v, ¬ IsUnstable G s (c k) v) := by
  classical
  let step (n : ℕ) := IsLegalToppling G s hconn hcard (c n) (c (n + 1))
  have bound (k : ℕ) (h : ∀ n < k, step n) : k ≤ ⌊topplingPotential G s (c 0)⌋₊ := by
    have heq : topplingPotential G s (c k) = topplingPotential G s (c 0) - k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [IsLegalToppling.potential_eq_sub_one G s hconn hcard (h k (Nat.lt_succ_self k)),
          ih (fun n hn => h n (Nat.lt_succ_of_lt hn)), Nat.cast_succ, sub_sub]
    exact Nat.le_floor (sub_nonneg.mp (heq ▸ topplingPotential_nonneg G s hconn (c k) :
      0 ≤ topplingPotential G s (c 0) - k))
  refine ⟨bound, fun hmax => ?_⟩
  have hstop : ∃ n, ¬ step n := by
    by_contra! h
    exact (Nat.not_succ_le_self _) (bound (⌊topplingPotential G s (c 0)⌋₊ + 1) (fun n _ => h n))
  have hprefix : ∀ n < Nat.find hstop, step n := fun _ hn => not_not.mp (Nat.find_min hstop hn)
  exact ⟨_, bound _ hprefix, hprefix, fun v hv => Nat.find_spec hstop (hmax _ hprefix ⟨v, hv⟩)⟩

end MathlibExt.Dynamics.AbelianSandpileWanted
