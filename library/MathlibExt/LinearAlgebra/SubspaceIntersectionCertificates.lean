/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Dimension
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Small subfamilies defining an intersection of subspaces

Intersecting with a new subspace need only be done when the candidate intersection shrinks.
For linear constraints one can count these steps in the quotient by the final intersection,
without any bound on the dimension of the ambient space. For affine constraints, the last step
from a point to the empty set can cost one additional constraint.
-/

public section

open Module

namespace SubspaceIntersectionCertificates

private theorem compress_from {α ι : Type*} [CompleteLattice α] (A : ι → α)
    (h : α → ℕ) (hh : StrictMono h) (s : α) (hs : iInf A ≤ s) :
    ∃ t : Finset ι, s ⊓ t.inf A = iInf A ∧ t.card + h (iInf A) ≤ h s := by
  classical
  by_cases he : s = iInf A
  · exact ⟨∅, by simp [he], by simp [he]⟩
  have hx : ∃ i, ¬ s ≤ A i := by
    by_contra! hall; exact he (le_antisymm (le_iInf hall) hs)
  obtain ⟨i, hi⟩ := hx
  have hd : s ⊓ A i < s := inf_lt_left.mpr hi
  obtain ⟨t, ht, hc⟩ := compress_from A h hh (s ⊓ A i) (le_inf hs (iInf_le A i))
  refine ⟨insert i t, by simpa [Finset.inf_insert, inf_assoc] using ht, ?_⟩
  have := hh hd; have := Finset.card_insert_le i t; omega
termination_by h s
decreasing_by exact hh hd

private theorem compress {α ι : Type*} [CompleteLattice α] (A : ι → α)
    (h : α → ℕ) (hh : StrictMono h) :
    ∃ t : Finset ι, t.inf A = iInf A ∧ t.card + h (iInf A) ≤ h ⊤ := by
  simpa using compress_from A h hh ⊤ le_top

/-- **A finite-codimensional intersection is determined by at most its codimension many members.**
Let $(V_i)$ be any family of linear subspaces of a vector space $V$ over a division ring.
If $W=\bigcap_i V_i$ has finite codimension $c$, then $W$ is the intersection of a subfamily
of at most $c$ members. The ambient space need not be finite dimensional.

Source: proved here. -/
theorem linear_certificate {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (A : ι → Submodule K V) [FiniteDimensional K (V ⧸ iInf A)] :
    ∃ t : Finset ι, t.inf A = iInf A ∧ t.card ≤ finrank K (V ⧸ iInf A) := by
  let W := iInf A
  let B (i : ι) := (A i).map W.mkQ
  have hB (i : ι) : (B i).comap W.mkQ = A i := by
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (iInf_le A i)]
  obtain ⟨t, he, hc⟩ := compress B (fun S => finrank K S)
    (fun _ _ h => Submodule.finrank_lt_finrank_of_lt h)
  refine ⟨t, ?_, ?_⟩
  · have h := congrArg (Submodule.comap W.mkQ) he
    simp only [Finset.inf_eq_iInf, Submodule.comap_iInf, hB] at h ⊢; exact h
  · rw [finrank_top] at hc
    exact (Nat.le_add_right _ _).trans hc

private def steps : WithBot ℕ → ℕ := WithBot.recBotCoe 0 Nat.succ

private theorem steps_strict : StrictMono steps := by
  intro a b h
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp_all [steps]

/-- **Small certificates for arbitrary families of affine constraints.**
Let $(A_i)$ be affine subspaces of a $d$-dimensional affine space over a division ring.
If their intersection is empty, some $d+1$ or fewer members already have empty intersection.
If the intersection is nonempty and has dimension $k$, some $d-k$ or fewer members have
exactly that intersection.

Source: proved here. -/
theorem affine_certificate {K V P ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddTorsor V P] (A : ι → AffineSubspace K P) :
    ∃ t : Finset ι, t.inf A = iInf A ∧
      (iInf A = ⊥ → t.card ≤ finrank K V + 1) ∧
      (iInf A ≠ ⊥ → t.card + finrank K (iInf A).direction ≤ finrank K V) := by
  obtain ⟨t, he, hc⟩ := compress A (fun S => steps S.finDim)
    (fun _ _ h => steps_strict (AffineSubspace.finDim_strictMono h))
  have htop : (⊤ : AffineSubspace K P) ≠ ⊥ :=
    (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨Classical.arbitrary P, AffineSubspace.mem_top ..⟩
  rw [AffineSubspace.finDim_eq_finrank htop, AffineSubspace.direction_top, finrank_top] at hc
  refine ⟨t, he, fun h => ?_, fun h => ?_⟩
  · rw [h, AffineSubspace.finDim_bot] at hc
    exact hc.trans' (Nat.le_add_right _ _)
  · rw [AffineSubspace.finDim_eq_finrank h] at hc
    change t.card + (finrank K (iInf A).direction + 1) ≤ finrank K V + 1 at hc
    omega

/-- **The affine inconsistency bound is sharp in every dimension.**
For every natural number $d$ and every division ring $K$, there are $d+1$ affine subspaces of
$K^d$ whose common intersection is empty, although deleting any one of them leaves a nonempty
intersection.

Source: proved here. -/
theorem sharp_inconsistency (K : Type*) [DivisionRing K] (d : ℕ) :
    ∃ A : Option (Fin d) → AffineSubspace K (Fin d → K), iInf A = ⊥ ∧
      ∀ j, ∃ x, ∀ i, i ≠ j → x ∈ A i := by
  classical
  let coord (i : Fin d) : (Fin d → K) →ₗ[K] K := LinearMap.proj i
  let total := ∑ i, coord i
  let A : Option (Fin d) → AffineSubspace K (Fin d → K)
    | none => ({1} : AffineSubspace K K).comap total.toAffineMap
    | some i => ({0} : AffineSubspace K K).comap (coord i).toAffineMap
  have hall (x : Fin d → K) : x ∈ A none ↔ ∑ i, x i = 1 := by
    simp [A, total, coord, AffineSubspace.mem_comap, AffineSubspace.mem_singleton_iff,
      LinearMap.sum_apply]
  have hz (x : Fin d → K) (i : Fin d) : x ∈ A (some i) ↔ x i = 0 :=
    (AffineSubspace.mem_singleton_iff (k := K) (x i) 0)
  refine ⟨A, ?_, ?_⟩
  · by_contra h
    obtain ⟨x, hx⟩ := (AffineSubspace.nonempty_iff_ne_bot _).mpr h
    have H := (AffineSubspace.mem_iInf_iff A x).mp hx
    have he := (hall x).mp (H none)
    simp [fun i => (hz x i).mp (H (some i))] at he
  · intro j; cases j with
    | none =>
      refine ⟨0, fun i hi => ?_⟩
      cases i with
      | none => exact (hi rfl).elim
      | some i => exact (hz _ i).mpr rfl
    | some j =>
      let x : Fin d → K := fun i => if i = j then 1 else 0
      refine ⟨x, fun i hi => ?_⟩
      cases i with
      | none => exact (hall x).mpr (by simp [x])
      | some i => exact (hz x i).mpr (ite_eq_right (fun he => hi (congrArg some he)))

end SubspaceIntersectionCertificates
