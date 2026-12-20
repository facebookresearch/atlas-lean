/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Components of the sublevel set of `zⁿ - rⁿ`

For `r > 1` and `n ≥ 1` the closed sublevel set `{z : ‖zⁿ - rⁿ‖ ≤ 1}` is the preimage under
`z ↦ zⁿ` of the closed unit disc around `rⁿ`, which lies in the right half-plane. Its connected
components are the `n` rotated copies of the image of that disc under the principal `n`-th root.

## Main results

* `MathlibExt.Analysis.ErdosProblem1048.Components.rootPiece`: the rotated copies.
* `MathlibExt.Analysis.ErdosProblem1048.Components.rootPiece_decomposition`: the copies cover the
  sublevel set, each is one of its connected components, and distinct ones are disjoint.

## Implementation notes

The principal root `w ↦ w ^ (1 / n)` is continuous on the disc, which lies in the slit plane, so
each copy is compact and connected. On the sublevel set the map `z ↦ z / (zⁿ) ^ (1 / n)` takes
only `n`-th roots of unity as values and is constant on each copy, which separates the copies.
These facts serve the proofs of two cases of Erdős problem 1048, the count of the components and
the decay of their diameters.
-/

@[expose] public section

namespace MathlibExt.Analysis.ErdosProblem1048.Components

/-- **Rotated root pieces of a disc around a power of a real number.** For a real number $r$ and
natural numbers $n$ and $k$, let $D$ be the closed disc of radius $1$ around $r^n$ in
$\mathbb{C}$, let $\omega = e^{2\pi i/n}$, and for $w \in \mathbb{C}$ let $w^{1/n}$ be the
principal $n$-th root, $e^{(\log w)/n}$ with the principal logarithm when $w \ne 0$ and $0$ when
$w = 0$. The $k$-th rotated root piece is the image of $D$ under $w \mapsto \omega^k w^{1/n}$.
For $n = 0$ the quotients $2\pi i/n$ and $1/n$ are read as $0$, so the piece is $\{1\}$.

Source: derived here. -/
noncomputable def rootPiece (r : ℝ) (n k : ℕ) : Set ℂ :=
  (fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I / n) ^ k * w ^ ((n : ℂ)⁻¹)) ''
    Metric.closedBall ((r : ℂ) ^ n) 1

/-- **The components of the sublevel set of zⁿ − rⁿ are rotated root pieces.** Let $r > 1$ be a
real number and $n \ge 1$ a natural number, and let
$S = \{z \in \mathbb{C} : |z^n - r^n| \le 1\}$. For a natural number $k$, let $P_k$ be the image
of the closed disc of radius $1$ around $r^n$ under $w \mapsto \omega^k w^{1/n}$, where
$\omega = e^{2\pi i/n}$ and $w^{1/n}$ is the principal $n$-th root. Then every point of $S$ lies
in $P_k$ for some $k < n$; every $P_k$ is nonempty and contained in $S$; for $k < n$, the
connected component of $S$ containing any point of $P_k$ is $P_k$; and $P_j$ and $P_k$ are
disjoint for distinct $j, k < n$.

Source: derived here. -/
theorem rootPiece_decomposition {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) :
    (∀ z : ℂ, ‖z ^ n - (r : ℂ) ^ n‖ ≤ 1 → ∃ k < n, z ∈ rootPiece r n k) ∧
    (∀ k, (rootPiece r n k).Nonempty ∧
      rootPiece r n k ⊆ {z : ℂ | ‖z ^ n - (r : ℂ) ^ n‖ ≤ 1}) ∧
    (∀ k < n, ∀ z ∈ rootPiece r n k,
      connectedComponentIn {z : ℂ | ‖z ^ n - (r : ℂ) ^ n‖ ≤ 1} z = rootPiece r n k) ∧
    (∀ j < n, ∀ k < n, j ≠ k → Disjoint (rootPiece r n j) (rootPiece r n k)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  set S : Set ℂ := {z : ℂ | ‖z ^ n - (r : ℂ) ^ n‖ ≤ 1} with hS
  set c : ℂ := (r : ℂ) ^ n with hc
  set D : Set ℂ := Metric.closedBall c 1 with hD
  have hc_re : 1 < c.re := by
    rw [hc, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact one_lt_pow₀ hr hn0
  have hmemS : ∀ z, z ∈ S ↔ z ^ n ∈ D := fun z => by
    simp [hS, hD, Metric.mem_closedBall, dist_eq_norm]
  have hD_re : ∀ w ∈ D, 0 < w.re := fun w hw => by
    have h1 : ‖c - w‖ ≤ 1 := by
      rw [norm_sub_rev]
      simpa [hD, Metric.mem_closedBall, dist_eq_norm] using hw
    have h2 := Complex.re_le_norm (c - w)
    rw [Complex.sub_re] at h2
    linarith
  have hD_ne : ∀ w ∈ D, w ≠ 0 := fun w hw h => by
    have h0 := hD_re w hw
    rw [h, Complex.zero_re] at h0
    exact lt_irrefl _ h0
  -- the principal `n`-th root
  let ρ : ℂ → ℂ := fun w => w ^ ((n : ℂ)⁻¹)
  have hρ_pow : ∀ w, ρ w ^ n = w := fun w => Complex.cpow_nat_inv_pow w hn0
  have hρ_cont : ContinuousOn ρ D := fun w hw =>
    (continuousAt_cpow_const
      (Complex.mem_slitPlane_iff.2 (Or.inl (hD_re w hw)))).continuousWithinAt
  have hρ_ne : ∀ w ∈ D, ρ w ≠ 0 := fun w hw h =>
    hD_ne w hw (by rw [← hρ_pow w, h, zero_pow hn0])
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hω_def
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn0
  have hP : rootPiece r n = fun k => (fun w => ω ^ k * ρ w) '' D := rfl
  simp only [hP]
  have hpow_mul : ∀ k w, (ω ^ k * ρ w) ^ n = w := fun k w => by
    rw [mul_pow, ← pow_mul, mul_comm k n, pow_mul, hω.pow_eq_one, one_pow, one_mul, hρ_pow]
  have hP_sub : ∀ k, (fun w => ω ^ k * ρ w) '' D ⊆ S := by
    rintro k _ ⟨w, hw, rfl⟩
    rw [hmemS, hpow_mul]
    exact hw
  -- the phase `z / (zⁿ) ^ (1 / n)` of a point of the `k`-th piece is `ωᵏ`
  have hu_P : ∀ k, ∀ z ∈ (fun w => ω ^ k * ρ w) '' D, z / ρ (z ^ n) = ω ^ k := by
    rintro k _ ⟨w, hw, rfl⟩
    change ω ^ k * ρ w / ρ ((ω ^ k * ρ w) ^ n) = ω ^ k
    rw [hpow_mul]
    exact mul_div_cancel_right₀ _ (hρ_ne w hw)
  have hS_P : ∀ z ∈ S, ∃ k < n, z ∈ (fun w => ω ^ k * ρ w) '' D := by
    intro z hz
    have hzD : z ^ n ∈ D := (hmemS z).1 hz
    have hne := hρ_ne _ hzD
    have hu1 : (z / ρ (z ^ n)) ^ n = 1 := by
      rw [div_pow, hρ_pow]
      exact div_self (hD_ne _ hzD)
    obtain ⟨k, hk, hωk⟩ := hω.eq_pow_of_pow_eq_one hu1
    refine ⟨k, hk, z ^ n, hzD, ?_⟩
    change ω ^ k * ρ (z ^ n) = z
    rw [hωk]
    exact div_mul_cancel₀ z hne
  have hP_conn : ∀ k, IsPreconnected ((fun w => ω ^ k * ρ w) '' D) := fun k =>
    Metric.isPreconnected_closedBall.image _ (continuousOn_const.mul hρ_cont)
  have hP_closed : ∀ k, IsClosed ((fun w => ω ^ k * ρ w) '' D) := fun k =>
    ((isCompact_closedBall c 1).image_of_continuousOn (continuousOn_const.mul hρ_cont)).isClosed
  have hP_disj : ∀ j < n, ∀ k < n, ∀ z, z ∈ (fun w => ω ^ j * ρ w) '' D →
      z ∈ (fun w => ω ^ k * ρ w) '' D → j = k :=
    fun j hj k hk z hzj hzk => hω.pow_inj hj hk ((hu_P j z hzj).symm.trans (hu_P k z hzk))
  have hc_mem : c ∈ D := Metric.mem_closedBall_self zero_le_one
  -- each piece with index below `n` is a connected component
  have hcomp : ∀ k < n, ∀ z ∈ (fun w => ω ^ k * ρ w) '' D,
      connectedComponentIn S z = (fun w => ω ^ k * ρ w) '' D := by
    intro k hk z hz
    let R : Set ℂ := ⋃ j ∈ (Finset.range n).erase k, (fun w => ω ^ j * ρ w) '' D
    have hR_closed : IsClosed R := isClosed_biUnion_finset fun j _ => hP_closed j
    have hnotR : ∀ y ∈ (fun w => ω ^ k * ρ w) '' D, y ∉ R := fun y hyk hyR => by
      obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 hyR
      obtain ⟨hjk, hjn⟩ := Finset.mem_erase.1 hj
      exact hjk (hP_disj j (Finset.mem_range.1 hjn) k hk y hyj hyk)
    apply Set.Subset.antisymm
    · have hsub : connectedComponentIn S z ⊆ (fun w => ω ^ k * ρ w) '' D ∪ R := by
        intro y hy
        obtain ⟨j, hj, hyj⟩ := hS_P y (connectedComponentIn_subset S z hy)
        by_cases hjk : j = k
        · exact Or.inl (hjk ▸ hyj)
        · exact Or.inr (Set.mem_iUnion₂.2
            ⟨j, Finset.mem_erase.2 ⟨hjk, Finset.mem_range.2 hj⟩, hyj⟩)
      have hdisj : connectedComponentIn S z ∩ ((fun w => ω ^ k * ρ w) '' D ∩ R) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun y hy => hnotR y hy.2.1 hy.2.2
      rcases isPreconnected_iff_subset_of_disjoint_closed.1
          (isPreconnected_connectedComponentIn (F := S) (x := z)) _ R (hP_closed k)
          hR_closed hsub hdisj with h | h
      · exact h
      · exact absurd (h (mem_connectedComponentIn (hP_sub k hz))) (hnotR z hz)
    · exact (hP_conn k).subset_connectedComponentIn hz (hP_sub k)
  refine ⟨hS_P, fun k => ⟨⟨ω ^ k * ρ c, c, hc_mem, rfl⟩, hP_sub k⟩, hcomp, ?_⟩
  intro j hj k hk hjk
  exact Set.disjoint_left.2 fun z hzj hzk => hjk (hP_disj j hj k hk z hzj hzk)

end MathlibExt.Analysis.ErdosProblem1048.Components
