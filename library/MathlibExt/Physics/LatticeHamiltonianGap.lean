/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Gapped and gapless families of lattice Hamiltonians

The predicates take the full matrix at each size, so the same definitions apply to
`fun L ↦ squareHamiltonian L h₁ hRow hCol`, `fun L ↦ chainHamiltonian L h₁ h₂` and families
with other interactions. Both predicates concern only sufficiently large sizes, where they
require Hermitian matrices with at least two levels counted with multiplicity. The finite-size
defaults do not enter either condition.

The finite-size quantities `energyLevels`, `groundEnergy` and `spectralGap` are shared with
`Domains.Physics.TranslationInvariantNearestNeighbourHamiltonians`. The ordered list
distinguishes a repeated lowest eigenvalue from a simple one. In contrast, covering an interval
only depends on the set of spectral values, not their multiplicities.

## References

* [T. Cubitt, D. Perez-Garcia and M. M. Wolf, *Undecidability of the spectral gap*
  (§1.1, pp. 4–5) (not read; unverified)][cubitt2022spectralgap].
-/

public noncomputable section

open scoped NNReal

namespace WantedExt.Physics.LatticeHamiltonian

/-- Real parts of characteristic roots sorted increasingly, retaining their multiplicities.
For the Hermitian Hamiltonians below these are precisely the real eigenvalues. -/
@[expose]
def energyLevels {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : List ℝ :=
  (H.charpoly.roots.map Complex.re).sort (· ≤ ·)

/-- The lowest eigenvalue; the default is unused for the permitted nonempty systems. -/
@[expose]
def groundEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : ℝ :=
  (energyLevels H).getD 0 0

/-- Difference of the two lowest eigenvalues, counted with multiplicity.
The defaults are unused when `d ≥ 2` and the size is permitted. -/
@[expose]
def spectralGap {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : ℝ :=
  (energyLevels H).getD 1 0 - groundEnergy H

/-- For a finite Hermitian matrix the entries in its ordered list of levels are precisely
its real spectral values. -/
lemma mem_energyLevels_iff_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {x : ℝ} :
    x ∈ energyLevels A ↔ x ∈ spectrum ℝ A := by
  rw [energyLevels, Multiset.mem_sort, hA.roots_charpoly_eq_eigenvalues,
    Multiset.map_map, hA.spectrum_real_eq_range_eigenvalues]
  simp [Multiset.mem_map, Set.mem_range]

variable {ι : ℕ → Type*} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (H : (L : ℕ) → Matrix (ι L) (ι L) ℂ)

/-- A family has spectral gap at least `γ` if `γ` is positive and, beyond a fixed size,
each matrix is Hermitian with at least two levels counted with multiplicity, its ground
energy occurs exactly once, and the second level exceeds the first by at least `γ`.

Source: [T. Cubitt, D. Perez-Garcia and M. M. Wolf, *Undecidability of the spectral gap*
(§1.1, eq. (4) and Definition 1, p. 5) (not read; unverified)][cubitt2022spectralgap]. -/
def HasSpectralGapAtLeast (γ : ℝ) : Prop :=
  0 < γ ∧ ∃ L₀ : ℕ, ∀ L > L₀,
    (H L).IsHermitian ∧ 2 ≤ (energyLevels (H L)).length ∧
    (energyLevels (H L)).count (groundEnergy (H L)) = 1 ∧ γ ≤ spectralGap (H L)

/-- A family is gapped if some fixed positive `γ` bounds the gap from below at all large
sizes, with a simple ground energy. The matrices at those sizes must be Hermitian with
at least two eigenvalues counted with multiplicity.

Source: [T. Cubitt, D. Perez-Garcia and M. M. Wolf, *Undecidability of the spectral gap*
(§1.1, Definition 1, p. 5) (not read; unverified)][cubitt2022spectralgap]. -/
def IsGapped : Prop :=
  ∃ γ : ℝ, HasSpectralGapAtLeast H γ

/-- A family is gapless if there is a fixed `c > 0` such that for each `ε > 0`, at all
sufficiently large sizes the matrix is Hermitian with at least two levels counted with
multiplicity, and every point in the closed interval from its ground energy to `c` above
it is at distance at most `ε` from some spectral value. No simplicity is required.

Source: [T. Cubitt, D. Perez-Garcia and M. M. Wolf, *Undecidability of the spectral gap*
(§1.1, Definition 2, p. 5) (not read; unverified)][cubitt2022spectralgap]. -/
def IsGapless : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ L₀ : ℕ, ∀ L > L₀,
    (H L).IsHermitian ∧ 2 ≤ (energyLevels (H L)).length ∧
    Metric.IsCover ε (Set.Icc (groundEnergy (H L)) (groundEnergy (H L) + c))
      (spectrum ℝ (H L))

variable {H}

/-- In a gapless family, for any positive `δ`, all sufficiently large systems have a
spectral value strictly above the ground energy and less than `δ` above it. -/
lemma IsGapless.exists_level_between (h : IsGapless H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L > L₀, ∃ μ ∈ spectrum ℝ (H L),
      groundEnergy (H L) < μ ∧ μ < groundEnergy (H L) + δ := by
  obtain ⟨c, hc, hcover⟩ := h
  let r := min c δ / 4
  have hr : 0 < r := div_pos (lt_min hc hδ) (by norm_num)
  obtain ⟨L₀, hL₀⟩ := hcover ⟨r, hr.le⟩ (NNReal.coe_pos.mp hr)
  refine ⟨L₀, fun L hL ↦ ?_⟩
  have hx : groundEnergy (H L) + 2 * r ∈
      Set.Icc (groundEnergy (H L)) (groundEnergy (H L) + c) := by
    constructor
    · linarith
    · dsimp [r]; linarith [min_le_left c δ]
  obtain ⟨μ, hμ, hdist⟩ := (hL₀ L hL).2.2 hx
  have hd : dist (groundEnergy (H L) + 2 * r) μ ≤ r :=
    dist_le_coe.mpr (edist_le_coe.mp hdist)
  rw [Real.dist_eq, abs_le] at hd
  refine ⟨μ, hμ, by linarith, ?_⟩
  have : 4 * r ≤ δ := by dsimp [r]; linarith [min_le_right c δ]
  linarith

/-- A gapped family cannot be gapless. -/
lemma IsGapped.not_isGapless (hg : IsGapped H) : ¬ IsGapless H := by
  intro hl
  obtain ⟨γ, hγ, N, hN⟩ := hg
  obtain ⟨M, hM⟩ := hl.exists_level_between hγ
  let L := max N M + 1
  obtain ⟨hA, hlen, _, hgap⟩ := hN L (by dsimp [L]; omega)
  obtain ⟨μ, hμ, hlow, hhigh⟩ := hM L (by dsimp [L]; omega)
  have hmem := (mem_energyLevels_iff_mem_spectrum hA).mpr hμ
  have hsort : (energyLevels (H L)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  unfold spectralGap at hgap
  unfold groundEnergy at hlow hhigh hgap
  match he : energyLevels (H L) with
  | [] | [_] => simp [he] at hlen
  | a :: b :: t =>
    rw [he, List.pairwise_cons, List.pairwise_cons] at hsort
    simp only [he, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons] at hmem hlow hhigh hgap
    rcases hmem with rfl | rfl | htail
    · exact (lt_irrefl _ hlow)
    · linarith
    · linarith [hsort.2.1 μ htail]

/-- The zero Hamiltonians, even with size-dependent spaces, are neither gapped nor gapless.
The zero-family example is proved here.

Source: [T. Cubitt, D. Perez-Garcia and M. M. Wolf, *Undecidability of the spectral gap*
(§1.1, remark after Definition 2, p. 5) (not read; unverified)][cubitt2022spectralgap]. -/
lemma zero_neither_gapped_nor_gapless (ι : ℕ → Type*) [∀ L, Fintype (ι L)]
    [∀ L, DecidableEq (ι L)] :
    ¬ IsGapped (fun L ↦ (0 : Matrix (ι L) (ι L) ℂ)) ∧
    ¬ IsGapless (fun L ↦ (0 : Matrix (ι L) (ι L) ℂ)) := by
  have hz (L : ℕ) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (0 : Matrix (ι L) (ι L) ℂ)) : μ = 0 := by
    have hA : (0 : Matrix (ι L) (ι L) ℂ).IsHermitian := Matrix.isHermitian_zero
    rw [hA.spectrum_real_eq_range_eigenvalues, hA.eigenvalues_eq_zero_iff.mpr rfl] at hμ
    obtain ⟨i, rfl⟩ := hμ
    rfl
  have hlevel (L k : ℕ) : (energyLevels (0 : Matrix (ι L) (ι L) ℂ)).getD k 0 = 0 := by
    by_cases hk : k < (energyLevels (0 : Matrix (ι L) (ι L) ℂ)).length
    · rw [List.getD_eq_getElem _ _ hk]
      exact hz L ((mem_energyLevels_iff_mem_spectrum Matrix.isHermitian_zero).mp
        (List.getElem_mem hk))
    · exact List.getD_eq_default _ _ (le_of_not_gt hk)
  constructor
  · rintro ⟨γ, hγ, N, hN⟩
    have hgap := (hN (N + 1) (Nat.lt_succ_self N)).2.2.2
    rw [spectralGap, groundEnergy, hlevel, hlevel, sub_self] at hgap
    exact hγ.not_ge hgap
  · intro hl
    obtain ⟨N, hN⟩ := hl.exists_level_between one_pos
    obtain ⟨μ, hμ, hpos, -⟩ := hN (N + 1) (Nat.lt_succ_self N)
    rw [groundEnergy, hlevel, hz _ hμ] at hpos
    exact lt_irrefl _ hpos

end WantedExt.Physics.LatticeHamiltonian
