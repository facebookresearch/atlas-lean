/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.FiniteSquareWell.Basic
import PhyslibExt.QuantumMechanics.FiniteSquareWell.Energy
import PhyslibExt.QuantumMechanics.FiniteSquareWell.Phase
import PhyslibExt.QuantumMechanics.FiniteSquareWell.Spectrum
import Mathlib.Tactic.Linarith

/-!
# Bound states of the finite square well

## i. Overview

The decaying exterior wave gives a Robin condition at each interface. Inside the well
the two parity branches are exactly the successive half-periods of one strictly increasing
phase equation. Enumerating the admissible roots gives the spectrum and the deep-well limit.
-/

open Set Filter Topology MeasureTheory Real FiniteSquareWell

namespace WantedExt.Physics

/-- Convert the phase selected by index `i` at depth `V` to its energy coordinate. -/
private noncomputable def levelEnergy (m ħ a V : ℝ) (i : ℕ) : ℝ :=
  energyAtPhase m ħ a V (levelPhase i (finiteSquareWellDepthPhase m ħ a V))

private theorem one_level {m ħ a V : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a) (hV : 0 < V)
    (i : ℕ) (hi : i < Nat.ceil (2 * finiteSquareWellDepthPhase m ħ a V / π)) :
    let q := finiteSquareWellDepthPhase m ħ a V
    let E := levelEnergy m ħ a V i
    E ∈ finiteSquareWellEnergies m ħ a V ∧ finiteSquareWellPhase m ħ a V E = levelPhase i q ∧
      (i % 2 = 0 → ∃ u : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V E u ∧ Function.Even u) ∧
      (i % 2 = 1 → ∃ u : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V E u ∧ Function.Odd u) := by
  intro q E
  have hq : 0 < q := by dsimp [q, finiteSquareWellDepthPhase]; positivity
  have hi' := (levelPhase_characterization i hq hi).1
  have hz : levelPhase i q ∈ Ioo 0 q :=
    ⟨lt_of_le_of_lt (by positivity) hi'.1, (levelPhase_lt_depth_iff i hq).mpr hi⟩
  obtain ⟨hband, hphase⟩ := phase_energyAtPhase hm hh ha hV hz
  have hspec := band_spectrum hm hh ha hV hband
  dsimp only at hspec
  rw [hphase] at hspec
  obtain ⟨he, ho⟩ := matching_iff_phase hz
  have hcases := (phase_is_level_iff hz).mpr ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨hie, hio⟩ := levelPhase_parity i hq
  exact ⟨hspec.1.mpr (hcases.imp he.mpr ho.mpr), hphase,
    fun h => hspec.2.2.1.mpr (he.mpr (hie h)), fun h => hspec.2.2.2.mpr (ho.mpr (hio h))⟩

private theorem level_limit {m ħ a : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a) (i : ℕ) :
    let E := fun d => levelEnergy m ħ a d i
    let u := ((i : ℝ) + 1) * π / 2
    Tendsto (fun d => finiteSquareWellPhase m ħ a d (E d)) atTop (𝓝 u) ∧
      Tendsto (fun d => E d + d) atTop (𝓝 (ħ ^ 2 * u ^ 2 / (2 * m * a ^ 2))) := by
  intro E u
  let q := finiteSquareWellDepthPhase m ħ a
  have hq := depthPhase_atTop hm hh ha
  have hl : Tendsto (fun d => levelPhase i (q d)) atTop (𝓝 u) := (tendsto_levelPhase i).comp hq
  constructor
  · apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hq.eventually_gt_atTop ((i : ℝ) * π / 2)]
      with d hd hdq
    have hi : i < Nat.ceil (2 * q d / π) := by
      rw [Nat.lt_ceil, lt_div_iff₀ pi_pos]; linarith
    exact (one_level hm hh ha hd i hi).2.1.symm
  · have hs := (hl.pow 2).const_mul (ħ ^ 2 / (2 * m * a ^ 2))
    convert hs using 1
    · funext d; dsimp [levelEnergy, E, energyAtPhase, q]; ring
    · congr 1; ring

/-- For positive mass `m`, reduced Planck constant `ħ`, half-width `a`, and depth `V₀`, the
finite square well has finitely many bound-state energies in `(-V₀, 0)`. At each energy its
square-integrable solutions form the complex scalar multiples of a nonzero real, even or odd
function. The even and odd energies satisfy the respective trigonometric matching conditions,
with their poles excluded. There are `⌈2 z₀ / π⌉` energies, in successive open intervals of width
`π / 2` in `z`, with alternating parity starting even. The ground state is even, and a second
state exists exactly when `z₀ > π / 2`.

The bound-state predicate requires global continuous differentiability and differentiability of
the first derivative away from both interfaces; the Schrödinger equation is imposed only there.
For each fixed level, with `m`, `ħ`, and `a` fixed and depth tending to infinity, a depth-dependent
selection of that level has `z` tending to its upper interval endpoint and its energy above the
well bottom tending to the corresponding infinite-well energy. Level indices are zero-based.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III,
New Millennium Edition, Sections 16-5–16-6,
https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S6;
D. Tong, *Lectures on Quantum Mechanics*, Section 2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/. -/
public theorem finite_square_well_bound_states {m ħ a V₀ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a) (hV₀ : 0 < V₀) :
    let S := finiteSquareWellEnergies m ħ a V₀
    let z₀ := finiteSquareWellDepthPhase m ħ a V₀
    let z := finiteSquareWellPhase m ħ a V₀
    let N := Nat.ceil (2 * z₀ / Real.pi)
    (∀ E ∈ S, E ∈ Ioo (-V₀) 0 ∧ z E ∈ Ioo 0 z₀) ∧
    (∀ E ∈ S, ∃ φ : ℝ → ℝ,
      IsFiniteSquareWellBoundState m ħ a V₀ E (fun x => (φ x : ℂ)) ∧
      (Function.Even φ ∨ Function.Odd φ) ∧
      ∀ ψ : ℝ → ℂ, IsFiniteSquareWellSolution m ħ a V₀ E ψ ↔
        ∃ c : ℂ, ψ = c • (fun x => (φ x : ℂ))) ∧
    (∀ E ∈ Ioo (-V₀) 0,
      ((∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Even ψ) ↔
        Real.cos (z E) ≠ 0 ∧ z E * Real.tan (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2)) ∧
      ((∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Odd ψ) ↔
        Real.sin (z E) ≠ 0 ∧ -(z E) * Real.cot (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2))) ∧
    (S.Finite ∧ S.ncard = N ∧ 1 ≤ N) ∧
    (∃ energies : Fin N → ℝ, StrictMono energies ∧ range energies = S ∧
      ∀ i : Fin N,
        z (energies i) ∈ Ioo ((i.val : ℝ) * Real.pi / 2)
          (((i.val : ℝ) + 1) * Real.pi / 2) ∧
        (i.val % 2 = 0 → ∃ ψ : ℝ → ℂ,
          IsFiniteSquareWellBoundState m ħ a V₀ (energies i) ψ ∧ Function.Even ψ) ∧
        (i.val % 2 = 1 → ∃ ψ : ℝ → ℂ,
          IsFiniteSquareWellBoundState m ħ a V₀ (energies i) ψ ∧ Function.Odd ψ)) ∧
    (∃ E ∈ S, (∀ E' ∈ S, E ≤ E') ∧ ∃ ψ : ℝ → ℂ,
      IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Even ψ) ∧
    ((∃ E₁ ∈ S, ∃ E₂ ∈ S, E₁ < E₂) ↔ Real.pi / 2 < z₀) ∧
    (∀ E ∈ S, E + V₀ = ħ ^ 2 * z E ^ 2 / (2 * m * a ^ 2)) ∧
    (∀ i : ℕ, ∃ energy : ℝ → ℝ,
      (∀ depth : ℝ, 0 < depth →
        i < Nat.ceil (2 * finiteSquareWellDepthPhase m ħ a depth / Real.pi) →
        energy depth ∈ finiteSquareWellEnergies m ħ a depth ∧
        finiteSquareWellPhase m ħ a depth (energy depth) ∈
          Ioo ((i : ℝ) * Real.pi / 2) (((i : ℝ) + 1) * Real.pi / 2) ∧
        energy depth + depth =
          ħ ^ 2 * finiteSquareWellPhase m ħ a depth (energy depth) ^ 2 / (2 * m * a ^ 2)) ∧
      Tendsto (fun depth => finiteSquareWellPhase m ħ a depth (energy depth)) atTop
        (𝓝 (((i : ℝ) + 1) * Real.pi / 2)) ∧
      Tendsto (fun depth => energy depth + depth) atTop
        (𝓝 (ħ ^ 2 * (((i : ℝ) + 1) * Real.pi / 2) ^ 2 / (2 * m * a ^ 2)))) := by
  intro S q z N
  have hq : 0 < q := by dsimp [q, finiteSquareWellDepthPhase]; positivity
  let e : Fin N → ℝ := fun i => levelEnergy m ħ a V₀ i
  have info (i : Fin N) := one_level hm hħ ha hV₀ i.val i.isLt
  have interval (i : Fin N) := (levelPhase_characterization i.val hq i.isLt).1
  have pos (i : Fin N) : 0 < levelPhase i.val q := lt_of_le_of_lt (by positivity) (interval i).1
  have mono : StrictMono e := by
    intro i j hij
    apply energyAtPhase_strictMonoOn V₀ hm hħ ha (pos i).le (pos j).le
    exact strictMono_levelPhase hq hij
  have hrange : range e = S := by
    apply Subset.antisymm
    · rintro _ ⟨i, rfl⟩; exact (info i).1
    · intro E hE
      have hband := energy_mem_band hm hħ ha hE
      have hz := phase_mem_of_energy hm hħ ha hV₀ hband
      have hmodes := (band_spectrum hm hħ ha hV₀ hband).1.mp hE
      obtain ⟨heven, hodd⟩ := matching_iff_phase hz
      obtain ⟨i, hi⟩ := (phase_is_level_iff hz).mp (hmodes.imp heven.mp hodd.mp)
      refine ⟨i, ?_⟩
      change energyAtPhase m ħ a V₀ (levelPhase _ _) = E
      rw [← hi]
      exact energyAtPhase_phase hm hħ ha (by linarith [hband.1])
  have hfin : S.Finite := hrange ▸ finite_range e
  have hcard : S.ncard = N := by rw [← hrange, ncard_range_of_injective mono.injective]; simp
  have hN : 0 < N := Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) hq) pi_pos)
  have energy_id (d E : ℝ) (hE : E ∈ finiteSquareWellEnergies m ħ a d) :
      E + d = ħ ^ 2 * finiteSquareWellPhase m ħ a d E ^ 2 / (2 * m * a ^ 2) := by
    have hband := (energy_mem_band hm hħ ha hE).1
    have h := energyAtPhase_phase hm hħ ha (show 0 ≤ E + d by linarith)
    unfold energyAtPhase at h
    linear_combination -h
  refine ⟨fun E hE => ⟨energy_mem_band hm hħ ha hE,
    phase_mem_of_energy hm hħ ha hV₀ (energy_mem_band hm hħ ha hE)⟩,
    fun E hE => (band_spectrum hm hħ ha hV₀ (energy_mem_band hm hħ ha hE)).2.1 hE,
    fun E hE => (band_spectrum hm hħ ha hV₀ hE).2.2, ⟨hfin, hcard, hN⟩,
    ⟨e, mono, hrange, ?_⟩, ?_, ?_, energy_id V₀, ?_⟩
  · intro i
    refine ⟨?_, (info i).2.2⟩
    have hphase : z (e i) = levelPhase i q := (info i).2.1
    rw [hphase]; exact interval i
  · let j : Fin N := ⟨0, hN⟩
    refine ⟨e j, (info j).1, ?_, (info j).2.2.1 rfl⟩
    intro E hE
    obtain ⟨i, rfl⟩ := hrange.symm ▸ hE
    exact mono.monotone (show j ≤ i from Nat.zero_le _)
  · have hn₂ : 1 < S.ncard ↔ π / 2 < q := by
      rw [hcard, Nat.lt_ceil, lt_div_iff₀ pi_pos]; norm_num; constructor <;> intro h <;> linarith
    rw [← hn₂, Set.one_lt_ncard hfin]
    constructor
    · rintro ⟨x, hx, y, hy, h⟩; exact ⟨x, hx, y, hy, h.ne⟩
    · rintro ⟨x, hx, y, hy, h⟩
      rcases h.lt_or_gt with h | h
      · exact ⟨x, hx, y, hy, h⟩
      · exact ⟨y, hy, x, hx, h⟩
  · intro i
    refine ⟨fun d => levelEnergy m ħ a d i, ?_, level_limit hm hħ ha i⟩
    intro d hd hi
    obtain ⟨hE, hz, _⟩ := one_level hm hħ ha hd i hi
    have hqd : 0 < finiteSquareWellDepthPhase m ħ a d := by
      unfold finiteSquareWellDepthPhase
      positivity
    exact ⟨hE, hz ▸ (levelPhase_characterization i hqd hi).1, energy_id d _ hE⟩

end WantedExt.Physics
