/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.EpistasisElimination
public import Domains.Biology.Dynamics.EpistasisTwoTerminal
public import Domains.Biology.Dynamics.EpistasisLimit

/-!
# Propagation of epistasis through nested metabolic modules

The proof of `epistasis_propagation`: quasi-steady elimination of nested modules, the
linear-fractional dependence of the outer effective rate on the inner one, and the limit of the
output epistasis for small mutation effects.
-/

@[expose] public section

namespace WantedExt.Biology.EpistasisPropagationWanted

open Finset Matrix Filter Topology

/-- **Propagation of epistasis through nested metabolic modules.** A finite network of
first-order reversible reactions is parameterized by positive equilibrium concentrations `w`:
`k i j * w i = k j i * w j`. Mutations change rates while keeping these equilibrium ratios
fixed. `I` and `J` are the inner and outer internal metabolites, with distinct ports `(a,b)`
and `(p,q)`. Nonsingular internal matrices specify the domain of quasi-steady elimination;
positive effective rates specify the domain of relative effects and flux control.

Elimination preserves exterior concentration dynamics, and the inner effective rate depends
only on its own reactions. The outer effective rate factors through the inner rate as `g y`.
The control coefficients obey `0 ≤ C ≤ 1` and `-2 C (1-C) ≤ H ≤ 0`. For `0 < C < 1` the
fixed point `-H / (2 C (1-C))` lies in `[0,1]`. At `C = 1` the map is the identity; at
`C = 0` both derivatives vanish and normalized propagation is not asserted.

For nonzero small individual mutation effects, the output epistasis tends to the affine map
`ε/C + H/(2 C²)`. Negative epistasis stays negative with at least the same magnitude;
epistasis above one stays above one with at least the same magnitude. Thus only the open
weak-positive regime can change among the three open regimes. These are statements about
limiting epistasis, not inequalities for arbitrary finite mutations.

Source: S. Kryazhimskiy, "Emergence and propagation of epistasis in metabolic networks", eLife 10
(2021), e60200, equations (1)–(8) and Theorem 1. The source states equation (6) and Theorem 1 for
modules in the sense of its Definition 1 (two I/O metabolites, every internal metabolite on a simple
path between them within the module) in a network obeying Haldane's relations, with `0 ≤ C ≤ 1` and
`0 ≤ -H / (2 C (1-C)) ≤ 1`. The source does not prove the statement for two-port sets without that
path condition, nor the clauses at `C = 0` and `C = 1`. https://doi.org/10.7554/eLife.60200 -/
theorem epistasis_propagation {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (w : V → ℝ) (I J : Finset V) (a b p q : V)
    (hk : ∀ i j, 0 ≤ k i j) (hdiag : ∀ i, k i i = 0)
    (hw : ∀ i, 0 < w i) (hbalance : ∀ i j, k i j * w i = k j i * w j)
    (hμ : IsTwoPortModule k I a b) (hν : IsTwoPortModule k J p q)
    (hnested : I ⊆ J) (ha : a ∈ insert p (insert q J))
    (hb : b ∈ insert p (insert q J))
    (hI : (internalMatrix k I).det ≠ 0) (hJ : (internalMatrix k J).det ≠ 0)
    (hy : 0 < reducedRate k I a b) (hY : 0 < reducedRate k J p q) :
    let y := reducedRate k I a b
    let g := fun z => reducedRate (replaceModule k w I a b z) (J \ I) p q
    let C := firstControl g y
    let H := secondControl g y
    (∀ K : Finset V, K = I ∨ K = J → ∀ s : V → ℝ,
      (∀ i ∈ K, (generator k).mulVec (quasiSteady k K s) i = 0) ∧
      (∀ i ∉ K, (generator k).mulVec (quasiSteady k K s) i =
        (generator (reducedRate k K)).mulVec s i)) ∧
    (∀ k' : V → V → ℝ, IsTwoPortModule k' I a b →
      (∀ i ∈ insert a (insert b I), ∀ j ∈ insert a (insert b I), k' i j = k i j) →
      reducedRate k' I a b = y) ∧
    g y = reducedRate k J p q ∧
    (∀ k' : V → V → ℝ,
      (∀ i j, 0 ≤ k' i j) → (∀ i, k' i i = 0) →
      (∀ i j, k' i j * w i = k' j i * w j) →
      (∀ i j, ¬ (i ∈ insert a (insert b I) ∧ j ∈ insert a (insert b I)) →
        k' i j = k i j) →
      (internalMatrix k' I).det ≠ 0 → 0 < reducedRate k' I a b →
      reducedRate k' J p q = g (reducedRate k' I a b)) ∧
    (∀ z : ℝ, 0 < z →
      (internalMatrix (replaceModule k w I a b z) (J \ I)).det ≠ 0) ∧
    ContDiffAt ℝ 2 g y ∧
    DifferentiableAt ℝ
      (fun e : Bool → ℝ =>
        MathlibExt.Biology.Dynamics.SystemsBiology.steadyFlux
          (fun (r : Bool) (s : Unit → ℝ) => if r then s () else 1)
          (fun e (_ : Unit) => g (e false)) e true)
      (fun r => if r then 1 else y) ∧
    C = deriv g y * y / g y ∧
    (0 ≤ C ∧ C ≤ 1) ∧
    (-2 * C * (1 - C) ≤ H ∧ H ≤ 0) ∧
    (C = 0 → deriv g y = 0 ∧ deriv (deriv g) y = 0) ∧
    (C = 1 → ∀ ε : ℝ, affinePropagation C H ε = ε) ∧
    (0 < C ∧ C < 1 →
      let εbar := -H / (2 * C * (1 - C))
      (0 ≤ εbar ∧ εbar ≤ 1) ∧ affinePropagation C H εbar = εbar) ∧
    (0 < C → ∀ ε : ℝ,
      (∀ᶠ d : ℝ × ℝ in 𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0),
        relativeEffect g y d.1 ≠ 0 ∧ relativeEffect g y d.2 ≠ 0) ∧
      (∀ E : (ℝ × ℝ) → ℝ,
        Tendsto E (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝 ε) →
        Tendsto (fun d => outputEpistasis g y (E d) d - affinePropagation C H (E d))
          (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝 0) ∧
        Tendsto (fun d => outputEpistasis g y (E d) d)
          (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0))
          (𝓝 (affinePropagation C H ε))) ∧
      (ε < 0 → affinePropagation C H ε ≤ ε ∧ affinePropagation C H ε < 0) ∧
      (1 < ε → ε ≤ affinePropagation C H ε ∧ 1 < affinePropagation C H ε) ∧
      ((ε < 0 ∧ ¬ affinePropagation C H ε < 0) ∨
        (1 < ε ∧ ¬ 1 < affinePropagation C H ε) ∨
        (0 < ε ∧ ε < 1 ∧
          (affinePropagation C H ε ≤ 0 ∨ 1 ≤ affinePropagation C H ε)) →
        0 < ε ∧ ε < 1))
 := by
  intro y g C H
  -- the reduced network of the inner module and its properties
  have hab : a ≠ b := hμ.1
  have haI : a ∉ I := hμ.2.1
  have hbI : b ∉ I := hμ.2.2.1
  have hqJ : q ∉ J := hν.2.2.1
  have hr_nonneg : ∀ i j, 0 ≤ reducedRate k I i j :=
    reducedRate_nonneg k w I hk hdiag hw hbalance hI
  have hr_diag : ∀ i, reducedRate k I i i = 0 := fun i => by simp [reducedRate]
  have hr_bal : ∀ i j, reducedRate k I i j * w i = reducedRate k I j i * w j :=
    reducedRate_balance k w I hbalance hI
  have hJI : (internalMatrix (reducedRate k I) (J \ I)).det ≠ 0 :=
    det_internalMatrix_reduced_ne_zero k hdiag I J hnested hI hJ
  have hport : IsTwoPortModule (reducedRate k I) (J \ I) p q :=
    isTwoPortModule_reducedRate_sdiff k I J a b p q hμ hν ha hb
  have ha' : a ∈ insert p (insert q (J \ I)) := by
    simp only [Finset.mem_insert, Finset.mem_sdiff] at ha ⊢; tauto
  have hb' : b ∈ insert p (insert q (J \ I)) := by
    simp only [Finset.mem_insert, Finset.mem_sdiff] at hb ⊢; tauto
  have hg_def : g = fun z => reducedRate (replaceRate (reducedRate k I) w a b z) (J \ I) p q := rfl
  have hgy : g y = reducedRate k J p q := by
    rw [hg_def]
    change reducedRate (replaceRate (reducedRate k I) w a b (reducedRate k I a b)) (J \ I) p q = _
    rw [replaceRate_self (reducedRate k I) w a b hw hr_bal]
    exact reducedRate_reducedRate k hdiag I J hnested hI hJI p q hqJ
  have hdet5 : ∀ z : ℝ, 0 < z →
      (internalMatrix (replaceModule k w I a b z) (J \ I)).det ≠ 0 := fun z hz =>
    det_internalMatrix_replaceRate_ne_zero (reducedRate k I) w (J \ I) a b y hr_nonneg hr_diag
      hw hr_bal hab rfl hJI hz
  have hbounds := reducedRate_replaceRate_bounds (reducedRate k I) w (J \ I) p q a b y hr_nonneg
    hr_diag hw
    hr_bal hport hab ha' hb' hy rfl hJI
    (by rw [reducedRate_reducedRate k hdiag I J hnested hI hJI p q hqJ]; exact hY)
    (fun z hz => reducedRate_nonneg _ w (J \ I)
      (replaceRate_nonneg (reducedRate k I) w a b hr_nonneg hw hz.le)
      (replaceRate_diag (reducedRate k I) w a b hr_diag hab z) hw
      (replaceRate_balance (reducedRate k I) w a b hw hr_bal hab z)
      (hdet5 z hz) p q)
  obtain ⟨hcont, ⟨hC0, hC1⟩, ⟨hH0, hH1⟩, hCzero⟩ :
      ContDiffAt ℝ 2 g y ∧ (0 ≤ deriv g y * y / g y ∧ deriv g y * y / g y ≤ 1) ∧
        (-2 * (deriv g y * y / g y) * (1 - deriv g y * y / g y) ≤
            deriv (deriv g) y * y ^ 2 / g y ∧ deriv (deriv g) y * y ^ 2 / g y ≤ 0) ∧
        (deriv g y * y / g y = 0 → deriv g y = 0 ∧ deriv (deriv g) y = 0) := hbounds
  have hCdef : C = deriv g y * y / g y := firstControl_eq g y (hcont.differentiableAt (by norm_num))
  have hHdef : H = deriv (deriv g) y * y ^ 2 / g y := rfl
  rw [← hCdef] at hC0 hC1 hH0 hCzero
  rw [← hHdef] at hH0 hH1
  refine ⟨?_, ?_, hgy, ?_, hdet5, hcont, ?_, hCdef, ⟨hC0, hC1⟩, ⟨hH0, hH1⟩, hCzero, ?_, ?_, ?_⟩
  · rintro K hK s
    rcases hK with rfl | rfl
    · exact quasiSteady_spec k hdiag _ hI s
    · exact quasiSteady_spec k hdiag _ hJ s
  · intro k' hμ' hagree
    exact reducedRate_eq_of_agree k k' I a b hμ hμ' hagree
  · intro k' hk' hdiag' hbal' hout hI' hy'
    have hrep := reducedRate_eq_replaceModule k k' w I a b hμ hw hbal' hout hI'
    have hJI' : (internalMatrix (reducedRate k' I) (J \ I)).det ≠ 0 := by
      rw [hrep]; exact hdet5 _ hy'
    rw [← reducedRate_reducedRate k' hdiag' I J hnested hI' hJI' p q hqJ]
    change reducedRate (reducedRate k' I) (J \ I) p q =
      reducedRate (replaceModule k w I a b (reducedRate k' I a b)) (J \ I) p q
    rw [← hrep]
  · exact differentiableAt_steadyFlux_controlModel g y (hcont.differentiableAt (by norm_num))
  · intro hC ε
    have hH : H = 0 := by
      have := hH0; rw [hC] at this; linarith
    simp [affinePropagation, hC, hH]
  · rintro ⟨hCpos, hClt⟩
    have h1C : 0 < 1 - C := by linarith
    have hden : 0 < 2 * C * (1 - C) := by positivity
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) hden.le
    · rw [div_le_one hden]; linarith
    · simp only [affinePropagation]
      field_simp
      ring
  · intro hCpos ε
    have hlim := outputEpistasis_tendsto g y hcont (by rw [← hCdef]; exact hCpos) ε
    rw [← hCdef] at hlim
    have hneg : ε < 0 → affinePropagation C H ε ≤ ε ∧ affinePropagation C H ε < 0 := by
      intro hε
      simp only [affinePropagation]
      have h1 : ε / C ≤ ε := by
        rw [div_le_iff₀ hCpos]; nlinarith
      have h2 : H / (2 * C ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hH1 (by positivity)
      have h3 : ε / C < 0 := div_neg_of_neg_of_pos hε hCpos
      constructor <;> linarith
    have hbig : 1 < ε → ε ≤ affinePropagation C H ε ∧ 1 < affinePropagation C H ε := by
      intro hε
      simp only [affinePropagation]
      have hHε : -2 * C * (1 - C) * ε ≤ H := by
        nlinarith [mul_nonneg (mul_nonneg hCpos.le (sub_nonneg.2 hC1)) (sub_nonneg.2 hε.le)]
      have hkey : ε ≤ ε / C + H / (2 * C ^ 2) := by
        rw [div_add_div _ _ hCpos.ne' (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [mul_pos hCpos hCpos]
      exact ⟨hkey, lt_of_lt_of_le hε hkey⟩
    refine ⟨hlim.1, hlim.2, hneg, hbig, ?_⟩
    rintro (⟨hε, hn⟩ | ⟨hε, hn⟩ | ⟨h0, h1, -⟩)
    · exact absurd (hneg hε).2 hn
    · exact absurd (hbig hε).2 hn
    · exact ⟨h0, h1⟩

end WantedExt.Biology.EpistasisPropagationWanted
