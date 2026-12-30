/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoLocusCline.Neumann
import MathlibExt.Analysis.InnerProductSpace.HarmonicProducts
import Mathlib.Tactic.Ring

/-!
# Allele frequencies and linkage disequilibrium in the two-locus cline model

For a trajectory of the two-locus cline model `IsTrajectory` with unit diffusion, selection
strength `λ` and recombination rate `ε⁻¹`, the allele frequencies `p_A`, `p_B` and the linkage
disequilibrium `D` satisfy the reaction–diffusion equations of the allele-frequency form of the
model in the open habitat.

## Main results

* `alleleFreq_linkageDiseq_equations`: the three equations for `∂ₜ p_A`, `∂ₜ p_B` and `∂ₜ D`.
-/

public section

namespace Domains.Biology.PopulationGenetics.TwoLocusCline

open InnerProductSpace MathlibExt.Biology.PopulationGenetics.Linkage
open scoped Laplacian RealInnerProductSpace

variable {n : ℕ}

/-- **Allele-frequency form of the two-locus cline model.** Let $\Omega$ be the habitat, $\alpha$,
$\beta$ the local selection coefficients (the allelic Malthusian parameters are $\pm\tfrac12\alpha$
and $\pm\tfrac12\beta$), $\lambda$ the selection strength and $\varepsilon^{-1}$ the
recombination rate, and let $u$ be a trajectory of the gamete-frequency model with unit diffusion.
Then at every time $t > 0$ and point $x \in \Omega$ the allele frequencies $p_A = p_{AB} + p_{Ab}$,
$p_B = p_{AB} + p_{aB}$ and the linkage disequilibrium $D = p_{AB} p_{ab} - p_{Ab} p_{aB}$
(equal to $p_{AB} - p_A p_B$ on the simplex) satisfy
$\partial_t p_A = \Delta p_A + \lambda\alpha p_A(1 - p_A) + \lambda\beta D$,
$\partial_t p_B = \Delta p_B + \lambda\beta p_B(1 - p_B) + \lambda\alpha D$ and
$\partial_t D = \Delta D + 2\nabla p_A \cdot \nabla p_B +
\lambda[\alpha(1 - 2p_A) + \beta(1 - 2p_B)]D - \varepsilon^{-1} D$. Writing the model through
the gamete-frequency trajectories of the two-locus cline model, and $D$ as the linkage
disequilibrium of the gamete frequencies, is introduced here.

Source: as stated on the repository page
[Two-locus cline under strong recombination](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/migration-hybrid-zones-and-introgression/migration-and-selection/two-locus-clines-under-diffusion/two-locus-cline-under-strong-recombination.md),
which credits L. Su, K.-Y. Lam and R. Bürger, *Two-locus clines maintained by diffusion and
recombination in a heterogeneous environment*, Journal of Differential Equations 266(12)
(2019), 7909–7947, with locators from its [preprint version, arXiv:1808.03665 (2018) (the model
in Section 2)][su2018twolocus] (not read; unverified). -/
theorem alleleFreq_linkageDiseq_equations (H : Habitat n) (a b : Space n → ℝ) (lam ε : ℝ)
    {u : ℝ → Space n → Frequencies} (hu : IsTrajectory H a b 1 lam ε⁻¹ u) {t : ℝ} (ht : 0 < t)
    {x : Space n} (hx : x ∈ H.region) :
    HasDerivAt (fun t => alleleFreqFst (u t x) true)
      (Δ (fun y => alleleFreqFst (u t y) true) x +
        lam * a x * alleleFreqFst (u t x) true * (1 - alleleFreqFst (u t x) true) +
        lam * b x * linkageDiseq (u t x)) t ∧
    HasDerivAt (fun t => alleleFreqSnd (u t x) true)
      (Δ (fun y => alleleFreqSnd (u t y) true) x +
        lam * b x * alleleFreqSnd (u t x) true * (1 - alleleFreqSnd (u t x) true) +
        lam * a x * linkageDiseq (u t x)) t ∧
    HasDerivAt (fun t => linkageDiseq (u t x))
      (Δ (fun y => linkageDiseq (u t y)) x +
        2 * ⟪gradient (fun y => alleleFreqFst (u t y) true) x,
          gradient (fun y => alleleFreqSnd (u t y) true) x⟫ +
        lam * (a x * (1 - 2 * alleleFreqFst (u t x) true) +
          b x * (1 - 2 * alleleFreqSnd (u t x) true)) * linkageDiseq (u t x) -
        ε⁻¹ * linkageDiseq (u t x)) t := by
  have hopen : IsOpen H.region := isOpen_lt H.smooth.continuous continuous_const
  have hcd : ∀ k, ContDiffAt ℝ 2 (fun y => u t y k) x := fun k =>
    (hu.spatial t ht k).1.contDiffAt (hopen.mem_nhds hx)
  have hsum : ∀ s ≥ 0, ∀ y ∈ H.region, ∑ k, u s y k = 1 := fun s hs y hy =>
    (hu.simplex s hs y (subset_closure hy)).2
  have hev := fun k => hu.evolves t ht x hx k
  simp only [alleleFreqFst, alleleFreqSnd, Fintype.sum_bool] at *
  -- the linkage disequilibrium equals `p_AB - p_A p_B` on the simplex
  have hD : ∀ s ≥ 0, ∀ y ∈ H.region, linkageDiseq (u s y) = u s y (true, true) -
      (u s y (true, true) + u s y (true, false)) * (u s y (true, true) + u s y (false, true)) := by
    intro s hs y hy
    have h1 := hsum s hs y hy
    rw [sum_four] at h1
    rw [linkageDiseq]
    linear_combination u s y (true, true) * h1
  have hlapA : Δ (fun y => u t y (true, true) + u t y (true, false)) x =
      Δ (fun y => u t y (true, true)) x + Δ (fun y => u t y (true, false)) x :=
    (hcd _).laplacian_add (hcd _)
  have hlapB : Δ (fun y => u t y (true, true) + u t y (false, true)) x =
      Δ (fun y => u t y (true, true)) x + Δ (fun y => u t y (false, true)) x :=
    (hcd _).laplacian_add (hcd _)
  have h1 := hsum t ht.le x hx
  rw [sum_four] at h1
  have h4 : u t x (false, false) = 1 - u t x (true, true) - u t x (true, false) -
      u t x (false, true) := by linarith
  have hR : ∀ k, reaction (a x) (b x) lam ε⁻¹ (u t x) k =
      lam * u t x k * (score (a x) (b x) k - (score (a x) (b x) (true, true) * u t x (true, true) +
        score (a x) (b x) (true, false) * u t x (true, false) +
        score (a x) (b x) (false, true) * u t x (false, true) +
        score (a x) (b x) (false, false) * u t x (false, false))) -
      eta k * ε⁻¹ * linkageDiseq (u t x) := fun k => by rw [reaction, sum_four]
  refine ⟨?_, ?_, ?_⟩
  · convert (hev (true, true)).add (hev (true, false)) using 1
    rw [hlapA, hR, hR]
    simp only [score, eta, linkageDiseq, h4]
    norm_num
    ring
  · convert (hev (true, true)).add (hev (false, true)) using 1
    rw [hlapB, hR, hR]
    simp only [score, eta, linkageDiseq, h4]
    norm_num
    ring
  · -- `D = p_AB - p_A p_B` near `(t, x)`, then the product rule in time and in space
    have hA := (hcd (true, true)).add (hcd (true, false))
    have hB := (hcd (true, true)).add (hcd (false, true))
    have hlapD : Δ (fun y => linkageDiseq (u t y)) x =
        Δ (fun y => u t y (true, true)) x - Δ (fun y => (u t y (true, true) +
          u t y (true, false)) * (u t y (true, true) + u t y (false, true))) x := by
      have hnear : (fun y => linkageDiseq (u t y)) =ᶠ[nhds x] fun y => u t y (true, true) -
          (u t y (true, true) + u t y (true, false)) * (u t y (true, true) + u t y (false, true)) :=
        Filter.mem_of_superset (hopen.mem_nhds hx) fun y hy => hD t ht.le y hy
      rw [(laplacian_congr_nhds hnear).eq_of_nhds]
      exact (hcd _).laplacian_sub (hA.mul hB)
    have hdt := ((hev (true, true)).sub (((hev (true, true)).add (hev (true, false))).mul
      ((hev (true, true)).add (hev (false, true))))).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs => hD s (le_of_lt hs) x hx)
    convert hdt using 1
    rw [hlapD, HarmonicProducts.laplacian_mul hA hB, hlapA, hlapB, hR, hR, hR]
    simp only [score, eta, linkageDiseq, h4]
    norm_num
    ring

end Domains.Biology.PopulationGenetics.TwoLocusCline
