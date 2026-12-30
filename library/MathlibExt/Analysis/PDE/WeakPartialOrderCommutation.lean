/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.TestFunction

/-!
# Order and commutation of iterated weak partials

For `u ∈ W^{k,p}(Ω)` on an open set `Ω ⊆ ℝⁿ`, each weak partial `D^α u` of order
`1 ≤ |α| ≤ k` lies in `W^{k-|α|,p}(Ω)`, and iterated weak partials commute almost everywhere.

## References

* [J. Kinnunen, *Sobolev Spaces* (§1.3, Lemma 1.14(1)–(2), pp. 9–10)][kinnunen2026sobolev]
-/

namespace WantedExt.Analysis.WeakPartialOrderCommutationWanted

open Function MeasureTheory
open scoped ENNReal Distributions
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev

variable {n : ℕ}

section TestFunctions

variable {U : TopologicalSpace.Opens (E n)}

-- Bundling the test functions keeps smoothness and support through every iteration.
private noncomputable abbrev testPartial (i : Fin n) : 𝓓(U, ℝ) → 𝓓(U, ℝ) :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma coe_testPartial (i : Fin n) (φ : 𝓓(U, ℝ)) :
    ⇑(testPartial i φ) = partialDeriv i φ := by
  funext x
  simp only [testPartial, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) (k := ⊤) φ le_top, partialDeriv]

private lemma testPartial_commute (i j : Fin n) :
    Function.Commute (testPartial (U := U) i) (testPartial j) := by
  intro φ
  apply DFunLike.coe_injective
  simp only [coe_testPartial]
  funext x
  unfold partialDeriv
  have hd := (φ.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable_one x
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)

private noncomputable abbrev testFold (m : Fin n → ℕ) (l : List (Fin n)) (φ : 𝓓(U, ℝ)) :
    𝓓(U, ℝ) := l.foldr (fun i => (testPartial i)^[m i]) φ

private lemma testPartial_commute_fold (i : Fin n) (m : Fin n → ℕ) (l : List (Fin n)) :
    Function.Commute (testPartial (U := U) i) (testFold m l) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons j l ih => exact ((testPartial_commute i j).iterate_right (m j)).comp_right ih

-- Split each coordinate's iterate and move the second block past the remaining coordinates.
private lemma testFold_add (a b : Fin n → ℕ) (l : List (Fin n)) (φ : 𝓓(U, ℝ)) :
    testFold (a + b) l φ = testFold a l (testFold b l φ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (testPartial i)^[(a + b) i] (testFold (a + b) l φ) =
      (testPartial i)^[a i] (testFold a l ((testPartial i)^[b i] (testFold b l φ)))
    rw [Pi.add_apply, iterate_add_apply, ih, (testPartial_commute_fold i a l).iterate_left (b i) _]

private lemma coe_testFold (m : Fin n → ℕ) (l : List (Fin n)) (φ : 𝓓(U, ℝ)) :
    ⇑(testFold m l φ) = l.foldr (fun i => (partialDeriv i)^[m i]) (φ : E n → ℝ) := by
  have h (i : Fin n) : Semiconj (fun f : 𝓓(U, ℝ) => (f : E n → ℝ)) (testPartial i)
      (partialDeriv i) := coe_testPartial i
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact ((h i).iterate_right (m i) _).trans (congrArg ((partialDeriv i)^[m i]) ih)

end TestFunctions

variable {Ω : Set (E n)} {a b : Fin n → ℕ} {u v w : E n → ℝ}

-- Test the first weak identity against the b-th derivative of the original test function.
private lemma weakDeriv_of_add (hΩ : IsOpen Ω) (hv : IsWeakDerivOn Ω a u v)
    (hw : IsWeakDerivOn Ω (a + b) u w) : IsWeakDerivOn Ω b v w := by
  refine ⟨hv.2.1, hw.2.1, fun ψ hψ => ?_⟩
  let U : TopologicalSpace.Opens (E n) := ⟨Ω, hΩ⟩
  let φ : 𝓓(U, ℝ) := ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
  let χ := testFold b (List.finRange n) φ
  have hχ : (χ : E n → ℝ) = mixedDeriv b ψ := coe_testFold b _ φ
  have hadd : mixedDeriv (a + b) ψ = mixedDeriv a χ := calc
    _ = ⇑(testFold (a + b) (List.finRange n) φ) := (coe_testFold _ _ φ).symm
    _ = ⇑(testFold a (List.finRange n) χ) := congrArg DFunLike.coe (testFold_add a b _ φ)
    _ = _ := coe_testFold _ _ χ
  have h₁ := hv.2.2 χ ⟨χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset⟩
  have h₂ := hw.2.2 ψ hψ
  rw [hadd, h₁, hχ] at h₂
  apply mul_left_cancel₀ (pow_ne_zero (∑ i, a i) (by norm_num : (-1 : ℝ) ≠ 0))
  simpa only [Pi.add_apply, Finset.sum_add_distrib, pow_add, mul_assoc] using h₂

variable {k : ℕ} {p : ℝ≥0∞}

-- Take the function itself at order zero. At other orders a finite infimum of derivative
-- norms supplies at least one representative of finite norm, without requiring a minimizer.
private lemma exists_weakDeriv_memLp (hu : MemSobolevOn k p Ω u) (hp : 1 ≤ p)
    (m : Fin n → ℕ) (hm : ∑ i, m i ≤ k) :
    ∃ g, IsWeakDerivOn Ω m u g ∧ MemLp g p (volume.restrict Ω) := by
  by_cases hzero : m = 0
  · subst m
    exact ⟨u, isWeakDerivOn_zero_self (locallyIntegrableOn_of_locallyIntegrable_restrict
      (hu.1.locallyIntegrable hp)), hu.1⟩
  have hmem : m ∈ multiIndices n k := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hm⟩
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hm)
  have hfin := ENNReal.sum_lt_top.mp hu.2 m hmem
  simp only [weakDerivNorm, iInf_lt_iff] at hfin
  obtain ⟨g, ⟨_, hgw⟩, hg⟩ := hfin
  exact ⟨g, hgw, hg⟩

public section

/-- **Order and commutation of iterated weak partials.** Let $\Omega \subseteq \mathbb{R}^n$ be
open, $k \ge 1$ an integer and $1 \le p \le \infty$, and let $u \in W^{k,p}(\Omega)$ be
real-valued. Write $D^\alpha$ for the weak derivative with multi-index
$\alpha \in \mathbb{N}_0^n$ of order $|\alpha| = \sum_j \alpha_j$, with $D^0 u = u$. For every
multi-index $\alpha$ with $1 \le |\alpha| \le k$, the weak derivative $D^\alpha u$ exists and
lies in $W^{k-|\alpha|,p}(\Omega)$, where $W^{0,p}(\Omega) = L^p(\Omega)$. For every multi-index
$\beta$ with $|\alpha| + |\beta| \le k$, both iterated weak derivatives exist and
$$D^\beta(D^\alpha u) = D^{\alpha+\beta} u = D^\alpha(D^\beta u)$$
holds Lebesgue-almost everywhere in $\Omega$.

This is Lemma 1.14(1)–(2) of §1.3 (pp. 9–10) of Juha Kinnunen, _Sobolev Spaces_ (Aalto
University, 2026, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf), stated for the
Sobolev class of §1.2, Definition 1.8. -/
theorem weak_partial_order_commute {n k : ℕ} {p : ℝ≥0∞} {Ω : Set (E n)}
    {u : E n → ℝ} (hΩ : IsOpen Ω) (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hu : MemSobolevOn k p Ω u) :
    ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ k →
      ∃ v : E n → ℝ, IsWeakDerivOn Ω α u v ∧ MemSobolevOn (k - ∑ i, α i) p Ω v ∧
        ∀ β : Fin n → ℕ, ∑ i, α i + ∑ i, β i ≤ k →
          ∃ vβ w w₁ w₂ : E n → ℝ, IsWeakDerivOn Ω β u vβ ∧
            IsWeakDerivOn Ω (α + β) u w ∧ IsWeakDerivOn Ω β v w₁ ∧
            IsWeakDerivOn Ω α vβ w₂ ∧
            w₁ =ᵐ[volume.restrict Ω] w ∧ w₂ =ᵐ[volume.restrict Ω] w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  intro α hαpos hα
  obtain ⟨v, hv, hvp⟩ := exists_weakDeriv_memLp hu hp α hα
  have extend (β : Fin n → ℕ) (h : ∑ i, α i + ∑ i, β i ≤ k + 1) :
      ∃ w, IsWeakDerivOn Ω (α + β) u w ∧ IsWeakDerivOn Ω β v w ∧ MemLp w p (volume.restrict Ω) := by
    obtain ⟨w, hw, hwp⟩ := exists_weakDeriv_memLp hu hp (α + β)
      (by simpa only [Pi.add_apply, Finset.sum_add_distrib] using h)
    exact ⟨w, hw, weakDeriv_of_add hΩ hv hw, hwp⟩
  refine ⟨v, hv, ⟨hvp, ENNReal.sum_lt_top.mpr ?_⟩, ?_⟩
  · intro β hβ
    have hb : ∑ i, β i ≤ k + 1 - ∑ i, α i := (Finset.mem_filter.mp hβ).2
    obtain ⟨w, _, hw, hwp⟩ := extend β (by omega)
    exact (iInf₂_le w ⟨hwp.aestronglyMeasurable, hw⟩).trans_lt hwp
  · intro β h
    obtain ⟨vβ, hvβ, _⟩ := exists_weakDeriv_memLp hu hp β (by omega)
    obtain ⟨w, hw, hβw, _⟩ := extend β h
    exact ⟨vβ, w, w, w, hvβ, hw, hβw, weakDeriv_of_add hΩ hvβ (add_comm α β ▸ hw),
      .rfl, .rfl⟩

end

end WantedExt.Analysis.WeakPartialOrderCommutationWanted
