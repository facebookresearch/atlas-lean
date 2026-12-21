/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.Holder
public import MathlibExt.Analysis.PDE.CylinderSobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Zero-boundary Sobolev spaces and their dual

For an open set `U ⊆ ℝⁿ`, this file defines `W^{k,p}_0(U)` by approximation with compactly
supported smooth test functions. It realizes the space as a subtype of `L^p(U)` with the sum
Sobolev norm, so elements are identified almost everywhere on `U`.

At order one and `1 < p < ∞`, the continuous real dual is `W^{-1,p'}(U)`. We give its
operator norm as a supremum over the unit ball and obtain the action of `L^{p'}(U)` by
restricting the Hölder pairing.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.ZeroBoundarySobolev

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E mixedDeriv partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

variable {n : ℕ}

/-- **Membership in `W^{k,p}_0(U)`.** For open `U ⊆ ℝⁿ`, `k ≥ 1` and `1 ≤ p < ∞`, a
representative `u` belongs to the closure of `C_c^∞(U)` in `W^{k,p}(U)` when it belongs to
`W^{k,p}(U)` and for every `ε > 0` there is a test function `φ` with
`‖u - φ‖_{W^{k,p}(U)} < ε`. The distance uses `sobolevNorm`, the sum of the `L^p` norms of
the weak derivatives of orders at most `k`. Evans takes the closure in his equivalent
Sobolev norm, which gives the same set. The order and exponent bounds restrict the
parameters to those of the definition and are not needed in the membership formula.

Source: [L. C. Evans, *Partial Differential Equations* (§5.2.2, p. 259)][evans2010pde];
[H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(§9.4, pp. 287–291)][brezis2011functional]. -/
def MemSobolevZeroOn (k : ℕ) (p : ℝ≥0∞) (U : TopologicalSpace.Opens (E n))
    (_hk : 1 ≤ k) (_hp : 1 ≤ p) (_hfin : p < ⊤) (u : E n → ℝ) : Prop :=
  MemSobolevOn k p U u ∧ ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ φ, IsTestFunctionOn U φ ∧ sobolevNorm k p U (u - φ) < ε

private theorem integrable_mul_test {U : Set (E n)} {u φ : E n → ℝ}
    (hu : LocallyIntegrableOn u U) (hφ : IsTestFunctionOn U φ) :
    Integrable (fun x => u x * φ x) (volume.restrict (U : Set (E n))) := by
  have hsub : Function.support (fun x => u x * φ x) ⊆ tsupport φ := by
    intro x hx
    exact subset_tsupport φ (fun h => hx (by simp [h]))
  exact ((integrableOn_iff_integrable_of_support_subset hsub).mp
    ((hu.integrableOn_compact_subset hφ.2.2 hφ.2.1).mul_continuousOn
      hφ.1.continuous.continuousOn hφ.2.1)).restrict

private theorem weakDeriv_congr {U : Set (E n)} {m : Fin n → ℕ} {u v g : E n → ℝ}
    (h : u =ᵐ[volume.restrict U] v) : IsWeakDerivOn U m u g ↔ IsWeakDerivOn U m v g := by
  have equiv (u v : E n → ℝ) (h : u =ᵐ[volume.restrict U] v)
      (hu : IsWeakDerivOn U m u g) : IsWeakDerivOn U m v g := by
    refine ⟨hu.1.congr h, hu.2.1, fun φ hφ => ?_⟩
    have hint := integral_congr_ae (h.mul (ae_eq_rfl (f := mixedDeriv m φ)))
    exact hint.symm.trans (hu.2.2 φ hφ)
  exact ⟨equiv u v h, equiv v u h.symm⟩

private theorem weakDeriv_ae_eq {U : Set (E n)} (hU : IsOpen U) {m : Fin n → ℕ}
    {u g h : E n → ℝ} (hg : IsWeakDerivOn U m u g) (hh : IsWeakDerivOn U m u h) :
    g =ᵐ[volume.restrict (U : Set (E n))] h := by
  apply (ae_restrict_iff' hU.measurableSet).2
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.2.1.sub hh.2.1) ?_
  · filter_upwards [hz] with x hx hxU
    exact sub_eq_zero.mp (hx hxU)
  · intro φ hφ hφc hφU
    have ht : IsTestFunctionOn U φ := ⟨hφ, hφc, hφU⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)), zero_smul])]
    simp only [smul_eq_mul, mul_comm (φ _), Pi.sub_apply, sub_mul]
    rw [integral_sub (integrable_mul_test hg.2.1 ht) (integrable_mul_test hh.2.1 ht)]
    have hsign : (-1 : ℝ) ^ (∑ i, m i) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact sub_eq_zero.mpr (mul_left_cancel₀ hsign ((hg.2.2 φ ht).symm.trans (hh.2.2 φ ht)))

private theorem weakDerivNorm_eq {U : Set (E n)} (hU : IsOpen U) {m : Fin n → ℕ}
    {u g : E n → ℝ} (hg : IsWeakDerivOn U m u g)
    (hmeas : AEStronglyMeasurable g (volume.restrict (U : Set (E n)))) (p : ℝ≥0∞) :
    weakDerivNorm U p m u = eLpNorm g p (volume.restrict (U : Set (E n))) := by
  refine le_antisymm (iInf₂_le g ⟨hmeas, hg⟩) (le_iInf fun h => le_iInf fun hh => ?_)
  exact (eLpNorm_congr_ae (weakDeriv_ae_eq hU hg hh.2)).le

private theorem sobolevNorm_congr {U : Set (E n)} {u v : E n → ℝ}
    (h : u =ᵐ[volume.restrict U] v) (k : ℕ) (p : ℝ≥0∞) :
    sobolevNorm k p U u = sobolevNorm k p U v := by
  unfold sobolevNorm
  apply Finset.sum_congr rfl
  intro m _
  simp only [weakDerivNorm, weakDeriv_congr h]

private theorem partialDeriv_test {U : Set (E n)} {φ : E n → ℝ}
    (hφ : IsTestFunctionOn U φ) (i : Fin n) : IsTestFunctionOn U (partialDeriv i φ) := by
  have hsub : tsupport (partialDeriv i φ) ⊆ tsupport φ := by
    refine (closure_mono (t := Function.support (fderiv ℝ φ)) ?_).trans (tsupport_fderiv_subset ℝ)
    intro x hx
    by_contra hx'
    exact hx (by simp [partialDeriv, Function.notMem_support.mp hx'])
  exact ⟨(hφ.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hφ.2.1.of_isClosed_subset isClosed_closure hsub, hsub.trans hφ.2.2⟩

private theorem mixedDeriv_test {U : Set (E n)} {φ : E n → ℝ}
    (hφ : IsTestFunctionOn U φ) (m : Fin n → ℕ) : IsTestFunctionOn U (mixedDeriv m φ) := by
  unfold mixedDeriv
  induction List.finRange n with
  | nil => exact hφ
  | cons i l ih =>
    exact (show Set.MapsTo (partialDeriv i) {φ | IsTestFunctionOn U φ}
      {φ | IsTestFunctionOn U φ} from fun _ h => partialDeriv_test h i).iterate (m i) ih

private theorem weakDeriv_add {U : Set (E n)} {m : Fin n → ℕ} {u v g h : E n → ℝ}
    (hg : IsWeakDerivOn U m u g) (hh : IsWeakDerivOn U m v h) :
    IsWeakDerivOn U m (u + v) (g + h) := by
  refine ⟨hg.1.add hh.1, hg.2.1.add hh.2.1, fun φ hφ => ?_⟩
  have hD := mixedDeriv_test hφ m
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_mul_test hg.1 hD) (integrable_mul_test hh.1 hD),
    integral_add (integrable_mul_test hg.2.1 hφ) (integrable_mul_test hh.2.1 hφ),
    hg.2.2 φ hφ, hh.2.2 φ hφ, mul_add]

private theorem weakDeriv_smul {U : Set (E n)} {m : Fin n → ℕ} {u g : E n → ℝ}
    (hg : IsWeakDerivOn U m u g) (c : ℝ) : IsWeakDerivOn U m (c • u) (c • g) := by
  refine ⟨hg.1.smul c, hg.2.1.smul c, fun φ hφ => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hg.2.2 φ hφ]
  ring

private theorem exists_weakDeriv_memLp {k : ℕ} {p : ℝ≥0∞} {U : Set (E n)}
    {u : E n → ℝ} (hu : MemSobolevOn k p U u) {m : Fin n → ℕ} (hm : m ∈ multiIndices n k) :
    ∃ g, IsWeakDerivOn U m u g ∧ MemLp g p (volume.restrict (U : Set (E n))) := by
  have hlt : weakDerivNorm U p m u < ⊤ :=
    (Finset.single_le_sum (fun _ _ => zero_le) hm).trans_lt hu.2
  obtain ⟨g, hg⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hcond, hfin⟩ := iInf_lt_iff.mp hg
  exact ⟨g, hcond.2, hfin⟩

private theorem memSobolevOn_iff_of_aeEq {k : ℕ} {p : ℝ≥0∞} {U : Set (E n)} {u v : E n → ℝ}
    (h : u =ᵐ[volume.restrict U] v) : MemSobolevOn k p U u ↔ MemSobolevOn k p U v := by
  rw [MemSobolevOn, MemSobolevOn, sobolevNorm_congr h]
  exact and_congr_left' ⟨fun hu => hu.ae_eq h, fun hv => hv.ae_eq h.symm⟩

private theorem sobolevNorm_add_le {k : ℕ} {p : ℝ≥0∞} {U : Set (E n)} (hU : IsOpen U)
    (hp : 1 ≤ p) {u v : E n → ℝ} (hu : MemSobolevOn k p U u) (hv : MemSobolevOn k p U v) :
    sobolevNorm k p U (u + v) ≤ sobolevNorm k p U u + sobolevNorm k p U v := by
  unfold sobolevNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨g, hgu, hg⟩ := exists_weakDeriv_memLp hu hm
  obtain ⟨h, hhv, hh⟩ := exists_weakDeriv_memLp hv hm
  rw [weakDerivNorm_eq hU hgu hg.aestronglyMeasurable,
    weakDerivNorm_eq hU hhv hh.aestronglyMeasurable,
    weakDerivNorm_eq hU (weakDeriv_add hgu hhv) (hg.add hh).aestronglyMeasurable]
  exact eLpNorm_add_le hp

private theorem sobolevNorm_smul {k : ℕ} {p : ℝ≥0∞} {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : MemSobolevOn k p U u) (c : ℝ) :
    sobolevNorm k p U (c • u) = ENNReal.ofReal ‖c‖ * sobolevNorm k p U u := by
  unfold sobolevNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨g, hgu, hg⟩ := exists_weakDeriv_memLp hu hm
  rw [weakDerivNorm_eq hU hgu hg.aestronglyMeasurable,
    weakDerivNorm_eq hU (weakDeriv_smul hgu c) (hg.const_smul c).aestronglyMeasurable]
  simpa only [ofReal_norm] using eLpNorm_const_smul c g p (volume.restrict U)

private theorem eLpNorm_le_sobolevNorm {k : ℕ} {p : ℝ≥0∞} {U : Set (E n)} (hU : IsOpen U)
    (hp : 1 ≤ p) {u : E n → ℝ} (hu : MemLp u p (volume.restrict U)) :
    eLpNorm u p (volume.restrict U) ≤ sobolevNorm k p U u := by
  have hloc := locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp)
  rw [← weakDerivNorm_eq hU (isWeakDerivOn_zero_self hloc) hu.aestronglyMeasurable]
  have hz : (0 : Fin n → ℕ) ∈ multiIndices n k := by
    simp [multiIndices, Fintype.mem_piFinset]
  exact Finset.single_le_sum (f := fun m => weakDerivNorm U p m u) (fun _ _ => zero_le) hz

private theorem test_add {U : Set (E n)} {φ ψ : E n → ℝ}
    (hφ : IsTestFunctionOn U φ) (hψ : IsTestFunctionOn U ψ) : IsTestFunctionOn U (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

private theorem test_smul {U : Set (E n)} {φ : E n → ℝ} (hφ : IsTestFunctionOn U φ) (c : ℝ) :
    IsTestFunctionOn U (c • φ) := by
  have hs : tsupport (c • φ) ⊆ tsupport φ := tsupport_smul_subset_right (fun _ => c) φ
  exact ⟨hφ.1.const_smul c, hφ.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hφ.2.2⟩

private theorem memZero_congr {k : ℕ} {p : ℝ≥0∞} {U : TopologicalSpace.Opens (E n)}
    {hk : 1 ≤ k} {hp : 1 ≤ p} {hfin : p < ⊤} {u v : E n → ℝ}
    (h : u =ᵐ[volume.restrict U] v) :
    MemSobolevZeroOn k p U hk hp hfin u ↔ MemSobolevZeroOn k p U hk hp hfin v := by
  unfold MemSobolevZeroOn
  simp only [memSobolevOn_iff_of_aeEq h, sobolevNorm_congr (h.sub ae_eq_rfl)]

private theorem memZero_zero {k : ℕ} {p : ℝ≥0∞} {U : TopologicalSpace.Opens (E n)}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hfin : p < ⊤) : MemSobolevZeroOn k p U hk hp hfin 0 := by
  change MemSobolevOn k p (U : Set (E n)) (0 : E n → ℝ) ∧ _
  refine ⟨memSobolevOn_zero k p (U : Set (E n)), ?_⟩
  intro ε hε
  have hs : tsupport (0 : E n → ℝ) ⊆ (U : Set (E n)) := by
    rw [tsupport_zero]
    exact empty_subset _
  have ht : IsTestFunctionOn (U : Set (E n)) (0 : E n → ℝ) :=
    ⟨contDiff_zero_fun, HasCompactSupport.zero, hs⟩
  refine ⟨(0 : E n → ℝ), ht, ?_⟩
  rwa [sub_zero, sobolevNorm_zero]

private theorem memZero_add {k : ℕ} {p : ℝ≥0∞} {U : TopologicalSpace.Opens (E n)}
    {hk : 1 ≤ k} {hp : 1 ≤ p} {hfin : p < ⊤} {u v : E n → ℝ}
    (hu : MemSobolevZeroOn k p U hk hp hfin u) (hv : MemSobolevZeroOn k p U hk hp hfin v) :
    MemSobolevZeroOn k p U hk hp hfin (u + v) := by
  refine ⟨⟨hu.1.1.add hv.1.1,
    (sobolevNorm_add_le U.isOpen hp hu.1 hv.1).trans_lt (ENNReal.add_lt_top.2 ⟨hu.1.2, hv.1.2⟩)⟩,
    fun ε hε => ?_⟩
  obtain ⟨φ, hφ, huφ⟩ := hu.2 (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨ψ, hψ, hvψ⟩ := hv.2 (ε / 2) (ENNReal.half_pos hε.ne')
  have hφlp : MemLp φ p (volume.restrict (U : Set (E n))) :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hψlp : MemLp ψ p (volume.restrict (U : Set (E n))) :=
    hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  refine ⟨φ + ψ, test_add hφ hψ, ?_⟩
  rw [add_sub_add_comm]
  exact (sobolevNorm_add_le U.isOpen hp ⟨hu.1.1.sub hφlp, huφ.trans_le le_top⟩
    ⟨hv.1.1.sub hψlp, hvψ.trans_le le_top⟩).trans_lt
    ((ENNReal.add_lt_add huφ hvψ).trans_eq (ENNReal.add_halves ε))

private theorem memZero_smul {k : ℕ} {p : ℝ≥0∞} {U : TopologicalSpace.Opens (E n)}
    {hk : 1 ≤ k} {hp : 1 ≤ p} {hfin : p < ⊤} {u : E n → ℝ}
    (hu : MemSobolevZeroOn k p U hk hp hfin u) (c : ℝ) :
    MemSobolevZeroOn k p U hk hp hfin (c • u) := by
  by_cases hc : c = 0
  · simpa [hc] using memZero_zero (U := U) hk hp hfin
  refine ⟨⟨hu.1.1.const_smul c, ?_⟩, fun ε hε => ?_⟩
  · rw [sobolevNorm_smul U.isOpen hu.1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.2
  · obtain ⟨φ, hφ, hnorm⟩ := hu.2 (ε / ENNReal.ofReal ‖c‖)
      (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)
    have hφlp : MemLp φ p (volume.restrict (U : Set (E n))) :=
      hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
    refine ⟨c • φ, test_smul hφ c, ?_⟩
    rw [← smul_sub, sobolevNorm_smul U.isOpen ⟨hu.1.1.sub hφlp, hnorm.trans_le le_top⟩, mul_comm]
    exact ENNReal.mul_lt_of_lt_div hnorm

/-- For open `U ⊆ ℝⁿ`, `k ≥ 1` and `1 ≤ p < ∞`, `W^{k,p}_0(U)` viewed as a real linear
subspace of `L^p(U)`. This construction records the linear operations, not the Sobolev norm.

Source: [L. C. Evans, *Partial Differential Equations* (§5.2.2, p. 259)][evans2010pde]. -/
def sobolevZeroSubmodule (k : ℕ) (p : ℝ≥0∞) (U : TopologicalSpace.Opens (E n))
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hfin : p < ⊤) :
    Submodule ℝ (Lp ℝ p (volume.restrict (U : Set (E n)))) where
  carrier := {u | MemSobolevZeroOn k p U hk hp hfin u}
  zero_mem' := by
    change MemSobolevZeroOn k p U hk hp hfin ⇑(0 : Lp ℝ p (volume.restrict (U : Set (E n))))
    rw [memZero_congr (Lp.coeFn_zero ℝ p (volume.restrict (U : Set (E n))))]
    exact memZero_zero hk hp hfin
  add_mem' {u v} hu hv := by
    change MemSobolevZeroOn k p U hk hp hfin ⇑(u + v)
    rw [memZero_congr (Lp.coeFn_add u v)]
    exact memZero_add (hk := hk) (hp := hp) (hfin := hfin) hu hv
  smul_mem' c u hu := by
    change MemSobolevZeroOn k p U hk hp hfin ⇑(c • u)
    rw [memZero_congr (Lp.coeFn_smul c u)]
    exact memZero_smul (hk := hk) (hp := hp) (hfin := hfin) hu c

/-- **Zero-boundary Sobolev space `W^{k,p}_0(U)`.** For open `U ⊆ ℝⁿ`, `k ≥ 1` and
`1 ≤ p < ∞`, the almost-everywhere equivalence classes in `L^p(U)` satisfying
`MemSobolevZeroOn`: those in the closure of `C_c^∞(U)` with respect to the sum Sobolev norm.
Evans uses an equivalent Sobolev norm for this closure, so the resulting space is the same.

Source: [L. C. Evans, *Partial Differential Equations* (§5.2.2, p. 259)][evans2010pde];
[H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(§9.4, pp. 287–291)][brezis2011functional]. -/
def SobolevZero (k : ℕ) (p : ℝ≥0∞) (U : TopologicalSpace.Opens (E n))
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hfin : p < ⊤) : Type :=
  ↥(sobolevZeroSubmodule k p U hk hp hfin)

namespace SobolevZero

variable {k : ℕ} {p : ℝ≥0∞} {U : TopologicalSpace.Opens (E n)}
  {hk : 1 ≤ k} {hp : 1 ≤ p} {hfin : p < ⊤}

noncomputable instance instAddCommGroup : AddCommGroup (SobolevZero k p U hk hp hfin) :=
  inferInstanceAs (AddCommGroup ↥(sobolevZeroSubmodule k p U hk hp hfin))

noncomputable instance instModule : Module ℝ (SobolevZero k p U hk hp hfin) :=
  inferInstanceAs (Module ℝ ↥(sobolevZeroSubmodule k p U hk hp hfin))

private theorem norm_lp_le (u : SobolevZero k p U hk hp hfin) :
    ‖u.1‖ ≤ (sobolevNorm k p U u.1).toReal := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono u.2.1.2.ne (eLpNorm_le_sobolevNorm U.isOpen hp u.2.1.1)

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (SobolevZero k p U hk hp hfin) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  exact AddGroupNorm.toNormedAddCommGroup
    { toFun u := (sobolevNorm k p U u.1).toReal
      map_zero' := by
        change (sobolevNorm k p U ⇑(0 : Lp ℝ p (volume.restrict (U : Set (E n))))).toReal = 0
        rw [sobolevNorm_congr (Lp.coeFn_zero ℝ p (volume.restrict (U : Set (E n)))),
          sobolevNorm_zero, ENNReal.toReal_zero]
      neg' := fun u => by
        change (sobolevNorm k p U ⇑(-u.1)).toReal = _
        rw [sobolevNorm_congr (Lp.coeFn_neg u.1), ← neg_one_smul ℝ (⇑u.1),
          sobolevNorm_smul U.isOpen u.2.1]
        simp
      add_le' := fun u v => by
        change (sobolevNorm k p U ⇑(u.1 + v.1)).toReal ≤ _
        rw [sobolevNorm_congr (Lp.coeFn_add u.1 v.1), ← ENNReal.toReal_add u.2.1.2.ne v.2.1.2.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨u.2.1.2.ne, v.2.1.2.ne⟩)
          (sobolevNorm_add_le U.isOpen hp u.2.1 v.2.1)
      eq_zero_of_map_eq_zero' := fun u hu => by
        have hnorm : ‖u.1‖ = 0 := le_antisymm (hu ▸ norm_lp_le u) (norm_nonneg _)
        exact Subtype.ext ((Lp.norm_eq_zero_iff (zero_lt_one.trans_le hp)).mp hnorm) }

/-- For open `U ⊆ ℝⁿ`, `k ≥ 1` and `1 ≤ p < ∞`, the norm on `W^{k,p}_0(U)` is the finite
sum `sobolevNorm` of the `L^p(U)` norms of the weak derivatives of orders at most `k`,
computed on a representative of the almost-everywhere equivalence class. Evans uses the
equivalent norm `(∑_{|α| ≤ k} ‖D^α u‖_{L^p(U)}^p)^{1/p}`.

Source: [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(§9.1, p. 271; p. 263 for order one)][brezis2011functional] (sum norm);
[L. C. Evans, *Partial Differential Equations* (§5.2.2, p. 259)][evans2010pde] (equivalent norm). -/
theorem norm_eq (u : SobolevZero k p U hk hp hfin) : ‖u‖ = (sobolevNorm k p U u.1).toReal := rfl

noncomputable instance instNormedSpace : NormedSpace ℝ (SobolevZero k p U hk hp hfin) where
  norm_smul_le c u := by
    rw [norm_eq, norm_eq]
    change (sobolevNorm k p U ⇑(c • u.1)).toReal ≤ _
    rw [sobolevNorm_congr (Lp.coeFn_smul c u.1), sobolevNorm_smul U.isOpen u.2.1,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c)]

/-- The continuous inclusion `W^{k,p}_0(U) → L^p(U)` for open `U ⊆ ℝⁿ`, `k ≥ 1` and
`1 ≤ p < ∞`, sending each element to the same almost-everywhere equivalence class.
Continuity is derived here from the order-zero term of the Sobolev norm.

Source: [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(§9.1, p. 271)][brezis2011functional] (the order-zero term in the sum norm). -/
noncomputable def toLp [Fact (1 ≤ p)] :
    SobolevZero k p U hk hp hfin →L[ℝ] Lp ℝ p (volume.restrict (U : Set (E n))) := by
  let L : SobolevZero k p U hk hp hfin →ₗ[ℝ] Lp ℝ p (volume.restrict (U : Set (E n))) :=
    { toFun u := u.1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact L.mkContinuous 1 fun u => by
    change ‖u.1‖ ≤ 1 * ‖u‖
    rw [one_mul, norm_eq]
    exact norm_lp_le u

end SobolevZero

/-- **Negative-order Sobolev space `W^{-1,p'}(U)`.** For open `U ⊆ ℝⁿ` and `1 < p < ∞`,
with `p' = p / (p - 1)`, this is the continuous real dual of `W^{1,p}_0(U)`, equipped with
its operator norm for the inherited `W^{1,p}(U)` norm.

Source: [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(§9.4, pp. 287–291)][brezis2011functional]. -/
abbrev SobolevDual (p : ℝ≥0∞) (U : TopologicalSpace.Opens (E n))
    (hp : 1 < p) (hfin : p < ⊤) : Type :=
  SobolevZero 1 p U le_rfl hp.le hfin →L[ℝ] ℝ

/-- For open `U ⊆ ℝⁿ` and `1 < p < ∞`, the norm of `F ∈ W^{-1,p'}(U)`, with
`p' = p / (p - 1)`, is the supremum of `F(v)` over `v ∈ W^{1,p}_0(U)` with
`‖v‖_{W^{1,p}(U)} ≤ 1`. No absolute value is needed on this symmetric unit ball.

Source: [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(§1.1, eq. (5), p. 3)][brezis2011functional]. -/
theorem sobolevDual_norm_eq_sSup {p : ℝ≥0∞} {U : TopologicalSpace.Opens (E n)}
    {hp : 1 < p} {hfin : p < ⊤} (F : SobolevDual p U hp hfin) :
    ‖F‖ = sSup {r | ∃ v, ‖v‖ ≤ 1 ∧ F v = r} := by
  let S : Set ℝ := {r | ∃ v, ‖v‖ ≤ 1 ∧ F v = r}
  have hle v (hv : ‖v‖ ≤ 1) : F v ≤ ‖F‖ := (le_abs_self _).trans (F.unit_le_opNorm v hv)
  have hb : BddAbove S := ⟨‖F‖, fun _ ⟨v, hv, hr⟩ => hr ▸ hle v hv⟩
  refine le_antisymm ?_ (csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨v, hv, hr⟩ => hr ▸ hle v hv)
  rw [← F.sSup_unitClosedBall_eq_norm]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv' : ‖v‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  change ‖F v‖ ≤ sSup S
  rw [Real.norm_eq_abs]
  by_cases h : 0 ≤ F v
  · rw [abs_of_nonneg h]
    exact le_csSup hb ⟨v, hv', rfl⟩
  · rw [abs_of_neg (lt_of_not_ge h)]
    exact le_csSup hb ⟨-v, by simpa only [norm_neg], map_neg F v⟩

/-- For open `U ⊆ ℝⁿ` and `1 < p < ∞`, each `g ∈ L^{p'}(U)` defines an element of
`W^{-1,p'}(U)`, where `p' = p / (p - 1)`; the map restricts the Hölder pairing on
`L^{p'}(U) × L^p(U)` to `W^{1,p}_0(U)` in the second variable. Continuity of the resulting
functional is derived here by composing the pairing with the continuous inclusion into `L^p(U)`.

Source: [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(§9.4, pp. 287–291)][brezis2011functional]. -/
noncomputable def sobolevDualOfLp {p : ℝ≥0∞} {U : TopologicalSpace.Opens (E n)}
    (hp : 1 < p) (hfin : p < ⊤)
    (g : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (U : Set (E n)))) :
    SobolevDual p U hp hfin := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  letI : Fact (1 ≤ ENNReal.conjExponent p) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing _ _ _ g).comp SobolevZero.toLp

/-- For open `U ⊆ ℝⁿ` and `1 < p < ∞` with `p' = p / (p - 1)`, the functional defined by
`g ∈ L^{p'}(U)` takes `v ∈ W^{1,p}_0(U)` to the Lebesgue integral `∫_U g(x) v(x) dx`,
computed on representatives of their almost-everywhere classes.

Source: [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(§9.4, pp. 287–291)][brezis2011functional]. -/
theorem sobolevDualOfLp_apply {p : ℝ≥0∞} {U : TopologicalSpace.Opens (E n)}
    (hp : 1 < p) (hfin : p < ⊤)
    (g : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (U : Set (E n))))
    (v : SobolevZero 1 p U le_rfl hp.le hfin) :
    sobolevDualOfLp hp hfin g v = ∫ x in (U : Set (E n)), g x * v.1 x := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : Fact (1 ≤ ENNReal.conjExponent p) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  unfold sobolevDualOfLp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  rfl

end MathlibExt.Analysis.PDE.ZeroBoundarySobolev
