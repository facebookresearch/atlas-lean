/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Banach principle for almost everywhere convergence

Let `μ` be a measure on `X`, applied to arbitrary sets as an outer measure, let `E` be a seminormed
space, and let `T i`, for `i` in an index type `ι`, be operators sending an element of `E` to a
function `X → F` with values in a normed space `F`. Suppose that `F` is complete, that the operators
are linear almost everywhere, and that the maximal function `x ↦ sup_i ‖T i f x‖` satisfies a weak
type bound with a finite constant and a positive exponent. This file shows that, for a fixed filter
`l` on `ι`, the set of those `f` for which `T i f x` converges along `l` for almost every `x` is
then closed in `E`.
So almost everywhere convergence for every `f` in `E` follows from almost everywhere convergence for
`f` in a dense subset. This is usually called the Banach principle.

## Main definitions

* `MetaMathlibExt.IsAELinearFamily`: the operators `T i` are linear outside a null set that may
  depend on the vectors and scalars but not on `i`.
* `MetaMathlibExt.HasMaximalWeakTypeBound`: the bound
  `μ {x | s < sup_i ‖T i f x‖} ≤ (C * ‖f‖ / s) ^ q` for all `f` and all `s > 0`, with a constant
  `C ≥ 0` (a finite nonnegative real) and a real exponent `q`, computed in `[0, ∞]`.
* `MetaMathlibExt.IsMaximalSmallInMeasure`: the condition that `μ {x | s < sup_i ‖T i f x‖}` tends
  to `0` as `f` tends to `0`, for each `s > 0`. It follows from the previous bound if `q > 0`.
* `MetaMathlibExt.IsAELinearFamily.convergenceSubmodule`: for a family that is linear almost
  everywhere, the submodule of those `f` for which `T i f x` converges along a filter `l` for almost
  every `x`, when multiplication by each scalar is continuous on `F`.

## Main results

In each of these results the family is linear almost everywhere and satisfies the weak type bound
with a constant `C ≥ 0` and an exponent `q > 0`.

* `MetaMathlibExt.HasMaximalWeakTypeBound.isClosed_setOfPred_ae_exists_tendsto`: if `F` is complete,
  the set of those `f` for which `T i f x` converges for almost every `x` is closed.
* `MetaMathlibExt.HasMaximalWeakTypeBound.ae_exists_tendsto_of_dense`: if moreover this set is
  dense, it is all of `E`.
* `MetaMathlibExt.HasMaximalWeakTypeBound.ae_tendsto_Lp_of_dense`: if `E` is `L^p(μ; F)`, with
  `1 ≤ p ≤ ∞`, where `F` and `L^p(μ; F)` are modules over the same semiring `𝕜`, and `T i g → g`
  almost everywhere along `l` for all `g` in a dense subset, then `T i f → f` almost everywhere
  along the same filter `l` for every `f`. Here `F` need not be complete.

## Implementation notes

No measurability of `T i f` is assumed. A measure `μ` is defined on all sets as an outer measure,
and the estimates use only that it is monotone and countably subadditive.

Convergence may be along any filter on `ι`, without a countable base, and `ι` may be uncountable.
The proofs intersect countably many sets of full measure, but these are indexed by the tolerances
`1 / (n + 1)` for distances in `F`, not by indices or by members of the filter: for each tolerance,
almost every `x` satisfies a condition that holds eventually along the given filter. The supremum
over `i` and the linearity assumption already control all indices at once. When `ι` is countable,
linearity outside a null set for each `i` separately is enough: see
`MetaMathlibExt.IsAELinearFamily.of_countable`.

The scalars form an arbitrary semiring `𝕜` acting on `E` and `F`, and no compatibility between the
norms and the scalar multiplication is assumed. Only the definition of the submodule of convergence
and its membership lemma ask that multiplication by a fixed scalar be continuous on `F`.

The definition `MetaMathlibExt.HasMaximalWeakTypeBound` allows any real exponent `q`. The theorems
with the weak type bound assume `q > 0`, which is what makes the bound tend to `0` with `f`. When
`E` is an `L^p` space, `q` need not be related to `p`.

The proofs use the maximal bound only through `MetaMathlibExt.IsMaximalSmallInMeasure`. The two
closedness statements behind the main results are also stated with this weaker hypothesis, as
`MetaMathlibExt.IsMaximalSmallInMeasure.isClosed_setOfPred_ae_exists_tendsto` and
`MetaMathlibExt.IsMaximalSmallInMeasure.isClosed_setOfPred_ae_tendsto`. In that form the topology of
`E` only needs to be compatible with addition and negation, and the limit in the second statement
may be any operator that is additive almost everywhere and tends to `0` in measure at `0`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MetaMathlibExt

variable {X ι 𝕜 E F : Type*} {mX : MeasurableSpace X} {μ : Measure X} {l : Filter ι}

section Defs

variable [NormedAddCommGroup F]

/-- A family of operators `T i : E → X → F` is linear almost everywhere if, for all vectors `f`,
`g` and scalars `c`, the identities `T i (f + g) x = T i f x + T i g x` and
`T i (c • f) x = c • T i f x` hold for almost every `x`, simultaneously for all indices `i`. -/
structure IsAELinearFamily (𝕜 : Type*) [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module 𝕜 F]
    (T : ι → E → X → F) (μ : Measure X) : Prop where
  /-- Additivity, outside a null set that does not depend on the index. -/
  ae_map_add : ∀ f g, ∀ᵐ x ∂μ, ∀ i, T i (f + g) x = T i f x + T i g x
  /-- Homogeneity, outside a null set that does not depend on the index. -/
  ae_map_smul : ∀ (c : 𝕜) f, ∀ᵐ x ∂μ, ∀ i, T i (c • f) x = c • T i f x

/-- The maximal function of the operators `T i : E → X → F` satisfies a weak type bound with a
constant `C ≥ 0` (a finite nonnegative real) and a real exponent `q`: for every `f` in `E` and
every real `s > 0`, `μ {x | s < sup_i ‖T i f x‖} ≤ (C * ‖f‖ / s) ^ q`. Norms, the supremum and the
inequality are taken in `[0, ∞]`, and `μ` is applied to the set, which need not be measurable, as an
outer measure. -/
def HasMaximalWeakTypeBound [SeminormedAddCommGroup E] (T : ι → E → X → F) (C : ℝ≥0) (q : ℝ)
    (μ : Measure X) : Prop :=
  ∀ f, ∀ s : ℝ≥0, 0 < s → μ {x | (s : ℝ≥0∞) < ⨆ i, ‖T i f x‖ₑ} ≤ (C * ‖f‖ₑ / s) ^ q

/-- The maximal function of the operators `T i : E → X → F` is small in measure near `0`: for every
real `s > 0`, the measure of `{x | s < sup_i ‖T i f x‖}` tends to `0` as `f` tends to `0`. -/
def IsMaximalSmallInMeasure [Zero E] [TopologicalSpace E] (T : ι → E → X → F) (μ : Measure X) :
    Prop :=
  ∀ s : ℝ≥0, 0 < s → Tendsto (fun f ↦ μ {x | (s : ℝ≥0∞) < ⨆ i, ‖T i f x‖ₑ}) (𝓝 0) (𝓝 0)

/-- A weak type bound for the maximal function, with a constant `C ≥ 0` and a positive exponent,
implies that the maximal function is small in measure near `0`. -/
lemma HasMaximalWeakTypeBound.isMaximalSmallInMeasure [SeminormedAddCommGroup E]
    {T : ι → E → X → F} {C : ℝ≥0} {q : ℝ} (h : HasMaximalWeakTypeBound T C q μ) (hq : 0 < q) :
    IsMaximalSmallInMeasure T μ := by
  intro s hs
  have hs' : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ zero_le) fun f ↦ h f s hs
  have h1 : Tendsto (fun f : E ↦ ‖f‖ₑ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_eNorm (E := E)).tendsto 0
  have h2 : Tendsto (fun f : E ↦ C * ‖f‖ₑ / s) (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const
      (ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.coe_ne_top (r := C)))) (Or.inr hs')
  simpa [ENNReal.zero_rpow_of_pos hq] using h2.ennrpow_const q

end Defs

namespace IsAELinearFamily

variable [NormedAddCommGroup F] [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module 𝕜 F]
  {T : ι → E → X → F}

/-- Linear maps from `E` to the space of functions `X → F` form a family that is linear almost
everywhere. -/
lemma of_linearMap (T : ι → E →ₗ[𝕜] X → F) : IsAELinearFamily 𝕜 (fun i ↦ ⇑(T i)) μ where
  ae_map_add f g := by simp
  ae_map_smul c f := by simp

/-- If the index type is countable, it is enough to check linearity almost everywhere for each
operator separately. -/
lemma of_countable [Countable ι] (hadd : ∀ i f g, T i (f + g) =ᵐ[μ] T i f + T i g)
    (hsmul : ∀ i (c : 𝕜) f, T i (c • f) =ᵐ[μ] c • T i f) : IsAELinearFamily 𝕜 T μ where
  ae_map_add f g := ae_all_iff.2 fun i ↦ hadd i f g
  ae_map_smul c f := ae_all_iff.2 fun i ↦ hsmul i c f

/-- For a family that is linear almost everywhere, `T i f x = T i (f - g) x + T i g x` for almost
every `x`, simultaneously for all `i`. -/
lemma ae_eq_map_sub_add (hT : IsAELinearFamily 𝕜 T μ) (f g : E) :
    ∀ᵐ x ∂μ, ∀ i, T i f x = T i (f - g) x + T i g x := by
  simpa using hT.ae_map_add (f - g) g

variable [ContinuousConstSMul 𝕜 F]

/-- For a family of operators `T i : E → X → F` that is linear almost everywhere, with
multiplication by each scalar continuous on `F`, the submodule of those `f` for which `T i f x`
converges in `F` along the filter `l`, for almost every `x`. -/
def convergenceSubmodule (hT : IsAELinearFamily 𝕜 T μ) (l : Filter ι) : Submodule 𝕜 E where
  carrier := {f | ∀ᵐ x ∂μ, ∃ y, Tendsto (fun i ↦ T i f x) l (𝓝 y)}
  zero_mem' := by
    filter_upwards [hT.ae_map_add 0 0] with x hx
    have h0 (i) : T i 0 x = 0 := by simpa using hx i
    exact ⟨0, by simpa only [h0] using tendsto_const_nhds⟩
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, hT.ae_map_add f g] with x ⟨y, hy⟩ ⟨z, hz⟩ hx
    exact ⟨y + z, (hy.add hz).congr fun i ↦ (hx i).symm⟩
  smul_mem' c f hf := by
    filter_upwards [hf, hT.ae_map_smul c f] with x ⟨y, hy⟩ hx
    exact ⟨c • y, (hy.const_smul c).congr fun i ↦ (hx i).symm⟩

/-- Membership in the submodule of almost everywhere convergence. -/
@[simp]
lemma mem_convergenceSubmodule (hT : IsAELinearFamily 𝕜 T μ) {f : E} :
    f ∈ hT.convergenceSubmodule l ↔ ∀ᵐ x ∂μ, ∃ y, Tendsto (fun i ↦ T i f x) l (𝓝 y) :=
  Iff.rfl

end IsAELinearFamily

/-- A property holds almost everywhere if, for every `δ > 0`, it holds almost everywhere outside a
set of measure at most `δ`. -/
private lemma ae_of_forall_measure_le {P : X → Prop}
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∃ s : Set X, μ s ≤ δ ∧ ∀ᵐ x ∂μ, x ∉ s → P x) : ∀ᵐ x ∂μ, P x := by
  refine ae_iff.2 (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) zero_le)
  obtain ⟨s, hs, hP⟩ := h δ hδ
  rw [zero_add]
  refine (measure_mono_ae ?_).trans hs
  filter_upwards [hP] with x hx hPx
  exact by_contra fun hxs ↦ hPx (hx hxs)

section Small

variable [NormedAddCommGroup F] [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module 𝕜 F]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {T : ι → E → X → F}

/-- On a topological additive group `E`, if the maximal function is small in measure near `0`,
then for `s > 0`, `δ > 0` and all `g` close enough to `f`, the maximal function of `f - g` is at
most `s` outside a set of measure at most `δ`. -/
private lemma IsMaximalSmallInMeasure.eventually_measure_le (h : IsMaximalSmallInMeasure T μ)
    (f : E) {s : ℝ≥0} (hs : 0 < s) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ g in 𝓝 f, μ {x | (s : ℝ≥0∞) < ⨆ i, ‖T i (f - g) x‖ₑ} ≤ δ := by
  have hsub : Tendsto (fun g ↦ f - g) (𝓝 f) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := f)).sub (tendsto_id (x := 𝓝 f))
  exact ((h s hs).comp hsub).eventually (eventually_le_nhds hδ)

namespace IsMaximalSmallInMeasure

/-- Let `T i : E → X → F` be a family of operators that is linear almost everywhere, on a
topological additive group `E`, with values in a complete normed space `F`. If the maximal function
`x ↦ sup_i ‖T i f x‖` is small in measure for `f` near `0`, then the set of those `f` for which
`T i f x` converges along `l` for almost every `x` is closed. -/
theorem isClosed_setOfPred_ae_exists_tendsto [CompleteSpace F]
    (h : IsMaximalSmallInMeasure T μ) (hT : IsAELinearFamily 𝕜 T μ) (l : Filter ι) :
    IsClosed {f | ∀ᵐ x ∂μ, ∃ y, Tendsto (fun i ↦ T i f x) l (𝓝 y)} := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  -- For each `ε > 0`, almost every orbit is eventually within `ε` of some point.
  have key : ∀ n : ℕ, ∀ᵐ x ∂μ, ∃ y, ∀ᶠ i in l, edist (T i f x) y ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) + s = ((n : ℝ≥0∞) + 1)⁻¹ := by
      refine ⟨((n : ℝ≥0) + 1)⁻¹ / 2, by positivity, ?_⟩
      rw [← ENNReal.coe_add, add_halves, ENNReal.coe_inv (by positivity)]
      simp
    refine ae_of_forall_measure_le fun δ hδ ↦ ?_
    obtain ⟨g, hgconv, hg⟩ := ((mem_closure_iff_frequently.1 hf).and_eventually
      (h.eventually_measure_le f hs hδ)).exists
    refine ⟨_, hg, ?_⟩
    filter_upwards [hgconv, hT.ae_eq_map_sub_add f g] with x ⟨y, hy⟩ hx hxs
    refine ⟨y, ?_⟩
    filter_upwards [EMetric.tendsto_nhds.1 hy s (by exact_mod_cast hs)] with i hi
    have hi' : edist (T i f x) (T i g x) ≤ s := by
      rw [eDist_eq_eNorm_sub, hx i, add_sub_cancel_right]
      exact (le_iSup (fun i ↦ ‖T i (f - g) x‖ₑ) i).trans (not_lt.1 hxs)
    exact (edist_triangle _ (T i g x) _).trans (hs2 ▸ add_le_add hi' (le_of_lt hi))
  filter_upwards [ae_all_iff.2 key] with x hx
  refine CompleteSpace.complete (f := map (fun i ↦ T i f x) l) ?_
  refine EMetric.cauchy_iff.2 ⟨(NeBot.map hl _).ne, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.half_pos hε.ne').ne'
  obtain ⟨y, hy⟩ := hx n
  refine ⟨{z | edist z y ≤ ((n : ℝ≥0∞) + 1)⁻¹}, hy, fun z hz w hw ↦ ?_⟩
  have hn' : ((n : ℝ≥0∞) + 1)⁻¹ < ε / 2 := (ENNReal.inv_le_inv.2 le_self_add).trans_lt hn
  calc edist z w ≤ edist z y + edist w y := edist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hz.trans_lt hn') (hw.trans_lt hn')
    _ = ε := ENNReal.add_halves ε

/-- Let `T i : E → X → F` be a family of operators that is linear almost everywhere, on a
topological additive group `E`, with values in a normed additive group `F`, and let
`S : E → X → F` be additive almost everywhere. Suppose that
the maximal function `x ↦ sup_i ‖T i f x‖` is small in measure for `f` near `0`, and that
`S f` tends to `0` in measure as `f` tends to `0`. Then the set of those `f` for which
`T i f x` tends to `S f x` along `l` for almost every `x` is closed. Completeness of `F` is not
needed. -/
theorem isClosed_setOfPred_ae_tendsto (h : IsMaximalSmallInMeasure T μ)
    (hT : IsAELinearFamily 𝕜 T μ) {S : E → X → F}
    (hSadd : ∀ f g, S (f + g) =ᵐ[μ] S f + S g) (hS : TendstoInMeasure μ S (𝓝 0) 0)
    (l : Filter ι) :
    IsClosed {f | ∀ᵐ x ∂μ, Tendsto (fun i ↦ T i f x) l (𝓝 (S f x))} := by
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  have key : ∀ n : ℕ, ∀ᵐ x ∂μ, ∀ᶠ i in l, edist (T i f x) (S f x) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) + s + s = ((n : ℝ≥0∞) + 1)⁻¹ := by
      refine ⟨((n : ℝ≥0) + 1)⁻¹ / 3, by positivity, ?_⟩
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, add_thirds, ENNReal.coe_inv (by positivity)]
      simp
    have hs' : (0 : ℝ≥0∞) < s := by exact_mod_cast hs
    refine ae_of_forall_measure_le fun δ hδ ↦ ?_
    have hsub : Tendsto (fun g ↦ f - g) (𝓝 f) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := f)).sub (tendsto_id (x := 𝓝 f))
    have hSg : ∀ᶠ g in 𝓝 f, μ {x | (s : ℝ≥0∞) ≤ edist (S (f - g) x) 0} ≤ δ / 2 :=
      ((hS s hs').comp hsub).eventually (eventually_le_nhds (ENNReal.half_pos hδ.ne'))
    obtain ⟨g, hgconv, hg, hg'⟩ := ((mem_closure_iff_frequently.1 hf).and_eventually
      ((h.eventually_measure_le f hs (ENNReal.half_pos hδ.ne')).and hSg)).exists
    refine ⟨{x | (s : ℝ≥0∞) < ⨆ i, ‖T i (f - g) x‖ₑ} ∪ {x | (s : ℝ≥0∞) ≤ edist (S (f - g) x) 0},
      (measure_union_le _ _).trans ((add_le_add hg hg').trans (ENNReal.add_halves δ).le), ?_⟩
    have hSfg : S f =ᵐ[μ] S (f - g) + S g := by simpa using hSadd (f - g) g
    filter_upwards [hgconv, hT.ae_eq_map_sub_add f g, hSfg] with x hy hx hSx hxs
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hxs
    filter_upwards [EMetric.tendsto_nhds.1 hy s hs'] with i hi
    have hi' : edist (T i f x) (T i g x) ≤ s := by
      rw [eDist_eq_eNorm_sub, hx i, add_sub_cancel_right]
      exact (le_iSup (fun i ↦ ‖T i (f - g) x‖ₑ) i).trans hxs.1
    have hS' : edist (S g x) (S f x) ≤ s := by
      rw [edist_comm, eDist_eq_eNorm_sub, hSx, Pi.add_apply, add_sub_cancel_right]
      simpa using hxs.2.le
    exact (edist_triangle4 _ (T i g x) (S g x) _).trans
      (hs2 ▸ add_le_add (add_le_add hi' (le_of_lt hi)) hS')
  filter_upwards [ae_all_iff.2 key] with x hx
  refine EMetric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  filter_upwards [hx n] with i hi
  exact hi.trans_lt ((ENNReal.inv_le_inv.2 le_self_add).trans_lt hn)

end IsMaximalSmallInMeasure

end Small

namespace HasMaximalWeakTypeBound

variable [NormedAddCommGroup F] [Semiring 𝕜] [Module 𝕜 F] {C : ℝ≥0} {q : ℝ}

section Normed

variable [SeminormedAddCommGroup E] [Module 𝕜 E] {T : ι → E → X → F}

/-- Let `T i : E → X → F` be a family of operators that is linear almost everywhere, on a
seminormed space `E`, with values in a complete normed space `F`. If its maximal function satisfies
`μ {x | s < sup_i ‖T i f x‖} ≤ (C * ‖f‖ / s) ^ q` for all `f` and all `s > 0`, in `[0, ∞]`, with
`μ` as an outer measure, for a finite constant `C ≥ 0` and an exponent `q > 0`, then the set of
those `f` for which `T i f x` converges along `l` for almost every `x` is closed. If moreover
multiplication by each scalar is continuous on `F` (`ContinuousConstSMul 𝕜 F`), this set is the
carrier of `MetaMathlibExt.IsAELinearFamily.convergenceSubmodule`. -/
theorem isClosed_setOfPred_ae_exists_tendsto [CompleteSpace F] (h : HasMaximalWeakTypeBound T C q μ)
    (hq : 0 < q) (hT : IsAELinearFamily 𝕜 T μ) (l : Filter ι) :
    IsClosed {f | ∀ᵐ x ∂μ, ∃ y, Tendsto (fun i ↦ T i f x) l (𝓝 y)} :=
  (h.isMaximalSmallInMeasure hq).isClosed_setOfPred_ae_exists_tendsto hT l

/-- Let `T i : E → X → F` be a family of operators that is linear almost everywhere, on a
seminormed space `E`, with values in a complete normed space `F`. Suppose that its maximal function
satisfies `μ {x | s < sup_i ‖T i f x‖} ≤ (C * ‖f‖ / s) ^ q` for all `f` and all `s > 0`, in
`[0, ∞]`, with `μ` as an outer measure, for a finite constant `C ≥ 0` and an exponent `q > 0`. If
the set of those `g` for which
`T i g x` converges along `l` for almost every `x` is dense in `E`, then for every `f` in `E`,
`T i f x` converges along `l` for almost every `x`. -/
theorem ae_exists_tendsto_of_dense [CompleteSpace F] (h : HasMaximalWeakTypeBound T C q μ)
    (hq : 0 < q) (hT : IsAELinearFamily 𝕜 T μ)
    (hd : Dense {g | ∀ᵐ x ∂μ, ∃ y, Tendsto (fun i ↦ T i g x) l (𝓝 y)}) (f : E) :
    ∀ᵐ x ∂μ, ∃ y, Tendsto (fun i ↦ T i f x) l (𝓝 y) :=
  (h.isClosed_setOfPred_ae_exists_tendsto hq hT l).closure_subset (hd f)

end Normed

section Lp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Module 𝕜 (Lp F p μ)] {T : ι → Lp F p μ → X → F}

/-- Let `1 ≤ p ≤ ∞`, let `F` and `L^p(μ; F)` be modules over the same semiring `𝕜`, and let `T i`
be operators sending
`f ∈ L^p(μ; F)` to a function `X → F`, for a normed space `F`, not necessarily complete. Suppose
that the family is linear almost everywhere and that its maximal function satisfies
`μ {x | s < sup_i ‖T i f x‖} ≤ (C * ‖f‖ / s) ^ q` for all `f` and all `s > 0`, in `[0, ∞]`, with
`μ` as an outer measure, for a finite constant `C ≥ 0` and an exponent `q > 0`. If the set of those
`g ∈ L^p(μ; F)` for which
`T i g x` tends to `g x` along `l` for almost every `x` is dense in `L^p(μ; F)`, then for every
`f ∈ L^p(μ; F)`, `T i f x` tends to `f x` along `l` for almost every `x`. -/
theorem ae_tendsto_Lp_of_dense (h : HasMaximalWeakTypeBound T C q μ) (hq : 0 < q)
    (hT : IsAELinearFamily 𝕜 T μ)
    (hd : Dense {g : Lp F p μ | ∀ᵐ x ∂μ, Tendsto (fun i ↦ T i g x) l (𝓝 (g x))})
    (f : Lp F p μ) : ∀ᵐ x ∂μ, Tendsto (fun i ↦ T i f x) l (𝓝 (f x)) := by
  have hS : TendstoInMeasure μ (fun f : Lp F p μ ↦ (f : X → F)) (𝓝 0) 0 :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_id (x := 𝓝 (0 : Lp F p μ)))).congr_right
      (Lp.coeFn_zero F p μ)
  exact ((h.isMaximalSmallInMeasure hq).isClosed_setOfPred_ae_tendsto hT Lp.coeFn_add hS
    l).closure_subset (hd f)

end Lp

end HasMaximalWeakTypeBound

end MetaMathlibExt
