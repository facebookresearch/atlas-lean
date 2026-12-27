/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.RealChabauty.Spacing
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-!
# The closed graph of lattice membership
-/

public noncomputable section

open Set Function Filter Topology
open scoped ENNReal Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace Topology.RealChabauty

local notation "C" => {H : Subgroup (Multiplicative ℝ) // IsClosed (H : Set (Multiplicative ℝ))}
attribute [local instance] chabautyTopology

lemma miss_open_of_graph {A : Type*} [TopologicalSpace A] {f : A → C}
    (g : IsClosed {p : A × ℝ | p.2 ∈ carrier (f p.1)}) (K : Set ℝ) (hc : IsCompact K) :
    IsOpen (f ⁻¹' misses K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let D : Set (A × K) := {p | p.2.val ∈ carrier (f p.1)}
  have cD : IsClosed D :=
    g.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have pr := isClosedMap_fst_of_compactSpace D cD
  have eq : f ⁻¹' misses K = (Prod.fst '' D)ᶜ := by
    ext a; change Disjoint _ _ ↔ _; rw [Set.disjoint_left]; constructor
    · rintro h ⟨⟨b, k⟩, mem, rfl⟩; exact h mem k.property
    · intro h x mem hx; exact h ⟨(a, ⟨x, hx⟩), mem, rfl⟩
  rw [eq]; exact pr.isOpen_compl

private lemma ratio_test (x : ℝ) {t : ℝ≥0∞} (z : t ≠ 0) (fin : t ≠ ∞) :
    x ∈ carrier (grid t) ↔ x / t.toReal ∈ range ((↑) : ℤ → ℝ) := by
  simp only [grid, z, ite_false, mem_lattice]; have nz := (ENNReal.toReal_pos z fin).ne'
  exact exists_congr fun n => (eq_div_iff nz).symm

/-- **Membership in a real lattice is closed jointly in the spacing and the point.**
In the product of the extended nonnegative line with the real line, the set of pairs
$(s, x)$ for which $x$ belongs to the subgroup marked by $s$ is closed, with zero spacing
marking the whole line and infinite spacing the zero subgroup.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′1x, 28.6x–28.9x, printed p. 151, for context on closed subgroups only.
This statement is derived here. -/
theorem spacing_incident : IsClosed {p : ℝ≥0∞ × ℝ | p.2 ∈ carrier (grid p.1)} := by
  apply isOpen_compl_iff.mp; apply isOpen_iff_mem_nhds.mpr; rintro ⟨s, x⟩ hx
  change x ∉ carrier (grid s) at hx
  have z : s ≠ 0 := by rintro rfl; exact hx (at_zero.symm ▸ (show x ∈ carrier line from trivial))
  by_cases fin : s = ∞
  · subst s; rw [at_infty] at hx; have nz : x ≠ 0 := hx
    have lo : ∀ᶠ p : ℝ≥0∞ × ℝ in 𝓝 (∞, x), ENNReal.ofReal (|x|+1) < p.1 :=
      continuousAt_fst (lt_mem_nhds ENNReal.ofReal_lt_top)
    have hi : ∀ᶠ p : ℝ≥0∞ × ℝ in 𝓝 (∞, x), |p.2| < |x|+1 :=
      continuous_abs.continuousAt.comp continuousAt_snd (gt_mem_nhds (show |x| < |x|+1 by linarith))
    have nonzero : ∀ᶠ p : ℝ≥0∞ × ℝ in 𝓝 (∞, x), p.2 ≠ 0 :=
      continuousAt_snd (isOpen_compl_singleton.mem_nhds nz)
    filter_upwards [lo, hi, nonzero] with p low high nn
    intro mem; change p.2 ∈ carrier (grid p.1) at mem
    by_cases top : p.1 = ∞
    · rw [top, at_infty] at mem; exact nn mem
    have pos : p.1 ≠ 0 := (lt_of_le_of_lt bot_le low).ne'
    simp only [grid, pos, ite_false] at mem
    have gap' := gap (ENNReal.toReal_pos pos top) mem nn
    have big := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top top).mpr low
    rw [ENNReal.toReal_ofReal (by positivity)] at big; linarith
  · have t : ContinuousAt ENNReal.toReal s := ENNReal.tendsto_toReal fin
    have ratio : ContinuousAt (fun p : ℝ≥0∞ × ℝ => p.2 / p.1.toReal) (s, x) :=
      ContinuousAt.div (f := fun p : ℝ≥0∞ × ℝ => p.2) (g := fun p => p.1.toReal)
        continuousAt_snd (show ContinuousAt (ENNReal.toReal ∘ Prod.fst) (s, x) from
          Filter.Tendsto.comp (g := ENNReal.toReal) (f := Prod.fst) t continuousAt_fst)
        (ENNReal.toReal_pos z fin).ne'
    have out := Real.isClosed_range_intCast.isOpen_compl.mem_nhds
      (mt (ratio_test x z fin).mpr hx)
    have nz : ∀ᶠ p : ℝ≥0∞ × ℝ in 𝓝 (s, x), p.1 ≠ 0 :=
      continuousAt_fst (isOpen_compl_singleton.mem_nhds z)
    have nt : ∀ᶠ p : ℝ≥0∞ × ℝ in 𝓝 (s, x), p.1 ≠ ∞ :=
      continuousAt_fst (isOpen_compl_singleton.mem_nhds fin)
    filter_upwards [ratio out, nz, nt] with p ho hp hq
    exact mt (ratio_test p.2 hp hq).mp ho

end Topology.RealChabauty
