/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OrdinalTail.Slices
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# Extending across the terminal face
-/

public noncomputable section

open Set Function Filter Ordinal Order Topology Cardinal
open scoped Topology Cardinal Ordinal
namespace Topology.OrdinalTail

universe u v w
variable {o : Ordinal.{u}}

open unitInterval
variable {K : Type v} [TopologicalSpace K]

abbrev includeFace (p : Iio o × K) : Iic o × K := (inc p.1, p.2)
lemma include_cont : Continuous (includeFace (o := o) (K := K)) := inc_cont.prodMap continuous_id
lemma include_dense (lim : IsSuccLimit o) : DenseRange (includeFace (o := o) (K := K)) :=
  (dense_inc lim).prodMap (denseRange_id (X := K))

/-- **A stabilized metric observation has a unique extension across the endpoint face.**
For an ordinal of uncountable cofinality and a compact parameter $K$, a continuous map from
$[0, \lambda)\times K$ to a metric space admits a unique continuous extension to
$[0, \lambda]\times K$. On the added face this extension reads the original slice at a single
ordinal cutoff which also works for every later slice.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem extend_metric {M : Type*} [MetricSpace M] [CompactSpace K] (cof : ℵ₀ < o.cof)
    (f : C(Iio o × K, M)) : ∃ a : Iio o, ∃ F : C(Iic o × K, M),
    (∀ x, F (includeFace x) = f x) ∧ (∀ x ≥ a, ∀ k, F (tip o, k) = f (x, k)) ∧
    ∀ G : C(Iic o × K, M), (∀ x, G (includeFace x) = f x) → G = F := by
  obtain ⟨a, fix⟩ := uniform_cutoff cof f
  let F : C(Iic o × K, M) := ⟨_, f.continuous.comp ((clamp_cont a).prodMap continuous_id)⟩
  have core (p : Iio o × K) : F (includeFace p) = f p := by
    rcases p with ⟨x, k⟩; change f (clamp a (inc x), k) = f (x, k)
    rcases le_total x a with le | le
    · have e : clamp a (inc x) = x := Subtype.ext (min_eq_left le); rw [e]
    · have e : clamp a (inc x) = a := Subtype.ext (min_eq_right le); rw [e]; exact (fix x le k).symm
  refine ⟨a, F, core, ?_, ?_⟩
  · intro x hx k; change f (clamp a (tip o), k) = _
    have e : clamp a (tip o) = a := Subtype.ext (min_eq_right a.property.le)
    rw [e]; exact (fix x hx k).symm
  · intro G h; apply ContinuousMap.coe_injective; apply G.continuous.ext_on
      (include_dense (one_lt_cof_iff.mp (one_lt_aleph0.trans cof))) F.continuous
    rintro _ ⟨x, rfl⟩; exact (h x).trans (core x).symm

lemma cap_compact (o : Ordinal) : CompactSpace (Iic o) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : Ordinal)) (b := o))
attribute [local instance] cap_compact

variable [CompactSpace K] [T2Space K]
abbrev comparison (o : Ordinal.{u}) (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    StoneCech (Iio o × K) → Iic o × K := stoneCechExtend include_cont

lemma cmp_unit (p : Iio o × K) : comparison o K (stoneCechUnit p) = includeFace p :=
  stoneCechExtend_stoneCechUnit ..
lemma cmp_cont : Continuous (comparison o K) := continuous_stoneCechExtend _
lemma cmp_onto (lim : IsSuccLimit o) : Surjective (comparison o K) := by
  intro q; have cl : IsClosed (range (comparison o K)) := isCompact_range cmp_cont |>.isClosed
  have sub : range (includeFace (o := o) (K := K)) ⊆ range (comparison o K) := by
    rintro _ ⟨p, rfl⟩; exact ⟨stoneCechUnit p, cmp_unit p⟩
  exact cl.closure_subset_iff.mpr sub (include_dense lim q)

lemma cmp_inj (cof : ℵ₀ < o.cof) : Injective (comparison o K) := by
  intro x y same; by_contra ne
  obtain ⟨g, c, gx, gy⟩ := CompletelyRegularSpace.completely_regular x {y} isClosed_singleton ne
  let f : C(Iio o × K, I) := ⟨g ∘ stoneCechUnit, c.comp continuous_stoneCechUnit⟩
  obtain ⟨_, F, extn, _, _⟩ := extend_metric cof f
  have eq : g = F ∘ comparison o K := stoneCech_hom_ext c (F.continuous.comp cmp_cont) (by
    funext p; exact (show F (comparison o K (stoneCechUnit p)) = g (stoneCechUnit p) by
      rw [cmp_unit]; exact extn p).symm)
  have gy' : g y = 1 := gy (mem_singleton y)
  exact zero_ne_one (α := I) (gx.symm.trans ((congrFun eq x).trans ((congrArg F same).trans
    ((congrFun eq y).symm.trans gy'))))

end Topology.OrdinalTail
