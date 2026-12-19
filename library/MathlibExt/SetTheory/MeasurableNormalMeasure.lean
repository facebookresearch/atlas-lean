/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.Cardinal.LargeCardinal.Measurable
public import MathlibExt.SetTheory.Ultrafilter.Normal
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Measurable cardinals and normal measures

A nonprincipal, cardinal-complete ultrafilter witnessing measurability can be transported to
the initial ordinal and normalized. Countable completeness makes comparison of functions
modulo the ultrafilter well-founded. A minimal function with no fiber in the ultrafilter
pushes it forward to a normal, nonprincipal ultrafilter and preserves cardinal completeness.
Conversely, normality and nonprincipality exclude finite and countable initial ordinals.

## Main results

* `MathlibExt.SetTheory.MeasurableNormalMeasureWanted.isMeasurable_iff_exists_normal_measure`
  characterizes measurable cardinals by normal, nonprincipal, cardinal-complete ultrafilters.

The private helpers
`MathlibExt.SetTheory.MeasurableNormalMeasureWanted.comparison_wellFounded`,
`MathlibExt.SetTheory.MeasurableNormalMeasureWanted.exists_normal_map`, and
`MathlibExt.SetTheory.MeasurableNormalMeasureWanted.uncountable_of_normal` establish the
well-founded comparison, normalization, and uncountability steps, respectively.

## References

* P. Koepke, *Set Theory*, winter semester 2018/19, §21, Theorem 176 (with Lemmas 170,
  172 and 174 and Definitions 171 and 175).
* K. J. Williams, *Math 655 lecture notes, Part 1.1: Measurable cardinals* (2019),
  Definition 6, Exercises 42 and 43 and the paragraph after them.
-/

@[expose] public section

open Filter Cardinal Set

namespace MathlibExt.SetTheory.MeasurableNormalMeasureWanted

universe u

private theorem comparison_wellFounded {α β : Type u} [LT β] [WellFoundedLT β]
    (U : Ultrafilter α) [CountableInterFilter (U : Filter α)] :
    WellFounded (fun f g : α → β ↦ ∀ᶠ i in U, f i < g i) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨i, hi⟩ := (eventually_countable_forall.mpr hf).exists
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt : WellFounded ((· < ·) : β → β → Prop))).false
      ⟨fun n ↦ f n i, hi⟩
private theorem exists_normal_map {α : Type u} [LT α] [WellFoundedLT α]
    (U : Ultrafilter α) [CountableInterFilter (U : Filter α)]
    (hU : (U : Filter α) ≤ cofinite) :
    ∃ f : α → α, (U.map f).IsNormal ∧ (U.map f : Filter α) ≤ cofinite := by
  classical
  let S : Set (α → α) := {f | ∀ a, ¬∀ᶠ i in U, f i = a}
  have hS : S.Nonempty := by
    refine ⟨id, fun a ↦ ?_⟩
    exact Ultrafilter.eventually_not.mp (hU (eventually_cofinite_ne a))
  obtain ⟨f, hf, hmin⟩ := (comparison_wellFounded U).has_min S hS
  refine ⟨f, ?_, le_cofinite_iff_eventually_ne.mpr fun a ↦ ?_⟩
  · intro h hh
    have hcomp : (fun i ↦ h (f i)) ∉ S := fun hc ↦ hmin _ hc hh
    change ¬(∀ a, ¬∀ᶠ i in U, h (f i) = a) at hcomp
    push Not at hcomp
    exact hcomp
  · exact Ultrafilter.eventually_not.mpr (hf a)
private theorem uncountable_of_normal {κ : Cardinal.{u}}
    (U : Ultrafilter κ.ord.ToType) (hN : U.IsNormal)
    (hU : (U : Filter κ.ord.ToType) ≤ cofinite) : ℵ₀ < κ := by
  classical
  by_contra hκ
  rcases lt_or_eq_of_le (not_lt.mp hκ) with hκ | rfl
  · have : Finite κ.ord.ToType :=
      Cardinal.mk_lt_aleph0_iff.mp ((Cardinal.mk_ord_toType κ).trans_lt hκ)
    exact (NeBot.ne (inferInstance : NeBot (U : Filter κ.ord.ToType)))
      (le_bot_iff.mp (hU.trans_eq cofinite_eq_bot))
  · obtain ⟨e⟩ : Nonempty (((· < ·) : (aleph0 : Cardinal.{u}).ord.ToType → _ → Prop) ≃r
        ((· < ·) : ℕ → ℕ → Prop)) :=
      Ordinal.lift_type_eq.{u, 0, 0}.mp (by simp)
    have hne : ∀ᶠ i in U, e i ≠ 0 := by
      filter_upwards [hU (eventually_cofinite_ne (e.symm 0))] with i hi
      intro hz
      apply hi
      apply e.injective
      simpa using hz
    obtain ⟨γ, hγ⟩ := hN (fun i ↦ e.symm (e i - 1)) (by
      filter_upwards [hne] with i hi
      apply e.map_rel_iff.mp
      simpa using Nat.sub_one_lt hi)
    have hfin : {i | e.symm (e i - 1) = γ}.Finite := by
      apply ((Set.finite_le_nat (e γ + 1)).preimage e.injective.injOn).subset
      intro i hi
      have heq := congrArg e hi
      simp only [e.apply_symm_apply] at heq
      change e i ≤ e γ + 1
      omega
    exact (Ultrafilter.compl_notMem_iff.mpr hγ) (hU hfin.compl_mem_cofinite)

/-- **Measurable cardinal if and only if normal measure.** An uncountable cardinal `κ` is
measurable (`MetaMathlibExt.IsMeasurable`, which includes `ℵ₀ < κ`) if and only if it carries
a normal measure: a normal (`Ultrafilter.IsNormal`), nonprincipal (`≤ Filter.cofinite`),
`κ`-complete (`CardinalInterFilter`) ultrafilter on `κ.ord.ToType`, the initial ordinal of
cardinality `κ` with its ordinal order. Principal ultrafilters are normal too, so the measure
must be nonprincipal.
Sources: P. Koepke, *Set Theory*, winter semester 2018/19, §21, Theorem 176 (with Lemmas 170,
172 and 174 and Definitions 171 and 175); K. J. Williams, *Math 655 lecture notes, Part 1.1:
Measurable cardinals* (2019), Definition 6, Exercises 42 and 43 and the paragraph after them. -/
public theorem isMeasurable_iff_exists_normal_measure {κ : Cardinal.{u}} :
    MetaMathlibExt.IsMeasurable κ ↔
      ∃ U : Ultrafilter κ.ord.ToType,
        U.IsNormal ∧
          (U : Filter κ.ord.ToType) ≤ Filter.cofinite ∧
          CardinalInterFilter (U : Filter κ.ord.ToType) κ := by
  classical
  constructor
  · rintro ⟨hκ, I, hI, U, hcomplete, hcofinite⟩
    have : CardinalInterFilter (U : Filter I) κ := hcomplete
    let e : I ≃ κ.ord.ToType :=
      (Cardinal.eq.mp (hI.trans (Cardinal.mk_ord_toType κ).symm)).some
    let V := U.map e
    have : CardinalInterFilter (V : Filter κ.ord.ToType) κ := by
      change CardinalInterFilter (Filter.map e (U : Filter I)) κ
      infer_instance
    have hV : (V : Filter κ.ord.ToType) ≤ cofinite :=
      e.injective.tendsto_cofinite.mono_left hcofinite
    have : CountableInterFilter (V : Filter κ.ord.ToType) :=
      CardinalInterFilter.toCountableInterFilter (V : Filter κ.ord.ToType) hκ
    obtain ⟨f, hnormal, hnonprincipal⟩ := exists_normal_map V hV
    refine ⟨V.map f, hnormal, hnonprincipal, ?_⟩
    change CardinalInterFilter (Filter.map f (V : Filter κ.ord.ToType)) κ
    infer_instance
  · rintro ⟨U, hnormal, hcofinite, hcomplete⟩
    exact ⟨uncountable_of_normal U hnormal hcofinite, κ.ord.ToType,
      Cardinal.mk_ord_toType κ, U, hcomplete, hcofinite⟩

end MathlibExt.SetTheory.MeasurableNormalMeasureWanted
