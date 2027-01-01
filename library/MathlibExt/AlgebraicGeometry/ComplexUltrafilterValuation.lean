/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Ultrafilter

/-!
# Convergent germs in a complex ultrapower

Either a germ or its inverse takes values in the closed unit ball almost
everywhere. Compactness makes the convergent germs a valuation ring, with
residue map given by the complex limit.
-/

public noncomputable section

open Filter
open scoped Topology

namespace MathlibExt.AlgebraicGeometry.ComplexUltrafilter

variable {ι : Type} {u : Ultrafilter ι} {a b : ℂ} {x y : Germ (u : Filter ι) ℂ}

private lemma unique_limit (h : x.Tendsto (𝓝 a)) (k : x.Tendsto (𝓝 b)) : a = b := by
  induction x using Germ.inductionOn with
  | _ f => exact tendsto_nhds_unique (Germ.coe_tendsto.mp h) (Germ.coe_tendsto.mp k)

private lemma add_limit (h : x.Tendsto (𝓝 a)) (k : y.Tendsto (𝓝 b)) :
    (x + y).Tendsto (𝓝 (a + b)) := by
  induction x, y using Germ.inductionOn₂ with
  | _ f g => exact ((Germ.coe_tendsto.mp h).add (Germ.coe_tendsto.mp k)).germ_tendsto

private lemma mul_limit (h : x.Tendsto (𝓝 a)) (k : y.Tendsto (𝓝 b)) :
    (x * y).Tendsto (𝓝 (a * b)) := by
  induction x, y using Germ.inductionOn₂ with
  | _ f g => exact ((Germ.coe_tendsto.mp h).mul (Germ.coe_tendsto.mp k)).germ_tendsto

private lemma exists_limit (f : ι → ℂ) (h : ∀ᶠ i in (u : Filter ι), ‖f i‖ ≤ 1) :
    ∃ a : ℂ, (f : Germ (u : Filter ι) ℂ).Tendsto (𝓝 a) := by
  have hm : (u.map f : Filter ℂ) ≤ 𝓟 (Metric.closedBall 0 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact h.mono fun i hi ↦ Metric.mem_closedBall.mpr (by rwa [dist_zero_right])
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds _ hm
  exact ⟨a, Germ.coe_tendsto.mpr ha⟩

variable (u) in
/-- The valuation subring of the complex ultrapower consisting of germs with a finite limit. -/
@[expose] def convergentGerms : ValuationSubring (Germ (u : Filter ι) ℂ) where
  carrier := {x | ∃ a : ℂ, x.Tendsto (𝓝 a)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, add_limit ha hb⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, mul_limit ha hb⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    induction x using Germ.inductionOn with
    | _ f => exact ⟨-a, (Germ.coe_tendsto.mp ha).neg.germ_tendsto⟩
  mem_or_inv_mem' x := by
    induction x using Germ.inductionOn with
    | _ f =>
      rcases u.em (fun i ↦ ‖f i‖ ≤ 1) with h | h
      · exact Or.inl (exists_limit f h)
      · refine Or.inr (exists_limit (fun i ↦ (f i)⁻¹) (h.mono fun i hi ↦ ?_))
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_not_ge hi)

private lemma has_limit (x : convergentGerms u) : ∃ a : ℂ, x.val.Tendsto (𝓝 a) := x.property

variable (u) in
/-- The residue homomorphism obtained by taking limits along the ultrafilter. -/
def standardPart : convergentGerms u →+* ℂ where
  toFun x := (has_limit x).choose
  map_zero' := unique_limit (has_limit (0 : convergentGerms u)).choose_spec tendsto_const_nhds
  map_one' := unique_limit (has_limit (1 : convergentGerms u)).choose_spec tendsto_const_nhds
  map_add' x y := unique_limit (has_limit (x + y)).choose_spec
    (add_limit (has_limit x).choose_spec (has_limit y).choose_spec)
  map_mul' x y := unique_limit (has_limit (x * y)).choose_spec
    (mul_limit (has_limit x).choose_spec (has_limit y).choose_spec)

/-- Each convergent germ tends to its standard part. -/
theorem tendsto_standardPart (x : convergentGerms u) :
    x.val.Tendsto (𝓝 (standardPart u x)) := (has_limit x).choose_spec

/-- Any prescribed complex limit is the standard part. -/
theorem standardPart_eq (x : convergentGerms u) (h : x.val.Tendsto (𝓝 a)) :
    standardPart u x = a := unique_limit (tendsto_standardPart x) h

instance instIsLocalHomStandardPart : IsLocalHom (standardPart u) := by
  apply IsLocalHom.of_surjective
  intro a
  have h : (↑(fun _ : ι ↦ a) : Germ (u : Filter ι) ℂ).Tendsto (𝓝 a) := tendsto_const_nhds
  exact ⟨⟨_, ⟨a, h⟩⟩, standardPart_eq _ h⟩

end MathlibExt.AlgebraicGeometry.ComplexUltrafilter
