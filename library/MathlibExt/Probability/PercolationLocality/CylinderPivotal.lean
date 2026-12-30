/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CorrelationInequalities.InfiniteBK
public import MathlibExt.Probability.Percolation.SurfaceReassembly

/-! # Russo's formula with closed pivotal bonds for increasing finite-window events -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory Function
open scoped NNReal

variable {E : Type*} [DecidableEq E]

/-- **Closed pivotal event.** The coordinate $e$ is closed, and changing its state changes
whether the event occurs.

Source: Local definition for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
def closedPivotal (A : Set (ConfigSpace E)) (e : E) : Set (ConfigSpace E) :=
  {ω | IsPivotal e A ω} ∩ {ω | ω e = false}

private theorem pivotal_dep {A : Set (ConfigSpace E)} {F : Finset E}
    (hA : StatMech.DependsOn A (F : Set E)) (e : E) :
    StatMech.DependsOn {ω | IsPivotal e A ω} ((F.erase e : Finset E) : Set E) := by
  intro ω η h
  have hforce (b : Bool) : agreeOn (F : Set E) (update ω e b) (update η e b) := by
    intro z hz
    by_cases he : z = e
    · subst z; simp
    · simp only [update_of_ne he]; exact h _ (Finset.mem_erase.mpr ⟨he, hz⟩)
  change ((setOpen e ω ∈ A) ≠ (setClosed e ω ∈ A)) ↔ ((setOpen e η ∈ A) ≠ (setClosed e η ∈ A))
  unfold setOpen setClosed
  rw [propext (hA _ _ (hforce true)), propext (hA _ _ (hforce false))]

/-- **Measurability of a closed pivotal event.** For a finitely determined event on countably
many coordinates and a coordinate $e$ in its window, being closed and pivotal is measurable.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem measurableSet_closedPivotal [Countable E] {A : Set (ConfigSpace E)} {F : Finset E}
    (hA : StatMech.DependsOn A (F : Set E)) {e : E} (he : e ∈ F) :
    MeasurableSet (closedPivotal A e) := by
  apply StatMech.Percolation.measurableSet_of_dependsOn
    (F := F) (ih_indicator_dependsOn_of_event ?_)
  apply ih_dependsOn_inter ((pivotal_dep hA e).mono (Finset.erase_subset _ _))
  exact fun ω η h => (congrArg (· = false) (h e he)).symm.to_iff

private theorem fill_force (F : Finset E) (i : F) (η : ConfigSpace F) (b : Bool) :
    ih_fill F (update η i b) = update (ih_fill F η) i.val b := by
  funext j
  by_cases hj : j = i.val
  · subst j; simp [ih_fill, i.property]
  · rw [update_of_ne hj]
    by_cases hF : j ∈ F
    · have hne : (⟨j, hF⟩ : F) ≠ i := fun h => hj (congrArg Subtype.val h)
      simp [ih_fill, hF, update_of_ne hne]
    · simp [ih_fill, hF]

private theorem pivot_section (A : Set (ConfigSpace E)) (F : Finset E) (i : F) :
    ih_section {ω | IsPivotal i.val A ω} F = {η | IsPivotal i (ih_section A F) η} := by
  ext η
  simp only [ih_section, IsPivotal, setOpen, setClosed, Set.mem_ofPred_eq, fill_force]

/-- **Closed pivotal bonds and the cylinder derivative.** For an increasing event determined
by a finite set $F$ of coordinates in a countable Bernoulli product, the sum of the
probabilities of closed pivotal coordinates is $1-p$ times the derivative of the event
probability polynomial.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem closedPivotal_sum [Countable E] {A : Set (ConfigSpace E)} (F : Finset E)
    (hA : StatMech.DependsOn A (F : Set E)) (hi : IsIncreasing A) (p : ℝ≥0) (hp : p ≤ 1) :
    ∑ e ∈ F, (bernoulliProductMeasure (E := E) p hp).real (closedPivotal A e) =
      (1 - (p : ℝ)) * deriv (fun q => prob q (ih_section A F)) p := by
  classical
  let μ := bernoulliProductMeasure (E := E) p hp
  have hfalse (e : E) : μ.real {ω | ω e = false} = 1 - (p : ℝ) := by
    have heq : {ω : ConfigSpace E | ω e = false} = {ω | ω e = true}ᶜ := by ext ω; simp
    have hμ : μ.real Set.univ = 1 := by simp [Measure.real, μ]
    rw [heq, measureReal_compl, hμ]
    · exact congrArg (1 - ·) (StatMech.Percolation.coord_true_prob p hp e)
    · exact (show Measurable (fun ω : ConfigSpace E => ω e) from measurable_pi_apply e)
        (measurableSet_singleton true)
  have hF (e : E) : StatMech.DependsOn {ω : ConfigSpace E | ω e = false} ({e} : Set E) :=
    fun ω η he => (congrArg (· = false) (he e rfl)).symm.to_iff
  rw [deriv_prob_eq_sum_pivotalProb _ (ih_section_isIncreasing hi F), Finset.mul_sum,
    ← Finset.sum_coe_sort F]
  apply Finset.sum_congr rfl
  intro i _
  have hd := pivotal_dep hA i.val
  have hf := StatMech.Percolation.indep_cylinder_inf p hp _ _ (F.erase i.val) {i.val}
    (by simp) (ih_indicator_dependsOn_of_event hd)
    (by simpa using ih_indicator_dependsOn_of_event (hF i))
  have hprob : μ.real {ω | IsPivotal i.val A ω} = pivotalProb p (ih_section A F) i := by
    calc _ = μ.real (cylinder F (ih_section {ω | IsPivotal i.val A ω} F)) :=
           congrArg μ.real (ih_eq_cylinder_of_dependsOn F (hd.mono (Finset.erase_subset _ _)))
         _ = _ := by
           rw [realProb_cylinder, pivot_section, finiteRealProb_eq_prob]; rfl
  exact hf.trans (by change μ.real _ * μ.real _ = _; rw [hprob, hfalse, mul_comm])

/-- **Pivotality equation.** A bond $e$ is pivotal for an event $A$ when forcing $e$ open and
forcing it closed give different answers to membership in $A$.

Source: Local defining equation for the pivotal event in [H. Duminil-Copin and V. Tassion, *A new
proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness]. -/
add_decl_doc StatMech.IsPivotal.eq_1

/-- **Section on a finite bond window.** A configuration on $F$ lies in the section of $A$ when
its extension by the prescribed filling rule belongs to $A$.

Source: Local reduction to a finite product for the differential inequality of [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness]. -/
add_decl_doc StatMech.ih_section.eq_1

end MathlibExt.Probability.PercolationLocality
