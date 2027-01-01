/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.GrowthFunction
public import CSLibExt.MachineLearning.PACLearning.Natarajan
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Vector-valued growth functions

The growth function of a class of functions into a finite label type `β`:
the supremum, over `m`-element samples, of the number of distinct labelings
the class realizes on the sample. At `β = Bool` this is the growth function
of `CSLibExt.MachineLearning.PACLearning.GrowthFunction`.

The product and composition bounds are Exercises 20.3 and 20.4 of
Shalev-Shwartz and Ben-David, *Understanding Machine Learning: From Theory
to Algorithms*, Chapter 20; they are the counting steps of Theorem 20.6.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

variable {α β β₁ β₂ γ : Type*} [Fintype β]

open scoped Classical in
/-- The distinct labelings `s → β` realized by `C` on the finite sample `s`. -/
noncomputable def traceSetVec (C : ConceptClass α β) (s : Finset α) :
    Finset (s → β) :=
  Finset.univ.filter fun t => ∃ c ∈ C, ∀ x : s, t x = c x

/-- The vector-valued growth function: supremum of trace counts over
`m`-subsets of the domain. `0` when no `m`-subset exists. Per-sample
counts use `tracesCard`. -/
noncomputable def growthFunctionVec (C : ConceptClass α β) (m : ℕ) : ℕ :=
  sSup { tracesCard C s | (s : Finset α) (_ : s.card = m) }

/-- A labeling is a trace iff some concept in `C` realizes it. -/
@[simp] theorem mem_traceSetVec {C : ConceptClass α β} {s : Finset α}
    {t : s → β} :
    t ∈ traceSetVec C s ↔ ∃ c ∈ C, ∀ x : s, t x = c x := by
  classical
  simp [traceSetVec]

/-- Trace counts agree with `tracesCard`. -/
theorem traceSetVec_card_eq_tracesCard (C : ConceptClass α β) (s : Finset α) :
    (traceSetVec C s).card = tracesCard C s := by
  classical
  unfold traceSetVec tracesCard
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun x => (h x).symm⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun x => (h x).symm⟩

/-- Trace counts are bounded by the number of all labelings. -/
theorem traceSetVec_card_le (C : ConceptClass α β) (s : Finset α) :
    (traceSetVec C s).card ≤ (Fintype.card β) ^ s.card := by
  classical
  calc (traceSetVec C s).card ≤ Fintype.card (s → β) := Finset.card_le_univ _
    _ = (Fintype.card β) ^ s.card := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_coe]

/-- The trace count on any sample is bounded by the growth function. -/
theorem traceSetVec_card_le_growthFunctionVec (C : ConceptClass α β)
    (s : Finset α) :
    (traceSetVec C s).card ≤ growthFunctionVec C s.card := by
  rw [traceSetVec_card_eq_tracesCard]
  unfold growthFunctionVec
  refine le_csSup ?_ ⟨s, rfl, rfl⟩
  refine ⟨(Fintype.card β) ^ s.card, ?_⟩
  rintro k ⟨t, ht, rfl⟩
  rw [← ht, ← traceSetVec_card_eq_tracesCard]
  exact traceSetVec_card_le C t

/-- The growth function is bounded by `(card β) ^ m`. -/
theorem growthFunctionVec_le_pow (C : ConceptClass α β) (m : ℕ) :
    growthFunctionVec C m ≤ (Fintype.card β) ^ m := by
  unfold growthFunctionVec
  apply csSup_le'
  rintro k ⟨t, ht, rfl⟩
  rw [← ht, ← traceSetVec_card_eq_tracesCard]
  exact traceSetVec_card_le C t

/-- When an `m`-subset exists, the supremum is attained on one. -/
theorem exists_traceSetVec_card_eq_growthFunctionVec (C : ConceptClass α β)
    (m : ℕ) (hex : ∃ s0 : Finset α, s0.card = m) :
    ∃ s, s.card = m ∧ (traceSetVec C s).card = growthFunctionVec C m := by
  obtain ⟨s0, hs0⟩ := hex
  have hne : { tracesCard C t | (t : Finset α) (_ : t.card = m) }.Nonempty :=
    ⟨tracesCard C s0, s0, hs0, rfl⟩
  have hbdd : BddAbove { tracesCard C t | (t : Finset α) (_ : t.card = m) } := by
    refine ⟨(Fintype.card β) ^ m, ?_⟩
    rintro k ⟨t, ht, rfl⟩
    rw [← ht, ← traceSetVec_card_eq_tracesCard]
    exact traceSetVec_card_le C t
  have hmem := Nat.sSup_mem hne hbdd
  obtain ⟨s, hs, hcard⟩ := hmem
  refine ⟨s, hs, ?_⟩
  rw [traceSetVec_card_eq_tracesCard]
  exact hcard

/-- Larger samples realize at least as many traces. -/
theorem traceSetVec_card_mono {C : ConceptClass α β} {s t : Finset α}
    (hst : s ⊆ t) : (traceSetVec C s).card ≤ (traceSetVec C t).card := by
  refine Finset.card_le_card_of_surjOn (Finset.restrict₂ (π := fun _ => β) hst) ?_
  intro u hu
  obtain ⟨c, hc, hcu⟩ := mem_traceSetVec.mp hu
  exact ⟨fun y : t => c y, mem_traceSetVec.mpr ⟨c, hc, fun _ => rfl⟩,
    funext fun x => (hcu x).symm⟩

/-- The growth function is monotone in `m` wherever `m`-samples exist. -/
theorem growthFunctionVec_mono {C : ConceptClass α β} {k m : ℕ}
    (hkm : k ≤ m) (hex : ∃ s0 : Finset α, s0.card = m) :
    growthFunctionVec C k ≤ growthFunctionVec C m := by
  classical
  obtain ⟨s0, hs0⟩ := hex
  apply csSup_le'
  rintro _ ⟨t, ht, rfl⟩
  have hm : m ≤ (t ∪ s0).card := hs0.ge.trans (Finset.card_le_card Finset.subset_union_right)
  obtain ⟨s, hts, -, hs⟩ := Finset.exists_subsuperset_card_eq Finset.subset_union_left
    (ht.le.trans hkm) hm
  rw [← traceSetVec_card_eq_tracesCard, ← hs]
  exact (traceSetVec_card_mono hts).trans (traceSetVec_card_le_growthFunctionVec C s)

/-- At `β = Bool` this is the merged `growthFunction`. -/
theorem growthFunctionVec_bool_eq (C : ConceptClass α Bool) (m : ℕ) :
    growthFunctionVec C m = growthFunction C m := by
  classical
  have key (s : Finset α) : tracesCard C s = (traceFamily C s).card := by
    rw [← traceSetVec_card_eq_tracesCard]
    refine Finset.card_nbij (fun t => Finset.univ.filter fun x => t x = true) ?_ ?_ ?_
    · intro t ht
      obtain ⟨c, hc, htc⟩ := mem_traceSetVec.mp ht
      exact mem_traceFamily.mpr ⟨c, hc, fun x => by simp [htc x]⟩
    · intro t _ u _ h
      funext x
      apply Bool.eq_iff_iff.mpr
      simpa using Finset.ext_iff.mp h x
    · intro u hu
      obtain ⟨c, hc, hcu⟩ := mem_traceFamily.mp hu
      refine ⟨fun x : s => c x, mem_traceSetVec.mpr ⟨c, hc, fun _ => rfl⟩, ?_⟩
      exact Finset.ext fun x => by simpa using (hcu x).symm
  simp only [growthFunctionVec, growthFunction, key]

/-- The Cartesian product class (SSBD Exercise 20.3). -/
def prodClass (C₁ : ConceptClass α β₁) (C₂ : ConceptClass α β₂) :
    ConceptClass α (β₁ × β₂) :=
  {c | ∃ c₁ ∈ C₁, ∃ c₂ ∈ C₂, ∀ x, c x = (c₁ x, c₂ x)}

/-- The composition class (SSBD Exercise 20.4). -/
def compClass (C₁ : ConceptClass α γ) (C₂ : ConceptClass γ β) :
    ConceptClass α β :=
  {c | ∃ c₁ ∈ C₁, ∃ c₂ ∈ C₂, ∀ x, c x = c₂ (c₁ x)}

/-- Growth function of a product (SSBD Exercise 20.3). -/
theorem growthFunctionVec_prod_le [Fintype β₁] [Fintype β₂]
    (C₁ : ConceptClass α β₁) (C₂ : ConceptClass α β₂) (m : ℕ) :
    growthFunctionVec (prodClass C₁ C₂) m ≤
      growthFunctionVec C₁ m * growthFunctionVec C₂ m := by
  apply csSup_le'
  rintro _ ⟨s, hs, rfl⟩
  rw [← traceSetVec_card_eq_tracesCard, ← hs]
  refine le_trans ?_ (Nat.mul_le_mul (traceSetVec_card_le_growthFunctionVec C₁ s)
    (traceSetVec_card_le_growthFunctionVec C₂ s))
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_surjOn (fun p x => (p.1 x, p.2 x)) ?_
  intro t ht
  obtain ⟨c, ⟨c₁, hc₁, c₂, hc₂, hprod⟩, htc⟩ := mem_traceSetVec.mp ht
  refine ⟨(fun x : s => c₁ x, fun x : s => c₂ x), Finset.mk_mem_product ?_ ?_, ?_⟩
  · exact mem_traceSetVec.mpr ⟨c₁, hc₁, fun _ => rfl⟩
  · exact mem_traceSetVec.mpr ⟨c₂, hc₂, fun _ => rfl⟩
  · exact funext fun x => ((htc x).trans (hprod x)).symm

/-- Growth function of a composition (SSBD Exercise 20.4). The
intermediate type needs an `m`-sample: without one its growth value
is the supremum of the empty set of naturals, and the bound fails. -/
theorem growthFunctionVec_comp_le [Fintype γ]
    (C₁ : ConceptClass α γ) (C₂ : ConceptClass γ β) (m : ℕ)
    (hex : ∃ s0 : Finset γ, s0.card = m) :
    growthFunctionVec (compClass C₁ C₂) m ≤
      growthFunctionVec C₂ m * growthFunctionVec C₁ m := by
  classical
  apply csSup_le'
  rintro _ ⟨s, hs, rfl⟩
  rw [← traceSetVec_card_eq_tracesCard, mul_comm]
  -- For each inner trace, the outer trace only needs to label its image.
  let values (u : s → γ) := Finset.univ.image u
  calc
    _ ≤ ((traceSetVec C₁ s).sigma fun u => traceSetVec C₂ (values u)).card := by
        refine Finset.card_le_card_of_surjOn (fun p x =>
          p.2 ⟨p.1 x, Finset.mem_image_of_mem p.1 (Finset.mem_univ x)⟩) ?_
        intro t ht
        obtain ⟨c, ⟨c₁, hc₁, c₂, hc₂, hcomp⟩, htc⟩ := mem_traceSetVec.mp ht
        let u : s → γ := fun x => c₁ x
        refine ⟨⟨u, fun y : values u => c₂ y⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_traceSetVec.mpr ⟨c₁, hc₁, fun _ => rfl⟩
        · exact mem_traceSetVec.mpr ⟨c₂, hc₂, fun _ => rfl⟩
        · exact funext fun x => ((htc x).trans (hcomp x)).symm
    _ ≤ (traceSetVec C₁ s).card * growthFunctionVec C₂ m := by
        rw [Finset.card_sigma]
        refine Finset.sum_le_card_nsmul _ _ _ fun u _ => ?_
        refine (traceSetVec_card_le_growthFunctionVec C₂ (values u)).trans
          (growthFunctionVec_mono ?_ hex)
        exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe, hs])
    _ ≤ growthFunctionVec C₁ m * growthFunctionVec C₂ m := by
        rw [← hs]
        exact Nat.mul_le_mul_right _ (traceSetVec_card_le_growthFunctionVec C₁ s)

end Cslib.MachineLearning.PACLearning
