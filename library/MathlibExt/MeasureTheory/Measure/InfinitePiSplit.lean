/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.InfinitePi

/-!
# Splitting an infinite product measure

Restricting an independent family to the indices satisfying a predicate and to their complement
gives a pair whose law is the product of the two marginal laws.
-/

namespace MeasureTheory.Measure

open Set MeasurableSpace ProbabilityTheory

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

private theorem infinitePi_disjoint_cylinder
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {s t : Finset ι} {S : Set (Π i : s, X i)} {T : Set (Π i : t, X i)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint s t) :
    Measure.infinitePi μ (cylinder s S ∩ cylinder t T)
      = Measure.infinitePi μ (cylinder s S) * Measure.infinitePi μ (cylinder t T) := by
  have hind : iIndepFun (fun i (ω : Π i, X i) => ω i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (𝓧 := X) (X := fun _ x => x) (fun i => measurable_id)
  exact
    (hind.indepFun_finset s t hd (fun e => measurable_pi_apply e)).measure_inter_preimage_eq_mul
      S T hS hT
omit [∀ i, MeasurableSpace (X i)] in
private theorem projP_preimage_cylinder (p : ι → Prop) (s : Finset (Subtype p))
    (S : Set (Π j : s, X ((j : Subtype p) : ι))) :
    (fun (ω : Π i, X i) (j' : Subtype p) => ω (j' : ι)) ⁻¹' (cylinder s S)
      = cylinder (s.map (Function.Embedding.subtype p))
          ((fun (y : Π i : s.map (Function.Embedding.subtype p), X (i : ι)) (j : s) =>
              y ⟨((j : Subtype p) : ι),
                by rw [Finset.mem_map]; exact ⟨(j : Subtype p), j.2, rfl⟩⟩) ⁻¹' S) := by
  ext ω; simp only [Set.mem_preimage, mem_cylinder]; rfl

/-- Splitting the coordinates according to a predicate takes an infinite product probability
measure to the product of the two corresponding marginal measures. -/
public theorem infinitePi_map_piEquivPiSubtypeProd
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p] :
    (Measure.infinitePi μ).map (MeasurableEquiv.piEquivPiSubtypeProd X p)
      = (Measure.infinitePi (fun j : Subtype p => μ (j : ι))).prod
          (Measure.infinitePi (fun j : {i // ¬ p i} => μ (j : ι))) := by
  classical
  symm
  refine Measure.prod_eq_generateFrom generateFrom_measurableCylinders
    generateFrom_measurableCylinders isPiSystem_measurableCylinders isPiSystem_measurableCylinders
    ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, fun _ => by simp,
      by rw [iUnion_const]⟩
    ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, fun _ => by simp,
      by rw [iUnion_const]⟩
    ?_
  intro A hA B hB
  rw [mem_measurableCylinders] at hA hB
  obtain ⟨s₁, S₁, hS₁, rfl⟩ := hA
  obtain ⟨s₂, S₂, hS₂, rfl⟩ := hB
  rw [Measure.map_apply (MeasurableEquiv.piEquivPiSubtypeProd X p).measurable
    ((MeasurableSet.cylinder _ hS₁).prod (MeasurableSet.cylinder _ hS₂))]
  have hpre : (MeasurableEquiv.piEquivPiSubtypeProd X p) ⁻¹' (cylinder s₁ S₁ ×ˢ cylinder s₂ S₂)
      = ((fun (ω : Π i, X i) (j : Subtype p) => ω (j : ι)) ⁻¹' (cylinder s₁ S₁)) ∩
        ((fun (ω : Π i, X i) (j : {i // ¬ p i}) => ω (j : ι)) ⁻¹' (cylinder s₂ S₂)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff]
    rfl
  rw [hpre, projP_preimage_cylinder p s₁ S₁,
    projP_preimage_cylinder (fun i => ¬ p i) s₂ S₂]
  rw [infinitePi_disjoint_cylinder μ (?_) (?_) (?_)]
  · congr 1
    · rw [← projP_preimage_cylinder p s₁ S₁,
        ← Measure.map_apply (by fun_prop) (MeasurableSet.cylinder _ hS₁),
        Measure.map_infinitePi_infinitePi_of_inj (f := (Subtype.val : Subtype p → ι))
          Subtype.val_injective]
    · rw [← projP_preimage_cylinder (fun i => ¬ p i) s₂ S₂,
        ← Measure.map_apply (by fun_prop) (MeasurableSet.cylinder _ hS₂),
        Measure.map_infinitePi_infinitePi_of_inj (f := (Subtype.val : {i // ¬ p i} → ι))
          Subtype.val_injective]
  · exact (by fun_prop : Measurable _) hS₁
  · exact (by fun_prop : Measurable _) hS₂
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    rw [Finset.mem_map] at ha1 ha2
    obtain ⟨j1, _, rfl⟩ := ha1
    obtain ⟨j2, _, hj2⟩ := ha2
    change (j2 : ι) = (j1 : ι) at hj2
    exact j2.2 (hj2 ▸ j1.2)

end MeasureTheory.Measure
