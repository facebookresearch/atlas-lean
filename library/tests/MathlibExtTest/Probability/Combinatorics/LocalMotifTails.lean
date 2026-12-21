/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Combinatorics.LocalMotifTails

/-!
# Tests for local motif tails with a single candidate
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.RootedExtension
open Real (exp)
open ProbabilityTheory.PoissonBinomial (rate)

namespace MathlibExtTest.LocalMotifTails

private abbrev Vertex := Fin 1 ⊕ Fin 1
private abbrev Graph := Vertex → Vertex → Bool
private def core : Core 1 := fun _ => false
private def outgoing : Profile 1 := fun a => !a.1

-- The single labelled edge from core to candidate is accepted, but its reversal is not.
example : outgoing ∈ rootedProfiles core core outgoing := by decide
example : (fun a => a.1) ∉ rootedProfiles core core outgoing := by decide

-- One outside vertex needs no extra independence assumption, even after conditioning.
example (μ : Measure Graph) [IsProbabilityMeasure μ]
    (h : iIndepSet (fun e : {e : Vertex × Vertex // e.1 ≠ e.2} =>
      {G : Graph | G e.val.1 e.val.2 = true}) μ) :
    let Z := fun G => readSite (Equiv.refl Vertex) G
    let A := {G | ∃ f : Equiv.Perm (Fin 1), ∀ a b, arc (Z G).1 a b = arc core (f a) (f b)}
    let B := fun G => rootedProfiles (Z G).1 core outgoing
    let p := μ[|A].real {G | (Z G).2 0 ∈ B G}
    ∀ t : ℝ, 0 < t → 0 < p →
      μ.real (A ∩ {G | t ≤ excess p (extensionCount (B G) (Z G).2)}) ≤
        μ.real A * (prefactor p t * exp (-rate p t)) := by
  have hi (A : Set Graph) (E : Fin 1 → Set Graph) (hc : μ A ≠ 0) : iIndepSet E μ[|A] := by
    have := cond_isProbabilityMeasure hc
    exact iIndepSets.iIndepSet_of_mem (π := fun _ => Set.univ) (fun _ => Set.mem_univ _)
      (fun _ => .of_discrete) iIndepSets.of_subsingleton
  have ht := (local_and_global_motif_tail_bounds μ h (fun _ : Unit => Equiv.refl Vertex)
    core outgoing (fun _ => hi _ _)).2.1 ()
  simpa only [Fin.sum_univ_one] using ht

end MathlibExtTest.LocalMotifTails
