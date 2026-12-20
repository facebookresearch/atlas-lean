/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4FreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PARTITION INTO CLIQUES on K₄-free graphs belongs to NP

The vertex count `n` is binary, so even listing all isolated vertices can cost too much. Instead
of giving every vertex a block number, the certificate lists `n - K` edges `(v, r)` directing
vertices to representatives of their blocks. Every vertex not on the left represents itself.
Two left endpoints with the same representative must be adjacent. Conversely, from a partition
into at most `K` cliques we may leave extra vertices as singleton blocks to reach exactly `K`.

The verifier checks both edge lists with the GRAPH COLORING verifier, using vertex names as
colors. It detects a four-clique by testing pairs of input edges for all four cross edges.
Neither check enumerates the vertex set.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)
open PartitionIntoCliquesSparseCertificate

private abbrev Edges := List (ℕ × ℕ)

private def Cross (E : Edges) (e f : ℕ × ℕ) : Prop :=
  Joined E e.1 f.1 ∧ Joined E e.1 f.2 ∧ Joined E e.2 f.1 ∧ Joined E e.2 f.2

variable {n K : ℕ} {E R : Edges}

private theorem noCross_iff (hw : GraphColoring.WellFormed (n, E, n)) :
    (∀ e ∈ E, ∀ f ∈ E, ¬ Cross E e f) ↔ (Graph (n, E, K)).CliqueFree 4 := by
  constructor
  · intro h S hS
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hS.2
    have edge (u v : Fin n) (hu : u ∈ ({a, b, c, d} : Finset (Fin n)))
        (hv : v ∈ ({a, b, c, d} : Finset (Fin n))) (hne : u ≠ v) : Joined E u v :=
      joined_def.mpr (hS.1 hu hv hne).2
    have ac := edge a c (by simp) (by simp) hac
    have ad := edge a d (by simp) (by simp) had
    have bc := edge b c (by simp) (by simp) hbc
    have bd := edge b d (by simp) (by simp) hbd
    rcases joined_def.mp (edge a b (by simp) (by simp) hab) with ab | ba <;>
      rcases joined_def.mp (edge c d (by simp) (by simp) hcd) with cd | dc
    · exact h _ ab _ cd ⟨ac, ad, bc, bd⟩
    · exact h _ ab _ dc ⟨ad, ac, bd, bc⟩
    · exact h _ ba _ cd ⟨bc, bd, ac, ad⟩
    · exact h _ ba _ dc ⟨bd, bc, ad, ac⟩
  · rintro h ⟨a, b⟩ hab ⟨c, d⟩ hcd ⟨hac, had, hbc, hbd⟩
    let A : Fin n := ⟨a, (hw.2 _ hab).1⟩
    let B : Fin n := ⟨b, (hw.2 _ hab).2.1⟩
    let C : Fin n := ⟨c, (hw.2 _ hcd).1⟩
    let D : Fin n := ⟨d, (hw.2 _ hcd).2.1⟩
    have adj (u v : Fin n) (huv : Joined E u v) : (Graph (n, E, K)).Adj u v := by
      refine ⟨?_, joined_def.mp huv⟩
      rintro rfl
      exact (hw.2 _ ((joined_def.mp huv).elim id id)).2.2.1 rfl
    have ht : (Graph (n, E, K)).IsNClique 3 {B, C, D} :=
      SimpleGraph.is3Clique_triple_iff.mpr
        ⟨adj B C hbc, adj B D hbd, adj C D (joined_def.mpr (.inl hcd))⟩
    apply h _ (ht.insert (a := A) ?_)
    simpa using
      And.intro (adj A B (joined_def.mpr (.inl hab))) (And.intro (adj A C hac) (adj A D had))

/-! ### Checking the two lists on the input tapes -/

private abbrev Bits := List Bool

private def noCross (G a b : Bits) : Bool :=
  !(joined G (firstFrame a) (firstFrame b) && joined G (firstFrame a) (afterFrame b) &&
    joined G (afterFrame a) (firstFrame b) && joined G (afterFrame a) (afterFrame b))

private theorem cross_check {G : Bits} (he : bitDecode G = some E) :
    pairs noCross G G = true ↔ ∀ e ∈ E, ∀ f ∈ E, ¬ Cross E e f := by
  apply pairs_iff he
  rintro a b ⟨u, v⟩ ⟨r, s⟩ ha hb
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  obtain ⟨hr, hs⟩ := decode_pair_fields hb
  simp only [noCross, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
    joined_iff he, Option.some.inj hu, Option.some.inj hv, Option.some.inj hr, Option.some.inj hs,
    Cross, and_assoc]

/-! ### Polynomial running time -/

private theorem polyCrossCheck {G : Bits → Bits} (hg : IsPolyTime G) :
    IsPolyTime fun s => pairs noCross (G s) (G s) := by
  have hE := polyFirstFrame.comp polyFirstFrame
  have hu := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hv := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have hr := polyAfterFrame.comp polyFirstFrame
  have hs := polyAfterFrame.comp polyAfterFrame
  have hc : IsPolyTime fun s => noCross (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
      (afterFrame s) :=
    polyNotB (combine Bool.and (combine Bool.and (combine Bool.and
      (polyJoined hE hu hr) (polyJoined hE hu hs)) (polyJoined hE hv hr)) (polyJoined hE hv hs))
  exact polyPairs hc hg hg

-- The verifier behind `partitionIntoCliquesK4Free_mem_NP`.
private def verify : Bits × Bits → Bool := verifyWith fun G => pairs noCross G G

/-! ### The certificate length and NP membership -/

/-- **PARTITION INTO CLIQUES belongs to NP for K₄-free graphs.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesK4Free_mem_NP :
    partitionIntoCliquesK4FreeDec ∈ Cslib.Complexity.NP :=
  mem_NP_of_edgeCheck (P := fun i => (Graph i).CliqueFree 4) (ok := fun G => pairs noCross G G)
    polyCrossCheck (fun he hw => (cross_check he).trans (noCross_iff hw))
    (fun x i hx => by
      simp only [partitionIntoCliquesK4FreeDec, hx, decide_eq_true_eq]
      exact Iff.rfl)
    (fun x hx => by simp [partitionIntoCliquesK4FreeDec, hx])

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free
