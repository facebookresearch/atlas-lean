/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.AdaptiveCutRun
public import MathlibExt.Combinatorics.UniversalCycles.LinkGridRule

/-!
# Inspecting a single recorded dyadic run without reselecting its words
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Active four-cohort indices.** At depth $j<L$ use one batch for each valid residue
modulo $2^{j+2}$; no batch is active at or beyond the terminal depth.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortex indexing)][glockKuhnLoOsthus2023]. -/
@[expose] public def cutStage (L j : ℕ) : Finset (ℕ × ℕ) :=
  if j < L then (Finset.range (2^(j+2))).image (Prod.mk j) else ∅

/-- **Assigned fine cohort.** For the batch $(j,h)$, its owners are those of $P$ with
key $h$ modulo $2^{j+2}$. An invalid residue gives an empty cohort.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortex indexing)][glockKuhnLoOsthus2023]. -/
@[expose] public def cutCohort {I : Type*} (P : Finset I) (key : I → ℕ) (i : ℕ × ℕ) :=
  dyadicBlock P key (i.1+2) i.2

/-- **Block read at a batch.** At offset $z$ from batch depth $j$, take vertices of
$Y$ with the batch residue truncated modulo $2^{j+z}$. The parent is offset zero.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortex indexing)][glockKuhnLoOsthus2023]. -/
@[expose] public def cutBlock {W : Type*} (Y : Finset W) (num : W → ℕ) (i : ℕ × ℕ) (z : ℕ) :=
  dyadicBlock Y num (i.1+z) (i.2 % (2^(i.1+z)))

/-- **Batch selected by a fixed owner.** At depth $j$ use its key modulo $2^{j+2}$.
This definition does not require the owner to be in the root population.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortex indexing)][glockKuhnLoOsthus2023]. -/
@[expose] public def ownerBatch {I : Type*} (key : I → ℕ) (j : ℕ) (i : I) : ℕ × ℕ :=
  (j,key i % 2^(j+2))

/-- **Retained cut data.** Store the physical state at every depth and the actual local
witnesses for the block sizes $|U_i|$ and owner cohorts $P_i$. Legality is separate.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cut records)][glockKuhnLoOsthus2023]. -/
public structure CutLedger {Z I W : Type*} (r : ℕ) (U : Z → Finset W) (P : Z → Finset I) where
  /-- **Block chart.** The physical embedding of the $|U_i|$ local letters.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here:
coordinates)][glockJoosKuhnOsthus2020]. -/
  chart : ∀ i, Fin (U i).card ↪ W
  /-- **Child coordinates.** The subset of the $|U_i|$ local letters selected for the child.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here:
coordinates)][glockJoosKuhnOsthus2020]. -/
  child : ∀ i, Finset (Fin (U i).card)
  /-- **Available physical host.** The recorded edges at depth $j$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here:
hypergraphs)][glockJoosKuhnOsthus2020]. -/
  state : ℕ → Finset (Finset W)
  /-- **Paired bulk.** At depth $j$, the inner faces per local owner in each batch.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link
paths)][glockJoosKuhnOsthus2020]. -/
  bulk : ℕ → ∀ i, ↥(P i) → Finset (Finset (Fin (U i).card))
  /-- **Ordinary rows.** At depth $j$, the owned forward and opposite physical words.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link
paths)][glockJoosKuhnOsthus2020]. -/
  rows : ℕ → ∀ i, Finset (CutRow r ↥(P i) W)

/-- **Exact accounting for retained cut data.** The charts map to the specified parent
and child. Starting at $G$, subtract exactly the recorded expenditures and certify each
local pass at degree bound $|U_i|/u$ on its actual live restriction.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cut bookkeeping)][glockKuhnLoOsthus2023]. -/
@[expose] public def CutLedger.Valid {Z I W : Type*} [DecidableEq W] {r : ℕ} {U : Z → Finset W}
    {P : Z → Finset I} (c : CutLedger r U P) (u L : ℕ) (stage : ℕ → Finset Z)
    (S Y : Z → Finset W) (x : I ↪ W) (orig : Finset (Finset W)) : Prop :=
  (∀ i, Finset.univ.image (c.chart i) = U i ∧ (c.child i).image (c.chart i) = S i) ∧
    c.state 0 = orig ∧ ∀ j < L, c.state (j+1) = c.state j \ (stage j).biUnion
      (fun i ↦ cutUsed r (c.chart i) (cohortTag x (P i)) (c.bulk j i) (c.rows j i)) ∧
      ∀ i ∈ stage j, TaggedCutPass r ((U i).card/u) (c.chart i) (cohortTag x (P i)) (c.child i)
        (Y i) (cohortCones r x (P i) (U i) ∩ c.state j) (cohortCones r x (P i) (S i))
        (c.bulk j i) (c.rows j i)

/-- **Reading the witnesses of a completed run.** A depth-$L$ physical run has one
ledger satisfying its exact accounting identities on all executed levels.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cut bookkeeping)][glockKuhnLoOsthus2023]. -/
public theorem read_cut_ledger {Z I W : Type*} [DecidableEq W] {r u L : ℕ}
    {stage : ℕ → Finset Z} {U S Y : Z → Finset W} {P : Z → Finset I} {x : I ↪ W}
    {G : Finset (Finset W)} (run : CohortCutRun r u L stage U S Y P x G) :
    ∃ c : CutLedger r U P, c.Valid u L stage S Y x G := by
  obtain ⟨g,s,H,B,R,go⟩ := run; exact ⟨⟨g,s,H,B,R⟩,go⟩

end MathlibExt.Combinatorics.UniversalCycles
