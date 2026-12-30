/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TrackingPath
public import MathlibExt.Combinatorics.FourFiveColouring.DisjointPairEnvelope
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! On a single high-probability set of full tables all local measurements hold, the past
blocker approximations hold, and the simultaneous shared-mark corrections are small. -/

@[expose] public section

namespace FourFiveColouring

namespace TrackingPath

open Finset FiniteNibble MeasuredRound MarkedTriangleIncidence AlternatingSquare
open HistoricalEnvelope HistoryUnion OneRoundMarginal unitInterval

/-- **Selections before a round.** At time $t$ take the old matching in the process started from
the catalogue $B$ on the supplied Boolean table, with no dummy deletions.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable abbrev Old {V C : Type*} [DecidableEq V] [DecidableEq C] {T : ℕ}
    (B : Finset (E V C)) (ω : E V C → Fin T → Bool) (t : ℕ) :=
  (state (chart V C).support (system B) B (fun _ => ∅) ω t).1
/-- **Available catalogue at a given time.** At time $t$ take the available component of the state
started from $B$ with no dummy deletions.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable abbrev Pool {V C : Type*} [DecidableEq V] [DecidableEq C] {T : ℕ}
    (B : Finset (E V C)) (ω : E V C → Fin T → Bool) (t : ℕ) :=
  (state (chart V C).support (system B) B (fun _ => ∅) ω t).2
/-- **Accepted members in a round.** At time $t$ activate the available labels whose flags are
true and take the subset accepted relative to the old matching and square conflicts.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable abbrev New {V C : Type*} [DecidableEq V] [DecidableEq C] {T : ℕ}
    (B : Finset (E V C)) (ω : E V C → Fin T → Bool) (t : ℕ) :=
  selects B (Old B ω t) (activate (Pool B ω t) ω t)

/-- **Historical duplicate allowance.** For $n>0$ vertices and budget $Q$, take
$2C(L_0,Q)n^3/\sqrt n$, with $C$ the duplicate-witness tail coefficient. At $n=0$, division by
$\sqrt n=0$ gives zero, so the allowance is zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def dupBound (n : ℕ) (Q : ℝ) :=
  2 * (DuplicateDiagrams.cost SquareCodegrees.constant Q * (n : ℝ)^3 / Real.sqrt n)

/-- **A table satisfying all measured and historical bounds.** Require every round to satisfy the
four fresh measurement bounds, the duplicate allowance at every catalogue root, the overlap cutoff
at support-disjoint available roots, and the shared-mark bound of twice the marked-history cutoff
at every surviving root and each grade $j\leq1$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
structure Controlled {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {T : ℕ} (B : Finset (E V C)) (q : Fin T → I) (Q : ℝ) (ω : E V C → Fin T → Bool) : Prop where
  /-- **Fresh measurements on a controlled table.** At each round $t$ without dummy deletions, the
  star, stay, single and double measurement inequalities hold at rate $q_t$ and the historical
  overlap threshold.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  measurements : ∀ t : Fin T, Measured (Fintype.card V) B (Old B ω t) (Pool B ω t) (New B ω t)
    (Pool B ω (t.val+1)) (q t) (DisjointPairEnvelope.threshold (Fintype.card V) Q)
  /-- **Duplicate control at all catalogue roots.** In every tested round and at every catalogue
  root $e$, direct blockers plus original pair witnesses number at most $|K(e)|$ plus the
  historical duplicate allowance, where $K(e)$ is the single-blocker set.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  duplicate : ∀ t : Fin T, ∀ e ∈ B, let M := Old B ω t; let H := Pool B ω t
    ((JointOverlap.direct H e).card : ℝ) + (RootedPairs.originals (system B) M H e).card ≤
      (killers (chart V C).support (system B) M H e).card + dupBound (Fintype.card V) Q
  /-- **Overlap control along the available path.** In every tested round each available root
  satisfies the common-blocker bound at the historical cutoff for $n,Q$ against every
  support-disjoint available label.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  overlap : ∀ t : Fin T, ∀ e ∈ Pool B ω t, Shared B (Old B ω t) (Pool B ω t)
    (DisjointPairEnvelope.threshold (Fintype.card V) Q) e
  /-- **Shared-mark control along the surviving path.** For each round, each root available
  afterwards, and $j\leq1$, at most twice the grade-$j$ marked-history cutoff is charged to shared
  marks.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  picked : ∀ t : Fin T, ∀ e ∈ Pool B ω (t.val+1), ∀ j ≤ 1,
    ((PickedCharge.shared B (Old B ω t) (Pool B ω t) (New B ω t) e j).card : ℝ) ≤
      2 * SiblingHistory.pickedCut (Fintype.card V) j Q

/-- **Monotonicity relative to the initial catalogue.** For every table and time $t$ the available
set in the process without dummy deletions satisfies $H_t\subseteq B$, where $B$ is the starting
catalogue.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem pool_subset {V C : Type*} [DecidableEq V] [DecidableEq C] {T : ℕ} (B : Finset (E V C))
    (ω : E V C → Fin T → Bool) (t : ℕ) : Pool B ω t ⊆ B := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih =>
    have sub : activate (Pool B ω t) ω t ⊆ Pool B ω t := by unfold activate; split <;> simp
    exact ((StratumAdvance.step_inputs (chart V C).support (system B) _ _ _ ∅ sub).2.1).trans ih

/-- **Sign of the common-blocker threshold.** For every vertex count and $Q\geq1$, the
common-blocker cutoff is nonnegative.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem positive_overlap (n : ℕ) {Q : ℝ} (p : 1 ≤ Q) : 0 ≤ DisjointPairEnvelope.threshold n Q := by
  have q0 := zero_le_one.trans p
  dsimp [DisjointPairEnvelope.threshold, TwinSquareRows.factor]; positivity

/-- **Probability of failure of simultaneous controls.** For $n\geq2$ and at most $n$ colours, use
deterministic independent round parameters in $[0,1]$, $n^3\sum_i q_i\leq Q$, $Q\geq1$ and
$q_iD\leq1/48$. The probability the actual no-deletion table is not controlled is at most
$(200T+6)/n^5+3/n^6$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem failure {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (E V C)] (B : Finset (E V C)) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) {T : ℕ} (q : Fin T → I) {Q : ℝ} (p : 1 ≤ Q)
    (qs : (∑ i, (q i : ℝ)) * (Fintype.card V : ℝ) ^ 3 ≤ Q)
    (small : ∀ i, (q i : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1 / 48) :
    let n := (Fintype.card V : ℝ)
    mass (weight (fun i => (q i : ℝ))) (fun ω => ¬ Controlled B q Q ω) ≤
      T * (200/n^5) + 6/n^5 + 3/n^6 := by
  classical
  intro n
  let hist := fun (t : Fin T) (ω : E V C → Fin T → Bool) => (Old B ω t, Pool B ω t)
  let w := @weight (Fin T) (E V C) _ _ (fun i => (q i : ℝ))
  have nn := weight_nonneg (E := E V C) _ (fun i => (q i).2.1) (fun i => (q i).2.2)
  let τ := DisjointPairEnvelope.threshold (Fintype.card V) Q
  let bad := fun (t : Fin T) (st : Finset (E V C) × Finset (E V C)) (x : E V C → Bool) =>
    let N := selects B st.1 (st.2 ∩ raw x)
    ¬ Measured (Fintype.card V) B st.1 st.2 N (MeasuredRound.left B st.1 st.2 N) (q t) τ
  have m := AdaptiveRound.all_rounds q hist (fun t a b hp =>
    AdaptiveRound.state_past (chart V C).support (system B) B (fun _ => ∅) a b t hp) bad
    (200/n^5) (fun t ω => column B _ _ (TestTrajectory.valid B ω (fun _ => ∅) t).1
      (TestTrajectory.valid B ω (fun _ => ∅) t).2 hk hn _ τ (positive_overlap _ p) (small t))
  let z := fun (_ : E V C → Fin T → Bool) (_ : ℕ) => (∅ : Finset (E V C))
  have d := NibbleSquareEnvelope.duplicate_bound B hk (by omega) (fun i => (q i : ℝ))
    (fun i => (q i).2.1) (fun i => (q i).2.2) p qs z
  have o := DisjointPairEnvelope.process B hk (by omega) (fun i => (q i : ℝ))
    (fun i => (q i).2.1) (fun i => (q i).2.2) p qs z
  have pick (j : ℕ) (hj : j ≤ 1) := PickedCharge.history B hk (by omega) (fun i => (q i : ℝ))
    (fun i => (q i).2.1) (fun i => (q i).2.2) p qs j hj
  let D := fun (ω : E V C → Fin T → Bool) => ¬ ∀ (t : Fin T) (e : E V C), e ∈ B →
    ((JointOverlap.direct (Pool B ω t) e).card : ℝ) + (RootedPairs.originals (system B)
      (Old B ω t) (Pool B ω t) e).card ≤ (killers (chart V C).support (system B)
      (Old B ω t) (Pool B ω t) e).card + dupBound (Fintype.card V) Q
  let O := fun (ω : E V C → Fin T → Bool) => ¬ ∀ t : Fin T, ∀ e ∈ Pool B ω t,
    Shared B (Old B ω t) (Pool B ω t) τ e
  let P (j : ℕ) (ω : E V C → Fin T → Bool) := ∃ t : Fin T, ∃ e ∈ Pool B ω (t.val+1),
    2 * SiblingHistory.pickedCut (Fintype.card V) j Q <
      ((PickedCharge.shared B (Old B ω t) (Pool B ω t) (New B ω t) e j).card : ℝ)
  have db : mass w D ≤ 2/n^5 := by
    refine (mass_mono w nn ?_).trans d
    intro ω no; dsimp only [D] at no; push Not at no
    obtain ⟨t,e,he,fail⟩ := no; exact ⟨e,he,t.val,fail⟩
  have ob : mass w O ≤ 3/n^6 := by
    refine (mass_mono w nn ?_).trans o
    intro ω no; dsimp only [O,Shared] at no; push Not at no
    obtain ⟨t,e,he,g,hg,dis,fail⟩ := no
    exact ⟨e,pool_subset B ω _ he,g,pool_subset B ω _ hg,dis,t.val,fail⟩
  have pb (j : ℕ) (hj : j ≤ 1) : mass w (P j) ≤ 2/n^5 := by
    refine (mass_mono w nn ?_).trans (pick j hj)
    rintro ω ⟨t,e,he,fail⟩
    have valid := (TestTrajectory.valid B ω (fun _ => ∅) (t.val+1)).2 e he
    refine ⟨e,pool_subset B ω _ he, Old B ω t, Pool B ω t, New B ω t, ?_,valid.2.1,fail⟩
    exact history_subset (chart V C).support (system B) B (fun _ => ∅) ω (t.val+1)
  let X (ω : E V C → Fin T → Bool) := ∃ t, bad t (hist t ω) (fun e => ω e t)
  have incl (ω : E V C → Fin T → Bool) (h : ¬ Controlled B q Q ω) :
      X ω ∨ D ω ∨ O ω ∨ P 0 ω ∨ P 1 ω := by
    by_contra! no
    apply h; constructor
    · intro t
      have row (H : Finset (E V C)) : activate H ω t.val = H ∩ raw (fun e => ω e t) := by
        ext; simp [activate,raw,t.isLt]
      have yes := not_not.mp (fun hh => no.1 ⟨t,hh⟩)
      simpa only [New,Pool,state,row,hist,bad,selects,MeasuredRound.left] using yes
    · exact no.2.1
    · exact no.2.2.1
    · intro t e he j hj; apply le_of_not_gt; intro hi
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact no.2.2.2.1 ⟨t,e,he,hi⟩
      · exact no.2.2.2.2 ⟨t,e,he,hi⟩
  have hh := (mass_mono w nn incl).trans ((mass_or w nn X _).trans (add_le_add m
    ((mass_or w nn D _).trans (add_le_add db ((mass_or w nn O _).trans (add_le_add ob
      ((mass_or w nn (P 0) (P 1)).trans (add_le_add (pb 0 (by decide)) (pb 1 (by decide))))))))))
  exact hh.trans_eq (by ring)

end TrackingPath

end FourFiveColouring
