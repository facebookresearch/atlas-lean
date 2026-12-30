/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.DuplicateHistory

/-! Apply the cumulative collision estimate to the exact marked-square blocker identity. -/

@[expose] public section

namespace FourFiveColouring

namespace DuplicateDiagrams

open Finset HistoryUnion FiniteNibble MarkedTriangleIncidence AlternatingSquare JointOverlap

/-- **Uniform excess over the single-blocker count.** For at most $n^5$ roots of a square system,
assume all rooted $j$-pin triple links are bounded by $Ld^{3-j}$ for $0\leq j\leq3$, improved by
$n$ for $j=1,2$, with $L,d,n>0$. Let every old set be contained in an envelope of inclusion masses
$q^{|P|}$ under nonnegative weights, $q\geq0$, $qd\leq Q$, $Q\geq1$. The mass of any root and
history where direct blockers plus original witnesses exceed single blockers by more than
$2C(L,Q)d/\sqrt n$ is at most $2n^{-5}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem square_blocker_excess {V C Ω I : Type*} [DecidableEq V] [DecidableEq C] [Fintype Ω]
    (B R : Finset (Label V C)) {L d n : ℕ} (hL : 0 < L) (hd : 0 < d) (hn : 0 < n)
    (hR : R.card ≤ n ^ 5) (c : ℕ → ℕ)
    (hc : ∀ e ∈ R, ∀ P, (link (triples (system B) e) P).card ≤ c P.card)
    (hcap : ∀ j ≤ 3, c j ≤ L * d ^ (3 - j)) (hsave : ∀ j, 1 ≤ j → j ≤ 2 →
      c j * n ≤ L * d ^ (3 - j)) (M H : I → Ω → Finset (Label V C)) (X : Ω → Finset (Label V C))
    (hdom : ∀ i ω, M i ω ⊆ X ω) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {q Q : ℝ}
    (hq : 0 ≤ q) (hQ : 1 ≤ Q) (hprob : q * d ≤ Q)
    (hlaw : ∀ P : Finset (Label V C), (∑ ω, if P ⊆ X ω then w ω else 0) = q ^ P.card) :
    mass w (fun ω => ∃ e ∈ R, ∃ i,
      ((killers (chart V C).support (system B) (M i ω) (H i ω) e).card : ℝ) +
        2 * (cost L Q * d / Real.sqrt n) < ((direct (H i ω) e).card : ℝ) +
          (RootedPairs.originals (system B) (M i ω) (H i ω) e).card) ≤ 2 / (n : ℝ) ^ 5 := by
  apply union_roots R _ w hw hn hR
  intro e he
  simpa only [RootedPairs.killers_card, Nat.cast_add, add_assoc, add_lt_add_iff_left] using
    excess_any_round (system B) (fun _ h => uniform B h) e c (hc e he) hL hd hn hcap hsave
      M H X hdom w hw hq hQ hprob hlaw

-- Direct overlap is already one of the defining alternatives in the single-blocker row.
private theorem killers_inter_direct {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (e : Label V C) :
    killers (chart V C).support (system B) M H e ∩ direct H e = direct H e := by
  classical
  apply inter_eq_right.mpr
  intro f hf
  simp only [direct, mem_filter] at hf
  simp only [FiniteNibble.killers, mem_filter]
  exact ⟨hf.1,Or.inr (Or.inl hf.2)⟩

end DuplicateDiagrams

end FourFiveColouring
