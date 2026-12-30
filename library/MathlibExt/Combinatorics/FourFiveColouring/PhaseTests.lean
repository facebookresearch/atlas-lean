/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.ResidualGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Run vertex tests until a fixed midpoint and old-partner tests thereafter. Both families
are past-measurable. Exposure of graph-edge stars is an explicit trajectory requirement. -/

@[expose] public section

namespace FourFiveColouring

namespace PhaseTests

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare HistoryUnion HistoricalEnvelope
open OneRoundMarginal unitInterval TestCoverage TestTrajectory MidpointPartners OldColouring
open ResidualGraph

private abbrev Tests (V : Type*) := V ⊕ (V × V)

private noncomputable def base {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (K : Finset (Label V C)) : Tests V → Finset (Finset V)
  | .inl x => incident x
  | .inr (x, y) => graphEdges V ∩ partners (colour K) x y

private theorem subset_graph {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (K : Finset (Label V C)) (i : Tests V) : base K i ⊆ graphEdges V := by
  cases i with
  | inl x =>
    intro S hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair (mem_erase.mp hy).1.symm⟩
  | inr xy => exact inter_subset_left

private theorem exposure_sum {V C : Type*} [DecidableEq V] [DecidableEq C] (W : Finset (Finset V))
    (H : Finset (Label V C)) (q z : ℝ)
    (h : ∀ x ∈ W, z ≤ q * (CoordinateStar.star H (.inl x)).card) : z * W.card ≤ q * volume W H := by
  have hh := sum_le_sum h
  simpa only [volume, Nat.cast_sum, sum_const, nsmul_eq_mul, ← mul_sum, mul_comm z] using hh

/- The old matching only grows on the actual process. -/
private theorem increasing {V C : Type*} [DecidableEq V] [DecidableEq C] (B : Finset
    (Label V C)) {T : ℕ}
    (ω : Label V C → Fin T → Bool) (Z : ℕ → Finset (Label V C)) :
    Monotone (fun t => (state (chart V C).support (system B) B Z ω t).1) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

/- Covering a fixed test throughout a window, with the rate paid only on its uncovered
coordinates. Both the exposure and the actual realized one-step estimate are explicit. -/
private theorem window {V C : Type*} [DecidableEq V] [DecidableEq C] (W : Finset (Finset V))
    (M H N : ℕ → Finset (Label V C)) (q : ℕ → ℝ) (s l : ℕ) {c E : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : 0 ≤ E)
    (upd : ∀ t, M (t + 1) = M t ∪ N t)
    (low : ∀ t, s ≤ t → t < s + l → ∀ x ∈ remain W (M t),
      2 * (1 - c) ≤ q t * (CoordinateStar.star (H t) (.inl x)).card)
    (step : ∀ t, s ≤ t → t < s + l → let R := remain W (M t)
      ((remain R (N t)).card : ℝ) ≤ R.card - q t * volume R (H t) / 2 + E) :
    ((remain W (M (s + l))).card : ℝ) ≤ c ^ l * (remain W (M s)).card + l * E := by
  let a (t : ℕ) : ℝ := (remain W (M t)).card
  let μ (t : ℕ) := q t * volume (remain W (M t)) (H t)
  apply iterate a μ s l hc hc' he
  · intro i hi
    dsimp only [a, μ]
    rw [upd, remain_union]
    exact step _ (by omega) (by omega)
  · intro i hi
    exact exposure_sum _ _ _ _ (low _ (by omega) (by omega))

private theorem error_nonneg (r : ℕ) : 0 ≤ error r := by
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  unfold error GroupedMoment.slack; positivity

/- On any realized trajectory passing the adaptive test inequalities, a uniform lower
exposure of the uncoloured graph edges suffices for *both* terminal local count bounds. -/
private theorem two_windows {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (M H N : ℕ → Finset (Label V C)) (q : ℕ → ℝ) (m T : ℕ) (hmT : m ≤ T) {c E : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : 0 ≤ E) (hk : Fintype.card C ≤ Fintype.card V)
    (mat : ∀ t, Matching (chart V C).support (M t)) (upd : ∀ t, M (t + 1) = M t ∪ N t)
    (low : ∀ t < T, ∀ x ∈ remain (graphEdges V) (M t),
      2 * (1 - c) ≤ q t * (CoordinateStar.star (H t) (.inl x)).card)
    (good : ∀ t < T, ∀ i : Tests V, let W := remain (base (M (min t m)) i) (M t)
      ((remain W (N t)).card : ℝ) ≤ W.card - q t * volume W (H t) / 2 + E) :
    let n := (Fintype.card V : ℝ)
    let vBound := c ^ m * n + m * E
    let mixBound := c ^ (T - m) * (4 * n) + (T - m : ℕ) * E + 4 * vBound
    (∀ x, ((holes (colour (M T)) x).card : ℝ) ≤ vBound) ∧
      ∀ x y, (((remain (graphEdges V) (M T)) ∩ partners (colour (M T)) x y).card : ℝ) ≤
        mixBound := by
  intro n vBound mixBound
  have mono : Monotone M := monotone_nat_of_le_succ fun t => upd t ▸ subset_union_left
  have rem_le (U W : Finset (Finset V)) (S : Finset (Label V C)) (sub : U ⊆ W) :
      remain U S ⊆ remain W S :=
    fun _ h => mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have vertex (x : V) : ((remain (incident x) (M m)).card : ℝ) ≤ vBound := by
    have w := window (incident x) M H N q 0 m hc hc' he upd
      (fun t _ ht y hy => low t (by omega) y (rem_le _ _ _ (subset_graph (M t) (.inl x)) hy))
      (fun t _ ht => good t (by omega) (.inl x))
    simp only [zero_add] at w
    have b : (remain (incident x) (M 0)).card ≤ Fintype.card V :=
      (card_le_card sdiff_subset).trans (card_image_le.trans (card_le_univ _))
    exact w.trans (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr b) (pow_nonneg hc _)) le_rfl)
  have last (x y : V) : ((remain (base (M m) (.inr (x, y))) (M T)).card : ℝ) ≤
      c ^ (T - m) * (4 * n) + (T - m : ℕ) * E := by
    let i : Tests V := .inr (x, y)
    let W := base (M m) i
    have w := window W M H N q m (T-m) hc hc' he upd
      (fun t _ ht z hz => low t (by omega) z (rem_le _ _ _ (subset_graph (M m) i) hz))
      (fun t hlo ht => by simpa only [min_eq_right hlo] using good t (by omega) i)
    rw [Nat.add_sub_of_le hmT] at w
    have sz : (remain W (M m)).card ≤ 4 * Fintype.card V := (card_le_card sdiff_subset).trans
      ((card_le_card inter_subset_right).trans
        ((total (colour (M m)) (degree_le_two (mat m)) x y).trans
        (Nat.mul_le_mul_left 4 hk)))
    have b : ((remain W (M m)).card : ℝ) ≤ 4 * n := by dsimp [n]; exact_mod_cast sz
    exact w.trans (add_le_add (mul_le_mul_of_nonneg_left b (pow_nonneg hc _)) le_rfl)
  constructor
  · intro x; rw [holes_eq]
    refine le_trans (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff_right _ ?_))) (vertex x)
    intro z hz
    obtain ⟨g, hg, h⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨g, mono hmT hg, h⟩
  · intro x y
    have h := ResidualGraph.terminal (mono hmT) (mat T) x y
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    exact h'.trans (by dsimp only [mixBound]; have zz := last x y; dsimp only [base] at zz
                       linarith only [zz, vertex x, vertex y])

/-- **Two-window control of actual residual degrees and partners.** For $n\geq2$, at most $n$
colours, deterministic dummy deletions, $q_iD\leq1/48$, split $0\leq m\leq T$ and $0\leq c\leq1$,
let $E$ be the test error, $v=c^mn+mE$ and $b=4nc^{T-m}+(T-m)E+4v$. The mass of exposure at level
$2(1-c)$ together with a terminal vertex degree above $v$ or a terminal residual partner count
above $b$ is at most $6T(n+n^2)n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem actual {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) {T : ℕ} (q : Fin T → I) (m : ℕ) (hmT : m ≤ T) {c : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hs : ∀ t, (q t : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1 / 48)
    (Z : ℕ → Finset (Label V C)) :
    let n := (Fintype.card V : ℝ)
    let E := error (SharedAsymptotic.order (Fintype.card V))
    let s := (chart V C).support
    let F := system B
    let st := state s F B Z
    let vBound := c ^ m * n + m * E
    let mixBound := c ^ (T-m) * (4 * n) + (T-m : ℕ) * E + 4 * vBound
    mass (weight (fun u => (q u : ℝ))) (fun ω =>
      (∀ t : Fin T, ∀ x ∈ remain (graphEdges V) (st ω t).1,
        2 * (1 - c) ≤ (q t : ℝ) * (CoordinateStar.star (st ω t).2 (.inl x)).card) ∧
      ¬ ((∀ x, ((holes (colour (st ω T).1) x).card : ℝ) ≤ vBound) ∧ ∀ x y,
        (((remain (graphEdges V) (st ω T).1) ∩ partners (colour (st ω T).1) x y).card : ℝ) ≤
          mixBound)) ≤
      T * ((n + n^2) * (6 / n^10)) := by
  classical
  intro n E s F st vBound mixBound
  let W (t : Fin T) (ω : Label V C → Fin T → Bool) (i : Tests V) :=
    remain (base (st ω (min t.val m)).1 i) (st ω t.val).1
  have ad (t : Fin T) (a b : Label V C → Fin T → Bool) (hp : AdaptiveRound.Past t.val a b) :
      W t a = W t b := by
    funext i
    have hp' : AdaptiveRound.Past (min t.val m) a b :=
      fun u hu => hp u (lt_of_lt_of_le hu (min_le_left ..))
    dsimp only [W, st]
    rw [AdaptiveRound.state_past s F B Z a b _ hp', AdaptiveRound.state_past s F B Z a b _ hp]
  have h := TestTrajectory.process B hk hn q hs Z (univ : Finset (Tests V)) W ad
  have card : ((univ : Finset (Tests V)).card : ℝ) = n + n^2 := by
    simp [Tests, n, sq]
  rw [card] at h
  refine le_trans ?_ h
  unfold mass
  refine sum_le_sum fun ω _ => ?_
  split
  · rename_i bad
    apply le_of_eq (ite_eq_left ?_).symm
    by_contra! good
    let M := fun t => (st ω t).1
    let H := fun t => (st ω t).2
    let N := fun t => accepted s F (M t) (activate (H t) ω t)
    let rate (t : ℕ) : ℝ := if h : t < T then (q ⟨t, h⟩ : ℝ) else 0
    have low (t : ℕ) (ht : t < T) (x : Finset V) (hx : x ∈ remain (graphEdges V) (M t)) :
        2 * (1 - c) ≤ rate t * (CoordinateStar.star (H t) (.inl x)).card := by
      simpa only [rate, dite_eq_left ht] using bad.1 ⟨t, ht⟩ x hx
    apply bad.2 (two_windows M H N rate m T hmT hc hc' (error_nonneg _) hk
      (fun t => (valid B ω Z t).1) (fun _ => rfl) low ?_)
    intro t ht i
    simpa only [rate, dite_eq_left ht] using good ⟨t, ht⟩ i (mem_univ i)
  · split
    · exact weight_nonneg _ (fun t => (q t).2.1) (fun t => (q t).2.2) _
    · rfl

end PhaseTests

end FourFiveColouring
