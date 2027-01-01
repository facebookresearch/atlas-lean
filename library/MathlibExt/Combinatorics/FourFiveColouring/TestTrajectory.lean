/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.AdaptiveRound
import MathlibExt.Combinatorics.FourFiveColouring.DisjointPairEnvelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite-round covering estimate for any past-chosen family of tests, with additive
polylogarithmic error independent of the test's size. -/

@[expose] public section

namespace FourFiveColouring

namespace TestTrajectory

open Finset FiniteNibble HistoricalEnvelope HistoryUnion OneRoundMarginal GroupedMoment TestCoverage
open MarkedTriangleIncidence AlternatingSquare unitInterval

/-- **Additive error for test contraction.** At order $r$ set $E=9r\log4+1+4\sum_{k=2}^4(s_k+1)$,
where $s_k$ is the order-$r$ moment slack at degree $k$ and pin budget $3k$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
noncomputable def error (r : ℕ) : ℝ := 9 * (r * Real.log 4) + 1 +
  4 * (∑ k ∈ ({2,3,4} : Finset ℕ), (slack k r (k * 3) + 1))

/- At a sufficiently small rate the polynomial mean budgets for rejection cost at most
one quarter of the expected raw coverage; only positive-pin budgets cost polylogarithms. -/
private theorem cutoff_le (r : ℕ) {D U q : ℝ} (hD : 0 ≤ D) (hU : 0 ≤ U) (hq : 0 ≤ q)
    (hs : q * D ≤ 1 / 48) :
    StratumSurvival.radius r 3 (q * 3 * U) + allowance r D U q ≤ q * U / 2 + error r := by
  let u := (r : ℝ) * Real.log 4
  let μ := q * U
  have nn : 0 ≤ μ := mul_nonneg hq hU
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have root : Real.sqrt (2 * (q * 3 * U) * u) ≤ μ / 4 + 6 * u := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    change 2 * (q * 3 * U) * u ≤ (q * U / 4 + 6 * u)^2
    nlinarith only [sq_nonneg (q * U / 4 - 6 * u)]
  have rad : StratumSurvival.radius r 3 (q * 3 * U) ≤ μ / 4 + 9 * u + 1 := by
    change Real.sqrt (2 * (q * 3 * U) * u) + 3 * u + 1 ≤ _; linarith only [root]
  let G : Finset ℕ := {2,3,4}
  have m (k : ℕ) (h : k ∈ G) : D^(k-1) * U * q^k ≤ μ/48 := by
    simp only [G, mem_insert, mem_singleton] at h
    have hle : q * D ≤ 1 := hs.trans (by norm_num)
    have eq : D^(k-1) * U * q^k = μ * ((q*D)^(k-1)) := by
      rcases h with rfl | rfl | rfl <;> dsimp [μ] <;> ring
    have small := pow_le_one₀ (n := k-2) (mul_nonneg hq hD) hle
    have eq' : k-1 = k-2+1 := by omega
    rw [eq, eq', pow_succ]
    calc
      _ ≤ μ * (1 * (q*D)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right small (mul_nonneg hq hD)) nn
      _ ≤ μ * (1 / 48) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hs nn
      _ = _ := by ring
  have sum : (∑ k ∈ G, cutoff k r (D ^ (k-1) * U * q^k) (k*3)) ≤
      ∑ k ∈ G, (4*(μ/48) + 4*(slack k r (k*3) + 1)) := by
    apply sum_le_sum; intro k hk; unfold cutoff; linarith only [m k hk]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, show G.card = 3 by decide] at sum
  rw [← mul_sum] at sum
  dsimp only [allowance, error, G, u, μ] at sum rad ⊢
  push_cast at sum; linarith only [rad, sum]

/- One actual covering round shrinks a pre-existing test, with a uniform additive budget.
The deterministic amount subtracted is half the actual pre-round star volume times $q$. -/
private theorem round {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (q : I) (W : Finset (Finset V))
    (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1 / 48) :
    let n := Fintype.card V
    let A := fun ω => H ∩ raw ω
    let N := fun ω => accepted (chart V C).support (system B) M (A ω)
    mass (atom q) (fun ω => W.card - (q : ℝ) * volume W H / 2 + error (SharedAsymptotic.order n) <
      ((remain W (N ω)).card : ℝ)) ≤ 6 / (n : ℝ)^10 := by
  classical
  intro n A N
  have c := cutoff_le (SharedAsymptotic.order n) (Nat.cast_nonneg _) (Nat.cast_nonneg (volume W H))
    q.2.1 hs
  refine le_trans ?_ (one_round B M H hm hel hk hn q W (hs.trans (by norm_num)))
  unfold mass
  refine sum_le_sum fun ω _ => ?_
  split
  · rename_i h
    apply le_of_eq (ite_eq_left (Or.inr ?_)).symm
    linarith only [h, c]
  · split <;> first | exact MeasureTheory.measureReal_nonneg | rfl

/-- **Validity of the selected and available families.** For any activation table and
deterministic dummy schedule, at each time $t$ the selected set $M_t$ is a matching and the
available family $H_t$ is eligible relative to it.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem valid {V C : Type*} [DecidableEq V] [DecidableEq C] (B : Finset (Label V C)) {T : ℕ}
    (ω : Label V C → Fin T → Bool) (Z : ℕ → Finset (Label V C)) (t : ℕ) :
    let s := (chart V C).support
    let F := system B
    let st := state s F B Z ω t
    Matching s st.1 ∧ Eligible s F st.1 st.2 := by
  intro s F st
  induction t with
  | zero =>
    constructor
    · intro g hg; exact (notMem_empty _ hg).elim
    · intro g _
      refine ⟨notMem_empty _, fun f hf => (notMem_empty _ hf).elim, ?_⟩
      intro S hs hg hsub
      have eq := card_eq_zero.mpr (subset_empty.mp hsub)
      rw [card_erase_of_mem hg, uniform B hs] at eq; contradiction
  | succ t ih =>
    let prev := state s F B Z ω t
    have sub : activate prev.2 ω t ⊆ prev.2 := by unfold activate; split <;> simp
    exact matching_step s F _ _ _ _ ih.1 ih.2 sub

/-- **Test coverage simultaneously over a sequence of rounds.** For $n\geq2$, at most $n$ colours,
arbitrary deterministic dummy deletions and $q_tD\leq1/48$, choose tests from a finite index set
$J$ using only past columns. With failure probability at most $6T|J|n^{-10}$, the count surviving
each tested round is at most its starting size minus half its volume times $q_t$, plus the
logarithmic test error.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem process {V C α : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) {T : ℕ} (q : Fin T → I)
    (hs : ∀ t, (q t : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1 / 48)
    (Z : ℕ → Finset (Label V C)) (J : Finset α)
    (W : Fin T → (Label V C → Fin T → Bool) → α → Finset (Finset V))
    (adapt : ∀ t a b, AdaptiveRound.Past t.val a b → W t a = W t b) :
    let n := Fintype.card V
    let s := (chart V C).support
    let F := system B
    let st := state s F B Z
    let A := fun t ω => activate (st ω t).2 ω t
    let N := fun t ω => accepted s F (st ω t).1 (A t ω)
    mass (weight (fun t => (q t : ℝ))) (fun ω => ∃ t : Fin T, ∃ j ∈ J,
      ((W t ω j).card : ℝ) - (q t : ℝ) * volume (W t ω j) (st ω t).2 / 2 +
        error (SharedAsymptotic.order n) < ((remain (W t ω j) (N t ω)).card : ℝ)) ≤
      T * (J.card * (6 / (n : ℝ)^10)) := by
  classical
  intro n s F st A N
  let history := fun (t : Fin T) ω => (st ω t.val, W t ω)
  let bad := fun (t : Fin T) (h : (Finset (Label V C) × Finset (Label V C)) ×
      (α → Finset (Finset V))) (x : Label V C → Bool) => ∃ j ∈ J,
    ((h.2 j).card : ℝ) - (q t : ℝ) * volume (h.2 j) h.1.2 / 2 + error (SharedAsymptotic.order n) <
    ((remain (h.2 j) (accepted s F h.1.1 (h.1.2 ∩ raw x))).card : ℝ)
  have ha (t : Fin T) (ω : Label V C → Fin T → Bool) :
      A t ω = (st ω t).2 ∩ raw (fun e => ω e t) := by
    ext g; simp [A, activate, raw, t.isLt]
  have eq (ω : Label V C → Fin T → Bool) (t : Fin T) :
      N t ω = accepted s F (st ω t).1 ((st ω t).2 ∩ raw (fun e => ω e t)) := by
    dsimp only [N]; rw [ha]
  simp_rw [eq]
  apply AdaptiveRound.all_rounds q history _ bad
  · intro t ω
    let ev := fun j (x : Label V C → Bool) => ((W t ω j).card : ℝ) -
      (q t : ℝ) * volume (W t ω j) (st ω t).2 / 2 + error (SharedAsymptotic.order n) <
      ((remain (W t ω j) (accepted s F (st ω t).1 ((st ω t).2 ∩ raw x))).card : ℝ)
    refine DisjointPairEnvelope.union_mass J _ ev _
      (fun _ => MeasureTheory.measureReal_nonneg) _ ?_ ?_
    · exact fun _ h => h
    · intro j _
      have v := valid B ω Z t.val
      exact round B _ _ v.1 v.2 hk hn (q t) (W t ω j) (hs t)
  · intro t a b hp
    exact Prod.ext (AdaptiveRound.state_past s F B Z a b t hp) (adapt t a b hp)

/-- **Iteration of a covered test bound.** If $0\leq c\leq1$, $E\geq0$, and through $T$
consecutive steps $a_{i+1}\leq a_i-\mu_i/2+E$ and $\mu_i\geq2(1-c)a_i$, the ending value is at
most $c^T$ times the starting value plus $TE$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem iterate (a μ : ℕ → ℝ) (t₀ T : ℕ) {c E : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hE : 0 ≤ E)
    (step : ∀ i < T, a (t₀ + i + 1) ≤ a (t₀ + i) - μ (t₀ + i) / 2 + E)
    (exposure : ∀ i < T, 2 * (1 - c) * a (t₀ + i) ≤ μ (t₀ + i)) :
    a (t₀ + T) ≤ c ^ T * a t₀ + T * E := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h := ih (fun i hi => step i (by omega)) (fun i hi => exposure i (by omega))
    have inc := step T (Nat.lt_succ_self _)
    have vol := exposure T (Nat.lt_succ_self _)
    have hp := mul_le_mul_of_nonneg_left h hc
    have damp := mul_le_mul_of_nonneg_right hc' (mul_nonneg (Nat.cast_nonneg T) hE)
    rw [← Nat.add_assoc, pow_succ, Nat.cast_succ]; nlinarith only [inc, vol, hp, damp]

end TestTrajectory

attribute [inherit_doc TestTrajectory.error] TestTrajectory.error.eq_1

end FourFiveColouring
