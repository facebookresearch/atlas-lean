/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.FiveOnFour
import MathlibExt.Combinatorics.FourFiveColouring.StratumAdvance
public import MathlibExt.Combinatorics.FourFiveColouring.PhaseLimits
public import MathlibExt.Combinatorics.FourFiveColouring.GadgetNominal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A positive-mass lower bound for graph-edge exposure is the remaining probabilistic
input. From that input this file constructs a feasible palette and bounds the infimum. -/

@[expose] public section

namespace FourFiveColouring

namespace ExposureBridge

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare TestCoverage ResidualGraph
open HistoricalEnvelope HistoryUnion unitInterval MergedPalette Filter MarkedTriangleDegrees

/-- **Feasibility with a specified palette.** There is a symmetric assignment from ordered pairs
of $n$ vertices to $k$ colours for which the off-diagonal pairs on every four distinct vertices
take at least five different values.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§1, equation (2))][joosMubayi2024] for the application; the formulation here is derived. -/
def Feasible (n k : ℕ) : Prop := ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
  ∀ v : Fin 4 ↪ Fin n, 5 ≤ ((univ : Finset (Fin 4)).offDiag.image fun p => c (v p.1) (v p.2)).card

private theorem invariants {V C : Type*} [DecidableEq V] [DecidableEq C] (B : Finset (Label V C))
    {T : ℕ} (ω : Label V C → Fin T → Bool) (Z : ℕ → Finset (Label V C)) (i : ℕ) :
    let F := system B
    let st := state (chart V C).support F B Z ω i
    st.1 ⊆ B ∧ st.2 ⊆ B ∧ Free F st.1 := by
  intro F st
  induction i with
  | zero =>
    refine ⟨empty_subset _, Subset.rfl, fun S h sub => ?_⟩
    have emp := subset_empty.mp sub
    have size := uniform B h; rw [emp, card_empty] at size; contradiction
  | succ i ih =>
    let p := state (chart V C).support F B Z ω i
    have sub : activate p.2 ω i ⊆ p.2 := by unfold activate; split <;> simp
    have ins := StratumAdvance.step_inputs (chart V C).support F p.1 p.2 _ (Z i) sub
    exact ⟨union_subset ih.1 (ins.1.trans ih.2.1), ins.2.1.trans ih.2.1, free_step _ _ _ _ ih.2.2⟩

/-- **Exposure of uncovered graph edges.** For every tested round $i$ and every graph edge $e$ not
yet covered, require $q_i d_i(e)\geq 2(1-c)$, where $d_i(e)$ counts available marked triangles
through $e$ immediately before that round.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§1, equation (2))][joosMubayi2024] for the application; the formulation here is derived. -/
def Exposed {n k T : ℕ} (B : Finset (Label (Fin n) (Fin k)))
    (q : Fin T → I) (Z : ℕ → Finset (Label (Fin n) (Fin k))) (c : ℝ)
    (ω : Label (Fin n) (Fin k) → Fin T → Bool) : Prop :=
  let st := state (chart (Fin n) (Fin k)).support (system B) B Z ω
  ∀ i : Fin T, ∀ x ∈ remain (graphEdges (Fin n)) (st i).1,
    2 * (1 - c) ≤ (q i : ℝ) * (CoordinateStar.star (st i).2 (.inl x)).card

/- A finite positive-mass exposure certificate yields the actual symmetric colouring in
the task's $k+t$ palette. The right side of the mass comparison is a quantified bound from
the independent fresh test of the terminal colouring of selected edges. -/
private theorem finite {n k T : ℕ} [Fintype (Label (Fin n) (Fin k))] (B : Finset (Label
    (Fin n) (Fin k)))
    (ρ : Fin n × Fin k → Bool) (keep : ∀ g ∈ B, Kept ρ g) (hk : k ≤ n) (hn : 2 ≤ n)
    (q : Fin T → I) (m : ℕ) (hmT : m ≤ T) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hs : ∀ i, (q i : ℝ) * ResidualProfile.D n ≤ 1 / 48) (Z : ℕ → Finset (Label (Fin n) (Fin k)))
    {t D : ℕ} (ht : 3 ≤ t) (htD : 50 * D ≤ t) :
    let E := TestTrajectory.error (SharedAsymptotic.order n)
    let vb := c ^ m * (n : ℝ) + m * E
    vb ≤ D → c ^ (T - m) * (4 * (n : ℝ)) + (T - m : ℕ) * E + 4 * vb ≤ D →
    T * (((n : ℝ) + n^2) * (6 / (n : ℝ)^10)) <
      mass (weight (fun i => (q i : ℝ))) (Exposed B q Z c) → Feasible n (k + t) := by
  classical
  intro E vb Vb Mb good
  have h := TerminalFresh.process B (by simpa using hk) (by simpa using hn) q m hmT hc hc'
    (by simpa using hs) Z ht htD
  simp only [Fintype.card_fin] at h
  have le := h Vb Mb
  let st (ω : Label (Fin n) (Fin k) → Fin T → Bool) :=
    (state (chart (Fin n) (Fin k)).support (system B) B Z ω T).1
  by_contra lack
  have no (ω : Label (Fin n) (Fin k) → Fin T → Bool) :
      ¬ ∃ x : Finset (Fin n) → Fin t, TerminalFresh.Safe (remain (graphEdges (Fin n)) (st ω))
        (OldColouring.colour (st ω)) x := by
    rintro ⟨x, hx⟩
    have inv := invariants B ω Z T
    exact lack (feasible B (st ω) (TestTrajectory.valid B ω Z T).1 inv.1 inv.2.2 ρ
      (fun e he => keep e (inv.1 he)) x hx)
  exact good.not_ge (le_trans (le_of_eq (congrArg (mass _) (funext fun ω => propext
    ⟨fun exp => ⟨exp, no ω⟩, And.left⟩))) le)

/-- **Two-window exposure requirement.** For retention $r$ and tolerance $b$, require some $0\leq
c<1$ and $m$ with $8c^m<b$. For all sufficiently large $n$, there must be a retention pattern for
the balanced palette, a catalogue of retained labels, deterministic rates with $q_iD(n)\leq1/48$,
and dummy deletions for which the exposure event over $2m$ rounds has probability strictly greater
than $12m(n+n^2)/n^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§1, equation (2))][joosMubayi2024] for the application; the formulation here is derived. -/
def Input (r : I) (b : ℝ) : Prop := ∃ c : ℝ, ∃ m : ℕ, 0 ≤ c ∧ c < 1 ∧ 8 * c^m < b ∧
  ∀ᶠ n : ℕ in atTop,
    let k := palette r n
    let instLabels := NibbleSquareEnvelope.enumeration (Fin n) (Fin k)
    ∃ (ρ : Fin n × Fin k → Bool) (B : Finset (Label (Fin n) (Fin k))) (q : Fin (2*m) → I)
      (Z : ℕ → Finset (Label (Fin n) (Fin k))), (∀ g ∈ B, Kept ρ g) ∧
      (∀ i, (q i : ℝ) * ResidualProfile.D n ≤ 1 / 48) ∧
      (2*m : ℕ) * (((n : ℝ) + n^2) * (6 / (n : ℝ)^10)) <
        mass (@weight _ _ _ instLabels (fun i => (q i : ℝ))) (Exposed B q Z c)

private theorem budget {ε : ℝ} (he : 0 < ε) : ∃ r : I, (5/6 : ℝ) ≤ r ∧ (r : ℝ) < 1 ∧
    ∀ᶠ n : ℕ in atTop, let k := palette r n; let D := ⌈(ε / 400) * n⌉₊
      k ≤ n ∧ 3 ≤ 50 * D ∧ ((k + 50 * D : ℕ) : ℝ) ≤ (5/6 + ε) * n := by
  let s := min (ε / 8) (1/12)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hs' : s ≤ 1/12 := min_le_right ..
  have hse : s ≤ ε/8 := min_le_left ..
  let r : I := ⟨1-s, by constructor <;> linarith⟩
  have hr : (5/6 : ℝ) ≤ r := by change (5/6 : ℝ) ≤ 1-s; linarith
  have rp : 0 < (r : ℝ) := by linarith
  refine ⟨r, hr, by change 1-s < 1; linarith, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (400 / ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : 400 < (n : ℝ) * ε := (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hn))
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have den : 0 < 6 * (r : ℝ) := by positivity
  have pk : (palette r n : ℝ) ≤ 5 * (n : ℝ) / (6 * r) := Nat.floor_le (by positivity)
  have ratio : 5 / (6 * (r : ℝ)) ≤ 5/6 + s := by
    apply (div_le_iff₀ den).mpr
    have rs : (r : ℝ) = 1-s := rfl
    nlinarith only [rs, mul_nonneg hs.le (sub_nonneg.mpr hr)]
  have kbound : (palette r n : ℝ) ≤ (5/6+s)*n := pk.trans
    ((by ring : 5*(n:ℝ)/(6*r) = (5/(6*r))*n).le.trans (mul_le_mul_of_nonneg_right ratio hn₀))
  let D := ⌈(ε / 400) * n⌉₊
  have ed : ε / 400 * n ≤ D := Nat.le_ceil _
  have de : (D : ℝ) < ε/400 * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have e0 : 0 < (D : ℝ) := by linarith
  constructor
  · exact_mod_cast kbound.trans ((mul_le_mul_of_nonneg_right
      (show 5/6+s ≤ 1 by linarith) hn₀).trans_eq
      (one_mul _))
  constructor
  · have hdegree := Nat.cast_pos.mp e0; change 3 ≤ 50 * D; omega
  · change ((palette r n + 50*D : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith only [kbound, de, hn', mul_le_mul_of_nonneg_right hse hn₀]

/-- **Reduction of the five-sixths limit to exposure.** If the two-window exposure requirement
holds at every retention $5/6\leq r<1$ and every tolerance $b>0$, then the least feasible palette
size for $n$ vertices divided by $n$ tends to $5/6$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§1, equation (2))][joosMubayi2024] for the application; the formulation here is derived. -/
theorem limit_from_exposure
    (input : ∀ r : I, (5/6 : ℝ) ≤ r → (r : ℝ) < 1 → ∀ b : ℝ, 0 < b → Input r b) :
    Tendsto (fun n : ℕ => ((sInf {k : ℕ | Feasible n k} : ℕ) : ℝ) / n) atTop (nhds (5/6)) := by
  apply PaletteLimit.of_eventual_upper Feasible (fun n hn => FourFiveLower.lower_minimum hn)
  intro ε hε
  obtain ⟨r, hr, hr', hb⟩ := budget hε
  let b := ε / 400
  obtain ⟨c, m, hc, hc', small, pro⟩ := input r hr hr' b (by dsimp [b]; positivity)
  have lim := PhaseLimits.error_ratio.const_mul (5 * (m : ℝ))
  rw [mul_zero] at lim
  have slack : 0 < b - 8*c^m := by linarith only [small]
  filter_upwards [pro, hb, eventually_ge_atTop 2, lim.eventually_lt_const slack] with n hh num hn he
  let k := palette r n
  let instLabels := NibbleSquareEnvelope.enumeration (Fin n) (Fin k)
  obtain ⟨ρ,B,q,Z,keep,safe,ex⟩ := hh
  let D := ⌈b * n⌉₊
  let E := TestTrajectory.error (SharedAsymptotic.order n)
  have nn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have margin : (5 * (m : ℝ)) * E < (b - 8*c^m) * n := by
    apply (div_lt_iff₀ nn).mp; simpa [mul_div_assoc, E] using he
  have e₀ : 0 ≤ E := by
    have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    dsimp [E, TestTrajectory.error, GroupedMoment.slack]; positivity
  have lo : b * n ≤ D := Nat.le_ceil _
  have vb : c^m * n + m * E ≤ (D : ℝ) := by
    nlinarith only [lo, margin, mul_nonneg (pow_nonneg hc m) nn.le,
      mul_nonneg (Nat.cast_nonneg m) e₀]
  have mb : c^m * (4 * n) + m * E + 4*(c^m * n + m * E) ≤ (D : ℝ) := by
    linarith only [lo, margin]
  refine ⟨k + 50 * D, finite B ρ keep num.1 hn q m (by omega) hc hc'.le safe Z num.2.1
    (le_refl (50*D)) vb ?_ ex, num.2.2⟩
  simpa only [show 2*m-m=m by omega] using mb

end ExposureBridge

end FourFiveColouring
