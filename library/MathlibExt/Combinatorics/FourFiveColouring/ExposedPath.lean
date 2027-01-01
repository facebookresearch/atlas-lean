/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.JointTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translate the joint trajectory into the exposure required for both covering phases. -/

@[expose] public section

namespace FourFiveColouring

namespace NibbleStability

open Finset Filter FiniteNibble MarkedTriangleIncidence MarkedTriangleDegrees AlternatingSquare
open HistoricalEnvelope HistoryUnion unitInterval TrackingPath NibbleBounds MeasuredRound
open RootInitialization MergedPalette TrackedRows TestCoverage

/-- **Tracked coordinates of the retained catalogue.** The coordinate set is the disjoint union of
$\binom{V}{2}$ and those copies $(v,i)$ whose retention bits are true.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
noncomputable def active {V C : Type*} [Fintype V] [Fintype C] (ρ : V × C → Bool) :=
  (ResidualGraph.graphEdges V).disjSum (univ.filter fun z => ρ z = true)

/-- **Containment of retained coordinates.** For finite $V,C$ and any retention pattern, the
tracked coordinate set is contained in $\binom{V}{2}\sqcup(V\times C)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem active_sub {V C : Type*} [Fintype V] [Fintype C] (ρ : V × C → Bool) :
    active ρ ⊆ coords V C := by intro x hx; cases x <;> simp_all [active,coords]

/-- **A retained triangle uses only tracked coordinates.** For any retained label $g$, every graph
edge or vertex-colour copy in its support belongs to the coordinate set tracked for that retention
pattern.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem support_active {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (E V C)] (ρ : V × C → Bool) {g : E V C} (hg : g ∈ base ρ) :
    (chart V C).support g ⊆ active ρ := by
  classical
  intro x hx
  cases x with
  | inl e => exact inl_mem_disjSum.mpr (mem_powersetCard.mpr
      ⟨subset_univ _, (mem_powersetCard.mp (inl_mem_disjSum.mp hx)).2⟩)
  | inr z => exact inr_mem_disjSum.mpr (mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hg).2.2 _ (inr_mem_disjSum.mp hx)⟩)

/-- **A tracked path supplies edge exposure.** Suppose a no-deletion trajectory on retained
coordinates stays within its normalized error allowance through time $2m$. If $R,f>0$, the
reference star sizes satisfy $d_i\geq f$, $q_iR=\eta/d_i$, and every allowance is at most $f/2$,
the path satisfies the graph-edge exposure condition with $c=1-\eta/4$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem exposed {n k m : ℕ} (ρ : Fin n × Fin k → Bool)
    (B : Finset (E (Fin n) (Fin k))) {R ℓ η f C : ℝ} (rp : 0 < R) (fp : 0 < f)
    (q : Fin (2 * m) → I) (rate : ∀ t, (q t : ℝ) * R = η / ExposureSchedule.star ℓ η t)
    (floor : ∀ t : Fin (2 * m), f ≤ ExposureSchedule.star ℓ η t)
    (tubeSmall : ∀ i ≤ 2 * m, tube C η i ≤ f / 2) (ω : E (Fin n) (Fin k) → Fin (2 * m) → Bool)
    (path : ∀ i ≤ 2 * m, Tracks B (Old B ω i) (Pool B ω i) (active ρ) R ℓ η i (tube C η i)) :
    ExposureBridge.Exposed B q (fun _ => ∅) (1 - η / 4) ω := by
  intro t x hx
  have h := mem_sdiff.mp hx
  have inc : Sum.inl x ∈ active ρ := inl_mem_disjSum.mpr h.1
  have miss : Sum.inl x ∉ (Old B ω t).biUnion (chart (Fin n) (Fin k)).support := by
    intro hh
    obtain ⟨g,hg,hx⟩ := mem_biUnion.mp hh
    exact h.2 (mem_biUnion.mpr ⟨g,hg,inl_mem_disjSum.mp hx⟩)
  have close := (path t (by omega)).coord _ inc miss
  let d := ExposureSchedule.star ℓ η t
  have pos := fp.trans_le (floor t)
  have exact' : (q t : ℝ)*(R*d) = η := by rw [← mul_assoc,rate]; exact div_mul_cancel₀ _ pos.ne'
  have δ := (tubeSmall t (by omega)).trans (div_le_div_of_nonneg_right (floor t) (by norm_num))
  have lo := (abs_le.mp close).1
  change -(tube C η t * R) ≤ deg (Pool B ω t) (.inl x) - R*d at lo
  have v : R*d/2 ≤ deg (Pool B ω t) (.inl x) := by
    nlinarith only [lo,mul_le_mul_of_nonneg_right δ rp.le]
  nlinarith only [mul_le_mul_of_nonneg_left v (q t).2.1,exact']

/-- **Lower bound from the mass of a complement.** On a finite space with nonnegative weights
summing to one, if $P\subseteq S$ and the complement of $P$ has mass at most $b$, then $S$ has
mass at least $1-b$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem mass_floor {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (nn : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (P S : Ω → Prop) (h : ∀ x, P x → S x) {b : ℝ} (bound : mass w (fun x => ¬ P x) ≤ b) :
    1-b ≤ mass w S := by
  classical
  have eq : mass w P + mass w (fun x => ¬ P x) = 1 := by
    unfold mass; rw [← sum_add_distrib,← total]; apply sum_congr rfl
    intro x _; by_cases hh : P x <;> simp [hh]
  have hi := mass_mono w nn h
  linarith

/-- **Separation of the two exceptional probabilities.** For each fixed number of rounds $T$,
eventually $6T(n+n^2)/n^{10}<1-(200T+6)/n^5-3/n^6$ as $n$ tends to infinity.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem prob_gap (T : ℕ) : ∀ᶠ n : ℕ in atTop,
    T * (((n : ℝ) + n ^ 2) * (6 / (n : ℝ) ^ 10)) <
      1 - (T * (200 / (n : ℝ) ^ 5) + 6 / (n : ℝ) ^ 5 + 3 / (n : ℝ) ^ 6) := by
  filter_upwards [eventually_ge_atTop (500*T+100)] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sum : 500*(T:ℝ)+100 ≤ n := by exact_mod_cast hn
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have cp (i j : ℕ) (h : i ≤ j := by decide) : (n:ℝ)^i ≤ (n:ℝ)^j := pow_le_pow_right₀ n1 h
  field_simp
  have b := mul_le_mul_of_nonneg_right sum (pow_nonneg pos.le 9)
  nlinarith only [b,cp 2 9,cp 1 9,cp 5 9,cp 4 9,cp 9 10,
    mul_le_mul_of_nonneg_left (cp 2 9) (Nat.cast_nonneg T),
    mul_le_mul_of_nonneg_left (cp 1 9) (Nat.cast_nonneg T),
    mul_le_mul_of_nonneg_left (cp 5 9) (Nat.cast_nonneg T),one_le_pow₀ (n := 9) n1]

end NibbleStability

attribute [inherit_doc NibbleStability.active] NibbleStability.active.eq_1

end FourFiveColouring
