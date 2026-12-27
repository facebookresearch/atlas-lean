/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sums of caustic-cut segment lengths of odd N-periodics in the elliptic billiard (k₁₁₈)

Reznik, Garcia and Koiller, Eighty New Invariants of N-Periodics in the Elliptic Billiard, Table 2,
invariant `k₁₁₈`: for odd `N`, the sums `∑ l_i` and `∑ r_i` are invariant over the Poncelet family
of `N`-periodic billiard orbits in an ellipse tangent to a fixed confocal caustic, with common value
`L/2`, `L` the perimeter; the caustic contact point `P''_i` of the side `P_i P_{i+1}` cuts it into
`l_i = |P''_i - P_i|` and `r_i = |P_{i+1} - P''_i|`.
-/

module

public import MathlibExt.Dynamics.EllipticBilliardPonceletShared
import MathlibExt.Dynamics.EllipticBilliard.Step
import MathlibExt.Dynamics.EllipticBilliard.Length
import MathlibExt.Dynamics.EllipticBilliard.Orbit
import MathlibExt.Dynamics.EllipticBilliard.Segments
import MathlibExt.Dynamics.EllipticBilliard.Sums
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Dynamics.EllipticBilliardOddSegmentSumsAMR50Problem0009Wanted

/-!
Source: D. Reznik, R. Garcia and J. Koiller, Eighty New Invariants of N-Periodics in the Elliptic
Billiard, arXiv:2004.12497v11 (2020; Arnold Math. J. 7 (2021), 341-355), Table 2, invariant k₁₁₈.
UnsolvedMath record UM-05100009 (`AMR-050-0009`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The table is the ellipse `x²/a² + y²/b² = 1`, `0 < b < a`, in standard position (the invariant is
unchanged by isometries); the caustic is the confocal ellipse `x²/(a² - λ) + y²/(b² - λ) = 1`, `0 <
λ < b²`; the Poncelet family is the set of `N`-periodic orbits with turning number one
(`PonceletOrbit a b λ N` of `MathlibExt/Dynamics/EllipticBilliardPonceletShared.lean`: vertices `(a
cos tᵢ, b sin tᵢ)` with `t` strictly increasing and `t (i + N) = t i + 2π`, every side touching the
caustic at an interior point `P''_i`). `l_i = |P''_i - P_i|`, `r_i = |P_{i+1} - P''_i|`, sums and
products over one period `i < N`. `N ≥ 3` excludes the degenerate two-periodic orbits.
Stachel writes `r_i = |Q_{i-1} P_i|`, which is `r_{i-1}` here; the sums over a period are the
same. Only turning number one is formalized (the family the source computes); Stachel's theorem also
covers self-intersecting orbits. Numerically `∑ l_i = ∑ r_i = L/2` on every family checked (`a/b ∈
{1.1, 1.5, 2, 3}`, odd `N ≤ 11`, eight orbits each, spread below `1e-13`).
-/

open MathlibExt.Dynamics.EllipticBilliardPonceletShared

/-- Reznik–Garcia–Koiller, invariant `k₁₁₈`: for odd `N`, the sums `∑ l_i` and `∑ r_i` of the
segment lengths cut on the sides by the caustic contact points both equal half the perimeter, and
they are the same for every orbit of the Poncelet family of `N`-periodic orbits (turning number
one) tangent to a fixed confocal elliptic caustic. -/
def oddSegmentSumsInvariant : Prop :=
  ∀ (a b lam : ℝ) (N : ℕ), 0 < b → b < a → 0 < lam → lam < b ^ 2 → 3 ≤ N → Odd N →
    (∀ O : PonceletOrbit a b lam N,
      ∑ i ∈ Finset.range N, O.l i = O.perimeter / 2 ∧
        ∑ i ∈ Finset.range N, O.r i = O.perimeter / 2) ∧
    ∀ O O' : PonceletOrbit a b lam N,
      ∑ i ∈ Finset.range N, O.l i = ∑ i ∈ Finset.range N, O'.l i ∧
        ∑ i ∈ Finset.range N, O.r i = ∑ i ∈ Finset.range N, O'.r i

end MathlibExt.Dynamics.EllipticBilliardOddSegmentSumsAMR50Problem0009Wanted

open Real MathlibExt.Dynamics.EllipticBilliardPonceletShared

namespace MathlibExt.Dynamics.EllipticBilliard

private lemma perimeter_eq_sums {a b lam : ℝ} {N : ℕ} (O : PonceletOrbit a b lam N) :
    O.perimeter = (∑ i ∈ Finset.range N, O.l i) + ∑ i ∈ Finset.range N, O.r i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => side_eq_add O i

/-- Fix a table with semiaxes `0 < b < a`, the inner confocal caustic given by
`0 < lam < b ^ 2`, and a period `N ≥ 3`. All turning-number-one orbits for these
parameters, if any, have a common perimeter. For odd `N` their left and right
segment sums agree. Derived here using a length potential and half-turn symmetry. -/
lemma common_perimeter_and_segments {a b lam : ℝ} {N : ℕ}
    (hb : 0 < b) (hab : b < a) (hl : 0 < lam) (hlb : lam < b ^ 2) (hN : 3 ≤ N) :
    ∃ L : ℝ, ∀ O : PonceletOrbit a b lam N, O.perimeter = L ∧
      (Odd N → ∑ i ∈ Finset.range N, O.l i = ∑ i ∈ Finset.range N, O.r i) := by
  let A := Real.sqrt (a ^ 2 - lam)
  let B := Real.sqrt (b ^ 2 - lam)
  have hla : lam < a ^ 2 := by nlinarith
  have hA : 0 < A := Real.sqrt_pos.2 (sub_pos.2 hla)
  have hB : 0 < B := Real.sqrt_pos.2 (sub_pos.2 hlb)
  have hA2 : A ^ 2 = a ^ 2 - lam := Real.sq_sqrt (by linarith)
  have hB2 : B ^ 2 = b ^ 2 - lam := Real.sq_sqrt (by linarith)
  have ha : A < a := by nlinarith [hb.trans hab]
  have hb' : B < b := by nlinarith
  have hc : a ^ 2 - A ^ 2 = b ^ 2 - B ^ 2 := by linarith
  obtain ⟨F, hd, hm, hπ, hF⟩ := exists_step ((one_lt_div hA).2 ha) ((one_lt_div hB).2 hb')
  have hlink (t : ℝ) : Link (a / A) (b / B) t (F t) := (hF t _).2 rfl
  obtain ⟨C, V, hV, D, hD⟩ := exists_length_potential hA ha hB hb' hc hd hlink
  let T := fun t => spanLength a b A B t (F t)
  have hT (t : ℝ) : T (t + π) = T t := by
    unfold T
    rw [hπ, spanLength_add_pi]
  refine ⟨N * (2 * C) + D, fun O => ?_⟩
  have hdata (i : ℕ) : O.anomaly (i + 1) = F (F (O.anomaly i)) ∧
      O.contact i = ellipsePoint A B (F (O.anomaly i)) := by
    obtain ⟨u, h₁, h₂, hq⟩ := orbit_links O hN hb hab hl hA hB hA2 hB2 hF i
    have hu := (hF _ _).1 h₁
    rw [hu] at h₂ hq
    exact ⟨(hF _ _).1 h₂, hq⟩
  have hx (i : ℕ) := (hdata i).1
  have hlen := segment_formula O hc hx (fun i => (hdata i).2)
  have hl' (i : ℕ) : O.l i = T (O.anomaly i) := (hlen i).1
  have hr' (i : ℕ) : O.r i = T (F (O.anomaly i)) := (hlen i).2
  constructor
  · calc
      O.perimeter = (∑ i ∈ Finset.range N, O.l i) + ∑ i ∈ Finset.range N, O.r i :=
        perimeter_eq_sums O
      _ = _ := by
        simp_rw [hl', hr']
        exact turn_sum (T := T) hx O.anomaly_add_period hV hD
  · intro hodd
    simp_rw [hl', hr']
    exact odd_sums_eq hm hπ hx O.anomaly_add_period hT hodd

end MathlibExt.Dynamics.EllipticBilliard

namespace MathlibExt.Dynamics.EllipticBilliardOddSegmentSumsAMR50Problem0009Wanted

open MathlibExt.Dynamics.EllipticBilliard

/--
**Segment-length sums equal half the perimeter for odd Poncelet billiard orbits.**

Fix a noncircular elliptic table with semiaxes `0 < b < a`, a strictly interior confocal elliptic
caustic with `0 < lam < b ^ 2`, and an odd period `N ≥ 3`. Consider orbits that make one
turn in `N` sides. Each contact point splits its side into an initial segment of length
`l_i` and a final segment of length `r_i`. For every such orbit, `∑ l_i = ∑ r_i = L/2`,
where the perimeter `L` is common to the whole family.

Stachel's Theorem 4.5 also covers self-intersecting orbits. His Lemma 4.4 gives the
common perimeter for a fixed family.

Source: D. Reznik, R. Garcia and J. Koiller, Eighty New Invariants of N-Periodics in the Elliptic
Billiard, arXiv:2004.12497v11 (2020; Arnold Math. J. 7 (2021), 341-355), Table 2, invariant k₁₁₈;
resolution: H. Stachel, The geometry of billiards in ellipses and their Poncelet grids, J. Geom. 112
(2021), Paper No. 40; arXiv:2105.03362, Theorem 4.5: in each N-sided periodic billiard opposite
segments are congruent, and for odd N, Σ l_i = Σ r_i = L_e/2; Lemma 4.4: the length L_e of a
periodic N-sided billiard with an ellipse as caustic is independent of the initial vertex; Section
4.2 presents these as new proofs of the invariant k118 of [RGK, Table 2],
https://doi.org/10.1007/s00022-021-00606-2.
-/
public theorem oddSegmentSumsInvariant_holds : oddSegmentSumsInvariant := by
  intro a b lam N hb hab hl hlb hN hodd
  obtain ⟨L, hL⟩ := common_perimeter_and_segments hb hab hl hlb hN
  have halves (O : PonceletOrbit a b lam N) :
      ∑ i ∈ Finset.range N, O.l i = O.perimeter / 2 ∧
        ∑ i ∈ Finset.range N, O.r i = O.perimeter / 2 := by
    have hadd := perimeter_eq_sums O
    have heq := (hL O).2 hodd
    constructor <;> linarith only [hadd, heq]
  refine ⟨halves, fun O O' => ?_⟩
  rw [(halves O).1, (halves O).2, (halves O').1, (halves O').2, (hL O).1, (hL O').1]
  exact ⟨rfl, rfl⟩

end MathlibExt.Dynamics.EllipticBilliardOddSegmentSumsAMR50Problem0009Wanted
