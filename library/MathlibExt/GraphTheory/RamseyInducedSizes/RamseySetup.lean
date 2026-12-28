/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.LinearRichSet
public import MathlibExt.GraphTheory.RamseyInducedSizes.DiscrepancyReservoir
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.GraphTheory.RamseyInducedSizes.TupleTests
import MathlibExt.GraphTheory.RamseyInducedSizes.SetupScales
import MathlibExt.GraphTheory.RamseyInducedSizes.ThreeDegreeMatching
import Mathlib.Tactic.Linarith

/-!
# Discrepancy and a diverse matching in Ramsey graphs

The rich-set extraction gives a single reciprocal density threshold for all tuple sizes up
to 65. Two samples preserve the large disagreement sets, so the matching found in the unused
vertices remains diverse on the selected reservoir.

Source: [M. Kwan and B. Sudakov, *Proof of a conjecture on induced subgraphs of Ramsey graphs*
(§4, Lemma 4.2)][kwanSudakov2019Induced].
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Filter Finset

open Classical in
/-- Number of edges of `G` all of whose endpoints belong to `A`. -/
@[expose] public noncomputable def edgesIn {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

/-- Disjoint switching groups of size `s`, a reservoir of size `l` or `2l`, and at least `n^(3/4)`
disjoint petals of one positive size at most 65 outside all three groups. The weighted score
rises by at least `gap`; all petals share the three degree totals and every distinct pair of
petals has at least `sep` multiplicity disagreements on the reservoir. -/
@[expose] public def HasDiscrepancySetup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s l : ℕ) (α gap sep : ℝ) : Prop :=
  ∃ L H Y : Finset (Fin n), ∃ M : Finset (Finset (Fin n)), ∃ k d₁ d₂ d₃ : ℕ,
    L.card = s ∧ H.card = s ∧ (Y.card = l ∨ Y.card = 2 * l) ∧
    Disjoint L H ∧ Disjoint L Y ∧ Disjoint H Y ∧ 0 < k ∧ k ≤ 65 ∧
    (n : ℝ) ^ (3 / 4 : ℝ) ≤ M.card ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧
    gap ≤ (edgesIn G H + α * entries G.Adj H Y) - (edgesIn G L + α * entries G.Adj L Y) ∧
    (∀ x ∈ M, Disjoint x (L ∪ H ∪ Y) ∧ x.card = k ∧ entries G.Adj x L = d₁ ∧
      entries G.Adj x H = d₂ ∧ entries G.Adj x Y = d₃) ∧
    (M : Set (Finset (Fin n))).Pairwise (fun x y => sep ≤ (disagreements G Y x y).card)

private theorem half_floor_ratio {N Q : ℕ} (hq : 0 < Q) (hn : Q ≤ N) :
    1 / (2 * (Q : ℝ)) * N ≤ (N / Q : ℕ) := by
  have h := Nat.mod_add_div N Q
  have h1 := Nat.mod_lt N hq
  have h2 := Nat.le_mul_of_pos_right Q (Nat.div_pos hn hq)
  have hN : N ≤ 2 * (Q * (N / Q)) := by omega
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  exact_mod_cast (by simpa only [← Nat.mul_assoc, Nat.mul_comm (N / Q)] using hN :
    N ≤ N / Q * (2 * Q))

/-- For every `C > 0` there are positive `c, γ, ζ` such that every sufficiently large `C`-Ramsey
graph has a discrepancy setup at each integer `c n ≤ l ≤ 2 c n` and every real `α ≥ 1/2`.
The switching groups have `⌊c n⌋` vertices, the gap is `γ n^(3/2)` and the reservoir separation
is `ζ n`; these constants do not depend on `l` or `α`. -/
public theorem ramsey_discrepancy_setup (C : ℝ) (hC : 0 < C) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ ζ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (G.cliqueNum : ℝ) < C * Real.log n →
        (G.indepNum : ℝ) < C * Real.log n → ∀ l : ℕ, c * n ≤ l → (l : ℝ) ≤ 2 * c * n →
        ∀ α : ℝ, 1 / 2 ≤ α →
          HasDiscrepancySetup G ⌊c * n⌋₊ l α (γ * (n : ℝ) ^ (3 / 2 : ℝ)) (ζ * n) := by
  obtain ⟨q, hq, hrich⟩ := exists_linear_rich_set C hC
  let d := q ^ 65
  obtain ⟨a, ha, hreserv⟩ := hrich d (pow_pos hq _)
  let c := a / 100
  have hc : 0 < c := by dsimp only [c]; positivity
  have hac : a = 100 * c := by dsimp only [c]; ring
  let η := min c (1 / (q : ℝ)^2)
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hη : 0 < η := lt_min hc (by positivity)
  have heta : (q : ℝ)^2 * η ≤ 1 := by
    calc
      _ ≤ (q : ℝ)^2 * (1 / (q : ℝ)^2) := mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _)
      _ = _ := by field_simp
  let Q := q ^ 66
  let δ := 1 / (2 * (Q : ℝ))
  have hQ : 0 < Q := pow_pos hq _
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨γ, hγ, hscale⟩ := exists_discrepancy_scale c η hc hη
  refine ⟨c, hc, γ, hγ, δ * c / 4, by positivity, ?_⟩
  filter_upwards [hreserv, hscale, eventually_capture_losses c δ hc hδ, three_degree_matching c hc,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / c),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((Q : ℝ) / a),
    eventually_ge_atTop 1] with n hres hsc hloss hmatch hnc hnQ hn G inst hcl hin l hl h2l α hα
  obtain ⟨U, hUc, b, hbU, hr⟩ := hres G hcl hin
  let s := ⌊c * (n : ℝ)⌋₊
  have hs : 0 < s := Nat.floor_pos.mpr (by linarith only [(div_le_iff₀ hc).mp hnc])
  have hsl : (s : ℝ) ≤ c * n := Nat.floor_le (by positivity)
  have hlp : 0 < l := by
    exact_mod_cast (show (0 : ℝ) < l from (by positivity : 0 < c * (n : ℝ)).trans_le hl)
  have hUn : U.card ≤ n := by simpa using card_le_univ U
  have hbig : 100 * c * n ≤ U.card := hac ▸ hUc
  have hspace : 2 * (3 * s + 2 * l) ≤ U.card := by
    have hcn : 0 ≤ c * (n : ℝ) := by positivity
    exact_mod_cast (by linarith only [hbig, hsl, h2l, hcn] : 2 * (3 * (s : ℝ) + 2 * l) ≤ U.card)
  have hNQ : Q ≤ U.card := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hQa : (Q : ℝ) ≤ (n : ℝ) * a := (div_le_iff₀ ha).mp hnQ
    linarith only [hQa, hUc]
  have hN : 0 < U.card := hQ.trans_le hNQ
  let t := U.card / Q
  let F := tupleTests G U 65 t
  have htest (D : Finset (Fin n)) (hD : D ∈ F) : D ⊆ U ∧ δ * U.card ≤ D.card := by
    obtain ⟨hDU, hsz⟩ := tupleTest_spec G hD
    exact ⟨hDU, (half_floor_ratio hQ hNQ).trans (Nat.cast_le.mpr hsz)⟩
  have hcnt := card_tupleTests_le G U 65 t hn hUn
  obtain ⟨hfull, hhalf⟩ := hloss l F.card hl hcnt
  have hlow : η * U.card ≤ 2 * (l : ℝ) := by
    have he := mul_le_mul (min_le_left c (1 / (q : ℝ)^2))
      (Nat.cast_le.mpr hUn : (U.card : ℝ) ≤ n) (Nat.cast_nonneg _) hc.le
    linarith only [hl, he, (Nat.cast_nonneg (α := ℝ) l)]
  obtain ⟨L,hLU,H,hHU,Y,hYU,hL,hH,hY,hLH,hLY,hHY,hcap,hgap⟩ :=
    discrepancy_reservoir G U F (fun x => (edgesIn G x : ℝ)) hr hq
      (Nat.le_self_pow (by decide : 65 ≠ 0) q) hs hlp hspace hη hδ.le (by linarith : 0 ≤ α)
      heta hlow htest hfull hhalf
  let A := U \ (L ∪ H ∪ Y)
  have hAU : A ⊆ U := sdiff_subset
  have hA : c * n ≤ A.card := by
    have hrem := le_card_sdiff (L ∪ H ∪ Y) U
    have h1 := card_union_le L H
    have h2 := card_union_le (L ∪ H) Y
    have hz : U.card ≤ A.card + 2 * s + 2 * l := by dsimp only [A]; omega
    have hz' : (U.card : ℝ) ≤ A.card + 2 * (s : ℝ) + 2 * l := by exact_mod_cast hz
    linarith only [hbig, hsl, h2l, hz', mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨M,k,c₁,c₂,c₃,hk,hkK,hm,hMd,hall,hsep⟩ := hmatch G U A L H Y d q b hAU hA hr hq
    le_rfl (hbU.trans hUn)
  refine ⟨L,H,Y,M,k,c₁,c₂,c₃,hL,hH,hY,hLH,hLY,hHY,hk,hkK,hm,hMd,
    (hsc U.card b hN hUn hbU α hα).trans hgap, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxA, hxc, h₁, h₂, h₃⟩ := hall x hx
    exact ⟨disjoint_sdiff_self_left.mono_left hxA, hxc, h₁, h₂, h₃⟩
  · intro x hx y hy hxy
    obtain ⟨hxA, hxc, _⟩ := hall x hx
    obtain ⟨hyA, hyc, _⟩ := hall y hy
    have hD : disagreements G U x y ∈ F := mem_tupleTests G (hxA.trans hAU) (hyA.trans hAU)
      hxc hyc hkK (hsep hx hy hxy)
    rw [disagreements_restrict G hYU]
    apply le_trans _ (hcap _ hD)
    nlinarith only [mul_le_mul_of_nonneg_left hl hδ.le]

end MathlibExt.GraphTheory.RamseyInducedSizes
