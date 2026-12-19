/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquitable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Laminar patterns under cell-type-weighted lateral inhibition

Defines contact weights, normalized inputs and layer-constant states, and studies
heterogeneous laminar equilibria and the necessary derivative bound.

Sources: J. W. Moore, T. C. Dale, T. E. Woolley, "Algebraic framework for determining
laminar pattern bifurcations by lateral-inhibition in 2D and 3D bilayer geometries",
arXiv:2104.12142 (2021), sections "Theory" and "Theoretical results",
https://doi.org/10.48550/arXiv.2104.12142; published as "Polarity-driven laminar pattern
formation by lateral-inhibition in 2D and 3D bilayer geometries", IMA Journal of Applied
Mathematics (2022), https://doi.org/10.1093/imamat/hxac011.
-/

@[expose] public section

namespace WantedExt.Biology.LaminarPatternsWanted

open Set Filter Topology

open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

/-- The contact weight between cells `i` and `j` of the two-type graph `G`: `w₁` if they are
adjacent and of the same type, `w₂` if they are adjacent and of different types, and `0` if they
are not adjacent. `true` labels luminal cells and `false` labels basal cells (Moore, Dale and
Woolley, equation (2.4)). -/
def contactWeight {A : Type*} (G : SimpleGraph (A × Bool)) [DecidableRel G.Adj]
    (w₁ w₂ : ℝ) (i j : A × Bool) : ℝ :=
  if G.Adj i j then if i.2 = j.2 then w₁ else w₂ else 0

/-- Input from neighboring outputs, normalized by the common total contact weight. -/
noncomputable def weightedInput {A X : Type*} [Fintype A] (G : SimpleGraph (A × Bool))
    [DecidableRel G.Adj] (n₁ n₂ : ℕ) (w₁ w₂ : ℝ) (h : X → ℝ)
    (x : A × Bool → X) (i : A × Bool) : ℝ :=
  (∑ j, contactWeight G w₁ w₂ i j * h (x j)) / (n₁ * w₁ + n₂ * w₂)

/-- A configuration with one common state in each layer. -/
def laminarState {A X : Type*} (xL xB : X) (i : A × Bool) : X :=
  if i.2 then xL else xB

private theorem scalar_laminar (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (T : ℝ → ℝ) (hregular : ContDiffOn ℝ 1 T (Ici 0))
    (hpositive : ∀ u ∈ Ici (0 : ℝ), 0 < T u)
    (hdecreasing : AntitoneOn T (Ici 0))
    (s : ℝ) (hs : 0 ≤ s) (hfixed : s = T s)
    (hunstable : a + b < (b - a) * |deriv T s|) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u ≠ v ∧
      (a + b) * u = a * T u + b * T v ∧
      (a + b) * v = b * T u + a * T v := by
  have hb : 0 < b := ha.trans hab
  have hsum : 0 < a + b := add_pos ha hb
  have hs' : 0 < s := hfixed ▸ hpositive s hs
  let P : ℝ → ℝ := fun x => T (max x 0)
  have hPcont : Continuous P :=
    hregular.continuousOn.comp_continuous (continuous_id.max continuous_const)
      (fun x => le_max_right x 0)
  have hPanti : Antitone P := by
    intro x y hxy
    exact hdecreasing (le_max_right x 0) (le_max_right y 0) (max_le_max hxy le_rfl)
  have hPT : P =ᶠ[𝓝 s] T := by
    filter_upwards [Ioi_mem_nhds hs'] with x hx
    simp [P, max_eq_left hx.le]
  have hTderiv : HasDerivAt T (deriv T s) s :=
    (hregular.contDiffAt (Ici_mem_nhds hs')).differentiableAt_one.hasDerivAt
  have hPderiv : HasDerivAt P (deriv T s) s :=
    hTderiv.congr_of_eventuallyEq hPT
  have hderiv : deriv T s ≤ 0 := hPderiv.nonpos_of_antitone hPanti
  let K : ℝ → ℝ := fun x => x - P x
  have hKcont : Continuous K := continuous_id.sub hPcont
  have hKmono : StrictMono K := by
    intro x y hxy
    have hp := hPanti hxy.le
    dsimp [K]
    linarith
  have hKsurj : Function.Surjective K := by
    intro y
    let l := min 0 (y + T 0)
    let r := max 0 (y + T 0)
    have hl : l ≤ 0 := min_le_left _ _
    have hr : 0 ≤ r := le_max_left _ _
    have hlr : l ≤ r := hl.trans hr
    have hleft : K l ≤ y := by
      have hly : l ≤ y + T 0 := min_le_right _ _
      simp only [K, P, max_eq_right hl]
      linarith
    have hright : y ≤ K r := by
      have hyr : y + T 0 ≤ r := le_max_right _ _
      have hp := hdecreasing (show (0 : ℝ) ∈ Ici 0 from le_rfl) hr hr
      simp only [K, P, max_eq_left hr]
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hlr hKcont.continuousOn ⟨hleft, hright⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := hKmono.orderIsoOfSurjective K hKsurj
  have he : ∀ x, e x = K x := fun _ => rfl
  have he0 : e 0 = -T 0 := by simp [he, K, P]
  have hes : e s = 0 := by simp [he, K, P, max_eq_left hs, ← hfixed]
  let g : ℝ → ℝ := fun x => e.symm (-e x)
  have hgcont : Continuous g := e.symm.continuous.comp e.continuous.neg
  have heg : ∀ x, e (g x) = -e x := fun x => e.apply_symm_apply _
  have hgs : g s = s := by
    apply e.injective
    rw [heg, hes, neg_zero]
  let U := e.symm (T 0)
  have heU : e U = T 0 := e.apply_symm_apply _
  have hU : s < U := by
    apply e.strictMono.lt_iff_lt.mp
    rw [hes, heU]
    exact hpositive 0 le_rfl
  have hgU : g U = 0 := by
    apply e.injective
    rw [heg, heU, he0]
  have hgnonneg : ∀ x ∈ Icc 0 U, 0 ≤ g x := by
    intro x hx
    apply e.le_iff_le.mp
    rw [heg, he0]
    have hxe : e x ≤ T 0 := by simpa [heU] using e.monotone hx.2
    linarith
  let c := (b - a) / (a + b)
  have hc : 0 < c := div_pos (sub_pos.mpr hab) hsum
  have hc1 : c < 1 := (div_lt_one hsum).mpr (by linarith)
  have hcderiv : 1 + c * deriv T s < 0 := by
    have habs : |deriv T s| = -deriv T s := abs_of_nonpos hderiv
    have hprod : (a + b) * c = b - a := by dsimp [c]; field_simp
    rw [habs] at hunstable
    have hprod' := congrArg (fun z => z * deriv T s) hprod
    by_contra hbad
    have hmul := mul_nonneg hsum.le (le_of_not_gt hbad)
    nlinarith only [hunstable, hprod', hmul]
  have hKderiv : HasDerivAt K (1 - deriv T s) s :=
    (hasDerivAt_id s).sub hPderiv
  have hgderiv : HasDerivAt g (-1) s := by
    have hKd : HasDerivAt (fun x => e x) (1 - deriv T s) (g s) := by
      simpa only [hgs, he] using hKderiv
    have hneg : HasDerivAt (fun x => -e x) (-(1 - deriv T s)) s := by
      convert hKderiv.neg using 1
      funext x
      simp only [he, Pi.neg_apply]
    have hd := HasDerivAt.of_comp_left hgcont.continuousAt hKd hneg
      (by linarith : 1 - deriv T s ≠ 0) (Filter.Eventually.of_forall heg)
    convert hd using 1
    field_simp [show 1 - deriv T s ≠ 0 by linarith only [hderiv]]
  let L : ℝ → ℝ := fun x => x + c * P x
  let H : ℝ → ℝ := fun x => L x - L (g x)
  have hLcont : Continuous L := continuous_id.add (continuous_const.mul hPcont)
  have hHcont : Continuous H := hLcont.sub (hLcont.comp hgcont)
  have hLderiv : HasDerivAt L (1 + c * deriv T s) s :=
    (hasDerivAt_id s).add (hPderiv.const_mul c)
  have hHderiv : HasDerivAt H (2 * (1 + c * deriv T s)) s := by
    have hLd : HasDerivAt L (1 + c * deriv T s) (g s) := by
      simpa only [hgs] using hLderiv
    have hcomp := hLd.comp s hgderiv
    convert hLderiv.sub hcomp using 1
    · funext x
      simp only [H, Pi.sub_apply, Function.comp_apply]
    · ring
  have hHs : H s = 0 := by simp [H, hgs]
  have hneg : ∀ᶠ x in 𝓝[>] s, slope H s x < 0 :=
    (hHderiv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)).eventually
      (Iio_mem_nhds (by linarith : 2 * (1 + c * deriv T s) < 0))
  have hnear : ∀ᶠ x in 𝓝[>] s, x < U :=
    (show ∀ᶠ x in 𝓝 s, x < U from Iio_mem_nhds hU).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hxneg, hxU, hxs⟩ := (hneg.and (hnear.and self_mem_nhdsWithin)).exists
  have hHx : H x < 0 := by
    simp only [slope_def_field, hHs, sub_zero] at hxneg
    simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr hxs)).mp hxneg
  have hUpos : 0 < U := hs'.trans hU
  have hTU : 0 < T U := hpositive U hUpos.le
  have hHU : 0 < H U := by
    have heq := heU
    simp only [he, K, P, max_eq_left hUpos.le] at heq
    dsimp [H, L]
    rw [hgU]
    simp only [P, max_eq_left hUpos.le, max_self, zero_add]
    have hT0 := hpositive 0 le_rfl
    nlinarith only [heq, hTU, hT0, hc, hc1]
  obtain ⟨u, hu, hroot⟩ := intermediate_value_Icc hxU.le hHcont.continuousOn
    (show (0 : ℝ) ∈ Icc (H x) (H U) from ⟨hHx.le, hHU.le⟩)
  have hus : s < u := hxs.trans_le hu.1
  have hu0 : 0 < u := hs'.trans hus
  have hgu0 : 0 ≤ g u := hgnonneg u ⟨hu0.le, hu.2⟩
  have hgu : g u < s := by
    apply e.lt_iff_lt.mp
    rw [heg, hes]
    have heu : 0 < e u := by simpa only [hes] using e.strictMono hus
    linarith
  have hbalance : u + g u = T u + T (g u) := by
    have h := heg u
    simp only [he, K, P, max_eq_left hu0.le, max_eq_left hgu0] at h
    linarith
  have hdiff : u - g u = c * (T (g u) - T u) := by
    simp only [H, L, P, max_eq_left hu0.le, max_eq_left hgu0] at hroot
    linarith
  have hweighted : (a + b) * (u - g u) = (b - a) * (T (g u) - T u) := by
    rw [hdiff, ← mul_assoc]
    have hprod : (a + b) * c = b - a := by dsimp [c]; field_simp
    rw [hprod]
  have hbalance' := congrArg (fun z => (a + b) * z) hbalance
  have hfirst : (a + b) * u = a * T u + b * T (g u) := by
    linarith only [hweighted, hbalance']
  have hsecond : (a + b) * g u = b * T u + a * T (g u) := by
    linarith only [hweighted, hbalance']
  have hgvpos : 0 < g u := by
    have hTu := hpositive u hu0.le
    have hTv := hpositive (g u) hgu0
    nlinarith only [hsecond, hTu, hTv, ha, hb, hsum]
  exact ⟨u, g u, hu0, hgvpos, ne_of_gt (hgu.trans hus), hfirst, hsecond⟩

private theorem slope_bound_necessary (r : ℝ) (n₁ n₂ : ℕ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (w₂ : ℝ) (hw₂ : 0 < w₂)
    (hw : ∃ w : ℝ, 0 < w ∧
      w < ((|r| - 1) / (|r| + 1)) * (w₂ / ((n₁ : ℝ) / (n₂ : ℝ)))) :
    1 < |r| := by
  obtain ⟨w, hw, hbound⟩ := hw
  by_contra h
  have hn₁' : 0 < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hn₂' : 0 < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hratio := div_pos hw₂ (div_pos hn₁' hn₂')
  have hden : 0 ≤ |r| + 1 := by positivity
  have hnum : |r| - 1 ≤ 0 := by linarith
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg hnum hden) hratio.le
  linarith

private theorem weightedInput_laminar {A X : Type*} [Fintype A]
    (G : SimpleGraph (A × Bool)) [DecidableRel G.Adj]
    (n₁ n₂ : ℕ) (w₁ w₂ : ℝ) (h : X → ℝ) (xL xB : X)
    (hneighbors : ∀ i : A × Bool,
      ((G.neighborFinset i).filter (fun j => j.2 = i.2)).card = n₁ ∧
      ((G.neighborFinset i).filter (fun j => j.2 ≠ i.2)).card = n₂)
    (i : A × Bool) :
    weightedInput G n₁ n₂ w₁ w₂ h (laminarState xL xB) i =
      (n₁ * w₁ * h (if i.2 then xL else xB) +
        n₂ * w₂ * h (if i.2 then xB else xL)) / (n₁ * w₁ + n₂ * w₂) := by
  classical
  unfold weightedInput
  congr 1
  have hsum : (∑ j, contactWeight G w₁ w₂ i j * h (laminarState xL xB j)) =
      ∑ j ∈ G.neighborFinset i,
        if j.2 = i.2 then w₁ * h (if i.2 then xL else xB)
        else w₂ * h (if i.2 then xB else xL) := by
    calc
      _ = ∑ j ∈ G.neighborFinset i,
          contactWeight G w₁ w₂ i j * h (laminarState xL xB j) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hnot : ¬ G.Adj i j := by simpa using hj
        simp [contactWeight, hnot]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have hadj : G.Adj i j := by simpa using hj
        cases hi : i.2 <;> cases hj' : j.2 <;>
          simp [contactWeight, hadj, laminarState, hi, hj']
  rw [hsum, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, (hneighbors i).1, (hneighbors i).2]
  ring

/-- A periodic bilayer of SISO lateral-inhibition cells admits a heterogeneous laminar
steady state when the other-type contacts dominate and the displayed weight bound holds.
The bound allows a positive same-type contact weight only if `|T'(u*)| > 1`.

Sites form a finite abelian group, so translations wrap around the periodic geometry;
vertices are sites paired with luminal (`true`) or basal (`false`) type. This includes
finite rectangular periodic lattices in two and three dimensions. The graph records
all contacts, including those across periodic boundaries. Its layer coloring is equitable,
and `G.map Prod.snd` is the reduced graph with diagonal loops omitted; same-type weights
remain in `contactWeight` and in the normalization, rather than being discarded.

The characteristic is continuously differentiable on nonnegative inputs, and `S(u)`
is a constant-input equilibrium with output `T(u)`. Positive `n₁` and `n₂` make the
ratio `Rτ = n₁ / n₂` and the displayed division by `Rτ` well defined. The statement is for
`T = h ∘ S` positive, bounded and decreasing on the nonnegative inputs, `f` and `h` continuously
differentiable, `n₁` and `n₂` the same-type and other-type neighbour counts of every cell, and
`u*` the fixed point `u* = T(u*)` with `u* ≥ 0`.

Sources: J. W. Moore, T. C. Dale, T. E. Woolley, "Algebraic framework for determining
laminar pattern bifurcations by lateral-inhibition in 2D and 3D bilayer geometries",
arXiv:2104.12142 (2021), sections "Theory" and "Theoretical results",
https://doi.org/10.48550/arXiv.2104.12142; published as "Polarity-driven laminar pattern
formation by lateral-inhibition in 2D and 3D bilayer geometries", IMA Journal of Applied
Mathematics (2022), https://doi.org/10.1093/imamat/hxac011. -/
public theorem exists_laminar_steadyState
    (A : Type*) [Fintype A] [AddCommGroup A]
    (G : SimpleGraph (A × Bool)) [DecidableRel G.Adj]
    (hconnected : G.Connected)
    (hperiodic : ∀ (a : A) (i j : A × Bool),
      G.Adj (a + i.1, i.2) (a + j.1, j.2) ↔ G.Adj i j)
    (heven : Even (Fintype.card (A × Bool)))
    (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hneighbors : ∀ i : A × Bool,
      ((G.neighborFinset i).filter (fun j => j.2 = i.2)).card = n₁ ∧
      ((G.neighborFinset i).filter (fun j => j.2 ≠ i.2)).card = n₂)
    (hequitable : IsEquitableColoring G Prod.snd)
    (hbipartite : (G.map Prod.snd).IsBipartite)
    (d : ℕ) (f : (Fin d → ℝ) × ℝ → (Fin d → ℝ)) (h : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (S : ℝ → (Fin d → ℝ)) (T : ℝ → ℝ)
    (hS : ∀ u ∈ Set.Ici (0 : ℝ), f (S u, u) = 0)
    (hT : ∀ u ∈ Set.Ici (0 : ℝ), T u = h (S u))
    (hregular : ContDiffOn ℝ 1 T (Set.Ici 0))
    (hpositive : ∀ u ∈ Set.Ici (0 : ℝ), 0 < T u)
    (hbounded : BddAbove (T '' Set.Ici 0))
    (hdecreasing : AntitoneOn T (Set.Ici 0))
    (uStar : ℝ) (huStar : 0 ≤ uStar) (hfixed : uStar = T uStar) :
    ((n₁ * w₁ < n₂ * w₂ ∧
      w₁ < ((|deriv T uStar| - 1) / (|deriv T uStar| + 1)) *
        (w₂ / ((n₁ : ℝ) / (n₂ : ℝ)))) →
      ∃ uL uB : ℝ, 0 < uL ∧ 0 < uB ∧ uL ≠ uB ∧ S uL ≠ S uB ∧
        ∀ i : A × Bool,
          weightedInput G n₁ n₂ w₁ w₂ h (laminarState (S uL) (S uB)) i =
            (if i.2 then uL else uB) ∧
          f (laminarState (S uL) (S uB) i,
            weightedInput G n₁ n₂ w₁ w₂ h (laminarState (S uL) (S uB)) i) = 0) ∧
    ((∃ w : ℝ, 0 < w ∧
      w < ((|deriv T uStar| - 1) / (|deriv T uStar| + 1)) *
        (w₂ / ((n₁ : ℝ) / (n₂ : ℝ)))) → 1 < |deriv T uStar|)
    := by
  have _ := hconnected
  have _ := hperiodic
  have _ := heven
  have _ := hequitable
  have _ := hbipartite
  have _ := hf
  have _ := hh
  have _ := hbounded
  constructor
  · rintro ⟨hdom, hweight⟩
    have hn₁' : 0 < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
    have hn₂' : 0 < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
    have hden : 0 < |deriv T uStar| + 1 := by positivity
    have hweight' : w₁ <
        (|deriv T uStar| - 1) * w₂ * n₂ / ((|deriv T uStar| + 1) * n₁) := by
      convert hweight using 1
      field_simp
    have hscaled := (lt_div_iff₀ (mul_pos hden hn₁')).mp hweight'
    let a : ℝ := n₁ * w₁
    let b : ℝ := n₂ * w₂
    have ha : 0 < a := mul_pos hn₁' hw₁
    have hb : 0 < b := mul_pos hn₂' hw₂
    have hsum : 0 < a + b := add_pos ha hb
    have hunstable : a + b < (b - a) * |deriv T uStar| := by
      dsimp [a, b]
      nlinarith only [hscaled]
    obtain ⟨uL, uB, huL, huB, hne, hL, hB⟩ :=
      scalar_laminar a b ha hdom T hregular hpositive hdecreasing uStar huStar hfixed hunstable
    have houtputs : T uL ≠ T uB := by
      intro heq
      apply hne
      rw [heq] at hL hB
      have hdiff : (a + b) * (uL - uB) = 0 := by nlinarith only [hL, hB]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hsum.ne')
    have hstates : S uL ≠ S uB := by
      intro heq
      apply houtputs
      rw [hT uL huL.le, hT uB huB.le, heq]
    refine ⟨uL, uB, huL, huB, hne, hstates, ?_⟩
    intro i
    have hinput :
        weightedInput G n₁ n₂ w₁ w₂ h (laminarState (S uL) (S uB)) i =
          (if i.2 then uL else uB) := by
      rw [weightedInput_laminar G n₁ n₂ w₁ w₂ h (S uL) (S uB) hneighbors]
      cases i.2 <;> simp only [Bool.false_eq_true, ↓reduceIte,
        ← hT uL huL.le, ← hT uB huB.le]
      · apply (div_eq_iff hsum.ne').mpr
        change a * T uB + b * T uL = uB * (a + b)
        nlinarith only [hB]
      · apply (div_eq_iff hsum.ne').mpr
        change a * T uL + b * T uB = uL * (a + b)
        nlinarith only [hL]
    refine ⟨hinput, ?_⟩
    rw [hinput]
    cases hi : i.2
    · simpa only [laminarState, hi, Bool.false_eq_true, ↓reduceIte] using hS uB huB.le
    · simpa only [laminarState, hi, ↓reduceIte] using hS uL huL.le
  · exact slope_bound_necessary (deriv T uStar) n₁ n₂ hn₁ hn₂ w₂ hw₂

end WantedExt.Biology.LaminarPatternsWanted
