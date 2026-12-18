/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Pairing

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Resolution length for random functional pigeonhole formulas of logarithmic degree

Exponential resolution length lower bounds for functional pigeonhole principle formulas
`FPHP(G)` over sparse random bipartite graphs `G` of logarithmic left degree, following the
pseudo-width and graph-closure method of de Rezende, Nordström, Risse and Sokolov.

## Main results

* `randomFunctionalPigeonholeResolutionLength` in
  `MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted`:
  for every sequence `m(n) > n` with `log m(n) = o((log n)^2)`, when each pigeon independently
  samples a uniform subset of `⌈log₂ m(n)⌉` distinct holes, asymptotically almost surely every
  resolution refutation of `FPHP(G)` has length at least `exp(c * n^(1 - ε(n)))` for a constant
  `c > 0` and a nonnegative sequence `ε(n) → 0`, and in particular at least `exp(n^(1 - η))`
  for every fixed `η > 0`.

## References

* [S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds
  for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*
  (CCC 2020, Corollary 16, §4.1, p. 28:14)][derezende2020weakphp]
* [S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds
  for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*
  (TheoretiCS 4 (2025), Article 9, Corollary 4.6, §4.1, p. 21)][derezende2025weakphp]
-/

@[expose] public section

namespace MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

open Cslib.Logic.LegacyPL Filter
open scoped Asymptotics

/-- Neighbourhoods of `m` pigeons among `n` holes. -/
abbrev Neighbourhoods (m n : ℕ) := Fin m → Finset (Fin n)

/-- The Cartesian product of all `d`-element neighbourhood choices. Uniform counting on this
product makes the pigeons' choices independent and individually uniform. -/
def graphChoices (m n d : ℕ) : Finset (Neighbourhoods m n) :=
  Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin n)).powersetCard d

/-- An injective encoding of pigeon-hole pairs, restricted to edges in the formula. -/
def edgeVariable (m n : ℕ) (p : Fin m) (h : Fin n) : ℕ :=
  Nat.pair p.val h.val

/-- Functional pigeonhole CNF: pigeon existence, pigeon functionality, and hole injectivity,
respectively. Each unordered pair is enumerated once using the order on `Fin`. -/
noncomputable def functionalPigeonholeCNF (m n : ℕ) (G : Neighbourhoods m n) : CNF := by
  classical
  exact
    ((List.finRange m).map fun p =>
      (G p).toList.map fun h => (edgeVariable m n p h, true)) ++
    ((List.finRange m).flatMap fun p =>
      (G p).toList.flatMap fun h =>
        ((G p).filter fun h' => h < h').toList.map fun h' =>
          [(edgeVariable m n p h, false), (edgeVariable m n p h', false)]) ++
    ((List.finRange m).flatMap fun p =>
      (G p).toList.flatMap fun h =>
        ((List.finRange m).filter fun p' => p < p' ∧ h ∈ G p').map fun p' =>
          [(edgeVariable m n p h, false), (edgeVariable m n p' h, false)])

/-- The proportion of graphs for which every sequence-based resolution refutation has at
least `L` clause lines, including repeated lines and the final empty clause. For `d ≤ n`,
this is the probability under independent uniform neighbourhood choices. An empty sample
space is assigned zero; the finitely many dimensions `n < d` do not affect the limit. -/
noncomputable def longRefutationProbability (m n d : ℕ) (L : ℝ) : ℝ := by
  classical
  exact
    (((graphChoices m n d).filter fun G =>
      ∀ π : List CNFClause, (functionalPigeonholeCNF m n G).IsResolutionRefutation π →
        L ≤ (π.length : ℝ)).card : ℝ) / (graphChoices m n d).card

end MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

end

namespace MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

open Cslib.Logic.LegacyPL Filter Finset
open scoped Asymptotics

/-! ### Part 1: Random bipartite boundary expansion -/

/-- The neighbourhood of a set of pigeons `S` in `G`. -/
private def neigh {m n : ℕ} (G : Neighbourhoods m n) (S : Finset (Fin m)) : Finset (Fin n) :=
  S.biUnion G

/-- The boundary (unique neighbourhood) of a set of pigeons `S` in `G`. -/
private def uniqueNeigh {m n : ℕ} (G : Neighbourhoods m n) (S : Finset (Fin m)) :
    Finset (Fin n) :=
  Finset.univ.filter fun j => (S.filter fun i => j ∈ G i).card = 1

/-- Left-regular bipartite `(r, Δ, c)`-boundary expander. -/
private def IsBoundaryExpander {m n : ℕ} (G : Neighbourhoods m n) (r Δ : ℕ) (c : ℝ) : Prop :=
  (∀ i, (G i).card = Δ) ∧
    ∀ S : Finset (Fin m), S.card ≤ r → c * (S.card : ℝ) ≤ (uniqueNeigh G S).card

/-- Double counting between neighbourhood size and unique neighbourhood size. -/
private theorem two_mul_card_neigh_le {m n : ℕ} (G : Neighbourhoods m n) (Δ : ℕ)
    (hdeg : ∀ i, (G i).card = Δ) (S : Finset (Fin m)) :
    2 * (neigh G S).card ≤ (uniqueNeigh G S).card + Δ * S.card := by
  let d : Fin n → ℕ := fun j => (S.filter fun i => j ∈ G i).card
  have hcount : ∑ j : Fin n, d j = Δ * S.card := by
    calc
      ∑ j : Fin n, d j = ∑ j : Fin n, ∑ i ∈ S, if j ∈ G i then 1 else 0 := by
        simp only [d, Finset.card_filter]
      _ = ∑ i ∈ S, ∑ j : Fin n, if j ∈ G i then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ S, (G i).card := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      _ = ∑ _i ∈ S, Δ := Finset.sum_congr rfl fun i _ => hdeg i
      _ = Δ * S.card := by simp [Nat.mul_comm]
  have hmem : ∀ j : Fin n, j ∈ neigh G S ↔ 0 < d j := by
    intro j
    simp [neigh, d, Finset.card_pos, Finset.Nonempty]
  have hcard_neigh : (neigh G S).card = ∑ j : Fin n, if 0 < d j then 1 else 0 := by
    calc
      (neigh G S).card = (Finset.univ.filter fun j => j ∈ neigh G S).card := by simp
      _ = (Finset.univ.filter fun j => 0 < d j).card := by
        congr 1; ext j; simp [hmem]
      _ = ∑ j : Fin n, if 0 < d j then 1 else 0 := Finset.card_filter _ _
  have hcard_uniq : (uniqueNeigh G S).card = ∑ j : Fin n, if d j = 1 then 1 else 0 :=
    Finset.card_filter _ _
  have hpt : ∀ j : Fin n,
      2 * (if 0 < d j then 1 else 0) ≤ (if d j = 1 then 1 else 0) + d j := by
    intro j; split_ifs <;> omega
  calc
    2 * (neigh G S).card = ∑ j : Fin n, 2 * (if 0 < d j then 1 else 0) := by
      rw [hcard_neigh, Finset.mul_sum]
    _ ≤ ∑ j : Fin n, ((if d j = 1 then 1 else 0) + d j) :=
      Finset.sum_le_sum fun j _ => hpt j
    _ = (uniqueNeigh G S).card + Δ * S.card := by
      rw [Finset.sum_add_distrib, hcard_uniq, hcount]

/-- Ratio of binomial coefficients bounded by a power. -/
private theorem choose_div_choose_le_pow {b n Δ : ℕ} (hΔ : Δ ≤ b) (hbn : b ≤ n) :
    ((b.choose Δ : ℝ) / (n.choose Δ : ℝ)) ≤ ((b : ℝ) / (n : ℝ)) ^ Δ := by
  by_cases hn0 : n = 0
  · subst hn0
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero hbn
    have hΔ0 : Δ = 0 := Nat.eq_zero_of_le_zero (hΔ.trans hb0.le)
    subst hb0; subst hΔ0; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hfac_ne : (Δ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero Δ)
  have hratio : ((b.choose Δ : ℝ) / (n.choose Δ : ℝ)) =
      (b.descFactorial Δ : ℝ) / (n.descFactorial Δ : ℝ) := by
    have hb_eq : (b.descFactorial Δ : ℝ) = (Δ.factorial : ℝ) * (b.choose Δ : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose b Δ
    have hn_eq : (n.descFactorial Δ : ℝ) = (Δ.factorial : ℝ) * (n.choose Δ : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n Δ
    rw [hb_eq, hn_eq, mul_div_mul_left _ _ hfac_ne]
  rw [hratio]
  clear hratio hfac_ne
  induction Δ with
  | zero => simp
  | succ k ih =>
    have hk_le_b : k ≤ b := Nat.le_of_succ_le hΔ
    have hk_lt_b : k < b := hΔ
    have hk_lt_n : k < n := lt_of_lt_of_le hk_lt_b hbn
    have hsub_n_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk_lt_n)
    have hstep : ((b - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) ≤ (b : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hsub_n_pos hn_pos]
      rw [Nat.cast_sub hk_le_b, Nat.cast_sub hk_lt_n.le]
      have hbn' : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
      nlinarith
    have hnonneg_desc : 0 ≤ (b.descFactorial k : ℝ) / (n.descFactorial k : ℝ) := by positivity
    have hnonneg_bn : 0 ≤ ((b : ℝ) / (n : ℝ)) := by positivity
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, pow_succ']
    exact mul_le_mul hstep (ih hk_le_b) hnonneg_desc hnonneg_bn

/-- Standard Stirling-free upper bound `n.choose b ≤ (e * n / b) ^ b`. -/
private theorem choose_le_exp_div_pow {n b : ℕ} (hb : 0 < b) :
    (n.choose b : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (b : ℝ)) ^ b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
  have hchoose : (n.choose b : ℝ) = (n.descFactorial b : ℝ) / (b.factorial : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n b
    have h' : (n.descFactorial b : ℝ) = (b.factorial : ℝ) * (n.choose b : ℝ) := by exact_mod_cast h
    rw [h', mul_div_cancel_left₀ _ hfac_pos.ne']
  have hdesc : (n.descFactorial b : ℝ) ≤ (n : ℝ) ^ b := by
    exact_mod_cast Nat.descFactorial_le_pow n b
  have hexp : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ (Real.exp 1) ^ b := by
    calc
      (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp (b : ℝ) :=
        Real.pow_div_factorial_le_exp (b : ℝ) (Nat.cast_nonneg b) b
      _ = (Real.exp 1) ^ b := by rw [← Real.exp_nat_mul, mul_one]
  calc
    (n.choose b : ℝ) = (n.descFactorial b : ℝ) / (b.factorial : ℝ) := hchoose
    _ ≤ (n : ℝ) ^ b / (b.factorial : ℝ) := div_le_div_of_nonneg_right hdesc hfac_pos.le
    _ = ((n : ℝ) / (b : ℝ)) ^ b * ((b : ℝ) ^ b / (b.factorial : ℝ)) := by
      rw [div_pow]; field_simp
    _ ≤ ((n : ℝ) / (b : ℝ)) ^ b * (Real.exp 1) ^ b :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (b : ℝ)) ^ b := by
      rw [← mul_pow]; congr 1; ring

/-- Geometric series tail bound `∑_{s=1}^r q^s ≤ q / (1 - q)` for `0 ≤ q < 1`. -/
private theorem sum_Icc_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (r : ℕ) :
    (∑ s ∈ Finset.Icc 1 r, q ^ s) ≤ q / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have heq : (1 - q) * (∑ s ∈ Finset.Icc 1 r, q ^ s) = if r = 0 then 0 else q - q ^ (r + 1) := by
    induction r with
    | zero => simp
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp; ring
      · rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih,
          ite_eq_right hk, ite_eq_right (by omega)]; ring
  rw [le_div_iff₀ h1q, mul_comm, heq]
  split_ifs
  · exact hq0
  · linarith [pow_nonneg hq0 (r + 1)]

/-- Cylinder of graphs whose pigeons in `S` have all neighbours inside `T`. -/
private def trappedGraphs {m n : ℕ} (d : ℕ) (S : Finset (Fin m)) (T : Finset (Fin n)) :
    Finset (Neighbourhoods m n) :=
  Fintype.piFinset fun i : Fin m =>
    if i ∈ S then T.powersetCard d else (Finset.univ : Finset (Fin n)).powersetCard d

/-- Exact probability of a trapped cylinder under `graphChoices m n d`. -/
private theorem card_trappedGraphs_div {m n d : ℕ} (hd : d ≤ n) (S : Finset (Fin m))
    (T : Finset (Fin n)) :
    ((trappedGraphs d S T).card : ℝ) / ((graphChoices m n d).card : ℝ) =
      ((T.card.choose d : ℝ) / (n.choose d : ℝ)) ^ S.card := by
  have hS : S.card ≤ m := by simpa using S.card_le_univ
  have hc_all : (graphChoices m n d).card = (n.choose d) ^ m := by
    simp [graphChoices, Fintype.card_piFinset]
  have hc_trap : (trappedGraphs d S T).card =
      (T.card.choose d) ^ S.card * (n.choose d) ^ (m - S.card) := by
    rw [trappedGraphs, Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite]
    have hcompl : (Finset.univ.filter fun i : Fin m => i ∉ S) = Sᶜ := by ext; simp
    simp [hcompl, Finset.card_compl]
  have hp : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  have hpow : (n.choose d : ℝ) ^ m =
      (n.choose d : ℝ) ^ (m - S.card) * (n.choose d : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hS]
  rw [hc_all, hc_trap, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hpow, div_pow]
  field_simp

open Classical in
/-- Lemma 4 / Lemma 2.2: A uniform left-`Δ`-regular random bipartite graph is an
`(r, Δ, (1 - 2ξ)Δ)`-boundary expander except with probability at most `1 / (m - 1)`. -/
private theorem card_not_boundaryExpander_div_le {m n Δ r : ℕ} {ξ χ : ℝ}
    (hm : 2 ≤ m) (hΔ : 1 ≤ Δ) (hΔn : Δ ≤ n) (hξ0 : 0 < ξ) (hξ : ξ < 1 / 2) (hχ : 1 < χ)
    (hr : (r : ℝ) ≤ (n : ℝ) / ((Δ : ℝ) * χ))
    (hξχ : 2 ≤ ξ * Real.log χ)
    (hξΔχ : 4 * Real.log (m : ℝ) ≤ ξ * (Δ : ℝ) * Real.log χ) :
    (((graphChoices m n Δ).filter fun G =>
      ¬ IsBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))).card : ℝ) /
      ((graphChoices m n Δ).card : ℝ) ≤ 1 / ((m : ℝ) - 1) := by
  let b : ℕ → ℕ := fun s => ⌊(1 - ξ) * (Δ : ℝ) * (s : ℝ)⌋₊
  let bad := (Finset.Icc 1 r).biUnion fun s =>
    ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion fun S =>
      ((Finset.univ : Finset (Fin n)).powersetCard (b s)).biUnion fun T =>
        trappedGraphs Δ S T
  have hsub : ((graphChoices m n Δ).filter fun G =>
      ¬ IsBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))) ⊆ bad := by
    intro G hG
    rw [Finset.mem_filter] at hG
    obtain ⟨hGmem, hnotexp⟩ := hG
    have hdeg : ∀ i, (G i).card = Δ := fun i =>
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hGmem i)).2
    have hex : ∃ S : Finset (Fin m), S.card ≤ r ∧
        ((uniqueNeigh G S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (S.card : ℝ) := by
      unfold IsBoundaryExpander at hnotexp
      push Not at hnotexp
      exact hnotexp hdeg
    obtain ⟨S, hSr, hSlt⟩ := hex
    have hSpos : 1 ≤ S.card := by
      by_contra h0
      have hSz : S.card = 0 := by omega
      rw [hSz] at hSlt
      simp only [Nat.cast_zero, mul_zero] at hSlt
      linarith [Nat.cast_nonneg (α := ℝ) (uniqueNeigh G S).card]
    have hneigh_lt : ((neigh G S).card : ℝ) < (1 - ξ) * (Δ : ℝ) * (S.card : ℝ) := by
      have h2 : (2 * (neigh G S).card : ℝ) ≤ (uniqueNeigh G S).card + (Δ : ℝ) * S.card := by
        exact_mod_cast two_mul_card_neigh_le G Δ hdeg S
      linarith
    have hneigh_le : (neigh G S).card ≤ b S.card := by
      by_contra hgt
      have hge : b S.card + 1 ≤ (neigh G S).card := by omega
      have hlt_floor : (1 - ξ) * (Δ : ℝ) * (S.card : ℝ) < (b S.card : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hge' : (b S.card : ℝ) + 1 ≤ (neigh G S).card := by exact_mod_cast hge
      linarith
    have hbn : b S.card ≤ n := by
      have h1ξ : 0 ≤ 1 - ξ := by linarith
      have h1 : (b S.card : ℝ) ≤ (1 - ξ) * (Δ : ℝ) * (S.card : ℝ) :=
        Nat.floor_le (by positivity)
      have h2 : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hSr
      have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
      have h3 : (Δ : ℝ) * (r : ℝ) ≤ (n : ℝ) / χ := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (Δ : ℝ) * χ)).mp hr
        exact (le_div_iff₀ (by linarith : (0 : ℝ) < χ)).mpr (by linarith)
      have h4 : (n : ℝ) / χ ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) hχ.le
      have h5 : (b S.card : ℝ) ≤ (n : ℝ) := by
        calc
          (b S.card : ℝ) ≤ (1 - ξ) * (Δ : ℝ) * (S.card : ℝ) := h1
          _ ≤ 1 * (Δ : ℝ) * (r : ℝ) := by
            gcongr; linarith
          _ = (Δ : ℝ) * (r : ℝ) := by ring
          _ ≤ (n : ℝ) / χ := h3
          _ ≤ (n : ℝ) := h4
      exact_mod_cast h5
    obtain ⟨T, hsubT, hTcard⟩ :=
      Finset.exists_superset_card_eq hneigh_le (by simpa using hbn)
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hSpos, hSr⟩,
      Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
          Fintype.mem_piFinset.mpr ?_⟩⟩⟩
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Finset.mem_powersetCard]
      exact ⟨(Finset.biUnion_subset.mp hsubT) i hi, hdeg i⟩
    · simp only [hi, ↓reduceIte]
      exact Fintype.mem_piFinset.mp hGmem i
  have hbad_card : (bad.card : ℝ) / ((graphChoices m n Δ).card : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 r, (m.choose s : ℝ) * (n.choose (b s) : ℝ) *
        (((b s).choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s := by
    have hcard_le : bad.card ≤
        ∑ s ∈ Finset.Icc 1 r,
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (b s),
              (trappedGraphs Δ S T).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S _ => Finset.card_biUnion_le)
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg _)).trans ?_
    push_cast
    simp_rw [Finset.sum_div, card_trappedGraphs_div hΔn]
    refine Finset.sum_le_sum fun s _ => ?_
    have heq : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
        ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (b s),
          (((T.card.choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ S.card) =
            (((b s).choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s := by
      intro S hS T hT
      rw [(Finset.mem_powersetCard.mp hS).2, (Finset.mem_powersetCard.mp hT).2]
    simp only [Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => heq S hS T hT]
    simp [mul_assoc]
  have hterm : ∀ s ∈ Finset.Icc 1 r,
      (m.choose s : ℝ) * (n.choose (b s) : ℝ) * (((b s).choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s ≤
        (1 / (m : ℝ)) ^ s := by
    intro s hs
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.mp hs
    by_cases hΔb : Δ ≤ b s
    · have hb_pos : 0 < b s := lt_of_lt_of_le (by omega) hΔb
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogχ_pos : 0 < Real.log χ := Real.log_pos hχ
      have h1ξ : 0 ≤ 1 - ξ := by linarith
      have hb_le_real : (b s : ℝ) ≤ (1 - ξ) * (Δ : ℝ) * (s : ℝ) := Nat.floor_le (by positivity)
      have hb_le_Δs : b s ≤ Δ * s := by
        have h1 : (b s : ℝ) ≤ (Δ : ℝ) * (s : ℝ) :=
          hb_le_real.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) Δ, Nat.cast_nonneg (α := ℝ) s])
        exact_mod_cast h1
      have hbn_div : (b s : ℝ) / (n : ℝ) ≤ 1 / χ := by
        have hsr' : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
        have hΔr : (Δ : ℝ) * (r : ℝ) * χ ≤ (n : ℝ) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (Δ : ℝ) * χ)).mp hr; linarith
        rw [div_le_div_iff₀ hn_pos (by linarith : (0 : ℝ) < χ)]
        have h1 : (b s : ℝ) * χ ≤ (Δ : ℝ) * (r : ℝ) * χ := by
          have : (b s : ℝ) ≤ (Δ : ℝ) * (r : ℝ) := by
            calc (b s : ℝ) ≤ (1 - ξ) * (Δ : ℝ) * (s : ℝ) := hb_le_real
              _ ≤ 1 * (Δ : ℝ) * (r : ℝ) := by gcongr; linarith
              _ = (Δ : ℝ) * (r : ℝ) := by ring
          nlinarith
        linarith
      have hbn : b s ≤ n := by
        have h1 : (b s : ℝ) / (n : ℝ) ≤ 1 :=
          hbn_div.trans (div_le_one_of_le₀ hχ.le (by linarith))
        exact_mod_cast (div_le_one hn_pos).mp h1
      have hratio_pow : (((b s).choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s ≤
          ((b s : ℝ) / (n : ℝ)) ^ (Δ * s) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (choose_div_choose_le_pow hΔb hbn) s
      have hprod_mid : (n.choose (b s) : ℝ) * (((b s).choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s ≤
          Real.exp ((Δ : ℝ) * (s : ℝ) - ξ * (Δ : ℝ) * (s : ℝ) * Real.log χ) := by
        have hb_real_pos : (0 : ℝ) < (b s : ℝ) := Nat.cast_pos.mpr hb_pos
        have hcancel : (Real.exp 1 * (n : ℝ) / (b s : ℝ)) ^ (b s) *
            ((b s : ℝ) / (n : ℝ)) ^ (b s) = Real.exp (b s : ℝ) := by
          rw [← mul_pow, show Real.exp 1 * (n : ℝ) / (b s : ℝ) * ((b s : ℝ) / (n : ℝ)) =
            Real.exp 1 by field_simp, ← Real.exp_nat_mul, mul_one]
        have htail : ((b s : ℝ) / (n : ℝ)) ^ (Δ * s - b s) ≤
            Real.exp (-ξ * (Δ : ℝ) * (s : ℝ) * Real.log χ) := by
          calc
            ((b s : ℝ) / (n : ℝ)) ^ (Δ * s - b s)
                ≤ (1 / χ) ^ (Δ * s - b s) := pow_le_pow_left₀ (by positivity) hbn_div _
            _ = Real.exp (-((Δ * s - b s : ℕ) : ℝ) * Real.log χ) := by
                  rw [one_div, inv_pow, neg_mul, Real.exp_neg, Real.exp_nat_mul,
                    Real.exp_log (by linarith)]
            _ ≤ Real.exp (-ξ * (Δ : ℝ) * (s : ℝ) * Real.log χ) :=
                  Real.exp_le_exp.mpr (by rw [Nat.cast_sub hb_le_Δs, Nat.cast_mul]; nlinarith)
        have hsplit : ((b s : ℝ) / (n : ℝ)) ^ (Δ * s) =
            ((b s : ℝ) / (n : ℝ)) ^ (b s) * ((b s : ℝ) / (n : ℝ)) ^ (Δ * s - b s) := by
          rw [← pow_add, Nat.add_sub_of_le hb_le_Δs]
        calc
          (n.choose (b s) : ℝ) * (((b s).choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s
              ≤ (Real.exp 1 * (n : ℝ) / (b s : ℝ)) ^ (b s) * ((b s : ℝ) / (n : ℝ)) ^ (Δ * s) :=
                mul_le_mul (choose_le_exp_div_pow hb_pos) hratio_pow (by positivity) (by positivity)
          _ = Real.exp (b s : ℝ) * ((b s : ℝ) / (n : ℝ)) ^ (Δ * s - b s) := by
                rw [hsplit, ← mul_assoc, hcancel]
          _ ≤ Real.exp ((Δ : ℝ) * (s : ℝ)) * Real.exp (-ξ * (Δ : ℝ) * (s : ℝ) * Real.log χ) :=
                mul_le_mul (Real.exp_le_exp.mpr (by exact_mod_cast hb_le_Δs)) htail
                  (by positivity) (by positivity)
          _ = Real.exp ((Δ : ℝ) * (s : ℝ) - ξ * (Δ : ℝ) * (s : ℝ) * Real.log χ) := by
                rw [← Real.exp_add]; congr 1; ring
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hchoose_m : (m.choose s : ℝ) ≤ Real.exp ((s : ℝ) * Real.log (m : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hm_pos]; exact_mod_cast Nat.choose_le_pow m s
      calc
        (m.choose s : ℝ) * (n.choose (b s) : ℝ) * (((b s).choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s
            = (m.choose s : ℝ) * ((n.choose (b s) : ℝ) *
                (((b s).choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s) := mul_assoc _ _ _
        _ ≤ Real.exp ((s : ℝ) * Real.log (m : ℝ)) *
              Real.exp ((Δ : ℝ) * (s : ℝ) - ξ * (Δ : ℝ) * (s : ℝ) * Real.log χ) :=
              mul_le_mul hchoose_m hprod_mid (by positivity) (by positivity)
        _ = Real.exp ((s : ℝ) * (Real.log (m : ℝ) + (Δ : ℝ) * (1 - ξ * Real.log χ))) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(s : ℝ) * Real.log (m : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have h1 : (Δ : ℝ) * (1 - ξ * Real.log χ) ≤ -(ξ * (Δ : ℝ) * Real.log χ) / 2 := by
                nlinarith only [hξχ, Nat.cast_nonneg (α := ℝ) Δ]
              nlinarith only [h1, hξΔχ, Nat.cast_nonneg (α := ℝ) s]
        _ = (1 / (m : ℝ)) ^ s := by
              rw [one_div, inv_pow, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
    · rw [Nat.choose_eq_zero_of_lt (by omega : b s < Δ)]
      simp [zero_pow (by omega : s ≠ 0)]
  have hgeom : (∑ s ∈ Finset.Icc 1 r, (1 / (m : ℝ)) ^ s) ≤ 1 / ((m : ℝ) - 1) := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    refine (sum_Icc_pow_le (by positivity) ((div_lt_one (by linarith)).mpr hm1) r).trans_eq ?_
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1' : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  calc
    (((graphChoices m n Δ).filter fun G =>
        ¬ IsBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))).card : ℝ) /
        ((graphChoices m n Δ).card : ℝ)
        ≤ (bad.card : ℝ) / ((graphChoices m n Δ).card : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
            (Nat.cast_nonneg _)
    _ ≤ ∑ s ∈ Finset.Icc 1 r, (m.choose s : ℝ) * (n.choose (b s) : ℝ) *
          (((b s).choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s := hbad_card
    _ ≤ ∑ s ∈ Finset.Icc 1 r, (1 / (m : ℝ)) ^ s := Finset.sum_le_sum hterm
    _ ≤ 1 / ((m : ℝ) - 1) := hgeom

/-! ### Part 2: Filter lemma (Lemma 7 / Lemma 3.1) -/

/-- Product-distribution MGF identity for independent Boolean events on `Fin m → Fin t`. -/
private theorem sum_prodWeight_pow_card {m t : ℕ} (p : Fin t → ℝ) (hp : ∑ j : Fin t, p j = 1)
    (A : Fin m → Fin t → Prop) [∀ i j, Decidable (A i j)] (c : ℝ) :
    (∑ r : Fin m → Fin t,
      (∏ i : Fin m, p (r i)) * c ^ (Finset.univ.filter fun i => A i (r i)).card) =
      ∏ i : Fin m, (1 + (c - 1) * ∑ j ∈ Finset.univ.filter (A i), p j) := by
  have hpow : ∀ r : Fin m → Fin t,
      c ^ (Finset.univ.filter fun i => A i (r i)).card =
        ∏ i : Fin m, if A i (r i) then c else 1 := by
    intro r
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hpow, ← Finset.prod_mul_distrib]
  have hps : (∏ i : Fin m, ∑ j : Fin t, p j * if A i j then c else 1) =
      ∑ r : Fin m → Fin t, ∏ i : Fin m, p (r i) * if A i (r i) then c else 1 :=
    Fintype.prod_sum (fun i j => p j * if A i j then c else 1)
  rw [← hps]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsplit : (∑ j : Fin t, p j * if A i j then c else 1) =
      (∑ j : Fin t, p j) + (c - 1) * (∑ j ∈ Finset.univ.filter (A i), p j) := by
    have hpt : ∀ j : Fin t,
        p j * (if A i j then c else 1) = p j + (c - 1) * (if A i j then p j else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter]
  rw [hsplit, hp]

/-- Lemma 7 / Lemma 3.1 (Filter lemma): existence of a filter vector `r` classifying every
vector `v ℓ` into either many coordinates `≤ r i` or few coordinates `≤ r i + 1`. -/
private theorem filter_lemma {m L t α w₀ : ℕ} (v : Fin L → Fin m → ℕ)
    (hL : 0 < L) (hα : 2 ≤ α) (ht : 1 ≤ t) (hm_lt : (m : ℝ) < (α : ℝ) ^ (t + 2))
    (hw₀_log : Real.log (L : ℝ) < (w₀ : ℝ)) (hw₀_α : α ^ 2 ≤ w₀)
    (hv_pos : ∀ ℓ i, 1 ≤ v ℓ i) :
    ∃ r : Fin m → ℕ, (∀ i, 1 ≤ r i ∧ r i ≤ t) ∧
      ∀ ℓ : Fin L,
        w₀ ≤ (Finset.univ.filter fun i => v ℓ i ≤ r i).card ∨
        (Finset.univ.filter fun i => v ℓ i ≤ r i + 1).card ≤ 54 * α * w₀ := by
  classical
  have hαR : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hα_pos : (0 : ℝ) < (α : ℝ) := by linarith
  have hα_sub_pos : (0 : ℝ) < (α : ℝ) - 1 := by linarith
  have hinv_lt : (α : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv_pow_le : (α : ℝ)⁻¹ ^ t ≤ 1 / 2 := by
    calc
      (α : ℝ)⁻¹ ^ t ≤ (α : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) hinv_lt.le ht
      _ = (α : ℝ)⁻¹ := pow_one _
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hαR
  have hdenom_pos : (0 : ℝ) < 1 - (α : ℝ)⁻¹ ^ t := by linarith
  let β : ℝ := ((α : ℝ) - 1) / (1 - (α : ℝ)⁻¹ ^ t)
  have hβ_pos : 0 < β := div_pos hα_sub_pos hdenom_pos
  have hβ_ge : (α : ℝ) / 2 ≤ β := by
    have h1 : (α : ℝ) / 2 ≤ (α : ℝ) - 1 := by linarith
    have h2 : (α : ℝ) - 1 ≤ β := by
      rw [le_div_iff₀ hdenom_pos]
      nlinarith [pow_nonneg (inv_nonneg.mpr hα_pos.le) t]
    exact h1.trans h2
  have hgeom_range : ∀ n : ℕ,
      (∑ x ∈ Finset.range n, (α : ℝ)⁻¹ ^ (x + 1)) = (1 - (α : ℝ)⁻¹ ^ n) / ((α : ℝ) - 1) := by
    intro n
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, geom_sum_eq hinv_lt.ne]
    have hne1 : (α : ℝ)⁻¹ - 1 ≠ 0 := by linarith
    have hne2 : (α : ℝ) - 1 ≠ 0 := by linarith
    rw [← mul_div_assoc, div_eq_div_iff hne1 hne2]
    calc
      (α : ℝ)⁻¹ * ((α : ℝ)⁻¹ ^ n - 1) * ((α : ℝ) - 1)
          = ((α : ℝ)⁻¹ ^ n - 1) * ((α : ℝ)⁻¹ * ((α : ℝ) - 1)) := by ring
      _ = ((α : ℝ)⁻¹ ^ n - 1) * (1 - (α : ℝ)⁻¹) := by
          congr 1; rw [mul_sub, inv_mul_cancel₀ hα_pos.ne', mul_one]
      _ = (1 - (α : ℝ)⁻¹ ^ n) * ((α : ℝ)⁻¹ - 1) := by ring
  let p : Fin t → ℝ := fun j => β * (α : ℝ)⁻¹ ^ (j.val + 1)
  have hp_nonneg : ∀ j : Fin t, 0 ≤ p j := fun j => by positivity
  have hp_sum : ∑ j : Fin t, p j = 1 := by
    have hgeom : (∑ j : Fin t, (α : ℝ)⁻¹ ^ (j.val + 1)) =
        (1 - (α : ℝ)⁻¹ ^ t) / ((α : ℝ) - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (α : ℝ)⁻¹ ^ (k + 1)), hgeom_range]
    simp only [p, ← Finset.mul_sum, hgeom, β]
    rw [div_mul_div_comm, mul_comm ((α : ℝ) - 1),
      div_self (mul_ne_zero hdenom_pos.ne' hα_sub_pos.ne')]
  let wt : (Fin m → Fin t) → ℝ := fun r => ∏ i : Fin m, p (r i)
  have hwt_nonneg : ∀ r, 0 ≤ wt r := fun r => Finset.prod_nonneg fun i _ => hp_nonneg (r i)
  have hwt_sum : ∑ r : Fin m → Fin t, wt r = 1 := by
    simp only [wt, ← Fintype.prod_sum, hp_sum, Finset.prod_const_one]
  let W : (Fin m → ℕ) → ℝ := fun f => ∑ i : Fin m, (α : ℝ)⁻¹ ^ (f i)
  let bad : Fin L → Finset (Fin m → Fin t) := fun ℓ =>
    if 13 * (w₀ : ℝ) / (α : ℝ) ≤ W (v ℓ) then
      Finset.univ.filter fun r =>
        (Finset.univ.filter fun i => v ℓ i ≤ (r i).val + 1).card < w₀
    else
      Finset.univ.filter fun r =>
        54 * α * w₀ < (Finset.univ.filter fun i => v ℓ i ≤ (r i).val + 2).card
  have hchernoff : ∀ (A : Fin m → Fin t → Prop) [∀ i j, Decidable (A i j)]
      (Sbad : Finset (Fin m → Fin t)) (θ B κ : ℝ),
      (∀ r ∈ Sbad, 0 ≤ B + θ * ((Finset.univ.filter fun i => A i (r i)).card : ℝ)) →
      Real.exp θ - 1 ≤ κ →
      (∑ r ∈ Sbad, wt r) ≤
        Real.exp (B + κ * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (A i), p j) := by
    intro A _ Sbad θ B κ hB hκ
    let q : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.filter (A i), p j
    have hmark : (∑ r ∈ Sbad, wt r) ≤ Real.exp B * ∑ r : Fin m → Fin t,
        wt r * (Real.exp θ) ^ (Finset.univ.filter fun i => A i (r i)).card := by
      rw [Finset.mul_sum]
      calc
        ∑ r ∈ Sbad, wt r
            ≤ ∑ r ∈ Sbad, Real.exp B *
                (wt r * (Real.exp θ) ^ (Finset.univ.filter fun i => A i (r i)).card) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have h1 : (1 : ℝ) ≤ Real.exp B *
                  (Real.exp θ) ^ (Finset.univ.filter fun i => A i (r i)).card := by
                rw [← Real.exp_nat_mul, ← Real.exp_add]
                exact Real.one_le_exp (by linarith [hB r hr])
              nlinarith [hwt_nonneg r]
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun r => by have := hwt_nonneg r; positivity
    have hmgf : (∑ r : Fin m → Fin t,
          wt r * (Real.exp θ) ^ (Finset.univ.filter fun i => A i (r i)).card) ≤
        Real.exp (κ * ∑ i : Fin m, q i) := by
      rw [sum_prodWeight_pow_card p hp_sum A (Real.exp θ)]
      calc
        ∏ i : Fin m, (1 + (Real.exp θ - 1) * q i)
            ≤ ∏ i : Fin m, Real.exp (κ * q i) := by
              refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
              · have hq0 : 0 ≤ q i := Finset.sum_nonneg fun j _ => hp_nonneg j
                have hq1 : q i ≤ 1 :=
                  (Finset.sum_le_univ_sum_of_nonneg hp_nonneg).trans hp_sum.le
                nlinarith [Real.exp_pos θ]
              · have hq0 : 0 ≤ q i := Finset.sum_nonneg fun j _ => hp_nonneg j
                exact (by linarith [Real.add_one_le_exp ((Real.exp θ - 1) * q i)] :
                  1 + (Real.exp θ - 1) * q i ≤ Real.exp ((Real.exp θ - 1) * q i)).trans
                  (Real.exp_le_exp.mpr (by nlinarith))
        _ = Real.exp (κ * ∑ i : Fin m, q i) := by rw [← Real.exp_sum, ← Finset.mul_sum]
    calc
      ∑ r ∈ Sbad, wt r ≤ Real.exp B * Real.exp (κ * ∑ i : Fin m, q i) :=
        hmark.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
      _ = Real.exp (B + κ * ∑ i : Fin m, q i) := (Real.exp_add _ _).symm
  have hbad_bound : ∀ ℓ : Fin L, (∑ r ∈ bad ℓ, wt r) ≤ Real.exp (-2 * (w₀ : ℝ)) := by
    intro ℓ
    by_cases hW : 13 * (w₀ : ℝ) / (α : ℝ) ≤ W (v ℓ)
    · simp only [bad, hW, ↓reduceIte]
      let A : Fin m → Fin t → Prop := fun i j => v ℓ i ≤ j.val + 1
      let q : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.filter (A i), p j
      have htrunc : 12 * (w₀ : ℝ) / (α : ℝ) ≤
          ∑ i ∈ Finset.univ.filter (fun i => v ℓ i ≤ t), (α : ℝ)⁻¹ ^ (v ℓ i) := by
        have htail : (∑ i ∈ Finset.univ.filter (fun i => ¬ v ℓ i ≤ t),
            (α : ℝ)⁻¹ ^ (v ℓ i)) ≤ (α : ℝ) := by
          calc
            _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => ¬ v ℓ i ≤ t), (α : ℝ)⁻¹ ^ (t + 1) :=
                Finset.sum_le_sum fun i hi =>
                  pow_le_pow_of_le_one (by positivity) hinv_lt.le
                    (by have := (Finset.mem_filter.mp hi).2; omega)
            _ ≤ (m : ℝ) * (α : ℝ)⁻¹ ^ (t + 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard : (Finset.univ.filter (fun i : Fin m => ¬ v ℓ i ≤ t)).card ≤ m := by
                  simpa using Finset.card_le_univ
                    (Finset.univ.filter (fun i : Fin m => ¬ v ℓ i ≤ t))
                gcongr
            _ ≤ (α : ℝ) := by
                rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hα_pos _)]
                exact hm_lt.le.trans (by rw [pow_succ'])
        have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin m => v ℓ i ≤ t) (fun i => (α : ℝ)⁻¹ ^ (v ℓ i))).symm
        have hα_le : (α : ℝ) ≤ (w₀ : ℝ) / (α : ℝ) := by
          rw [le_div_iff₀ hα_pos]; exact_mod_cast (by simpa [sq] using hw₀_α : α * α ≤ w₀)
        have harith : 13 * (w₀ : ℝ) / (α : ℝ) - (w₀ : ℝ) / (α : ℝ) =
            12 * (w₀ : ℝ) / (α : ℝ) := by ring
        linarith
      have hμ : 6 * (w₀ : ℝ) ≤ ∑ i : Fin m, q i := by
        calc
          6 * (w₀ : ℝ) = ((α : ℝ) / 2) * (12 * (w₀ : ℝ) / (α : ℝ)) := by field_simp; ring
          _ ≤ β * (∑ i ∈ Finset.univ.filter (fun i => v ℓ i ≤ t), (α : ℝ)⁻¹ ^ (v ℓ i)) :=
                mul_le_mul hβ_ge htrunc (by positivity) hβ_pos.le
          _ = ∑ i ∈ Finset.univ.filter (fun i => v ℓ i ≤ t), β * (α : ℝ)⁻¹ ^ (v ℓ i) :=
                Finset.mul_sum _ _ _
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i => v ℓ i ≤ t), q i := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hit : v ℓ i ≤ t := (Finset.mem_filter.mp hi).2
                have hip : 1 ≤ v ℓ i := hv_pos ℓ i
                let j₀ : Fin t := ⟨v ℓ i - 1, by omega⟩
                have hpj₀ : p j₀ = β * (α : ℝ)⁻¹ ^ (v ℓ i) := by
                  simp [p, j₀, Nat.sub_add_cancel hip]
                rw [← hpj₀]
                exact Finset.single_le_sum (fun j _ => hp_nonneg j)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [A, j₀]; omega⟩)
          _ ≤ ∑ i : Fin m, q i :=
                Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => hp_nonneg j
      have hexp_half : Real.exp (-1) - 1 ≤ -(1 / 2 : ℝ) := by
        have : Real.exp (-1) < 1 / 2 := by
          rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) Real.exp_one_gt_two
        linarith
      refine (hchernoff A _ (-1) (w₀ : ℝ) (-(1 / 2)) (fun r hr => ?_) hexp_half).trans
        (Real.exp_le_exp.mpr (by change 6 * (w₀ : ℝ) ≤ _ at hμ; linarith))
      have hlt : ((Finset.univ.filter fun i => A i (r i)).card : ℝ) ≤ (w₀ : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hr).2.le
      linarith
    · simp only [bad, hW, ↓reduceIte]
      push Not at hW
      let A : Fin m → Fin t → Prop := fun i j => v ℓ i ≤ j.val + 2
      let q : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.filter (A i), p j
      have hq_le : ∀ i, q i ≤ 2 * (α : ℝ) ^ 2 * (α : ℝ)⁻¹ ^ (v ℓ i) := by
        intro i
        by_cases hv1 : v ℓ i = 1
        · have hq1 : q i ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hp_nonneg).trans hp_sum.le
          have hrhs : (1 : ℝ) ≤ 2 * (α : ℝ) ^ 2 * (α : ℝ)⁻¹ ^ 1 := by
            rw [pow_one, pow_two, mul_assoc, mul_assoc, mul_inv_cancel₀ hα_pos.ne', mul_one]
            linarith
          rw [hv1]; exact hq1.trans hrhs
        · by_cases hvt : t + 1 < v ℓ i
          · have hempty : Finset.univ.filter (A i) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, A]; omega
            simp only [q, hempty, Finset.sum_empty]; positivity
          · have hv2 : 2 ≤ v ℓ i := by have := hv_pos ℓ i; omega
            set k := v ℓ i - 2 with hk_def
            have hsum_tail : (∑ j ∈ Finset.univ.filter (A i), (α : ℝ)⁻¹ ^ (j.val + 1)) =
                ((α : ℝ)⁻¹ ^ k - (α : ℝ)⁻¹ ^ t) / ((α : ℝ) - 1) := by
              have hfilter_eq := Finset.sum_filter_add_sum_filter_not Finset.univ (A i)
                (fun j : Fin t => (α : ℝ)⁻¹ ^ (j.val + 1))
              have htot : (∑ j : Fin t, (α : ℝ)⁻¹ ^ (j.val + 1)) =
                  (1 - (α : ℝ)⁻¹ ^ t) / ((α : ℝ) - 1) := by
                rw [Fin.sum_univ_eq_sum_range (fun x => (α : ℝ)⁻¹ ^ (x + 1)), hgeom_range]
              have hinit : (∑ j ∈ Finset.univ.filter (fun j : Fin t => ¬ A i j),
                  (α : ℝ)⁻¹ ^ (j.val + 1)) = (1 - (α : ℝ)⁻¹ ^ k) / ((α : ℝ) - 1) := by
                rw [← hgeom_range k]
                refine Finset.sum_bij (fun j _ => j.val) ?_
                  (fun _ _ _ _ h => Fin.ext h) ?_ (fun _ _ => rfl)
                · intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hj
                  simp only [Finset.mem_range, hk_def]; omega
                · intro x hx
                  rw [Finset.mem_range] at hx
                  refine ⟨⟨x, by omega⟩, ?_, rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]; omega
              rw [htot, hinit] at hfilter_eq
              have : (1 - (α : ℝ)⁻¹ ^ t) / ((α : ℝ) - 1) - (1 - (α : ℝ)⁻¹ ^ k) / ((α : ℝ) - 1) =
                  ((α : ℝ)⁻¹ ^ k - (α : ℝ)⁻¹ ^ t) / ((α : ℝ) - 1) := by rw [← sub_div]; ring
              linarith
            have hq_eq : q i = ((α : ℝ)⁻¹ ^ k - (α : ℝ)⁻¹ ^ t) / (1 - (α : ℝ)⁻¹ ^ t) := by
              simp only [q, p, ← Finset.mul_sum, hsum_tail, β]
              have hne1 : (α : ℝ) - 1 ≠ 0 := by linarith
              field_simp
            have hpow_k : (α : ℝ)⁻¹ ^ k = (α : ℝ) ^ 2 * (α : ℝ)⁻¹ ^ (v ℓ i) := by
              rw [show v ℓ i = k + 2 by omega, pow_add]; field_simp [hα_pos.ne']
            rw [hq_eq]
            calc
              ((α : ℝ)⁻¹ ^ k - (α : ℝ)⁻¹ ^ t) / (1 - (α : ℝ)⁻¹ ^ t)
                  ≤ (α : ℝ)⁻¹ ^ k / (1 / 2) :=
                    div_le_div₀ (by positivity)
                      (by linarith [pow_nonneg (inv_nonneg.mpr hα_pos.le) t])
                      (by norm_num) (by linarith)
              _ = 2 * (α : ℝ) ^ 2 * (α : ℝ)⁻¹ ^ (v ℓ i) := by rw [hpow_k]; ring
      have hμ : ∑ i : Fin m, q i ≤ 26 * (α : ℝ) * (w₀ : ℝ) := by
        calc
          ∑ i : Fin m, q i ≤ ∑ i : Fin m, 2 * (α : ℝ) ^ 2 * (α : ℝ)⁻¹ ^ (v ℓ i) :=
            Finset.sum_le_sum fun i _ => hq_le i
          _ = 2 * (α : ℝ) ^ 2 * W (v ℓ) := by rw [← Finset.mul_sum]
          _ ≤ 2 * (α : ℝ) ^ 2 * (13 * (w₀ : ℝ) / (α : ℝ)) := by gcongr
          _ = 26 * (α : ℝ) * (w₀ : ℝ) := by field_simp; ring
      refine (hchernoff A _ 1 (-(54 * (α : ℝ) * (w₀ : ℝ))) 2 (fun r hr => ?_)
        (by linarith [Real.exp_one_lt_three])).trans
        (Real.exp_le_exp.mpr (by
          change _ ≤ 26 * (α : ℝ) * (w₀ : ℝ) at hμ
          nlinarith [Nat.cast_nonneg (α := ℝ) w₀]))
      have hgt : (54 * (α : ℝ) * (w₀ : ℝ)) ≤
          ((Finset.univ.filter fun i => A i (r i)).card : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hr).2.le
      linarith
  have hunion_le : ∀ S : Finset (Fin L),
      (∑ r ∈ S.biUnion bad, wt r) ≤ ∑ ℓ ∈ S, ∑ r ∈ bad ℓ, wt r := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hsub : (∑ r ∈ bad a ∪ S.biUnion bad, wt r) ≤
          (∑ r ∈ bad a, wt r) + ∑ r ∈ S.biUnion bad, wt r := by
        have h1 := Finset.sum_union_inter (s₁ := bad a) (s₂ := S.biUnion bad) (f := wt)
        have h2 : 0 ≤ ∑ r ∈ bad a ∩ S.biUnion bad, wt r :=
          Finset.sum_nonneg fun r _ => hwt_nonneg r
        linarith
      linarith
  have hunion_lt : (∑ r ∈ (Finset.univ : Finset (Fin L)).biUnion bad, wt r) < 1 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hL_lt : (L : ℝ) < Real.exp (w₀ : ℝ) := by
      rw [← Real.exp_log hL_pos]
      exact Real.exp_strictMono hw₀_log
    have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := by
      have : 4 ≤ w₀ := le_trans (by nlinarith) hw₀_α
      exact_mod_cast (by omega : 0 < w₀)
    calc
      (∑ r ∈ (Finset.univ : Finset (Fin L)).biUnion bad, wt r)
          ≤ ∑ ℓ : Fin L, ∑ r ∈ bad ℓ, wt r := hunion_le Finset.univ
      _ ≤ ∑ _ℓ : Fin L, Real.exp (-2 * (w₀ : ℝ)) := Finset.sum_le_sum fun ℓ _ => hbad_bound ℓ
      _ = (L : ℝ) * Real.exp (-2 * (w₀ : ℝ)) := by simp
      _ < Real.exp (w₀ : ℝ) * Real.exp (-2 * (w₀ : ℝ)) :=
            mul_lt_mul_of_pos_right hL_lt (Real.exp_pos _)
      _ = Real.exp (-(w₀ : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hex_good : ∃ r : Fin m → Fin t, r ∉ (Finset.univ : Finset (Fin L)).biUnion bad := by
    by_contra hall
    push Not at hall
    have heq : (Finset.univ : Finset (Fin L)).biUnion bad = Finset.univ := by
      ext r; simp [hall r]
    rw [heq, hwt_sum] at hunion_lt
    exact lt_irrefl 1 hunion_lt
  obtain ⟨r, hr⟩ := hex_good
  refine ⟨fun i => (r i).val + 1, fun i => ⟨Nat.succ_pos _, Nat.succ_le_of_lt (r i).isLt⟩,
    fun ℓ => ?_⟩
  have hrℓ : r ∉ bad ℓ := fun hmem => hr (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ _, hmem⟩)
  by_cases hW : 13 * (w₀ : ℝ) / (α : ℝ) ≤ W (v ℓ)
  · left
    simp only [bad, hW, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrℓ
    exact hrℓ
  · right
    simp only [bad, hW, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrℓ
    simpa [Nat.add_assoc] using hrℓ

/-! ### Part 3: Graph closure and disjoint hole reservation (Lemmas 9–10 / 3.3–3.4) -/

/-- A pigeon set `S` is `(U, r, ν)`-contained in `G` if `|S| ≤ r` and either `S = ∅` or
`|∂_G(S) \ U| < ν * |S|`. -/
private def IsContained {m n : ℕ} (G : Neighbourhoods m n) (U : Finset (Fin n)) (r : ℕ)
    (ν : ℝ) (S : Finset (Fin m)) : Prop :=
  S.card ≤ r ∧ (S = ∅ ∨ ((uniqueNeigh G S \ U).card : ℝ) < ν * (S.card : ℝ))

private theorem isContained_self {m n : ℕ} (G : Neighbourhoods m n) (r : ℕ) {ν : ℝ}
    (hν : 0 < ν) {T : Finset (Fin m)} (hTr : T.card ≤ r) :
    IsContained G (neigh G T) r ν T := by
  refine ⟨hTr, ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  · right
    have hsub : uniqueNeigh G T ⊆ neigh G T := by
      intro j hj
      have hcard : (T.filter fun i => j ∈ G i).card = 1 := (Finset.mem_filter.mp hj).2
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (T.filter fun i => j ∈ G i).card)
      exact Finset.mem_biUnion.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_pos hν (Nat.cast_pos.mpr hne.card_pos)

/-- An arbitrary fixed maximal `(N(T), r, ν)`-contained superset of `T`. -/
private noncomputable def graphClosure {m n : ℕ} (G : Neighbourhoods m n) (r : ℕ) (ν : ℝ)
    (T : Finset (Fin m)) : Finset (Fin m) := by
  classical
  let cands := (Finset.univ : Finset (Finset (Fin m))).filter fun S =>
    T ⊆ S ∧ IsContained G (neigh G T) r ν S
  exact if h : cands.Nonempty then (cands.exists_max_image Finset.card h).choose else T

private theorem graphClosure_spec {m n : ℕ} (G : Neighbourhoods m n) (r : ℕ) {ν : ℝ}
    (hν : 0 < ν) {T : Finset (Fin m)} (hTr : T.card ≤ r) :
    T ⊆ graphClosure G r ν T ∧
    IsContained G (neigh G T) r ν (graphClosure G r ν T) ∧
    ∀ S : Finset (Fin m), T ⊆ S → IsContained G (neigh G T) r ν S →
      S.card ≤ (graphClosure G r ν T).card := by
  classical
  let cands := (Finset.univ : Finset (Finset (Fin m))).filter fun S =>
    T ⊆ S ∧ IsContained G (neigh G T) r ν S
  have hTmem : T ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.Subset.rfl, isContained_self G r hν hTr⟩
  have hne : cands.Nonempty := ⟨T, hTmem⟩
  have hdef : graphClosure G r ν T = (cands.exists_max_image Finset.card hne).choose := by
    unfold graphClosure
    dsimp only
    split_ifs with h
    · rfl
    · exact absurd hne h
  have hspec := (cands.exists_max_image Finset.card hne).choose_spec
  rw [hdef]
  have hmem := Finset.mem_filter.mp hspec.1
  refine ⟨hmem.2.1, hmem.2.2, fun S hTS hSc => ?_⟩
  exact hspec.2 S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTS, hSc⟩)

/-- Lemma 9 / Lemma 3.3: Size bound on the closure of `T` in a boundary expander. -/
private theorem card_graphClosure_le {m n r Δ : ℕ} {c ν : ℝ} {G : Neighbourhoods m n}
    (hexp : IsBoundaryExpander G r Δ c) (hν : 0 < ν) (hνc : ν < c)
    {T : Finset (Fin m)} (hTr : T.card ≤ r) :
    ((graphClosure G r ν T).card : ℝ) ≤ (T.card : ℝ) * (Δ : ℝ) / (c - ν) := by
  have hspec := graphClosure_spec G r hν hTr
  set C := graphClosure G r ν T
  rcases hspec.2.1.2 with hC0 | hClt
  · rw [hC0, Finset.card_empty, Nat.cast_zero]
    have hcn : 0 < c - ν := sub_pos.mpr hνc
    positivity
  · have hbound : c * (C.card : ℝ) ≤ (uniqueNeigh G C).card := hexp.2 C hspec.2.1.1
    have hNT : (neigh G T).card ≤ T.card * Δ := by
      calc
        (neigh G T).card ≤ ∑ i ∈ T, (G i).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ T, Δ := Finset.sum_congr rfl fun i _ => hexp.1 i
        _ = T.card * Δ := by simp
    have hsdiff : (uniqueNeigh G C).card ≤
        (uniqueNeigh G C \ neigh G T).card + (neigh G T).card := by
      have hsub : uniqueNeigh G C ⊆ (uniqueNeigh G C \ neigh G T) ∪ neigh G T := by
        intro j hj
        by_cases hjT : j ∈ neigh G T
        · exact Finset.mem_union_right _ hjT
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hjT⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsdiffR : ((uniqueNeigh G C).card : ℝ) ≤
        ((uniqueNeigh G C \ neigh G T).card : ℝ) + ((neigh G T).card : ℝ) := by
      exact_mod_cast hsdiff
    have hNTR : ((neigh G T).card : ℝ) ≤ (T.card : ℝ) * (Δ : ℝ) := by exact_mod_cast hNT
    have hcn : 0 < c - ν := sub_pos.mpr hνc
    rw [le_div_iff₀ hcn]
    linarith

/-- The closure of the empty set in a boundary expander is empty. -/
private theorem graphClosure_empty {m n r Δ : ℕ} {c ν : ℝ} {G : Neighbourhoods m n}
    (hexp : IsBoundaryExpander G r Δ c) (hν : 0 < ν) (hνc : ν < c) :
    graphClosure G r ν ∅ = ∅ := by
  have hle := card_graphClosure_le hexp hν hνc (T := ∅) (by simp)
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_div] at hle
  have h0 : (graphClosure G r ν ∅).card = 0 :=
    Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
  exact Finset.card_eq_zero.mp h0

/-- Lemma 10 / Lemma 3.4: After removing `closure(T)` and its neighbourhood, every small disjoint
set `S` still has boundary expansion at least `ν`. -/
private theorem residual_boundary_expansion {m n r : ℕ} {ν : ℝ} {G : Neighbourhoods m n}
    (hν : 0 < ν) {T : Finset (Fin m)} (hTr : T.card ≤ r)
    (hCr : 2 * (graphClosure G r ν T).card ≤ r)
    {S : Finset (Fin m)} (hdisj : Disjoint (graphClosure G r ν T) S) (hSr : 2 * S.card ≤ r) :
    ν * (S.card : ℝ) ≤
      ((uniqueNeigh (fun i => G i \ neigh G (graphClosure G r ν T)) S).card : ℝ) := by
  set C := graphClosure G r ν T
  let G' : Neighbourhoods m n := fun i => G i \ neigh G C
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  by_contra hlt
  push Not at hlt
  have hspec := graphClosure_spec G r hν hTr
  have hCS_card : (C ∪ S).card = C.card + S.card := Finset.card_union_of_disjoint hdisj
  have hCS_le_r : (C ∪ S).card ≤ r := by omega
  have hsub_uniq : uniqueNeigh G (C ∪ S) \ neigh G T ⊆
      (uniqueNeigh G C \ neigh G T) ∪ uniqueNeigh G' S := by
    intro j hj
    obtain ⟨hj_u, hj_notT⟩ := Finset.mem_sdiff.mp hj
    have h1 : ((C ∪ S).filter fun i => j ∈ G i).card = 1 := (Finset.mem_filter.mp hj_u).2
    have hdisj_f : Disjoint (C.filter fun i => j ∈ G i) (S.filter fun i => j ∈ G i) :=
      Finset.disjoint_filter_filter hdisj
    have hsum : (C.filter fun i => j ∈ G i).card + (S.filter fun i => j ∈ G i).card = 1 := by
      rw [← Finset.card_union_of_disjoint hdisj_f, ← Finset.filter_union]
      exact h1
    by_cases hC1 : (C.filter fun i => j ∈ G i).card = 1
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC1⟩, hj_notT⟩)
    · have hC0 : (C.filter fun i => j ∈ G i).card = 0 := by omega
      have hS1 : (S.filter fun i => j ∈ G i).card = 1 := by omega
      have hj_notC : j ∉ neigh G C := by
        intro hjC
        obtain ⟨i, hiC, hji⟩ := Finset.mem_biUnion.mp hjC
        have hpos : 0 < (C.filter fun i => j ∈ G i).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiC, hji⟩⟩
        omega
      have hfilter_eq : (S.filter fun i => j ∈ G' i) = S.filter fun i => j ∈ G i := by
        ext i; simp [G', hj_notC]
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfilter_eq]; exact hS1⟩)
  have hCS_cont : IsContained G (neigh G T) r ν (C ∪ S) := by
    refine ⟨hCS_le_r, Or.inr ?_⟩
    have hcard_u : ((uniqueNeigh G (C ∪ S) \ neigh G T).card : ℝ) ≤
        ((uniqueNeigh G C \ neigh G T).card : ℝ) + ((uniqueNeigh G' S).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_uniq).trans (Finset.card_union_le _ _)
    have hCS_cast : ((C ∪ S).card : ℝ) = (C.card : ℝ) + (S.card : ℝ) := by
      exact_mod_cast hCS_card
    rw [hCS_cast]
    rcases hspec.2.1.2 with hC0 | hClt
    · have hC0' : C = ∅ := hC0
      have hCu : uniqueNeigh G C \ neigh G T = ∅ := by
        rw [hC0']
        ext j; simp [uniqueNeigh]
      rw [hCu] at hcard_u
      rw [hC0'] at hcard_u ⊢
      simp only [Finset.card_empty, Nat.cast_zero, zero_add] at hcard_u ⊢
      linarith
    · linarith
  have hmax : (C ∪ S).card ≤ C.card :=
    hspec.2.2 (C ∪ S) (hspec.1.trans Finset.subset_union_left) hCS_cont
  have hSpos : 0 < S.card := hSne.card_pos
  omega

/-- Averaging induction: if every subset of `D` has boundary expansion at least `ν` in
`G \ H_forb`, then each `i ∈ D` can be assigned a set `R i ⊆ G i \ H_forb` of at least `ν`
holes, pairwise disjoint across `i ∈ D`. -/
private theorem exists_disjoint_reserved_holes {m n : ℕ} (G : Neighbourhoods m n)
    (H_forb : Finset (Fin n)) (ν : ℝ) (D : Finset (Fin m))
    (hexp : ∀ D' ⊆ D, ν * (D'.card : ℝ) ≤
      ((uniqueNeigh (fun i => G i \ H_forb) D').card : ℝ)) :
    ∃ R : Fin m → Finset (Fin n),
      (∀ i ∈ D, R i ⊆ G i \ H_forb) ∧
      (∀ i ∈ D, ν ≤ ((R i).card : ℝ)) ∧
      (∀ i ∈ D, ∀ i' ∈ D, i ≠ i' → Disjoint (R i) (R i')) := by
  classical
  let G' : Neighbourhoods m n := fun i => G i \ H_forb
  induction hcard : D.card using Nat.strong_induction_on generalizing D with
  | _ k ih =>
    rcases D.eq_empty_or_nonempty with rfl | hDne
    · exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
    let U := uniqueNeigh G' D
    have hsum_U : ∑ i ∈ D, (U.filter fun j => j ∈ G' i).card = U.card := by
      calc
        ∑ i ∈ D, (U.filter fun j => j ∈ G' i).card
            = ∑ i ∈ D, ∑ j ∈ U, if j ∈ G' i then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
        _ = ∑ j ∈ U, ∑ i ∈ D, if j ∈ G' i then 1 else 0 := Finset.sum_comm
        _ = ∑ j ∈ U, (D.filter fun i => j ∈ G' i).card := by
              refine Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm
        _ = ∑ _j ∈ U, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        _ = U.card := by simp
    have hex_i₀ : ∃ i₀ ∈ D, ν ≤ ((U.filter fun j => j ∈ G' i₀).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : (∑ i ∈ D, ((U.filter fun j => j ∈ G' i).card : ℝ)) < ∑ _i ∈ D, ν :=
        Finset.sum_lt_sum_of_nonempty hDne hall
      have hsumR : (∑ i ∈ D, ((U.filter fun j => j ∈ G' i).card : ℝ)) = (U.card : ℝ) := by
        exact_mod_cast hsum_U
      have hconst : (∑ _i ∈ D, ν) = ν * (D.card : ℝ) := by simp [mul_comm]
      have hge := hexp D Finset.Subset.rfl
      linarith
    obtain ⟨i₀, hi₀D, hi₀_card⟩ := hex_i₀
    have herase_lt : (D.erase i₀).card < k := by
      rw [Finset.card_erase_of_mem hi₀D, hcard]
      exact Nat.sub_lt (hcard ▸ hDne.card_pos) Nat.one_pos
    obtain ⟨R', hR'sub, hR'card, hR'disj⟩ := ih (D.erase i₀).card herase_lt (D.erase i₀)
      (fun D' hD' => hexp D' (hD'.trans (Finset.erase_subset i₀ D))) rfl
    let R₀ := U.filter fun j => j ∈ G' i₀
    let R : Fin m → Finset (Fin n) := Function.update R' i₀ R₀
    have hdisj_i₀ : ∀ i ∈ D.erase i₀, Disjoint R₀ (G' i) := by
      intro i hi
      rw [Finset.disjoint_left]
      intro j hj₀ hjG
      have hjU : j ∈ U := (Finset.mem_filter.mp hj₀).1
      have hjG₀ : j ∈ G' i₀ := (Finset.mem_filter.mp hj₀).2
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hiD : i ∈ D := (Finset.mem_erase.mp hi).2
      have hpair : ({i, i₀} : Finset (Fin m)) ⊆ D.filter fun p => j ∈ G' p := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_filter.mpr ⟨hiD, hjG⟩
        · rw [Finset.mem_singleton.mp hp']
          exact Finset.mem_filter.mpr ⟨hi₀D, hjG₀⟩
      have h2 : 2 ≤ (D.filter fun p => j ∈ G' p).card := by
        calc
          2 = ({i, i₀} : Finset (Fin m)).card := (Finset.card_pair hne).symm
          _ ≤ (D.filter fun p => j ∈ G' p).card := Finset.card_le_card hpair
      have h1 : (D.filter fun p => j ∈ G' p).card = 1 := (Finset.mem_filter.mp hjU).2
      omega
    refine ⟨R, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i = i₀
      · subst h; simp only [R, Function.update_self]
        intro j hj; exact (Finset.mem_filter.mp hj).2
      · simp only [R, Function.update_of_ne h]
        exact hR'sub i (Finset.mem_erase.mpr ⟨h, hi⟩)
    · intro i hi
      by_cases h : i = i₀
      · subst h; simp only [R, Function.update_self]; exact hi₀_card
      · simp only [R, Function.update_of_ne h]
        exact hR'card i (Finset.mem_erase.mpr ⟨h, hi⟩)
    · intro i hi i' hi' hne
      by_cases h1 : i = i₀
      · subst h1
        have h2 : i' ≠ i := hne.symm
        simp only [R, Function.update_self, Function.update_of_ne h2]
        exact (hdisj_i₀ i' (Finset.mem_erase.mpr ⟨h2, hi'⟩)).mono_right
          (hR'sub i' (Finset.mem_erase.mpr ⟨h2, hi'⟩))
      · by_cases h2 : i' = i₀
        · subst h2
          simp only [R, Function.update_self, Function.update_of_ne h1]
          exact ((hdisj_i₀ i (Finset.mem_erase.mpr ⟨h1, hi⟩)).mono_right
            (hR'sub i (Finset.mem_erase.mpr ⟨h1, hi⟩))).symm
        · simp only [R, Function.update_of_ne h1, Function.update_of_ne h2]
          exact hR'disj i (Finset.mem_erase.mpr ⟨h1, hi⟩)
            i' (Finset.mem_erase.mpr ⟨h2, hi'⟩) hne

/-! ### Part 4: Pseudo-width, filtering, and lossy counting (Section 4) -/

/-- Whether mapping pigeon `i` to hole `j` satisfies clause `C`. -/
private def satByEdge {m n : ℕ} (G : Neighbourhoods m n) (C : CNFClause)
    (i : Fin m) (j : Fin n) : Prop :=
  (edgeVariable m n i j, true) ∈ C ∨
    ∃ j' ∈ G i, j' ≠ j ∧ (edgeVariable m n i j', false) ∈ C

/-- Holes `j ∈ G i` such that matching pigeon `i` to `j` satisfies `C`. -/
private noncomputable def clauseNeigh {m n : ℕ} (G : Neighbourhoods m n) (C : CNFClause)
    (i : Fin m) : Finset (Fin n) := by
  classical
  exact (G i).filter fun j => satByEdge G C i j

/-- The `i`-th pigeon degree `Δ_C(i) = |N_C(i)|`. -/
private noncomputable def pigeonDeg {m n : ℕ} (G : Neighbourhoods m n) (C : CNFClause)
    (i : Fin m) : ℕ :=
  (clauseNeigh G C i).card

private theorem clauseNeigh_mono {m n : ℕ} (G : Neighbourhoods m n) {C₁ C₂ : CNFClause}
    (hsub : ∀ l ∈ C₁, l ∈ C₂) (i : Fin m) :
    clauseNeigh G C₁ i ⊆ clauseNeigh G C₂ i := by
  classical
  intro j hj
  rw [clauseNeigh, Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  rcases hj.2 with hpos | ⟨j', hj'G, hj'ne, hneg⟩
  · exact Or.inl (hsub _ hpos)
  · exact Or.inr ⟨j', hj'G, hj'ne, hsub _ hneg⟩

private theorem pigeonDeg_mono {m n : ℕ} (G : Neighbourhoods m n) {C₁ C₂ : CNFClause}
    (hsub : ∀ l ∈ C₁, l ∈ C₂) (i : Fin m) :
    pigeonDeg G C₁ i ≤ pigeonDeg G C₂ i :=
  Finset.card_le_card (clauseNeigh_mono G hsub i)

/-- Super-heavy pigeons `P_d(C) = {i | Δ_C(i) ≥ d i}`. -/
private noncomputable def superHeavy {m n : ℕ} (G : Neighbourhoods m n) (d : Fin m → ℕ)
    (C : CNFClause) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => d i ≤ pigeonDeg G C i

/-- Heavy pigeons `P_{d, δ}(C) = {i | Δ_C(i) ≥ d i - δ}`. -/
private noncomputable def heavy {m n : ℕ} (G : Neighbourhoods m n) (d : Fin m → ℕ) (δ : ℝ)
    (C : CNFClause) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => (d i : ℝ) - δ ≤ (pigeonDeg G C i : ℝ)

private theorem heavy_mono {m n : ℕ} (G : Neighbourhoods m n) (d : Fin m → ℕ) (δ : ℝ)
    {C₁ C₂ : CNFClause} (hsub : ∀ l ∈ C₁, l ∈ C₂) :
    heavy G d δ C₁ ⊆ heavy G d δ C₂ := by
  classical
  intro i hi
  rw [heavy, Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, hi.2.trans ?_⟩
  exact_mod_cast pigeonDeg_mono G hsub i

private theorem superHeavy_subset_heavy {m n : ℕ} (G : Neighbourhoods m n) (d : Fin m → ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (C : CNFClause) :
    superHeavy G d C ⊆ heavy G d δ C := by
  classical
  intro i hi
  rw [superHeavy, Finset.mem_filter] at hi
  rw [heavy, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hle : (d i : ℝ) ≤ (pigeonDeg G C i : ℝ) := by exact_mod_cast hi.2
  linarith

/-- A partial matching on `S` inside `G`, represented as a total function `Fin m → Fin n`
constrained on `S`. -/
private def IsPartialMatching {m n : ℕ} (G : Neighbourhoods m n) (S : Finset (Fin m))
    (φ : Fin m → Fin n) : Prop :=
  (∀ i ∈ S, φ i ∈ G i) ∧ Set.InjOn φ (S : Set (Fin m))

/-- A partial matching `(S, φ)` avoids clause `C` when no mapped pigeon `i ∈ S` satisfies `C`. -/
private def Avoids {m n : ℕ} (G : Neighbourhoods m n) (S : Finset (Fin m))
    (φ : Fin m → Fin n) (C : CNFClause) : Prop :=
  ∀ i ∈ S, φ i ∉ clauseNeigh G C i

private theorem avoids_of_subset {m n : ℕ} (G : Neighbourhoods m n) {S : Finset (Fin m)}
    {φ : Fin m → Fin n} {C₀ C : CNFClause} (hsub : ∀ l ∈ C₀, l ∈ C) (hav : Avoids G S φ C) :
    Avoids G S φ C₀ :=
  fun i hi hmem => hav i hi (clauseNeigh_mono G hsub i hmem)

private theorem edgeVariable_inj {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (h : edgeVariable m n i₁ j₁ = edgeVariable m n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  unfold edgeVariable at h
  have hp := Nat.pair_eq_pair.mp h
  exact ⟨Fin.ext hp.1, Fin.ext hp.2⟩

/-- Soundness of resolution with respect to partial matchings avoiding clauses. -/
private theorem avoids_resolvent {m n : ℕ} (G : Neighbourhoods m n) {S : Finset (Fin m)}
    {φ : Fin m → Fin n} {x : ℕ} {C₀ C₁ : CNFClause}
    (hav : Avoids G S φ (CNFClause.resolvent x C₀ C₁)) :
    Avoids G S φ C₀ ∨ Avoids G S φ C₁ := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨h0, h1⟩ := hboth
  unfold Avoids at h0 h1
  push Not at h0 h1
  obtain ⟨i₀, hi₀S, hi₀mem⟩ := h0
  obtain ⟨i₁, hi₁S, hi₁mem⟩ := h1
  rw [clauseNeigh, Finset.mem_filter] at hi₀mem hi₁mem
  have hx₀ : edgeVariable m n i₀ (φ i₀) = x := by
    rcases hi₀mem.2 with hpos | ⟨j', hj'G, hj'ne, hneg⟩
    · by_contra hne
      apply hav i₀ hi₀S
      rw [clauseNeigh, Finset.mem_filter]
      refine ⟨hi₀mem.1, Or.inl ?_⟩
      exact CNFClause.mem_resolvent.mpr (Or.inl ⟨hpos, fun heq => hne (Prod.mk.inj heq).1⟩)
    · exfalso
      apply hav i₀ hi₀S
      rw [clauseNeigh, Finset.mem_filter]
      refine ⟨hi₀mem.1, Or.inr ⟨j', hj'G, hj'ne, ?_⟩⟩
      exact CNFClause.mem_resolvent.mpr (Or.inl ⟨hneg, by simp⟩)
  have hx₁ : ∃ j' ∈ G i₁, j' ≠ φ i₁ ∧ edgeVariable m n i₁ j' = x := by
    rcases hi₁mem.2 with hpos | ⟨j', hj'G, hj'ne, hneg⟩
    · exfalso
      apply hav i₁ hi₁S
      rw [clauseNeigh, Finset.mem_filter]
      refine ⟨hi₁mem.1, Or.inl ?_⟩
      exact CNFClause.mem_resolvent.mpr (Or.inr ⟨hpos, by simp⟩)
    · by_contra hno
      push Not at hno
      apply hav i₁ hi₁S
      rw [clauseNeigh, Finset.mem_filter]
      refine ⟨hi₁mem.1, Or.inr ⟨j', hj'G, hj'ne, ?_⟩⟩
      exact CNFClause.mem_resolvent.mpr
        (Or.inr ⟨hneg, fun heq => hno j' hj'G hj'ne (Prod.mk.inj heq).1⟩)
  obtain ⟨j', _, hj'ne, hx₁'⟩ := hx₁
  obtain ⟨hi_eq, hj_eq⟩ := edgeVariable_inj (hx₀.trans hx₁'.symm)
  subst hi_eq
  exact hj'ne hj_eq.symm

/-- Restrict a clause to keep only literals mentioning edges of pigeons in `S`. -/
private noncomputable def restrictClause {m n : ℕ} (G : Neighbourhoods m n)
    (S : Finset (Fin m)) (C : CNFClause) : CNFClause := by
  classical
  exact C.filter fun l => decide (∃ i ∈ S, ∃ j ∈ G i, l.1 = edgeVariable m n i j)

private theorem restrictClause_subset {m n : ℕ} (G : Neighbourhoods m n)
    (S : Finset (Fin m)) (C : CNFClause) :
    ∀ l ∈ restrictClause G S C, l ∈ C := by
  classical
  intro l hl
  exact (List.mem_filter.mp hl).1

private theorem clauseNeigh_restrictClause_of_mem {m n : ℕ} (G : Neighbourhoods m n)
    (S : Finset (Fin m)) (C : CNFClause) {i : Fin m} (hi : i ∈ S) :
    clauseNeigh G (restrictClause G S C) i = clauseNeigh G C i := by
  classical
  apply Finset.Subset.antisymm
  · exact clauseNeigh_mono G (restrictClause_subset G S C) i
  · intro j hj
    rw [clauseNeigh, Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    rcases hj.2 with hpos | ⟨j', hj'G, hj'ne, hneg⟩
    · left
      exact List.mem_filter.mpr ⟨hpos, decide_eq_true ⟨i, hi, j, hj.1, rfl⟩⟩
    · right
      exact ⟨j', hj'G, hj'ne, List.mem_filter.mpr ⟨hneg, decide_eq_true ⟨i, hi, j', hj'G, rfl⟩⟩⟩

private theorem clauseNeigh_restrictClause_of_notMem {m n : ℕ} (G : Neighbourhoods m n)
    (S : Finset (Fin m)) (C : CNFClause) {i : Fin m} (hi : i ∉ S) :
    clauseNeigh G (restrictClause G S C) i = ∅ := by
  classical
  ext j
  simp only [clauseNeigh, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hjG hsat
  rcases hsat with hpos | ⟨j', hj'G, _, hneg⟩
  · have hdec := of_decide_eq_true (List.mem_filter.mp hpos).2
    obtain ⟨i', hi'S, j', _, heq⟩ := hdec
    exact hi ((edgeVariable_inj heq).1 ▸ hi'S)
  · have hdec := of_decide_eq_true (List.mem_filter.mp hneg).2
    obtain ⟨i', hi'S, j'', _, heq⟩ := hdec
    exact hi ((edgeVariable_inj heq).1 ▸ hi'S)

/-- Lemma 12 / Lemma 4.2: From a short resolution refutation `π` of `FPHP(G)`, build a filter
vector `d`, a set `A` of at most `L(π)` `(w₀, d)`-axioms, and a refutation `π'` of
`FPHP(G) ++ A` with pseudo-width at most `54 * α * w₀`. -/
private theorem filter_refutation {m n Δ α t w₀ : ℕ} {δ : ℝ} {G : Neighbourhoods m n}
    (hdeg : ∀ i, (G i).card = Δ)
    {π : List CNFClause} (href : (functionalPigeonholeCNF m n G).IsResolutionRefutation π)
    (hα : 2 ≤ α) (ht : 1 ≤ t) (hm_lt : (m : ℝ) < (α : ℝ) ^ (t + 2))
    (hδ_pos : 0 < δ) (hδ_t : δ * (t : ℝ) + δ ≤ (Δ : ℝ))
    (hw₀_log : Real.log (π.length : ℝ) < (w₀ : ℝ)) (hw₀_α : α ^ 2 ≤ w₀) :
    ∃ (d : Fin m → ℕ) (A : CNF) (π' : List CNFClause),
      (∀ i, δ < (d i : ℝ) ∧ d i ≤ Δ) ∧
      A.length ≤ π.length ∧
      (∀ C ∈ A, (superHeavy G d C).card = w₀) ∧
      (functionalPigeonholeCNF m n G ++ A).IsResolutionRefutation π' ∧
      ∀ C ∈ π', (heavy G d δ C).card ≤ 54 * α * w₀ := by
  classical
  have hL_pos : 0 < π.length := by
    by_contra h0
    have hnil : π = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at href
    exact absurd href.2 (by simp)
  let v : Fin π.length → Fin m → ℕ := fun ℓ i =>
    ⌊((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) / δ⌋₊ + 1
  obtain ⟨r, hr_bounds, hr_spec⟩ := filter_lemma v hL_pos hα ht hm_lt hw₀_log hw₀_α
    (fun _ _ => Nat.succ_pos _)
  let d : Fin m → ℕ := fun i => Δ - ⌈δ * (r i : ℝ)⌉₊ + 1
  have hd_spec : ∀ i, δ < (d i : ℝ) ∧ d i ≤ Δ := by
    intro i
    have hr1 : 1 ≤ r i := (hr_bounds i).1
    have hrt : (r i : ℝ) ≤ (t : ℝ) := by exact_mod_cast (hr_bounds i).2
    have hδr_pos : 0 < δ * (r i : ℝ) := mul_pos hδ_pos (Nat.cast_pos.mpr (by omega))
    have hceil_pos : 1 ≤ ⌈δ * (r i : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr hδr_pos).ne'
    have hδr_le : δ * (r i : ℝ) ≤ (Δ : ℝ) - δ := by nlinarith
    have hceil_le : ⌈δ * (r i : ℝ)⌉₊ ≤ Δ := by
      exact Nat.ceil_le.mpr (by linarith)
    refine ⟨?_, by simp only [d]; omega⟩
    have hd_cast : (d i : ℝ) = (Δ : ℝ) - (⌈δ * (r i : ℝ)⌉₊ : ℝ) + 1 := by
      simp only [d]
      rw [Nat.cast_add, Nat.cast_sub hceil_le, Nat.cast_one]
    have hceil_lt : (⌈δ * (r i : ℝ)⌉₊ : ℝ) < δ * (r i : ℝ) + 1 :=
      Nat.ceil_lt_add_one hδr_pos.le
    linarith
  have hv_le_imp_super : ∀ (ℓ : Fin π.length) (i : Fin m),
      v ℓ i ≤ r i → d i ≤ pigeonDeg G π[ℓ.val] i := by
    intro ℓ i hle
    have hpdeg_le : pigeonDeg G π[ℓ.val] i ≤ Δ := by
      calc
        pigeonDeg G π[ℓ.val] i ≤ (G i).card := Finset.card_filter_le _ _
        _ = Δ := hdeg i
    have hfloor_lt : ⌊((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) / δ⌋₊ < r i := by
      simp only [v] at hle; omega
    have hdiv_lt : ((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) / δ < (r i : ℝ) := by
      by_contra hge
      push Not at hge
      have := Nat.le_floor hge
      omega
    have hsub_lt : ((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) < δ * (r i : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hdiv_lt; linarith
    have hsub_lt_ceil : Δ - pigeonDeg G π[ℓ.val] i < ⌈δ * (r i : ℝ)⌉₊ := by
      have : ((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) < (⌈δ * (r i : ℝ)⌉₊ : ℝ) :=
        hsub_lt.trans_le (Nat.le_ceil _)
      exact_mod_cast this
    have hceil_le : ⌈δ * (r i : ℝ)⌉₊ ≤ Δ := by
      have hrt : (r i : ℝ) ≤ (t : ℝ) := by exact_mod_cast (hr_bounds i).2
      exact Nat.ceil_le.mpr (by nlinarith)
    simp only [d]; omega
  have hheavy_imp_v : ∀ (ℓ : Fin π.length) (i : Fin m),
      i ∈ heavy G d δ π[ℓ.val] → v ℓ i ≤ r i + 1 := by
    intro ℓ i hi
    rw [heavy, Finset.mem_filter] at hi
    have hhr : (d i : ℝ) - δ ≤ (pigeonDeg G π[ℓ.val] i : ℝ) := hi.2
    have hpdeg_le : pigeonDeg G π[ℓ.val] i ≤ Δ :=
      (Finset.card_filter_le _ _).trans (hdeg i).le
    have hrt : (r i : ℝ) ≤ (t : ℝ) := by exact_mod_cast (hr_bounds i).2
    have hδr_pos : 0 < δ * (r i : ℝ) :=
      mul_pos hδ_pos (Nat.cast_pos.mpr (by have := (hr_bounds i).1; omega))
    have hceil_le : ⌈δ * (r i : ℝ)⌉₊ ≤ Δ := Nat.ceil_le.mpr (by nlinarith)
    have hceil_lt : (⌈δ * (r i : ℝ)⌉₊ : ℝ) < δ * (r i : ℝ) + 1 :=
      Nat.ceil_lt_add_one hδr_pos.le
    have hd_cast : (d i : ℝ) = (Δ : ℝ) - (⌈δ * (r i : ℝ)⌉₊ : ℝ) + 1 := by
      simp only [d]
      rw [Nat.cast_add, Nat.cast_sub hceil_le, Nat.cast_one]
    have hsub_lt : ((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) < δ * ((r i : ℝ) + 1) := by
      rw [Nat.cast_sub hpdeg_le]
      linarith
    have hdiv_lt : ((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) / δ < (r i : ℝ) + 1 := by
      rw [div_lt_iff₀ hδ_pos]; linarith
    have hfloor_le : ⌊((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) / δ⌋₊ ≤ r i := by
      by_contra hgt
      push Not at hgt
      have hge : ((r i : ℝ) + 1) ≤ (⌊((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) / δ⌋₊ : ℝ) := by
        exact_mod_cast (by omega : r i + 1 ≤ ⌊((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) / δ⌋₊)
      have hfl := Nat.floor_le (by positivity : 0 ≤ ((Δ - pigeonDeg G π[ℓ.val] i : ℕ) : ℝ) / δ)
      linarith
    simp only [v]; omega
  -- Forward construction of strengthened clauses `D_k ⊆ π[k]` and fake axioms `A`.
  have hbuild : ∀ k (hk : k ≤ π.length),
      ∃ (A : CNF) (ρ : List CNFClause),
        A.length ≤ k ∧
        ρ.length = k ∧
        (∀ C ∈ A, (superHeavy G d C).card = w₀) ∧
        (functionalPigeonholeCNF m n G ++ A).IsResolutionDerivation ρ ∧
        (∀ j (hj : j < ρ.length) (hj' : j < π.length), ∀ l ∈ ρ[j], l ∈ π[j]) ∧
        (∀ C ∈ ρ, (heavy G d δ C).card ≤ 54 * α * w₀) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], [], le_rfl, rfl, by simp, ?_, by simp, by simp⟩
      intro i hi; simp at hi
    | succ k ih =>
      intro hk
      obtain ⟨A₀, ρ₀, hA₀len, hρ₀len, hA₀sh, hρ₀der, hρ₀sub, hρ₀hw⟩ := ih (Nat.le_of_succ_le hk)
      let ℓ : Fin π.length := ⟨k, hk⟩
      let Ck := π[k]'hk
      have hsnoc : ∀ (A₁ : CNF) (Dk : CNFClause),
          (∀ C ∈ A₀, C ∈ A₁) →
          (functionalPigeonholeCNF m n G ++ A₁).IsResolutionStep ρ₀ Dk →
          (∀ l ∈ Dk, l ∈ Ck) → (heavy G d δ Dk).card ≤ 54 * α * w₀ →
          (functionalPigeonholeCNF m n G ++ A₁).IsResolutionDerivation (ρ₀ ++ [Dk]) ∧
          (∀ j (hj : j < (ρ₀ ++ [Dk]).length) (hj' : j < π.length),
            ∀ l ∈ (ρ₀ ++ [Dk])[j], l ∈ π[j]) ∧
          (∀ C ∈ ρ₀ ++ [Dk], (heavy G d δ C).card ≤ 54 * α * w₀) := by
        intro A₁ Dk hAsub hDk_step hDk_sub hDk_hw
        refine ⟨fun i hi => ?_, fun j hj hj' l hl => ?_, fun C hC => ?_⟩
        · by_cases hik : i < k
          · have hiρ : i < ρ₀.length := by omega
            simpa only [List.getElem_append_left hiρ, List.take_append_of_le_length hiρ.le] using
              (match hρ₀der i hiρ with
              | Or.inl hax => Or.inl (by
                  rcases List.mem_append.mp hax with h1 | h2
                  · exact List.mem_append_left _ h1
                  · exact List.mem_append_right _ (hAsub _ h2))
              | Or.inr (Or.inl hres) => Or.inr (Or.inl hres)
              | Or.inr (Or.inr hwk) => Or.inr (Or.inr hwk))
          · have heq : i = ρ₀.length := by simp [hρ₀len] at hi; omega
            subst heq
            simpa only [List.take_append_of_le_length le_rfl, List.take_length,
              List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] using hDk_step
        · by_cases hjk : j < k
          · have hjρ : j < ρ₀.length := by omega
            simp only [List.getElem_append_left hjρ] at hl
            exact hρ₀sub j hjρ hj' l hl
          · have heq : j = k := by simp [hρ₀len] at hj; omega
            subst j
            rw [List.getElem_append_right hρ₀len.le] at hl
            simp only [hρ₀len, Nat.sub_self, List.getElem_singleton] at hl
            exact hDk_sub l hl
        · rcases List.mem_append.mp hC with hC | hC
          · exact hρ₀hw C hC
          · rwa [List.mem_singleton.mp hC]
      by_cases hcase1 : w₀ ≤ (superHeavy G d Ck).card
      · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcase1
        let Dk := restrictClause G S Ck
        have hDk_sh : superHeavy G d Dk = S := by
          ext i; simp only [superHeavy, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S
          · simp only [hi, iff_true, Dk, pigeonDeg, clauseNeigh_restrictClause_of_mem G S Ck hi]
            exact (Finset.mem_filter.mp (hSsub hi)).2
          · simp only [hi, iff_false, Dk, pigeonDeg, clauseNeigh_restrictClause_of_notMem G S Ck hi,
              Finset.card_empty, not_le]
            exact_mod_cast (hδ_pos.trans (hd_spec i).1)
        have hDk_hw : heavy G d δ Dk = S := by
          ext i; simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S
          · simp only [hi, iff_true, Dk, pigeonDeg, clauseNeigh_restrictClause_of_mem G S Ck hi]
            have h1 : (d i : ℝ) ≤ ((clauseNeigh G Ck i).card : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (hSsub hi)).2
            linarith
          · simp only [hi, iff_false, Dk, pigeonDeg, clauseNeigh_restrictClause_of_notMem G S Ck hi,
              Finset.card_empty, Nat.cast_zero, not_le]
            linarith [(hd_spec i).1]
        have ⟨hder, hsub, hhw⟩ := hsnoc (A₀ ++ [Dk]) Dk (fun _ h => List.mem_append_left _ h)
          (Or.inl (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))))
          (restrictClause_subset G S Ck)
          (by rw [hDk_hw, hScard]; exact Nat.le_mul_of_pos_left w₀ (by omega))
        refine ⟨A₀ ++ [Dk], ρ₀ ++ [Dk], by simp; omega, by simp [hρ₀len], ?_, hder, hsub, hhw⟩
        intro C hC
        rcases List.mem_append.mp hC with hC | hC
        · exact hA₀sh C hC
        · rw [List.mem_singleton.mp hC, hDk_sh, hScard]
      · have hCk_hw : (heavy G d δ Ck).card ≤ 54 * α * w₀ := by
          rcases hr_spec ℓ with h1 | h2
          · exfalso; apply hcase1
            refine h1.trans (Finset.card_le_card fun i hi => ?_)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hv_le_imp_super ℓ i (Finset.mem_filter.mp hi).2⟩
          · refine (Finset.card_le_card fun i hi => ?_).trans h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hheavy_imp_v ℓ i hi⟩
        have hex_Dk : ∃ Dk : CNFClause, (∀ l ∈ Dk, l ∈ Ck) ∧
            (functionalPigeonholeCNF m n G ++ A₀).IsResolutionStep ρ₀ Dk := by
          rcases href.1 k hk with hax | ⟨x, C₁, hC₁, C₂, hC₂, hx₁, hx₂, heq⟩ | ⟨C₁, hC₁, hsub₁⟩
          · exact ⟨Ck, fun _ h => h, Or.inl (List.mem_append_left _ hax)⟩
          · obtain ⟨j₁, hj₁, rfl⟩ := List.getElem_of_mem hC₁
            obtain ⟨j₂, hj₂, rfl⟩ := List.getElem_of_mem hC₂
            rw [List.length_take] at hj₁ hj₂
            have hj₁k : j₁ < k := lt_of_lt_of_le hj₁ (min_le_left _ _)
            have hj₂k : j₂ < k := lt_of_lt_of_le hj₂ (min_le_left _ _)
            simp only [List.getElem_take] at hx₁ hx₂ heq
            let D₁ := ρ₀[j₁]'(by omega); let D₂ := ρ₀[j₂]'(by omega)
            have hD₁sub := hρ₀sub j₁ (by omega) (by omega)
            have hD₂sub := hρ₀sub j₂ (by omega) (by omega)
            have hCk_eq : Ck = CNFClause.resolvent x (π[j₁]'(by omega)) (π[j₂]'(by omega)) := heq
            by_cases h1 : (x, true) ∈ D₁
            · by_cases h2 : (x, false) ∈ D₂
              · refine ⟨CNFClause.resolvent x D₁ D₂, fun l hl => ?_,
                  Or.inr (Or.inl ⟨x, D₁, List.getElem_mem _, D₂, List.getElem_mem _, h1, h2, rfl⟩)⟩
                rw [hCk_eq, CNFClause.mem_resolvent]
                rcases CNFClause.mem_resolvent.mp hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
                · exact Or.inl ⟨hD₁sub l hl, hne⟩
                · exact Or.inr ⟨hD₂sub l hl, hne⟩
              · refine ⟨D₂, fun l hl => ?_, Or.inr (Or.inr ⟨D₂, List.getElem_mem _, fun _ h => h⟩)⟩
                rw [hCk_eq, CNFClause.mem_resolvent]
                exact Or.inr ⟨hD₂sub l hl, fun h => h2 (h ▸ hl)⟩
            · refine ⟨D₁, fun l hl => ?_, Or.inr (Or.inr ⟨D₁, List.getElem_mem _, fun _ h => h⟩)⟩
              rw [hCk_eq, CNFClause.mem_resolvent]
              exact Or.inl ⟨hD₁sub l hl, fun h => h1 (h ▸ hl)⟩
          · obtain ⟨j₁, hj₁, rfl⟩ := List.getElem_of_mem hC₁
            rw [List.length_take] at hj₁
            have hj₁k : j₁ < k := lt_of_lt_of_le hj₁ (min_le_left _ _)
            simp only [List.getElem_take] at hsub₁
            let D₁ := ρ₀[j₁]'(by omega)
            exact ⟨D₁, fun l hl => hsub₁ l (hρ₀sub j₁ (by omega) (by omega) l hl),
              Or.inr (Or.inr ⟨D₁, List.getElem_mem _, fun _ h => h⟩)⟩
        obtain ⟨Dk, hDk_sub, hDk_step⟩ := hex_Dk
        have ⟨hder, hsub, hhw⟩ := hsnoc A₀ Dk (fun _ h => h) hDk_step hDk_sub
          ((Finset.card_le_card (heavy_mono G d δ hDk_sub)).trans hCk_hw)
        exact ⟨A₀, ρ₀ ++ [Dk], by omega, by simp [hρ₀len], hA₀sh, hder, hsub, hhw⟩
  obtain ⟨A, π', hAlen, hπ'len, hAsh, hπ'der, hπ'sub, hπ'hw⟩ := hbuild π.length le_rfl
  have hlast_π : π[π.length - 1]'(by omega) = [] := by
    have h := href.2
    rw [List.getLast?_eq_getElem?] at h
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hlast_π' : π'.getLast? = some [] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    have hidx : π'[π'.length - 1]'(by omega) = π'[π.length - 1]'(by omega) := by
      congr 1; omega
    rw [hidx] at hl
    have hmem := hπ'sub (π.length - 1) (by omega) (by omega) l hl
    rw [hlast_π] at hmem
    exact List.not_mem_nil hmem
  exact ⟨d, A, π', hd_spec, hAlen, hAsh, ⟨hπ'der, hlast_π'⟩, hπ'hw⟩

/-! ### Part 4b: Vandermonde lossy counting and pseudo-width lower bound (Lemmas 19–20, 13) -/

/-- Moment-curve vector `j ↦ (j^0, j^1, ..., j^{k-1})`. -/
private def momentVec {n : ℕ} (k : ℕ) (j : Fin n) : Fin k → ℝ :=
  fun t => (j.val : ℝ) ^ t.val

/-- Any subset `A ⊆ Fin n` of size at least `k` has moment vectors spanning `Fin k → ℝ`. -/
private theorem exists_linear_comb_momentVec {n k : ℕ} (A : Finset (Fin n)) (hk : k ≤ A.card)
    (y : Fin k → ℝ) :
    ∃ c : Fin n → ℝ, ∀ t : Fin k, ∑ j ∈ A, c j * momentVec k j t = y t := by
  classical
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hk
  let e : Fin k ≃ B := (Fintype.equivFinOfCardEq (by simp [hBcard])).symm
  let v : Fin k → ℝ := fun a => ((e a).val.val : ℝ)
  have hv_inj : Function.Injective v := by
    intro a₁ a₂ h
    have h' : (((e a₁).val.val : ℕ) : ℝ) = (((e a₂).val.val : ℕ) : ℝ) := h
    have hval : (e a₁).val.val = (e a₂).val.val := by exact_mod_cast h'
    exact e.injective (Subtype.ext (Fin.ext hval))
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.vandermonde v
  have hdet_ne : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hunitT : IsUnit M.transpose :=
    (Matrix.isUnit_iff_isUnit_det M.transpose).mpr
      (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hdet_ne))
  obtain ⟨u, hu⟩ := hunitT
  let w : Fin k → ℝ := (u⁻¹).val.mulVec y
  have hMw : M.transpose.mulVec w = y := by
    rw [← hu]
    simp only [w, Matrix.mulVec_mulVec]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  let c : Fin n → ℝ := fun j => if h : j ∈ B then w (e.symm ⟨j, h⟩) else 0
  refine ⟨c, fun t => ?_⟩
  have hsumB : ∑ j ∈ A, c j * momentVec k j t = ∑ j ∈ B, c j * momentVec k j t := by
    symm
    refine Finset.sum_subset hBA fun j _ hjB => ?_
    simp [c, hjB]
  rw [hsumB]
  have hbi : ∑ j ∈ B, c j * momentVec k j t = ∑ a : Fin k, w a * (v a) ^ t.val := by
    rw [← Finset.sum_attach B]
    refine Fintype.sum_equiv e.symm _ _ fun ⟨j, hj⟩ => ?_
    simp only [c, hj, ↓reduceDIte, momentVec, v, Equiv.apply_symm_apply]
  rw [hbi]
  have hcomp := congr_fun hMw t
  simpa [Matrix.mulVec, dotProduct, M, Matrix.vandermonde, mul_comm] using hcomp

/-- Index type for the tensor product `⨂_{i : Fin m} ℝ^{k i}`. -/
private abbrev TensorIdx {m : ℕ} (k : Fin m → ℕ) := (i : Fin m) → Fin (k i)

/-- Spanning element of `λ(φ)` for partial function `(S, φ)` and free-coordinate index `c`. -/
private def tensorElem {m n : ℕ} (k : Fin m → ℕ) (S : Finset (Fin m)) (φ : Fin m → Fin n)
    (c : TensorIdx k) : TensorIdx k → ℝ :=
  fun idx => (∏ i ∈ S, momentVec (k i) (φ i) (idx i)) *
    (if ∀ i, i ∉ S → idx i = c i then 1 else 0)

/-- The subspace `λ(S, φ) ⊆ ⨂_i ℝ^{k i}`. -/
private def matchingSpace {m n : ℕ} (k : Fin m → ℕ) (S : Finset (Fin m)) (φ : Fin m → Fin n) :
    Submodule ℝ (TensorIdx k → ℝ) :=
  Submodule.span ℝ (Set.range (tensorElem k S φ))

private theorem matchingSpace_empty {m n : ℕ} (k : Fin m → ℕ) (φ : Fin m → Fin n) :
    matchingSpace k ∅ φ = ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ c : TensorIdx k, f c • tensorElem k ∅ φ c := by
    ext idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensorElem, Finset.prod_empty,
      one_mul, Finset.notMem_empty, not_false_eq_true, forall_const]
    have hcond : ∀ c : TensorIdx k, (∀ i, idx i = c i) ↔ c = idx :=
      fun c => ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [h]⟩
    rw [Finset.sum_eq_single idx]
    · simp
    · intro c _ hne; simp [hcond, hne]
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hf]
  exact Submodule.sum_mem _ fun c _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

private theorem matchingSpace_mono {m n : ℕ} (k : Fin m → ℕ) {S₁ S₂ : Finset (Fin m)}
    {φ₁ φ₂ : Fin m → Fin n} (hsub : S₁ ⊆ S₂) (hagree : ∀ i ∈ S₁, φ₁ i = φ₂ i) :
    matchingSpace k S₂ φ₂ ≤ matchingSpace k S₁ φ₁ := by
  classical
  rw [matchingSpace, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  let F : Finset (TensorIdx k) := Finset.univ.filter fun c' => ∀ i, i ∉ S₂ \ S₁ → c' i = c i
  have heq : tensorElem k S₂ φ₂ c =
      ∑ c' ∈ F, (∏ i ∈ S₂ \ S₁, momentVec (k i) (φ₂ i) (c' i)) • tensorElem k S₁ φ₁ c' := by
    ext idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensorElem]
    by_cases hcond : ∀ i, i ∉ S₂ → idx i = c i
    · rw [ite_eq_left hcond, mul_one]
      let c₀ : TensorIdx k := fun i => if i ∈ S₂ \ S₁ then idx i else c i
      have hc₀F : c₀ ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi; simp only [c₀, hi, ↓reduceIte]
      have hiff : ∀ c' ∈ F, (∀ i, i ∉ S₁ → idx i = c' i) ↔ c' = c₀ := by
        intro c' hc'
        have hc'F := (Finset.mem_filter.mp hc').2
        constructor
        · intro h
          funext i
          by_cases hi : i ∈ S₂ \ S₁
          · simp only [c₀, hi, ↓reduceIte]
            exact (h i (Finset.mem_sdiff.mp hi).2).symm
          · simp only [c₀, hi, ↓reduceIte]
            exact hc'F i hi
        · rintro rfl i hi1
          by_cases hi2 : i ∈ S₂
          · have hmem : i ∈ S₂ \ S₁ := Finset.mem_sdiff.mpr ⟨hi2, hi1⟩
            simp only [c₀, hmem, ↓reduceIte]
          · have hnotmem : i ∉ S₂ \ S₁ := fun h => hi2 (Finset.mem_sdiff.mp h).1
            simp only [c₀, hnotmem, ↓reduceIte, hcond i hi2]
      rw [Finset.sum_eq_single c₀]
      · have hc₀_cond : ∀ i, i ∉ S₁ → idx i = c₀ i := (hiff c₀ hc₀F).mpr rfl
        rw [ite_eq_left hc₀_cond, mul_one]
        have hprod1 : (∏ i ∈ S₂ \ S₁, momentVec (k i) (φ₂ i) (c₀ i)) =
            ∏ i ∈ S₂ \ S₁, momentVec (k i) (φ₂ i) (idx i) :=
          Finset.prod_congr rfl fun i hi => by simp only [c₀, hi, ↓reduceIte]
        have hprod2 : (∏ i ∈ S₁, momentVec (k i) (φ₁ i) (idx i)) =
            ∏ i ∈ S₁, momentVec (k i) (φ₂ i) (idx i) :=
          Finset.prod_congr rfl fun i hi => by rw [hagree i hi]
        rw [hprod1, hprod2, ← Finset.prod_union Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hsub]
      · intro c' hc' hne
        have hnot : ¬ ∀ i, i ∉ S₁ → idx i = c' i := fun h => hne ((hiff c' hc').mp h)
        rw [ite_eq_right hnot, mul_zero, mul_zero]
      · intro hc₀'; exact absurd hc₀F hc₀'
    · rw [ite_eq_right hcond, mul_zero]
      symm
      refine Finset.sum_eq_zero fun c' hc' => ?_
      have hc'F := (Finset.mem_filter.mp hc').2
      have hnot : ¬ ∀ i, i ∉ S₁ → idx i = c' i := by
        intro h
        apply hcond
        intro i hi2
        have hi1 : i ∉ S₁ := fun h1 => hi2 (hsub h1)
        have hi_sd : i ∉ S₂ \ S₁ := fun hs => hi2 (Finset.mem_sdiff.mp hs).1
        rw [← hc'F i hi_sd]
        exact h i hi1
      rw [ite_eq_right hnot, mul_zero, mul_zero]
  rw [heq]
  exact Submodule.sum_mem _ fun c' _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c', rfl⟩)

private theorem matchingSpace_le_iSup_update {m n : ℕ} (k : Fin m → ℕ)
    {S : Finset (Fin m)} {φ : Fin m → Fin n} {i₀ : Fin m} (hi₀ : i₀ ∉ S)
    {A : Finset (Fin n)} (hk : k i₀ ≤ A.card) :
    matchingSpace k S φ ≤
      ⨆ j ∈ A, matchingSpace k (insert i₀ S) (Function.update φ i₀ j) := by
  classical
  rw [matchingSpace, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  obtain ⟨α, hα⟩ := exists_linear_comb_momentVec A hk (Pi.single (c i₀) (1 : ℝ))
  have heq : tensorElem k S φ c =
      ∑ j ∈ A, α j • tensorElem k (insert i₀ S) (Function.update φ i₀ j) c := by
    ext idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensorElem]
    have hprod_eq : ∀ j : Fin n,
        (∏ i ∈ insert i₀ S, momentVec (k i) (Function.update φ i₀ j i) (idx i)) =
          momentVec (k i₀) j (idx i₀) * ∏ i ∈ S, momentVec (k i) (φ i) (idx i) := by
      intro j
      rw [Finset.prod_insert hi₀, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      rw [Function.update_of_ne hne]
    simp_rw [hprod_eq]
    by_cases hout : ∀ i, i ∉ insert i₀ S → idx i = c i
    · simp_rw [ite_eq_left hout, mul_one]
      have hsum : (∑ j ∈ A, α j * (momentVec (k i₀) j (idx i₀) *
          ∏ i ∈ S, momentVec (k i) (φ i) (idx i))) =
          (∏ i ∈ S, momentVec (k i) (φ i) (idx i)) *
            ∑ j ∈ A, α j * momentVec (k i₀) j (idx i₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, hα (idx i₀)]
      by_cases hci : idx i₀ = c i₀
      · have hall : ∀ i, i ∉ S → idx i = c i := by
          intro i hi
          by_cases h : i = i₀
          · subst h; exact hci
          · exact hout i (by simp [hi, h])
        rw [ite_eq_left hall, hci, Pi.single_eq_same]
      · have hnot : ¬ ∀ i, i ∉ S → idx i = c i := fun h => hci (h i₀ hi₀)
        rw [ite_eq_right hnot, Pi.single_eq_of_ne hci]
    · have hnot : ¬ ∀ i, i ∉ S → idx i = c i := by
        intro h; apply hout; intro i hi
        exact h i (fun hiS => hi (Finset.mem_insert_of_mem hiS))
      rw [ite_eq_right hnot, mul_zero]
      simp_rw [ite_eq_right hout, mul_zero, Finset.sum_const_zero]
  rw [heq]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (Submodule.subset_span ⟨c, rfl⟩)))

private theorem matchingSpace_le_iSup_extend {m n : ℕ} (k : Fin m → ℕ)
    (S D : Finset (Fin m)) (hdisj : Disjoint S D) (φ : Fin m → Fin n)
    (R : Fin m → Finset (Fin n)) (hk : ∀ i ∈ D, k i ≤ (R i).card) :
    matchingSpace k S φ ≤
      ⨆ (ψ : Fin m → Fin n) (_ : (∀ i ∈ S, ψ i = φ i) ∧ ∀ i ∈ D, ψ i ∈ R i),
        matchingSpace k (S ∪ D) ψ := by
  classical
  induction D using Finset.induction generalizing S φ with
  | empty =>
    rw [Finset.union_empty]
    exact le_iSup₂_of_le φ ⟨fun _ _ => rfl, by simp⟩ le_rfl
  | @insert i₀ D hi₀D ih =>
    have hi₀S : i₀ ∉ S := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self i₀ D)
    have hdisj' : Disjoint (insert i₀ S) D := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hi₀D, hdisj.mono_right (Finset.subset_insert i₀ D)⟩
    have h1 := matchingSpace_le_iSup_update k (φ := φ) hi₀S (hk i₀ (Finset.mem_insert_self i₀ D))
    refine h1.trans (iSup₂_le fun j hj => ?_)
    have h2 := ih (insert i₀ S) hdisj' (Function.update φ i₀ j)
      (fun i hi => hk i (Finset.mem_insert_of_mem hi))
    refine h2.trans (iSup₂_le fun ψ ⟨hψS, hψD⟩ => ?_)
    have hunion : insert i₀ S ∪ D = S ∪ insert i₀ D := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [hunion]
    refine le_iSup₂_of_le ψ ⟨?_, ?_⟩ le_rfl
    · intro i hi
      have hne : i ≠ i₀ := fun h => hi₀S (h ▸ hi)
      simpa [Function.update_of_ne hne] using hψS i (Finset.mem_insert_of_mem hi)
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiD
      · have h1 := hψS i (Finset.mem_insert_self i S)
        rw [h1, Function.update_self]
        exact hj
      · exact hψD i hiD

/-- Linear space `λ(C)` associated to a clause `C` in Lemma 13 / 4.3. -/
private noncomputable def clauseSpace {m n : ℕ} (G : Neighbourhoods m n) (r : ℕ) (ν : ℝ)
    (d : Fin m → ℕ) (δ : ℝ) (k : Fin m → ℕ) (C : CNFClause) :
    Submodule ℝ (TensorIdx k → ℝ) :=
  ⨆ (φ : Fin m → Fin n)
    (_ : IsPartialMatching G (graphClosure G r ν (heavy G d δ C)) φ ∧
      Avoids G (graphClosure G r ν (heavy G d δ C)) φ C),
    matchingSpace k (graphClosure G r ν (heavy G d δ C)) φ

/-- Every original axiom of `FPHP(G)` has empty zero space, hence `clauseSpace = ⊥`. -/
private theorem clauseSpace_axiom_eq_bot {m n r Δ : ℕ} {ν δ : ℝ} {G : Neighbourhoods m n}
    (hdeg : ∀ i, (G i).card = Δ) (hν : 0 < ν) {d : Fin m → ℕ}
    (hd_gt : ∀ i, δ < (d i : ℝ)) (hd : ∀ i, d i ≤ Δ)
    (hδ1 : 1 ≤ δ) (hr : 2 ≤ r) (k : Fin m → ℕ)
    {A : CNFClause} (hA : A ∈ functionalPigeonholeCNF m n G) :
    clauseSpace G r ν d δ k A = ⊥ := by
  classical
  rw [clauseSpace, iSup₂_eq_bot]
  intro φ ⟨hmatch, hav⟩
  exfalso
  have hnot_heavy_of_empty : ∀ (C : CNFClause) (i : Fin m),
      clauseNeigh G C i = ∅ → i ∉ heavy G d δ C := by
    intro C i hempty hi
    rw [heavy, Finset.mem_filter] at hi
    rw [pigeonDeg, hempty, Finset.card_empty, Nat.cast_zero] at hi
    linarith [hd_gt i]
  have hsingle : ∀ (C : CNFClause) (p : Fin m),
      IsPartialMatching G (graphClosure G r ν (heavy G d δ C)) φ →
      Avoids G (graphClosure G r ν (heavy G d δ C)) φ C →
      (∀ j ∈ G p, j ∈ clauseNeigh G C p) →
      (∀ i, i ≠ p → clauseNeigh G C i = ∅) → False := by
    intro C p hm' ha' hsat hother
    have hsub : clauseNeigh G C p ⊆ G p := Finset.filter_subset _ _
    have hpdeg : pigeonDeg G C p = Δ := by
      rw [pigeonDeg, Finset.Subset.antisymm hsub hsat, hdeg p]
    have hp_heavy : p ∈ heavy G d δ C := by
      rw [heavy, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have : (d p : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hd p
      rw [hpdeg]; linarith
    have hheavy_le : (heavy G d δ C).card ≤ r := by
      have hsp : heavy G d δ C ⊆ {p} := by
        intro i hi; rw [Finset.mem_singleton]
        by_contra hne; exact hnot_heavy_of_empty C i (hother i hne) hi
      exact (Finset.card_le_card hsp).trans (by simp; omega)
    have hp_cl := (graphClosure_spec G r hν hheavy_le).1 hp_heavy
    exact ha' p hp_cl (hsat (φ p) (hm'.1 p hp_cl))
  simp only [functionalPigeonholeCNF, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_filter, List.mem_filter] at hA
  rcases hA with (⟨p, rfl⟩ | ⟨p, h, hhG, h', ⟨hh'G, hlt⟩, rfl⟩) |
      ⟨p, h, hhG, p', hdec, rfl⟩
  · -- Pigeon axiom `P^p`.
    refine hsingle _ p hmatch hav (fun j hj => ?_) (fun i hne => ?_)
    · rw [clauseNeigh, Finset.mem_filter]
      exact ⟨hj, Or.inl (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩)⟩
    · ext j; simp only [clauseNeigh, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hsat
      rcases hsat with hpos | ⟨j', _, _, hneg⟩
      · obtain ⟨h', _, heq⟩ := List.mem_map.mp hpos
        exact hne (edgeVariable_inj (Prod.mk.inj heq).1).1.symm
      · obtain ⟨h', _, heq⟩ := List.mem_map.mp hneg
        exact absurd (Prod.mk.inj heq).2 (by decide)
  · -- Functionality axiom `F^p_{h, h'}`.
    refine hsingle _ p hmatch hav (fun j hj => ?_) (fun i hne => ?_)
    · rw [clauseNeigh, Finset.mem_filter]
      refine ⟨hj, Or.inr ?_⟩
      by_cases hjh : j = h
      · exact ⟨h', hh'G, by rw [hjh]; exact hlt.ne', by simp⟩
      · exact ⟨h, hhG, Ne.symm hjh, by simp⟩
    · ext j; simp only [clauseNeigh, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hsat
      rcases hsat with hpos | ⟨j', _, _, hneg⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpos
        rcases hpos with ⟨_, hb⟩ | ⟨_, hb⟩ <;> exact absurd hb (by decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hneg
        rcases hneg with ⟨heq, _⟩ | ⟨heq, _⟩ <;> exact hne (edgeVariable_inj heq).1
  · -- Hole axiom `H^{p, p'}_h`.
    obtain ⟨hlt, hhGp'⟩ := of_decide_eq_true hdec
    set C : CNFClause := [(edgeVariable m n p h, false), (edgeVariable m n p' h, false)]
    have hsat_p : ∀ j ∈ G p, j ≠ h → j ∈ clauseNeigh G C p := by
      intro j hj hne
      rw [clauseNeigh, Finset.mem_filter]
      exact ⟨hj, Or.inr ⟨h, hhG, hne.symm, by simp [C]⟩⟩
    have hsat_p' : ∀ j ∈ G p', j ≠ h → j ∈ clauseNeigh G C p' := by
      intro j hj hne
      rw [clauseNeigh, Finset.mem_filter]
      exact ⟨hj, Or.inr ⟨h, hhGp', hne.symm, by simp [C]⟩⟩
    have hp_deg : Δ - 1 ≤ pigeonDeg G C p := by
      have hsub : (G p).erase h ⊆ clauseNeigh G C p := fun j hj =>
        hsat_p j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hhG, hdeg p] at hc
      exact hc
    have hp'_deg : Δ - 1 ≤ pigeonDeg G C p' := by
      have hsub : (G p').erase h ⊆ clauseNeigh G C p' := fun j hj =>
        hsat_p' j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hhGp', hdeg p'] at hc
      exact hc
    have hΔ1 : 1 ≤ Δ := by
      have : 0 < (G p).card := Finset.card_pos.mpr ⟨h, hhG⟩
      rw [hdeg p] at this; omega
    have hp_heavy : p ∈ heavy G d δ C := by
      rw [heavy, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : (Δ : ℝ) - 1 ≤ (pigeonDeg G C p : ℝ) := by
        have hcast : ((Δ - 1 : ℕ) : ℝ) ≤ (pigeonDeg G C p : ℝ) := by exact_mod_cast hp_deg
        rwa [Nat.cast_sub hΔ1, Nat.cast_one] at hcast
      have h2 : (d p : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hd p
      linarith
    have hp'_heavy : p' ∈ heavy G d δ C := by
      rw [heavy, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : (Δ : ℝ) - 1 ≤ (pigeonDeg G C p' : ℝ) := by
        have hcast : ((Δ - 1 : ℕ) : ℝ) ≤ (pigeonDeg G C p' : ℝ) := by exact_mod_cast hp'_deg
        rwa [Nat.cast_sub hΔ1, Nat.cast_one] at hcast
      have h2 : (d p' : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hd p'
      linarith
    have hheavy_le : (heavy G d δ C).card ≤ r := by
      have hsub : heavy G d δ C ⊆ {p, p'} := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        push Not at hne
        refine hnot_heavy_of_empty C i ?_ hi
        ext j; simp only [clauseNeigh, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hsat
        rcases hsat with hpos | ⟨j', _, _, hneg⟩
        · simp only [C, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpos
          rcases hpos with ⟨_, hb⟩ | ⟨_, hb⟩ <;> exact absurd hb (by decide)
        · simp only [C, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hneg
          rcases hneg with ⟨heq, _⟩ | ⟨heq, _⟩
          · exact hne.1 (edgeVariable_inj heq).1
          · exact hne.2 (edgeVariable_inj heq).1
      exact (Finset.card_le_card hsub).trans ((Finset.card_le_two).trans hr)
    have hp_cl := (graphClosure_spec G r hν hheavy_le).1 hp_heavy
    have hp'_cl := (graphClosure_spec G r hν hheavy_le).1 hp'_heavy
    by_cases hφp : φ p = h
    · have hφp' : φ p' ≠ h := fun heq => hlt.ne (hmatch.2 hp_cl hp'_cl (hφp.trans heq.symm))
      exact hav p' hp'_cl (hsat_p' (φ p') (hmatch.1 p' hp'_cl) hφp')
    · exact hav p hp_cl (hsat_p (φ p) (hmatch.1 p hp_cl) hφp)

/-- Lemma 19 / Lemma 4.9 dimension bound for a single `(w₀, d)`-axiom `A`. -/
private theorem finrank_clauseSpace_axiom_le {m n r Δ w₀ : ℕ} {ν δ ξ : ℝ} {G : Neighbourhoods m n}
    (hn : 0 < n) (hdeg : ∀ i, (G i).card = Δ) (hν : 0 < ν) (hδ0 : 0 ≤ δ)
    (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 4)
    {d : Fin m → ℕ}
    {k : Fin m → ℕ} (hk_def : ∀ i, k i = Δ - d i + ⌊δ / 4⌋₊)
    (hfloor_ge : ξ * (Δ : ℝ) / 2 ≤ (⌊δ / 4⌋₊ : ℝ))
    (hδ_eq : δ = 4 * ξ * (Δ : ℝ))
    (hΔ_pos : 0 < Δ)
    {A : CNFClause} (hAsh : (superHeavy G d A).card = w₀)
    (hAhw : (heavy G d δ A).card ≤ r) :
    (Module.finrank ℝ (clauseSpace G r ν d δ k A) : ℝ) ≤
      (1 - ξ / 4) ^ w₀ * (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ) := by
  classical
  have hfl_pos : 0 < ⌊δ / 4⌋₊ := by
    have : (0 : ℝ) < (⌊δ / 4⌋₊ : ℝ) := lt_of_lt_of_le (by positivity) hfloor_ge
    exact_mod_cast this
  have hk_pos : ∀ i, 0 < k i := fun i => by rw [hk_def i]; omega
  set P := superHeavy G d A
  have hP_sub_cl : P ⊆ graphClosure G r ν (heavy G d δ A) :=
    (superHeavy_subset_heavy G d hδ0 A).trans (graphClosure_spec G r hν hAhw).1
  let B : Fin m → Finset (Fin n) := fun i => G i \ clauseNeigh G A i
  let h₀ : Fin n := ⟨0, hn⟩
  let Ψ : Finset (Fin m → Fin n) := Fintype.piFinset fun i : Fin m =>
    if i ∈ P then B i else {h₀}
  let Cset : Finset (TensorIdx k) := Fintype.piFinset fun i : Fin m =>
    if i ∈ P then {⟨0, hk_pos i⟩} else Finset.univ
  let Gen : Finset (TensorIdx k → ℝ) := (Ψ ×ˢ Cset).image fun p => tensorElem k P p.1 p.2
  have hle_span : clauseSpace G r ν d δ k A ≤ Submodule.span ℝ (Gen : Set (TensorIdx k → ℝ)) := by
    rw [clauseSpace]
    refine iSup₂_le fun φ ⟨hmatch, hav⟩ => ?_
    refine (matchingSpace_mono k hP_sub_cl (fun _ _ => rfl)).trans ?_
    rw [matchingSpace, Submodule.span_le]
    rintro _ ⟨c₀, rfl⟩
    let ψ : Fin m → Fin n := fun i => if i ∈ P then φ i else h₀
    let c : TensorIdx k := fun i => if i ∈ P then ⟨0, hk_pos i⟩ else c₀ i
    have hψmem : ψ ∈ Ψ := by
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ P
      · simp only [ψ, hi, ↓reduceIte, B, Finset.mem_sdiff]
        exact ⟨hmatch.1 i (hP_sub_cl hi), hav i (hP_sub_cl hi)⟩
      · simp [ψ, hi]
    have hcmem : c ∈ Cset := by
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ P <;> simp [c, hi]
    have heq : tensorElem k P φ c₀ = tensorElem k P ψ c := by
      ext idx
      simp only [tensorElem]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [ψ, hi]
      · congr 1; apply propext
        constructor <;> intro h i hi
        · simpa [c, hi] using h i hi
        · simpa [c, hi] using h i hi
    rw [heq]
    exact Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(ψ, c), Finset.mem_product.mpr ⟨hψmem, hcmem⟩, rfl⟩))
  have hfin_le : Module.finrank ℝ (clauseSpace G r ν d δ k A) ≤ Gen.card := by
    calc
      Module.finrank ℝ (clauseSpace G r ν d δ k A)
          ≤ Module.finrank ℝ (Submodule.span ℝ (Gen : Set (TensorIdx k → ℝ))) :=
            Submodule.finrank_mono hle_span
      _ ≤ (Gen : Set (TensorIdx k → ℝ)).toFinset.card :=
            finrank_span_le_card (Gen : Set (TensorIdx k → ℝ))
      _ = Gen.card := by simp
  have hGen_card : Gen.card ≤ (∏ i ∈ P, (B i).card) * ∏ i ∈ Pᶜ, k i := by
    have h1 : Gen.card ≤ (Ψ ×ˢ Cset).card := Finset.card_image_le
    rw [Finset.card_product] at h1
    have hΨcard : Ψ.card = ∏ i ∈ P, (B i).card := by
      rw [Fintype.card_piFinset]
      simp only [apply_ite Finset.card, Finset.card_singleton, Finset.prod_ite,
        Finset.prod_const_one, mul_one]
      have : Finset.univ.filter (fun i : Fin m => i ∈ P) = P := by ext; simp
      rw [this]
    have hCcard : Cset.card = ∏ i ∈ Pᶜ, k i := by
      rw [Fintype.card_piFinset]
      simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
        Finset.prod_ite, Finset.prod_const_one, one_mul]
      have : Finset.univ.filter (fun i : Fin m => i ∉ P) = Pᶜ := by ext; simp
      rw [this]
    rwa [hΨcard, hCcard] at h1
  have htotal : Module.finrank ℝ (TensorIdx k → ℝ) = (∏ i ∈ P, k i) * ∏ i ∈ Pᶜ, k i := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (Finset.prod_mul_prod_compl P k).symm
  have hB_ratio : ∀ i ∈ P, ((B i).card : ℝ) ≤ (1 - ξ / 4) * (k i : ℝ) := by
    intro i hi
    have hsub : clauseNeigh G A i ⊆ G i := Finset.filter_subset _ _
    have hBcard : (B i).card = Δ - pigeonDeg G A i := by
      rw [Finset.card_sdiff_of_subset hsub, hdeg i]; rfl
    have hdi_le : d i ≤ pigeonDeg G A i := (Finset.mem_filter.mp hi).2
    have hB_le : (B i).card ≤ Δ - d i := by rw [hBcard]; omega
    have hB_leR : ((B i).card : ℝ) ≤ ((Δ - d i : ℕ) : ℝ) := by exact_mod_cast hB_le
    have hfl_le : (⌊δ / 4⌋₊ : ℝ) ≤ ξ * (Δ : ℝ) := by
      have : (⌊δ / 4⌋₊ : ℝ) ≤ δ / 4 := Nat.floor_le (by positivity)
      linarith
    have hk_cast : (k i : ℝ) = ((Δ - d i : ℕ) : ℝ) + (⌊δ / 4⌋₊ : ℝ) := by
      rw [hk_def i, Nat.cast_add]
    have hk_le : (k i : ℝ) ≤ 2 * (Δ : ℝ) := by
      have h1 : ((Δ - d i : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast Nat.sub_le Δ (d i)
      nlinarith
    have hξk : (ξ / 4) * (k i : ℝ) ≤ (⌊δ / 4⌋₊ : ℝ) := by nlinarith
    linarith
  have hprod_B : (∏ i ∈ P, ((B i).card : ℝ)) ≤ (1 - ξ / 4) ^ w₀ * ∏ i ∈ P, (k i : ℝ) := by
    calc
      (∏ i ∈ P, ((B i).card : ℝ))
          ≤ ∏ i ∈ P, ((1 - ξ / 4) * (k i : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hB_ratio
      _ = (1 - ξ / 4) ^ P.card * ∏ i ∈ P, (k i : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (1 - ξ / 4) ^ w₀ * ∏ i ∈ P, (k i : ℝ) := by rw [hAsh]
  have hfin_cast : (Module.finrank ℝ (clauseSpace G r ν d δ k A) : ℝ) ≤
      (∏ i ∈ P, ((B i).card : ℝ)) * ∏ i ∈ Pᶜ, (k i : ℝ) := by
    exact_mod_cast hfin_le.trans hGen_card
  have htot_cast : (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ) =
      (∏ i ∈ P, (k i : ℝ)) * ∏ i ∈ Pᶜ, (k i : ℝ) := by
    exact_mod_cast htotal
  rw [htot_cast]
  calc
    (Module.finrank ℝ (clauseSpace G r ν d δ k A) : ℝ)
        ≤ (∏ i ∈ P, ((B i).card : ℝ)) * ∏ i ∈ Pᶜ, (k i : ℝ) := hfin_cast
    _ ≤ ((1 - ξ / 4) ^ w₀ * ∏ i ∈ P, (k i : ℝ)) * ∏ i ∈ Pᶜ, (k i : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_B (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    _ = (1 - ξ / 4) ^ w₀ * ((∏ i ∈ P, (k i : ℝ)) * ∏ i ∈ Pᶜ, (k i : ℝ)) := mul_assoc _ _ _

/-- Lemma 20 / Lemma 4.10: When closures have size at most `r / 4`, a resolution or weakening step
does not escape the span of the premises' spaces. -/
private theorem clauseSpace_step_le {m n r Δ : ℕ} {ξ : ℝ} {G : Neighbourhoods m n}
    (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 4) (hΔ : 0 < Δ)
    {d : Fin m → ℕ} (hd : ∀ i, d i ≤ Δ)
    {k : Fin m → ℕ} (hk_def : ∀ i, k i = Δ - d i + ⌊(4 * ξ * (Δ : ℝ)) / 4⌋₊)
    {C C₀ C₁ : CNFClause}
    (hC_hw : (heavy G d (4 * ξ * (Δ : ℝ)) C).card ≤ r)
    (hC_cl : 4 * (graphClosure G r ((1 - 3 * ξ) * (Δ : ℝ))
      (heavy G d (4 * ξ * (Δ : ℝ)) C)).card ≤ r)
    (hC₀_cl : 4 * (graphClosure G r ((1 - 3 * ξ) * (Δ : ℝ))
      (heavy G d (4 * ξ * (Δ : ℝ)) C₀)).card ≤ r)
    (hC₁_cl : 4 * (graphClosure G r ((1 - 3 * ξ) * (Δ : ℝ))
      (heavy G d (4 * ξ * (Δ : ℝ)) C₁)).card ≤ r)
    (hsound : ∀ (S : Finset (Fin m)) (ψ : Fin m → Fin n),
      Avoids G S ψ C → Avoids G S ψ C₀ ∨ Avoids G S ψ C₁) :
    clauseSpace G r ((1 - 3 * ξ) * (Δ : ℝ)) d (4 * ξ * (Δ : ℝ)) k C ≤
      clauseSpace G r ((1 - 3 * ξ) * (Δ : ℝ)) d (4 * ξ * (Δ : ℝ)) k C₀ ⊔
      clauseSpace G r ((1 - 3 * ξ) * (Δ : ℝ)) d (4 * ξ * (Δ : ℝ)) k C₁ := by
  classical
  set δ : ℝ := 4 * ξ * (Δ : ℝ)
  set ν : ℝ := (1 - 3 * ξ) * (Δ : ℝ)
  have hν_pos : 0 < ν := mul_pos (by linarith) (Nat.cast_pos.mpr hΔ)
  set S := graphClosure G r ν (heavy G d δ C)
  set S₀ := graphClosure G r ν (heavy G d δ C₀)
  set S₁ := graphClosure G r ν (heavy G d δ C₁)
  set S₀₁ := S₀ ∪ S₁
  set D := S₀₁ \ S
  have hS_le : 2 * S.card ≤ r := by omega
  have hD_le : 2 * D.card ≤ r := by
    have h1 : D.card ≤ S₀₁.card := Finset.card_le_card Finset.sdiff_subset
    have h2 : S₀₁.card ≤ S₀.card + S₁.card := Finset.card_union_le S₀ S₁
    omega
  have hdisj_SD : Disjoint S D := Finset.disjoint_sdiff
  have hexp_D : ∀ D' ⊆ D, ν * (D'.card : ℝ) ≤
      ((uniqueNeigh (fun i => G i \ neigh G S) D').card : ℝ) := by
    intro D' hD'
    exact residual_boundary_expansion hν_pos hC_hw hS_le
      (hdisj_SD.mono_right hD') (by have := Finset.card_le_card hD'; omega)
  obtain ⟨R, hRsub, hRcard, hRdisj⟩ := exists_disjoint_reserved_holes G (neigh G S) ν D hexp_D
  let R' : Fin m → Finset (Fin n) := fun i => R i \ clauseNeigh G C i
  have hR'_card : ∀ i ∈ D, k i ≤ (R' i).card := by
    intro i hi
    have hi_notS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    have hi_notH : i ∉ heavy G d δ C := fun h => hi_notS ((graphClosure_spec G r hν_pos hC_hw).1 h)
    have hlight : (pigeonDeg G C i : ℝ) < (d i : ℝ) - δ := by
      simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi_notH
      exact hi_notH
    have hsdiff_card : (R i).card ≤ (R' i).card + (clauseNeigh G C i).card := by
      have hsub : R i ⊆ R' i ∪ clauseNeigh G C i := by
        intro j hj
        by_cases hjC : j ∈ clauseNeigh G C i
        · exact Finset.mem_union_right _ hjC
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hjC⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsdiffR : ((R i).card : ℝ) ≤ ((R' i).card : ℝ) + (pigeonDeg G C i : ℝ) := by
      exact_mod_cast hsdiff_card
    have hfl_le : (⌊δ / 4⌋₊ : ℝ) ≤ δ / 4 := Nat.floor_le (by positivity)
    have hk_cast : (k i : ℝ) = (Δ : ℝ) - (d i : ℝ) + (⌊δ / 4⌋₊ : ℝ) := by
      rw [hk_def i, Nat.cast_add, Nat.cast_sub (hd i)]
    have hge : (k i : ℝ) ≤ ((R' i).card : ℝ) := by
      have hRc := hRcard i hi
      linarith
    exact_mod_cast hge
  rw [clauseSpace]
  refine iSup₂_le fun φ ⟨hmatch, hav⟩ => ?_
  have hS_inter_sub : S ∩ S₀₁ ⊆ S := Finset.inter_subset_left
  refine (matchingSpace_mono k hS_inter_sub (fun _ _ => rfl)).trans ?_
  have hdisj_inter : Disjoint (S ∩ S₀₁) D := hdisj_SD.mono_left Finset.inter_subset_left
  have hunion_eq : (S ∩ S₀₁) ∪ D = S₀₁ := by
    ext i; simp only [D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hext := matchingSpace_le_iSup_extend k (S ∩ S₀₁) D hdisj_inter φ R' hR'_card
  rw [hunion_eq] at hext
  refine hext.trans (iSup₂_le fun ψ ⟨hψ_inter, hψ_D⟩ => ?_)
  have hψ_match : IsPartialMatching G S₀₁ ψ := by
    refine ⟨fun i hi => ?_, fun i₁ hi₁ i₂ hi₂ heq => ?_⟩
    · by_cases hiS : i ∈ S
      · rw [hψ_inter i (Finset.mem_inter.mpr ⟨hiS, hi⟩)]
        exact hmatch.1 i hiS
      · have hiD : i ∈ D := Finset.mem_sdiff.mpr ⟨hi, hiS⟩
        exact (Finset.mem_sdiff.mp (hRsub i hiD (Finset.mem_sdiff.mp (hψ_D i hiD)).1)).1
    · have hi₁' : i₁ ∈ S₀₁ := hi₁
      have hi₂' : i₂ ∈ S₀₁ := hi₂
      by_cases h1 : i₁ ∈ S
      · by_cases h2 : i₂ ∈ S
        · rw [hψ_inter i₁ (Finset.mem_inter.mpr ⟨h1, hi₁'⟩),
            hψ_inter i₂ (Finset.mem_inter.mpr ⟨h2, hi₂'⟩)] at heq
          exact hmatch.2 h1 h2 heq
        · exfalso
          have h2D : i₂ ∈ D := Finset.mem_sdiff.mpr ⟨hi₂', h2⟩
          have hnotN : ψ i₂ ∉ neigh G S :=
            (Finset.mem_sdiff.mp (hRsub i₂ h2D (Finset.mem_sdiff.mp (hψ_D i₂ h2D)).1)).2
          rw [← heq, hψ_inter i₁ (Finset.mem_inter.mpr ⟨h1, hi₁'⟩)] at hnotN
          exact hnotN (Finset.mem_biUnion.mpr ⟨i₁, h1, hmatch.1 i₁ h1⟩)
      · by_cases h2 : i₂ ∈ S
        · exfalso
          have h1D : i₁ ∈ D := Finset.mem_sdiff.mpr ⟨hi₁', h1⟩
          have hnotN : ψ i₁ ∉ neigh G S :=
            (Finset.mem_sdiff.mp (hRsub i₁ h1D (Finset.mem_sdiff.mp (hψ_D i₁ h1D)).1)).2
          rw [heq, hψ_inter i₂ (Finset.mem_inter.mpr ⟨h2, hi₂'⟩)] at hnotN
          exact hnotN (Finset.mem_biUnion.mpr ⟨i₂, h2, hmatch.1 i₂ h2⟩)
        · by_contra hne
          have h1D : i₁ ∈ D := Finset.mem_sdiff.mpr ⟨hi₁', h1⟩
          have h2D : i₂ ∈ D := Finset.mem_sdiff.mpr ⟨hi₂', h2⟩
          have hmem1 : ψ i₁ ∈ R i₁ := (Finset.mem_sdiff.mp (hψ_D i₁ h1D)).1
          have hmem2 : ψ i₂ ∈ R i₂ := (Finset.mem_sdiff.mp (hψ_D i₂ h2D)).1
          exact Finset.disjoint_left.mp (hRdisj i₁ h1D i₂ h2D hne) hmem1 (heq ▸ hmem2)
  have hψ_av : Avoids G S₀₁ ψ C := by
    intro i hi
    by_cases hiS : i ∈ S
    · rw [hψ_inter i (Finset.mem_inter.mpr ⟨hiS, hi⟩)]
      exact hav i hiS
    · exact (Finset.mem_sdiff.mp (hψ_D i (Finset.mem_sdiff.mpr ⟨hi, hiS⟩))).2
  rcases hsound S₀₁ ψ hψ_av with hav₀ | hav₁
  · refine le_trans ?_ le_sup_left
    refine (matchingSpace_mono k Finset.subset_union_left (fun _ _ => rfl)).trans ?_
    exact le_iSup₂_of_le ψ
      ⟨⟨fun i hi => hψ_match.1 i (Finset.mem_union_left _ hi),
        hψ_match.2.mono (Finset.coe_subset.mpr Finset.subset_union_left)⟩,
        fun i hi => hav₀ i (Finset.mem_union_left _ hi)⟩ le_rfl
  · refine le_trans ?_ le_sup_right
    refine (matchingSpace_mono k Finset.subset_union_right (fun _ _ => rfl)).trans ?_
    exact le_iSup₂_of_le ψ
      ⟨⟨fun i hi => hψ_match.1 i (Finset.mem_union_right _ hi),
        hψ_match.2.mono (Finset.coe_subset.mpr Finset.subset_union_right)⟩,
        fun i hi => hav₁ i (Finset.mem_union_right _ hi)⟩ le_rfl

/-- Subadditivity of `Module.finrank` over a finite `iSup` of submodules. -/
private theorem finrank_iSup_list_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : List CNFClause) (f : CNFClause → Submodule ℝ V) :
    Module.finrank ℝ (⨆ C ∈ L, f C : Submodule ℝ V) ≤
      (L.map fun C => Module.finrank ℝ (f C)).sum := by
  induction L with
  | nil => simp
  | cons C L ih =>
    have hsup : (⨆ D ∈ C :: L, f D) = f C ⊔ ⨆ D ∈ L, f D := by
      simp [iSup_or, iSup_sup_eq]
    rw [hsup, List.map_cons, List.sum_cons]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (f C) (⨆ D ∈ L, f D)
    omega

/-- Lemma 13 / Lemma 4.3: No resolution refutation of `FPHP(G) ++ A` can stay below pseudo-width
`r * ξ / 4` when `|A| * (1 - ξ / 4) ^ w₀ < 1`. -/
private theorem not_low_pseudoWidth_refutation {m n r Δ w₀ : ℕ} {ξ : ℝ} {G : Neighbourhoods m n}
    (hn : 0 < n) (hΔ : 0 < Δ) (hr : 2 ≤ r)
    (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 4)
    (hexp : IsBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hδ1 : 1 ≤ 4 * ξ * (Δ : ℝ))
    (hfloor_ge : ξ * (Δ : ℝ) / 2 ≤ (⌊(4 * ξ * (Δ : ℝ)) / 4⌋₊ : ℝ))
    {d : Fin m → ℕ} (hd_gt : ∀ i, 4 * ξ * (Δ : ℝ) < (d i : ℝ)) (hd : ∀ i, d i ≤ Δ)
    {A : CNF} (hAsh : ∀ C ∈ A, (superHeavy G d C).card = w₀)
    (hA_small : (A.length : ℝ) * (1 - ξ / 4) ^ w₀ < 1)
    {π' : List CNFClause} (href' : (functionalPigeonholeCNF m n G ++ A).IsResolutionRefutation π')
    (hlow : ∀ C ∈ π', ((heavy G d (4 * ξ * (Δ : ℝ)) C).card : ℝ) ≤ (r : ℝ) * ξ / 4) :
    False := by
  classical
  set δ : ℝ := 4 * ξ * (Δ : ℝ)
  set ν : ℝ := (1 - 3 * ξ) * (Δ : ℝ)
  have hν_pos : 0 < ν := mul_pos (by linarith) (Nat.cast_pos.mpr hΔ)
  have hν_lt : ν < (1 - 2 * ξ) * (Δ : ℝ) := by
    have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
    nlinarith
  let k : Fin m → ℕ := fun i => Δ - d i + ⌊δ / 4⌋₊
  have hfl_pos : 0 < ⌊δ / 4⌋₊ := by
    have : (0 : ℝ) < (⌊δ / 4⌋₊ : ℝ) := lt_of_lt_of_le (by positivity) hfloor_ge
    exact_mod_cast this
  have hk_pos : ∀ i, 0 < k i := fun i => by simp only [k]; omega
  -- For any `C ∈ π'`, `heavy C` has card ≤ `r` and `closure C` has card ≤ `r / 4`.
  have hhw_le_r : ∀ C ∈ π', (heavy G d δ C).card ≤ r := by
    intro C hC
    have h1 := hlow C hC
    have h2 : (r : ℝ) * ξ / 4 ≤ (r : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    exact_mod_cast h1.trans h2
  have hcl_le : ∀ C ∈ π', 4 * (graphClosure G r ν (heavy G d δ C)).card ≤ r := by
    intro C hC
    have h1 := card_graphClosure_le hexp hν_pos hν_lt (hhw_le_r C hC)
    have hsub : (1 - 2 * ξ) * (Δ : ℝ) - ν = ξ * (Δ : ℝ) := by simp [ν]; ring
    rw [hsub] at h1
    have h2 : ((heavy G d δ C).card : ℝ) * (Δ : ℝ) / (ξ * (Δ : ℝ)) =
        ((heavy G d δ C).card : ℝ) / ξ := by
      have hΔne : (Δ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hΔ).ne'
      field_simp
    rw [h2] at h1
    have h3 : ((graphClosure G r ν (heavy G d δ C)).card : ℝ) ≤ (r : ℝ) / 4 := by
      refine h1.trans ?_
      rw [div_le_iff₀ hξ0]
      linarith [hlow C hC]
    have h4 : (4 * (graphClosure G r ν (heavy G d δ C)).card : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast h4
  -- Filter `A` to those axioms that actually occur in `π'`, so their `heavy` size is ≤ `r`.
  let A_used := A.filter fun C => decide (C ∈ π')
  let spanAx : Submodule ℝ (TensorIdx k → ℝ) := ⨆ C ∈ A_used, clauseSpace G r ν d δ k C
  -- By induction along `π'`, every line has `clauseSpace ≤ spanAx`.
  have hmem_span : ∀ i (hi : i < π'.length), clauseSpace G r ν d δ k π'[i] ≤ spanAx := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hearlier : ∀ D ∈ π'.take i, clauseSpace G r ν d δ k D ≤ spanAx := by
        intro D hD
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hD
        rw [List.length_take] at hj
        rw [List.getElem_take]
        exact ih j (lt_of_lt_of_le hj (min_le_left _ _)) (by omega)
      have hC_mem : π'[i] ∈ π' := List.getElem_mem hi
      rcases href'.1 i hi with hax | ⟨x, C₀, hC₀, C₁, hC₁, _, _, heq⟩ | ⟨C₀, hC₀, hsub⟩
      · rcases List.mem_append.mp hax with hFPHP | hA_mem
        · rw [clauseSpace_axiom_eq_bot hexp.1 hν_pos hd_gt hd hδ1 hr k hFPHP]
          exact bot_le
        · exact le_iSup₂_of_le π'[i] (List.mem_filter.mpr ⟨hA_mem, decide_eq_true hC_mem⟩) le_rfl
      · have hC₀_mem : C₀ ∈ π' := List.mem_of_mem_take hC₀
        have hC₁_mem : C₁ ∈ π' := List.mem_of_mem_take hC₁
        have hstep := clauseSpace_step_le hξ0 hξ hΔ hd (fun _ => rfl)
          (hhw_le_r _ hC_mem) (hcl_le _ hC_mem) (hcl_le _ hC₀_mem) (hcl_le _ hC₁_mem)
          (fun S ψ hav => avoids_resolvent G (heq ▸ hav))
        exact hstep.trans (sup_le (hearlier C₀ hC₀) (hearlier C₁ hC₁))
      · have hC₀_mem : C₀ ∈ π' := List.mem_of_mem_take hC₀
        have hstep := clauseSpace_step_le hξ0 hξ hΔ hd (fun _ => rfl)
          (hhw_le_r _ hC_mem) (hcl_le _ hC_mem) (hcl_le _ hC₀_mem) (hcl_le _ hC₀_mem)
          (fun S ψ hav => Or.inl (avoids_of_subset G hsub hav))
        exact hstep.trans (sup_le (hearlier C₀ hC₀) (hearlier C₀ hC₀))
  -- The empty clause is in `π'` and has `clauseSpace [] = ⊤`.
  have hnil_mem : [] ∈ π' := List.mem_of_getLast? href'.2
  obtain ⟨i_last, hi_last, hnil_eq⟩ := List.getElem_of_mem hnil_mem
  have htop_le : (⊤ : Submodule ℝ (TensorIdx k → ℝ)) ≤ spanAx := by
    have hnil_top : clauseSpace G r ν d δ k [] = ⊤ := by
      have hhw_nil : heavy G d δ [] = ∅ := by
        ext i; simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]
        have hempty : clauseNeigh G [] i = ∅ := by
          ext j; simp [clauseNeigh, satByEdge]
        rw [pigeonDeg, hempty, Finset.card_empty, Nat.cast_zero]
        linarith [hd_gt i]
      have hcl_nil : graphClosure G r ν (heavy G d δ []) = ∅ := by
        rw [hhw_nil]
        exact graphClosure_empty hexp hν_pos hν_lt
      rw [eq_top_iff, clauseSpace]
      let φ₀ : Fin m → Fin n := fun _ => ⟨0, hn⟩
      refine le_iSup₂_of_le φ₀ ?_ ?_
      · rw [hcl_nil]
        exact ⟨⟨by simp, by simp⟩, by simp [Avoids]⟩
      · rw [hcl_nil, matchingSpace_empty]
    rw [← hnil_top, ← hnil_eq]
    exact hmem_span i_last hi_last
  -- Yet `finrank spanAx < finrank (TensorIdx k → ℝ)`.
  have hfin_pos : (0 : ℝ) < (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_pi]
    have : 0 < ∏ i : Fin m, Fintype.card (Fin (k i)) :=
      Finset.prod_pos fun i _ => by simp [hk_pos i]
    exact_mod_cast this
  have hfin_span_lt : (Module.finrank ℝ spanAx : ℝ) <
      (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ) := by
    have h1R : (Module.finrank ℝ spanAx : ℝ) ≤
        (A_used.map fun C => (Module.finrank ℝ (clauseSpace G r ν d δ k C) : ℝ)).sum := by
      have hcast : ((A_used.map fun C => Module.finrank ℝ (clauseSpace G r ν d δ k C)).sum : ℝ) =
          (A_used.map fun C => (Module.finrank ℝ (clauseSpace G r ν d δ k C) : ℝ)).sum := by
        simp [List.map_map, Function.comp_def]
      rw [← hcast]
      exact_mod_cast finrank_iSup_list_le A_used (clauseSpace G r ν d δ k)
    have h2 : (A_used.map fun C => (Module.finrank ℝ (clauseSpace G r ν d δ k C) : ℝ)).sum ≤
        (A_used.length : ℝ) * ((1 - ξ / 4) ^ w₀ * (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ)) := by
      have hsum_le : ∀ L : List CNFClause, (∀ C ∈ L, C ∈ A_used) →
          (L.map fun C => (Module.finrank ℝ (clauseSpace G r ν d δ k C) : ℝ)).sum ≤
            (L.length : ℝ) * ((1 - ξ / 4) ^ w₀ * (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ)) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons C L ih =>
          intro hL
          have hC := hL C (List.mem_cons_self ..)
          have hC_b := finrank_clauseSpace_axiom_le hn hexp.1 hν_pos (by positivity) hξ0 hξ
            (fun _ => rfl) hfloor_ge rfl hΔ (hAsh C (List.mem_filter.mp hC).1)
            (hhw_le_r C (of_decide_eq_true (List.mem_filter.mp hC).2))
          have hL' := ih (fun D hD => hL D (List.mem_cons_of_mem _ hD))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      exact hsum_le A_used (fun _ h => h)
    have hA_used_le : (A_used.length : ℝ) ≤ (A.length : ℝ) := by
      exact_mod_cast List.length_filter_le _ _
    have hnonneg : 0 ≤ (1 - ξ / 4) ^ w₀ * (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ) := by
      have : 0 ≤ 1 - ξ / 4 := by linarith
      positivity
    calc
      (Module.finrank ℝ spanAx : ℝ)
          ≤ (A.length : ℝ) * ((1 - ξ / 4) ^ w₀ * (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ)) :=
            (h1R.trans h2).trans (mul_le_mul_of_nonneg_right hA_used_le hnonneg)
      _ = ((A.length : ℝ) * (1 - ξ / 4) ^ w₀) * (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ) := by ring
      _ < 1 * (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ) := mul_lt_mul_of_pos_right hA_small hfin_pos
      _ = (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ) := one_mul _
  have hfin_ge : Module.finrank ℝ (TensorIdx k → ℝ) ≤ Module.finrank ℝ spanAx := by
    rw [← finrank_top ℝ (TensorIdx k → ℝ)]
    exact Submodule.finrank_mono htop_le
  have hfin_geR : (Module.finrank ℝ (TensorIdx k → ℝ) : ℝ) ≤ (Module.finrank ℝ spanAx : ℝ) := by
    exact_mod_cast hfin_ge
  linarith

/-- Theorem 14 / Theorem 4.4 (finite deterministic form): Every resolution refutation of `FPHP(G)`
on a sufficiently strong `(r, Δ, (1 - 2ξ)Δ)`-boundary expander has length at least
`exp((ξ / 4) * w₀)`. -/
private theorem boundaryExpander_refutation_length_ge {m n r Δ α t w₀ : ℕ} {ξ : ℝ}
    {G : Neighbourhoods m n}
    (hn : 0 < n) (hΔ : 0 < Δ) (hr : 2 ≤ r) (hα : 2 ≤ α) (ht : 1 ≤ t)
    (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 4)
    (hexp : IsBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hm_lt : (m : ℝ) < (α : ℝ) ^ (t + 2))
    (hδ1 : 1 ≤ 4 * ξ * (Δ : ℝ))
    (hδ_t : (4 * ξ * (Δ : ℝ)) * (t : ℝ) + 4 * ξ * (Δ : ℝ) ≤ (Δ : ℝ))
    (hfloor_ge : ξ * (Δ : ℝ) / 2 ≤ (⌊(4 * ξ * (Δ : ℝ)) / 4⌋₊ : ℝ))
    (hw₀_α : α ^ 2 ≤ w₀)
    (hw₀_r : (54 * α * w₀ : ℝ) ≤ (r : ℝ) * ξ / 4)
    {π : List CNFClause} (href : (functionalPigeonholeCNF m n G).IsResolutionRefutation π) :
    Real.exp ((ξ / 4) * (w₀ : ℝ)) ≤ (π.length : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hL_pos : 0 < π.length := by
    by_contra h0
    have hnil : π = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at href
    exact absurd href.2 (by simp)
  have hL_posR : (0 : ℝ) < (π.length : ℝ) := Nat.cast_pos.mpr hL_pos
  have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := by
    have : 4 ≤ w₀ := le_trans (by nlinarith) hw₀_α
    exact_mod_cast (by omega : 0 < w₀)
  have hw₀_log : Real.log (π.length : ℝ) < (w₀ : ℝ) := by
    have hlog_lt : Real.log (π.length : ℝ) < (ξ / 4) * (w₀ : ℝ) :=
      (Real.log_lt_iff_lt_exp hL_posR).mpr hlt
    have hξ4_lt : ξ / 4 < 1 := by linarith
    nlinarith
  obtain ⟨d, A, π', hd_spec, hAlen, hAsh, href', hπ'hw⟩ :=
    filter_refutation hexp.1 href hα ht hm_lt (by positivity) hδ_t hw₀_log hw₀_α
  have hA_small : (A.length : ℝ) * (1 - ξ / 4) ^ w₀ < 1 := by
    have h1 : (1 - ξ / 4) ≤ Real.exp (-(ξ / 4)) := by
      linarith [Real.add_one_le_exp (-(ξ / 4))]
    have h2 : (1 - ξ / 4) ^ w₀ ≤ Real.exp (-((ξ / 4) * (w₀ : ℝ))) := by
      calc
        (1 - ξ / 4) ^ w₀ ≤ (Real.exp (-(ξ / 4))) ^ w₀ :=
          pow_le_pow_left₀ (by linarith) h1 w₀
        _ = Real.exp (-((ξ / 4) * (w₀ : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    have hA_le : (A.length : ℝ) ≤ (π.length : ℝ) := by exact_mod_cast hAlen
    have hpow_pos : 0 < (1 - ξ / 4) ^ w₀ := pow_pos (by linarith) w₀
    calc
      (A.length : ℝ) * (1 - ξ / 4) ^ w₀
          ≤ (π.length : ℝ) * (1 - ξ / 4) ^ w₀ := mul_le_mul_of_nonneg_right hA_le hpow_pos.le
      _ < Real.exp ((ξ / 4) * (w₀ : ℝ)) * (1 - ξ / 4) ^ w₀ := mul_lt_mul_of_pos_right hlt hpow_pos
      _ ≤ Real.exp ((ξ / 4) * (w₀ : ℝ)) * Real.exp (-((ξ / 4) * (w₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact not_low_pseudoWidth_refutation hn hΔ hr hξ0 hξ hexp hδ1 hfloor_ge
    (fun i => (hd_spec i).1) (fun i => (hd_spec i).2) hAsh hA_small href'
    (fun C hC => (by exact_mod_cast hπ'hw C hC : ((heavy G d (4 * ξ * (Δ : ℝ)) C).card : ℝ) ≤
      (54 * α * w₀ : ℝ)).trans hw₀_r)

/-! ### Part 5: Asymptotic instantiation (Corollary 16 / Corollary 4.6) -/

/-- `longRefutationProbability` is at most `1`. -/
private theorem longRefutationProbability_le_one (m n d : ℕ) (L : ℝ) :
    longRefutationProbability m n d L ≤ 1 := by
  classical
  unfold longRefutationProbability
  by_cases h0 : (graphChoices m n d).card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((graphChoices m n d).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le _ _

/-- `longRefutationProbability` is antitone in the length threshold `L`. -/
private theorem longRefutationProbability_anti (m n d : ℕ) {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    longRefutationProbability m n d L₂ ≤ longRefutationProbability m n d L₁ := by
  classical
  unfold longRefutationProbability
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun G hG => by
    rw [Finset.mem_filter] at hG ⊢
    exact ⟨hG.1, fun π hπ => hL.trans (hG.2 π hπ)⟩

/-- For every `n ≥ 1`, `longRefutationProbability` is at least `1` minus the failure probability
of boundary expansion when every boundary expander has refutations of length at least `L`. -/
private theorem one_sub_bad_le_longRefutationProbability {m n d : ℕ} {L : ℝ} (hdn : d ≤ n)
    (P : Neighbourhoods m n → Prop) [DecidablePred P]
    (hgood : ∀ G ∈ graphChoices m n d, P G →
      ∀ π : List CNFClause, (functionalPigeonholeCNF m n G).IsResolutionRefutation π →
        L ≤ (π.length : ℝ)) :
    1 - (((graphChoices m n d).filter fun G => ¬ P G).card : ℝ) / ((graphChoices m n d).card : ℝ) ≤
      longRefutationProbability m n d L := by
  classical
  have hc_pos : 0 < (graphChoices m n d).card := by
    rw [graphChoices, Fintype.card_piFinset]
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Finset.prod_const]
    exact pow_pos (Nat.choose_pos hdn) m
  have hc_posR : (0 : ℝ) < ((graphChoices m n d).card : ℝ) := Nat.cast_pos.mpr hc_pos
  have hsum : ((graphChoices m n d).filter P).card +
      ((graphChoices m n d).filter fun G => ¬ P G).card = (graphChoices m n d).card :=
    Finset.card_filter_add_card_filter_not P
  have hsub : (graphChoices m n d).filter P ⊆
      (graphChoices m n d).filter fun G =>
        ∀ π : List CNFClause, (functionalPigeonholeCNF m n G).IsResolutionRefutation π →
          L ≤ (π.length : ℝ) := by
    intro G hG
    rw [Finset.mem_filter] at hG ⊢
    exact ⟨hG.1, hgood G hG.1 hG.2⟩
  have hcard_le : ((graphChoices m n d).filter P).card ≤
      ((graphChoices m n d).filter fun G =>
        ∀ π : List CNFClause, (functionalPigeonholeCNF m n G).IsResolutionRefutation π →
          L ≤ (π.length : ℝ)).card :=
    Finset.card_le_card hsub
  unfold longRefutationProbability
  rw [show (1 : ℝ) = ((graphChoices m n d).card : ℝ) / ((graphChoices m n d).card : ℝ) from
    (div_self hc_posR.ne').symm, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hc_posR.le
  have hsumR : (((graphChoices m n d).filter P).card : ℝ) +
      (((graphChoices m n d).filter fun G => ¬ P G).card : ℝ) =
      ((graphChoices m n d).card : ℝ) := by exact_mod_cast hsum
  have hcardR : (((graphChoices m n d).filter P).card : ℝ) ≤
      (((graphChoices m n d).filter fun G =>
        ∀ π : List CNFClause, (functionalPigeonholeCNF m n G).IsResolutionRefutation π →
          L ≤ (π.length : ℝ)).card : ℝ) := by exact_mod_cast hcard_le
  linarith only [hsumR, hcardR]

/-- For any fixed large `n` and `mn > n` satisfying the quantitative growth bounds, the
proportion of graphs of degree `⌈log₂ mn⌉` requiring refutations of length at least
`exp(n^(1 - 14 √(log mn) / log n))` is at least `1 - 1 / (mn - 1)`. -/
private theorem large_n_lower_bound {n mn : ℕ} (hn : 2 ≤ n) (hmn : n < mn)
    (hΔn : Nat.clog 2 mn ≤ n) (hs_big : 70000 ≤ Real.sqrt (Real.log (mn : ℝ)))
    (hsr : Real.sqrt (Real.log (mn : ℝ)) / Real.log (n : ℝ) ≤ 1 / 25) :
    1 - 1 / ((mn : ℝ) - 1) ≤
      longRefutationProbability mn n (Nat.clog 2 mn)
        (Real.exp (1 * (n : ℝ) ^ (1 - 14 * Real.sqrt (Real.log (mn : ℝ)) / Real.log (n : ℝ)))) := by
  classical
  set L_n : ℝ := Real.log (n : ℝ)
  set L_m : ℝ := Real.log (mn : ℝ)
  set s : ℝ := Real.sqrt L_m
  set Δ : ℕ := Nat.clog 2 mn
  have hmn2 : 2 ≤ mn := by omega
  have hn_pos : 0 < n := by omega
  have hln_pos : 0 < L_n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlm_pos : 0 < L_m := Real.log_pos (by exact_mod_cast (by omega : 1 < mn))
  have hs_pos : 0 < s := by linarith only [hs_big]
  have hs_sq : s ^ 2 = L_m := Real.sq_sqrt hlm_pos.le
  have h25s : 25 * s ≤ L_n := by
    have := (div_le_iff₀ hln_pos).mp hsr; linarith only [this]
  have hΔ_ge1 : 1 ≤ Δ := by
    by_contra h0
    have hΔ0 : Δ = 0 := by omega
    have hle1 : mn ≤ 2 ^ Δ := Nat.le_pow_clog (by omega : 1 < 2) mn
    rw [hΔ0] at hle1; simp at hle1; omega
  have hΔ_ge_Lm : L_m ≤ (Δ : ℝ) := by
    have h1 : (mn : ℝ) ≤ (2 : ℝ) ^ Δ := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) mn
    have h2 : L_m ≤ (Δ : ℝ) * Real.log 2 := by
      calc
        L_m ≤ Real.log ((2 : ℝ) ^ Δ) := Real.log_le_log (by positivity) h1
        _ = (Δ : ℝ) * Real.log 2 := Real.log_pow 2 Δ
    nlinarith only [h2, Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) Δ]
  have hΔ_le_3Lm : (Δ : ℝ) ≤ 3 * L_m := by
    have h1 : (2 : ℝ) ^ (Δ - 1) < (mn : ℝ) := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < mn)
    have h2 : ((Δ - 1 : ℕ) : ℝ) * Real.log 2 < L_m := by
      calc
        ((Δ - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Δ - 1)) :=
          (Real.log_pow 2 (Δ - 1)).symm
        _ < L_m := Real.log_lt_log (by positivity) h1
    rw [Nat.cast_sub hΔ_ge1, Nat.cast_one] at h2
    have hLm1 : 1 ≤ L_m := by nlinarith only [hs_big, hs_sq]
    have hΔ1 : (0 : ℝ) ≤ (Δ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge1
      linarith only [this]
    nlinarith only [h2, Real.log_two_gt_d9, hLm1, hΔ1]
  have hcube_s : s ^ 3 / 6 ≤ Real.exp s := by
    have h := Real.pow_div_factorial_le_exp s hs_pos.le 3
    norm_num [Nat.factorial] at h; exact h
  set α : ℕ := ⌊Real.exp (4 * s)⌋₊
  have hexp4_ge : (8 : ℝ) ≤ Real.exp (4 * s) := by
    have h1 := Real.add_one_le_exp (4 * s)
    linarith only [h1, hs_big]
  have hα_ge : 4 ≤ α := by
    have hfl := Nat.lt_floor_add_one (Real.exp (4 * s))
    have : (4 : ℝ) ≤ (α : ℝ) := by linarith only [hfl, hexp4_ge]
    exact_mod_cast this
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_le : (α : ℝ) ≤ Real.exp (4 * s) := Nat.floor_le (Real.exp_pos _).le
  have hα_ge_half : Real.exp (4 * s) / 2 ≤ (α : ℝ) := by
    have hfl := Nat.lt_floor_add_one (Real.exp (4 * s))
    linarith only [hfl, hexp4_ge]
  have hlogα_le : Real.log (α : ℝ) ≤ 4 * s := by
    rw [← Real.log_exp (4 * s)]
    exact Real.log_le_log hα_pos hα_le
  have hlogα_ge : 3 * s ≤ Real.log (α : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp s := by
      have := Real.add_one_le_exp s; linarith only [this, hs_big]
    have h3 : Real.exp (4 * s) = Real.exp (3 * s) * Real.exp s := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (3 * s) ≤ Real.exp (4 * s) / 2 := by
      rw [h3]; nlinarith only [h2, Real.exp_pos (3 * s)]
    rw [← Real.log_exp (3 * s)]
    exact Real.log_le_log (Real.exp_pos _) (h1.trans hα_ge_half)
  have hlogα_pos : 0 < Real.log (α : ℝ) := by linarith only [hlogα_ge, hs_big]
  set ξ : ℝ := Real.log (α : ℝ) / (4 * L_m)
  have hξ_ge : 3 / (4 * s) ≤ ξ := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hlogα_ge, hs_sq, hs_pos]
  have hξ_le : ξ ≤ 1 / s := by
    rw [div_le_div_iff₀ (by positivity) hs_pos]
    nlinarith only [hlogα_le, hs_sq, hs_pos]
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (by positivity) hξ_ge
  have hξ_quarter : ξ ≤ 1 / 4 := hξ_le.trans (by
    rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith only [hs_big])
  set χ : ℝ := Real.exp (8 * s)
  have hχ_gt1 : 1 < χ := Real.one_lt_exp_iff.mpr (by linarith only [hs_pos])
  have hlogχ : Real.log χ = 8 * s := Real.log_exp (8 * s)
  have hξχ6 : 6 ≤ ξ * Real.log χ := by
    rw [hlogχ]
    have heq : (3 / (4 * s)) * (8 * s) = 6 := by field_simp [hs_pos.ne']; ring
    have h1 : (3 / (4 * s)) * (8 * s) ≤ ξ * (8 * s) :=
      mul_le_mul_of_nonneg_right hξ_ge (by linarith only [hs_pos])
    linarith only [heq, h1]
  have hξχ : 2 ≤ ξ * Real.log χ := by linarith only [hξχ6]
  have hξΔχ : 4 * L_m ≤ ξ * (Δ : ℝ) * Real.log χ := by
    have h1 : 6 * L_m ≤ (ξ * Real.log χ) * (Δ : ℝ) :=
      mul_le_mul hξχ6 hΔ_ge_Lm hlm_pos.le (by linarith only [hξχ6])
    linarith only [h1, hlm_pos]
  set r : ℕ := ⌊(n : ℝ) / ((Δ : ℝ) * χ)⌋₊
  have hr_le : (r : ℝ) ≤ (n : ℝ) / ((Δ : ℝ) * χ) := Nat.floor_le (by positivity)
  have hΔχ_le : (Δ : ℝ) * χ ≤ Real.exp (9 * s) := by
    have h3Lm : 3 * L_m ≤ Real.exp s := by
      have hsq_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
      have h1 : 18 * s ^ 2 ≤ s ^ 3 := by
        calc
          18 * s ^ 2 ≤ s * s ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [hs_big]) hsq_nonneg
          _ = s ^ 3 := by ring
      linarith only [hcube_s, h1, hs_sq]
    calc
      (Δ : ℝ) * χ ≤ (3 * L_m) * Real.exp (8 * s) :=
        mul_le_mul_of_nonneg_right hΔ_le_3Lm (Real.exp_pos _).le
      _ ≤ Real.exp s * Real.exp (8 * s) :=
        mul_le_mul_of_nonneg_right h3Lm (Real.exp_pos _).le
      _ = Real.exp (9 * s) := by rw [← Real.exp_add]; congr 1; ring
  have hn_div_ge : Real.exp (L_n - 9 * s) ≤ (n : ℝ) / ((Δ : ℝ) * χ) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      Real.exp (L_n - 9 * s) * ((Δ : ℝ) * χ)
          ≤ Real.exp (L_n - 9 * s) * Real.exp (9 * s) :=
            mul_le_mul_of_nonneg_left hΔχ_le (Real.exp_pos _).le
      _ = Real.exp L_n := by rw [← Real.exp_add]; congr 1; ring
      _ = (n : ℝ) := Real.exp_log (Nat.cast_pos.mpr hn_pos)
  have hexp_r_ge : (4 : ℝ) ≤ Real.exp (L_n - 9 * s) := by
    have h1 := Real.add_one_le_exp (L_n - 9 * s)
    linarith only [h1, h25s, hs_big]
  have hr_ge_half : Real.exp (L_n - 9 * s) / 2 ≤ (r : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((n : ℝ) / ((Δ : ℝ) * χ))
    linarith only [hfl, hn_div_ge, hexp_r_ge]
  have hr_ge2 : 2 ≤ r := by
    have : (2 : ℝ) ≤ (r : ℝ) := by linarith only [hr_ge_half, hexp_r_ge]
    exact_mod_cast this
  set q_t : ℕ := ⌊L_m / Real.log (α : ℝ)⌋₊
  set t : ℕ := q_t - 1
  have hqt_ge2 : 2 ≤ q_t := by
    have h1 : (2 : ℝ) ≤ L_m / Real.log (α : ℝ) := by
      rw [le_div_iff₀ hlogα_pos]
      nlinarith only [hlogα_le, hs_sq, hs_big]
    exact Nat.le_floor h1
  have ht_ge1 : 1 ≤ t := by omega
  have ht_add1 : t + 1 = q_t := by omega
  have hm_lt_α : (mn : ℝ) < (α : ℝ) ^ (t + 2) := by
    have hlt : L_m / Real.log (α : ℝ) < (q_t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : L_m < ((t + 2 : ℕ) : ℝ) * Real.log (α : ℝ) := by
      have hqcast : ((t + 2 : ℕ) : ℝ) = (q_t : ℝ) + 1 := by
        rw [show t + 2 = q_t + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [hqcast]
      exact (div_lt_iff₀ hlogα_pos).mp hlt
    calc
      (mn : ℝ) = Real.exp L_m := (Real.exp_log (by positivity)).symm
      _ < Real.exp (((t + 2 : ℕ) : ℝ) * Real.log (α : ℝ)) := Real.exp_strictMono hmul
      _ = (α : ℝ) ^ (t + 2) := by rw [Real.exp_nat_mul, Real.exp_log hα_pos]
  have hξΔ_ge : (3 / 4 : ℝ) * s ≤ ξ * (Δ : ℝ) := by
    have h1 : (3 / (4 * s)) * L_m = (3 / 4 : ℝ) * s := by
      rw [← hs_sq]; field_simp [hs_pos.ne']
    have h2 : (3 / (4 * s)) * L_m ≤ ξ * (Δ : ℝ) :=
      mul_le_mul hξ_ge hΔ_ge_Lm hlm_pos.le hξ_pos.le
    linarith only [h1, h2]
  have hδ1 : 1 ≤ 4 * ξ * (Δ : ℝ) := by linarith only [hξΔ_ge, hs_big]
  have hδ_t : (4 * ξ * (Δ : ℝ)) * (t : ℝ) + 4 * ξ * (Δ : ℝ) ≤ (Δ : ℝ) := by
    have hqle : (q_t : ℝ) ≤ L_m / Real.log (α : ℝ) := Nat.floor_le (by positivity)
    have h1 : 4 * ξ * ((t : ℝ) + 1) ≤ 1 := by
      have ht1 : (t : ℝ) + 1 = (q_t : ℝ) := by exact_mod_cast ht_add1
      rw [ht1]
      have h2 : 4 * ξ = Real.log (α : ℝ) / L_m := by
        simp only [ξ]; field_simp [hlm_pos.ne']
      rw [h2]
      calc
        (Real.log (α : ℝ) / L_m) * (q_t : ℝ)
            ≤ (Real.log (α : ℝ) / L_m) * (L_m / Real.log (α : ℝ)) :=
              mul_le_mul_of_nonneg_left hqle (by positivity)
        _ = 1 := by field_simp [hlm_pos.ne', hlogα_pos.ne']
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) Δ)
    linarith only [h2]
  have hfloor_ge : ξ * (Δ : ℝ) / 2 ≤ (⌊(4 * ξ * (Δ : ℝ)) / 4⌋₊ : ℝ) := by
    have hsimp : (4 * ξ * (Δ : ℝ)) / 4 = ξ * (Δ : ℝ) := by ring
    rw [hsimp]
    have hfl := Nat.lt_floor_add_one (ξ * (Δ : ℝ))
    linarith only [hfl, hξΔ_ge, hs_big]
  set w₀ : ℕ := ⌊(r : ℝ) * ξ / (400 * (α : ℝ))⌋₊
  have hw₀_le : (w₀ : ℝ) ≤ (r : ℝ) * ξ / (400 * (α : ℝ)) := Nat.floor_le (by positivity)
  have hw₀_r : (54 * α * w₀ : ℝ) ≤ (r : ℝ) * ξ / 4 := by
    have h1 : (α : ℝ) * (w₀ : ℝ) ≤ (r : ℝ) * ξ / 400 := by
      calc
        (α : ℝ) * (w₀ : ℝ) ≤ (α : ℝ) * ((r : ℝ) * ξ / (400 * (α : ℝ))) :=
          mul_le_mul_of_nonneg_left hw₀_le hα_pos.le
        _ = (r : ℝ) * ξ / 400 := by field_simp [hα_pos.ne']
    have hrξ0 : 0 ≤ (r : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg r) hξ_pos.le
    linarith only [h1, hrξ0]
  have hw₀_raw_ge : (3 / (3200 * s)) * Real.exp (L_n - 13 * s) ≤
      (r : ℝ) * ξ / (400 * (α : ℝ)) := by
    have hnum : (Real.exp (L_n - 9 * s) / 2) * (3 / (4 * s)) ≤ (r : ℝ) * ξ :=
      mul_le_mul hr_ge_half hξ_ge (by positivity) (by positivity)
    have hden : 400 * (α : ℝ) ≤ 400 * Real.exp (4 * s) :=
      mul_le_mul_of_nonneg_left hα_le (by norm_num)
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    have heq : (Real.exp (L_n - 9 * s) / 2 * (3 / (4 * s))) / (400 * Real.exp (4 * s)) =
        (3 / (3200 * s)) * Real.exp (L_n - 13 * s) := by
      have hsub : Real.exp (L_n - 9 * s) / Real.exp (4 * s) = Real.exp (L_n - 13 * s) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [← hsub]; ring
    linarith only [hdiv, heq]
  have hexp_s_poly : 102400 * s ^ 2 / 9 ≤ Real.exp s := by
    have hsq_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
    have h1 : (6 * 102400 / 9 : ℝ) * s ^ 2 ≤ s ^ 3 := by
      calc
        (6 * 102400 / 9 : ℝ) * s ^ 2 ≤ s * s ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hs_big]) hsq_nonneg
        _ = s ^ 3 := by ring
    linarith only [hcube_s, h1]
  have hexp_s_lin : 6400 * s / 3 ≤ Real.exp s := by
    have h1 : 6400 * s / 3 ≤ 102400 * s ^ 2 / 9 := by
      have : (0 : ℝ) ≤ s := hs_pos.le
      nlinarith only [hs_big, this]
    linarith only [h1, hexp_s_poly]
  have hw₀_ge_αsq : α ^ 2 ≤ w₀ := by
    have hα2 : (α : ℝ) ^ 2 + 1 ≤ 2 * Real.exp (8 * s) := by
      have hsq : (α : ℝ) ^ 2 ≤ Real.exp (8 * s) := by
        calc
          (α : ℝ) ^ 2 ≤ (Real.exp (4 * s)) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_le 2
          _ = Real.exp (8 * s) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have he1 : (1 : ℝ) ≤ Real.exp (8 * s) := Real.one_le_exp (by linarith only [hs_pos])
      linarith only [hsq, he1]
    have hshift : Real.exp (8 * s) * Real.exp s ≤ Real.exp (L_n - 13 * s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [h25s, hs_pos])
    have hstep2 : Real.exp (8 * s) * (6400 * s / 3) ≤ Real.exp (L_n - 13 * s) :=
      (mul_le_mul_of_nonneg_left hexp_s_lin (Real.exp_pos _).le).trans hshift
    have hstep : (2 * Real.exp (8 * s)) * (3200 * s) ≤ 3 * Real.exp (L_n - 13 * s) := by
      linarith only [hstep2]
    have hmul : 2 * Real.exp (8 * s) ≤ (3 / (3200 * s)) * Real.exp (L_n - 13 * s) := by
      have h1 : 2 * Real.exp (8 * s) ≤ 3 * Real.exp (L_n - 13 * s) / (3200 * s) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 3200 * s)).mpr hstep
      have heq : 3 / (3200 * s) * Real.exp (L_n - 13 * s) =
          3 * Real.exp (L_n - 13 * s) / (3200 * s) := by ring
      linarith only [h1, heq]
    have hfl := Nat.lt_floor_add_one ((r : ℝ) * ξ / (400 * (α : ℝ)))
    have hcast : ((α ^ 2 : ℕ) : ℝ) ≤ (w₀ : ℝ) := by
      push_cast; linarith only [hα2, hmul, hw₀_raw_ge, hfl]
    exact_mod_cast hcast
  have hw₀_ge_half : (3 / (6400 * s)) * Real.exp (L_n - 13 * s) ≤ (w₀ : ℝ) := by
    have hle_exp : Real.exp s ≤ Real.exp (L_n - 13 * s) :=
      Real.exp_le_exp.mpr (by linarith only [h25s, hs_pos])
    have hstep : 2 * (3200 * s) ≤ 3 * Real.exp (L_n - 13 * s) := by
      linarith only [hexp_s_lin, hle_exp]
    have h1 : 2 ≤ 3 * Real.exp (L_n - 13 * s) / (3200 * s) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 3200 * s)).mpr hstep
    have heq : 3 / (3200 * s) * Real.exp (L_n - 13 * s) =
        3 * Real.exp (L_n - 13 * s) / (3200 * s) := by ring
    have hfl := Nat.lt_floor_add_one ((r : ℝ) * ξ / (400 * (α : ℝ)))
    have hhalf : 3 / (6400 * s) * Real.exp (L_n - 13 * s) =
        (3 / (3200 * s) * Real.exp (L_n - 13 * s)) / 2 := by ring
    linarith only [h1, heq, hw₀_raw_ge, hfl, hhalf]
  have hlen_bound : (1 * (n : ℝ) ^ (1 - 14 * s / L_n)) ≤ (ξ / 4) * (w₀ : ℝ) := by
    have hrpow_eq : (n : ℝ) ^ (1 - 14 * s / L_n) = Real.exp (L_n - 14 * s) := by
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn_pos)]
      congr 1
      change L_n * (1 - 14 * s / L_n) = L_n - 14 * s
      field_simp [hln_pos.ne']
    rw [one_mul, hrpow_eq]
    have hprod : (3 / (16 * s)) * ((3 / (6400 * s)) * Real.exp (L_n - 13 * s)) ≤
        (ξ / 4) * (w₀ : ℝ) := by
      refine mul_le_mul ?_ hw₀_ge_half (by positivity) (by positivity)
      have heq : 3 / (16 * s) = (3 / (4 * s)) / 4 := by ring
      linarith only [hξ_ge, heq]
    have hsub : Real.exp (L_n - 13 * s) = Real.exp (L_n - 14 * s) * Real.exp s := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : 1 ≤ (9 / (102400 * s ^ 2)) * Real.exp s := by
      have hmul := mul_le_mul_of_nonneg_left hexp_s_poly
        (by positivity : 0 ≤ 9 / (102400 * s ^ 2))
      have heq : (9 / (102400 * s ^ 2)) * (102400 * s ^ 2 / 9) = 1 := by
        field_simp [hs_pos.ne']
      linarith only [hmul, heq]
    have hstep : Real.exp (L_n - 14 * s) ≤
        (9 / (102400 * s ^ 2)) * Real.exp (L_n - 13 * s) := by
      rw [hsub]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (L_n - 14 * s)).le
      linarith only [h2]
    have heq_coeff : (3 / (16 * s)) * ((3 / (6400 * s)) * Real.exp (L_n - 13 * s)) =
        (9 / (102400 * s ^ 2)) * Real.exp (L_n - 13 * s) := by ring
    linarith only [hprod, hstep, heq_coeff]
  have hbad := card_not_boundaryExpander_div_le (m := mn) (n := n) (Δ := Δ) (r := r)
    (ξ := ξ) (χ := χ) hmn2 hΔ_ge1 hΔn hξ_pos (by linarith only [hξ_quarter]) hχ_gt1 hr_le hξχ hξΔχ
  have hgood : ∀ G ∈ graphChoices mn n Δ,
      IsBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)) →
      ∀ π : List CNFClause, (functionalPigeonholeCNF mn n G).IsResolutionRefutation π →
        Real.exp (1 * (n : ℝ) ^ (1 - 14 * s / L_n)) ≤ (π.length : ℝ) := by
    intro G _ hexp π hπ
    exact (Real.exp_le_exp.mpr hlen_bound).trans
      (boundaryExpander_refutation_length_ge hn_pos (by omega) hr_ge2 (by omega) ht_ge1
        hξ_pos hξ_quarter hexp hm_lt_α hδ1 hδ_t hfloor_ge hw₀_ge_αsq hw₀_r hπ)
  have hprob := one_sub_bad_le_longRefutationProbability hΔn
    (fun G => IsBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))) hgood
  linarith only [hbad, hprob]

end MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

@[expose] public section

namespace MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

open Cslib.Logic.LegacyPL Filter Finset
open scoped Asymptotics

/-- For every integer sequence `m(n) > n` with `log m(n) = o((log n)^2)`, independently
sample at each pigeon a uniform subset of exactly `⌈log₂ m(n)⌉` distinct holes; this degree is
at most `n` for all large `n`, and `longRefutationProbability` assigns zero to the finitely many
remaining `n`.

Asymptotically almost surely, the minimum general resolution-refutation length of the
functional pigeonhole CNF is at least `exp(Ω(n^(1-o(1))))`: there are a constant `c > 0` and a
nonnegative sequence `ε(n) → 0` for which the probability that every refutation has at least
`exp(c * n^(1-ε(n)))` clause lines tends to one. In particular, for every fixed real `η > 0`,
the probability that every refutation has at least `exp(n^(1-η))` clause lines tends to one.
Probability concerns the graph, and length counts all clause lines.

Source: [S. F. de Rezende, J. Nordström, K. Risse, and D. Sokolov,
*Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching
Formulas over Sparse Graphs* (CCC 2020, Corollary 16, §4.1, p. 28:14; clauses (1a)–(1c),
p. 28:2; §2 for sampling and length)][derezende2020weakphp]. -/
public theorem randomFunctionalPigeonholeResolutionLength
    (m : ℕ → ℕ) (hm : ∀ n, n < m n)
    (hgrowth : (fun n : ℕ => Real.log (m n : ℝ)) =o[atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 2)) :
    (∀ᶠ n in atTop, Nat.clog 2 (m n) ≤ n) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ => longRefutationProbability (m n) n (Nat.clog 2 (m n))
        (Real.exp (c * (n : ℝ) ^ (1 - ε n)))) atTop (nhds 1)) ∧
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n : ℕ => longRefutationProbability (m n) n (Nat.clog 2 (m n))
        (Real.exp ((n : ℝ) ^ (1 - η)))) atTop (nhds 1) := by
  classical
  have hlogn_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogm_ge : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ Real.log (m n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast (hm n).le)
  have hlogm_top : Tendsto (fun n : ℕ => Real.log (m n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hlogm_ge hlogn_top
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (Real.log (m n : ℝ))) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [hlogm_top.eventually_ge_atTop ((max B 0) ^ 2)] with n hn
    calc
      B ≤ max B 0 := le_max_left _ _
      _ = Real.sqrt ((max B 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
      _ ≤ Real.sqrt (Real.log (m n : ℝ)) := Real.sqrt_le_sqrt hn
  have hratio_zero :
      Tendsto (fun n : ℕ => Real.log (m n : ℝ) / (Real.log (n : ℝ)) ^ 2) atTop (nhds 0) :=
    hgrowth.tendsto_div_nhds_zero
  have hsqrt_ratio_zero :
      Tendsto (fun n : ℕ => Real.sqrt (Real.log (m n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hcomp : Tendsto
        (fun n : ℕ => Real.sqrt (Real.log (m n : ℝ) / (Real.log (n : ℝ)) ^ 2)) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hratio_zero
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlm_nonneg : 0 ≤ Real.log (m n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hm n; omega : 1 ≤ m n))
    rw [Real.sqrt_div hlm_nonneg, Real.sqrt_sq hln_pos.le]
  have hclog_le : ∀ᶠ n in atTop, Nat.clog 2 (m n) ≤ n := by
    have hratio_le : ∀ᶠ n : ℕ in atTop,
        Real.log (m n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ 1 :=
      hratio_zero.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 2, hlogn_top.eventually_ge_atTop 12, hratio_le] with
        n hn hln12 hrat
    have hln_pos : 0 < Real.log (n : ℝ) := by linarith only [hln12]
    have hlm_le : Real.log (m n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      have := (div_le_iff₀ (sq_pos_of_pos hln_pos)).mp hrat
      linarith only [this]
    have hcube : (Real.log (n : ℝ)) ^ 3 / 6 ≤ (n : ℝ) := by
      have h := Real.pow_div_factorial_le_exp (Real.log (n : ℝ)) hln_pos.le 3
      norm_num [Nat.factorial] at h
      rwa [Real.exp_log (Nat.cast_pos.mpr (by omega))] at h
    have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / 2 := by
      have hsq_nonneg : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
      have h12 : 12 * (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
        calc
          12 * (Real.log (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hln12 hsq_nonneg
          _ = (Real.log (n : ℝ)) ^ 3 := by ring
      linarith only [hcube, h12]
    have hlm_le_nlog2 : Real.log (m n : ℝ) ≤ (n : ℝ) * Real.log 2 := by
      nlinarith only [hlm_le, h1, Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) n]
    have hm_le_pow : m n ≤ 2 ^ n := by
      have hpow : (m n : ℝ) ≤ (2 : ℝ) ^ n := by
        calc
          (m n : ℝ) = Real.exp (Real.log (m n : ℝ)) :=
            (Real.exp_log (Nat.cast_pos.mpr (by have := hm n; omega))).symm
          _ ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlm_le_nlog2
          _ = (2 : ℝ) ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      exact_mod_cast hpow
    exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hm_le_pow
  let ε : ℕ → ℝ := fun n =>
    if n ≤ 1 then 0 else 14 * Real.sqrt (Real.log (m n : ℝ)) / Real.log (n : ℝ)
  have hε_nonneg : ∀ n, 0 ≤ ε n := by
    intro n; simp only [ε]
    split_ifs with h
    · exact le_rfl
    · have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
  have hε_zero : Tendsto ε atTop (nhds 0) := by
    have h14 : Tendsto
        (fun n : ℕ => 14 * Real.sqrt (Real.log (m n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) := by
      have := hsqrt_ratio_zero.const_mul 14
      simpa [mul_div_assoc] using this
    refine h14.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnot : ¬ n ≤ 1 := by omega
    simp [ε, hnot]
  have hmain_tendsto :
      Tendsto (fun n : ℕ => longRefutationProbability (m n) n (Nat.clog 2 (m n))
        (Real.exp (1 * (n : ℝ) ^ (1 - ε n)))) atTop (nhds 1) := by
    have hlow_ev : ∀ᶠ n : ℕ in atTop,
        1 - 1 / ((m n : ℝ) - 1) ≤
          longRefutationProbability (m n) n (Nat.clog 2 (m n))
            (Real.exp (1 * (n : ℝ) ^ (1 - ε n))) := by
      have hsr_small : ∀ᶠ n : ℕ in atTop,
          Real.sqrt (Real.log (m n : ℝ)) / Real.log (n : ℝ) ≤ 1 / 25 :=
        hsqrt_ratio_zero.eventually (ge_mem_nhds (by norm_num))
      filter_upwards [eventually_ge_atTop 2, hclog_le, hsqrt_top.eventually_ge_atTop 70000,
          hsr_small] with n hn hΔn hs_big hsr
      have hnot : ¬ n ≤ 1 := by omega
      simpa only [ε, hnot, ↓reduceIte] using large_n_lower_bound hn (hm n) hΔn hs_big hsr
    have hlow_tendsto : Tendsto (fun n : ℕ => 1 - 1 / ((m n : ℝ) - 1)) atTop (nhds 1) := by
      have hm_top : Tendsto (fun n : ℕ => (m n : ℝ) - 1) atTop atTop := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        refine tendsto_atTop_mono (fun n => ?_) h1
        have : (n : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (hm n).le
        linarith only [this]
      have hinv : Tendsto (fun n : ℕ => 1 / ((m n : ℝ) - 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hm_top
      simpa using tendsto_const_nhds.sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds
      hlow_ev (Eventually.of_forall fun n => longRefutationProbability_le_one _ _ _ _)
  refine ⟨hclog_le, ⟨1, one_pos, ε, hε_nonneg, hε_zero, hmain_tendsto⟩, ?_⟩
  intro η hη
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      longRefutationProbability (m n) n (Nat.clog 2 (m n))
        (Real.exp (1 * (n : ℝ) ^ (1 - ε n))) ≤
      longRefutationProbability (m n) n (Nat.clog 2 (m n))
        (Real.exp ((n : ℝ) ^ (1 - η))) := by
    have hε_lt : ∀ᶠ n : ℕ in atTop, ε n ≤ η :=
      hε_zero.eventually (ge_mem_nhds hη)
    filter_upwards [eventually_ge_atTop 1, hε_lt] with n hn hεη
    refine longRefutationProbability_anti _ _ _ (Real.exp_le_exp.mpr ?_)
    rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith only [hεη])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain_tendsto tendsto_const_nhds
    hle_ev (Eventually.of_forall fun n => longRefutationProbability_le_one _ _ _ _)

end MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

end
