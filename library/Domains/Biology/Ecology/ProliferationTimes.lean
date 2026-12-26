/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.ProliferationProcess
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Times of Bernoulli proliferation at the critical parameter for a large fitness

Let `p_c(r)` be, for every large mutant fitness `r`, any parameter in `(0, 1]` at which the mean
fixation probability of Bernoulli proliferation equals that of the Moran process. Then `p_c(r)`
tends to `1` as `r → ∞`, and the ratios of the mean absorption and fixation times of the Moran
process and of Bernoulli proliferation with parameter `p_c(r)` have explicit limits on complete
graphs, cycles and stars.

## Main results

* `tendsto_critical_atTop`: on a connected graph with at least two vertices, every such `p_c(r)`
  tends to `1` as `r → ∞`.
* `tendsto_ratio_complete`, `tendsto_ratio_cycle`, `tendsto_ratio_star`: for every such `p_c(r)`,
  the limits as `r → ∞` of the ratios of the mean absorption times and of the mean fixation times
  of the Moran process and of Bernoulli proliferation with parameter `p_c(r)`, on complete graphs
  with `N ≥ 2` vertices, and on cycles and stars with `N ≥ 3` vertices.

## Implementation notes

`tendsto_critical_atTop` compares single mutants: under Bernoulli proliferation with `p < 1` a
mutant at `v` fixes with probability at most `r p / (r p + κ_v)`, where `κ_v` is the total weight
with which the residents replace it, while under the Moran process it fixes with probability at
least `r (1 - (c / r) ^ 2) / (r + κ_v)`, by comparing the Moran process from two mutants with a
birth-death chain of backward bias `c / r`. The ratio limits reduce, through
`tendsto_ratio_atTop`, to the absorption times of the chains in which only mutants reproduce. These
are computed from the number of mutants on complete graphs, on the sets with two edges leaving them
on cycles, and from the type of the centre and the number of mutant leaves on stars.

## References

* F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
  evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, arXiv:2601.09737v1.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix

namespace Domains.Biology.Ecology.ProliferationTimes

open Domains.Biology.Ecology.ProliferationProcess
open Domains.Biology.Ecology.DeathBirthMoran (fitness fitness_pos)
open Domains.Biology.Ecology.BirthDeathMoran (dispersal dispersal_nonneg sum_dispersal
  dispersal_pos_of_adj dispersal_of_adj dispersal_eq_zero)
open Domains.Biology.Ecology.BdDbMoran (fixationProbFrom)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The Moran process from two mutants -/

section MoranBound

-- The Moran process grows from a set of mutants at least as fast as a birth-death chain of
-- backward bias `c / r`, when the degrees of adjacent vertices have ratio at most `c`.
private theorem one_sub_pow_le_fixationProbFrom_moran (hG : G.Connected)
    (hdeg0 : ∀ v, G.degree v ≠ 0)
    {c r : ℝ} (hc : 0 < c) (hcr : c < r)
    (hdeg : ∀ u w, G.Adj u w → (G.degree w : ℝ) ≤ c * G.degree u) {S : Finset V} (hS : S ≠ ∅) :
    1 - (c / r) ^ #S ≤ fixationProbFrom
      (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)) S := by
  obtain ⟨u₀, -⟩ := nonempty_iff_ne_empty.mpr hS
  have : Nonempty V := ⟨u₀⟩
  have hr : 0 < r := lt_trans hc hcr
  set γ := c / r with hγ
  have hγ0 : 0 < γ := div_pos hc hr
  have hγ1 : γ < 1 := (div_lt_one hr).mpr hcr
  set N := Fintype.card V with hN
  have hden : 0 < 1 - γ ^ N := by
    have : γ ^ N < 1 := pow_lt_one₀ hγ0.le hγ1 Fintype.card_ne_zero
    linarith
  have hden1 : 1 - γ ^ N ≤ 1 := by
    have : 0 ≤ γ ^ N := pow_nonneg hγ0.le N
    linarith
  set g : ℕ → ℝ := fun k => (1 - γ ^ k) / (1 - γ ^ N) with hg
  set P := Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)
    with hP
  have hgood : IsGood P := by
    rw [hP, ← transitionMatrix_moranKernel hdeg0]
    exact transitionMatrix_isGood hG (moranKernel_isKernel hdeg0) hr
  have h1 : 1 - γ ^ #S ≤ g #S := by
    simp only [hg]
    rw [le_div_iff₀ hden]
    have : 0 ≤ 1 - γ ^ #S := by
      have : γ ^ #S ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
      linarith
    nlinarith
  refine le_trans h1 (le_fixationProbFrom_of_subharmonic hgood (u := fun T => g #T)
    (by simp [hg]) (by simp [hg, ← hN, div_self hden.ne']) (fun T hT0 hTU => ?_) S)
  -- the one-step change of `g |T|` is a sum over the edges across the cut
  set k := #T with hk
  have hk1 : 1 ≤ k := card_pos.mpr (nonempty_iff_ne_empty.mpr hT0)
  have hkN : k < N := by
    have := (card_lt_iff_ne_univ T).mpr hTU
    rwa [← hN] at this
  have hF := Domains.Biology.Ecology.BirthDeathMoran.sum_fitness_pos
    (a := fun _ => r) (b := fun _ => 1) (fun _ => hr) (fun _ => one_pos) T
  have hsel := Domains.Biology.Ecology.BirthDeathMoran.sum_selection_mul_dispersal (G := G)
    (a := fun _ => r) (b := fun _ => 1) (fun _ => hr) (fun _ => one_pos) T
  have hcut := Domains.Biology.Ecology.BirthDeathMoran.sum_mul_sub_eq_sum_cut G (fun _ => r)
    (fun _ => 1) T (fun U => g #U)
  rw [hP, Domains.Biology.Ecology.BirthDeathMoran.sum_transitionMatrix_mul]
  set fit := Domains.Biology.Ecology.BirthDeathMoran.fitness (fun _ => r) (fun _ => 1) T
  -- the increments of `g`
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hΔ : g (k + 1) - g k = γ * (g k - g (k - 1)) := by
    simp only [hg, hj, Nat.add_sub_cancel]
    field_simp
    ring
  have hΔ0 : 0 ≤ g k - g (k - 1) := by
    simp only [hg, hj, Nat.add_sub_cancel]
    rw [← sub_div]
    apply div_nonneg _ hden.le
    simp only [pow_succ]
    nlinarith [pow_nonneg hγ0.le j]
  -- each edge across the cut contributes a nonnegative amount
  have hterm : ∀ x ∈ T, ∀ y ∈ univ \ T, 0 ≤ r * dispersal G x y * (g #(insert y T) - g #T) +
      1 * dispersal G y x * (g #(T.erase x) - g #T) := by
    intro x hx y hy
    have hyT : y ∉ T := (mem_sdiff.mp hy).2
    have hxy : x ≠ y := fun h => hyT (h ▸ hx)
    rw [card_insert_of_notMem hyT, card_erase_of_mem hx, ← hk, hΔ]
    have hdisp : dispersal G y x ≤ c * dispersal G x y := by
      by_cases hadj : G.Adj x y
      · rw [dispersal_of_adj (G := G) hadj, dispersal_of_adj (G := G) hadj.symm]
        have hdx : (0 : ℝ) < G.degree x := by exact_mod_cast Nat.pos_of_ne_zero (hdeg0 x)
        have hdy : (0 : ℝ) < G.degree y := by exact_mod_cast Nat.pos_of_ne_zero (hdeg0 y)
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hdy hdx, one_mul]
        exact hdeg y x hadj.symm
      · rw [dispersal_eq_zero (G := G) (Ne.symm hxy) (fun h => hadj h.symm),
          dispersal_eq_zero (G := G) hxy hadj, mul_zero]
    have hrγ : r * γ = c := by rw [hγ]; field_simp
    have : r * dispersal G x y * (γ * (g k - g (k - 1))) + 1 * dispersal G y x *
        (g (k - 1) - g k) = (g k - g (k - 1)) * (c * dispersal G x y - dispersal G y x) := by
      rw [← hrγ]
      ring
    rw [this]
    exact mul_nonneg hΔ0 (by linarith)
  have hcut0 := sum_nonneg fun x hx => sum_nonneg fun y hy => hterm x hx y hy
  rw [← hcut] at hcut0
  -- conclude
  have hsplit : ∑ u, ∑ v, fit u / (∑ w, fit w) * dispersal G u v *
      g #(Domains.Biology.Ecology.DeathBirthMoran.replace T u v) =
      g #T + (∑ u, ∑ v, fit u * dispersal G u v *
        (g #(Domains.Biology.Ecology.DeathBirthMoran.replace T u v) - g #T)) / ∑ w, fit w := by
    have e1 : ∑ u, ∑ v, fit u / (∑ w, fit w) * dispersal G u v *
        g #(Domains.Biology.Ecology.DeathBirthMoran.replace T u v) =
        ∑ u, ∑ v, fit u / (∑ w, fit w) * dispersal G u v * g #T +
          ∑ u, ∑ v, fit u / (∑ w, fit w) * dispersal G u v *
            (g #(Domains.Biology.Ecology.DeathBirthMoran.replace T u v) - g #T) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [e1]
    simp only [← sum_mul]
    rw [show ∑ u, ∑ v, fit u / (∑ w, fit w) * dispersal G u v = 1 from hsel, one_mul,
      sum_div]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun v _ => by ring
  rw [hsplit]
  have := div_nonneg hcut0 hF.le
  linarith

end MoranBound

/-! ### A single mutant -/

section Singleton

variable {r : ℝ}

-- The average of a function under the Moran kernel.
private theorem sum_moranKernel_mul (hdeg0 : ∀ v, G.degree v ≠ 0) (v : V) (h : Finset V → ℝ) :
    ∑ A ∈ (G.neighborFinset v).powerset, moranKernel G v A * h A =
      ∑ u, dispersal G v u * h {u} := by
  unfold moranKernel
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have hA : ∀ A, dispersal G v u * (if A = {u} then (1 : ℝ) else 0) * h A =
      if A = {u} then dispersal G v u * h {u} else 0 := fun A => by
    split_ifs with h1
    · rw [h1]; ring
    · ring
  rw [sum_congr rfl fun A _ => hA A, sum_ite_eq']
  simp only [mem_powerset, singleton_subset_iff]
  split_ifs with hu
  · rfl
  · have huv : ¬G.Adj v u := fun h => hu ((G.mem_neighborFinset v u).mpr h)
    by_cases hvu : v = u
    · subst hvu
      simp [dispersal, hdeg0 v]
    · simp [dispersal_eq_zero (G := G) hvu huv]

-- The total weight with which the residents replace a single mutant at `v`.
private noncomputable def kappa (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℝ :=
  ∑ w ∈ univ.erase v, dispersal G w v

private theorem kappa_pos {v : V} {w : V} (hw : G.Adj w v) : 0 < kappa G v := by
  unfold kappa
  have hterm : ∀ x ∈ univ.erase v, 0 ≤ dispersal G x v := fun x _ => dispersal_nonneg (G := G) x v
  exact lt_of_lt_of_le (dispersal_pos_of_adj (G := G) hw)
    (single_le_sum hterm (mem_erase.mpr ⟨G.ne_of_adj hw, mem_univ w⟩))

-- The first-step equation at a single mutant, multiplied by the total fitness.
private theorem singleton_identity' [Nonempty V] (hG : G.Connected) {q : V → Finset V → ℝ}
    (hq : IsKernel G q) (hr : 0 < r) (v : V) :
    (r + kappa G v) * fixationProbFrom (transitionMatrix G q r) {v} =
      r * moveExp G q {v} v (fun T => fixationProbFrom (transitionMatrix G q r) T) := by
  have h := singleton_identity hG hq hr (v := v)
  have hF : 0 < ∑ w, fitness r {v} w := sum_pos (fun w _ => fitness_pos hr _ w) univ_nonempty
  have hfv : fitness r {v} v = r := by simp [fitness]
  have hfw : ∀ w ∈ univ.erase v, fitness r {v} w / (∑ x, fitness r {v} x) * dispersal G w v =
      dispersal G w v / (∑ x, fitness r {v} x) := fun w hw => by
    have : w ∉ ({v} : Finset V) := by simpa using ne_of_mem_erase hw
    simp only [fitness, this, ↓reduceIte]
    ring
  rw [sum_congr rfl hfw, ← sum_div, hfv] at h
  unfold kappa
  field_simp at h
  linarith

-- Bernoulli proliferation: `Φ({v}) (r p + κ_v) ≤ r p`.
private theorem fixationProbFrom_bernoulli_singleton_le [Nonempty V] (hG : G.Connected) (hr : 0 < r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : V) :
    fixationProbFrom (bernoulliMatrix G r p) {v} * (r * p + kappa G v) ≤ r * p := by
  have hk := bernoulliKernel_isKernel (G := G) hp0 hp1
  have h := singleton_identity' hG hk hr v
  obtain ⟨hst, -, hV, -⟩ := transitionMatrix_isGood hG hk hr (G := G)
  have hle1 : fixationProbFrom (transitionMatrix G (bernoulliKernel G p) r)
      ({v} ∪ G.neighborFinset v) ≤ 1 := Matrix.limUnder_pow_apply_le_one hst hV _
  simp only [moveExp, mem_singleton_self, ↓reduceIte] at h
  rw [sum_bernoulliKernel_mul, union_empty] at h
  unfold bernoulliMatrix
  nlinarith [mul_le_mul_of_nonneg_left hle1 (mul_nonneg hr.le hp0)]

-- The Moran process: `r L ≤ Φ({v}) (r + κ_v)` when every pair `{v, u}` fixes with probability at
-- least `L`.
private theorem fixationProbFrom_moran_singleton_ge [Nonempty V] (hG : G.Connected)
    (hdeg0 : ∀ v, G.degree v ≠ 0) (hr : 0 < r) (v : V) {L : ℝ}
    (hL : ∀ u, u ≠ v → L ≤ fixationProbFrom
      (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1))
        {v, u}) :
    r * L ≤ fixationProbFrom
      (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1))
        {v} * (r + kappa G v) := by
  have hk := moranKernel_isKernel hdeg0
  rw [← transitionMatrix_moranKernel hdeg0] at hL ⊢
  have h := singleton_identity' hG hk hr v
  simp only [moveExp, mem_singleton_self, ↓reduceIte] at h
  rw [sum_moranKernel_mul hdeg0] at h
  have hmove : L ≤ ∑ u, dispersal G v u *
      fixationProbFrom (transitionMatrix G (moranKernel G) r) ({v} ∪ {u}) := by
    calc L = ∑ u, dispersal G v u * L := by rw [← sum_mul, sum_dispersal (G := G), one_mul]
      _ ≤ _ := sum_le_sum fun u _ => by
          by_cases huv : u = v
          · subst huv
            simp [dispersal, hdeg0 u]
          · refine mul_le_mul_of_nonneg_left ?_ (dispersal_nonneg (G := G) v u)
            rw [singleton_union, insert_eq]
            have := hL u huv
            rwa [show ({v, u} : Finset V) = {v} ∪ {u} from rfl] at this
  nlinarith [mul_le_mul_of_nonneg_left hmove hr.le]

end Singleton

/-! ### The critical parameter for a large fitness -/

section CriticalLimit

-- On a connected graph with at least two vertices, a single mutant under Bernoulli proliferation
-- with `p < 1` fixes less often than under the Moran process, for every large `r`.
private theorem eventually_meanFixationProb_bernoulli_lt (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∀ᶠ r in atTop, meanFixationProb (bernoulliMatrix G r p) <
      Domains.Biology.Ecology.BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, w, huw⟩ : ∃ u w : V, u ≠ w := by
    by_contra hc
    push Not at hc
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr hc
    omega
  have : Nontrivial V := nontrivial_of_ne u w huw
  have hdeg0 : ∀ v, G.degree v ≠ 0 := fun v => (hG.preconnected.degree_pos_of_nontrivial v).ne'
  set c : ℝ := (Fintype.card V : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have hdeg : ∀ x y, G.Adj x y → (G.degree y : ℝ) ≤ c * G.degree x := fun x y _ => by
    have h1 : (G.degree y : ℝ) ≤ c := by
      rw [hc]
      exact_mod_cast (G.degree_lt_card_verts y).le
    have h2 : (1 : ℝ) ≤ G.degree x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hdeg0 x)
    nlinarith
  -- for each vertex, eventually the single-mutant inequality
  have hv : ∀ v, ∀ᶠ r in atTop, fixationProbFrom (bernoulliMatrix G r p) {v} <
      fixationProbFrom
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1))
        {v} := by
    intro v
    obtain ⟨z, hz⟩ := (G.degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero (hdeg0 v))
    have hκ := kappa_pos (G := G) hz.symm
    set κ := kappa G v
    filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop c,
      eventually_gt_atTop (c ^ 2 * (p + κ) / (κ * (1 - p)))] with r hr1 hrc hrR
    have hr : 0 < r := by linarith
    have hB := fixationProbFrom_bernoulli_singleton_le hG hr hp0 hp1.le v (G := G)
    have hL : ∀ x, x ≠ v → 1 - (c / r) ^ 2 ≤ fixationProbFrom
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1))
        {v, x} := fun x hx => by
      have := one_sub_pow_le_fixationProbFrom_moran hG hdeg0 hc0 hrc hdeg
        (S := {v, x}) (insert_ne_empty v _)
      rwa [card_pair (Ne.symm hx)] at this
    have hM := fixationProbFrom_moran_singleton_ge hG hdeg0 hr v hL
    set ΦB := fixationProbFrom (bernoulliMatrix G r p) {v}
    set ΦM := fixationProbFrom
      (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)) {v}
    -- `c² (r p + κ) < κ (1 - p) r²`
    have hkey : c ^ 2 * (r * p + κ) < κ * (1 - p) * r ^ 2 := by
      have h1 : c ^ 2 * (r * p + κ) ≤ c ^ 2 * (r * (p + κ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      have h2 : c ^ 2 * (p + κ) < κ * (1 - p) * r := by
        rw [div_lt_iff₀ (by nlinarith)] at hrR
        linarith
      nlinarith
    have hpos1 : 0 < r * p + κ := by nlinarith
    have hpos2 : 0 < r + κ := by linarith
    -- ΦB ≤ r p / (r p + κ) < r (1 - c²/r²) / (r + κ) ≤ ΦM
    have hB' : ΦB ≤ r * p / (r * p + κ) := by rw [le_div_iff₀ hpos1]; exact hB
    have hM' : r * (1 - (c / r) ^ 2) / (r + κ) ≤ ΦM := by rw [div_le_iff₀ hpos2]; exact hM
    have hmid : r * p / (r * p + κ) < r * (1 - (c / r) ^ 2) / (r + κ) := by
      rw [div_lt_div_iff₀ hpos1 hpos2]
      have : r * (1 - (c / r) ^ 2) = r - c ^ 2 / r := by field_simp
      rw [this]
      have hr2 : c ^ 2 / r * (r * p + κ) < κ * (1 - p) * r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hr]
        nlinarith
      nlinarith
    linarith
  have hall := (Filter.eventually_all (ι := V)).mpr hv
  filter_upwards [hall] with r hr
  rw [fixationProb_birthDeath_eq]
  unfold meanFixationProb
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  exact div_lt_div_of_pos_right (sum_lt_sum_of_nonempty univ_nonempty fun v _ => hr v) hN

-- The mean fixation probability of Bernoulli proliferation is monotone in `p` on `[0, 1]`.
private theorem meanFixationProb_bernoulli_le (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ}
    (hr : 0 < r) {p p' : ℝ} (hp' : 0 ≤ p') (hpp : p' ≤ p) (hp : p ≤ 1) :
    meanFixationProb (bernoulliMatrix G r p') ≤ meanFixationProb (bernoulliMatrix G r p) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hpp.lt_or_eq with hlt | heq
  · have hsingle : ∀ v : V, ({v} : Finset V) ≠ univ := fun v h => by
      have := congrArg card h
      rw [card_singleton, card_univ] at this
      omega
    have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    unfold meanFixationProb
    exact div_le_div_of_nonneg_right (sum_le_sum fun v _ =>
      (fixationProbFrom_bernoulli_lt hG hr (hsingle v) hp' hlt hp).le) hN.le
  · rw [heq]

/-- **The critical proliferation parameter tends to `1`.** Let `G` be a connected finite simple
graph with at least two vertices, and let `p_c(r)` be, for every large `r`, a parameter in
`(0, 1]` at which the mean fixation probability of Bernoulli proliferation
(`meanFixationProb (bernoulliMatrix G r p)`) equals the fixation probability of a single mutant
placed at a uniformly random vertex under the birth-death Moran process with mutant fitness `r`
(`BirthDeathMoran.fixationProb`). Then `p_c(r) → 1` as `r → ∞`.

Source: F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, numbering of
arXiv:2601.09737v1 (the version read), Section 3: the proof of Proposition 3.3 uses that `p_c → 1`
as `r → ∞` on the cycle, and Section 3.1 gives `p_c = r^{N−2} / (r^{N−2} + ⋯ + r + 1)` on the
complete graph `K_N`; the statement for every connected graph with at least two vertices is derived
here. -/
theorem tendsto_critical_atTop (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {pc : ℝ → ℝ}
    (hpc : ∀ᶠ r in atTop, pc r ∈ Set.Ioc (0 : ℝ) 1 ∧
      meanFixationProb (bernoulliMatrix G r (pc r)) =
        Domains.Biology.Ecology.BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)) :
    Tendsto pc atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · set p := max a 0 with hp
    have hp0 : 0 ≤ p := le_max_right a 0
    have hp1 : p < 1 := max_lt ha one_pos
    filter_upwards [hpc, eventually_meanFixationProb_bernoulli_lt hG hV hp0 hp1,
      eventually_gt_atTop 0] with r ⟨hr1, hr2⟩ hr3 hr
    by_contra hle
    push Not at hle
    have hpcp : pc r ≤ p := le_trans hle (le_max_left a 0)
    have := meanFixationProb_bernoulli_le hG hV hr hr1.1.le hpcp hp1.le
    linarith
  · filter_upwards [hpc] with r hr
    exact lt_of_le_of_lt hr.1.2 hb

end CriticalLimit

/-! ### The time ratios at the critical parameter -/

section Ratios

-- The Bernoulli kernel is continuous in `p`.
private theorem continuous_bernoulliKernel (v : V) (A : Finset V) :
    Continuous fun p => bernoulliKernel G p v A := by
  unfold bernoulliKernel
  split_ifs <;> fun_prop

-- The mean absorption time of a good chain is at least `1`.
private theorem one_le_meanAbsorptionTime [Nonempty V] (hV : 2 ≤ Fintype.card V)
    {P : Matrix (Finset V) (Finset V) ℝ} (hP : IsGood P) : 1 ≤ meanAbsorptionTime P := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold meanAbsorptionTime
  rw [le_div_iff₀ hN, one_mul]
  calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    _ ≤ ∑ v, absorptionTime P {v} := sum_le_sum fun v _ => one_le_absorptionTime hP
        (singleton_ne_empty v) (fun h => by
          have := congrArg card h
          rw [card_singleton, card_univ] at this
          omega)

-- As `r → ∞` with `p(r) → 1`, the ratios of the mean absorption times and of the mean fixation
-- times of the Moran process and Bernoulli proliferation with parameter `p(r)` converge to the
-- ratio of the mean absorption times of the processes in which only mutants reproduce.
private theorem tendsto_ratio_atTop (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {pc : ℝ → ℝ}
    (hpc : Tendsto pc atTop (𝓝 1)) (hpc01 : ∀ᶠ r in atTop, pc r ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun r => meanAbsorptionTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)) /
        meanAbsorptionTime (bernoulliMatrix G r (pc r))) atTop
      (𝓝 (meanAbsorptionTime (redMatrix G (moranKernel G)) /
        meanAbsorptionTime (redMatrix G (bernoulliKernel G 1)))) ∧
    Tendsto (fun r => meanFixationTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)) /
        meanFixationTime (bernoulliMatrix G r (pc r))) atTop
      (𝓝 (meanAbsorptionTime (redMatrix G (moranKernel G)) /
        meanAbsorptionTime (redMatrix G (bernoulliKernel G 1)))) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, w, huw⟩ : ∃ u w : V, u ≠ w := by
    by_contra hc
    push Not at hc
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr hc
    omega
  have : Nontrivial V := nontrivial_of_ne u w huw
  have hdeg0 : ∀ v, G.degree v ≠ 0 := fun v => (hG.preconnected.degree_pos_of_nontrivial v).ne'
  have hM : ∀ r, Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => r)
      (fun _ => 1) = transitionMatrix G (moranKernel G) r := fun r =>
    (transitionMatrix_moranKernel hdeg0 r).symm
  simp only [hM]
  have hMk := moranKernel_isKernel hdeg0
  have hB1 := bernoulliKernel_isKernel (G := G) zero_le_one le_rfl
  -- the single-mutant limits
  have hMlim : ∀ v : V, Tendsto (fun r => absorptionTime (transitionMatrix G (moranKernel G) r)
        {v}) atTop (𝓝 (absorptionTime (redMatrix G (moranKernel G)) {v})) ∧
      Tendsto (fun r => fixationTime (transitionMatrix G (moranKernel G) r) {v}) atTop
        (𝓝 (absorptionTime (redMatrix G (moranKernel G)) {v})) := fun v =>
    tendsto_atTop_of_tendsto_kernel (qr := fun _ => moranKernel G) hG hMk moranKernel_spreads
      (Eventually.of_forall fun _ => hMk) (fun _ _ => tendsto_const_nhds) (singleton_ne_empty v)
  have hBlim : ∀ v : V, Tendsto (fun r => absorptionTime
        (transitionMatrix G (bernoulliKernel G (pc r)) r) {v}) atTop
        (𝓝 (absorptionTime (redMatrix G (bernoulliKernel G 1)) {v})) ∧
      Tendsto (fun r => fixationTime (transitionMatrix G (bernoulliKernel G (pc r)) r) {v})
        atTop (𝓝 (absorptionTime (redMatrix G (bernoulliKernel G 1)) {v})) := fun v =>
    tendsto_atTop_of_tendsto_kernel (qr := fun r => bernoulliKernel G (pc r)) hG hB1
      (bernoulliKernel_spreads one_pos)
      (hpc01.mono fun r hr => bernoulliKernel_isKernel hr.1 hr.2)
      (fun v A => ((continuous_bernoulliKernel v A).tendsto 1).comp hpc) (singleton_ne_empty v)
  have hden : meanAbsorptionTime (redMatrix G (bernoulliKernel G 1)) ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_meanAbsorptionTime hV
      (redMatrix_isGood hG hB1 (bernoulliKernel_spreads one_pos)))).ne'
  unfold meanAbsorptionTime meanFixationTime at *
  unfold bernoulliMatrix
  refine ⟨?_, ?_⟩
  · refine Tendsto.div ((tendsto_finsetSum _ fun v _ => (hMlim v).1).div_const _)
      ((tendsto_finsetSum _ fun v _ => (hBlim v).1).div_const _) hden
  · refine Tendsto.div ((tendsto_finsetSum _ fun v _ => (hMlim v).2).div_const _)
      ((tendsto_finsetSum _ fun v _ => (hBlim v).2).div_const _) hden

end Ratios

/-! ### The process in which only mutants reproduce -/

section Red

-- The one-step average under the chain in which only mutants reproduce.
private theorem sum_redMatrix_mul {q : V → Finset V → ℝ} {S : Finset V} (hS : S ≠ ∅)
    (g : Finset V → ℝ) :
    ∑ T, redMatrix G q S T * g T =
      ∑ v ∈ S, (#S : ℝ)⁻¹ * ∑ A ∈ (G.neighborFinset v).powerset, q v A * g (S ∪ A) := by
  simp only [redMatrix, Matrix.of_apply, hS, ↓reduceIte, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  have : ∀ T, (#S : ℝ)⁻¹ * (q v A * (if S ∪ A = T then 1 else 0)) * g T =
      if S ∪ A = T then (#S : ℝ)⁻¹ * (q v A * g (S ∪ A)) else 0 := fun T => by
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [sum_congr rfl fun T _ => this T, sum_ite_eq]
  simp

-- The same, for the Moran kernel.
private theorem sum_redMatrix_moran_mul (hdeg0 : ∀ v, G.degree v ≠ 0) {S : Finset V} (hS : S ≠ ∅)
    (g : Finset V → ℝ) :
    ∑ T, redMatrix G (moranKernel G) S T * g T =
      ∑ v ∈ S, (#S : ℝ)⁻¹ * ∑ u, dispersal G v u * g (S ∪ {u}) := by
  rw [sum_redMatrix_mul hS]
  exact sum_congr rfl fun v _ => by rw [sum_moranKernel_mul hdeg0 v (fun A => g (S ∪ A))]

-- The same, for the Bernoulli kernel with `p = 1`.
private theorem sum_redMatrix_bernoulli_one_mul {S : Finset V} (hS : S ≠ ∅) (g : Finset V → ℝ) :
    ∑ T, redMatrix G (bernoulliKernel G 1) S T * g T =
      ∑ v ∈ S, (#S : ℝ)⁻¹ * g (S ∪ G.neighborFinset v) := by
  rw [sum_redMatrix_mul hS]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_bernoulliKernel_mul (h := fun A => g (S ∪ A))]
  ring

end Red

/-! ### Complete graphs -/

section Complete

-- The expected number of steps from `k` to `N` mutants for the Moran process on a complete graph
-- in which only mutants reproduce.
private noncomputable def completeTime (N k : ℕ) : ℝ :=
  ∑ i ∈ Ico k N, ((N : ℝ) - 1) / ((N : ℝ) - i)

private theorem completeTime_succ {N k : ℕ} (hk : k < N) :
    completeTime N k = ((N : ℝ) - 1) / ((N : ℝ) - k) + completeTime N (k + 1) := by
  unfold completeTime
  rw [sum_eq_sum_Ico_succ_bot hk]

private theorem completeTime_one (N : ℕ) (hN : 1 ≤ N) :
    completeTime N 1 = ((N : ℝ) - 1) * (harmonic (N - 1) : ℝ) := by
  unfold completeTime
  rw [sum_Ico_eq_sum_range, harmonic, Rat.cast_sum, mul_sum]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  push_cast
  have h1 : ((N - 1 - 1 - j : ℕ) : ℝ) = (N : ℝ) - 2 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h1, div_eq_mul_inv]
  congr 2
  ring

variable (V)

-- The Moran process on a complete graph in which only mutants reproduce takes
-- `(N - 1) H_{N - 1}` steps on average from a single mutant.
private theorem absorptionTime_red_moran_complete (hV : 2 ≤ Fintype.card V) (v : V) :
    absorptionTime (redMatrix (⊤ : SimpleGraph V) (moranKernel ⊤)) {v} =
      ((Fintype.card V : ℝ) - 1) * (harmonic (Fintype.card V - 1) : ℝ) := by
  have : Nonempty V := ⟨v⟩
  set N := Fintype.card V with hN
  have hdeg0 : ∀ x : V, (⊤ : SimpleGraph V).degree x ≠ 0 := fun x => by
    rw [SimpleGraph.complete_graph_degree]
    omega
  have hgood := redMatrix_isGood (SimpleGraph.connected_top (V := V)) (moranKernel_isKernel hdeg0)
    moranKernel_spreads
  rw [← completeTime_one N (by omega)]
  have hmain := absorptionTime_eq_of_closed hgood (C := {T | ¬(T = ∅ ∨ T = univ)})
    (fun S hS => hS) (fun S _ T _ => by
      by_cases hT : T = ∅ ∨ T = univ
      · rcases hT with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl hT)
    (u := fun T => if T = ∅ then 0 else completeTime N #T) (by simp)
    (by simp [completeTime, ← hN, (univ_nonempty (α := V)).ne_empty]) (fun S hS => ?_)
    (S := {v}) (by
      simp only [Set.mem_ofPred_eq, singleton_ne_empty, false_or]
      intro h
      have := congrArg card h
      rw [card_singleton, card_univ] at this
      omega)
  · simpa using hmain
  · have hS0 : S ≠ ∅ := fun h => hS (Or.inl h)
    have hSU : S ≠ univ := fun h => hS (Or.inr h)
    set k := #S with hk
    have hk1 : 1 ≤ k := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
    have hkN : k < N := by
      have := (card_lt_iff_ne_univ S).mpr hSU
      rwa [← hN] at this
    simp only [hS0, ↓reduceIte]
    rw [sum_redMatrix_moran_mul hdeg0 hS0]
    -- the average over the vertex that the mutant at `w` replaces
    have hinner : ∀ w ∈ S, ∑ u, dispersal (⊤ : SimpleGraph V) w u *
        (if S ∪ {u} = ∅ then 0 else completeTime N #(S ∪ {u})) =
        ((N : ℝ) - 1)⁻¹ * (((k : ℝ) - 1) * completeTime N k +
          ((N : ℝ) - k) * completeTime N (k + 1)) := by
      intro w hw
      have hdisp : ∀ u, dispersal (⊤ : SimpleGraph V) w u =
          if u = w then 0 else ((N : ℝ) - 1)⁻¹ := fun u => by
        by_cases huw : u = w
        · subst huw
          have h0 := hdeg0 u
          unfold dispersal
          split_ifs <;> simp_all
        · rw [dispersal_of_adj (G := ⊤) (by simpa using Ne.symm huw),
            SimpleGraph.complete_graph_degree]
          simp only [huw, ↓reduceIte]
          rw [Nat.cast_sub (by omega)]
          simp only [Nat.cast_one]
          rfl
      have hval : ∀ u, (if S ∪ {u} = ∅ then 0 else completeTime N #(S ∪ {u})) =
          if u ∈ S then completeTime N k else completeTime N (k + 1) := fun u => by
        have hne : S ∪ {u} ≠ ∅ := fun h => hS0 (subset_empty.mp (h ▸ subset_union_left))
        simp only [hne, ↓reduceIte]
        split_ifs with hu
        · rw [union_eq_left.mpr (singleton_subset_iff.mpr hu)]
        · rw [union_comm, ← insert_eq, card_insert_of_notMem hu]
      simp only [hdisp, hval]
      rw [← sum_add_sum_compl S]
      have h1 : ∑ u ∈ S, (if u = w then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) *
          (if u ∈ S then completeTime N k else completeTime N (k + 1)) =
          ((k : ℝ) - 1) * (((N : ℝ) - 1)⁻¹ * completeTime N k) := by
        have e1 : ∀ u ∈ S, (if u = w then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) *
            (if u ∈ S then completeTime N k else completeTime N (k + 1)) =
            (if u = w then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) * completeTime N k := fun u hu => by
          simp only [hu, ↓reduceIte]
        rw [sum_congr rfl e1, ← sum_mul, ← add_sum_erase S _ hw]
        simp only [↓reduceIte, zero_add]
        have e2 : ∀ u ∈ S.erase w, (if u = w then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) =
            ((N : ℝ) - 1)⁻¹ := fun u hu => by simp only [ne_of_mem_erase hu, ↓reduceIte]
        rw [sum_congr rfl e2, sum_const, card_erase_of_mem hw, nsmul_eq_mul, Nat.cast_sub hk1]
        push_cast
        ring
      have h2 : ∑ u ∈ Sᶜ, (if u = w then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) *
          (if u ∈ S then completeTime N k else completeTime N (k + 1)) =
          ((N : ℝ) - k) * (((N : ℝ) - 1)⁻¹ * completeTime N (k + 1)) := by
        have : ∀ u ∈ Sᶜ, (if u = w then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) *
            (if u ∈ S then completeTime N k else completeTime N (k + 1)) =
            ((N : ℝ) - 1)⁻¹ * completeTime N (k + 1) := fun u hu => by
          have huS : u ∉ S := mem_compl.mp hu
          have huw : u ≠ w := fun h => huS (h ▸ hw)
          simp [huS, huw]
        rw [sum_congr rfl this, sum_const, card_compl, nsmul_eq_mul, Nat.cast_sub hkN.le]
      rw [h1, h2]
      ring
    rw [sum_congr rfl fun w hw => by rw [hinner w hw], sum_const, nsmul_eq_mul, ← hk]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hNk : (0 : ℝ) < (N : ℝ) - k := by
      have : (k : ℝ) < N := by exact_mod_cast hkN
      linarith
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      linarith
    rw [completeTime_succ hkN]
    field_simp
    ring

-- The Bernoulli process with `p = 1` on a complete graph in which only mutants reproduce takes
-- one step from a single mutant.
private theorem absorptionTime_red_bernoulli_complete (hV : 2 ≤ Fintype.card V) (v : V) :
    absorptionTime (redMatrix (⊤ : SimpleGraph V) (bernoulliKernel ⊤ 1)) {v} = 1 := by
  have : Nonempty V := ⟨v⟩
  have hgood := redMatrix_isGood (SimpleGraph.connected_top (V := V))
    (bernoulliKernel_isKernel zero_le_one le_rfl) (bernoulliKernel_spreads one_pos)
  have hmain := absorptionTime_eq_of_closed hgood (C := {T | ¬(T = ∅ ∨ T = univ)})
    (fun S hS => hS) (fun S _ T _ => by
      by_cases hT : T = ∅ ∨ T = univ
      · rcases hT with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl hT)
    (u := fun T => if T = ∅ ∨ T = univ then 0 else 1) (by simp) (by simp)
    (fun S hS => ?_) (S := {v}) (by
      simp only [Set.mem_ofPred_eq, singleton_ne_empty, false_or]
      intro h
      have := congrArg card h
      rw [card_singleton, card_univ] at this
      omega)
  · have hvU : ({v} : Finset V) ≠ univ := by
      intro h
      have := congrArg card h
      rw [card_singleton, card_univ] at this
      omega
    simpa [hvU] using hmain
  · have hS0 : S ≠ ∅ := fun h => hS (Or.inl h)
    simp only [Set.mem_ofPred_eq] at hS
    simp only [hS, ↓reduceIte]
    rw [sum_redMatrix_bernoulli_one_mul hS0]
    have : ∀ w ∈ S, S ∪ (⊤ : SimpleGraph V).neighborFinset w = univ := fun w hw => by
      rw [SimpleGraph.neighborFinset_top]
      exact eq_univ_of_forall fun x => by
        by_cases hx : x = w
        · exact mem_union_left _ (hx ▸ hw)
        · exact mem_union_right _ (by simpa using hx)
    rw [sum_congr rfl fun w hw => by rw [this w hw]]
    simp

private theorem meanAbsorptionTime_red_moran_complete (hV : 2 ≤ Fintype.card V) :
    meanAbsorptionTime (redMatrix (⊤ : SimpleGraph V) (moranKernel ⊤)) =
      ((Fintype.card V : ℝ) - 1) * (harmonic (Fintype.card V - 1) : ℝ) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := by omega
    positivity
  unfold meanAbsorptionTime
  simp only [absorptionTime_red_moran_complete V hV, sum_const, card_univ, nsmul_eq_mul]
  field_simp

private theorem meanAbsorptionTime_red_bernoulli_complete (hV : 2 ≤ Fintype.card V) :
    meanAbsorptionTime (redMatrix (⊤ : SimpleGraph V) (bernoulliKernel ⊤ 1)) = 1 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := by omega
    positivity
  unfold meanAbsorptionTime
  simp only [absorptionTime_red_bernoulli_complete V hV, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  exact div_self hN

variable {V}

/-- **Time ratios on a complete graph at the critical parameter.** Let `V` have `N ≥ 2`
elements, `K_N` the complete graph on `V`, and `p_c(r)`, for every large `r`, a parameter in
`(0, 1]` at which the mean fixation probability of Bernoulli proliferation on `K_N`
(`meanFixationProb (bernoulliMatrix ⊤ r p)`) equals the fixation probability of a single mutant
placed at a uniformly random vertex under the birth-death Moran process with mutant fitness `r`
(`BirthDeathMoran.fixationProb`). Then, as `r → ∞`, the ratio `ρ(r, p_c(r))` of the mean
absorption times (`meanAbsorptionTime`) of the Moran process and of Bernoulli proliferation with
parameter `p_c(r)`, and the ratio of their mean fixation times (`meanFixationTime`), both tend to
`(N - 1) H_{N - 1}`, where `H_n = ∑_{j = 1}^{n} 1 / j` (`harmonic`).

Source: F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, numbering of
arXiv:2601.09737v1 (the version read), Section 3, Propositions 3.1 (absorption times) and 3.2
(fixation times). -/
theorem tendsto_ratio_complete (hV : 2 ≤ Fintype.card V) {pc : ℝ → ℝ}
    (hpc : ∀ᶠ r in atTop, pc r ∈ Set.Ioc (0 : ℝ) 1 ∧
      meanFixationProb (bernoulliMatrix (⊤ : SimpleGraph V) r (pc r)) =
        Domains.Biology.Ecology.BirthDeathMoran.fixationProb (⊤ : SimpleGraph V) (fun _ => r)
          (fun _ => 1)) :
    Tendsto (fun r => meanAbsorptionTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix (⊤ : SimpleGraph V)
          (fun _ => r) (fun _ => 1)) /
        meanAbsorptionTime (bernoulliMatrix (⊤ : SimpleGraph V) r (pc r))) atTop
      (𝓝 (((Fintype.card V : ℝ) - 1) * (harmonic (Fintype.card V - 1) : ℝ))) ∧
    Tendsto (fun r => meanFixationTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix (⊤ : SimpleGraph V)
          (fun _ => r) (fun _ => 1)) /
        meanFixationTime (bernoulliMatrix (⊤ : SimpleGraph V) r (pc r))) atTop
      (𝓝 (((Fintype.card V : ℝ) - 1) * (harmonic (Fintype.card V - 1) : ℝ))) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hG : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  have hlim := tendsto_ratio_atTop hG hV (tendsto_critical_atTop hG hV hpc)
    (hpc.mono fun r hr => ⟨hr.1.1.le, hr.1.2⟩)
  rw [meanAbsorptionTime_red_moran_complete V hV, meanAbsorptionTime_red_bernoulli_complete V hV,
    div_one] at hlim
  exact hlim

end Complete

/-! ### Cycles -/

section Cycle

-- Under the chain in which only mutants reproduce, a set moves to its union with a set of
-- neighbours of one of its vertices.
private theorem exists_of_redMatrix_ne_zero {q : V → Finset V → ℝ} {S T : Finset V} (hS : S ≠ ∅)
    (h : redMatrix G q S T ≠ 0) :
    ∃ v ∈ S, ∃ A ⊆ G.neighborFinset v, T = S ∪ A := by
  simp only [redMatrix, Matrix.of_apply, hS, ↓reduceIte] at h
  obtain ⟨v, hv, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨A, hA, hne'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  have : S ∪ A = T := by
    by_contra hc
    simp [hc] at hne'
  exact ⟨v, hv, A, mem_powerset.mp hA, this.symm⟩

-- The number of ordered pairs of adjacent vertices with the first in `T` and the second outside.
private noncomputable def cutCount (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ :=
  ∑ v ∈ T, #(G.neighborFinset v \ T)

-- Adding a vertex `x` outside `T`: `cut (T ∪ {x}) + 2 |N(x) ∩ T| = cut T + deg x`.
private theorem cutCount_insert {T : Finset V} {x : V} (hx : x ∉ T) :
    cutCount G (insert x T) + 2 * #(G.neighborFinset x ∩ T) =
      cutCount G T + G.degree x := by
  unfold cutCount
  rw [sum_insert hx]
  have h1 : #(G.neighborFinset x \ insert x T) = #(G.neighborFinset x \ T) := by
    congr 1
    ext y
    simp only [Finset.mem_sdiff, mem_insert, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨hy, fun h => hy' (Or.inr h)⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨hy, fun h => h.elim (fun h' => G.irrefl (h' ▸ hy)) hy'⟩
  have h2 : ∀ v ∈ T, #(G.neighborFinset v \ insert x T) + (if G.Adj v x then 1 else 0) =
      #(G.neighborFinset v \ T) := fun v hv => by
    split_ifs with hvx
    · have : G.neighborFinset v \ T = insert x (G.neighborFinset v \ insert x T) := by
        ext y
        simp only [Finset.mem_sdiff, mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hy, hy'⟩
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hy, fun h => h.elim hyx hy'⟩
        · rintro (rfl | ⟨hy, hy'⟩)
          · exact ⟨hvx, hx⟩
          · exact ⟨hy, fun h => hy' (Or.inr h)⟩
      rw [this, card_insert_of_notMem (by simp)]
    · rw [add_zero]
      congr 1
      ext y
      simp only [Finset.mem_sdiff, mem_insert, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hy, hy'⟩
        exact ⟨hy, fun h => hy' (Or.inr h)⟩
      · rintro ⟨hy, hy'⟩
        refine ⟨hy, fun h => h.elim (fun h' => hvx (h' ▸ hy)) hy'⟩
  have h3 : ∑ v ∈ T, (if G.Adj v x then 1 else 0) = #(G.neighborFinset x ∩ T) := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp [G.adj_comm, and_comm]
  have h4 : #(G.neighborFinset x \ T) + #(G.neighborFinset x ∩ T) = G.degree x := by
    rw [add_comm, card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
  have h5 := sum_congr rfl h2
  rw [sum_add_distrib, h3] at h5
  rw [h1, ← h5, ← h4]
  ring

-- In a connected graph, a nonempty set with no edge leaving it is the whole vertex set.
private theorem eq_univ_of_cutCount_eq_zero (hG : G.Connected) {T : Finset V} (hT : T ≠ ∅)
    (h : cutCount G T = 0) : T = univ := by
  by_contra hU
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hT
  obtain ⟨b, hb⟩ : ∃ b, b ∉ T := by
    by_contra hc
    push Not at hc
    exact hU (eq_univ_of_forall hc)
  obtain ⟨x, hx, y, hy, hxy⟩ := hG.preconnected.exists_adj_of_mem_of_notMem
    (s := (T : Set V)) (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hx' : x ∈ T := by exact_mod_cast hx
  have hy' : y ∉ T := by exact_mod_cast hy
  unfold cutCount at h
  have := (sum_eq_zero_iff.mp h) x hx'
  rw [card_eq_zero] at this
  have hmem : y ∈ G.neighborFinset x \ T :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hy'⟩
  rw [this] at hmem
  exact absurd hmem (notMem_empty y)

-- In a connected `2`-regular graph, the nonempty sets with exactly two edges leaving them, and the
-- whole vertex set, are closed under adding a neighbour of a member.
private theorem insert_mem_cutTwo (hG : G.Connected) (hreg : ∀ v, G.degree v = 2) {T : Finset V}
    (hcut : T = univ ∨ cutCount G T = 2)
    {v x : V} (hv : v ∈ T) (hx : G.Adj v x) :
    insert x T ≠ ∅ ∧ (insert x T = univ ∨ cutCount G (insert x T) = 2) := by
  refine ⟨insert_ne_empty x T, ?_⟩
  by_cases hxT : x ∈ T
  · rw [insert_eq_of_mem hxT]
    exact hcut
  · rcases hcut with hU | h2
    · exact absurd (hU ▸ mem_univ x) hxT
    · have hins := cutCount_insert (G := G) hxT
      rw [h2, hreg x] at hins
      have ha1 : 1 ≤ #(G.neighborFinset x ∩ T) :=
        card_pos.mpr ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hx.symm, hv⟩⟩
      have ha2 : #(G.neighborFinset x ∩ T) ≤ 2 := by
        rw [← hreg x, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact card_le_card inter_subset_left
      by_cases ha : #(G.neighborFinset x ∩ T) = 1
      · right
        omega
      · left
        exact eq_univ_of_cutCount_eq_zero hG (insert_ne_empty x T) (by omega)

private theorem union_mem_cutTwo (hG : G.Connected) (hreg : ∀ v, G.degree v = 2) {T : Finset V}
    (hT : T ≠ ∅) (hcut : T = univ ∨ cutCount G T = 2)
    {v : V} (hv : v ∈ T) {A : Finset V} (hA : A ⊆ G.neighborFinset v) :
    T ∪ A ≠ ∅ ∧ (T ∪ A = univ ∨ cutCount G (T ∪ A) = 2) := by
  induction A using Finset.induction_on with
  | empty => simpa only [union_empty] using And.intro hT hcut
  | insert x A hxA ih =>
    have ih' := ih (subset_trans (subset_insert x A) hA)
    have hx : G.Adj v x := (G.mem_neighborFinset v x).mp (hA (mem_insert_self x A))
    have := insert_mem_cutTwo hG hreg ih'.2 (mem_union_left A hv) hx
    rwa [union_insert]

-- A single vertex has two edges leaving it.
private theorem cutCount_singleton (hreg : ∀ v, G.degree v = 2) (v : V) : cutCount G {v} = 2 := by
  unfold cutCount
  rw [sum_singleton]
  have : G.neighborFinset v \ {v} = G.neighborFinset v := by
    ext y
    simp only [Finset.mem_sdiff, mem_singleton, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hyv => G.irrefl (hyv ▸ h)⟩⟩
  rw [this, SimpleGraph.card_neighborFinset_eq_degree, hreg v]

-- In a set with exactly two edges leaving it and at least two vertices, no vertex has both of its
-- neighbours outside.
private theorem card_sdiff_le_one (hG : G.Connected) (hreg : ∀ v, G.degree v = 2) {T : Finset V}
    (hT2 : 2 ≤ #T) (hcut : cutCount G T = 2) {v : V}
    (hv : v ∈ T) : #(G.neighborFinset v \ T) ≤ 1 := by
  by_contra hc
  push Not at hc
  have hd2 : #(G.neighborFinset v \ T) = 2 := by
    have : #(G.neighborFinset v \ T) ≤ 2 := by
      rw [← hreg v, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_le_card sdiff_subset
    omega
  -- every other vertex of `T` has all its neighbours in `T`
  have hrest : ∀ w ∈ T.erase v, #(G.neighborFinset w \ T) = 0 := by
    intro w hw
    unfold cutCount at hcut
    rw [← add_sum_erase T _ hv, hd2] at hcut
    have hsum0 : ∑ x ∈ T.erase v, #(G.neighborFinset x \ T) = 0 := by omega
    exact sum_eq_zero_iff.mp hsum0 w hw
  have hNv : ∀ y, G.Adj v y → y ∉ T := by
    intro y hy hyT
    have hsub : G.neighborFinset v \ T ⊂ G.neighborFinset v := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h => ?_⟩
      have : y ∈ G.neighborFinset v \ T := by
        rw [h]
        exact (G.mem_neighborFinset v y).mpr hy
      exact (Finset.mem_sdiff.mp this).2 hyT
    have := card_lt_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v] at this
    omega
  have hW : (T.erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem hv]
    omega
  obtain ⟨a, ha⟩ := hW
  have hvW : v ∉ T.erase v := notMem_erase v T
  obtain ⟨x, hx, y, hy, hxy⟩ := hG.preconnected.exists_adj_of_mem_of_notMem
    (s := ((T.erase v : Finset V) : Set V)) (by exact_mod_cast ha) (by exact_mod_cast hvW)
  have hx' : x ∈ T.erase v := by exact_mod_cast hx
  have hy' : y ∉ T.erase v := by exact_mod_cast hy
  have hyT : y ∈ T := by
    by_contra hyT
    have := hrest x hx'
    rw [card_eq_zero] at this
    have hmem : y ∈ G.neighborFinset x \ T :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyT⟩
    rw [this] at hmem
    exact notMem_empty y hmem
  have hyv : y = v := by
    by_contra hyv
    exact hy' (mem_erase.mpr ⟨hyv, hyT⟩)
  subst hyv
  exact hNv x hxy.symm (mem_of_mem_erase hx')

-- The expected number of steps from `ℓ` to `N` mutants on a cycle for the Moran process in which
-- only mutants reproduce.
private noncomputable def cycleTime (N ℓ : ℕ) : ℝ := ∑ i ∈ Ico ℓ N, (i : ℝ)

-- The same for Bernoulli proliferation with `p = 1`: a single mutant first takes two neighbours.
private noncomputable def cycleTimeB (N ℓ : ℕ) : ℝ :=
  if ℓ = 1 then 1 + ∑ i ∈ Ico 3 N, (i : ℝ) / 2 else ∑ i ∈ Ico ℓ N, (i : ℝ) / 2

private theorem cycleTime_one {N : ℕ} (hN : 1 ≤ N) :
    cycleTime N 1 = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  unfold cycleTime
  rw [sum_Ico_eq_sub _ hN, sum_range_one, Nat.cast_zero, sub_zero]
  have h := Finset.sum_range_id_mul_two N
  have h' : ((∑ i ∈ range N, i : ℕ) : ℝ) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, h, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]
  push_cast at h'
  linarith

private theorem cycleTimeB_one {N : ℕ} (hN : 3 ≤ N) :
    cycleTimeB N 1 = ((N : ℝ) - 2) * ((N : ℝ) + 1) / 4 := by
  unfold cycleTimeB
  simp only [↓reduceIte]
  rw [← sum_div, sum_Ico_eq_sub _ hN]
  have h := Finset.sum_range_id_mul_two N
  have h' : ((∑ i ∈ range N, i : ℕ) : ℝ) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, h, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N),
      Nat.cast_one]
  push_cast at h'
  simp only [sum_range_succ, sum_range_zero]
  push_cast
  nlinarith

-- The average over the two neighbours of `v`.
private theorem sum_dispersal_mul_regular (hreg : ∀ v, G.degree v = 2) {v : V} (g : V → ℝ) :
    ∑ x, dispersal G v x * g x = (∑ x ∈ G.neighborFinset v, g x) / 2 := by
  have hdisp : ∀ x, dispersal G v x * g x = if x ∈ G.neighborFinset v then g x / 2 else 0 := by
    intro x
    by_cases hx : G.Adj v x
    · rw [dispersal_of_adj (G := G) hx, hreg v]
      simp [(G.mem_neighborFinset v x).mpr hx]
      ring
    · by_cases hvx : v = x
      · subst hvx
        have h0 : G.degree v ≠ 0 := by rw [hreg v]; norm_num
        simp [dispersal, h0, SimpleGraph.mem_neighborFinset]
      · rw [dispersal_eq_zero (G := G) hvx hx]
        simp [SimpleGraph.mem_neighborFinset, hx]
  rw [sum_congr rfl fun x _ => hdisp x, sum_ite_mem, univ_inter, sum_div]

omit [DecidableEq V] in
-- A connected `2`-regular graph has at least three vertices.
private theorem three_le_card (hG : G.Connected) (hreg : ∀ v, G.degree v = 2) :
    3 ≤ Fintype.card V := by
  obtain ⟨v⟩ : Nonempty V := hG.nonempty
  have := G.degree_lt_card_verts v
  rw [hreg v] at this
  omega

-- The sets of a connected `2`-regular graph with two edges leaving them are closed under the
-- chain in which only mutants reproduce.
private theorem closed_cutTwo (hG : G.Connected) (hreg : ∀ v, G.degree v = 2)
    {q : V → Finset V → ℝ} :
    ∀ S ∈ {T : Finset V | T ≠ ∅ ∧ T ≠ univ ∧ cutCount G T = 2}, ∀ T,
      redMatrix G q S T ≠ 0 →
        T ∈ {T : Finset V | T ≠ ∅ ∧ T ≠ univ ∧ cutCount G T = 2} ∨ T = ∅ ∨ T = univ := by
  intro S hS T hT
  obtain ⟨hS0, -, hS2⟩ := hS
  obtain ⟨w, hw, A, hA, rfl⟩ := exists_of_redMatrix_ne_zero hS0 hT
  obtain ⟨h0, h1⟩ := union_mem_cutTwo hG hreg hS0 (Or.inr hS2) hw hA
  rcases h1 with hU | h2
  · exact Or.inr (Or.inr hU)
  · by_cases hU : S ∪ A = univ
    · exact Or.inr (Or.inr hU)
    · exact Or.inl ⟨h0, hU, h2⟩

private theorem singleton_mem_cutTwo (hG : G.Connected) (hreg : ∀ v, G.degree v = 2) (v : V) :
    ({v} : Finset V) ∈ {T : Finset V | T ≠ ∅ ∧ T ≠ univ ∧ cutCount G T = 2} := by
  refine ⟨singleton_ne_empty v, fun h => ?_, cutCount_singleton hreg v⟩
  have := congrArg card h
  rw [card_singleton, card_univ] at this
  have := three_le_card hG hreg
  omega

-- The number of edges leaving a set, as a sum over its vertices.
private theorem sum_card_sdiff {S : Finset V} (h : cutCount G S = 2) :
    ∑ w ∈ S, (#(G.neighborFinset w \ S) : ℝ) = 2 := by
  have : ((∑ w ∈ S, #(G.neighborFinset w \ S) : ℕ) : ℝ) = 2 := by
    unfold cutCount at h
    rw [h]
    norm_num
  rwa [Nat.cast_sum] at this

-- The Moran process on a connected `2`-regular graph (a cycle) with `N` vertices in which only
-- mutants reproduce takes `N (N - 1) / 2` steps on average from a single mutant.
private theorem absorptionTime_red_moran_cycle (hG : G.Connected) (hreg : ∀ v, G.degree v = 2)
    (v : V) :
    absorptionTime (redMatrix G (moranKernel G)) {v} =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  have : Nonempty V := ⟨v⟩
  set N := Fintype.card V with hN
  have hN3 := three_le_card hG hreg
  have hdeg0 : ∀ x, G.degree x ≠ 0 := fun x => by rw [hreg x]; norm_num
  have hgood := redMatrix_isGood hG (moranKernel_isKernel hdeg0) moranKernel_spreads
  rw [← cycleTime_one (by omega : 1 ≤ N)]
  have hmain := absorptionTime_eq_of_closed hgood
    (C := {T : Finset V | T ≠ ∅ ∧ T ≠ univ ∧ cutCount G T = 2})
    (fun S hS h => h.elim (fun h' => hS.1 h') (fun h' => hS.2.1 h'))
    (closed_cutTwo hG hreg) (u := fun T => if T = ∅ then 0 else cycleTime N #T) (by simp)
    (by simp [cycleTime, ← hN, (univ_nonempty (α := V)).ne_empty]) (fun S hS => ?_)
    (singleton_mem_cutTwo hG hreg v)
  · simpa using hmain
  · obtain ⟨hS0, hSU, hS2⟩ := hS
    set ℓ := #S with hℓ
    have hℓ1 : 1 ≤ ℓ := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
    have hℓN : ℓ < N := by
      have := (card_lt_iff_ne_univ S).mpr hSU
      rwa [← hN] at this
    simp only [hS0, ↓reduceIte]
    rw [sum_redMatrix_moran_mul hdeg0 hS0]
    have hinner : ∀ w ∈ S, ∑ x, dispersal G w x *
        (if S ∪ {x} = ∅ then 0 else cycleTime N #(S ∪ {x})) =
        cycleTime N ℓ + (#(G.neighborFinset w \ S) : ℝ) *
          (cycleTime N (ℓ + 1) - cycleTime N ℓ) / 2 := by
      intro w hw
      rw [sum_dispersal_mul_regular hreg]
      have hval : ∀ x, (if S ∪ {x} = ∅ then 0 else cycleTime N #(S ∪ {x})) =
          if x ∈ S then cycleTime N ℓ else cycleTime N (ℓ + 1) := fun x => by
        have hne : S ∪ {x} ≠ ∅ := fun h => hS0 (subset_empty.mp (h ▸ subset_union_left))
        simp only [hne, ↓reduceIte]
        split_ifs with hx
        · rw [union_eq_left.mpr (singleton_subset_iff.mpr hx)]
        · rw [union_comm, ← insert_eq, card_insert_of_notMem hx]
      simp only [hval]
      rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      have hcard : (#(G.neighborFinset w ∩ S) : ℝ) + #(G.neighborFinset w \ S) = 2 := by
        have := card_inter_add_card_sdiff (G.neighborFinset w) S
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w] at this
        exact_mod_cast this
      have : (#(G.neighborFinset w ∩ S) : ℝ) = 2 - #(G.neighborFinset w \ S) := by linarith
      rw [this]
      ring
    rw [sum_congr rfl fun w hw => by rw [hinner w hw], ← mul_sum, sum_add_distrib, sum_const,
      ← hℓ, nsmul_eq_mul, ← sum_div, ← sum_mul, sum_card_sdiff hS2]
    have hcyc : cycleTime N ℓ = (ℓ : ℝ) + cycleTime N (ℓ + 1) := by
      unfold cycleTime
      rw [sum_eq_sum_Ico_succ_bot hℓN]
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
    rw [hcyc]
    field_simp
    ring

-- Bernoulli proliferation with `p = 1` on a connected `2`-regular graph (a cycle) with `N`
-- vertices in which only mutants reproduce takes `(N - 2) (N + 1) / 4` steps on average from a
-- single mutant.
private theorem absorptionTime_red_bernoulli_cycle (hG : G.Connected) (hreg : ∀ v, G.degree v = 2)
    (v : V) :
    absorptionTime (redMatrix G (bernoulliKernel G 1)) {v} =
      ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) + 1) / 4 := by
  have : Nonempty V := ⟨v⟩
  set N := Fintype.card V with hN
  have hN3 := three_le_card hG hreg
  have hgood := redMatrix_isGood hG (bernoulliKernel_isKernel zero_le_one le_rfl)
    (bernoulliKernel_spreads one_pos)
  rw [← cycleTimeB_one hN3]
  have hmain := absorptionTime_eq_of_closed hgood
    (C := {T : Finset V | T ≠ ∅ ∧ T ≠ univ ∧ cutCount G T = 2})
    (fun S hS h => h.elim (fun h' => hS.1 h') (fun h' => hS.2.1 h'))
    (closed_cutTwo hG hreg) (u := fun T => if T = ∅ then 0 else cycleTimeB N #T) (by simp)
    (by simp [cycleTimeB, ← hN, (univ_nonempty (α := V)).ne_empty]; omega) (fun S hS => ?_)
    (singleton_mem_cutTwo hG hreg v)
  · simpa using hmain
  · obtain ⟨hS0, hSU, hS2⟩ := hS
    set ℓ := #S with hℓ
    have hℓ1 : 1 ≤ ℓ := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
    have hℓN : ℓ < N := by
      have := (card_lt_iff_ne_univ S).mpr hSU
      rwa [← hN] at this
    simp only [hS0, ↓reduceIte]
    rw [sum_redMatrix_bernoulli_one_mul hS0]
    have hcardU : ∀ w, #(S ∪ G.neighborFinset w) = ℓ + #(G.neighborFinset w \ S) := fun w => by
      rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
    have hne : ∀ w, S ∪ G.neighborFinset w ≠ ∅ := fun w h =>
      hS0 (subset_empty.mp (h ▸ subset_union_left))
    simp only [hne, ↓reduceIte, hcardU]
    rcases (show ℓ = 1 ∨ 2 ≤ ℓ by omega) with h1 | h2
    · -- a single mutant takes both of its neighbours
      obtain ⟨a, rfl⟩ := card_eq_one.mp (hℓ ▸ h1)
      rw [sum_singleton]
      have hd : #(G.neighborFinset a \ {a}) = 2 := by
        have := cutCount_singleton hreg a
        unfold cutCount at this
        rwa [sum_singleton] at this
      rw [hd, h1]
      simp [cycleTimeB]
    · have hB : ∀ m, 2 ≤ m → m < N → cycleTimeB N m = (m : ℝ) / 2 + cycleTimeB N (m + 1) := by
        intro m hm hmN
        unfold cycleTimeB
        simp only [show m ≠ 1 by omega, show m + 1 ≠ 1 by omega, ↓reduceIte]
        rw [sum_eq_sum_Ico_succ_bot hmN]
      have hterm : ∀ w ∈ S, cycleTimeB N (ℓ + #(G.neighborFinset w \ S)) =
          cycleTimeB N ℓ + (#(G.neighborFinset w \ S) : ℝ) *
            (cycleTimeB N (ℓ + 1) - cycleTimeB N ℓ) := by
        intro w hw
        have hle := card_sdiff_le_one hG hreg h2 hS2 hw
        interval_cases h : #(G.neighborFinset w \ S)
        · simp
        · simp
      rw [sum_congr rfl fun w hw => by rw [hterm w hw], ← mul_sum, sum_add_distrib, sum_const,
        ← hℓ, nsmul_eq_mul, ← sum_mul, sum_card_sdiff hS2, hB ℓ h2 hℓN]
      have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
      field_simp
      ring

omit [DecidableEq V] in
private theorem card_pos_ne_zero_real [Nonempty V] : (Fintype.card V : ℝ) ≠ 0 := by
  have : 0 < Fintype.card V := Fintype.card_pos
  positivity

private theorem meanAbsorptionTime_red_moran_cycle (hG : G.Connected) (hreg : ∀ v, G.degree v = 2) :
    meanAbsorptionTime (redMatrix G (moranKernel G)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  have : Nonempty V := hG.nonempty
  unfold meanAbsorptionTime
  simp only [absorptionTime_red_moran_cycle hG hreg, sum_const, card_univ, nsmul_eq_mul]
  field_simp [card_pos_ne_zero_real (V := V)]

private theorem meanAbsorptionTime_red_bernoulli_cycle (hG : G.Connected)
    (hreg : ∀ v, G.degree v = 2) :
    meanAbsorptionTime (redMatrix G (bernoulliKernel G 1)) =
      ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) + 1) / 4 := by
  have : Nonempty V := hG.nonempty
  unfold meanAbsorptionTime
  simp only [absorptionTime_red_bernoulli_cycle hG hreg, sum_const, card_univ, nsmul_eq_mul]
  field_simp [card_pos_ne_zero_real (V := V)]

end Cycle

/-- **Time ratios on a cycle at the critical parameter.** Let `N ≥ 3`, `C_N` the cycle on `N`
vertices (`SimpleGraph.cycleGraph N`), and `p_c(r)`, for every large `r`, a parameter in `(0, 1]`
at which the mean fixation probability of Bernoulli proliferation on `C_N`
(`meanFixationProb (bernoulliMatrix (cycleGraph N) r p)`) equals the fixation probability of a
single mutant placed at a uniformly random vertex under the birth-death Moran process with mutant
fitness `r` (`BirthDeathMoran.fixationProb`). Then, as `r → ∞`, the ratio `ρ(r, p_c(r))` of the
mean absorption times (`meanAbsorptionTime`) of the Moran process and of Bernoulli proliferation
with parameter `p_c(r)`, and the ratio of their mean fixation times (`meanFixationTime`), both tend
to `2 N (N - 1) / ((N + 1) (N - 2))`.

Source: F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, numbering of
arXiv:2601.09737v1 (the version read), Section 3, Propositions 3.3 (absorption times) and 3.4
(fixation times; its display writes `ρ` for the fixation time ratio). -/
theorem tendsto_ratio_cycle {N : ℕ} (hN : 3 ≤ N) {pc : ℝ → ℝ}
    (hpc : ∀ᶠ r in atTop, pc r ∈ Set.Ioc (0 : ℝ) 1 ∧
      meanFixationProb (bernoulliMatrix (SimpleGraph.cycleGraph N) r (pc r)) =
        Domains.Biology.Ecology.BirthDeathMoran.fixationProb (SimpleGraph.cycleGraph N)
          (fun _ => r) (fun _ => 1)) :
    Tendsto (fun r => meanAbsorptionTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix (SimpleGraph.cycleGraph N)
          (fun _ => r) (fun _ => 1)) /
        meanAbsorptionTime (bernoulliMatrix (SimpleGraph.cycleGraph N) r (pc r))) atTop
      (𝓝 (2 * N * (N - 1) / ((N + 1) * (N - 2)))) ∧
    Tendsto (fun r => meanFixationTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix (SimpleGraph.cycleGraph N)
          (fun _ => r) (fun _ => 1)) /
        meanFixationTime (bernoulliMatrix (SimpleGraph.cycleGraph N) r (pc r))) atTop
      (𝓝 (2 * N * (N - 1) / ((N + 1) * (N - 2)))) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  have hG : (SimpleGraph.cycleGraph (n + 3)).Connected :=
    SimpleGraph.connected_cycleGraph_add_one (n := n + 2)
  have hreg : ∀ v, (SimpleGraph.cycleGraph (n + 3)).degree v = 2 := fun v =>
    SimpleGraph.cycleGraph_degree_three_le
  have hV : 2 ≤ Fintype.card (Fin (n + 3)) := by simp
  have hlim := tendsto_ratio_atTop hG hV (tendsto_critical_atTop hG hV hpc)
    (hpc.mono fun r hr => ⟨hr.1.1.le, hr.1.2⟩)
  rw [meanAbsorptionTime_red_moran_cycle hG hreg, meanAbsorptionTime_red_bernoulli_cycle hG hreg,
    Fintype.card_fin] at hlim
  have hval : ((n + 3 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) - 1) / 2 /
      ((((n + 3 : ℕ) : ℝ) - 2) * (((n + 3 : ℕ) : ℝ) + 1) / 4) =
      2 * ((n + 3 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) - 1) /
        ((((n + 3 : ℕ) : ℝ) + 1) * (((n + 3 : ℕ) : ℝ) - 2)) := by
    push_cast
    have h1 : (n : ℝ) + 3 - 2 ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h2 : (n : ℝ) + 3 + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hval] at hlim
  exact hlim

/-! ### Stars -/

section Star

-- `∑_{i = 1}^{m} H_i = (m + 1) H_m - m`.
private theorem sum_harmonic (m : ℕ) :
    ∑ i ∈ range m, (harmonic (i + 1) : ℝ) = ((m : ℝ) + 1) * (harmonic m : ℝ) - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, harmonic_succ]
    push_cast
    field_simp
    ring

-- `∑_{j = 0}^{m - 1} (j + 1) / (m - j) = ∑_{i = 1}^{m} H_i`.
private theorem sum_div_reflect (m : ℕ) :
    ∑ j ∈ range m, ((j : ℝ) + 1) / ((m : ℝ) - j) = ∑ i ∈ range m, (harmonic (i + 1) : ℝ) := by
  rw [sum_harmonic, ← sum_range_reflect]
  have : ∀ j ∈ range m, (((m - 1 - j : ℕ) : ℝ) + 1) / ((m : ℝ) - ((m - 1 - j : ℕ) : ℝ)) =
      ((m : ℝ) + 1) * ((j : ℝ) + 1)⁻¹ - 1 := fun j hj => by
    have hj' := mem_range.mp hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have h1 : (m : ℝ) - 1 - j + 1 = m - j := by ring
    have h2 : (m : ℝ) - (m - 1 - j) = j + 1 := by ring
    have h3 : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [h1, h2]
    field_simp
    ring
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, harmonic, Rat.cast_sum]
  push_cast
  simp

-- The expected number of steps from a mutant centre with `k` mutant leaves to fixation, for the
-- Moran process on a star with `N` vertices in which only mutants reproduce.
private noncomputable def starTime (N k : ℕ) : ℝ :=
  ∑ j ∈ Ico k (N - 1), ((j : ℝ) + 1) * ((N : ℝ) - 1) / ((N : ℝ) - 1 - j)

private theorem starTime_succ {N k : ℕ} (hk : k < N - 1) :
    starTime N k = ((k : ℝ) + 1) * ((N : ℝ) - 1) / ((N : ℝ) - 1 - k) + starTime N (k + 1) := by
  unfold starTime
  rw [sum_eq_sum_Ico_succ_bot hk]

private theorem starTime_zero {N : ℕ} (hN : 2 ≤ N) :
    starTime N 0 = ((N : ℝ) - 1) * ∑ i ∈ range (N - 1), (harmonic (i + 1) : ℝ) := by
  unfold starTime
  rw [← sum_div_reflect, Finset.range_eq_Ico, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  ring

variable (c : V)

private theorem neighborFinset_starGraph_center :
    (SimpleGraph.starGraph c).neighborFinset c = univ.erase c := by
  ext x
  simp [SimpleGraph.starGraph_adj, eq_comm]

private theorem neighborFinset_starGraph_leaf {v : V} (hv : v ≠ c) :
    (SimpleGraph.starGraph c).neighborFinset v = {c} := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, mem_singleton]
  constructor
  · rintro ⟨hvx, h | h⟩
    · exact absurd h hv
    · exact h
  · rintro rfl
    exact ⟨hv, Or.inr rfl⟩

private theorem degree_starGraph_ne_zero (hV : 2 ≤ Fintype.card V) (v : V) :
    (SimpleGraph.starGraph c).degree v ≠ 0 := by
  by_cases hv : v = c
  · subst hv
    rw [SimpleGraph.degree_starGraph_center]
    omega
  · rw [SimpleGraph.degree_starGraph_of_ne_center hv]
    norm_num

private theorem dispersal_starGraph_center (hV : 2 ≤ Fintype.card V) (x : V) :
    dispersal (SimpleGraph.starGraph c) c x =
      if x = c then 0 else ((Fintype.card V : ℝ) - 1)⁻¹ := by
  have h0 := degree_starGraph_ne_zero c hV c
  by_cases hx : x = c
  · rw [hx]
    unfold dispersal
    simp [h0]
  · rw [dispersal_of_adj (G := SimpleGraph.starGraph c)
      (by simp [SimpleGraph.starGraph_adj, Ne.symm hx]), SimpleGraph.degree_starGraph_center]
    simp only [hx, ↓reduceIte]
    rw [Nat.cast_sub (by omega), Nat.cast_one]

private theorem dispersal_starGraph_leaf (hV : 2 ≤ Fintype.card V) {w : V} (hw : w ≠ c) (x : V) :
    dispersal (SimpleGraph.starGraph c) w x = if x = c then 1 else 0 := by
  by_cases hx : x = c
  · rw [hx, dispersal_of_adj (G := SimpleGraph.starGraph c)
      (by simp [SimpleGraph.starGraph_adj, hw]), SimpleGraph.degree_starGraph_of_ne_center hw]
    simp
  · by_cases hwx : w = x
    · rw [← hwx]
      have h0 := degree_starGraph_ne_zero c hV w
      unfold dispersal
      simp [h0, hw]
    · rw [dispersal_eq_zero (G := SimpleGraph.starGraph c) hwx
        (by simp [SimpleGraph.starGraph_adj, hw, hx])]
      simp [hx]

-- The Moran process on a star with `N ≥ 3` vertices in which only mutants reproduce takes
-- `(N - 1) ∑_{i = 1}^{N - 1} H_i` steps on average from a single mutant, at the centre or at a
-- leaf.
private theorem absorptionTime_red_moran_star (hV : 3 ≤ Fintype.card V) (v : V) :
    absorptionTime (redMatrix (SimpleGraph.starGraph c) (moranKernel (SimpleGraph.starGraph c)))
      {v} = starTime (Fintype.card V) 0 := by
  have : Nonempty V := ⟨v⟩
  set N := Fintype.card V with hN
  have hdeg0 := degree_starGraph_ne_zero c (by omega)
  have hgood := redMatrix_isGood (SimpleGraph.connected_starGraph c) (moranKernel_isKernel hdeg0)
    moranKernel_spreads
  have hdc := dispersal_starGraph_center c (by omega : 2 ≤ N)
  have hdl : ∀ w, w ≠ c → ∀ x, _ := fun w hw => dispersal_starGraph_leaf c (by omega : 2 ≤ N) hw
  set u : Finset V → ℝ := fun T => if T = ∅ then 0 else if c ∈ T then starTime N (#T - 1)
    else 1 + starTime N #T with hu
  have huV : u univ = 0 := by
    simp only [hu, (univ_nonempty (α := V)).ne_empty, mem_univ, ↓reduceIte, card_univ, ← hN]
    simp [starTime]
  have hmain := absorptionTime_eq_of_closed hgood (C := {T | ¬(T = ∅ ∨ T = univ)})
    (fun S hS => hS) (fun S _ T _ => by
      by_cases hT : T = ∅ ∨ T = univ
      · rcases hT with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl hT)
    (u := u) (by simp [hu]) huV (fun S hS => ?_) (S := {v}) (by
      simp only [Set.mem_ofPred_eq, singleton_ne_empty, false_or]
      intro h
      have := congrArg card h
      rw [card_singleton, card_univ] at this
      omega)
  · rw [hmain]
    by_cases hvc : v = c
    · subst hvc
      simp [hu]
    · simp only [hu, singleton_ne_empty, ↓reduceIte, mem_singleton, Ne.symm hvc, card_singleton]
      rw [starTime_succ (by omega : 0 < N - 1)]
      simp only [Nat.cast_zero, zero_add, one_mul, sub_zero]
      have : (N : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
        linarith
      rw [div_self this]
  · have hS0 : S ≠ ∅ := fun h => hS (Or.inl h)
    have hSU : S ≠ univ := fun h => hS (Or.inr h)
    rw [sum_redMatrix_moran_mul hdeg0 hS0]
    have hne : ∀ x, S ∪ {x} ≠ ∅ := fun x h => hS0 (subset_empty.mp (h ▸ subset_union_left))
    by_cases hcS : c ∈ S
    · -- a mutant centre with `k` mutant leaves
      set k := #S - 1 with hk
      have hS1 : 1 ≤ #S := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
      have hkN : k < N - 1 := by
        have := (card_lt_iff_ne_univ S).mpr hSU
        rw [← hN] at this
        omega
      have hleaf : ∀ w ∈ S, w ≠ c →
          ∑ x, dispersal (SimpleGraph.starGraph c) w x * u (S ∪ {x}) = starTime N k := by
        intro w _ hw
        rw [sum_congr rfl fun x _ => by rw [hdl w hw x]]
        simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
        rw [union_eq_left.mpr (singleton_subset_iff.mpr hcS)]
        simp [hu, hS0, hcS, hk]
      have hcentre : ∑ x, dispersal (SimpleGraph.starGraph c) c x * u (S ∪ {x}) = ((N : ℝ) - 1)⁻¹ *
          ((k : ℝ) * starTime N k + ((N : ℝ) - 1 - k) * starTime N (k + 1)) := by
        rw [sum_congr rfl fun x _ => by rw [hdc x]]
        have hval : ∀ x, u (S ∪ {x}) = if x ∈ S then starTime N k else starTime N (k + 1) :=
          fun x => by
            simp only [hu, hne x, ↓reduceIte, mem_union, hcS, true_or]
            split_ifs with hx
            · rw [union_eq_left.mpr (singleton_subset_iff.mpr hx)]
            · rw [union_comm, ← insert_eq, card_insert_of_notMem hx, hk]
              congr 1
              omega
        simp only [hval]
        rw [← sum_add_sum_compl S]
        have h1 : ∑ x ∈ S, (if x = c then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) *
            (if x ∈ S then starTime N k else starTime N (k + 1)) =
            (k : ℝ) * (((N : ℝ) - 1)⁻¹ * starTime N k) := by
          have e1 : ∀ x ∈ S, (if x = c then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) *
              (if x ∈ S then starTime N k else starTime N (k + 1)) =
              (if x = c then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) * starTime N k := fun x hx => by
            simp only [hx, ↓reduceIte]
          rw [sum_congr rfl e1, ← sum_mul, ← add_sum_erase S _ hcS]
          simp only [↓reduceIte, zero_add]
          have e2 : ∀ x ∈ S.erase c, (if x = c then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) =
              ((N : ℝ) - 1)⁻¹ := fun x hx => by simp only [ne_of_mem_erase hx, ↓reduceIte]
          rw [sum_congr rfl e2, sum_const, card_erase_of_mem hcS, nsmul_eq_mul, ← hk]
          ring
        have h2 : ∑ x ∈ Sᶜ, (if x = c then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) *
            (if x ∈ S then starTime N k else starTime N (k + 1)) =
            ((N : ℝ) - 1 - k) * (((N : ℝ) - 1)⁻¹ * starTime N (k + 1)) := by
          have : ∀ x ∈ Sᶜ, (if x = c then (0 : ℝ) else ((N : ℝ) - 1)⁻¹) *
              (if x ∈ S then starTime N k else starTime N (k + 1)) =
              ((N : ℝ) - 1)⁻¹ * starTime N (k + 1) := fun x hx => by
            have hxS : x ∉ S := mem_compl.mp hx
            have hxc : x ≠ c := fun h => hxS (h ▸ hcS)
            simp [hxS, hxc]
          rw [sum_congr rfl this, sum_const, card_compl, nsmul_eq_mul, Nat.cast_sub
            (card_le_univ S), ← hN]
          have : (#S : ℝ) = k + 1 := by
            rw [hk, Nat.cast_sub hS1]
            ring
          rw [this]
          ring
        rw [h1, h2]
        ring
      rw [← add_sum_erase S _ hcS, hcentre, sum_congr rfl fun w hw => by
        rw [hleaf w (mem_of_mem_erase hw) (ne_of_mem_erase hw)]]
      simp only [hu, hS0, hcS, ↓reduceIte]
      rw [← hk, sum_const, card_erase_of_mem hcS, ← hk, nsmul_eq_mul]
      have hSk : (#S : ℝ) = k + 1 := by
        rw [hk, Nat.cast_sub hS1]
        ring
      rw [hSk, starTime_succ hkN]
      have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
        linarith
      have hNk : (0 : ℝ) < (N : ℝ) - 1 - k := by
        have : (k : ℝ) + 1 < N := by exact_mod_cast (show k + 1 < N by omega)
        linarith
      field_simp
      ring
    · -- only leaves are mutants: each converts the centre
      have hleaf : ∀ w ∈ S,
          ∑ x, dispersal (SimpleGraph.starGraph c) w x * u (S ∪ {x}) = starTime N #S := by
        intro w hw
        have hwc : w ≠ c := fun h => hcS (h ▸ hw)
        rw [sum_congr rfl fun x _ => by rw [hdl w hwc x]]
        simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
        simp only [hu, hne c, ↓reduceIte, mem_union, mem_singleton, or_true]
        rw [union_comm, ← insert_eq, card_insert_of_notMem hcS, Nat.add_sub_cancel]
      rw [sum_congr rfl fun w hw => by rw [hleaf w hw]]
      simp only [hu, hS0, hcS, ↓reduceIte]
      rw [sum_const, nsmul_eq_mul]
      have : (#S : ℝ) ≠ 0 := by
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
        positivity
      field_simp

-- Bernoulli proliferation with `p = 1` on a star with `N ≥ 3` vertices in which only mutants
-- reproduce takes `1` step on average from the centre and `3` steps from a leaf.
private theorem absorptionTime_red_bernoulli_star (hV : 3 ≤ Fintype.card V) (v : V) :
    absorptionTime (redMatrix (SimpleGraph.starGraph c)
      (bernoulliKernel (SimpleGraph.starGraph c) 1)) {v} = if v = c then 1 else 3 := by
  have : Nonempty V := ⟨v⟩
  set N := Fintype.card V with hN
  have hgood := redMatrix_isGood (SimpleGraph.connected_starGraph c)
    (bernoulliKernel_isKernel zero_le_one le_rfl) (bernoulliKernel_spreads one_pos)
  set u : Finset V → ℝ := fun T => if T = ∅ ∨ T = univ then 0 else if c ∈ T then (#T : ℝ)
    else if insert c T = univ then 1 else (#T : ℝ) + 2 with hu
  have hNc : ∀ T : Finset V, c ∈ T → T ∪ (SimpleGraph.starGraph c).neighborFinset c = univ :=
    fun T hc => by
      rw [neighborFinset_starGraph_center]
      exact eq_univ_of_forall fun x => by
        by_cases hx : x = c
        · exact mem_union_left _ (hx ▸ hc)
        · exact mem_union_right _ (mem_erase.mpr ⟨hx, mem_univ x⟩)
  have hNl : ∀ (T : Finset V) (w : V), w ≠ c →
      T ∪ (SimpleGraph.starGraph c).neighborFinset w = insert c T := fun T w hw => by
    rw [neighborFinset_starGraph_leaf c hw, union_comm, ← insert_eq]
  have hmain := absorptionTime_eq_of_closed hgood (C := {T | ¬(T = ∅ ∨ T = univ)})
    (fun S hS => hS) (fun S _ T _ => by
      by_cases hT : T = ∅ ∨ T = univ
      · rcases hT with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl hT)
    (u := u) (by simp [hu]) (by simp [hu]) (fun S hS => ?_) (S := {v}) (by
      simp only [Set.mem_ofPred_eq, singleton_ne_empty, false_or]
      intro h
      have := congrArg card h
      rw [card_singleton, card_univ] at this
      omega)
  · rw [hmain]
    have hvU : ({v} : Finset V) ≠ univ := by
      intro h
      have := congrArg card h
      rw [card_singleton, card_univ] at this
      omega
    by_cases hvc : v = c
    · rw [hvc] at hvU ⊢
      simp [hu, hvU]
    · have hins : insert c ({v} : Finset V) ≠ univ := by
        intro h
        have := congrArg card h
        rw [card_insert_of_notMem (by simpa using Ne.symm hvc), card_singleton, card_univ] at this
        omega
      simp only [hu, singleton_ne_empty, hvU, or_self, ↓reduceIte, mem_singleton, Ne.symm hvc,
        hins, card_singleton, hvc]
      norm_num
  · have hS0 : S ≠ ∅ := fun h => hS (Or.inl h)
    have hSU : S ≠ univ := fun h => hS (Or.inr h)
    simp only [Set.mem_ofPred_eq] at hS
    rw [sum_redMatrix_bernoulli_one_mul hS0]
    by_cases hcS : c ∈ S
    · rw [← add_sum_erase S _ hcS, hNc S hcS]
      have hleaf : ∀ w ∈ S.erase c, u (S ∪ (SimpleGraph.starGraph c).neighborFinset w) = #S :=
        fun w hw => by
          rw [hNl S w (ne_of_mem_erase hw), insert_eq_of_mem hcS]
          simp [hu, hS0, hSU, hcS]
      rw [sum_congr rfl fun w hw => by rw [hleaf w hw]]
      simp only [hu, hS, ↓reduceIte, hcS, (univ_nonempty (α := V)).ne_empty, or_true]
      rw [sum_const, card_erase_of_mem hcS, nsmul_eq_mul]
      have hS1 : 1 ≤ #S := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
      have : (#S : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hS1]
      field_simp
      ring
    · have hleaf : ∀ w ∈ S, u (S ∪ (SimpleGraph.starGraph c).neighborFinset w) =
          if insert c S = univ then 0 else (#S : ℝ) + 1 := fun w hw => by
        have hwc : w ≠ c := fun h => hcS (h ▸ hw)
        rw [hNl S w hwc]
        by_cases hU : insert c S = univ
        · simp [hu, hU]
        · simp only [hu, insert_ne_empty, hU, or_self, ↓reduceIte, mem_insert_self,
            card_insert_of_notMem hcS]
          push_cast
          ring
      rw [sum_congr rfl fun w hw => by rw [hleaf w hw]]
      simp only [hu, hS, ↓reduceIte, hcS]
      rw [sum_const, nsmul_eq_mul]
      have : (#S : ℝ) ≠ 0 := by
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
        positivity
      split_ifs
      · simp
      · field_simp
        ring

end Star

section StarRatio

variable (c : V)

private theorem meanAbsorptionTime_red_moran_star (hV : 3 ≤ Fintype.card V) :
    meanAbsorptionTime (redMatrix (SimpleGraph.starGraph c)
      (moranKernel (SimpleGraph.starGraph c))) =
      ((Fintype.card V : ℝ) - 1) * ∑ i ∈ range (Fintype.card V - 1), (harmonic (i + 1) : ℝ) := by
  have : Nonempty V := ⟨c⟩
  unfold meanAbsorptionTime
  simp only [absorptionTime_red_moran_star c hV, sum_const, card_univ, nsmul_eq_mul]
  rw [starTime_zero (by omega)]
  field_simp [card_pos_ne_zero_real (V := V)]

private theorem meanAbsorptionTime_red_bernoulli_star (hV : 3 ≤ Fintype.card V) :
    meanAbsorptionTime (redMatrix (SimpleGraph.starGraph c)
      (bernoulliKernel (SimpleGraph.starGraph c) 1)) =
      (3 * (Fintype.card V : ℝ) - 2) / Fintype.card V := by
  have : Nonempty V := ⟨c⟩
  unfold meanAbsorptionTime
  simp only [absorptionTime_red_bernoulli_star c hV]
  rw [← add_sum_erase univ _ (mem_univ c)]
  simp only [↓reduceIte]
  have e : ∀ w ∈ univ.erase c, (if w = c then (1 : ℝ) else 3) = 3 := fun w hw => by
    simp only [ne_of_mem_erase hw, ↓reduceIte]
  rw [sum_congr rfl e, sum_const, card_erase_of_mem (mem_univ c), card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega)]
  congr 1
  push_cast
  ring

variable {c}

/-- **Time ratios on a star at the critical parameter.** Let `V` have `N ≥ 3` elements, `S_N`
the star on `V` with centre `c` (`SimpleGraph.starGraph c`), and `p_c(r)`, for every large `r`,
a parameter in `(0, 1]` at which the mean fixation probability of Bernoulli proliferation on
`S_N` (`meanFixationProb (bernoulliMatrix (starGraph c) r p)`) equals the fixation probability of
a single mutant placed at a uniformly random vertex under the birth-death Moran process with mutant
fitness `r` (`BirthDeathMoran.fixationProb`). Then, as `r → ∞`, the ratio `ρ(r, p_c(r))` of the
mean absorption times (`meanAbsorptionTime`) of the Moran process and of Bernoulli proliferation
with parameter `p_c(r)`, and the ratio of their mean fixation times (`meanFixationTime`), both tend
to `N / (3 N - 2) · (N - 1) ∑_{i = 1}^{N - 1} H_i`, where `H_i = ∑_{j = 1}^{i} 1 / j`
(`harmonic`).

Source: F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, numbering of
arXiv:2601.09737v1 (the version read), Section 3, Proposition 3.5 (absorption times) and the display
after its proof (fixation times). -/
theorem tendsto_ratio_star (hV : 3 ≤ Fintype.card V) {pc : ℝ → ℝ}
    (hpc : ∀ᶠ r in atTop, pc r ∈ Set.Ioc (0 : ℝ) 1 ∧
      meanFixationProb (bernoulliMatrix (SimpleGraph.starGraph c) r (pc r)) =
        Domains.Biology.Ecology.BirthDeathMoran.fixationProb (SimpleGraph.starGraph c)
          (fun _ => r) (fun _ => 1)) :
    Tendsto (fun r => meanAbsorptionTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix (SimpleGraph.starGraph c)
          (fun _ => r) (fun _ => 1)) /
        meanAbsorptionTime (bernoulliMatrix (SimpleGraph.starGraph c) r (pc r))) atTop
      (𝓝 ((Fintype.card V : ℝ) / (3 * Fintype.card V - 2) * (((Fintype.card V : ℝ) - 1) *
        ∑ i ∈ range (Fintype.card V - 1), (harmonic (i + 1) : ℝ)))) ∧
    Tendsto (fun r => meanFixationTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix (SimpleGraph.starGraph c)
          (fun _ => r) (fun _ => 1)) /
        meanFixationTime (bernoulliMatrix (SimpleGraph.starGraph c) r (pc r))) atTop
      (𝓝 ((Fintype.card V : ℝ) / (3 * Fintype.card V - 2) * (((Fintype.card V : ℝ) - 1) *
        ∑ i ∈ range (Fintype.card V - 1), (harmonic (i + 1) : ℝ)))) := by
  have : Nonempty V := ⟨c⟩
  have hG := SimpleGraph.connected_starGraph c
  have hV2 : 2 ≤ Fintype.card V := by omega
  have hlim := tendsto_ratio_atTop hG hV2 (tendsto_critical_atTop hG hV2 hpc)
    (hpc.mono fun r hr => ⟨hr.1.1.le, hr.1.2⟩)
  rw [meanAbsorptionTime_red_moran_star c hV, meanAbsorptionTime_red_bernoulli_star c hV] at hlim
  have hN : (Fintype.card V : ℝ) ≠ 0 := card_pos_ne_zero_real
  have h3 : 3 * (Fintype.card V : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    linarith
  set H := ∑ i ∈ range (Fintype.card V - 1), (harmonic (i + 1) : ℝ)
  have hval : ((Fintype.card V : ℝ) - 1) * H / ((3 * (Fintype.card V : ℝ) - 2) / Fintype.card V) =
      (Fintype.card V : ℝ) / (3 * Fintype.card V - 2) * (((Fintype.card V : ℝ) - 1) * H) := by
    field_simp
  rw [hval] at hlim
  exact hlim

end StarRatio

end Domains.Biology.Ecology.ProliferationTimes
