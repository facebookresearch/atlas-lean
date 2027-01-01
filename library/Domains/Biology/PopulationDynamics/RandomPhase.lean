/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.SwitchingTemporalFixation
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Order.Iterate

/-!
# Isothermal fixation with random phase changes

A phase may be disconnected. Its switch probability can depend on the phase, but not on
which vertices carry mutants. A switch is allowed to be certain in either phase.
-/

@[expose] public section

open Filter Finset Matrix Topology SwitchingTemporalFixation
open Domains.Biology.Ecology.BdDbMoran
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation)

namespace RandomPhase

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One backward step for birth–death updating on two weighted networks. This is
`SwitchingTemporalFixation.markovStep` with switch probability `p i` after an update in
phase `i` (`false` for `A`, `true` for `B`). It is an expectation for a nonempty population,
positive mutant fitness `r` and probabilities in `[0,1]`, and a formal sum otherwise. -/
noncomputable def step (A B : Network V) (r : ℝ) (p : Bool → ℝ) (f : Bool → Finset V → ℝ)
    (i : Bool) (S : Finset V) : ℝ := markovStep A B r (p i) f i S

/-- The limit of the probabilities of all mutants by step `n`, starting from phase `i` and
mutant set `S`. For a nonempty finite population, positive mutant fitness `r` and both switch
probabilities in `(0,1]`, this gives eventual fixation. The definition uses `limUnder` even
outside this regime. For a constant `p` it reduces to
`SwitchingTemporalFixation.markovFixationFrom`. -/
noncomputable def hit (A B : Network V) (r : ℝ) (p : Bool → ℝ) (i : Bool) (S : Finset V) : ℝ :=
  limUnder atTop fun n : ℕ => (step A B r p)^[n] (fun _ T => if T = univ then 1 else 0) i S

variable [Nonempty V] {A B : Network V} {r : ℝ} {p : Bool → ℝ}

-- At a maximum, copying along a positive edge and switching must preserve the value.
private theorem max_insert (hr : 0 < r) (hp : ∀ i, p i ∈ Set.Ioc (0 : ℝ) 1)
    {d : Bool → Finset V → ℝ} (hd : step A B r p d = d) {M : ℝ} (hm : ∀ i S, d i S ≤ M)
    {i : Bool} {S : Finset V} (he : d i S = M) {u v : V} (hu : u ∈ S)
    (hw : 0 < (if i then B else A).weight u v) : d (!i) (insert v S) = M := by
  let C := if i then B else A
  let w := bdMatrix C.weight r S
  have hs := bdMatrix_mem_rowStochastic C.nonneg hr C.strength_pos
  have hpos : 0 < w (insert v S) := (bdWeight_pos C.nonneg hr S hw).trans_le
    (le_replacementMatrix_insert (bdWeight_nonneg C.nonneg hr) hu v)
  let g (T : Finset V) := (1 - p i) * d i T + p i * d (!i) T
  have hM : (1 - p i) * M + p i * M = M := by ring
  have hle (T : Finset V) (_ : T ∈ univ) : w T * g T ≤ w T * M := by
    apply mul_le_mul_of_nonneg_left _ (nonneg_of_mem_rowStochastic hs)
    exact (add_le_add (mul_le_mul_of_nonneg_left (hm i T) (sub_nonneg.mpr (hp i).2))
      (mul_le_mul_of_nonneg_left (hm (!i) T) (hp i).1.le)).trans_eq hM
  have hsum : ∑ T, w T * g T = ∑ T, w T * M := by
    rw [← sum_mul, show ∑ T, w T = 1 from sum_row_of_mem_rowStochastic hs S, one_mul]
    exact (congrFun (congrFun hd i) S).trans he
  have hg := mul_left_cancel₀ hpos.ne' ((sum_eq_sum_iff_of_le hle).mp hsum _ (mem_univ _))
  refine (hm _ _).eq_of_not_lt fun h => ?_
  exact (ne_of_lt (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hm i (insert v S)) (sub_nonneg.mpr (hp i).2))
    (mul_lt_mul_of_pos_left h (hp i).1))) (hg.trans hM.symm)

-- Among the maximizers choose one with as many mutants as possible. Neither phase can
-- have an edge leaving this set, even if every step must change phase.
private theorem nonpos (hr : 0 < r) (hp : ∀ i, p i ∈ Set.Ioc (0 : ℝ) 1)
    (hc : JointlyConnected A B) {d : Bool → Finset V → ℝ} (hd : step A B r p d = d)
    (hz : ∀ i, d i ∅ = 0 ∧ d i univ = 0) : d ≤ 0 := by
  classical
  obtain ⟨x, _, hx⟩ := exists_max_image univ (Function.uncurry d) univ_nonempty
  let M := d x.1 x.2
  have hm (i S) : d i S ≤ M := hx (i, S) (mem_univ _)
  suffices M ≤ 0 from fun i S => (hm i S).trans this
  by_contra! hM
  let E := univ.filter fun y : Bool × Finset V => d y.1 y.2 = M
  obtain ⟨⟨i, S⟩, hi, hcard⟩ := exists_max_image E (fun y => y.2.card)
    ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have he : d i S = M := (mem_filter.mp hi).2
  have h0 : S ≠ ∅ := fun h => hM.ne' (he.symm.trans (h ▸ (hz i).1))
  have h1 : S ≠ univ := fun h => hM.ne' (he.symm.trans (h ▸ (hz i).2))
  obtain ⟨u, hu, v, hv, h⟩ := exists_pos_of_connected (A.symm.add B.symm) hc h0 h1
  have closed (j : Bool) (hj : d j S = M) (w : V)
      (hw : 0 < (if j then B else A).weight u w) : w ∈ S := by
    have hstep := max_insert hr hp hd hm hj hu hw
    have hle : (insert w S).card ≤ S.card := hcard (!j, insert w S)
      (mem_filter.mpr ⟨mem_univ _, hstep⟩)
    by_contra hn
    exact (not_lt_of_ge hle) (card_lt_card (ssubset_insert hn))
  let C := if i then B else A
  obtain ⟨w, _, hw⟩ := (sum_pos_iff_of_nonneg fun w _ => C.nonneg u w).mp (C.strength_pos u)
  have hflip : d (!i) S = M := by
    simpa only [insert_eq_of_mem (closed i he w hw)] using max_insert hr hp hd hm he hu hw
  have both (j : Bool) : d j S = M := by cases i <;> cases j <;> assumption
  exact (not_lt_of_ge (add_nonpos (not_lt.mp fun hw => hv (closed false (both false) v hw))
    (not_lt.mp fun hw => hv (closed true (both true) v hw)))) h

private theorem unique (hr : 0 < r) (hp : ∀ i, p i ∈ Set.Ioc (0 : ℝ) 1)
    (hc : JointlyConnected A B) {f g : Bool → Finset V → ℝ}
    (hf : step A B r p f = f) (hg : step A B r p g = g)
    (he : ∀ i, f i ∅ = g i ∅ ∧ f i univ = g i univ) : f = g := by
  suffices h : ∀ u v, step A B r p u = u → step A B r p v = v →
      (∀ i, u i ∅ = v i ∅ ∧ u i univ = v i univ) → u ≤ v from
    le_antisymm (h f g hf hg he) (h g f hg hf fun i => ⟨(he i).1.symm, (he i).2.symm⟩)
  intro u v hu hv huv
  apply sub_nonpos.mp
  refine nonpos hr hp hc ?_ (fun i => ⟨sub_eq_zero.mpr (huv i).1, sub_eq_zero.mpr (huv i).2⟩)
  calc
    step A B r p (u - v) = step A B r p u - step A B r p v := by
      funext i S
      simp only [step, markovStep, Pi.sub_apply, ← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by ring
    _ = u - v := by rw [hu, hv]

-- The terminal indicator increases under iteration. Its bounded limit solves the actual
-- first-step equations, including when the two switch probabilities are different.
private theorem hit_system (A B : Network V) (hr : 0 < r)
    (hp : ∀ i, p i ∈ Set.Ioc (0 : ℝ) 1) :
    step A B r p (hit A B r p) = hit A B r p ∧
      ∀ i, hit A B r p i ∅ = 0 ∧ hit A B r p i univ = 1 := by
  let F := step A B r p
  let g : Bool → Finset V → ℝ := fun _ S => if S = univ then 1 else 0
  have hs (C : Network V) := bdMatrix_mem_rowStochastic C.nonneg hr C.strength_pos
  have mono : Monotone F := by
    intro u v huv i S
    apply sum_le_sum
    intro T _
    apply mul_le_mul_of_nonneg_left _ (nonneg_of_mem_rowStochastic (hs (if i then B else A)))
    exact add_le_add (mul_le_mul_of_nonneg_left (huv i T) (sub_nonneg.mpr (hp i).2))
      (mul_le_mul_of_nonneg_left (huv (!i) T) (hp i).1.le)
  have fix (c : ℝ) : F (fun _ _ => c) = fun _ _ => c := by
    funext i S
    simp only [F, step, markovStep, show (1 - p i) * c + p i * c = c by ring, ← sum_mul,
      sum_row_of_mem_rowStochastic (hs (if i then B else A)), one_mul]
  have bd (n : ℕ) (i : Bool) : F^[n] g i ∅ = 0 ∧ F^[n] g i univ = 1 := by
    induction n generalizing i with
    | zero => simp [g, univ_nonempty.ne_empty.symm]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let C := if i then B else A
      have h0 : bdMatrix C.weight r ∅ ∅ = 1 :=
        replacementMatrix_empty_empty (sum_bdWeight hr C.strength_pos)
      have h1 : bdMatrix C.weight r univ univ = 1 :=
        replacementMatrix_univ_univ (sum_bdWeight hr C.strength_pos)
      constructor
      · simp [F, step, markovStep, apply_of_absorbing (hs C) h0, ite_mul, (ih _).1, C]
      · simp [F, step, markovStep, apply_of_absorbing (hs C) h1, ite_mul, (ih _).2, C]
  have inc : Monotone fun n : ℕ => F^[n] g := by
    apply mono.monotone_iterate_of_le_map
    intro i S
    by_cases h : S = univ
    · subst S; exact ((bd 0 i).2.trans (bd 1 i).2.symm).le
    · have h0 : (fun _ _ => (0 : ℝ)) ≤ g := by intro j T; simp [g]; split <;> simp
      simpa only [fix, g, h, ite_false] using mono h0 i S
  have top : g ≤ (fun _ _ => (1 : ℝ)) := by intro i S; simp [g]; split <;> simp
  have lim (i S) : Tendsto (fun n : ℕ => F^[n] g i S) atTop (𝓝 (hit A B r p i S)) := by
    have hb : BddAbove (Set.range fun n : ℕ => F^[n] g i S) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      have h := mono.iterate n top
      rw [Function.IsFixedPt.iterate (show Function.IsFixedPt F _ from fix 1) n] at h
      exact h i S
    have hl := tendsto_atTop_ciSup (fun m n h => inc h i S) hb
    change Tendsto _ _ (𝓝 (limUnder atTop fun n : ℕ => F^[n] g i S))
    rwa [hl.limUnder_eq]
  constructor
  · have hlim : Tendsto (fun n : ℕ => F^[n] g) atTop (𝓝 (hit A B r p)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (lim i)
    apply isFixedPt_of_tendsto_iterate hlim
    apply Continuous.continuousAt
    refine continuous_pi fun i => continuous_pi fun S => continuous_finsetSum _ fun T _ => ?_
    exact continuous_const.mul ((continuous_const.mul (continuous_apply_apply i T)).add
      (continuous_const.mul (continuous_apply_apply (!i) T)))
  intro i
  constructor
  · apply tendsto_nhds_unique (lim i ∅)
    simp only [fun n => (bd n i).1]; exact tendsto_const_nhds
  · apply tendsto_nhds_unique (lim i univ)
    simp only [fun n => (bd n i).2]; exact tendsto_const_nhds

-- Observe the period-one chain just before each of the two updates. The reverse order
-- also has the Moran fixation vector, so the two phase vectors agree.
private theorem common_value (hr : 0 < r) (hc : JointlyConnected A B) {a b : ℝ}
    (ha : ∀ i, ∑ j, A.weight i j = a) (hb : ∀ i, ∑ j, B.weight i j = b)
    (hp : ∀ i, p i ∈ Set.Ioc (0 : ℝ) 1) :
    hit A B r p = fun _ S => moranFixation r (Fintype.card V) S.card := by
  let f (S : Finset V) := moranFixation r (Fintype.card V) S.card
  let g := bdMatrix B.weight r *ᵥ f
  have hf : f = fixationProbFrom (period A B r 1) :=
    funext fun S => (isothermal_fixation A B hr one_ne_zero hc ha hb S).symm
  obtain ⟨h0, h1, hA, hB⟩ := (fastest_switching_iff A B hr hc f g).mp ⟨hf, rfl⟩
  have hc' : JointlyConnected B A := by simpa only [JointlyConnected, add_comm] using hc
  have hg : g = f := by
    have hs := bdMatrix_mem_rowStochastic B.nonneg hr B.strength_pos
    have he : bdMatrix B.weight r ∅ ∅ = 1 :=
      replacementMatrix_empty_empty (sum_bdWeight hr B.strength_pos)
    have hu : bdMatrix B.weight r univ univ = 1 :=
      replacementMatrix_univ_univ (sum_bdWeight hr B.strength_pos)
    have hg0 : g ∅ = 0 := by simp [g, mulVec, dotProduct, apply_of_absorbing hs he, ite_mul, h0]
    have hg1 : g univ = 1 := by simp [g, mulVec, dotProduct, apply_of_absorbing hs hu, ite_mul, h1]
    have hrev := ((fastest_switching_iff B A hr hc' g f).mpr ⟨hg0, hg1, hB, hA⟩).1
    exact hrev.trans (funext (isothermal_fixation B A hr one_ne_zero hc' hb ha))
  rw [hg] at hA hB
  obtain ⟨hstep, hbd⟩ := hit_system A B hr hp
  apply unique hr hp hc hstep _ (fun i => ⟨(hbd i).1.trans h0.symm, (hbd i).2.trans h1.symm⟩)
  funext i S
  simp only [step, markovStep, show ∀ t x : ℝ, (1 - t) * x + t * x = x by intros; ring]
  cases i
  · exact congrFun hA S
  · exact congrFun hB S

/-- **Switching between isothermal networks.** Consider two nonnegative symmetric weighted
networks on the same nonempty finite population of size `N`, each with constant positive
weighted degree (possibly different between phases), and with connected union of positive edges.
Under birth–death updating with mutant fitness `r > 0` and resident fitness one, the fixation
probability of a uniform single mutant is the Moran value when the networks alternate in
blocks of `t ≥ 1` updates, starting on `A`. The pointwise periodic result is
`SwitchingTemporalFixation.isothermal_fixation`.

For Markov switching after each update with a probability in `(0,1]` depending only on the
current phase, either starting phase and any set of `k` mutants give the Moran value at `k`.
In particular, for a common switch probability and independent uniform initial phase and vertex,
the value is `(1 - 1/r) / (1 - (1/r)^N)` when `r ≠ 1`, and `1/N` at neutrality. The
phase-dependent extension is derived here.

Source: Jnanajyoti Bhaumik and Naoki Masuda, “Fixation probability in evolutionary dynamics
on switching temporal networks”, *Journal of Mathematical Biology* 87 (2023), 64,
<https://doi.org/10.1007/s00285-023-01987-5>. Preprint version: arXiv:2304.00170 (2023),
Theorem 2 and the definitions of amplifier, suppressor and isothermal networks,
<https://doi.org/10.48550/arXiv.2304.00170> (not read; unverified). -/
theorem isothermal (A B : Network V) (a b r : ℝ) (hr : 0 < r) (hc : JointlyConnected A B)
    (ha : ∀ i, ∑ j, A.weight i j = a) (hb : ∀ i, ∑ j, B.weight i j = b) :
    (∀ t : ℕ, 1 ≤ t → fixation A B r t = moranFixation r (Fintype.card V) 1) ∧
    (∀ p : Bool → ℝ, (∀ i, p i ∈ Set.Ioc (0 : ℝ) 1) →
      ∀ i S, hit A B r p i S = moranFixation r (Fintype.card V) S.card) ∧
    (∀ p ∈ Set.Ioc (0 : ℝ) 1, markovUniformFixation A B r p = moranFixation r (Fintype.card V) 1) ∧
    (r ≠ 1 → moranFixation r (Fintype.card V) 1 = (1 - 1/r) / (1 - (1/r) ^ Fintype.card V)) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [fixation, isothermal_fixation A B hr (Nat.ne_of_gt ht) hc ha hb, card_singleton,
      sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]
  · intro p hp i S
    exact congrFun (congrFun (common_value hr hc ha hb hp) i) S
  · intro q hq
    have h : markovFixationFrom A B r q = fun _ S => moranFixation r (Fintype.card V) S.card :=
      common_value hr hc ha hb (p := fun _ => q) (fun _ => hq)
    simp only [markovUniformFixation, h, card_singleton, sum_const, card_univ, nsmul_eq_mul]
    rw [div_eq_iff (mul_ne_zero two_ne_zero hn)]
    ring
  · intro h
    simp [moranFixation, h, one_div]

end RandomPhase
