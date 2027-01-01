/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.SwitchingTemporalFixation

/-!
# Neutral fixation on switching networks

In a neutral birth–death process on a network that switches between two weighted graphs with a
connected union, either periodically or after each step with a fixed positive probability, a single
mutant placed at a uniformly random vertex takes over a population of size `N` with probability
`1 / N`.

The periodic case is `SwitchingTemporalFixation.neutral_fixation`. For random times, consider
functions of the current network and the mutant set, and call such a function additive if on each
network it is the sum of its values at the single mutants of the set.

* At fitness one the parent and the site of each new copy are chosen independently of the types, so
  the one-step operator `markovStep` maps additive functions to additive functions. By linear
  algebra, some nonzero additive function solves the first-step equations.
* The maximum principle shows that a solution of the first-step equations is determined by its
  values at extinction and at fixation, if the union of the two networks is connected and the
  network switches with positive probability.

So the fixation probability is a multiple of that additive solution. It is therefore additive, and
its values at the `N` single mutants add up to its value `1` at fixation.

Sources: J. Bhaumik and N. Masuda, “Fixation probability in evolutionary dynamics on switching
temporal networks”, *Journal of Mathematical Biology* 87 (2023), 64,
<https://doi.org/10.1007/s00285-023-01987-5>; <https://arxiv.org/abs/2304.00170>, version 2.
-/

public section

open Finset Matrix
open Domains.Biology.Ecology.BdDbMoran
open Domains.Biology.Ecology.DeathBirthMoran (fitness replace)

namespace SwitchingTemporalFixation

variable {V : Type*} [Fintype V] [DecidableEq V]

-- The network in use: `A` for `false` and `B` for `true`.
private abbrev phase (A B : Network V) (b : Bool) : Network V := if b then B else A

-- The one-step operator `markovStep` as a linear map.
private noncomputable def step (A B : Network V) (r p : ℝ) :
    (Bool → Finset V → ℝ) →ₗ[ℝ] Bool → Finset V → ℝ where
  toFun := markovStep A B r p
  map_add' f g := by
    ext b S
    simp only [markovStep, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun T _ => by ring
  map_smul' a f := by
    ext b S
    simp only [markovStep, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun T _ => by ring

-- Comparison principle: if `0 < p ≤ 1` and the union of the networks is connected, solutions of
-- the first-step equations that are ordered at extinction and at fixation are ordered everywhere.
private theorem le_of_step_eq [Nonempty V] (A B : Network V) {r p : ℝ} (hr : 0 < r)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hc : JointlyConnected A B) {f g : Bool → Finset V → ℝ}
    (hf : step A B r p f = f) (hg : step A B r p g = g) (h0 : ∀ b, f b ∅ ≤ g b ∅)
    (h1 : ∀ b, f b univ ≤ g b univ) : f ≤ g := by
  rw [← sub_nonpos]
  set d := f - g
  have hd : step A B r p d = d := by rw [map_sub, hf, hg]
  obtain ⟨⟨c, R⟩, hM⟩ := Finite.exists_max fun x : Bool × Finset V => d x.1 x.2
  have hle (b S) : d b S ≤ d c R := hM (b, S)
  -- If a mutant at `u` can be copied to `v`, a maximal value at `S` on one network passes to
  -- `insert v S` on the other.
  have pass {b S u v} (hS : d b S = d c R) (hu : u ∈ S) (huv : 0 < (phase A B b).weight u v) :
      d (!b) (insert v S) = d c R := by
    let C := phase A B b
    have hK := bdMatrix_mem_rowStochastic C.nonneg hr C.strength_pos
    have hpos : 0 < bdMatrix C.weight r S (insert v S) :=
      (bdWeight_pos C.nonneg hr S huv).trans_le
        (le_replacementMatrix_insert (bdWeight_nonneg C.nonneg hr) hu v)
    refine (hle _ _).eq_of_not_lt fun hlt => hS.not_lt ?_
    calc d b S = ∑ T, bdMatrix C.weight r S T * ((1 - p) * d b T + p * d (!b) T) :=
          (congrFun (congrFun hd b) S).symm
      _ < ∑ T, bdMatrix C.weight r S T * d c R :=
          sum_lt_sum (fun T _ => mul_le_mul_of_nonneg_left
            (by nlinarith [hle b T, hle (!b) T, hp.1, hp.2]) (nonneg_of_mem_rowStochastic hK))
            ⟨_, mem_univ _, mul_lt_mul_of_pos_left
              (by nlinarith [hle b (insert v S), hp.1, hp.2]) hpos⟩
      _ = d c R := by rw [← sum_mul, sum_row_of_mem_rowStochastic hK, one_mul]
  -- So it passes to larger and larger mutant sets, and finally to fixation.
  have grow (S : Finset V) : S.Nonempty → ∀ b, d b S = d c R → d c R ≤ 0 := by
    induction S using WellFoundedGT.induction with
    | ind S ih =>
      intro hne b hS
      by_cases hU : S = univ
      · exact hS ▸ hU ▸ sub_nonpos.mpr (h1 b)
      obtain ⟨u, hu, v, hv, huv⟩ :=
        exists_pos_of_connected (A.symm.add B.symm) hc hne.ne_empty hU
      have hor : 0 < (phase A B b).weight u v ∨ 0 < (phase A B !b).weight u v := by
        by_contra! h
        rw [Matrix.add_apply] at huv
        cases b <;> simp [phase] at h <;> linarith
      rcases hor with h | h
      · exact ih _ (ssubset_insert hv) (insert_nonempty _ _) _ (pass hS hu h)
      -- The edge that leaves `S` belongs to the other network: first copy `u` to some `j`.
      · obtain ⟨j, -, hj⟩ := (sum_pos_iff_of_nonneg fun j _ => (phase A B b).nonneg u j).mp
          ((phase A B b).strength_pos u)
        have hj' := pass hS hu hj
        by_cases hjS : j ∈ S
        · rw [insert_eq_of_mem hjS] at hj'
          exact ih _ (ssubset_insert hv) (insert_nonempty _ _) _ (pass hj' hu h)
        · exact ih _ (ssubset_insert hjS) (insert_nonempty _ _) _ hj'
  intro b S
  refine (hle b S).trans ?_
  rcases R.eq_empty_or_nonempty with rfl | hR
  · exact sub_nonpos.mpr (h0 c)
  · exact grow R hR c rfl

private theorem eq_of_step_eq [Nonempty V] (A B : Network V) {r p : ℝ} (hr : 0 < r)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hc : JointlyConnected A B) {f g : Bool → Finset V → ℝ}
    (hf : step A B r p f = f) (hg : step A B r p g = g) (h0 : ∀ b, f b ∅ = g b ∅)
    (h1 : ∀ b, f b univ = g b univ) : f = g :=
  le_antisymm (le_of_step_eq A B hr hp hc hf hg (fun b => (h0 b).le) fun b => (h1 b).le)
    (le_of_step_eq A B hr hp hc hg hf (fun b => (h0 b).ge) fun b => (h1 b).ge)

-- After fixation only the network changes.
private theorem step_univ [Nonempty V] (A B : Network V) {r : ℝ} (hr : 0 < r) (p : ℝ)
    (f : Bool → Finset V → ℝ) (b : Bool) :
    step A B r p f b univ = (1 - p) * f b univ + p * f (!b) univ := by
  have hK := bdMatrix_mem_rowStochastic (phase A B b).nonneg hr (phase A B b).strength_pos
  have h (T : Finset V) := Matrix.apply_of_absorbing hK
    (replacementMatrix_univ_univ (sum_bdWeight hr (phase A B b).strength_pos)) T
  change ∑ T, bdMatrix (phase A B b).weight r univ T * _ = _
  simp [h]

-- At fitness one the parent and the site of a copy are chosen independently of the types, so one
-- update maps functions that are additive in the mutant set to such functions.
private theorem exists_sum_bdMatrix_mul_sum (A : Network V) (c : V → ℝ) : ∃ κ : V → ℝ, ∀ S,
    ∑ T, bdMatrix A.weight 1 S T * ∑ x ∈ T, c x = ∑ x ∈ S, κ x := by
  let q := bdWeight A.weight 1 ∅
  let g (u v x : V) : ℝ := (if x = v then 0 else c x) + if x = u then c v else 0
  have hq (S : Finset V) (u v : V) : bdWeight A.weight 1 S u v = q u v := by
    simp [q, bdWeight, fitness]
  have hg (S : Finset V) (u v : V) : ∑ x ∈ replace S u v, c x = ∑ x ∈ S, g u v x := by
    have hv : ∑ x ∈ S, (if x = v then 0 else c x) = ∑ x ∈ S.erase v, c x := by
      rw [← filter_ne', sum_filter]
      exact sum_congr rfl fun x _ => by by_cases h : x = v <;> simp [h]
    rw [sum_add_distrib, hv, sum_ite_eq' S u fun _ => c v]
    by_cases hu : u ∈ S
    · simp [replace, hu, ← insert_erase_eq_insert, add_comm]
    · simp [replace, hu]
  refine ⟨fun x => ∑ u, ∑ v, q u v * g u v x, fun S => ?_⟩
  rw [bdMatrix, sum_replacementMatrix_mul]
  simp only [hq, hg, mul_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun u _ => sum_comm

-- The function `(b, S) ↦ ∑ x ∈ S, c b x`, which is additive in the mutant set.
private def additive : (Bool → V → ℝ) →ₗ[ℝ] Bool → Finset V → ℝ where
  toFun c b S := ∑ x ∈ S, c b x
  map_add' c d := by ext; simp [sum_add_distrib]
  map_smul' a c := by ext; simp [mul_sum]

private theorem additive_step (A B : Network V) (p : ℝ) (c : Bool → V → ℝ) :
    additive (fun b x => step A B 1 p (additive c) b {x}) = step A B 1 p (additive c) := by
  ext b S
  obtain ⟨κ, hκ⟩ := exists_sum_bdMatrix_mul_sum (phase A B b)
    fun x => (1 - p) * c b x + p * c (!b) x
  have h (S : Finset V) : step A B 1 p (additive c) b S = ∑ x ∈ S, κ x := by
    rw [← hκ]
    simp [step, markovStep, additive, sum_add_distrib, mul_sum]
  rw [h]
  exact sum_congr rfl fun x _ => (h {x}).trans (sum_singleton κ x)

-- An additive solution of the first-step equations with the value `1` at fixation.
private theorem exists_additive_solution [Nonempty V] (A B : Network V) {p : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hc : JointlyConnected A B) : ∃ c : Bool → V → ℝ,
    step A B 1 p (additive c) = additive c ∧ ∀ b, additive c b univ = 1 := by
  let R : (Bool → V → ℝ) →ₗ[ℝ] Bool → V → ℝ :=
    { toFun := fun c b x => step A B 1 p (additive c) b {x}
      map_add' := fun c d => by simp only [map_add]; rfl
      map_smul' := fun a c => by simp only [map_smul]; rfl }
  have hR (c : Bool → V → ℝ) : additive (R c) = step A B 1 p (additive c) := additive_step A B p c
  -- `R c - c` has total mass zero, so `R - id` is not surjective, and hence not injective.
  obtain ⟨c, hc0, hRc⟩ : ∃ c, c ≠ 0 ∧ R c = c := by
    by_contra! h
    let D : (Bool → V → ℝ) →ₗ[ℝ] Bool → V → ℝ := R - LinearMap.id
    have hinj : Function.Injective D := (injective_iff_map_eq_zero D).mpr fun c hz => by
      by_contra h0
      exact h c h0 (sub_eq_zero.mp hz)
    obtain ⟨d, hd⟩ := LinearMap.injective_iff_surjective.mp hinj fun _ _ => 1
    have hmass (b : Bool) :
        (1 - p) * additive d b univ + p * additive d (!b) univ - additive d b univ =
          Fintype.card V := by
      have h := congrFun (congrFun (congrArg additive (show R d - d = _ from hd)) b) univ
      rw [map_sub, hR, Pi.sub_apply, Pi.sub_apply, step_univ A B one_pos] at h
      exact h.trans (by simp [additive])
    have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have h0 := hmass false
    have h1 := hmass true
    simp only [Bool.not_false, Bool.not_true] at h0 h1
    linarith
  have hsol : step A B 1 p (additive c) = additive c := by rw [← hR, hRc]
  -- Its value `s` at fixation is the same on both networks, and is not zero by uniqueness.
  obtain ⟨s, hs⟩ : ∃ s, ∀ b, additive c b univ = s := by
    refine ⟨additive c false univ, fun b => ?_⟩
    have h := congrFun (congrFun hsol true) univ
    rw [step_univ A B one_pos, Bool.not_true] at h
    cases b
    · rfl
    · exact mul_left_cancel₀ hp.1.ne' (by linarith)
  have hs0 : s ≠ 0 := by
    rintro rfl
    have h := eq_of_step_eq A B one_pos hp hc hsol (map_zero _) (fun b => by simp [additive]) hs
    exact hc0 (funext fun b => funext fun x => by
      simpa [additive] using congrFun (congrFun h b) {x})
  exact ⟨s⁻¹ • c, by rw [map_smul, map_smul, hsol], fun b => by
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, hs, smul_eq_mul, inv_mul_cancel₀ hs0]⟩

/-- **Neutral fixation probability on switching temporal networks.** The individuals of a
population occupy the vertices of a finite nonempty set `V`, one at each vertex; let `N = |V|`.
Let `A` and `B` be two networks on `V`: each has symmetric nonnegative edge weights, and in each of
them every vertex has positive total weight (a vertex may have a loop). In one time step an
individual is chosen to reproduce with probability proportional to its fitness, and its offspring
replaces the individual at a vertex chosen with probability proportional to the weight of the edge
to it. Mutants and residents both have fitness `1`. Suppose that the graph whose edges have
positive weight in `A` or in `B` is connected. Then a single mutant placed at a uniformly random
vertex takes over the whole population with probability `1 / N`, in both of these cases:

* the network alternates between `A` and `B` every `t` time steps, starting with `A`, for an
  integer `t ≥ 1` (`fixation A B 1 t`);
* the network switches at random times: after each time step it is exchanged for the other one with
  probability `p`, where `0 < p ≤ 1`, and it starts as `A` (`b = false`) or as `B` (`b = true`)
  (`markovFixationFrom A B 1 p b`).

The networks may be irregular, and neither of them needs to be connected. Nothing is claimed for a
mutant placed at a given vertex.

Sources: J. Bhaumik and N. Masuda, *J. Math. Biol.* 87 (2023), 64, Theorem 1 and Eq. (8) for
switching every `t` steps, and §3.4, Eqs. (18), (20)–(22), for the model of switching at random
times. -/
theorem neutral_fixation_periodic_and_markov [Nonempty V] (A B : Network V)
    (hc : JointlyConnected A B) :
    (∀ t : ℕ, 1 ≤ t → fixation A B 1 t = 1 / (Fintype.card V : ℝ)) ∧
      ∀ p ∈ Set.Ioc (0 : ℝ) 1, ∀ b : Bool,
        (∑ v : V, markovFixationFrom A B 1 p b {v}) / Fintype.card V =
          1 / (Fintype.card V : ℝ) := by
  refine ⟨fun t ht => neutral_fixation A B (Nat.one_le_iff_ne_zero.mp ht) hc, fun p hp b => ?_⟩
  obtain ⟨c, hsol, h1⟩ := exists_additive_solution A B hp hc
  obtain ⟨⟨-, hb, hφ⟩, -⟩ := (markov_fixation_system A B one_pos ⟨hp.1.le, hp.2⟩).1
  have h : markovFixationFrom A B 1 p = additive c :=
    eq_of_step_eq A B one_pos hp hc hφ hsol (fun b => (hb b).1.trans (by simp [additive]))
      fun b => (hb b).2.trans (h1 b).symm
  rw [h, ← h1 b]
  simp [additive]

end SwitchingTemporalFixation
