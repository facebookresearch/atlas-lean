/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.BdDbMoran
public import MathlibExt.Probability.MarkovChain.SwitchingAbsorption
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Birth–death fixation on periodically switching weighted networks

The chain is observed just before a block on the first graph. The order of the two transition
matrices matters, even when both dwell times are one. At neutrality individual founder lineages
need not have the same chance to fix; it is their *uniform average* that is independent of the
network. The empirical classifications of specific networks are not assumptions or theorems here.

Sources: J. Bhaumik and N. Masuda, “Fixation probability in evolutionary dynamics on switching
temporal networks”, *Journal of Mathematical Biology* 87 (2023), 64,
<https://doi.org/10.1007/s00285-023-01987-5>; <https://arxiv.org/abs/2304.00170>, version 2.
-/

@[expose] public section

open Filter Finset Matrix Topology
open Domains.Biology.Ecology.BdDbMoran
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation moranFixation_self)

namespace SwitchingTemporalFixation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A static network is a symmetric nonnegative matrix of edge weights on a finite vertex set,
with strictly positive weighted degree at every vertex. Reproduction at `u` chooses `v` with
probability `weight u v / ∑ j, weight u j`. A vertex that can only copy itself may have a self-loop.

Sources: J. Bhaumik and N. Masuda, *J. Math. Biol.* 87 (2023), 64, §2 and Eqs. (1)–(3). -/
structure Network (V : Type*) [Fintype V] where
  weight : Matrix V V ℝ
  nonneg : ∀ i j, 0 ≤ weight i j
  symm : weight.IsSymm
  strength_pos : ∀ i, 0 < ∑ j, weight i j

/-- The transition matrix from one start of the first phase to the next is `Aʳᵗ Bʳᵗ`, where
`Aʳ` and `Bʳ` denote the birth–death matrices at relative mutant fitness `r` on weighted networks
`A,B` on the same finite vertex set. There are `t` reproduction events in *each* phase, with
`A` first. For a nonempty population, `r > 0` and `t > 0` this is the stochastic period matrix;
`t = 0` gives the identity, and for other real fitness values division is totalized.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, §3.2, Eqs. (5)–(7). -/
noncomputable def period (A B : Network V) (r : ℝ) (t : ℕ) : Matrix (Finset V) (Finset V) ℝ :=
  bdMatrix A.weight r ^ t * bdMatrix B.weight r ^ t

/-- For two weighted networks on the same finite vertex set of size `N`, the uniform-singleton
fixation value is `∑ᵢ limₖ (Pᵏ)({i}, V) / N`, where `P` is the period matrix with `t` updates
on `A` and then `t` on `B`. For `N > 0`, `r > 0` and `t > 0` this is the eventual probability
of all mutants when a single mutant is placed uniformly at the start of the first block.
The definition is total, with `limUnder` and Lean's zero-denominator convention elsewhere.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, §3.2, Eqs. (7)–(8). -/
noncomputable def fixation (A B : Network V) (r : ℝ) (t : ℕ) : ℝ :=
  (∑ v : V, fixationProbFrom (period A B r t) {v}) / Fintype.card V

private noncomputable abbrev K (A : Network V) (r : ℝ) := bdMatrix A.weight r

private theorem stoch [Nonempty V] (A : Network V) {r : ℝ} (hr : 0 < r) :
    K A r ∈ rowStochastic ℝ (Finset V) := bdMatrix_mem_rowStochastic A.nonneg hr A.strength_pos

private theorem atFull [Nonempty V] (A : Network V) {r : ℝ} (hr : 0 < r) :
    K A r univ univ = 1 := replacementMatrix_univ_univ (sum_bdWeight hr A.strength_pos)

private theorem atEmpty [Nonempty V] (A : Network V) {r : ℝ} (hr : 0 < r) :
    K A r ∅ ∅ = 1 := replacementMatrix_empty_empty (sum_bdWeight hr A.strength_pos)

private theorem periodAbs [Nonempty V] (A B : Network V) {r : ℝ} (hr : 0 < r) (t : ℕ)
    {z : Finset V} (ha : K A r z z = 1) (hb : K B r z z = 1) : period A B r t z z = 1 := by
  simp [period, Matrix.mul_apply, pow_apply_of_absorbing (stoch A hr) ha,
    pow_apply_of_absorbing (stoch B hr) hb, ite_mul]

/-- Two weighted networks on the same finite vertex set are jointly connected when the
undirected graph of strictly positive entries of the sum of their weight matrices is connected.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, §4.3 (connected aggregate). -/
abbrev JointlyConnected (A B : Network V) : Prop :=
  (SimpleGraph.fromRel fun i j => 0 < (A.weight + B.weight) i j).Connected

private theorem joinPos {P Q : Matrix (Finset V) (Finset V) ℝ}
    (hp : P ∈ rowStochastic ℝ _) (hq : Q ∈ rowStochastic ℝ _) {S T U : Finset V}
    (hs : 0 < P S T) (ht : 0 < Q T U) : 0 < (P * Q) S U :=
  (mul_pos hs ht).trans_le (single_le_sum (f := fun i => P S i * Q i U)
    (fun _ _ => mul_nonneg (nonneg_of_mem_rowStochastic hp) (nonneg_of_mem_rowStochastic hq))
    (mem_univ T))

-- A nonempty mutant set can avoid shrinking for any prescribed number of updates. If a
-- designated edge crosses its cut, it can strictly grow in the first update and then avoid losses.
private theorem keep [Nonempty V] (A : Network V) {r : ℝ} (hr : 0 < r) (t : ℕ)
    {S : Finset V} (hne : S.Nonempty) : ∃ T, S ⊆ T ∧ 0 < (K A r ^ t) S T := by
  induction t generalizing S with
  | zero => exact ⟨S, le_rfl, by simp⟩
  | succ t ih =>
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg fun j _ => A.nonneg i j).mp (A.strength_pos i)
    have hstep := (bdWeight_pos A.nonneg hr S hj).trans_le
      (le_replacementMatrix_insert (bdWeight_nonneg A.nonneg hr) hi j)
    obtain ⟨T, hT, ht⟩ := ih (insert_nonempty j S)
    refine ⟨T, (subset_insert j S).trans hT, ?_⟩
    rw [pow_succ']
    exact joinPos (stoch A hr) (pow_mem (stoch A hr) t) hstep ht

private theorem grow [Nonempty V] (A : Network V) {r : ℝ} (hr : 0 < r) {t : ℕ} (ht : t ≠ 0)
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) (h : 0 < A.weight u v) :
    ∃ T, S ⊂ T ∧ 0 < (K A r ^ t) S T := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  have hstep := (bdWeight_pos A.nonneg hr S h).trans_le
    (le_replacementMatrix_insert (bdWeight_nonneg A.nonneg hr) hu v)
  obtain ⟨T, hT, hk⟩ := keep A hr s (insert_nonempty v S)
  refine ⟨T, lt_of_lt_of_le (ssubset_insert hv) hT, ?_⟩
  rw [pow_succ']
  exact joinPos (stoch A hr) (pow_mem (stoch A hr) s) hstep hk

private theorem reach [Nonempty V] (A B : Network V) {r : ℝ} (hr : 0 < r)
    {t : ℕ} (ht : t ≠ 0) (hc : JointlyConnected A B) (S : Finset V) (hne : S ≠ ∅) :
    ∃ n : ℕ, 0 < (period A B r t ^ n) S univ := by
  have pa := pow_mem (stoch A hr) t
  have pb := pow_mem (stoch B hr) t
  have pc : period A B r t ∈ rowStochastic ℝ _ := mul_mem pa pb
  by_cases hU : S = univ
  · exact ⟨0, by simp [hU]⟩
  obtain ⟨u, hu, v, hv, h⟩ := exists_pos_of_connected (A.symm.add B.symm) hc hne hU
  have hstep : ∃ T, S ⊂ T ∧ 0 < period A B r t S T := by
    by_cases ha : 0 < A.weight u v
    · obtain ⟨U, hU', hs⟩ := grow A hr ht hu hv ha
      obtain ⟨T, hT, hp⟩ := keep B hr t ⟨u, hU'.le hu⟩
      exact ⟨T, lt_of_lt_of_le hU' hT, joinPos pa pb hs hp⟩
    · have hb : 0 < B.weight u v := by change 0 < A.weight u v + B.weight u v at h; linarith
      obtain ⟨U, hSU, hA⟩ := keep A hr t (nonempty_iff_ne_empty.mpr hne)
      by_cases he : S = U
      · subst U
        obtain ⟨T, hST, hB⟩ := grow B hr ht hu hv hb
        exact ⟨T, hST, joinPos pa pb hA hB⟩
      · obtain ⟨T, hUT, hB⟩ := keep B hr t ⟨u, hSU hu⟩
        exact ⟨T, lt_of_lt_of_le (lt_of_le_of_ne hSU he) hUT, joinPos pa pb hA hB⟩
  obtain ⟨T, hST, hp⟩ := hstep
  obtain ⟨k, hk⟩ := reach A B hr ht hc T (nonempty_iff_ne_empty.mp ⟨u, hST.le hu⟩)
  exact ⟨k + 1, by rw [pow_succ']; exact joinPos pc (pow_mem pc k) hp hk⟩
termination_by Fintype.card V - S.card
decreasing_by have := card_lt_card hST; have := card_le_univ T; omega

/-- On two symmetric nonnegative weighted graphs on the same finite nonempty population, with
positive vertex strengths, connected union of positive edges, fitness `r > 0` and dwell time
`t > 0`, the fixation vector at the start of phase one is precisely the unique solution of
`x(∅) = 0`, `x(V) = 1`, `T₁ᵗ T₂ᵗ x = x`. Its entries are limits of probabilities, not just
formal solutions of an eigenvector equation.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, §3.2, Eqs. (5)–(8). -/
theorem fixation_system_iff [Nonempty V] (A B : Network V) {r : ℝ} (hr : 0 < r)
    {t : ℕ} (ht : t ≠ 0) (hc : JointlyConnected A B) (f : Finset V → ℝ) :
    f = fixationProbFrom (period A B r t) ↔
      f ∅ = 0 ∧ f univ = 1 ∧ period A B r t *ᵥ f = f := by
  let P := period A B r t
  have hs : P ∈ rowStochastic ℝ _ := mul_mem (pow_mem (stoch A hr) t) (pow_mem (stoch B hr) t)
  have he := periodAbs A B hr t (atEmpty A hr) (atEmpty B hr)
  have hz := periodAbs A B hr t (atFull A hr) (atFull B hr)
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty : (univ : Finset V).Nonempty).ne_empty.symm
  constructor
  · rintro rfl
    exact ⟨limUnder_pow_apply_eq_zero_of_absorbing hs he hne,
      limUnder_pow_apply_self_of_absorbing hs hz, funext fun S =>
        (limUnder_pow_apply_eq_sum_of_absorbing hs hz S).symm⟩
  · rintro ⟨h0, h1, hf⟩
    apply funext
    intro S
    symm
    apply limUnder_pow_apply_eq_of_harmonic hs (B := {∅, univ}) _ _ (by simp) _ h1 _ S
    · intro b hb
      rcases (show b = ∅ ∨ b = univ by simpa using hb) with rfl | rfl <;> assumption
    · intro y hy
      obtain ⟨k, hk⟩ := reach A B hr ht hc y (fun h => hy (by simp [h]))
      exact ⟨k, univ, by simp, hk⟩
    · exact fun y _ => (congrFun hf y).symm
    · intro b hb hbz
      have : b = ∅ ∨ b = univ := by simpa using hb
      simpa [this.resolve_right hbz] using h0

/-- At the fastest discrete switching rate, one birth–death update on each of `A,B`, the
fixation values for a nonempty finite population, positive fitness and positive strengths on
symmetric nonnegative graphs with connected union are exactly the two phase vectors satisfying
`x = T₁ y`, `y = T₂ x` and the zero and one boundary values on `x`. Here `y` is observed just
before the `B` update. No time-averaged adjacency matrix enters these equations.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, Eqs. (5)–(7) with τ = 1;
§4.1 distinguishes this case from the aggregate network. -/
theorem fastest_switching_iff [Nonempty V] (A B : Network V) {r : ℝ} (hr : 0 < r)
    (hc : JointlyConnected A B) (x y : Finset V → ℝ) :
    (x = fixationProbFrom (period A B r 1) ∧ y = bdMatrix B.weight r *ᵥ x) ↔
      x ∅ = 0 ∧ x univ = 1 ∧ bdMatrix A.weight r *ᵥ y = x ∧ bdMatrix B.weight r *ᵥ x = y := by
  rw [fixation_system_iff A B hr one_ne_zero hc, period, pow_one, pow_one, ← mulVec_mulVec]
  constructor
  · rintro ⟨⟨h0, h1, h⟩, rfl⟩
    exact ⟨h0, h1, h, rfl⟩
  · rintro ⟨h0, h1, h, rfl⟩
    exact ⟨⟨h0, h1, h⟩, rfl⟩

/-- If the first nonnegative symmetric weighted graph is connected, both networks on the same
nonempty finite population have positive strengths, and `r > 0`, then as the deterministic dwell
time tends to infinity the uniform single-mutant fixation probability at the start of the first
block tends to the static first graph's uniform fixation probability. The second graph need
not be connected.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, §4.1, discussion of Fig. 2(c). -/
theorem slow_switching [Nonempty V] (A B : Network V) {r : ℝ} (hr : 0 < r)
    (hc : (SimpleGraph.fromRel fun i j => 0 < A.weight i j).Connected) :
    Tendsto (fixation A B r) atTop
      (𝓝 ((∑ v : V, fixationProbFrom (bdMatrix A.weight r) {v}) / Fintype.card V)) := by
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro v _
  apply tendsto_absorption_of_long_first_block (stoch A hr) (stoch B hr)
    (e := ∅) univ_nonempty.ne_empty.symm (atEmpty A hr) (atFull A hr) (atEmpty B hr) (atFull B hr)
  intro S hS _
  obtain ⟨k, hk⟩ := exists_pow_pos_univ (bdWeight_nonneg A.nonneg hr)
    (sum_bdWeight hr A.strength_pos) (fun T h0 hU => by
      obtain ⟨u, hu, w, hw, hp⟩ := exists_pos_of_connected A.symm hc h0 hU
      exact ⟨u, hu, w, hw, bdWeight_pos A.nonneg hr T hp⟩) hS
  exact ⟨k, Or.inr hk⟩

private theorem fixed_pow {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    {f : X → ℝ} (h : M *ᵥ f = f) (n : ℕ) : M ^ n *ᵥ f = f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, ih]

private theorem regular_fixed [Nonempty V] (A : Network V) {a r : ℝ}
    (ha : ∀ i, ∑ j, A.weight i j = a) (hr : 0 < r) :
    K A r *ᵥ (fun S => moranFixation r (Fintype.card V) S.card) =
      fun S => moranFixation r (Fintype.card V) S.card := by
  funext S
  apply sum_replacementMatrix_mul_eq_of_cut (sum_bdWeight hr A.strength_pos)
  intro u hu v hv
  by_cases h : r = 1
  · subst r
    simp only [moranFixation, ite_true]
    linear_combination (1 / (Fintype.card V : ℝ)) * (bd_cut_card A.symm ha hu hv)
  · simp only [moranFixation, h, ite_false]
    linear_combination -(1 / (1 - r⁻¹ ^ Fintype.card V)) * (bd_cut A.symm ha hr hu hv)

/-- For two symmetric nonnegative networks on the same nonempty finite population with
positive strengths and connected union, suppose each graph has constant vertex strength
(the two constants may differ). For every positive fitness `r`, positive dwell time `t` and
initial set `S`, fixation has the Moran value: `|S|/N` if `r = 1` and
`(1 - r⁻¹ ^ |S|)/(1 - r⁻¹ ^ N)` otherwise. In particular the singleton value is independent
of its location. This does not say the holding probabilities agree across the two phases.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, Theorem 2, Remark 3 and Eq. (24);
the statement for an arbitrary initial mutant set follows by the same cut-balance argument. -/
theorem isothermal_fixation [Nonempty V] (A B : Network V) {r : ℝ} (hr : 0 < r)
    {t : ℕ} (ht : t ≠ 0) (hc : JointlyConnected A B) {a b : ℝ}
    (ha : ∀ i, ∑ j, A.weight i j = a) (hb : ∀ i, ∑ j, B.weight i j = b) (S : Finset V) :
    fixationProbFrom (period A B r t) S = moranFixation r (Fintype.card V) S.card := by
  let f (T : Finset V) := moranFixation r (Fintype.card V) T.card
  have h : f = fixationProbFrom (period A B r t) := (fixation_system_iff A B hr ht hc f).mpr
    ⟨by simp [f], by simp [f, moranFixation_self hr Fintype.card_ne_zero], by
      change (K A r ^ t * K B r ^ t) *ᵥ f = f
      rw [← mulVec_mulVec, fixed_pow (regular_fixed B hb hr) t,
        fixed_pow (regular_fixed A ha hr) t]⟩
  exact (congrFun h S).symm

private def mark (w : V) (S : Finset V) : ℝ := if w ∈ S then 1 else 0

-- At neutrality reproduction is independent of the types. Observing site w after a copy
-- therefore amounts to observing one of the original sites, selected independently of the types.
private def PreservesMarginals (M : Matrix (Finset V) (Finset V) ℝ) : Prop :=
  ∀ L : (Finset V → ℝ) →ₗ[ℝ] ℝ, (∀ w, L (mark w) = 1) → ∀ w, L (M *ᵥ mark w) = 1

private theorem preserves_mul {M N : Matrix (Finset V) (Finset V) ℝ}
    (hM : PreservesMarginals M) (hN : PreservesMarginals N) : PreservesMarginals (M * N) := by
  intro L hL w
  rw [← mulVec_mulVec]
  exact hN (L.comp M.mulVecLin) (hM L hL) w

private theorem preserves_pow {M : Matrix (Finset V) (Finset V) ℝ}
    (h : PreservesMarginals M) (n : ℕ) : PreservesMarginals (M ^ n) := by
  induction n with
  | zero => intro L hL w; simpa using hL w
  | succ n ih => rw [pow_succ]; exact preserves_mul ih h

private theorem neutral_preserves [Nonempty V] (A : Network V) : PreservesMarginals (K A 1) := by
  intro L hL w
  let p := bdWeight A.weight 1 (∅ : Finset V)
  have indep (S : Finset V) (u v : V) : bdWeight A.weight 1 S u v = p u v := by
    simp [p, bdWeight, Domains.Biology.Ecology.DeathBirthMoran.fitness]
  have hcopy (S : Finset V) (u v : V) :
      mark w (Domains.Biology.Ecology.DeathBirthMoran.replace S u v) =
      mark (if w = v then u else w) S := by
    by_cases a : w = v <;> by_cases b : u ∈ S <;>
      simp [mark, Domains.Biology.Ecology.DeathBirthMoran.replace, a, b, Finset.mem_erase]
  have h : K A 1 *ᵥ mark w = ∑ u, ∑ v, p u v • mark (if w = v then u else w) := by
    funext S
    change (∑ T, replacementMatrix (bdWeight A.weight 1) S T * mark w T) = _
    simp only [sum_replacementMatrix_mul, indep, hcopy, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [h]
  simp only [map_sum, map_smul, hL, smul_eq_mul, mul_one]
  exact sum_bdWeight one_pos A.strength_pos ∅

/-- At neutral fitness, both weighted networks may be irregular: on a nonempty finite population
with symmetric nonnegative weights, positive vertex strengths, connected union and a positive
deterministic dwell time, the eventual fixation probability for one *uniformly placed* mutant
is `1/N`. No claim of `1/N` is made for a specified initial vertex.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, Theorem 1 and Eq. (8). -/
theorem neutral_fixation [Nonempty V] (A B : Network V) {t : ℕ} (ht : t ≠ 0)
    (hc : JointlyConnected A B) : fixation A B 1 t = 1 / (Fintype.card V : ℝ) := by
  let P := period A B 1 t
  let L : (Finset V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ i : V, f {i}
      map_add' := fun f g => by simp [sum_add_distrib]
      map_smul' := fun a f => by simp [mul_sum] }
  have hL (v : V) : L (mark v) = 1 := by simp [L, mark]
  have hp : PreservesMarginals P :=
    preserves_mul (preserves_pow (neutral_preserves A) t) (preserves_pow (neutral_preserves B) t)
  have hs : P ∈ rowStochastic ℝ _ :=
    mul_mem (pow_mem (stoch A one_pos) t) (pow_mem (stoch B one_pos) t)
  let w : V := Classical.choice ‹Nonempty V›
  have hlim (i : V) : Tendsto (fun n : ℕ => (P ^ n *ᵥ mark w) {i}) atTop
      (𝓝 (fixationProbFrom P {i})) := by
    apply tendsto_pow_mulVec_of_absorbing_pair hs (e := ∅) univ_nonempty.ne_empty.symm
      (periodAbs A B one_pos t (atEmpty A one_pos) (atEmpty B one_pos))
      (periodAbs A B one_pos t (atFull A one_pos) (atFull B one_pos))
    · intro S hS _
      obtain ⟨k, hk⟩ := reach A B one_pos ht hc S hS
      exact ⟨k, Or.inr hk⟩
    · intro n S; unfold mark; split <;> constructor <;> norm_num
    · intro n; simp [mark]
    · intro n; simp [mark]
  have hsum := tendsto_finsetSum (univ : Finset V) (fun i _ => hlim i)
  have hone (n : ℕ) : (∑ i : V, (P ^ n *ᵥ mark w) {i}) = 1 := preserves_pow hp n L hL w
  simp only [hone] at hsum
  have heq := tendsto_nhds_unique hsum (tendsto_const_nhds (x := (1 : ℝ)))
  exact congrArg (fun a : ℝ => a / Fintype.card V) heq

/-- In the stochastic-switching model on two weighted networks, a row of the backward operator
first updates the mutant set using the current network (`false` for `A`, `true` for `B`), then
switches the phase with probability `p`. Thus the continuation at the new set `T` is
`(1-p) f(b,T) + p f(!b,T)`. This is a stochastic expectation for a finite nonempty population,
positive relative mutant fitness `r` and `0 ≤ p ≤ 1`; outside these conditions it is just a sum.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, §3.4, Eq. (18). -/
noncomputable def markovStep (A B : Network V) (r p : ℝ) (f : Bool → Finset V → ℝ)
    (b : Bool) (S : Finset V) : ℝ := ∑ T, bdMatrix (if b then B else A).weight r S T *
      ((1 - p) * f b T + p * f (!b) T)

/-- For two stochastic-switching phases on a finite population, the fixation value from phase
`b` and mutant set `S` is the limit of the `n`-step backward operator on the indicator of the
all-mutant set. For a nonempty population with positive fitness and `p ∈ [0,1]`, these iterates
are the probabilities of fixation by time `n` and converge; elsewhere `limUnder` is total.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, §3.4, Eqs. (18), (20)–(22). -/
noncomputable def markovFixationFrom (A B : Network V) (r p : ℝ) (b : Bool) (S : Finset V) : ℝ :=
  limUnder atTop fun n : ℕ => (markovStep A B r p)^[n] (fun _ T => if T = univ then 1 else 0) b S

/-- On two symmetric nonnegative weighted networks with positive strengths on the same nonempty
finite population, positive mutant fitness, and switching probability `p ∈ [0,1]`, the two-phase
fixation vector is the *least nonnegative solution* of the linear first-step equations, with
value zero at extinction and one at fixation in either phase. This characterization works even
if the network is disconnected or `p = 0`, when other solutions need not be excluded by the
two boundary values alone.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, §3.4, Eqs. (18), (20)–(22);
least-solution characterization and the upper bound of one follow by finite-horizon iteration. -/
theorem markov_fixation_system [Nonempty V] (A B : Network V) {r p : ℝ} (hr : 0 < r)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {f : Bool → Finset V → ℝ | 0 ≤ f ∧ (∀ b, f b ∅ = 0 ∧ f b univ = 1) ∧
      markovStep A B r p f = f} (markovFixationFrom A B r p) ∧
        (∀ b S, markovFixationFrom A B r p b S ≤ 1) := by
  let F := markovStep A B r p
  let g : Bool → Finset V → ℝ := fun _ T => if T = univ then 1 else 0
  let f (n : ℕ) := F^[n] g
  have next (n : ℕ) : f (n+1) = F (f n) := Function.iterate_succ_apply' F n g
  have monoF : Monotone F := by
    intro u v h b S
    apply sum_le_sum
    intro T _
    apply mul_le_mul_of_nonneg_left _ (nonneg_of_mem_rowStochastic (stoch (if b then B else A) hr))
    exact add_le_add (mul_le_mul_of_nonneg_left (h b T) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (h (!b) T) hp.1)
  have constF (c : ℝ) : F (fun _ _ => c) = fun _ _ => c := by
    funext b S
    simp only [F, markovStep, show (1-p)*c + p*c = c by ring, ← sum_mul,
      sum_row_of_mem_rowStochastic (stoch (if b then B else A) hr), one_mul]
  have bounds (n : ℕ) : (fun _ _ => (0 : ℝ)) ≤ f n ∧ f n ≤ fun _ _ => 1 := by
    induction n with
    | zero => constructor <;> intro b S <;> simp [f, g] <;> split <;> norm_num
    | succ n ih =>
      rw [next]
      exact ⟨by simpa only [constF] using monoF ih.1, by simpa only [constF] using monoF ih.2⟩
  have boundary (n : ℕ) (b : Bool) : f n b ∅ = 0 ∧ f n b univ = 1 := by
    induction n generalizing b with
    | zero => simp [f, g, univ_nonempty.ne_empty.symm]
    | succ n ih =>
      rw [next]
      constructor
      · simp [F, markovStep, apply_of_absorbing (stoch (if b then B else A) hr)
          (atEmpty (if b then B else A) hr), ite_mul, (ih _).1]
      · simp [F, markovStep, apply_of_absorbing (stoch (if b then B else A) hr)
          (atFull (if b then B else A) hr), ite_mul, (ih _).2]
  have inc : Monotone f := monotone_nat_of_le_succ (by
    intro n
    induction n with
    | zero =>
      intro b S
      by_cases h : S = univ
      · subst S; rw [(boundary 0 b).2, (boundary 1 b).2]
      · simpa [f, g, h] using (bounds 1).1 b S
    | succ n ih =>
      calc f (n + 1) = F (f n) := next n
        _ ≤ F (f (n + 1)) := monoF ih
        _ = f (n + 2) := (next (n + 1)).symm)
  have lim (b : Bool) (S : Finset V) : Tendsto (fun n => f n b S) atTop
      (𝓝 (markovFixationFrom A B r p b S)) := by
    have upper : BddAbove (Set.range fun n => f n b S) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (bounds n).2 b S
    have l := tendsto_atTop_ciSup (fun m n h => inc h b S) upper
    change Tendsto (fun n => f n b S) atTop (𝓝 (limUnder atTop fun n => f n b S))
    rwa [l.limUnder_eq]
  have least (u : Bool → Finset V → ℝ) (hu : 0 ≤ u)
      (hb : ∀ b, u b ∅ = 0 ∧ u b univ = 1) (hF : F u = u) (n : ℕ) : f n ≤ u := by
    induction n with
    | zero =>
      intro b S
      by_cases h : S = univ
      · simp [f, g, h, (hb b).2]
      · simpa [f, g, h] using (show (0 : ℝ) ≤ u b S from hu b S)
    | succ n ih => rw [next, ← hF]; exact monoF ih
  refine ⟨?_, fun b S => le_of_tendsto' (lim b S) (fun n => (bounds n).2 b S)⟩
  refine ⟨⟨fun b S => ge_of_tendsto' (lim b S) (fun n => (bounds n).1 b S), fun b => ⟨?_, ?_⟩,
    ?_⟩, ?_⟩
  · apply tendsto_nhds_unique (lim b ∅)
    simpa only [fun n => (boundary n b).1] using
      (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto _ (atTop : Filter ℕ) _)
  · apply tendsto_nhds_unique (lim b univ)
    simpa only [fun n => (boundary n b).2] using
      (tendsto_const_nhds (x := (1 : ℝ)) : Tendsto _ (atTop : Filter ℕ) _)
  · funext b S
    apply tendsto_nhds_unique _ ((lim b S).comp (tendsto_add_atTop_nat 1))
    change Tendsto (fun n : ℕ => f (n+1) b S) atTop _
    simp only [next, F, markovStep]
    exact tendsto_finsetSum _ fun T _ => ((lim b T).const_mul (1-p) |>.add
      ((lim (!b) T).const_mul p)).const_mul _
  · rintro u ⟨hu, hb, hF⟩ b S
    exact le_of_tendsto' (lim b S) fun n => least u hu hb hF n b S

/-- Choose the initial mutant vertex and the initial phase independently and uniformly, so each
of the `2N` vertex–phase pairs has probability `1/(2N)`. The fixation value is the sum of the two
phase-specific singleton fixation vectors over all vertices, divided by `2N`. This is a
probability on a nonempty finite population, for positive fitness and switch probability in
`[0,1]`. Elsewhere the expression uses total limits and total division.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, §3.4, Eq. (23). -/
noncomputable def markovUniformFixation (A B : Network V) (r p : ℝ) : ℝ :=
  (∑ v : V, (markovFixationFrom A B r p false {v} + markovFixationFrom A B r p true {v})) /
    (2 * Fintype.card V)

/-- When the stochastic process switches with certainty after every update, its fixation
vector starting in `A` equals deterministic one-step alternation starting in `A`. The finite
population is nonempty, fitness is positive, and the symmetric nonnegative graph weights have
positive strengths and connected aggregate support.

Sources: Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, Eqs. (5)–(7) and (18) at `p = 1`. -/
theorem sure_switch_eq_period_one [Nonempty V] (A B : Network V) {r : ℝ} (hr : 0 < r)
    (hc : JointlyConnected A B) :
    markovFixationFrom A B r 1 false = fixationProbFrom (period A B r 1) := by
  let f := markovFixationFrom A B r 1
  obtain ⟨_, hb, hstep⟩ := (markov_fixation_system A B hr (p := 1) ⟨zero_le_one, le_rfl⟩).1.1
  apply ((fastest_switching_iff A B hr hc (f false) (f true)).mpr ?_).1
  refine ⟨(hb false).1, (hb false).2, funext fun S => ?_, funext fun S => ?_⟩
  · simpa [markovStep, mulVec, dotProduct, f] using congrFun (congrFun hstep false) S
  · simpa [markovStep, mulVec, dotProduct, f] using congrFun (congrFun hstep true) S

-- Compactness gives continuous dependence at any parameter where the linear system has a
-- unique boundary-value solution. No rate or uniform absorption time is needed.
private theorem tendsto_unique_solution [Nonempty V] (A B : Network V) {r q : ℝ} (hr : 0 < r)
    (u : Bool → Finset V → ℝ)
    (unique : ∀ g : Bool → Finset V → ℝ, (∀ b, g b ∅ = 0 ∧ g b univ = 1) →
      markovStep A B r q g = g → g = u) :
    Tendsto (markovFixationFrom A B r) (𝓝[Set.Icc 0 1] q) (𝓝 u) := by
  let box : Set (Bool → Finset V → ℝ) := {g | ∀ b S, g b S ∈ Set.Icc 0 1}
  have compact : IsCompact box := isCompact_pi_infinite fun _ =>
    isCompact_pi_infinite fun _ => isCompact_Icc
  let L := 𝓝[Set.Icc (0 : ℝ) 1] q
  let f := markovFixationFrom A B r
  have valid : ∀ᶠ p in L, p ∈ Set.Icc (0 : ℝ) 1 := self_mem_nhdsWithin
  apply compact.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [valid] with p hp b S
    have h := markov_fixation_system A B hr hp
    exact ⟨h.1.1.1 b S, h.2 b S⟩
  intro g _ hg
  let l := comap f (𝓝 g) ⊓ L
  have : l.NeBot := neBot_inf_comap_iff_map'.2 hg
  have hv : ∀ᶠ p in l, p ∈ Set.Icc (0 : ℝ) 1 := valid.filter_mono inf_le_right
  have hg' : Tendsto f l (𝓝 g) := tendsto_comap.mono_left inf_le_left
  have ev (b S) := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg' b)) S
  have param : Tendsto (fun p : ℝ => p) l (𝓝 q) :=
    tendsto_id.mono_left (inf_le_right.trans nhdsWithin_le_nhds)
  apply unique
  · intro b
    constructor
    · apply tendsto_nhds_unique (ev b ∅)
      apply tendsto_const_nhds.congr'
      filter_upwards [hv] with p hp
      exact ((markov_fixation_system A B hr hp).1.1.2.1 b).1.symm
    · apply tendsto_nhds_unique (ev b univ)
      apply tendsto_const_nhds.congr'
      filter_upwards [hv] with p hp
      exact ((markov_fixation_system A B hr hp).1.1.2.1 b).2.symm
  · funext b S
    apply tendsto_nhds_unique _ (ev b S)
    have h : Tendsto (fun p => markovStep A B r p (f p) b S) l (𝓝 (markovStep A B r q g b S)) :=
      tendsto_finsetSum _ fun T _ => (((tendsto_const_nhds.sub param).mul (ev b T)).add
        (param.mul (ev (!b) T))).const_mul _
    apply h.congr'
    filter_upwards [hv] with p hp
    exact congrFun (congrFun (markov_fixation_system A B hr hp).1.1.2.2 b) S

/-- With two symmetric nonnegative networks of positive strengths and connected aggregate on
one nonempty finite population, and positive fitness, the stochastic fixation vector starting
on `A` converges as the switch probability tends to one within `[0,1]` to deterministic
alternation starting on `A` with a single update per phase. The matrix specifying the limit
is the ordered product of the two one-step matrices.

Sources: derived here from the stochastic equations of Bhaumik and Masuda, *J. Math. Biol.*
87 (2023), 64, Eqs. (18)–(22), and uniqueness for Eq. (7) at τ = 1. -/
theorem fast_switching_limit [Nonempty V] (A B : Network V) {r : ℝ} (hr : 0 < r)
    (hc : JointlyConnected A B) :
    Tendsto (fun p => markovFixationFrom A B r p false) (𝓝[Set.Icc 0 1] 1)
      (𝓝 (fixationProbFrom (period A B r 1))) := by
  let u := markovFixationFrom A B r 1
  have hl := tendsto_unique_solution (q := 1) A B hr u (by
    intro g hb hg
    have rows (b : Bool) (S : Finset V) := congrFun (congrFun hg b) S
    have pair := (fastest_switching_iff A B hr hc (g false) (g true)).mpr
      ⟨(hb false).1, (hb false).2, funext fun S => by
        simpa [markovStep, mulVec, dotProduct] using rows false S, funext fun S => by
        simpa [markovStep, mulVec, dotProduct] using rows true S⟩
    have hfalse : g false = u false := pair.1.trans (sure_switch_eq_period_one A B hr hc).symm
    have htrue (S : Finset V) := congrFun (congrFun
      (markov_fixation_system A B hr (p := 1) ⟨zero_le_one, le_rfl⟩).1.1.2.2 true) S
    funext b
    cases b
    · exact hfalse
    · rw [pair.2, hfalse]
      funext S
      simpa [u, markovStep, mulVec, dotProduct] using htrue S)
  simpa only [u, sure_switch_eq_period_one A B hr hc] using tendsto_pi_nhds.mp hl false

/-- When both symmetric nonnegative weighted graphs on the same nonempty finite population
are connected, all strengths are positive and mutant fitness is positive, the two-phase
fixation vector converges as `p → 0` within `[0,1]` to the static fixation vector in each
starting phase separately. Thus fixing the initial graph and randomizing it are distinct
initialization conventions.

Sources: derived here from Bhaumik and Masuda, *J. Math. Biol.* 87 (2023), 64, §3.1, Eq. (4)
and §3.4, Eqs. (18), (20)–(22), by uniqueness of the two static boundary-value systems. -/
theorem rare_switching_limit [Nonempty V] (A B : Network V) {r : ℝ} (hr : 0 < r)
    (ha : (SimpleGraph.fromRel fun i j => 0 < A.weight i j).Connected)
    (hb : (SimpleGraph.fromRel fun i j => 0 < B.weight i j).Connected) :
    Tendsto (markovFixationFrom A B r) (𝓝[Set.Icc 0 1] 0)
      (𝓝 (fun b : Bool => fixationProbFrom (bdMatrix (if b then B else A).weight r))) := by
  apply tendsto_unique_solution A B hr
  intro g hbd hg
  funext b S
  let C := if b then B else A
  have hc : (SimpleGraph.fromRel fun i j => 0 < C.weight i j).Connected := by
    cases b <;> assumption
  symm
  apply fixationProbFrom_replacementMatrix_eq (bdWeight_nonneg C.nonneg hr)
    (sum_bdWeight hr C.strength_pos) _ (hbd b).1 (hbd b).2 _ S
  · intro T h0 hU
    obtain ⟨u, hu, v, hv, hw⟩ := exists_pos_of_connected C.symm hc h0 hU
    exact ⟨u, hu, v, hv, bdWeight_pos C.nonneg hr T hw⟩
  · intro T _ _
    simpa [markovStep, C, bdMatrix] using (congrFun (congrFun hg b) T).symm

end SwitchingTemporalFixation
