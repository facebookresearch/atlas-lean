/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import MathlibExt.Combinatorics.Matroid.MinWeightBase
import MathlibExt.GameTheory.AffineCongestionGame
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Best-response dynamics in matroid congestion games

In a congestion game (`MathlibExt.GameTheory.PotentialGame.CongestionGame`), a *best-response
move* (`BestResponseMove`) lets one player switch to a strategy of least cost against the
others, provided that this strictly lowers its cost. A *matroid congestion game*
(`CongestionGame.IsMatroidGame`) is one in which the resource sets of each player's strategies
are exactly the bases of a matroid on the resources.

## Main results

* `BestResponseMove.improvingMove`: a best-response move is a strictly improving move.
* `CongestionGame.IsMatroidGame.bestResponseMove_of_le_iff_le`: in a matroid congestion game,
  a best-response move stays a best-response move for any delays that order the pairs of a
  resource and a load alike.
* `CongestionGame.isPureNash_of_forall_not_bestResponseMove`: in a congestion game with finitely
  many players and finitely many resources, best-response dynamics stop only at pure Nash
  equilibria.
* `CongestionGame.IsMatroidGame.bestResponse_convergence`: Theorem 2.5 of Ackermann, Röglin and
  Vöcking. In a matroid congestion game with `n` players, `m` resources and matroids of rank at
  most `rk`, every sequence of best-response moves has at most `n² m rk` moves, and at most
  `n² rk` when all resources have the same delay function.

The converse, Theorem 3.1 of Ackermann, Röglin and Vöcking, is stated in
`WantedExt.GameTheory.MatroidCongestionGameWanted`.

## Implementation notes

* Ackermann, Röglin and Vöcking define, for a congestion game, a best response of player `i` to
  a state `S` as a strategy `Sᵢ*` with `δᵢ(S ⊕ Sᵢ*) ≤ δᵢ(S ⊕ Sᵢ')` for all strategies `Sᵢ'`, and a
  best response sequence as a sequence of strategy changes each of which is a best response that
  strictly decreases the delay of the player who changes (§1.1). `BestResponseMove` is one such
  step, for any costs of the players.
* Strategies are labels: player `i`'s strategy `a` uses the resources `uses i a`, and two
  strategies may use the same resources. Ackermann, Röglin and Vöcking take the strategies to be
  sets of resources, the strategy space `Σᵢ` of player `i` being a family of subsets of `R`, and
  call the game a matroid congestion game when `(R, {I ⊆ S | S ∈ Σᵢ})` is a matroid whose bases
  are the members of `Σᵢ` (Definition 2.4). Their delays are natural numbers, `d_r : ℕ → ℕ`;
  here they are real, of any sign, and need not be monotone. They remark after the proof of
  Theorem 2.5 that the theorem is independent of the delay functions, and that it assumes neither
  monotonicity nor that all delays have the same sign.
* The proof replaces each delay `d_r(k)`, for loads `1 ≤ k ≤ n`, by its rank: the number of
  pairs `(r', k')` with `1 ≤ k' ≤ n` and `d_{r'}(k') ≤ d_r(k)`, at most `n m`. Ackermann, Röglin
  and Vöcking give equal delays equal ranks, numbering the distinct delay values; both rankings
  order the delays as the delays do, which, with the bound on the ranks, is all the proof uses.
  With the same delay function on every resource, the ranks count loads only and are at most `n`.
* A player's cost against fixed other players is the weight of its resource set under the
  delays at the other players' loads plus one. A best response is a base of minimum weight,
  which depends only on the order of the weights (`Matroid.IsBase.forall_sum_le_iff`); so a
  strictly improving best response strictly lowers the cost under the ranked delays too.
  Ackermann, Röglin and Vöcking argue through a perfect matching between the resources a best
  response adds and drops (Lemma 2.6 and Proposition 2.3). With ranked delays, Rosenthal's
  potential is a natural number of at most `n m` times the number of used resource slots, and
  drops by at least one at each best-response move.
* A best-response sequence of length `L` is a function `s : ℕ → ∀ i, S i` with
  `BestResponseMove G.cost (s (j + 1)) (s j)` for `j < L`; its later values do not matter.

## References

* H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on
  congestion games", Journal of the ACM 55(6) (2008), 1–22; numbering of the authors' version of
  18 December 2007, the version read: §1.1 (best responses and best response sequences),
  Proposition 2.3, Definition 2.4, Theorem 2.5, its proof and the remark after it, Lemma 2.6.
-/

@[expose] public section

open Finset

namespace MathlibExt.GameTheory.PotentialGame

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*}

/-- **Best-response move.** For costs `cost i s` of the players `i` at the profiles `s`, the
profile `t` is reached from `s` by a best-response move when, for some player `i` and strategy
`a`, `t = Function.update s i a`, the strategy `a` minimizes `cost i (Function.update s i b)` over
all strategies `b` of `i`, and `cost i t < cost i s`.

Source: introduced here, for the steps of best response sequences of H. Ackermann, H. Röglin and
B. Vöcking, "On the impact of combinatorial structure on congestion games", Journal of the ACM
55(6) (2008), 1–22, numbering of the authors' version of 18 December 2007 (the version read),
§1.1, which are stated there for congestion games whose strategies are sets of resources, with
natural-number delays: a strategy change to a best response, a strategy minimizing its player's
delay against the other players' strategies, that strictly decreases that delay (§1.1). -/
def BestResponseMove (cost : ι → (∀ i, S i) → ℝ) (t s : ∀ i, S i) : Prop :=
  ∃ i, ∃ a : S i, t = Function.update s i a ∧ cost i t < cost i s ∧
    ∀ b : S i, cost i t ≤ cost i (Function.update s i b)

variable {cost : ι → (∀ i, S i) → ℝ}

/-- **Best-response moves are improving moves.** A best-response move from `s` to `t` is a
strictly improving unilateral move (`ImprovingMove`).

Source: derived here. -/
theorem BestResponseMove.improvingMove {s t : ∀ i, S i} (h : BestResponseMove cost t s) :
    ImprovingMove cost t s := by
  obtain ⟨i, a, rfl, hlt, -⟩ := h
  exact ⟨i, a, rfl, hlt⟩

namespace CongestionGame

/-- **Matroid congestion games.** For matroids `M i` on the resources, the resource sets of
player `i`'s strategies are exactly the bases of `M i`: a set `B` of resources is a base of `M i`
if and only if `B` is the resource set `G.uses i a` of some strategy `a` of `i`. In particular
every base of `M i` is finite.

Source: introduced here, for the matroid congestion games of H. Ackermann, H. Röglin and
B. Vöcking, "On the impact of combinatorial structure on congestion games", Journal of the ACM
55(6) (2008), 1–22, numbering of the authors' version of 18 December 2007 (the version read),
Definition 2.4, which are stated there for congestion games whose strategies are sets of resources,
with natural-number delays (§1.1): the strategy space `Σᵢ` of each player `i` is the set of bases
of the matroid `(R, {I ⊆ S | S ∈ Σᵢ})` (Definition 2.4). -/
def IsMatroidGame {R : Type*} (G : CongestionGame ι R S) (M : ι → Matroid R) : Prop :=
  ∀ i (B : Set R), (M i).IsBase B ↔ ∃ a, (G.uses i a : Set R) = B

/- The finite sets of resources that are bases of `M i` are the resource sets of player `i`'s
strategies. -/
omit [DecidableEq ι] in
private theorem IsMatroidGame.isBase_coe_iff {R : Type*} {G : CongestionGame ι R S}
    {M : ι → Matroid R} (hM : G.IsMatroidGame M) (i : ι) (B : Finset R) :
    (M i).IsBase (B : Set R) ↔ ∃ a, G.uses i a = B := by
  simp only [hM i, Finset.coe_inj]

variable {R : Type*} [Fintype ι] [DecidableEq R]

/- After switching to `b`, player `i` pays on each resource of `uses i b` its delay at the
other players' load plus one. -/
private theorem cost_update (G : CongestionGame ι R S) (s : ∀ i, S i) (i : ι) (b : S i) :
    G.cost i (Function.update s i b) =
      ∑ e ∈ G.uses i b, G.delay e (G.loadOthers s i e + 1) := by
  unfold cost
  rw [Function.update_self]
  refine sum_congr rfl fun e he => ?_
  rw [G.load_eq (Function.update s i b) i e, G.loadOthers_update, Function.update_self]
  simp [he]

private theorem loadOthers_lt_card (G : CongestionGame ι R S) (s : ∀ i, S i) (i : ι) (e : R) :
    G.loadOthers s i e < Fintype.card ι := by
  unfold loadOthers
  calc #{j | j ≠ i ∧ e ∈ G.uses j (s j)} ≤ #(univ.erase i) :=
        card_le_card fun j hj => by
          simp only [mem_filter, mem_univ, true_and] at hj
          exact mem_erase.2 ⟨hj.1, mem_univ j⟩
    _ < Fintype.card ι := by
        rw [card_erase_of_mem (mem_univ i), card_univ]
        exact Nat.sub_lt (Fintype.card_pos_iff.2 ⟨i⟩) one_pos

/-- **Best responses depend only on the order of the delays.** Let `G` be a matroid congestion
game with `n` players, and let `G'` be a congestion game with the same strategies and resource
sets, `G'.uses = G.uses`, whose delays order the pairs of a resource and a load in `[1, n]` as
those of `G` do: `G.delay e k ≤ G.delay f k' ↔ G'.delay e k ≤ G'.delay f k'` for all resources
`e, f` and all `k, k'` with `1 ≤ k, k' ≤ n`. Then every best-response move of `G` is a
best-response move of `G'`.

Ackermann, Röglin and Vöcking's version (Lemma 2.6): for natural-number delays in a matroid
congestion game, a best response that strictly decreases a player's delay strictly decreases it
under the ranked delays as well.

Source: H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on
congestion games", Journal of the ACM 55(6) (2008), 1–22, numbering of the authors' version of
18 December 2007 (the version read): Lemma 2.6; that the move is a best response for `G'` is
derived here. -/
theorem IsMatroidGame.bestResponseMove_of_le_iff_le {G G' : CongestionGame ι R S}
    {M : ι → Matroid R} (hM : G.IsMatroidGame M) (huses : G'.uses = G.uses)
    (hd : ∀ e f k k', 1 ≤ k → k ≤ Fintype.card ι → 1 ≤ k' → k' ≤ Fintype.card ι →
      (G.delay e k ≤ G.delay f k' ↔ G'.delay e k ≤ G'.delay f k'))
    {s t : ∀ i, S i} (h : BestResponseMove G.cost t s) : BestResponseMove G'.cost t s := by
  obtain ⟨i, a, rfl, hlt, hbest⟩ := h
  have hload : ∀ e, G'.loadOthers s i e = G.loadOthers s i e := by
    intro e
    simp only [loadOthers, huses]
  set w : R → ℝ := fun e => G.delay e (G.loadOthers s i e + 1) with hw_def
  set w' : R → ℝ := fun e => G'.delay e (G.loadOthers s i e + 1) with hw'_def
  have hcost (b : S i) : G.cost i (Function.update s i b) = ∑ e ∈ G.uses i b, w e :=
    cost_update G s i b
  have hcost' (b : S i) : G'.cost i (Function.update s i b) = ∑ e ∈ G.uses i b, w' e := by
    rw [cost_update G' s i b, huses]
    simp only [hload, hw'_def]
  have hself (H : CongestionGame ι R S) : H.cost i s = H.cost i (Function.update s i (s i)) := by
    simp
  have hw : ∀ x ∈ (M i).E, ∀ y ∈ (M i).E, w x ≤ w y ↔ w' x ≤ w' y := fun x _ y _ =>
    hd x y _ _ (Nat.le_add_left 1 _) (G.loadOthers_lt_card s i x) (Nat.le_add_left 1 _)
      (G.loadOthers_lt_card s i y)
  have hbase (b : S i) : (M i).IsBase (G.uses i b : Set R) := (hM i _).2 ⟨b, rfl⟩
  have hmin : ∀ B : Finset R, (M i).IsBase (B : Set R) →
      ∑ e ∈ G.uses i a, w e ≤ ∑ e ∈ B, w e := by
    intro B hB
    obtain ⟨b, rfl⟩ := (hM.isBase_coe_iff i B).1 hB
    have := hbest b
    rwa [hcost, hcost] at this
  have hmin' := ((hbase a).forall_sum_le_iff hw).1 hmin
  refine ⟨i, a, rfl, ?_, fun b => ?_⟩
  · by_contra hge
    push Not at hge
    rw [hself G', hcost', hcost'] at hge
    have hmins := ((hbase (s i)).forall_sum_le_iff hw).2
      fun B hB => hge.trans (hmin' B hB)
    have := hmins _ (hbase a)
    rw [hself G, hcost, hcost] at hlt
    linarith
  · rw [hcost', hcost']
    exact hmin' _ (hbase b)

variable [Fintype R]

omit [Fintype R] in
/-- **Best-response dynamics stop only at pure Nash equilibria.** In a congestion game with
finitely many players and finitely many resources, a profile from which no best-response move
starts is a pure Nash equilibrium.

Source: derived here. -/
theorem isPureNash_of_forall_not_bestResponseMove [Finite R] (G : CongestionGame ι R S)
    {s : ∀ i, S i} (hs : ∀ t, ¬ BestResponseMove G.cost t s) : IsPureNash G.cost s := by
  classical
  cases nonempty_fintype R
  intro i b
  by_contra hlt
  push Not at hlt
  set w : R → ℝ := fun e => G.delay e (G.loadOthers s i e + 1) with hw_def
  set V : Finset (Finset R) := univ.filter fun B => ∃ a, G.uses i a = B with hV_def
  have hmem (a : S i) : G.uses i a ∈ V := by simp [hV_def]
  obtain ⟨B₀, hB₀, hmin⟩ := V.exists_min_image (fun B => ∑ e ∈ B, w e) ⟨_, hmem b⟩
  obtain ⟨a₀, ha₀⟩ := (mem_filter.1 hB₀).2
  refine hs (Function.update s i a₀) ⟨i, a₀, rfl, ?_, fun b' => ?_⟩
  · rw [cost_update, ha₀]
    calc ∑ e ∈ B₀, w e ≤ ∑ e ∈ G.uses i b, w e := hmin _ (hmem b)
      _ = G.cost i (Function.update s i b) := (cost_update G s i b).symm
      _ < G.cost i s := hlt
  · rw [cost_update, cost_update, ha₀]
    exact hmin _ (hmem b')

/- Ranks order the elements of a finite set as their values do. -/
private theorem card_filter_le_iff {β : Type*} {T : Finset β} (v : β → ℝ) {x y : β}
    (hx : x ∈ T) :
    #{z ∈ T | v z ≤ v x} ≤ #{z ∈ T | v z ≤ v y} ↔ v x ≤ v y := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hsub : {z ∈ T | v z ≤ v y} ⊂ {z ∈ T | v z ≤ v x} := by
      refine (ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩
      · simp only [mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans hlt.le⟩
      · simp [hx]
      · simp only [mem_filter, not_and, not_le]
        exact fun _ => hlt
    have := card_lt_card hsub
    omega
  · intro h
    exact card_le_card fun z hz => by
      simp only [mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans h⟩

omit [DecidableEq ι] in
/- The sum of the loads is the total number of used resource slots
(`AffineCongestionGame.sum_sum_uses` with weight `1`). -/
private theorem sum_load (G : CongestionGame ι R S) (s : ∀ i, S i) :
    ∑ e, G.load s e = ∑ i, #(G.uses i (s i)) := by
  have h := AffineCongestionGame.sum_sum_uses (fun i => G.uses i (s i)) fun _ => (1 : ℝ)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

omit [Fintype R] in
/- The length bound for natural-number delays `ρ` that order the pairs of a resource and a load
as the delays of `G` do. -/
private theorem IsMatroidGame.length_le_of_rank [Finite R] {G : CongestionGame ι R S}
    {M : ι → Matroid R} (hM : G.IsMatroidGame M) {rk : ℕ} (hrk : ∀ i, (M i).eRank ≤ rk)
    (ρ : R → ℕ → ℕ) {K : ℕ}
    (hρ : ∀ e k, 1 ≤ k → k ≤ Fintype.card ι → ρ e k ≤ K)
    (hord : ∀ e f k k', 1 ≤ k → k ≤ Fintype.card ι → 1 ≤ k' → k' ≤ Fintype.card ι →
      (G.delay e k ≤ G.delay f k' ↔ (ρ e k : ℝ) ≤ ρ f k'))
    {L : ℕ} {s : ℕ → ∀ i, S i} (hs : ∀ j < L, BestResponseMove G.cost (s (j + 1)) (s j)) :
    L ≤ K * Fintype.card ι * rk := by
  cases nonempty_fintype R
  set G' : CongestionGame ι R S := ⟨G.uses, fun e k => (ρ e k : ℝ)⟩ with hG'
  have hs' : ∀ j < L, BestResponseMove G'.cost (s (j + 1)) (s j) := fun j hj =>
    hM.bestResponseMove_of_le_iff_le (G' := G') rfl hord (hs j hj)
  -- the ranked potential is a natural number
  set P : (∀ i, S i) → ℕ := fun x => ∑ e, ∑ k ∈ range (G.load x e), ρ e (k + 1) with hP
  have hpot (x : ∀ i, S i) : G'.potential x = (P x : ℝ) := by
    simp only [potential, hP, hG']
    push_cast
    rfl
  have hcostN (i : ι) (x : ∀ i, S i) :
      G'.cost i x = ((∑ e ∈ G.uses i (x i), ρ e (G.load x e) : ℕ) : ℝ) := by
    simp only [cost, hG']
    push_cast
    rfl
  -- each best-response move lowers it by at least one
  have hstep (x y : ∀ i, S i) (h : BestResponseMove G'.cost y x) : P y + 1 ≤ P x := by
    obtain ⟨i, a, rfl, hlt, -⟩ := h
    have hex := G'.isExactPotential_potential x i a
    rw [hpot, hpot] at hex
    rw [hcostN, hcostN] at hlt hex
    have hlt' := Nat.cast_lt.1 hlt
    have : ((P (Function.update x i a) + 1 : ℕ) : ℝ) ≤ P x := by
      push_cast
      have h1 : ((∑ e ∈ G.uses i (Function.update x i a i),
          ρ e (G.load (Function.update x i a) e) : ℕ) : ℝ) + 1 ≤
          ((∑ e ∈ G.uses i (x i), ρ e (G.load x e) : ℕ) : ℝ) := by
        exact_mod_cast hlt'
      linarith
    exact_mod_cast this
  have hdesc : ∀ j ≤ L, P (s j) + j ≤ P (s 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := hstep _ _ (hs' j (by omega))
      have := ih (by omega)
      omega
  -- and it is at most `K n rk`
  have hbound (x : ∀ i, S i) : P x ≤ K * Fintype.card ι * rk := by
    have hterm : ∀ e, ∑ k ∈ range (G.load x e), ρ e (k + 1) ≤ G.load x e * K := by
      intro e
      calc ∑ k ∈ range (G.load x e), ρ e (k + 1) ≤ ∑ _k ∈ range (G.load x e), K :=
            sum_le_sum fun k hk => hρ e (k + 1) (Nat.le_add_left 1 k)
              ((mem_range.1 hk).trans_le (card_le_univ _))
        _ = G.load x e * K := by rw [sum_const, card_range, smul_eq_mul]
    have hcard : ∀ i, #(G.uses i (x i)) ≤ rk := by
      intro i
      have hB : (M i).IsBase (G.uses i (x i) : Set R) := (hM i _).2 ⟨x i, rfl⟩
      have := hB.encard_eq_eRank
      rw [Set.encard_coe_eq_coe_finsetCard] at this
      have h := this.le.trans (hrk i)
      exact_mod_cast h
    calc P x ≤ ∑ e, G.load x e * K := sum_le_sum fun e _ => hterm e
      _ = K * ∑ e, G.load x e := by rw [← sum_mul, mul_comm]
      _ = K * ∑ i, #(G.uses i (x i)) := by rw [sum_load]
      _ ≤ K * ∑ _i : ι, rk := Nat.mul_le_mul_left K (sum_le_sum fun i _ => hcard i)
      _ = K * Fintype.card ι * rk := by rw [sum_const, card_univ, smul_eq_mul, mul_assoc]
  have := hdesc L le_rfl
  have := hbound (s 0)
  omega

/-- **Best-response dynamics in matroid congestion games converge fast.** Let `G` be a matroid
congestion game (`IsMatroidGame G M`) with `n` players and `m` resources, whose matroids `M i`
have rank at most `rk`. Then:

1. every sequence of best-response moves `s 0 → s 1 → ⋯ → s L` has `L ≤ n² m rk`;
2. if all resources have the same delay function, every such sequence has `L ≤ n² rk`;
3. a profile from which no best-response move starts is a pure Nash equilibrium.

The delays are arbitrary real functions of the load.

Ackermann, Röglin and Vöcking's version (Theorem 2.5): for natural-number delays, in a matroid
congestion game players reach a Nash equilibrium after at most `n² m rk(Γ)` best responses, and
after at most `n² rk(Γ)` with identical delay functions, where `rk(Γ)` is the largest rank of
the players' matroids.

Source: H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on
congestion games", Journal of the ACM 55(6) (2008), 1–22, numbering of the authors' version of
18 December 2007 (the version read): Theorem 2.5. -/
theorem IsMatroidGame.bestResponse_convergence {G : CongestionGame ι R S} {M : ι → Matroid R}
    (hM : G.IsMatroidGame M) {rk : ℕ} (hrk : ∀ i, (M i).eRank ≤ rk) :
    (∀ (L : ℕ) (s : ℕ → ∀ i, S i), (∀ j < L, BestResponseMove G.cost (s (j + 1)) (s j)) →
        L ≤ Fintype.card ι ^ 2 * Fintype.card R * rk) ∧
      ((∀ e f, G.delay e = G.delay f) → ∀ (L : ℕ) (s : ℕ → ∀ i, S i),
        (∀ j < L, BestResponseMove G.cost (s (j + 1)) (s j)) →
          L ≤ Fintype.card ι ^ 2 * rk) ∧
      ∀ s, (∀ t, ¬ BestResponseMove G.cost t s) → IsPureNash G.cost s := by
  classical
  set n := Fintype.card ι with hn
  refine ⟨fun L s hs => ?_, fun hsame L s hs => ?_, fun s hs =>
    G.isPureNash_of_forall_not_bestResponseMove hs⟩
  · -- rank among all pairs of a resource and a load in `[1, n]`
    set T : Finset (R × ℕ) := univ ×ˢ Icc 1 n with hT
    have hTmem {e : R} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : (e, k) ∈ T := by
      simp [hT, hk1, hkn]
    have hTcard : #T = Fintype.card R * n := by
      simp [hT, card_univ]
    have := hM.length_le_of_rank hrk
      (fun e k => #{p ∈ T | G.delay p.1 p.2 ≤ G.delay e k}) (K := Fintype.card R * n)
      (fun e k _ _ => (card_filter_le _ _).trans hTcard.le)
      (fun e f k k' hk1 hkn _ _ => by
        rw [Nat.cast_le]
        exact (card_filter_le_iff (fun p : R × ℕ => G.delay p.1 p.2)
          (hTmem hk1 hkn) (y := (f, k'))).symm)
      hs
    calc L ≤ Fintype.card R * n * n * rk := this
      _ = n ^ 2 * Fintype.card R * rk := by ring
  · -- rank among the loads in `[1, n]`
    have hTcard : #(Icc 1 n) = n := by simp
    have := hM.length_le_of_rank hrk
      (fun e k => #{k'' ∈ Icc 1 n | G.delay e k'' ≤ G.delay e k}) (K := n)
      (fun e k _ _ => (card_filter_le _ _).trans hTcard.le)
      (fun e f k k' hk1 hkn _ _ => by
        rw [Nat.cast_le, hsame f e]
        exact (card_filter_le_iff (G.delay e) (mem_Icc.2 ⟨hk1, hkn⟩) (y := k')).symm)
      hs
    calc L ≤ n * n * rk := this
      _ = n ^ 2 * rk := by ring

end CongestionGame

end MathlibExt.GameTheory.PotentialGame
