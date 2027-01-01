/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.KilledWalkPower
import MathlibExt.Combinatorics.RotationMapPower
import MathlibExt.Combinatorics.RotationMapConnectedGap
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Gap amplification by killed-walk powering

For a fixed powered assignment, decode the label at each vertex by plurality over opinions from
walks of lengths $0,\ldots,r-1$, with $r=\lceil t/4\rceil$. Reverse the walk to the left of a
marked dart. Its two arms now give independent votes, so summing over the two lengths contributes
at least $(r/|\Sigma|)^2$ times the base violation density. All four opinions used by the
local test are present on these arms. A hit therefore forces a rejecting powered constraint.

For density $\delta$, the second moment of the number of violated darts in an $n$-step walk
is at most $(n\delta)^2+(1+2/(1-\rho))n\delta$, where $\rho<1$ bounds the normalized walk on
mean-zero functions. The zero-threshold Paley–Zygmund argument is written in quadratic form:
if $H$ counts hits, $B$ counts bad darts, and $R$ indicates rejection, then
$2zH\le B^2+z^2R$ for $z\ge0$. Summing and choosing $z$ gives a lower bound proportional to
$\min(t\delta,1)$. The proof uses only stop lengths for which the geometric weight is at
least $1/(2t)$; surviving the full truncation does not cause an additive error.

## References

* [J. Radhakrishnan, *Gap Amplification in PCPs Using Lazy Random Walks*][radhakrishnan2006lazy]
  (not read; unverified).
* [J. Radhakrishnan and M. Sudan, *On Dinur's Proof of the PCP Theorem*
  (§§5.6–5.8)][radhakrishnanSudan2007pcp] (not read; unverified).
* [I. Dinur, *The PCP Theorem by Gap Amplification* (§1.2, Lemma 1.6)][dinur2007gap]
  (not read; unverified), for the fixed-length powering antecedent.
-/

namespace DinurGraphPowering.ConstraintGraph

open KilledWalkPowerWanted

variable {V S : Type*} {d t : ℕ} (G : ConstraintGraph V d S)

private def acceptsBase (f : V → S) (e : V × Fin d) : Prop :=
  G.constraint e (f e.1) (f (G.graph.rot e).1)

private noncomputable def acceptsPower (c : Coordinates G t) (F : V → Alphabet S d t)
    (e : PowerEdge V d t) : Prop :=
  powerConstraint G c e (F e.1) (F (powerHead G e))

private noncomputable def liftView (c : Coordinates G t) (f : V → S) (v : V) : Alphabet S d t :=
  Function.extend (c v) (fun w ↦ f w.val) (fun _ ↦ f v)

private lemma opinion_lift (c : Coordinates G t) (f : V → S) (v w : V)
    (hw : (distanceGraph G).edist v w ≤ (t : ℕ∞)) :
    opinion G c v (liftView G c f v) w = some (f w) := by
  simp only [opinion, dite_eq_left hw, liftView, (c v).injective.extend_apply]

private lemma lift_passes (c : Coordinates G t) (f : V → S) (a b : V) (e : V × Fin d)
    (he : acceptsBase G f e) :
    localTest G (opinion G c a (liftView G c f a)) (opinion G c b (liftView G c f b)) e := by
  classical
  by_cases hau : (distanceGraph G).edist a e.1 ≤ (t : ℕ∞)
  · by_cases hav : (distanceGraph G).edist a (G.graph.rot e).1 ≤ (t : ℕ∞)
    · by_cases hbu : (distanceGraph G).edist b e.1 ≤ (t : ℕ∞)
      · by_cases hbv : (distanceGraph G).edist b (G.graph.rot e).1 ≤ (t : ℕ∞)
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨_, _, opinion_lift G c f _ _ hau,
            opinion_lift G c f _ _ hbu, opinion_lift G c f _ _ hav, opinion_lift G c f _ _ hbv, he⟩
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inl (by simp [opinion, hbv])
      · exact Or.inr <| Or.inr <| Or.inl (by simp [opinion, hbu])
    · exact Or.inr <| Or.inl (by simp [opinion, hav])
  · exact Or.inl (by simp [opinion, hau])

private lemma lift_satisfies (c : Coordinates G t) {f : V → S} (hf : ∀ e, acceptsBase G f e)
    (e : PowerEdge V d t) : acceptsPower G c (liftView G c f) e := by
  unfold acceptsPower powerHead powerConstraint
  cases killedRun G e.1 (List.ofFn e.2) with
  | none => trivial
  | some p => exact fun dart _ ↦ lift_passes G c f e.1 p.1 dart (hf dart)

private lemma dart_near (ht : 1 ≤ t) (e : V × Fin d) :
    (distanceGraph G).edist e.1 (G.graph.rot e).1 ≤ (t : ℕ∞) := by
  apply le_trans _ (show (1 : ℕ∞) ≤ (t : ℕ∞) by exact_mod_cast ht)
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  by_cases he : e.1 = (G.graph.rot e).1
  · exact Or.inr he
  · exact Or.inl ((EndpointMapMultigraph.underlyingGraph_adj _ _).2 ⟨he, e, Or.inl ⟨rfl, rfl⟩⟩)

private def center (c : Coordinates G t) (F : V → Alphabet S d t) (v : V) : S :=
  F v (c v ⟨v, by simp⟩)

private lemma read_centers (ht : 1 ≤ t) (c : Coordinates G t) (F : V → Alphabet S d t)
    (e : V × Fin d) (h : localTest G (opinion G c e.1 (F e.1))
      (opinion G c (G.graph.rot e).1 (F (G.graph.rot e).1)) e) :
    acceptsBase G (center G c F) e := by
  have hn := dart_near G ht e
  have hr : (distanceGraph G).edist (G.graph.rot e).1 e.1 ≤ (t : ℕ∞) := by
    rwa [SimpleGraph.edist_comm]
  delta localTest at h
  simp only [opinion, SimpleGraph.edist_self, zero_le, dite_true, dite_eq_left hn,
    dite_eq_left hr, reduceCtorEq, false_or, Option.some.injEq] at h
  obtain ⟨x, y, hx, _, _, hy, hxy⟩ := h
  simpa only [acceptsBase, center, hx, hy] using hxy

private lemma immediate_run (n : ℕ) (hn : 0 < n) (v : V) (τ : Fin n → Fin d × Fin t)
    (hk : (τ ⟨0, hn⟩).2.val = 0) : killedRun G v (List.ofFn τ) =
      some ((G.graph.rot (v, (τ ⟨0, hn⟩).1)).1, [(v, (τ ⟨0, hn⟩).1)]) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.ofFn_succ]
    change (τ 0).2.val = 0 at hk
    simp only [killedRun, hk, ↓reduceIte]
    rfl

private lemma first_step (ht : 1 ≤ t) (v : V) (τ : WalkLabel d t)
    (hk : (τ ⟨0, by omega⟩).2.val = 0) :
    killedRun G v (List.ofFn τ) = some ((G.graph.rot (v, (τ ⟨0, by omega⟩).1)).1,
      [(v, (τ ⟨0, by omega⟩).1)]) := immediate_run G _ (by omega) v τ hk

private lemma decode_immediate (ht : 1 ≤ t) (c : Coordinates G t) (F : V → Alphabet S d t)
    (v : V) (τ : WalkLabel d t) (hk : (τ ⟨0, by omega⟩).2.val = 0)
    (h : acceptsPower G c F (v, τ)) : acceptsBase G (center G c F) (v, (τ ⟨0, by omega⟩).1) := by
  apply read_centers G ht c F
  simpa [acceptsPower, powerHead, powerConstraint, first_step G ht v τ hk] using h

/-- **Satisfiability of the killed-walk power.** For $t\ge1$, fixing any coordinates on the
radius-$t$ balls, the powered constraints have a satisfying assignment if and only if the base
constraints do. A global assignment supplies every opinion on its ball; reading the center of
each ball recovers a satisfying base assignment from the tests that stop on their first step. -/
private theorem killedWalk_satisfiable_iff {G : ConstraintGraph V d S} (ht : 1 ≤ t)
    (c : Coordinates G t) :
    (∃ F : V → Alphabet S d t, ∀ e : PowerEdge V d t,
      powerConstraint G c e (F e.1) (F (powerHead G e))) ↔
    ∃ f : V → S, ∀ e : V × Fin d, G.constraint e (f e.1) (f (G.graph.rot e).1) := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨center G c F, fun e ↦ ?_⟩
    let τ : WalkLabel d t := fun _ ↦ (e.2, ⟨0, ht⟩)
    exact decode_immediate G ht c F e.1 τ rfl (hF (e.1, τ))
  · rintro ⟨f, hf⟩
    exact ⟨liftView G c f, lift_satisfies G c hf⟩

open Finset
open scoped BigOperators

/-- **Base unsatisfiability.** For a finite constraint graph with darts $D=V\times[d]$, this is
$\inf_f |\{(v,i)\in D:\neg C_{v,i}(f(v),f(w))\}|/|D|$, where $w$ is the far endpoint.
The fraction is zero on an empty dart set. -/
private noncomputable abbrev baseUnsat [Fintype V] : ℝ :=
  ⨅ f : V → S, (uniformProb (fun e ↦ ¬ G.constraint e (f e.1) (f (G.graph.rot e).1)) : ℝ)

/-- **Killed-walk unsatisfiability.** With coordinates fixed on the radius-$t$ balls, this is
$\inf_F |\{e:\neg C_e(F(a),F(b))\}|/|E_t|$, where $a,b$ are the endpoints of the powered dart
$e$ and $E_t=V\times([d]\times[t])^{5t}$. The fraction is zero on an empty dart set.

Source: [J. Radhakrishnan and M. Sudan, *On Dinur's Proof of the PCP Theorem*
(§5.6)][radhakrishnanSudan2007pcp] (not read; unverified). -/
@[expose] public noncomputable def killedWalkUnsat [Fintype V] (c : Coordinates G t) : ℝ :=
  ⨅ F : V → Alphabet S d t, (uniformProb (fun e ↦
    ¬ powerConstraint G c e (F e.1) (F (powerHead G e))) : ℝ)

private noncomputable def loss (p : Prop) : ℝ := by
  classical
  exact if p then 0 else 1

private lemma loss_nonneg (p : Prop) : 0 ≤ loss p := by
  classical
  simp only [loss]
  split <;> norm_num

private lemma prob_eq_mean {X : Type*} [Fintype X] (p : X → Prop) :
    (uniformProb (fun x ↦ ¬ p x) : ℝ) = 𝔼 x, loss (p x) := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  simp only [uniformProb, Rat.cast_div, Rat.cast_natCast, Finset.card_filter]
  push_cast
  simp [loss, ite_not]

private lemma prod_mean {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 e, f e) = 𝔼 a, 𝔼 b, f (a, b) := by
  simpa using expect_product univ univ f

private lemma cons_mean {A : Type*} [Fintype A] (n : ℕ) (f : (Fin (n + 1) → A) → ℝ) :
    (𝔼 τ, f τ) = 𝔼 a, 𝔼 σ, f (Fin.cons a σ) := by
  let e := Fin.consEquiv fun _ : Fin (n + 1) ↦ A
  rw [← Fintype.expect_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), prod_mean]
  rfl

private lemma baseReal [Fintype V] : G.baseUnsat = ⨅ f, 𝔼 e, loss (acceptsBase G f e) := by
  unfold baseUnsat
  simp only [acceptsBase, prob_eq_mean]

private lemma powerReal [Fintype V] (c : Coordinates G t) :
    G.killedWalkUnsat c = ⨅ F, 𝔼 e, loss (acceptsPower G c F e) := by
  delta killedWalkUnsat
  simp only [acceptsPower, prob_eq_mean]

private lemma loss_bdd {A E : Type*} [Fintype E] (p : A → E → Prop) :
    BddBelow (Set.range fun a ↦ 𝔼 e, loss (p a e)) :=
  ⟨0, by rintro _ ⟨a, rfl⟩; exact expect_nonneg fun _ _ ↦ loss_nonneg _⟩

section Counts

open MathlibExt.Combinatorics

/-! ### The second moment of bad darts in a fixed-length walk -/

private noncomputable def countBad (f : V → S) (v : V) (l : List (Fin d)) : ℝ :=
  ((G.graph.walkDarts v l).map (fun e ↦ loss (acceptsBase G f e))).sum

private lemma countBad_cons (f : V → S) (v : V) (j : Fin d) (l : List (Fin d)) :
    countBad G f v (j :: l) = loss (acceptsBase G f (v, j)) +
      countBad G f (G.graph.rot (v, j)).1 l := by
  simp [countBad, RotationMap.walkDarts]

private noncomputable def paths {L : Type*} [Fintype L] (n : ℕ) (h : List L → ℝ) : ℝ :=
  𝔼 τ : Fin n → L, h (List.ofFn τ)

private lemma paths_zero {L : Type*} [Fintype L] (h : List L → ℝ) : paths 0 h = h [] := by
  simp [paths]

private lemma paths_succ {L : Type*} [Fintype L] (n : ℕ) (h : List L → ℝ) :
    paths (n + 1) h = 𝔼 j : L, paths n (fun l ↦ h (j :: l)) := by
  unfold paths
  rw [cons_mean]
  simp only [List.ofFn_cons]

private lemma walk_mean (b : V → ℝ) (v : V) :
    G.graph.normalizedWalk b v = 𝔼 j, b (G.graph.rot (v, j)).1 := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rfl

private noncomputable def badAt (f : V → S) (v : V) : ℝ :=
  𝔼 j, loss (acceptsBase G f (v, j))

private lemma badAt_bounds [Nonempty (Fin d)] (f : V → S) (v : V) :
    0 ≤ badAt G f v ∧ badAt G f v ≤ 1 := by
  refine ⟨expect_nonneg (fun _ _ ↦ loss_nonneg _), expect_le univ_nonempty (fun _ _ ↦ ?_)⟩
  unfold loss
  split <;> norm_num

private lemma move_dart [Fintype V] (f : V → S) (h : V → ℝ) :
    (𝔼 v, 𝔼 j, loss (acceptsBase G f (v, j)) * h (G.graph.rot (v, j)).1) =
      𝔼 v, badAt G f v * h v := by
  let e := Function.Involutive.toPerm G.graph.rot G.graph.rot_rot
  have hr (p : V × Fin d) : acceptsBase G f p ↔ acceptsBase G f (G.graph.rot p) := by
    simpa only [acceptsBase, G.graph.rot_rot] using
      G.constraint_reverse p (f p.1) (f (G.graph.rot p).1)
  calc
    _ = 𝔼 p : V × Fin d, loss (acceptsBase G f p) * h (G.graph.rot p).1 := (prod_mean _).symm
    _ = 𝔼 p : V × Fin d, loss (acceptsBase G f p) * h p.1 := by
      apply Fintype.expect_equiv e
      intro p
      change loss (acceptsBase G f p) * _ = loss (acceptsBase G f (G.graph.rot p)) * _
      rw [propext (hr p)]
      rfl
    _ = _ := by simp only [prod_mean, badAt, expect_mul]

private noncomputable def countMean (f : V → S) (n : ℕ) (v : V) : ℝ :=
  paths n (countBad G f v)

private noncomputable def countSquare (f : V → S) (n : ℕ) (v : V) : ℝ :=
  paths n (fun l ↦ countBad G f v l ^ 2)

private lemma mean_succ [Nonempty (Fin d)] (f : V → S) (n : ℕ) (v : V) :
    countMean G f (n + 1) v = badAt G f v + G.graph.normalizedWalk (countMean G f n) v := by
  rw [countMean, paths_succ]
  simp only [countBad_cons, paths, expect_add_distrib, Fintype.expect_const, badAt, walk_mean,
    countMean]

private lemma sq_loss (p : Prop) : loss p ^ 2 = loss p := by
  unfold loss
  split <;> norm_num

private lemma square_succ [Fintype V] [Nonempty (Fin d)] (f : V → S) (n : ℕ) :
    (𝔼 v, countSquare G f (n + 1) v) = (𝔼 v, badAt G f v) +
      2 * (𝔼 v, badAt G f v * countMean G f n v) + (𝔼 v, countSquare G f n v) := by
  have h (v : V) : countSquare G f (n + 1) v = badAt G f v +
      2 * (𝔼 j, loss (acceptsBase G f (v, j)) * countMean G f n (G.graph.rot (v, j)).1) +
      G.graph.normalizedWalk (countSquare G f n) v := by
    rw [countSquare, paths_succ]
    simp only [countSquare, countBad_cons, add_sq, sq_loss, paths,
      expect_add_distrib, Fintype.expect_const, badAt, countMean, ← mul_expect, walk_mean,
      mul_assoc]
  simp_rw [h]
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, move_dart,
    G.graph.expect_normalizedWalk]

private noncomputable def density [Fintype V] (f : V → S) : ℝ := 𝔼 v, badAt G f v

private noncomputable def fluct [Fintype V] (f : V → S) (n : ℕ) (v : V) : ℝ :=
  countMean G f n v - n * density G f

private lemma fluct_succ [Fintype V] [Nonempty (Fin d)] (f : V → S) (n : ℕ) (v : V) :
    fluct G f (n + 1) v = badAt G f v - density G f + G.graph.normalizedWalk (fluct G f n) v := by
  simp only [fluct, mean_succ, walk_mean, expect_sub_distrib, Fintype.expect_const, Nat.cast_succ]
  ring

private lemma badAt_sq [Fintype V] [Nonempty (Fin d)] (f : V → S) :
    (𝔼 v, badAt G f v ^ 2) ≤ density G f := by
  apply expect_le_expect
  intro v _
  obtain ⟨h0, h1⟩ := badAt_bounds G f v
  nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]

private lemma badAt_variance [Fintype V] [Nonempty V] [Nonempty (Fin d)] (f : V → S) :
    (𝔼 v, (badAt G f v - density G f) ^ 2) ≤ density G f := by
  let δ := density G f
  have h (v : V) : (badAt G f v - δ) ^ 2 = badAt G f v ^ 2 - 2 * δ * badAt G f v + δ ^ 2 := by
    ring
  change (𝔼 v, (badAt G f v - δ) ^ 2) ≤ δ
  simp only [h, expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  change (𝔼 v, badAt G f v ^ 2) - 2 * δ * δ + δ ^ 2 ≤ δ
  nlinarith only [badAt_sq G f, sq_nonneg δ]

private lemma fluct_bounds [Fintype V] [Nonempty V] [Nonempty (Fin d)] (f : V → S)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hs : G.graph.IsWalkBound r) (n : ℕ) :
    (𝔼 v, fluct G f n v) = 0 ∧ (1-r)^2 * (𝔼 v, fluct G f n v ^ 2) ≤ density G f := by
  induction n with
  | zero =>
    have hδ : 0 ≤ density G f := expect_nonneg fun v _ ↦ (badAt_bounds G f v).1
    simpa [fluct, countMean, paths_zero, countBad, RotationMap.walkDarts] using hδ
  | succ n ih =>
    let g := 1 - r
    have hg : 0 < g := sub_pos.mpr hr1
    let a (v : V) := badAt G f v - density G f
    let z := G.graph.normalizedWalk (fluct G f n)
    have hz : (𝔼 v, z v ^ 2) ≤ r ^ 2 * (𝔼 v, fluct G f n v ^ 2) := hs.2 _ ih.1
    have ha : (𝔼 v, a v ^ 2) ≤ density G f := badAt_variance G f
    have add_bound (v : V) : r * g ^ 2 * (a v + z v) ^ 2 ≤
        r * g * a v ^ 2 + g ^ 2 * z v ^ 2 := by
      have hsq := mul_nonneg hg.le (sq_nonneg (r * a v - g * z v))
      dsimp only [g] at hsq ⊢
      nlinarith only [hsq]
    have hb := expect_le_expect (s := univ) fun v _ ↦ add_bound v
    simp only [expect_add_distrib, ← mul_expect] at hb
    constructor
    · simp only [fluct_succ, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
        G.graph.expect_normalizedWalk, ih.1, add_zero, density, sub_self]
    · simp only [fluct_succ]
      change g^2 * (𝔼 v, (a v + z v)^2) ≤ _
      apply le_of_mul_le_mul_left (a := r) _ hr
      have h1 := mul_le_mul_of_nonneg_left ha (mul_nonneg hr.le hg.le)
      have h2 := mul_le_mul_of_nonneg_left hz (sq_nonneg g)
      have h3 := mul_le_mul_of_nonneg_left ih.2 (sq_nonneg r)
      change r^2 * (g^2 * _) ≤ _ at h3
      calc
        _ = r * g^2 * (𝔼 v, (a v + z v)^2) := by ring
        _ ≤ _ := hb
        _ ≤ r * g * density G f + r^2 * density G f := by linarith only [h1, h2, h3]
        _ = r * density G f := by dsimp only [g]; ring

private lemma cross_bound [Fintype V] [Nonempty V] [Nonempty (Fin d)] (f : V → S)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hs : G.graph.IsWalkBound r) (n : ℕ) :
    (𝔼 v, badAt G f v * countMean G f n v) ≤
      n * density G f ^ 2 + density G f / (1 - r) := by
  let g := 1 - r
  let δ := density G f
  have hg : 0 < g := sub_pos.mpr hr1
  have hb (v : V) : (2 * g) * (badAt G f v * fluct G f n v) ≤
      badAt G f v ^ 2 + g^2 * fluct G f n v ^ 2 := by
    nlinarith only [sq_nonneg (badAt G f v - g * fluct G f n v)]
  have hmean := expect_le_expect (s := univ) (fun v _ ↦ hb v)
  simp only [expect_add_distrib, ← mul_expect] at hmean
  have hvar := (fluct_bounds G f hr hr1 hs n).2
  change g^2 * _ ≤ δ at hvar
  have hcorr : (𝔼 v, badAt G f v * fluct G f n v) ≤ δ / g := by
    apply (le_div_iff₀ hg).2
    linarith only [hmean, hvar, badAt_sq G f]
  have hsplit (v : V) : badAt G f v * countMean G f n v =
      badAt G f v * fluct G f n v + (n * δ) * badAt G f v := by dsimp [fluct, δ]; ring
  simp only [hsplit, expect_add_distrib, ← mul_expect]
  change _ + (n * δ) * δ ≤ n * δ^2 + δ / g
  linarith only [hcorr]

private lemma square_bound [Fintype V] [Nonempty V] [Nonempty (Fin d)] (f : V → S)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hs : G.graph.IsWalkBound r) (n : ℕ) :
    (𝔼 v, countSquare G f n v) ≤
      (n * density G f)^2 + (1 + 2 / (1 - r)) * (n * density G f) := by
  induction n with
  | zero => simp [countSquare, paths_zero, countBad, RotationMap.walkDarts]
  | succ n ih =>
    rw [square_succ, Nat.cast_succ]
    have hδ : (𝔼 v, badAt G f v) = density G f := rfl
    rw [hδ]
    have hc := cross_bound G f hr hr1 hs n
    simp only [div_eq_mul_inv] at ih hc ⊢
    nlinarith only [ih, hc, sq_nonneg (density G f)]

private lemma paths_mono {L : Type*} [Fintype L] {n : ℕ} {f h : List L → ℝ}
    (hh : ∀ l, l.length = n → f l ≤ h l) : paths n f ≤ paths n h :=
  expect_le_expect fun τ _ ↦ hh (List.ofFn τ) List.length_ofFn

private lemma paths_add {L : Type*} [Fintype L] (n : ℕ) (f h : List L → ℝ) :
    paths n (fun l ↦ f l + h l) = paths n f + paths n h := expect_add_distrib ..

private lemma paths_mul {L : Type*} [Fintype L] (n : ℕ) (a : ℝ) (f : List L → ℝ) :
    paths n (fun l ↦ a * f l) = a * paths n f := (mul_expect ..).symm

private lemma reverse_avg [Fintype V] (n : ℕ) (h : V → V → ℝ) :
    (𝔼 v, paths n (fun l ↦ h v (G.graph.walkEnd v l))) =
      𝔼 u, paths n (fun l ↦ h (G.graph.walkEnd u l) u) := by
  let step (p : V × List (Fin d)) (j : Fin d) : V × List (Fin d) :=
    ((G.graph.rot (p.1, j)).1, (G.graph.rot (p.1, j)).2 :: p.2)
  have he (l : List (Fin d)) (p : V × List (Fin d)) :
      (l.foldl step p).1 = G.graph.walkEnd p.1 l := by
    induction l generalizing p with
    | nil => rfl
    | cons j l ih => exact ih _
  let R := G.graph.power n
  have hend (p : V × (Fin n → Fin d)) : (R.rot p).1 = G.graph.walkEnd p.1 (List.ofFn p.2) :=
    he _ (p.1, [])
  simp only [paths]
  rw [← prod_mean (fun p : V × (Fin n → Fin d) ↦ h p.1 (G.graph.walkEnd p.1 (List.ofFn p.2))),
    ← prod_mean (fun p : V × (Fin n → Fin d) ↦ h (G.graph.walkEnd p.1 (List.ofFn p.2)) p.1)]
  simp_rw [← hend]
  apply Fintype.expect_equiv (Function.Involutive.toPerm R.rot R.rot_rot)
  intro p
  change h p.1 (R.rot p).1 = h (R.rot (R.rot p)).1 (R.rot p).1
  rw [R.rot_rot]

private lemma distance_end (v : V) (l : List (Fin d)) :
    (distanceGraph G).edist v (G.graph.walkEnd v l) ≤ (l.length : ℕ∞) := by
  induction l generalizing v with
  | nil => simp
  | cons j l ih =>
    let w := (G.graph.rot (v, j)).1
    calc
      _ ≤ (distanceGraph G).edist v w + (distanceGraph G).edist w (G.graph.walkEnd w l) :=
        SimpleGraph.edist_triangle
      _ ≤ (1 : ℕ∞) + l.length := add_le_add (dart_near G (t := 1) (by decide) (v, j)) (ih w)
      _ = _ := by simp [add_comm]

private noncomputable def splitMean (v : V) (i k : ℕ) (h : V → (V × Fin d) → ℝ) : ℝ :=
  paths i fun l ↦
    let u := G.graph.walkEnd v l
    𝔼 j, paths k fun r ↦ h (G.graph.walkEnd (G.graph.rot (u, j)).1 r) (u, j)

private lemma split_zero (v : V) (k : ℕ) (h : V → (V × Fin d) → ℝ) :
    splitMean G v 0 k h = 𝔼 j, paths k fun r ↦ h (G.graph.walkEnd (G.graph.rot (v, j)).1 r)
      (v, j) := by simp [splitMean, paths_zero]

private lemma split_succ (v : V) (i k : ℕ) (h : V → (V × Fin d) → ℝ) :
    splitMean G v (i+1) k h = 𝔼 j, splitMean G (G.graph.rot (v,j)).1 i k h := by
  simp [splitMean, paths_succ]

private lemma paths_sum_marks (v : V) (n : ℕ) (h : V → (V × Fin d) → ℝ) :
    paths n (fun l ↦ ((G.graph.walkDarts v l).map (h (G.graph.walkEnd v l))).sum) =
      ∑ i ∈ range n, splitMean G v i (n - 1 - i) h := by
  induction n generalizing v with
  | zero => simp [paths_zero, RotationMap.walkDarts]
  | succ n ih =>
    rw [paths_succ, Finset.sum_range_succ', split_zero]
    simp only [RotationMap.walkDarts, RotationMap.walkEnd_cons, List.map_cons, List.sum_cons,
      paths_add, expect_add_distrib, ih, Nat.add_sub_cancel, Nat.sub_zero, split_succ]
    rw [expect_sum_comm]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show n - (i + 1) = n - 1 - i by omega]

/-! ### Stop lengths and the mass of short walks -/

private noncomputable def killedPay (n : ℕ) (v : V) (h : V → List (V × Fin d) → ℝ) : ℝ :=
  paths (L := Fin d × Fin t) n fun l ↦ (killedRun G v l).elim 0 (fun p ↦ h p.1 p.2)

private lemma stop_mean (ht : 1 ≤ t) (x y : ℝ) :
    (𝔼 s : Fin t, if s.val = 0 then x else y) = x / t + (1 - (t : ℝ)⁻¹) * y := by
  classical
  have hp (s : Fin t) : (if s.val = 0 then x else y) = y + if s = ⟨0, ht⟩ then x-y else 0 := by
    by_cases he : s = ⟨0, ht⟩
    · simp [he]
    · have hn : s.val ≠ 0 := fun h ↦ he (Fin.ext h)
      simp [hn, he]
  let instStop : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  simp_rw [hp]
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, Fintype.card_fin]
  ring

private lemma killedPay_succ (ht : 1 ≤ t) (hd : 0 < d) (n : ℕ) (v : V)
    (h : V → List (V × Fin d) → ℝ) :
    killedPay (t := t) G (n+1) v h = 𝔼 j : Fin d,
      (h (G.graph.rot (v,j)).1 [(v,j)] / t + (1 - (t : ℝ)⁻¹) *
        killedPay (t := t) G n (G.graph.rot (v,j)).1 (fun b es ↦ h b ((v,j)::es))) := by
  let instPort : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let instStop : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  rw [killedPay, paths_succ, prod_mean]
  apply expect_congr rfl
  intro j _
  rw [← stop_mean ht]
  apply expect_congr rfl
  intro s _
  by_cases hz : s.val = 0
  · simp [paths, killedRun, hz]
  · simp only [hz, ↓reduceIte, paths, killedPay]
    apply expect_congr rfl
    intro τ _
    simp only [killedRun, hz, ↓reduceIte]
    cases killedRun G (G.graph.rot (v,j)).1 (List.ofFn τ) <;> rfl

private lemma killed_law (ht : 1 ≤ t) (hd : 0 < d) (n : ℕ) (v : V)
    (h : V → List (V × Fin d) → ℝ) :
    killedPay (t := t) G n v h = ∑ k ∈ range n, (1 - (t : ℝ)⁻¹)^k / t *
      paths (k+1) (fun l ↦ h (G.graph.walkEnd v l) (G.graph.walkDarts v l)) := by
  induction n generalizing v h with
  | zero => simp [killedPay, paths_zero, killedRun]
  | succ n ih =>
    rw [killedPay_succ G ht hd, sum_range_succ']
    simp only [ih, expect_add_distrib, ← mul_expect, expect_sum_comm, ← expect_div, pow_zero,
      paths_succ (n := 0), paths_zero, RotationMap.walkEnd_cons, RotationMap.walkEnd_nil,
      RotationMap.walkDarts]
    rw [add_comm]
    congr 1
    · rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [paths_succ (k + 1)]
      simp only [RotationMap.walkEnd_cons, RotationMap.walkDarts, pow_succ, div_eq_mul_inv]
      ring
    · ring

private noncomputable def verdict (c : Coordinates G t) (F : V → Alphabet S d t)
    (a b : V) (e : V × Fin d) : Prop :=
  localTest G (opinion G c a (F a)) (opinion G c b (F b)) e

private noncomputable def rejectRun (c : Coordinates G t) (F : V → Alphabet S d t)
    (a b : V) (es : List (V × Fin d)) : ℝ := loss (∀ e ∈ es, verdict G c F a b e)

private noncomputable def rejection [Fintype V] (c : Coordinates G t) (F : V → Alphabet S d t)
    (n : ℕ) : ℝ := 𝔼 v, paths n fun l ↦
      rejectRun G c F v (G.graph.walkEnd v l) (G.graph.walkDarts v l)

private lemma killed_rejection_eq [Fintype V] (ht : 1 ≤ t) (hd : 0 < d) (c : Coordinates G t)
    (F : V → Alphabet S d t) : (𝔼 e, loss (acceptsPower G c F e)) =
      ∑ k ∈ range (5 * t), (1 - (t : ℝ)⁻¹)^k / t * rejection G c F (k+1) := by
  rw [prod_mean]
  have h (v : V) : (𝔼 τ : WalkLabel d t, loss (acceptsPower G c F (v,τ))) =
      killedPay (t := t) G (5 * t) v (rejectRun G c F v) := by
    apply expect_congr rfl
    intro τ _
    unfold acceptsPower powerHead powerConstraint
    cases killedRun G v (List.ofFn τ) with
    | none => simp [loss]
    | some p => rfl
  simp_rw [h, killed_law G ht hd]
  rw [expect_sum_comm]
  simp only [← mul_expect, rejection]

private lemma reject_nonneg (c : Coordinates G t) (F : V → Alphabet S d t) [Fintype V] (n : ℕ) :
    0 ≤ rejection G c F n := expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ loss_nonneg _

private lemma survive_short (ht : 1 ≤ t) {k : ℕ} (hk : 2 * k ≤ t) :
    (1/2 : ℝ) ≤ (1 - (t : ℝ)⁻¹)^k := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpos : (0 : ℝ) < t := by positivity
  have hi : 0 ≤ (1 - (t : ℝ)⁻¹) := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht')
  have hb : 1 - k / (t : ℝ) ≤ (1 - (t : ℝ)⁻¹)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkk : 2 * k ≤ t := by omega
      have hx := mul_le_mul_of_nonneg_right (ih hkk) hi
      rw [pow_succ, Nat.cast_succ]
      simp only [div_eq_mul_inv] at hx ⊢
      nlinarith only [hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (t : ℝ)⁻¹)]
  apply le_trans _ hb
  have hk' : (2 : ℝ)*k ≤ t := by exact_mod_cast hk
  linarith only [(div_le_iff₀ hpos).2 (show (k : ℝ) ≤ (1 / 2 : ℝ) * t by linarith only [hk'])]

private lemma short_rejections [Fintype V] (ht : 1 ≤ t) (hd : 0 < d) (c : Coordinates G t)
    (F : V → Alphabet S d t) (m : ℕ) (hm : m ≤ 5 * t) (hshort : ∀ k < m, 2 * k ≤ t) :
    (∑ k ∈ range m, rejection G c F (k+1)) ≤ (2*t) * (𝔼 e, loss (acceptsPower G c F e)) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hi : 0 ≤ 1 - (t : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast ht))
  rw [killed_rejection_eq G ht hd, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun k _ _ ↦ ?_))
  · apply sum_le_sum
    intro k hk
    have hs := survive_short ht (hshort k (mem_range.mp hk))
    have hscaled : (1 : ℝ) ≤ (2*t) * ((1 - (t : ℝ)⁻¹)^k / t) := by
      calc
        _ ≤ 2 * (1 - (t : ℝ)⁻¹)^k := by linarith only [hs]
        _ = _ := by field_simp
    simpa only [mul_assoc, one_mul] using
      mul_le_mul_of_nonneg_right hscaled (reject_nonneg G c F (k+1))
  · exact mul_nonneg (by positivity) (mul_nonneg (div_nonneg (pow_nonneg hi _) ht'.le)
      (reject_nonneg G c F (k+1)))

/-! ### Votes from the two sides of a marked dart -/

private noncomputable def vote (c : Coordinates G t) (F : V → Alphabet S d t) (a u : V) : S :=
  (opinion G c a (F a) u).getD (center G c F u)

private noncomputable def agrees (c : Coordinates G t) (F : V → Alphabet S d t)
    (a u : V) (s : S) : ℝ := by
  classical
  exact if vote G c F a u = s then 1 else 0

private noncomputable def votes (c : Coordinates G t) (F : V → Alphabet S d t)
    (u : V) (s : S) (i : ℕ) : ℝ := paths i fun l ↦ agrees G c F (G.graph.walkEnd u l) u s

private lemma plurality [Fintype S] [Nonempty S] [Nonempty (Fin d)] (c : Coordinates G t)
    (F : V → Alphabet S d t) (r : ℕ) : ∃ f : V → S, ∀ u,
    (r : ℝ) ≤ Fintype.card S * ∑ i ∈ range r, votes G c F u (f u) i := by
  classical
  let m (u : V) (s : S) := ∑ i ∈ range r, votes G c F u s i
  have total (u : V) : ∑ s, m u s = r := by
    simp only [m, votes, paths]
    rw [sum_comm]
    simp_rw [← expect_sum_comm]
    simp [agrees]
  have pick (u : V) := exists_max_image univ (m u) univ_nonempty
  choose f hfmem hmax using pick
  refine ⟨f, fun u ↦ ?_⟩
  calc
    _ = ∑ s, m u s := (total u).symm
    _ ≤ ∑ _s : S, m u (f u) := sum_le_sum fun s hs ↦ hmax u s hs
    _ = _ := by simp [m]

private noncomputable def mark (c : Coordinates G t) (F : V → Alphabet S d t) (f : V → S)
    (a b : V) (e : V × Fin d) : ℝ := loss (acceptsBase G f e) * loss (verdict G c F a b e)

private lemma mark_nonneg (c : Coordinates G t) (F : V → Alphabet S d t) (f : V → S)
    (a b : V) (e : V × Fin d) : 0 ≤ mark G c F f a b e :=
  mul_nonneg (loss_nonneg _) (loss_nonneg _)

private lemma neighbor_views (e : V × Fin d) (l : List (Fin d)) (hl : l.length < t) :
    (distanceGraph G).edist (G.graph.walkEnd e.1 l) e.1 ≤ (t : ℕ∞) ∧
    (distanceGraph G).edist (G.graph.walkEnd e.1 l) (G.graph.rot e).1 ≤ (t : ℕ∞) := by
  have hdist := distance_end G e.1 l
  rw [SimpleGraph.edist_comm] at hdist
  refine ⟨hdist.trans (by exact_mod_cast hl.le), ?_⟩
  calc
    _ ≤ (distanceGraph G).edist (G.graph.walkEnd e.1 l) e.1 +
        (distanceGraph G).edist e.1 (G.graph.rot e).1 := SimpleGraph.edist_triangle
    _ ≤ (l.length : ℕ∞) + 1 := add_le_add hdist (dart_near G (t := 1) (by decide) e)
    _ ≤ _ := by exact_mod_cast hl

private lemma local_implies_votes (c : Coordinates G t) (F : V → Alphabet S d t) (a b : V)
    (e : V × Fin d) (hau : (distanceGraph G).edist a e.1 ≤ (t : ℕ∞))
    (hav : (distanceGraph G).edist a (G.graph.rot e).1 ≤ (t : ℕ∞))
    (hbu : (distanceGraph G).edist b e.1 ≤ (t : ℕ∞))
    (hbv : (distanceGraph G).edist b (G.graph.rot e).1 ≤ (t : ℕ∞))
    (hl : verdict G c F a b e) : G.constraint e (vote G c F a e.1) (vote G c F b (G.graph.rot e).1)
    := by
  delta verdict localTest at hl
  simp only [opinion, dite_eq_left hau, dite_eq_left hav, dite_eq_left hbu,
    dite_eq_left hbv, reduceCtorEq, false_or, Option.some.injEq] at hl
  obtain ⟨x, y, hx, _, _, hy, hxy⟩ := hl
  simpa only [vote, opinion, dite_eq_left hau, dite_eq_left hbv, Option.getD_some, hx, hy] using hxy

private lemma mark_lower (c : Coordinates G t) (F : V → Alphabet S d t) (f : V → S)
    (e : V × Fin d) (l r : List (Fin d)) (hl : l.length < t) (hr : r.length < t) :
    let a := G.graph.walkEnd e.1 l
    let b := G.graph.walkEnd (G.graph.rot e).1 r
    loss (acceptsBase G f e) * agrees G c F a e.1 (f e.1) *
      agrees G c F b (G.graph.rot e).1 (f (G.graph.rot e).1) ≤ mark G c F f a b e := by
  intro a b
  have ha := neighbor_views G e l hl
  have hb := neighbor_views G (G.graph.rot e) r hr
  rw [G.graph.rot_rot] at hb
  by_cases hx : vote G c F a e.1 = f e.1 <;> by_cases hy : vote G c F b (G.graph.rot e).1 =
      f (G.graph.rot e).1
  · have himp (h : verdict G c F a b e) : acceptsBase G f e := by
      simpa only [acceptsBase, hx, hy] using local_implies_votes G c F a b e ha.1 ha.2 hb.2 hb.1 h
    by_cases hsat : acceptsBase G f e
    · simp [mark, agrees, loss, hsat]
    · have hbad : ¬ verdict G c F a b e := fun h ↦ hsat (himp h)
      simp [mark, agrees, hx, hy, loss, hbad]
  all_goals simpa only [agrees, hx, hy, ↓reduceIte, mul_zero, zero_mul, mul_one] using
    mark_nonneg G c F f a b e

private noncomputable def splitMass [Fintype V] (c : Coordinates G t) (F : V → Alphabet S d t)
    (f : V → S) (i k : ℕ) : ℝ := 𝔼 v, splitMean G v i k (mark G c F f v)

private lemma splitMass_nonneg [Fintype V] (c : Coordinates G t) (F : V → Alphabet S d t)
    (f : V → S) (i k : ℕ) : 0 ≤ splitMass G c F f i k :=
  expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦
    expect_nonneg fun _ _ ↦ mark_nonneg G c F f _ _ _

private lemma splitMass_lower [Fintype V] (c : Coordinates G t) (F : V → Alphabet S d t)
    (f : V → S) {i k : ℕ} (hi : i < t) (hk : k < t) :
    (𝔼 e : V × Fin d, loss (acceptsBase G f e) * votes G c F e.1 (f e.1) i *
      votes G c F (G.graph.rot e).1 (f (G.graph.rot e).1) k) ≤ splitMass G c F f i k := by
  let H (a u : V) := 𝔼 j : Fin d, paths k (fun r ↦
    mark G c F f a (G.graph.walkEnd (G.graph.rot (u,j)).1 r) (u,j))
  change _ ≤ 𝔼 v, paths i (fun l ↦ H v (G.graph.walkEnd v l))
  rw [reverse_avg, prod_mean]
  apply expect_le_expect
  intro u _
  change _ ≤ 𝔼 τ : Fin i → Fin d, 𝔼 j : Fin d, _
  rw [expect_comm univ univ (fun τ j ↦ paths k (fun r ↦
    mark G c F f (G.graph.walkEnd u (List.ofFn τ)) (G.graph.walkEnd (G.graph.rot (u,j)).1 r)
      (u,j)))]
  apply expect_le_expect
  intro j _
  let e := (u,j)
  let A (l : List (Fin d)) := agrees G c F (G.graph.walkEnd u l) u (f u)
  let B (r : List (Fin d)) := agrees G c F (G.graph.walkEnd (G.graph.rot e).1 r)
    (G.graph.rot e).1 (f (G.graph.rot e).1)
  let z := loss (acceptsBase G f e)
  calc
    _ = paths i (fun l ↦ paths k (fun r ↦ z * A l * B r)) := by
      simp only [paths, ← expect_mul, ← mul_expect]
      rfl
    _ ≤ _ := by
      change _ ≤ paths i (fun l ↦ paths k (fun r ↦ mark G c F f (G.graph.walkEnd u l)
        (G.graph.walkEnd (G.graph.rot e).1 r) e))
      apply paths_mono
      intro l hl
      apply paths_mono
      intro r hr
      exact mark_lower G c F f e l r (hl.trans_lt hi) (hr.trans_lt hk)

private lemma rectangle_lower [Fintype V] [Fintype S] [Nonempty S] (c : Coordinates G t)
    (F : V → Alphabet S d t) (r : ℕ) (hr : r ≤ t) (f : V → S)
    (hf : ∀ u, (r : ℝ) ≤ Fintype.card S * ∑ i ∈ range r, votes G c F u (f u) i) :
    (r / (Fintype.card S : ℝ)) ^ 2 * density G f ≤
      ∑ i ∈ range r, ∑ k ∈ range r, splitMass G c F f i k := by
  let M (v : V) := ∑ i ∈ range r, votes G c F v (f v) i
  let a := (r : ℝ) / Fintype.card S
  have hq : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hM (u : V) : a ≤ M u := (div_le_iff₀ hq).2 (by simpa only [mul_comm] using hf u)
  have ha : 0 ≤ a := by positivity
  have hδ : density G f = 𝔼 e, loss (acceptsBase G f e) :=
    (prod_mean (fun e : V × Fin d ↦ loss (acceptsBase G f e))).symm
  have expand (e : V × Fin d) : loss (acceptsBase G f e) * (M e.1 * M (G.graph.rot e).1) =
      ∑ i ∈ range r, ∑ k ∈ range r, loss (acceptsBase G f e) * votes G c F e.1 (f e.1) i *
        votes G c F (G.graph.rot e).1 (f (G.graph.rot e).1) k := by
    simp only [M, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [hδ, mul_expect]
  calc
    _ ≤ 𝔼 e, loss (acceptsBase G f e) * (M e.1 * M (G.graph.rot e).1) := by
      apply expect_le_expect
      intro e _
      have hprod := mul_le_mul (hM e.1) (hM (G.graph.rot e).1) ha (ha.trans (hM e.1))
      change a^2 * loss (acceptsBase G f e) ≤ _
      rw [mul_comm, sq]
      exact mul_le_mul_of_nonneg_left hprod (loss_nonneg _)
    _ = ∑ i ∈ range r, ∑ k ∈ range r, 𝔼 e : V × Fin d, loss (acceptsBase G f e) *
        votes G c F e.1 (f e.1) i * votes G c F (G.graph.rot e).1 (f (G.graph.rot e).1) k := by
      simp_rw [expand, expect_sum_comm]
    _ ≤ _ := sum_le_sum fun i hi ↦ sum_le_sum fun k hk ↦
      splitMass_lower G c F f ((mem_range.mp hi).trans_le hr) ((mem_range.mp hk).trans_le hr)

private lemma rect_triangle (r m : ℕ) (hm : ∀ i < r, ∀ j < r, i + j < m)
    (h : ℕ → ℕ → ℝ) (hn : ∀ i j, 0 ≤ h i j) :
    (∑ i ∈ range r, ∑ j ∈ range r, h i j) ≤ ∑ k ∈ range m, ∑ i ∈ range (k+1), h i (k-i) := by
  classical
  let s := range r ×ˢ range r
  let T := (range m).sigma (fun k ↦ range (k+1))
  let idx (p : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨p.1 + p.2, p.1⟩
  let val (p : Σ _ : ℕ, ℕ) := h p.2 (p.1-p.2)
  have inj : Function.Injective idx := by
    rintro ⟨a,b⟩ ⟨c,d'⟩ he
    have hsum := congrArg Sigma.fst he
    have hfirst := congrArg (fun e : Σ _ : ℕ, ℕ ↦ e.2) he
    simp only [idx] at hsum hfirst
    congr 1
    omega
  have hsub : s.image idx ⊆ T := by
    intro x hx
    obtain ⟨⟨i,j⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    exact mem_sigma.mpr ⟨mem_range.mpr (hm i (mem_range.mp hi) j (mem_range.mp hj)),
      mem_range.mpr (by change i < i+j+1; omega)⟩
  calc
    _ = ∑ p ∈ s, val (idx p) := by simp [s, val, idx, sum_product]
    _ = ∑ x ∈ s.image idx, val x := (sum_image inj.injOn).symm
    _ ≤ ∑ x ∈ T, val x := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hn _ _
    _ = _ := by simp [T, val, sum_sigma']

/-! ### Combining the two moments -/

private lemma hits_young (c : Coordinates G t) (F : V → Alphabet S d t) (f : V → S)
    (a b : V) (es : List (V × Fin d)) (z : ℝ) (hz : 0 ≤ z) :
    2 * z * (es.map (mark G c F f a b)).sum ≤
      ((es.map fun e ↦ loss (acceptsBase G f e)).sum)^2 + z^2 * rejectRun G c F a b es := by
  classical
  let B (e : V × Fin d) := loss (acceptsBase G f e)
  have hle (e : V × Fin d) : mark G c F f a b e ≤ B e := by
    unfold mark
    apply mul_le_of_le_one_right (loss_nonneg _)
    unfold loss
    split <;> norm_num
  by_cases hall : ∀ e ∈ es, verdict G c F a b e
  · have hzero : (es.map (mark G c F f a b)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      simp [mark, loss, hall e he]
    have hacc : rejectRun G c F a b es = 0 := ite_eq_left hall
    rw [hzero, hacc, mul_zero, mul_zero, add_zero]
    exact sq_nonneg _
  · have hsum : (es.map (mark G c F f a b)).sum ≤ (es.map B).sum := by
      clear hall
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hle e) ih
    have h := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz)
    simp only [rejectRun, loss, hall, ↓reduceIte, mul_one]
    change _ ≤ (es.map B).sum ^ 2 + z^2
    nlinarith only [h, sq_nonneg ((es.map B).sum - z)]

private lemma hits_length [Fintype V] (c : Coordinates G t) (F : V → Alphabet S d t) (f : V → S)
    (k : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    2 * z * (∑ i ∈ range (k+1), splitMass G c F f i (k-i)) ≤
      (𝔼 v, countSquare G f (k+1) v) + z^2 * rejection G c F (k+1) := by
  let H (v : V) (l : List (Fin d)) := ((G.graph.walkDarts v l).map
    (mark G c F f v (G.graph.walkEnd v l))).sum
  have hex : (𝔼 v, paths (k+1) (H v)) = ∑ i ∈ range (k+1), splitMass G c F f i (k-i) := by
    simp only [H, paths_sum_marks, Nat.add_sub_cancel, expect_sum_comm, splitMass]
  rw [← hex, mul_expect, rejection, mul_expect, ← expect_add_distrib]
  apply expect_le_expect
  intro v _
  rw [← paths_mul, countSquare, ← paths_mul, ← paths_add]
  exact paths_mono fun l _ ↦ hits_young G c F f v _ _ z hz

private lemma moment_comparison [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
    [Nonempty (Fin d)] {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hs : G.graph.IsWalkBound ρ)
    (ht : 1 ≤ t) (hd : 0 < d) (c : Coordinates G t) (F : V → Alphabet S d t)
    (r m : ℕ) (hr : r ≤ t) (hm : m ≤ t) (hshort : ∀ k < m, 2 * k ≤ t)
    (hrect : ∀ i < r, ∀ k < r, i + k < m) (f : V → S)
    (hf : ∀ u, (r : ℝ) ≤ Fintype.card S * ∑ i ∈ range r, votes G c F u (f u) i)
    (z : ℝ) (hz : 0 ≤ z) :
    2 * z * ((r / (Fintype.card S : ℝ))^2 * density G f) ≤
      t * ((t * density G f)^2 + (1 + 2 / (1 - ρ)) * (t * density G f)) +
        z^2 * ((2*t) * (𝔼 e, loss (acceptsPower G c F e))) := by
  let δ := density G f
  let C := 1 + 2 / (1 - ρ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hδ : 0 ≤ δ := expect_nonneg fun v _ ↦ (badAt_bounds G f v).1
  have first := (rectangle_lower G c F r hr f hf).trans
    (rect_triangle r m hrect _ (splitMass_nonneg G c F f))
  have bound (k : ℕ) (hk : k ∈ range m) : (𝔼 v, countSquare G f (k+1) v) ≤
      (t*δ)^2 + C*(t*δ) := by
    have hkt : ((k+1 : ℕ) : ℝ) ≤ t := by exact_mod_cast ((mem_range.mp hk).trans_le hm)
    have hx := mul_le_mul_of_nonneg_right hkt hδ
    apply (square_bound G f hρ hρ1 hs _).trans
    exact add_le_add (pow_le_pow_left₀ (by positivity) hx 2) (mul_le_mul_of_nonneg_left hx hC)
  calc
    _ ≤ 2*z * _ := mul_le_mul_of_nonneg_left first (by positivity)
    _ = ∑ k ∈ range m, 2*z * ∑ i ∈ range (k+1), splitMass G c F f i (k-i) := mul_sum ..
    _ ≤ ∑ k ∈ range m, (((t:ℝ)*δ)^2 + C*(t*δ) + z^2 * rejection G c F (k+1)) := by
      apply sum_le_sum
      intro k hk
      exact (hits_length G c F f k z hz).trans (add_le_add (bound k hk) le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      · exact mul_le_mul_of_nonneg_left (short_rejections G ht hd c F m (by omega) hshort)
          (sq_nonneg z)

private lemma moment_to_gap {T q r δ C P : ℝ} (hT : 0 < T) (hq : 0 < q) (hC : 0 < C)
    (hr : T ≤ 4 * r) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (hm : ∀ z : ℝ, 0 ≤ z → 2 * z * ((r / q)^2 * δ) ≤
      T * ((T*δ)^2 + C * (T*δ)) + z^2 * ((2*T)*P)) :
    (2 * ((4*q)^2)^2 * (1+C))⁻¹ * min (T*δ) 1 ≤ P := by
  let D := (4*q)^2
  let x := T*δ
  let z := D*(x+C)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hx : 0 ≤ x := mul_nonneg hT.le hδ
  have hy : 0 < x+C := add_pos_of_nonneg_of_pos hx hC
  have hz : 0 < z := mul_pos hD hy
  have hr' : T / (4*q) ≤ r / q := by
    rw [div_le_div_iff₀ (by positivity) hq]
    nlinarith only [mul_le_mul_of_nonneg_right hr hq.le]
  have hsmall := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr' 2) hδ)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz.le)
  have hnorm : 2*z*((T/(4*q))^2*δ) = T*(2*(x+C)*x) := by
    dsimp only [z, D, x]
    field_simp
  have hlarge := hsmall.trans (hm z hz.le)
  rw [hnorm] at hlarge
  have hcancel : 2*(x+C)*x ≤ x^2 + C*x + 2*z^2*P := by
    apply (mul_le_mul_iff_right₀ hT).mp
    calc
      _ ≤ _ := hlarge
      _ = _ := by dsimp only [x]; ring
  have hxP : x ≤ (2*D^2*P)*(x+C) := by
    apply (mul_le_mul_iff_right₀ hy).mp
    dsimp only [z] at hcancel
    nlinarith only [hcancel]
  have hK : 0 ≤ 2*D^2*P := by positivity
  have hmin : min x 1 ≤ (2*D^2*P)*(1+C) := by
    rcases le_total x 1 with h | h
    · exact (min_le_left _ _).trans (hxP.trans (mul_le_mul_of_nonneg_left (by linarith) hK))
    · have hxp : 0 < x := lt_of_lt_of_le zero_lt_one h
      have hp := mul_le_mul_of_nonneg_left
        (show x+C ≤ x*(1+C) by nlinarith only [mul_le_mul_of_nonneg_right h hC.le]) hK
      apply (min_le_right _ _).trans
      apply (mul_le_mul_iff_right₀ hxp).mp
      calc x*1 = x := mul_one _
           _ ≤ _ := hxP.trans hp
           _ = _ := by ring
  change (2 * D^2 * (1+C))⁻¹ * min x 1 ≤ P
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith only [hmin]

private lemma labelling_gap [Fintype V] [Nonempty V] [Fintype S] [Nonempty S] [Nonempty (Fin d)]
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hs : G.graph.IsWalkBound ρ) (ht : 1 ≤ t) (hd : 0 < d)
    (c : Coordinates G t) (F : V → Alphabet S d t) :
    (2 * ((4*(Fintype.card S : ℝ))^2)^2 * (1+(1+2/(1-ρ))))⁻¹ *
      (t * min G.baseUnsat (1 / (t : ℝ))) ≤ 𝔼 e, loss (acceptsPower G c F e) := by
  let r := (t+3)/4
  let m := 2*r-1
  have hr : r ≤ t := by dsimp only [r]; omega
  have hm : m ≤ t := by dsimp only [m,r]; omega
  obtain ⟨f, hf⟩ := plurality G c F r
  have hbase : G.baseUnsat ≤ density G f := by
    rw [baseReal]
    exact (ciInf_le (loss_bdd (acceptsBase G)) f).trans_eq (prod_mean _)
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hC : 0 < 1 + 2 / (1 - ρ) := by positivity
  have hp := moment_to_gap ht' (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card S) hC
    (show (t : ℝ) ≤ 4*r by exact_mod_cast (show t ≤ 4*r by dsimp [r]; omega))
    (show 0 ≤ density G f from expect_nonneg fun u _ ↦ (badAt_bounds G f u).1)
    (show 0 ≤ 𝔼 e, loss (acceptsPower G c F e) from expect_nonneg fun _ _ ↦ loss_nonneg _)
    (moment_comparison G hρ hρ1 hs ht hd c F r m hr hm
      (by dsimp [m,r]; omega) (by dsimp [m,r]; omega) f hf)
  apply le_trans _ hp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_min_of_nonneg _ _ ht'.le, mul_one_div_cancel ht'.ne']
  exact min_le_min_right _ (mul_le_mul_of_nonneg_left hbase ht'.le)

open Matrix

private lemma signed_to_walk [Fintype V] [DecidableEq V] [Nonempty (Fin d)] {lam ρ : ℝ}
    (hρ : 0 ≤ ρ) (hplus : lam ≤ d * ρ) (hminus : (d : ℝ) - 2 ≤ d * ρ)
    (loops : ∀ v, ∃ j, (G.graph.rot (v, j)).1 = v)
    (spect : ∀ x : V → ℝ, ∑ v, x v = 0 → x ⬝ᵥ (G.graph.adjMatrix *ᵥ x) ≤ lam * (x ⬝ᵥ x)) :
    G.graph.IsWalkBound ρ := by
  classical
  apply (G.graph.isWalkBound_iff_isNDLambdaGraph ρ).2
  refine ⟨hρ, RotationMap.isSpectralBound_of_abs_dotProduct_le G.graph.adjMatrix_transpose
    (fun x hx ↦ by rw [G.graph.sum_adjMatrix_mulVec_eq, hx, mul_zero]) (by positivity) ?_⟩
  intro x hx
  simp only [Fintype.card_fin]
  have hxx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun v _ ↦ mul_self_nonneg (x v)
  apply abs_le.mpr
  refine ⟨?_, (spect x hx).trans (mul_le_mul_of_nonneg_right hplus hxx)⟩
  have loopSum (v : V) : (2 * x v)^2 ≤ ∑ j, (x v + x (G.graph.rot (v,j)).1)^2 := by
    obtain ⟨j, hj⟩ := loops v
    have h := single_le_sum (f := fun i : Fin d ↦ (x v + x (G.graph.rot (v,i)).1)^2)
      (fun i _ ↦ sq_nonneg _) (mem_univ j)
    simpa only [hj, two_mul] using h
  have hlow : 4 * (x ⬝ᵥ x) ≤ ∑ p : V × Fin d, (x p.1 + x (G.graph.rot p).1)^2 := by
    rw [Fintype.sum_prod_type, dotProduct, mul_sum]
    exact sum_le_sum fun v _ ↦ (by nlinarith only [loopSum v])
  rw [G.graph.sum_add_sq_eq, Fintype.card_fin] at hlow
  nlinarith only [hlow, mul_le_mul_of_nonneg_right hminus hxx]

private lemma degenerate_gap [Fintype V] [IsEmpty V] (c : Coordinates G t) :
    G.baseUnsat = 0 ∧ G.killedWalkUnsat c = 0 := by
  delta killedWalkUnsat
  simp [baseUnsat, uniformProb]

private lemma no_symbols_gap [Fintype V] [Nonempty V] [IsEmpty S] (c : Coordinates G t) :
    G.baseUnsat = 0 ∧ G.killedWalkUnsat c = 0 := by
  have instView : IsEmpty (V → Alphabet S d t) :=
    ⟨fun F ↦ isEmptyElim (F (Classical.ofNonempty) ⟨0, by positivity⟩)⟩
  delta killedWalkUnsat
  simp [baseUnsat]

/-- **Gap amplification by killed-walk powering.** For every degree $d$, real $\lambda<d$ and
alphabet size $q$ there is a constant $c>0$ with the following property. Let $G$ be a finite
$d$-regular constraint multigraph over $q$ symbols with a loop at every vertex. For its port
adjacency matrix $A$, suppose $x^{\mathsf T}Ax\le\lambda\,x^{\mathsf T}x$ whenever
$\sum_v x_v=0$ (the unnormalized, signed second eigenvalue bound). For every integer $t\ge1$,
each radius-$t$ ball has an injection into its coordinate set, and the killed-walk power has
$|V|(dt)^{5t}$ directed edges, counting multiplicities. For every choice of those coordinates,
the power is satisfiable exactly when $G$ is, and
$\operatorname{UNSAT}(G^t)\ge c t\min(\operatorname{UNSAT}(G),1/t)$.
Empty dart sets and infima of empty sets of real violation fractions are read as zero.

Source: [J. Radhakrishnan, *Gap Amplification in PCPs Using Lazy Random Walks*
(ICALP 2006, Part I)][radhakrishnan2006lazy] (not read; unverified).

Source: [J. Radhakrishnan and M. Sudan, *On Dinur's Proof of the PCP Theorem*
(§§5.6–5.8)][radhakrishnanSudan2007pcp] (not read; unverified).
The signed spectral formulation and the empty cases are proved here. -/
public theorem killedWalk_gap_amplification (d q : ℕ) (lam : ℝ) (hlam : lam < d) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (V S : Type*) [Fintype V] [DecidableEq V] [Fintype S],
      Fintype.card S = q → ∀ (G : ConstraintGraph V d S),
      (∀ v, ∃ j, (G.graph.rot (v, j)).1 = v) →
      (∀ x : V → ℝ, ∑ v, x v = 0 → x ⬝ᵥ (G.graph.adjMatrix *ᵥ x) ≤ lam * (x ⬝ᵥ x)) →
      ∀ (t : ℕ), 1 ≤ t → Nonempty (Coordinates G t) ∧
        Fintype.card (PowerEdge V d t) = Fintype.card V * (d * t) ^ (5 * t) ∧
        ∀ c : Coordinates G t,
          ((∃ F : V → Alphabet S d t, ∀ e : PowerEdge V d t,
            powerConstraint G c e (F e.1) (F (powerHead G e))) ↔
            ∃ f : V → S, ∀ e : V × Fin d, G.constraint e (f e.1) (f (G.graph.rot e).1)) ∧
          γ * t * min (⨅ f : V → S, (uniformProb (fun e : V × Fin d ↦
            ¬ G.constraint e (f e.1) (f (G.graph.rot e).1)) : ℝ)) (1 / (t : ℝ)) ≤
              G.killedWalkUnsat c := by
  let ρ := max (1/2 : ℝ) (max (lam / d) (1 - 1 / ((d : ℝ) + 1)))
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have hdiv : lam / d < (1 : ℝ) := by
    by_cases hz : d = 0
    · simp [hz]
    · exact (div_lt_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).2 hlam
  have hρ1 : ρ < 1 := max_lt (by norm_num) (max_lt hdiv (by
    have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
    linarith))
  let Q := max (q : ℝ) 1
  have hQ : 0 < Q := zero_lt_one.trans_le (le_max_right ..)
  let γ := (2 * ((4*Q)^2)^2 * (1+(1+2/(1-ρ))))⁻¹
  have hdiff : 0 < 1-ρ := sub_pos.mpr hρ1
  refine ⟨γ, by dsimp only [γ]; positivity, ?_⟩
  intro V S instV instEq instS hq G loops spect t ht
  obtain ⟨c, _, _, _, _, _, hcount, _⟩ := killed_walk_power_wanted d t G ht
  refine ⟨⟨c⟩, hcount, fun coord ↦ ⟨killedWalk_satisfiable_iff ht coord, ?_⟩⟩
  change γ * t * min G.baseUnsat (1 / (t : ℝ)) ≤ G.killedWalkUnsat coord
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain ⟨h0,h1⟩ := degenerate_gap G coord
    rw [h0, h1, min_eq_left (by positivity), mul_zero]
  rcases isEmpty_or_nonempty S with hS | hS
  · obtain ⟨h0,h1⟩ := no_symbols_gap G coord
    rw [h0, h1, min_eq_left (by positivity), mul_zero]
  obtain ⟨j, _⟩ := loops (Classical.ofNonempty)
  have hd : 0 < d := (Nat.zero_le j.val).trans_lt j.isLt
  have instPort : Nonempty (Fin d) := ⟨j⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hplus : lam ≤ d*ρ := by
    rw [mul_comm, ← div_le_iff₀ hd']
    exact (le_max_left ..).trans (le_max_right ..)
  have hminus : (d : ℝ) - 2 ≤ d*ρ := by
    have h := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _) :
      1 - 1 / ((d : ℝ) + 1) ≤ ρ) hd'.le
    apply le_trans _ h
    rw [mul_sub, mul_one, mul_one_div]
    linarith only [show (d : ℝ) / (d+1) ≤ 1 by rw [div_le_one (by positivity)]; linarith]
  have hspec := signed_to_walk G hρ.le hplus hminus loops spect
  have hQc : Q = (Fintype.card S : ℝ) := by
    dsimp only [Q]
    rw [← hq, max_eq_left]
    exact_mod_cast (show 1 ≤ Fintype.card S from Fintype.card_pos)
  rw [powerReal]
  apply le_ciInf
  intro F
  simpa only [γ, hQc, mul_assoc] using labelling_gap G hρ hρ1 hspec ht hd coord F

end Counts

end DinurGraphPowering.ConstraintGraph
