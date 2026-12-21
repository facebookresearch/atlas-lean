/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Prod
public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.GameTheory.MixedStrategyDominance
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.GameTheory.ZeroSumMinimax

/-!
# Never a best response iff strictly dominated by a mixture

A finite decision problem is a real payoff table `A : X → Y → ℝ`: the decision maker picks a row
`x : X`, an unknown state `y : Y` occurs, and the payoff is `A x y`. A belief is a probability
vector `μ : StdSimplex ℝ Y`, and a mixed action is a probability vector `q : StdSimplex ℝ X`.
The theorem of the alternative
`BestReplyAlternative.exists_isBestResponse_iff_not_exists_isStrictlyDominated` says that a row
`a` maximizes expected payoff against some belief exactly when no mixed action earns strictly
more than `a` in every state. The table notion of best response agrees with the pure best
responses `LemkeHowsonWanted.bestResponses₁` of a bimatrix game
(`BestReplyAlternative.mem_bestResponses₁_iff_isBestResponse`).

The game-independent core is `BestReplyAlternative.exists_forall_pos_or_exists_forall_nonpos`:
for any finite real matrix, some row mixture makes every column total positive or some column
mixture makes every row total nonpositive. It follows from von Neumann's minimax theorem
(`matrixGame_exists_isSaddlePointOn`), reindexed along `Fintype.equivFin`, and is applied to the
difference table `A x y - A a y`. If the value of that game is nonpositive, the column player's
saddle strategy is a belief against which `a` is a best response; if the value is positive, the
row player's saddle strategy strictly dominates `a` in every state. The two alternatives exclude
each other by averaging. With no states there is no belief, and every mixture dominates
vacuously.

For a finite strategic game,
`StrategicGame.exists_isBestResponseToBelief_iff_not_exists_isStrictlyDominatedByMixed`
specializes the table to player `i`: rows are the surviving own actions `T`, and states are the
opponent profiles `OpponentProfile S i` (functions on the other players) lying in the
restriction `R`. A full profile is reassembled from an own action and an opponent profile by
`Equiv.piSplitAt` (`StrategicGame.update_eq_piSplitAt_symm`). Beliefs are joint probability
vectors over opponent profiles, not products of independent mixtures. The dominating mixture
must be supported on `T`, the action compared must lie in `T`, and domination is
`StrategicGame.IsStrictlyDominatedByMixed` with restriction `R`. Taking `T` and every `R j` to be
everything gives
`StrategicGame.exists_isBestResponseToBelief_univ_iff_not_exists_isStrictlyDominatedByMixed`.
Against a point-mass belief, a best response is a pure best response
(`StrategicGame.isBestResponseToBelief_single_iff`).

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Section 4.2,
  Lemma 60.1 (the statement used here); the notes to Chapter 4 attribute the result to
  Pearce (1984).
* D. G. Pearce, "Rationalizable strategic behavior and the problem of perfection",
  Econometrica 52 (1984), 1029--1050.
* J. von Neumann, "Zur Theorie der Gesellschaftsspiele", Math. Annalen 100 (1928), 295--320.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity Matrix
open scoped BigOperators

namespace BestReplyAlternative

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Expected payoff of the row `x` of the table `A` against the belief `μ` over states. -/
noncomputable def expectedPayoff (A : X → Y → ℝ) (μ : StdSimplex ℝ Y) (x : X) : ℝ :=
  ∑ y, μ.weights y * A x y

/-- Payoff of the mixed action `q` over rows in the state `y`. -/
noncomputable def mixedPayoff (A : X → Y → ℝ) (q : StdSimplex ℝ X) (y : Y) : ℝ :=
  ∑ x, q.weights x * A x y

omit [Fintype X] in
/-- Against a point-mass belief, the expected payoff is the table entry at that state. -/
@[simp]
theorem expectedPayoff_single (A : X → Y → ℝ) (y : Y) (x : X) :
    expectedPayoff A (StdSimplex.single y) x = A x y := by
  classical
  simp [expectedPayoff, StdSimplex.weights_single, Finsupp.single_apply]

omit [Fintype Y] in
/-- A pure action, as a point mass, earns its own payoff. -/
@[simp]
theorem mixedPayoff_single (A : X → Y → ℝ) (x : X) (y : Y) :
    mixedPayoff A (StdSimplex.single x) y = A x y := by
  classical
  simp [mixedPayoff, StdSimplex.weights_single, Finsupp.single_apply]

/-- The row `a` is a best response to the belief `μ`: no row has a larger expected payoff. -/
def IsBestResponse (A : X → Y → ℝ) (μ : StdSimplex ℝ Y) (a : X) : Prop :=
  ∀ x, expectedPayoff A μ x ≤ expectedPayoff A μ a

/-- The row `a` is strictly dominated by the mixed action `q`: in every state, `q` earns
strictly more than `a`. -/
def IsStrictlyDominated (A : X → Y → ℝ) (a : X) (q : StdSimplex ℝ X) : Prop :=
  ∀ y, A a y < mixedPayoff A q y

/-- Averaging the mixed payoff of `q` over a belief `μ` equals averaging the expected payoffs of
the rows over `q`. -/
theorem sum_mul_mixedPayoff (A : X → Y → ℝ) (μ : StdSimplex ℝ Y) (q : StdSimplex ℝ X) :
    ∑ y, μ.weights y * mixedPayoff A q y = ∑ x, q.weights x * expectedPayoff A μ x := by
  simp only [mixedPayoff, expectedPayoff, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A best response to some belief is not strictly dominated by any mixed action. -/
theorem IsBestResponse.not_isStrictlyDominated {A : X → Y → ℝ} {μ : StdSimplex ℝ Y} {a : X}
    (h : IsBestResponse A μ a) (q : StdSimplex ℝ X) : ¬ IsStrictlyDominated A a q := by
  intro hq
  obtain ⟨y₀, hy₀⟩ : ∃ y, μ.weights y ≠ 0 := by
    by_contra! hzero
    exact μ.weights_ne_zero (Finsupp.ext hzero)
  have hpos : 0 < μ.weights y₀ := lt_of_le_of_ne (μ.weights_nonneg y₀) (Ne.symm hy₀)
  have hlt : expectedPayoff A μ a < ∑ y, μ.weights y * mixedPayoff A q y :=
    Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hq y).le (μ.weights_nonneg y))
      ⟨y₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hq y₀) hpos⟩
  have hle : ∑ x, q.weights x * expectedPayoff A μ x ≤ expectedPayoff A μ a := by
    calc ∑ x, q.weights x * expectedPayoff A μ x
        ≤ ∑ x, q.weights x * expectedPayoff A μ a :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (q.weights_nonneg x)
      _ = expectedPayoff A μ a := by rw [← Finset.sum_mul, q.total_of_fintype, one_mul]
  rw [sum_mul_mixedPayoff] at hlt
  linarith

/-- Sum against the pushforward of a probability vector along an injective map. -/
private theorem sum_map_weights_mul {X' Y' : Type*} [Fintype X'] [Fintype Y'] {f : X' → Y'}
    (hf : Function.Injective f)
    (ν : StdSimplex ℝ X') (g : Y' → ℝ) :
    ∑ y, (ν.map f).weights y * g y = ∑ x, ν.weights x * g (f x) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun y hy => ?_) (fun x => ?_)).symm
  · rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range _ _ hy, zero_mul]
  · rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hf]

/-- **Sign alternative for a finite matrix**, from von Neumann's minimax theorem. For a real
matrix `M` with finitely many, and at least one, rows and columns, either some mixture `q` of the
rows makes every column total `∑ x, q.weights x * M x y` strictly positive, or some mixture `p` of
the columns makes every row total `∑ y, p.weights y * M x y` nonpositive. The proof reindexes
along `Fintype.equivFin` and takes the row (respectively column) strategy of a saddle point when
the value is positive (respectively nonpositive). -/
theorem exists_forall_pos_or_exists_forall_nonpos {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (M : m → n → ℝ) :
    (∃ q : Convexity.StdSimplex ℝ m, ∀ y, 0 < ∑ x, q.weights x * M x y) ∨
      (∃ p : Convexity.StdSimplex ℝ n, ∀ x, ∑ y, p.weights y * M x y ≤ 0) := by
  set eX := Fintype.equivFin m
  set eY := Fintype.equivFin n
  let N : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    fun i j => M (eX.symm i) (eY.symm j)
  obtain ⟨p, ν, hp, hν⟩ :=
    matrixGame_exists_isSaddlePointOn Fintype.card_pos Fintype.card_pos N
  have hrow (i) : (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (N *ᵥ ν.weights) =
      ∑ j, N i j * ν.weights j := by
    simp [StdSimplex.weights_single, Finsupp.single_eq_pi_single, mulVec, dotProduct,
      Pi.single_apply]
  have hcol (j) : p.weights ⬝ᵥ (N *ᵥ (StdSimplex.single (R := ℝ) j).weights) =
      ∑ i, p.weights i * N i j := by
    simp [StdSimplex.weights_single, Finsupp.single_eq_pi_single, mulVec_single, dotProduct]
  rcases le_or_gt (p.weights ⬝ᵥ (N *ᵥ ν.weights)) 0 with hv | hv
  · right
    refine ⟨ν.map eY.symm, fun x => ?_⟩
    have hx := (hp (StdSimplex.single (eX x))).trans hv
    rw [hrow] at hx
    rw [sum_map_weights_mul eY.symm.injective]
    simpa [N, mul_comm] using hx
  · left
    refine ⟨p.map eX.symm, fun y => ?_⟩
    have hy := hv.trans_le (hν (StdSimplex.single (eY y)))
    rw [hcol] at hy
    rw [sum_map_weights_mul eX.symm.injective]
    simpa [N] using hy

/-- **Dichotomy.** For a finite table and any row `a`, some belief makes `a` a best response or some
mixed action strictly dominates `a`. With no states, the second alternative holds vacuously. -/
theorem exists_isBestResponse_or_exists_isStrictlyDominated (A : X → Y → ℝ) (a : X) :
    (∃ μ, IsBestResponse A μ a) ∨ ∃ q, IsStrictlyDominated A a q := by
  cases isEmpty_or_nonempty Y with
  | inl hY => exact Or.inr ⟨StdSimplex.single a, fun y => isEmptyElim y⟩
  | inr hY =>
    have : Nonempty X := ⟨a⟩
    rcases exists_forall_pos_or_exists_forall_nonpos (fun x y => A x y - A a y) with
      ⟨q, hq⟩ | ⟨μ, hμ⟩
    · refine Or.inr ⟨q, fun y => ?_⟩
      have h := hq y
      have hq1 : ∑ x, q.weights x * A a y = A a y := by
        rw [← Finset.sum_mul, q.total_of_fintype, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, hq1] at h
      rw [mixedPayoff]
      linarith
    · refine Or.inl ⟨μ, fun x => ?_⟩
      have h := hμ x
      simp only [mul_sub, Finset.sum_sub_distrib] at h
      rw [expectedPayoff, expectedPayoff]
      linarith

/-- **Theorem of the alternative for a finite decision table** (Osborne–Rubinstein, Lemma 60.1;
Pearce, 1984).
A row `a` is a best response to some belief over the finitely many states exactly when no mixed
action over the finitely many rows earns strictly more than `a` in every state. -/
theorem exists_isBestResponse_iff_not_exists_isStrictlyDominated (A : X → Y → ℝ) (a : X) :
    (∃ μ, IsBestResponse A μ a) ↔ ¬ ∃ q, IsStrictlyDominated A a q := by
  constructor
  · rintro ⟨μ, hμ⟩ ⟨q, hq⟩
    exact hμ.not_isStrictlyDominated q hq
  · intro h
    exact (exists_isBestResponse_or_exists_isStrictlyDominated A a).resolve_right h

/-- The pure best responses `LemkeHowsonWanted.bestResponses₁ A μ` of the row player against
the column mixture `μ` are exactly the rows that are best responses to the belief `μ`. -/
theorem mem_bestResponses₁_iff_isBestResponse (A : X → Y → ℝ) (μ : StdSimplex ℝ Y) (a : X) :
    a ∈ LemkeHowsonWanted.bestResponses₁ A μ ↔ IsBestResponse A μ a := by
  classical
  simp only [LemkeHowsonWanted.bestResponses₁, Finset.mem_filter, Finset.mem_univ, true_and,
    IsBestResponse, expectedPayoff]
  refine forall_congr' fun x => ?_
  simp only [mul_comm]

/-- A row is never a best response, against any belief, exactly when some mixed action strictly
dominates it; in `LemkeHowsonWanted` terms, it lies in no `bestResponses₁ A μ`. -/
theorem forall_not_mem_bestResponses₁_iff (A : X → Y → ℝ) (a : X) :
    (∀ μ, a ∉ LemkeHowsonWanted.bestResponses₁ A μ) ↔ ∃ q, IsStrictlyDominated A a q := by
  simp only [mem_bestResponses₁_iff_isBestResponse, ← not_exists,
    exists_isBestResponse_iff_not_exists_isStrictlyDominated, not_not]

end BestReplyAlternative

namespace StrategicGame

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι]

/-- A profile of the players other than `i`: a joint pure choice of every opponent. -/
abbrev OpponentProfile (S : ι → Type*) (i : ι) : Type _ := ∀ j : {j // j ≠ i}, S j

/-- A unilateral change of player `i` to `b` reassembles `b` with the opponents' part of `σ`,
split off by `Equiv.piSplitAt`. -/
theorem update_eq_piSplitAt_symm (σ : ∀ j, S j) (i : ι) (b : S i) :
    Function.update σ i b = (Equiv.piSplitAt i S).symm (b, (Equiv.piSplitAt i S σ).2) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

variable [Fintype ι] [∀ j, Fintype (S j)]

/-- Expected payoff to player `i` of the pure action `b` against a joint belief `μ` over opponent
profiles. -/
noncomputable def beliefPayoff (G : StrategicGame ι S) (i : ι)
    (μ : StdSimplex ℝ (OpponentProfile S i)) (b : S i) : ℝ :=
  ∑ τ, μ.weights τ * G.payoff i ((Equiv.piSplitAt i S).symm (b, τ))

/-- The joint belief `μ` puts weight only on opponent profiles in the restriction `R`: every
opponent `j` plays in `R j`. The set `R i` is not used. -/
def IsBeliefWithin {i : ι} (μ : StdSimplex ℝ (OpponentProfile S i)) (R : ∀ j, Set (S j)) : Prop :=
  ∀ τ, μ.weights τ ≠ 0 → ∀ j, τ j ∈ R j.1

/-- Against a point-mass belief, the expected payoff is the payoff at that opponent profile. -/
@[simp]
theorem beliefPayoff_single (G : StrategicGame ι S) (i : ι) (τ : OpponentProfile S i) (b : S i) :
    G.beliefPayoff i (StdSimplex.single τ) b = G.payoff i ((Equiv.piSplitAt i S).symm (b, τ)) := by
  classical
  simp [beliefPayoff, StdSimplex.weights_single, Finsupp.single_apply]

/-- `a` is a best response of player `i` to the joint belief `μ` among the actions in `T`: no
action of `T` has a larger expected payoff against `μ`. -/
def IsBestResponseToBelief (G : StrategicGame ι S) (i : ι)
    (μ : StdSimplex ℝ (OpponentProfile S i)) (T : Set (S i)) (a : S i) : Prop :=
  ∀ b ∈ T, G.beliefPayoff i μ b ≤ G.beliefPayoff i μ a

/-- **Point-mass beliefs give pure best responses.** Against the point mass at the opponents'
part of `σ`, the action `a` is a best response among all actions exactly when it is a best
response to `σ` in the sense of `StrategicGame.IsBestResponse`. -/
theorem isBestResponseToBelief_single_iff (G : StrategicGame ι S) (i : ι) (σ : ∀ j, S j)
    (a : S i) :
    G.IsBestResponseToBelief i (StdSimplex.single (Equiv.piSplitAt i S σ).2) Set.univ a ↔
      G.IsBestResponse i σ a := by
  simp only [IsBestResponseToBelief, beliefPayoff_single, Set.mem_univ, forall_const,
    IsBestResponse, update_eq_piSplitAt_symm]

/-- **Never a best response iff strictly dominated, within surviving actions**
(Osborne–Rubinstein, Lemma 60.1; Pearce, 1984). In a finite strategic game, let `T` be a set of
player `i`'s actions containing `a`, and let `R` restrict the opponents. Then `a` is a best
response among `T` to some joint belief over opponent profiles in `R` exactly when no mixed
action supported on `T` strictly dominates `a` against every opponent profile in `R`. -/
theorem exists_isBestResponseToBelief_iff_not_exists_isStrictlyDominatedByMixed
    (G : StrategicGame ι S) (i : ι) (T : Set (S i)) (R : ∀ j, Set (S j)) {a : S i} (ha : a ∈ T) :
    (∃ μ : StdSimplex ℝ (OpponentProfile S i),
        IsBeliefWithin μ R ∧ G.IsBestResponseToBelief i μ T a) ↔
      ¬ ∃ q : StdSimplex ℝ (S i), (∀ b, q.weights b ≠ 0 → b ∈ T) ∧
        G.IsStrictlyDominatedByMixed i a q R := by
  classical
  let Y := {τ : OpponentProfile S i // ∀ j, τ j ∈ R j.1}
  let A : T → Y → ℝ := fun x y => G.payoff i ((Equiv.piSplitAt i S).symm (x.1, y.1))
  have hvalY : Function.Injective (Subtype.val : Y → OpponentProfile S i) :=
    Subtype.val_injective
  have hvalT : Function.Injective (Subtype.val : T → S i) := Subtype.val_injective
  have hupd (τ : OpponentProfile S i) (c b : S i) :
      Function.update ((Equiv.piSplitAt i S).symm (c, τ)) i b =
        (Equiv.piSplitAt i S).symm (b, τ) := by
    rw [update_eq_piSplitAt_symm, Equiv.apply_symm_apply]
  -- domination in the game, on full profiles, versus domination in the table
  have hdom_game (q : StdSimplex ℝ T) :
      BestReplyAlternative.IsStrictlyDominated A ⟨a, ha⟩ q ↔
        G.IsStrictlyDominatedByMixed i a (q.map Subtype.val) R := by
    have hsum (τ : OpponentProfile S i) :
        (∑ b, (q.map Subtype.val).weights b * (-G.payoff i ((Equiv.piSplitAt i S).symm (b, τ)))) =
          -∑ x : T, q.weights x * G.payoff i ((Equiv.piSplitAt i S).symm (x.1, τ)) := by
      rw [BestReplyAlternative.sum_map_weights_mul hvalT, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    constructor
    · intro h σ hσ
      simp only [update_eq_piSplitAt_symm σ i, hsum, neg_lt_neg_iff]
      exact h ⟨(Equiv.piSplitAt i S σ).2,
        fun j => hσ j.1 (Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩)⟩
    · intro h y
      obtain ⟨τ, hτ⟩ := y
      have := h ((Equiv.piSplitAt i S).symm (a, τ)) fun j hj => by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simpa [hji] using hτ ⟨j, hji⟩
      simp only [hupd, hsum, neg_lt_neg_iff] at this
      exact this
  have hpay (ν : StdSimplex ℝ Y) (b : S i) (hb : b ∈ T) :
      G.beliefPayoff i (ν.map Subtype.val) b =
        BestReplyAlternative.expectedPayoff A ν ⟨b, hb⟩ := by
    rw [beliefPayoff, BestReplyAlternative.sum_map_weights_mul hvalY]
    rfl
  constructor
  · rintro ⟨μ, hμR, hμ⟩ ⟨q, hqT, hq⟩
    obtain ⟨ν, hνμ⟩ := (StdSimplex.mem_range_map_iff Subtype.val μ).2 fun τ hτ => by
      by_contra hne
      exact hτ ⟨⟨τ, hμR τ hne⟩, rfl⟩
    obtain ⟨q', hqq⟩ := (StdSimplex.mem_range_map_iff Subtype.val q).2 fun b hb => by
      by_contra hne
      exact hb ⟨⟨b, hqT b hne⟩, rfl⟩
    have hbest : BestReplyAlternative.IsBestResponse A ν ⟨a, ha⟩ := by
      intro x
      rw [← hpay ν x.1 x.2, ← hpay ν a ha, hνμ]
      exact hμ x.1 x.2
    exact hbest.not_isStrictlyDominated q' ((hdom_game q').2 (hqq ▸ hq))
  · intro h
    have hnot : ¬ ∃ q, BestReplyAlternative.IsStrictlyDominated A ⟨a, ha⟩ q := by
      rintro ⟨q, hq⟩
      exact h ⟨q.map Subtype.val,
        fun b hb => by
          by_contra hbT
          exact hb ((StdSimplex.mem_range_map_iff _ _).1 ⟨q, rfl⟩ b fun ⟨x, hx⟩ => hbT (hx ▸ x.2)),
        (hdom_game q).1 hq⟩
    obtain ⟨ν, hν⟩ :=
      (BestReplyAlternative.exists_isBestResponse_iff_not_exists_isStrictlyDominated A
        ⟨a, ha⟩).2 hnot
    refine ⟨ν.map Subtype.val, fun τ hτ => ?_, fun b hb => ?_⟩
    · by_contra hτR
      exact hτ ((StdSimplex.mem_range_map_iff _ _).1 ⟨ν, rfl⟩ τ fun ⟨y, hy⟩ => hτR (hy ▸ y.2))
    · rw [hpay ν b hb, hpay ν a ha]
      exact hν ⟨b, hb⟩

/-- **Never a best response iff strictly dominated by a mixture** (Osborne–Rubinstein,
Lemma 60.1; Pearce, 1984), unrestricted form. In a finite strategic game, the action `a` of
player `i` is a best response to some joint belief over opponent profiles exactly when no mixed
action of `i` strictly dominates it. -/
theorem exists_isBestResponseToBelief_univ_iff_not_exists_isStrictlyDominatedByMixed
    (G : StrategicGame ι S) (i : ι) (a : S i) :
    (∃ μ : StdSimplex ℝ (OpponentProfile S i), G.IsBestResponseToBelief i μ Set.univ a) ↔
      ¬ ∃ q : StdSimplex ℝ (S i), G.IsStrictlyDominatedByMixed i a q := by
  have h := G.exists_isBestResponseToBelief_iff_not_exists_isStrictlyDominatedByMixed i Set.univ
    (fun _ => Set.univ) (Set.mem_univ a)
  simp only [IsBeliefWithin, Set.mem_univ, implies_true, true_and] at h
  exact h

end StrategicGame

end MathlibExt.GameTheory
