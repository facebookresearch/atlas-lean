/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.StrongSimpleGames
import MathlibExt.GameTheory.SocialChoice.McGarveyRealization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Information aggregation implies social indeterminacy

Kalai's theorem: for strong simple games `G_k` whose information aggregation is asymptotically
complete, every tournament on every finite set of alternatives is the social preference under
`G_k` of some profile of strict linear orders, for all large `k`, and the sequence thus leads to
complete social indeterminacy. The games need not be monotone.

## Main results

* `leadsToCompleteSocialIndeterminacy_of_hasAsymptoticallyCompleteAggregation`: Kalai's theorem.

## Implementation notes

The proof follows Kalai's. McGarvey's realization, with one voter of a fixed order added, gives a
finite nonempty society `W` of strict orders in which, for each pair with `a` preferred to `b` by
the tournament, a strict majority of `W` prefers `a` to `b`. Give each voter of a game a member of
`W`. The probability that a random coalition wins is a finite sum (`winProb_eq_sum`), and the
assignments of members of `W` to voters are counted instead of measured: the number of
assignments for which the voters given a member of a set `M ⊆ W` form a winning coalition is
`|W|^n` times the probability that a random coalition wins when it contains each voter with
probability `|M| / |W|`. For each pair of the tournament that probability is taken at a share
above `1/2`, and it tends to `1`; a union bound over the pairs leaves an assignment that makes
every pair of the tournament a winning coalition, and two tournaments, one contained in the other,
are equal.

## References

* G. Kalai, *Social Indeterminacy*, Econometrica 72(5) (2004), 1565–1581 (the version read: the
  published version, posted on G. Kalai's page), Theorem 1.5 (Section 1, p. 1568) and its proof
  in Section 2.2 (pp. 1570–1571): Theorem 2.1, Corollary 2.2, the derivation of Theorem 1.5 and the
  remark that monotonicity is not needed.
* D. C. McGarvey, *A theorem on the construction of voting paradoxes*, Econometrica 21 (1953),
  608–610 (not read; unverified), as cited in Kalai (2004), Section 2.2.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.SocialChoice.SocialIndeterminacy

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted (IsTournament)
open unitInterval Filter Topology

-- The strict order of a finite type in which `a` comes before `b` when the enumeration of the type
-- gives `a` a smaller index.
private noncomputable def orderOfFin (A : Type*) [Fintype A] : StrictTotalOrder A :=
  ⟨fun a b => (Fintype.equivFin A a : ℕ) < Fintype.equivFin A b, fun _ => lt_irrefl _,
    fun h h' => lt_trans h h', fun {a b} hab => by
      rcases lt_trichotomy (Fintype.equivFin A a : ℕ) (Fintype.equivFin A b) with h | h | h
      · exact Or.inl h
      · exact absurd ((Fintype.equivFin A).injective (Fin.ext h)) hab
      · exact Or.inr h⟩

section Count

variable {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]

-- The assignments `g : N → K` that send exactly the voters of `S` into `M`.
private theorem card_preimage_eq [DecidableEq K] (M : Finset K) (S : Finset N) :
    #(univ.filter fun g : N → K => univ.filter (fun i => g i ∈ M) = S) =
      #M ^ #S * (Fintype.card K - #M) ^ (Fintype.card N - #S) := by
  have h : (univ.filter fun g : N → K => univ.filter (fun i => g i ∈ M) = S) =
      Fintype.piFinset fun i => if i ∈ S then M else univ \ M := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      by_cases hi : g i ∈ M
      · simp [hi]
      · simp [hi]
    · intro h
      ext i
      have := h i
      by_cases hiS : i ∈ S
      · have h' : g i ∈ M := by simpa [hiS] using this
        simp [h', hiS]
      · have h' : g i ∉ M := by simpa [hiS] using this
        simp [h', hiS]
  have hcard : ∀ i, #(if i ∈ S then M else univ \ M) =
      if i ∈ S then #M else Fintype.card K - #M := fun i => by
    split_ifs
    · rfl
    · rw [card_sdiff_of_subset (subset_univ M), card_univ]
  rw [h, Fintype.card_piFinset, prod_congr rfl fun i _ => hcard i, prod_ite, prod_const,
    prod_const, show (univ.filter fun i => i ∈ S) = S by ext; simp,
    show (univ.filter fun i => i ∉ S) = univ \ S by ext; simp,
    card_sdiff_of_subset (subset_univ S), card_univ]

open Classical in
-- For a game whose coalitions are worth `0` or `1`, the number of assignments `g : N → K` for
-- which the voters sent into `M` win is `|K|^|N|` times the probability that a random coalition
-- wins when it contains each voter independently with probability `|M| / |K|`.
private theorem card_isWinning_eq (v : CoopGame N) (hv : IsZeroOne v) (M : Finset K)
    (hK : 0 < Fintype.card K) :
    (#(univ.filter fun g : N → K => IsWinning v {i | g i ∈ M}) : ℝ) =
      (Fintype.card K : ℝ) ^ Fintype.card N *
        winProb v ⟨(#M : ℝ) / Fintype.card K, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          (div_le_one (by exact_mod_cast hK)).mpr (by exact_mod_cast card_le_univ M)⟩ := by
  classical
  set c : ℝ := (Fintype.card K : ℝ) with hc
  set m : ℝ := (#M : ℝ) with hm
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast hK.ne'
  have hmc : (#M : ℕ) ≤ Fintype.card K := card_le_univ M
  -- partition the assignments by the set of voters sent into `M`
  have hpart : #(univ.filter fun g : N → K => IsWinning v {i | g i ∈ M}) =
      ∑ S : Finset N, if IsWinning v (S : Set N) then
        #(univ.filter fun g : N → K => univ.filter (fun i => g i ∈ M) = S) else 0 := by
    rw [card_eq_sum_card_fiberwise (f := fun g : N → K => univ.filter (fun i => g i ∈ M))
      (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      simpa [coe_filter] using hS
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rintro rfl
      exact hS (by simpa [coe_filter] using hg)
  rw [hpart, winProb_eq_sum v hv, mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun S _ => ?_
  have hS : #S ≤ Fintype.card N := card_le_univ S
  rcases hv S with h0 | h1
  · have hw : ¬ IsWinning v (S : Set N) := by simp [IsWinning, h0]
    simp [hw, h0]
  · have hw : IsWinning v (S : Set N) := h1
    simp only [hw, ↓reduceIte]
    rw [card_preimage_eq, h1, mul_one]
    have key : ∀ (x y : ℝ) (j l : ℕ), y ≠ 0 →
        x ^ j * (y - x) ^ l = y ^ (j + l) * ((x / y) ^ j * (1 - x / y) ^ l) := by
      intro x y j l hy
      rw [pow_add, div_pow, one_sub_div hy, div_pow]
      field_simp
    have := key m c #S (Fintype.card N - #S) hc0
    rw [Nat.add_sub_cancel' hS] at this
    push_cast [hmc]
    exact this

end Count

-- Two tournaments, one contained in the other, are equal.
private theorem eq_of_isTournament_of_le {A : Type*} {S T : A → A → Prop}
    (hS : IsTournament (⟨S⟩ : Digraph A)) (hT : IsTournament (⟨T⟩ : Digraph A))
    (h : ∀ a b, T a b → S a b) : S = T := by
  funext a b
  apply propext
  refine ⟨fun hab => ?_, h a b⟩
  by_cases e : a = b
  · subst e
    exact absurd hab (hS.1 a)
  · by_contra hnt
    have hba : T b a := by
      have := (hT.2 b a (Ne.symm e)).mpr hnt
      exact this
    exact ((hS.2 a b e).mp hab) (h b a hba)

open Classical in
-- A society realizing each pair of a tournament with margin `2`, with one voter of a fixed order
-- added, realizes it by a strict majority.
private theorem exists_society_of_profile {A V : Type*} [Fintype A] [Fintype V]
    (T : A → A → Prop) (hT : IsTournament (⟨T⟩ : Digraph A)) (P : Profile A V)
    (hP : ∀ a b, a ≠ b → T a b → netPreference P a b = 2) :
    ∃ Q : Profile A (Option V), ∀ a b, T a b →
      Fintype.card (Option V) < 2 * #(univ.filter fun w => (Q w).lt a b) := by
  let Q : Profile A (Option V) := fun w => w.elim (orderOfFin A) P
  refine ⟨Q, fun a b hab => ?_⟩
  have hne : a ≠ b := fun e => hT.1 a (e ▸ hab)
  have hnet := hP a b hne hab
  -- in `P`, the voters split into those preferring `a` and those preferring `b`
  have hsplit : #(univ.filter fun i : V => (P i).lt a b) +
      #(univ.filter fun i : V => (P i).lt b a) = Fintype.card V := by
    rw [← card_univ, ← card_filter_add_card_filter_not (s := (univ : Finset V))
      (p := fun i => (P i).lt a b)]
    congr 2
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun hba hab' => (P i).irrefl a ((P i).trans hab' hba)
    · exact fun h => ((P i).total hne).resolve_left h
  have hnet' : (#(univ.filter fun i : V => (P i).lt a b) : ℤ) -
      #(univ.filter fun i : V => (P i).lt b a) = 2 := by
    simpa only [netPreference] using hnet
  -- the added voter changes the count by at most one
  have hge : #(univ.filter fun i : V => (P i).lt a b) ≤
      #(univ.filter fun w : Option V => (Q w).lt a b) := by
    calc #(univ.filter fun i : V => (P i).lt a b)
        = #((univ.filter fun i : V => (P i).lt a b).map Function.Embedding.some) :=
          (card_map _).symm
      _ ≤ #(univ.filter fun w : Option V => (Q w).lt a b) := by
          refine card_le_card fun w hw => ?_
          simp only [Finset.mem_map, mem_filter, mem_univ, true_and,
            Function.Embedding.some_apply] at hw
          obtain ⟨i, hi, rfl⟩ := hw
          simpa [Q] using hi
  rw [Fintype.card_option]
  omega

open Classical in
-- A strict majority of a finite nonempty society of strict orders realizes each pair of a
-- tournament: McGarvey's realization, with one voter of a fixed order added.
private theorem exists_society {A : Type} [Finite A] (T : A → A → Prop)
    (hT : IsTournament (⟨T⟩ : Digraph A)) :
    ∃ (W : Type) (_ : Fintype W) (Q : Profile A W), 0 < Fintype.card W ∧
      ∀ a b, T a b → Fintype.card W < 2 * #(univ.filter fun w => (Q w).lt a b) := by
  have := Fintype.ofFinite A
  have hasym : ∀ {a b}, T a b → ¬ T b a := fun {a b} hab hba => by
    by_cases e : a = b
    · subst e
      exact hT.1 a hab
    · exact ((hT.2 a b e).mp hab) hba
  obtain ⟨P, hP⟩ := exists_profile_netPreference_eq_of_beats T (fun a => hT.1 a) hasym
  obtain ⟨Q, hQ⟩ := exists_society_of_profile T hT P fun a b hne hab => by
    rw [hP a b hne]
    simp [hab]
  exact ⟨_, inferInstance, Q, by simp, hQ⟩

/-- **Information aggregation implies social indeterminacy.** For each $k \in \mathbb{N}$ let $G_k$
be a strong simple game on a finite set $N_k$ of voters: it assigns to every coalition
$S \subseteq N_k$ the worth $G_k(S) \in \{0, 1\}$, with $G_k(\emptyset) = 0$, $G_k(N_k) = 1$ and
$G_k(S) + G_k(N_k \setminus S) = 1$, and $S$ is winning if $G_k(S) = 1$. The games need not be
monotone. Suppose that information aggregation in $(G_k)$ is asymptotically complete: for every
$p \in (1/2, 1]$, the probability $P_p(G_k)$ that a random coalition of $N_k$, containing each
voter independently with probability $p$, is winning tends to $1$ as $k \to \infty$. Then
$(G_k)$ leads to complete social indeterminacy, that is, for every finite set $A$ of alternatives
and every tournament $R$ on $A$ (a relation such that $a R a$ holds for no $a$ and exactly one of
$a R b$ and $b R a$ holds for any two distinct $a, b \in A$), there is $k_0$ such that for every
$k \ge k_0$ some profile $(R_i)_{i \in N_k}$ of strict linear orders on $A$ has social preference
$R$: for all $a, b \in A$, $a R b$ exactly when the coalition of the voters $i$ with $a R_i b$ is
winning in $G_k$.

Source: G. Kalai, "Social Indeterminacy", *Econometrica* 72(5) (2004), 1565–1581 (the version
read: the published version, posted on G. Kalai's page), Theorem 1.5, p. 1568, proved in
Section 2.2, pp. 1570–1571, from Theorem 2.1, Corollary 2.2 and McGarvey's theorem, with the
remark there that monotonicity is not needed. The source states it for its asymmetric relations,
in which exactly one of $a R b$ and $b R a$ holds for any two distinct alternatives, with an
index $k(m)$ for each number $m$ of alternatives and each asymmetric relation. -/
theorem leadsToCompleteSocialIndeterminacy_of_hasAsymptoticallyCompleteAggregation
    {N : ℕ → Type*} [∀ k, Finite (N k)] (v : ∀ k, CoopGame (N k))
    (hsimple : ∀ k, IsSimple (v k)) (hstrong : ∀ k, IsStrong (v k))
    (hagg : HasAsymptoticallyCompleteAggregation v) : LeadsToCompleteSocialIndeterminacy v := by
  classical
  intro A _ T hT
  obtain ⟨W, _, Q, hW, hmaj⟩ := exists_society T hT
  have := Fintype.ofFinite A
  set c : ℕ := Fintype.card W with hc
  -- the set of members of `W` preferring `a` to `b`, and its share
  let M : A → A → Finset W := fun a b => univ.filter fun w => (Q w).lt a b
  have hshare : ∀ a b, (0 : ℝ) ≤ (#(M a b) : ℝ) / c ∧ (#(M a b) : ℝ) / c ≤ 1 := fun a b =>
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (by exact_mod_cast hW)).mpr (by exact_mod_cast card_le_univ _)⟩
  let p : A → A → I := fun a b => ⟨(#(M a b) : ℝ) / c, hshare a b⟩
  have hp : ∀ a b, T a b → (1 / 2 : ℝ) < p a b := fun a b hab => by
    change (1 / 2 : ℝ) < (#(M a b) : ℝ) / c
    have h := hmaj a b hab
    have hc0 : (0 : ℝ) < c := by exact_mod_cast hW
    rw [lt_div_iff₀ hc0]
    have : (c : ℝ) < 2 * #(M a b) := by exact_mod_cast h
    linarith
  -- eventually every pair of the tournament has a winning probability above `1 - ε`
  set E : ℕ := Fintype.card (A × A) with hE
  set ε : ℝ := 1 / (E + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hev : ∀ᶠ k in atTop, ∀ q : A × A, T q.1 q.2 → 1 - ε < winProb (v k) (p q.1 q.2) := by
    rw [eventually_all]
    intro q
    by_cases hq : T q.1 q.2
    · filter_upwards [(hagg _ (hp q.1 q.2 hq)).eventually
        (lt_mem_nhds (show 1 - ε < (1 : ℝ) by linarith))] with k hk
      exact fun _ => hk
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
  refine ⟨k₀, fun k hk => ?_⟩
  have := Fintype.ofFinite (N k)
  -- the assignments for which the pair `q` of the tournament loses
  let Bad : A × A → Finset (N k → W) := fun q =>
    univ.filter fun g => T q.1 q.2 ∧ ¬ IsWinning (v k) {i | g i ∈ M q.1 q.2}
  have hbad : ∀ q : A × A, (#(Bad q) : ℝ) ≤ (c : ℝ) ^ Fintype.card (N k) * ε := by
    intro q
    by_cases hq : T q.1 q.2
    · have hcount := card_isWinning_eq (v k) (hsimple k).zeroOne (M q.1 q.2) hW
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset (N k → W)))
        (p := fun g => IsWinning (v k) {i | g i ∈ M q.1 q.2})
      have hBad : Bad q = univ.filter fun g => ¬ IsWinning (v k) {i | g i ∈ M q.1 q.2} := by
        ext g
        simp [Bad, hq]
      rw [hBad]
      have hcard : ((univ : Finset (N k → W)).card : ℝ) = (c : ℝ) ^ Fintype.card (N k) := by
        rw [card_univ, Fintype.card_fun]
        push_cast
        rfl
      have hreal : (#(univ.filter fun g : N k → W => IsWinning (v k) {i | g i ∈ M q.1 q.2}) : ℝ) +
          #(univ.filter fun g : N k → W => ¬ IsWinning (v k) {i | g i ∈ M q.1 q.2}) =
          (c : ℝ) ^ Fintype.card (N k) := by
        rw [← hcard]
        exact_mod_cast hsum
      have hw := hk₀ k hk q hq
      have hpow : (0 : ℝ) ≤ (c : ℝ) ^ Fintype.card (N k) := by positivity
      rw [hcount] at hreal
      have : (c : ℝ) ^ Fintype.card (N k) * (1 - ε) ≤
          (c : ℝ) ^ Fintype.card (N k) * winProb (v k) (p q.1 q.2) :=
        mul_le_mul_of_nonneg_left hw.le hpow
      nlinarith
    · have : Bad q = ∅ := by
        ext g
        simp [Bad, hq]
      rw [this, card_empty, Nat.cast_zero]
      positivity
  -- a union bound over the pairs leaves an assignment where every pair of the tournament wins
  have hunion : #(univ.biUnion Bad) < #(univ : Finset (N k → W)) := by
    have h1 : (#(univ.biUnion Bad) : ℝ) ≤ ∑ q : A × A, (#(Bad q) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have h2 : ∑ q : A × A, (#(Bad q) : ℝ) ≤ E * ((c : ℝ) ^ Fintype.card (N k) * ε) := by
      calc ∑ q : A × A, (#(Bad q) : ℝ) ≤ ∑ _q : A × A, (c : ℝ) ^ Fintype.card (N k) * ε :=
            sum_le_sum fun q _ => hbad q
        _ = E * ((c : ℝ) ^ Fintype.card (N k) * ε) := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (c : ℝ) ^ Fintype.card (N k) := by
      have : (0 : ℝ) < c := by exact_mod_cast hW
      positivity
    have h3 : (E : ℝ) * ε < 1 := by
      rw [hε, mul_one_div, div_lt_one (by positivity)]
      linarith
    have hcard : ((univ : Finset (N k → W)).card : ℝ) = (c : ℝ) ^ Fintype.card (N k) := by
      rw [card_univ, Fintype.card_fun]
      push_cast
      rfl
    have : (#(univ.biUnion Bad) : ℝ) < #(univ : Finset (N k → W)) := by
      rw [hcard]
      nlinarith
    exact_mod_cast this
  obtain ⟨g, -, hg⟩ := exists_mem_notMem_of_card_lt_card hunion
  refine ⟨fun i => Q (g i), ?_⟩
  refine eq_of_isTournament_of_le
    (isTournament_socialPreference (hsimple k) (hstrong k) _) hT fun a b hab => ?_
  have hnot : g ∉ Bad (a, b) := fun h => hg (mem_biUnion.mpr ⟨(a, b), mem_univ _, h⟩)
  simp only [Bad, mem_filter, mem_univ, true_and, not_and, not_not] at hnot
  have hw := hnot hab
  have hset : {i | (Q (g i)).lt a b} = {i | g i ∈ M a b} := by
    ext i
    simp [M]
  change IsWinning (v k) {i | (Q (g i)).lt a b}
  rw [hset]
  exact hw

end MathlibExt.GameTheory.SocialChoice.SocialIndeterminacy
