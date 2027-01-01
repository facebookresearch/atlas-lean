/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.TransformerRecognizers
public import MathlibExt.TheoryOfComputation.ChomskySchutzenberger
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Bool.Count
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Hard-attention transformers cannot compute Parity or 2-Dyck

A hard-attention transformer in Hahn's model (`HahnTransformer` with `HahnAttention.hard`) has a
fixed number of layers and heads and otherwise arbitrary embeddings, positional embeddings,
attention scores, activation map and readout.

## Main results

* `HahnTransformer.exists_restriction_dependsOn`: for every $C < 1$ there is a constant $c$ such
  that, at every length $n$, at least $C n$ positions can be left free and the others fixed so that
  acceptance depends on at most $c$ positions.
* `HahnTransformer.hard_not_recognizes_parity_or_dyck`: no such transformer recognizes the binary
  strings with an even number of ones, those with an odd number of ones, or the well-nested strings
  over two bracket types.

## Proof

The restriction theorem is proved by induction on the layers. Suppose that every activation of a
layer depends on at most $c$ variables. For a fixed score, the head's output is the activation of
the first position maximizing the score, so it is found by going through the pairs (position,
possible activation) from the best to the worst and stopping at the first pair that occurs.

1. Fix the few variables that occur in many activations. Now each variable occurs in a bounded
   number of pairs, so among a bounded number of best pairs there are many that depend on pairwise
   disjoint sets of variables.
2. Give each variable a random color and a random value, and fix the variables of one color. By
   averaging, some choice fixes few variables and leaves few exceptions: for every other score in
   use, one of the disjoint pairs is certain to occur, and the head's output depends only on that
   pair and the pairs above it.
3. Each remaining score is settled by fixing the variables of the best pair that can still occur.

For Parity, flip a free variable on which acceptance does not depend. For the well-nested strings,
apply the restriction to the brackets of one type in the middle third of the strings
$(^{2q}\, u\, )^{2q}$ with $|u| = 2q$, which are well nested exactly when $u$ has as many opening as
closing brackets.

## References

* M. Hahn, "Theoretical limitations of self-attention in neural sequence models", *Trans. Assoc.
  Comput. Linguist.* 8 (2020), 156–171, Theorem 1 and Corollary 2 (not read; unverified).
-/

public section

namespace Cslib.MachineLearning.TransformerRecognizer

open Finset

/-! ### Queries: the first maximizer of a score -/

/-- The position selected by hard attention for the scores $f(y_j(x))$, that is the first position
maximizing them, together with the activation there. -/
private noncomputable def winner {X A : Type*} {N : ℕ} (y : Fin (N + 1) → X → A) (f : A → ℝ)
    (x : X) : Fin (N + 1) × A :=
  let j := TieBreak.leftmost.select (bestPositions univ fun j => f (y j x))
    (bestPositions_nonempty univ_nonempty _)
  (j, y j x)

/-- The key of a pair (position, activation) for the score `f`. Smaller keys are better: a higher
score comes first, and equal scores are compared by position. -/
private def rank {A : Type*} {N : ℕ} (f : A → ℝ) (t : Fin (N + 1) × A) : ℝ ×ₗ Fin (N + 1) :=
  toLex (-f t.2, t.1)

/-- The selected pair has the least key among the pairs that occur at the input `x`. -/
private theorem rank_winner_le {X A : Type*} {N : ℕ} (y : Fin (N + 1) → X → A) (f : A → ℝ)
    (x : X) (j : Fin (N + 1)) : rank f (winner y f x) ≤ rank f (j, y j x) := by
  classical
  set a : Fin (N + 1) → ℝ := fun j => f (y j x) with ha
  have hne := bestPositions_nonempty (univ_nonempty (α := Fin (N + 1))) a
  have hmem : (bestPositions univ a).min' hne ∈ bestPositions univ a := min'_mem _ _
  have hmax : ∀ j', a j' ≤ a ((bestPositions univ a).min' hne) := by
    intro j'
    exact (mem_filter.mp hmem).2 j' (mem_univ _)
  change toLex (-a ((bestPositions univ a).min' hne), (bestPositions univ a).min' hne) ≤
    toLex (-a j, j)
  rw [Prod.Lex.toLex_le_toLex]
  rcases (hmax j).lt_or_eq with h | h
  · exact Or.inl (neg_lt_neg h)
  · refine Or.inr ⟨by rw [h], min'_le _ _ ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, fun j' _ => h ▸ hmax j'⟩

/-- A pair that occurs at the input `x` and whose key is at most that of the selected pair is the
selected pair. -/
private theorem winner_eq_of_rank_le {X A : Type*} {N : ℕ} {y : Fin (N + 1) → X → A} {f : A → ℝ}
    {x : X} {j : Fin (N + 1)} (h : rank f (j, y j x) ≤ rank f (winner y f x)) :
    winner y f x = (j, y j x) := by
  have h' := toLex.injective (le_antisymm h (rank_winner_le y f x j))
  have hj : j = (winner y f x).1 := (Prod.mk.inj h').2
  subst hj
  rfl

/-- Let each activation `y j` depend only on the variables in `D j`. If the pairs selected at `x`
and at `x'` both belong to `T`, and `x` and `x'` agree on `D t.1` for every `t` in `T`, then the two
selected pairs are equal. -/
private theorem winner_eq_of_agree {ι β A : Type*} {N : ℕ} {y : Fin (N + 1) → (ι → β) → A}
    {D : Fin (N + 1) → Finset ι} (hD : ∀ j, DependsOn (y j) (D j : Set ι)) {f : A → ℝ}
    {T : Finset (Fin (N + 1) × A)} {x x' : ι → β} (hx : winner y f x ∈ T)
    (hx' : winner y f x' ∈ T) (h : ∀ t ∈ T, ∀ i ∈ D t.1, x i = x' i) :
    winner y f x = winner y f x' := by
  have e₁ : y (winner y f x).1 x' = (winner y f x).2 := (hD _ fun i hi => h _ hx i hi).symm
  have e₂ : y (winner y f x').1 x = (winner y f x').2 := hD _ fun i hi => h _ hx' i hi
  have h₁ := rank_winner_le y f x' (winner y f x).1
  rw [e₁] at h₁
  have h₂ := winner_eq_of_rank_le (y := y) (f := f) (x := x) (j := (winner y f x').1)
    (by rw [e₂]; exact h₁)
  rw [h₂, e₂]

/-! ### Fixing few variables decides a bounded number of queries -/

/-- Let `ι` and `β` be finite and let each activation `y j` depend only on a set `D j` of at most
`c` variables. Given the variables in `S` fixed to the values of `ρ` and a finite set `F` of scores,
fixing at most `c * F.card` further variables makes the selected pair of every score in `F`
constant. -/
private theorem exists_decided {ι β A : Type*} [Finite ι] [Finite β] {N : ℕ}
    {y : Fin (N + 1) → (ι → β) → A} {D : Fin (N + 1) → Finset ι}
    (hD : ∀ j, DependsOn (y j) (D j : Set ι)) {c : ℕ} (hc : ∀ j, (D j).card ≤ c)
    (F : Finset (A → ℝ)) (S : Finset ι) (ρ : ι → β) :
    ∃ (S' : Finset ι) (ρ' : ι → β), S ⊆ S' ∧ (∀ i ∈ S, ρ' i = ρ i) ∧
      S'.card ≤ S.card + c * F.card ∧
      ∀ f ∈ F, ∃ t, ∀ x : ι → β, (∀ i ∈ S', x i = ρ' i) → winner y f x = t := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype β
  induction F using Finset.induction_on with
  | empty => exact ⟨S, ρ, Subset.rfl, fun _ _ => rfl, by simp, by simp⟩
  | insert f F hf ih =>
    obtain ⟨S₁, ρ₁, hS, hρ, hcard, hF⟩ := ih
    obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image
      (univ.filter fun x : ι → β => ∀ i ∈ S₁, x i = ρ₁ i) (fun x => rank f (winner y f x))
      ⟨ρ₁, by simp⟩
    have hx₀' : ∀ i ∈ S₁, x₀ i = ρ₁ i := (mem_filter.mp hx₀).2
    refine ⟨S₁ ∪ D (winner y f x₀).1, x₀, hS.trans subset_union_left,
      fun i hi => (hx₀' i (hS hi)).trans (hρ i hi), ?_, ?_⟩
    · have := card_union_le S₁ (D (winner y f x₀).1)
      have := hc (winner y f x₀).1
      rw [card_insert_of_notMem hf, mul_add]
      omega
    · intro g hg
      have hsub : ∀ x : ι → β, (∀ i ∈ S₁ ∪ D (winner y f x₀).1, x i = x₀ i) →
          ∀ i ∈ S₁, x i = ρ₁ i :=
        fun x hx i hi => (hx i (mem_union_left _ hi)).trans (hx₀' i hi)
      rcases mem_insert.mp hg with rfl | hg
      · refine ⟨winner y g x₀, fun x hx => ?_⟩
        have e : y (winner y g x₀).1 x = (winner y g x₀).2 :=
          hD _ fun i hi => hx i (mem_union_right _ hi)
        have := winner_eq_of_rank_le (y := y) (f := g) (x := x) (j := (winner y g x₀).1)
          (by rw [e]; exact hmin x (mem_filter.mpr ⟨mem_univ _, hsub x hx⟩))
        rw [this, e]
      · obtain ⟨t, ht⟩ := hF g hg
        exact ⟨t, fun x hx => ht x (hsub x hx)⟩

/-! ### Counting -/

/-- Let `ι` and `γ` be finite with `γ` nonempty, and let `E t`, for `t` in the finite set `I`, be
pairwise disjoint sets of at most `c` variables. The proportion of assignments `ω : ι → γ` that
agree with the pattern `p t` on `E t` for no `t` in `I` is at most `(1 - |γ| ^ (-c)) ^ |I|`. -/
private theorem card_avoid_le {ι τ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [Nonempty γ] (I : Finset τ) (E : τ → Finset ι) (p : τ → ι → γ) {c : ℕ}
    (hc : ∀ t ∈ I, (E t).card ≤ c) (hI : (I : Set τ).PairwiseDisjoint E) :
    ((univ.filter fun ω : ι → γ => ∀ t ∈ I, ¬ ∀ i ∈ E t, ω i = p t i).card : ℝ) ≤
      (1 - 1 / (Fintype.card γ : ℝ) ^ c) ^ I.card * Fintype.card (ι → γ) := by
  classical
  have hγ : (1 : ℝ) ≤ Fintype.card γ := by exact_mod_cast Fintype.card_pos
  induction I using Finset.induction_on with
  | empty => simp
  | insert t I ht ih =>
    have ih := ih (fun t' h => hc t' (mem_insert_of_mem h))
      (hI.subset (by simp))
    set G := univ.filter fun ω : ι → γ => ∀ t ∈ I, ¬ ∀ i ∈ E t, ω i = p t i with hG
    have hsplit : (univ.filter fun ω : ι → γ => ∀ t' ∈ insert t I, ¬ ∀ i ∈ E t', ω i = p t' i) =
        G.filter fun ω => ¬ ∀ i ∈ E t, ω i = p t i := by
      ext ω
      simp only [hG, mem_filter, mem_univ, true_and, forall_mem_insert]
      exact and_comm
    have hadd := card_filter_add_card_filter_not (s := G) (fun ω => ∀ i ∈ E t, ω i = p t i)
    have hinj : G.card ≤ (G.filter fun ω => ∀ i ∈ E t, ω i = p t i).card *
        Fintype.card γ ^ (E t).card := by
      have : (univ : Finset (E t → γ)).card = Fintype.card γ ^ (E t).card := by
        simp
      rw [← this, ← card_product]
      refine card_le_card_of_injOn
        (fun ω => ((E t).piecewise (p t) ω, fun i : E t => ω i)) ?_ ?_
      · intro ω hω
        have hω' := (mem_filter.mp (mem_coe.mp hω)).2
        refine mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, mem_univ _⟩)
        · refine mem_filter.mpr ⟨mem_univ _, fun t' ht' h => hω' t' ht' fun i hi => ?_⟩
          have hdis : Disjoint (E t) (E t') :=
            hI (by simp) (by simp [ht']) (fun h => ht (h ▸ ht'))
          have hi' : i ∉ E t := fun h' => (disjoint_left.mp hdis h') hi
          exact (piecewise_eq_of_notMem _ _ _ hi').symm.trans (h i hi)
        · intro i hi
          exact piecewise_eq_of_mem _ _ _ hi
      · intro ω _ ω' _ h
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        funext i
        by_cases hi : i ∈ E t
        · exact congrFun h₂ ⟨i, hi⟩
        · have := congrFun h₁ i
          rwa [piecewise_eq_of_notMem _ _ _ hi, piecewise_eq_of_notMem _ _ _ hi] at this
    have hpow : (Fintype.card γ : ℝ) ^ (E t).card ≤ (Fintype.card γ : ℝ) ^ c :=
      pow_le_pow_right₀ hγ (hc t (mem_insert_self _ _))
    have hpos : (0 : ℝ) < (Fintype.card γ : ℝ) ^ c := by positivity
    have hθ : 0 ≤ 1 - 1 / (Fintype.card γ : ℝ) ^ c := by
      rw [sub_nonneg, div_le_one hpos]
      exact one_le_pow₀ hγ
    have hinj' : (G.card : ℝ) / (Fintype.card γ : ℝ) ^ c ≤
        ((G.filter fun ω => ∀ i ∈ E t, ω i = p t i).card : ℝ) := by
      rw [div_le_iff₀ hpos]
      calc (G.card : ℝ) ≤ ((G.filter fun ω => ∀ i ∈ E t, ω i = p t i).card : ℝ) *
            (Fintype.card γ : ℝ) ^ (E t).card := by exact_mod_cast hinj
        _ ≤ _ := by gcongr
    have hadd' : ((G.filter fun ω => ∀ i ∈ E t, ω i = p t i).card : ℝ) +
        ((G.filter fun ω => ¬ ∀ i ∈ E t, ω i = p t i).card : ℝ) = G.card := by
      exact_mod_cast hadd
    rw [hsplit, card_insert_of_notMem ht, pow_succ]
    calc ((G.filter fun ω => ¬ ∀ i ∈ E t, ω i = p t i).card : ℝ)
        ≤ G.card - G.card / (Fintype.card γ : ℝ) ^ c := by linarith
      _ = (1 - 1 / (Fintype.card γ : ℝ) ^ c) * G.card := by ring
      _ ≤ (1 - 1 / (Fintype.card γ : ℝ) ^ c) * ((1 - 1 / (Fintype.card γ : ℝ) ^ c) ^ I.card *
            Fintype.card (ι → γ)) := by gcongr
      _ = _ := by ring

/-- For a map `r` to a linear order and `R` at most the size of the finite set `X`, there are `R`
elements of `X` at which the values of `r` are at most those at all other elements of `X`. -/
private theorem exists_initial {τ L : Type*} [LinearOrder L] (X : Finset τ)
    (r : τ → L) (R : ℕ) (hR : R ≤ X.card) :
    ∃ T ⊆ X, T.card = R ∧ ∀ t ∈ T, ∀ t' ∈ X, t' ∉ T → r t ≤ r t' := by
  classical
  induction R with
  | zero => exact ⟨∅, by simp⟩
  | succ R ih =>
    obtain ⟨T, hT, hcard, hle⟩ := ih (by omega)
    obtain ⟨t₀, ht₀, hmin⟩ := exists_min_image (X \ T) r
      (card_pos.mp (by rw [card_sdiff_of_subset hT]; omega))
    obtain ⟨ht₀X, ht₀T⟩ := mem_sdiff.mp ht₀
    refine ⟨insert t₀ T, insert_subset ht₀X hT, by rw [card_insert_of_notMem ht₀T, hcard], ?_⟩
    intro t ht t' ht' hn
    rw [mem_insert, not_or] at hn
    rcases mem_insert.mp ht with rfl | ht
    · exact hmin t' (mem_sdiff.mpr ⟨ht', hn.2⟩)
    · exact hle t ht t' ht' hn.2

/-- Let `E t`, for `t` in the finite set `T`, be sets of at most `c` variables, with each variable
in at most `d` of them. Then some `I ⊆ T` with `T.card ≤ I.card * (1 + c * d)` has pairwise disjoint
sets `E t`. -/
private theorem exists_pairwiseDisjoint {ι τ : Type*} [DecidableEq ι]
    (T : Finset τ) (E : τ → Finset ι) {c d : ℕ} (hc : ∀ t ∈ T, (E t).card ≤ c)
    (hd : ∀ i, (T.filter fun t => i ∈ E t).card ≤ d) :
    ∃ I ⊆ T, (I : Set τ).PairwiseDisjoint E ∧ T.card ≤ I.card * (1 + c * d) := by
  classical
  obtain ⟨I, hI, hmax⟩ := exists_max_image
    (T.powerset.filter fun I : Finset τ => (I : Set τ).PairwiseDisjoint E) card ⟨∅, by simp⟩
  obtain ⟨hIT, hdis⟩ := mem_filter.mp hI
  rw [mem_powerset] at hIT
  refine ⟨I, hIT, hdis, ?_⟩
  have hcover : T ⊆ I.biUnion fun t =>
      insert t ((E t).biUnion fun i => T.filter fun t' => i ∈ E t') := by
    intro t' ht'
    by_cases hmem : t' ∈ I
    · exact mem_biUnion.mpr ⟨t', hmem, mem_insert_self _ _⟩
    · have hn : ¬ ((insert t' I : Finset τ) : Set τ).PairwiseDisjoint E := by
        intro h
        have := hmax (insert t' I) (mem_filter.mpr
          ⟨mem_powerset.mpr (insert_subset ht' hIT), h⟩)
        rw [card_insert_of_notMem hmem] at this
        omega
      rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using hmem)] at hn
      push Not at hn
      obtain ⟨t, ht, hnd⟩ := hn hdis
      obtain ⟨i, hi', hi⟩ := not_disjoint_iff.mp hnd
      exact mem_biUnion.mpr ⟨t, ht, mem_insert_of_mem
        (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨ht', hi'⟩⟩)⟩
  refine (card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ fun t ht => ?_)
  refine (card_insert_le _ _).trans ?_
  have h₁ := card_biUnion_le_card_mul (E t) (fun i => T.filter fun t' => i ∈ E t') d
    fun i _ => hd i
  have h₂ := Nat.mul_le_mul_right d (hc t (hIT ht))
  omega

/-- If `ι` and `β` are finite, `β` is nonempty and `g : (ι → β) → A` depends only on a set `E` of at
most `c` variables, then `g` takes at most `|β| ^ c` values. -/
private theorem card_image_le_of_dependsOn {ι β A : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [Nonempty β] [DecidableEq A] {g : (ι → β) → A} {E : Finset ι} (hg : DependsOn g (E : Set ι))
    {c : ℕ} (hc : E.card ≤ c) : (univ.image g).card ≤ Fintype.card β ^ c := by
  classical
  have hsub : univ.image g ⊆ univ.image fun w : E → β =>
      g fun i => if h : i ∈ E then w ⟨i, h⟩ else Classical.arbitrary β := by
    intro a ha
    obtain ⟨x, -, rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨fun i => x i, mem_univ _, hg fun i hi => ?_⟩
    have hi : i ∈ E := by simpa using hi
    simp [hi]
  calc (univ.image g).card ≤ (univ : Finset (E → β)).card :=
        (card_le_card hsub).trans card_image_le
    _ = Fintype.card β ^ E.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos hc

/-! ### One layer -/

/-- Let `ι` and `β` be finite with `β` nonempty, let each activation `y j` depend only on a set
`D j` of at most `c` variables, and let each variable lie in at most `d` of the sets `D j`. Give
each variable a color in `Fin q` and a value in `β`. Outside a set of at most the proportion
`(1 - (q * |β|) ^ (-c)) ^ K` of these choices, once the variables of color `a` are fixed to their
values, the pair selected for the score `f` stays in a set of at most `K * (1 + c * (d * |β| ^ c))`
pairs. -/
private theorem exists_bad {ι β A : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [Nonempty β] {N : ℕ} {y : Fin (N + 1) → (ι → β) → A} {D : Fin (N + 1) → Finset ι}
    (hD : ∀ j, DependsOn (y j) (D j : Set ι)) {c d : ℕ} (hc : ∀ j, (D j).card ≤ c)
    (hd : ∀ i, (univ.filter fun j => i ∈ D j).card ≤ d) (f : A → ℝ) {q : ℕ} (a : Fin q) (K : ℕ) :
    ∃ Bad : Finset (ι → Fin q × β),
      (Bad.card : ℝ) ≤ (1 - 1 / ((q * Fintype.card β : ℕ) : ℝ) ^ c) ^ K *
        Fintype.card (ι → Fin q × β) ∧
      ∀ ω ∉ Bad, ∃ T : Finset (Fin (N + 1) × A),
        T.card ≤ K * (1 + c * (d * Fintype.card β ^ c)) ∧
        ∀ x : ι → β, (∀ i, (ω i).1 = a → x i = (ω i).2) → winner y f x ∈ T := by
  classical
  have : Nonempty (Fin q) := ⟨a⟩
  have hcardγ : Fintype.card (Fin q × β) = q * Fintype.card β := by simp
  have hγ : (1 : ℝ) ≤ ((q * Fintype.card β : ℕ) : ℝ) := by
    rw [← hcardγ]
    exact_mod_cast Fintype.card_pos
  have hθ₀ : 0 ≤ 1 - 1 / ((q * Fintype.card β : ℕ) : ℝ) ^ c := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact one_le_pow₀ hγ
  have hθ₁ : 1 - 1 / ((q * Fintype.card β : ℕ) : ℝ) ^ c ≤ 1 := by
    have : 0 ≤ 1 / ((q * Fintype.card β : ℕ) : ℝ) ^ c := by positivity
    linarith
  set M := Fintype.card β ^ c with hM
  set X : Finset (Fin (N + 1) × A) :=
    univ.image fun p : Fin (N + 1) × (ι → β) => (p.1, y p.1 p.2) with hXdef
  have hX : ∀ j x, (j, y j x) ∈ X := fun j x => mem_image.mpr ⟨(j, x), mem_univ _, rfl⟩
  rcases lt_or_ge X.card (K * (1 + c * (d * M))) with hR | hR
  · refine ⟨∅, ?_, fun ω _ => ⟨X, hR.le, fun x _ => hX _ _⟩⟩
    rw [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨T, hTX, hTR, hT⟩ := exists_initial X (rank f) _ hR
  obtain ⟨I, hIT, hdis, hcard⟩ := exists_pairwiseDisjoint T (fun t => D t.1) (c := c)
    (d := d * M) (fun t _ => hc t.1) (fun i => by
      have hsub : (T.filter fun t => i ∈ D t.1) ⊆ (univ.filter fun j => i ∈ D j).biUnion fun j =>
          (univ.image (y j)).image (Prod.mk j) := by
        intro t ht
        obtain ⟨htT, hti⟩ := mem_filter.mp ht
        obtain ⟨p, -, rfl⟩ := mem_image.mp (hTX htT)
        exact mem_biUnion.mpr ⟨p.1, mem_filter.mpr ⟨mem_univ _, hti⟩,
          mem_image.mpr ⟨_, mem_image.mpr ⟨p.2, mem_univ _, rfl⟩, rfl⟩⟩
      refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ M fun j _ =>
        card_image_le.trans (card_image_le_of_dependsOn (hD j) (hc j))).trans ?_)
      exact Nat.mul_le_mul_right _ (hd i))
  have hKI : K ≤ I.card := Nat.le_of_mul_le_mul_right (hTR ▸ hcard) (by omega)
  have hw : ∀ t ∈ X, ∃ x : ι → β, y t.1 x = t.2 := by
    intro t ht
    obtain ⟨p, -, rfl⟩ := mem_image.mp ht
    exact ⟨p.2, rfl⟩
  choose! w hw using hw
  refine ⟨univ.filter fun ω => ∀ t ∈ I, ¬ ∀ i ∈ D t.1, ω i = (a, w t i), ?_, ?_⟩
  · refine (card_avoid_le I (fun t => D t.1) (fun t i => (a, w t i)) (fun t _ => hc t.1)
      hdis).trans ?_
    rw [hcardγ]
    gcongr ?_ * _
    exact pow_le_pow_of_le_one hθ₀ hθ₁ hKI
  · intro ω hω
    obtain ⟨t, htI, ht⟩ : ∃ t ∈ I, ∀ i ∈ D t.1, ω i = (a, w t i) := by
      by_contra hn
      exact hω (mem_filter.mpr ⟨mem_univ _, fun t ht h => hn ⟨t, ht, h⟩⟩)
    have htT := hIT htI
    refine ⟨T, hTR.le, fun x hx => ?_⟩
    have e : y t.1 x = t.2 := by
      rw [← hw t (hTX htT)]
      refine hD _ fun i hi => ?_
      rw [hx i (by rw [ht i hi]), ht i hi]
    by_contra hn
    refine hn ?_
    rw [winner_eq_of_rank_le (y := y) (f := f) (x := x) (j := t.1)
      (by rw [e]; exact hT t htT _ (hX _ _) hn), e]
    exact htT

/-- Let `β` be finite and nonempty and `ε` positive. There is a bound `R`, depending only on `β`,
`c`, `d`, `B`, `H` and `ε`, as follows. Let the activations `y j` at `N + 1 ≤ B * n` positions
depend only on sets `D j` of at most `c` of `n` variables, with each variable in at most `d` of the
sets `D j`. Then at most `ε * n` variables can be fixed so that, for each head `h` and each value of
an activation as the query, the selected pair stays in a set of at most `R` pairs. -/
private theorem exists_restriction_of_degree (β : Type*) [Finite β] [Nonempty β]
    (c d B H : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ {n N : ℕ} {A : Type} (y : Fin (N + 1) → (Fin n → β) → A)
      (D : Fin (N + 1) → Finset (Fin n)), (∀ j, DependsOn (y j) (D j : Set (Fin n))) →
      (∀ j, (D j).card ≤ c) → (∀ i, (univ.filter fun j => i ∈ D j).card ≤ d) →
      N + 1 ≤ B * n → ∀ score : Fin H → A → A → ℝ,
      ∃ (S : Finset (Fin n)) (ρ : Fin n → β), (S.card : ℝ) ≤ ε * n ∧
        ∀ h j x₀, ∃ T : Finset (Fin (N + 1) × A), T.card ≤ R ∧
          ∀ x, (∀ i ∈ S, x i = ρ i) → winner y (score h (y j x₀)) x ∈ T := by
  classical
  cases nonempty_fintype β
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / ε)
  have hq₀ : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hq₁ : 0 < q := by exact_mod_cast hq₀
  have : Nonempty (Fin q) := ⟨⟨0, hq₁⟩⟩
  set M := Fintype.card β ^ c with hM
  set θ : ℝ := 1 - 1 / ((q * Fintype.card β : ℕ) : ℝ) ^ c with hθ
  have hs : 0 < q * Fintype.card β := Nat.mul_pos hq₁ Fintype.card_pos
  have hθ₁ : θ < 1 := by
    have : (0 : ℝ) < ((q * Fintype.card β : ℕ) : ℝ) := by exact_mod_cast hs
    have : 0 < 1 / ((q * Fintype.card β : ℕ) : ℝ) ^ c := by positivity
    linarith
  have hθ₀ : 0 ≤ θ := by
    have : (1 : ℝ) ≤ ((q * Fintype.card β : ℕ) : ℝ) := by exact_mod_cast hs
    rw [hθ, sub_nonneg, div_le_one (by positivity)]
    exact one_le_pow₀ this
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / 2 / ((c * (H * (B * M)) : ℕ) + 1 : ℝ) by positivity) hθ₁
  have hK' : ((c * (H * (B * M)) : ℕ) : ℝ) * θ ^ K ≤ ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hK
    nlinarith [pow_nonneg hθ₀ K]
  refine ⟨K * (1 + c * (d * M)) + 1, ?_⟩
  intro n N A y D hD hc hd hN score
  -- The scores of all the queries.
  set Z : Finset A := univ.biUnion fun j => univ.image (y j) with hZ
  set F : Finset (A → ℝ) := (univ ×ˢ Z).image fun p => score p.1 p.2 with hF
  have hFcard : F.card ≤ H * (B * M) * n := by
    have h₁ : Z.card ≤ (N + 1) * M := by
      have := card_biUnion_le_card_mul (univ : Finset (Fin (N + 1))) (fun j => univ.image (y j)) M
        fun j _ => card_image_le_of_dependsOn (hD j) (hc j)
      simpa using this
    calc F.card ≤ ((univ : Finset (Fin H)) ×ˢ Z).card := card_image_le
      _ = H * Z.card := by simp
      _ ≤ H * ((B * n) * M) := by gcongr; exact h₁.trans (Nat.mul_le_mul_right _ hN)
      _ = _ := by ring
  have hbad := fun (f : A → ℝ) (a : Fin q) => exists_bad hD hc hd f a K
  choose Bad hBad hgood using hbad
  -- Average the number of fixed variables plus the repair cost.
  have havg : ∑ p : (Fin n → Fin q × β) × Fin q,
      (((univ.filter fun i => (p.1 i).1 = p.2).card : ℝ) +
        c * ((F.filter fun f => p.1 ∈ Bad f p.2).card : ℝ)) ≤
      ∑ _p : (Fin n → Fin q × β) × Fin q, ((n : ℝ) / q + c * (F.card * θ ^ K)) := by
    have h₁ : ∀ ω : Fin n → Fin q × β,
        ∑ a : Fin q, ((univ.filter fun i => (ω i).1 = a).card : ℝ) = n := by
      intro ω
      have := card_eq_sum_card_fiberwise (f := fun i => (ω i).1) (s := (univ : Finset (Fin n)))
        (t := (univ : Finset (Fin q))) (by simp)
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this.symm
    have h₂ : ∀ a : Fin q, ∑ ω : Fin n → Fin q × β,
        ((F.filter fun f => ω ∈ Bad f a).card : ℝ) ≤
          F.card * (θ ^ K * Fintype.card (Fin n → Fin q × β)) := by
      intro a
      have : ∀ ω : Fin n → Fin q × β, ((F.filter fun f => ω ∈ Bad f a).card : ℝ) =
          ∑ f ∈ F, if ω ∈ Bad f a then (1 : ℝ) else 0 := by
        intro ω
        rw [card_filter]
        push_cast
        rfl
      rw [sum_congr rfl fun ω _ => this ω, sum_comm, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun f _ => ?_
      have := hBad f a
      rw [← hθ] at this
      simpa using this
    rw [sum_add_distrib, ← mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type_right,
      sum_congr rfl fun ω _ => h₁ ω]
    have h₃ := sum_le_card_nsmul (univ : Finset (Fin q)) _ _ fun a _ => h₂ a
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      at h₃ ⊢
    push_cast
    have hc₀ : (0 : ℝ) ≤ c := by positivity
    have h₄ := mul_le_mul_of_nonneg_left h₃ hc₀
    have h₅ : (Fintype.card (Fin n → Fin q × β) : ℝ) * q * ((n : ℝ) / q + c * (F.card * θ ^ K)) =
        Fintype.card (Fin n → Fin q × β) * n +
          c * (q * (F.card * (θ ^ K * Fintype.card (Fin n → Fin q × β)))) := by
      field_simp
    rw [h₅]
    linarith
  obtain ⟨⟨ω, a⟩, -, hω⟩ := exists_le_of_sum_le univ_nonempty havg
  obtain ⟨S', ρ', hS, hρ, hcard, hdec⟩ := exists_decided hD hc
    (F.filter fun f => ω ∈ Bad f a) (univ.filter fun i => (ω i).1 = a) fun i => (ω i).2
  refine ⟨S', ρ', ?_, fun h j x₀ => ?_⟩
  · have h₁ : (S'.card : ℝ) ≤ (n : ℝ) / q + c * (F.card * θ ^ K) := by
      refine le_trans ?_ hω
      exact_mod_cast hcard
    have h₂ : (n : ℝ) / q ≤ ε / 2 * n := by
      rw [div_le_iff₀ hq₀]
      rw [div_lt_iff₀ hε] at hq
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h₃ : (c : ℝ) * (F.card * θ ^ K) ≤ ε / 2 * n := by
      calc (c : ℝ) * (F.card * θ ^ K) ≤ c * (((H * (B * M) * n : ℕ) : ℝ) * θ ^ K) := by
            gcongr
        _ = ((c * (H * (B * M)) : ℕ) : ℝ) * θ ^ K * n := by push_cast; ring
        _ ≤ _ := by gcongr
    linarith
  · have hfF : score h (y j x₀) ∈ F := mem_image.mpr ⟨(h, y j x₀), mem_product.mpr ⟨mem_univ _,
      mem_biUnion.mpr ⟨j, mem_univ _, mem_image.mpr ⟨x₀, mem_univ _, rfl⟩⟩⟩, rfl⟩
    by_cases hb : ω ∈ Bad (score h (y j x₀)) a
    · obtain ⟨t, ht⟩ := hdec _ (mem_filter.mpr ⟨hfF, hb⟩)
      exact ⟨{t}, by simp, fun x hx => mem_singleton.mpr (ht x hx)⟩
    · obtain ⟨T, hT, hT'⟩ := hgood _ a ω hb
      refine ⟨T, hT.trans (Nat.le_succ _), fun x hx => hT' x fun i hi => ?_⟩
      have hi' : i ∈ univ.filter fun i => (ω i).1 = a := mem_filter.mpr ⟨mem_univ _, hi⟩
      rw [hx i (hS hi'), hρ i hi']

/-- Two successive restrictions, to `ρ₀` on `S₀` and to `ρ₁` on `S₁`, are one restriction, on
`S₀ ∪ S₁`. -/
private theorem piecewise_piecewise_eq {ι β : Type*} [DecidableEq ι] (S₀ S₁ : Finset ι)
    (ρ₀ ρ₁ x : ι → β) : S₀.piecewise ρ₀ (S₁.piecewise ρ₁ x) =
      (S₀ ∪ S₁).piecewise (S₀.piecewise ρ₀ ρ₁) x := by
  funext i
  by_cases h₀ : i ∈ S₀ <;> by_cases h₁ : i ∈ S₁ <;> simp [h₀, h₁]

/-- Let `β` be finite and nonempty and `ε` positive. There is a bound `c'`, depending only on `β`,
`c`, `B`, `H` and `ε`, as follows. Let the activations `y j` at `N + 1 ≤ B * n` positions depend
only on sets `D j` of at most `c` of `n` variables. Then at most `ε * n` variables can be fixed so
that, at each position, the activation and the outputs of the `H` hard-attention heads together
depend on at most `c'` variables. -/
private theorem exists_restriction_layer (β : Type*) [Finite β] [Nonempty β] (c B H : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : ℕ, ∀ {n N : ℕ} {A : Type} (y : Fin (N + 1) → (Fin n → β) → A)
      (D : Fin (N + 1) → Finset (Fin n)), (∀ j, DependsOn (y j) (D j : Set (Fin n))) →
      (∀ j, (D j).card ≤ c) → N + 1 ≤ B * n → ∀ score : Fin H → A → A → ℝ,
      ∃ (S : Finset (Fin n)) (ρ : Fin n → β), (S.card : ℝ) ≤ ε * n ∧
        ∃ D' : Fin (N + 1) → Finset (Fin n), (∀ j, (D' j).card ≤ c') ∧
          ∀ j, DependsOn (fun x => (y j (S.piecewise ρ x), fun h =>
            uniqueHardPool (fun j' => y j' (S.piecewise ρ x)) fun j' =>
              score h (y j (S.piecewise ρ x)) (y j' (S.piecewise ρ x)))) (D' j : Set (Fin n)) := by
  classical
  cases nonempty_fintype β
  obtain ⟨d, hd⟩ := exists_nat_gt (2 * (c * B : ℕ) / ε)
  have hd₀ : (0 : ℝ) < d := lt_of_le_of_lt (by positivity) hd
  obtain ⟨R, hR⟩ := exists_restriction_of_degree β c d B H (half_pos hε)
  refine ⟨c + H * (Fintype.card β ^ c * (R * c)), ?_⟩
  intro n N A y D hD hc hN score
  -- Fix the variables that occur in many activations.
  set S₀ : Finset (Fin n) := univ.filter fun i => d < (univ.filter fun j => i ∈ D j).card with hS₀
  have hS₀card : (S₀.card : ℝ) ≤ ε / 2 * n := by
    have h₁ : S₀.card * d ≤ c * B * n := by
      calc S₀.card * d = ∑ _i ∈ S₀, d := by simp
        _ ≤ ∑ i ∈ S₀, (univ.filter fun j => i ∈ D j).card :=
            sum_le_sum fun i hi => (mem_filter.mp hi).2.le
        _ ≤ ∑ i, (univ.filter fun j => i ∈ D j).card :=
            sum_le_sum_of_subset (subset_univ _)
        _ = ∑ j, (univ.filter fun i => i ∈ D j).card :=
            sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
        _ = ∑ j, (D j).card := by simp
        _ ≤ ∑ _j : Fin (N + 1), c := sum_le_sum fun j _ => hc j
        _ = (N + 1) * c := by simp
        _ ≤ B * n * c := Nat.mul_le_mul_right _ hN
        _ = _ := by ring
    have h₂ : (S₀.card : ℝ) * d ≤ (c * B : ℕ) * n := by exact_mod_cast h₁
    rw [div_lt_iff₀ hε] at hd
    have h₃ : (S₀.card : ℝ) * d ≤ ε / 2 * n * d := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact le_of_mul_le_mul_right h₃ hd₀
  let ρ₀ : Fin n → β := fun _ => Classical.arbitrary β
  let y' : Fin (N + 1) → (Fin n → β) → A := fun j x => y j (S₀.piecewise ρ₀ x)
  have hD' : ∀ j, DependsOn (y' j) (D j \ S₀ : Finset (Fin n)) := by
    intro j x x' h
    refine hD j fun i hi => ?_
    by_cases hi₀ : i ∈ S₀
    · simp [hi₀]
    · rw [piecewise_eq_of_notMem _ _ _ hi₀, piecewise_eq_of_notMem _ _ _ hi₀]
      exact h i (by simpa [hi₀] using hi)
  have hc' : ∀ j, (D j \ S₀).card ≤ c := fun j => (card_le_card sdiff_subset).trans (hc j)
  have hd' : ∀ i, (univ.filter fun j => i ∈ D j \ S₀).card ≤ d := by
    intro i
    by_cases hi : i ∈ S₀
    · simp [hi]
    · refine (card_le_card (monotone_filter_right _ fun j _ hj => (mem_sdiff.mp hj).1)).trans ?_
      by_contra hlt
      exact hi (mem_filter.mpr ⟨mem_univ _, not_le.mp hlt⟩)
  obtain ⟨S₁, ρ₁, hS₁, hT⟩ := hR y' (fun j => D j \ S₀) hD' hc' hd' hN score
  have hT' : ∀ h, ∀ z ∈ univ.biUnion fun j => univ.image (y' j),
      ∃ T : Finset (Fin (N + 1) × A), T.card ≤ R ∧
        ∀ x, (∀ i ∈ S₁, x i = ρ₁ i) → winner y' (score h z) x ∈ T := by
    intro h z hz
    obtain ⟨j, -, hz⟩ := mem_biUnion.mp hz
    obtain ⟨x₀, -, rfl⟩ := mem_image.mp hz
    exact hT h j x₀
  choose! T hTcard hTmem using hT'
  refine ⟨S₀ ∪ S₁, S₀.piecewise ρ₀ ρ₁, ?_, fun j => (D j \ S₀) ∪ univ.biUnion fun h =>
    (univ.image (y' j)).biUnion fun z => (T h z).biUnion fun t => D t.1 \ S₀, fun j => ?_,
    fun j x x' hxx => ?_⟩
  · have : ((S₀ ∪ S₁).card : ℝ) ≤ S₀.card + S₁.card := by exact_mod_cast card_union_le _ _
    linarith
  · refine (card_union_le _ _).trans (Nat.add_le_add (hc' j) ?_)
    refine (card_biUnion_le_card_mul _ _ (Fintype.card β ^ c * (R * c)) fun h _ => ?_).trans
      (by simp)
    refine (card_biUnion_le_card_mul _ _ (R * c) fun z hz => ?_).trans
      (Nat.mul_le_mul_right _ (card_image_le_of_dependsOn (hD' j) (hc' j)))
    exact (card_biUnion_le_card_mul _ _ c fun t _ => hc' t.1).trans (Nat.mul_le_mul_right _
      (hTcard h z (mem_biUnion.mpr ⟨j, mem_univ _, hz⟩)))
  · simp only [← piecewise_piecewise_eq]
    set u := S₁.piecewise ρ₁ x with hu
    set u' := S₁.piecewise ρ₁ x' with hu'
    have hagree : ∀ i, x i = x' i → u i = u' i := by
      intro i hi
      by_cases h₁ : i ∈ S₁ <;> simp [hu, hu', h₁, hi]
    have hmem : ∀ i ∈ S₁, u i = ρ₁ i := fun i hi => piecewise_eq_of_mem _ _ _ hi
    have hmem' : ∀ i ∈ S₁, u' i = ρ₁ i := fun i hi => piecewise_eq_of_mem _ _ _ hi
    have e : y' j u = y' j u' := hD' j fun i hi => hagree i (hxx i (by
      rw [coe_union]
      exact Or.inl hi))
    have hz : y' j u ∈ univ.image (y' j) := mem_image_of_mem _ (mem_univ _)
    have hz' : y' j u ∈ univ.biUnion fun j => univ.image (y' j) :=
      mem_biUnion.mpr ⟨j, mem_univ _, hz⟩
    refine Prod.ext e (funext fun h => ?_)
    have hw := winner_eq_of_agree hD' (hTmem h _ hz' u hmem) (hTmem h _ hz' u' hmem')
      fun t ht i hi => hagree i (hxx i (by
        rw [coe_union]
        exact Or.inr (mem_biUnion.mpr ⟨h, mem_univ _, mem_biUnion.mpr ⟨_, hz,
          mem_biUnion.mpr ⟨t, ht, hi⟩⟩⟩)))
    have hw₂ := congrArg Prod.snd hw
    change uniqueHardPool (fun j' => y' j' u) (fun j' => score h (y' j u) (y' j' u)) =
      uniqueHardPool (fun j' => y' j' u') (fun j' => score h (y' j u') (y' j' u'))
    rw [← e]
    exact hw₂

/-! ### All layers -/

/-- The weighted sum of the values with the hard-attention weights is the value at the first score
maximizer. -/
private theorem sum_weights_hard_smul {m n : ℕ} (a : Fin (n + 1) → ℝ)
    (y : Fin (n + 1) → Fin m → ℝ) :
    ∑ j, HahnAttention.hard.weights a j • y j = uniqueHardPool y a := by
  simp [HahnAttention.weights, uniqueHardPool, ite_smul]

/-- Let `β` be finite and nonempty and `ε` positive. There is a bound `c`, depending only on `α`,
`β`, `k`, `m`, `L`, `H`, `B`, `l` and `ε`, as follows. Let the symbols at `N + 1 ≤ B * n` positions
each depend on at most one of `n` variables. Then at most `ε * n` variables can be fixed so that
every activation after `l` layers with hard attention depends on at most `c` variables. -/
private theorem exists_restriction_activations (α β : Type*) [Finite β] [Nonempty β]
    (k m L H B : ℕ) (l : ℕ) : ∀ {ε : ℝ}, 0 < ε →
    ∃ c : ℕ, ∀ (T : HahnTransformer α k m L H) {n N : ℕ}
      (u : (Fin n → β) → Fin (N + 1) → Option α) (D₀ : Fin (N + 1) → Finset (Fin n)),
      (∀ j, DependsOn (fun x => u x j) (D₀ j : Set (Fin n))) → (∀ j, (D₀ j).card ≤ 1) →
      N + 1 ≤ B * n → ∃ (S : Finset (Fin n)) (ρ : Fin n → β), (S.card : ℝ) ≤ ε * n ∧
        ∃ D : Fin (N + 1) → Finset (Fin n), (∀ j, (D j).card ≤ c) ∧
          ∀ j, DependsOn (fun x => T.activations .hard (u (S.piecewise ρ x)) l j)
            (D j : Set (Fin n)) := by
  classical
  induction l with
  | zero =>
    intro ε hε
    refine ⟨1, fun T n N u D₀ hD₀ hcard _ => ⟨∅, fun _ => Classical.arbitrary β, by
      rw [card_empty, Nat.cast_zero]
      positivity, D₀, hcard, fun j x x' h => ?_⟩⟩
    have := hD₀ j h
    simp only [piecewise_empty, HahnTransformer.activations]
    exact congrArg (fun s => T.combine (T.embed s) _) this
  | succ l ih =>
    intro ε hε
    by_cases hl : l < L
    · obtain ⟨c, hc⟩ := ih (half_pos hε)
      obtain ⟨c', hc'⟩ := exists_restriction_layer β c B H (half_pos hε)
      refine ⟨c', fun T n N u D₀ hD₀ hcard hN => ?_⟩
      obtain ⟨S₀, ρ₀, hS₀, D, hD, hdep⟩ := hc T u D₀ hD₀ hcard hN
      obtain ⟨S₁, ρ₁, hS₁, D', hD', hdep'⟩ := hc'
        (fun j x => T.activations .hard (u (S₀.piecewise ρ₀ x)) l j) D hdep hD hN
        (T.score ⟨l, hl⟩)
      refine ⟨S₀ ∪ S₁, S₀.piecewise ρ₀ ρ₁, ?_, D', hD', fun j x x' h => ?_⟩
      · have : ((S₀ ∪ S₁).card : ℝ) ≤ S₀.card + S₁.card := by
          exact_mod_cast card_union_le _ _
        linarith
      · have hj := hdep' j h
        simp only [piecewise_piecewise_eq] at hj
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj hj
        simp only [HahnTransformer.activations, hl, dite_true, sum_weights_hard_smul]
        rw [h₂, h₁]
    · obtain ⟨c, hc⟩ := ih hε
      refine ⟨c, fun T n N u D₀ hD₀ hcard hN => ?_⟩
      obtain ⟨S, ρ, hS, D, hD, hdep⟩ := hc T u D₀ hD₀ hcard hN
      refine ⟨S, ρ, hS, D, hD, fun j x x' h => ?_⟩
      simp only [HahnTransformer.activations, hl, dite_false]
      exact hdep j h

/-! ### Words -/

/-- Acceptance of a word of length `N`, with the row of activations indexed by `Fin (N + 1)`. -/
private theorem accepts_iff_of_length {α : Type*} {k m L H N : ℕ} (T : HahnTransformer α k m L H)
    (mode : HahnAttention) {w : List α} (h : w.length = N) :
    T.Accepts mode w ↔
      T.out (T.activations mode (fun i : Fin (N + 1) => w[i.val]?) L (Fin.last N)) = true := by
  subst h
  rfl

/-- Let `β` be finite and nonempty and `ε` positive. There is a bound `c`, depending only on `α`,
`β`, `k`, `m`, `L`, `H`, `B` and `ε`, as follows. Consider the words `v g(x₁) ⋯ g(xₙ) w` with
`|v| + n + |w| + 1 ≤ B * n`. At most `ε * n` of the variables `xᵢ` can be fixed so that
hard-attention acceptance of the word depends on at most `c` variables. -/
private theorem exists_restriction_word (α β : Type*) [Finite β] [Nonempty β] (k m L H B : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ (T : HahnTransformer α k m L H) {n : ℕ} (v w : List α) (g : β → α),
      v.length + n + w.length + 1 ≤ B * n →
      ∃ (S : Finset (Fin n)) (ρ : Fin n → β), (S.card : ℝ) ≤ ε * n ∧
        ∃ D : Finset (Fin n), D.card ≤ c ∧ DependsOn (fun x : Fin n → β =>
          T.Accepts .hard (v ++ List.ofFn (fun i => g (S.piecewise ρ x i)) ++ w))
          (D : Set (Fin n)) := by
  classical
  obtain ⟨c, hc⟩ := exists_restriction_activations α β k m L H B L hε
  refine ⟨c, fun T n v w g hB => ?_⟩
  have hlen : ∀ x : Fin n → β,
      (v ++ List.ofFn (fun i => g (x i)) ++ w).length = v.length + n + w.length := by
    intro x
    simp [add_assoc]
  obtain ⟨S, ρ, hS, D, hD, hdep⟩ := hc T (N := v.length + n + w.length)
    (fun x i => (v ++ List.ofFn (fun i => g (x i)) ++ w)[i.val]?)
    (fun j => univ.filter fun i : Fin n => v.length + i.val = j.val) (fun j x x' h => by
      simp only [List.getElem?_append, List.getElem?_ofFn, List.length_append, List.length_ofFn]
      split_ifs with h₁ h₂ h₃
      · rfl
      · have : x ⟨j.val - v.length, h₃⟩ = x' ⟨j.val - v.length, h₃⟩ :=
          h _ (by simp; omega)
        rw [this]
      · rfl
      · rfl) (fun j => card_le_one.mpr fun i hi i' hi' => by
      have h₁ := (mem_filter.mp hi).2
      have h₂ := (mem_filter.mp hi').2
      exact Fin.ext (by omega)) hB
  refine ⟨S, ρ, hS, D (Fin.last _), hD _, fun x x' h => propext ?_⟩
  change T.Accepts _ _ ↔ T.Accepts _ _
  rw [accepts_iff_of_length T .hard (hlen _), accepts_iff_of_length T .hard (hlen _)]
  exact iff_of_eq (congrArg (fun a => T.out a = true) (hdep (Fin.last _) h))

/-- **Restriction theorem for hard-attention transformers.** Let $\alpha$ be a finite nonempty
alphabet, fix the dimensions $k, m$ and the numbers $L$ of layers and $H$ of heads, and let $C < 1$
be real. There is a constant $c$ such that the following holds for every transformer in Hahn's model
over $\alpha$ with these parameters and hard attention, and for every length $n$. Some set $F$ of at
least $C n$ of the $n$ positions and some string $\rho \in \alpha^n$ have the property that, when
the positions outside $F$ carry the symbols of $\rho$, whether the transformer accepts the string
depends on the symbols at no more than $c$ positions.

The constant $c$ is the same for all lengths $n$ and for all transformers with these parameters.

Source: M. Hahn, "Theoretical limitations of self-attention in neural sequence models", *Trans.
Assoc. Comput. Linguist.* 8 (2020), 156–171, Theorem 1 (not read; unverified). -/
theorem HahnTransformer.exists_restriction_dependsOn (α : Type*) [Finite α] [Nonempty α]
    (k m L H : ℕ) {C : ℝ} (hC : C < 1) :
    ∃ c : ℕ, ∀ (T : HahnTransformer α k m L H) (n : ℕ), ∃ (F : Finset (Fin n)) (ρ : Fin n → α),
      C * n ≤ F.card ∧ ∃ D : Finset (Fin n), D.card ≤ c ∧
        DependsOn (fun x : Fin n → α => T.Accepts .hard (List.ofFn (F.piecewise x ρ)))
          (D : Set (Fin n)) := by
  classical
  obtain ⟨c, hc⟩ := exists_restriction_word α α k m L H 2 (sub_pos.mpr hC)
  refine ⟨c, fun T n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, fun _ => Classical.arbitrary α, by simp, ∅, by simp,
      fun x x' _ => by rw [Subsingleton.elim x x']⟩
  obtain ⟨S, ρ, hS, D, hD, hdep⟩ := hc T (n := n) [] [] id (by simp; omega)
  refine ⟨Sᶜ, ρ, ?_, D, hD, ?_⟩
  · rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]
    linarith
  · simpa [piecewise_compl] using hdep

/-- Flipping one bit of a string changes its number of ones by one. -/
private theorem count_ofFn_update {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn (Function.update x i (!x i))).count true = (List.ofFn x).count true + 1 ∨
      (List.ofFn (Function.update x i (!x i))).count true + 1 = (List.ofFn x).count true := by
  have h : List.ofFn (Function.update x i (!x i)) = (List.ofFn x).set i (!x i) := by
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply, Fin.ext_iff]
    simp [eq_comm]
  have hpos : x i = true → 0 < (List.ofFn x).count true :=
    fun hx => List.count_pos_iff.mpr (List.mem_ofFn.mpr ⟨i, hx⟩)
  rw [h, List.count_set (by simp), List.getElem_ofFn]
  generalize (List.ofFn x).count true = a at hpos ⊢
  cases hx : x i
  · simp
  · have := hpos hx
    simp
    omega

/-- For a transformer `T` with hard attention, a map `g` from bits to symbols and a number `B`,
there is a positive `q` as follows. Take words `v` and `w` with
`|v| + 2 * q + |w| + 1 ≤ B * (2 * q)`. Then some set `S` of at most `q` of `2 * q` bits and some
values `ρ` are such that every `x` that agrees with `ρ` on `S` has a bit whose flip does not change
whether `T` accepts `v g(x₁) ⋯ g(x_{2q}) w`. -/
private theorem exists_flip {α : Type*} {k m L H : ℕ} (T : HahnTransformer α k m L H)
    (g : Bool → α) (B : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ∀ v w : List α, v.length + 2 * q + w.length + 1 ≤ B * (2 * q) →
      ∃ (S : Finset (Fin (2 * q))) (ρ : Fin (2 * q) → Bool), S.card ≤ q ∧
        ∀ x : Fin (2 * q) → Bool, (∀ i ∈ S, x i = ρ i) → ∃ i,
          (T.Accepts .hard (v ++ (List.ofFn x).map g ++ w) ↔
            T.Accepts .hard (v ++ (List.ofFn (Function.update x i (!x i))).map g ++ w)) := by
  classical
  obtain ⟨c, hc⟩ := exists_restriction_word α Bool k m L H B (ε := 1 / 2) (by norm_num)
  refine ⟨c + 1, c.succ_pos, fun v w hB => ?_⟩
  obtain ⟨S, ρ, hS, D, hD, hdep⟩ := hc T v w g hB
  have hS' : S.card ≤ c + 1 := by
    have : (S.card : ℝ) ≤ (c + 1 : ℕ) := by
      push_cast at hS ⊢
      linarith
    exact_mod_cast this
  refine ⟨S, ρ, hS', fun x hx => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, i ∉ S ∪ D := by
    by_contra! h
    have h₁ := card_le_card (fun i _ => h i : univ ⊆ S ∪ D)
    have h₂ := card_union_le S D
    rw [card_univ, Fintype.card_fin] at h₁
    omega
  have hne : ∀ j, j ∈ S ∪ D → j ≠ i := fun j hj h => hi (h ▸ hj)
  have hres : ∀ x' : Fin (2 * (c + 1)) → Bool, (∀ i ∈ S, x' i = ρ i) →
      (List.ofFn fun i => g (S.piecewise ρ x' i)) = (List.ofFn x').map g := by
    intro x' hx'
    rw [List.map_ofFn]
    congr 1
    funext j
    by_cases hj : j ∈ S <;> simp [hj, hx']
  refine ⟨i, iff_of_eq ?_⟩
  have h := hdep (x := x) (y := Function.update x i (!x i)) fun j hj =>
    (Function.update_of_ne (hne j (mem_union_right _ hj)) _ _).symm
  simp only at h
  rwa [hres x hx, hres _ fun j hj => by
    rw [Function.update_of_ne (hne j (mem_union_left _ hj)), hx j hj]] at h

/-- With hard attention, a transformer treats alike some two nonempty binary strings whose numbers
of ones have different parities. -/
private theorem exists_accepts_iff_parity {k m L H : ℕ} (T : HahnTransformer Bool k m L H) :
    ∃ w w' : List Bool, w ≠ [] ∧ w' ≠ [] ∧ (T.Accepts .hard w ↔ T.Accepts .hard w') ∧
      (Even (w.count true) ↔ Odd (w'.count true)) := by
  obtain ⟨q, hq, h⟩ := exists_flip T id 2
  obtain ⟨S, ρ, -, h⟩ := h [] [] (by simp; omega)
  obtain ⟨i, hi⟩ := h ρ fun _ _ => rfl
  simp only [List.map_id, List.nil_append, List.append_nil] at hi
  refine ⟨_, _, ?_, ?_, hi, ?_⟩
  · simp; omega
  · simp; omega
  · rcases count_ofFn_update ρ i with h | h
    · rw [h, Nat.odd_add_one, Nat.not_odd_iff_even]
    · rw [← h, Nat.even_add_one, Nat.not_even_iff_odd]

/-! ### Dyck words -/

open Cslib.ChomskySchutzenbergerWanted

/-- A Dyck word has as many opening as closing brackets. The statement and proof follow the private
lemma `count_open_eq_count_close` of `CSLibExt.Computability.Languages.DyckNonregular`. -/
private theorem countP_open_eq {r : ℕ} {w : List (Fin r × Bool)} (h : IsDyckWord w) :
    w.countP (·.2) = w.countP (fun a => !a.2) := by
  induction h with
  | nil => rfl
  | append _ _ ihu ihv => simp [List.countP_append, ihu, ihv]
  | wrap _ ih => simp [ih]

/-- Inserting an adjacent matched pair of brackets anywhere into a Dyck word gives a Dyck word. -/
private theorem isDyckWord_insert {r : ℕ} {w : List (Fin r × Bool)} (h : IsDyckWord w) (b : Fin r) :
    ∀ u v : List (Fin r × Bool), w = u ++ v → IsDyckWord (u ++ (b, true) :: (b, false) :: v) := by
  have hpair : IsDyckWord [(b, true), (b, false)] := IsDyckWord.wrap (i := b) IsDyckWord.nil
  induction h with
  | nil =>
    intro u v e
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
    exact hpair
  | @append w₁ w₂ h₁ h₂ ih₁ ih₂ =>
    intro u v e
    rcases List.append_eq_append_iff.mp e with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
    · simpa using IsDyckWord.append h₁ (ih₂ s v rfl)
    · simpa using IsDyckWord.append (ih₁ u s rfl) h₂
  | @wrap i w h ih =>
    intro u v e
    cases u with
    | nil =>
      rw [List.nil_append] at e
      subst e
      simpa using IsDyckWord.append hpair (IsDyckWord.wrap (i := i) h)
    | cons a u =>
      obtain ⟨rfl, e'⟩ := List.cons.inj e
      change w ++ [(i, false)] = u ++ v at e'
      cases v using List.reverseRecOn with
      | nil =>
        rw [List.append_nil] at e'
        subst e'
        simpa using IsDyckWord.append (IsDyckWord.wrap (i := i) h) hpair
      | append_singleton v a =>
        rw [← List.append_assoc] at e'
        obtain ⟨rfl, e₂⟩ := List.append_inj' e' rfl
        obtain rfl := (List.cons.inj e₂).1
        simpa using IsDyckWord.wrap (i := i) (ih u v rfl)

/-- Read a binary string `u` as a string of brackets of one type, with `1` opening and `0` closing.
If `|u| ≤ a` and `b + (number of zeros of u) = a + (number of ones of u)`, then `a` opening
brackets, `u` and `b` closing brackets together form a Dyck word. -/
private theorem isDyckWord_buffer (u : List Bool) : ∀ a b : ℕ, u.length ≤ a →
    b + u.count false = a + u.count true →
    IsDyckWord (List.replicate a ((0 : Fin 2), true) ++ u.map (fun s => ((0 : Fin 2), s)) ++
      List.replicate b ((0 : Fin 2), false)) := by
  induction u with
  | nil =>
    intro a b _ h
    obtain rfl : b = a := by simpa using h
    clear h
    induction b with
    | zero => exact IsDyckWord.nil
    | succ b ih =>
      have := isDyckWord_insert (ih (by simp)) 0 (List.replicate b (0, true))
        (List.replicate b (0, false)) (by simp)
      simpa [List.replicate_succ' (n := b) (a := ((0 : Fin 2), true)),
        List.replicate_succ (n := b) (a := ((0 : Fin 2), false))] using this
  | cons s u ih =>
    intro a b hlen h
    rw [List.length_cons] at hlen
    cases s
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      simp only [List.count_cons_self, List.count_cons_of_ne (show false ≠ true by decide)] at h
      have := isDyckWord_insert (ih a b (by omega) (by omega)) 0 (List.replicate a (0, true))
        (u.map (fun s => ((0 : Fin 2), s)) ++ List.replicate b (0, false)) (by simp)
      simpa [List.replicate_succ' (n := a) (a := ((0 : Fin 2), true))] using this
    · simp only [List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide)] at h
      have := ih (a + 1) b (by omega) (by omega)
      simpa [List.replicate_succ' (n := a) (a := ((0 : Fin 2), true))] using this

/-- With hard attention, a transformer over two bracket types treats alike some two nonempty strings
of which one is a Dyck word and the other is not. -/
private theorem exists_accepts_iff_dyck {k m L H : ℕ}
    (T : HahnTransformer (Fin 2 × Bool) k m L H) :
    ∃ w w' : List (Fin 2 × Bool), w ≠ [] ∧ w' ≠ [] ∧
      (T.Accepts .hard w ↔ T.Accepts .hard w') ∧ w ∈ dyckLanguage 2 ∧ w' ∉ dyckLanguage 2 := by
  classical
  obtain ⟨q, hq, h⟩ := exists_flip T (fun s => ((0 : Fin 2), s)) 4
  obtain ⟨S, ρ, hS, h⟩ := h (List.replicate (2 * q) (0, true)) (List.replicate (2 * q) (0, false))
    (by simp; omega)
  -- Complete the fixed bits to a string with as many ones as zeros.
  obtain ⟨O, hSO, hOS, hO⟩ := exists_subsuperset_card_eq
    (s := S.filter fun i => ρ i = true) (t := (S.filter fun i => ρ i = true) ∪ Sᶜ) (n := q)
    subset_union_left ((card_filter_le _ _).trans hS) (by
      refine le_trans ?_ (card_le_card subset_union_right)
      rw [card_compl, Fintype.card_fin]
      omega)
  let x : Fin (2 * q) → Bool := fun i => decide (i ∈ O)
  have hx : ∀ i ∈ S, x i = ρ i := by
    intro i hi
    cases hρ : ρ i
    · refine decide_eq_false fun hiO => ?_
      have := hOS hiO
      simp [hi, hρ] at this
    · exact decide_eq_true (hSO (mem_filter.mpr ⟨hi, hρ⟩))
  have hcount : (List.ofFn x).count true = q := by
    rw [List.count_ofFn]
    refine (congrArg card ?_).trans hO
    ext i
    simp [x]
  have htotal : ∀ y : Fin (2 * q) → Bool,
      (List.ofFn y).count true + (List.ofFn y).count false = 2 * q := by
    intro y
    rw [List.count_true_add_count_false, List.length_ofFn]
  obtain ⟨i, hi⟩ := h x hx
  refine ⟨_, _, ?_, ?_, hi, isDyckWord_buffer _ _ _ (by simp) ?_, fun hw => ?_⟩
  · simp; omega
  · simp; omega
  · have := htotal x
    omega
  · have h₁ := countP_open_eq (show IsDyckWord _ from hw)
    have h₂ := htotal (Function.update x i (!x i))
    have h₃ := count_ofFn_update x i
    have h₄ : ∀ l : List Bool, (l.map fun s => ((0 : Fin 2), s)).countP (·.2) = l.count true := by
      intro l
      simp [List.countP_map, List.count_eq_countP, Function.comp_def]
    have h₅ : ∀ l : List Bool,
        (l.map fun s => ((0 : Fin 2), s)).countP (fun a => !a.2) = l.count false := by
      intro l
      simp [List.countP_map, List.count_eq_countP, Function.comp_def]
    simp only [List.countP_append, List.countP_replicate, h₄, h₅] at h₁
    simp [-List.count_ofFn] at h₁
    omega

/-- **Hard-attention transformers cannot compute Parity or 2-Dyck.** Fix the dimensions $k, m$ and
the numbers $L$ of layers and $H$ of heads. Consider the transformers in Hahn's model with these
parameters and hard attention, where ties go to the first maximizer, and with arbitrary embeddings,
positional embeddings, attention scores, activation map and readout.

- No such transformer over $\{0, 1\}$ (`false` is $0$ and `true` is $1$) accepts, among the nonempty
  binary strings, exactly those with an even number of ones.
- No such transformer over $\{0, 1\}$ accepts, among the nonempty binary strings, exactly those with
  an odd number of ones.
- No such transformer over the four brackets of two types accepts, among the nonempty strings of
  brackets, exactly the well-nested ones, the Dyck words over two bracket pairs.

Nothing is asked of the transformer on the empty string.

Source: M. Hahn, "Theoretical limitations of self-attention in neural sequence models", *Trans.
Assoc. Comput. Linguist.* 8 (2020), 156–171, Corollary 2 (not read; unverified). -/
theorem HahnTransformer.hard_not_recognizes_parity_or_dyck {k m L H : ℕ} :
    (∀ T : HahnTransformer Bool k m L H,
      ¬ ∀ w : List Bool, w ≠ [] → (w ∈ T.language .hard ↔ Even (w.count true))) ∧
    (∀ T : HahnTransformer Bool k m L H,
      ¬ ∀ w : List Bool, w ≠ [] → (w ∈ T.language .hard ↔ Odd (w.count true))) ∧
    ∀ T : HahnTransformer (Fin 2 × Bool) k m L H,
      ¬ ∀ w : List (Fin 2 × Bool), w ≠ [] → (w ∈ T.language .hard ↔ w ∈ dyckLanguage 2) := by
  refine ⟨fun T hT => ?_, fun T hT => ?_, fun T hT => ?_⟩
  · obtain ⟨w, w', hw, hw', h, hpar⟩ := exists_accepts_iff_parity T
    have h₁ : T.Accepts .hard w ↔ _ := hT w hw
    have h₂ : T.Accepts .hard w' ↔ _ := hT w' hw'
    rw [← Nat.not_even_iff_odd] at hpar
    tauto
  · obtain ⟨w, w', hw, hw', h, hpar⟩ := exists_accepts_iff_parity T
    have h₁ : T.Accepts .hard w ↔ _ := hT w hw
    have h₂ : T.Accepts .hard w' ↔ _ := hT w' hw'
    rw [← Nat.not_odd_iff_even] at hpar
    tauto
  · obtain ⟨w, w', hw, hw', h, hmem, hmem'⟩ := exists_accepts_iff_dyck T
    exact hmem' ((hT w' hw').mp (h.mp ((hT w hw).mpr hmem)))

end Cslib.MachineLearning.TransformerRecognizer
