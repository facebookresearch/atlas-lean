/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Centipede
import Mathlib.Tactic

/-!
# Complete pure Nash profiles for the growing-pot centipede

The game is `Centipede.game 4 96 4 false`: the pot starts at four dollars, the players alternate,
and the 96th pass completes a pot of 100 dollars. A profile chooses an action at every decision
node, and Nash equilibrium is `PerfectInfoGame.Profile.IsNash`, which compares payoffs from the
root only, not at every subgame.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 6.1.6, p. 116, Figure 6.4, p. 118, and
Exercise 6.1, p. 135.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CentipedePureNash

open PerfectInfoGame Centipede

/-- **Action at the root.** For a pure profile on a game tree whose root is a decision node, the
action the profile chooses at the root.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 6.1, p. 135, asks for the pure equilibria of the
game of Example 6.1.6; this accessor is defined here. -/
def rootAction {ι : Type*} {i : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι} :
    Profile (.node i child) → Fin (m + 1)
  | .node _ _ a _ => a

/-- **Profile on a subtree.** For a pure profile on a game tree whose root is a decision node and
an action $k$ at the root, the profile the given one induces on the subtree reached by $k$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 6.1, p. 135, asks for the pure equilibria of the
game of Example 6.1.6; this accessor is defined here. -/
def subtree {ι : Type*} {i : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι} :
    (τ : Profile (.node i child)) → (k : Fin (m + 1)) → Profile (child k)
  | .node _ _ _ sub => sub

section General

variable {ι : Type*}

private lemma eta {i : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    (τ : Profile (.node i child)) : τ = .node i child (rootAction τ) (subtree τ) := by
  cases τ; rfl

private lemma leaf_eq (v : ι → ℝ) (s : (PerfectInfoGame.leaf v).Profile) : s = .leaf v := by
  cases s; rfl

private lemma outcome_leaf (v : ι → ℝ) (s : (PerfectInfoGame.leaf v).Profile) :
    s.outcome = v := by
  cases s; rfl

private lemma outcome_node {i : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    (τ : Profile (.node i child)) : τ.outcome = (subtree τ (rootAction τ)).outcome := by
  cases τ; rfl

private lemma dev_refl (j : ι) {t : PerfectInfoGame ι} (τ : Profile t) :
    Profile.Deviation j τ τ := by
  induction τ with
  | leaf v => exact .leaf v
  | node i child a sub ih =>
    by_cases h : i = j
    · subst h; exact .self child a a sub sub ih
    · exact .other child h a sub sub ih

private lemma dev_update {i j : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    {a a' : Fin (m + 1)} {sub : ∀ k, Profile (child k)} {k : Fin (m + 1)} {σ : Profile (child k)}
    (h : Profile.Deviation j (sub k) σ) (ha : i = j ∨ a = a') :
    Profile.Deviation j (.node i child a sub) (.node i child a' (Function.update sub k σ)) := by
  have hs (l : Fin (m + 1)) : Profile.Deviation j (sub l) (Function.update sub k σ l) := by
    by_cases hl : l = k
    · subst hl; rw [Function.update_self]; exact h
    · rw [Function.update_of_ne hl]; exact dev_refl j _
  rcases ha with rfl | rfl
  · exact .self child a a' sub _ hs
  · by_cases hij : i = j
    · subst hij; exact .self child a a sub _ hs
    · exact .other child hij a sub _ hs

private lemma dev_sub {o j : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    {a : Fin (m + 1)} {sub : ∀ k, Profile (child k)} {σ : Profile (.node o child)}
    (h : Profile.Deviation j (.node o child a sub) σ) :
    ∀ k, Profile.Deviation j (sub k) (subtree σ k) := by
  cases h with
  | self _ _ _ _ _ hs => exact hs
  | other _ _ _ _ _ hs => exact hs

private lemma dev_other {o j : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    {a : Fin (m + 1)} {sub : ∀ k, Profile (child k)} {σ : Profile (.node o child)}
    (h : Profile.Deviation j (.node o child a sub) σ) (hoj : o ≠ j) : rootAction σ = a := by
  cases h with
  | self _ _ _ _ _ _ => exact absurd rfl hoj
  | other _ _ _ _ _ _ => rfl

private lemma isNash_sub {i : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    {a : Fin (m + 1)} {sub : ∀ k, Profile (child k)} (h : (Profile.node i child a sub).IsNash) :
    (sub a).IsNash := by
  intro j σ hσ
  have := h j _ (dev_update (a' := a) hσ (Or.inr rfl))
  simpa only [Profile.outcome, Function.update_self] using this

private lemma fin_two (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma outcome_eq {i : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    (τ : Profile (.node i child)) {a : Fin (m + 1)} (h : rootAction τ = a) :
    τ.outcome = (subtree τ a).outcome := by
  cases τ; subst h; rfl

private lemma outcome_update {i : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    {k : Fin (m + 1)} {sub : ∀ k, Profile (child k)} {σ : Profile (child k)} :
    (Profile.node i child k (Function.update sub k σ)).outcome = σ.outcome := by
  change (Function.update sub k σ k).outcome = _
  rw [Function.update_self]

private lemma dev_root {o j : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    (τ : Profile (.node o child)) (h : o = j) (a' : Fin (m + 1)) :
    Profile.Deviation j τ (.node o child a' (subtree τ)) := by
  cases τ; subst h; exact .self _ _ _ _ _ fun k ↦ dev_refl _ _

private lemma dev_update' {o j : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    (τ : Profile (.node o child)) {k : Fin (m + 1)} {σ : Profile (child k)}
    (h : Profile.Deviation j (subtree τ k) σ) (ha : o = j ∨ rootAction τ = k) :
    Profile.Deviation j τ (.node o child k (Function.update (subtree τ) k σ)) := by
  cases τ; exact dev_update h ha

private lemma dev_sub' {o j : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    {τ σ : Profile (.node o child)} (h : Profile.Deviation j τ σ) (k : Fin (m + 1)) :
    Profile.Deviation j (subtree τ k) (subtree σ k) := by
  cases τ; exact dev_sub h k

private lemma dev_other' {o j : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    {τ σ : Profile (.node o child)} (h : Profile.Deviation j τ σ) (hoj : o ≠ j) :
    rootAction σ = rootAction τ := by
  cases τ; exact dev_other h hoj

private lemma isNash_sub' {o : ι} {m : ℕ} {child : Fin (m + 1) → PerfectInfoGame ι}
    (τ : Profile (.node o child)) (h : τ.IsNash) : (subtree τ (rootAction τ)).IsNash := by
  cases τ; exact isNash_sub h

end General

private lemma take_outcome (b n p : ℕ) (i : Bool) (τ : (game b (n + 1) p i).Profile)
    (h : rootAction τ = 0) : τ.outcome = takePayoff b p i :=
  (outcome_eq τ h).trans (outcome_leaf _ _)

private lemma take_gt_leaf (b p : ℕ) (i : Bool) (hb : 3 ≤ b) :
    ((p + 1 : ℕ) : ℝ) / 2 < takePayoff b p i i := by
  simp only [takePayoff, ↓reduceIte]
  rw [div_lt_iff₀ (by norm_num)]
  exact_mod_cast (show p + 1 < (p + b) / 2 * 2 by omega)

private lemma take_gt_next (b p : ℕ) (i : Bool) (hb : 3 ≤ b) :
    takePayoff b (p + 1) (!i) i < takePayoff b p i i := by
  have hne : i ≠ !i := by cases i <;> decide
  simp only [takePayoff, hne, ↓reduceIte, Nat.cast_lt]
  omega

-- At a Nash profile the first mover takes: otherwise taking at once does strictly better.
private lemma root_take (b n p : ℕ) (i : Bool) (hb : 3 ≤ b) (hp : b ≤ p)
    (τ : (game b (n + 1) p i).Profile) (h : τ.IsNash) : rootAction τ = 0 := by
  induction n generalizing p i with
  | zero =>
    by_contra ha
    have ha1 : rootAction τ = 1 := (fin_two _).resolve_left ha
    let τ' : (game b (0 + 1) p i).Profile := .node i _ 0 (subtree τ)
    have hd := h i τ' (dev_root τ rfl 0)
    have e1 : τ'.outcome = takePayoff b p i := take_outcome b 0 p i τ' rfl
    have e2 : τ.outcome = fun _ ↦ ((p + 1 : ℕ) : ℝ) / 2 :=
      (outcome_eq τ ha1).trans (outcome_leaf _ _)
    rw [e1, e2] at hd
    exact (take_gt_leaf b p i hb).not_ge hd
  | succ n ih =>
    by_contra ha
    have ha1 : rootAction τ = 1 := (fin_two _).resolve_left ha
    let τ' : (game b (n + 1 + 1) p i).Profile := .node i _ 0 (subtree τ)
    have hd := h i τ' (dev_root τ rfl 0)
    have hn : (subtree τ 1).IsNash := by
      have := isNash_sub' τ h
      rw [ha1] at this
      exact this
    have h1 := ih (p + 1) (!i) (by omega) (subtree τ 1) hn
    have e1 : τ'.outcome = takePayoff b p i := take_outcome b (n + 1) p i τ' rfl
    have e2 : τ.outcome = takePayoff b (p + 1) (!i) :=
      (outcome_eq τ ha1).trans (take_outcome b n (p + 1) (!i) (subtree τ 1) h1)
    rw [e1, e2] at hd
    exact (take_gt_next b p i hb).not_ge hd

-- At a Nash profile the second mover would also take: otherwise the first mover passes once
-- and takes at the following node.
private lemma second_take (b n p : ℕ) (i : Bool) (hb : 3 ≤ b) (hp : b ≤ p)
    (τ : (game b (n + 3) p i).Profile) (h : τ.IsNash) : rootAction (subtree τ 1) = 0 := by
  have h0 := root_take b (n + 2) p i hb hp τ h
  by_contra ha
  have ha1 : rootAction (subtree τ 1) = 1 := (fin_two _).resolve_left ha
  let s1 : (game b (n + 2) (p + 1) (!i)).Profile := subtree τ 1
  let s2 : (game b (n + 1) (p + 1 + 1) (!!i)).Profile := subtree s1 1
  let σ2 : (game b (n + 1) (p + 1 + 1) (!!i)).Profile := .node (!!i) _ 0 (subtree s2)
  have d2 : Profile.Deviation i s2 σ2 := dev_root s2 (Bool.not_not i) 0
  let σ1 : (game b (n + 2) (p + 1) (!i)).Profile :=
    .node (!i) _ 1 (Function.update (subtree s1) 1 σ2)
  have d1 : Profile.Deviation i s1 σ1 := dev_update' s1 d2 (Or.inr ha1)
  let τ' : (game b (n + 3) p i).Profile := .node i _ 1 (Function.update (subtree τ) 1 σ1)
  have d : Profile.Deviation i τ τ' := dev_update' τ d1 (Or.inl rfl)
  have hd := h i τ' d
  have ho : τ'.outcome = takePayoff b (p + 1 + 1) (!!i) :=
    outcome_update.trans (outcome_update.trans (take_outcome b n (p + 1 + 1) (!!i) σ2 rfl))
  have hτ : τ.outcome = takePayoff b p i := take_outcome b (n + 2) p i τ h0
  rw [ho, hτ] at hd
  simp only [takePayoff, Bool.not_not, ↓reduceIte, Nat.cast_le] at hd
  omega

-- Taking at the first two nodes is Nash: the first mover's deviations reach at best the second
-- mover's take, and the second mover's nodes are not reached.
private lemma takes_nash (b n p : ℕ) (i : Bool) (hb : 3 ≤ b) (τ : (game b (n + 2) p i).Profile)
    (h0 : rootAction τ = 0) (h1 : rootAction (subtree τ 1) = 0) : τ.IsNash := by
  intro j σ hσ
  have eτ : τ.outcome = takePayoff b p i := take_outcome b (n + 1) p i τ h0
  rw [eτ]
  by_cases hj : i = j
  · subst hj
    rcases fin_two (rootAction σ) with ha | ha
    · have eσ : σ.outcome = takePayoff b p i := take_outcome b (n + 1) p i σ ha
      rw [eσ]
    · have hne : (!i) ≠ i := by cases i <;> decide
      have ha' : rootAction (subtree σ 1) = 0 := (dev_other' (dev_sub' hσ 1) hne).trans h1
      have eσ : σ.outcome = takePayoff b (p + 1) (!i) :=
        (outcome_eq σ ha).trans (take_outcome b n (p + 1) (!i) (subtree σ 1) ha')
      rw [eσ]
      exact (take_gt_next b p i hb).le
  · have eσ : σ.outcome = takePayoff b p i :=
      take_outcome b (n + 1) p i σ ((dev_other' hσ hj).trans h0)
    rw [eσ]

private lemma isNash_iff_general (b n p : ℕ) (i : Bool) (hb : 3 ≤ b) (hp : b ≤ p)
    (τ : (game b (n + 3) p i).Profile) :
    τ.IsNash ↔ rootAction τ = 0 ∧ rootAction (subtree τ 1) = 0 :=
  ⟨fun h ↦ ⟨root_take b (n + 2) p i hb hp τ h, second_take b n p i hb hp τ h⟩,
    fun h ↦ takes_nash b (n + 1) p i hb τ h.1 h.2⟩

private noncomputable def split (b n p : ℕ) (i : Bool) :
    (game b (n + 1) p i).Profile ≃ Fin 2 × (game b n (p + 1) (!i)).Profile where
  toFun τ := (rootAction τ, subtree τ 1)
  invFun x := .node i _ x.1 fun k ↦ match k with
    | 0 => .leaf _
    | 1 => x.2
  left_inv τ := by
    cases τ with
    | node _ _ a sub =>
      change Profile.node _ _ a _ = _
      congr 1
      funext k
      fin_cases k
      · exact (leaf_eq _ _).symm
      · rfl
  right_inv x := rfl

private instance (v : Bool → ℝ) : Unique (PerfectInfoGame.leaf v).Profile :=
  ⟨⟨.leaf v⟩, leaf_eq v⟩

private lemma card_profile (b n p : ℕ) (i : Bool) :
    Nat.card (game b n p i).Profile = 2 ^ n := by
  induction n generalizing p i with
  | zero => exact Nat.card_unique (α := (PerfectInfoGame.leaf fun _ : Bool ↦ (p : ℝ) / 2).Profile)
  | succ n ih =>
    rw [Nat.card_congr (split b n p i), Nat.card_prod, ih, Nat.card_eq_fintype_card,
      Fintype.card_fin, pow_succ, Nat.mul_comm]

private lemma card_isNash_general (b n p : ℕ) (i : Bool) (hb : 3 ≤ b) (hp : b ≤ p) :
    Nat.card {τ : (game b (n + 3) p i).Profile // τ.IsNash} = 2 ^ (n + 1) := by
  let G : {τ : (game b (n + 3) p i).Profile //
      rootAction τ = 0 ∧ rootAction (subtree τ 1) = 0} ≃
      (game b (n + 1) (p + 1 + 1) (!!i)).Profile :=
    { toFun τ := subtree (subtree τ.1 1) 1
      invFun r := ⟨(split b (n + 2) p i).symm (0, (split b (n + 1) (p + 1) (!i)).symm (0, r)),
        rfl, rfl⟩
      left_inv := by
        rintro ⟨x, h0, h1⟩
        apply Subtype.ext
        change (split b (n + 2) p i).symm
          (0, (split b (n + 1) (p + 1) (!i)).symm (0, subtree (subtree x 1) 1)) = x
        rw [Equiv.symm_apply_eq]
        refine Prod.ext h0.symm ?_
        exact (Equiv.symm_apply_eq (split b (n + 1) (p + 1) (!i))).mpr (Prod.ext h1.symm rfl)
      right_inv _ := rfl }
  rw [Nat.card_congr (Equiv.subtypeEquivRight (isNash_iff_general b n p i hb hp)),
    Nat.card_congr G, card_profile]

/-- **All pure Nash equilibria of the dollar centipede.** In `Centipede.game 4 96 4 false`, the
two-player centipede starting with four dollars in which a take at pot $p$ pays
$\lfloor(p+4)/2\rfloor$ to the mover and the rest to the other player and the 96th pass ends with
an equal split of 100 dollars, a complete pure profile is a Nash equilibrium if and only if it
takes (action $0$) at the root and at the node reached after one pass.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 6.1, p. 135, asks for the pure equilibria of
Example 6.1.6 (Figure 6.4, p. 118); the full-profile characterization is proved here. -/
theorem isNash_iff (τ : (game 4 96 4 false).Profile) :
    τ.IsNash ↔ rootAction τ = 0 ∧ rootAction (subtree τ 1) = 0 :=
  isNash_iff_general 4 93 4 false (by decide) le_rfl τ

/-- **Counting the complete equilibrium profiles.** In `Centipede.game 4 96 4 false`, distinct
complete pure profiles are counted separately even when they differ only off the path of play.
Exactly $2^{94}$ of them are Nash equilibria.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 6.1, p. 135, asks for the equilibrium plans;
the exact count is a consequence derived here, not a number supplied by the exercise. -/
theorem card_isNash : Nat.card {τ : (game 4 96 4 false).Profile // τ.IsNash} = 2 ^ 94 :=
  card_isNash_general 4 93 4 false (by decide) le_rfl

end MathlibExt.GameTheory.CentipedePureNash
