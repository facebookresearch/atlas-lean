/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin

/-!
# Nomination rules and their axioms

Holzman and Moulin's model of impartial nominations: each agent of a finite set `N` nominates one
other agent, and a nomination rule awards a prize to one agent at each profile of nominations. This
module defines nomination profiles (`NominationProfile`), nomination rules (`NominationRule`), the
score of an agent (`NominationProfile.score`), and the axioms of the source:

* `NominationRule.IsImpartial`: no agent's own nomination affects whether that agent wins;
* `NominationRule.IsPositivelyUnanimous`: an agent nominated by every other agent wins;
* `NominationRule.IsNegativelyUnanimous`: an agent nominated by nobody does not win;
* `NominationRule.HasNoExclusion`: every agent wins at some profile;
* `NominationRule.IsMonotone`: an additional nomination of the winner keeps the winner;
* `NominationRule.HasAnonymousBallots`: the winner depends only on the scores.

It also proves that the impartial rules with anonymous ballots are exactly the constant rules
(`NominationRule.isImpartial_and_hasAnonymousBallots_iff`).

The source takes `n = |N| ≥ 2`. The definitions here apply to every type of agents, finite where a
score, the number of agents or a sum needs it, with the positive-unanimity threshold `n - 1` taken
in natural-number subtraction.

## References

* R. Holzman and H. Moulin, *Impartial nominations for a prize*, Econometrica 81(1) (2013),
  173–196, https://doi.org/10.3982/ECTA10523; the published version was read. Section 1.2
  (pp. 174–176) and Section 3 (p. 185).
* For `NominationRule.isImpartial_and_hasAnonymousBallots_iff`, as credited on the repository page
  `graph/roadmap/GameTheory/social-choice/aggregation-theorems/impartial-nominations/`
  `impartial-anonymous-ballot-rules-are-constant.md`: [R. Holzman and H. Moulin, *Impartial
  Nominations for a Prize*][holzmanmoulin2013impartial] (Theorem 3) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ImpartialNomination

/-- **Nomination profiles.** For a set $N$ of agents, a profile is a map $x:N\to N$ such that
$x(i)\ne i$ for every agent $i$. Write $N^N_-$ for the set of these profiles.

Source: introduced here, for the nomination profiles of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 174; the published version (the
version read)), which are stated there for a finite set of at least two agents. -/
abbrev NominationProfile (N : Type*) : Type _ := {x : N → N // ∀ i, x i ≠ i}

/-- **Nomination rules.** For a set $N$ of agents, a nomination rule $\phi$ assigns one agent in
$N$ to each nomination profile $x$. The winner is $\phi(x)$.

Source: introduced here, for the nomination rules of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Definition 1, p. 174; the published version (the
version read)), which are stated there for a finite set of at least two agents. -/
abbrev NominationRule (N : Type*) : Type _ := NominationProfile N → N

namespace NominationProfile

variable {N : Type*}

/-- **Scores of a nomination profile.** For a finite set of agents, the score $s_i(x)$ of agent
$i$ at profile $x$ is the number of agents $j$ for which $x(j)=i$.

Source: introduced here, for the scores of Holzman and Moulin (Econometrica 81 (2013) 173–196,
https://doi.org/10.3982/ECTA10523, Section 1.2, p. 174; the published version (the version read)),
which are stated there for a finite set of at least two agents. -/
def score [Fintype N] [DecidableEq N] (x : NominationProfile N) (i : N) : ℕ :=
  (Finset.univ.filter fun j => x.1 j = i).card

-- The profile `(y, x_{-i})`: the agent `i` nominates `y ≠ i`, and every other agent as in `x`.
def update [DecidableEq N] (x : NominationProfile N) (i y : N) (h : y ≠ i) :
    NominationProfile N :=
  ⟨Function.update x.1 i y, fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using h
    · simpa [Function.update_of_ne hj] using x.2 j⟩

-- The nomination of `i` in `(y, x_{-i})` is `y`.
@[simp] theorem update_apply_self [DecidableEq N] (x : NominationProfile N) (i y : N)
    (h : y ≠ i) : (x.update i y h).1 i = y := by
  simp [update]

-- The nominations of the agents other than `i` in `(y, x_{-i})` are those of `x`.
theorem update_apply_of_ne [DecidableEq N] (x : NominationProfile N) {i j : N} (y : N)
    (h : y ≠ i) (hj : j ≠ i) : (x.update i y h).1 j = x.1 j := by
  simp [update, Function.update_of_ne hj]

end NominationProfile

namespace NominationRule

variable {N : Type*}

/-- **Impartial nomination rules.** For any profile $x$, agent $i$ and replacement nominee
$y\ne i$, let $x'$ change only the ballot of $i$ to $y$. A rule $\phi$ is impartial if
$\phi(x)=i$ if and only if $\phi(x')=i$ for every such choice.

Source: introduced here, for the impartiality of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 174; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsImpartial [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (x : NominationProfile N) (i y : N) (h : y ≠ i), φ x = i ↔ φ (x.update i y h) = i

/-- **Positively unanimous nomination rules.** On a finite set of $n$ agents, a rule $\phi$ is
positively unanimous if, at every profile $x$, every agent $i$ with $n-1$ nominations wins:
$\phi(x)=i$. The subtraction is in the natural numbers.

Source: introduced here, for the positive unanimity of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 176; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsPositivelyUnanimous [Fintype N] [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (x : NominationProfile N) (i : N), x.score i = Fintype.card N - 1 → φ x = i

/-- **Negatively unanimous nomination rules.** On a finite set of agents, a rule $\phi$ is
negatively unanimous if, at every profile $x$, each agent $i$ with no nominations satisfies
$\phi(x)\ne i$.

Source: introduced here, for the negative unanimity of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 175; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsNegativelyUnanimous [Fintype N] [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (x : NominationProfile N) (i : N), x.score i = 0 → φ x ≠ i

/-- **Nomination rules with no exclusion.** A rule $\phi$ has no exclusion if for every agent
$i$ there is a nomination profile $x$ at which $\phi(x)=i$.

Source: introduced here, for the no-exclusion axiom of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 176; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def HasNoExclusion (φ : NominationRule N) : Prop :=
  ∀ i : N, ∃ x : NominationProfile N, φ x = i

/-- **Monotone nomination rules.** A rule $\phi$ is monotone if the following holds for every
profile $x$ and all distinct agents $i,j$: if $\phi(x)=i$, then $i$ still wins when only
agent $j$ changes their nomination to $i$.

Source: introduced here, for the monotonicity of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 175; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsMonotone [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (i j : N) (h : i ≠ j) (x : NominationProfile N), φ x = i → φ (x.update j i h) = i

/-- **Nomination rules with anonymous ballots.** On a finite set of agents, a rule $\phi$ has
anonymous ballots if $\phi(x)=\phi(y)$ for any two profiles $x,y$ that give each agent the same
number of nominations.

Source: introduced here, for the anonymous ballots of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 3, p. 185; the published version (the version
read)), which are stated there for a finite set of at least two agents. -/
def HasAnonymousBallots [Fintype N] [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ x y : NominationProfile N, (∀ i, x.score i = y.score i) → φ x = φ y


/-! ### Impartial rules with anonymous ballots -/

section AnonymousBallots

variable [Fintype N] [DecidableEq N]

-- Relabeling the voters by a permutation keeps the scores.
private theorem score_eq_of_comp_perm (x z : NominationProfile N) (σ : Equiv.Perm N)
    (h : ∀ j, z.1 j = x.1 (σ j)) (i : N) : z.score i = x.score i := by
  unfold NominationProfile.score
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← h]
    exact hj
  · intro j₁ _ j₂ _ hj
    exact σ.injective hj
  · intro k hk
    refine ⟨σ.symm k, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [h, Equiv.apply_symm_apply]
    exact hk

-- A profile whose ballots form a permutation gives every agent one nomination.
private theorem score_eq_one_of_perm (x : NominationProfile N) (τ : Equiv.Perm N)
    (hx : ∀ j, x.1 j = τ j) (i : N) : x.score i = 1 := by
  unfold NominationProfile.score
  rw [Finset.card_eq_one]
  refine ⟨τ.symm i, ?_⟩
  ext j
  simp [hx, Equiv.eq_symm_apply]


variable {φ : NominationRule N}

-- An impartial rule with anonymous ballots keeps its winner `w` when an agent `j ≠ w` moves a
-- ballot that is not for `w` to an agent other than `w`.
private theorem eq_of_update (hI : φ.IsImpartial) (hA : φ.HasAnonymousBallots)
    {x : NominationProfile N} {w j b : N} (hx : φ x = w) (hj : j ≠ w) (hxj : x.1 j ≠ w)
    (hbw : b ≠ w) (hb : b ≠ j) : φ (x.update j b hb) = w := by
  set x1 := x.update w (x.1 j) hxj with hx1
  have h1 : φ x1 = w := (hI x w (x.1 j) hxj).mp hx
  have hz : φ (x1.update w b hbw) = w := (hI x1 w b hbw).mp h1
  have h2 : φ (x1.update j b hb) = w := by
    rw [← hz]
    refine hA _ _ fun i => score_eq_of_comp_perm _ _ (Equiv.swap j w) (fun k => ?_) i
    simp only [hx1, NominationProfile.update, Function.update_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have h3 := (hI _ w (x.1 w) (x.2 w)).mp h2
  convert h3 using 2
  apply Subtype.ext
  funext k
  simp only [hx1, NominationProfile.update, Function.update_apply]
  split_ifs <;> simp_all

-- An impartial rule with anonymous ballots gives the same winner `w` at two profiles in which the
-- same agents nominate `w`.
private theorem eq_of_forall_iff (hI : φ.IsImpartial) (hA : φ.HasAnonymousBallots)
    {x z : NominationProfile N} {w : N} (hx : φ x = w) (hz : ∀ j, z.1 j = w ↔ x.1 j = w) :
    φ z = w := by
  let p : Finset N → NominationProfile N := fun S =>
    ⟨fun j => if j ∈ S then z.1 j else x.1 j, fun j => by
      by_cases h : j ∈ S <;> simp [h, z.2 j, x.2 j]⟩
  have key : ∀ S, φ (p S) = w := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      convert hx using 2
      apply Subtype.ext
      funext j
      simp [p]
    | @insert j S hjS ih =>
      have hp : p (insert j S) = (p S).update j (z.1 j) (z.2 j) := by
        apply Subtype.ext
        funext k
        simp only [p, NominationProfile.update, Function.update_apply, Finset.mem_insert]
        split_ifs <;> simp_all
      rw [hp]
      by_cases hjw : j = w
      · subst hjw
        exact (hI (p S) j (z.1 j) (z.2 j)).mp ih
      · by_cases hxj : x.1 j = w
        · have hzj : z.1 j = w := (hz j).mpr hxj
          have hid : (p S).update j (z.1 j) (z.2 j) = p S := by
            apply Subtype.ext
            funext k
            simp only [p, NominationProfile.update, Function.update_apply]
            split_ifs <;> simp_all
          rw [hid]
          exact ih
        · have hzj : z.1 j ≠ w := fun h => hxj ((hz j).mp h)
          have hpj : (p S).1 j ≠ w := by simp [p, hjS, hxj]
          exact eq_of_update hI hA ih hjw hpj hzj (z.2 j)
  have hpu : p Finset.univ = z := by
    apply Subtype.ext
    funext j
    simp [p]
  rw [← hpu]
  exact key _

omit [DecidableEq N] in
-- With at least two agents, some permutation of the agents moves every agent.
private theorem exists_perm_ne (hN : 2 ≤ Fintype.card N) : ∃ σ : Equiv.Perm N, ∀ j, σ j ≠ j := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card N = n + 2 := ⟨Fintype.card N - 2, by omega⟩
  let e : N ≃ Fin (n + 2) := (Fintype.equivFin N).trans (finCongr hn)
  refine ⟨(e.trans (finRotate (n + 2))).trans e.symm, fun j h => ?_⟩
  have h2 : finRotate (n + 2) (e j) = e j := by
    have := congrArg e h
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at this
    exact this
  have hmem : e j ∈ (finRotate (n + 2)).support := by
    rw [support_finRotate]
    exact Finset.mem_univ _
  exact (Equiv.Perm.mem_support.mp hmem) h2

/-- **Impartial rules with anonymous ballots are constant.** For every finite set $N$ of agents
with $|N| \ge 2$, a nomination rule $\phi : N^N_- \to N$ satisfies impartiality and anonymous
ballots if and only if it is constant: there is an agent $i$ with $\phi(x) = i$ for every
$x \in N^N_-$.

Source: as stated on the repository page
`graph/roadmap/GameTheory/social-choice/aggregation-theorems/impartial-nominations/`
`impartial-anonymous-ballot-rules-are-constant.md`, which credits [R. Holzman and H. Moulin,
*Impartial Nominations for a Prize*][holzmanmoulin2013impartial] (Theorem 3)
(not read; unverified). -/
theorem isImpartial_and_hasAnonymousBallots_iff (hN : 2 ≤ Fintype.card N)
    (φ : NominationRule N) :
    φ.IsImpartial ∧ φ.HasAnonymousBallots ↔ ∃ i, ∀ x, φ x = i := by
  constructor
  · rintro ⟨hI, hA⟩
    obtain ⟨σ, hσ⟩ := exists_perm_ne hN
    let δ : NominationProfile N := ⟨σ, hσ⟩
    -- Every profile whose ballots form a permutation has the winner of `δ`.
    have hperm : ∀ τ : Equiv.Perm N, ∀ hτ : ∀ j, τ j ≠ j,
        φ (⟨τ, hτ⟩ : NominationProfile N) = φ δ := fun τ hτ =>
      hA _ _ fun i => by
        rw [score_eq_one_of_perm _ τ (fun _ => rfl), score_eq_one_of_perm δ σ (fun _ => rfl)]
    -- For each agent `k` other than that winner, such a profile in which only `k` nominates it.
    have hone : ∀ k, k ≠ φ δ → ∃ τ : Equiv.Perm N, ∃ hτ : ∀ j, τ j ≠ j,
        ∀ j, τ j = φ δ ↔ j = k := by
      intro k hk
      set a := σ.symm (φ δ) with ha
      have hσa : σ a = φ δ := by simp [ha]
      have hav : a ≠ φ δ := fun h => hσ a (by rw [hσa, h])
      refine ⟨Equiv.swap k a * σ * Equiv.swap k a, fun j hj => ?_, fun j => ?_⟩
      · apply hσ (Equiv.swap k a j)
        have := congrArg (Equiv.swap k a) hj
        simpa [Equiv.Perm.mul_apply] using this
      · have hτk : (Equiv.swap k a * σ * Equiv.swap k a) k = φ δ := by
          simp [Equiv.Perm.mul_apply, hσa, Equiv.swap_apply_of_ne_of_ne hk.symm hav.symm]
        constructor
        · intro h
          exact (Equiv.swap k a * σ * Equiv.swap k a).injective (h.trans hτk.symm)
        · rintro rfl
          exact hτk
    refine ⟨φ δ, fun y => ?_⟩
    by_contra hne
    set v0 := φ δ with hv0
    set u := φ y with hu
    have hu0 : u ≠ v0 := hne
    -- A profile in which exactly `K` nominates `v0` and exactly the nominators of `u` in `y`
    -- nominate `u` would have both winners.
    have clash : ∀ k m : N, k ≠ v0 → y.1 k ≠ u → m ≠ v0 → m ≠ u →
        (∀ j, j ≠ k → y.1 j ≠ u → m ≠ j) → False := by
      intro k m hk hyk hm0 hmu hmj
      obtain ⟨τ, hτ, hτk⟩ := hone k hk
      let z : NominationProfile N :=
        ⟨fun j => if j = k then v0 else if y.1 j = u then u else m, fun j => by
          by_cases h1 : j = k
          · subst h1; simpa using hk.symm
          · by_cases h2 : y.1 j = u
            · simp only [h1, h2, ↓reduceIte]
              intro h; subst h; exact y.2 _ h2
            · simpa [h1, h2] using hmj j h1 h2⟩
      have hz0 : φ z = v0 := by
        refine eq_of_forall_iff hI hA (hperm τ hτ) fun j => ?_
        rw [hτk]
        simp only [z]
        split_ifs <;> simp_all
      have hzu : φ z = u := by
        refine eq_of_forall_iff hI hA hu.symm fun j => ?_
        by_cases h1 : j = k
        · rw [h1]
          simp only [z, ↓reduceIte]
          exact ⟨fun h => absurd h.symm hu0, fun h => absurd h hyk⟩
        · by_cases h2 : y.1 j = u
          · simp only [z, h1, h2, ↓reduceIte]
          · simp only [z, h1, h2, ↓reduceIte]
            exact ⟨fun h => absurd h hmu, False.elim⟩
      exact hu0 (hzu.symm.trans hz0)
    by_cases hm : ∃ m, m ≠ v0 ∧ m ≠ u
    · obtain ⟨m, hm0, hmu⟩ := hm
      by_cases hym : y.1 m = u
      · -- `u` nominates `v0` alone; the remaining agents keep nominating `u`, or nominate `m`.
        refine clash u m hu0 (y.2 u) hm0 hmu fun j hj hyj hmj => ?_
        subst hmj
        exact hyj hym
      · -- `m` nominates `v0` alone; every other agent not nominating `u` nominates `m`.
        exact clash m m hm0 hym hm0 hmu fun j hj _ h => hj h.symm
    · -- Only `u` and `v0`: then `y` is `δ`.
      push Not at hm
      have hyδ : y = δ := by
        apply Subtype.ext
        funext j
        have hj := hm j
        have hyj := hm (y.1 j)
        have hσj := hm (σ j)
        change y.1 j = σ j
        by_cases hjv : j = v0
        · have h1 : y.1 j = u := hyj fun h => y.2 j (h.trans hjv.symm)
          have h2 : σ j = u := hσj fun h => hσ j (h.trans hjv.symm)
          rw [h1, h2]
        · have hju := hj hjv
          have h1 : y.1 j = v0 := by
            by_contra h
            exact y.2 j ((hyj h).trans hju.symm)
          have h2 : σ j = v0 := by
            by_contra h
            exact hσ j ((hσj h).trans hju.symm)
          rw [h1, h2]
      exact hu0 (by rw [hu, hyδ])
  · rintro ⟨i, hi⟩
    exact ⟨fun x j y h => by simp [hi], fun x y _ => by simp [hi]⟩

end AnonymousBallots

end NominationRule

end MathlibExt.GameTheory.SocialChoice.ImpartialNomination
