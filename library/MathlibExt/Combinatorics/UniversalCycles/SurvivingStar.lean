/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CollisionTail
public import MathlibExt.Combinatorics.UniversalCycles.SurvivingRoot
import Mathlib.Tactic.Linarith

/-!
# The active and wasted parts of a physical uncovered star
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Untouched part of a test.** These are the edges of $T$ missed by every marked
proposal. Only these edges remain active for the next round.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble)][glockKuhnLoOsthus2023]. -/
@[expose] public def untouchedPart {I E : Type*} [Fintype I] [DecidableEq E]
    (P : I → Finset E) (T : Finset E) (b : I → Bool) :=
  T.filter fun e ↦ ∀ i, e ∈ P i → b i = false

/-- **Uncovered is the disjoint union of active and wasted.** For any set of marks,
removing the tiles of the isolated marks from a test $T$ leaves exactly its untouched
part and its collision waste, and these two sets are disjoint. This identity applies to
an arbitrary test, not just the full host.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble)][glockKuhnLoOsthus2023]. -/
public theorem uncovered_star_split {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (T : Finset E) (b : I → Bool) :
    (T \ (isolatedTiles P b).biUnion P) = untouchedPart P T b ∪ collisionWaste P T b ∧
      Disjoint (untouchedPart P T b) (collisionWaste P T b) := by
  classical
  let touched := (Finset.univ.filter fun i ↦ b i = true).biUnion P
  have miss (e : E) : (∀ i, e ∈ P i → b i = false) ↔ e ∉ touched := by
    constructor
    · intro no h; obtain ⟨i,mark,ei⟩ := Finset.mem_biUnion.mp h
      have t := (Finset.mem_filter.mp mark).2; rw [no i ei] at t; contradiction
    · intro no i ei; exact Bool.eq_false_iff.mpr (fun mark ↦ no (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mark⟩,ei⟩))
  have sub : (isolatedTiles P b).biUnion P ⊆ touched := by
    intro e he; obtain ⟨i,hi,ei⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hi).2.1⟩,ei⟩
  constructor
  · ext e; simp only [untouchedPart, collisionWaste,Finset.mem_union,Finset.mem_filter,miss,
      Finset.mem_sdiff, Finset.mem_inter]; change _ ↔ (_ ∧ e ∉ touched) ∨ _ ∧ e ∈ touched ∧ _
    have implication := @sub e; tauto
  · apply Finset.disjoint_left.mpr; intro e untouched waste
    exact (miss e).mp (Finset.mem_filter.mp untouched).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp waste).2).1

/-- **Two-sided tail for the untouched test count.** Independently mark proposals of size at most
$k$ with rational $p_i\in[0,1]$ bounded by $a$. Assume marking load within $\gamma$ of $\eta$ at
every edge of $T$, and marking load at most $\lambda$ through every distinct pair. Take
$\eta,\lambda,a\ge0$ and separately require $t\ge0$ and $tk\le1$, even if $k=0$. Write $m=|T|$
and $g=\eta+\gamma$. The probability that the untouched count differs from $me^{-\eta}$ by more
than $m(ag+\gamma+\lambda)+u$ is at most $2\exp(t^2 k m g-tu)$. The count concerns untouched
edges, not collision waste.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; star trajectory estimate)][glockKuhnLoOsthus2023]. -/
public theorem surviving_star_tail {m : ℕ} {E : Type*} [DecidableEq E] (P : Fin m → Finset E)
    (T : Finset E) (p : Fin m → ℚ) (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ)
    (size : ∀ i, (P i).card ≤ k) (η γ l a t u : ℝ) (hη : 0 ≤ η) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (cap : ∀ i, (p i : ℝ) ≤ a) (scale : t * k ≤ 1)
    (load : ∀ e ∈ T, |(∑ i, if e ∈ P i then (p i : ℝ) else 0) - η| ≤ γ)
    (pair : ∀ f g : E, f ≠ g → (∑ i, if f ∈ P i ∧ g ∈ P i then (p i : ℝ) else 0) ≤ l) :
    (∑ b : Fin m → Bool, if T.card * (a * (η + γ) + (γ + l)) + u <
      |((untouchedPart P T b).card : ℝ) - T.card * Real.exp (-η)| then (proposalMass p b : ℝ)
      else 0) ≤ 2 * Real.exp (t ^ 2 * k * (T.card * (η + γ)) - t * u) := by
  classical
  let F := fun e : E ↦ ({e} : Finset E)
  have rate := profile_exposure P T F (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) p valid k 1 size
    (fun _ _ ↦ Finset.card_singleton _) 1 η γ l a t u zero_le_one hη hl ha ht cap
    (by simpa using scale)
    (fun e ↦ by by_cases he : e ∈ T <;> simp [F,he])
    (fun f hf e he ↦ (Finset.mem_singleton.mp he).symm ▸ load f hf) pair
  obtain ⟨near,up,lo⟩ := rate
  let X (b : Fin m → Bool) := ∑ e ∈ T, if ∀ i ∈ marksOn P (F e), b i = false then (1:ℝ) else 0
  have stat (b : Fin m → Bool) : ((untouchedPart P T b).card : ℝ) = X b := by
    dsimp only [X]; rw [Finset.sum_boole]; apply congrArg (fun S : Finset E ↦ (S.card : ℝ))
    ext e; simp [F,marksOn,untouchedPart]
  have tail := transfer_exposure_tails (fun b : Fin m → Bool ↦ (proposalMass p b : ℝ)) X
    (fun b ↦ ((untouchedPart P T b).card : ℝ)) (fun b ↦ by
      apply Rat.cast_nonneg.mpr; apply Finset.prod_nonneg; intro i _; split_ifs
      · exact (valid i).1
      · exact sub_nonneg.mpr (valid i).2) (fun _ ↦ True) (fun b _ ↦ stat b) _ _ _ _ _ near up lo
  simpa using tail

end MathlibExt.Combinatorics.UniversalCycles
