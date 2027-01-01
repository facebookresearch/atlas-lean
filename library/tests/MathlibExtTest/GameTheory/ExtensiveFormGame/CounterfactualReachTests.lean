/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.CounterfactualReach

/-! Examples for counterfactual reach.

The tree: chance draws a coin `c` with the law `coin`, player `1` then chooses `b : Bool` at its
single information set, and player `0` chooses `a : Bool` at its single information set without
seeing `c` or `b`. Player `0` receives `1` for `(a, c) = (true, 1)` and `(false, 0)` and `0`
otherwise; the payoffs do not enter these examples. Player `0` has perfect recall. The examples hold
for every chance law and every behavior profile; the one on another coin assumes `c ≠ c'`, and every
other hypothesis is proved:

* the history of player `0` after `(c, b)` has reach `coin c * σ 1 () b` by chance and player
  `1`, and empty own past, so its reach probability is that product;
* from this history, the probability of the terminal history `(c, b, a)` is `σ 0 () a`, and that
  of a terminal history after another coin is `0`;
* the histories of the information set of player `0` are the histories `(c, b)`, its
  counterfactual reach is `1`, and no two of its histories lie on one path. -/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.CounterfactualReach

open MathlibExt.GameTheory ExtensiveFormGame

noncomputable section

/-- Two players, one information set each, Boolean actions. -/
abbrev G := ExtensiveFormGame (Fin 2) (fun _ => Unit) (fun _ _ => Bool)

/-- The decision of player $0$ after the coin $c$. -/
def guess (c : Fin 2) : G :=
  .decision 0 () fun a => .terminal fun j => if j = 0 ∧ (a = true ↔ c = 1) then 1 else 0

/-- Chance draws the coin, player $1$ moves, then player $0$ guesses. -/
def tree (coin : PMF (Fin 2)) : G :=
  .chance coin fun c => .decision 1 () fun _ => guess c

/-- The history of player $0$ after the coin $c$ and the move $b$ of player $1$. -/
def guessOcc (coin : PMF (Fin 2)) (c : Fin 2) (b : Bool) : (tree coin).Occurrence :=
  (some ⟨c, (some ⟨b, (guess c).root⟩ : Option (Σ _ : Bool, (guess c).Occurrence))⟩ :
    Option (Σ c : Fin 2, (ExtensiveFormGame.decision 1 () fun _ => guess c :
      G).Occurrence))

theorem occurrenceOtherReach_guessOcc (coin : PMF (Fin 2)) (σ : ∀ i, BehaviorStrategy
    (fun (_ : Fin 2) (_ : Unit) => Bool) i) (c : Fin 2) (b : Bool) :
    (tree coin).occurrenceOtherReach 0 σ (guessOcc coin c b) = coin c * σ 1 () b := by
  simp [tree, guessOcc, guess, occurrenceOtherReach, root]

theorem ownPast_guessOcc (coin : PMF (Fin 2)) (c : Fin 2) (b : Bool) :
    (tree coin).ownPast 0 (guessOcc coin c b) = [] := by
  simp [tree, guessOcc, guess, ownPast, root, ownMove]

/-- The factorization at the history $(c, b)$: its reach probability is the chance of $c$ times the
probability $\sigma_1(b)$. -/
theorem occurrenceReach_guessOcc (coin : PMF (Fin 2)) (σ : ∀ i, BehaviorStrategy
    (fun (_ : Fin 2) (_ : Unit) => Bool) i) (c : Fin 2) (b : Bool) :
    (tree coin).occurrenceReach σ (guessOcc coin c b) = coin c * σ 1 () b := by
  rw [occurrenceReach_eq_occurrenceOtherReach_mul 0, occurrenceOtherReach_guessOcc,
    ownPast_guessOcc, ownReach_nil, mul_one]

/-- From the history $(c, b)$ the terminal history $(c, b, a)$ has probability $\sigma_0(a)$. -/
theorem pathReach_guessOcc_same (coin : PMF (Fin 2)) (σ : ∀ i, BehaviorStrategy
    (fun (_ : Fin 2) (_ : Unit) => Bool) i) (c : Fin 2) (b a : Bool) :
    (tree coin).pathReach σ (guessOcc coin c b)
      (⟨c, ⟨b, ⟨a, PUnit.unit⟩⟩⟩ : Σ _ : Fin 2, Σ _ : Bool, Σ _ : Bool, PUnit) = σ 0 () a := by
  simp [tree, guessOcc, guess, pathReach, root, reach]

/-- From the history $(c, b)$ a terminal history after another coin has probability $0$. -/
theorem pathReach_guessOcc_other (coin : PMF (Fin 2)) (σ : ∀ i, BehaviorStrategy
    (fun (_ : Fin 2) (_ : Unit) => Bool) i) {c c' : Fin 2} (hc : c ≠ c') (b b' a : Bool) :
    (tree coin).pathReach σ (guessOcc coin c b)
      (⟨c', ⟨b', ⟨a, PUnit.unit⟩⟩⟩ : Σ _ : Fin 2, Σ _ : Bool, Σ _ : Bool, PUnit) = 0 := by
  simp [tree, guessOcc, pathReach, hc]

/-- The histories of the information set of player $0$ are the histories $(c, b)$. -/
theorem inCell_iff (coin : PMF (Fin 2)) (o : (tree coin).Occurrence) :
    (tree coin).InCell ⟨0, ()⟩ o ↔ ∃ c b, o = guessOcc coin c b := by
  constructor
  · intro h
    rcases o with _ | ⟨c, _ | ⟨b, _ | ⟨a, u⟩⟩⟩
    · simp [InCell, subtreeAt, rootLabel, tree] at h
    · simp [InCell, subtreeAt, rootLabel, tree] at h
    · exact ⟨c, b, rfl⟩
    · simp [InCell, subtreeAt, rootLabel, tree, guess] at h
  · rintro ⟨c, b, rfl⟩
    rfl

/-- Player $0$ has perfect recall: every history of its information set has empty own past. -/
theorem perfectRecall_tree (coin : PMF (Fin 2)) : (tree coin).PerfectRecall 0 := by
  refine perfectRecall_iff_ownPast_eq.2 fun h o o' ho ho' => ?_
  obtain ⟨c, b, rfl⟩ := (inCell_iff coin o).1 ho
  obtain ⟨c', b', rfl⟩ := (inCell_iff coin o').1 ho'
  rw [ownPast_guessOcc, ownPast_guessOcc]

/-- No two histories of the information set of player $0$ lie on one path. -/
theorem noAbsentmindedness_tree (coin : PMF (Fin 2)) :
    (tree coin).NoAbsentmindedness ⟨0, ()⟩ :=
  noAbsentmindedness_of_perfectRecall (perfectRecall_tree coin) ()

theorem guessOcc_injective (coin : PMF (Fin 2)) :
    Function.Injective fun x : Fin 2 × Bool => guessOcc coin x.1 x.2 := by
  rintro ⟨c, b⟩ ⟨c', b'⟩ h
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj (Option.some.inj h)
  obtain ⟨rfl, -⟩ := Sigma.mk.inj (Option.some.inj (eq_of_heq h'))
  rfl

/-- The counterfactual reach of the information set of player $0$ is $1$, whatever the chance law
and the behavior of player $1$. -/
theorem counterfactualReach_tree (coin : PMF (Fin 2)) (σ : ∀ i, BehaviorStrategy
    (fun (_ : Fin 2) (_ : Unit) => Bool) i) :
    (tree coin).counterfactualReach 0 σ () = 1 := by
  have hcell : (tree coin).cellOccurrences ⟨0, ()⟩ =
      Finset.univ.map ⟨_, guessOcc_injective coin⟩ := by
    ext o
    rw [mem_cellOccurrences, inCell_iff, Finset.mem_map]
    exact ⟨fun ⟨c, b, h⟩ => ⟨(c, b), Finset.mem_univ _, h.symm⟩,
      fun ⟨x, _, h⟩ => ⟨x.1, x.2, h.symm⟩⟩
  have hsum : ∀ p : PMF Bool, ∑ b, p b = 1 := fun p =>
    (tsum_fintype (fun b => p b)).symm.trans p.tsum_coe
  have hcoin : ∑ c, coin c = 1 := (tsum_fintype (fun c => coin c)).symm.trans coin.tsum_coe
  rw [counterfactualReach, hcell, Finset.sum_map, Fintype.sum_prod_type]
  simp only [Function.Embedding.coeFn_mk, occurrenceOtherReach_guessOcc, ← Finset.mul_sum,
    hsum, mul_one, hcoin]

end

end MathlibExtTest.GameTheory.ExtensiveFormGame.CounterfactualReach
