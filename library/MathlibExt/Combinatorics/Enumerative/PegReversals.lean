/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Sign.Defs
public import MathlibExt.Combinatorics.Enumerative.PermutationClassBasis

/-!
# Reversal balls and peg patterns

Label the entries by their original positions. At any point their left-to-right order is a
comparison on the labels. A reversal divides this order into a left, middle and right part,
reverses the comparisons within the middle, and negates the signs there. Restricting all the
cuts to a subsequence gives a sorting sequence for its pattern, also when signs are erased.
In a prefix reversal the left part is empty, and stays empty under restriction.

Giulio Cerbai and Luca Ferrari, *Permutation patterns in genome rearrangement problems: the
reversal model*, Discrete Applied Mathematics 279 (2020), 34–48, §§2–3.
-/

@[expose] public section

namespace ReversalPattern

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)

/-- **Peg permutation.** A permutation of `Fin size` with one sign per position;
zero denotes a dot. -/
structure Peg where
  size : ℕ
  perm : Equiv.Perm (Fin size)
  mark : Fin size → SignType

/-- **Peg pattern order.** The same increasing selection of positions must match both
comparisons and decorations. Only a dot of the smaller peg may match an arbitrary sign. -/
instance : Preorder Peg where
  le p q := ∃ e : Fin p.size → Fin q.size,
    (∀ i j, i < j → e i < e j) ∧
    (∀ i j, q.perm (e i) < q.perm (e j) ↔ p.perm i < p.perm j) ∧
    ∀ i, p.mark i = 0 ∨ p.mark i = q.mark (e i)
  le_refl p := ⟨id, fun _ _ h => h, fun _ _ => Iff.rfl, fun _ => Or.inr rfl⟩
  le_trans p q r hpq hqr := by
    obtain ⟨e, he, hv, hs⟩ := hpq
    obtain ⟨f, hf, hw, ht⟩ := hqr
    refine ⟨f ∘ e, fun i j h => hf _ _ (he i j h), fun i j => (hw _ _).trans (hv i j), ?_⟩
    intro i
    rcases hs i with h | h
    · exact Or.inl h
    · rcases ht (e i) with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')

instance (p q : Peg) : Decidable (p ≤ q) := by
  change Decidable (∃ e : Fin p.size → Fin q.size, (∀ i j, i < j → e i < e j) ∧
    (∀ i j, q.perm (e i) < q.perm (e j) ↔ p.perm i < p.perm j) ∧
    ∀ i, p.mark i = 0 ∨ p.mark i = q.mark (e i))
  infer_instance

/-- An undecorated permutation, with a dot at every position. -/
def dots {n : ℕ} (σ : Equiv.Perm (Fin n)) : Peg := ⟨n, σ, fun _ => 0⟩

/-- **Patterns of dotted permutations.** On all-dot pegs the peg order is classical containment. -/
theorem dots_le_dots_iff {n m : ℕ} (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin m)) :
    dots π ≤ dots σ ↔ HasPattern σ π := by
  constructor
  · rintro ⟨e, he, hv, _⟩
    exact ⟨e, he, hv⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, he, hv, fun _ => Or.inl rfl⟩

/-- **Clean compact pegs.** No adjacent pair of consecutive values can join a common strip:
an ascending such pair must have a minus, and a descending one must have a plus. -/
def Peg.Clean (p : Peg) : Prop :=
  ∀ i j : Fin p.size, i.val + 1 = j.val →
    ((p.perm i).val + 1 = (p.perm j).val → p.mark i = -1 ∨ p.mark j = -1) ∧
    ((p.perm j).val + 1 = (p.perm i).val → p.mark i = 1 ∨ p.mark j = 1)

instance (p : Peg) : Decidable p.Clean := by unfold Peg.Clean; infer_instance

/-- **Monotone inflation of a peg.** Assign the positions of `σ` weakly increasingly to peg
positions. Distinct blocks have the value order of the peg. In the same block two positions
must ascend at a plus or descend at a minus; thus a dot receives at most one. No block is
required to receive any positions. -/
def Peg.InGrid {n : ℕ} (p : Peg) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ b : Fin n → Fin p.size, (∀ i j, i < j → b i ≤ b j) ∧
    (∀ i j, b i ≠ b j → (σ i < σ j ↔ p.perm (b i) < p.perm (b j))) ∧
    ∀ i j, i < j → b i = b j →
      (p.mark (b i) = 1 ∧ σ i < σ j) ∨ (p.mark (b i) = -1 ∧ σ j < σ i)

instance {n : ℕ} (p : Peg) (σ : Equiv.Perm (Fin n)) : Decidable (p.InGrid σ) := by
  unfold Peg.InGrid
  infer_instance

/-- Intervals may start anywhere; initial intervals start at the first position. -/
inductive MoveKind where
  | interval
  | initial
  deriving DecidableEq

/-- **Bounded oriented sorting with fixed labels.** `r` compares the current positions of labels,
`t` their target positions, and `s` gives their current signs. A weakly increasing coloring
of the current order by `0,1,2` cuts it into three consecutive pieces. Only the middle piece
is reversed and sign-flipped, including when it has one entry. An empty middle piece pads a
sorting sequence to the budget `k`. The final signs may be positive or dotted. -/
def sorts {n : ℕ} (kind : MoveKind) (t : Fin n → Fin n → Bool) :
    ℕ → (Fin n → Fin n → Bool) → (Fin n → SignType) → Bool
  | 0, r, s => decide ((∀ i j, r i j = t i j) ∧ ∀ i, s i ≠ -1)
  | k + 1, r, s => decide (∃ z : Fin n → Fin 3,
      (∀ i j, r i j = true → z i ≤ z j) ∧ (kind = .initial → ∀ i, z i ≠ 0) ∧
      sorts kind t k (fun i j => if z i = 1 ∧ z j = 1 then r j i else r i j)
        (fun i => if z i = 1 then -(s i) else s i) = true)

/-- **Decorated reversal ball.** The entries, initially in position order, must reach value order
with no negative decoration in at most `k` moves of the given kind. -/
def Peg.InBall (p : Peg) (kind : MoveKind) (k : ℕ) : Prop :=
  sorts kind (fun i j => decide (p.perm i < p.perm j)) k (fun i j => decide (i < j)) p.mark = true

instance (p : Peg) (kind : MoveKind) (k : ℕ) : Decidable (p.InBall kind k) := by
  unfold Peg.InBall
  infer_instance

private theorem sorts_restrict {n m : ℕ} (kind : MoveKind) (t : Fin n → Fin n → Bool)
    (e : Fin m → Fin n) (k : ℕ) (r : Fin n → Fin n → Bool)
    (s : Fin n → SignType) (u : Fin m → SignType)
    (hu : ∀ i, u i = 0 ∨ u i = s (e i)) (h : sorts kind t k r s = true) :
    sorts kind (fun i j => t (e i) (e j)) k (fun i j => r (e i) (e j)) u = true := by
  induction k generalizing r s u with
  | zero =>
    simp only [sorts, decide_eq_true_eq] at h ⊢
    refine ⟨fun i j => h.1 (e i) (e j), fun i hi => ?_⟩
    rcases hu i with hz | he
    · exact (by decide : (0 : SignType) ≠ -1) (hz.symm.trans hi)
    · exact h.2 (e i) (he.symm.trans hi)
  | succ k ih =>
    simp only [sorts, decide_eq_true_eq] at h ⊢
    obtain ⟨z, hz, hinit, hsort⟩ := h
    refine ⟨fun i => z (e i), fun i j hij => hz _ _ hij, fun h i => hinit h (e i), ?_⟩
    refine ih _ _ _ ?_ hsort
    intro i
    by_cases hmid : z (e i) = 1
    · simp only [hmid, ↓reduceIte]
      rcases hu i with h | h
      · exact Or.inl ((congrArg Neg.neg h).trans rfl)
      · exact Or.inr (congrArg Neg.neg h)
    · simpa only [hmid, ↓reduceIte] using hu i

/-- **Restriction of a sorting sequence.** A peg pattern of a peg in a decorated interval- or
prefix-reversal ball is in the same ball. -/
theorem inBall_of_le {p q : Peg} {kind : MoveKind} {k : ℕ} (hpq : p ≤ q)
    (hq : q.InBall kind k) : p.InBall kind k := by
  obtain ⟨e, he, hv, hs⟩ := hpq
  have hem : StrictMono e := fun _ _ hij => he _ _ hij
  have h := sorts_restrict kind (fun i j => decide (q.perm i < q.perm j)) e k
    (fun i j => decide (i < j)) q.mark p.mark hs hq
  have targetCmp (i j : Fin p.size) :
      decide (q.perm (e i) < q.perm (e j)) = decide (p.perm i < p.perm j) := by
    by_cases hij : p.perm i < p.perm j
    · simp [hij, (hv i j).mpr hij]
    · simp [hij, mt (hv i j).mp hij]
  have positionCmp (i j : Fin p.size) : decide (e i < e j) = decide (i < j) := by
    by_cases hij : i < j
    · simp [hij, he i j hij]
    · simp [hij, mt hem.lt_iff_lt.mp hij]
  unfold Peg.InBall
  simpa only [targetCmp, positionCmp] using h

/-- **Ordinary reversal balls are permutation classes.** Deleting entries and standardizing
cannot take a permutation out of its interval- or prefix-reversal ball. -/
theorem inBall_of_hasPattern {n m : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    {kind : MoveKind} {k : ℕ} (hσ : (dots σ).InBall kind k) (hπ : HasPattern σ π) :
    (dots π).InBall kind k := inBall_of_le ((dots_le_dots_iff σ π).2 hπ) hσ

/-- **Avoidance description of a reversal ball.** For a move kind (interval or initial reversals)
and a budget `k`, an ordinary permutation can be sorted by at most `k` reversals of that kind
exactly when it avoids every permutation that cannot be so sorted while all of its shorter patterns
can (the basis of the reversal ball). -/
theorem inBall_iff_avoids_basis {n : ℕ} (kind : MoveKind) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    (dots σ).InBall kind k ↔ ∀ (m : ℕ) (β : Equiv.Perm (Fin m)),
      (¬ (dots β).InBall kind k ∧ ∀ (j : ℕ) (π : Equiv.Perm (Fin j)),
        j < m → HasPattern β π → (dots π).InBall kind k) → ¬ HasPattern σ β :=
  MetaMathlibExt.mem_iff_forall_basis_not_hasPattern (fun _ τ => (dots τ).InBall kind k)
    (fun _ _ _ _ => inBall_of_hasPattern) σ

end ReversalPattern
