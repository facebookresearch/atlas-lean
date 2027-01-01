/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ConeLayers

/-!
# Keeping the actual forward and opposite words across descending slices
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **An owned pair of path words.** The data store the owner sheet, the forward word,
and a candidate opposite word. All words have $2r$ letters. The half-swap equation and
disjointness are requirements on the selection, not part of the ambient row type.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; simultaneous
word data)][glockJoosKuhnOsthus2020]. -/
public abbrev CutRow (r : ℕ) (I V : Type*) :=
  I × (Fin (r + (r + 1) - 1) ↪ V) × (Fin (r + (r + 1) - 1) ↪ V)

/-- **Forward fan at the recorded tag.** Cone each rank-$r$ forward window at the tag
of the owner of the row. The opposite word is retained separately for physical lifting.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link
fans)][glockJoosKuhnOsthus2020]. -/
@[expose] public def cutFan {I V : Type*} [DecidableEq V] (r : ℕ) (x : I → V) (z : CutRow r I V) :=
  (pathCopy r (r + 1) z.2.1).image (insert (x z.1))

/-- **Controlled shared correction words for a whole cut.** Each forward word lies in
$U$ and its recorded opposite is its half-swap. The forward fans are disjoint and each
spent edge either has more than one letter outside the child $S$ or meets the filling
pool $Y$. At every $r$-set the forward codegree and the actual opposite-word count are
each at most $D$. The empty collection is permitted.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; retained-word invariant)][glockKuhnLoOsthus2023]. -/
@[expose] public def ControlledCutRows {I V : Type*} [DecidableEq V] (r D : ℕ) (U S Y : Finset V)
    (x : I → V) (R : Finset (CutRow r I V)) : Prop :=
  (∀ z ∈ R, (∀ i, z.2.1 i ∈ U) ∧ ∀ i, z.2.2 i = z.2.1 ⟨if i.val < r then i.val + r else
    i.val - r, by have h := i.isLt; split_ifs <;> omega⟩) ∧
    (↑R : Set (CutRow r I V)).PairwiseDisjoint (cutFan r x) ∧
    (∀ e ∈ R.biUnion (cutFan r x), 1 < (e \ S).card ∨ (e ∩ Y).Nonempty) ∧
    ∀ s : Finset V, s.card = r → ((R.biUnion (cutFan r x)).filter (s ⊆ ·)).card ≤ D ∧
      (R.filter fun z ↦ s ∈ pathCopy r (r + 1) z.2.2).card ≤ D

/-- **Joining two successive batches.** Disjoint physical expenditures for two
controlled row sets give controlled rows for their union, with any cap $D\ge d+t$.
All incidence counts are on the selected words themselves.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; batch addition)][glockKuhnLoOsthus2023]. -/
public theorem join_controlled_rows {I V : Type*} [DecidableEq I] [DecidableEq V] {r d t D : ℕ}
    {U S Y : Finset V} {x : I → V} {P Q : Finset (CutRow r I V)}
    (p : ControlledCutRows r d U S Y x P) (q : ControlledCutRows r t U S Y x Q)
    (dis : Disjoint (P.biUnion (cutFan r x)) (Q.biUnion (cutFan r x))) (le : d + t ≤ D) :
    ControlledCutRows r D U S Y x (P ∪ Q) := by
  classical
  have cross (i) (hi : i ∈ P) (j) (hj : j ∈ Q) : Disjoint (cutFan r x i) (cutFan r x j) :=
    dis.mono (fun _ h ↦ Finset.mem_biUnion.mpr ⟨i,hi,h⟩)
      (fun _ h ↦ Finset.mem_biUnion.mpr ⟨j,hj,h⟩)
  refine ⟨fun z hz ↦ (Finset.mem_union.mp hz).elim (p.1 z) (q.1 z),?_,?_,?_⟩
  · intro i hi j hj ne; rcases Finset.mem_union.mp hi with hi | hi
    · exact (Finset.mem_union.mp hj).elim (fun h ↦ p.2.1 hi h ne) (cross i hi j)
    · exact (Finset.mem_union.mp hj).elim (fun h ↦ (cross j h i hi).symm) (fun h ↦ q.2.1 hi h ne)
  · rw [Finset.union_biUnion]; intro e he
    exact (Finset.mem_union.mp he).elim (p.2.2.1 e) (q.2.2.1 e)
  · intro s hs; rw [Finset.union_biUnion,Finset.filter_union,Finset.filter_union]
    exact ⟨(Finset.card_union_le ..).trans ((Nat.add_le_add ((p.2.2.2 s hs).1)
      ((q.2.2.2 s hs).1)).trans le),(Finset.card_union_le ..).trans
        ((Nat.add_le_add ((p.2.2.2 s hs).2) ((q.2.2.2 s hs).2)).trans le)⟩

/-- **Recording indexed roots without losing the opposite incidence cap.** Given an
actual descending batch in a positive slice, attach the owners to its selected words.
If every original root has more than one letter outside $S$, the recorded family is a
controlled cut batch with precisely the same forward expenditure and the same cap $D$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; recording
opposite words)][glockJoosKuhnOsthus2020]. -/
public theorem record_descending_rows {I : Type*} [DecidableEq I] {n r j D : ℕ}
    {C G : Finset (Finset (Fin n))} {U S Y : Finset (Fin n)} (x : I → Fin n) (owner : ↥C → I)
    (p b : ↥C → Fin (r + (r + 1) - 1) ↪ Fin n)
    (batch : DescendingRowBatch r j D C G U S Y (fun i ↦ x (owner i)) p b)
    (high : ∀ i : ↥C, 1 < (i.val \ S).card) :
    let row := fun i : ↥C ↦ (owner i,p i,b i)
    let R := Finset.univ.image row
    ControlledCutRows r D U S Y x R ∧ R.biUnion (cutFan r x) =
      Finset.univ.biUnion (fun i : ↥C ↦
        (pathCopy r (r + 1) (p i)).image (insert (x (owner i)))) := by
  classical
  intro row R
  have eq : R.biUnion (cutFan r x) = Finset.univ.biUnion (fun i : ↥C ↦ cutFan r x (row i)) :=
    Finset.image_biUnion
  refine ⟨⟨?_,?_,?_,?_⟩,eq⟩
  · intro z hz; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz; exact ⟨batch.1 i,batch.2.2.1 i⟩
  · intro z hz w hw ne; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact batch.2.2.2.2.1 i j (fun h ↦ ne (congrArg row h))
  · rw [eq]; intro e he; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    by_cases h : e = i.val
    · exact Or.inl (h.symm ▸ high i)
    · exact Or.inr (((batch.2.2.2.1 i).2 e hi h).2.2)
  · intro s hs; rw [eq]; refine ⟨(batch.2.2.2.2.2 s hs).1,?_⟩
    dsimp only [R]; rw [Finset.filter_image]
    exact Finset.card_image_le.trans (batch.2.2.2.2.2 s hs).2

end MathlibExt.Combinatorics.UniversalCycles
