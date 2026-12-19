/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

variable {k : ℕ} {X : Fin k → Type*}

/-- **Visible bit tests in a forehead protocol.** Such a test specifies a speaker and a Boolean
function of the inputs at all coordinates other than the speaker's.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
S. Arora and B. Barak, [*Computational Complexity: A Modern
Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), January 2007 web draft,
§12.3, p. 228, specifies which inputs a speaker sees in the number-on-forehead model. The
single-bit test structure is defined here. -/
abbrev ForeheadTest (X : Fin k → Type*) := Σ i : Fin k, ((j : {j // j ≠ i}) → X j.val) → Bool

private def answers (x : (j : Fin k) → X j) (q : ForeheadTest X) := q.2 (fun j => x j.val)

private def cylinderFamily (R : Set ((j : Fin k) → X j)) : Prop :=
  ∃ C : Fin k → Set ((j : Fin k) → X j),
    (∀ i x y, (∀ j, j ≠ i → x j = y j) → (x ∈ C i ↔ y ∈ C i)) ∧ ∀ x, x ∈ R ↔ ∀ i, x ∈ C i

private theorem restrictBit {R : Set ((j : Fin k) → X j)} (h : cylinderFamily R)
    (q : ForeheadTest X) (b : Bool) : cylinderFamily {x | x ∈ R ∧ answers x q = b} := by
  classical
  obtain ⟨C, hc, hr⟩ := h
  refine ⟨fun i => {x | x ∈ C i ∧ (i = q.1 → answers x q = b)}, ?_, ?_⟩
  · intro i x y agree
    have eq (hi : i = q.1) : answers x q = answers y q := by
      apply congrArg q.2; funext j; exact agree j.val (hi.symm ▸ j.property)
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [hc i x y agree]
    exact and_congr_right' ⟨fun h hi => eq hi ▸ h hi, fun h hi => (eq hi).symm ▸ h hi⟩
  · intro x
    change (x ∈ R ∧ answers x q = b) ↔ ∀ i, x ∈ C i ∧ (i = q.1 → answers x q = b)
    rw [hr]; exact ⟨fun h i => ⟨h.1 i, fun _ => h.2⟩, fun h => ⟨fun i => (h i).1, (h _).2 rfl⟩⟩

/-- **Monochromatic cylinder partition.** A deterministic binary protocol on $k$ forehead
inputs, of depth $d$, partitions its input space into at most $2^d$ monochromatic regions.
Each region is an intersection of $k$ sets, the $i$th independent of the $i$th input. Every
input belongs to exactly one indexed region; unreachable leaves may have empty regions.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
S. Arora and B. Barak, [*Computational Complexity: A Modern
Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), January 2007 web draft,
§12.3, p. 228, gives the tiling by at most two to the communication-cost power monochromatic
cylinder intersections on bit-string inputs. The indexed partition for finite protocol trees,
allowing empty regions, is proved here. -/
theorem exists_monochromatic_cylinder_partition (T : DecisionTree (ForeheadTest X)) :
    ∃ (m : ℕ) (R : Fin m → Set ((j : Fin k) → X j)) (b : Fin m → Bool), m ≤ 2 ^ T.depth ∧
      (∀ x, ∃! t, x ∈ R t) ∧ (∀ t x, x ∈ R t → T.eval (fun q => q.2 (fun j => x j.val)) = b t) ∧
      ∀ t, ∃ C : Fin k → Set ((j : Fin k) → X j),
        (∀ i x y, (∀ j, j ≠ i → x j = y j) → (x ∈ C i ↔ y ∈ C i)) ∧
          ∀ x, x ∈ R t ↔ ∀ i, x ∈ C i := by
  classical
  induction T with
  | leaf b =>
    refine ⟨1, fun _ => Set.univ, fun _ => b, by simp [depth],
      fun _ => ⟨0, trivial, fun _ _ => Subsingleton.elim ..⟩,
      fun _ _ _ => rfl, fun _ => ⟨fun _ => Set.univ, fun _ _ _ _ => Iff.rfl, fun _ => by simp⟩⟩
  | node q L U hl hu =>
    obtain ⟨m, R, b, hm, hr, hb, hc⟩ := hl
    obtain ⟨n, S, c, hn, hs, hd, he⟩ := hu
    let e := finSumFinEquiv (m := m) (n := n)
    let sets : Fin m ⊕ Fin n → Set ((j : Fin k) → X j) := Sum.elim
      (fun i => {x | x ∈ R i ∧ answers x q = true}) (fun i => {x | x ∈ S i ∧ answers x q = false})
    let labels := Sum.elim b c
    refine ⟨m+n, sets ∘ e.symm, labels ∘ e.symm, ?_, ?_, ?_, ?_⟩
    · rw [depth, Nat.add_comm 1, pow_succ]
      have a : 2 ^ L.depth ≤ 2 ^ max L.depth U.depth :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left L.depth U.depth)
      have b' : 2 ^ U.depth ≤ 2 ^ max L.depth U.depth :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right L.depth U.depth)
      omega
    · intro x
      apply (e.existsUnique_congr_left (p := fun i => x ∈ sets i)).mp
      cases h : answers x q with
      | true =>
        obtain ⟨i, hi, uniq⟩ := hr x
        refine ⟨.inl i, ⟨hi, h⟩, ?_⟩
        rintro (j|j) hj
        · exact congrArg Sum.inl (uniq j hj.1)
        · exact (by have := hj.2.symm.trans h; contradiction)
      | false =>
        obtain ⟨i, hi, uniq⟩ := hs x
        refine ⟨.inr i, ⟨hi, h⟩, ?_⟩
        rintro (j|j) hj
        · exact (by have := hj.2.symm.trans h; contradiction)
        · exact congrArg Sum.inr (uniq j hj.1)
    · intro j x hj
      change x ∈ sets (e.symm j) at hj
      change (if answers x q then L.eval (answers x) else U.eval (answers x)) = labels (e.symm j)
      cases h : e.symm j with
      | inl t =>
        rw [h] at hj
        simp only [hj.2, ite_true]; exact hb t x hj.1
      | inr t =>
        rw [h] at hj
        simp only [hj.2, Bool.false_eq_true, ite_false]; exact hd t x hj.1
    · intro j
      change cylinderFamily (sets (e.symm j))
      cases e.symm j with
      | inl t => exact restrictBit (hc t) q true
      | inr t => exact restrictBit (he t) q false

end StatMech.OSSS.DecisionTree
