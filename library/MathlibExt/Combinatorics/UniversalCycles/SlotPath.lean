/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Disjoint central edges in a buffered exchange schedule

Change each red row to its private buffers from left to right, then replace the buffers
by blue labels, again from left to right. Proper intermediate states in the first part use
a prefix of buffers, whereas those in the second use a suffix. No state is repeated.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def letter {I V : Type*} {k : ℕ} (r b : I → Fin k ↪ V) (z : (I × Fin k) ↪ V)
    (e : I) (t : ℕ) (j : Fin k) :=
  if t ≤ j.val then r e j else if t ≤ k + j.val then z (e, j) else b e j

private theorem letter_inj {I V : Type*} {k : ℕ} (r b : I → Fin k ↪ V) (z : (I × Fin k) ↪ V)
    (hr : ∀ u i j, z u ≠ r i j) (hb : ∀ u i j, z u ≠ b i j) (e : I) (t : ℕ) :
    Function.Injective (letter r b z e t) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [letter] at h
  split_ifs at h <;>
    first
    | exact (r e).injective h
    | exact (b e).injective h
    | exact congrArg Prod.snd (z.injective h)
    | exact (hr _ _ _ h).elim
    | exact (hr _ _ _ h.symm).elim
    | exact (hb _ _ _ h).elim
    | exact (hb _ _ _ h.symm).elim
    | omega

private theorem compare_masks {k t u : ℕ} (hk : 0 < k) (ht : 0 < t) (ht' : t < 2 * k)
    (h : ∀ j < k, (j < t ∧ t ≤ k + j) ↔ (j < u ∧ u ≤ k + j)) : t = u := by
  by_cases htk : t ≤ k
  · obtain ⟨hu, huk⟩ := (h 0 hk).mp ⟨ht, by omega⟩
    by_contra! hn
    rcases lt_or_gt_of_ne hn with htu | hut
    · have hh := (h t (by omega)).mpr ⟨htu, by omega⟩; omega
    · have hh := (h u (by omega)).mp ⟨hut, by omega⟩; omega
  · let j := t - k
    have hpos : j < k := by dsimp [j]; omega
    have hu := (h j hpos).mp (by dsimp [j]; omega)
    have h0 := h 0 hk
    by_cases huk : u ≤ k
    · dsimp only [j] at hu; omega
    · by_contra! hn
      rcases lt_or_gt_of_ne hn with htu | hut
      · dsimp only [j] at hu; omega
      · have hh := (h (u - k) (by omega)).mpr (by omega); omega

private theorem change_slot {V : Type*} [DecidableEq V] {k : ℕ} (f g : Fin k → V)
    (hf : Function.Injective f) (hg : Function.Injective g) (j : Fin k)
    (same : ∀ i ≠ j, f i = g i) :
    ∃ C : Finset V, C.card = k - 1 ∧ f j ∉ C ∧ g j ∉ C ∧
      Finset.univ.image f = insert (f j) C ∧ Finset.univ.image g = insert (g j) C := by
  classical
  let D := (Finset.univ : Finset (Fin k)).erase j
  let C := D.image f
  have eq : D.image f = D.image g := Finset.image_congr fun i hi ↦ same i (Finset.mem_erase.mp hi).1
  have no (w : Fin k → V) (hw : Function.Injective w) : w j ∉ D.image w := by
    intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hi).1 (hw he)
  have all (w : Fin k → V) : Finset.univ.image w = insert (w j) (D.image w) := by
    rw [← Finset.image_insert,
      show insert j D = Finset.univ from Finset.insert_erase (Finset.mem_univ j)]
  change C = D.image g at eq
  refine ⟨C, ?_, no f hf, eq ▸ no g hg, all f, eq ▸ all g⟩
  dsimp only [C, D]
  rw [Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem (Finset.mem_univ j)]
  simp

/-- **Buffered states for an edge exchange.** Fix $k>0$ and index two lists of injectively
ordered $k$-sets by the same set of rows. In each list the underlying sets are distinct,
and no red set is a blue set. Assign a different private buffer label to every row position,
outside all old labels. There are $2k+1$ distinct states per row from the red set to the
blue set, with no state shared between rows. At each of the first $k$ transitions the red
letter at that position is exchanged for its buffer; at each of the last $k$ transitions
the buffer is exchanged for the blue letter there. The other $k-1$ letters form the same
context on both sides. Every proper intermediate state contains a buffer.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; buffered schedule)][glockKuhnLoOsthus2023]. -/
public theorem buffered_row_states {I V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (r b : I → Fin k ↪ V) (z : (I × Fin k) ↪ V) (hr : ∀ p i j, z p ≠ r i j)
    (hb : ∀ p i j, z p ≠ b i j) (hir : Function.Injective fun i ↦ Finset.univ.image (r i))
    (hib : Function.Injective fun i ↦ Finset.univ.image (b i))
    (hd : ∀ i j, Finset.univ.image (r i) ≠ Finset.univ.image (b j)) :
    ∃ C : I → ℕ → Finset V, (∀ i, C i 0 = Finset.univ.image (r i)) ∧
      (∀ i, C i (2 * k) = Finset.univ.image (b i)) ∧
      (∀ i j t u, t ≤ 2 * k → u ≤ 2 * k → C i t = C j u → i = j ∧ t = u) ∧
      (∀ i t, 0 < t → t < 2 * k → ∃ j, z (i, j) ∈ C i t) ∧
      (∀ i t v, v ∈ C i t → ∃ j, v = r i j ∨ v = z (i, j) ∨ v = b i j) ∧
      ∀ i (j : Fin k), ∃ P Q : Finset V, P.card = k - 1 ∧ Q.card = k - 1 ∧
        r i j ∉ P ∧ z (i, j) ∉ P ∧ z (i, j) ∉ Q ∧ b i j ∉ Q ∧
        C i j.val = insert (r i j) P ∧ C i (j.val + 1) = insert (z (i, j)) P ∧
        C i (k + j.val) = insert (z (i, j)) Q ∧ C i (k + j.val + 1) = insert (b i j) Q := by
  classical
  let C (e : I) (t : ℕ) := Finset.univ.image (letter r b z e t)
  have h0 (e : I) : C e 0 = Finset.univ.image (r e) :=
    Finset.image_congr fun j _ ↦ by simp [letter]
  have hlast (e : I) : C e (2 * k) = Finset.univ.image (b e) := Finset.image_congr fun j _ ↦ by
    have hj := j.isLt; simp [letter, show ¬2 * k ≤ j.val by omega, show ¬2 * k ≤ k + j.val by omega]
  have mem (p : I × Fin k) (e : I) (t : ℕ) :
      z p ∈ C e t ↔ p.1 = e ∧ p.2.val < t ∧ t ≤ k + p.2.val := by
    constructor
    · intro h
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
      dsimp only [letter] at he
      split_ifs at he with h1 h2
      · exact False.elim (hr p e j he.symm)
      · obtain rfl := z.injective he
        exact ⟨rfl, Nat.lt_of_not_ge h1, h2⟩
      · exact False.elim (hb p e j he.symm)
    · rintro ⟨h1, h2, h3⟩
      refine Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, ?_⟩
      simp only [letter, not_le.mpr h2, h3, ↓reduceIte]
      exact congrArg z (Prod.ext h1.symm rfl)
  have witness (e : I) (t : ℕ) (ht : 0 < t) (ht' : t < 2 * k) : ∃ j, z (e, j) ∈ C e t := by
    by_cases h : t ≤ k
    · exact ⟨⟨0, hk⟩, (mem _ _ _).mpr ⟨rfl, ht, by omega⟩⟩
    · exact ⟨⟨t - k, by omega⟩, (mem _ _ _).mpr
        ⟨rfl, by change t - k < t; omega, by change t ≤ k + (t - k); omega⟩⟩
  have interior {e e' : I} {t u : ℕ} (ht : 0 < t) (ht' : t < 2 * k) (he : C e t = C e' u) :
      e = e' ∧ t = u := by
    obtain ⟨j, hj⟩ := witness e t ht ht'
    have hrow : e = e' := ((mem _ _ _).mp (he ▸ hj)).1
    refine ⟨hrow, compare_masks hk ht ht' ?_⟩
    intro i hi
    have h₁ := mem (e, ⟨i, hi⟩) e t
    have h₂ := mem (e, ⟨i, hi⟩) e' u
    rw [he] at h₁
    simpa [hrow] using h₁.symm.trans h₂
  refine ⟨C, h0, hlast, ?_, witness, ?_, ?_⟩
  · intro i j t u ht hu he
    by_cases hm : 0 < t ∧ t < 2 * k
    · exact interior hm.1 hm.2 he
    by_cases hm' : 0 < u ∧ u < 2 * k
    · obtain ⟨h, h'⟩ := interior hm'.1 hm'.2 he.symm
      exact ⟨h.symm, h'.symm⟩
    rcases (show t = 0 ∨ t = 2 * k by omega) with rfl | rfl <;>
      rcases (show u = 0 ∨ u = 2 * k by omega) with rfl | rfl
    · exact ⟨hir (by simpa only [h0] using he), rfl⟩
    · exact False.elim (hd i j (by simpa only [h0, hlast] using he))
    · exact False.elim (hd j i (by simpa only [h0, hlast] using he.symm))
    · exact ⟨hib (by simpa only [hlast] using he), rfl⟩
  · intro i t v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨j, by dsimp only [letter]; split_ifs <;> simp⟩
  · intro e j
    have inj := letter_inj r b z hr hb e
    have same (i : Fin k) (hi : i ≠ j) : i.val ≠ j.val := fun h ↦ hi (Fin.ext h)
    obtain ⟨P, hp, p1, p2, p3, p4⟩ := change_slot _ _ (inj j.val) (inj (j.val + 1)) j
      (fun i hi ↦ by
        have hh := same i hi
        have hj := j.isLt
        dsimp only [letter]; split_ifs <;> first | rfl | omega)
    obtain ⟨Q, hq, q1, q2, q3, q4⟩ := change_slot _ _ (inj (k + j.val)) (inj (k + j.val + 1)) j
      (fun i hi ↦ by
        have hh := same i hi
        have hb := i.isLt
        dsimp only [letter]; split_ifs <;> first | rfl | omega)
    have h₁ : letter r b z e j.val j = r e j := by simp [letter]
    have h₂ : letter r b z e (j.val + 1) j = z (e, j) := by
      simp [letter, show j.val + 1 ≤ k + j.val by omega]
    have h₃ : letter r b z e (k + j.val) j = z (e, j) := by
      simp [letter, show ¬k + j.val ≤ j.val by omega]
    have h₄ : letter r b z e (k + j.val + 1) j = b e j := by
      simp [letter, show ¬k + j.val + 1 ≤ j.val by omega]
    rw [h₁] at p1 p3
    rw [h₂] at p2 p4
    rw [h₃] at q1 q3
    rw [h₄] at q2 q4
    exact ⟨P, Q, hp, hq, p1, p2, q1, q2, p3, p4, q3, q4⟩

end MathlibExt.Combinatorics.UniversalCycles
