/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.SafeCenters
import MathlibExt.Combinatorics.UniversalCycles.ReserveCover
import MathlibExt.Combinatorics.UniversalCycles.LinkCapacity
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lifting unpaired rows with a bound only on repetitions of whole opposite faces
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem occurrences {J : Type*} [Fintype J] {n r D : ℕ} (F : J → Finset (Fin n))
    (size : ∀ j, (F j).card = r) (mult : ∀ e, e.card = r → (Finset.univ.filter (F · = e)).card ≤ D)
    (s : Finset (Fin n)) (hs : s.card ≤ r) :
    (Finset.univ.filter fun j ↦ s ⊆ F j).card ≤ n ^ (r - s.card) * D := by
  classical
  let T := (Finset.univ.powersetCard r).filter (s ⊆ ·)
  let fiber (e : Finset (Fin n)) := Finset.univ.filter (F · = e)
  have sub : (Finset.univ.filter fun j ↦ s ⊆ F j) ⊆ T.biUnion fiber := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨F j, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, size j⟩, (Finset.mem_filter.mp hj).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hc : T.card = (n - s.card).choose (r - s.card) := by
    simpa [T] using Finset.card_filter_powersetCard_subset s Finset.univ r (Finset.subset_univ _) hs
  have ht : T.card ≤ n ^ (r - s.card) := hc ▸ (Nat.choose_le_pow ..).trans
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have cnt (e : Finset (Fin n)) (he : e ∈ T) : (fiber e).card ≤ D :=
    mult e (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum cnt).trans (by simpa using Nat.mul_le_mul_right D ht)))

/-- **Protected lifting from whole-face multiplicity alone.** Fix $r,a,t>0$. For some
$d>0,N$, on an alphabet of size $n\ge N$ consider any family of simple $r$-uniform link
paths of $r+1$ edges on $V$, at prescribed exterior vertices. Their enlarged exterior fans
must be pairwise edge-disjoint. Suppose each $r$-set occurs in the half-interchanged paths
of at most $\lfloor n/d\rfloor$ rows. For each row at least $\lfloor n/a\rfloor$ centers
in $V\setminus W$, off the word, extend all of its opposite faces into an inner reserve
$G$. Then one can choose an opposite center from $V\setminus W$ for every row and form
pairwise edge-disjoint tight double cycles with exactly the prescribed exterior and inner
fans. Every inner edge belongs to $G$ and the union of the inner fans has maximum
$r$-degree at most $\lfloor n/t\rfloor$. Neither a paired path partition nor any independent
lower-order incidence hypothesis is required.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; quantitative
lifting criterion)][glockJoosKuhnOsthus2020]. -/
public theorem lift_unpaired_by_multiplicity (r a t : ℕ) (hr : 0 < r) (ha : 0 < a) (ht : 0 < t) :
    ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (I : Type) [Fintype I] (V W : Finset (Fin n))
      (G : Finset (Finset (Fin n))) (p b : I → (Fin (r + (r + 1) - 1) ↪ Fin n)) (x : I → Fin n),
      (∀ e ∈ G, e ⊆ V) → (∀ i j, p i j ∈ V) → (∀ i, x i ∉ V) →
      (∀ i j, b i j = p i ⟨if j.val < r then j.val + r else j.val - r, by
        have h := j.isLt; split_ifs <;> omega⟩) →
      let O := fun i ↦ pathCopy r (r + 1) (b i)
      let A := fun i ↦ (pathCopy r (r + 1) (p i)).image (insert (x i))
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (∀ e : Finset (Fin n), e.card = r → (Finset.univ.filter fun i ↦ e ∈ O i).card ≤ n / d) →
      (∀ i, n / a ≤ ((V \ W).filter fun z ↦ z ∉ Finset.univ.image (p i) ∧
        ∀ s ∈ O i, insert z s ∈ G).card) →
      ∃ (y : I → Fin n) (f : I → (Fin (2 * (r + 1)) ↪ Fin n)),
        let inner := fun i ↦ (O i).image (insert (y i))
        let E := Finset.univ.biUnion inner
        (∀ i, y i ∈ V \ W) ∧ (∀ i, cycleCopy (f i) = A i ∪ inner i) ∧
          (∀ i j, i ≠ j → Disjoint (cycleCopy (f i)) (cycleCopy (f j))) ∧ E ⊆ G ∧
          HasCyclePartition (r + 1) (Finset.univ.biUnion A ∪ E) ∧
          ∀ s : Finset (Fin n), s.card = r → (E.filter (s ⊆ ·)).card ≤ n / t := by
  classical
  obtain ⟨d, N, hd, choice⟩ := sparse_extension_budgets (r + 1) a t (by omega) ha ht
  refine ⟨d, N, hd, ?_⟩
  intro n hn I inst V W G p b x hG hp hx swap O A dj multiplicity room
  obtain ⟨B, q, hn', hB, hq, limit, cost, scale⟩ := choice n hn
  simp only [Nat.add_sub_cancel] at cost scale
  let F (u : I × Fin (r + 1)) := Finset.univ.image fun j : Fin r ↦ b u.1 ⟨u.2.val + j.val, by
    have h := u.2.isLt; have h' := j.isLt; omega⟩
  have size (u : I × Fin (r + 1)) : (F u).card = r := by
    dsimp only [F]
    rw [Finset.card_image_of_injective _ (fun j l eq ↦ Fin.ext (by
      have h := congrArg Fin.val ((b u.1).injective eq); dsimp at h; omega))]; simp
  have fi (i : I) : Function.Injective fun j ↦ F (i, j) := by
    have hc := card_path_copy hr (b i)
    change (Finset.univ.image fun j ↦ F (i, j)).card = r + 1 at hc
    have h := Finset.card_image_iff.mp (hc.trans (by simp))
    exact fun u v eq ↦ h (Finset.mem_univ _) (Finset.mem_univ _) eq
  have mult (e : Finset (Fin n)) (he : e.card = r) :
      (Finset.univ.filter (F · = e)).card ≤ n / d := by
    apply le_trans _ (multiplicity e he)
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2 ▸
        Finset.mem_image_of_mem _ (Finset.mem_univ u.2)⟩
    · rintro ⟨i, u⟩ hu ⟨j, v⟩ hv eq
      change i = j at eq
      subst j
      exact Prod.ext rfl (fi i ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
  obtain ⟨y, f, hy, eq, dis, into, packed, bound⟩ := simultaneous_lifts_with_centers hr hn' hB hq V
    (V \ W) Finset.sdiff_subset G hG p b x hp hx swap dj
    (fun i ↦ (lt_of_le_of_lt (Nat.le_add_left _ _) cost).trans_le (room i)) (fun s hs ↦ by
      apply (occurrences F size mult s hs).trans
      exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * (r + 1))).trans (scale s.card hs))
  refine ⟨y, f, hy, eq, dis, into, packed, fun s hs ↦ ?_⟩
  apply le_trans _ limit
  simpa only [hs, Nat.sub_self, pow_zero, mul_one] using bound s hs.le

end MathlibExt.Combinatorics.UniversalCycles
