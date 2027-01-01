/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LinkPath

/-!
# Two exact partitions of a word with regularly spaced marked windows
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Union of disjoint path partitions.** If each member of a finite family of pairwise
edge-disjoint families is partitionable into tight $r$-uniform paths of $q$ edges, its union
has such a partition.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: decompositions)][glockKuhnLoOsthus2023]. -/
public theorem path_partition_union {V I : Type*} [DecidableEq V] {r q : ℕ} (S : Finset I)
    (H : I → Finset (Finset V)) (hd : (↑S : Set I).PairwiseDisjoint H)
    (h : ∀ i ∈ S, HasPathPartition r q (H i)) : HasPathPartition r q (S.biUnion H) := by
  classical
  have parts (i : ↥S) : ∃ C : Finset (Fin (r + q - 1) ↪ V),
      (↑C : Set (Fin (r + q - 1) ↪ V)).PairwiseDisjoint (pathCopy r q) ∧
        C.biUnion (pathCopy r q) = H i := h i i.property
  choose C hc he using parts
  have sub (i : ↥S) (f : Fin (r + q - 1) ↪ V) (hf : f ∈ C i) : pathCopy r q f ⊆ H i :=
    fun _ ha ↦ he i ▸ Finset.mem_biUnion.mpr ⟨f, hf, ha⟩
  refine ⟨Finset.univ.biUnion C, ?_, ?_⟩
  · intro a ha b hb hne
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
    by_cases hij : i = j
    · subst j; exact hc i hi hj hne
    · exact (hd i.property j.property (fun h ↦ hij (Subtype.ext h))).mono (sub i a hi) (sub j b hj)
  · ext s
    constructor
    · intro h
      obtain ⟨f, hf, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hf
      exact Finset.mem_biUnion.mpr ⟨i, i.property, sub i f hi h⟩
    · intro h
      obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp h
      let j : ↥S := ⟨i, hi⟩
      obtain ⟨f, hf, hh⟩ := Finset.mem_biUnion.mp ((he j).symm ▸ h)
      exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hf⟩, hh⟩

/-- **Joining two disjoint path partitions.** If disjoint edge families $A,B$ each have
an exact partition into tight paths with $q$ edges of rank $r$, then so does $A\cup B$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: decompositions)][glockKuhnLoOsthus2023]. -/
public theorem path_partition_pair {V : Type*} [DecidableEq V] {r q : ℕ} {A B : Finset (Finset V)}
    (hp : HasPathPartition r q A) (hq : HasPathPartition r q B) (d : Disjoint A B) :
    HasPathPartition r q (A ∪ B) := by
  let H (b : Bool) := if b then B else A
  have h := path_partition_union (Finset.univ : Finset Bool) H (by
    intro i _ j _ hne
    change Disjoint (H i) (H j)
    cases i <;> cases j <;> first | exact (hne rfl).elim | exact d | exact d.symm)
    (fun i _ ↦ by cases i <;> assumption)
  have he : Finset.univ.biUnion H = A ∪ B := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨i, hi⟩ ↦ by cases i <;> first | exact Or.inl hi | exact Or.inr hi,
      fun h ↦ h.elim (fun ha ↦ ⟨false, ha⟩) (fun hb ↦ ⟨true, hb⟩)⟩
  exact he ▸ h

private theorem run {V : Type*} [DecidableEq V] {r q s m : ℕ} (hq : 0 < q) (w : ℕ → V)
    (E : ℕ → Finset V) (hw : ∀ i, E i = Finset.univ.image fun j : Fin r ↦ w (i + j.val))
    (hi : ∀ t < m * q, Function.Injective fun j : Fin (r + q - 1) ↦ w (s + t + j.val))
    (he : ∀ i < m * q, ∀ j < m * q, E (s + i) = E (s + j) → i = j) :
    HasPathPartition r q ((Finset.range (m * q)).image fun i ↦ E (s + i)) := by
  classical
  let start := fun i ↦ s + i * q
  have bound {i x : ℕ} (ht : i < m) (hx : x < q) : i * q + x < m * q := by
    have hh := Nat.mul_le_mul_right q (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at hh; omega
  have partition := path_partition_intervals (r := r) (q := q) (Finset.range m) start w
    (fun i h ↦ hi _ (by simpa using bound (Finset.mem_range.mp h) hq)) E hw (by
      intro i hi j hj x hx y hy h
      have hn := he _ (bound (Finset.mem_range.mp hi) hx) _ (bound (Finset.mem_range.mp hj) hy)
        (by simpa [start, Nat.add_assoc] using h)
      have hdiv := congrArg (· / q) hn
      rw [Nat.mul_comm i q, Nat.mul_comm j q, Nat.mul_add_div hq, Nat.mul_add_div hq,
        Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.add_zero, Nat.add_zero] at hdiv
      exact hdiv)
  convert partition using 1
  ext e
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    have hm := (Nat.div_lt_iff_lt_mul hq).mpr (Finset.mem_range.mp ht)
    refine Finset.mem_biUnion.mpr ⟨t / q, Finset.mem_range.mpr hm, Finset.mem_image.mpr
      ⟨t % q, Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩⟩
    exact congrArg E (by dsimp [start]; rw [Nat.add_assoc, Nat.mul_comm (t / q), Nat.div_add_mod])
  · intro h
    obtain ⟨i, hi, hs'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs'
    exact Finset.mem_image.mpr ⟨i * q + x, Finset.mem_range.mpr (bound (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hx)), congrArg E (Nat.add_assoc ..).symm⟩

/-- **Chopping around marked windows.** Fix $q>0$ and a positive block width $d=4q + 1$.
Let $m$ be divisible by $q$. Take the first $md$ length-$r$ windows of a word, marking the
first window in each of the $m$ blocks of $d$ starts. Suppose the window sets are distinct and every
segment of $r + q - 1$ letters beginning at any of them is injective. The full family and the
family of all unmarked windows both have exact partitions into tight $r$-paths of $q$ edges.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight walks; marked-window
path partitions)][glockJoosKuhnOsthus2020]. -/
public theorem marked_window_partitions {V : Type*} [DecidableEq V] (r q m : ℕ)
    (hq : 0 < q) (hm : q ∣ m)
    (w : ℕ → V) (E : ℕ → Finset V) (hw : ∀ i, E i = Finset.univ.image fun j : Fin r ↦ w (i + j.val))
    (d : ℕ) (hd : d = 4 * q + 1)
    (hi : ∀ t < m * d, Function.Injective fun j : Fin (r + q - 1) ↦ w (t + j.val))
    (he : ∀ i < m * d, ∀ j < m * d, E i = E j → i = j) :
    HasPathPartition r q ((Finset.range (m * d)).image E) ∧
      HasPathPartition r q (((Finset.range (m * d)).filter (fun s ↦ s % d ≠ 0)).image E) := by
  classical
  constructor
  · obtain ⟨z, hz⟩ := hm
    have mul : z * d * q = m * d := by rw [hz]; ac_rfl
    simpa only [Nat.zero_add, mul] using run (s := 0) (m := z * d) hq w E hw
      (fun t ht ↦ by simpa only [Nat.zero_add] using hi t (mul ▸ ht))
      (fun i h j h' ↦ by simpa only [Nat.zero_add] using he i (mul ▸ h) j (mul ▸ h'))
  · let H (i : ℕ) := (Finset.range (4 * q)).image fun t ↦ E (i * d + 1 + t)
    have bound (i : ℕ) (h : i < m) (x : ℕ) (hx : x < 4 * q) : i * d + 1 + x < m * d := by
      have hh := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hh; omega
    have div (i x : ℕ) (hx : x < 4 * q) : (i * d + 1 + x) / d = i := by
      apply Nat.div_eq_of_lt_le (by omega)
      rw [Nat.succ_mul]; omega
    have hH (i : ℕ) (hm : i ∈ Finset.range m) : HasPathPartition r q (H i) :=
      run (m := 4) hq w E hw (fun t ht ↦ hi _ (bound _ (Finset.mem_range.mp hm) _ ht))
        (fun a ha b hb eq ↦ by have hh := he _ (bound _ (Finset.mem_range.mp hm) _ ha) _
                                 (bound _ (Finset.mem_range.mp hm) _ hb) eq; omega)
    have dj : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint H := by
      intro i hi j hj hne
      apply Finset.disjoint_left.mpr
      intro e he₁ he₂
      obtain ⟨a, ha, eq₁⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, hb, eq₂⟩ := Finset.mem_image.mp he₂
      have hh := he _ (bound _ (Finset.mem_range.mp hi) _ (Finset.mem_range.mp ha)) _
        (bound _ (Finset.mem_range.mp hj) _ (Finset.mem_range.mp hb)) (eq₁.trans eq₂.symm)
      exact hne ((div i a (Finset.mem_range.mp ha)).symm.trans
        ((congrArg (· / d) hh).trans (div j b (Finset.mem_range.mp hb))))
    have rem (i x : ℕ) (hx : x < 4 * q) : (i * d + 1 + x) % d = 1 + x := by
      rw [Nat.add_assoc, Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have cover : (Finset.range m).biUnion H =
        ((Finset.range (m * d)).filter (fun s ↦ s % d ≠ 0)).image E := by
      ext e
      constructor
      · intro h
        obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp h
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (bound _ (Finset.mem_range.mp hi) _ (Finset.mem_range.mp hx)), by
          rw [rem _ _ (Finset.mem_range.mp hx)]; omega⟩, rfl⟩
      · intro h
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hs, hpos⟩ := Finset.mem_filter.mp hs
        have h' := Finset.mem_range.mp hs
        have hd' : 0 < d := by omega
        have hrem := Nat.mod_lt s hd'
        have hdiv := Nat.div_add_mod s d
        rw [Nat.mul_comm d] at hdiv
        exact Finset.mem_biUnion.mpr ⟨s / d,
          Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd').mpr h'),
          Finset.mem_image.mpr ⟨s % d - 1, Finset.mem_range.mpr (by omega), congrArg E (by omega)⟩⟩
    exact cover ▸ path_partition_union (Finset.range m) H dj hH

end MathlibExt.Combinatorics.UniversalCycles
