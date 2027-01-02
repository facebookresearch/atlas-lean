/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# An explicit tight-cycle decomposition of a transversal grid

Take one copy of the group of order two times the cyclic group of order equal to the
uniformity in each class. A cycle visits every class twice, first at a base label and
then at its diagonal translate. A checksum distinguishes all the windows. Translations by
the kernel of the checksum therefore partition the entire grid.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

open scoped Fin.NatCast

private abbrev Label (k : ℕ) := Fin 2 × Fin k

private def initialSegment {k : ℕ} [NeZero k] (t j : Fin k) : Label k :=
  if j < t then (1, 1) else 0

private def shift {k : ℕ} [NeZero k] (s : Fin (2 * k)) : Fin k → Label k :=
  let t := Fin.ofNat k s.val
  if s.val < k then initialSegment t else fun j ↦ (1, 1) - initialSegment t j

private def chk {k : ℕ} [NeZero k] (x : Fin k → Label k) : Label k :=
  ((x ⟨k - 1, by have hk := Nat.pos_of_ne_zero (NeZero.ne k); omega⟩).1, ∑ j, (x j).2)

private theorem chk_add {k : ℕ} [NeZero k] (x y : Fin k → Label k) :
    chk (x + y) = chk x + chk y := by simp [chk, Finset.sum_add_distrib]

private theorem chk_sub {k : ℕ} [NeZero k] (x y : Fin k → Label k) :
    chk (x - y) = chk x - chk y := by simp [chk, Finset.sum_sub_distrib]

private theorem chk_pre {k : ℕ} [NeZero k] (t : Fin k) : chk (initialSegment t) = (0, t) := by
  let z : Fin k := ⟨k - 1, by have hk := Nat.pos_of_ne_zero (NeZero.ne k); omega⟩
  have hlast : ¬z < t := by change ¬k - 1 < t.val; have ht := t.isLt; omega
  apply Prod.ext
  · change (initialSegment t z).1 = 0
    simp [initialSegment, hlast]
  · change (∑ j : Fin k, (initialSegment t j).2) = t
    have hterm (j : Fin k) : (initialSegment t j).2 = if j < t then 1 else 0 := by
      by_cases h : j < t <;> simp [initialSegment, h]
    simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_zero, add_zero]
    have hI : (Finset.univ.filter fun j : Fin k ↦ j < t) = Finset.Iio t := by ext; simp
    rw [hI, Fin.card_Iio, nsmul_one]
    exact Fin.ext (Nat.mod_eq_of_lt t.isLt)

private theorem chk_shift {k : ℕ} [NeZero k] (s : Fin (2 * k)) :
    chk (shift s) = if s.val < k then (0, Fin.ofNat k s.val) else (1, -Fin.ofNat k s.val) := by
  by_cases h : s.val < k
  · simpa only [shift, h, ↓reduceIte] using chk_pre (Fin.ofNat k s.val)
  · simp only [shift, h, ↓reduceIte]
    change chk ((fun _ ↦ ((1, 1) : Label k)) - initialSegment (Fin.ofNat k s.val)) = _
    rw [chk_sub, chk_pre]
    simp [chk]

private theorem phase_bij {k : ℕ} [NeZero k] : Function.Bijective (fun s : Fin (2 * k) ↦
    chk (shift s)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [Label]⟩
  intro i j h
  simp only [chk_shift] at h
  have hi := i.isLt
  have hj := j.isLt
  have rem (u : Fin (2 * k)) (hu : ¬u.val < k) : u.val % k = u.val - k := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have hh := u.isLt; omega)]
  split_ifs at h with a b b
  · apply Fin.ext
    simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] using
      (congrArg (fun p : Label k ↦ p.2.val) h)
  · exact False.elim (by simpa using congrArg Prod.fst h)
  · exact False.elim (by simpa using congrArg Prod.fst h)
  · have heq : Fin.ofNat k i.val = Fin.ofNat k j.val := neg_inj.mp (congrArg Prod.snd h)
    have he := congrArg Fin.val heq
    simp only [Fin.val_ofNat, rem i a, rem j b] at he
    exact Fin.ext (by omega)

private def baseSet (k : ℕ) [NeZero k] : Finset (Fin k → Label k) :=
  Finset.univ.filter fun x ↦ chk x = 0

private theorem grid_bij (k : ℕ) [NeZero k] : Function.Bijective
    (fun bs : ↥(baseSet k) × Fin (2 * k) ↦ bs.1.val + shift bs.2) := by
  constructor
  · rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨b, hb⟩, j⟩ h
    have hh := congrArg chk h
    change chk (a + shift i) = chk (b + shift j) at hh
    rw [chk_add, chk_add, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2] at hh
    have hij : i = j := phase_bij.1 (by simpa using hh)
    subst j
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  · intro x
    obtain ⟨s, hs⟩ := phase_bij.2 (chk x)
    let b := x - shift s
    have hb : b ∈ baseSet k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [b, chk_sub, hs]⟩
    exact ⟨(⟨b, hb⟩, s), sub_add_cancel _ _⟩

private theorem wrap {x m : ℕ} (hx : x < 2 * m) :
    x % m = if x < m then x else x - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem carry {s j k : ℕ} (hs : s < 2 * k) (hj : j < k) :
    ((s + j) % (2 * k) < k) ↔
      if s < k then s % k ≤ ((s + j) % (2 * k)) % k else ((s + j) % (2 * k)) % k < s % k := by
  rw [wrap (Nat.mod_lt _ (by omega : 0 < 2 * k)), wrap hs,
    wrap (by omega : s + j < 2 * (2 * k))]
  split_ifs <;> omega

private def vertex {k : ℕ} [NeZero k] (b : Fin k → Label k) (i : Fin (2 * k)) : Fin k × Label k :=
  let t := Fin.ofNat k i.val
  (t, b t + if i.val < k then 0 else (1, 1))

private theorem vertex_inj {k : ℕ} [NeZero k] (b : Fin k → Label k) :
    Function.Injective (vertex b) := by
  intro i j h
  have hc : Fin.ofNat k i.val = Fin.ofNat k j.val := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  dsimp only [vertex] at hv
  rw [hc] at hv
  have hbit := add_left_cancel hv
  have hrow := congrArg Fin.val hc
  simp only [Fin.val_ofNat, wrap i.isLt, wrap j.isLt] at hrow
  apply Fin.ext
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · simpa [hi, hj] using hrow
  · have heq : (0 : Fin 2) = 1 := by simpa [hi, hj] using congrArg Prod.fst hbit
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) heq)
  · have heq : (1 : Fin 2) = 0 := by simpa [hi, hj] using congrArg Prod.fst hbit
    exact False.elim ((by decide : (1 : Fin 2) ≠ 0) heq)
  · simp only [hi, hj, ↓reduceIte] at hrow
    omega

private theorem entry {k : ℕ} [NeZero k] (b : Fin k → Label k) (s : Fin (2 * k)) (j : Fin k) :
    let i : Fin (2 * k) := ⟨(s.val + j.val) % (2 * k), Nat.mod_lt _ (by have h := s.isLt; omega)⟩
    let t := Fin.ofNat k s.val + j
    vertex b i = (t, (b + shift s) t) := by
  dsimp only
  let u := (s.val + j.val) % (2 * k)
  let t := Fin.ofNat k s.val + j
  have col : Fin.ofNat k u = t := by
    apply Fin.ext
    dsimp only [t, u]
    rw [Fin.val_ofNat, Nat.mod_mod_of_dvd _ (dvd_mul_left _ _), Fin.val_add, Fin.val_ofNat,
      Nat.mod_add_mod]
  change (Fin.ofNat k u, b (Fin.ofNat k u) + (if u < k then 0 else (1, 1))) =
    (t, b t + shift s t)
  rw [col]
  apply congrArg (fun d : Label k ↦ (t, b t + d))
  have ht : t.val = u % k := (congrArg Fin.val col).symm
  have hcarry := carry s.isLt j.isLt
  change (u < k) ↔ if s.val < k then s.val % k ≤ u % k else u % k < s.val % k at hcarry
  have less : t < Fin.ofNat k s.val ↔ u % k < s.val % k := by
    change t.val < s.val % k ↔ _
    rw [ht]
  by_cases hs : s.val < k <;> simp only [hs, ↓reduceIte] at hcarry
  · by_cases hl : t < Fin.ofNat k s.val
    · have hn : ¬u < k := fun h ↦ (Nat.not_le_of_gt (less.mp hl)) (hcarry.mp h)
      simp only [shift, hs, initialSegment, hl, hn, ↓reduceIte]
    · have hu := hcarry.mpr (Nat.le_of_not_gt (fun h ↦ hl (less.mpr h)))
      simp only [shift, hs, initialSegment, hl, hu, ↓reduceIte]
  · by_cases hl : t < Fin.ofNat k s.val
    · have hu := hcarry.mpr (less.mp hl)
      simp only [shift, hs, initialSegment, hl, hu, ↓reduceIte, sub_self]
    · have hn : ¬u < k := fun h ↦ hl (less.mpr (hcarry.mp h))
      simp only [shift, hs, initialSegment, hl, hn, ↓reduceIte, sub_zero]

/-- **Transversal grid decomposition into tight cycles.** For $k>0$, give each of $k$
classes a copy of $\mathbb Z/2\mathbb Z\times\mathbb Z/k\mathbb Z$ as labels. There is a
finite family of injectively labeled cycles of length $2k$ such that their length-$k$
windows enumerate the transversals exactly once. More precisely there is a bijection from
pairs consisting of a family index and a starting position to the functions choosing a
label in each class, and the window is the graph of the corresponding function.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight-cycle
decompositions; explicit multipartite tile)][glockJoosKuhnOsthus2020]. -/
public theorem transversal_grid_decomposition (k : ℕ) [NeZero k] :
    ∃ (B : Finset (Fin k → Fin 2 × Fin k))
      (w : ↥B → (Fin (2 * k) ↪ (Fin k × (Fin 2 × Fin k))))
      (E : (↥B × Fin (2 * k)) ≃ (Fin k → Fin 2 × Fin k)),
      ∀ b s, (Finset.univ.image fun j : Fin k ↦ w b
        ⟨(s.val + j.val) % (2 * k), Nat.mod_lt _ (by have h := s.isLt; omega)⟩) =
          Finset.univ.image (fun j : Fin k ↦ (j, E (b, s) j)) := by
  let E := Equiv.ofBijective _ (grid_bij k)
  refine ⟨baseSet k, fun b ↦ ⟨vertex b.val, vertex_inj b.val⟩, E, ?_⟩
  intro b s
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.ofNat k s.val + j, (entry b.val s j).symm⟩
  · rintro ⟨t, rfl⟩
    let j := t - Fin.ofNat k s.val
    have heq : Fin.ofNat k s.val + j = t := by rw [add_comm]; exact sub_add_cancel _ _
    refine ⟨j, ?_⟩
    change vertex b.val ⟨(s.val + j.val) % (2 * k), _⟩ = (t, (b.val + shift s) t)
    simpa only [heq] using entry b.val s j

end MathlibExt.Combinatorics.UniversalCycles
