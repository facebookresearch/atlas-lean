/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A lower bound for four-vertex five-colour edge colourings

A nonrainbow triangle uses three edges that no other nonrainbow triangle can use. Counting its
three possible directed-edge positions bounds the number of repeated colours around the vertices.
-/

@[expose] public section

namespace FourFiveColouring

namespace FourFiveLower

open Finset

private abbrev Good {n k : ℕ} (c : Fin n → Fin n → Fin k) :=
  ∀ v : Fin 4 ↪ Fin n,
    5 ≤ ((univ : Finset (Fin 4)).offDiag.image fun q => c (v q.1) (v q.2)).card

private theorem card_four_ge {n k : ℕ} {c : Fin n → Fin n → Fin k}
    (hs : ∀ x y, c x y = c y x) (hg : Good c) {x y z w : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (S : Finset (Fin k)) (h1 : c x y ∈ S) (h2 : c x z ∈ S) (h3 : c x w ∈ S)
    (h4 : c y z ∈ S) (h5 : c y w ∈ S) (h6 : c z w ∈ S) : 5 ≤ S.card := by
  let D : Finset (Fin n) := {x, y, z, w}
  have hD : Fintype.card D = 4 := by
    rw [Fintype.card_coe]
    simp [D, hxy, hxz, hxw, hyz, hyw, hzw]
  let v := (Fintype.equivFinOfCardEq hD).symm
  let u := v.toEmbedding.trans (Function.Embedding.subtype (· ∈ D))
  have hu (i) : u i ∈ D := (v i).2
  apply (hg u).trans (card_le_card ?_)
  intro a ha
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp ha
  have hn : u i ≠ u j := fun h => (mem_offDiag.mp hij).2.2 (u.injective h)
  have hi := hu i
  have hj := hu j
  simp only [D, mem_insert, mem_singleton] at hi hj
  change c (u i) (u j) ∈ S
  grind only

private theorem four_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a,b,c,d} : Finset α).card ≤ 4 := by
  have h₁ := card_insert_le a ({b,c,d} : Finset α)
  have h₂ := card_insert_le b ({c,d} : Finset α)
  have h₃ := card_insert_le c ({d} : Finset α)
  rw [card_singleton] at h₃
  omega

private def Repeats {α : Type*} (a b c : α) : Prop := a = b ∨ a = c ∨ b = c

private theorem cover_two {α : Type*} {a b c : α} (h : Repeats a b c) :
    ∃ t, (b = a ∨ b = t) ∧ (c = a ∨ c = t) := by
  rcases h with h | h | h
  · exact ⟨c, Or.inl h.symm, Or.inr rfl⟩
  · exact ⟨b, Or.inr rfl, Or.inl h.symm⟩
  · exact ⟨c, Or.inr h, Or.inr rfl⟩

private theorem third_unique {n k : ℕ} {c : Fin n → Fin n → Fin k}
    (hs : ∀ x y, c x y = c y x) (hg : Good c) {x y z w : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hz : Repeats (c x y) (c x z) (c y z)) (hw : Repeats (c x y) (c x w) (c y w)) :
    z = w := by
  by_contra hzw
  obtain ⟨p, hp₁, hp₂⟩ := cover_two hz
  obtain ⟨q, hq₁, hq₂⟩ := cover_two hw
  have h := card_four_ge hs hg hxy hxz hxw hyz hyw hzw {c x y, p, q, c z w}
    (by simp) (by simp only [mem_insert, mem_singleton]; grind only)
    (by simp only [mem_insert, mem_singleton]; grind only)
    (by simp only [mem_insert, mem_singleton]; grind only)
    (by simp only [mem_insert, mem_singleton]; grind only) (by simp)
  exact (by omega : ¬5 ≤ 4) (h.trans (four_le ..))

private theorem not_mono {n k : ℕ} (hn : 4 ≤ n) {c : Fin n → Fin n → Fin k}
    (hs : ∀ x y, c x y = c y x) (hg : Good c) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁ : c x y = c x z) (h₂ : c x y = c y z) : False := by
  have ht : ({x,y,z} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    simpa [hxy, hxz, hyz] using (show 3 < n by omega)
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card ht
  simp only [mem_insert, mem_singleton, not_or] at hw
  have h := card_four_ge hs hg hxy hxz (Ne.symm hw.1) hyz (Ne.symm hw.2.1) (Ne.symm hw.2.2)
    {c x y, c x w, c y w, c z w} (by simp) (by simp [← h₁]) (by simp) (by simp [← h₂])
    (by simp) (by simp)
  exact (by omega : ¬5 ≤ 4) (h.trans (four_le ..))

private def wedge {n k : ℕ} (c : Fin n → Fin n → Fin k) (x y z : Fin n) : ℕ :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z then 1 else 0

private theorem slot_le {n k : ℕ} (hn : 4 ≤ n) {c : Fin n → Fin n → Fin k}
    (hs : ∀ x y, c x y = c y x) (hg : Good c) (x y z : Fin n) :
    wedge c x y z + wedge c y z x + wedge c z x y ≤
      if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (c x y = c x z ∨ c x y = c y z ∨ c x z = c y z)
      then 1 else 0 := by
  have h₁ := hs y x
  have h₂ := hs z x
  have h₃ := hs z y
  have hm := @not_mono n k hn c hs hg x y z
  unfold wedge
  grind only

private theorem edge_slots {n k : ℕ} (hn : 4 ≤ n) {c : Fin n → Fin n → Fin k}
    (hs : ∀ x y, c x y = c y x) (hg : Good c) (x y : Fin n) :
    (∑ z, (wedge c x y z + wedge c y z x + wedge c z x y)) ≤ if x ≠ y then 1 else 0 := by
  by_cases hxy : x = y
  · subst y
    simp [wedge]
  rw [ite_eq_left hxy]
  refine (sum_le_sum fun z _ => slot_le hn hs hg x y z).trans ?_
  rw [sum_boole]
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨_, _, hxz, hyz, hz⟩ := mem_filter.mp hz
  obtain ⟨_, _, hxw, hyw, hw⟩ := mem_filter.mp hw
  exact third_unique hs hg hxy hxz hxw hyz hyw hz hw

private theorem cyclic_sum {V : Type*} [Fintype V] (f : V → V → V → ℕ) :
    (∑ x, ∑ y, ∑ z, f y z x) = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem total_wedge_upper {n k : ℕ} (hn : 4 ≤ n) {c : Fin n → Fin n → Fin k}
    (hs : ∀ x y, c x y = c y x) (hg : Good c) :
    3 * (∑ x, ∑ y, ∑ z, wedge c x y z) ≤ n * (n - 1) := by
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    edge_slots hn hs hg x y
  simp only [sum_add_distrib] at h
  rw [cyclic_sum (wedge c), cyclic_sum (fun x y z => wedge c y z x), cyclic_sum (wedge c)] at h
  have degree (x : Fin n) : (∑ y : Fin n, if x ≠ y then 1 else 0) = n - 1 := by
    rw [sum_boole]
    have hset : (univ.filter (x ≠ ·)) = univ.erase x := by ext; simp [ne_comm]
    rw [hset, card_erase_of_mem (mem_univ _)]
    simp
  simp only [degree, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  omega

private theorem vertex_palette {n k : ℕ} (c : Fin n → Fin n → Fin k) (x : Fin n) :
    2 * (n - 1) ≤ 2 * k + ∑ y, ∑ z, wedge c x y z := by
  let S := (univ : Finset (Fin n)).erase x
  let G (i : Fin k) := S.filter fun y => c x y = i
  have hsize : ∑ i, (G i).card = n - 1 := by
    simpa [G, S, card_erase_of_mem] using sum_card_fiberwise_eq_card_filter S univ (c x)
  have hpoint (y : Fin n) : (∑ z, wedge c x y z) =
      if y ∈ S then (G (c x y)).card - 1 else 0 := by
    by_cases hxy : x = y
    · subst y
      simp [wedge, S]
    have hy : y ∈ S := mem_erase.mpr ⟨Ne.symm hxy, mem_univ _⟩
    have hy' : y ∈ G (c x y) := mem_filter.mpr ⟨hy, rfl⟩
    have hset : (univ.filter (fun z => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z)) =
        (G (c x y)).erase y := by
      ext z
      simp only [mem_filter, mem_univ, true_and, G, S, mem_erase]
      grind only
    simp only [wedge, sum_boole, hy, ite_true, hset, card_erase_of_mem hy', Nat.cast_id]
  have htotal : (∑ y, ∑ z, wedge c x y z) = ∑ i, (G i).card * ((G i).card - 1) := by
    simp_rw [hpoint]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter]
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := c x) (fun _ _ => mem_univ _) ]
    refine sum_congr rfl fun i _ => ?_
    change (∑ y ∈ G i, ((G (c x y)).card - 1)) = _
    calc
      _ = ∑ _y ∈ G i, ((G i).card - 1) := sum_congr rfl fun y hy => by
        rw [(mem_filter.mp hy).2]
      _ = _ := by simp
  have harith (d : ℕ) : 2 * d ≤ 2 + d * (d - 1) := by
    cases d with
    | zero => decide
    | succ d => cases d with
      | zero => decide
      | succ r => simp only [Nat.succ_sub_one]; nlinarith
  rw [← hsize, mul_sum, htotal]
  have h := sum_le_sum (s := (univ : Finset (Fin k))) fun i _ => harith (G i).card
  simpa [sum_add_distrib, Nat.mul_comm 2 k] using h

/- A symmetric edge colouring of `K_n`, for `4 ≤ n`, in which every four vertices see at
least five colours requires at least `5(n - 1)/6` colours. -/
private theorem lower_of_colouring {n k : ℕ} (hn : 4 ≤ n) (c : Fin n → Fin n → Fin k)
    (hs : ∀ x y, c x y = c y x) (hg : ∀ v : Fin 4 ↪ Fin n,
      5 ≤ ((univ : Finset (Fin 4)).offDiag.image fun q => c (v q.1) (v q.2)).card) :
    5 * (n - 1) ≤ 6 * k := by
  have h₁ := total_wedge_upper hn hs hg
  have h₂ := sum_le_sum (s := (univ : Finset (Fin n))) fun x _ => vertex_palette c x
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, sum_add_distrib]
    at h₂
  have hmul : n * (5 * (n - 1)) ≤ n * (6 * k) := by nlinarith only [h₁, h₂]
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private theorem palette_exists (n : ℕ) :
    {k : ℕ | ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧ Good c}.Nonempty := by
  let label := Fintype.equivFin (Sym2 (Fin n))
  refine ⟨_, fun x y => label s(x, y), ?_, ?_⟩
  · exact fun x y => congrArg label (Sym2.eq_swap (a := x) (b := y))
  intro v
  let S := (univ : Finset (Fin 4)).offDiag.image (fun q => s(q.1, q.2))
  let f : Sym2 (Fin 4) → Fin (Fintype.card (Sym2 (Fin n))) := label ∘ Sym2.map v
  calc
    5 ≤ S.card := by decide
    _ = (S.image f).card := (S.card_image_of_injective (label.injective.comp
      (Sym2.map.injective v.injective))).symm
    _ = _ := by rw [show S = _ from rfl, image_image]; rfl

/-- **Lower bound on the least feasible palette.** For $n\geq4$, the minimum number $f(n)$ of
colours in a symmetric colouring giving five or more colours on every four-vertex set satisfies
$5(n-1)\leq6f(n)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§1, equation (2))][joosMubayi2024] for the application; the formulation here is derived. -/
theorem lower_minimum {n : ℕ} (hn : 4 ≤ n) :
    5 * (n - 1) ≤ 6 * sInf {k : ℕ | ∃ c : Fin n → Fin n → Fin k,
      (∀ x y, c x y = c y x) ∧ ∀ v : Fin 4 ↪ Fin n,
        5 ≤ ((univ : Finset (Fin 4)).offDiag.image fun q => c (v q.1) (v q.2)).card} := by
  obtain ⟨c, hs, hg⟩ := Nat.sInf_mem (palette_exists n)
  exact lower_of_colouring hn c hs hg

end FourFiveLower

end FourFiveColouring
