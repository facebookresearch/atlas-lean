/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberTreesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.PolyComponents
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to ACHROMATIC NUMBER OF TREES
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
  (AchromaticNumberInstance AchromaticNumberFeasible)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Finset

-- Bin capacities and the loads (numbers of pendant edges) on each row.
private def target (B : ℕ) := B + 4 * (B + 1)
private def scaled (p B : ℕ) := (p + 1) * target B
private def filler (m p B : ℕ) := m + 1 + (scaled p B + p + 1)
private def half (m p B : ℕ) := (m + 1) * filler m p B
private def width (m p B : ℕ) := 2 * half m p B + 1
private def marker (m p B : ℕ) := width m p B - (m * (m + 1) + scaled p B)
private def weight (p B a : ℕ) := (p + 1) * (a + (B + 1))

private theorem marker_add (m p B : ℕ) :
    marker m p B + (m * (m + 1) + scaled p B) = width m p B ∧
      m + 1 ≤ marker m p B := by
  have hl : m * (m + 1) + scaled p B + (m + 1) ≤ width m p B := by
    unfold width half filler
    nlinarith [Nat.zero_le (m * scaled p B), Nat.zero_le (m * p)]
  unfold marker
  omega

private abbrev Col (m p B : ℕ) := Fin p ⊕ Fin (width m p B)

-- The top row carries the bin markers. Each further row has one distinguished slot.
private def load (p B : ℕ) (a : List ℕ) : Option (Fin a.length) → Col a.length p B → ℕ
  | none, .inl j => marker a.length p B + j.val
  | some i, .inl j => a.length + 1 + if j.val = 0 then weight p B (a.get i) else 0
  | _, .inr _ => filler a.length p B

private theorem load_lower (p B : ℕ) (a : List ℕ) (i : Option (Fin a.length))
    (c : Col a.length p B) : a.length + 1 ≤ load p B a i c := by
  cases i <;> cases c <;> simp only [load, filler]
  all_goals have := (marker_add a.length p B).2; omega

-- The permutation for a row gives the slot occupied by each non-hub colour.
private def Fits {R C : Type} [Fintype R] [Fintype C] (d : R → C → ℕ) (z : R) : Prop :=
  ∃ s : R → Equiv.Perm C, s z = Equiv.refl C ∧ ∀ c, (∑ i, d i (s i c)) < Fintype.card C

-- Out-neighbours are the colours used on leaves attached to each colour class.
private def Realized {R C : Type} [Fintype R] (d : R → C → ℕ) : Prop :=
  ∃ (s : R → Equiv.Perm C) (w : C → Finset C),
    (∀ c, (w c).card = ∑ i, d i (s i c)) ∧ (∀ c, c ∉ w c) ∧
    ∀ c b, c ≠ b → b ∈ w c ∨ c ∈ w b

private theorem fiber_load {p B : ℕ} {a : List ℕ} (b : Fin a.length → Fin p)
    (j : Fin p) (s : Option (Fin a.length) → Equiv.Perm (Col a.length p B))
    (hz : s none = Equiv.refl _) (hs : ∀ i, s (some i) (.inl (b i)) = .inl ⟨0, (b i).pos⟩)
    (hc : ∀ i, ∃ u, s (some i) (.inl j) = .inl u) :
    (∑ i, load p B a i (s i (.inl j))) = marker a.length p B + j.val +
      (a.length * (a.length + 1) + (p + 1) *
        ∑ i : Fin a.length with b i = j, (a.get i + (B + 1))) := by
  rw [Fintype.sum_option, hz, Equiv.refl_apply, load, Finset.sum_filter, Finset.mul_sum]
  congr 1
  have he : a.length * (a.length + 1) = ∑ _i : Fin a.length, (a.length + 1) := by simp
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨u, hu⟩ := hc i
  have e : u.val = 0 ↔ b i = j := by
    constructor
    · intro h
      apply Sum.inl.inj (s (some i) |>.injective (a₁ := .inl (b i)) (a₂ := .inl j) ?_)
      rw [hs, hu]; exact congrArg Sum.inl (Fin.ext h.symm)
    · intro h
      rw [← h, hs] at hu
      exact congrArg Fin.val (Sum.inl.inj hu.symm)
  rw [hu, load, if_congr e rfl rfl]
  split <;> simp [weight]

private theorem packing_of_fits {p B : ℕ} {a : List ℕ} (hp : 0 < p)
    (hlen : a.length = 4 * p) (hsum : a.sum = p * B) (hf : Fits (load p B a) none) :
    ExactFourBin p B a := by
  obtain ⟨s, hz, hbound⟩ := hf
  have small (i : Fin a.length) (j : Fin p) : ∃ u, s (some i) (.inl j) = .inl u := by
    have h := hbound (.inl j)
    rw [Fintype.sum_option, hz, Equiv.refl_apply, load, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at h
    cases he : s (some i) (.inl j) with
    | inl u => exact ⟨u, rfl⟩
    | inr u =>
      let f (r : Fin a.length) := load p B a (some r) (s (some r) (.inl j))
      have hle : ∑ r, (a.length + 1 + if r = i then scaled p B + p + 1 else 0) ≤ ∑ r, f r := by
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hr : r = i
        · subst r; simp [f, he, load, filler]
        · simpa [hr] using load_lower p B a (some r) (s (some r) (.inl j))
      rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.sum_ite_eq', ite_eq_left (mem_univ i)] at hle
      unfold f at hle
      have := (marker_add a.length p B).1
      omega
  choose u hu using small
  have hit (i : Fin a.length) : ∃ j : Fin p, s (some i) (.inl j) = .inl ⟨0, hp⟩ := by
    have hinj : Function.Injective (u i) := by
      intro x y e
      exact Sum.inl.inj ((s (some i)).injective (by rw [hu, hu, e]))
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj ⟨0, hp⟩
    exact ⟨j, (hu i j).trans (congrArg Sum.inl hj)⟩
  choose b hb using hit
  let F (j : Fin p) := univ.filter fun i => b i = j
  let G (j : Fin p) := ∑ i ∈ F j, (a.get i + (B + 1))
  have le (j : Fin p) : G j ≤ target B := by
    have h := hbound (.inl j)
    rw [fiber_load b j s hz hb (fun i => ⟨_, hu i j⟩), Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at h
    have hw := (marker_add a.length p B).1
    change marker _ _ _ + j.val + (a.length * (a.length + 1) + (p + 1) * G j) < _ at h
    unfold scaled at hw
    by_contra! hn
    have he := Nat.mul_le_mul_left (p + 1) (show target B + 1 ≤ G j from hn)
    rw [Nat.mul_succ] at he
    omega
  have total : (∑ j, G j) = ∑ _j : Fin p, target B := by
    unfold G F
    rw [Finset.sum_fiberwise, Finset.sum_add_distrib]
    have ha : ∑ i, a.get i = a.sum := by rw [← List.sum_ofFn, List.ofFn_get]
    rw [ha, hsum]
    simp [hlen, target]; ring
  have eq (j : Fin p) := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp total j (mem_univ j)
  have card (j : Fin p) : (F j).card ≤ 4 := by
    have he := eq j
    unfold G target at he
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at he
    by_contra! hc
    have := Nat.mul_le_mul_right (B + 1) (show 5 ≤ (F j).card from hc)
    omega
  have cards : (∑ j, (F j).card) = ∑ _j : Fin p, 4 := by
    simp only [F, Finset.card_eq_sum_ones, Finset.sum_fiberwise]
    simp [hlen, mul_comm]
  have hcard (j : Fin p) :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ => card j)).mp cards j (mem_univ j)
  refine ⟨b, hcard, fun j => ?_⟩
  have he := eq j
  unfold G target at he
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at he
  exact Nat.add_right_cancel he

-- A regular tournament on the odd number of filler colours.
private theorem cycle_wins (h : ℕ) :
    ∃ w : Fin (2 * h + 1) → Finset (Fin (2 * h + 1)), (∀ i, (w i).card = h) ∧
      (∀ i, i ∉ w i) ∧ ∀ i j, i ≠ j → j ∈ w i ∨ i ∈ w j := by
  let next (i : Fin (2 * h + 1)) (j : Fin h) : Fin (2 * h + 1) :=
    ⟨if i.val + j.val < 2 * h then i.val + j.val + 1 else i.val + j.val - 2 * h, by split <;> omega⟩
  refine ⟨fun i => univ.image (next i), fun i => ?_, fun i => ?_, fun i j hne => ?_⟩
  · rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro x y he
    have := congrArg Fin.val he
    simp only [next] at this
    apply Fin.ext; split_ifs at this <;> omega
  · simp only [mem_image, mem_univ, true_and, not_exists]
    intro j hj
    have := congrArg Fin.val hj
    simp only [next] at this
    split at this <;> omega
  · have go (x y : Fin (2 * h + 1)) (hlt : x < y) :
        y ∈ univ.image (next x) ∨ x ∈ univ.image (next y) := by
      by_cases hxy : y.val ≤ x.val + h
      · left
        refine mem_image.mpr ⟨⟨y.val - x.val - 1, by omega⟩, mem_univ _, ?_⟩
        apply Fin.ext; dsimp [next]; split <;> omega
      · right
        refine mem_image.mpr ⟨⟨x.val + 2 * h - y.val, by omega⟩, mem_univ _, ?_⟩
        apply Fin.ext; dsimp [next]; split <;> omega
    exact (lt_or_gt_of_ne hne).elim (go i j) fun h => (go j i h).symm

private theorem realize_of_packing {p B : ℕ} {a : List ℕ} (hp : 0 < p)
    (hf : ExactFourBin p B a) : Realized (load p B a) := by
  obtain ⟨b, hcard, hsum⟩ := hf
  let s : Option (Fin a.length) → Equiv.Perm (Col a.length p B)
    | none => Equiv.refl _
    | some i => Equiv.sumCongr (Equiv.swap (b i) ⟨0, hp⟩) (Equiv.refl _)
  have cycle : ∃ w : Fin (width a.length p B) → Finset (Fin (width a.length p B)),
      (∀ i, (w i).card = half a.length p B) ∧ (∀ i, i ∉ w i) ∧
      ∀ i j, i ≠ j → j ∈ w i ∨ i ∈ w j := cycle_wins (half a.length p B)
  obtain ⟨w, hw, hi, he⟩ := cycle
  let out : Col a.length p B → Finset (Col a.length p B)
    | .inl j => (Iio j).disjSum univ
    | .inr x => (∅ : Finset (Fin p)).disjSum (w x)
  refine ⟨s, out, ?_, ?_, ?_⟩
  · rintro (j | x)
    · have hh (i : Fin a.length) : s (some i) (.inl (b i)) = .inl ⟨0, hp⟩ := by simp [s]
      rw [fiber_load b j s rfl hh (fun i => ⟨_, rfl⟩), Finset.sum_add_distrib, hsum,
        Finset.sum_const, hcard, smul_eq_mul]
      simp only [out, card_disjSum, Fin.card_Iio, card_univ, Fintype.card_fin]
      have h := (marker_add a.length p B).1
      unfold scaled target at h
      omega
    · rw [Fintype.sum_option]
      simp only [out, card_disjSum, card_empty, hw, zero_add, s, Equiv.refl_apply,
        Equiv.sumCongr_apply, Sum.map_inr, load, Finset.sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, half, Nat.succ_mul]
      omega
  · rintro (j | x) <;> simp [out, hi]
  · rintro (j | x) (l | y) h
    · simp only [out, inl_mem_disjSum, mem_Iio]
      exact lt_or_gt_of_ne (show l ≠ j from fun e => h (congrArg Sum.inl e.symm))
    · exact Or.inl (inr_mem_disjSum.mpr (mem_univ _))
    · exact Or.inr (inr_mem_disjSum.mpr (mem_univ _))
    · simpa only [out, inr_mem_disjSum] using he x y (fun e => h (congrArg Sum.inr e))

private theorem total_load {p B : ℕ} {a : List ℕ} (hp : 0 < p)
    (hlen : a.length = 4 * p) (hsum : a.sum = p * B) :
    2 * (∑ i, ∑ c, load p B a i c) + Fintype.card (Col a.length p B) =
      Fintype.card (Col a.length p B) ^ 2 := by
  have hi (i : Fin a.length) : (∑ c, load p B a (some i) c) =
      p * (a.length + 1) + weight p B (a.get i) + width a.length p B * filler a.length p B := by
    rw [Fintype.sum_sum_type]
    have hzero (j : Fin p) : j.val = 0 ↔ j = ⟨0, hp⟩ := ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
    simp only [load, hzero]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', ite_eq_left (mem_univ _)]
    simp
  have hs : 2 * (∑ j : Fin p, j.val) + p = p^2 := by
    rw [← Finset.sum_range fun i => i, mul_comm 2, Finset.sum_range_id_mul_two]
    rw [← Nat.mul_succ, show (p - 1).succ = p by omega, sq]
  have hw : (∑ i : Fin a.length, weight p B (a.get i)) = p * scaled p B := by
    simp only [weight, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [← List.sum_ofFn, List.ofFn_get, hsum, hlen]
    unfold scaled target; ring
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [hi]
  simp only [load, Fintype.card_sum, Fintype.card_fin]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun i : Fin a.length =>
    p * (a.length + 1) + weight p B (a.get i)), Finset.sum_add_distrib, hw]
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hm := (marker_add a.length p B).1
  have hd : width a.length p B = 2 * ((a.length + 1) * filler a.length p B) + 1 := rfl
  nlinarith only [hs, congrArg (p * ·) hm, congrArg (width a.length p B * ·) hd]

private abbrev Row (m : ℕ) := Option (Fin m)

-- Enumeration order is part of the bit encoding.
private class Enumeration (α : Type) [Fintype α] where
  seq : List α
  all : ∀ x : α, x ∈ seq
  size : seq.length = Fintype.card α

private def elems (α : Type) [Fintype α] [Enumeration α] : List α := Enumeration.seq

private theorem elems_mem {α : Type} [Fintype α] [Enumeration α] (x : α) : x ∈ elems α :=
  Enumeration.all x

private theorem elems_length (α : Type) [Fintype α] [Enumeration α] :
    (elems α).length = Fintype.card α := Enumeration.size

private noncomputable def number (α : Type) [Fintype α] [Enumeration α] :
    α ≃ Fin (elems α).length :=
  (Equiv.ofBijective (elems α).get ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun x => List.mem_iff_get.mp (elems_mem x), by simp [elems_length]⟩)).symm

private theorem elems_sum {α : Type} [Fintype α] [Enumeration α] (f : α → ℕ) :
    ((elems α).map f).sum = ∑ x, f x := by
  conv_lhs => rw [← List.ofFn_get (elems α), List.map_ofFn, List.sum_ofFn]
  exact (number α).symm.sum_comp f

private instance enumFin (n : ℕ) : Enumeration (Fin n) where
  seq := List.finRange n
  all := by simp
  size := by simp

private instance enumOption {A : Type} [Fintype A] [Enumeration A] : Enumeration (Option A) where
  seq := none :: (elems A).map some
  all := by rintro (_ | x) <;> simp [elems_mem]
  size := by simp [elems_length]

private instance enumSum {A B : Type} [Fintype A] [Enumeration A] [Fintype B] [Enumeration B] :
    Enumeration (A ⊕ B) where
  seq := (elems A).map Sum.inl ++ (elems B).map Sum.inr
  all := by rintro (x | y) <;> simp [elems_mem]
  size := by simp [elems_length]

private instance enumSigma {A : Type} {B : A → Type} [Fintype A] [Enumeration A]
    [∀ x, Fintype (B x)] [∀ x, Enumeration (B x)] : Enumeration (Σ i, B i) where
  seq := (elems A).flatMap fun i => (elems (B i)).map (Sigma.mk i)
  all := by
    rintro ⟨i, x⟩
    exact List.mem_flatMap.mpr ⟨i, elems_mem i, List.mem_map.mpr ⟨x, elems_mem x, rfl⟩⟩
  size := by simp only [List.length_flatMap, List.length_map, elems_length, elems_sum,
      Fintype.card_sigma]

-- Root spokes, row centres, leaves for nonroot hub pairs, and leaves of centres.
private abbrev Edge {m : ℕ} {C : Type} (d : Row m → C → ℕ) :=
  Fin m ⊕ (Σ _ : Row m, C) ⊕ (Σ i : Fin m, Fin i.val) ⊕ (Σ r, Σ c, Fin (d r c))

private abbrev Vertex {m : ℕ} {C : Type} (d : Row m → C → ℕ) := Option (Edge d)

section Layout
variable {m : ℕ} {C : Type} (d : Row m → C → ℕ)

private def hub : Row m → Vertex d
  | none => none
  | some i => some (.inl i)

private def center (r : Row m) (c : C) : Vertex d := some (.inr (.inl ⟨r, c⟩))

private def parent : Edge d → Vertex d
  | .inl _ => none
  | .inr (.inl ⟨r, _⟩) => hub d r
  | .inr (.inr (.inl ⟨i, _⟩)) => hub d (some i)
  | .inr (.inr (.inr ⟨r, c, _⟩)) => center d r c

private def level : Vertex d → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr (.inl _)) => 2
  | some (.inr (.inr _)) => 3

private theorem step (e : Edge d) : level d (parent d e) < level d (some e) := by
  rcases e with i | ⟨r, c⟩ | ⟨i, u⟩ | ⟨r, c, l⟩
  · exact Nat.zero_lt_one
  · cases r <;> exact Nat.lt_succ_of_le (by simp [level, parent, hub])
  · exact show 1 < 3 by decide
  · exact show 2 < 3 by decide

variable [Fintype C] [Enumeration C]

private noncomputable def serial (e : Edge d) : ℕ × ℕ :=
  ((number (Vertex d) (parent d e)).val, (number (Vertex d) (some e)).val)

private noncomputable def tree : AchromaticNumberInstance :=
  ((elems (Vertex d)).length, (elems (Edge d)).map (serial d), Fintype.card (Row m ⊕ C))

private theorem mem_tree (e : ℕ × ℕ) : e ∈ (tree d).2.1 ↔ ∃ t, serial d t = e := by
  simp [tree, elems_mem]

private theorem tree_wellFormed : WellFormed (tree d) := by
  let N := number (Vertex d)
  let G := edgeGraph (elems (Vertex d)).length (tree d).2.1
  have hne (e : Edge d) : N (parent d e) ≠ N (some e) := by
    intro h
    exact (step d e).ne (congrArg _ (N.injective h))
  have adj (e : Edge d) : G.Adj (N (parent d e)) (N (some e)) :=
    ⟨hne e, Or.inl ((mem_tree d _).2 ⟨e, rfl⟩)⟩
  have conn : G.Connected := by
    have reach : ∀ v : Vertex d, G.Reachable (N none) (N v) := by
      intro v
      induction v using WellFounded.induction (measure (level d)).wf with
      | h v ih =>
        cases v with
        | none => exact SimpleGraph.Reachable.rfl
        | some e => exact (ih _ (step d e)).trans (adj e).reachable
    have : Nonempty (Fin (elems (Vertex d)).length) := ⟨N none⟩
    constructor
    intro u v
    obtain ⟨x, rfl⟩ := N.surjective u
    obtain ⟨y, rfl⟩ := N.surjective v
    exact (reach x).symm.trans (reach y)
  refine ⟨⟨?_, ?_⟩, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩, ?_⟩
  · change ((elems (Edge d)).map (serial d)).Nodup
    have nd : (elems (Edge d)).Nodup := by
      rw [← List.ofFn_get (elems (Edge d))]
      exact List.nodup_ofFn.mpr (number (Edge d)).symm.injective
    apply nd.map
    intro x y h
    exact Option.some.inj (N.injective (Fin.ext (congrArg Prod.snd h)))
  · intro e he
    obtain ⟨t, rfl⟩ := (mem_tree d e).mp he
    refine ⟨(N _).isLt, (N _).isLt, Fin.val_ne_of_ne (hne t), fun h => ?_⟩
    obtain ⟨u, hu⟩ := (mem_tree d _).mp h
    have h₁ : parent d u = some t := N.injective (Fin.ext (congrArg Prod.fst hu))
    have h₂ : some u = parent d t := N.injective (Fin.ext (congrArg Prod.snd hu))
    have hlt := step d u
    rw [h₁, h₂] at hlt
    exact (step d t).not_ge hlt.le
  · refine le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one
    let f (t : Edge d) : G.edgeSet := ⟨s(N (parent d t), N (some t)), (G.mem_edgeSet).mpr (adj t)⟩
    have hs : Function.Surjective f := by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        rcases ((G.mem_edgeSet).mp he).2 with h | h
        · obtain ⟨t, ht⟩ := (mem_tree d _).mp h
          refine ⟨t, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ?_))⟩
          exact ⟨Fin.ext (congrArg Prod.fst ht), Fin.ext (congrArg Prod.snd ht)⟩
        · obtain ⟨t, ht⟩ := (mem_tree d _).mp h
          refine ⟨t, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ?_))⟩
          exact ⟨Fin.ext (congrArg Prod.fst ht), Fin.ext (congrArg Prod.snd ht)⟩
    have hl := Nat.card_le_card_of_surjective f hs
    change Nat.card G.edgeSet + 1 ≤ Nat.card (Fin (elems (Vertex d)).length)
    conv_rhs => rw [Nat.card_fin, elems_length, Fintype.card_option, ← Nat.card_eq_fintype_card]
    exact Nat.add_le_add_right hl 1
  · simp [tree, Row]

end Layout

section Coloring
variable {m : ℕ} {C : Type} [Fintype C] [Enumeration C] {d : Row m → C → ℕ}

private theorem of_labels (f : Vertex d → Row m ⊕ C) (onto : Function.Surjective f)
    (proper : ∀ e, f (parent d e) ≠ f (some e))
    (cover : ∀ x y, x ≠ y → ∃ e, (f (parent d e) = x ∧ f (some e) = y) ∨
      (f (parent d e) = y ∧ f (some e) = x)) : AchromaticNumberFeasible (tree d) := by
  let k := Fintype.card (Row m ⊕ C)
  let col := Fintype.equivFin (Row m ⊕ C)
  let v := number (Vertex d)
  let l := List.ofFn fun i => (col (f (v.symm i))).val
  have get (i : Fin (elems (Vertex d)).length) : l.getD i.val 0 = (col (f (v.symm i))).val := by
    rw [List.getD_eq_getElem _ _ (by simp [l])]
    simp [l]
  have atV (x : Vertex d) : l.getD (v x).val 0 = (col (f x)).val := by
    rw [get, v.symm_apply_apply]
  refine ⟨k, le_rfl, l, List.length_ofFn, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [get ⟨i, hi⟩]; exact Fin.isLt _
  · intro i hi
    obtain ⟨x, hx⟩ := onto (col.symm ⟨i, hi⟩)
    exact ⟨(v x).val, (v x).isLt, by rw [atV, hx, col.apply_symm_apply]⟩
  · intro e he
    obtain ⟨t, rfl⟩ := (mem_tree d e).mp he
    change l.getD (v (parent d t)).val 0 ≠ l.getD (v (some t)).val 0
    rw [atV, atV]; exact Fin.val_ne_of_ne (col.injective.ne (proper t))
  · intro a ha b hb h
    let x := col.symm ⟨a, ha⟩
    let y := col.symm ⟨b, hb⟩
    have hxy : x ≠ y := fun e => h (congrArg Fin.val (col.symm.injective e))
    obtain ⟨t, ht⟩ := cover x y hxy
    refine ⟨serial d t, (mem_tree d _).mpr ⟨t, rfl⟩, ?_⟩
    dsimp only [serial]
    rcases ht with ⟨hp, hc⟩ | ⟨hp, hc⟩
    · left; rw [atV, atV, hp, hc, show col x = _ from col.apply_symm_apply ⟨a, ha⟩,
        show col y = _ from col.apply_symm_apply ⟨b, hb⟩]; exact ⟨rfl, rfl⟩
    · right; rw [atV, atV, hp, hc, show col x = _ from col.apply_symm_apply ⟨a, ha⟩,
        show col y = _ from col.apply_symm_apply ⟨b, hb⟩]; exact ⟨rfl, rfl⟩

private theorem tree_feasible (hr : Realized d) : AchromaticNumberFeasible (tree d) := by
  classical
  obtain ⟨s, w, hw, hi, he⟩ := hr
  let L (c : C) : (Σ r, Fin (d r (s r c))) ≃ ↥(w c) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hw])
  let leaf (r : Row m) (x : C) (t : Fin (d r x)) :=
    (L ((s r).symm x) ⟨r, Fin.cast (by rw [Equiv.apply_symm_apply]) t⟩).val
  have leaf_eq (r : Row m) (c : C) (t : Fin (d r (s r c))) :
      leaf r (s r c) t = (L c ⟨r, t⟩).val := by
    have aux (u : C) (e : u = c) (h : d r (s r c) = d r (s r u)) :
        (L u ⟨r, Fin.cast h t⟩).val = (L c ⟨r, t⟩).val := by subst u; rfl
    exact aux _ ((s r).symm_apply_apply c) _
  let f : Vertex d → Row m ⊕ C
    | none => .inl none
    | some (.inl i) => .inl (some i)
    | some (.inr (.inl ⟨r, c⟩)) => .inr ((s r).symm c)
    | some (.inr (.inr (.inl ⟨_, j⟩))) => .inl (some (Fin.castLT j (by omega)))
    | some (.inr (.inr (.inr ⟨r, c, t⟩))) => .inr (leaf r c t)
  have hhub (r : Row m) : f (hub d r) = .inl r := by cases r <;> rfl
  have hcenter (r : Row m) (c : C) : f (center d r (s r c)) = .inr c := by
    simp [f, center]
  have hh (i j : Fin m) (h : j < i) : ∃ e, f (parent d e) = .inl (some i) ∧
      f (some e) = .inl (some j) := ⟨.inr (.inr (.inl ⟨i, ⟨j.val, h⟩⟩)), rfl, rfl⟩
  have hc (x y : C) (h : y ∈ w x) : ∃ e, f (parent d e) = .inr x ∧ f (some e) = .inr y := by
    obtain ⟨⟨r, t⟩, ht⟩ := (L x).surjective ⟨y, h⟩
    refine ⟨.inr (.inr (.inr ⟨r, s r x, t⟩)), hcenter r x, congrArg Sum.inr ?_⟩
    exact (leaf_eq r x t).trans (congrArg Subtype.val ht)
  refine of_labels f ?_ ?_ ?_
  · rintro (r | c)
    · exact ⟨_, hhub r⟩
    · exact ⟨center d none (s none c), hcenter none c⟩
  · rintro (i | ⟨r, c⟩ | ⟨i, j⟩ | ⟨r, c, t⟩)
    · simp [parent, f]
    · rw [parent, hhub]; exact Sum.inl_ne_inr
    · intro h
      have hval := congrArg Fin.val (Option.some.inj (Sum.inl.inj h))
      change i.val = j.val at hval
      omega
    · obtain ⟨x, rfl⟩ := (s r).surjective c
      rw [parent, hcenter]
      intro h
      have hl : x = leaf r (s r x) t := Sum.inr.inj h
      rw [leaf_eq] at hl
      exact hi x (Eq.mpr (congrArg (fun z => z ∈ w x) hl) (L x ⟨r, t⟩).property)
  · rintro (r | x) (u | y) h
    · rcases r with _ | i <;> rcases u with _ | j
      · exact (h rfl).elim
      · exact ⟨.inl j, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨.inl i, Or.inr ⟨rfl, rfl⟩⟩
      · rcases lt_or_gt_of_ne (show i ≠ j from fun e => h (by rw [e])) with h | h
        · obtain ⟨e, he⟩ := hh j i h; exact ⟨e, Or.inr he⟩
        · obtain ⟨e, he⟩ := hh i j h; exact ⟨e, Or.inl he⟩
    · exact ⟨.inr (.inl ⟨r, s r y⟩), Or.inl ⟨hhub r, hcenter r y⟩⟩
    · exact ⟨.inr (.inl ⟨u, s u x⟩), Or.inr ⟨hhub u, hcenter u x⟩⟩
    · rcases he x y (fun e => h (by rw [e])) with h | h
      · obtain ⟨e, he⟩ := hc x y h; exact ⟨e, Or.inl he⟩
      · obtain ⟨e, he⟩ := hc y x h; exact ⟨e, Or.inr he⟩

end Coloring

section Rigidity
variable {m : ℕ} {C : Type} [Fintype C] {d : Row m → C → ℕ}

private theorem edge_count (ht : 2 * (∑ i, ∑ c, d i c) + Fintype.card C = Fintype.card C ^ 2) :
    2 * Fintype.card (Edge d) + Fintype.card (Row m ⊕ C) = Fintype.card (Row m ⊕ C) ^ 2 := by
  have hm : 2 * (∑ j : Fin m, j.val) + m = m^2 := by
    rw [← Finset.sum_range fun i => i, mul_comm 2, Finset.sum_range_id_mul_two]
    cases m with
    | zero => rfl
    | succ n => simp; ring
  simp only [Edge, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    card_univ, smul_eq_mul, show Fintype.card (Row m) = m + 1 by simp [Row]]
  nlinarith only [hm, ht]

-- Both orientations of each edge and the diagonal fill the square of the palette.
private theorem rigid [Enumeration C]
    (ht : 2 * (∑ i, ∑ c, d i c) + Fintype.card C = Fintype.card C ^ 2)
    (hf : AchromaticNumberFeasible (tree d)) :
    ∃ (q : ℕ) (f : Vertex d → Fin q), q = m + 1 + Fintype.card C ∧
      (∀ e, f (parent d e) ≠ f (some e)) ∧
      (∀ e t, f (parent d e) = f (parent d t) → f (some e) = f (some t) → e = t) ∧
      ∀ e t, f (parent d e) = f (some t) → f (some e) ≠ f (parent d t) := by
  obtain ⟨q, hq, l, _, hr, _, _, hp⟩ := hf
  let k := Fintype.card (Row m ⊕ C)
  change k ≤ q at hq
  let f (x : Vertex d) : Fin q := ⟨l.getD (number (Vertex d) x).val 0, hr _ (number _ x).isLt⟩
  let g : ((Edge d × Bool) ⊕ Fin q) → Fin q × Fin q
    | .inl (e, false) => (f (parent d e), f (some e))
    | .inl (e, true) => (f (some e), f (parent d e))
    | .inr a => (a, a)
  have hs : Function.Surjective g := by
    rintro ⟨a, b⟩
    by_cases h : a = b
    · subst b; exact ⟨.inr a, rfl⟩
    obtain ⟨e, he, hcol⟩ := hp _ a.isLt _ b.isLt (Fin.val_ne_of_ne h)
    obtain ⟨t, rfl⟩ := (mem_tree d e).mp he
    rcases hcol with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨.inl (t, false), Prod.ext (Fin.ext ha) (Fin.ext hb)⟩
    · exact ⟨.inl (t, true), Prod.ext (Fin.ext hb) (Fin.ext ha)⟩
  have he : 2 * Fintype.card (Edge d) + k = k^2 := edge_count ht
  have hk : 0 < k := by simp [k, Row]
  have hc := Fintype.card_le_of_surjective g hs
  have size : Fintype.card ((Edge d × Bool) ⊕ Fin q) = Fintype.card (Edge d) * 2 + q := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  rw [size, Fintype.card_prod, Fintype.card_fin] at hc
  have eq : q = k := by
    by_contra h
    have hlt : k + 1 ≤ q := by omega
    nlinarith only [hc, he, hlt, hk, Nat.mul_le_mul_right q hlt, Nat.mul_le_mul_left k hlt]
  have hi : Function.Injective g := ((Fintype.bijective_iff_surjective_and_card g).2
    ⟨hs, by rw [size, Fintype.card_prod, Fintype.card_fin, eq, mul_comm _ 2, he, sq]⟩).1
  refine ⟨q, f, eq.trans (by simp [k, Row]), ?_, ?_, ?_⟩
  · intro e h
    have bad := hi (a₁ := .inl (e, false)) (a₂ := .inr (f (some e))) (Prod.ext h rfl)
    contradiction
  · intro e t h h'
    exact congrArg Prod.fst (Sum.inl.inj (hi (a₁ := .inl (e, false)) (a₂ := .inl (t, false))
      (Prod.ext h h')))
  · intro e t h h'
    have bad := hi (a₁ := .inl (e, false)) (a₂ := .inl (t, true)) (Prod.ext h h')
    simp at bad

private theorem fits_of_tree [Enumeration C]
    (hl : ∀ i c, m + 1 ≤ d i c) (ht : 2 * (∑ i, ∑ c, d i c) + Fintype.card C = Fintype.card C ^ 2)
    (hf : AchromaticNumberFeasible (tree d)) : Fits d none := by
  classical
  obtain ⟨q, f, hq, hp, hi, hr⟩ := rigid ht hf
  let H (r : Row m) := f (hub d r)
  let D (r : Row m) (c : C) := f (center d r c)
  let E (r : Row m) (c : C) : Edge d := .inr (.inl ⟨r, c⟩)
  let L (r : Row m) (c : C) (t : Fin (d r c)) : Edge d := .inr (.inr (.inr ⟨r, c, t⟩))
  have hinj : Function.Injective H := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (hp (.inl j) h).elim
    · exact (hp (.inl i) h.symm).elim
    · exact congrArg some (Sum.inl.inj (hi (.inl i) (.inl j) rfl h))
  have col_inj (r : Row m) : Function.Injective (D r) := by
    intro x y h
    have he := hi (E r x) (E r y) rfl h
    simpa [E] using he
  have avoid (r : Row m) (c : C) (i : Row m) : D r c ≠ H i := by
    intro he
    let slot : C ⊕ Fin (d r c) → Edge d := Sum.elim (E i) (L r c)
    have par (z) : f (parent d (slot z)) = H i := by
      cases z
      · rfl
      · exact he
    let g (z) : ↥((univ : Finset (Fin q)).erase (H i)) :=
      ⟨f (some (slot z)), mem_erase.mpr ⟨(hp (slot z)).symm.trans_eq (par z), mem_univ _⟩⟩
    have hg : Function.Injective g := by
      intro x y h
      have e := hi (slot x) (slot y) ((par x).trans (par y).symm) (congrArg Subtype.val h)
      cases x <;> cases y <;> simp_all only [slot, Sum.elim_inl, Sum.elim_inr, E, L,
        Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    have hle := Fintype.card_le_of_injective g hg
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin] at hle
    have := hl r c
    omega
  let S := (univ.image H)ᶜ
  have size : S.card = Fintype.card C := by
    rw [show S = (univ.image H)ᶜ from rfl, card_compl, card_image_of_injective _ hinj,
      card_univ, Fintype.card_fin, hq]
    simp [Row]
  let A (r : Row m) (c : C) : ↥S := ⟨D r c, mem_compl.mpr (by
    rintro h; obtain ⟨i, _, h⟩ := mem_image.mp h; exact avoid r c i h.symm)⟩
  let P (r : Row m) : C ≃ ↥S := Equiv.ofBijective (A r)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h => col_inj r (congrArg Subtype.val h), by rw [Fintype.card_coe, size]⟩)
  let s (r : Row m) := (P none).trans (P r).symm
  have agree (r : Row m) (c : C) : D r (s r c) = D none c :=
    congrArg Subtype.val ((P r).apply_symm_apply (P none c))
  refine ⟨s, by ext c; exact (P none).symm_apply_apply c, fun c => ?_⟩
  let slot (z : Σ r, Fin (d r (s r c))) := L z.1 (s z.1 c) z.2
  have par (z) : f (parent d (slot z)) = D none c := agree z.1 c
  have inside (z) : f (some (slot z)) ∈ S.erase (D none c) := by
    refine mem_erase.mpr ⟨(hp (slot z)).symm.trans_eq (par z), mem_compl.mpr ?_⟩
    intro h
    obtain ⟨r, _, h⟩ := mem_image.mp h
    exact hr (slot z) (E r (s r c)) ((par z).trans (agree r c).symm) h.symm
  let g (z) : ↥(S.erase (D none c)) := ⟨_, inside z⟩
  have hg : Function.Injective g := by
    rintro ⟨i, t⟩ ⟨j, u⟩ h
    have e := hi _ _ ((par ⟨i, t⟩).trans (par ⟨j, u⟩).symm) (congrArg Subtype.val h)
    have hij := congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
    change i = j at hij
    subst j
    simpa [L, slot] using e
  have hle := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe, card_erase_of_mem (A none c).property, size, Fintype.card_sigma] at hle
  simp only [Fintype.card_fin] at hle
  have : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c⟩
  omega

end Rigidity

private theorem exact_iff_tree {p B : ℕ} {a : List ℕ} (hp : 0 < p)
    (hlen : a.length = 4 * p) (hsum : a.sum = p * B) :
    ExactFourBin p B a ↔ AchromaticNumberFeasible (tree (load p B a)) :=
  ⟨fun h => tree_feasible (realize_of_packing hp h), fun h => packing_of_fits hp hlen hsum
    (fits_of_tree (load_lower p B a) (total_load hp hlen hsum) h)⟩

private def bins (n m : ℕ) := (9 * n + 3) * m
private def cap (n m : ℕ) := binTarget ((4 * n + 1) * m)
private noncomputable def treeInst (n : ℕ) (es : List (ℕ × ℕ)) : AchromaticNumberInstance :=
  tree (load (bins n es.length) (cap n es.length) (colorItems n es))

-- Coordinate counts for the 3-dimensional matching instance in the packing reduction.
private abbrev Triple := ℕ × ℕ × ℕ

private theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ]

private theorem sum_flat_range (n : ℕ) (f : ℕ → List ℕ) :
    ((List.range n).flatMap f).sum = ∑ i ∈ range n, (f i).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ]

private theorem grid_sum (n m : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, f (i * n + j)) = ∑ x ∈ range (m * n), f x := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private theorem turn_sum {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ) :
    (∑ i ∈ range m, f ((i + 1) % m)) = ∑ i ∈ range m, f i := by
  obtain _ | m := m
  · omega
  rw [sum_range_succ, Nat.mod_self, sum_range_succ' f]
  congr 1
  exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (mem_range.mp hi))]

private theorem port_sum {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v)
    (a b : ℕ) (f : ℕ → ℕ) :
    (∑ w ∈ range n, if w = u then a else if w = v then b else f (dummyRank u v w)) =
      a + b + ∑ j ∈ range (n - 2), f j := by
  let s := ((range n).erase u).erase v
  have H (w) : w ∈ s ↔ w < n ∧ w ≠ u ∧ w ≠ v := by simp [s]; tauto
  have hs : s.card = n - 2 := by
    rw [show s = _ from rfl, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_range.mpr hv⟩),
      card_erase_of_mem (mem_range.mpr hu), card_range]; omega
  have hi : Set.InjOn (dummyRank u v) ↑s := by
    intro x hx y hy e
    have := (H x).mp hx
    have := (H y).mp hy
    unfold dummyRank at e; split_ifs at e <;> omega
  have he : s.image (dummyRank u v) = range (n - 2) := by
    apply eq_of_subset_of_card_le
    · rw [image_subset_iff]
      intro x hx
      have := (H x).mp hx
      rw [mem_range]; unfold dummyRank; split_ifs <;> omega
    · rw [card_image_of_injOn hi, hs, card_range]
  rw [← sum_erase_add _ _ (mem_range.mpr hu),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨hne.symm, mem_range.mpr hv⟩), ← he, sum_image hi]
  have hh : (∑ w ∈ s, if w = u then a else if w = v then b else f (dummyRank u v w)) =
      ∑ w ∈ s, f (dummyRank u v w) := by
    exact sum_congr rfl fun w hw => by simp [((H w).mp hw).2.1, ((H w).mp hw).2.2]
  rw [hh, ite_eq_right hne.symm, ite_eq_left rfl, ite_eq_left rfl]; omega

private def coordSum (n m : ℕ) (f : ℕ → ℕ) :=
  2 * (∑ i ∈ range (3 * n * m), f i) +
  3 * (∑ e ∈ range m, ∑ v ∈ range (n + 1), f (3 * n * m + e * (n + 1) + v))

private theorem sum_core (n m : ℕ) (f : ℕ → ℕ) :
    (∑ e ∈ range m, ∑ v ∈ range n,
      (f (3 * (e * n + v) + 0) + f (3 * (e * n + v) + 1) + f (3 * (e * n + v) + 2))) =
    ∑ i ∈ range (3 * n * m), f i := by
  rw [grid_sum n m (fun x => f (3 * x + 0) + f (3 * x + 1) + f (3 * x + 2)),
    show 3 * n * m = (m * n) * 3 by ring, ← grid_sum 3 (m * n) f]
  apply sum_congr rfl
  intro i _
  simp [sum_range_succ, mul_comm i 3]

private theorem per_edge (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hes : ∀ t ∈ es, t.1 < n ∧ t.2 < n ∧ t.1 ≠ t.2) (f : ℕ → ℕ) (e : ℕ) (he : e < es.length) :
    let z := 3 * n * es.length + e * (n + 1)
    let a := es.getD e (0, 0)
    let P (i j : ℕ) := ∑ v ∈ range n, if v = a.1 then f (z + i) else if v = a.2 then f (z + j)
      else f (z + 3 + dummyRank a.1 a.2 v)
    let T := ∑ v ∈ range (n + 1), f (z + v)
    (f (z + 2) + P 0 1 = T) ∧
    (f (z + 0) + f (z + 1) + f (z + 2) + (P 0 0 + P 1 1 + P 2 2) = 3 * T) := by
  intro z a P T
  have ha : a ∈ es := by
    rw [show a = _ from List.getD_eq_getElem es (0, 0) he]
    exact List.getElem_mem he
  obtain ⟨hu, hv, hne⟩ := hes a ha
  have pp (i j) : P i j = f (z + i) + f (z + j) + ∑ k ∈ range (n - 2), f (z + 3 + k) :=
    port_sum hu hv hne _ _ (fun k => f (z + 3 + k))
  have tt : T = f (z + 0) + f (z + 1) + f (z + 2) + ∑ k ∈ range (n - 2), f (z + 3 + k) := by
    unfold T
    rw [show n + 1 = 3 + (n - 2) by omega, sum_range_add]
    simp [sum_range_succ, Nat.add_assoc]
  rw [pp, pp, pp, pp, tt]; constructor <;> omega

private def headBlock (n m e c : ℕ) : Triple :=
  let z := 3 * n * m + e * (n + 1)
  (z + 2, z + c, z + n)

private def bodyBlock (n : ℕ) (es : List (ℕ × ℕ)) (e c v : ℕ) (f : Triple → ℕ) :=
  let z := 3 * n * es.length + e * (n + 1)
  let x := 3 * (e * n + v) + c
  let a := es.getD e (0, 0)
  let t := z + 3 + dummyRank a.1 a.2 v
  f (x, x, z + v) + f (x, 3 * (((e + 1) % es.length) * n + v) + c, x) +
    (if v = a.1 then f (z, z + c, x) else if v = a.2 then f (z + 1, z + c, x) else f (t, t, x))

private theorem triple_blocks (n : ℕ) (es : List (ℕ × ℕ)) (f : Triple → ℕ) :
    ((colorTriples n es).map f).sum = ∑ e ∈ range es.length,
      ∑ c ∈ range 3, (f (headBlock n es.length e c) + ∑ v ∈ range n, bodyBlock n es e c v f) := by
  have cv (c : ℕ) : ((freeTriples n es.length c).map f).sum +
      ((passTriples n es.length c).map f).sum + ((absorbTriples n es.length c).map f).sum +
      ((portTriples n es c).map f).sum = ∑ e ∈ range es.length,
        (f (headBlock n es.length e c) + ∑ v ∈ range n, bodyBlock n es e c v f) := by
    simp only [headBlock, bodyBlock, freeTriples, passTriples, absorbTriples, portTriples,
      List.map_map, Function.comp_def, List.map_flatMap, sum_map_range, sum_flat_range,
      apply_ite f, sum_add_distrib]
    rw [sum_comm (s := range n), sum_comm (s := range n), sum_comm (s := range n)]
    omega
  simp only [colorTriples, List.map_append, List.sum_append, sum_range_succ, range_zero,
    sum_empty, zero_add, sum_add_distrib] at *
  have a := cv 0
  have b := cv 1
  have c := cv 2
  omega

private theorem coordinates (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ t ∈ es, t.1 < n ∧ t.2 < n ∧ t.1 ≠ t.2) (f : ℕ → ℕ) :
    ((colorTriples n es).map fun t => f t.1).sum = coordSum n es.length f ∧
    ((colorTriples n es).map fun t => f t.2.1).sum = coordSum n es.length f ∧
    ((colorTriples n es).map fun t => f t.2.2).sum = coordSum n es.length f := by
  let m := es.length
  let K (e : ℕ) := ∑ v ∈ range n,
      (f (3 * (e * n + v) + 0) + f (3 * (e * n + v) + 1) + f (3 * (e * n + v) + 2))
  let T (e : ℕ) := ∑ v ∈ range (n + 1), f (3 * n * m + e * (n + 1) + v)
  let S (e : ℕ) (g : Triple → ℕ) := ∑ c ∈ range 3,
    (g (headBlock n m e c) + ∑ v ∈ range n, bodyBlock n es e c v g)
  have X (e) (he : e ∈ range m) : S e (fun t => f t.1) = 2 * K e + 3 * T e := by
    have h := (per_edge n es hn hes f e (mem_range.mp he)).1
    dsimp only at h
    simp only [S, headBlock, bodyBlock, K, T, m, Nat.add_zero, sum_range_succ, range_zero,
      sum_empty, zero_add, sum_add_distrib] at h ⊢
    omega
  have Y (e) (he : e ∈ range m) : S e (fun t => f t.2.1) = K e + K ((e + 1) % m) + 3 * T e := by
    have h := (per_edge n es hn hes f e (mem_range.mp he)).2
    dsimp only at h
    simp only [S, headBlock, bodyBlock, K, T, m, Nat.add_zero, sum_range_succ, range_zero,
      sum_empty, zero_add, sum_add_distrib] at h ⊢
    omega
  have Z (e) : S e (fun t => f t.2.2) = 2 * K e + 3 * T e := by
    have h (v c : ℕ) : bodyBlock n es e c v (fun t => f t.2.2) =
        f (3 * n * m + e * (n + 1) + v) + f (3 * (e * n + v) + c) + f (3 * (e * n + v) + c) := by
      simp [bodyBlock, m]
    simp only [S, h, K, T, headBlock, sum_range_succ, range_zero, sum_empty,
      zero_add, sum_add_distrib]
    omega
  have calcT : coordSum n m f = 2 * (∑ e ∈ range m, K e) + 3 * ∑ e ∈ range m, T e := by
    rw [coordSum, ← sum_core n m f]
  rw [triple_blocks, triple_blocks, triple_blocks, calcT]
  refine ⟨(sum_congr rfl X).trans ?_, (sum_congr rfl Y).trans ?_,
    (sum_congr rfl (fun e _ => Z e)).trans ?_⟩
  all_goals simp only [sum_add_distrib, ← Finset.mul_sum]
  all_goals first | rfl | rw [turn_sum hm K, two_mul]

private theorem coord_counts {n m : ℕ} (l : List Triple) (g : Triple → ℕ)
    (h : ∀ f : ℕ → ℕ, (l.map fun t => f (g t)).sum = coordSum n m f) :
    (∀ t ∈ l, g t < (4 * n + 1) * m) ∧ ∀ i < (4 * n + 1) * m,
    (l.filter fun t => decide (g t = i)).length = if i < 3 * n * m then 2 else 3 := by
  have key (f : ℕ → ℕ) : (l.map fun t => f (g t)).sum + (∑ i ∈ range (3 * n * m), f i) =
      3 * ∑ i ∈ range ((4 * n + 1) * m), f i := by
    rw [h, coordSum, show (4 * n + 1) * m = 3 * n * m + m * (n + 1) by ring, sum_range_add,
      ← grid_sum (n + 1) m (fun x => f (3 * n * m + x))]
    simp only [Nat.add_assoc]; omega
  constructor
  · intro t ht
    have he := key (fun x => if x = g t then 1 else 0)
    by_contra hn
    have hzero : (l.map (fun u => if g u = g t then 1 else 0)).sum = 0 := by
      rw [Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_right (mt mem_range.mp hn)] at he
      omega
    have hbad := List.sum_eq_zero_iff.mp hzero 1 (List.mem_map.mpr ⟨t, ht, by simp⟩)
    contradiction
  · intro i hi
    have he := key (fun x => if x = i then 1 else 0)
    simp only [Finset.sum_ite_eq', mem_range, hi, ↓reduceIte] at he
    have count (s : List Triple) : (s.filter fun t => decide (g t = i)).length =
        (s.map (fun u => if g u = i then 1 else 0)).sum := by
      induction s with
      | nil => rfl
      | cons t s ih => by_cases ht : g t = i <;> simp [ht, ih, Nat.add_comm]
    rw [count]; split_ifs at * <;> omega

private theorem item_spec (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (colorItems n es).length = 4 * bins n es.length ∧
    (∀ a ∈ colorItems n es, 1 ≤ a) ∧
    (colorItems n es).sum = bins n es.length * cap n es.length := by
  let q := (4 * n + 1) * es.length
  let cut := 3 * n * es.length
  let ts := colorTriples n es
  have h := coordinates n es hn hm hes
  obtain ⟨hx, cx⟩ := coord_counts ts (fun t => t.1) (fun f => (h f).1)
  obtain ⟨hy, cy⟩ := coord_counts ts (fun t => t.2.1) (fun f => (h f).2.1)
  obtain ⟨hz, cz⟩ := coord_counts ts (fun t => t.2.2) (fun f => (h f).2.2)
  have size : ts.length = bins n es.length := by
    have he := (h (fun _ => 1)).1
    have hlen : (colorTriples n es).length = 2 * (3 * n * es.length) +
        3 * (es.length * (n + 1)) := by simpa [coordSum] using he
    dsimp [ts, bins]; rw [hlen]; ring
  have hq : 1 ≤ q := Nat.mul_pos (by omega) hm
  have hcut : cut ≤ q := Nat.mul_le_mul_right _ (by omega)
  have hl : ts.length = 3 * q - cut := by
    have htotal : 3 * q = bins n es.length + cut := by dsimp [q, cut, bins]; ring
    omega
  have hstats := fourBinItems_length_and_pos q cut ts hq hcut hl
  have hsum := fourBinItems_sum q cut ts hq hcut hl (fun t ht => ⟨hx t ht, hy t ht, hz t ht⟩)
    cx cy cz
  rw [size] at hstats hsum
  exact ⟨hstats.1, hstats.2, hsum⟩

private theorem colorable_iff_feasible (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hm : 1 ≤ es.length) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph n es).Colorable 3 ↔ AchromaticNumberFeasible (treeInst n es) := by
  obtain ⟨hl, hpos, hs⟩ := item_spec n es hn hm hes
  have hp : 0 < bins n es.length := Nat.mul_pos (by omega) hm
  exact (colorToMPM_feasible_iff n es hn hm hes).trans
    ((toMPM_feasible_iff _ _ _ hp hl hpos hs).trans (exact_iff_tree hp hl hs))

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe Bits)
open Computability (encodeNat decodeNat)

private def unary (n : ℕ) : Bits := List.replicate n false

-- A total polynomial-time function with prescribed values on the encoded inputs.
private def Writes {X : Type} (z : X → Bits) (f : X → Bits) : Prop :=
  ∃ w : Bits → Bits, IsPolyTime w ∧ ∀ x, w (z x) = f x

private def U {X : Type} (z : X → Bits) (f : X → ℕ) := Writes z (fun x => unary (f x))

private abbrev Ix {X : Type} (n : X → ℕ) := Σ x, Fin (n x)
private def more {X : Type} (z : X → Bits) (n : X → ℕ) (y : Ix n) :=
  delimit (unary y.2.val) ++ z y.1

section Time
variable {X : Type} {z : X → Bits} {a b n : X → ℕ} {f g : X → Bits}

private theorem Writes.const (s : Bits) : Writes z (fun _ => s) := ⟨_, polyConst s, fun _ => rfl⟩
private theorem U.const (k : ℕ) : U z (fun _ => k) := Writes.const _

private theorem Writes.post (h : Writes z f) {p : Bits → Bits} (hp : IsPolyTime p) :
    Writes z (fun x => p (f x)) := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨_, hw.comp hp, by simp [he]⟩

private theorem Writes.up (h : Writes z f) (n : X → ℕ) :
    Writes (more z n) (fun y => f y.1) := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨_, polyAfterFrame.comp hw, by simp [more, he]⟩

private theorem U.up (h : U z a) (n : X → ℕ) : U (more z n) (fun y => a y.1) :=
  Writes.up h n

private theorem U.index : U (more z n) (fun y => y.2.val) :=
  ⟨_, polyFirstFrame, by simp [more]⟩

private theorem Writes.append (hf : Writes z f) (hg : Writes z g) :
    Writes z (fun x => f x ++ g x) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hj⟩ := hg
  exact ⟨_, polyAppend hp hq, by simp [he, hj]⟩

private theorem Writes.frame (hf : Writes z f) : Writes z (fun x => delimit (f x)) :=
  hf.post polyDelimit

private theorem U.add (ha : U z a) (hb : U z b) : U z (fun x => a x + b x) := by
  simpa only [U, unary, List.replicate_add] using (Writes.append ha hb)

private theorem Writes.len (h : Writes z f) : U z (fun x => (f x).length) := by
  have hp : IsPolyTime (fun s : Bits => unary s.length) := by
    convert polyScan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) () using 1
    funext s
    induction s <;> simp_all [unary, scan, List.replicate_succ]
  exact h.post hp

private theorem U.bin (ha : U z a) : Writes z (fun x => encodeNat (a x)) := by
  simpa only [unary, List.length_replicate] using Writes.post ha isPolyTime_unaryToBin

private theorem U.mul (ha : U z a) (hb : U z b) : U z (fun x => a x * b x) := by
  obtain ⟨p, hp, he⟩ := ha
  obtain ⟨q, hq, hj⟩ := hb
  have h : Writes z (fun x => List.replicate (a x * b x) true) :=
    ⟨_, polyUnaryMul hp hq, by simp [he, hj, unary]⟩
  simpa only [List.length_replicate] using h.len

private theorem Writes.lt (ha : U z a) (hb : U z b) (hf : Writes z f) (hg : Writes z g) :
    Writes z (fun x => if a x < b x then f x else g x) := by
  obtain ⟨p, hp, he⟩ := ha.bin
  obtain ⟨q, hq, hj⟩ := hb.bin
  obtain ⟨u, hu, hs⟩ := hf
  obtain ⟨v, hv, ht⟩ := hg
  exact ⟨_, polyIte (polyNatLt hp hq) hu hv, by simp [he, hj, hs, ht]⟩

private theorem Writes.eq (ha : U z a) (hb : U z b) (hf : Writes z f) (hg : Writes z g) :
    Writes z (fun x => if a x = b x then f x else g x) := by
  obtain ⟨p, hp, he⟩ := ha.bin
  obtain ⟨q, hq, hj⟩ := hb.bin
  obtain ⟨u, hu, hs⟩ := hf
  obtain ⟨v, hv, ht⟩ := hg
  exact ⟨_, polyIte (polyNatEq hp hq) hu hv, by simp [he, hj, hs, ht]⟩

-- The loop body receives the unary index in a separate frame before its input.
private theorem Writes.loop (hn : U z n) {F : X → ℕ → Bits}
    (hf : Writes (more z n) (fun y => F y.1 y.2.val)) :
    Writes z (fun x => (List.range (n x)).flatMap (F x)) := by
  obtain ⟨p, hp, he⟩ := hn
  obtain ⟨q, hq, hj⟩ := hf
  let body (s : Bits) (i : ℕ) := q (delimit (unary i) ++ s)
  have hi : IsPolyTime (fun s : Bits => unary (firstFrame s).length) := by
    obtain ⟨w, hw, hw'⟩ := (show Writes (fun s : Bits => s) firstFrame from
      ⟨_, polyFirstFrame, fun _ => rfl⟩).len
    exact (funext hw') ▸ hw
  have hbody : IsPolyTime fun s => body (afterFrame s) (firstFrame s).length :=
    (polyPack hi polyAfterFrame).comp hq
  obtain ⟨w, hw, hw'⟩ := (show Writes (fun s : Bits => s) p from ⟨_, hp, fun _ => rfl⟩).len
  have hsize : IsPolyTime fun s => List.replicate (p s).length false := (funext hw') ▸ hw
  refine ⟨_, polyFlatMapRange (n := fun s => (p s).length) (f := body) hsize hbody, ?_⟩
  intro x
  simp only [he, unary, List.length_replicate]
  exact List.flatMap_congr fun i hi => hj ⟨x, i, List.mem_range.mp hi⟩

private theorem U.sub (ha : U z a) (hb : U z b) : U z (fun x => a x - b x) := by
  let F (x : X) (i : ℕ) : Bits := if i < b x then [] else [false]
  have hw := Writes.loop ha (F := F) (Writes.lt U.index (hb.up a) (.const []) (.const [false]))
  have h (s t : ℕ) : ((List.range s).flatMap fun i => if i < t then [] else [false]) =
      unary (s - t) := by
    induction s with
    | zero => simp [unary]
    | succ s ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      split
      · simp [unary, show s + 1 - t = 0 by omega, show s - t = 0 by omega]
      · rw [show s + 1 - t = s - t + 1 by omega]; simp [unary, List.replicate_add]
  simpa only [U, F, h] using hw

private theorem U.lt {c d : X → ℕ} (ha : U z a) (hb : U z b) (hc : U z c) (hd : U z d) :
    U z (fun x => if a x < b x then c x else d x) := by
  simpa only [U, apply_ite unary] using Writes.lt ha hb hc hd

private theorem U.eq {c d : X → ℕ} (ha : U z a) (hb : U z b) (hc : U z c) (hd : U z d) :
    U z (fun x => if a x = b x then c x else d x) := by
  simpa only [U, apply_ite unary] using Writes.eq ha hb hc hd

private def stream (l : List ℕ) := l.flatMap fun i => delimit (unary i)

private theorem stream_eq (l : List ℕ) : stream l = ((l.map unary).map delimit).flatten := by
  simp [stream, List.flatMap_def, Function.comp_def]

private theorem Writes.nth {s : X → List ℕ} (hs : Writes z (fun x => stream (s x)))
    (hi : U z n) (hlt : ∀ x, n x < (s x).length) : U z (fun x => (s x).getD (n x) 0) := by
  obtain ⟨q, hq, hj⟩ := hs
  obtain ⟨p, hp, he⟩ := hi.bin
  refine ⟨_, polyFrameAt hp hq, fun x => ?_⟩
  simp only [hj, he, stream_eq, frameAt, undelimitBlocks_flatten_delimit]
  simp only [List.getD_eq_getElem _ _ (hlt x)]
  simp [List.getElem?_eq_getElem (hlt x)]

private def frameCntStep (b x : Bool) : Bool × Bits :=
  if b then (false, []) else if x then (true, []) else (false, [false])

private theorem Writes.count {s : X → List ℕ} (hs : Writes z (fun x => stream (s x))) :
    U z (fun x => (s x).length) := by
  let run := scan frameCntStep (fun _ => []) false
  have hit (b t : Bits) : run (delimit b ++ t) = false :: run t := by
    induction b with
    | nil => rfl
    | cons a b ih => simpa [run, delimit, frameCntStep, scan] using ih
  have h (l : List ℕ) : run (stream l) = unary l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [show stream (a::l) = delimit (unary a) ++ stream l from rfl, hit, ih]
      simp [unary, List.replicate_succ]
  simpa only [h, U] using hs.post (show IsPolyTime run from polyScan _ _ _)

private theorem Writes.many (ha : U z a) (hf : Writes z f) :
    Writes z (fun x => (List.replicate (a x) (f x)).flatten) := by
  have hl := Writes.loop (F := fun x _ => f x) ha (hf.up _)
  simpa [List.flatMap_def, List.map_const'] using hl

private theorem U.cell (ha : U z a) : Writes z (fun x => delimit (unary (a x))) :=
  Writes.frame ha

end Time

private abbrev Input := ℕ × List (ℕ × ℕ)
private def src (x : Input) := encodeE x.1 x.2

private def unaryStep (_ : Unit) (b : Bool) : Unit × Bits :=
  ((), if b then [true, false] else [false])

private def endpoints (es : List (ℕ × ℕ)) := es.flatMap fun e => [e.1, e.2]

private theorem writes_src :
    Writes src (fun x => delimit (unary x.1) ++ stream (endpoints x.2)) := by
  let run := scan unaryStep (fun _ => []) ()
  have cell (a : ℕ) (t : Bits) : run (List.replicate a true ++ false::t) =
      delimit (unary a) ++ run t := by
    induction a with
    | zero => rfl
    | succ n ih => simpa [run, List.replicate_succ, unaryStep, unary, scan, delimit] using ih
  refine ⟨_, show IsPolyTime run from polyScan _ _ _, ?_⟩
  rintro ⟨n, es⟩
  dsimp only [src, encodeE]
  rw [cell]; congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, cell]
    rw [ih]; simp [endpoints, stream]

private theorem u_n : U src (fun x => x.1) := by
  unfold U
  simpa only [firstFrame_delimit] using writes_src.post polyFirstFrame

private theorem u_end : Writes src (fun x => stream (endpoints x.2)) := by
  simpa only [afterFrame_delimit] using writes_src.post polyAfterFrame

private theorem u_m : U src (fun x => x.2.length) := by
  let step (keep b : Bool) : Bool × Bits :=
    if b then (keep, []) else (!keep, if keep then [false] else [])
  let run := scan step (fun _ => [])
  have cell (a : ℕ) (t : Bits) (keep : Bool) :
      run keep (List.replicate a true ++ false::t) =
        (if keep then [false] else []) ++ run (!keep) t := by
    induction a with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, run, step, scan] using ih
  refine ⟨_, show IsPolyTime (run false) from polyScan _ _ _, ?_⟩
  rintro ⟨n, es⟩
  dsimp only [src, encodeE]
  rw [cell]
  simp only [Bool.false_eq_true, ite_false, List.nil_append, Bool.not_false]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, cell,
      Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true, ih]
    simp [unary, List.replicate_succ]

private theorem endpoints_spec (es : List (ℕ × ℕ)) : (endpoints es).length = 2 * es.length ∧
    ∀ i < es.length, (endpoints es).getD (2 * i) 0 = (es.getD i (0, 0)).1 ∧
      (endpoints es).getD (2 * i + 1) 0 = (es.getD i (0, 0)).2 := by
  induction es with
  | nil => simp [endpoints]
  | cons e es ih =>
    change (e.1::e.2::endpoints es).length = _ ∧ _
    constructor
    · simp [ih.1]; omega
    rintro (_ | i) hi
    · exact ⟨rfl, rfl⟩
    · rw [Nat.mul_succ]; exact ih.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem U.digit {X : Type} {z : X → Bits} {q a b c d e : X → ℕ}
    (hq : U z q) (ha : U z a) (hb : U z b) (hc : U z c) (hd : U z d) (he : U z e) :
    U z (fun x => binVal (q x) (a x) (b x) (c x) (d x) (e x)) := by
  have r := (U.const 4).mul hq
  have r2 := r.mul r
  have r3 := r2.mul r
  simp only [binVal, pow_succ, pow_zero, Nat.one_mul]
  exact ((((ha.mul ((U.const 9).mul r3)).add (hb.mul ((U.const 9).mul r2))).add
    (hc.mul ((U.const 9).mul r))).add (hd.mul (.const 9))).add he

private def Q (x : Input) := (4 * x.1 + 1) * x.2.length
private def cutAt (x : Input) := 3 * x.1 * x.2.length
private abbrev Vtx (x : Input) := x.1
private abbrev Arcs (x : Input) := x.2.length
private abbrev Ctx := more src Vtx
private abbrev Grid := more Ctx (fun x => Arcs x.1)

private theorem u_q : U src Q := (((U.const 4).mul u_n).add (.const 1)).mul u_m
private theorem u_cut : U src cutAt := ((U.const 3).mul u_n).mul u_m

private theorem write_x : Writes src (fun x => stream (xItems (Q x) (cutAt x))) := by
  simp only [stream, xItems, List.flatMap_assoc]
  apply Writes.loop u_q
  have k := U.index (z := src) (n := Q)
  have q := u_q.up Q
  have base := (q.sub (.const 1)).sub k
  have a := (q.digit (.const 1) (.const 0) (.const 0) base (.const 2)).cell
  have b := (q.digit (.const 1) (.const 0) (.const 0) base (.const 1)).cell
  simp only [apply_ite (fun l : List ℕ => l.flatMap (fun i => delimit (unary i))),
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact Writes.lt k (u_cut.up Q) (a.append b) (a.append (b.append b))

private theorem write_y : Writes src (fun x => stream (yItems (Q x) (cutAt x))) := by
  simp only [stream, yItems, List.flatMap_assoc]
  apply Writes.loop u_q
  have k := U.index (z := src) (n := Q)
  have q := u_q.up Q
  have base := (q.sub (.const 1)).sub k
  have a := (q.digit (.const 4) (.const 0) base (.const 0) (.const 2)).cell
  have b := (q.digit (.const 4) (.const 0) base (.const 0) (.const 1)).cell
  simp only [apply_ite (fun l : List ℕ => l.flatMap (fun i => delimit (unary i))),
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact Writes.lt k (u_cut.up Q) (a.append b) (a.append (b.append b))

private theorem write_z : Writes src (fun x => stream (zItems (Q x) (cutAt x))) := by
  simp only [stream, zItems, List.flatMap_assoc]
  apply Writes.loop u_q
  have k := U.index (z := src) (n := Q)
  have q := u_q.up Q
  have base := (q.sub (.const 1)).sub k
  have a := (q.digit (.const 16) base (.const 0) (.const 0) (.const 0)).cell
  have b := (q.digit (.const 16) base (.const 0) (.const 0) (.const 2)).cell
  simp only [apply_ite (fun l : List ℕ => l.flatMap (fun i => delimit (unary i))),
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact Writes.lt k (u_cut.up Q) (a.append b) (a.append (b.append b))

private def valueStream (q : ℕ) (ts : List (ℕ × ℕ × ℕ)) := stream (tItems q ts)

private theorem write_free (c : ℕ) : Writes src (fun x =>
    valueStream (Q x) (freeTriples x.1 x.2.length c)) := by
  simp only [valueStream, stream, tItems, freeTriples, List.flatMap_map]
  apply Writes.loop u_m
  have n := u_n.up Arcs
  have z := (u_cut.up Arcs).add (U.index.mul (n.add (.const 1)))
  exact ((u_q.up Arcs).digit (.const 64) (z.add n) (z.add (.const c))
    (z.add (.const 2)) (.const 1)).cell

private theorem grid_n : U Grid (fun y => y.1.1.1) := (u_n.up Vtx).up _
private theorem grid_v : U Grid (fun y => y.1.2.val) := U.index.up _
private theorem grid_e : U Grid (fun y => y.2.val) := U.index
private theorem grid_q : U Grid (fun y => Q y.1.1) := (u_q.up Vtx).up _
private theorem grid_z : U Grid (fun y => cutAt y.1.1 + y.2.val * (y.1.1.1 + 1)) :=
  ((u_cut.up Vtx).up _).add (grid_e.mul (grid_n.add (.const 1)))
private theorem grid_x (c : ℕ) : U Grid (fun y => 3 * (y.2.val * y.1.1.1 + y.1.2.val) + c) :=
  ((U.const 3).mul ((grid_e.mul grid_n).add grid_v)).add (.const c)

private theorem write_pass (c : ℕ) : Writes src (fun x =>
    valueStream (Q x) (passTriples x.1 x.2.length c)) := by
  simp only [valueStream, stream, tItems, passTriples, List.flatMap_map, List.flatMap_assoc]
  apply Writes.loop u_n
  apply Writes.loop (u_m.up Vtx)
  exact (grid_q.digit (.const 64) (grid_z.add grid_v) (grid_x c) (grid_x c) (.const 1)).cell

private theorem write_abs (c : ℕ) : Writes src (fun x =>
    valueStream (Q x) (absorbTriples x.1 x.2.length c)) := by
  simp only [valueStream, stream, tItems, absorbTriples, List.flatMap_map, List.flatMap_assoc]
  apply Writes.loop u_n
  apply Writes.loop (u_m.up Vtx)
  have m : U Grid (fun y => y.1.1.2.length) := (u_m.up Vtx).up _
  have cyc : U Grid (fun y => (y.2.val + 1) % y.1.1.2.length) := by
    have h := (grid_e.add (.const 1)).lt m (grid_e.add (.const 1)) (.const 0)
    convert h using 1
    funext y
    have hy : y.2.val < y.1.1.2.length := y.2.isLt
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show y.2.val + 1 = y.1.1.2.length by omega, Nat.mod_self]
  have j := ((U.const 3).mul ((cyc.mul grid_n).add grid_v)).add (.const c)
  exact (grid_q.digit (.const 64) (grid_x c) j (grid_x c) (.const 1)).cell

private theorem write_port (c : ℕ) : Writes src (fun x =>
    valueStream (Q x) (portTriples x.1 x.2 c)) := by
  simp only [valueStream, stream, tItems, portTriples, List.flatMap_map, List.flatMap_assoc]
  apply Writes.loop u_n
  apply Writes.loop (u_m.up Vtx)
  have ep : Writes Grid (fun y => stream (endpoints y.1.1.2)) := (u_end.up Vtx).up _
  have u : U Grid (fun y => (y.1.1.2.getD y.2.val (0, 0)).1) := by
    have h := ep.nth ((U.const 2).mul grid_e) (by
      intro y; rw [(endpoints_spec _).1]; exact Nat.mul_lt_mul_of_pos_left y.2.isLt (by decide))
    convert h using 1
    funext y; exact ((endpoints_spec _).2 y.2.val y.2.isLt).1.symm
  have v : U Grid (fun y => (y.1.1.2.getD y.2.val (0, 0)).2) := by
    have h := ep.nth (((U.const 2).mul grid_e).add (.const 1)) (by
      intro y; rw [(endpoints_spec _).1]; have : y.2.val < y.1.1.2.length := y.2.isLt; omega)
    convert h using 1
    funext y; exact ((endpoints_spec _).2 y.2.val y.2.isLt).2.symm
  have r := (grid_v.sub (u.lt grid_v (.const 1) (.const 0))).sub (v.lt grid_v (.const 1) (.const 0))
  have w := (grid_z.add (.const 3)).add r
  have a := grid_z.add (.const c)
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, dummyRank, ite_self]
  exact (grid_q.digit (.const 64) (grid_x c)
    (grid_v.eq u a (grid_v.eq v a w))
    (grid_v.eq u grid_z (grid_v.eq v (grid_z.add (.const 1)) w)) (.const 1)).cell

private theorem u_items : Writes src (fun x => stream (colorItems x.1 x.2)) := by
  have ap (l t : List ℕ) : stream (l ++ t) = stream l ++ stream t := by simp [stream]
  simp only [colorItems, fourBinItems, colorTriples, ap, show ∀ q l t,
      tItems q (l ++ t) = tItems q l ++ tItems q t from fun q l t => List.map_append]
  repeat' apply Writes.append
  all_goals first | exact write_x | exact write_y | exact write_z | apply write_free |
    apply write_pass | apply write_abs | apply write_port

-- Vertex numbers are positions in the enumeration, starting at zero.
private theorem number_pos {A : Type} [Fintype A] [Enumeration A] (x : A) (l r : List A)
    (h : elems A = l ++ x::r) : (number A x).val = l.length := by
  have hl : l.length < (elems A).length := by rw [h]; simp
  have hx : (number A).symm ⟨l.length, hl⟩ = x := by
    change (elems A)[l.length] = x
    simp [h, List.getElem_append_right]
  rw [← hx, Equiv.apply_symm_apply]

private theorem number_none {A : Type} [Fintype A] [Enumeration A] :
    (number (Option A) none).val = 0 := number_pos _ [] ((elems A).map some) rfl

private theorem number_some {A : Type} [Fintype A] [Enumeration A] (x : A) :
    (number (Option A) (some x)).val = (number A x).val + 1 := by
  obtain ⟨l, r, h⟩ := List.append_of_mem (elems_mem x)
  rw [number_pos x l r h, number_pos _ (none :: l.map some) (r.map some) (by
    change none :: (elems A).map some = _
    rw [h, List.map_append, List.map_cons]; rfl)]
  simp

private theorem number_inl {A B : Type} [Fintype A] [Enumeration A] [Fintype B] [Enumeration B]
    (x : A) : (number (A ⊕ B) (.inl x)).val = (number A x).val := by
  obtain ⟨l, r, h⟩ := List.append_of_mem (elems_mem x)
  rw [number_pos x l r h, number_pos _ (l.map .inl) (r.map .inl ++ (elems B).map .inr) (by
    change (elems A).map Sum.inl ++ (elems B).map Sum.inr = _
    simp [h])]
  simp

private theorem number_inr {A B : Type} [Fintype A] [Enumeration A] [Fintype B] [Enumeration B]
    (x : B) : (number (A ⊕ B) (.inr x)).val = Fintype.card A + (number B x).val := by
  obtain ⟨l, r, h⟩ := List.append_of_mem (elems_mem x)
  rw [number_pos x l r h, number_pos _ ((elems A).map .inl ++ l.map .inr) (r.map .inr) (by
    change (elems A).map Sum.inl ++ (elems B).map Sum.inr = _
    simp [h])]
  simp [elems_length]

private theorem number_fin {n : ℕ} (i : Fin n) : (number (Fin n) i).val = i.val := by
  have h : (number (Fin n)).symm ⟨i.val, by simpa only [elems_length, Fintype.card_fin]
    using i.isLt⟩ = i := by
    change (List.finRange n)[i.val]'(by simp) = i
    simp
  exact congrArg Fin.val ((Equiv.eq_symm_apply _).mp h.symm)

private theorem number_pair {A B : Type} [Fintype A] [Enumeration A] [Fintype B] [Enumeration B]
    (x : A) (y : B) : (number (Σ _ : A, B) ⟨x, y⟩).val =
      (number A x).val * Fintype.card B + (number B y).val := by
  obtain ⟨l, r, h⟩ := List.append_of_mem (elems_mem x)
  obtain ⟨u, v, k⟩ := List.append_of_mem (elems_mem y)
  let row (a : A) : List (Σ _ : A, B) := (elems B).map (Sigma.mk a)
  rw [number_pos x l r h, number_pos y u v k,
    number_pos _ (l.flatMap row ++ u.map (Sigma.mk x)) (v.map (Sigma.mk x) ++ r.flatMap row) (by
      change (elems A).flatMap row = _
      simp only [h, List.flatMap_append, List.flatMap_cons, row, k, List.map_append,
        List.map_cons, List.append_assoc, List.cons_append])]
  simp [row, List.length_flatMap, elems_length, List.map_const']

private def hubNo {m : ℕ} : Row m → ℕ
  | none => 0
  | some i => i.val + 1

private def colNo {p w : ℕ} : Fin p ⊕ Fin w → ℕ
  | .inl j => j.val
  | .inr k => p + k.val

private theorem parent_hub {m : ℕ} {C : Type} [Fintype C] [Enumeration C] (d : Row m → C → ℕ)
    (r : Row m) : (number (Vertex d) (hub d r)).val = hubNo r := by
  cases r <;> simp only [hub, hubNo, number_none, number_some, number_inl, number_fin]

private theorem parent_center (p B : ℕ) (a : List ℕ) (r : Row a.length) (c : Col a.length p B) :
    (number (Vertex (load p B a)) (center (load p B a) r c)).val =
      a.length + (hubNo r * (p + width a.length p B) + colNo c) + 1 := by
  have hh : (number (Row a.length) r).val = hubNo r := by
    cases r <;> simp only [hubNo, number_none, number_some, number_fin]
  cases c <;> simp only [center, number_some, number_inr, number_inl, number_pair, hh,
    Fintype.card_sum, Fintype.card_fin, number_fin, colNo]

-- Entry i is the number of the parent of vertex i + 1.
private noncomputable def parents {m : ℕ} {C : Type} [Fintype C] [Enumeration C]
    (d : Row m → C → ℕ) := (elems (Edge d)).map (fun e => (number (Vertex d) (parent d e)).val)

private def attach (ps : List ℕ) : List (ℕ × ℕ) :=
  (List.range ps.length).map fun i => (ps.getD i 0, i + 1)

private theorem tree_flat {m : ℕ} {C : Type} [Fintype C] [Enumeration C] (d : Row m → C → ℕ) :
    tree d = ((parents d).length + 1, attach (parents d), m + 1 + Fintype.card C) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [tree, parents, elems_length, Vertex]
  · change (elems (Edge d)).map (serial d) = attach (parents d)
    apply List.ext_getElem (by simp [attach, parents])
    intro i hi hi'
    have h : i < (elems (Edge d)).length := by simpa using hi
    simp only [attach, List.getElem_map, List.getElem_range, serial, number_some]
    rw [List.getD_eq_getElem _ _ (show i < (parents d).length from by simpa [parents] using h)]
    simp only [parents, List.getElem_map, Prod.mk.injEq, true_and, Nat.add_left_inj]
    have he : (elems (Edge d))[i] = (number (Edge d)).symm ⟨i, h⟩ := rfl
    rw [he, Equiv.apply_symm_apply]
  · simp only [tree, Fintype.card_sum, Row, Fintype.card_option, Fintype.card_fin]

-- An encoded block of n copies of the same parent number.
private def block (n i : ℕ) := (List.replicate n (delimit (unary i))).flatten

private def rowTail (m p B r : ℕ) := (List.range (width m p B)).flatMap fun j =>
  block (filler m p B) (m + (r * (p + width m p B) + (p + j)) + 1)

private def topRow (m p B : ℕ) :=
  ((List.range p).flatMap fun j =>
    block (marker m p B + j) (m + (0 * (p + width m p B) + j) + 1)) ++ rowTail m p B 0

private def itemRow (m p B i x : ℕ) :=
  ((List.range p).flatMap fun j =>
    block (m + 1 + if j = 0 then weight p B x else 0)
      (m + ((i + 1) * (p + width m p B) + j) + 1)) ++ rowTail m p B (i + 1)

private def parentData (p B : ℕ) (a : List ℕ) :=
  let m := a.length
  let N := p + width m p B
  block m 0 ++ (block N 0 ++ (List.range m).flatMap (fun i => block N (i + 1))) ++
    (List.range m).flatMap (fun i => block i (i + 1)) ++ topRow m p B ++
    (List.range m).flatMap (fun i => itemRow m p B i (a.getD i 0))

private theorem vals_range (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intros; simp

private theorem on_fin (n : ℕ) (f : ℕ → Bits) :
    (elems (Fin n)).flatMap (fun i => f i.val) = (List.range n).flatMap f := by
  rw [← vals_range n, List.flatMap_map]; rfl

private theorem enum_sum_eq (A B : Type) [Fintype A] [Enumeration A] [Fintype B] [Enumeration B] :
    elems (A ⊕ B) = (elems A).map .inl ++ (elems B).map .inr := rfl

private theorem enum_sig_eq {A : Type} (B : A → Type) [Fintype A] [Enumeration A]
    [∀ x, Fintype (B x)] [∀ x, Enumeration (B x)] :
    elems (Σ x, B x) = (elems A).flatMap fun i => (elems (B i)).map (Sigma.mk i) := rfl

private theorem enum_rows (m : ℕ) : elems (Row m) = none :: (elems (Fin m)).map some := rfl

private theorem repeat_block {A : Type} [Fintype A] [Enumeration A] (i : ℕ) :
    ((elems A).flatMap fun _ => delimit (unary i)) = block (Fintype.card A) i := by
  simp only [List.flatMap_def, List.map_const', elems_length, block]

private theorem leaf_data (p B : ℕ) (a : List ℕ) (r : Row a.length) :
    ((elems (Col a.length p B)).flatMap fun c => block (load p B a r c)
      (a.length + (hubNo r * (p + width a.length p B) + colNo c) + 1)) =
    match r with
    | none => topRow a.length p B
    | some i => itemRow a.length p B i.val (a.getD i.val 0) := by
  cases r with
  | none =>
    simp only [Col, enum_sum_eq, List.flatMap_append, List.flatMap_map, load, hubNo, colNo,
      topRow, rowTail]
    exact congrArg₂ List.append (on_fin p (fun j => block (marker a.length p B + j)
      (a.length + (0 * (p + width a.length p B) + j) + 1))) (on_fin _ (fun j =>
        block (filler a.length p B) (a.length + (0 * (p + width a.length p B) + (p + j)) + 1)))
  | some i =>
    simp only [Col, enum_sum_eq, List.flatMap_append, List.flatMap_map, load, hubNo, colNo,
      itemRow, rowTail, List.getD_eq_getElem _ _ i.isLt, List.get_eq_getElem]
    exact congrArg₂ List.append (on_fin p (fun j =>
      block (a.length + 1 + if j = 0 then weight p B a[i.val] else 0)
        (a.length + ((i.val + 1) * (p + width a.length p B) + j) + 1))) (on_fin _ (fun j =>
        block (filler a.length p B)
          (a.length + ((i.val + 1) * (p + width a.length p B) + (p + j)) + 1)))

private theorem parent_data (p B : ℕ) (a : List ℕ) :
    stream (parents (load p B a)) = parentData p B a := by
  let m := a.length
  let N := p + width m p B
  unfold stream parents Edge
  rw [enum_sum_eq, enum_sum_eq, enum_sum_eq]
  simp only [enum_sig_eq, List.flatMap_append, List.flatMap_map, List.flatMap_assoc,
    parent, parent_hub, parent_center, number_none, repeat_block,
    Fintype.card_fin, Fintype.card_sum]
  simp only [leaf_data]
  rw [enum_rows]
  simp only [List.flatMap_cons, List.flatMap_map, hubNo, parentData, List.append_assoc]
  rw [on_fin m (fun i => block N (i + 1)), on_fin m (fun i => block i (i + 1)),
    on_fin m (fun i => itemRow m p B i (a.getD i 0))]

section Encoding
variable {X : Type} {z : X → Bits} {m p B r a : X → ℕ}

private theorem U.block (hm : U z m) (ha : U z a) :
    Writes z (fun x => block (m x) (a x)) := Writes.many hm ha.cell

private theorem U.scaled (hp : U z p) (hb : U z B) :
    U z (fun x => scaled (p x) (B x)) :=
  (hp.add (.const 1)).mul (hb.add ((U.const 4).mul (hb.add (.const 1))))

private theorem U.filler (hm : U z m) (hp : U z p) (hb : U z B) :
    U z (fun x => filler (m x) (p x) (B x)) :=
  (hm.add (.const 1)).add (((hp.scaled hb).add hp).add (.const 1))

private theorem U.width (hm : U z m) (hp : U z p) (hb : U z B) :
    U z (fun x => width (m x) (p x) (B x)) :=
  ((U.const 2).mul ((hm.add (.const 1)).mul (hm.filler hp hb))).add (.const 1)

private theorem U.marker (hm : U z m) (hp : U z p) (hb : U z B) :
    U z (fun x => marker (m x) (p x) (B x)) :=
  (hm.width hp hb).sub ((hm.mul (hm.add (.const 1))).add (hp.scaled hb))

private theorem encTail (hm : U z m) (hp : U z p) (hb : U z B) (hr : U z r) :
    Writes z (fun x => rowTail (m x) (p x) (B x) (r x)) := by
  have hw := hm.width hp hb
  unfold rowTail
  apply Writes.loop hw
  exact ((hm.filler hp hb).up _).block (((hm.up _).add
    (((hr.mul (hp.add hw)).up _).add ((hp.up _).add U.index))).add (.const 1))

private theorem encTop (hm : U z m) (hp : U z p) (hb : U z B) :
    Writes z (fun x => topRow (m x) (p x) (B x)) := by
  unfold topRow
  refine Writes.append ?_ (encTail hm hp hb (.const 0))
  apply Writes.loop hp
  simp only [Nat.zero_mul, Nat.zero_add]
  exact (((hm.marker hp hb).up p).add U.index).block (((hm.up p).add U.index).add (.const 1))

private theorem encItem (hm : U z m) (hp : U z p) (hb : U z B) (hr : U z r) (ha : U z a) :
    Writes z (fun x => itemRow (m x) (p x) (B x) (r x) (a x)) := by
  have hi := hr.add (.const 1)
  have hw := (hp.add (.const 1)).mul (ha.add (hb.add (.const 1)))
  have off := hi.mul (hp.add (hm.width hp hb))
  unfold itemRow
  refine Writes.append ?_ (encTail hm hp hb hi)
  apply Writes.loop hp
  have k := U.index (z := z) (n := p)
  exact (((hm.add (.const 1)).up p).add (k.eq (.const 0) (hw.up p) (.const 0))).block
    (((hm.up p).add ((off.up p).add k)).add (.const 1))

private theorem encParents {l : X → List ℕ} (hp : U z p) (hb : U z B)
    (hl : Writes z (fun x => stream (l x))) :
    Writes z (fun x => parentData (p x) (B x) (l x)) := by
  have hm := hl.count
  have hN := hp.add (hm.width hp hb)
  have k := U.index (z := z) (n := fun x => (l x).length)
  have h := k.add (.const 1)
  unfold parentData
  refine Writes.append (Writes.append (Writes.append (Writes.append (hm.block (.const 0))
    (Writes.append (hN.block (.const 0)) ?_)) ?_) (encTop hm hp hb)) ?_
  · apply Writes.loop hm
    exact (hN.up _).block h
  · apply Writes.loop hm
    exact k.block h
  · apply Writes.loop hm
    exact encItem (hm.up _) (hp.up _) (hb.up _) k ((hl.up _).nth k (fun y => y.2.isLt))

private theorem encAttach {l : X → List ℕ} (hl : Writes z (fun x => stream (l x))) :
    Writes z (fun x => bitEncode (attach (l x))) := by
  have h (ps : List ℕ) : bitEncode (attach ps) = (List.range ps.length).flatMap fun i =>
      delimit (delimit (encodeNat (ps.getD i 0)) ++ encodeNat (i + 1)) := by
    simp only [attach, bitEncode, BitstringEncoding.toEncoding, List.flatMap_def, List.map_map,
      Function.comp_def]
    rfl
  simp only [h]
  apply Writes.loop hl.count
  have k := U.index (z := z) (n := fun x => (l x).length)
  have par := (hl.up _).nth k (fun y => y.2.isLt)
  exact (par.bin.frame.append (k.add (.const 1)).bin).frame

private theorem encInstance {l : X → List ℕ} (hp : U z p) (hb : U z B)
    (hl : Writes z (fun x => stream (l x))) :
    Writes z (fun x => bitEncode (tree (load (p x) (B x) (l x)))) := by
  have par : Writes z (fun x => stream (parents (load (p x) (B x) (l x)))) := by
    simp only [parent_data]; exact encParents hp hb hl
  have k := (hl.count.add (.const 1)).add (hp.add (hl.count.width hp hb))
  simp only [tree_flat, Fintype.card_sum, Fintype.card_fin]
  exact (par.count.add (.const 1)).bin.frame.append ((encAttach par).frame.append k.bin)

end Encoding

private theorem encode_tree : ∃ encTree : List Bool → List Bool, IsPolyTime encTree ∧
    ∀ n es, encTree (encodeE n es) = bitEncode (treeInst n es) := by
  have hB : U src (fun x => cap x.1 x.2.length) := by
    have q := u_q.sub (.const 1)
    exact u_q.digit (.const 85) q q q (.const 5)
  have hp : U src (fun x => bins x.1 x.2.length) :=
    (((U.const 9).mul u_n).add (.const 3)).mul u_m
  obtain ⟨w, hw, he⟩ := encInstance hp hB u_items
  exact ⟨w, hw, fun n es => he (n, es)⟩

private theorem reduceCol_good (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ 1 ≤ es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    refine ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], ?_, by decide, by decide,
      by decide⟩
    rw [reduceCol, h]; rfl
  | some φ =>
    have hg := colGood_colSt φ
    refine ⟨_, (colSt φ).em.reverse, ?_, hg.three_le, ?_,
      fun e he => hg.em_lt e (List.mem_reverse.mp he)⟩
    · rw [reduceCol, h]; rfl
    · rw [List.length_reverse]
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem hg.palette.1)

/-- **SAT reduces to ACHROMATIC NUMBER OF TREES.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT5]; Cairnie and Edwards
(1997). -/
public theorem satDec_polyManyOneRed_achromaticNumberTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec achromaticNumberTreesDec := by
  obtain ⟨f, hf, henc⟩ := encode_tree
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hred, hn, hm, he⟩ := reduceCol_good x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hred, henc,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [achromaticNumberTreesDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hwf : WellFormed (treeInst n es) := tree_wellFormed _
  have hiff := colorable_iff_feasible n es hn hm he
  exact ⟨fun ⟨_, hc⟩ => ⟨hwf, hiff.1 hc⟩,
    fun ⟨_, hf⟩ => ⟨fun e h => ⟨(he e h).1, (he e h).2.1⟩, hiff.2 hf⟩⟩

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees
