/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionCalculus
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Monotone.Basic

/-!
# Infinite Ramsey theorem

The proof is by induction on the size of the finite subsets. At each step of the
successor case we pick a point and thin the remaining infinite set so that adding
that point to a subset of the previous arity always gives the same color.

## Corollaries

`Set.Infinite.exists_infinite_homogeneous_forall` applies `MetaMathlibExt.infinite_ramsey`
repeatedly: finitely many colorings, of possibly different arities and with possibly different
finite palettes, have a common infinite homogeneous subset.
`Set.Infinite.exists_strictMono_homogeneous` is the sequence form used to extract
order-indiscernible sequences by compactness: for finitely many colorings of the strictly
increasing tuples of natural numbers there is a strictly increasing `g : ℕ → ℕ`, with values in a
given infinite set, such that each coloring takes one value on all tuples `g ∘ t` with `t`
strictly increasing.
-/

namespace MetaMathlibExt

/-- For a coloring of all finite subsets with a finite palette and any infinite set `X`,
there is an infinite `Y ⊆ X` on which all `k`-element subsets have the same color. At `k = 0`,
the only such finite subset is `∅`, so `Y = X` works. The positive-arity case is the infinite
Ramsey theorem (R. Diestel, *Graph Theory*, 5th ed., Springer, 2017, §9.1, Theorem 9.1.2). -/
public theorem infinite_ramsey {α ι : Type*} [Finite ι] {X : Set α} (hX : X.Infinite)
    (k : ℕ) (χ : Finset α → ι) :
    ∃ Y ⊆ X, Y.Infinite ∧ ∃ c, IsHomogeneousFor k χ Y c := by
  classical
  induction k generalizing X χ with
  | zero =>
    refine ⟨X, Set.Subset.rfl, hX, χ ∅, ?_⟩
    intro s hs _
    rw [Finset.card_eq_zero.mp hs]
  | succ k ih =>
    let State := {U : Set α // U.Infinite ∧ U ⊆ X}
    have step (U : State) :
        ∃ x ∈ U.val, ∃ V : State, V.val ⊆ U.val \ {x} ∧ ∃ c : ι,
          IsHomogeneousFor k (fun s ↦ χ (insert x s)) V.val c := by
      obtain ⟨x, hx⟩ := U.property.1.nonempty
      obtain ⟨V, hVU, hV, c, hc⟩ :=
        ih (U.property.1.sdiff (Set.finite_singleton x)) (fun s ↦ χ (insert x s))
      exact ⟨x, hx, ⟨V, hV, fun _ hy ↦ U.property.2 (hVU hy).1⟩, hVU, c, hc⟩
    choose x hx next hnext col hcol using step
    -- The next set excludes the current point; all later points lie in that next set.
    let chain : ℕ → State := Nat.rec ⟨X, hX, Set.Subset.rfl⟩ (fun _ U ↦ next U)
    let A (m : ℕ) : Set α := (chain m).val
    let point (m : ℕ) : α := x (chain m)
    have hA : Antitone A := antitone_nat_of_succ_le fun m _ h ↦ (hnext (chain m) h).1
    have hlt {m l : ℕ} (h : m < l) : point m ≠ point l := by
      have hm : point l ∈ A (m + 1) := hA (Nat.succ_le_of_lt h) (hx (chain l))
      exact fun e ↦ (hnext (chain m) hm).2 (Set.mem_singleton_iff.mpr e.symm)
    have hinj : Function.Injective point := by
      intro m l h
      rcases lt_trichotomy m l with hml | rfl | hlm
      · exact (hlt hml h).elim
      · rfl
      · exact (hlt hlm h.symm).elim
    let color (m : ℕ) : ι := col (chain m)
    obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber color
    let I : Set ℕ := color ⁻¹' {c}
    have hI : I.Infinite := Set.infinite_coe_iff.mp hc
    refine ⟨point '' I, ?_, hI.image hinj.injOn, c, ?_⟩
    · rintro _ ⟨m, _, rfl⟩
      exact (chain m).property.2 (hx (chain m))
    · intro s hcard hs
      have hex : ∃ m, m ∈ I ∧ point m ∈ s := by
        have hpos : 0 < s.card := by rw [hcard]; exact Nat.succ_pos k
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        obtain ⟨m, hm, rfl⟩ := hs ha
        exact ⟨m, hm, ha⟩
      -- The least index of this subset gives its color; the other points lie in its tail.
      let m := Nat.find hex
      have hm := Nat.find_spec hex
      have htail : (↑(s.erase (point m)) : Set α) ⊆ A (m + 1) := by
        intro y hy
        obtain ⟨hne, hys⟩ := Finset.mem_erase.mp hy
        obtain ⟨l, hl, rfl⟩ := hs hys
        have hml : m < l := lt_of_le_of_ne (Nat.find_min' hex ⟨hl, hys⟩)
          (fun e ↦ hne (congrArg point e.symm))
        exact hA (Nat.succ_le_of_lt hml) (hx (chain l))
      have herase : (s.erase (point m)).card = k :=
        Nat.add_right_cancel ((Finset.card_erase_add_one hm.2).trans hcard)
      calc
        χ s = χ (insert (point m) (s.erase (point m))) :=
          congrArg χ (Finset.insert_erase hm.2).symm
        _ = color m := hcol (chain m) _ herase htail
        _ = c := hm.1

/-- For a finite coloring defined only on the `k`-element subsets of an infinite set `X`,
there is an infinite `Y ⊆ X` on whose `k`-element subsets the coloring is constant.

For positive `k` this is the formulation in R. Diestel, *Graph Theory*, 5th ed., Springer,
2017, §9.1, Theorem 9.1.2. For `k = 0`, only the empty subset is colored. -/
public theorem infinite_ramsey_subsets {α ι : Type*} [Finite ι] {X : Set α} (hX : X.Infinite)
    {k : ℕ} (χ : {s : Finset α // s.card = k ∧ (↑s : Set α) ⊆ X} → ι) :
    ∃ Y : Set α, Y ⊆ X ∧ Y.Infinite ∧ ∃ c : ι, ∀ s, (↑s.1 : Set α) ⊆ Y → χ s = c := by
  classical
  obtain ⟨s₀, hs₀X, hs₀card⟩ := hX.exists_subset_card_eq k
  let extend (s : Finset α) : ι :=
    if hs : s.card = k ∧ (↑s : Set α) ⊆ X then χ ⟨s, hs⟩
    else χ ⟨s₀, hs₀card, hs₀X⟩
  obtain ⟨Y, hYX, hY, c, hc⟩ := infinite_ramsey hX k extend
  refine ⟨Y, hYX, hY, c, ?_⟩
  intro s hs
  simpa only [extend, dite_eq_left s.property] using hc s.val s.property.1 hs

end MetaMathlibExt

/-- Finitely many colorings `c j`, `j ∈ I`, of the `n j`-element subsets with finite palettes
have a common infinite homogeneous subset of the infinite set `S`. -/
private theorem Set.Infinite.exists_infinite_homogeneous_finset {ι β : Type*} {α : ι → Type*}
    [∀ j, Finite (α j)] {S : Set β} (hS : S.Infinite) (I : Finset ι) (n : ι → ℕ)
    (c : ∀ j, Finset β → α j) :
    ∃ H ⊆ S, H.Infinite ∧
      ∀ j ∈ I, ∃ i, ∀ s : Finset β, ↑s ⊆ H → s.card = n j → c j s = i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨S, Set.Subset.rfl, hS, by simp⟩
  | insert j I _ ih =>
    obtain ⟨H, hHS, hH, hI⟩ := ih
    obtain ⟨H', hH'H, hH', i, hi⟩ := MetaMathlibExt.infinite_ramsey hH (n j) (c j)
    refine ⟨H', hH'H.trans hHS, hH', fun j' hj' => ?_⟩
    rcases Finset.mem_insert.1 hj' with rfl | hj'
    · exact ⟨i, fun s hs hcard => hi s hcard hs⟩
    · obtain ⟨i', hi'⟩ := hI j' hj'
      exact ⟨i', fun s hs => hi' s (hs.trans hH'H)⟩

/-- **Infinite Ramsey theorem** for a finite family of colorings: colorings `c j` of the
`n j`-element subsets with finite palettes `α j` have a common infinite homogeneous subset of
the infinite set `S`. -/
public theorem Set.Infinite.exists_infinite_homogeneous_forall {ι β : Type*} [Finite ι]
    {α : ι → Type*} [∀ j, Finite (α j)] {S : Set β} (hS : S.Infinite) (n : ι → ℕ)
    (c : ∀ j, Finset β → α j) :
    ∃ H ⊆ S, H.Infinite ∧
      ∀ j, ∃ i, ∀ s : Finset β, ↑s ⊆ H → s.card = n j → c j s = i := by
  have := Fintype.ofFinite ι
  obtain ⟨H, hHS, hH, hI⟩ := hS.exists_infinite_homogeneous_finset Finset.univ n c
  exact ⟨H, hHS, hH, fun j => hI j (Finset.mem_univ j)⟩

/-- **Infinite Ramsey theorem**, sequence form: for a finite family of colorings `c j` of the
strictly increasing `n j`-tuples of natural numbers with finite palettes, there is a strictly
increasing `g : ℕ → ℕ` with values in the infinite set `S` such that, for each `j`, the color
`c j (g ∘ t)` is the same for every strictly increasing `t : Fin (n j) → ℕ`. -/
public theorem Set.Infinite.exists_strictMono_homogeneous {ι : Type*} [Finite ι]
    {α : ι → Type*} [∀ j, Finite (α j)] {S : Set ℕ} (hS : S.Infinite) (n : ι → ℕ)
    (c : ∀ j, (Fin (n j) → ℕ) → α j) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ k, g k ∈ S) ∧
      ∀ j, ∃ i, ∀ t : Fin (n j) → ℕ, StrictMono t → c j (g ∘ t) = i := by
  classical
  -- Color an `n j`-element set by the color of its increasing enumeration.
  let c' : ∀ j, Finset ℕ → Option (α j) := fun j s =>
    if h : s.card = n j then some (c j (s.orderEmbOfFin h)) else none
  obtain ⟨H, hHS, hH, hhom⟩ := hS.exists_infinite_homogeneous_forall n c'
  have hH' : (Set.ofPred (· ∈ H)).Infinite := hH
  set g := Nat.nth (· ∈ H)
  have hg : StrictMono g := Nat.nth_strictMono hH'
  have hgH : ∀ k, g k ∈ H := Nat.nth_mem_of_infinite hH'
  refine ⟨g, hg, fun k => hHS (hgH k), fun j => ?_⟩
  obtain ⟨i, hi⟩ := hhom j
  have key : ∀ t : Fin (n j) → ℕ, StrictMono t → some (c j (g ∘ t)) = i := by
    intro t ht
    have hf : StrictMono (g ∘ t) := hg.comp ht
    set s := Finset.univ.image (g ∘ t)
    have hcard : s.card = n j := by
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
    have hsH : ↑s ⊆ H := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact hgH _
    rw [← hi s hsH hcard]
    simp only [c', hcard, ↓reduceDIte]
    rw [← Finset.orderEmbOfFin_unique hcard (fun x => Finset.mem_image_of_mem _
      (Finset.mem_univ x)) hf]
  refine ⟨c j (g ∘ fun x => (x : ℕ)), fun t ht => Option.some_injective _ ?_⟩
  rw [key t ht, key _ Fin.val_strictMono]
