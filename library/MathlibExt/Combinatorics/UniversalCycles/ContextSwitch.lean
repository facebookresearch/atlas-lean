/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Glue
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Moving a pair of labels between arbitrary edge contexts

Recursively replace one differing position in both contexts by the same fresh vertex.
Their distance drops, both intermediate contexts meet fresh space, and the two end steps
are elementary corners. Distinct contexts on the path ensure disjoint boundary uses.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def sides {V : Type*} [DecidableEq V] (x y : V) (A B : Finset V) :=
  ({insert x A, insert y B} : Finset (Finset V))

private def Swaps {V : Type*} [DecidableEq V] (k : ℕ) (x y : V) (A B : Finset V) :=
  ∀ O : Finset V, ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ O) ∧
    HasCyclePartition k (T ∪ sides x y A B) ∧ HasCyclePartition k (T ∪ sides y x A B)

private theorem adjacent {V : Type*} [Infinite V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (C : Finset V) (hC : C.card = k - 2) {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y)
    (ha : a ∉ C) (hb : b ∉ C) (hx : x ∉ insert a (insert b C)) (hy : y ∉ insert a (insert b C)) :
    Swaps k x y (insert a C) (insert b C) := by
  classical
  intro O
  let L : Bool ↪ V := ⟨fun i ↦ if i then y else x, by
    intro i j he; cases i <;> cases j <;> simp_all [ne_comm]⟩
  let R : Bool ↪ V := ⟨fun i ↦ if i then b else a, by
    intro i j he; cases i <;> cases j <;> simp_all [ne_comm]⟩
  let W := O ∪ insert x (insert y (insert a (insert b C)))
  have hx' : x ∉ C := fun h ↦ hx (by simp [h])
  have hy' : y ∉ C := fun h ↦ hy (by simp [h])
  have l₀ : L false = x := rfl
  have l₁ : L true = y := rfl
  have r₀ : R false = a := rfl
  have r₁ : R true = b := rfl
  obtain ⟨T, hnew, h1, h2⟩ := fresh_exclusive_corner hk C W hC
    (fun v hv ↦ by simp [W, hv]) L R
    (fun i ↦ by cases i <;> simp_all [W]) (fun i ↦ by cases i <;> simp_all [W])
    (fun i j ↦ by cases i <;> cases j <;> simp_all)
  refine ⟨T, fun e he ↦ ?_, h1, ?_⟩
  · obtain ⟨v, hv, hn⟩ := hnew e he
    exact ⟨v, hv, fun h ↦ hn (Finset.mem_union_left _ h)⟩
  · change HasCyclePartition k (T ∪ {insert x (insert b C), insert y (insert a C)}) at h2
    rwa [Finset.pair_comm (insert x (insert b C))] at h2

private theorem three {V : Type*} [DecidableEq V] {k : ℕ} {x y : V} (hxy : x ≠ y)
    (C : Fin 4 → Finset V) (hc : Function.Injective C) (hx : ∀ i, x ∉ C i) (hy : ∀ i, y ∉ C i)
    (step : ∀ i : Fin 3, Swaps k x y (C i.castSucc) (C i.succ)) (O : Finset V)
    (hmid : ∀ i : Fin 4, i = 1 ∨ i = 2 → ∃ v ∈ C i, v ∉ O) :
    ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ O) ∧
      HasCyclePartition k (T ∪ sides x y (C 0) (C 3)) ∧
      HasCyclePartition k (T ∪ sides y x (C 0) (C 3)) := by
  classical
  let enc (p : Fin 4 × Bool) := insert (if p.2 then y else x) (C p.1)
  have restore (p : Fin 4 × Bool) : ((enc p).erase x).erase y = C p.1 := by
    rcases p with ⟨i, b⟩
    cases b <;> ext z <;> simp [enc] <;> grind
  have first (p : Fin 4 × Bool) : x ∈ enc p ↔ p.2 = false := by
    rcases p with ⟨i, b⟩
    cases b <;> simp [enc, hx, hxy]
  have inj : Function.Injective enc := by
    intro a b he
    apply Prod.ext (hc ((restore a).symm.trans ((congrArg (fun e ↦ (e.erase x).erase y) he).trans
      (restore b))))
    have hf : a.2 = false ↔ b.2 = false := (first a).symm.trans (he ▸ first b)
    cases h : a.2 <;> cases j : b.2 <;> simp_all
  let R (i : Fin 3) : Finset (Fin 4 × Bool) := {(i.castSucc, false), (i.succ, true)}
  let B (i : Fin 3) : Finset (Fin 4 × Bool) := {(i.castSucc, true), (i.succ, false)}
  let M : Finset (Fin 4 × Bool) := {(1, false), (1, true), (2, false), (2, true)}
  have dis (F : Fin 3 → Finset (Fin 4 × Bool)) (hF : (Set.univ : Set (Fin 3)).PairwiseDisjoint F) :
      (↑(Finset.univ : Finset (Fin 3)) : Set _).PairwiseDisjoint (fun i ↦ (F i).image enc) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q, hq, h⟩ := Finset.mem_image.mp he'
    exact Finset.disjoint_left.mp (hF (Set.mem_univ i) (Set.mem_univ j) hne) hp (inj h ▸ hq)
  have smallDis (F : Fin 3 → Finset (Fin 4 × Bool))
      (h : ∀ i j : Fin 3, i ≠ j → Disjoint (F i) (F j)) :
      (Set.univ : Set (Fin 3)).PairwiseDisjoint F := fun i _ j _ hij ↦ h i j hij
  have red : (Finset.univ.biUnion R).image enc = M.image enc ∪ sides x y (C 0) (C 3) := by
    rw [show Finset.univ.biUnion R = M ∪ {(0, false), (3, true)} by decide]
    simp [enc, sides]
  have blue : (Finset.univ.biUnion B).image enc = M.image enc ∪ sides y x (C 0) (C 3) := by
    rw [show Finset.univ.biUnion B = M ∪ {(0, true), (3, false)} by decide]
    simp [enc, sides]
  apply glue_exclusive_transformers (Finset.univ : Finset (Fin 3)) _ _ _ _ (M.image enc) O
    (dis R (smallDis R (by decide))) (dis B (smallDis B (by decide)))
    (Finset.biUnion_image.symm.trans red)
    (Finset.biUnion_image.symm.trans blue)
  · intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hm : p.1 = 1 ∨ p.1 = 2 := by rcases p with ⟨i, b⟩; simp [M] at hp; grind
    obtain ⟨v, hv, hnot⟩ := hmid p.1 hm
    exact ⟨v, Finset.mem_insert_of_mem hv, hnot⟩
  · intro i _ W
    simpa only [R, B, Finset.image_insert, Finset.image_singleton, enc, Bool.false_eq_true,
      ↓reduceIte, sides] using step i W

private theorem contextual {V : Type*} [Infinite V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {x y : V} (hxy : x ≠ y) (A B : Finset V) (hA : A.card = k - 1) (hB : B.card = k - 1)
    (hne : A ≠ B) (hxA : x ∉ A) (hxB : x ∉ B) (hyA : y ∉ A) (hyB : y ∉ B) :
    Swaps k x y A B := by
  classical
  intro O
  have nab : ¬A ⊆ B := fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by omega))
  have nba : ¬B ⊆ A := fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨a, ha, haB⟩ := Finset.not_subset.mp nab
  obtain ⟨b, hb, hbA⟩ := Finset.not_subset.mp nba
  have hab : a ≠ b := fun h ↦ hbA (h ▸ ha)
  let U := A.erase a
  let W := B.erase b
  have hcU : U.card = k - 2 := by dsimp only [U]; rw [Finset.card_erase_of_mem ha, hA]; omega
  have hcW : W.card = k - 2 := by dsimp only [W]; rw [Finset.card_erase_of_mem hb, hB]; omega
  have reA : insert a U = A := Finset.insert_erase ha
  have reB : insert b W = B := Finset.insert_erase hb
  by_cases eq : U = W
  · have h := adjacent hk U hcU hab hxy (Finset.notMem_erase _ _) (eq ▸ Finset.notMem_erase _ _)
      (by simp [hxA, U]; grind) (by simp [hyA, U]; grind)
    rw [reA, eq, reB] at h
    exact h O
  let used := O ∪ A ∪ B ∪ {x, y}
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset used
  have fresh : z ∉ O ∧ z ∉ A ∧ z ∉ B ∧ z ≠ x ∧ z ≠ y := by
    simpa [used, and_assoc, and_left_comm, and_comm] using hz
  have hzU : z ∉ U := fun h ↦ fresh.2.1 (Finset.mem_erase.mp h).2
  have hzW : z ∉ W := fun h ↦ fresh.2.2.1 (Finset.mem_erase.mp h).2
  let C : Fin 4 → Finset V := ![A, insert z U, insert z W, B]
  have hrec := contextual hk hxy (insert z U) (insert z W)
    (by rw [Finset.card_insert_of_notMem hzU, hcU]; omega)
    (by rw [Finset.card_insert_of_notMem hzW, hcW]; omega)
    (fun h ↦ eq (by simpa only [Finset.erase_insert hzU, Finset.erase_insert hzW] using
      (congrArg (fun e ↦ e.erase z) h)))
    (by simp [U]; grind) (by simp [W]; grind) (by simp [U]; grind) (by simp [W]; grind)
  have nA (D : Finset V) : A ≠ insert z D := fun h ↦ fresh.2.1 (h.symm ▸ Finset.mem_insert_self z D)
  have nB (D : Finset V) : B ≠ insert z D := fun h ↦
    fresh.2.2.1 (h.symm ▸ Finset.mem_insert_self z D)
  have nUW : insert z U ≠ insert z W := fun h ↦ eq (by
    simpa only [Finset.erase_insert hzU, Finset.erase_insert hzW] using
      (congrArg (fun e ↦ e.erase z) h))
  apply three hxy C _ _ _ _ O _
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (nA _ h).elim
      | exact (nB _ h).elim
      | exact (nA _ h.symm).elim
      | exact (nB _ h.symm).elim
      | exact (nUW h).elim
      | exact (nUW h.symm).elim
      | exact (hne h).elim
      | exact (hne h.symm).elim
  · intro i; fin_cases i <;> simp [C, U, W] <;> grind
  · intro i; fin_cases i <;> simp [C, U, W] <;> grind
  · intro i
    fin_cases i
    · change Swaps k x y A (insert z U)
      rw [← reA]
      exact adjacent hk U hcU (fun h ↦ fresh.2.1 (h ▸ ha)) hxy (Finset.notMem_erase _ _) hzU
        (by simp [U]; grind) (by simp [U]; grind)
    · exact hrec
    · change Swaps k x y (insert z W) B
      rw [← reB]
      exact adjacent hk W hcW (fun h ↦ fresh.2.2.1 (h.symm ▸ hb)) hxy hzW (Finset.notMem_erase _ _)
        (by simp [W]; grind) (by simp [W]; grind)
  · intro i hi
    rcases hi with rfl | rfl <;> exact ⟨z, Finset.mem_insert_self _ _, fresh.1⟩
termination_by (A \ B).card
decreasing_by
  have hh : insert z U \ insert z W = (A \ B).erase a := by ext; simp [U, W]; grind
  rw [hh]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨ha, haB⟩)

/-- **Transformer for exchanging labels between two contexts.** In an infinite vertex set,
let $A, B$ be different $(k-1)$-sets, $k\ge2$, and $x, y$ distinct vertices outside both.
For any finite forbidden set $O$ there is a finite auxiliary family, each of whose edges
uses a vertex outside $O$. Adjoining either $A+x, B+y$ or $A+y, B+x$ gives an exact partition
into tight cycles of length $2k$, where addition denotes insertion of a vertex.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; context exchange)][glockKuhnLoOsthus2023]. -/
public theorem fresh_context_exchange {V : Type*} [Infinite V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {x y : V} (hxy : x ≠ y) (A B : Finset V) (hA : A.card = k - 1) (hB : B.card = k - 1)
    (hne : A ≠ B) (hxA : x ∉ A) (hxB : x ∉ B) (hyA : y ∉ A) (hyB : y ∉ B) (O : Finset V) :
    ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ O) ∧
      HasCyclePartition k (T ∪ {insert x A, insert y B}) ∧
      HasCyclePartition k (T ∪ {insert y A, insert x B}) :=
  contextual hk hxy A B hA hB hne hxA hxB hyA hyB O

end MathlibExt.Combinatorics.UniversalCycles
