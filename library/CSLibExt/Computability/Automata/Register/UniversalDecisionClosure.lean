/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Basic

/-!
# Effective exploration of nominal transition systems over `ℕ`-atoms

This module provides the generic, computable search used by the URA universality decision
procedure (Section 7 of Klin, Lasota, and Toruńczyk, FoSSaCS 2021).

A *nominal transition system* over the equality atoms `ℕ` has states acted on by
`Equiv.Perm ℕ`, a finite set of atoms `atoms x` supporting each state, and a computable finite
successor set `next x (s, a)` for every input letter `(s, a) ∈ S × ℕ`. Its transitions are
equivariant. Although every state has infinitely many letters available (one for each atom), only
the atoms of the state and one fresh atom matter up to renaming. The *restricted successors*
`rsucc x` use exactly the letters whose atom lies in `atoms x ∪ {freshNat (atoms x)}`, where
`freshNat F` is the least natural number outside `F`.

## Main definitions

* `freshNat F`: the least natural number not in the finite set `F`.
* `finClosure succ x₀ hfin`: the finite set of states reachable from `x₀` along `succ`, computed
  by saturation; `hfin` is a proof that this set is finite.
* `NominalSystem`: an equivariant transition system over `ℕ`-atoms with computable successors.
* `NominalSystem.rsucc`: successors restricted to the letters with atoms in the finite pool.

## Main results

* `coe_finClosure`: `finClosure` computes exactly the reachable set.
* `NominalSystem.exists_smul_mem_rreach`: every state reachable along an arbitrary word over
  unrestricted `ℕ`-atoms has a renaming that is reachable through restricted successors.
* `NominalSystem.rreach_finite`: when successors have uniformly bounded supports and atom-bounded
  states form finite sets, the restricted reachable set is finite.
* `NominalSystem.forall_mem_finClosure_iff`: a renaming-invariant property holds on all of the
  computed closure iff it holds on all states reachable along arbitrary words.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 7.
-/

@[expose] public section

namespace Cslib.Automata.Register.UniversalDecision

/-! ### Fresh atoms -/

theorem range_sdiff_nonempty (F : Finset ℕ) : (Finset.range (F.card + 1) \ F).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hsub : Finset.range (F.card + 1) ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp h
  have := Finset.card_le_card hsub
  simp at this

/-- The least natural number that does not belong to the finite set `F`. -/
def freshNat (F : Finset ℕ) : ℕ :=
  (Finset.range (F.card + 1) \ F).min' (range_sdiff_nonempty F)

theorem freshNat_mem (F : Finset ℕ) : freshNat F ∈ Finset.range (F.card + 1) \ F :=
  Finset.min'_mem _ _

theorem freshNat_notMem (F : Finset ℕ) : freshNat F ∉ F :=
  (Finset.mem_sdiff.mp (freshNat_mem F)).2

theorem freshNat_le_card (F : Finset ℕ) : freshNat F ≤ F.card :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp (freshNat_mem F)).1)

/-! ### Saturation of a finitely branching successor function -/

section Closure

variable {X : Type*}

/-- States reachable from `x₀` along the successor function `succ`. -/
def Reach (succ : X → Finset X) (x₀ : X) : Set X :=
  {y | Relation.ReflTransGen (fun a b => b ∈ succ a) x₀ y}

variable [DecidableEq X]

theorem reach_union_subset {succ : X → Finset X} {x₀ : X} {R : Finset X}
    (hR : (R : Set X) ⊆ Reach succ x₀) :
    ((R ∪ R.biUnion succ : Finset X) : Set X) ⊆ Reach succ x₀ := by
  intro y hy
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hy | hy
  · exact hR hy
  · obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
    exact Relation.ReflTransGen.tail (hR hx) hyx

theorem card_lt_ncard_sub {succ : X → Finset X} {x₀ : X} (hfin : (Reach succ x₀).Finite)
    {R : Finset X} (hR : (R : Set X) ⊆ Reach succ x₀) (h : ¬R.biUnion succ ⊆ R) :
    (Reach succ x₀).ncard - (R ∪ R.biUnion succ).card < (Reach succ x₀).ncard - R.card := by
  have hlt : R.card < (R ∪ R.biUnion succ).card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_union_left, fun hEq => h (Finset.union_eq_left.mp hEq.symm)⟩
  have hle : (R ∪ R.biUnion succ).card ≤ (Reach succ x₀).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (reach_union_subset hR) hfin
  omega

/-- Saturation loop: add all successors until the set of states is closed under `succ`. -/
def finClosureLoop (succ : X → Finset X) (x₀ : X) (hfin : (Reach succ x₀).Finite)
    (R : Finset X) (hR : (R : Set X) ⊆ Reach succ x₀) : Finset X :=
  if h : R.biUnion succ ⊆ R then R
  else
    have _hdec := card_lt_ncard_sub hfin hR h
    finClosureLoop succ x₀ hfin (R ∪ R.biUnion succ) (reach_union_subset hR)
termination_by (Reach succ x₀).ncard - R.card
decreasing_by assumption

/-- The finite set of states reachable from `x₀` along `succ`, computed by saturation given a
proof that `Reach succ x₀` is finite. -/
def finClosure (succ : X → Finset X) (x₀ : X) (hfin : (Reach succ x₀).Finite) : Finset X :=
  finClosureLoop succ x₀ hfin {x₀}
    (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact Relation.ReflTransGen.refl)

theorem finClosureLoop_spec (succ : X → Finset X) (x₀ : X) (hfin : (Reach succ x₀).Finite)
    (R : Finset X) (hR : (R : Set X) ⊆ Reach succ x₀) :
    R ⊆ finClosureLoop succ x₀ hfin R hR ∧
      (∀ x ∈ finClosureLoop succ x₀ hfin R hR, succ x ⊆ finClosureLoop succ x₀ hfin R hR) ∧
      ((finClosureLoop succ x₀ hfin R hR : Finset X) : Set X) ⊆ Reach succ x₀ := by
  rw [finClosureLoop]
  split_ifs with h
  · refine ⟨subset_rfl, fun x hx => ?_, hR⟩
    exact (Finset.subset_biUnion_of_mem succ hx).trans h
  · obtain ⟨h1, h2, h3⟩ :=
      finClosureLoop_spec succ x₀ hfin (R ∪ R.biUnion succ) (reach_union_subset hR)
    exact ⟨Finset.subset_union_left.trans h1, h2, h3⟩
termination_by (Reach succ x₀).ncard - R.card
decreasing_by exact card_lt_ncard_sub hfin hR h

/-- `finClosure` computes exactly the set of states reachable from `x₀`. -/
theorem coe_finClosure (succ : X → Finset X) (x₀ : X) (hfin : (Reach succ x₀).Finite) :
    ((finClosure succ x₀ hfin : Finset X) : Set X) = Reach succ x₀ := by
  obtain ⟨h1, h2, h3⟩ := finClosureLoop_spec succ x₀ hfin {x₀}
    (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact Relation.ReflTransGen.refl)
  refine Set.Subset.antisymm h3 fun y hy => ?_
  induction hy with
  | refl => exact Finset.mem_coe.mpr (h1 (Finset.mem_singleton_self x₀))
  | tail _ hbc ih => exact Finset.mem_coe.mpr (h2 _ (Finset.mem_coe.mp ih) hbc)

theorem mem_finClosure_iff {succ : X → Finset X} {x₀ : X} {hfin : (Reach succ x₀).Finite}
    {y : X} : y ∈ finClosure succ x₀ hfin ↔ y ∈ Reach succ x₀ := by
  rw [← coe_finClosure succ x₀ hfin, Finset.mem_coe]

end Closure

/-! ### Nominal transition systems over `ℕ`-atoms -/

/-- An equivariant transition system over the equality atoms `ℕ`, with input letters `S × ℕ`, a
finite atom support `atoms x` for every state, and computable finite successor sets. -/
structure NominalSystem (S X : Type*) [MulAction (Equiv.Perm ℕ) X] where
  /-- The finite set of atoms of a state. -/
  atoms : X → Finset ℕ
  /-- The finite set of successors of a state along an input letter. -/
  next : X → S × ℕ → Finset X
  /-- Renaming a state renames its atoms. -/
  atoms_smul : ∀ (π : Equiv.Perm ℕ) (x : X), atoms (π • x) = (atoms x).image π
  /-- A state depends only on how a permutation acts on its atoms. -/
  smul_congr : ∀ (π σ : Equiv.Perm ℕ) (x : X), (∀ a ∈ atoms x, π a = σ a) → π • x = σ • x
  /-- Successors are equivariant. -/
  smul_mem_next : ∀ (π : Equiv.Perm ℕ) (x : X) (p : S × ℕ) (y : X),
    y ∈ next x p → π • y ∈ next (π • x) (p.1, π p.2)
  /-- A successor only uses the atoms of its source and the input atom. -/
  atoms_next_subset : ∀ (x : X) (p : S × ℕ) (y : X), y ∈ next x p → atoms y ⊆ insert p.2 (atoms x)

namespace NominalSystem

variable {S X : Type*} [MulAction (Equiv.Perm ℕ) X] (T : NominalSystem S X)

/-- Reachability along arbitrary input letters over unrestricted `ℕ`-atoms. -/
def Reaches (x₀ y : X) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ p, b ∈ T.next a p) x₀ y

/-- The finite pool of input atoms explored from `x`: its atoms and one fresh atom. -/
def pool (x : X) : Finset ℕ :=
  insert (freshNat (T.atoms x)) (T.atoms x)

variable [Fintype S] [DecidableEq X]

/-- Successors of `x` along the letters whose atom lies in `T.pool x`. -/
def rsucc (x : X) : Finset X :=
  (Finset.univ : Finset S).biUnion fun s => (T.pool x).biUnion fun a => T.next x (s, a)

theorem mem_rsucc {x y : X} : y ∈ T.rsucc x ↔ ∃ s, ∃ a ∈ T.pool x, y ∈ T.next x (s, a) := by
  simp [rsucc]

theorem reaches_of_mem_reach {x₀ y : X} (h : y ∈ Reach T.rsucc x₀) : T.Reaches x₀ y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨s, a, -, hy⟩ := T.mem_rsucc.mp hbc
    exact Relation.ReflTransGen.tail ih ⟨(s, a), hy⟩

/-- Every state reachable along an arbitrary word over unrestricted `ℕ`-atoms is a renaming of a
state reachable through restricted successors. -/
theorem exists_smul_mem_rreach {x₀ y : X} (h : T.Reaches x₀ y) :
    ∃ π : Equiv.Perm ℕ, π • y ∈ Reach T.rsucc x₀ := by
  induction h with
  | refl => exact ⟨1, by rw [one_smul]; exact Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨π, hπ⟩ := ih
    obtain ⟨⟨s, a⟩, hz⟩ := hyz
    by_cases ha : a ∈ T.atoms y
    · refine ⟨π, Relation.ReflTransGen.tail hπ (T.mem_rsucc.mpr ⟨s, π a, ?_, ?_⟩)⟩
      · rw [pool, Finset.mem_insert, T.atoms_smul]
        exact Or.inr (Finset.mem_image_of_mem π ha)
      · exact T.smul_mem_next π y (s, a) z hz
    · let b := freshNat (T.atoms (π • y))
      let σ : Equiv.Perm ℕ := Equiv.swap (π a) b * π
      have hσy : σ • y = π • y := by
        apply T.smul_congr
        intro c hc
        have hπc : π c ∈ T.atoms (π • y) := by
          rw [T.atoms_smul]
          exact Finset.mem_image_of_mem π hc
        have hne₁ : π c ≠ π a := fun hEq => ha (π.injective hEq ▸ hc)
        have hne₂ : π c ≠ b := fun hEq => freshNat_notMem (T.atoms (π • y)) (by
          rw [show freshNat (T.atoms (π • y)) = π c from hEq.symm]
          exact hπc)
        change Equiv.swap (π a) b (π c) = π c
        exact Equiv.swap_apply_of_ne_of_ne hne₁ hne₂
      have hσa : σ a = b := by
        change Equiv.swap (π a) b (π a) = b
        exact Equiv.swap_apply_left _ _
      refine ⟨σ, Relation.ReflTransGen.tail hπ (T.mem_rsucc.mpr ⟨s, b, ?_, ?_⟩)⟩
      · exact Finset.mem_insert_self _ _
      · have h := T.smul_mem_next σ y (s, a) z hz
        rwa [hσy, show σ (s, a).2 = b from hσa] at h

/-- Restricted reachable states stay inside `T.atoms x₀ ∪ Finset.range (K + 1)` and carry at most
`K` atoms, provided the initial state `x₀` and all successor states have at most `K` atoms. -/
theorem atoms_subset_of_mem_rreach {K : ℕ} {x₀ : X} (h₀ : (T.atoms x₀).card ≤ K)
    (hK : ∀ x p y, y ∈ T.next x p → (T.atoms y).card ≤ K) {y : X}
    (hy : y ∈ Reach T.rsucc x₀) :
    T.atoms y ⊆ T.atoms x₀ ∪ Finset.range (K + 1) ∧ (T.atoms y).card ≤ K := by
  induction hy with
  | refl => exact ⟨Finset.subset_union_left, h₀⟩
  | @tail y z _ hyz ih =>
    obtain ⟨s, a, ha, hz⟩ := T.mem_rsucc.mp hyz
    refine ⟨fun c hc => ?_, hK _ _ _ hz⟩
    rcases Finset.mem_insert.mp (T.atoms_next_subset y (s, a) z hz hc) with rfl | hc
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · refine Finset.mem_union_right _ (Finset.mem_range.mpr ?_)
        have := freshNat_le_card (T.atoms y)
        omega
      · exact ih.1 ha
    · exact ih.1 hc

/-- If `x₀` and all successor states have at most `K` atoms and only finitely many states have
their atoms in any fixed finite pool, then `Reach T.rsucc x₀` is finite. -/
theorem rreach_finite {K : ℕ} {x₀ : X} (h₀ : (T.atoms x₀).card ≤ K)
    (hK : ∀ x p y, y ∈ T.next x p → (T.atoms y).card ≤ K)
    (hfinP : ∀ P : Finset ℕ, {x : X | T.atoms x ⊆ P}.Finite) :
    (Reach T.rsucc x₀).Finite :=
  (hfinP (T.atoms x₀ ∪ Finset.range (K + 1))).subset fun _ hy =>
    (T.atoms_subset_of_mem_rreach h₀ hK hy).1

/-- A renaming-invariant property holds on every state of the computed closure iff it holds on
every state reachable along arbitrary words over unrestricted `ℕ`-atoms. -/
theorem forall_mem_finClosure_iff {x₀ : X} (hfin : (Reach T.rsucc x₀).Finite) (P : X → Prop)
    (hP : ∀ (π : Equiv.Perm ℕ) (y : X), P (π • y) ↔ P y) :
    (∀ y ∈ finClosure T.rsucc x₀ hfin, P y) ↔ ∀ y, T.Reaches x₀ y → P y := by
  constructor
  · intro h y hy
    obtain ⟨π, hπ⟩ := T.exists_smul_mem_rreach hy
    exact (hP π y).mp (h _ (mem_finClosure_iff.mpr hπ))
  · intro h y hy
    exact h y (T.reaches_of_mem_reach (mem_finClosure_iff.mp hy))

/-- A renaming-invariant property holds on some state of the computed closure iff it holds on some
state reachable along an arbitrary word over unrestricted `ℕ`-atoms. -/
theorem exists_mem_finClosure_iff {x₀ : X} (hfin : (Reach T.rsucc x₀).Finite) (P : X → Prop)
    (hP : ∀ (π : Equiv.Perm ℕ) (y : X), P (π • y) ↔ P y) :
    (∃ y ∈ finClosure T.rsucc x₀ hfin, P y) ↔ ∃ y, T.Reaches x₀ y ∧ P y := by
  constructor
  · rintro ⟨y, hy, hPy⟩
    exact ⟨y, T.reaches_of_mem_reach (mem_finClosure_iff.mp hy), hPy⟩
  · rintro ⟨y, hy, hPy⟩
    obtain ⟨π, hπ⟩ := T.exists_smul_mem_rreach hy
    exact ⟨π • y, mem_finClosure_iff.mpr hπ, (hP π y).mpr hPy⟩

end NominalSystem

end Cslib.Automata.Register.UniversalDecision
