/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.Separations
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic

/-!
# Stars with an even number of leaves: lower bounds

The stars with an even number of leaves (`evenStars`) are decided neither under weak fairness nor
without counting.

* Under weak fairness, a synchronous run does not distinguish stars with many leaves.
* With counting bound one, a leaf can be duplicated: the copies move together and nobody notices. A
  configuration of a star is given by the state of its center and the number of leaves in each
  state. Stars with more and more leaves, all even in number, reach configurations that accept
  forever; by Dickson's lemma two of them are comparable, with some state taken by strictly more
  leaves in the larger one. The smaller one with one more leaf in this state then accepts forever
  too, although its number of leaves is odd.

## Main results

* `evenStars_notMem_weak`, `evenStars_notMem_existence`: the two lower bounds.
-/

@[expose] public section

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

/-- The graph `G` over the alphabet `Bool` is a star with center `c`: `c` is labeled `true`, and
every other vertex is labeled `false` and has `c` as its only neighbor. -/
def IsStar (G : LabeledGraph Bool) (c : G.graph.V) : Prop :=
  G.labeling c = true ∧
    ∀ v ≠ c, G.labeling v = false ∧ ∀ w, G.graph.G.Adj v w ↔ w = c

/-- The stars with an even number of leaves, the center labeled `true` and the leaves labeled
`false`; a single vertex labeled `true` is one of them. -/
def evenStars : Set (LabeledGraph Bool) :=
  {G | ∃ c, IsStar G c ∧ Even (Set.ncard {v | v ≠ c})}

/-- The star with `n` leaves, whose center is labeled `true` and whose leaves are labeled `false`,
is in `evenStars` exactly when `n` is even. -/
theorem labeledStar_mem_evenStars {n : ℕ} : labeledStar n true false ∈ evenStars ↔ Even n := by
  have hcard : Set.ncard {v : Option (Fin n) | v ≠ none} = n := by
    have : {v : Option (Fin n) | v ≠ none} = Set.range some := by
      ext v; cases v <;> simp
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ (Option.some_injective _),
      Set.ncard_univ]
    simp
  constructor
  · rintro ⟨c, hc, hn⟩
    have hc' : c = (none : Option (Fin n)) := by
      rcases h : (c : Option (Fin n)) with _ | i
      · rfl
      · have := hc.1
        rw [h] at this
        exact absurd this Bool.false_ne_true
    subst hc'
    have hn' : Even (Set.ncard {v : Option (Fin n) | v ≠ none}) := hn
    rwa [hcard] at hn'
  · intro hn
    refine ⟨(none : Option (Fin n)), ⟨rfl, ?_⟩, ?_⟩
    · rintro (_ | i) hv
      · exact absurd rfl hv
      · refine ⟨rfl, fun w : Option (Fin n) => ?_⟩
        refine starGraph_none_adj.trans ?_
        rcases w with _ | w
        · exact ⟨fun _ => rfl, fun _ => by simp⟩
        · simp
    · change Even (Set.ncard {v : Option (Fin n) | v ≠ none})
      rwa [hcard]

/-- With stable consensus, liberal selection and weak fairness, the stars with an even number of
leaves are not decided, whatever the detection parameter `d`. -/
theorem evenStars_notMem_weak (d : Detection) :
    evenStars ∉ classPower ⟨d, AcceptanceMode.stable, SelectionMode.liberal,
      FairnessMode.weak⟩ := by
  rw [mem_classPower_iff]
  rintro ⟨M, -, -, h⟩
  have h1 := h.labeledStar_mem (n := 2 * M.β) (n' := 2 * M.β + 1) (by omega) (by omega)
    true false (labeledStar_mem_evenStars.2 (even_two_mul _))
  have h2 := labeledStar_mem_evenStars.1 h1
  rw [Nat.even_add_one] at h2
  exact h2 (even_two_mul _)

/-! ## Duplicating leaves -/

section Duplicate

variable {Λ : Type} {M : DistMachine Λ} {G H : LabeledGraph Λ}

private theorem reach_lift {π : H.graph.V → G.graph.V} (h : ∀ v, NbrCover M.β H G π v)
    {C D : G.graph.V → M.Q} (hr : Reach SelectionMode.liberal M G C D) :
    Reach SelectionMode.liberal M H (C ∘ π) (D ∘ π) := by
  induction hr with
  | refl => exact Reach.refl _
  | tail _ hs ih =>
    obtain ⟨S, -, rfl⟩ := hs
    rw [← step_comp_of_cover h]
    exact ih.trans (reach_step (show Permitted SelectionMode.liberal (π ⁻¹' S) from trivial) _)

private theorem StableIn.of_lift {π : H.graph.V → G.graph.V} (h : ∀ v, NbrCover M.β H G π v)
    (hπ : Function.Surjective π) {Y : Set M.Q} {C : G.graph.V → M.Q}
    (hC : StableIn SelectionMode.liberal M H Y (C ∘ π)) :
    StableIn SelectionMode.liberal M G Y C := by
  intro D hD v
  obtain ⟨u, rfl⟩ := hπ v
  exact hC _ (reach_lift h hD) u

/-- With counting bound one, a star with duplicated leaves covers the original star. -/
private theorem labeledStar_cover (a b : Λ) {m n : ℕ} {π : Fin m → Fin n}
    (hπ : Function.Surjective π) (x : Option (Fin m)) :
    NbrCover 1 (labeledStar m a b) (labeledStar n a b) (Option.map π) x where
  map (w : Option (Fin m)) hw := by
    have := starGraph_none_adj.1 hw
    refine starGraph_none_adj.2 ?_
    rwa [Option.isSome_map, Option.isSome_map]
  lift (w' : Option (Fin n)) hw' := by
    have h := starGraph_none_adj.1 hw'
    rcases w' with _ | j
    · refine ⟨(none : Option (Fin m)), starGraph_none_adj.2 ?_, rfl⟩
      simpa using h
    · obtain ⟨i, rfl⟩ := hπ j
      refine ⟨(some i : Option (Fin m)), starGraph_none_adj.2 ?_, rfl⟩
      simpa using h
  inj := Or.inl rfl

private theorem exists_surjective_comp {α β γ : Type} [Finite α] [Finite β] (f : α → γ) (g : β → γ)
    (hle : ∀ q, Set.ncard {y | g y = q} ≤ Set.ncard {x | f x = q}) (hsupp : ∀ x, ∃ y, g y = f x) :
    ∃ π : α → β, Function.Surjective π ∧ g ∘ π = f := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have he : ∀ q, Nonempty ({y // g y = q} ↪ {x // f x = q}) := by
    intro q
    refine Function.Embedding.nonempty_of_card_le ?_
    have := hle q
    rwa [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_card,
      Set.toFinset_card] at this
  let e : ∀ q, {y // g y = q} ↪ {x // f x = q} := fun q => (he q).some
  have hne : ∀ x, Nonempty {y // g y = f x} := fun x =>
    let ⟨y, hy⟩ := hsupp x; ⟨⟨y, hy⟩⟩
  let π : α → β := fun x => (@Function.invFun _ _ (hne x) (e (f x)) ⟨x, rfl⟩).1
  have hπ : ∀ q (hq : Nonempty {y // g y = q}) (a : {x // f x = q}),
      π a.1 = (@Function.invFun _ _ hq (e q) a).1 := by
    rintro _ hq ⟨x, rfl⟩
    rfl
  refine ⟨π, fun y => ?_, funext fun x => (@Function.invFun _ _ (hne x) (e (f x)) ⟨x, rfl⟩).2⟩
  have hq : Nonempty {z // g z = g y} := ⟨⟨y, rfl⟩⟩
  refine ⟨(e (g y) ⟨y, rfl⟩).1, ?_⟩
  rw [hπ (g y) hq (e (g y) ⟨y, rfl⟩), Function.leftInverse_invFun (e (g y)).injective]

end Duplicate

/-- With existence detection, stable consensus and liberal selection, not even strong fairness
decides the stars with an even number of leaves. -/
theorem evenStars_notMem_existence :
    evenStars ∉ classPower ⟨Detection.existence, AcceptanceMode.stable, SelectionMode.liberal,
      FairnessMode.strong⟩ := by
  classical
  rw [mem_classPower_iff]
  rintro ⟨M, hβ, -, h⟩
  have hβ' : M.β = 1 := hβ
  let S : ℕ → LabeledGraph Bool := fun n => labeledStar n true false
  let init : ∀ n, Option (Fin n) → M.Q := fun n => initConfig M (S n)
  let R : ∀ n, (Option (Fin n) → M.Q) → (Option (Fin n) → M.Q) → Prop :=
    fun n => Reach SelectionMode.liberal M (S n)
  let Stab : ∀ n, (Option (Fin n) → M.Q) → Prop :=
    fun n => StableIn SelectionMode.liberal M (S n) M.accept
  have hcover : ∀ {m n : ℕ} {π : Fin m → Fin n}, Function.Surjective π →
      ∀ x, NbrCover M.β (S m) (S n) (Option.map π) x := by
    intro m n π hπ x
    rw [hβ']
    exact labeledStar_cover true false hπ x
  -- stars with an even number of leaves reach stable accepting configurations
  have heven : ∀ n, Even n → ∃ D, R n (init n) D ∧ Stab n D := by
    intro n hn
    exact strong_eventuallyIn_iff.1 ((h (S n)).1 (labeledStar_mem_evenStars.2 hn)) _
      (Reach.refl _)
  -- stars with an odd number of leaves do not
  have hodd : ∀ n, ¬ Even n → ∀ D, R n (init n) D → ¬ Stab n D := by
    intro n hn D hD hstab
    obtain ⟨E, hE, hrej⟩ := strong_eventuallyIn_iff.1
      ((h (S n)).2 (fun hS => hn (labeledStar_mem_evenStars.1 hS))) D hD
    exact Set.disjoint_left.1 M.disjoint (hstab E hE (none : Option (Fin n)))
      (hrej E (Reach.refl _) (none : Option (Fin n)))
  have := Fintype.ofFinite M.Q
  let k := Fintype.card M.Q
  let N : ℕ → ℕ := fun j => 2 * (k + 1) ^ (j + 2)
  have hN : ∀ j, Even (N j) := fun j => even_two_mul _
  choose D hD hstab using fun j => heven (N j) (hN j)
  let count : ∀ j, M.Q → ℕ := fun j q => Set.ncard {x : Fin (N j) | D j (some x) = q}
  -- in the `j`-th star some state is taken by more leaves than the earlier stars have
  have hbig : ∀ j, ∃ q, 2 * (k + 1) ^ (j + 1) + 1 ≤ count j q := by
    intro j
    have : Nonempty M.Q := ⟨M.init true⟩
    obtain ⟨q, hq⟩ := Fintype.exists_le_card_fiber_of_mul_le_card
      (fun x : Fin (N j) => D j (some x)) (n := 2 * (k + 1) ^ (j + 1) + 1) (by
        rw [Fintype.card_fin]
        have h1 : 1 ≤ (k + 1) ^ j := Nat.one_le_pow _ _ (by omega)
        change k * (2 * (k + 1) ^ (j + 1) + 1) ≤ 2 * (k + 1) ^ (j + 2)
        have h2 : (k + 1) ^ (j + 2) = (k + 1) ^ (j + 1) * (k + 1) := pow_succ _ _
        have h3 : (k + 1) ^ (j + 1) = (k + 1) ^ j * (k + 1) := pow_succ _ _
        nlinarith)
    refine ⟨q, hq.trans (le_of_eq ?_)⟩
    simp only [count]
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp
  choose q hq using hbig
  -- Dickson's lemma: two of the configurations are comparable
  let F : ℕ → (M.Q × M.Q × Set M.Q) × (M.Q → ℕ) := fun j =>
    ((D j none, q j, {p | 0 < count j p}), count j)
  obtain ⟨i, j, hij, hfst, hle⟩ :=
    ((Finite.wellQuasiOrdered (Eq : M.Q × M.Q × Set M.Q → _ → Prop)).prod
      (wellQuasiOrdered_le (α := M.Q → ℕ))) F
  have hnone : D i none = D j none := congrArg Prod.fst hfst
  have hqq : q i = q j := congrArg (fun x => x.2.1) hfst
  have hsupp : ∀ p, 0 < count i p ↔ 0 < count j p := fun p =>
    Set.ext_iff.1 (congrArg (fun x => x.2.2) hfst) p
  have hlt : count i (q i) + 1 ≤ count j (q i) := by
    have h1 : count i (q i) ≤ N i := by
      have := Set.ncard_le_card {x : Fin (N i) | D i (some x) = q i}
      simpa using this
    have h2 := hq j
    rw [← hqq] at h2
    have h3 : N i ≤ 2 * (k + 1) ^ (j + 1) :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  -- one more leaf in the state `q i`
  obtain ⟨l, hl⟩ : ∃ l : Fin (N i), D i (some l) = q i := by
    have h1 : 0 < count i (q i) := (hsupp _).2 (by omega)
    exact Set.nonempty_of_ncard_ne_zero h1.ne'
  let π₁ : Fin (N i + 1) → Fin (N i) := Fin.lastCases l id
  have hπ₁ : Function.Surjective π₁ := fun x => ⟨x.castSucc, by simp [π₁]⟩
  let E : Option (Fin (N i + 1)) → M.Q := D i ∘ Option.map π₁
  have hE : R (N i + 1) (init (N i + 1)) E := by
    have h1 : R (N i + 1) (init (N i) ∘ Option.map π₁) E :=
      reach_lift (M := M) (H := S (N i + 1)) (G := S (N i)) (hcover hπ₁) (hD i)
    rwa [show init (N i) ∘ Option.map π₁ = init (N i + 1) from
      funext fun x => by cases x <;> rfl] at h1
  refine hodd (N i + 1) (by rw [Nat.even_add_one, not_not]; exact hN i) E hE ?_
  -- the larger star covers this one
  obtain ⟨π₂, hπ₂, hcomp⟩ := exists_surjective_comp (fun x : Fin (N j) => D j (some x))
    (fun x : Fin (N i + 1) => E (some x)) (fun p => by
      have h1 : {x : Fin (N i + 1) | E (some x) = p} ⊆
          (Fin.castSucc '' {x : Fin (N i) | D i (some x) = p}) ∪
            (if p = q i then {Fin.last _} else ∅) := by
        intro x hx
        induction x using Fin.lastCases with
        | last =>
          right
          have h2 : D i (some l) = p := by simpa [E, π₁] using hx
          rw [ite_eq_left (h2.symm.trans hl)]
          rfl
        | cast x =>
          left
          exact ⟨x, by simpa [E, π₁] using hx, rfl⟩
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      have h3 := h2.trans (Set.ncard_union_le _ _)
      rw [Set.ncard_image_of_injective _ (Fin.castSucc_injective _)] at h3
      have h4 : Set.ncard {x : Fin (N i) | D i (some x) = p} ≤
          Set.ncard {x : Fin (N j) | D j (some x) = p} := hle p
      by_cases hp : p = q i
      · subst hp
        rw [ite_eq_left rfl, Set.ncard_singleton] at h3
        exact h3.trans hlt
      · rw [ite_eq_right hp, Set.ncard_empty] at h3
        exact h3.trans h4) (fun x => by
      have h1 : 0 < count i (D j (some x)) :=
        (hsupp _).2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨x, rfl⟩)
      obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero h1.ne'
      exact ⟨y.castSucc, by simpa [E, π₁] using hy⟩)
  have hlast : Stab (N j) (E ∘ Option.map π₂) := by
    rw [show E ∘ Option.map π₂ = D j from funext fun x => by
      rcases x with _ | y
      · exact hnone
      · exact congrFun hcomp y]
    exact hstab j
  refine StableIn.of_lift (M := M) (H := S (N j)) (G := S (N i + 1)) (hcover hπ₂)
    (fun x : Option (Fin (N i + 1)) => ?_) hlast
  rcases x with _ | y
  · exact ⟨(none : Option (Fin (N j))), rfl⟩
  · obtain ⟨z, rfl⟩ := hπ₂ y
    exact ⟨(some z : Option (Fin (N j))), rfl⟩

end Cslib.DistributedAutomataSchedulers
