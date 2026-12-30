/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/591.lean` (google-deepmind/formal-conjectures, commit
691a43d8bdeb9e653ed9f2b9e0f6afd480799d54):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.SetTheory.Cardinal.SimpleGraph
public import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Nth

/-!
# Erdős Problem 591

This module defines `MathlibExt.Combinatorics.ErdosProblem591Wanted.conjecture`, the partition
relation `α → (α, 3)²` for `α = ω ^ ω ^ 2`, and proves it as
`MathlibExt.Combinatorics.ErdosProblem591Wanted.conjecture_holds`.

## Proof

* Finite words of natural numbers are evaluated as ordinals below `ω ^ ω ^ 2`. The first number of
  a word is the number of its blocks, and each block starts with the number of its entries.
* Two words are built in turns. An architect fixes the places where the two players take turns, and
  the numbers are read generically, that is, for almost all numbers with respect to a nonprincipal
  ultrafilter on `ℕ`. Either the architect can force a blue pair of words, or every announcement
  leads to red pairs.
* If a blue pair cannot be forced, a diagonal construction gives, for every `n`, a set of words of
  order type at least `ω ^ (ω * n)`, with only red pairs between two different sets. In a
  triangle-free blue graph, a set of type `ω ^ (ω * (n + n))` contains a red clique of type at least
  `ω ^ (ω * n)`: either it is in the blue neighbourhood of one vertex, or it is chosen greedily. The
  union of these cliques is a red clique of type `ω ^ ω ^ 2`.
* If a blue pair can be forced, three words are built such that all three pairs follow the strategy
  of the architect. The order in which the three pairs are played depends on which player finishes
  first and on the number of blocks in which the first player pauses. This gives a blue triangle.

Source: R. Schipperus [Sc10] and C. Darby, independently, per erdosproblems.com/591
(not read; unverified). Source record `FC-ErdosProblem591`, ported from FormalConjectures
`ErdosProblems/591.lean` (`theorem erdos_591`); `OrdinalCardinalRamsey` is MathlibExt's (ported
from FC's `FormalConjecturesForMathlib`), and the `answer(True)` wrapper is elaborated to a
direct proposition.
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace MathlibExt.Combinatorics.ErdosProblem591Wanted

/-- **Erdős Problem 591.** The statement that, for $\alpha = \omega^{\omega^2}$, every red/blue
colouring of the edges of the complete graph on the ordinals less than $\alpha$ (that is, every
pair of complementary simple graphs, red and blue, on this set) has a red clique whose order
type is $\alpha$ or a blue clique with exactly $3$ elements. In partition notation,
$\alpha \to (\alpha, 3)^2$. -/
def conjecture : Prop :=
  OrdinalCardinalRamsey (ω ^ ω ^ 2 : Ordinal.{u}) (ω ^ ω ^ 2 : Ordinal.{u}) (3 : Cardinal.{u})

/-! ### Large sets -/

section Large

variable {V : Type*} [LinearOrder V]

/-- `S` contains an increasing sequence of sets, the `i`-th one satisfying `B i`. -/
private def BigS (B : ℕ → Set V → Prop) (S : Set V) : Prop :=
  ∃ f : ℕ → Set V, (∀ i, f i ⊆ S ∧ B i (f i)) ∧ ∀ i j, i < j → ∀ a ∈ f i, ∀ b ∈ f j, a < b

/-- `m` nested increasing sequences of sets satisfying `B`. -/
private def Bm (B : Set V → Prop) : ℕ → Set V → Prop
  | 0 => B
  | m + 1 => BigS fun _ => Bm B m

/-- `n` nested trees of finite but unbounded height, with leaves satisfying `B`. -/
private def BN (B : Set V → Prop) : ℕ → Set V → Prop
  | 0 => B
  | n + 1 => BigS fun m => Bm (BN B n) m

/-- Sets of order type at least `ω ^ (ω * n)`, described by trees. -/
private def Big (n : ℕ) : Set V → Prop := BN Set.Nonempty n

private def Up (B : Set V → Prop) : Prop := ∀ S T, S ⊆ T → B S → B T

private def PR (B : Set V → Prop) : Prop := ∀ S A, B S → B (S ∩ A) ∨ B (S \ A)

private theorem BigS.up (B : ℕ → Set V → Prop) : Up (BigS B) :=
  fun _ _ h ⟨f, h1, h2⟩ => ⟨f, fun i => ⟨(h1 i).1.trans h, (h1 i).2⟩, h2⟩

private theorem Bm.up {B : Set V → Prop} (h : Up B) : ∀ m, Up (Bm B m)
  | 0 => h
  | _ + 1 => BigS.up _

private theorem BN.up {B : Set V → Prop} (h : Up B) : ∀ n, Up (BN B n)
  | 0 => h
  | _ + 1 => BigS.up _

private theorem Bm.dec {B : Set V → Prop} (h : Up B) {m k : ℕ} {S : Set V}
    (hS : Bm B (m + k) S) : Bm B m S := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    obtain ⟨f, h1, -⟩ := hS
    exact ih (Bm.up h _ _ _ (h1 0).1 (h1 0).2)

private theorem BigS.pr {B : ℕ → Set V → Prop} (h : ∀ i, PR (B i))
    (hd : ∀ i j S, i ≤ j → B j S → B i S) : PR (BigS B) := by
  classical
  have key : ∀ (S A : Set V) (f : ℕ → Set V), (∀ i, f i ⊆ S) →
      (∀ i j, i < j → ∀ a ∈ f i, ∀ b ∈ f j, a < b) →
      {i | B i (f i ∩ A)}.Infinite → BigS B (S ∩ A) := by
    intro S A f h1 h2 hi
    let k := Nat.nth fun i => B i (f i ∩ A)
    have hk : StrictMono k := Nat.nth_strictMono hi
    refine ⟨fun i => f (k i) ∩ A, fun i => ⟨Set.inter_subset_inter_left _ (h1 _), ?_⟩, ?_⟩
    · exact hd _ _ _ hk.le_apply (Nat.nth_mem_of_infinite hi i)
    · exact fun i j hij a ha b hb => h2 _ _ (hk hij) a ha.1 b hb.1
  rintro S A ⟨f, h1, h2⟩
  by_cases hi : {i | B i (f i ∩ A)}.Infinite
  · exact .inl (key S A f (fun i => (h1 i).1) h2 hi)
  · right
    rw [Set.sdiff_eq]
    refine key S Aᶜ f (fun i => (h1 i).1) h2 ?_
    refine (Set.not_infinite.1 hi).infinite_compl.mono fun i hi' => ?_
    have := h i _ A (h1 i).2
    rw [Set.sdiff_eq] at this
    exact this.resolve_left hi'

private theorem Bm.pr {B : Set V → Prop} (h : PR B) : ∀ m, PR (Bm B m)
  | 0 => h
  | m + 1 => BigS.pr (fun _ => Bm.pr h m) fun _ _ _ _ h => h

private theorem BN.pr {B : Set V → Prop} (hu : Up B) (h : PR B) : ∀ n, PR (BN B n)
  | 0 => h
  | n + 1 => BigS.pr (fun m => Bm.pr (BN.pr hu h n) m) fun i j S hij hS => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact Bm.dec (BN.up hu n) hS

private theorem big_up (n : ℕ) : Up (Big (V := V) n) := BN.up (fun _ _ h h' => h'.mono h) n

private theorem big_pr (n : ℕ) : PR (Big (V := V) n) := by
  refine BN.pr (fun _ _ h h' => h'.mono h) ?_ n
  rintro S A ⟨x, hx⟩
  by_cases h : x ∈ A
  · exact .inl ⟨x, hx, h⟩
  · exact .inr ⟨x, hx, h⟩

private theorem leaves_bigS {B B' : ℕ → Set V → Prop} {C : Set V → Prop}
    (h : ∀ i S, B i S → ∃ L : ℕ → Set V, (∀ i, L i ⊆ S ∧ C (L i)) ∧
      ∀ c : ℕ → V, (∀ i, c i ∈ L i) → B' i (Set.range c)) {S : Set V} (hS : BigS B S) :
    ∃ L : ℕ → Set V, (∀ i, L i ⊆ S ∧ C (L i)) ∧
      ∀ c : ℕ → V, (∀ i, c i ∈ L i) → BigS B' (Set.range c) := by
  obtain ⟨f, h1, h2⟩ := hS
  choose L hL hc using fun i => h i (f i) (h1 i).2
  refine ⟨fun k => L k.unpair.1 k.unpair.2,
    fun k => ⟨(hL _ _).1.trans (h1 _).1, (hL _ _).2⟩, fun c hc' => ?_⟩
  have h3 : ∀ i j, c (Nat.pair i j) ∈ L i j := fun i j => by simpa using hc' (Nat.pair i j)
  refine ⟨fun i => Set.range fun j => c (Nat.pair i j), fun i => ⟨?_, hc i _ (h3 i)⟩, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨_, rfl⟩
  · rintro i i' hi _ ⟨j, rfl⟩ _ ⟨j', rfl⟩
    exact h2 i i' hi _ ((hL i j).1 (h3 i j)) _ ((hL i' j').1 (h3 i' j'))

private theorem leaves (C : Set V → Prop) (n : ℕ) (S : Set V) (hS : BN C n S) :
    ∃ L : ℕ → Set V, (∀ i, L i ⊆ S ∧ C (L i)) ∧
      ∀ c : ℕ → V, (∀ i, c i ∈ L i) → Big n (Set.range c) := by
  induction n generalizing S with
  | zero => exact ⟨fun _ => S, fun _ => ⟨subset_rfl, hS⟩, fun c _ => ⟨c 0, 0, rfl⟩⟩
  | succ n ih =>
    refine leaves_bigS (B' := fun m => Bm (Big n) m) (fun m => ?_) hS
    induction m with
    | zero => exact ih
    | succ m ihm => exact fun S hS => leaves_bigS (B' := fun _ => Bm (Big n) m) (fun _ => ihm) hS

private theorem BN.add (B : Set V → Prop) (a b : ℕ) : BN (BN B a) b = BN B (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change BigS (fun m => Bm (BN (BN B a) b) m) = BigS fun m => Bm (BN B (a + b)) m
    rw [ih]

/-- A triangle-free graph on a set of type `ω ^ (ω * (n + n))` has an independent set of type
`ω ^ (ω * n)`. -/
private theorem indep_big (G : SimpleGraph V)
    (tri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → False) (n : ℕ) {S : Set V}
    (hS : Big (n + n) S) :
    ∃ T ⊆ S, Big n T ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := by
  classical
  by_cases h : ∃ v, Big n (S ∩ {w | G.Adj v w})
  · obtain ⟨v, hv⟩ := h
    exact ⟨_, Set.inter_subset_left, hv, fun x hx y hy h => tri v x y hx.2 h hy.2⟩
  push Not at h
  have hS' : BN (Big n) n S := by
    rw [Big, BN.add]
    exact hS
  obtain ⟨L, hL, hc⟩ := leaves (Big n) n S hS'
  have pick : ∀ i (s : Finset V), ∃ x ∈ L i, ∀ v ∈ s, ¬ G.Adj v x := by
    intro i s
    suffices H : Big n (L i \ {x | ∃ v ∈ s, G.Adj v x}) by
      have hne : ∀ m (T : Set V), Big m T → T.Nonempty := by
        intro m T hT
        obtain ⟨L, hL, -⟩ := leaves Set.Nonempty m T hT
        exact (hL 0).2.mono (hL 0).1
      obtain ⟨x, hx, hx'⟩ := hne _ _ H
      exact ⟨x, hx, fun v hv h => hx' ⟨v, hv, h⟩⟩
    induction s using Finset.induction_on with
    | empty => simpa using (hL i).2
    | insert a s ha ih =>
      rcases big_pr n _ {w | G.Adj a w} ih with h1 | h1
      · exact absurd (big_up n _ _ (Set.inter_subset_inter_left _
          (Set.sdiff_subset.trans (hL i).1)) h1) (h a)
      · refine big_up n _ _ ?_ h1
        rintro x ⟨⟨hx1, hx2⟩, hx3⟩
        refine ⟨hx1, ?_⟩
        rintro ⟨v, hv, hvx⟩
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact hx3 hvx
        · exact hx2 ⟨v, hv, hvx⟩
  choose p hp hp' using pick
  let hist : ℕ → Finset V := Nat.rec ∅ fun i s => insert (p i s) s
  have hh : Monotone hist := monotone_nat_of_le_succ fun _ => Finset.subset_insert ..
  let c : ℕ → V := fun i => p i (hist i)
  have safe {i j : ℕ} (hij : i < j) : ¬ G.Adj (c i) (c j) :=
    hp' j (hist j) (c i) (hh (Nat.succ_le_of_lt hij) (Finset.mem_insert_self ..))
  refine ⟨Set.range c, ?_, hc c fun i => hp i _, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hL i).1 (hp i _)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact safe h hij
    · exact G.loopless.irrefl _ hij
    · exact safe h hij.symm

private theorem BigS.map {W : Type*} [LinearOrder W] {φ : V → W} {A : Set V}
    (hφ : StrictMonoOn φ A) {B : ℕ → Set V → Prop} {B' : ℕ → Set W → Prop}
    (h : ∀ i, ∀ S ⊆ A, B i S → B' i (φ '' S)) (S : Set V) (hA : S ⊆ A) (hS : BigS B S) :
    BigS B' (φ '' S) := by
  obtain ⟨f, h1, h2⟩ := hS
  refine ⟨fun i => φ '' f i, fun i => ⟨Set.image_mono (h1 i).1,
    h i _ ((h1 i).1.trans hA) (h1 i).2⟩, ?_⟩
  rintro i j hij _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact hφ (hA ((h1 i).1 ha)) (hA ((h1 j).1 hb)) (h2 i j hij a ha b hb)

private theorem Big.map {W : Type*} [LinearOrder W] {φ : V → W} {A : Set V}
    (hφ : StrictMonoOn φ A) (n : ℕ) : ∀ S ⊆ A, Big n S → Big n (φ '' S) := by
  induction n with
  | zero => exact fun S _ h => Set.Nonempty.image φ h
  | succ n ih =>
    refine BigS.map hφ fun m => ?_
    induction m with
    | zero => exact ih
    | succ m ihm => exact BigS.map hφ fun _ => ihm

/-- A `BigS`-large set `T` reaches arbitrarily high ranks below `b + ω ^ (ρ + 1)`: for each
`o < b + ω ^ (ρ + 1)`, some `s ∈ T` satisfies `o ≤ g s`. -/
private theorem bigS_rank {g : V → Ordinal.{u}} {S : Set V} (hg : StrictMonoOn g S)
    {B : Set V → Prop} {ρ : Ordinal.{u}}
    (h : ∀ T ⊆ S, B T → ∀ b, (∀ s ∈ T, b ≤ g s) → ∀ o < b + ω ^ ρ, ∃ s ∈ T, o ≤ g s)
    (T : Set V) (hT : T ⊆ S) (hB : BigS (fun _ => B) T) (b : Ordinal.{u})
    (hb : ∀ s ∈ T, b ≤ g s) (o : Ordinal.{u}) (ho : o < b + ω ^ (ρ + 1)) :
    ∃ s ∈ T, o ≤ g s := by
  obtain ⟨f, h1, h2⟩ := hB
  have hk : ∀ k : ℕ, ∀ s ∈ f k, b + ω ^ ρ * k ≤ g s := by
    intro k
    induction k with
    | zero => simpa using fun s hs => hb s ((h1 0).1 hs)
    | succ k ih =>
      intro s hs
      refine le_of_forall_lt fun o ho => ?_
      rw [Nat.cast_succ, mul_add_one, ← add_assoc] at ho
      obtain ⟨t, ht, hot⟩ := h (f k) ((h1 k).1.trans hT) (h1 k).2 _ ih o ho
      exact hot.trans_lt (hg (hT ((h1 k).1 ht)) (hT ((h1 _).1 hs))
        (h2 k _ (Nat.lt_succ_self k) t ht s hs))
  have h3 : ∃ k : ℕ, o < b + ω ^ ρ * k := by
    rcases lt_or_ge o b with h4 | h4
    · exact ⟨0, by simpa using h4⟩
    · obtain ⟨d, rfl⟩ := exists_add_of_le h4
      rw [opow_add_one] at ho
      have h5 : d < ω ^ ρ * ω := lt_of_add_lt_add_left ho
      obtain ⟨c, hc, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 h5
      obtain ⟨k, rfl⟩ := lt_omega0.1 hc
      exact ⟨k, by gcongr⟩
  obtain ⟨k, hk'⟩ := h3
  obtain ⟨s, hs, hos⟩ := h (f k) ((h1 k).1.trans hT) (h1 k).2 _ (hk k) o
    (hk'.trans_le (le_add_right le_rfl))
  exact ⟨s, (h1 k).1 hs, hos⟩

private theorem big_rank {g : V → Ordinal.{u}} {S : Set V} (hg : StrictMonoOn g S) (n : ℕ) :
    ∀ T ⊆ S, Big n T → ∀ b, (∀ s ∈ T, b ≤ g s) → ∀ o < b + ω ^ (ω * n : Ordinal.{u}),
      ∃ s ∈ T, o ≤ g s := by
  induction n with
  | zero =>
    rintro T - ⟨s, hs⟩ b hb o ho
    refine ⟨s, hs, (Order.lt_add_one_iff.1 ?_).trans (hb s hs)⟩
    simpa using ho
  | succ n ih =>
    intro T hT hB b hb o ho
    have h1 : ∀ m : ℕ, ∀ T ⊆ S, Bm (Big n) m T → ∀ b, (∀ s ∈ T, b ≤ g s) →
        ∀ o < b + ω ^ (ω * n + m : Ordinal.{u}), ∃ s ∈ T, o ≤ g s := by
      intro m
      induction m with
      | zero =>
        rw [Nat.cast_zero, add_zero]
        exact ih
      | succ m ihm =>
        intro T hT hB
        rw [Nat.cast_succ, ← add_assoc]
        exact bigS_rank hg ihm T hT hB
    obtain ⟨f, h2, -⟩ := hB
    have h3 : ∃ m : ℕ, o < b + ω ^ (ω * n + m : Ordinal.{u}) := by
      rcases lt_or_ge o b with h4 | h4
      · exact ⟨0, h4.trans_le (le_add_right le_rfl)⟩
      · obtain ⟨d, rfl⟩ := exists_add_of_le h4
        rw [Nat.cast_succ, mul_add_one] at ho
        have h5 : d < ω ^ (ω * n + ω : Ordinal.{u}) := lt_of_add_lt_add_left ho
        by_contra! h6
        refine h5.not_ge ((opow_le_of_isSuccLimit omega0_ne_zero
          (isSuccLimit_add _ isSuccLimit_omega0)).2 fun c hc => ?_)
        obtain ⟨e, he, hce⟩ := (lt_add_iff_of_isSuccLimit isSuccLimit_omega0).1 hc
        obtain ⟨m, rfl⟩ := lt_omega0.1 he
        exact (opow_le_opow_right omega0_pos hce.le).trans (le_of_add_le_add_left (h6 m))
    obtain ⟨m, hm⟩ := h3
    obtain ⟨s, hs, hos⟩ := h1 m (f m) ((h2 m).1.trans hT) (h2 m).2 b
      (fun s hs => hb s ((h2 m).1 hs)) o hm
    exact ⟨s, (h2 m).1 hs, hos⟩

end Large

private theorem assemble (red blue : SimpleGraph (ω ^ ω ^ 2 : Ordinal.{u}).ToType)
    (hc : IsCompl red blue)
    (tri : ∀ x y z, blue.Adj x y → blue.Adj y z → blue.Adj x z → False)
    (X : ℕ → Set (ω ^ ω ^ 2 : Ordinal.{u}).ToType) (hX : ∀ n, Big n (X n))
    (cross : ∀ n m, n < m → ∀ x ∈ X n, ∀ y ∈ X m, ¬ blue.Adj x y) :
    ∃ s, red.IsClique s ∧ typeLT s = ω ^ ω ^ 2 := by
  choose T hT hB hi using fun n => indep_big blue tri n (hX (n + n))
  refine ⟨⋃ n, T n, ?_, le_antisymm ?_ ?_⟩
  · intro x hx y hy hne
    obtain ⟨i, hx⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, hy⟩ := Set.mem_iUnion.1 hy
    rw [hc.eq_compl, SimpleGraph.compl_adj]
    refine ⟨hne, fun h => ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact cross _ _ (by omega) x (hT _ hx) y (hT _ hy) h
    · exact hi _ x hx y hy h
    · exact cross _ _ (by omega) y (hT _ hy) x (hT _ hx) h.symm
  · have h := (⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩ :
      ((· < ·) : (⋃ n, T n : Set _) → (⋃ n, T n : Set _) → Prop) ↪r
        ((· < ·) : (ω ^ ω ^ 2 : Ordinal.{u}).ToType → _ → Prop)).ordinal_type_le
    exact h.trans_eq (Ordinal.type_toType _)
  · generalize ht : typeLT (⋃ n, T n : Set (ω ^ ω ^ 2 : Ordinal.{u}).ToType) = t
    have key : ∀ n : ℕ, ω ^ (ω * n : Ordinal.{u}) ≤ t := by
      intro n
      refine le_of_forall_lt fun o ho => ?_
      classical
      let S : Set (ω ^ ω ^ 2 : Ordinal.{u}).ToType := ⋃ n, T n
      let g : (ω ^ ω ^ 2 : Ordinal.{u}).ToType → Ordinal.{u} := fun v =>
        if h : v ∈ S then typein (α := S) (· < ·) ⟨v, h⟩ else 0
      have hg : StrictMonoOn g S := by
        intro a ha b hb hab
        simp only [g, dite_eq_left ha, dite_eq_left hb]
        exact (typein_lt_typein (α := S) (· < ·)).2 hab
      obtain ⟨s, hs, hos⟩ := big_rank hg n (T n) (Set.subset_iUnion T n) (hB n) 0
        (fun _ _ => zero_le) o (by simpa using ho)
      refine hos.trans_lt ?_
      simp only [g, dite_eq_left (show s ∈ S from Set.mem_iUnion.2 ⟨n, hs⟩)]
      exact (typein_lt_type (α := S) (· < ·) _).trans_eq ht
    rw [pow_two, opow_le_of_isSuccLimit omega0_ne_zero
      (isSuccLimit_mul_right omega0_pos isSuccLimit_omega0)]
    intro c hc
    obtain ⟨d, hd, hcd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hc
    obtain ⟨n, rfl⟩ := lt_omega0.1 hd
    exact (opow_le_opow_right omega0_pos hcd.le).trans (key n)

/-! ### Generic numbers -/

/-- `Al p`: almost every natural number, for a fixed nonprincipal ultrafilter, satisfies `p`. -/
private def Al (p : ℕ → Prop) : Prop := ∀ᶠ h in (Filter.hyperfilter ℕ : Filter ℕ), p h

private theorem Al.mono {p q : ℕ → Prop} (h : Al p) (hpq : ∀ n, p n → q n) : Al q :=
  Filter.Eventually.mono h hpq

private theorem Al.and {p q : ℕ → Prop} (h : Al p) (h' : Al q) : Al fun n => p n ∧ q n :=
  Filter.Eventually.and h h'

private theorem Al.ex {p : ℕ → Prop} (h : Al p) : ∃ n, p n := Filter.Eventually.exists h

private theorem al_or {p q : ℕ → Prop} (h : Al fun n => p n ∨ q n) : Al p ∨ Al q :=
  Ultrafilter.eventually_or.1 h

private theorem not_al {p : ℕ → Prop} (h : ¬ Al p) : Al fun n => ¬ p n :=
  Ultrafilter.eventually_not.2 h

private theorem al_gt (b : ℕ) : Al fun n => b < n :=
  (Nat.hyperfilter_le_atTop) (Filter.eventually_gt_atTop b)

private theorem al_true {p : ℕ → Prop} (h : ∀ n, p n) : Al p := Filter.Eventually.of_forall h

/-- `EvL k φ`: reading `k` generic numbers one after the other gives a list satisfying `φ`. -/
private def EvL : ℕ → (List ℕ → Prop) → Prop
  | 0, φ => φ []
  | k + 1, φ => Al fun a => EvL k fun q => φ (a :: q)

private theorem EvL.mono {k : ℕ} {φ ψ : List ℕ → Prop} (h : EvL k φ)
    (H : ∀ q, q.length = k → φ q → ψ q) : EvL k ψ := by
  induction k generalizing φ ψ with
  | zero => exact H [] rfl h
  | succ k ih => exact Al.mono h fun a ha => ih ha fun q hq h' => H _ (by simp [hq]) h'

private theorem EvL.or {k : ℕ} {φ ψ : List ℕ → Prop} (h : EvL k fun q => φ q ∨ ψ q) :
    EvL k φ ∨ EvL k ψ := by
  induction k generalizing φ ψ with
  | zero => exact h
  | succ k ih => exact al_or (Al.mono h fun a ha => ih ha)

/-- Take a block of generic numbers above `B` for one game. -/
private theorem EvL.take {a b : ℕ} {φ : List ℕ → Prop} (h : EvL (a + b) φ) (B : ℕ) :
    ∃ α : List ℕ, α.length = a ∧ (∀ x ∈ α, B < x) ∧ α.Pairwise (· < ·) ∧
      EvL b fun q => φ (α ++ q) := by
  induction a generalizing φ B with
  | zero => exact ⟨[], rfl, by simp, by simp, by simpa using h⟩
  | succ a ih =>
    rw [Nat.succ_add] at h
    obtain ⟨t, ht, htB⟩ := (Al.and h (al_gt B)).ex
    obtain ⟨α, h1, h2, h3, h4⟩ := ih ht t
    refine ⟨t :: α, by simp [h1], ?_, ?_, by simpa using h4⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact htB
      · exact htB.trans (h2 x hx)
    · exact List.pairwise_cons.2 ⟨h2, h3⟩

/-! ### Positions and views -/

/-- The numbers of unopened blocks and of missing entries of the open block, after the numbers
in the (reversed) list have been read. -/
private def nr : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | h :: t =>
    if t = [] then (h, 0)
    else if (nr t).2 = 0 then ((nr t).1 - 1, h) else ((nr t).1, (nr t).2 - 1)

private def nn (l : List ℕ) : ℕ := (nr l).1

private def rr (l : List ℕ) : ℕ := (nr l).2

private theorem nn_one (h : ℕ) : nn [h] = h := by simp [nn, nr]

private theorem rr_one (h : ℕ) : rr [h] = 0 := by simp [rr, nr]

private theorem nn_cons0 {l : List ℕ} (h : ℕ) (hl : l ≠ []) (hr : rr l = 0) :
    nn (h :: l) = nn l - 1 := by
  simp only [rr] at hr
  simp [nn, nr, hl, hr]

private theorem rr_cons0 {l : List ℕ} (h : ℕ) (hl : l ≠ []) (hr : rr l = 0) :
    rr (h :: l) = h := by
  simp only [rr] at hr
  simp [rr, nr, hl, hr]

private theorem nn_cons1 {l : List ℕ} (h : ℕ) (hl : l ≠ []) (hr : rr l ≠ 0) :
    nn (h :: l) = nn l := by
  simp only [rr] at hr
  simp [nn, nr, hl, hr]

private theorem rr_cons1 {l : List ℕ} (h : ℕ) (hl : l ≠ []) (hr : rr l ≠ 0) :
    rr (h :: l) = rr l - 1 := by
  simp only [rr] at hr
  simp [rr, nr, hl, hr]

/-- A player as seen by one opponent: the numbers read, the blocks in which it will still pause,
and the pauses left in the open block. -/
private structure V where
  l : List ℕ
  cs : List ℕ
  as : List ℕ

private def V0 : V := ⟨[], [], []⟩

/-- The player may read a further number without pausing or announcing anything. -/
private def CR (u : V) : Prop :=
  u.l ≠ [] ∧ (∀ a ∈ u.as, a < rr u.l) ∧ (rr u.l = 0 → 0 < nn u.l ∧ ∀ c ∈ u.cs, c < nn u.l)

/-- The player is at a pause. -/
private def Brk (u : V) : Prop := u.l ≠ [] ∧ 0 < rr u.l ∧ ∃ a, u.as = rr u.l :: a

/-- The player is about to open a block in which it will pause. -/
private def Opn (u : V) : Prop :=
  u.l ≠ [] ∧ u.as = [] ∧ rr u.l = 0 ∧ 0 < nn u.l ∧ ∃ c, u.cs = nn u.l :: c

/-- The player has read everything. -/
private def Dn (u : V) : Prop := u.l ≠ [] ∧ nn u.l = 0 ∧ rr u.l = 0 ∧ u.cs = [] ∧ u.as = []

/-- One step of the moving player `u`. -/
private def StepM (st sw : V → Prop) (u : V) : Prop :=
  (CR u ∧ Al fun h => st ⟨h :: u.l, u.cs, u.as⟩) ∨
  (Brk u ∧ sw ⟨u.l, u.cs, u.as.tail⟩) ∨
  (Opn u ∧ ∃ j, EvL (j + 1) fun q => Al fun p => st ⟨p :: u.l, u.cs.tail, q.map (p - ·)⟩) ∨
  (u.l = [] ∧ ∃ k, EvL k fun q => Al fun p => st ⟨[p], q.map (p - ·), []⟩)

private abbrev St := Bool → V → V → Prop

/-- One step of the game; the first player moves when the flag is `true`. -/
private def Step (R : St) : St
  | true, x, y => StepM (fun x' => R true x' y) (fun x' => R false x' y) x
  | false, x, y => StepM (fun y' => R false x y') (fun y' => R true x y') y

private theorem StepM.mono {st sw st' sw' : V → Prop} {u : V} (h : StepM st sw u)
    (h1 : ∀ v, st v → st' v) (h2 : ∀ v, sw v → sw' v) : StepM st' sw' u := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
  · exact .inl ⟨h, h'.mono fun _ => h1 _⟩
  · exact .inr (.inl ⟨h, h2 _ h'⟩)
  · exact .inr (.inr (.inl ⟨h, j, h'.mono fun _ _ h => h.mono fun _ => h1 _⟩))
  · exact .inr (.inr (.inr ⟨h, k, h'.mono fun _ _ h => h.mono fun _ => h1 _⟩))

private theorem step_t (R : St) (x y : V) : Step R true x y =
    StepM (fun x' => R true x' y) (fun x' => R false x' y) x := rfl

private theorem step_f (R : St) (x y : V) : Step R false x y =
    StepM (fun y' => R false x y') (fun y' => R true x y') y := rfl

private theorem Step.mono {R R' : St} (H : ∀ s x y, R s x y → R' s x y) {s : Bool} {x y : V}
    (h : Step R s x y) : Step R' s x y := by
  cases s
  · rw [step_f] at h ⊢
    exact h.mono (fun _ => H _ _ _) (fun _ => H _ _ _)
  · rw [step_t] at h ⊢
    exact h.mono (fun _ => H _ _ _) (fun _ => H _ _ _)

/-- `L P`: the architect can force the play into a position in `P`. -/
private def L (P : St) : St := fun s x y =>
  ∀ R : St, (∀ s x y, P s x y ∨ Step R s x y → R s x y) → R s x y

private theorem L.mk {P : St} {s : Bool} {x y : V} (h : P s x y ∨ Step (L P) s x y) :
    L P s x y := by
  intro R hR
  exact hR _ _ _ (h.imp_right fun h => h.mono fun _ _ _ h' => h' R hR)

private theorem L.ind {P R : St} (H : ∀ s x y, L P s x y →
    P s x y ∨ Step (fun s x y => L P s x y ∧ R s x y) s x y → R s x y)
    {s : Bool} {x y : V} (h : L P s x y) : R s x y := by
  refine (h (fun s x y => L P s x y ∧ R s x y) ?_).2
  intro s x y h
  have h1 : L P s x y := L.mk (h.imp_right fun h => h.mono fun _ _ _ h' => h'.1)
  exact ⟨h1, H _ _ _ h1 h⟩

private theorem L.out {P : St} {s : Bool} {x y : V} (h : L P s x y) :
    P s x y ∨ Step (L P) s x y :=
  L.ind (R := fun s x y => P s x y ∨ Step (L P) s x y)
    (fun _ _ _ _ h => h.imp_right fun h => h.mono fun _ _ _ h' => h'.1) h

private theorem L.mono {P Q : St} (H : ∀ s x y, P s x y → L Q s x y) {s : Bool} {x y : V}
    (h : L P s x y) : L Q s x y :=
  L.ind (fun _ _ _ _ h => h.elim (H _ _ _)
    fun h => L.mk (.inr (h.mono fun _ _ _ h' => h'.2))) h

private theorem StepM.or {a b c d : V → Prop} {u : V}
    (h : StepM (fun v => a v ∨ b v) (fun v => c v ∨ d v) u) : StepM a c u ∨ StepM b d u := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
  · exact (al_or h').imp (fun h' => .inl ⟨h, h'⟩) fun h' => .inl ⟨h, h'⟩
  · exact h'.imp (fun h' => .inr (.inl ⟨h, h'⟩)) fun h' => .inr (.inl ⟨h, h'⟩)
  · exact (EvL.or (h'.mono fun _ _ h => al_or h)).imp
      (fun h' => .inr (.inr (.inl ⟨h, j, h'⟩))) fun h' => .inr (.inr (.inl ⟨h, j, h'⟩))
  · exact (EvL.or (h'.mono fun _ _ h => al_or h)).imp
      (fun h' => .inr (.inr (.inr ⟨h, k, h'⟩))) fun h' => .inr (.inr (.inr ⟨h, k, h'⟩))

private theorem L.or {P Q : St} {s : Bool} {x y : V}
    (h : L (fun s x y => P s x y ∨ Q s x y) s x y) : L P s x y ∨ L Q s x y := by
  refine L.ind (R := fun s x y => L P s x y ∨ L Q s x y) ?_ h
  rintro s x y - (h | h)
  · exact h.imp (fun h => L.mk (.inl h)) fun h => L.mk (.inl h)
  · have h1 := h.mono fun _ _ _ h' => h'.2
    cases s
    · rw [step_f] at h1
      exact h1.or.imp (fun h => L.mk (.inr h)) fun h => L.mk (.inr h)
    · rw [step_t] at h1
      exact h1.or.imp (fun h => L.mk (.inr h)) fun h => L.mk (.inr h)

private theorem L.split {P : St} {Q : ℕ → St} (B : ℕ)
    (H : ∀ s x y, P s x y → ∃ p < B, Q p s x y) {s : Bool} {x y : V} (h : L P s x y) :
    ∃ p < B, L (Q p) s x y := by
  induction B generalizing P with
  | zero =>
    exfalso
    refine L.ind (R := fun _ _ _ => False) ?_ h
    rintro s x y - (h | h)
    · obtain ⟨p, hp, -⟩ := H _ _ _ h
      omega
    · have h1 := h.mono fun _ _ _ h' => h'.2
      cases s <;>
      · rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, j, h⟩ | ⟨_, k, h⟩
        · exact h.ex.elim fun _ h => h
        · exact h
        · obtain ⟨α, -, -, -, h⟩ := EvL.take (b := 0) h 0
          exact h.ex.elim fun _ h => h
        · obtain ⟨α, -, -, -, h⟩ := EvL.take (b := 0) h 0
          exact h.ex.elim fun _ h => h
  | succ B ih =>
    have h1 : L (fun s x y => (∃ p < B, Q p s x y) ∨ Q B s x y) s x y := by
      refine L.mono (fun s x y h => L.mk (.inl ?_)) h
      obtain ⟨p, hp, h⟩ := H _ _ _ h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · exact .inl ⟨p, hp, h⟩
      · exact .inr h
    rcases h1.or with h1 | h1
    · obtain ⟨p, hp, h⟩ := ih (fun _ _ _ h => h) h1
      exact ⟨p, by omega, h⟩
    · exact ⟨B, by omega, h1⟩

private theorem EvL.split {k : ℕ} {Q : ℕ → List ℕ → Prop} (B : ℕ)
    (h : EvL k fun q => ∃ p < B, Q p q) : ∃ p < B, EvL k (Q p) := by
  induction B with
  | zero =>
    obtain ⟨α, -, -, -, p, hp, -⟩ := EvL.take (b := 0) h 0
    omega
  | succ B ih =>
    have h1 : EvL k fun q => (∃ p < B, Q p q) ∨ Q B q := h.mono fun q _ ⟨p, hp, h3⟩ => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
      · exact .inl ⟨p, hp, h3⟩
      · exact .inr (hp ▸ h3)
    rcases h1.or with h1 | h1
    · obtain ⟨p, hp, h⟩ := ih h1
      exact ⟨p, by omega, h⟩
    · exact ⟨B, by omega, h1⟩

private theorem Al.split {Q : ℕ → ℕ → Prop} (B : ℕ)
    (h : Al fun q => ∃ p < B, Q p q) : ∃ p < B, Al (Q p) := by
  induction B with
  | zero =>
    obtain ⟨_, p, hp, -⟩ := h.ex
    omega
  | succ B ih =>
    have h1 : Al fun q => (∃ p < B, Q p q) ∨ Q B q := h.mono fun q ⟨p, hp, h3⟩ => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
      · exact .inl ⟨p, hp, h3⟩
      · exact .inr (hp ▸ h3)
    rcases al_or h1 with h1 | h1
    · obtain ⟨p, hp, h⟩ := ih h1
      exact ⟨p, by omega, h⟩
    · exact ⟨B, by omega, h1⟩

/-! ### The red side: generic numbers and runs -/

/-- `K P s u w`: the player `u` in role `s` moves against `w` and can force `P`. -/
private def K (P : St) (s : Bool) (u w : V) : Prop := cond s (L P s u w) (L P s w u)

private theorem K.mk {P : St} {s : Bool} {u w : V}
    (h : StepM (fun u' => K P s u' w) (fun u' => K P (!s) w u') u) : K P s u w := by
  cases s
  · exact L.mk (.inr h)
  · exact L.mk (.inr h)

/-- What a position offers for the next generic number `n`; `q` lists the numbers already set
aside and `k` the number of those still wanted. -/
private def Gn (P : St) (s : Bool) (u w : V) (q : List ℕ) (k n : ℕ) : Prop :=
  (CR u → ¬ K P s u w → ¬ K P s ⟨n :: u.l, u.cs, u.as⟩ w) ∧
  (∀ Φ : List ℕ → ℕ → Prop,
    (Φ = (fun q p => K P s ⟨p :: u.l, u.cs.tail, q.map (p - ·)⟩ w) ∨
      Φ = fun q p => K P s ⟨[p], q.map (p - ·), []⟩ w) →
    (¬ EvL (k + 1) (fun r => Al (Φ (q ++ r))) → ¬ EvL k fun r => Al (Φ (q ++ [n] ++ r))) ∧
    (¬ Al (Φ q) → ¬ Φ q n))

private theorem Gn.al (P : St) (s : Bool) (u w : V) (q : List ℕ) (k : ℕ) :
    Al (Gn P s u w q k) := by
  have imp : ∀ (a : Prop) (p : ℕ → Prop), (a → Al p) → Al fun n => a → p n := by
    intro a p h
    by_cases ha : a
    · exact (h ha).mono fun _ h _ => h
    · exact al_true fun _ h => absurd h ha
  have main : ∀ Φ : List ℕ → ℕ → Prop, Al fun n =>
      (¬ EvL (k + 1) (fun r => Al (Φ (q ++ r))) → ¬ EvL k fun r => Al (Φ (q ++ [n] ++ r))) ∧
      (¬ Al (Φ q) → ¬ Φ q n) := by
    intro Φ
    have h1 : Al fun n => ¬ EvL (k + 1) (fun r => Al (Φ (q ++ r))) →
        ¬ EvL k fun r => Al (Φ (q ++ [n] ++ r)) := by
      apply imp
      intro h
      apply (not_al h).mono
      intro n hn
      simpa using hn
    have h2 : Al fun n => ¬ Al (Φ q) → ¬ Φ q n := by
      apply imp
      exact not_al
    exact h1.and h2
  have h1 : Al fun n => CR u → ¬ K P s u w → ¬ K P s ⟨n :: u.l, u.cs, u.as⟩ w := by
    apply imp
    intro h
    apply imp
    intro h'
    apply not_al
    intro h''
    exact h' (K.mk (Or.inl ⟨h, h''⟩))
  have h2 := (main fun q p => K P s ⟨p :: u.l, u.cs.tail, q.map (p - ·)⟩ w).and
    (main fun q p => K P s ⟨[p], q.map (p - ·), []⟩ w)
  apply (h1.and h2).mono
  intro n hn
  constructor
  · exact hn.1
  · intro Φ hΦ
    rcases hΦ with h | h
    · rw [h]
      exact hn.2.1
    · rw [h]
      exact hn.2.2

private theorem Gn.read {P : St} {s : Bool} {u w : V} {q : List ℕ} {k n : ℕ}
    (h : Gn P s u w q k n) (h1 : CR u) (h2 : ¬ K P s u w) : ¬ K P s ⟨n :: u.l, u.cs, u.as⟩ w :=
  And.left h h1 h2

private theorem Gn.more {P : St} {s : Bool} {u w : V} {q : List ℕ} {k n : ℕ}
    (h : Gn P s u w q k n) {Φ : List ℕ → ℕ → Prop}
    (hΦ : Φ = (fun q p => K P s ⟨p :: u.l, u.cs.tail, q.map (p - ·)⟩ w) ∨
      Φ = fun q p => K P s ⟨[p], q.map (p - ·), []⟩ w)
    (h1 : ¬ EvL (k + 1) (fun r => Al (Φ (q ++ r)))) : ¬ EvL k fun r => Al (Φ (q ++ [n] ++ r)) :=
  And.left (And.right h Φ hΦ) h1

private theorem Gn.last {P : St} {s : Bool} {u w : V} {q : List ℕ} {k n : ℕ}
    (h : Gn P s u w q k n) {Φ : List ℕ → ℕ → Prop}
    (hΦ : Φ = (fun q p => K P s ⟨p :: u.l, u.cs.tail, q.map (p - ·)⟩ w) ∨
      Φ = fun q p => K P s ⟨[p], q.map (p - ·), []⟩ w)
    (h1 : ¬ Al (Φ q)) : ¬ Φ q n :=
  And.right (And.right h Φ hΦ) h1

/-- All the numbers of a list, and its length, are at most `b`. -/
private def LeL (b : ℕ) (l : List ℕ) : Prop := l.length ≤ b ∧ ∀ a ∈ l, a ≤ b

private def LeV (b : ℕ) (u : V) : Prop := LeL b u.l ∧ LeL b u.cs ∧ LeL b u.as

private theorem LeL.mono {b c : ℕ} {l : List ℕ} (h : LeL b l) (hbc : b ≤ c) : LeL c l :=
  ⟨h.1.trans hbc, fun a ha => (h.2 a ha).trans hbc⟩

private theorem LeV.mono {b c : ℕ} {u : V} (h : LeV b u) (hbc : b ≤ c) : LeV c u :=
  ⟨h.1.mono hbc, h.2.1.mono hbc, h.2.2.mono hbc⟩

private theorem LeL.sub {b : ℕ} {l l' : List ℕ} (h : LeL b l) (hs : l'.Sublist l) : LeL b l' :=
  ⟨hs.length_le.trans h.1, fun a ha => h.2 a (hs.subset ha)⟩

private theorem LeL.cons {b n : ℕ} {l : List ℕ} (h : LeL b l) (hn : b < n) : LeL n (n :: l) :=
  ⟨by have := h.1; simp only [List.length_cons]; omega, fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_rfl
    · exact (h.2 a ha).trans hn.le⟩

private theorem leL_nil (b : ℕ) : LeL b [] := ⟨Nat.zero_le _, by simp⟩

private theorem leL_finite (b : ℕ) : {l | LeL b l}.Finite := by
  have : ∀ k, {l : List ℕ | l.length ≤ k ∧ ∀ a ∈ l, a ≤ b}.Finite := by
    intro k
    induction k with
    | zero =>
      refine (Set.finite_singleton []).subset ?_
      rintro l ⟨h, -⟩
      simpa using h
    | succ k ih =>
      refine ((Set.finite_singleton []).union (((Set.finite_Iic b).prod ih).image
        fun p => p.1 :: p.2)).subset ?_
      rintro l ⟨h, h'⟩
      cases l with
      | nil => exact .inl rfl
      | cons a l =>
        right
        have h1 : a ≤ b := h' a (by simp)
        have h2 : l.length ≤ k := by simpa using h
        have h3 : ∀ c ∈ l, c ≤ b := fun c hc => h' c (by simp [hc])
        exact ⟨(a, l), ⟨h1, h2, h3⟩, rfl⟩
  exact this b

private theorem leV_finite (b : ℕ) : {u | LeV b u}.Finite := by
  refine (((leL_finite b).prod ((leL_finite b).prod (leL_finite b))).image
    fun p => (⟨p.1, p.2.1, p.2.2⟩ : V)).subset ?_
  rintro ⟨l, cs, as⟩ ⟨h1, h2, h3⟩
  exact ⟨(l, cs, as), ⟨h1, h2, h3⟩, rfl⟩

private theorem al_finite {D : Type*} {F : Set D} (hF : F.Finite) {A : D → ℕ → Prop}
    (h : ∀ d ∈ F, Al (A d)) : Al fun n => ∀ d ∈ F, A d n :=
  (Filter.eventually_all_finite hF).2 h

/-- `nx b` is above `b` and generic for all positions with data up to `b`. -/
private def Nx (P : Bool → St) (nx : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, b < nx b ∧ ∀ (f s : Bool) (u w : V) (q : List ℕ) (k : ℕ),
    LeV b u → LeV b w → LeL b q → k ≤ b → Gn (P f) s u w q k (nx b)

/-- A function whose value at `b` is above `b` and generic for all positions with data up to
`b`. -/
private theorem exists_nx (P : Bool → St) : ∃ nx : ℕ → ℕ, Nx P nx := by
  have : ∀ b, ∃ n, b < n ∧
      ∀ f s u w q k, LeV b u → LeV b w → LeL b q → k ≤ b → Gn (P f) s u w q k n := by
    intro b
    have h := al_finite (D := Bool × Bool × V × V × List ℕ × ℕ)
      (F := Set.univ ×ˢ Set.univ ×ˢ {u | LeV b u} ×ˢ {u | LeV b u} ×ˢ {q | LeL b q} ×ˢ Set.Iic b)
      (Set.finite_univ.prod (Set.finite_univ.prod ((leV_finite b).prod ((leV_finite b).prod
        ((leL_finite b).prod (Set.finite_Iic b))))))
      (A := fun d => Gn (P d.1) d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2)
      fun d _ => Gn.al _ _ _ _ _ _
    obtain ⟨n, hn, h⟩ := ((al_gt b).and h).ex
    exact ⟨n, hn, fun f s u w q k h1 h2 h3 h4 => h (f, s, u, w, q, k)
      ⟨trivial, trivial, h1, h2, h3, h4⟩⟩
  exact ⟨fun b => (this b).choose, fun b => (this b).choose_spec⟩

/-- The numbers `nx b, nx (nx b), …`. -/
private def ch (nx : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, b => nx b :: ch nx k (nx b)

/-- The last bound of `ch nx k b`. -/
private def en (nx : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | k + 1, b => en nx k (nx b)

section Runs

private theorem en_ge {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    (k b : ℕ) : b ≤ en nx k b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih => exact (hnx b).1.le.trans (ih _)

private theorem ch_mem {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    {k b a : ℕ} (h : a ∈ ch nx k b) : b < a ∧ a ≤ en nx k b := by
  induction k generalizing b with
  | zero => simp [ch] at h
  | succ k ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨(hnx b).1, en_ge hnx _ _⟩
    · exact ⟨(hnx b).1.trans (ih h).1, (ih h).2⟩

private theorem ch_length {nx : ℕ → ℕ}
    (k b : ℕ) : (ch nx k b).length = k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [ch, ih]

private theorem ch_sorted {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    (k b : ℕ) : (ch nx k b).Pairwise (· < ·) := by
  induction k generalizing b with
  | zero => exact .nil
  | succ k ih => exact List.pairwise_cons.2 ⟨fun a ha => (ch_mem hnx ha).1, ih _⟩

/-- Sublists of a chain are generic for every announcement. -/
private theorem ch_generic {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    {f s : Bool} {u w : V} {Φ : List ℕ → ℕ → Prop}
    (hΦ : Φ = (fun q p => K (P f) s ⟨p :: u.l, u.cs.tail, q.map (p - ·)⟩ w) ∨
      Φ = fun q p => K (P f) s ⟨[p], q.map (p - ·), []⟩ w) :
    ∀ (k b : ℕ) (r q : List ℕ), LeV b u → LeV b w → LeL b r → q.Sublist (ch nx k b) →
      q.length ≤ b → ¬ EvL q.length (fun t => Al (Φ (r ++ t))) →
      ¬ Φ (r ++ q) (nx (en nx k b)) := by
  intro k
  induction k with
  | zero =>
    intro b r q hu hw hr hq _ h
    obtain rfl : q = [] := by simpa [ch] using hq
    have h1 := (hnx b).2 f s u w r 0 hu hw hr (Nat.zero_le _)
    rw [List.append_nil]
    have h2 : ¬ Al (Φ r) := by
      intro h2
      apply h
      change Al (Φ (r ++ []))
      rw [List.append_nil]
      exact h2
    exact h1.last hΦ h2
  | succ k ih =>
    intro b r q hu hw hr hq hl h
    have hb := (hnx b).1
    cases hq with
    | cons _ hq =>
      exact ih (nx b) r q (hu.mono hb.le) (hw.mono hb.le) (hr.mono hb.le) hq (hl.trans hb.le) h
    | @cons_cons q _ _ hq =>
      simp only [List.length_cons] at hl h
      have h1 := ((hnx b).2 f s u w r q.length hu hw hr (by omega)).more hΦ h
      have hr' : LeL (nx b) (r ++ [nx b]) := by
        constructor
        · have := hr.1
          simp only [List.length_append, List.length_singleton]
          omega
        · intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · exact (hr.2 a ha).trans hb.le
          · exact (List.mem_singleton.1 ha).le
      have h2 := ih (nx b) (r ++ [nx b]) q (hu.mono hb.le) (hw.mono hb.le) hr' hq (by omega) h1
      rwa [List.append_assoc] at h2

end Runs

/-- `Sb v u`: `v` pauses at some of the potential pauses of `u`. -/
private def Sb (v u : V) : Prop := v.l = u.l ∧ v.cs.Sublist u.cs ∧ v.as.Sublist u.as

private theorem Sb.rfl' (u : V) : Sb u u := ⟨rfl, .refl _, .refl _⟩

private theorem Sb.le {b : ℕ} {v u : V} (h : Sb v u) (hu : LeV b u) : LeV b v :=
  ⟨h.1 ▸ hu.1, hu.2.1.sub h.2.1, hu.2.2.sub h.2.2⟩

/-- Red wins for every choice of pauses among the potential ones. -/
private def Rd (P : St) (s : Bool) (u w : V) : Prop := ∀ u' w', Sb u' u → Sb w' w → ¬ K P s u' w'

/-- A run of the moving player scheduling `i + 1` potential pauses in each marked block it opens. -/
private inductive Go (nx : ℕ → ℕ) (i : ℕ) : ℕ → V → ℕ → V → Prop
  | read {b u c v} : CR u → Go nx i (nx b) ⟨nx b :: u.l, u.cs, u.as⟩ c v → Go nx i b u c v
  | opn {b u c v} : Opn u → (∀ a ∈ u.cs.tail, a < nn u.l) →
      Go nx i (nx (en nx (i + 1) b)) ⟨nx (en nx (i + 1) b) :: u.l, u.cs.tail,
        (ch nx (i + 1) b).map (nx (en nx (i + 1) b) - ·)⟩ c v → Go nx i b u c v
  | brk {b u} : Brk u → Go nx i b u b ⟨u.l, u.cs, u.as.tail⟩
  | dn {b u} : Dn u → Go nx i b u b u

section Runs2

private theorem le_opened {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    {i b : ℕ} {l cs : List ℕ} (hib : i < b) (hl : LeL b l)
    (hcs : LeL b cs) :
    LeV (nx (en nx (i + 1) b)) ⟨nx (en nx (i + 1) b) :: l, cs,
      (ch nx (i + 1) b).map (nx (en nx (i + 1) b) - ·)⟩ := by
  have h1 : b ≤ en nx (i + 1) b := en_ge hnx (i + 1) b
  have h2 : en nx (i + 1) b < nx (en nx (i + 1) b) := (hnx (en nx (i + 1) b)).1
  have h3 : (ch nx (i + 1) b).length = i + 1 := ch_length _ _
  generalize nx (en nx (i + 1) b) = p at *
  generalize en nx (i + 1) b = e at *
  generalize ch nx (i + 1) b = q at *
  have h4 : LeL p (q.map (p - ·)) := by
    constructor
    · rw [List.length_map]
      omega
    · intro a ha
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
      exact Nat.sub_le _ _
  exact And.intro (LeL.cons (LeL.mono hl h1) h2) (And.intro (LeL.mono hcs (h1.trans h2.le)) h4)

private theorem Go.keep {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    {i b c : ℕ} {u v : V} (h : Go nx i b u c v) (hib : i < b)
    (hu : LeV b u) : b ≤ c ∧ LeV c v := by
  induction h with
  | @read b u c v _ _ ih =>
    have hb := (hnx b).1
    have := ih (by omega) ⟨hu.1.cons hb, hu.2.1.mono hb.le, hu.2.2.mono hb.le⟩
    exact ⟨hb.le.trans this.1, this.2⟩
  | @opn b u c v _ _ _ ih =>
    have h1 := en_ge hnx (i + 1) b
    have h2 := (hnx (en nx (i + 1) b)).1
    have := ih (by omega) (le_opened hnx hib hu.1 (hu.2.1.sub (List.tail_sublist _)))
    exact ⟨by omega, this.2⟩
  | brk _ => exact ⟨le_rfl, hu.1, hu.2.1, hu.2.2.sub (List.tail_sublist _)⟩
  | dn _ => exact ⟨le_rfl, hu⟩

/-- A run keeps red winning, whether the player pauses at its end or goes on. -/
private theorem Go.red {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    {f s : Bool} {i b c : ℕ} {u v w : V} (h : Go nx i b u c v) (hib : i < b)
    (hu : LeV b u) (hw : LeV b w) (hr : Rd (P f) s u w) :
    Rd (P f) s v w ∧ (Dn v ∨ Rd (P f) (!s) w v) := by
  induction h with
  | @read b u c v hcr _ ih =>
    have hb := (hnx b).1
    refine ih (by omega) ⟨hu.1.cons hb, hu.2.1.mono hb.le, hu.2.2.mono hb.le⟩
      (hw.mono hb.le) ?_
    rintro ⟨l, cs, as⟩ w' ⟨rfl, h2, h3⟩ hw'
    have h4 : Sb ⟨u.l, cs, as⟩ u := ⟨rfl, h2, h3⟩
    exact ((hnx b).2 f s ⟨u.l, cs, as⟩ w' [] 0 (h4.le hu) (hw'.le hw) (leL_nil _)
      (Nat.zero_le _)).read ⟨hcr.1, fun a ha => hcr.2.1 a (h3.subset ha),
        fun h => ⟨(hcr.2.2 h).1, fun c hc => (hcr.2.2 h).2 c (h2.subset hc)⟩⟩ (hr _ _ h4 hw')
  | @opn b u c v ho hlt _ ih =>
    have h1 := en_ge hnx (i + 1) b
    have h2 := (hnx (en nx (i + 1) b)).1
    refine ih (by omega) (le_opened hnx hib hu.1 (hu.2.1.sub (List.tail_sublist _)))
      (hw.mono (by omega)) ?_
    rintro ⟨l, cs, as⟩ w' ⟨rfl, h3, h4⟩ hw'
    obtain ⟨hl, has, hrr, hnn, cs0, hcs⟩ := ho
    simp only [hcs, List.tail_cons] at h3 h4 hlt
    obtain ⟨q, hq, rfl⟩ := List.sublist_map_iff.1 h4
    rcases q.eq_nil_or_concat' with rfl | ⟨q0, a0, hq0⟩
    · have h5 : Sb ⟨u.l, cs, []⟩ u := ⟨rfl, h3.trans (hcs ▸ List.sublist_cons_self _ _), by simp⟩
      exact ((hnx (en nx (i + 1) b)).2 f s ⟨u.l, cs, []⟩ w' [] 0 ((h5.le hu).mono h1)
        ((hw'.le hw).mono h1) (leL_nil _) (Nat.zero_le _)).read
        ⟨hl, by simp, fun _ => ⟨hnn, fun a ha => hlt a (h3.subset ha)⟩⟩ (hr _ _ h5 hw')
    · have hlen : q.length = q0.length + 1 := by simp [hq0]
      have hql : q.length ≤ i + 1 := by simpa [ch_length] using hq.length_le
      have h5 : Sb ⟨u.l, nn u.l :: cs, []⟩ u := ⟨rfl, hcs ▸ h3.cons_cons _, by simp⟩
      have h6 : Opn ⟨u.l, nn u.l :: cs, []⟩ := ⟨hl, rfl, hrr, hnn, cs, rfl⟩
      have h7 := ch_generic hnx (f := f) (s := s) (u := ⟨u.l, nn u.l :: cs, []⟩) (w := w')
        (Φ := fun q p => K (P f) s ⟨p :: u.l, cs, q.map (p - ·)⟩ w')
        (Or.inl rfl) (i + 1) b [] q (h5.le hu) (hw'.le hw) (leL_nil _) hq (by omega)
      rw [hlen] at h7
      exact h7 fun h => hr _ _ h5 hw' (K.mk (Or.inr (Or.inr (Or.inl ⟨h6, _, h⟩))))
  | @brk b u hb =>
    obtain ⟨hl, h0, a, ha⟩ := hb
    refine ⟨fun u' w' h1 h2 => hr u' w' ⟨h1.1, h1.2.1, h1.2.2.trans (List.tail_sublist _)⟩ h2,
      .inr ?_⟩
    rintro w' ⟨l, cs, as⟩ h2 ⟨rfl, h3, h4⟩ h5
    simp only [ha, List.tail_cons] at h3 h4
    exact hr ⟨u.l, cs, rr u.l :: as⟩ w' ⟨rfl, h3, ha ▸ h4.cons_cons _⟩ h2
      (K.mk (.inr (.inl ⟨⟨hl, h0, as, rfl⟩, h5⟩)))
  | dn hd => exact ⟨hr, .inl hd⟩

end Runs2

/-! ### Existence of runs -/

/-- Structure of a position between two moves. -/
private def Ok (u : V) : Prop :=
  u.l ≠ [] ∧ u.as.Pairwise (· > ·) ∧ (∀ a ∈ u.as, 0 < a ∧ a ≤ rr u.l) ∧
    u.cs.Pairwise (· > ·) ∧ ∀ c ∈ u.cs, 0 < c ∧ c ≤ nn u.l

/-- A position at the start of a run: no pause is due. -/
private def Id (u : V) : Prop := Ok u ∧ ∀ a ∈ u.as, a < rr u.l

private theorem Go.ok {nx : ℕ → ℕ} {i b c : ℕ} {u v : V} (h : Go nx i b u c v) (hb : i < b)
    (hsort : ∀ b, (ch nx (i + 1) b).Pairwise (· < ·) ∧
      ∀ a ∈ ch nx (i + 1) b, 0 < a ∧ a < nx (en nx (i + 1) b))
    (hlt : ∀ b, b < nx b ∧ b ≤ en nx (i + 1) b) (hu : Ok u) : Id v ∧ u.l <:+ v.l := by
  induction h with
  | @read b u c v hcr _ ih =>
    have h1 := (hlt b).1
    refine (ih (by omega) ?_).imp_right fun h => (List.suffix_cons _ _).trans h
    obtain ⟨h2, h3, h4, h5, h6⟩ := hu
    refine ⟨by simp, h3, ?_, h5, ?_⟩
    · intro a ha
      have h7 := hcr.2.1 a ha
      refine ⟨(h4 a ha).1, ?_⟩
      change a ≤ rr (nx b :: u.l)
      rw [rr_cons1 _ h2 (by omega)]
      omega
    · intro a ha
      refine ⟨(h6 a ha).1, ?_⟩
      change a ≤ nn (nx b :: u.l)
      by_cases h7 : rr u.l = 0
      · have := (hcr.2.2 h7).2 a ha
        rw [nn_cons0 _ h2 h7]
        omega
      · rw [nn_cons1 _ h2 h7]
        exact (h6 a ha).2
  | @opn b u c v ho hlt' _ ih =>
    have h1 := (hlt b).2
    have h1' := (hlt (en nx (i + 1) b)).1
    refine (ih (by omega) ?_).imp_right fun h => (List.suffix_cons _ _).trans h
    obtain ⟨h2, h3, h4, h5, h6⟩ := hu
    refine ⟨by simp, ?_, ?_, h5.sublist (List.tail_sublist _), ?_⟩
    · refine List.pairwise_map.2 ((hsort b).1.imp_of_mem fun {x y} hx hy hxy => ?_)
      have := ((hsort b).2 y hy).2
      omega
    · intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      have := (hsort b).2 q hq
      change _ ∧ _ ≤ rr (_ :: u.l)
      rw [rr_cons0 _ h2 ho.2.2.1]
      omega
    · intro a ha
      have := hlt' a ha
      refine ⟨(h6 a (List.mem_of_mem_tail ha)).1, ?_⟩
      change a ≤ nn (_ :: u.l)
      rw [nn_cons0 _ h2 ho.2.2.1]
      omega
  | @brk b u hbr =>
    obtain ⟨h2, h3, h4, h5, h6⟩ := hu
    obtain ⟨-, -, a, ha⟩ := hbr
    refine ⟨⟨⟨h2, h3.sublist (List.tail_sublist _), fun a ha => h4 a (List.mem_of_mem_tail ha),
      h5, h6⟩, ?_⟩, List.suffix_rfl⟩
    rw [ha] at h3
    simpa [ha] using (List.pairwise_cons.1 h3).1
  | @dn b u hd =>
    exact ⟨⟨hu, by simp [hd.2.2.2.2]⟩, List.suffix_rfl⟩

private theorem Go.exists {nx : ℕ → ℕ} {i : ℕ}
    (hsort : ∀ b, (ch nx (i + 1) b).Pairwise (· < ·) ∧
      ∀ a ∈ ch nx (i + 1) b, 0 < a ∧ a < nx (en nx (i + 1) b)) :
    ∀ (n r b : ℕ) (u : V), nn u.l = n → rr u.l = r → Ok u → ∃ c v, Go nx i b u c v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro r
  induction r with
  | zero =>
    intro b u hn hr hu
    obtain ⟨h2, h3, h4, h5, h6⟩ := hu
    have has : u.as = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      have := h4 a ha
      omega
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have hcs : u.cs = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
        have := h6 a ha
        omega
      exact ⟨b, u, .dn ⟨h2, by omega, hr, hcs, has⟩⟩
    by_cases hc : ∀ c ∈ u.cs, c < nn u.l
    · have h7 : Ok ⟨nx b :: u.l, u.cs, u.as⟩ := by
        refine ⟨by simp, h3, by simp [has], h5, fun a ha => ⟨(h6 a ha).1, ?_⟩⟩
        have := hc a ha
        change a ≤ nn (nx b :: u.l)
        rw [nn_cons0 _ h2 hr]
        omega
      obtain ⟨c, v, h⟩ := ihn (n - 1) (by omega) _ (nx b) ⟨nx b :: u.l, u.cs, u.as⟩
        (by rw [nn_cons0 _ h2 hr, hn]) rfl h7
      exact ⟨c, v, .read ⟨h2, by simp [has], fun _ => ⟨by omega, hc⟩⟩ h⟩
    · push Not at hc
      obtain ⟨c0, hc0, hc1⟩ := hc
      obtain ⟨c1, cs, hcs⟩ : ∃ c1 cs, u.cs = c1 :: cs :=
        List.exists_cons_of_ne_nil (List.ne_nil_of_mem hc0)
      rw [hcs] at h5
      have h8 : c1 = nn u.l := by
        have h9 := (h6 c1 (by simp [hcs])).2
        rw [hcs] at hc0
        rcases List.mem_cons.1 hc0 with rfl | h
        · omega
        · have := (List.pairwise_cons.1 h5).1 c0 h
          omega
      have h9 : ∀ a ∈ u.cs.tail, a < nn u.l := by
        rw [hcs, ← h8]
        exact (List.pairwise_cons.1 h5).1
      have h7 : Ok ⟨nx (en nx (i + 1) b) :: u.l, u.cs.tail,
          (ch nx (i + 1) b).map (nx (en nx (i + 1) b) - ·)⟩ := by
        refine ⟨by simp, ?_, ?_, (hcs ▸ h5 : u.cs.Pairwise _).sublist (List.tail_sublist _), ?_⟩
        · refine List.pairwise_map.2 ((hsort b).1.imp_of_mem fun {x y} hx hy hxy => ?_)
          have := ((hsort b).2 y hy).2
          omega
        · intro a ha
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
          have := (hsort b).2 q hq
          change _ ∧ _ ≤ rr (_ :: u.l)
          rw [rr_cons0 _ h2 hr]
          omega
        · intro a ha
          have := h9 a ha
          refine ⟨(h6 a (List.mem_of_mem_tail ha)).1, ?_⟩
          change a ≤ nn (_ :: u.l)
          rw [nn_cons0 _ h2 hr]
          omega
      obtain ⟨c, v, h⟩ := ihn (n - 1) (by omega) _ (nx (en nx (i + 1) b)) _
        (by rw [nn_cons0 _ h2 hr, hn]) rfl h7
      exact ⟨c, v, .opn ⟨h2, has, hr, by omega, cs, by rw [hcs, h8]⟩ h9 h⟩
  | succ r ihr =>
    intro b u hn hr hu
    obtain ⟨h2, h3, h4, h5, h6⟩ := hu
    have hr0 : rr u.l ≠ 0 := by omega
    by_cases hc : ∀ a ∈ u.as, a < rr u.l
    · have h7 : Ok ⟨nx b :: u.l, u.cs, u.as⟩ := by
        refine ⟨by simp, h3, fun a ha => ⟨(h4 a ha).1, ?_⟩, h5, fun a ha => ⟨(h6 a ha).1, ?_⟩⟩
        · have := hc a ha
          change a ≤ rr (nx b :: u.l)
          rw [rr_cons1 _ h2 hr0]
          omega
        · change a ≤ nn (nx b :: u.l)
          rw [nn_cons1 _ h2 hr0]
          exact (h6 a ha).2
      obtain ⟨c, v, h⟩ := ihr (nx b) ⟨nx b :: u.l, u.cs, u.as⟩ (by rw [nn_cons1 _ h2 hr0, hn])
        (by rw [rr_cons1 _ h2 hr0, hr]; rfl) h7
      exact ⟨c, v, .read ⟨h2, hc, fun h => absurd h hr0⟩ h⟩
    · push Not at hc
      obtain ⟨c0, hc0, hc1⟩ := hc
      obtain ⟨c1, as, has⟩ : ∃ c1 as, u.as = c1 :: as :=
        List.exists_cons_of_ne_nil (List.ne_nil_of_mem hc0)
      have h8 : c1 = rr u.l := by
        have h9 := (h4 c1 (by simp [has])).2
        rw [has] at hc0 h3
        rcases List.mem_cons.1 hc0 with rfl | h
        · omega
        · have := (List.pairwise_cons.1 h3).1 c0 h
          omega
      exact ⟨b, _, .brk ⟨h2, by omega, as, by rw [has, h8]⟩⟩

/-! ### Words and the joint play -/

/-- The mover has finished, the other player has no pause left, and `Q` can be forced by the
other player alone. -/
private def P1 (Q : St) : St := fun s x y =>
  cond s (Dn x ∧ y.cs = [] ∧ y.as = []) (Dn y ∧ x.cs = [] ∧ x.as = []) ∧ L Q (!s) x y

private theorem K.p1 {Q : St} {s : Bool} {u w : V} (hu : Dn u) (h1 : w.cs = []) (h2 : w.as = [])
    (h : K Q (!s) w u) : K (P1 Q) s u w := by
  cases s
  · exact L.mk (.inl ⟨⟨hu, h1, h2⟩, h⟩)
  · exact L.mk (.inl ⟨⟨hu, h1, h2⟩, h⟩)

/-- Both players have finished and the two words are joined. -/
private def P0 (col : List ℕ → List ℕ → Prop) : St := fun _ x y => Dn x ∧ Dn y ∧ col x.l y.l

/-- The words obtained from `u` by runs with indices in `J`, the first of them at least `b`; `R`
gives the runs. The indices used are recorded. -/
private inductive Wd (J : Set ℕ) (R : ℕ → V → V) : ℕ → V → List ℕ → V → Prop
  | fin {b u} : Dn u → Wd J R b u [] u
  | step {b u I w} (i : ℕ) : i ∈ J → b ≤ i → ¬ Dn u → Wd J R (i + 1) (R i u) I w →
      Wd J R b u (i :: I) w

/-- `R` performs runs for the moving player, with bounds `g`. -/
private def Rn (nx g : ℕ → ℕ) (R : ℕ → V → V) : Prop :=
  ∀ i u, LeV (g i) u → Id u → ∃ c ≤ g (i + 1), Go nx i (g i) u c (R i u)

private theorem Dn.sb {u v : V} (h : Dn u) (hs : Sb v u) : v = u := by
  obtain ⟨l, cs, as⟩ := v
  obtain ⟨l', cs', as'⟩ := u
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨rfl, h6, h7⟩ := hs
  simp only at h4 h5 h6 h7
  subst h4 h5
  simp only [List.sublist_nil] at h6 h7
  subst h6 h7
  rfl

section Joint

/-- A run without pauses keeps red winning. -/
private theorem Go.red0 {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx) {f s : Bool} {i : ℕ} {w : V}
    {b : ℕ} {u : V} {c : ℕ} {v : V} (h : Go nx i b u c v) : i < b → LeV b u → LeV b w →
    ¬ K (P f) s ⟨u.l, [], []⟩ w → ¬ K (P f) s ⟨v.l, [], []⟩ w := by
  induction h with
  | @read b u c v hcr _ ih =>
    intro hb hu hw' hK
    have hb' := (hnx b).1
    refine ih (by omega) ⟨hu.1.cons hb', hu.2.1.mono hb'.le, hu.2.2.mono hb'.le⟩
      (hw'.mono hb'.le) ?_
    exact ((hnx b).2 f s ⟨u.l, [], []⟩ w [] 0 ⟨hu.1, leL_nil _, leL_nil _⟩ hw' (leL_nil _)
      (Nat.zero_le _)).read ⟨hcr.1, by simp, fun h => ⟨(hcr.2.2 h).1, by simp⟩⟩ hK
  | @opn b u c v ho _ _ ih =>
    intro hb hu hw' hK
    have h1 := en_ge hnx (i + 1) b
    have h2 := (hnx (en nx (i + 1) b)).1
    refine ih (by omega) (le_opened hnx hb hu.1 (hu.2.1.sub (List.tail_sublist _)))
      (hw'.mono (by omega)) ?_
    exact ((hnx (en nx (i + 1) b)).2 f s ⟨u.l, [], []⟩ w [] 0
      ⟨hu.1.mono h1, leL_nil _, leL_nil _⟩ (hw'.mono h1) (leL_nil _)
      (Nat.zero_le _)).read ⟨ho.1, by simp, fun _ => ⟨ho.2.2.2.1, by simp⟩⟩ hK
  | brk _ => exact fun _ _ _ h => h
  | dn _ => exact fun _ _ _ h => h

/-- After the opponent `w` has finished, the remaining runs lead to a red pair. -/
private theorem joint0 {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    {g : ℕ → ℕ} {R : ℕ → V → V} {col : List ℕ → List ℕ → Prop}
    (hg : Monotone g) (hgi : ∀ i, i < g i) (hR : Rn nx g R)
    (hid : ∀ (i : ℕ) (u : V), LeV (g i) u → Id u → Id (R i u)) (hP0 : P false = P0 col)
    {J : Set ℕ} {s : Bool} {w : V} (hw : Dn w) :
    ∀ {b u I v}, Wd J R b u I v → Id u → LeV (g b) u → LeV (g b) w →
      ¬ K (P false) s ⟨u.l, [], []⟩ w → ¬ cond s (col v.l w.l) (col w.l v.l) := by
  intro b u I v h
  induction h with
  | @fin b u hd =>
    intro _ _ _ hK hc
    apply hK
    rw [hP0]
    have hu : Dn (⟨u.l, [], []⟩ : V) := ⟨hd.1, hd.2.1, hd.2.2.1, rfl, rfl⟩
    cases s
    · exact L.mk (.inl ⟨hw, hu, hc⟩)
    · exact L.mk (.inl ⟨hu, hw, hc⟩)
  | @step b u I v i hi hbi hd _ ih =>
    intro hu hlu hlw hK
    have hlu' := hlu.mono (hg hbi)
    have hlw' := hlw.mono (hg hbi)
    obtain ⟨c, hc, hgo⟩ := hR i u hlu' hu
    have hk := hgo.keep hnx (hgi i) hlu'
    refine ih (hid i u hlu' hu) (hk.2.mono hc) (hlw'.mono (hg (Nat.le_succ i))) ?_
    exact hgo.red0 hnx (hgi i) hlu' hlw' hK

/-- Two words built with disjoint sets of indices are joined in red. -/
private theorem joint {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    {g : ℕ → ℕ} {R : ℕ → V → V} {col : List ℕ → List ℕ → Prop}
    (hg : Monotone g) (hgi : ∀ i, i < g i) (hR : Rn nx g R)
    (hid : ∀ (i : ℕ) (u : V), LeV (g i) u → Id u → Id (R i u)) (hP0 : P false = P0 col)
    (hP1 : P true = P1 (P0 col))
    {J J' : Set ℕ} (hJ : Disjoint J J') (s : Bool) :
    ∀ (n b : ℕ) (u w : V) (I I' : List ℕ) (v v' : V), I.length + I'.length ≤ n →
      Wd J R b u I v → Wd J' R b w I' v' → Id u → Id w → LeV (g b) u → LeV (g b) w →
      ¬ Dn u → ¬ Dn w → Rd (P true) s u w → Rd (P true) (!s) w u →
      ¬ cond s (col v.l v'.l) (col v'.l v.l) := by
  have low : ∀ {J : Set ℕ} {b c u I v}, Wd J R b u I v → (∀ i ∈ I.head?, c ≤ i) →
      Wd J R c u I v := by
    intro J b c u I v h hc
    cases h with
    | fin hd => exact .fin hd
    | step i hi hb hd h => exact .step i hi (hc i (by simp)) hd h
  -- one step of the player who moves next
  have main : ∀ (J J' : Set ℕ) (s : Bool) (n b : ℕ) (u w : V) (i : ℕ) (I I' : List ℕ) (v v' : V),
      (∀ (b : ℕ) (u : V), Wd J R b u I v → Wd J' R b w I' v' → Id u → LeV (g b) u →
        LeV (g b) w → ¬ Dn u → Rd (P true) s u w → Rd (P true) (!s) w u →
        ¬ cond s (col v.l v'.l) (col v'.l v.l)) →
      Wd J R b u (i :: I) v → Wd J' R b w I' v' → (∀ j ∈ I'.head?, i + 1 ≤ j) → Id u → Id w →
      LeV (g b) u → LeV (g b) w → Rd (P true) s u w →
      ¬ cond s (col v.l v'.l) (col v'.l v.l) := by
    intro J J' s n b u w i I I' v v' IH h h' hj hu hw hlu hlw hr
    cases h with
    | step _ hi hbi hd h =>
      have hlu' := hlu.mono (hg hbi)
      have hlw' := hlw.mono (hg hbi)
      obtain ⟨c, hc, hgo⟩ := hR i u hlu' hu
      have hk := (hgo.keep hnx (hgi i) hlu').2.mono hc
      have h2 := hlw'.mono (hg (Nat.le_succ i))
      have h3 := hgo.red hnx (hgi i) hlu' hlw' hr
      by_cases hd' : Dn (R i u)
      · have h4 : ¬ K (P false) (!s) ⟨w.l, [], []⟩ (R i u) := by
          intro h4
          refine h3.1 (R i u) ⟨w.l, [], []⟩ (Sb.rfl' _) ⟨rfl, by simp, by simp⟩ ?_
          rw [hP1]
          rw [hP0] at h4
          exact K.p1 hd' rfl rfl h4
        have h5 : v = R i u := by
          cases h with
          | fin _ => rfl
          | step _ _ _ hn _ => exact absurd hd' hn
        have h6 := joint0 hnx hg hgi hR hid hP0 hd' (low h' hj) hw h2 hk h4
        rw [h5]
        cases s <;> exact h6
      · exact IH (i + 1) (R i u) h (low h' hj) (hid i u hlu' hu) hk h2 hd' h3.1
          (h3.2.resolve_left hd')
  intro n
  induction n generalizing s with
  | zero =>
    intro b u w I I' v v' hn h h' _ _ _ _ hd
    cases h with
    | fin h => exact absurd h hd
    | step _ _ _ _ _ => simp at hn
  | succ n ih =>
    intro b u w I I' v v' hn h h' hu hw hlu hlw hd hd' hr hr'
    cases I with
    | nil => cases h with | fin h => exact absurd h hd
    | cons i I =>
    cases I' with
    | nil => cases h' with | fin h => exact absurd h hd'
    | cons j I' =>
    have hij : i ≠ j := by
      rintro rfl
      cases h with | step _ hi _ _ _ => cases h' with | step _ hi' _ _ _ =>
        exact Set.disjoint_left.1 hJ hi hi'
    simp only [List.length_cons] at hn
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine main J J' s n b u w i I (j :: I') v v' (fun b' u' h1 h2 h3 h4 h5 h6 h7 h8 =>
        ih s b' u' w I (j :: I') v v' (by simp only [List.length_cons]; omega) h1 h2 h3 hw h4 h5
          h6 hd' h7 h8) h h' (by simpa using hlt) hu hw hlu hlw hr
    · have h9 := main J' J (!s) n b w u j I' (i :: I) v' v (fun b' w' h1 h2 h3 h4 h5 h6 h7 h8 => by
        have := ih s b' u w' (i :: I) I' v v' (by simp only [List.length_cons]; omega) h2 h1 hu h3
          h5 h4 hd h6 (by simpa using h8) h7
        cases s <;> exact this) h' h (by simpa using hlt) hw hu hlw hlu hr'
      cases s <;> exact h9

end Joint

/-! ### The first run and the bounds -/

/-- The position after the header has been read, with `n` potential blocks. -/
private def S0 (nx : ℕ → ℕ) (n b : ℕ) : V :=
  ⟨[nx (en nx n b)], (ch nx n b).map (nx (en nx n b) - ·), []⟩

private theorem S0.le {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx) {n b : ℕ} (hn : n ≤ b) :
    LeV (nx (en nx n b)) (S0 nx n b) := by
  have h1 := en_ge hnx n b
  have h2 := (hnx (en nx n b)).1
  have h3 : LeL (en nx n b) [] := leL_nil _
  have h4 : LeL (nx (en nx n b)) ((ch nx n b).map (nx (en nx n b) - ·)) := by
    constructor
    · rw [List.length_map, ch_length]
      omega
    · intro a ha
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
      exact Nat.sub_le _ _
  exact And.intro (h3.cons h2) (And.intro h4 (leL_nil _))

private theorem ch_spec {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx) (k b : ℕ) :
    (ch nx k b).Pairwise (· < ·) ∧ ∀ a ∈ ch nx k b, 0 < a ∧ a < nx (en nx k b) := by
  refine ⟨ch_sorted hnx _ _, fun a ha => ?_⟩
  have h1 := ch_mem hnx ha
  have h2 := (hnx (en nx k b)).1
  omega

private theorem S0.ok {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx) (n b : ℕ) :
    Ok (S0 nx n b) := by
  refine ⟨by simp [S0], .nil, by simp [S0], ?_, ?_⟩
  · refine List.pairwise_map.2 ((ch_spec hnx n b).1.imp_of_mem fun {x y} hx hy hxy => ?_)
    have := ((ch_spec hnx n b).2 y hy).2
    omega
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    have := (ch_spec hnx n b).2 q hq
    change _ ∧ _ ≤ nn [_]
    rw [nn_one]
    omega

/-- Red survives the first move of a player. -/
private theorem S0.red {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx) {f s : Bool} {n b : ℕ} {w : V}
    (hn : n ≤ b) (hw : LeV b w) (h : Rd (P f) s V0 w) : Rd (P f) s (S0 nx n b) w := by
  rintro ⟨l, cs, as⟩ w' ⟨rfl, h2, h3⟩ hw'
  obtain rfl : as = [] := by simpa [S0] using h3
  obtain ⟨q, hq, rfl⟩ := List.sublist_map_iff.1 h2
  have h0 : LeV b V0 := ⟨leL_nil _, leL_nil _, leL_nil _⟩
  have h7 := ch_generic hnx (f := f) (s := s) (u := V0) (w := w')
    (Φ := fun q p => K (P f) s ⟨[p], q.map (p - ·), []⟩ w')
    (Or.inr rfl) n b [] q h0 (hw'.le hw) (leL_nil _) hq
    (by have := hq.length_le; rw [ch_length] at this; omega)
  exact h7 fun h' => h V0 w' (Sb.rfl' _) hw' (K.mk (Or.inr (Or.inr (Or.inr ⟨rfl, _, h'⟩))))

private theorem Go.not_dn {nx : ℕ → ℕ} {i b c : ℕ} {u v : V} (h : Go nx i b u c v) :
    u.cs ≠ [] ∨ u.as ≠ [] → ¬ Dn v := by
  induction h with
  | read _ _ ih => exact ih
  | opn _ _ _ ih => exact fun _ => ih (.inr (by simp [ch]))
  | brk hb => exact fun _ h => hb.2.1.ne' h.2.2.1
  | dn hd => exact fun h => (h.elim (fun h => h hd.2.2.2.1) fun h => h hd.2.2.2.2).elim

private theorem finite_bound {D : Type*} {F : Set D} (hF : F.Finite) {A : D → ℕ → Prop}
    (h : ∀ d ∈ F, ∃ c, A d c) : ∃ C, ∀ d ∈ F, ∃ c ≤ C, A d c := by
  classical
  choose! f hf using h
  exact ⟨hF.toFinset.sup f, fun d hd => ⟨f d, Finset.le_sup (f := f) (hF.mem_toFinset.2 hd),
    hf d hd⟩⟩

/-- Strictly monotone bounds `g` so each eligible start at index `i` (at bound `g i` or from
`S0 nx n (g i)` for `n ≤ i`) admits a `Go` run ending at `c ≤ g (i + 1)`. -/
private theorem exists_bounds {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, i < g i) ∧
      (∀ i u, LeV (g i) u → Id u → ∃ v, ∃ c ≤ g (i + 1), Go nx i (g i) u c v) ∧
      ∀ i n, n ≤ i → ∃ v, ∃ c ≤ g (i + 1),
        Go nx i (nx (en nx n (g i))) (S0 nx n (g i)) c v := by
  have step : ∀ i B : ℕ, ∃ C, B < C ∧
      (∀ u, LeV B u → Id u → ∃ v, ∃ c ≤ C, Go nx i B u c v) ∧
      ∀ n, n ≤ i → ∃ v, ∃ c ≤ C, Go nx i (nx (en nx n B)) (S0 nx n B) c v := by
    intro i B
    obtain ⟨C1, h1⟩ := finite_bound
      ((leV_finite B).subset (Set.inter_subset_left (t := {u | Id u})))
      (A := fun u c => ∃ v, Go nx i B u c v) fun u hu => by
        obtain ⟨c, v, h⟩ := Go.exists (fun b => ch_spec hnx (i + 1) b) _ _ B u rfl rfl hu.2.1
        exact ⟨c, v, h⟩
    obtain ⟨C2, h2⟩ := finite_bound (Set.finite_Iic i)
      (A := fun n c => ∃ v, Go nx i (nx (en nx n B)) (S0 nx n B) c v) fun n _ => by
        obtain ⟨c, v, h⟩ := Go.exists (fun b => ch_spec hnx (i + 1) b) _ _
          (nx (en nx n B)) (S0 nx n B) rfl rfl (S0.ok hnx n B)
        exact ⟨c, v, h⟩
    refine ⟨B + 1 + C1 + C2, by omega, fun u hu hi => ?_, fun n hn => ?_⟩
    · obtain ⟨c, hc, v, h⟩ := h1 u ⟨hu, hi⟩
      exact ⟨v, c, by omega, h⟩
    · obtain ⟨c, hc, v, h⟩ := h2 n hn
      exact ⟨v, c, by omega, h⟩
  choose C hC1 hC2 hC3 using step
  let g : ℕ → ℕ := Nat.rec 1 fun i B => C i B
  have hg : StrictMono g := strictMono_nat_of_lt_succ fun i => hC1 i (g i)
  refine ⟨g, hg, fun i => ?_, fun i => hC2 i (g i), fun i => hC3 i (g i)⟩
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => exact lt_of_le_of_lt ih (hg (Nat.lt_succ_self i))

/-- Red pairs when the second player starts at index `j`, after the first run of the first. -/
private theorem pre {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    {g : ℕ → ℕ} {R : ℕ → V → V} {col : List ℕ → List ℕ → Prop}
    (hg : Monotone g) (hgi : ∀ i, i < g i) (hR : Rn nx g R)
    (hid : ∀ (i : ℕ) (u : V), LeV (g i) u → Id u → Id (R i u)) (hP0 : P false = P0 col)
    (hP1 : P true = P1 (P0 col)) {J J' : Set ℕ} (hJ : Disjoint J J') (s : Bool) {j m c : ℕ}
    {T v' : V} {I' : List ℕ} (hj : j ∈ J') (hm : m ≤ j)
    (hT : Go nx j (nx (en nx m (g j))) (S0 nx m (g j)) c T) (hc : c ≤ g (j + 1))
    (hTi : Id T) (hTd : ¬ Dn T) (hW : Wd J' R (j + 1) T I' v') {b : ℕ} {u v : V} {I : List ℕ}
    (h : Wd J R b u I v) : b ≤ j → Id u → LeV (g b) u → ¬ Dn u → Rd (P true) s u V0 →
    Rd (P true) (!s) V0 u → ¬ cond s (col v.l v'.l) (col v'.l v.l) := by
  have h0 : ∀ b, LeV b V0 := fun b => ⟨leL_nil _, leL_nil _, leL_nil _⟩
  have hb0 : g j ≤ nx (en nx m (g j)) := (en_ge hnx m (g j)).trans (hnx _).1.le
  have hjb : j < nx (en nx m (g j)) := (hgi j).trans_le hb0
  have hS := S0.le hnx (n := m) (b := g j) (hm.trans (hgi j).le)
  have hTl := (hT.keep hnx hjb hS).2.mono hc
  induction h with
  | fin hd => exact fun _ _ _ h => absurd hd h
  | @step b u I v i hi hbi hd h ih =>
    intro hbj hu hlu _ hr hr'
    have hij : i ≠ j := fun h => Set.disjoint_left.1 hJ hi (h ▸ hj)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hlu' := hlu.mono (hg hbi)
      obtain ⟨c', hc', hgo⟩ := hR i u hlu' hu
      have hk := (hgo.keep hnx (hgi i) hlu').2.mono hc'
      have h3 := hgo.red hnx (hgi i) hlu' (h0 _) hr
      by_cases hd' : Dn (R i u)
      · have h5 : v = R i u := by
          cases h with
          | fin _ => rfl
          | step _ _ _ hn _ => exact absurd hd' hn
        have hkj := hk.mono (hg (show i + 1 ≤ j by omega))
        have h4 : Rd (P false) (!s) V0 (R i u) := by
          intro V0' w' h1 h2 h4
          obtain rfl := hd'.sb h2
          obtain ⟨l, cs, as⟩ := V0'
          obtain ⟨rfl, h6, h7⟩ := h1
          obtain rfl : cs = [] := by simpa [V0] using h6
          obtain rfl : as = [] := by simpa [V0] using h7
          refine h3.1 _ V0 (Sb.rfl' _) (Sb.rfl' _) ?_
          rw [hP1]
          rw [hP0] at h4
          exact K.p1 hd' rfl rfl h4
        have h8 := S0.red hnx (hm.trans (hgi j).le) hkj h4 ⟨(S0 nx m (g j)).l, [], []⟩ _
          ⟨rfl, by simp, by simp⟩ (Sb.rfl' _)
        have h9 := hT.red0 hnx hjb hS (hkj.mono hb0) h8
        have h10 := joint0 hnx hg hgi hR hid hP0 hd' hW hTi hTl
          (hkj.mono (hg (Nat.le_succ j))) h9
        rw [h5]
        cases s <;> exact h10
      · exact ih (by omega) (hid i u hlu' hu) hk hd' h3.1 (h3.2.resolve_left hd')
    · have hluj := hlu.mono (hg hbj)
      have h1 := S0.red hnx (hm.trans (hgi j).le) hluj hr'
      have h2 := hT.red hnx hjb hS (hluj.mono hb0) h1
      have h3 := h2.2.resolve_left hTd
      rw [Bool.not_not] at h3
      exact joint hnx hg hgi hR hid hP0 hP1 hJ s _ (j + 1) u T _ I' v v' le_rfl
        (.step i hi hlt hd h) hW hu hTi (hluj.mono (hg (Nat.le_succ j))) hTl hd hTd h3 h2.1

/-! ### Words as ordinals -/

/-- The rank of a prefix of a word. -/
private noncomputable def rk (t : List ℕ) : Ordinal.{u} :=
  if t = [] then ω ^ (2 : ℕ) else ω * nn t + rr t

/-- The ordinal of a word, given in reversed form. -/
private noncomputable def vl : List ℕ → Ordinal.{u}
  | [] => 0
  | h :: t => vl t + ω ^ rk.{u} (h :: t) * h

/-- `w` extends the prefix `t` by reading numbers. -/
private inductive Ex : List ℕ → List ℕ → Prop
  | refl (t) : Ex t t
  | read {t w} (h : ℕ) : (t = [] ∨ 0 < rr t ∨ 0 < nn t) → Ex (h :: t) w → Ex t w

private theorem rk_lt {t : List ℕ} (h : ℕ) (ht : t = [] ∨ 0 < rr t ∨ 0 < nn t) :
    rk.{u} (h :: t) < rk.{u} t := by
  have hω : ∀ a b c : ℕ, a < b → (ω * a + c : Ordinal.{u}) < ω * b := by
    intro a b c hab
    calc (ω * a + c : Ordinal.{u}) < ω * a + ω := by gcongr; exact natCast_lt_omega0 c
      _ = ω * ((a + 1 : ℕ) : Ordinal.{u}) := by rw [Nat.cast_succ, mul_add_one]
      _ ≤ ω * b := by gcongr; exact_mod_cast hab
  rw [rk, rk, ite_eq_right (List.cons_ne_nil _ _)]
  by_cases h0 : t = []
  · subst h0
    rw [ite_eq_left rfl, nn_one, rr_one, Nat.cast_zero, add_zero, pow_two]
    gcongr
    exacts [omega0_pos, natCast_lt_omega0 h]
  · rw [ite_eq_right h0]
    have ht := ht.resolve_left h0
    by_cases h1 : rr t = 0
    · rw [nn_cons0 _ h0 h1, rr_cons0 _ h0 h1, h1, Nat.cast_zero, add_zero]
      exact hω _ _ _ (by omega)
    · rw [nn_cons1 _ h0 h1, rr_cons1 _ h0 h1]
      gcongr
      exact_mod_cast (by omega : rr t - 1 < rr t)

private theorem rk_le {t : List ℕ} {h h' : ℕ} (hh : h ≤ h') :
    rk.{u} (h :: t) ≤ rk.{u} (h' :: t) := by
  rw [rk, rk, ite_eq_right (List.cons_ne_nil _ _), ite_eq_right (List.cons_ne_nil _ _)]
  by_cases h0 : t = []
  · subst h0
    rw [nn_one, nn_one, rr_one, rr_one]
    gcongr
  · by_cases h1 : rr t = 0
    · rw [nn_cons0 _ h0 h1, nn_cons0 _ h0 h1, rr_cons0 _ h0 h1, rr_cons0 _ h0 h1]
      gcongr
    · rw [nn_cons1 _ h0 h1, nn_cons1 _ h0 h1, rr_cons1 _ h0 h1, rr_cons1 _ h0 h1]

private theorem vl_step (t : List ℕ) (h : ℕ) :
    vl.{u} (h :: t) + ω ^ rk.{u} (h :: t) =
      vl.{u} t + ω ^ rk.{u} (h :: t) * ((h + 1 : ℕ) : Ordinal.{u}) := by
  rw [Nat.cast_succ, mul_add_one, ← add_assoc]
  rfl

private theorem Ex.vl {t w : List ℕ} (h : Ex t w) :
    vl.{u} t ≤ vl.{u} w ∧ vl.{u} w < vl.{u} t + ω ^ rk.{u} t := by
  induction h with
  | refl t => exact ⟨le_rfl, lt_add_of_pos_right _ (opow_pos _ omega0_pos)⟩
  | @read t w h ht _ ih =>
    refine ⟨(le_add_right le_rfl).trans ih.1, ih.2.trans ?_⟩
    rw [vl_step]
    have h1 : ω ^ rk.{u} (h :: t) * ((h + 1 : ℕ) : Ordinal.{u}) < ω ^ rk.{u} t := by
      calc ω ^ rk.{u} (h :: t) * ((h + 1 : ℕ) : Ordinal.{u})
          < ω ^ rk.{u} (h :: t) * ω :=
            mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos _ omega0_pos)
        _ = ω ^ (rk.{u} (h :: t) + 1) := (opow_add_one _ _).symm
        _ ≤ ω ^ rk.{u} t :=
            opow_le_opow_right omega0_pos (Order.add_one_le_iff.2 (rk_lt h ht))
    exact add_lt_add_right h1 _

private theorem vl_lt {t w w' : List ℕ} {h h' : ℕ} (hh : h < h')
    (h1 : Ex (h :: t) w) (h2 : Ex (h' :: t) w') : vl.{u} w < vl.{u} w' := by
  refine h1.vl.2.trans_le (le_trans ?_ h2.vl.1)
  rw [vl_step]
  change _ ≤ vl.{u} t + ω ^ rk.{u} (h' :: t) * h'
  gcongr
  · exact omega0_pos
  · exact rk_le hh.le
  · exact_mod_cast hh

private theorem Ex.trans {t w v : List ℕ} (h : Ex t w) (h' : Ex w v) : Ex t v := by
  induction h with
  | refl => exact h'
  | read h ht _ ih => exact .read h ht (ih h')

private theorem CR.val {u : V} (h : CR u) : u.l = [] ∨ 0 < rr u.l ∨ 0 < nn u.l := by
  by_cases h0 : rr u.l = 0
  · exact .inr (.inr (h.2.2 h0).1)
  · exact .inr (.inl (Nat.pos_of_ne_zero h0))

private theorem Go.ex {nx : ℕ → ℕ} {i b c : ℕ} {u v : V} (h : Go nx i b u c v) : Ex u.l v.l := by
  induction h with
  | read hc _ ih => exact .read _ hc.val ih
  | opn ho _ _ ih => exact .read _ (.inr (.inr ho.2.2.2.1)) ih
  | brk _ => exact .refl _
  | dn _ => exact .refl _

/-- A run that starts between two moves reads at least one number. -/
private theorem Go.first {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx) {i b c : ℕ} {u v : V}
    (h : Go nx i b u c v) (hi : i < b) (hu : LeV b u) (h1 : Id u) (h2 : ¬ Dn u) :
    ∃ h, b < h ∧ h ≤ c ∧ Ex (h :: u.l) v.l := by
  cases h with
  | read hc h =>
    have hb := (hnx b).1
    exact ⟨_, hb, (h.keep hnx (by omega) ⟨hu.1.cons hb, hu.2.1.mono hb.le, hu.2.2.mono hb.le⟩).1,
      h.ex⟩
  | opn ho _ h =>
    have h3 := en_ge hnx (i + 1) b
    have h4 := (hnx (en nx (i + 1) b)).1
    exact ⟨_, by omega, (h.keep hnx (by omega)
      (le_opened hnx hi hu.1 (hu.2.1.sub (List.tail_sublist _)))).1, h.ex⟩
  | brk hb =>
    obtain ⟨-, -, a, ha⟩ := hb
    exact absurd (h1.2 (rr u.l) (by simp [ha])) (lt_irrefl _)
  | dn hd => exact absurd hd h2

/-- How a run changes the numbers of potential blocks and pauses. -/
private theorem Go.len {nx : ℕ → ℕ} {i b c : ℕ} {u v : V} (h : Go nx i b u c v) :
    (u.as ≠ [] → v.cs = u.cs ∧ v.as = u.as.tail) ∧
    (u.as = [] → u.cs ≠ [] → v.cs = u.cs.tail ∧ v.as.length = i) ∧
    (u.as = [] → u.cs = [] → Dn v) := by
  induction h with
  | read _ _ ih => exact ih
  | opn ho _ _ ih =>
    obtain ⟨-, has, -, -, c, hc⟩ := ho
    refine ⟨fun h => absurd has h, fun _ _ => ?_, fun _ h => absurd h (by simp [hc])⟩
    have := ih.1 (by simp [ch])
    refine ⟨this.1, ?_⟩
    rw [this.2]
    simp [ch_length]
  | brk hb =>
    obtain ⟨-, -, a, ha⟩ := hb
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by simp [ha]), fun h => absurd h (by simp [ha])⟩
  | dn hd => exact ⟨fun h => absurd hd.2.2.2.2 h, fun _ h => absurd hd.2.2.2.1 h, fun _ _ => hd⟩

/-- The ordinals of the words obtained from `u`. -/
private def Wo (J : Set ℕ) (R : ℕ → V → V) (b : ℕ) (u : V) : Set Ordinal.{u} :=
  {o | ∃ I v, Wd J R b u I v ∧ vl v.l = o}

private theorem Wd.ex {nx g : ℕ → ℕ} {R : ℕ → V → V} {P : Bool → St} (hnx : Nx P nx)
    (hg : Monotone g) (hgi : ∀ i, i < g i) (hR : Rn nx g R)
    (hid : ∀ (i : ℕ) (u : V), LeV (g i) u → Id u → Id (R i u)) {J : Set ℕ} {b : ℕ} {u v : V}
    {I : List ℕ} (h : Wd J R b u I v) : Id u → LeV (g b) u → Ex u.l v.l := by
  induction h with
  | fin _ => exact fun _ _ => .refl _
  | @step b u I v i _ hbi _ _ ih =>
    intro hu hlu
    have hlu' := hlu.mono (hg hbi)
    obtain ⟨c, hc, hgo⟩ := hR i u hlu' hu
    exact hgo.ex.trans (ih (hid i u hlu' hu) ((hgo.keep hnx (hgi i) hlu').2.mono hc))

private theorem wo_big {P : Bool → St} {nx : ℕ → ℕ} (hnx : Nx P nx)
    {g : ℕ → ℕ} {R : ℕ → V → V}
    (hg : Monotone g) (hgi : ∀ i, i < g i) (hR : Rn nx g R)
    (hid : ∀ (i : ℕ) (u : V), LeV (g i) u → Id u → Id (R i u)) {J : Set ℕ}
    (hJ : ∀ b, ∃ i ∈ J, b ≤ i) : ∀ (n m b : ℕ) (u : V), u.cs.length = n → u.as.length = m →
      Id u → LeV (g b) u → Bm (Big n) m (Wo.{u} J R b u) := by
  -- an increasing sequence of families
  have seq : ∀ (B : ℕ → Set Ordinal.{u} → Prop) (b : ℕ) (u : V), Id u → LeV (g b) u → ¬ Dn u →
      (∀ k i, i ∈ J → b ≤ i → k ≤ i → LeV (g (i + 1)) (R i u) → Id (R i u) →
        B k (Wo.{u} J R (i + 1) (R i u))) → BigS B (Wo.{u} J R b u) := by
    intro B b u hu hlu hd H
    choose e he hbe using hJ
    let k : ℕ → ℕ := Nat.rec (e b) fun n p => e (p + 1 + n + b)
    have hk : StrictMono k := strictMono_nat_of_lt_succ fun n => by
      have := hbe (k n + 1 + n + b)
      change k n < e (k n + 1 + n + b)
      omega
    have hkJ : ∀ n, k n ∈ J := fun n => by cases n <;> exact he _
    have hkb : ∀ n, b ≤ k n := fun n => (hbe b).trans (hk.monotone (Nat.zero_le n))
    have info : ∀ n, LeV (g (k n + 1)) (R (k n) u) ∧ Id (R (k n) u) ∧
        ∃ h, g (k n) < h ∧ h ≤ g (k n + 1) ∧ Ex (h :: u.l) (R (k n) u).l := by
      intro n
      have hlu' := hlu.mono (hg (hkb n))
      obtain ⟨c, hc, hgo⟩ := hR (k n) u hlu' hu
      obtain ⟨h, h1, h2, h3⟩ := hgo.first hnx (hgi _) hlu' hu hd
      exact ⟨(hgo.keep hnx (hgi _) hlu').2.mono hc, hid _ u hlu' hu, h, h1, h2.trans hc, h3⟩
    refine ⟨fun n => Wo.{u} J R (k n + 1) (R (k n) u), fun n => ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨I, v, h, rfl⟩
      exact ⟨_, v, .step (k n) (hkJ n) (hkb n) hd h, rfl⟩
    · exact H n (k n) (hkJ n) (hkb n) hk.le_apply (info n).1 (info n).2.1
    · rintro n n' hn _ ⟨I, v, h, rfl⟩ _ ⟨I', v', h', rfl⟩
      obtain ⟨h1, h2, a, h3, h4, h5⟩ := info n
      obtain ⟨h1', h2', a', h3', h4', h5'⟩ := info n'
      have := hg (show k n + 1 ≤ k n' from hk hn)
      exact vl_lt (by omega) (h5.trans (h.ex hnx hg hgi hR hid h2 h1))
        (h5'.trans (h'.ex hnx hg hgi hR hid h2' h1'))
  intro n
  induction n with
  | zero =>
    intro m
    induction m with
    | zero =>
      intro b u hn hm hu hlu
      have hcs := List.length_eq_zero_iff.1 hn
      have has := List.length_eq_zero_iff.1 hm
      by_cases hd : Dn u
      · exact ⟨_, _, u, .fin hd, rfl⟩
      · obtain ⟨i, hi, hbi⟩ := hJ b
        obtain ⟨c, hc, hgo⟩ := hR i u (hlu.mono (hg hbi)) hu
        exact ⟨_, _, _, .step i hi hbi hd (.fin (hgo.len.2.2 has hcs)), rfl⟩
    | succ m ihm =>
      intro b u hn hm hu hlu
      have has : u.as ≠ [] := fun h => by simp [h] at hm
      refine seq _ b u hu hlu (fun h => has h.2.2.2.2) fun k i hi hbi _ h1 h2 => ?_
      obtain ⟨c, hc, hgo⟩ := hR i u (hlu.mono (hg hbi)) hu
      have h3 := hgo.len.1 has
      exact ihm _ _ (by rw [h3.1, hn]) (by rw [h3.2, List.length_tail, hm]; rfl) h2 h1
  | succ n ihn =>
    intro m
    induction m with
    | zero =>
      intro b u hn hm hu hlu
      have hcs : u.cs ≠ [] := fun h => by simp [h] at hn
      have has := List.length_eq_zero_iff.1 hm
      refine seq _ b u hu hlu (fun h => hcs h.2.2.2.1) fun k i hi hbi hki h1 h2 => ?_
      obtain ⟨c, hc, hgo⟩ := hR i u (hlu.mono (hg hbi)) hu
      have h3 := hgo.len.2.1 has hcs
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
      exact Bm.dec (big_up n) (ihn (k + d) _ _ (by rw [h3.1, List.length_tail, hn]; rfl) h3.2 h2 h1)
    | succ m ihm =>
      intro b u hn hm hu hlu
      have has : u.as ≠ [] := fun h => by simp [h] at hm
      refine seq _ b u hu hlu (fun h => has h.2.2.2.2) fun k i hi hbi _ h1 h2 => ?_
      obtain ⟨c, hc, hgo⟩ := hR i u (hlu.mono (hg hbi)) hu
      have h3 := hgo.len.1 has
      exact ihm _ _ (by rw [h3.1, hn]) (by rw [h3.2, List.length_tail, hm]; rfl) h2 h1

/-- If the architect cannot force a blue pair, there are large sets of words of every rank with
red pairs between any two of them. -/
private theorem red_sets {col : List ℕ → List ℕ → Prop} (hsym : ∀ x y, col x y → col y x)
    (hroot : ¬ L (P1 (P0 col)) true V0 V0) : ∃ X : ℕ → Set (List ℕ),
      (∀ n, Big n (vl.{u} '' X n)) ∧ (∀ n, ∀ w ∈ X n, Ex [] w) ∧
      ∀ n m, n ≠ m → ∀ w ∈ X n, ∀ w' ∈ X m, ¬ col w w' := by
  classical
  let P : Bool → St := fun f => cond f (P1 (P0 col)) (P0 col)
  obtain ⟨nx, hnx'⟩ := exists_nx P
  have hnx : Nx P nx := hnx'
  obtain ⟨g, hgs, hgi, hrun, hstart⟩ := exists_bounds hnx
  have hg := hgs.monotone
  let R : ℕ → V → V := fun i u => if h : LeV (g i) u ∧ Id u then (hrun i u h.1 h.2).choose else u
  have hR : Rn nx g R := by
    intro i u h1 h2
    have h3 : R i u = (hrun i u h1 h2).choose := dite_eq_left ⟨h1, h2⟩
    rw [h3]
    exact (hrun i u h1 h2).choose_spec
  have hok : ∀ i b, i < b → ∀ u c v, Go nx i b u c v → Ok u → Id v := fun i b hb u c v h hu =>
    (h.ok hb (fun b => ch_spec hnx (i + 1) b)
      (fun b => ⟨(hnx b).1, en_ge hnx (i + 1) b⟩) hu).1
  have hid : ∀ (i : ℕ) (u : V), LeV (g i) u → Id u → Id (R i u) := by
    intro i u h1 h2
    obtain ⟨c, -, h⟩ := hR i u h1 h2
    exact hok i _ (hgi i) u c _ h h2.1
  let J : ℕ → Set ℕ := fun n => {i | i.unpair.1 = n}
  have hJ : ∀ n b, ∃ i ∈ J n, b ≤ i := fun n b =>
    ⟨Nat.pair n b, by simp [J], Nat.right_le_pair n b⟩
  have hdis : ∀ n m, n ≠ m → Disjoint (J n) (J m) := fun n m h =>
    Set.disjoint_left.2 fun i h1 h2 => h (h1.symm.trans h2)
  let e : ℕ → ℕ := fun n => Nat.pair n (n + 1)
  have he : ∀ n, n + 1 ≤ e n := fun n => Nat.right_le_pair _ _
  have heJ : ∀ n, e n ∈ J n := fun n => by simp [J, e]
  choose T c hc hT using fun n => hstart (e n) (n + 1) (he n)
  have hb : ∀ n, g (e n) ≤ nx (en nx (n + 1) (g (e n))) := fun n =>
    (en_ge hnx _ _).trans (hnx _).1.le
  have hS := fun n => S0.le hnx (n := n + 1) (b := g (e n)) ((he n).trans (hgi _).le)
  have hTi : ∀ n, Id (T n) := fun n =>
    hok _ _ ((hgi _).trans_le (hb n)) _ _ _ (hT n) (S0.ok hnx _ _)
  have hTl : ∀ n, LeV (g (e n + 1)) (T n) := fun n =>
    ((hT n).keep hnx ((hgi _).trans_le (hb n)) (hS n)).2.mono (hc n)
  have hcs : ∀ n, (S0 nx (n + 1) (g (e n))).cs ≠ [] := fun n => by simp [S0, ch]
  have hTd : ∀ n, ¬ Dn (T n) := fun n => (hT n).not_dn (.inl (hcs n))
  refine ⟨fun n => {w | ∃ I v, Wd (J n) R (e n + 1) (T n) I v ∧ v.l = w}, ?_, ?_, ?_⟩
  · intro n
    have h1 := (hT n).len.2.1 rfl (hcs n)
    have h2 := wo_big.{u} hnx hg hgi hR hid (hJ n) n (0 + e n) (e n + 1) (T n)
      (by rw [h1.1]; simp [S0, ch_length]) (by rw [h1.2, Nat.zero_add]) (hTi n) (hTl n)
    refine big_up n _ _ ?_ (Bm.dec (big_up n) h2)
    rintro _ ⟨I, v, h, rfl⟩
    exact ⟨v.l, ⟨I, v, h, rfl⟩, rfl⟩
  · rintro n _ ⟨I, v, h, rfl⟩
    exact .read _ (.inl rfl) ((hT n).ex.trans (h.ex hnx hg hgi hR hid (hTi n) (hTl n)))
  · have main : ∀ n m, n ≠ m → e n < e m → ∀ I v I' v', Wd (J n) R (e n + 1) (T n) I v →
        Wd (J m) R (e m + 1) (T m) I' v' → ¬ col v.l v'.l := by
      intro n m hnm hlt I v I' v' h h'
      have h0 : LeV (g (e n)) V0 := ⟨leL_nil _, leL_nil _, leL_nil _⟩
      have h1 : Rd (P true) true V0 V0 := by
        rintro ⟨l, cs, as⟩ ⟨l', cs', as'⟩ ⟨rfl, h2, h3⟩ ⟨rfl, h4, h5⟩
        obtain rfl : cs = [] := by simpa [V0] using h2
        obtain rfl : as = [] := by simpa [V0] using h3
        obtain rfl : cs' = [] := by simpa [V0] using h4
        obtain rfl : as' = [] := by simpa [V0] using h5
        exact hroot
      have h2 := S0.red hnx ((he n).trans (hgi _).le) h0 h1
      have h3 := (hT n).red hnx ((hgi _).trans_le (hb n)) (hS n) (h0.mono (hb n)) h2
      exact pre hnx hg hgi hR hid rfl rfl (hdis n m hnm) true (heJ m) (he m) (hT m) (hc m)
        (hTi m) (hTd m) h' h hlt (hTi n) (hTl n) (hTd n) h3.1 (h3.2.resolve_left (hTd n))
    rintro n m hnm _ ⟨I, v, h, rfl⟩ _ ⟨I', v', h', rfl⟩ hcol
    have hne : e n ≠ e m := fun h => hnm ((heJ n).symm.trans (h ▸ heJ m))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact main n m hnm hlt I v I' v' h h' hcol
    · exact main m n hnm.symm hlt I' v' I v h' h (hsym _ _ hcol)

/-! ### Merging the generic numbers of two games -/

private theorem le_sum {q : List ℕ} {b : ℕ} (h : b ∈ q) : b ≤ q.sum := by
  induction q with
  | nil => simp at h
  | cons a q ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

private theorem Al.all {ι : Type} {p : ι → ℕ → Prop} (I : List ι) (h : ∀ i ∈ I, Al (p i)) :
    Al fun n => ∀ i ∈ I, p i n := by
  induction I with
  | nil => exact al_true fun _ i hi => by simp at hi
  | cons a I ih =>
    refine ((h a (by simp)).and (ih fun i hi => h i (by simp [hi]))).mono fun n hn i hi => ?_
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hn.1
    · exact hn.2 i hi

private theorem al_gts (q : List ℕ) : Al fun p => ∀ t ∈ q, t < p :=
  Al.all (p := fun t p => t < p) q fun t _ => al_gt t

private theorem EvL.and_all {k : ℕ} {φ : List ℕ → Prop} {χ : ℕ → Prop} (h : EvL k φ)
    (h' : Al χ) : EvL k fun q => φ q ∧ ∀ t ∈ q, χ t := by
  induction k generalizing φ with
  | zero => exact ⟨h, by simp⟩
  | succ k ih =>
    refine Al.mono (Al.and h h') fun a ha => (ih ha.1).mono fun q _ hq => ⟨hq.1, ?_⟩
    simpa using ⟨ha.2, hq.2⟩

private theorem EvL.last {k : ℕ} {φ : List ℕ → Prop} (h : EvL (k + 1) φ) :
    EvL k fun q => Al fun e => φ (q ++ [e]) := by
  induction k generalizing φ with
  | zero => exact h
  | succ k ih => exact Al.mono h fun a ha => ih ha

private theorem EvL.pick {k : ℕ} {φ : List ℕ → Prop} (h : EvL k φ) (B : List ℕ) :
    ∃ q : List ℕ, q.length = k ∧ (∀ b ∈ B, ∀ x ∈ q, b < x) ∧ q.Pairwise (· < ·) ∧ φ q := by
  obtain ⟨α, h1, h2, h3, h4⟩ := EvL.take (b := 0) h B.sum
  exact ⟨α, h1, fun b hb x hx => (le_sum hb).trans_lt (h2 x hx), h3,
    by simpa [EvL] using h4⟩

/-- Generic numbers `q`, then a generic `p`, such that `Φ` holds for `p` and the numbers
`p - t`, for `t` in `q`. -/
private def Op (k : ℕ) (Φ : ℕ → List ℕ → Prop) : Prop :=
  EvL k fun q => Al fun p => Φ p (q.map (p - ·))

private theorem Op.with {k : ℕ} {Φ : ℕ → List ℕ → Prop} {ψ : ℕ → Prop} (h : Op k Φ)
    (h' : Al ψ) : ∃ p A, A.length = k ∧ Φ p A ∧ ψ p := by
  obtain ⟨q, h1, -, -, h2⟩ := EvL.pick h []
  obtain ⟨p, h3, h4⟩ := (h2.and h').ex
  exact ⟨p, _, by simp [h1], h3, h4⟩

private theorem Op.after {k k' : ℕ} {Φ Ψ : ℕ → List ℕ → Prop} (h : Op k Φ) (h' : Op k' Ψ) :
    ∃ p A B, A.length = k ∧ B.length = k' ∧ Φ p A ∧ Ψ p B ∧ ∀ a ∈ A, ∀ b ∈ B, b < a := by
  obtain ⟨q, h1, -, -, h2⟩ := EvL.pick h []
  obtain ⟨r, h3, h4, -, h5⟩ := EvL.pick h' q
  obtain ⟨p, h6, h7, h8⟩ := (h2.and (h5.and (al_gts r))).ex
  refine ⟨p, _, _, by simp [h1], by simp [h3], h6, h7, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
  have := h4 t ht t' ht'
  have := h8 t' ht'
  omega

private theorem Op.lastfst {k k' : ℕ} {Φ Ψ : ℕ → List ℕ → Prop} (h : Op (k + 1) Φ)
    (h' : Op (k' + 1) Ψ) :
    ∃ p A e B, A.length = k ∧ B.length = k' ∧ Φ p (A ++ [e]) ∧ Ψ p (e :: B) ∧
      (∀ a ∈ A, e < a) ∧ ∀ b ∈ B, b < e := by
  obtain ⟨q, h1, -, -, h2⟩ := EvL.pick (EvL.last h) []
  obtain ⟨e, h3, h4, h5⟩ := (h2.and (Al.and h' (al_gts q))).ex
  obtain ⟨r, h6, h7, -, h8⟩ := EvL.pick h4 [e]
  obtain ⟨p, h9, h10, h11, h12⟩ := (h3.and (h8.and ((al_gts r).and (al_gt e)))).ex
  refine ⟨p, q.map (p - ·), p - e, r.map (p - ·), by simp [h1], by simp [h6], by simpa using h9,
    by simpa using h10, ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨t, ht, rfl⟩
    have := h5 t ht
    omega
  · simp only [List.mem_map]
    rintro _ ⟨t, ht, rfl⟩
    have := h7 e (by simp) t ht
    have := h11 t ht
    omega

private theorem Op.lastlast {k k' : ℕ} {Φ Ψ : ℕ → List ℕ → Prop} (h : Op (k + 1) Φ)
    (h' : Op (k' + 1) Ψ) :
    ∃ p Y Z e, Y.length = k ∧ Z.length = k' ∧ Φ p (Y ++ [e]) ∧ Ψ p (Z ++ [e]) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, z < y) ∧ (∀ y ∈ Y, e < y) ∧ ∀ z ∈ Z, e < z := by
  obtain ⟨q, h1, -, -, h2⟩ := EvL.pick (EvL.last h) []
  obtain ⟨r, h3, h4, -, h5⟩ := EvL.pick (EvL.last h') q
  obtain ⟨e, h6, h7, h8, h9⟩ := (h2.and (h5.and ((al_gts q).and (al_gts r)))).ex
  obtain ⟨p, h10, h11, h12⟩ := (h6.and (h7.and (al_gt e))).ex
  refine ⟨p, q.map (p - ·), r.map (p - ·), p - e, by simp [h1], by simp [h3],
    by simpa using h10, by simpa using h11, ?_, ?_, ?_⟩ <;> simp only [List.mem_map]
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    have := h4 t ht t' ht'
    have := h9 t' ht'
    omega
  · rintro _ ⟨t, ht, rfl⟩
    have := h8 t ht
    omega
  · rintro _ ⟨t, ht, rfl⟩
    have := h9 t ht
    omega

private theorem Op.mid {m u v : ℕ} {Φ Ψ : ℕ → List ℕ → Prop} (h : Op (m + 1) Φ)
    (h' : Op (u + (v + 1)) Ψ) :
    ∃ p Y A e B, Y.length = m ∧ A.length = u ∧ B.length = v ∧ Φ p (Y ++ [e]) ∧
      Ψ p (A ++ e :: B) ∧ (∀ y ∈ Y, ∀ a ∈ A, a < y) ∧ (∀ y ∈ Y, e < y) ∧ (∀ a ∈ A, e < a) ∧
      ∀ b ∈ B, b < e := by
  obtain ⟨q, h1, -, -, h2⟩ := EvL.pick (EvL.last h) []
  obtain ⟨r, h3, h4, -, h5⟩ := EvL.take h' q.sum
  have h4 : ∀ t ∈ q, ∀ x ∈ r, t < x := fun b hb x hx =>
    (le_sum hb).trans_lt (h4 x hx)
  obtain ⟨e, h6, h7, h8, h9⟩ := (h2.and (Al.and h5 ((al_gts q).and (al_gts r)))).ex
  obtain ⟨w, h10, h11, -, h12⟩ := EvL.pick h7 [e]
  obtain ⟨p, h13, h14, h15, h16⟩ := (h6.and (h12.and ((al_gts w).and (al_gt e)))).ex
  refine ⟨p, q.map (p - ·), r.map (p - ·), p - e, w.map (p - ·), by simp [h1], by simp [h3],
    by simp [h10], by simpa using h13, by simpa using h14, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.mem_map]
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    have := h4 t ht t' ht'
    have := h9 t' ht'
    omega
  · rintro _ ⟨t, ht, rfl⟩
    have := h8 t ht
    omega
  · rintro _ ⟨t, ht, rfl⟩
    have := h9 t ht
    omega
  · rintro _ ⟨t, ht, rfl⟩
    have := h11 e (by simp) t ht
    have := h15 t ht
    omega

private theorem Op.cand {k k' : ℕ} {Φ Ψ : ℕ → List ℕ → Prop} (h : Op k Φ)
    (h' : Op (k' + 1) Ψ) :
    ∃ p A, A.length = k ∧ Φ p A ∧ ∀ i ∈ A, ∃ B, Ψ p (i :: B) ∧ ∀ b ∈ B, ∀ a ∈ A, b < a := by
  obtain ⟨q, h1, -, -, h2, h3⟩ := EvL.pick (EvL.and_all h h') []
  choose! r h4 h5 _ h6 using fun t ht => EvL.pick (h3 t ht) q
  obtain ⟨p, h7, h8⟩ := (h2.and (Al.all q fun t ht => (h6 t ht).and (al_gts (r t)))).ex
  refine ⟨p, _, by simp [h1], h7, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(r t).map (p - ·), by simpa using (h8 t ht).1, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩
  have := h5 t ht a ha b hb
  have := (h8 t ht).2 b hb
  omega

private theorem Op.candLast {k k' : ℕ} {Φ Ψ : ℕ → List ℕ → Prop} (h : Op (k + 1) Φ)
    (h' : Op (k' + 2) Ψ) :
    ∃ p A e, A.length = k ∧ Φ p (A ++ [e]) ∧ A.Pairwise (· > ·) ∧ (∀ a ∈ A, e < a) ∧
      ∀ i ∈ A, ∃ B, Ψ p (i :: e :: B) ∧ ∀ b ∈ B, b < e := by
  obtain ⟨q, h1, -, h0, h2, h3⟩ := EvL.pick (EvL.and_all (EvL.last h) h') []
  obtain ⟨e, h4, h5, h6⟩ := (h2.and ((Al.all q fun t ht => h3 t ht).and (al_gts q))).ex
  choose! r _ h8 _ h9 using fun t ht => EvL.pick (h5 t ht) [e]
  obtain ⟨p, h7, h10, h11⟩ :=
    (h4.and ((Al.all q fun t ht => (h9 t ht).and (al_gts (r t))).and (al_gt e))).ex
  refine ⟨p, q.map (p - ·), p - e, by simp [h1], by simpa using h7, ?_, ?_, ?_⟩
  · refine List.pairwise_map.2 (h0.imp_of_mem fun {x y} hx hy hxy => ?_)
    have := h6 y hy
    omega
  all_goals simp only [List.mem_map]
  · rintro _ ⟨t, ht, rfl⟩
    have := h6 t ht
    omega
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨(r t).map (p - ·), by simpa using (h10 t ht).1, ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨b, hb, rfl⟩
    have := h8 t ht e (by simp) b hb
    have := (h10 t ht).2 b hb
    omega

private theorem EvL.inter {k k' : ℕ} {φ ψ : List ℕ → Prop} (h : EvL k φ)
    (h' : EvL (k' + 1) ψ) (B : ℕ) :
    ∃ q : List ℕ, q.length = k ∧ (∀ x ∈ q, B < x) ∧ q.Pairwise (· < ·) ∧ φ q ∧
      ∀ t ∈ q, ∃ r, ψ (t :: r) ∧ r.length = k' ∧ ∀ b ∈ r, t < b ∧ ∀ t' ∈ q, t < t' → b < t' := by
  induction k generalizing φ B with
  | zero => exact ⟨[], rfl, by simp, by simp, h, by simp⟩
  | succ k ih =>
    obtain ⟨t, h1, h2, h3⟩ := (Al.and h (Al.and h' (al_gt B))).ex
    obtain ⟨r, h4, h5, -, h6⟩ := EvL.pick h2 [t]
    obtain ⟨q, h7, h8, h9, h10, h11⟩ := ih h1 (t + r.sum)
    have h12 : ∀ b ∈ r, ∀ x ∈ q, b < x := fun b hb x hx => by
      have := le_sum hb
      have := h8 x hx
      omega
    refine ⟨t :: q, by simp [h7], ?_, List.pairwise_cons.2 ⟨fun x hx => ?_, h9⟩, h10, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h3
      · have := h8 x hx
        omega
    · have := h8 x hx
      omega
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · refine ⟨r, h6, h4, fun b hb => ⟨h5 x (by simp) b hb, fun t' ht' hlt => ?_⟩⟩
        rcases List.mem_cons.1 ht' with rfl | ht'
        · omega
        · exact h12 b hb t' ht'
      · obtain ⟨r', h13, h14, h15⟩ := h11 x hx
        have hx' := h8 x hx
        refine ⟨r', h13, h14, fun b hb => ⟨(h15 b hb).1, fun t' ht' hlt => ?_⟩⟩
        rcases List.mem_cons.1 ht' with rfl | ht'
        · omega
        · exact (h15 b hb).2 t' ht' hlt

private theorem Op.candIn {k k' : ℕ} {Φ Ψ : ℕ → List ℕ → Prop} (h : Op k Φ)
    (h' : Op (k' + 1) Ψ) :
    ∃ p A, A.length = k ∧ Φ p A ∧ A.Pairwise (· > ·) ∧
      ∀ i ∈ A, ∃ B, Ψ p (i :: B) ∧ ∀ b ∈ B, b < i ∧ ∀ a ∈ A, a < i → a < b := by
  obtain ⟨q, h1, -, h0, h2, h3⟩ := EvL.inter h h' 0
  choose! r h4 _ h5 using h3
  obtain ⟨p, h7, h8, h9⟩ :=
    (h2.and ((Al.all q fun t ht => (h4 t ht).and (al_gts (r t))).and (al_gts q))).ex
  refine ⟨p, _, by simp [h1], h7, ?_, ?_⟩
  · refine List.pairwise_map.2 (h0.imp_of_mem fun {x y} hx hy hxy => ?_)
    have := h9 y hy
    omega
  simp only [List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(r t).map (p - ·), by simpa using (h8 t ht).1, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨b, hb, rfl⟩
  have h10 := h5 t ht b hb
  have h11 := (h8 t ht).2 b hb
  refine ⟨by omega, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ hlt
  have := h10.2 a ha (by omega)
  omega

private theorem Op.candInLast {k k' : ℕ} {Φ Ψ : ℕ → List ℕ → Prop} (h : Op (k + 1) Φ)
    (h' : Op (k' + 2) Ψ) :
    ∃ p A e, A.length = k ∧ Φ p (A ++ [e]) ∧ A.Pairwise (· > ·) ∧ (∀ a ∈ A, e < a) ∧
      ∀ i ∈ A, ∃ B, Ψ p (i :: (B ++ [e])) ∧ ∀ b ∈ B, b < i ∧ e < b ∧ ∀ a ∈ A, a < i → a < b := by
  obtain ⟨q, h1, -, h0, h2, h3⟩ := EvL.inter (EvL.last h) (EvL.last h') 0
  choose! r h4 _ h5 using h3
  obtain ⟨e, h6, h7, h8⟩ :=
    (h2.and ((Al.all q fun t ht => (h4 t ht).and (al_gts (r t))).and (al_gts q))).ex
  obtain ⟨p, h9, h10, h11⟩ := (h6.and ((Al.all q fun t ht => (h7 t ht).1).and (al_gt e))).ex
  refine ⟨p, q.map (p - ·), p - e, by simp [h1], by simpa using h9, ?_, ?_, ?_⟩
  · refine List.pairwise_map.2 (h0.imp_of_mem fun {x y} hx hy hxy => ?_)
    have := h8 y hy
    omega
  all_goals simp only [List.mem_map]
  · rintro _ ⟨t, ht, rfl⟩
    have := h8 t ht
    omega
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(r t).map (p - ·), by simpa using h10 t ht, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨b, hb, rfl⟩
  have h12 := h5 t ht b hb
  have h13 := (h7 t ht).2 b hb
  refine ⟨by omega, by omega, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ hlt
  have := h12.2 a ha (by omega)
  omega

/-! ### Frozen games -/

private theorem CR.x {u : V} (h : CR u) : ¬ Dn u ∧ ¬ Brk u ∧ ¬ Opn u := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := (h3 h.2.2.1).1
    have := h.2.1
    omega
  · rintro ⟨-, -, a, h⟩
    have := h2 (rr u.l) (by simp [h])
    omega
  · rintro ⟨-, -, h, -, a, h'⟩
    have := (h3 h).2 (nn u.l) (by simp [h'])
    omega

private theorem Opn.x {u : V} (h : Opn u) : ¬ Dn u ∧ ¬ Brk u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun h => by have := h.2.1; omega, fun h => by have := h.2.1; omega⟩

private theorem Brk.x {u : V} (h : Brk u) : ¬ Dn u := fun h' => by
  have := h.2.1
  have := h'.2.2.1
  omega

/-- The target `P` is reached only when the mover has finished. -/
private def Fin (P : St) : Prop := ∀ s u w, cond s (P s u w) (P s w u) → Dn u

private theorem K.out {P : St} {s : Bool} {u w : V} (h : K P s u w) :
    cond s (P s u w) (P s w u) ∨ StepM (fun u' => K P s u' w) (fun u' => K P (!s) w u') u := by
  cases s
  · exact L.out h
  · exact L.out h

private theorem K.read {P : St} (hP : Fin P) {s : Bool} {u w : V} (h : K P s u w) (hc : CR u) :
    Al fun n => K P s ⟨n :: u.l, u.cs, u.as⟩ w := by
  rcases h.out with h | h | h | h | h
  · exact absurd (hP _ _ _ h) hc.x.1
  · exact h.2
  · exact absurd h.1 hc.x.2.1
  · exact absurd h.1 hc.x.2.2
  · exact absurd h.1 hc.1

private theorem K.brk {P : St} (hP : Fin P) {s : Bool} {u w : V} (h : K P s u w) (hc : Brk u) :
    K P (!s) w ⟨u.l, u.cs, u.as.tail⟩ := by
  rcases h.out with h | h | h | h | h
  · exact absurd (hP _ _ _ h) hc.x
  · exact absurd hc h.1.x.2.1
  · exact h.2
  · exact absurd hc h.1.x.2
  · exact absurd h.1 hc.1

private theorem K.opn {P : St} (hP : Fin P) {s : Bool} {u w : V} (h : K P s u w) (hc : Opn u) :
    ∃ j, Op (j + 1) fun p A => K P s ⟨p :: u.l, u.cs.tail, A⟩ w := by
  rcases h.out with h | h | h | h | h
  · exact absurd (hP _ _ _ h) hc.x.1
  · exact absurd hc h.1.x.2.2
  · exact absurd h.1 hc.x.2
  · exact h.2
  · exact absurd h.1 hc.1

private theorem K.start {P : St} (hP : Fin P) {s : Bool} {w : V} (h : K P s V0 w) :
    ∃ k, Op k fun p A => K P s ⟨[p], A, []⟩ w := by
  rcases h.out with h | h | h | h | h
  · exact absurd rfl (hP _ _ _ h).1
  · exact absurd rfl h.1.1
  · exact absurd rfl h.1.1
  · exact absurd rfl h.1.1
  · exact h.2

private theorem fin_p0 {col : List ℕ → List ℕ → Prop} : Fin (P0 col) := by
  intro s u w h
  cases s
  · exact h.2.1
  · exact h.1

private abbrev Fr := List ℕ → List ℕ → List ℕ → Prop

/-- What is used of a game in which the opponent is asleep. -/
private structure FG (H : Fr) : Prop where
  rd : ∀ l c a, H l c a → CR ⟨l, c, a⟩ → Al fun n => H (n :: l) c a
  op : ∀ l c a, H l c a → Opn ⟨l, c, a⟩ → ∃ j, Op (j + 1) fun p A => H (p :: l) c.tail A

private theorem K.fg {P : St} (hP : Fin P) (s : Bool) (w : V) :
    FG fun l c a => K P s ⟨l, c, a⟩ w :=
  ⟨fun _ _ _ h hc => h.read hP hc, fun _ _ _ h hc => h.opn hP hc⟩

/-- The pauses `c`, `a` of a frozen game do not come before those of the active game. -/
private def Dom (cs as c a : List ℕ) : Prop :=
  (∀ b ∈ a, ∃ t ∈ as, b ≤ t) ∧ (as = [] → a = [] ∧ ∀ b ∈ c, ∃ t ∈ cs, b ≤ t)

private theorem Dom.cr {l cs as c a : List ℕ} (h : Dom cs as c a) (hc : CR ⟨l, cs, as⟩) :
    CR ⟨l, c, a⟩ := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨h1, fun b hb => ?_, fun h4 => ⟨(h3 h4).1, fun b hb => ?_⟩⟩
  · obtain ⟨t, ht, h5⟩ := h.1 b hb
    exact h5.trans_lt (h2 t ht)
  · have h6 : as = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht => by
      have : t < rr l := h2 t ht
      have h4 : rr l = 0 := h4
      omega
    obtain ⟨t, ht, h5⟩ := (h.2 h6).2 b hb
    exact h5.trans_lt ((h3 h4).2 t ht)

/-- One player's pauses are exhausted. -/
private def D (u : V) : Prop := u.cs = [] ∧ u.as = []

/-- Two players alternate while the third is asleep. The invariants are `GX`, `GY` for the two
players and `JX`, `JY` for the numbers of pauses, when the first or the second player moves. -/
private theorem sess {P : St} {C : Prop} {GX GY : Fr} {JX : List ℕ → List ℕ → V → Prop}
    {JY : V → List ℕ → List ℕ → Prop}
    (rx : ∀ x y, L P true x y → x.l ≠ [] → JX x.cs x.as y → GX x.l x.cs x.as →
      GY y.l y.cs y.as → CR x → Al fun n => GX (n :: x.l) x.cs x.as)
    (ry : ∀ x y, L P false x y → x.l ≠ [] → JY x y.cs y.as → GX x.l x.cs x.as →
      GY y.l y.cs y.as → CR y → Al fun n => GY (n :: y.l) y.cs y.as)
    (ox : ∀ x y, L P true x y → JX x.cs x.as y → GX x.l x.cs x.as → GY y.l y.cs y.as → Opn x →
      ∀ j, (Op (j + 1) fun p A => L P true ⟨p :: x.l, x.cs.tail, A⟩ y ∧
        (GX (p :: x.l) x.cs.tail A → JX x.cs.tail A y → C)) → C)
    (oy : ∀ x y, L P false x y → x.l ≠ [] → JY x y.cs y.as → GX x.l x.cs x.as →
      GY y.l y.cs y.as → Opn y →
      ∀ j, (Op (j + 1) fun p A => L P false x ⟨p :: y.l, y.cs.tail, A⟩ ∧
        (GY (p :: y.l) y.cs.tail A → JY x y.cs.tail A → C)) → C)
    (bx : ∀ x y, L P true x y → JX x.cs x.as y → GX x.l x.cs x.as → GY y.l y.cs y.as → Brk x →
      L P false ⟨x.l, x.cs, x.as.tail⟩ y → (y.l = [] → y = V0) →
      (GX x.l x.cs x.as.tail → (y.l ≠ [] → JY ⟨x.l, x.cs, x.as.tail⟩ y.cs y.as) → C) → C)
    (by' : ∀ x y, L P false x y → x.l ≠ [] → JY x y.cs y.as → GX x.l x.cs x.as →
      GY y.l y.cs y.as → Brk y → L P true x ⟨y.l, y.cs, y.as.tail⟩ →
      (GY y.l y.cs y.as.tail → JX x.cs x.as ⟨y.l, y.cs, y.as.tail⟩ → C) → C)
    (sy : ∀ x, L P false x V0 → x.l ≠ [] → GX x.l x.cs x.as → GY [] [] [] →
      ∀ k, (Op k fun p A => L P false x ⟨[p], A, []⟩ ∧
        (GY [p] A [] → JY x A [] → C)) → C)
    (px : ∀ s x y, P s x y → L P s x y → GX x.l x.cs x.as → GY y.l y.cs y.as → x.l ≠ [] →
      (s = true → JX x.cs x.as y) → (s = false → y.l ≠ [] → JY x y.cs y.as) → C)
    {s : Bool} {x y : V} (h : L P s x y) (hx : x.l ≠ []) (hy : y.l = [] → y = V0)
    (gx : GX x.l x.cs x.as) (gy : GY y.l y.cs y.as) (jx : s = true → JX x.cs x.as y)
    (jy : s = false → y.l ≠ [] → JY x y.cs y.as) : C := by
  refine L.ind (R := fun s x y => x.l ≠ [] → (y.l = [] → y = V0) → GX x.l x.cs x.as →
    GY y.l y.cs y.as → (s = true → JX x.cs x.as y) → (s = false → y.l ≠ [] → JY x y.cs y.as) →
    C) ?_ h hx hy gx gy jx jy
  clear h hx hy gx gy jx jy x y s
  rintro s x y hL (h | h) hx hy gx gy jx jy
  · exact px s x y h hL gx gy hx jx jy
  cases s
  · have jy := jy rfl
    rw [step_f] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
    · have jy := jy h.1
      obtain ⟨n, h1, h2⟩ := (h'.and (ry x y hL hx jy gx gy h)).ex
      exact h1.2 hx (by simp) gx h2 (by simp) fun _ _ => jy
    · have jy := jy h.1
      exact by' x y hL hx jy gx gy h h'.1 fun h1 h2 =>
        h'.2 hx (fun h1 => absurd h1 h.1) gx h1 (fun _ => h2) (by simp)
    · have jy := jy h.1
      exact oy x y hL hx jy gx gy h j (h'.mono fun q _ h => h.mono fun p h =>
        ⟨h.1, fun h1 h2 => h.2 hx (by simp) gx h1 (by simp) fun _ _ => h2⟩)
    · have hy := hy h
      subst hy
      exact sy x hL hx gx gy k (h'.mono fun q _ h => h.mono fun p h =>
        ⟨h.1, fun h1 h2 => h.2 hx (by simp) gx h1 (by simp) fun _ _ => h2⟩)
  · have jx := jx rfl
    rw [step_t] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
    · obtain ⟨n, h1, h2⟩ := (h'.and (rx x y hL hx jx gx gy h)).ex
      exact h1.2 (by simp) hy h2 gy (fun _ => jx) (by simp)
    · exact bx x y hL jx gx gy h h'.1 hy fun h1 h2 =>
        h'.2 hx hy h1 gy (by simp) (fun _ => h2)
    · exact ox x y hL jx gx gy h j (h'.mono fun q _ h => h.mono fun p h =>
        ⟨h.1, fun h1 h2 => h.2 (by simp) hy h1 gy (fun _ => h2) (by simp)⟩)
    · exact absurd h hx

/-! ### Numbers of pauses -/

/-- The first player, or the second player, finishes first. -/
private def Pf (f : Bool) (Q : St) : St := fun s x y => s = f ∧ P1 Q s x y

private theorem fin_pf {f : Bool} {Q : St} : Fin (Pf f Q) := by
  intro s u w h
  cases s
  · exact h.2.1.1
  · exact h.2.1.1

private theorem Op.ex {k : ℕ} {Φ : ℕ → List ℕ → Prop} (h : Op k Φ) :
    ∃ p A, A.length = k ∧ Φ p A := by
  obtain ⟨p, A, h1, h2, -⟩ := h.with (al_true fun _ => trivial)
  exact ⟨p, A, h1, h2⟩

private theorem StepM.back {R R' : V → Prop} {u : V} {G : Prop}
    (h : StepM R R' u) (hu : u.l ≠ [])
    (h1 : ∀ n, R ⟨n :: u.l, u.cs, u.as⟩ → G)
    (h2 : u.as ≠ [] → R' ⟨u.l, u.cs, u.as.tail⟩ → G)
    (h3 : ∀ p A, u.as = [] → u.cs ≠ [] → A ≠ [] → R ⟨p :: u.l, u.cs.tail, A⟩ → G) : G := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
  · obtain ⟨n, h'⟩ := h'.ex
    exact h1 n h'
  · obtain ⟨-, -, a, h⟩ := h
    exact h2 (by simp [h]) h'
  · obtain ⟨p, A, h4, h5⟩ := Op.ex (Φ := fun p A => R ⟨p :: u.l, u.cs.tail, A⟩) h'
    obtain ⟨-, h6, -, -, c, h7⟩ := h
    exact h3 p A h6 (by simp [h7]) (by rintro rfl; simp at h4) h5
  · exact absurd h hu

/-- Pauses when the first player finishes first. -/
private theorem typeA {Q : St} {s : Bool} {x y : V} (h : L (Pf true Q) s x y) :
    x.l ≠ [] → y.l ≠ [] → cond s (D x ↔ D y) (¬ D y) := by
  refine L.ind (R := fun s x y => x.l ≠ [] → y.l ≠ [] → cond s (D x ↔ D y) (¬ D y)) ?_ h
  rintro s x y - (⟨rfl, h⟩ | h) hx hy
  · exact ⟨fun _ => h.1.2, fun _ => h.1.1.2.2.2⟩
  cases s
  · rw [step_f] at h
    refine h.back hy (fun n h => h.2 hx (by simp)) (fun h1 _ h2 => h1 h2.2)
      fun p A _ h1 _ _ h2 => h1 h2.1
  · rw [step_t] at h
    refine h.back hx (fun n h => h.2 (by simp) hy) (fun h1 h2 => ?_) fun p A _ h1 h3 h2 => ?_
    · have h2 : ¬ D y := h2.2 hx hy
      exact ⟨fun h => absurd h.2 h1, fun h => absurd h h2⟩
    · have h2 : D _ ↔ D y := h2.2 (by simp) hy
      exact ⟨fun h => absurd h.1 h1, fun h => absurd (h2.2 h).2 h3⟩

/-- Pauses when the second player finishes first. -/
private theorem typeB {Q : St} {s : Bool} {x y : V} (h : L (Pf false Q) s x y) :
    x.l ≠ [] → y.l ≠ [] → cond s (¬ D x ∧ (D y → x.cs.length + x.as.length ≤ 1) ∧
      (x.as.length = 1 → x.cs = [] → D y)) (D x ↔ D y) := by
  refine L.ind (R := fun s x y => x.l ≠ [] → y.l ≠ [] → cond s (¬ D x ∧
    (D y → x.cs.length + x.as.length ≤ 1) ∧
      (x.as.length = 1 → x.cs = [] → D y)) (D x ↔ D y)) ?_ h
  rintro s x y - (⟨rfl, h⟩ | h) hx hy
  · exact ⟨fun _ => h.1.1.2.2.2, fun _ => h.1.2⟩
  cases s
  · rw [step_f] at h
    refine h.back hy (fun n h => h.2 hx (by simp)) (fun h1 h2 => ?_) fun p A _ h1 h3 h2 => ?_
    · have h2 := h2.2 hx hy
      exact ⟨fun h => absurd h h2.1, fun h => absurd h.2 h1⟩
    · have h2 : D x ↔ D _ := h2.2 hx (by simp)
      exact ⟨fun h => absurd (h2.1 h).2 h3, fun h => absurd h.1 h1⟩
  · rw [step_t] at h
    refine h.back hx (fun n h => h.2 (by simp) hy) (fun h1 h2 => ?_) fun p A h0 h1 h3 h2 => ?_
    · have h2 : D _ ↔ D y := h2.2 hx hy
      refine ⟨fun h => h1 h.2, fun h => ?_, fun h h' => h2.1 ⟨h', ?_⟩⟩
      · have h4 := h2.2 h
        have h5 := h4.1
        have h6 := congrArg List.length h4.2
        simp only at h5 h6
        simp only [List.length_tail, List.length_nil] at h6
        simp [h5]
        omega
      · exact List.eq_nil_of_length_eq_zero (by simp [h])
    · have h2 := (h2.2 (by simp) hy).2
      refine ⟨fun h => h1 h.1, fun h => ?_, fun h => by simp [h0] at h⟩
      have h4 := h2.1 h
      have h5 : A.length ≠ 0 := fun h => h3 (List.eq_nil_of_length_eq_zero h)
      simp only [List.length_tail] at h4
      simp [h0]
      omega

/-! ### The end of the play -/

private theorem dn_out {P : St} {s : Bool} {u w : V} (h : K P s u w) (hd : Dn u) :
    cond s (P s u w) (P s w u) := by
  rcases h.out with h | h | h | h | h
  · exact h
  · exact absurd hd h.1.x.1
  · exact absurd hd h.1.x
  · exact absurd hd h.1.x.1
  · exact absurd h.1 hd.1

/-- A player without pauses finishes in two games at once. -/
private theorem solo2 {H H' : Fr} (hH : FG H) (hH' : FG H') :
    ∀ (n r : ℕ) (l : List ℕ), nn l = n → rr l = r → l ≠ [] → H l [] [] → H' l [] [] →
      ∃ l', Dn ⟨l', [], []⟩ ∧ H l' [] [] ∧ H' l' [] [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro r
  induction r with
  | zero =>
    intro l hn hr hl h h'
    by_cases h0 : nn l = 0
    · exact ⟨l, ⟨hl, h0, hr, rfl, rfl⟩, h, h'⟩
    · have hc : CR ⟨l, [], []⟩ := ⟨hl, by simp, fun _ => ⟨Nat.pos_of_ne_zero h0, by simp⟩⟩
      obtain ⟨a, h3, h4⟩ := ((hH.rd _ _ _ h hc).and (hH'.rd _ _ _ h' hc)).ex
      exact ihn (n - 1) (by omega) _ (a :: l) (by rw [nn_cons0 _ hl hr, hn]) rfl (by simp) h3 h4
  | succ r ihr =>
    intro l hn hr hl h h'
    have hr0 : rr l ≠ 0 := by omega
    have hc : CR ⟨l, [], []⟩ := ⟨hl, by simp, fun h => absurd h hr0⟩
    obtain ⟨a, h3, h4⟩ := ((hH.rd _ _ _ h hc).and (hH'.rd _ _ _ h' hc)).ex
    exact ihr (a :: l) (by rw [nn_cons1 _ hl hr0, hn]) (by rw [rr_cons1 _ hl hr0, hr]; rfl)
      (by simp) h3 h4

private theorem Opn.cr0 {l cs as : List ℕ} (h : Opn ⟨l, cs, as⟩) : CR ⟨l, [], []⟩ :=
  ⟨h.1, by simp, fun _ => ⟨h.2.2.2.1, by simp⟩⟩

private theorem CR.cr0 {l cs as : List ℕ} (h : CR ⟨l, cs, as⟩) : CR ⟨l, [], []⟩ :=
  ⟨h.1, by simp, fun h' => ⟨(h.2.2 h').1, by simp⟩⟩

/-- The last session: both players have no pause left for the third one. -/
private theorem last {P : St} {C : Prop} {Hy Hz : Fr} (hy : FG Hy) (hz : FG Hz)
    (hend : ∀ s y z, P s y z → Hy y.l [] [] → y.l ≠ [] →
      ((z.l = [] → Al fun p => Hz [p] [] []) ∧ (z.l ≠ [] → Hz z.l [] [])) → C)
    {s : Bool} {y z : V} (h : L P s y z) (hyl : y.l ≠ []) (hzl : z.l = [] → z = V0)
    (gy : Hy y.l [] []) (gz : (z.l = [] → Al fun p => Hz [p] [] []) ∧
      (z.l ≠ [] → Hz z.l [] [])) : C := by
  refine sess (GX := fun l _ _ => Hy l [] [])
    (GY := fun l _ _ => (l = [] → Al fun p => Hz [p] [] []) ∧ (l ≠ [] → Hz l [] []))
    (JX := fun _ _ _ => True) (JY := fun _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hyl hzl gy gz
    (fun _ => trivial) (fun _ _ => trivial)
  · intro x y _ _ _ gx _ hc
    exact hy.rd _ _ _ gx hc.cr0
  · intro x y _ _ _ _ gy hc
    exact (hz.rd _ _ _ (gy.2 hc.1) hc.cr0).mono fun n h => ⟨by simp, fun _ => h⟩
  · intro x y _ _ gx _ ho j hj
    obtain ⟨p, A, -, h1, h2⟩ := hj.with (hy.rd _ _ _ gx ho.cr0)
    exact h1.2 h2 trivial
  · intro x y _ _ _ _ gy ho j hj
    obtain ⟨p, A, -, h1, h2⟩ := hj.with (hz.rd _ _ _ (gy.2 ho.1) ho.cr0)
    exact h1.2 ⟨by simp, fun _ => h2⟩ trivial
  · intro x y _ _ gx _ _ _ _ h
    exact h gx fun _ => trivial
  · intro x y _ _ _ _ gy _ _ h
    exact h gy trivial
  · intro x _ _ _ gy k hk
    obtain ⟨p, A, -, h1, h2⟩ := hk.with (gy.1 rfl)
    exact h1.2 ⟨by simp, fun _ => h2⟩ trivial
  · intro s x y hp _ gx gy hx _ _
    exact hend s x y hp gx hx gy

/-- A player who plays against a finished one has no pauses. -/
private theorem pause0 {col : List ℕ → List ℕ → Prop} {s : Bool} {u w : V}
    (h : K (P0 col) s u w) (hw : Dn w) (hu : u.l ≠ []) : D u := by
  have main : ∀ (s : Bool) (x y : V), L (P0 col) s x y →
      cond s (Dn y → x.l ≠ [] → D x) (Dn x → y.l ≠ [] → D y) := by
    intro s x y h
    refine L.ind (R := fun s x y => cond s (Dn y → x.l ≠ [] → D x) (Dn x → y.l ≠ [] → D y)) ?_ h
    clear h s x y
    rintro s x y - (h | h)
    · cases s
      · exact fun _ _ => h.2.1.2.2.2
      · exact fun _ _ => h.1.2.2.2
    · have key : ∀ (s : Bool) (u w : V), Dn w → u.as ≠ [] → rr u.l ≠ 0 →
          ¬ K (P0 col) s w ⟨u.l, u.cs, u.as.tail⟩ := by
        intro s u w hw _ h0 h
        have h1 := dn_out h hw
        cases s
        · exact h0 h1.1.2.2.1
        · exact h0 h1.2.1.2.2.1
      cases s
      · intro hx hy
        rw [step_f] at h
        rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
        · obtain ⟨n, h'⟩ := h'.ex
          exact h'.2 hx (by simp)
        · obtain ⟨-, h1, a, h2⟩ := h
          exact absurd h'.1 (key true y x hx (by simp [h2]) (by omega))
        · obtain ⟨p, A, h4, h5⟩ := Op.ex (Φ := fun p A => L (P0 col) false x
            ⟨p :: y.l, y.cs.tail, A⟩ ∧ (Dn x → p :: y.l ≠ [] → D ⟨p :: y.l, y.cs.tail, A⟩)) h'
          have h6 : A = [] := (h5.2 hx (by simp)).2
          simp [h6] at h4
        · exact absurd h hy
      · intro hy hx
        rw [step_t] at h
        rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
        · obtain ⟨n, h'⟩ := h'.ex
          exact h'.2 hy (by simp)
        · obtain ⟨-, h1, a, h2⟩ := h
          exact absurd h'.1 (key false x y hy (by simp [h2]) (by omega))
        · obtain ⟨p, A, h4, h5⟩ := Op.ex (Φ := fun p A => L (P0 col) true
            ⟨p :: x.l, x.cs.tail, A⟩ y ∧ (Dn y → p :: x.l ≠ [] → D ⟨p :: x.l, x.cs.tail, A⟩)) h'
          have h6 : A = [] := (h5.2 hy (by simp)).2
          simp [h6] at h4
        · exact absurd h hx
  cases s
  · exact main false w u h hw hu
  · exact main true u w h hw hu

private theorem start0 {col : List ℕ → List ℕ → Prop} {w : V}
    (h : K (P0 col) false V0 w) (hw : Dn w) :
    Al fun p => K (P0 col) false ⟨[p], [], []⟩ w := by
  obtain ⟨k, h⟩ := h.start fin_p0
  cases k with
  | zero => exact h
  | succ k =>
    obtain ⟨p, A, h1, h2⟩ := Op.ex h
    have h3 : A = [] := (pause0 h2 hw (by simp)).1
    simp [h3] at h1

private theorem D.eq {u : V} (h : D u) : u = ⟨u.l, [], []⟩ := by
  obtain ⟨l, cs, as⟩ := u
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  simp [h1, h2]

/-- The end of the play when `y` and `z` finish against the first player `x`, who sleeps. -/
private theorem endA {col : List ℕ → List ℕ → Prop} {x y z : V} {s : Bool}
    (h : L (Pf true (P0 col)) s y z) (hyl : y.l ≠ []) (hzl : z.l = [] → z = V0)
    (gy : K (P0 col) false ⟨y.l, [], []⟩ x)
    (gz : (z.l = [] → Al fun p => K (P0 col) false ⟨[p], [], []⟩ x) ∧
      (z.l ≠ [] → K (P0 col) false ⟨z.l, [], []⟩ x)) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  refine last (K.fg fin_p0 false x) (K.fg fin_p0 false x) ?_ h hyl hzl gy gz
  rintro s y z ⟨rfl, ⟨hy, h1, h2⟩, h3⟩ gy _ gz
  have h4 : D z := ⟨h1, h2⟩
  have hy' : Dn ⟨y.l, [], []⟩ := ⟨hy.1, hy.2.1, hy.2.2.1, rfl, rfl⟩
  have h5 : ∃ l, l ≠ [] ∧ K (P0 col) false ⟨l, [], []⟩ x ∧ K (P0 col) false ⟨l, [], []⟩ y := by
    by_cases hz : z.l = []
    · have h6 : z = V0 := by rw [h4.eq, hz]; rfl
      subst h6
      obtain ⟨p, h7, h8⟩ := ((gz.1 rfl).and (start0 h3 hy)).ex
      exact ⟨[p], by simp, h7, h8⟩
    · refine ⟨z.l, hz, gz.2 hz, ?_⟩
      rw [← h4.eq]
      exact h3
  obtain ⟨l, hl, h6, h7⟩ := h5
  obtain ⟨l', h8, h9, h10⟩ := solo2 (K.fg fin_p0 false x) (K.fg fin_p0 false y) _ _ l rfl rfl hl
    h6 h7
  exact ⟨x.l, y.l, l', (dn_out gy hy').2.2, (dn_out h10 h8).2.2, (dn_out h9 h8).2.2⟩

/-- The end of the play when the first player `x` waits for the two others to finish. -/
private theorem endB {col : List ℕ → List ℕ → Prop} {x y z : V} {s : Bool} (hx : x.l ≠ [])
    (hdx : D x) (h : L (Pf false (P0 col)) s y z) (hyl : y.l ≠ []) (hzl : z.l = [] → z = V0)
    (gy : K (Pf false (P0 col)) false ⟨y.l, [], []⟩ x)
    (gz : (z.l = [] → Al fun p => K (Pf false (P0 col)) false ⟨[p], [], []⟩ x) ∧
      (z.l ≠ [] → K (Pf false (P0 col)) false ⟨z.l, [], []⟩ x)) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  refine last (K.fg fin_pf false x) (K.fg fin_pf false x) ?_ h hyl hzl gy gz
  rintro s y z ⟨rfl, ⟨hz, h1, h2⟩, h3⟩ gy hyl gz
  have h4 : D y := ⟨h1, h2⟩
  have hz' : Dn ⟨z.l, [], []⟩ := ⟨hz.1, hz.2.1, hz.2.2.1, rfl, rfl⟩
  have h5 : K (P0 col) true ⟨y.l, [], []⟩ z := by
    rw [← h4.eq]
    exact h3
  obtain ⟨l, h6, h7, h8⟩ := solo2 (K.fg fin_p0 true z) (K.fg fin_pf false x) _ _ y.l rfl rfl hyl
    h5 gy
  have h9 : K (P0 col) true ⟨x.l, [], []⟩ ⟨l, [], []⟩ := by
    rw [← hdx.eq]
    exact (dn_out h8 h6).2.2
  have h10 : K (P0 col) true ⟨x.l, [], []⟩ ⟨z.l, [], []⟩ := by
    rw [← hdx.eq]
    exact (dn_out (gz.2 hz.1) hz').2.2
  obtain ⟨l', h11, h12, h13⟩ := solo2 (K.fg fin_p0 true _) (K.fg fin_p0 true _) _ _ x.l rfl rfl hx
    h9 h10
  exact ⟨l', l, z.l, (dn_out h12 h11).2.2, (dn_out h7 h6).2.2, (dn_out h13 h11).2.2⟩

/-! ### Frozen forms -/

private theorem Opn.eqs {l cs as : List ℕ} (h : Opn ⟨l, cs, as⟩) :
    l ≠ [] ∧ as = [] ∧ rr l = 0 ∧ 0 < nn l ∧ ∃ c, cs = nn l :: c := h

private theorem Brk.eqs {l cs as : List ℕ} (h : Brk ⟨l, cs, as⟩) :
    l ≠ [] ∧ 0 < rr l ∧ ∃ a, as = rr l :: a := h

/-- All pauses of the frozen game come after those of the active game. -/
private def Ra (H : Fr) (l cs as : List ℕ) : Prop :=
  ∃ c a, H l c a ∧ (a ≠ [] → cs = []) ∧ (∀ b ∈ a, ∀ t ∈ as, b < t) ∧ ∀ b ∈ c, ∀ t ∈ cs, b < t

private theorem Ra.read {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Ra H l cs as)
    (h0 : ¬ (cs = [] ∧ as = [])) (hc : CR ⟨l, cs, as⟩) : Al fun n => Ra H (n :: l) cs as := by
  obtain ⟨c, a, h1, h2, h3, h4⟩ := h
  have hd : Dom cs as c a := by
    refine ⟨fun b hb => ?_, fun h5 => ?_⟩
    · have h6 := h2 (List.ne_nil_of_mem hb)
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil as fun h => h0 ⟨h6, h⟩
      exact ⟨t, ht, (h3 b hb t ht).le⟩
    · have h6 : cs ≠ [] := fun h => h0 ⟨h, h5⟩
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil cs h6
      exact ⟨by_contra fun h => h6 (h2 h), fun b hb => ⟨t, ht, (h4 b hb t ht).le⟩⟩
  exact (hH.rd _ _ _ h1 (hd.cr hc)).mono fun n h => ⟨c, a, h, h2, h3, h4⟩

private theorem Ra.opn {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Ra H l cs as)
    (ho : Opn ⟨l, cs, as⟩) {k : ℕ} {Φ : ℕ → List ℕ → Prop} (hk : Op k Φ) :
    ∃ p A, A.length = k ∧ Φ p A ∧ Ra H (p :: l) cs.tail A := by
  obtain ⟨c, a, h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6, h7, h8, c', h9⟩ := ho.eqs
  have h10 : a = [] := by_contra fun h => by simp [h2 h] at h9
  subst h10
  have hc : CR ⟨l, c, []⟩ := ⟨h5, by simp, fun _ => ⟨h8, fun b hb => h4 b hb _ (by simp [h9])⟩⟩
  obtain ⟨p, A, h11, h12, h13⟩ := hk.with (hH.rd _ _ _ h1 hc)
  exact ⟨p, A, h11, h12, c, [], h13, by simp, by simp,
    fun b hb t ht => h4 b hb t (List.mem_of_mem_tail ht)⟩

private theorem Ra.tail {H : Fr} {l cs as : List ℕ} (h : Ra H l cs as) : Ra H l cs as.tail := by
  obtain ⟨c, a, h1, h2, h3, h4⟩ := h
  exact ⟨c, a, h1, h2, fun b hb t ht => h3 b hb t (List.mem_of_mem_tail ht), h4⟩

private theorem Ra.start {H : Fr} {k k' : ℕ} {Φ : ℕ → List ℕ → Prop} (h : Op k Φ)
    (h' : Op k' fun p A => H [p] A []) : ∃ p A, A.length = k ∧ Φ p A ∧ Ra H [p] A [] := by
  obtain ⟨p, A, B, h1, -, h2, h3, h4⟩ := h.after h'
  exact ⟨p, A, h1, h2, B, [], h3, by simp, by simp, fun b hb t ht => h4 t ht b hb⟩

/-- The form of a second player who has perhaps not started. -/
private def Sf (H : Fr) (R : Fr) (l cs as : List ℕ) : Prop :=
  (l = [] → ∃ k, Op k fun p A => H [p] A []) ∧ (l ≠ [] → R l cs as)

private abbrev PB (col : List ℕ → List ℕ → Prop) : St := Pf false (P0 col)

/-- One pause is left in the frozen game, together with the last one of the active game. -/
private def Rl (H : Fr) (l cs as : List ℕ) : Prop :=
  (∃ Y e, cs = Y ++ [e] ∧ (∀ y ∈ Y, e < y) ∧ H l [e] []) ∨
    (cs = [] ∧ ∃ Y e, as = Y ++ [e] ∧ (∀ y ∈ Y, e < y) ∧ H l [] [e])

private theorem Rl.ne {H : Fr} {l cs as : List ℕ} (h : Rl H l cs as) : ¬ (cs = [] ∧ as = []) := by
  rintro ⟨rfl, rfl⟩
  rcases h with ⟨Y, e, h, -⟩ | ⟨-, Y, e, h, -⟩ <;> simp at h

private theorem Rl.read {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Rl H l cs as)
    (hc : CR ⟨l, cs, as⟩) : Al fun n => Rl H (n :: l) cs as := by
  rcases h with ⟨Y, e, rfl, h2, h3⟩ | ⟨rfl, Y, e, rfl, h2, h3⟩
  · have hd : Dom (Y ++ [e]) as [e] [] := ⟨by simp, fun _ => ⟨rfl, fun b hb => ⟨b, by simp_all⟩⟩⟩
    exact (hH.rd _ _ _ h3 (hd.cr hc)).mono fun n h => .inl ⟨Y, e, rfl, h2, h⟩
  · have hd : Dom [] (Y ++ [e]) [] [e] := ⟨fun b hb => ⟨b, by simp_all⟩, by simp⟩
    exact (hH.rd _ _ _ h3 (hd.cr hc)).mono fun n h => .inr ⟨rfl, Y, e, rfl, h2, h⟩

/-- The session in which `x` uses all its pauses for `u`, its last one being one for `w` too. -/
private theorem sessX {col : List ℕ → List ℕ → Prop} {C : Prop} {Hu : Fr} {w : V}
    (hu : FG Hu) (hw : w.l ≠ []) (hdw : D w)
    (hC : ∀ x u c a, L (PB col) false x u → L (PB col) false x w → D x → x.l ≠ [] → u.l ≠ [] →
      Hu u.l c a → C)
    {s : Bool} {x u : V} (h : L (PB col) s x u) (hx : x.l ≠ []) (hul : u.l = [] → u = V0)
    (gx : Rl (fun l c a => L (PB col) true ⟨l, c, a⟩ w) x.l x.cs x.as)
    (gu : Sf Hu (Ra Hu) u.l u.cs u.as)
    (jx : s = true → u.l = [] → 2 ≤ x.as.length) : C := by
  have hH : FG fun l c a => L (PB col) true ⟨l, c, a⟩ w := K.fg fin_pf true w
  have ty : ∀ x u, L (PB col) false x u → x.l ≠ [] → u.l ≠ [] →
      ¬ (x.cs = [] ∧ x.as = []) → ¬ (u.cs = [] ∧ u.as = []) :=
    fun x u h hx hu h1 h2 => h1 ((typeB h hx hu).2 h2)
  refine sess (GX := Rl fun l c a => L (PB col) true ⟨l, c, a⟩ w) (GY := Sf Hu (Ra Hu))
    (JX := fun _ as u => u.l = [] → 2 ≤ as.length) (JY := fun _ cs as => ¬ (cs = [] ∧ as = []))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hx hul gx gu jx fun h1 h2 => ?_
  · intro x y _ _ _ gx _ hc
    exact gx.read hH hc
  · intro x y _ _ jy _ gy hc
    exact ((gy.2 hc.1).read hu jy hc).mono fun n h => ⟨by simp, fun _ => h⟩
  · rintro ⟨l, cs, as⟩ y - jx gx _ ho j hj
    obtain ⟨h5, rfl, h7, h8, c, rfl⟩ := ho.eqs
    have hyl : y.l ≠ [] := fun h => by simpa using jx h
    rcases gx with ⟨Y, e, h1, h2, h3⟩ | ⟨h1, -⟩
    · cases Y with
      | nil =>
        obtain ⟨rfl, rfl⟩ : nn l = e ∧ c = [] := by simpa using h1
        obtain ⟨j', h4⟩ := hH.op _ _ _ h3 ⟨h5, rfl, h7, h8, _, rfl⟩
        obtain ⟨p, Y', Z, e, -, hZ, h9, h10, -, h11, -⟩ := hj.lastlast h4
        have h12 := (typeB h10 (by simp) hw).2.1 hdw
        obtain rfl : Z = [] := List.eq_nil_of_length_eq_zero (by simpa using h12)
        exact h9.2 (.inr ⟨rfl, Y', e, rfl, h11, h10⟩) fun h => absurd h hyl
      | cons y0 Y =>
        obtain ⟨h0, rfl⟩ : nn l = y0 ∧ c = Y ++ [e] := by simpa using h1
        subst h0
        have hc : CR ⟨l, [e], []⟩ := ⟨h5, by simp, fun _ => ⟨h8, by simpa using h2 _ (by simp)⟩⟩
        obtain ⟨p, A, -, h9, h10⟩ := hj.with (hH.rd _ _ _ h3 hc)
        exact h9.2 (.inl ⟨Y, e, rfl, fun y hy => h2 y (by simp [hy]), h10⟩) fun h => absurd h hyl
    · simp at h1
  · rintro x ⟨l, cs, as⟩ _ _ _ _ gy ho j hj
    obtain ⟨p, A, h1, h2, h3⟩ := (gy.2 ho.1).opn hu ho hj
    exact h2.2 ⟨by simp, fun _ => h3⟩ (by rintro ⟨-, rfl⟩; simp at h1)
  · rintro ⟨l, cs, as⟩ y - jx gx gy hb h' hy0 k
    obtain ⟨h5, h6, a, rfl⟩ := hb.eqs
    rcases gx with ⟨Y, e, rfl, h2, h3⟩ | ⟨rfl, Y, e, h1, h2, h3⟩
    · exact k (.inl ⟨Y, e, rfl, h2, h3⟩) fun hy => ty _ _ h' h5 hy (by simp)
    · cases Y with
      | nil =>
        obtain ⟨h0, rfl⟩ : rr l = e ∧ a = [] := by simpa using h1
        subst h0
        have hyl : y.l ≠ [] := fun h => by simpa using jx h
        obtain ⟨c, a, h7, -⟩ := gy.2 hyl
        have h8 : K (PB col) true ⟨l, [], [rr l]⟩ w := h3
        exact hC _ y c a h' (h8.brk fin_pf hb) ⟨rfl, rfl⟩ h5 hyl h7
      | cons y0 Y =>
        obtain ⟨-, rfl⟩ : rr l = y0 ∧ a = Y ++ [e] := by simpa using h1
        exact k (.inr ⟨rfl, Y, e, rfl, fun y hy => h2 y (by simp [hy]), h3⟩)
          fun hy => ty _ _ h' h5 hy (by simp)
  · rintro x ⟨l, cs, as⟩ _ _ _ _ gy hb _ k
    exact k ⟨fun h => absurd h hb.1, fun _ => (gy.2 hb.1).tail⟩ fun h => absurd h hb.1
  · intro x h1 hx gx gy k hk
    obtain ⟨k', h2⟩ := gy.1 rfl
    obtain ⟨p, A, -, h3, h4⟩ := Ra.start hk h2
    exact h3.2 ⟨by simp, fun _ => h4⟩ (ty _ _ h3.1 hx (by simp) gx.ne)
  · rintro s x y ⟨rfl, h1, -⟩ _ gx _ _ _ _
    exact absurd h1.2 gx.ne
  · subst h1
    exact ty _ _ h hx h2 gx.ne

/-- The pauses of the frozen game begin at any wanted pause in the last block of the active
game, and the others come after all those of the active game. -/
private def Rb (H : Fr) (l cs as : List ℕ) : Prop :=
  (cs ≠ [] → ∃ Y e c, cs = Y ++ [e] ∧ (∀ y ∈ Y, e < y) ∧ H l (e :: c) [] ∧ ∀ b ∈ c, b < e) ∧
    (cs = [] → ∀ i ∈ as, ∃ c a, H l c (i :: a) ∧ ∀ b ∈ a, ∀ t ∈ as, b < t)

private theorem Rb.read {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Rb H l cs as)
    (hc : CR ⟨l, cs, as⟩) : Al fun n => Rb H (n :: l) cs as := by
  by_cases h0 : cs = []
  · subst h0
    have h1 := h.2 rfl
    choose! c a h2 h3 using h1
    have h4 : ∀ i ∈ as, Al fun n => H (n :: l) (c i) (i :: a i) := fun i hi => by
      have hd : Dom [] as (c i) (i :: a i) := by
        refine ⟨fun b hb => ⟨i, hi, ?_⟩, fun h => by simp [h] at hi⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact le_rfl
        · exact (h3 i hi b hb i hi).le
      exact hH.rd _ _ _ (h2 i hi) (hd.cr hc)
    exact (Al.all as h4).mono fun n hn => ⟨fun h => absurd rfl h,
      fun _ i hi => ⟨c i, a i, hn i hi, h3 i hi⟩⟩
  · obtain ⟨Y, e, c, rfl, h1, h2, h3⟩ := h.1 h0
    have hd : Dom (Y ++ [e]) as (e :: c) [] := by
      refine ⟨by simp, fun _ => ⟨rfl, fun b hb => ⟨e, by simp, ?_⟩⟩⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_rfl
      · exact (h3 b hb).le
    exact (hH.rd _ _ _ h2 (hd.cr hc)).mono fun n hn =>
      ⟨fun _ => ⟨Y, e, c, rfl, h1, hn, h3⟩, fun h => absurd h h0⟩

private theorem Rb.opn {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Rb H l cs as)
    (ho : Opn ⟨l, cs, as⟩) {k : ℕ} {Φ : ℕ → List ℕ → Prop} (hk : Op k Φ) :
    ∃ p A, A.length = k ∧ Φ p A ∧ Rb H (p :: l) cs.tail A := by
  obtain ⟨h5, h6, h7, h8, c', h9⟩ := ho.eqs
  obtain ⟨Y, e, c, h0, h1, h2, h3⟩ := h.1 (by simp [h9])
  subst h0
  cases Y with
  | nil =>
    obtain ⟨rfl, rfl⟩ : e = nn l ∧ c' = [] := by simpa [eq_comm] using h9
    obtain ⟨j, h10⟩ := hH.op _ _ _ h2 ⟨h5, rfl, h7, h8, _, rfl⟩
    obtain ⟨p, A, h11, h12, h13⟩ := hk.cand h10
    exact ⟨p, A, h11, h12, fun h => absurd rfl h, fun _ i hi => ⟨_, h13 i hi⟩⟩
  | cons y Y =>
    obtain ⟨rfl, rfl⟩ : y = nn l ∧ Y ++ [e] = c' := by simpa using h9
    have h14 : e < nn l := h1 _ (by simp)
    have hc : CR ⟨l, e :: c, []⟩ := by
      refine ⟨h5, by simp, fun _ => ⟨h8, fun b hb => ?_⟩⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h14
      · exact (h3 b hb).trans h14
    obtain ⟨p, A, h11, h12, h13⟩ := hk.with (hH.rd _ _ _ h2 hc)
    exact ⟨p, A, h11, h12, fun _ => ⟨Y, e, c, rfl, fun y hy => h1 y (by simp [hy]), h13, h3⟩,
      fun h => by simp at h⟩

private theorem Rb.tail {H : Fr} {l cs as : List ℕ} (h : Rb H l cs as) : Rb H l cs as.tail := by
  refine ⟨h.1, fun h0 i hi => ?_⟩
  obtain ⟨c, a, h1, h2⟩ := h.2 h0 i (List.mem_of_mem_tail hi)
  exact ⟨c, a, h1, fun b hb t ht => h2 b hb t (List.mem_of_mem_tail ht)⟩

private theorem Rb.start {H : Fr} {k k' : ℕ} {Φ : ℕ → List ℕ → Prop} (h : Op k Φ)
    (h' : Op (k' + 1) fun p A => H [p] A []) :
    ∃ p A, A.length = k ∧ Φ p A ∧ Rb H [p] A [] := by
  cases k with
  | zero =>
    obtain ⟨p, A, h1, h2⟩ := h.ex
    obtain rfl : A = [] := List.eq_nil_of_length_eq_zero h1
    exact ⟨p, [], rfl, h2, fun h => absurd rfl h, by simp⟩
  | succ k =>
    obtain ⟨p, A, e, B, h1, -, h2, h3, h4, h5⟩ := h.lastfst h'
    exact ⟨p, A ++ [e], by simp [h1], h2, fun _ => ⟨A, e, B, rfl, h4, h3, h5⟩, by simp⟩

/-- The form of a second player whose pauses for the third player start in his last block. -/
private def Se (H : Fr) (l cs as : List ℕ) : Prop :=
  (l = [] → ∃ k, Op (k + 1) fun p A => H [p] A []) ∧ (l ≠ [] → Rb H l cs as)

/-- A session in which the second player has the form `Se`. -/
private theorem sessB {P : St} {C : Prop} {GX Hy : Fr} {JX : List ℕ → List ℕ → V → Prop}
    (hy : FG Hy)
    (rx : ∀ x y, L P true x y → x.l ≠ [] → JX x.cs x.as y → GX x.l x.cs x.as →
      CR x → Al fun n => GX (n :: x.l) x.cs x.as)
    (ox : ∀ x y, L P true x y → JX x.cs x.as y → GX x.l x.cs x.as → Opn x →
      ∀ j, (Op (j + 1) fun p A => L P true ⟨p :: x.l, x.cs.tail, A⟩ y ∧
        (GX (p :: x.l) x.cs.tail A → JX x.cs.tail A y → C)) → C)
    (bx : ∀ x y, L P true x y → JX x.cs x.as y → GX x.l x.cs x.as → Brk x →
      L P false ⟨x.l, x.cs, x.as.tail⟩ y → GX x.l x.cs x.as.tail)
    (bb : ∀ x y, L P false x y → x.l ≠ [] → GX x.l x.cs x.as → Brk y →
      L P true x ⟨y.l, y.cs, y.as.tail⟩ →
      (y.cs = [] → ∃ c a, Hy y.l c (rr y.l :: a) ∧ ∀ b ∈ a, ∀ t ∈ y.as.tail, b < t) →
      (JX x.cs x.as ⟨y.l, y.cs, y.as.tail⟩ → C) → C)
    (px : ∀ s x y, P s x y → GX x.l x.cs x.as → Se Hy y.l y.cs y.as → x.l ≠ [] →
      (s = true → JX x.cs x.as y) → C)
    {s : Bool} {x y : V} (h : L P s x y) (hx : x.l ≠ []) (hyl : y.l = [] → y = V0)
    (gx : GX x.l x.cs x.as) (gy : Se Hy y.l y.cs y.as) (jx : s = true → JX x.cs x.as y) : C := by
  refine sess (GX := GX) (GY := Se Hy) (JX := JX) (JY := fun _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hx hyl gx gy jx fun _ _ => trivial
  · intro x y h1 h2 h3 h4 _ h5
    exact rx x y h1 h2 h3 h4 h5
  · intro x y _ _ _ _ gy hc
    exact ((gy.2 hc.1).read hy hc).mono fun n h => ⟨by simp, fun _ => h⟩
  · intro x y h1 h2 h3 _ h4
    exact ox x y h1 h2 h3 h4
  · intro x y _ _ _ _ gy ho j hj
    obtain ⟨p, A, h1, h2, h3⟩ := (gy.2 ho.1).opn hy ho hj
    exact h2.2 ⟨by simp, fun _ => h3⟩ trivial
  · intro x y h1 h2 h3 _ h4 h5 _ k
    exact k (bx x y h1 h2 h3 h4 h5) fun _ => trivial
  · intro x y h1 h2 _ h3 gy h4 h5 k
    refine bb x y h1 h2 h3 h4 h5 (fun h6 => ?_)
      (k ⟨fun h => absurd h h4.1, fun _ => (gy.2 h4.1).tail⟩)
    obtain ⟨h10, -, a, h7⟩ := h4
    obtain ⟨c, a, h8, h9⟩ := (gy.2 h10).2 h6 (rr y.l) (by simp [h7])
    exact ⟨c, a, h8, fun b hb t ht => h9 b hb t (List.mem_of_mem_tail ht)⟩
  · intro x _ _ _ gy k hk
    obtain ⟨k', h2⟩ := gy.1 rfl
    obtain ⟨p, A, -, h3, h4⟩ := Rb.start hk h2
    exact h3.2 ⟨by simp, fun _ => h4⟩ trivial
  · intro s x y h1 _ h2 h3 h4 h5 _
    exact px s x y h1 h2 h3 h4 h5

private theorem brk_mk {l c a : List ℕ} (hl : l ≠ []) (h : 0 < rr l) : Brk ⟨l, c, rr l :: a⟩ :=
  ⟨hl, h, a, rfl⟩

/-! ### The first player finishes first -/

private abbrev PA (col : List ℕ → List ℕ → Prop) : St := Pf true (P0 col)

private theorem triA {col : List ℕ → List ℕ → Prop} (h : L (PA col) true V0 V0) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  have h' : K (PA col) true V0 V0 := h
  obtain ⟨k, hk⟩ := h'.start fin_pf
  have hF : ∀ s w, FG fun l c a => K (PA col) s ⟨l, c, a⟩ w := fun s w => K.fg fin_pf s w
  cases k with
  | zero =>
    obtain ⟨p, h1⟩ := Al.ex hk
    obtain ⟨l, h2, h3, -⟩ := solo2 (hF true V0) (hF true V0) _ _ [p] rfl rfl (by simp) h1 h1
    have h4 := (dn_out h3 h2).2.2
    have h5 := start0 h4 h2
    obtain ⟨q, h6, h7⟩ := (Al.and hk h5).ex
    exact endA (s := true) h6 (by simp) (fun _ => rfl) h7 ⟨fun _ => h5, fun h => absurd rfl h⟩
  | succ k =>
  obtain ⟨p, A, B, h1, -, h2, h3, h4⟩ := Op.after hk hk
  refine sessB (P := PA col) (GX := Ra fun l c a => K (PA col) true ⟨l, c, a⟩ V0)
    (Hy := fun l c a => K (PA col) true ⟨l, c, a⟩ V0) (JX := fun cs as _ => ¬ (cs = [] ∧ as = []))
    (hF true V0) ?_ ?_ ?_ ?_ ?_ h2 (by simp) (fun _ => rfl)
    ⟨B, [], h3, by simp, by simp, fun b hb t ht => h4 t ht b hb⟩
    ⟨fun _ => ⟨k, hk⟩, fun h => absurd rfl h⟩ (fun _ => by rintro ⟨rfl, -⟩; simp at h1)
  · intro x y _ _ jx gx hc
    exact gx.read (hF true V0) jx hc
  · intro x y _ _ gx ho j hj
    obtain ⟨p, A, h1, h2, h3⟩ := gx.opn (hF true V0) ho hj
    exact h2.2 h3 (by rintro ⟨-, rfl⟩; simp at h1)
  · intro x y _ _ gx _ _
    exact gx.tail
  · intro x y _ hx gx hb hL hcop k'
    have hty : D x ↔ D _ := typeA hL hx hb.1
    by_cases hd : D (⟨y.l, y.cs, y.as.tail⟩ : V)
    swap
    · exact k' fun h => hd (hty.1 h)
    have hdx := hty.2 hd
    obtain ⟨c, a, h5, -⟩ := hcop hd.1
    have h6 : L (PA col) false ⟨y.l, c, a⟩ V0 := h5.brk fin_pf (brk_mk hb.1 hb.2.1)
    have h7 : K (PA col) true ⟨x.l, [], []⟩ ⟨y.l, [], []⟩ := by
      rw [← hdx.eq, ← hd.eq]
      exact hL
    obtain ⟨cz, az, h8, -⟩ := gx
    -- the session of `x` and `z`
    refine sess (P := PA col) (GX := fun l _ _ => K (PA col) true ⟨l, [], []⟩ ⟨y.l, [], []⟩)
      (GY := Sf (fun l c' a' => K (PA col) false ⟨l, c', a'⟩ ⟨y.l, c, a⟩)
        (Ra fun l c' a' => K (PA col) false ⟨l, c', a'⟩ ⟨y.l, c, a⟩))
      (JX := fun _ _ _ => True) (JY := fun _ cs as => ¬ (cs = [] ∧ as = []))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (show L (PA col) true ⟨x.l, cz, az⟩ V0 from h8) hx (fun _ => rfl) h7
      ⟨fun _ => K.start fin_pf h6, fun h => absurd rfl h⟩ (fun _ => trivial) (by simp)
    · intro x y _ _ _ gx _ hc
      exact (hF true _).rd _ _ _ gx hc.cr0
    · intro x y _ _ jy _ gy hc
      exact ((gy.2 hc.1).read (hF false _) jy hc).mono fun n h => ⟨by simp, fun _ => h⟩
    · intro x y _ _ gx _ ho j hj
      obtain ⟨p, A, -, h1, h2⟩ := hj.with ((hF true _).rd _ _ _ gx ho.cr0)
      exact h1.2 h2 trivial
    · intro x y _ _ _ _ gy ho j hj
      obtain ⟨p, A, h1, h2, h3⟩ := (gy.2 ho.1).opn (hF false _) ho hj
      exact h2.2 ⟨by simp, fun _ => h3⟩ (by rintro ⟨-, rfl⟩; simp at h1)
    · intro x y _ _ gx _ hb h' _ k
      exact k gx fun hy => typeA h' hb.1 hy
    · intro x y _ _ _ _ gy hb _ k
      exact k ⟨fun h => absurd h hb.1, fun _ => (gy.2 hb.1).tail⟩ trivial
    · intro x _ hx _ gy k hk
      obtain ⟨k', h2⟩ := gy.1 rfl
      obtain ⟨p, A, -, h3, h4⟩ := Ra.start
        (H := fun l c' a' => K (PA col) false ⟨l, c', a'⟩ ⟨y.l, c, a⟩) hk h2
      exact h3.2 ⟨by simp, fun _ => h4⟩ (typeA h3.1 hx (by simp))
    · rintro s x z ⟨rfl, ⟨hx, h1, h2⟩, h3⟩ _ gx gz _ _ _
      have h4 : D z := ⟨h1, h2⟩
      have hx' : D x := hx.2.2.2
      have h9 := (dn_out gx ⟨hx.1, hx.2.1, hx.2.2.1, rfl, rfl⟩).2.2
      rw [← hx'.eq] at h9
      by_cases hz : z.l = []
      · have h10 : z = V0 := by rw [h4.eq, hz]; rfl
        subst h10
        exact endA h6 hb.1 (fun _ => rfl) h9
          ⟨fun _ => start0 h3 hx, fun h => absurd rfl h⟩
      · obtain ⟨c', a', h10, -⟩ := gz.2 hz
        refine endA (z := ⟨z.l, c', a'⟩) h10 hb.1 (fun h => absurd h hz) h9
          ⟨fun h => absurd h hz, fun _ => ?_⟩
        rw [← h4.eq]
        exact h3
  · rintro s x y ⟨rfl, h, -⟩ _ _ _ jx
    exact absurd h.1.2.2.2 (jx rfl)

/-! ### The second player finishes first: one block -/

/-- The session of `x` and `z` after `y` has no pause left for `x`, and the end. -/
private theorem sessXz {col : List ℕ → List ℕ → Prop} {yl cy ay : List ℕ} (hyl : yl ≠ [])
    {s : Bool} {x z : V} (h : L (PB col) s x z) (hx : x.l ≠ []) (hzl : z.l = [] → z = V0)
    (gx : Rl (fun l c a => L (PB col) true ⟨l, c, a⟩ ⟨yl, [], []⟩) x.l x.cs x.as)
    (gz : Sf (fun l c a => K (PB col) false ⟨l, c, a⟩ ⟨yl, cy, ay⟩)
      (Ra fun l c a => K (PB col) false ⟨l, c, a⟩ ⟨yl, cy, ay⟩) z.l z.cs z.as)
    (jx : s = true → z.l = [] → 2 ≤ x.as.length) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  refine sessX (K.fg fin_pf false _) (w := ⟨yl, [], []⟩) hyl ⟨rfl, rfl⟩ ?_ h hx hzl gx gz jx
  intro x z c a h1 h2 h3 h4 h5 h6
  have h7 : D z := (typeB h1 h4 h5).1 h3
  refine endB (y := ⟨yl, cy, ay⟩) (z := ⟨z.l, c, a⟩) h4 h3 h6 hyl (fun h => absurd h h5) h2
    ⟨fun h => absurd h h5, fun _ => ?_⟩
  rw [← h7.eq]
  exact h1

/-- The last pauses for both opponents coincide, the others for `z` come after those for `y`. -/
private def Rg (H : Fr) (l cs as : List ℕ) : Prop :=
  cs = [] ∧ ∃ Y Z e, as = Y ++ [e] ∧ H l [] (Z ++ [e]) ∧ (∀ y ∈ Y, ∀ z ∈ Z, z < y) ∧
    (∀ y ∈ Y, e < y) ∧ ∀ z ∈ Z, e < z

private theorem Rg.read {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Rg H l cs as)
    (h2 : 2 ≤ as.length) (hc : CR ⟨l, cs, as⟩) : Al fun n => Rg H (n :: l) cs as := by
  obtain ⟨rfl, Y, Z, e, rfl, h3, h4, h5, h6⟩ := h
  have hd : Dom [] (Y ++ [e]) [] (Z ++ [e]) := by
    refine ⟨fun b hb => ?_, by simp⟩
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Y (by rintro rfl; simp at h2)
      exact ⟨y, by simp [hy], (h4 y hy b hb).le⟩
    · exact ⟨b, by simp_all⟩
  exact (hH.rd _ _ _ h3 (hd.cr hc)).mono fun n h => ⟨rfl, Y, Z, e, rfl, h, h4, h5, h6⟩

private theorem Rg.tail {H : Fr} {l cs as : List ℕ} (h : Rg H l cs as)
    (h2 : 2 ≤ as.length) : Rg H l cs as.tail := by
  obtain ⟨rfl, Y, Z, e, rfl, h3, h4, h5, h6⟩ := h
  cases Y with
  | nil => simp at h2
  | cons y Y => exact ⟨rfl, Y, Z, e, rfl, h3, fun y hy => h4 y (by simp [hy]),
      fun y hy => h5 y (by simp [hy]), h6⟩

/-- The session of `x` and `y` in the last block of `x`, until `y` has no pause left for `x`. -/
private theorem sessG {col : List ℕ → List ℕ → Prop} {C : Prop} {Hx Hy : Fr} (hHx : FG Hx)
    (hHy : FG Hy)
    (hC : ∀ xl yl Z e c a, L (PB col) true ⟨xl, [], [e]⟩ ⟨yl, [], []⟩ → xl ≠ [] → yl ≠ [] →
      Hx xl [] (Z ++ [e]) → (∀ z ∈ Z, e < z) → Hy yl c (rr yl :: a) → 0 < rr yl → C)
    {s : Bool} {x y : V} (h : L (PB col) s x y) (hx : x.l ≠ []) (hyl : y.l = [] → y = V0)
    (gx : Rg Hx x.l x.cs x.as) (gy : Se Hy y.l y.cs y.as) (jx : s = true → 2 ≤ x.as.length) :
    C := by
  refine sessB (P := PB col) (GX := Rg Hx) (Hy := Hy) (JX := fun _ as _ => 2 ≤ as.length)
    hHy ?_ ?_ ?_ ?_ ?_ h hx hyl gx gy jx
  · intro x y _ _ jx gx hc
    exact gx.read hHx jx hc
  · intro x y _ _ gx ho
    obtain ⟨_, _, _, _, c, h1⟩ := ho
    simp [gx.1] at h1
  · intro x y _ jx gx _ _
    exact gx.tail jx
  · intro x y _ hx gx hb hL hcop k'
    have hty := typeB hL hx hb.1
    obtain ⟨xl, xc, xa⟩ := x
    obtain ⟨h0, Y, Z, e, h1, h3, h4, h5, h6⟩ := gx
    simp only at h0 h1
    subst h0 h1
    by_cases hd : D (⟨y.l, y.cs, y.as.tail⟩ : V)
    · have h7 := hty.2.1 hd
      obtain rfl : Y = [] := List.eq_nil_of_length_eq_zero (by simp at h7; simp [h7])
      obtain ⟨c, a, h8, -⟩ := hcop hd.1
      rw [hd.eq] at hL
      exact hC xl y.l Z e c a hL hx hb.1 h3 h6 h8 hb.2.1
    · refine k' ?_
      have h7 : (Y ++ [e]).length ≠ 1 := fun h => hd (hty.2.2 h rfl)
      change 2 ≤ (Y ++ [e]).length
      simp only [List.length_append, List.length_singleton] at h7 ⊢
      omega
  · rintro s x y ⟨rfl, h, -⟩ gx _ _ _
    obtain ⟨h0, Y, Z, e, h1, -⟩ := gx
    have := h.2.2
    simp [h1] at this

private theorem startB {col : List ℕ → List ℕ → Prop} {x : V} (h : L (PB col) false x V0)
    (hx : x.l ≠ []) (hd : D x) : Al fun p => K (PB col) false ⟨[p], [], []⟩ x := by
  have h : K (PB col) false V0 x := h
  obtain ⟨k, h⟩ := h.start fin_pf
  cases k with
  | zero => exact h
  | succ k =>
    obtain ⟨p, A, h1, h2⟩ := Op.ex h
    have h3 : A = [] := ((typeB h2 hx (by simp)).1 hd).1
    simp [h3] at h1

private theorem toOpen {col : List ℕ → List ℕ → Prop} {l : List ℕ} {c : ℕ}
    (h : L (PB col) true ⟨l, [c], []⟩ V0) (hl : l ≠ []) :
    ∃ l' j, Op (j + 1) fun p A => L (PB col) true ⟨p :: l', [], A⟩ V0 := by
  refine L.ind (R := fun s x y => s = true → x.cs = [c] → x.as = [] → x.l ≠ [] → y = V0 →
    ∃ l' j, Op (j + 1) fun p A => L (PB col) true ⟨p :: l', [], A⟩ V0) ?_ h rfl rfl rfl hl rfl
  rintro s ⟨l, cs, as⟩ y - h rfl h1 h2 h3 rfl
  simp only at h1 h2 h3
  subst h1 h2
  rcases h with h | h
  · exact absurd h.1 (by simp)
  rw [step_t] at h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
  · obtain ⟨n, h'⟩ := h'.ex
    exact h'.2 rfl rfl rfl (by simp) rfl
  · obtain ⟨-, -, a, h⟩ := h
    simp at h
  · exact ⟨l, j, EvL.mono h' fun q _ h => h.mono fun p h => h.1⟩
  · exact absurd h h3

private theorem toBrk {col : List ℕ → List ℕ → Prop} {l : List ℕ} {e : ℕ}
    (h : L (PB col) true ⟨l, [], [e]⟩ V0) (hl : l ≠ []) :
    ∃ l', l' ≠ [] ∧ L (PB col) false ⟨l', [], []⟩ V0 := by
  refine L.ind (R := fun s x y => s = true → x.cs = [] → x.as = [e] → x.l ≠ [] → y = V0 →
    ∃ l', l' ≠ [] ∧ L (PB col) false ⟨l', [], []⟩ V0) ?_ h rfl rfl rfl hl rfl
  rintro s ⟨l, cs, as⟩ y - h rfl h1 h2 h3 rfl
  simp only at h1 h2 h3
  subst h1 h2
  rcases h with h | h
  · exact absurd h.1 (by simp)
  rw [step_t] at h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
  · obtain ⟨n, h'⟩ := h'.ex
    exact h'.2 rfl rfl rfl (by simp) rfl
  · exact ⟨l, h3, h'.1⟩
  · obtain ⟨-, h, -⟩ := h
    simp at h
  · exact absurd h h3

private theorem triB1 {col : List ℕ → List ℕ → Prop}
    (hk : Op 1 fun p A => L (PB col) true ⟨[p], A, []⟩ V0) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  have hF : ∀ s w, FG fun l c a => K (PB col) s ⟨l, c, a⟩ w := fun s w => K.fg fin_pf s w
  obtain ⟨p, A, h1, h2⟩ := Op.ex hk
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h1
  obtain ⟨l, j, h3⟩ := toOpen h2 (by simp)
  obtain ⟨p, Y, Z, e, h4, h5, h6, h7, h8, h9, h10⟩ := Op.lastlast h3 h3
  cases j with
  | zero =>
    obtain rfl : Y = [] := List.eq_nil_of_length_eq_zero h4
    obtain ⟨l', h11, h12⟩ := toBrk h6 (by simp)
    have h13 := startB h12 h11 ⟨rfl, rfl⟩
    obtain ⟨p, A, -, h14, h15⟩ := Op.with hk h13
    exact endB (x := ⟨l', [], []⟩) h11 ⟨rfl, rfl⟩ h14 (by simp) (fun _ => rfl) h15
      ⟨fun _ => h13, fun h => absurd rfl h⟩
  | succ j =>
  have hHx : FG fun l c a => K (PB col) true ⟨l, c, a⟩ V0 ∧ 2 ≤ a.length := by
    refine ⟨fun l c a h hc => ((hF true V0).rd _ _ _ h.1 hc).mono fun n h' => ⟨h', h.2⟩, ?_⟩
    intro l c a h ho
    have := h.2
    simp [ho.eqs.2.1] at this
  refine sessG hHx (hF true V0) ?_ h6 (by simp) (fun _ => rfl)
    ⟨rfl, Y, Z, e, rfl, ⟨h7, by simp [h5]⟩, h8, h9, h10⟩
    ⟨fun _ => ⟨0, hk⟩, fun h => absurd rfl h⟩ (fun _ => by simp [h4])
  intro xl yl Z e c a h11 h12 h13 h14 h15 h16 h17
  have h18 : L (PB col) false ⟨yl, c, a⟩ V0 := h16.brk fin_pf (brk_mk h13 h17)
  exact sessXz (cy := c) (ay := a) (s := true) h13 (x := ⟨xl, [], Z ++ [e]⟩) (z := V0) h14.1 h12
    (fun _ => rfl) (.inr ⟨rfl, Z, e, rfl, h15, h11⟩)
    ⟨fun _ => K.start fin_pf h18, fun h => absurd rfl h⟩ fun _ _ => h14.2

/-! ### Markers -/

/-- Marker state: `s = true`, the first player has no pending pauses (`x.as = []`) and `κ` marked
blocks left, `y.l ≠ []`, `Y y.cs.length`, and the architect can force `PB col`. -/
private def Mk (col : List ℕ → List ℕ → Prop) (κ : ℕ) (Y : ℕ → Prop) : St := fun s x y =>
  s = true ∧ x.as = [] ∧ x.cs.length = κ ∧ y.l ≠ [] ∧ Y y.cs.length ∧ L (PB col) s x y

private theorem Mk.pb {col : List ℕ → List ℕ → Prop} {κ : ℕ} {Y : ℕ → Prop} {s : Bool} {x y : V}
    (h : L (Mk col κ Y) s x y) : L (PB col) s x y :=
  L.mono (fun _ _ _ h => h.2.2.2.2.2) h

private theorem Mk.fg {col : List ℕ → List ℕ → Prop} {κ : ℕ} {Y : ℕ → Prop} (s : Bool) (w : V)
    (hs : s = true → w.l = []) : FG fun l c a => K (Mk col κ Y) s ⟨l, c, a⟩ w := by
  have h0 : ∀ u, ¬ cond s (Mk col κ Y s u w) (Mk col κ Y s w u) := by
    intro u h
    cases s
    · exact absurd h.1 (by simp)
    · exact h.2.2.2.1 (hs rfl)
  constructor
  · intro l c a h hc
    rcases h.out with h | h | h | h | h
    · exact absurd h (h0 _)
    · exact h.2
    · exact absurd h.1 hc.x.2.1
    · exact absurd h.1 hc.x.2.2
    · exact absurd h.1 hc.1
  · intro l c a h hc
    rcases h.out with h | h | h | h | h
    · exact absurd h (h0 _)
    · exact absurd hc h.1.x.2.2
    · exact absurd h.1 hc.x.2
    · exact h.2
    · exact absurd h.1 hc.1

/-- Under the stated hypotheses, the architect can force reaching the marker (`L (Mk ...)`). -/
private theorem toM {col : List ℕ → List ℕ → Prop} {κ N : ℕ} {b : Prop} (hκ : κ ≠ 0) {s : Bool}
    {x y : V} (h : L (PB col) s x y) (hx : x.l ≠ [])
    (hc : κ < x.cs.length ∨ (x.cs.length = κ ∧ (x.as ≠ [] ∨ s = false ∨ y.l ≠ [])))
    (hy : (y.l ≠ [] ∧ y.cs.length ≤ N) ∨ b) : L (Mk col κ fun n => n ≤ N ∨ b) s x y := by
  refine L.ind (R := fun s x y => x.l ≠ [] →
    (κ < x.cs.length ∨ (x.cs.length = κ ∧ (x.as ≠ [] ∨ s = false ∨ y.l ≠ []))) →
    ((y.l ≠ [] ∧ y.cs.length ≤ N) ∨ b) → L (Mk col κ fun n => n ≤ N ∨ b) s x y) ?_ h hx hc hy
  clear h hx hc hy s x y
  rintro s x y hL (h | h) hx hc hy
  · exfalso
    obtain ⟨rfl, h, -⟩ := h
    have h1 := h.2.1
    simp [h1] at hc
    omega
  by_cases h0 : s = true ∧ x.as = [] ∧ x.cs.length = κ
  · obtain ⟨rfl, h1, h2⟩ := h0
    have h3 : y.l ≠ [] := by
      rcases hc with hc | ⟨-, hc | hc | hc⟩
      · omega
      · exact absurd h1 hc
      · simp at hc
      · exact hc
    exact L.mk (.inl ⟨rfl, h1, h2, h3, hy.imp_left And.right, hL⟩)
  apply L.mk
  right
  cases s
  · rw [step_f] at h ⊢
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
    · refine .inl ⟨h, h'.mono fun n h' => h'.2 hx ?_ ?_⟩
      · exact hc.imp_right fun h => ⟨h.1, .inr (.inl rfl)⟩
      · exact hy.imp_left fun h => ⟨by simp, h.2⟩
    · refine .inr (.inl ⟨h, h'.2 hx ?_ hy⟩)
      exact hc.imp_right fun h' => ⟨h'.1, .inr (.inr h.1)⟩
    · refine .inr (.inr (.inl ⟨h, j, h'.mono fun q _ h' => h'.mono fun p h' => h'.2 hx ?_ ?_⟩))
      · exact hc.imp_right fun h => ⟨h.1, .inr (.inl rfl)⟩
      · exact hy.imp_left fun h => ⟨by simp, by simp; omega⟩
    · refine .inr (.inr (.inr ⟨h, k, h'.mono fun q _ h' => h'.mono fun p h' => h'.2 hx ?_ ?_⟩))
      · exact hc.imp_right fun h => ⟨h.1, .inr (.inl rfl)⟩
      · exact .inr (hy.resolve_left fun h' => h'.1 h)
  · rw [step_t] at h ⊢
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
    · exact .inl ⟨h, h'.mono fun n h' => h'.2 (by simp) hc hy⟩
    · refine .inr (.inl ⟨h, h'.2 hx ?_ hy⟩)
      exact hc.imp_right fun h' => ⟨h'.1, .inr (.inl rfl)⟩
    · refine .inr (.inr (.inl ⟨h, j, h'.mono fun q hq h' => h'.mono fun p h' =>
        h'.2 (by simp) ?_ hy⟩))
      have h1 : κ < x.cs.length := by
        rcases hc with hc | hc
        · exact hc
        · exact absurd ⟨rfl, h.2.1, hc.1⟩ h0
      have h2 : q.map (p - ·) ≠ [] := by
        intro h
        simp [List.map_eq_nil_iff.1 h] at hq
      by_cases h3 : κ < x.cs.tail.length
      · exact .inl h3
      · refine .inr ⟨?_, .inl h2⟩
        simp only [List.length_tail] at h3 ⊢
        omega
    · exact absurd h hx

private theorem Mk.fst {col : List ℕ → List ℕ → Prop} {κ : ℕ} {Y : ℕ → Prop} {s : Bool} {x y : V}
    (h : L (Mk col κ Y) s x y) : x.l ≠ [] →
    κ ≤ x.cs.length ∧ (s = true → x.as = [] → x.cs.length = κ → Y y.cs.length) := by
  refine L.ind (R := fun s x y => x.l ≠ [] →
    κ ≤ x.cs.length ∧ (s = true → x.as = [] → x.cs.length = κ → Y y.cs.length)) ?_ h
  clear h s x y
  rintro s x y - (h | h) hx
  · exact ⟨h.2.2.1.ge, fun _ _ _ => h.2.2.2.2.1⟩
  cases s
  · refine ⟨?_, by simp⟩
    rw [step_f] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, j, h'⟩ | ⟨h, k, h'⟩
    · obtain ⟨n, h'⟩ := h'.ex
      exact (h'.2 hx).1
    · exact (h'.2 hx).1
    · obtain ⟨p, A, -, h'⟩ := Op.ex (Φ := fun p A => L (Mk col κ Y) false x
        ⟨p :: y.l, y.cs.tail, A⟩ ∧ (x.l ≠ [] → κ ≤ x.cs.length ∧ (false = true → x.as = [] →
          x.cs.length = κ → Y y.cs.tail.length))) h'
      exact (h'.2 hx).1
    · obtain ⟨p, A, -, h'⟩ := Op.ex (Φ := fun p A => L (Mk col κ Y) false x
        ⟨[p], A, []⟩ ∧ (x.l ≠ [] → κ ≤ x.cs.length ∧ (false = true → x.as = [] →
          x.cs.length = κ → Y A.length))) h'
      exact (h'.2 hx).1
  · rw [step_t] at h
    refine h.back hx (fun n h => h.2 (by simp)) (fun h1 h2 => ?_) fun p A _ h1 _ h2 => ?_
    · exact ⟨(h2.2 hx).1, fun _ h => absurd h h1⟩
    · have h3 := (h2.2 (by simp)).1
      have h4 := List.length_pos_of_ne_nil h1
      simp only [List.length_tail] at h3
      exact ⟨by omega, fun _ _ h => by omega⟩

private theorem Mk.snd {col : List ℕ → List ℕ → Prop} {κ q : ℕ} {Y : ℕ → Prop}
    (hY : ∀ n, Y n → q ≤ n) {s : Bool} {x y : V} (h : L (Mk col κ Y) s x y) : x.l ≠ [] →
    y.l ≠ [] → q ≤ y.cs.length ∧ (s = false → y.as = [] → q < y.cs.length) := by
  refine L.ind (R := fun s x y => x.l ≠ [] →
    y.l ≠ [] → q ≤ y.cs.length ∧ (s = false → y.as = [] → q < y.cs.length)) ?_ h
  clear h s x y
  rintro s x y - (h | h) hx hy
  · exact ⟨hY _ h.2.2.2.2.1, fun h' => absurd (h'.symm.trans h.1) (by simp)⟩
  cases s
  · rw [step_f] at h
    refine h.back hy (fun n h => h.2 hx (by simp)) (fun h1 h2 => ?_) fun p A _ h1 _ h2 => ?_
    · exact ⟨(h2.2 hx hy).1, fun _ h => absurd h h1⟩
    · have h3 := (h2.2 hx (by simp)).1
      have h4 := List.length_pos_of_ne_nil h1
      simp only [List.length_tail] at h3
      exact ⟨by omega, fun _ _ => by omega⟩
  · refine ⟨?_, by simp⟩
    rw [step_t] at h
    exact h.back hx (fun n h => (h.2 (by simp) hy).1) (fun _ h => (h.2 hx hy).1)
      fun p A _ _ _ h => (h.2 (by simp) hy).1

/-! ### Several blocks: the first session -/

/-- The last blocks for both opponents coincide, the others for `z` come after those for `y`. -/
private def Rc (H : Fr) (l cs : List ℕ) : Prop :=
  ∃ Y Z e, cs = Y ++ [e] ∧ H l (Z ++ [e]) [] ∧ (∀ y ∈ Y, ∀ z ∈ Z, z < y) ∧
    (∀ y ∈ Y, e < y) ∧ ∀ z ∈ Z, e < z

private theorem Rc.read {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Rc H l cs)
    (h2 : as ≠ [] ∨ 2 ≤ cs.length) (hc : CR ⟨l, cs, as⟩) : Al fun n => Rc H (n :: l) cs := by
  obtain ⟨Y, Z, e, rfl, h3, h4, h5, h6⟩ := h
  have hd : Dom (Y ++ [e]) as (Z ++ [e]) [] := by
    refine ⟨by simp, fun h => ⟨rfl, fun b hb => ?_⟩⟩
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Y (by rintro rfl; simp [h] at h2)
      exact ⟨y, by simp [hy], (h4 y hy b hb).le⟩
    · exact ⟨b, by simp_all⟩
  exact (hH.rd _ _ _ h3 (hd.cr hc)).mono fun n h => ⟨Y, Z, e, rfl, h, h4, h5, h6⟩

private theorem Rc.opn {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Rc H l cs)
    (h0 : as ≠ [] ∨ 2 ≤ cs.length)
    (ho : Opn ⟨l, cs, as⟩) {k : ℕ} {Φ : ℕ → List ℕ → Prop} (hk : Op k Φ) :
    ∃ p A, A.length = k ∧ Φ p A ∧ Rc H (p :: l) cs.tail := by
  obtain ⟨h5, h6, h7, h8, c', h9⟩ := ho.eqs
  have h0 := h0.resolve_left (by simp [h6])
  obtain ⟨Y, Z, e, rfl, h3, h4, h10, h11⟩ := h
  cases Y with
  | nil => simp at h0
  | cons y Y =>
    obtain ⟨rfl, rfl⟩ : y = nn l ∧ Y ++ [e] = c' := by simpa using h9
    have hc : CR ⟨l, Z ++ [e], []⟩ := by
      refine ⟨h5, by simp, fun _ => ⟨h8, fun b hb => ?_⟩⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact h4 _ (by simp) b hb
      · obtain rfl : b = e := by simpa using hb
        exact h10 _ (by simp)
    obtain ⟨p, A, h12, h13, h14⟩ := hk.with (hH.rd _ _ _ h3 hc)
    exact ⟨p, A, h12, h13, Y, Z, e, rfl, h14, fun y hy => h4 y (by simp [hy]),
      fun y hy => h10 y (by simp [hy]), h11⟩

private theorem Rc.one {H : Fr} {l cs : List ℕ} (h : Rc H l cs) (h1 : cs.length = 1) :
    ∃ Z e, cs = [e] ∧ H l (Z ++ [e]) [] ∧ ∀ z ∈ Z, e < z := by
  obtain ⟨Y, Z, e, rfl, h3, h4, h5, h6⟩ := h
  obtain rfl : Y = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
  exact ⟨Z, e, rfl, h3, h6⟩

private theorem Rc.pos {H : Fr} {l cs : List ℕ} (h : Rc H l cs) : 1 ≤ cs.length := by
  obtain ⟨Y, Z, e, rfl, -⟩ := h
  simp

/-- The last pauses for both opponents coincide, before or after the last block is opened. -/
private def Rm (H : Fr) (l cs as : List ℕ) : Prop :=
  (∃ Y e, cs = Y ++ [e] ∧ (∀ y ∈ Y, e < y) ∧ H l [e] []) ∨ Rg H l cs as

private theorem triB0 {col : List ℕ → List ℕ → Prop} {k : ℕ}
    (hk : Op (k + 2) fun p A => L (Mk col 1 (· = 0)) true ⟨[p], A, []⟩ V0) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  have hF : ∀ s w, FG fun l c a => K (PB col) s ⟨l, c, a⟩ w := fun s w => K.fg fin_pf s w
  have hk' : Op (k + 2) fun p A => L (PB col) true ⟨[p], A, []⟩ V0 :=
    hk.mono fun q _ h => h.mono fun p h => Mk.pb h
  obtain ⟨p, Y, Z, e, h4, h5, h6, h7, h8, h9, h10⟩ := Op.lastlast hk hk'
  let Hy : Fr := fun l c a => K (PB col) true ⟨l, c, a⟩ V0 ∧ (a = [] → 2 ≤ c.length) ∧
    (a ≠ [] → c ≠ [])
  have hHy : FG Hy := by
    refine ⟨fun l c a h hc => ((hF true V0).rd _ _ _ h.1 hc).mono fun n h' => ⟨h', h.2⟩, ?_⟩
    intro l c a h ho
    obtain ⟨j, h1⟩ := (hF true V0).op _ _ _ h.1 ho
    refine ⟨j, h1.mono fun q hq h1 => h1.mono fun p h1 => ⟨h1, fun h2 => ?_, fun _ => ?_⟩⟩
    · simp [List.map_eq_nil_iff.1 h2] at hq
    · have h2 := h.2.1 ho.eqs.2.1
      intro h3
      have h4 := congrArg List.length h3
      simp only [List.length_tail, List.length_nil] at h4
      omega
  -- the first session of `x` and `y`
  refine sessB (P := Mk col 1 (· = 0)) (GX := fun l cs _ => Rc Hy l cs) (Hy := Hy)
    (JX := fun cs as _ => as ≠ [] ∨ 2 ≤ cs.length)
    hHy ?_ ?_ ?_ ?_ ?_ h6 (by simp) (fun _ => rfl)
    ⟨Y, Z, e, rfl, ⟨h7, fun _ => by simp [h5], fun h => absurd rfl h⟩, h8, h9, h10⟩
    ⟨fun _ => ⟨k + 1, hk'.mono fun q hq h => h.mono fun p h => ⟨h, fun _ => by simp [hq],
      fun h => absurd rfl h⟩⟩, fun h => absurd rfl h⟩ (fun _ => .inr (by simp [h4]))
  · intro x y _ _ jx gx hc
    exact gx.read hHy jx hc
  · intro x y _ jx gx ho j hj
    obtain ⟨p, A, h1, h2, h3⟩ := gx.opn hHy jx ho hj
    exact h2.2 h3 (.inl (by rintro rfl; simp at h1))
  · intro x y _ _ gx _ _
    exact gx
  swap
  · rintro s x y ⟨rfl, h1, h2, -⟩ _ _ _ jx
    have h3 := jx rfl
    simp [h1, h2] at h3
  intro x y _ hx gx hb hL hcop k'
  by_cases hM : x.as = [] ∧ x.cs.length = 1
  swap
  · refine k' ?_
    have h1 := gx.pos
    by_cases h2 : x.as = []
    · have h3 : x.cs.length ≠ 1 := fun h => hM ⟨h2, h⟩
      exact .inr (by omega)
    · exact .inl h2
  have hycs : y.cs = [] := List.eq_nil_of_length_eq_zero ((Mk.fst hL hx).2 rfl hM.1 hM.2)
  obtain ⟨c, a, ⟨h11, -, h12⟩, h13⟩ := hcop hycs
  have hc : c ≠ [] := h12 (by simp)
  have hyl := hb.1
  have h14 : L (PB col) false ⟨y.l, c, a⟩ V0 := h11.brk fin_pf (brk_mk hb.1 hb.2.1)
  obtain ⟨Z, e, h15, ⟨h16, h20, -⟩, h17⟩ := gx.one hM.2
  have hL := Mk.pb hL
  obtain ⟨xl, xc, xa⟩ := x
  obtain ⟨yl, yc, ya⟩ := y
  obtain ⟨hM, -⟩ := hM
  simp only at hM hycs h15 h16 h13 h14 hx hyl
  subst hM hycs h15
  clear k' hcop h11 h12 hb gx hHy h4 h5 h6 h7 h8 h9 h10 hk hk'
  -- the session of `x` and `z`
  have hst : ∃ k, Op (k + 1) fun p A => K (PB col) false ⟨[p], A, []⟩ ⟨yl, c, a⟩ := by
    have h14 : K (PB col) false V0 ⟨yl, c, a⟩ := h14
    obtain ⟨k, h⟩ := h14.start fin_pf
    cases k with
    | zero =>
      obtain ⟨p, A, h1, h2⟩ := Op.ex h
      obtain rfl : A = [] := List.eq_nil_of_length_eq_zero h1
      exact absurd ((typeB h2 hyl (by simp)).2 ⟨rfl, rfl⟩).1 hc
    | succ k => exact ⟨k, h⟩
  have two : ∀ l as z, L (PB col) true ⟨l, [], as⟩ z → l ≠ [] → as ≠ [] →
      (z.l ≠ [] → ¬ D z) → z.l ≠ [] → 2 ≤ as.length := by
    intro l as z h1 h2 h3 h4 h5
    have h6 : as.length ≠ 1 := fun h => h4 h5 ((typeB h1 h2 h5).2.2 h rfl)
    have h7 := List.length_pos_of_ne_nil h3
    omega
  refine sessB (P := PB col) (GX := Rm fun l c a => K (PB col) true ⟨l, c, a⟩ ⟨yl, [], ya.tail⟩)
    (Hy := fun l c' a' => K (PB col) false ⟨l, c', a'⟩ ⟨yl, c, a⟩)
    (JX := fun cs as z => (z.l = [] → cs ≠ [] ∧ (as = [] → 2 ≤ cs.length)) ∧ (z.l ≠ [] → ¬ D z))
    (s := true) (x := ⟨xl, Z ++ [e], []⟩) (y := V0)
    (hF false _) ?_ ?_ ?_ ?_ ?_ h16 hx (fun _ => rfl) (.inl ⟨Z, e, rfl, h17, hL⟩)
    ⟨fun _ => hst, fun h => absurd rfl h⟩ ?_
  · rintro ⟨l, cs, as⟩ z h1 h2 jx (⟨Y, e, rfl, h3, h4⟩ | gx) hc
    · have hd : Dom (Y ++ [e]) as [e] [] :=
        ⟨by simp, fun _ => ⟨rfl, fun b hb => ⟨b, by simp_all⟩⟩⟩
      exact ((hF true _).rd _ _ _ h4 (hd.cr hc)).mono fun n h => .inl ⟨Y, e, rfl, h3, h⟩
    · have h3 := gx
      obtain ⟨rfl, Y, Z, e, rfl, -⟩ := h3
      have hz : z.l ≠ [] := fun h => (jx.1 h).1 rfl
      exact (gx.read (hF true _) (two l _ z h1 h2 (by simp) jx.2 hz) hc).mono fun n h => .inr h
  · rintro ⟨l, cs, as⟩ z h1 jx gx ho j hj
    obtain ⟨h5, rfl, h7, h8, c, rfl⟩ := ho.eqs
    rcases gx with ⟨Y, e, h0, h2, h3⟩ | gx
    swap
    · exact absurd gx.1 (by simp)
    cases Y with
    | nil =>
      obtain ⟨rfl, rfl⟩ : nn l = e ∧ c = [] := by simpa using h0
      have hz : z.l ≠ [] := fun h => by simpa using (jx.1 h).2 rfl
      obtain ⟨j', h4⟩ := (hF true _).op _ _ _ h3 ⟨h5, rfl, h7, h8, _, rfl⟩
      obtain ⟨p, Y', Z, e, -, -, h9, h10, h12, h13, h14⟩ := hj.lastlast h4
      exact h9.2 (.inr ⟨rfl, Y', Z, e, rfl, h10, h12, h13, h14⟩) ⟨fun h => absurd h hz, jx.2⟩
    | cons y0 Y =>
      obtain ⟨rfl, rfl⟩ : nn l = y0 ∧ c = Y ++ [e] := by simpa using h0
      have hc : CR ⟨l, [e], []⟩ := ⟨h5, by simp, fun _ => ⟨h8, by simpa using h2 _ (by simp)⟩⟩
      obtain ⟨p, A, h11, h9, h10⟩ := hj.with ((hF true _).rd _ _ _ h3 hc)
      exact h9.2 (.inl ⟨Y, e, rfl, fun y hy => h2 y (by simp [hy]), h10⟩)
        ⟨fun _ => ⟨by simp, fun h => by simp [h] at h11⟩, jx.2⟩
  · rintro ⟨l, cs, as⟩ z h1 jx (⟨Y, e, rfl, h3, h4⟩ | gx) hb _
    · exact .inl ⟨Y, e, rfl, h3, h4⟩
    · have h3 := gx
      obtain ⟨rfl, Y, Z, e, rfl, -⟩ := h3
      have hz : z.l ≠ [] := fun h => (jx.1 h).1 rfl
      exact .inr (gx.tail (two l _ z h1 hb.1 (by simp) jx.2 hz))
  · intro x z _ hx gx hb hL' hcop k'
    by_cases hd : D (⟨z.l, z.cs, z.as.tail⟩ : V)
    swap
    · exact k' ⟨fun h => absurd h hb.1, fun _ => hd⟩
    obtain ⟨c', a', h18, -⟩ := hcop hd.1
    have h19 : L (PB col) true ⟨yl, c, a⟩ ⟨z.l, c', a'⟩ := h18.brk fin_pf (brk_mk hb.1 hb.2.1)
    have hty := (typeB hL' hx hb.1).2.1 hd
    rw [hd.eq] at hL'
    -- the rest of the session of `x` and `y`
    have main : ∀ cx ax, L (PB col) true ⟨x.l, cx, ax⟩ ⟨yl, [], ya.tail⟩ →
        Rl (fun l c a => L (PB col) true ⟨l, c, a⟩ ⟨z.l, [], []⟩) x.l cx ax →
        ∃ x y z, col x y ∧ col y z ∧ col x z := by
      intro cx ax h20 h21
      refine sessX (Hu := fun l c a => K (PB col) true ⟨l, c, a⟩ ⟨z.l, c', a'⟩)
        (s := true) (x := ⟨x.l, cx, ax⟩) (u := ⟨yl, [], ya.tail⟩)
        (hF true _) (w := ⟨z.l, [], []⟩) hb.1 ⟨rfl, rfl⟩ ?_ h20 hx (fun h => absurd h hyl) h21
        ⟨fun h => absurd h hyl, fun _ => ⟨c, a, h19, fun _ => rfl, h13, by simp⟩⟩
        fun _ h => absurd h hyl
      intro x u c2 a2 h22 h23 h24 h25 h26 h27
      have h28 : D u := (typeB h22 h25 h26).1 h24
      refine endB (y := ⟨u.l, c2, a2⟩) (z := ⟨z.l, c', a'⟩) h25 h24 h27 h26
        (fun h => absurd h hb.1) ?_ ⟨fun h => absurd h hb.1, fun _ => h23⟩
      rw [← h28.eq]
      exact h22
    obtain ⟨xl, xc, xa⟩ := x
    simp only at hty
    rcases gx with ⟨Y, e, h0, h3, h4⟩ | ⟨h0, Y, Z, e, h1, h3, h4, h5, h6⟩
    · simp only at h0
      subst h0
      simp only [List.length_append, List.length_singleton] at hty
      obtain rfl : Y = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : xa = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact main [e] [] h4 (.inl ⟨[], e, rfl, by simp, hL'⟩)
    · simp only at h0 h1
      subst h0 h1
      simp only [List.length_append, List.length_singleton] at hty
      obtain rfl : Y = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact main [] (Z ++ [e]) h3 (.inr ⟨rfl, Z, e, rfl, h6, hL'⟩)
  · rintro s x z ⟨rfl, h1, -⟩ (⟨Y, e, h0, -⟩ | ⟨-, Y, Z, e, h0, -⟩) _ _ _
    · have h2 := h1.2.1
      simp [h0] at h2
    · have h2 := h1.2.2
      simp [h0] at h2
  · intro _
    exact ⟨fun _ => ⟨by simp, fun _ => h20 rfl⟩, fun h => absurd rfl h⟩

/-! ### Several blocks: the second player opens a block later -/

private theorem Op.andAl {k : ℕ} {Φ : ℕ → List ℕ → Prop} {ψ : ℕ → Prop} (h : Op k Φ)
    (h' : Al ψ) : Op k fun p A => Φ p A ∧ ψ p :=
  h.mono fun _ _ h => h.and h'

/-- The pauses of the frozen game begin at any wanted pause `i` before the last block `e` of the
active game; the others in the same block follow at once, and the next ones are in `e`. -/
private def Ri (H : Fr) (l cs as : List ℕ) : Prop :=
  cs = [] ∨ ∃ Y e, cs = Y ++ [e] ∧ Y.Pairwise (· > ·) ∧ (∀ y ∈ Y, e < y) ∧
    (∀ i ∈ Y, ∃ c, H l (i :: e :: c) [] ∧ ∀ b ∈ c, b < e) ∧ as.Pairwise (· > ·) ∧
    ∀ i ∈ as, ∃ c a, H l (e :: c) (i :: a) ∧ (∀ b ∈ c, b < e) ∧
      ∀ b ∈ a, b < i ∧ ∀ t ∈ as, t < i → t < b

private theorem Ri.read {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Ri H l cs as)
    (hc : CR ⟨l, cs, as⟩) : Al fun n => Ri H (n :: l) cs as := by
  rcases h with rfl | ⟨Y, e, rfl, h1, h2, h3, h4, h5⟩
  · exact al_true fun _ => .inl rfl
  choose! c h6 h7 using h3
  choose! d a h8 h9 h10 using h5
  have h11 : ∀ i ∈ Y, Al fun n => H (n :: l) (i :: e :: c i) [] := fun i hi => by
    have hd : Dom (Y ++ [e]) as (i :: e :: c i) [] := by
      refine ⟨by simp, fun _ => ⟨rfl, fun b hb => ?_⟩⟩
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact ⟨b, by simp [hi], le_rfl⟩
      · exact ⟨b, by simp, le_rfl⟩
      · exact ⟨e, by simp, (h7 i hi b hb).le⟩
    exact hH.rd _ _ _ (h6 i hi) (hd.cr hc)
  have h12 : ∀ i ∈ as, Al fun n => H (n :: l) (e :: d i) (i :: a i) := fun i hi => by
    have hd : Dom (Y ++ [e]) as (e :: d i) (i :: a i) := by
      refine ⟨fun b hb => ⟨i, hi, ?_⟩, fun h => by simp [h] at hi⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_rfl
      · exact (h10 i hi b hb).1.le
    exact hH.rd _ _ _ (h8 i hi) (hd.cr hc)
  exact ((Al.all Y h11).and (Al.all as h12)).mono fun n hn => .inr ⟨Y, e, rfl, h1, h2,
    fun i hi => ⟨c i, hn.1 i hi, h7 i hi⟩, h4,
    fun i hi => ⟨d i, a i, hn.2 i hi, h9 i hi, h10 i hi⟩⟩

private theorem Ri.opn {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Ri H l cs as)
    (ho : Opn ⟨l, cs, as⟩) {k : ℕ} {Φ : ℕ → List ℕ → Prop} (hk : Op k Φ) :
    ∃ p A, A.length = k ∧ Φ p A ∧ Ri H (p :: l) cs.tail A := by
  obtain ⟨h5, h6, h7, h8, c', h9⟩ := ho.eqs
  rcases h with rfl | ⟨Y, e, h0, h1, h2, h3, h4, -⟩
  · simp at h9
  subst h0
  cases Y with
  | nil =>
    obtain ⟨p, A, h10, h11⟩ := hk.ex
    exact ⟨p, A, h10, h11, .inl rfl⟩
  | cons y Y =>
    obtain ⟨rfl, rfl⟩ : y = nn l ∧ Y ++ [e] = c' := by simpa using h9
    obtain ⟨h1', h1⟩ := List.pairwise_cons.1 h1
    obtain ⟨c0, h12, h13⟩ := h3 (nn l) (by simp)
    choose! c h14 h15 using fun i hi => h3 i (List.mem_cons_of_mem _ hi)
    have h16 : ∀ i ∈ Y, Al fun n => H (n :: l) (i :: e :: c i) [] := fun i hi => by
      have hc : CR ⟨l, i :: e :: c i, []⟩ := by
        have h17 : i < nn l := h1' i hi
        have h18 := h2 i (by simp [hi])
        refine ⟨h5, by simp, fun _ => ⟨h8, fun b hb => ?_⟩⟩
        change b < nn l
        simp only [List.mem_cons] at hb
        rcases hb with rfl | rfl | hb
        · exact h17
        · omega
        · have := h15 i hi b hb
          omega
      exact hH.rd _ _ _ (h14 i hi) hc
    obtain ⟨j, h19⟩ := hH.op _ _ _ h12 ⟨h5, rfl, h7, h8, _, rfl⟩
    obtain ⟨p, A, h20, ⟨h21, h22⟩, h23, h24⟩ := (hk.andAl (Al.all Y h16)).candIn h19
    refine ⟨p, A, h20, h21, .inr ⟨Y, e, rfl, h1, fun y hy => h2 y (by simp [hy]),
      fun i hi => ⟨c i, h22 i hi, h15 i hi⟩, h23, fun i hi => ?_⟩⟩
    obtain ⟨B, h25, h26⟩ := h24 i hi
    exact ⟨c0, B, h25, h13, h26⟩

private theorem Ri.tail {H : Fr} {l cs as : List ℕ} (h : Ri H l cs as) : Ri H l cs as.tail := by
  rcases h with rfl | ⟨Y, e, rfl, h1, h2, h3, h4, h5⟩
  · exact .inl rfl
  refine .inr ⟨Y, e, rfl, h1, h2, h3, h4.sublist (List.tail_sublist _), fun i hi => ?_⟩
  obtain ⟨c, a, h6, h7, h8⟩ := h5 i (List.mem_of_mem_tail hi)
  exact ⟨c, a, h6, h7, fun b hb => ⟨(h8 b hb).1, fun t ht => (h8 b hb).2 t
    (List.mem_of_mem_tail ht)⟩⟩

private theorem Ri.start {H : Fr} {k k' : ℕ} {Φ : ℕ → List ℕ → Prop} (h : Op k Φ)
    (h' : Op (k' + 2) fun p A => H [p] A []) :
    ∃ p A, A.length = k ∧ Φ p A ∧ Ri H [p] A [] := by
  cases k with
  | zero =>
    obtain ⟨p, A, h1, h2⟩ := h.ex
    exact ⟨p, A, h1, h2, .inl (List.eq_nil_of_length_eq_zero h1)⟩
  | succ k =>
    obtain ⟨p, A, e, h1, h2, h3, h4, h5⟩ := h.candLast h'
    exact ⟨p, A ++ [e], by simp [h1], h2, .inr ⟨A, e, rfl, h3, h4, h5, by simp, by simp⟩⟩

/-- The `p` blocks of the frozen game after the last block `e` of the active game come last; `e`
is a common block, and the other blocks of the frozen game lie just before `e`. -/
private def Rz (H : Fr) (p : ℕ) (l cs : List ℕ) : Prop :=
  ∃ Y e A B, cs = Y ++ [e] ∧ H l (A ++ e :: B) [] ∧ B.length = p ∧ (∀ y ∈ Y, ∀ a ∈ A, a < y) ∧
    (∀ y ∈ Y, e < y) ∧ (∀ a ∈ A, e < a) ∧ ∀ b ∈ B, b < e

private theorem Rz.cr {H : Fr} {p : ℕ} {l cs as : List ℕ} (hH : FG H) (h : Rz H p l cs)
    (h2 : as = [] → 2 ≤ cs.length) (hc : CR ⟨l, cs, as⟩) : Al fun n => Rz H p (n :: l) cs := by
  obtain ⟨Y, e, A, B, rfl, h3, h4, h5, h6, h7, h8⟩ := h
  have hd : Dom (Y ++ [e]) as (A ++ e :: B) [] := by
    refine ⟨by simp, fun h => ⟨rfl, fun b hb => ?_⟩⟩
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Y (by rintro rfl; simp [h] at h2)
      exact ⟨y, by simp [hy], (h5 y hy b hb).le⟩
    · exact ⟨b, by simp, le_rfl⟩
    · exact ⟨e, by simp, (h8 b hb).le⟩
  exact (hH.rd _ _ _ h3 (hd.cr hc)).mono fun n h => ⟨Y, e, A, B, rfl, h, h4, h5, h6, h7, h8⟩

private theorem Rz.opn {H : Fr} {q : ℕ} (hH : FG H) {l cs as : List ℕ} (h : Rz H q l cs)
    (h0 : as = [] → 2 ≤ cs.length)
    (ho : Opn ⟨l, cs, as⟩) {k : ℕ} {Φ : ℕ → List ℕ → Prop} (hk : Op k Φ) :
    ∃ p A, A.length = k ∧ Φ p A ∧ Rz H q (p :: l) cs.tail := by
  obtain ⟨h5, h6, h7, h8, c', h9⟩ := ho.eqs
  have h0 := h0 h6
  obtain ⟨Y, e, A, B, rfl, h3, h4, h10, h11, h12, h13⟩ := h
  cases Y with
  | nil => simp at h0
  | cons y Y =>
    obtain ⟨rfl, rfl⟩ : y = nn l ∧ Y ++ [e] = c' := by simpa using h9
    have he : e < nn l := h11 _ (by simp)
    have hc : CR ⟨l, A ++ e :: B, []⟩ := by
      refine ⟨h5, by simp, fun _ => ⟨h8, fun b hb => ?_⟩⟩
      simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact h10 _ (by simp) b hb
      · exact he
      · exact (h13 b hb).trans he
    obtain ⟨p, C, h14, h15, h16⟩ := hk.with (hH.rd _ _ _ h3 hc)
    exact ⟨p, C, h14, h15, Y, e, A, B, rfl, h16, h4, fun y hy => h10 y (by simp [hy]),
      fun y hy => h11 y (by simp [hy]), h12, h13⟩

private theorem Rz.pos {H : Fr} {p : ℕ} {l cs : List ℕ} (h : Rz H p l cs) : 1 ≤ cs.length := by
  obtain ⟨Y, e, A, B, rfl, -⟩ := h
  simp

/-- The last block is common to both games; in it the pauses of the frozen game begin at any
wanted pause of the active game but the last, which is the last one for both. -/
private def Rx (H : Fr) (l cs as : List ℕ) : Prop :=
  (∃ e, cs = [e] ∧ as = [] ∧ H l [e] []) ∨
    (cs = [] ∧ ∃ A e, as = A ++ [e] ∧ A.Pairwise (· > ·) ∧ (∀ a ∈ A, e < a) ∧
      ∀ i ∈ A, ∃ B, H l [] (i :: (B ++ [e])) ∧
        ∀ b ∈ B, b < i ∧ e < b ∧ ∀ a ∈ A, a < i → a < b)

private theorem Rx.read {H : Fr} (hH : FG H) {l cs as : List ℕ} (h : Rx H l cs as)
    (hc : CR ⟨l, cs, as⟩) : Al fun n => Rx H (n :: l) cs as := by
  rcases h with ⟨e, rfl, rfl, h⟩ | ⟨rfl, A, e, rfl, h1, h2, h3⟩
  · exact (hH.rd _ _ _ h hc).mono fun n h => .inl ⟨e, rfl, rfl, h⟩
  choose! B h4 h5 using h3
  have h6 : ∀ i ∈ A, Al fun n => H (n :: l) [] (i :: (B i ++ [e])) := fun i hi => by
    have hd : Dom [] (A ++ [e]) [] (i :: (B i ++ [e])) := by
      refine ⟨fun b hb => ?_, by simp⟩
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | hb | rfl
      · exact ⟨b, by simp [hi], le_rfl⟩
      · exact ⟨i, by simp [hi], (h5 i hi b hb).1.le⟩
      · exact ⟨b, by simp, le_rfl⟩
    exact hH.rd _ _ _ (h4 i hi) (hd.cr hc)
  exact (Al.all A h6).mono fun n hn =>
    .inr ⟨rfl, A, e, rfl, h1, h2, fun i hi => ⟨B i, hn i hi, h5 i hi⟩⟩

/-- The active player has only the pauses `as` left in the open block, and those of the frozen
game follow. -/
private def Rt (H : Fr) (c0 cf af : List ℕ) (l cs as : List ℕ) : Prop :=
  cs = c0 ∧ H l cf af ∧ ∀ b ∈ af, ∀ t ∈ as, b < t

/-- The pauses of the frozen game start in the block after which `p` blocks remain, at any wanted
pause of the active game, and follow each other at once. -/
private def Rh (H : Fr) (p : ℕ) (l cs as : List ℕ) : Prop :=
  (∃ A e B, cs = A ++ e :: B ∧ B.length = p ∧ (∀ a ∈ A, e < a) ∧ H l [e] []) ∨
    (cs.length = p ∧ as.Pairwise (· > ·) ∧
      ∀ i ∈ as, ∃ a, H l [] (i :: a) ∧ ∀ b ∈ a, b < i ∧ ∀ t ∈ as, t < i → t < b)

private theorem Rh.read {H : Fr} (hH : FG H) {p : ℕ} {l cs as : List ℕ} (h : Rh H p l cs as)
    (hc : CR ⟨l, cs, as⟩) : Al fun n => Rh H p (n :: l) cs as := by
  rcases h with ⟨A, e, B, rfl, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hd : Dom (A ++ e :: B) as [e] [] := ⟨by simp, fun _ => ⟨rfl, fun b hb => ⟨b, by simp_all⟩⟩⟩
    exact (hH.rd _ _ _ h3 (hd.cr hc)).mono fun n h => .inl ⟨A, e, B, rfl, h1, h2, h⟩
  choose! a h4 h5 using h3
  have h6 : ∀ i ∈ as, Al fun n => H (n :: l) [] (i :: a i) := fun i hi => by
    have hd : Dom cs as [] (i :: a i) := by
      refine ⟨fun b hb => ⟨i, hi, ?_⟩, fun h => by simp [h] at hi⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_rfl
      · exact (h5 i hi b hb).1.le
    exact hH.rd _ _ _ (h4 i hi) (hd.cr hc)
  exact (Al.all as h6).mono fun n hn => .inr ⟨h1, h2, fun i hi => ⟨a i, hn i hi, h5 i hi⟩⟩

private theorem Rh.opn {H : Fr} (hH : FG H) {q : ℕ} {l cs as : List ℕ} (h : Rh H q l cs as)
    (h0 : q ≤ cs.tail.length)
    (ho : Opn ⟨l, cs, as⟩) {k : ℕ} {Φ : ℕ → List ℕ → Prop} (hk : Op k Φ) :
    ∃ p A, A.length = k ∧ Φ p A ∧ Rh H q (p :: l) cs.tail A := by
  obtain ⟨h5, h6, h7, h8, c', h9⟩ := ho.eqs
  rcases h with ⟨A, e, B, h1, h2, h3, h4⟩ | ⟨h1, -⟩
  swap
  · subst h9
    simp only [List.tail_cons, List.length_cons] at h0 h1
    omega
  subst h1
  cases A with
  | nil =>
    obtain ⟨rfl, rfl⟩ : e = nn l ∧ B = c' := by simpa using h9
    obtain ⟨j, h10⟩ := hH.op _ _ _ h4 ⟨h5, rfl, h7, h8, _, rfl⟩
    obtain ⟨p, A, h11, h12, h13, h14⟩ := hk.candIn h10
    exact ⟨p, A, h11, h12, .inr ⟨h2, h13, h14⟩⟩
  | cons y Y =>
    obtain ⟨rfl, rfl⟩ : y = nn l ∧ Y ++ e :: B = c' := by simpa using h9
    have hc : CR ⟨l, [e], []⟩ := ⟨h5, by simp, fun _ => ⟨h8, by simpa using h3 _ (by simp)⟩⟩
    obtain ⟨p, A, h11, h12, h13⟩ := hk.with (hH.rd _ _ _ h4 hc)
    exact ⟨p, A, h11, h12, .inl ⟨Y, e, B, rfl, h2, fun y hy => h3 y (by simp [hy]), h13⟩⟩

private theorem Rh.tail {H : Fr} {q : ℕ} {l cs as : List ℕ} (h : Rh H q l cs as) :
    Rh H q l cs as.tail := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .inl h
  refine .inr ⟨h1, h2.sublist (List.tail_sublist _), fun i hi => ?_⟩
  obtain ⟨a, h6, h8⟩ := h3 i (List.mem_of_mem_tail hi)
  exact ⟨a, h6, fun b hb => ⟨(h8 b hb).1, fun t ht => (h8 b hb).2 t (List.mem_of_mem_tail ht)⟩⟩

/-- After `z` has started its last block for `x`: the sessions `(x, y)`, `(x, z)`, `(y, z)`. -/
private theorem bp4 {col : List ℕ → List ℕ → Prop} {xl yl zl A B Y c a1 a cz az : List ℕ}
    {e e1 : ℕ} (hx : xl ≠ []) (hy : yl ≠ []) (hz : zl ≠ [])
    (h1 : L (PB col) false ⟨xl, [], B ++ [e1]⟩ ⟨yl, Y ++ [e], a1⟩)
    (h2 : L (PB col) true ⟨xl, [], A ++ [e1]⟩ ⟨zl, [], a⟩)
    (h3 : L (PB col) true ⟨yl, e :: c, []⟩ ⟨zl, cz, az⟩)
    (hBA : ∀ b ∈ B, ∀ t ∈ A, t < b) (hB : ∀ b ∈ B, e1 < b) (hA : ∀ b ∈ A, e1 < b)
    (hY : ∀ y ∈ Y, e < y) (hc : ∀ b ∈ c, b < e) (ha : ∀ b ∈ az, ∀ t ∈ a, b < t) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  refine sessG (Hx := fun l c a' => K (PB col) true ⟨l, c, a'⟩ ⟨zl, [], a⟩)
    (Hy := fun l c a => K (PB col) true ⟨l, c, a⟩ ⟨zl, cz, az⟩) (K.fg fin_pf _ _)
    (K.fg fin_pf _ _) ?_ h1 hx (fun h => absurd h hy) ⟨rfl, B, A, e1, rfl, h2, hBA, hB, hA⟩
    ⟨fun h => absurd h hy, fun _ => ⟨fun _ => ⟨Y, e, c, rfl, hY, h3, hc⟩, fun h => by simp at h⟩⟩
    (by simp)
  intro xl yl Z e c a' h4 h5 h6 h7 h8 h9 h10
  have h11 : L (PB col) false ⟨yl, c, a'⟩ ⟨zl, cz, az⟩ := h9.brk fin_pf (brk_mk h6 h10)
  exact sessXz (cy := c) (ay := a') (s := true) h6 (x := ⟨xl, [], Z ++ [e]⟩) (z := ⟨zl, [], a⟩)
    h7 h5 (fun h => absurd h hz) (.inr ⟨rfl, Z, e, rfl, h8, h4⟩)
    ⟨fun h => absurd h hz, fun _ => ⟨cz, az, h11, fun _ => rfl, ha, by simp⟩⟩
    fun _ h => absurd h hz

/-- The session in which `y` uses the pauses for `z` in its first common block. -/
private theorem bp3 {col : List ℕ → List ℕ → Prop} {xl yl zl A B Y c a1 a A3 B3 : List ℕ}
    {e e1 e2 : ℕ} (hx : xl ≠ []) (hy : yl ≠ []) (hz : zl ≠ [])
    (h1 : L (PB col) false ⟨xl, [], B ++ [e1]⟩ ⟨yl, Y ++ [e], a1⟩)
    (h2 : L (PB col) false ⟨xl, [], A ++ [e1]⟩ ⟨zl, [e2], []⟩)
    (h3 : L (Mk col (c.length + 1) (· = B3.length)) false ⟨yl, e :: c, a⟩
      ⟨zl, A3 ++ e2 :: B3, []⟩)
    (hBA : ∀ b ∈ B, ∀ t ∈ A, t < b) (hB : ∀ b ∈ B, e1 < b) (hA : ∀ b ∈ A, e1 < b)
    (hY : ∀ y ∈ Y, e < y) (hc : ∀ b ∈ c, b < e) (ha : ∀ b ∈ a1, ∀ t ∈ a, b < t)
    (h3A : ∀ b ∈ A3, e2 < b) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  have hF : ∀ s w, FG fun l c a => K (PB col) s ⟨l, c, a⟩ w := fun s w => K.fg fin_pf s w
  refine sess (P := Mk col (c.length + 1) (· = B3.length))
    (GX := Rt (fun l c a => K (PB col) false ⟨l, c, a⟩ ⟨xl, [], B ++ [e1]⟩) (e :: c) (Y ++ [e]) a1)
    (GY := fun l cs as => l ≠ [] ∧
      Rh (fun l c a => K (PB col) false ⟨l, c, a⟩ ⟨xl, [], A ++ [e1]⟩) B3.length l cs as)
    (JX := fun _ as _ => as ≠ []) (JY := fun _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h3 hy (fun h => absurd h hz) ⟨rfl, h1, ha⟩
    ⟨hz, .inl ⟨A3, e2, B3, rfl, rfl, h3A, h2⟩⟩ (by simp) (fun _ _ => trivial)
  · rintro x y _ _ jx ⟨h4, h5, h6⟩ _ hh
    have hd : Dom x.cs x.as (Y ++ [e]) a1 := by
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ jx
      exact ⟨fun b hb => ⟨t, ht, (h6 b hb t ht).le⟩, fun h => absurd h jx⟩
    exact ((hF false _).rd _ _ _ h5 (hd.cr hh)).mono fun n h => ⟨h4, h, h6⟩
  · intro x y _ _ _ _ gy hh
    exact (gy.2.read (hF false _) hh).mono fun n h => ⟨by simp, h⟩
  · intro x y _ jx _ _ ho
    exact absurd ho.2.1 jx
  · intro x y _ hx' _ _ gy ho j hj
    obtain ⟨p, A, -, h4, -⟩ := Op.ex hj
    have h5 := (Mk.snd (q := B3.length) (fun n h => h.ge) h4 hx' (by simp)).1
    obtain ⟨p, A, -, h6, h7⟩ := gy.2.opn (hF false _) h5 ho hj
    exact h6.2 ⟨by simp, h7⟩ trivial
  · rintro x y _ _ ⟨h4, h5, h6⟩ _ _ _ _ k
    exact k ⟨h4, h5, fun b hb t ht => h6 b hb t (List.mem_of_mem_tail ht)⟩ fun _ => trivial
  · intro x y _ hx' _ gx gy hb hL k
    by_cases h0 : x.as = []
    swap
    · exact k ⟨gy.1, gy.2.tail⟩ h0
    obtain ⟨l, cs, as⟩ := x
    obtain ⟨h4, h5, -⟩ := gx
    simp only at h0 h4 h5
    subst h0 h4
    have h7 := (Mk.fst hL hx').2 rfl rfl (by simp)
    rcases gy.2 with ⟨A, e, B, h8, h9, -⟩ | ⟨-, h8, h9⟩
    · simp only [h8, List.length_append, List.length_cons] at h7
      omega
    obtain ⟨-, h10, t, h11⟩ := hb
    rw [h11] at h8
    obtain ⟨a', h12, h13⟩ := h9 (rr y.l) (by simp [h11])
    have h14 : L (PB col) true ⟨xl, [], A ++ [e1]⟩ ⟨y.l, [], a'⟩ :=
      h12.brk fin_pf (brk_mk gy.1 h10)
    refine bp4 hx hx' gy.1 h5 h14 (Mk.pb hL) hBA hB hA hY hc ?_
    intro b hb t' ht'
    rw [h11] at hb
    exact (h13 t' ht').2 b (by simp_all) ((List.pairwise_cons.1 h8).1 b hb)
  · intro x _ _ _ gy
    exact absurd rfl gy.1
  · rintro s x y ⟨rfl, h, -⟩ _ _ _ _ jx _
    exact absurd h (jx rfl)

/-- The session of `x` and `z` in the last block of `x`, until `z` is about to open its last
block for `x`. -/
private theorem bp2 {col : List ℕ → List ℕ → Prop} {xl yl Y c a1 a : List ℕ}
    {e e0 p : ℕ} {z : V} (hx : xl ≠ []) (hy : yl ≠ []) (hz : z.l ≠ [])
    (h1 : L (PB col) true ⟨xl, [e0], []⟩ ⟨yl, Y ++ [e], a1⟩)
    (h2 : L (PB col) true ⟨xl, [e0], []⟩ z)
    (h3 : Rz (fun l c' a' => K (Mk col (c.length + 1) (· = p)) false ⟨l, c', a'⟩
      ⟨yl, e :: c, a⟩) p z.l z.cs)
    (hY : ∀ y ∈ Y, e < y) (hc : ∀ b ∈ c, b < e) (ha : ∀ b ∈ a1, ∀ t ∈ a, b < t) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  have hF : ∀ s w, FG fun l c a => K (PB col) s ⟨l, c, a⟩ w := fun s w => K.fg fin_pf s w
  have hM : FG fun l c' a' => K (Mk col (c.length + 1) (· = p)) false ⟨l, c', a'⟩
      ⟨yl, e :: c, a⟩ := Mk.fg false _ (by simp)
  refine sess (P := PB col)
    (GX := Rx fun l c a => K (PB col) true ⟨l, c, a⟩ ⟨yl, Y ++ [e], a1⟩)
    (GY := fun l cs as => l ≠ [] ∧ Rz (fun l c' a' => K (Mk col (c.length + 1) (· = p)) false
      ⟨l, c', a'⟩ ⟨yl, e :: c, a⟩) p l cs)
    (JX := fun _ _ _ => True) (JY := fun _ cs as => as = [] → 2 ≤ cs.length)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h2 hx (fun h => absurd h hz) (.inl ⟨e0, rfl, rfl, h1⟩) ⟨hz, h3⟩
    (fun _ => trivial) (by simp)
  · intro x y _ _ _ gx _ hh
    exact gx.read (hF true _) hh
  · intro x y _ _ jy _ gy hh
    exact (gy.2.cr hM jy hh).mono fun n h => ⟨by simp, h⟩
  · rintro ⟨l, cs, as⟩ z _ _ gx _ ho j hj
    rcases gx with ⟨e', h4, h5, h6⟩ | ⟨h4, -⟩
    swap
    · obtain ⟨_, _, _, _, c, h⟩ := ho.eqs
      exact absurd (h.symm.trans h4) (by simp)
    simp only at h4 h5
    subst h4 h5
    obtain ⟨j', h7⟩ := (hF true _).op _ _ _ h6 ho
    cases j' with
    | zero =>
      exfalso
      obtain ⟨p, A, h8, h9⟩ := Op.ex h7
      have h10 := (typeB h9 (by simp) hy).2.2 h8 rfl
      simpa using h10.1
    | succ j' =>
      obtain ⟨p, A, e, -, h8, h9, h10, h11⟩ := Op.candInLast hj h7
      exact h8.2 (.inr ⟨rfl, A, e, rfl, h9, h10, h11⟩) trivial
  · intro x y _ _ jy _ gy ho j hj
    obtain ⟨p, A, h4, h5, h6⟩ := gy.2.opn hM jy ho hj
    exact h5.2 ⟨by simp, h6⟩ fun h => by simp [h] at h4
  · rintro ⟨l, cs, as⟩ z _ _ gx gz hb hL _ k
    rcases gx with ⟨e', h4, h5, h6⟩ | ⟨h4, A, e1, h5, h6, h7, h8⟩
    · obtain ⟨_, _, _, h⟩ := hb
      simp only at h5 h
      simp [h5] at h
    simp only at h4 h5
    subst h4 h5
    have h9 := gz.2.pos
    cases A with
    | nil =>
      have h10 : D z := (typeB hL hb.1 gz.1).1 ⟨rfl, rfl⟩
      simp [h10.1] at h9
    | cons i A =>
    obtain ⟨h10, h11⟩ := List.pairwise_cons.1 h6
    by_cases h0 : z.as = [] ∧ z.cs.length = 1
    swap
    · refine k (.inr ⟨rfl, A, e1, rfl, h11, fun t ht => h7 t (by simp [ht]), fun t ht => ?_⟩)
        fun _ h => ?_
      · obtain ⟨B, h12, h13⟩ := h8 t (by simp [ht])
        exact ⟨B, h12, fun b hb => ⟨(h13 b hb).1, (h13 b hb).2.1,
          fun s hs => (h13 b hb).2.2 s (by simp [hs])⟩⟩
      · have h12 : z.cs.length ≠ 1 := fun h' => h0 ⟨h, h'⟩
        omega
    obtain ⟨-, h12, t, h13⟩ := hb.eqs
    obtain ⟨rfl, -⟩ : i = rr l ∧ A ++ [e1] = t := by simpa using h13
    obtain ⟨B, h14, h15⟩ := h8 (rr l) (by simp)
    have h16 : L (PB col) false ⟨l, [], B ++ [e1]⟩ ⟨yl, Y ++ [e], a1⟩ :=
      h14.brk fin_pf (brk_mk hb.1 h12)
    obtain ⟨zl, zc, za⟩ := z
    obtain ⟨hzl, Y3, e2, A3, B3, h17, h18, h19, h20, h21, h22, h23⟩ := gz
    simp only at h0 h17 h18 hzl
    obtain ⟨rfl, h0⟩ := h0
    subst h17
    obtain rfl : Y3 = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    subst h19
    exact bp3 (A := A) hb.1 hy hzl h16 hL h18
      (fun b hb t ht => (h15 b hb).2.2 t (by simp [ht]) (h10 t ht)) (fun b hb => (h15 b hb).2.1)
      (fun b hb => h7 b (by simp [hb])) hY hc ha h22
  · intro x y _ _ _ _ gy _ _ k
    exact k gy trivial
  · intro x _ _ _ gy
    exact absurd rfl gy.1
  · rintro s x y ⟨rfl, h, -⟩ _ gx _ _ _ _
    rcases gx with ⟨e', h4, -⟩ | ⟨-, A, e1, h5, -⟩
    · have := h.2.1
      simp [h4] at this
    · have := h.2.2
      simp [h5] at this

/-- The session of `x` and `z` until `x` is about to open its last block. -/
private theorem bp1 {col : List ℕ → List ℕ → Prop} {xl yl Y c a1 a Z : List ℕ}
    {e e0 p u : ℕ} (hx : xl ≠ []) (hy : yl ≠ [])
    (h1 : L (PB col) true ⟨xl, [e0], []⟩ ⟨yl, Y ++ [e], a1⟩)
    (h2 : L (Mk col 1 (1 ≤ ·)) true ⟨xl, Z ++ [e0], []⟩ V0) (hZ : ∀ z ∈ Z, e0 < z)
    (h3 : Op (u + (p + 1)) fun P A => K (Mk col (c.length + 1) (· = p)) false ⟨[P], A, []⟩
      ⟨yl, e :: c, a⟩)
    (hY : ∀ y ∈ Y, e < y) (hc : ∀ b ∈ c, b < e) (ha : ∀ b ∈ a1, ∀ t ∈ a, b < t) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  have hF : ∀ s w, FG fun l c a => K (PB col) s ⟨l, c, a⟩ w := fun s w => K.fg fin_pf s w
  have hM : FG fun l c' a' => K (Mk col (c.length + 1) (· = p)) false ⟨l, c', a'⟩
      ⟨yl, e :: c, a⟩ := Mk.fg false _ (by simp)
  refine sess (P := Mk col 1 (1 ≤ ·))
    (GX := fun l cs _ => ∃ Y' e', cs = Y' ++ [e'] ∧ (∀ y ∈ Y', e' < y) ∧
      K (PB col) true ⟨l, [e'], []⟩ ⟨yl, Y ++ [e], a1⟩)
    (GY := fun l cs as => l ≠ [] → Rz (fun l c' a' => K (Mk col (c.length + 1) (· = p)) false
      ⟨l, c', a'⟩ ⟨yl, e :: c, a⟩) p l cs)
    (JX := fun _ _ _ => True) (JY := fun _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h2 hx (fun _ => rfl) ⟨Z, e0, rfl, hZ, h1⟩ (fun h => absurd rfl h)
    (fun _ => trivial) (by simp)
  · rintro ⟨l, cs, as⟩ y _ _ _ ⟨Y', e', h4, h5, h6⟩ _ hh
    simp only at h4
    subst h4
    have hd : Dom (Y' ++ [e']) as [e'] [] := ⟨by simp, fun _ => ⟨rfl, fun b hb => ⟨b, by simp_all⟩⟩⟩
    exact ((hF true _).rd _ _ _ h6 (hd.cr hh)).mono fun n h => ⟨Y', e', rfl, h5, h⟩
  · intro x y hL hx' _ _ gy hh
    refine ((gy hh.1).cr hM (fun h => ?_) hh).mono fun n h _ => h
    exact (Mk.snd (q := 1) (fun n h => h) hL hx' hh.1).2 rfl h
  · rintro ⟨l, cs, as⟩ y _ _ ⟨Y', e', h4, h5, h6⟩ _ ho j hj
    simp only at h4
    subst h4
    obtain ⟨h7, h8, h9, h10, c', h11⟩ := ho.eqs
    cases Y' with
    | nil =>
      exfalso
      obtain ⟨p, A, -, h12, -⟩ := Op.ex hj
      have h13 := (Mk.fst h12 (by simp)).1
      simp at h13
    | cons y0 Y' =>
      obtain ⟨rfl, rfl⟩ : y0 = nn l ∧ Y' ++ [e'] = c' := by simpa using h11
      have hh : CR ⟨l, [e'], []⟩ := ⟨h7, by simp, fun _ => ⟨h10, by simpa using h5 _ (by simp)⟩⟩
      obtain ⟨p, A, -, h12, h13⟩ := hj.with ((hF true _).rd _ _ _ h6 hh)
      exact h12.2 ⟨Y', e', rfl, fun y hy => h5 y (by simp [hy]), h13⟩ trivial
  · intro x y hL hx' _ _ gy ho j hj
    obtain ⟨p, A, -, h5, h6⟩ := (gy ho.1).opn hM
      (Mk.snd (q := 1) (fun n h => h) hL hx' ho.1 |>.2 rfl) ho hj
    exact h5.2 (fun _ => h6) trivial
  · intro x y _ _ gx _ _ _ _ k
    exact k gx fun _ => trivial
  · intro x y _ _ _ _ gy _ _ k
    exact k gy trivial
  · intro x _ hx' _ _ k hk
    cases k with
    | zero =>
      exfalso
      obtain ⟨p, A, h4, h5, -⟩ := Op.ex hk
      have h6 := (Mk.snd (q := 1) (fun n h => h) h5 hx' (by simp)).1
      change 1 ≤ A.length at h6
      omega
    | succ k =>
      obtain ⟨P, Y', A, e', B, -, -, h4, h5, h6, h7, h8, h9, h10⟩ := Op.mid hk h3
      exact h5.2 (fun _ => ⟨Y', e', A, B, rfl, h6, h4, h7, h8, h9, h10⟩) trivial
  · rintro s ⟨l, cs, as⟩ z ⟨rfl, h4, h5, h6, h7, h8⟩ _ ⟨Y', e', h9, h10, h11⟩ gz hx' _ _
    simp only at h4 h5 h9
    subst h4 h9
    obtain rfl : Y' = [] := List.eq_nil_of_length_eq_zero (by simpa using h5)
    exact bp2 hx' hy h6 h11 h8 (gz h6) hY hc ha

private theorem triBp {col : List ℕ → List ℕ → Prop} {k : ℕ}
    (hk : Op (k + 2) fun p A => L (Mk col 1 (1 ≤ ·)) true ⟨[p], A, []⟩ V0) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  have hk' : Op (k + 2) fun p A => L (PB col) true ⟨[p], A, []⟩ V0 :=
    hk.mono fun q _ h => h.mono fun p h => Mk.pb h
  have hF : FG fun l c a => K (PB col) true ⟨l, c, a⟩ V0 := K.fg fin_pf _ _
  have hM : FG fun l c a => K (Mk col 1 (1 ≤ ·)) true ⟨l, c, a⟩ V0 := Mk.fg true _ fun _ => rfl
  obtain ⟨p, Y, Z, e, h4, h5, h6, h7, h8, h9, h10⟩ := Op.lastlast hk hk
  refine sess (P := Mk col 1 (1 ≤ ·))
    (GX := fun l cs _ => Rc (fun l c a => K (Mk col 1 (1 ≤ ·)) true ⟨l, c, a⟩ V0) l cs)
    (GY := fun l cs as => l ≠ [] → Ri (fun l c a => K (PB col) true ⟨l, c, a⟩ V0) l cs as)
    (JX := fun cs as _ => as ≠ [] ∨ 2 ≤ cs.length) (JY := fun _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h6 (by simp) (fun _ => rfl) ⟨Y, Z, e, rfl, h7, h8, h9, h10⟩
    (fun h => absurd rfl h) (fun _ => .inr (by simp [h4])) (by simp)
  · intro x y _ _ jx gx _ hh
    exact gx.read hM jx hh
  · intro x y _ _ _ _ gy hh
    exact ((gy hh.1).read hF hh).mono fun n h _ => h
  · intro x y _ jx gx _ ho j hj
    obtain ⟨p, A, h1, h2, h3⟩ := gx.opn hM jx ho hj
    exact h2.2 h3 (.inl (by rintro rfl; simp at h1))
  · intro x y _ _ _ _ gy ho j hj
    obtain ⟨p, A, -, h2, h3⟩ := (gy ho.1).opn hF ho hj
    exact h2.2 (fun _ => h3) trivial
  · intro x y _ _ gx _ _ _ _ k
    exact k gx fun _ => trivial
  · intro x y _ hx _ gx gy hb hL k'
    by_cases hM : x.as = [] ∧ x.cs.length = 1
    swap
    · refine k' (fun h => (gy h).tail) ?_
      have h1 := gx.pos
      by_cases h2 : x.as = []
      · have h3 : x.cs.length ≠ 1 := fun h => hM ⟨h2, h⟩
        exact .inr (by omega)
      · exact .inl h2
    have hyl := hb.1
    have hycs : 1 ≤ y.cs.length := (Mk.fst hL hx).2 rfl hM.1 hM.2
    rcases gy hyl with h0 | ⟨Y', e', h11, -, h12, -, h13, h14⟩
    · simp [h0] at hycs
    obtain ⟨-, h15, t, h16⟩ := hb
    obtain ⟨c, a, h17, h18, h19⟩ := h14 (rr y.l) (by simp [h16])
    have h20 : K (PB col) false V0 ⟨y.l, e' :: c, a⟩ := h17.brk fin_pf (brk_mk hyl h15)
    obtain ⟨Z, e, h21, h22, h23⟩ := gx.one hM.2
    have hL := Mk.pb hL
    obtain ⟨xl, xc, xa⟩ := x
    obtain ⟨yl, yc, ya⟩ := y
    obtain ⟨hM, -⟩ := hM
    simp only at hM h11 h16 h20 h21 h22 hx hyl
    subst hM h11 h16 h21
    -- the start of `z` against `y`, with the number of blocks after the common one
    obtain ⟨m, h24⟩ := h20.start fin_pf
    have h25 : EvL m fun q => ∃ p < m + 1, Al fun P =>
        K (Mk col (c.length + 1) (· = p)) false ⟨[P], q.map (P - ·), []⟩ ⟨yl, e' :: c, a⟩ := by
      refine EvL.mono h24 fun q hq h => Al.split (m + 1) (h.mono fun P h => ?_)
      have h26 := toM (N := m) (b := False) (κ := c.length + 1) (by omega) h hyl
        (.inr ⟨by simp, .inr (.inl rfl)⟩) (.inl ⟨by simp, by simp [hq]⟩)
      refine L.split (m + 1) (fun s x y h => ?_) h26
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
      have g5 : y.cs.length ≤ m := g5.resolve_right id
      exact ⟨y.cs.length, by omega, g1, g2, g3, g4, rfl, g6⟩
    obtain ⟨p, h26, h27⟩ := EvL.split (m + 1) h25
    have h28 : p < m := by
      obtain ⟨P, A, h29, h30⟩ := Op.ex (Φ := fun P A => L (Mk col (c.length + 1) (· = p)) false
        ⟨yl, e' :: c, a⟩ ⟨[P], A, []⟩) h27
      have h31 := (Mk.snd (q := p) (fun n h => h.ge) h30 hyl (by simp)).2 rfl rfl
      change p < A.length at h31
      omega
    obtain ⟨u, rfl⟩ : ∃ u, m = u + (p + 1) := ⟨m - (p + 1), by omega⟩
    refine bp1 (e := e') (a := a) hx hyl hL h22 h23 h27 h12 h18 ?_
    intro b hb t' ht'
    exact (h19 t' ht').2 b (by simp [show b ∈ t from hb]) ((List.pairwise_cons.1 h13).1 b hb)
  · intro x _ _ _ _ k hk1
    obtain ⟨p, A, -, h3, h4⟩ := Ri.start (H := fun l c a => K (PB col) true ⟨l, c, a⟩ V0) hk1 hk'
    exact h3.2 (fun _ => h4) trivial
  · rintro s x y ⟨rfl, h1, h2, -⟩ _ _ _ _ jx _
    have h3 := jx rfl
    simp [h1, h2] at h3

/-! ### The blue side -/

private theorem triB {col : List ℕ → List ℕ → Prop} (h : L (PB col) true V0 V0) :
    ∃ x y z, col x y ∧ col y z ∧ col x z := by
  have h' : K (PB col) true V0 V0 := h
  obtain ⟨k, hk⟩ := h'.start fin_pf
  match k, hk with
  | 0, hk =>
    exfalso
    obtain ⟨p, h1⟩ := Al.ex hk
    have hF : FG fun l c a => K (PB col) true ⟨l, c, a⟩ V0 := K.fg fin_pf _ _
    obtain ⟨l, h2, h3, -⟩ := solo2 hF hF _ _ [p] rfl rfl (by simp) h1 h1
    exact absurd (dn_out h3 h2).1 (by simp)
  | 1, hk => exact triB1 hk
  | k + 2, hk =>
    have h1 : EvL (k + 2) fun q =>
        (Al fun p => L (Mk col 1 (· = 0)) true ⟨[p], q.map (p - ·), []⟩ V0) ∨
          Al fun p => L (Mk col 1 (1 ≤ ·)) true ⟨[p], q.map (p - ·), []⟩ V0 := by
      refine EvL.mono hk fun q hq h => al_or (h.mono fun p h => ?_)
      have h2 := toM (N := 0) (b := True) (κ := 1) (by simp) h (by simp)
        (.inl (by simp [hq])) (.inr trivial)
      refine L.or (L.mono (fun s x y h => L.mk (.inl ?_)) h2)
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
      rcases Nat.eq_zero_or_pos y.cs.length with h0 | h0
      · exact .inl ⟨g1, g2, g3, g4, h0, g6⟩
      · exact .inr ⟨g1, g2, g3, g4, h0, g6⟩
    rcases h1.or with h1 | h1
    · exact triB0 h1
    · exact triBp h1

/-- A forced blue pair always yields a blue triangle of words. -/
private theorem blue_side (col : List ℕ → List ℕ → Prop)
    (h : L (P1 (P0 col)) true V0 V0) : ∃ x y z, col x y ∧ col y z ∧ col x z := by
  have h1 : L (fun s x y => PA col s x y ∨ PB col s x y) true V0 V0 :=
    L.mono (fun s _ _ h => L.mk (.inl (by cases s <;> simp [Pf, h]))) h
  rcases h1.or with h1 | h1
  · exact triA h1
  · exact triB h1

/-- The partition relation, from the two sides of the game. -/
private theorem ramsey : OrdinalCardinalRamsey (ω ^ ω ^ 2 : Ordinal.{u}) (ω ^ ω ^ 2 : Ordinal.{u})
    (3 : Cardinal.{u}) := by
  classical
  intro red blue hc
  by_cases tri : ∃ x y z, blue.Adj x y ∧ blue.Adj y z ∧ blue.Adj x z
  · right
    obtain ⟨x, y, z, hxy, hyz, hxz⟩ := tri
    have ht : blue.IsNClique 3 ({x, y, z} : Finset _) :=
      SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩
    refine ⟨↑({x, y, z} : Finset (ω ^ ω ^ 2 : Ordinal.{u}).ToType), ht.isClique, ?_⟩
    change #↥({x, y, z} : Finset (ω ^ ω ^ 2 : Ordinal.{u}).ToType) = 3
    rw [Cardinal.mk_coe_finset, ht.card_eq]
    rfl
  left
  have hpos : (0 : Ordinal.{u}) < ω ^ ω ^ 2 := opow_pos _ omega0_pos
  let ψ : Ordinal.{u} → (ω ^ ω ^ 2 : Ordinal.{u}).ToType := fun o =>
    if h : o < ω ^ ω ^ 2 then ToType.mk ⟨o, h⟩ else ToType.mk ⟨0, hpos⟩
  have hψ : StrictMonoOn ψ (Set.Iio (ω ^ ω ^ 2)) := by
    intro a ha b hb hab
    simp only [ψ, dite_eq_left (Set.mem_Iio.1 ha), dite_eq_left (Set.mem_Iio.1 hb)]
    exact ToType.mk.lt_iff_lt.2 hab
  let col : List ℕ → List ℕ → Prop := fun w w' => blue.Adj (ψ (vl w)) (ψ (vl w'))
  by_cases hroot : L (P1 (P0 col)) true V0 V0
  · obtain ⟨x, y, z, h1, h2, h3⟩ := blue_side col hroot
    exact absurd ⟨_, _, _, h1, h2, h3⟩ tri
  obtain ⟨X, h1, h2, h3⟩ := red_sets.{u} (col := col) (fun _ _ h => h.symm) hroot
  refine assemble red blue hc (fun x y z h h' h'' => tri ⟨x, y, z, h, h', h''⟩)
    (fun n => ψ '' (vl.{u} '' X n)) (fun n => Big.map hψ n _ ?_ (h1 n)) ?_
  · rintro _ ⟨w, hw, rfl⟩
    have := (h2 n w hw).vl.{u}.2
    simpa [vl, rk] using this
  · rintro n m hnm _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
    exact h3 n m hnm.ne w hw w' hw'

/--
**Erdős Problem 591, as a statement to prove.**
Let $\alpha = \omega^{\omega^2}$. The statement that for every red/blue colouring of the edges of
the complete graph on the ordinals less than $\alpha$, that is, every pair of complementary simple
graphs (red and blue) on this set, there is a red clique whose order type is $\alpha$ or a blue
clique with exactly $3$ elements. In partition notation, $\alpha \to (\alpha, 3)^2$.

Source: Schipperus [Sc10] and Darby, independently, per
erdosproblems.com/591, https://www.erdosproblems.com/591.
-/
public theorem conjecture_holds : conjecture := ramsey

end MathlibExt.Combinatorics.ErdosProblem591Wanted
