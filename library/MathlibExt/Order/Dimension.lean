/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Order.Dilworth
public import MathlibExt.Combinatorics.Poset.LinearExtension
public import MathlibExt.GroupTheory.ChernikovSubgroupLatticeDimensionKourovka11Problem116
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Prod.Lex.Basic

/-!
# Order dimension

The order dimension of a finite poset is at most its width. The standard example on
$2n$ points for $n \ge 2$ and the subset lattice of an $n$-element set have dimension $n$.
-/

public section

namespace FinPoset

open MathlibExt.Combinatorics.Order.DilworthWanted
open MathlibExt.GroupTheory.ChernikovSubgroupLatticeDimensionKourovka11Problem116Wanted
  (HasFiniteOrderDimension)

variable {α ι : Type*} [PartialOrder α] [Fintype ι]

/-- **Realizer of a poset.** A realizer of a poset $P$ is a family of linear orders
$L_0,\ldots,L_{n-1}$ on $P$ whose intersection is its partial order: for all $x,y \in P$,
$x \le y$ if and only if $x \le_{L_i} y$ for every $0 \le i < n$. Each $L_i$ extends the
partial order. The family may be empty, with intersection the universal relation.

Source: [B. Dushnik and E. W. Miller, *Partially ordered sets*, American Journal of Mathematics
63 (1941), no. 3, pp. 600–610, DOI 10.2307/2371374][dushnikMiller1941]. -/
abbrev IsRealizer {P : Type*} [PartialOrder P] {n : ℕ} (L : Fin n → LinearOrder P) : Prop :=
  ∀ x y : P, x ≤ y ↔ ∀ i, (L i).le x y

/-- **Finite order dimension and realizers.** A poset $P$, not necessarily finite, has finite
order dimension if and only if there is a natural number $n$ and a realizer of $P$ consisting
of $n$ linear orders. The empty family is allowed. -/
theorem hasFiniteOrderDimension_iff (P : Type*) [PartialOrder P] :
    HasFiniteOrderDimension P ↔ ∃ n, ∃ L : Fin n → LinearOrder P, IsRealizer L := Iff.rfl

section

variable [Finite α]

-- Break ties in one coordinate with the chosen rank function of the original poset.
private theorem exists_refinement (f : α → ℕ) (hf : Monotone f) :
    ∃ L : LinearOrder α, (∀ x y : α, x ≤ y → L.le x y) ∧ (∀ x y, L.le x y → f x ≤ f y) := by
  let := Fintype.ofFinite α
  let key (x : α) := toLex (f x, someLinearExtension α x)
  have hinj : Function.Injective key := fun _ _ h =>
    (bijective_someLinearExtension α).1 (congrArg Prod.snd (toLex.injective h))
  refine ⟨LinearOrder.lift' key hinj, ?_, ?_⟩
  · intro x y h
    exact Prod.Lex.toLex_mono ⟨hf h, monotone_someLinearExtension α h⟩
  · intro x y h
    exact Prod.Lex.monotone_fst (key x) (key y) h

private theorem realizer_of_coordinates (f : ι → α → ℕ) (hf : ∀ i, Monotone (f i))
    (hreflect : ∀ x y, (∀ i, f i x ≤ f i y) → x ≤ y) :
    ∃ L : Fin (Fintype.card ι) → LinearOrder α, IsRealizer L := by
  choose L hmono hle using fun i => exists_refinement (f i) (hf i)
  let e := (Fintype.equivFin ι).symm
  refine ⟨L ∘ e, fun x y => ⟨fun h j => hmono (e j) x y h, fun h => hreflect x y ?_⟩⟩
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  exact hle _ _ _ (h j)

-- For x on a covering chain, the initial segment below x detects every failure of x ≤ y.
private theorem realizer_of_chains (C : ι → Finset α)
    (hC : ∀ i, IsChain (· ≤ ·) (C i : Set α)) (hcover : ∀ x, ∃ i, x ∈ C i) :
    ∃ L : Fin (Fintype.card ι) → LinearOrder α, IsRealizer L := by
  classical
  let seg (i : ι) (x : α) := (C i).filter (· ≤ x)
  refine realizer_of_coordinates (fun i x => (seg i x).card) ?_ ?_
  · intro i x y hxy
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.trans hxy)
  · intro x y h
    obtain ⟨i, hi⟩ := hcover x
    by_contra hxy
    apply (h i).not_gt
    apply Finset.card_lt_card
    constructor
    · intro z hz
      obtain ⟨hzC, hzy⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzC, ((hC i).total hzC hi).resolve_right
        (fun hxz => hxy (hxz.trans hzy))⟩
    · intro hsub
      exact hxy (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hi, le_rfl⟩))).2

end

variable [Fintype α]

private theorem realizer_at_width (P : Type*) [Fintype P] [PartialOrder P] :
    ∃ L : Fin (maxAntichainSize P) → LinearOrder P, IsRealizer L := by
  obtain ⟨C, hC, hcard⟩ := exists_isChainCoverFin_card_eq_minChainCoverSize (α := P)
  rw [dilworth_decomposition, ← hcard, ← Fintype.card_coe]
  refine realizer_of_chains (fun i : C => i.val) (fun i => hC.1 _ i.property) fun x => ?_
  obtain ⟨s, hs, hx⟩ := hC.2 x
  exact ⟨⟨s, hs⟩, hx⟩

open Classical in
/-- **Order dimension of a finite poset.** The order dimension of a finite poset $P$ is the
least size of a realizer, a family of linear extensions whose intersection is the order of $P$.
The intersection of no extensions is the universal relation. The empty poset and the
one-element poset have dimension zero.

Source: [B. Dushnik and E. W. Miller, *Partially ordered sets*, American Journal of Mathematics
63 (1941), no. 3, pp. 600–610, DOI 10.2307/2371374][dushnikMiller1941]. -/
noncomputable def orderDimension (P : Type*) [Fintype P] [PartialOrder P] : ℕ :=
  Nat.find (show ∃ n, ∃ L : Fin n → LinearOrder P, IsRealizer L from ⟨_, realizer_at_width P⟩)

private theorem dimension_le {n : ℕ} (h : ∃ L : Fin n → LinearOrder α, IsRealizer L) :
    orderDimension α ≤ n := by
  classical
  unfold orderDimension
  exact Nat.find_min' _ h

/-- **Order dimension is at most width.** For every finite poset $P$, the least number of
linear extensions whose intersection is its order is at most the largest size of an antichain
in $P$, a set of pairwise incomparable elements. For the empty poset both numbers are zero.

Source: [R. P. Dilworth, *A decomposition theorem for partially ordered sets*, Annals of
Mathematics (2) 51 (1950), no. 1, pp. 161–166, DOI 10.2307/1969503][dilworth1950]. -/
theorem orderDimension_le_width (P : Type*) [Fintype P] [PartialOrder P] :
    orderDimension P ≤ maxAntichainSize P :=
  dimension_le (realizer_at_width P)

-- One extension cannot reverse two diagonal pairs. No distinctness between the layers is
-- needed: for a two-element ground set the singletons are also complements of singletons.
private theorem card_le_orderDimension (a b : ι → α)
    (h : ∀ i j, a i ≤ b j ↔ i ≠ j) : Fintype.card ι ≤ orderDimension α := by
  classical
  have hmin : ∃ L : Fin (orderDimension α) → LinearOrder α, IsRealizer L :=
    Nat.find_spec (show ∃ n, ∃ L : Fin n → LinearOrder α, IsRealizer L from
      ⟨_, realizer_at_width α⟩)
  obtain ⟨L, hL⟩ := hmin
  have rev (i : ι) : ∃ k, ¬ (L k).le (a i) (b i) := by
    by_contra! hle
    exact (h i i).mp ((hL _ _).mpr hle) rfl
  choose k hk using rev
  suffices Function.Injective k by simpa using Fintype.card_le_of_injective k this
  intro i j heq
  by_contra hij
  have hji := ((L (k j)).le_total (a j) (b j)).resolve_left (hk j)
  apply hk i
  rw [heq]
  exact (L (k j)).le_trans _ _ _ ((hL _ _).mp ((h i j).mpr hij) _) <|
    (L (k j)).le_trans _ _ _ hji ((hL _ _).mp ((h j i).mpr (Ne.symm hij)) _)

/-- **Standard example.** For a natural number $n$, the points of $S_n$ are two disjoint
families $a_i$ and $b_i$ indexed by $0 \le i < n$.

Source: [B. Dushnik and E. W. Miller, *Partially ordered sets*, American Journal of Mathematics
63 (1941), no. 3, pp. 600–610, DOI 10.2307/2371374][dushnikMiller1941]. -/
inductive StandardExample (n : ℕ) where
  | a (i : Fin n)
  | b (i : Fin n)
  deriving Fintype

namespace StandardExample

/-- **Order on the standard example.** On the two layers $a_i$ and $b_i$ of $S_n$, for
$0 \le i < n$, the only strict comparisons are $a_i < b_j$ for $i \ne j$. -/
instance instPartialOrder (n : ℕ) : PartialOrder (StandardExample n) where
  le x y := match x, y with
    | a i, a j | b i, b j => i = j
    | a i, b j => i ≠ j
    | b _, a _ => False
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> simp <;> grind
  le_antisymm x y := by cases x <;> cases y <;> simp <;> grind

end StandardExample

open StandardExample in
/-- **Order dimension of the standard example.** For every natural number $n \ge 2$, the
poset $S_n$ with $2n$ distinct points $a_i,b_i$ for $0 \le i < n$ and strict comparisons
exactly $a_i < b_j$ for $i \ne j$ has order dimension $n$.

Source: [B. Dushnik and E. W. Miller, *Partially ordered sets*, American Journal of Mathematics
63 (1941), no. 3, pp. 600–610, DOI 10.2307/2371374][dushnikMiller1941]. -/
theorem orderDimension_standardExample {n : ℕ} (hn : 2 ≤ n) :
    orderDimension (StandardExample n) = n := by
  have cross (i j : Fin n) : a i ≤ b j ↔ i ≠ j := Iff.rfl
  conv_rhs => rw [← Fintype.card_fin n]
  refine le_antisymm ?_ (card_le_orderDimension a b cross)
  classical
  let C (i : Fin n) : Finset (StandardExample n) := {a i, b (finRotate n i)}
  have chain (i : Fin n) : IsChain (· ≤ ·) (C i : Set (StandardExample n)) := by
    simp only [C, Finset.coe_insert, Finset.coe_singleton]
    apply IsChain.pair
    apply (cross _ _).mpr
    match n with
    | 0 | 1 => omega
    | m + 2 => simp
  have cover (x : StandardExample n) : ∃ i, x ∈ C i := by
    cases x with
    | a i => exact ⟨i, by simp [C]⟩
    | b i =>
      obtain ⟨j, rfl⟩ := (finRotate n).surjective i
      exact ⟨j, by simp [C]⟩
  exact dimension_le (realizer_of_chains C chain cover)

/-- **Order dimension of a subset lattice.** For a finite set $X$, the order dimension of
its power set ordered by inclusion is $|X|$. This includes the empty ground set, whose
power set has one element and dimension zero.

Source: H. Komm, *On the dimension of partially ordered sets*, American Journal of Mathematics
70 (1948), no. 3, pp. 507–520. -/
theorem orderDimension_set (X : Type*) [Fintype X] : orderDimension (Set X) = Fintype.card X := by
  classical
  refine le_antisymm ?_ (card_le_orderDimension (fun i : X => {i}) (fun i => {i}ᶜ) ?_)
  · let f (i : X) (s : Set X) : ℕ := if i ∈ s then 1 else 0
    have mono (i : X) : Monotone (f i) := by
      intro s t h
      by_cases hi : i ∈ s
      · simp [f, hi, h hi]
      · simp [f, hi]
    have reflect (s t : Set X) (h : ∀ i, f i s ≤ f i t) : s ≤ t := by
      intro i hi
      by_contra hit
      simpa [f, hi, hit] using h i
    exact dimension_le (realizer_of_coordinates f mono reflect)
  · intro i j
    simp [eq_comm]

end FinPoset
