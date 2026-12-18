/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Fin
public import MathlibExt.Combinatorics.Order.Dilworth
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Fin

/-!
# Weighted chain partitions and antichain towers

We work in the reachability partial order of a finite DAG. A chain partition labels the
vertices by their blocks; each label is used, and vertices of the same label are comparable.
The antichains in a tower have prescribed sizes but need not be nested or disjoint.

For attainment, maximize the minimum weight independently at each level. Adjoin an incomparable
marker for each level, above the vertices whose weights fit its minimum. An antichain containing
`k` original vertices misses the first `k` markers, so the augmented order has the same width.
A Dilworth cover assigns distinct chains to the markers. Removing the markers gives blocks whose
prices do not exceed the tower values; weak duality forces equality.

For binary weights, use ordinary Dilworth on the weight-one subposet, and put zero vertices
in singleton blocks. A largest antichain of ones certifies the first levels of an optimal tower.
The resulting optimum need not be attainable with width many blocks.

Source: A. Hujdurović, E. Husić, M. Milanič, R. Rizzi and A. I. Tomescu,
ACM Transactions on Algorithms 14 (2018), DOI 10.1145/3182178, §3.1.
-/

@[expose] public section

namespace WeightedDilworth

open MathlibExt.Combinatorics.Order.DilworthWanted

/-- The reachability order of a directed graph `arc` with no nonempty directed cycle:
`x ≤ y ↔ Relation.ReflTransGen arc x y`, that is, `y` is reachable from `x` by a possibly empty
directed path. On distinct vertices, comparison therefore means reachability by a nonempty
path. -/
@[instance_reducible] def reachabilityOrder {V : Type*} (arc : V → V → Prop)
    (acyclic : ∀ v, ¬ Relation.TransGen arc v v) : PartialOrder V where
  le := Relation.ReflTransGen arc
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x y hxy hyx := by
    obtain he | hp := Relation.reflTransGen_iff_eq_or_transGen.mp hxy
    · exact he.symm
    obtain he | hq := Relation.reflTransGen_iff_eq_or_transGen.mp hyx
    · exact he
    exact (acyclic x (hp.trans hq)).elim

/-- A weight nondecreasing on arcs is monotone for the reachability order. -/
theorem monotone_of_arc {V : Type*} {arc : V → V → Prop}
    (acyclic : ∀ v, ¬ Relation.TransGen arc v v) {f : V → ℕ}
    (h : ∀ {x y}, arc x y → f x ≤ f y) :
    let _ := reachabilityOrder arc acyclic
    Monotone f := by
  let _ := reachabilityOrder arc acyclic
  change Monotone f
  intro x y hp
  change Relation.ReflTransGen arc x y at hp
  induction hp with
  | refl => exact le_rfl
  | tail _ edge ih => exact ih.trans (h edge)

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- A partition into `n` labeled nonempty chains. The blocks are the fibers of `label`. -/
structure ChainPartition (α : Type*) [PartialOrder α] (n : ℕ) where
  label : α → Fin n
  onto : Function.Surjective label
  comparable : ∀ x y, label x = label y → x ≤ y ∨ y ≤ x

/-- The sum, over the blocks, of the largest weight in the block. -/
def ChainPartition.price {n : ℕ} (P : ChainPartition α n) (f : α → ℕ) : ℕ :=
  ∑ i, (Finset.univ.filter fun x => P.label x = i).sup f

/-- A tower of antichains has one level `level i` for each `i < w`, where
`w = maxAntichainSize α` is the width. Level `i` (counted from zero) is an antichain with
`i + 1` elements. The levels need not be nested or disjoint. -/
structure Tower (α : Type*) [PartialOrder α] [Fintype α] where
  level : Fin (maxAntichainSize α) → Finset α
  anti : ∀ i, IsAntichain (· ≤ ·) (level i : Set α)
  size : ∀ i, (level i).card = i.val + 1

/-- The lowest weight in a finite set, with value zero for the empty set. -/
def floorWeight {β : Type*} (f : β → ℕ) (s : Finset β) : ℕ :=
  if h : s.Nonempty then s.inf' h f else 0

/-- The sum of the minimum weights of the levels. -/
noncomputable def Tower.value (T : Tower α) (f : α → ℕ) : ℕ := ∑ i, floorWeight f (T.level i)

/-- The floor of a nonempty level is at most the weight of each of its members. -/
theorem floorWeight_le_of_mem {β : Type*} {f : β → ℕ} {s : Finset β} {x : β} (hx : x ∈ s) :
    floorWeight f s ≤ f x := by
  simp only [floorWeight, dite_eq_left (show s.Nonempty from ⟨x, hx⟩)]
  exact Finset.inf'_le _ hx

omit [Fintype α] in
private theorem label_injOn {ι : Type*} {c : α → ι}
    (hc : ∀ x y, c x = c y → x ≤ y ∨ y ≤ x) {A : Finset α}
    (hA : IsAntichain (· ≤ ·) (A : Set α)) : Set.InjOn c (A : Set α) := by
  intro x hx y hy h
  by_contra hne
  obtain hxy | hyx := hc x y h
  · exact hA hx hy hne hxy
  · exact hA hy hx (Ne.symm hne) hyx

/-- Every tower gives a lower bound on the price of every partition, without monotonicity
(Lemma 3.2). Hall's theorem assigns a different incident block to each level. -/
theorem value_le_price {n : ℕ} (T : Tower α) (P : ChainPartition α n) (f : α → ℕ) :
    T.value f ≤ P.price f := by
  classical
  let hits := fun i => (T.level i).image P.label
  have hhall (s : Finset (Fin (maxAntichainSize α))) : s.card ≤ (s.biUnion hits).card := by
    obtain he | hs := s.eq_empty_or_nonempty
    · simp [he]
    let j := s.max' hs
    calc
      s.card ≤ (Finset.Iic j).card := Finset.card_le_card (fun _ hi => Finset.mem_Iic.mpr
        (s.le_max' _ hi))
      _ = (T.level j).card := by rw [Fin.card_Iic, T.size]
      _ = (hits j).card := (Finset.card_image_of_injOn (label_injOn P.comparable (T.anti j))).symm
      _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem hits (s.max'_mem hs))
  obtain ⟨g, hg, hh⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' hits).mp hhall
  apply Finset.sum_le_sum_of_injOn g hg.injOn (Finset.subset_univ _)
  · intro i _
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp (hh i)
    exact (floorWeight_le_of_mem hx).trans (Finset.le_sup (f := f)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxi⟩))
  · intros
    exact Nat.zero_le _

private theorem exists_best_tower (f : α → ℕ) :
    ∃ T : Tower α, ∀ i (s : Finset α), IsAntichain (· ≤ ·) (s : Set α) →
      i.val < s.card → ∃ x ∈ s, f x ≤ floorWeight f (T.level i) := by
  classical
  obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_maxAntichainSize (α := α)
  let levels (i : Fin (maxAntichainSize α)) := Finset.univ.powerset.filter fun s : Finset α =>
    IsAntichain (· ≤ ·) (s : Set α) ∧ s.card = i.val + 1
  have mem (i) (s : Finset α) : s ∈ levels i ↔
      IsAntichain (· ≤ ·) (s : Set α) ∧ s.card = i.val + 1 := by simp [levels]
  have ne (i) : (levels i).Nonempty := by
    obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq (show i.val + 1 ≤ A.card by
      rw [hcard]; exact i.isLt)
    exact ⟨s, (mem i s).mpr ⟨hA.subset (Finset.coe_subset.mpr hs), hsize⟩⟩
  choose L hL hbest using fun i => (levels i).exists_max_image (floorWeight f) (ne i)
  refine ⟨⟨L, fun i => ((mem i _).mp (hL i)).1, fun i => ((mem i _).mp (hL i)).2⟩, ?_⟩
  intro i s hs hi
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hi
  have htne : t.Nonempty := Finset.card_pos.mp (by omega)
  have hm := hbest i t ((mem i t).mpr ⟨hs.subset (Finset.coe_subset.mpr hts), ht⟩)
  change floorWeight f t ≤ floorWeight f (L i) at hm
  rw [floorWeight, dite_eq_left htne, Finset.inf'_le_iff] at hm
  obtain ⟨x, hx, hfx⟩ := hm
  exact ⟨x, hts hx, hfx⟩

-- Adjoin mutually incomparable maximal labels. A vertex can go below a label precisely
-- when its weight fits. Monotonicity is needed for transitivity of this new order.
private abbrev capOrder {ι : Type*} (f : α → ℕ) (hf : Monotone f) (cap : ι → ℕ) :
    PartialOrder (α ⊕ ι) where
  le x y := match x, y with
    | .inl a, .inl b => a ≤ b
    | .inl a, .inr j => f a ≤ cap j
    | .inr _, .inl _ => False
    | .inr i, .inr j => i = j
  le_refl := by rintro (a | j); exacts [le_rfl, rfl]
  le_trans := by
    rintro (a | i) (b | j) (c | k) <;> dsimp
    · exact le_trans
    · exact fun hab hbk => (hf hab).trans hbk
    all_goals grind
  le_antisymm := by
    rintro (a | i) (b | j) <;> dsimp <;> grind [le_antisymm]

private theorem cap_width (f : α → ℕ) (hf : Monotone f)
    (cap : Fin (maxAntichainSize α) → ℕ)
    (hit : ∀ i (s : Finset α), IsAntichain (· ≤ ·) (s : Set α) → i.val < s.card →
      ∃ x ∈ s, f x ≤ cap i) :
    let _ := capOrder f hf cap
    maxAntichainSize (α ⊕ Fin (maxAntichainSize α)) ≤ maxAntichainSize α := by
  classical
  let w := maxAntichainSize α
  let _ := capOrder f hf cap
  obtain ⟨S, hS, hsize⟩ := exists_isAntichain_card_eq_maxAntichainSize (α := α ⊕ Fin w)
  have hL : IsAntichain (· ≤ ·) (S.toLeft : Set α) := by
    intro x hx y hy hxy
    exact hS (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy) (Sum.inl_injective.ne hxy)
  have hk : S.toLeft.card ≤ w := card_le_maxAntichainSize hL
  have high (i : S.toRight) : S.toLeft.card ≤ i.val.val := by
    by_contra! hi
    obtain ⟨x, hx, hfx⟩ := hit i.val S.toLeft hL hi
    exact hS (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp i.property) (by simp) hfx
  let shift (i : S.toRight) : Fin (w - S.toLeft.card) :=
    ⟨i.val.val - S.toLeft.card, by have := i.val.isLt; have := high i; omega⟩
  have hinj : Function.Injective shift := by
    intro i j hij
    have h := congrArg Fin.val hij
    change i.val.val - S.toLeft.card = j.val.val - S.toLeft.card at h
    exact Subtype.ext (Fin.ext (by have := high i; have := high j; omega))
  have hr := Fintype.card_le_of_injective shift hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hr
  have hs := S.card_toLeft_add_card_toRight
  change maxAntichainSize (α ⊕ Fin w) ≤ w
  omega

-- Convert the attained chain *cover* in ordinary Dilworth into a labeling. Any choices
-- among overlapping cover blocks work, since each fiber is contained in its chosen chain.
private theorem exists_labels {β : Type*} [Fintype β] [PartialOrder β] {n : ℕ}
    (hn : maxAntichainSize β ≤ n) :
    ∃ c : β → Fin n, ∀ x y, c x = c y → x ≤ y ∨ y ≤ x := by
  classical
  obtain ⟨C, hC, hcard⟩ := exists_isChainCoverFin_card_eq_minChainCoverSize (α := β)
  rw [← dilworth_decomposition] at hcard
  choose block hmem hbelongs using hC.2
  let j (x : β) : Fin n := Fin.castLE (hcard.le.trans hn) (C.equivFin ⟨block x, hmem x⟩)
  refine ⟨j, fun x y h => ?_⟩
  have hv := congrArg (fun t : Fin n => t.val) h
  have he : (⟨block x, hmem x⟩ : C) = ⟨block y, hmem y⟩ :=
    C.equivFin.injective (Fin.ext hv)
  have hb : block x = block y := congrArg Subtype.val he
  by_cases heq : x = y
  · exact Or.inl heq.le
  · exact hC.1 (block x) (hmem x) (hbelongs x) (hb ▸ hbelongs y) heq

/-- For monotone weights, a partition with exactly width many chains and a tower attain the
same value (Theorem 3.3, existence clause). -/
theorem exists_equal_price (f : α → ℕ) (hf : Monotone f) :
    ∃ (P : ChainPartition α (maxAntichainSize α)) (T : Tower α), P.price f = T.value f := by
  classical
  let w := maxAntichainSize α
  obtain ⟨T, hT⟩ := exists_best_tower f
  let cap (i : Fin w) := floorWeight f (T.level i)
  let _ := capOrder f hf cap
  obtain ⟨c, hc⟩ := exists_labels (cap_width f hf cap hT)
  let marker (i : Fin w) := c (.inr i)
  have hm : Function.Injective marker := by
    intro i j hij
    obtain h | h := hc (.inr i) (.inr j) hij
    · exact h
    · exact Eq.symm h
  let e := Equiv.ofBijective marker ((Fintype.bijective_iff_injective_and_card _).2 ⟨hm, rfl⟩)
  let l (x : α) := e.symm (c (.inl x))
  have matchColor (x : α) : c (.inl x) = c (.inr (l x)) := (e.apply_symm_apply _).symm
  have comp (x y : α) (h : l x = l y) : x ≤ y ∨ y ≤ x :=
    hc _ _ (e.symm.injective h)
  have fits (x : α) : f x ≤ cap (l x) := by
    obtain h | h := hc _ _ (matchColor x)
    · exact h
    · exact False.elim h
  obtain ⟨A, hA, hsize⟩ := exists_isAntichain_card_eq_maxAntichainSize (α := α)
  have allUsed : A.image l = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn (label_injOn comp hA), Finset.card_univ, Fintype.card_fin]
    exact hsize.ge
  have onto : Function.Surjective l := by
    intro i
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (allUsed ▸ Finset.mem_univ i : i ∈ A.image l)
    exact ⟨x, hx⟩
  let P : ChainPartition α w := ⟨l, onto, comp⟩
  refine ⟨P, T, le_antisymm (Finset.sum_le_sum fun i _ => ?_) (value_le_price T P f)⟩
  apply Finset.sup_le
  intro x hx
  exact (Finset.mem_filter.mp hx).2 ▸ fits x

/-- For monotone weights `f` there are a partition `P` into exactly `maxAntichainSize α` chains
and a tower `T` with equal price and value, `P.price f = T.value f`. This `P` has the least price
and the least number of chains among all chain partitions, and this `T` has the greatest value
among all towers (the optimization clause of Corollary 3.5). No running time is asserted. -/
theorem exists_optimal_pair (f : α → ℕ) (hf : Monotone f) :
    ∃ (P : ChainPartition α (maxAntichainSize α)) (T : Tower α), P.price f = T.value f ∧
      (∀ {n} (Q : ChainPartition α n), P.price f ≤ Q.price f ∧ maxAntichainSize α ≤ n) ∧
      ∀ U : Tower α, U.value f ≤ T.value f := by
  obtain ⟨P, T, h⟩ := exists_equal_price f hf
  refine ⟨P, T, h, ?_, fun U => (value_le_price U P f).trans_eq h⟩
  intro n Q
  refine ⟨h ▸ value_le_price T Q f, ?_⟩
  obtain ⟨A, hA, hsize⟩ := exists_isAntichain_card_eq_maxAntichainSize (α := α)
  have := Finset.card_le_card_of_injOn Q.label (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (label_injOn Q.comparable hA)
  simpa [hsize] using this

/-- With unit weights the price counts the blocks, since none is empty. -/
theorem ChainPartition.price_one {n : ℕ} (P : ChainPartition α n) :
    P.price (fun _ => 1) = n := by
  unfold ChainPartition.price
  have block (i : Fin n) : (Finset.univ.filter fun x => P.label x = i).Nonempty := by
    obtain ⟨x, hx⟩ := P.onto i
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  simp [Finset.sup_const (block _) 1]

/-- With unit weights the tower value is the width: all levels are nonempty. -/
theorem Tower.value_one (T : Tower α) : T.value (fun _ => 1) = maxAntichainSize α := by
  have ne (i) : (T.level i).Nonempty := Finset.card_pos.mp (T.size i ▸ Nat.succ_pos _)
  simp [Tower.value, floorWeight, ne, Finset.inf'_const]

-- Color the positive subposet optimally and give every other vertex a singleton block.
private theorem binary_partition (f : α → ℕ) (hf : ∀ x, f x ≤ 1) :
    ∃ (n : ℕ) (P : ChainPartition α n), P.price f ≤ maxAntichainSize {x // f x = 1} := by
  classical
  let k := maxAntichainSize {x // f x = 1}
  obtain ⟨Q, _, _⟩ := exists_equal_price (α := {x // f x = 1}) (fun _ => 1) monotone_const
  let l (x : α) : Fin k ⊕ {x // f x ≠ 1} :=
    if h : f x = 1 then .inl (Q.label ⟨x, h⟩) else .inr ⟨x, h⟩
  have onto : Function.Surjective l := by
    rintro (i | x)
    · obtain ⟨x, hx⟩ := Q.onto i
      exact ⟨x.val, by simp [l, x.property, hx]⟩
    · exact ⟨x.val, by simp [l, x.property]⟩
  have comp (x y : α) (h : l x = l y) : x ≤ y ∨ y ≤ x := by
    by_cases hx : f x = 1 <;> by_cases hy : f y = 1 <;>
      simp only [l, hx, hy, ↓reduceDIte, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
        Subtype.mk.injEq] at h
    · exact Q.comparable ⟨x, hx⟩ ⟨y, hy⟩ h
    · exact Or.inl h.le
  let e := Fintype.equivFin (Fin k ⊕ {x // f x ≠ 1})
  let P : ChainPartition α (Fintype.card (Fin k ⊕ {x // f x ≠ 1})) :=
    ⟨e ∘ l, e.surjective.comp onto, fun x y h => comp x y (e.injective h)⟩
  refine ⟨_, P, ?_⟩
  let cap : Fin k ⊕ {x // f x ≠ 1} → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  have fits (x : α) : f x ≤ cap (l x) := by
    by_cases hx : f x = 1
    · simp [cap, l, hx]
    · simpa [cap, l, hx] using (show f x = 0 by have := hf x; omega)
  unfold ChainPartition.price
  rw [← e.sum_comp]
  calc
    _ ≤ ∑ i, cap i := Finset.sum_le_sum fun i _ => Finset.sup_le fun x hx =>
      (e.injective (Finset.mem_filter.mp hx).2 : l x = i) ▸ fits x
    _ = k := by
      dsimp only [cap]
      rw [← Finset.univ_disjSum_univ, Finset.sum_sumElim]
      simp

private theorem binary_tower (f : α → ℕ) :
    ∃ T : Tower α, maxAntichainSize {x // f x = 1} ≤ T.value f := by
  classical
  let k := maxAntichainSize {x // f x = 1}
  obtain ⟨A, hA, hsize⟩ := exists_isAntichain_card_eq_maxAntichainSize (α := {x // f x = 1})
  let S := A.map (Function.Embedding.subtype (fun x => f x = 1))
  have anti : IsAntichain (· ≤ ·) (S : Set α) := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hA hu hv (fun he => hne (congrArg Subtype.val he))
  have size : S.card = k := (Finset.card_map _).trans hsize
  have hk : k ≤ maxAntichainSize α := size ▸ card_le_maxAntichainSize anti
  obtain ⟨T, best⟩ := exists_best_tower f
  refine ⟨T, ?_⟩
  let inc (i : Fin k) := Fin.castLE hk i
  have inj : Function.Injective inc := fun _ _ h =>
    Fin.ext (congrArg (fun j : Fin (maxAntichainSize α) => j.val) h)
  calc
    k = ∑ _ : Fin k, 1 := by simp
    _ ≤ ∑ i, floorWeight f (T.level i) := by
      apply Finset.sum_le_sum_of_injOn inc inj.injOn (Finset.subset_univ _)
      · intro i _
        obtain ⟨x, hx, hfloor⟩ := best (inc i) S anti (size ▸ i.isLt)
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
        exact u.property ▸ hfloor
      · intros
        exact Nat.zero_le _

/-- For binary weights, not necessarily monotone, the unrestricted minimum partition price and
maximum tower value both equal the width of the weight-one vertices (Remark 3.4). Their subtype
inherits the original order: comparisons may pass through zero-weight vertices in a DAG.
The optimizing partition need not have the width of the full poset as its number of blocks. -/
theorem binary_optimal_pair (f : α → ℕ) (hf : ∀ x, f x ≤ 1) :
    let k := maxAntichainSize {x // f x = 1}
    ∃ (n : ℕ) (P : ChainPartition α n) (T : Tower α), P.price f = k ∧ T.value f = k ∧
      (∀ {m} (Q : ChainPartition α m), k ≤ Q.price f) ∧ ∀ U : Tower α, U.value f ≤ k := by
  obtain ⟨n, P, hp⟩ := binary_partition f hf
  obtain ⟨T, ht⟩ := binary_tower f
  have h := value_le_price T P f
  exact ⟨n, P, T, hp.antisymm (ht.trans h), (h.trans hp).antisymm ht,
    fun Q => ht.trans (value_le_price T Q f), fun U => (value_le_price U P f).trans hp⟩

end WeightedDilworth
