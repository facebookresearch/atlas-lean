/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Combinatorics.Hall.Multiplicity

/-!
# Fair allocation to existing neighbors, with sharp deficiency

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.3, Proposition 6.33, p. 193. Vadhan characterizes lossless condensation by expansion at a
prescribed left-set size. The hereditary quota criterion and maximum partial matching here keep
the available neighbors fixed; they are not the redirection argument of that proposition.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.FairCondenserAllocation

open Finset

variable {X Y : Type*}

/-- **Distinct representatives for partial row quotas.** On the finite active set, each row's
chosen outputs must be existing neighbors, fit its demand, and be disjoint from all other
active rows' choices. Inactive rows need not receive any outputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.33, p. 193, counts the neighborhood of a flat source. The per-row constrained
choice of existing endpoints is defined here. -/
def Legal (S : Finset X) (b : X → ℕ) (N A : X → Finset Y) : Prop :=
  (∀ i ∈ S, A i ⊆ N i ∧ (A i).card ≤ b i) ∧ (S : Set X).PairwiseDisjoint A

/-- **Worst demand deficit over subfamilies.** For each subset of the active rows, compare its
total demand with its distinct available outputs. Natural subtraction is truncated at zero;
the empty subset always supplies a candidate of value zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.33, p. 193, uses expansion for exact-size source sets. The maximum deficit over all
subsets of one active set is introduced here for quota matching. -/
def deficit [DecidableEq Y] (S : Finset X) (b : X → ℕ) (N : X → Finset Y) : ℕ :=
  S.powerset.sup fun T ↦ (∑ i ∈ T, b i) - (T.biUnion N).card

private lemma subtotal [DecidableEq Y] {S T : Finset X} {b : X → ℕ} {N A : X → Finset Y}
    (hA : Legal S b N A) (hT : T ⊆ S) : (∑ i ∈ T, (A i).card) ≤ (T.biUnion N).card := by
  have hd : (T : Set X).PairwiseDisjoint A := fun _ hi _ hj hne ↦ hA.2 (hT hi) (hT hj) hne
  rw [← card_biUnion hd]
  apply card_le_card; intro y hy; obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨i,hi,(hA.1 i (hT hi)).1 hy⟩

/-- **Full quotas require and suffice for hereditary expansion.** On a finite active set with
arbitrary natural demands, a globally disjoint allocation meeting every demand exists exactly
when each subset has at least as many distinct neighbors as its total demand. The proof uses
Hall's theorem with one slot per unit of demand, including no slots for zero-demand rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.3, Proposition 6.33, p. 193, is an exact-size lossless-condenser equivalence. This
allocation equivalence instead applies Hall's theorem with multiplicities. -/
theorem full_iff [DecidableEq Y] (S : Finset X) (b : X → ℕ) (N : X → Finset Y) :
    (∃ A : X → Finset Y, Legal S b N A ∧ ∀ i ∈ S, (A i).card = b i) ↔
      ∀ T ⊆ S, (∑ i ∈ T, b i) ≤ (T.biUnion N).card := by
  classical
  constructor
  · rintro ⟨A,hA,he⟩ T hT
    rw [← sum_congr rfl fun i hi ↦ he i (hT hi)]; exact subtotal hA hT
  · intro hall
    let demand i := if i ∈ S then b i else 0
    have allT (T : Finset X) : (∑ i ∈ T, demand i) ≤ (T.biUnion N).card := by
      simp only [demand, ← sum_filter]; apply (hall _ (show T.filter (· ∈ S) ⊆ S from
        fun i hi ↦ (mem_filter.mp hi).2)).trans
      exact card_le_card (biUnion_subset_biUnion_of_subset_left N (filter_subset ..))
    obtain ⟨f,hf,inj⟩ := exists_injective_sigma_of_sum_le_card_biUnion N demand allT
    let A i := univ.image (f i)
    have cnt i (hi : i ∈ S) : (A i).card = b i := by
      have hfi : Function.Injective (f i) := fun j k e ↦ by
        have eqv := @inj ⟨i,j⟩ ⟨i,k⟩ e
        exact eq_of_heq (Sigma.mk.inj_iff.mp eqv).2
      simp [A, card_image_of_injective _ hfi, demand,hi]
    refine ⟨A, ⟨fun i hi ↦ ⟨?_, (cnt i hi).le⟩, ?_⟩, cnt⟩
    · intro y hy; obtain ⟨j,_,rfl⟩ := mem_image.mp hy; exact hf i j
    · intro i _ j _ hij; apply disjoint_left.mpr; intro y hy hz
      obtain ⟨u,_,hu⟩ := mem_image.mp hy; obtain ⟨v,_,hv⟩ := mem_image.mp hz
      exact hij (congrArg Sigma.fst (@inj ⟨i,u⟩ ⟨j,v⟩ (hu.trans hv.symm)))

private lemma deficit_le [DecidableEq Y] {S : Finset X} {b : X → ℕ} {N A : X → Finset Y}
    (hA : Legal S b N A) : deficit S b N ≤ (∑ i ∈ S, b i) - ∑ i ∈ S, (A i).card := by
  apply Finset.sup_le; intro T hT; have ht := mem_powerset.mp hT
  have h := subtotal hA ht
  have hsub : (∑ i ∈ T, (b i - (A i).card)) ≤ ∑ i ∈ S, (b i - (A i).card) :=
    sum_le_sum_of_subset_of_nonneg ht (by simp)
  rw [sum_tsub_distrib T (fun i hi ↦ (hA.1 i (ht hi)).2),
    sum_tsub_distrib S (fun i hi ↦ (hA.1 i hi).2)] at hsub
  omega

/-- **Maximum fill and an attaining partial allocation.** For the finite active rows and any
nonnegative integer demands, the maximum number of filled slots is total demand minus the
largest subset deficit. The existential witness is a family of globally disjoint subsets of
actual neighbors. Auxiliary dummy endpoints make Hall feasible and are *removed* before
returning this witness; they are not counted or assigned as corrected real outputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.33, p. 193, uses support expansion and edge redirection. The exact deficiency and
optimum constrained to existing neighbors are established here. -/
theorem maximum [DecidableEq Y] (S : Finset X) (b : X → ℕ) (N : X → Finset Y) :
    let Δ := deficit S b N
    let D := ∑ i ∈ S, b i
    (∃ A : X → Finset Y, Legal S b N A ∧ (∑ i ∈ S, (A i).card) = D-Δ) ∧
      ∀ A : X → Finset Y, Legal S b N A → (∑ i ∈ S, (A i).card) ≤ D-Δ := by
  classical
  intro Δ D
  have upper (A : X → Finset Y) (ha : Legal S b N A) : (∑ i ∈ S, (A i).card) ≤ D-Δ := by
    have hl : Δ ≤ D - ∑ i ∈ S, (A i).card := deficit_le ha
    have hd : (∑ i ∈ S, (A i).card) ≤ D := sum_le_sum fun i hi ↦ (ha.1 i hi).2
    omega
  refine ⟨?_, upper⟩
  let graph (i : X) := (N i).disjSum (univ : Finset (Fin Δ))
  have hall (T : Finset X) (ht : T ⊆ S) : (∑ i ∈ T, b i) ≤ (T.biUnion graph).card := by
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp
    · have hdef : (∑ i ∈ T, b i) - (T.biUnion N).card ≤ Δ := le_sup (f := fun U : Finset X ↦
        (∑ i ∈ U, b i) - (U.biUnion N).card) (mem_powerset.mpr ht)
      have he : T.biUnion graph = (T.biUnion N).disjSum (univ : Finset (Fin Δ)) := by
        ext (y|j)
        · simp [graph]
        · simp only [mem_biUnion, graph, inr_mem_disjSum, mem_univ, iff_true]
          exact ⟨hne.choose,hne.choose_spec,trivial⟩
      rw [he, card_disjSum, card_univ, Fintype.card_fin]; omega
  obtain ⟨out,ho,hcnt⟩ := (full_iff S b graph).mpr hall
  let A i := (out i).toLeft
  let B i := (out i).toRight
  have ha : Legal S b N A := by
    refine ⟨fun i hi ↦ ⟨?_, card_toLeft_le.trans (ho.1 i hi).2⟩, ?_⟩
    · intro y hy; exact inl_mem_disjSum.mp ((ho.1 i hi).1 (mem_toLeft.mp hy))
    · intro i hi j hj hne; apply disjoint_left.mpr; intro y h1 h2
      exact disjoint_left.mp (ho.2 hi hj hne) (mem_toLeft.mp h1) (mem_toLeft.mp h2)
  have dis : (S : Set X).PairwiseDisjoint B := by
    intro i hi j hj hne; apply disjoint_left.mpr; intro y h1 h2
    exact disjoint_left.mp (ho.2 hi hj hne) (mem_toRight.mp h1) (mem_toRight.mp h2)
  have hb : (∑ i ∈ S, (B i).card) ≤ Δ := by
    rw [← card_biUnion dis]; simpa using card_le_univ (S.biUnion B)
  have eqc : (∑ i ∈ S, (A i).card) + (∑ i ∈ S, (B i).card) = D := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi ↦ card_toLeft_add_card_toRight.trans (hcnt i hi)
  refine ⟨A, ha, (upper A ha).antisymm ?_⟩; omega

private lemma bounded [DecidableEq Y] (S : Finset X) (b : X → ℕ) (N : X → Finset Y) :
    deficit S b N ≤ ∑ i ∈ S, b i := by
  apply Finset.sup_le; intro T ht
  exact (Nat.sub_le ..).trans (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp ht) (by simp))

/-- **A bottleneck and the structure of every optimal allocation.** A subset of the active
rows has demand equal to its neighborhood size plus the worst deficit. Every maximizing
allocation exhausts this subset's entire real neighborhood and fills every row outside it.
If the deficit vanishes the empty set suffices. The bottleneck depends on the graph and quotas,
not on which maximizing allocation is inspected.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.33, p. 193, gives an exact-size expansion criterion. The bottleneck and its
consequences for all optimal partial assignments are derived here. -/
theorem bottleneck [DecidableEq X] [DecidableEq Y] (S : Finset X) (b : X → ℕ) (N : X → Finset Y) :
    ∃ T ⊆ S, (∑ i ∈ T, b i) = (T.biUnion N).card + deficit S b N ∧
      ∀ A : X → Finset Y, Legal S b N A →
        (∑ i ∈ S, (A i).card) = (∑ i ∈ S, b i) - deficit S b N →
          T.biUnion A = T.biUnion N ∧ ∀ i ∈ S \ T, (A i).card = b i := by
  have witness : ∃ T ⊆ S, (∑ i ∈ T, b i) = (T.biUnion N).card + deficit S b N := by
    by_cases hz : deficit S b N = 0
    · exact ⟨∅, empty_subset _, by simp [hz]⟩
    · obtain ⟨T,hT,he⟩ := exists_mem_eq_sup S.powerset ⟨∅,mem_powerset.mpr (empty_subset _)⟩
        (fun U ↦ (∑ i ∈ U, b i) - (U.biUnion N).card)
      change deficit S b N = _ at he
      exact ⟨T,mem_powerset.mp hT,by omega⟩
  obtain ⟨T,hT,he⟩ := witness
  refine ⟨T,hT,he,?_⟩; intro A ha hfull
  have h1 := subtotal ha hT
  have hrow i (hi : i ∈ S \ T) := (ha.1 i (mem_sdiff.mp hi).1).2
  have h2 := sum_le_sum (s := S \ T) hrow
  have d1 := sum_sdiff hT (f := b)
  have d2 := sum_sdiff hT (f := fun i ↦ (A i).card)
  have hΔ := bounded S b N
  have hc : (∑ i ∈ T, (A i).card) = (T.biUnion N).card := by omega
  have hout : (∑ i ∈ S \ T, (A i).card) = ∑ i ∈ S \ T, b i := by omega
  constructor
  · apply eq_of_subset_of_card_le (fun y hy ↦ ?_) (by
      rw [card_biUnion (show (T : Set X).PairwiseDisjoint A from
        fun i hi j hj h ↦ ha.2 (hT hi) (hT hj) h), hc])
    obtain ⟨i,hi,hyi⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨i,hi,(ha.1 i (hT hi)).1 hyi⟩
  · intro i hi; by_contra h
    exact (sum_lt_sum hrow ⟨i,hi,(hrow i hi).lt_of_ne h⟩).ne hout

/-- **Discard tolerance and hereditary neighborhood tests.** It is possible to leave at most
$g$ slots unfilled precisely when each subset's demand is at most its neighborhood size plus
$g$. This includes $g=0$, nonuniform quotas, and demands larger than the available degree.
A single test on all active rows cannot in general replace the subset tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.3, Proposition 6.33, p. 193, compares a condenser with exact-size expansion. This additive
loss criterion is for partial disjoint neighbor allocations instead. -/
theorem tolerance [DecidableEq Y] (S : Finset X) (b : X → ℕ) (N : X → Finset Y) (g : ℕ) :
    (∃ A : X → Finset Y, Legal S b N A ∧ (∑ i ∈ S, b i) ≤ (∑ i ∈ S, (A i).card) + g) ↔
      ∀ T ⊆ S, (∑ i ∈ T, b i) ≤ (T.biUnion N).card + g := by
  constructor
  · rintro ⟨A,ha,hd⟩ T ht
    have h1 := deficit_le ha
    have h2 := le_sup (s := S.powerset) (f := fun U ↦ (∑ i ∈ U, b i) - (U.biUnion N).card)
      (mem_powerset.mpr ht)
    change _ ≤ deficit S b N at h2; omega
  · intro h; obtain ⟨A,ha,he⟩ := (maximum S b N).1
    have hh : deficit S b N ≤ g := Finset.sup_le fun T ht ↦ by
      have := h T (mem_powerset.mp ht); omega
    exact ⟨A,ha,by omega⟩

/-- **Retaining actual labeled incidences.** Suppose each active row has a finite alphabet of
edge labels, mapped to its neighbors, possibly with parallel edges. There are retained label
sets whose endpoints are globally distinct, whose sizes never exceed the row quotas, and whose
total size attains the optimum. The number of discarded incidences is the original labeled
edge count minus this optimum. No injectivity of the original labeling is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.33, p. 193, reasons about $KD$ edges of a flat source and allows redirection. Here
each selected endpoint must instead come from one of the original labels of its assigned row; no
conclusion about optimal TV under redirection is asserted. -/
theorem labeled {L : Type*} [Fintype L] [DecidableEq Y] (S : Finset X) (b : X → ℕ)
    (edge : X → L → Y) :
    let N i := univ.image (edge i)
    let opt := (∑ i ∈ S, b i) - deficit S b N
    ∃ keep : X → Finset L, (∀ i ∈ S, (keep i).card ≤ b i) ∧
      (∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ keep i, ∀ m ∈ keep j, edge i l = edge j m → i = j ∧ l = m) ∧
      (∑ i ∈ S, (keep i).card) = opt ∧
        (∑ i ∈ S, (Fintype.card L - (keep i).card)) = S.card * Fintype.card L - opt := by
  classical
  intro N opt; obtain ⟨A,ha,hcnt⟩ := (maximum S b N).1
  have rep i (hi : i ∈ S) (y : A i) : ∃ l, edge i l = y.val := by
    obtain ⟨l,_,he⟩ := mem_image.mp ((ha.1 i hi).1 y.property); exact ⟨l,he⟩
  let p i (hi : i ∈ S) (y : A i) := (rep i hi y).choose
  have he i (hi : i ∈ S) (y : A i) : edge i (p i hi y) = y := (rep i hi y).choose_spec
  let keep i := if hi : i ∈ S then univ.image (p i hi) else ∅
  have count i (hi : i ∈ S) : (keep i).card = (A i).card := by
    have hinj : Function.Injective (p i hi) := fun a b hab ↦ Subtype.ext (by
      rw [← he i hi a, ← he i hi b, hab])
    simp [keep,hi,card_image_of_injective _ hinj]
  have hsum : (∑ i ∈ S, (keep i).card) = opt := (sum_congr rfl count).trans hcnt
  refine ⟨keep, fun i hi ↦ (count i hi).le.trans (ha.1 i hi).2, ?_, hsum, ?_⟩
  · intro i hi j hj l hl m hm eqv
    simp only [keep, dite_eq_left hi, dite_eq_left hj, mem_image, mem_univ, true_and] at hl hm
    obtain ⟨y,rfl⟩ := hl; obtain ⟨z,rfl⟩ := hm; rw [he i hi y,he j hj z] at eqv
    have hij : i = j := by
      by_contra h; exact disjoint_left.mp (ha.2 hi hj h) y.property (eqv ▸ z.property)
    subst j; exact ⟨rfl, congrArg (p i hi) (Subtype.ext eqv)⟩
  · rw [sum_tsub_distrib S (fun i _ ↦ card_le_univ (keep i)), hsum]; simp

end MathlibExt.InformationTheory.FairCondenserAllocation
