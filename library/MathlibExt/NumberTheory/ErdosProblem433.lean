/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős problem 433
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Erdős problem 433

`MathlibExt.NumberTheory.ErdosProblem433Wanted.erdos433_holds` gives the asymptotic
maximum Frobenius number for a fixed number of generators.
-/

namespace MathlibExt.NumberTheory.ErdosProblem433Wanted

open Filter

/-- The maximal Frobenius number over `k`-element subsets of `[1, n]` with
gcd `1`, ranging only over genuine `FrobeniusNumber` witnesses (sets
with no Frobenius number contribute nothing). -/
noncomputable def maxFrobenius (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ A.card = k ∧
    Finset.gcd A id = 1 ∧ FrobeniusNumber m (A : Set ℕ)}

/-- For every `k ≥ 2`, `maxFrobenius k n / (n ^ 2 / (k - 1)) → 1` as `n → ∞`. -/
def erdos433 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    Filter.Tendsto (fun n : ℕ => (maxFrobenius k n : ℝ) / ((n : ℝ) ^ 2 / ((k : ℝ) - 1)))
      Filter.atTop (nhds 1)

section Helpers

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma shift (s : Finset G) (x : G) :
    ({x} : Finset G) + s = s.image (x + ·) := by
  ext
  simp only [Finset.mem_add, mem_singleton, exists_eq_left, mem_image]

private lemma shiftCard (s : Finset G) (x : G) :
    (({x} : Finset G) + s).card = s.card := by
  rw [shift, card_image_of_injective _ (add_right_injective x)]

-- A smallest set minimizing the boundary is a subgroup after translation.
private lemma atom [Fintype G] (B : Finset G) (hb : 0 ∈ B) (hp : B ≠ univ) :
    ∃ H : Finset G, 0 ∈ H ∧ H + B ≠ univ ∧
      (∀ x ∈ H, ({x} : Finset G) + H = H) ∧
      ∀ S : Finset G, S.Nonempty → S + B ≠ univ →
        S.card + (H + B).card ≤ (S + B).card + H.card := by
  classical
  let D := univ.filter fun S : Finset G => S.Nonempty ∧ S + B ≠ univ
  have hd (S : Finset G) : S ∈ D ↔ S.Nonempty ∧ S + B ≠ univ := by simp [D]
  have hD : D.Nonempty := ⟨{0}, (hd _).2 ⟨singleton_nonempty _, by
    rwa [show ({0} : Finset G) = 0 from rfl, zero_add]⟩⟩
  let f (S : Finset G) := (S + B).card - S.card
  have hf (S : Finset G) : S.card + f S = (S + B).card := by
    have : S ⊆ S + B := fun x hx => mem_add.mpr ⟨x, hx, 0, hb, add_zero _⟩
    exact Nat.add_sub_of_le (card_le_card this)
  obtain ⟨U, hu, hmin⟩ := exists_min_image D f hD
  obtain ⟨V, hv, hsmall⟩ := exists_min_image (D.filter fun S => f S = f U)
    card ⟨U, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨hv, he⟩ := mem_filter.mp hv
  obtain ⟨v, hvv⟩ := ((hd V).mp hv).1
  let H := ({-v} : Finset G) + V
  have h0 : 0 ∈ H := mem_add.mpr ⟨-v, by simp, v, hvv, neg_add_cancel _⟩
  have hc : H.card = V.card := shiftCard _ _
  have he' : (H + B).card = (V + B).card := by unfold H; rw [add_assoc, shiftCard]
  have htop : (H + B).card < Fintype.card G := by
    rw [he', ← card_univ]
    exact card_lt_card (ssubset_univ_iff.mpr ((hd _).mp hv).2)
  have opt (S : Finset G) (hs : S.Nonempty) (ht : S + B ≠ univ) :
      S.card + (H + B).card ≤ (S + B).card + H.card ∧
      (S.card + (H + B).card = (S + B).card + H.card → H.card ≤ S.card) := by
    have h := (hd S).mpr ⟨hs, ht⟩
    have := hmin S h
    have := hf S
    have := hf V
    constructor
    · omega
    · intro eq
      rw [hc]
      exact hsmall S (mem_filter.mpr ⟨h, by omega⟩)
  refine ⟨H, h0, fun e => by rw [e, card_univ] at htop; omega, ?_,
    fun S hs ht => (opt S hs ht).1⟩
  have dual : H.card + (H + B).card ≤ Fintype.card G := by
    let W := (H + B)ᶜ.image (fun x => -x)
    have hw : W.card = Fintype.card G - (H + B).card := by
      unfold W
      rw [card_image_of_injective _ neg_injective, card_compl]
    have sub : W + B ⊆ Hᶜ.image (fun x => -x) := by
      intro z hz
      obtain ⟨y, hy, b, hb', rfl⟩ := mem_add.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨x - b, mem_compl.mpr fun h => mem_compl.mp hx
        (mem_add.mpr ⟨_, h, b, hb', sub_add_cancel _ _⟩), by simp [sub_eq_add_neg, add_comm]⟩
    have bound := card_le_card sub
    rw [card_image_of_injective _ neg_injective, card_compl] at bound
    have pos := card_pos.mpr (show H.Nonempty from ⟨0, h0⟩)
    have ho := opt W (card_pos.mp (by omega)) (fun e => by
      rw [e, card_univ] at bound
      omega)
    have := card_le_univ H
    have := ho.2 (by omega)
    omega
  intro x hx
  let K := ({x} : Finset G) + H
  have ck : K.card = H.card := shiftCard _ _
  have ek : (K + B).card = (H + B).card := by unfold K; rw [add_assoc, shiftCard]
  have hi : (H ∩ K).Nonempty :=
    ⟨x, mem_inter.mpr ⟨hx, mem_add.mpr ⟨x, by simp, 0, h0, add_zero _⟩⟩⟩
  have hi' := opt _ hi (fun e => by
    have h := card_le_card (show (H ∩ K) + B ⊆ H + B from
      add_subset_add inter_subset_left (Subset.refl _))
    rw [e, card_univ] at h
    omega)
  have sub := card_le_card (show (H ∩ K) + B ⊆ (H + B) ∩ (K + B) from inter_add_subset)
  have cu := card_union_add_card_inter (H + B) (K + B)
  have ci := card_union_add_card_inter H K
  have cp := card_pos.mpr hi
  have hu' := opt (H ∪ K) ⟨x, mem_union_left _ hx⟩ (fun e => by
    rw [union_add] at e
    rw [e, card_univ] at cu
    omega)
  rw [union_add] at hu'
  have eq := hi'.2 (by omega)
  have h1 := eq_of_subset_of_card_le (show H ∩ K ⊆ H from inter_subset_left) eq
  exact (eq_of_subset_of_card_le (show H ⊆ K by
    exact h1 ▸ (inter_subset_right : H ∩ K ⊆ K)) ck.le).symm

private lemma subMem {H : Finset G} (hs : ∀ x ∈ H, ({x} : Finset G) + H = H)
    {x y : G} (hx : x ∈ H) (hy : y ∈ H) : x - y ∈ H := by
  rw [← hs y hy, shift] at hx
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
  simpa using hz

-- Fewer than |H| residues are missing from H + B. For a outside H, a failed
-- representation in a + H would force a distinct omission for every element of H.
private lemma seed {H B : Finset G} (h0 : 0 ∈ H) (hb : 0 ∈ B)
    (hs : ∀ x ∈ H, ({x} : Finset G) + H = H) {a : G} (ha : a ∈ B) (hn : a ∉ H)
    (hd : (H + B).card < H.card + B.card) :
    H.card + H.card ≤ (H + B).card ∧ ({a} : Finset G) + H ⊆ B + B := by
  have dis : Disjoint H (({a} : Finset G) + H) := by
    apply disjoint_left.mpr
    intro x hx hy
    rw [shift] at hy
    obtain ⟨y, hym, rfl⟩ := mem_image.mp hy
    exact hn (by simpa using subMem hs hx hym)
  have l : H ⊆ H + B := fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, hb, add_zero _⟩
  have r : ({a} : Finset G) + H ⊆ H + B := by
    rw [add_comm]
    exact add_subset_add (Subset.refl _) (singleton_subset_iff.mpr ha)
  constructor
  · have := card_le_card (union_subset l r)
    rwa [card_union_of_disjoint dis, shiftCard] at this
  intro z hz
  by_contra bad
  let T := (H ∩ B).image (z - ·)
  have ts : T ⊆ ({a} : Finset G) + H := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [shift] at hz ⊢
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_, subMem hs hu (mem_inter.mp hx).1, (add_sub_assoc ..).symm⟩
  have sub : (H \ B) ∪ T ⊆ (H + B) \ B := by
    apply union_subset (sdiff_subset_sdiff l (Subset.refl _))
    intro y hy
    refine mem_sdiff.mpr ⟨r (ts hy), fun h => bad ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact Finset.mem_add.mpr ⟨_, h, x, (mem_inter.mp hx).2, sub_add_cancel _ _⟩
  have c := card_le_card sub
  rw [card_union_of_disjoint (dis.mono sdiff_subset ts), show T.card = (H ∩ B).card from
    card_image_of_injective _ (show Function.Injective (z - ·) from
      fun _ _ h => sub_right_inj.mp h),
    card_sdiff_add_card_inter] at c
  have := card_sdiff_add_card_eq_card (show B ⊆ H + B from fun x hx =>
    Finset.mem_add.mpr ⟨0, h0, x, hx, zero_add _⟩)
  omega

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
private lemma annihilate {H : Finset (ZMod m)}
    (hs : ∀ x ∈ H, ({x} : Finset (ZMod m)) + H = H) {x : ZMod m} (hx : x ∈ H) :
    H.card • x = 0 := by
  have e := congrArg (fun S : Finset (ZMod m) => ∑ y ∈ S, y) (hs x hx)
  rw [shift, sum_image (add_right_injective x).injOn, sum_add_distrib, sum_const] at e
  exact add_right_cancel (e.trans (zero_add _).symm)

-- In one coset the scaled generators are spaced at least m apart.
omit [NeZero m] in
private lemma cheap {A : Finset ℕ} (ha : ∀ x ∈ A, x ≤ m)
    {H B : Finset (ZMod m)} (h0 : 0 ∈ H)
    (hs : ∀ x ∈ H, ({x} : Finset (ZMod m)) + H = H)
    (he : B = A.image Nat.cast) (hc : B.card = A.card)
    (hbig : H.card + H.card ≤ (H + B).card) {b : ZMod m} (hb : b ∈ B) :
    ∃ x ∈ A, b - (x : ZMod m) ∈ H ∧
      (A.card - 1) * x ≤ ((H + B).card - H.card) * m := by
  let T := A.filter fun x : ℕ => b - (x : ZMod m) ∈ H
  have hn : T.Nonempty := by
    rw [he] at hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact ⟨x, mem_filter.mpr ⟨hx, by simpa using h0⟩⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_image T id hn
  have hx' := mem_filter.mp hx
  refine ⟨x, hx'.1, hx'.2, ?_⟩
  have sub : (A \ T).image (Nat.cast : ℕ → ZMod m) ⊆ (H + B) \ ({b} + H) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hy, hny⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨Finset.mem_add.mpr ⟨0, h0, _, he.symm ▸ mem_image_of_mem _ hy,
      zero_add _⟩, fun h => hny (mem_filter.mpr ⟨hy, ?_⟩)⟩
    rw [shift] at h
    obtain ⟨u, hu, eu⟩ := mem_image.mp h
    rw [← eu]
    simpa using subMem hs h0 hu
  have inj : Set.InjOn (Nat.cast : ℕ → ZMod m) A := card_image_iff.mp (he ▸ hc)
  have c := card_le_card sub
  rw [card_image_iff.mpr (inj.mono (show (↑(A \ T) : Set ℕ) ⊆ A from sdiff_subset)),
    card_sdiff_of_subset (show T ⊆ A from filter_subset _ _),
    card_sdiff_of_subset (show ({b} : Finset (ZMod m)) + H ⊆ H + B by
      rw [add_comm]
      exact add_subset_add (Subset.refl _) (singleton_subset_iff.mpr hb)), shiftCard] at c
  let d := (H + B).card - H.card
  let e := A.card - 1 - d
  have ct : e < T.card := by
    have := card_pos.mpr hn
    unfold e d
    omega
  have hp := card_pos.mpr (show H.Nonempty from ⟨0, h0⟩)
  have cost : H.card * x + e * m ≤ H.card * m := by
    by_contra! bad
    have div (y) (hy : y ∈ T) : m ∣ H.card * (y - x) := by
      have t := subMem hs hx'.2 (mem_filter.mp hy).2
      rw [sub_sub_sub_cancel_left] at t
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub (show x ≤ y from hmin y hy),
        ← nsmul_eq_mul]
      exact annihilate hs t
    let f := fun y => H.card * (y - x) / m
    have eq (y) (hy : y ∈ T) : m * f y = H.card * y - H.card * x := by
      unfold f
      rw [Nat.mul_div_cancel' (div y hy), Nat.mul_sub]
    have bound : T.image f ⊆ range e := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      apply mem_range.mpr
      have := eq y hy
      have hxy := Nat.mul_le_mul_left H.card (show x ≤ y from hmin y hy)
      have hym := Nat.mul_le_mul_left H.card (ha y (mem_filter.mp hy).1)
      rw [mul_comm e m] at bad
      exact Nat.lt_of_mul_lt_mul_left (by omega : m * f y < m * e)
    have fi : Set.InjOn f T := by
      intro y hy z hz heq
      have h1 := eq y hy
      rw [heq, eq z hz] at h1
      have := Nat.mul_le_mul_left H.card (show x ≤ y from hmin y hy)
      have := Nat.mul_le_mul_left H.card (show x ≤ z from hmin z hz)
      exact Nat.eq_of_mul_eq_mul_left hp (by omega)
    have := card_le_card bound
    rw [card_image_iff.mpr fi, card_range] at this
    omega
  change _ ≤ d * m
  have hdh : H.card ≤ d := by unfold d; omega
  have he' : A.card - 1 ≤ d + e := by unfold e; omega
  have xm := ha x hx'.1
  have more := Nat.mul_le_mul_left (d - H.card) xm
  rw [Nat.sub_mul, Nat.sub_mul] at more
  nlinarith [Nat.mul_le_mul_right x he', Nat.mul_le_mul_left e xm,
    Nat.mul_le_mul_right x hdh, Nat.mul_le_mul_right m hdh]

-- Charge each step by its cost times the number of generators minus one.
-- Full cosets allow us to use the cheapest lift, so d new residues cost at most d * m.
private lemma grow {A : Finset ℕ} {H B : Finset (ZMod m)} {d : ℕ}
    (hb : 0 ∈ B) (hd : 0 < d)
    (expand : ∀ S : Finset (ZMod m), S.Nonempty → S + B ≠ univ →
      S.card + d ≤ (S + B).card)
    (lift : ∀ b ∈ B, ∃ x ∈ A, b - (x : ZMod m) ∈ H ∧ (A.card - 1) * x ≤ d * m)
    (S : Finset (ZMod m)) (hn : S.Nonempty) (hs : S + H ⊆ S)
    (w : ℕ) (hw : ∀ z ∈ S, ∃ y ∈ AddSubmonoid.closure (A : Set ℕ),
      (y : ZMod m) = z ∧ (A.card - 1) * y ≤ w) (z : ZMod m) :
    ∃ y ∈ AddSubmonoid.closure (A : Set ℕ), (y : ZMod m) = z ∧
      (A.card - 1) * y ≤ w + d * m + (m - S.card) * m := by
  have next (u) (hu : u ∈ S + B) :
      ∃ y ∈ AddSubmonoid.closure (A : Set ℕ), (y : ZMod m) = u ∧
        (A.card - 1) * y ≤ w + d * m := by
    obtain ⟨s, hs', b, hb', rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨x, hx, h, cost⟩ := lift b hb'
    obtain ⟨y, hy, ey, cy⟩ := hw _ (hs (add_mem_add hs' h))
    refine ⟨y + x, add_mem hy (AddSubmonoid.subset_closure hx), ?_, ?_⟩
    · rw [Nat.cast_add, ey, add_assoc, sub_add_cancel]
    · rw [mul_add]
      exact Nat.add_le_add cy cost
  by_cases h : S + B = univ
  · obtain ⟨y, hy, ey, cy⟩ := next z (h.symm ▸ mem_univ _)
    exact ⟨y, hy, ey, by omega⟩
  have hle := expand S hn h
  have bound := card_le_univ (S + B)
  rw [ZMod.card] at bound
  have stable : S + B + H ⊆ S + B := by
    rw [add_right_comm]
    exact add_subset_add hs (Subset.refl _)
  obtain ⟨s, hs'⟩ := hn
  obtain ⟨y, hy, ey, cy⟩ := grow hb hd expand lift (S + B)
    ⟨_, add_mem_add hs' hb⟩ stable (w + d * m) next z
  refine ⟨y, hy, ey, cy.trans ?_⟩
  have := Nat.mul_le_mul_right m (show d + (m - (S + B).card) ≤ m - S.card by omega)
  rw [add_mul] at this
  omega
termination_by m - S.card
decreasing_by
  have := ZMod.card m
  omega

-- Work modulo the largest generator. The initial coset costs two summands,
-- and the last expansion may overshoot the number of remaining residues.
private lemma reach {A : Finset ℕ} (ha : ∀ x ∈ A, 0 < x ∧ x ≤ m) (hm : m ∈ A)
    {g : ℕ} (hg : FrobeniusNumber g (A : Set ℕ)) (z : ZMod m) :
    ∃ y ∈ AddSubmonoid.closure (A : Set ℕ), (y : ZMod m) = z ∧
      (A.card - 1) * y ≤ m * m + 3 * A.card * m := by
  let B := A.image (Nat.cast : ℕ → ZMod m)
  have hb : 0 ∈ B := mem_image.mpr ⟨m, hm, ZMod.natCast_self m⟩
  have hc : B.card = A.card := by
    apply card_image_iff.mpr
    intro x hx y hy e
    have h1 := ha x hx
    have h2 := ha y hy
    have eq : ((x - 1 : ℕ) : ZMod m) = ((y - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub h1.1, Nat.cast_sub h2.1, e]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at eq
    omega
  by_cases hp : B = univ
  · have hz : z ∈ B := hp.symm ▸ mem_univ z
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact ⟨x, AddSubmonoid.subset_closure hx, rfl,
      (Nat.mul_le_mul (show A.card - 1 ≤ 3 * A.card by omega) (ha _ hx).2).trans
        (Nat.le_add_left _ _)⟩
  obtain ⟨H, h0, ht, hs, opt⟩ := atom B hb hp
  have outside : ∃ a ∈ B, a ∉ H := by
    by_contra! bad
    apply ht
    apply eq_univ_of_forall
    intro u
    have all (y : ℕ) (hy : y ∈ AddSubmonoid.closure (A : Set ℕ)) : (y : ZMod m) ∈ H := by
      induction hy using AddSubmonoid.closure_induction with
      | mem x hx => exact bad _ (mem_image_of_mem _ hx)
      | zero => simpa using h0
      | add x y _ _ hx hy =>
        rw [Nat.cast_add, ← hs _ hx]
        exact add_mem_add (mem_singleton_self _) hy
    have hy := all (u.val + m * (g + 1)) ((frobeniusNumber_iff.mp hg).2 _ (by
      have := Nat.mul_le_mul_right (g + 1) (show 1 ≤ m from NeZero.pos m)
      omega))
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at hy
    exact Finset.mem_add.mpr ⟨_, hy, _, hb, add_zero _⟩
  obtain ⟨a, ha', hn⟩ := outside
  have small := opt 0 ⟨0, mem_singleton_self _⟩ (by rwa [zero_add])
  rw [zero_add, show (0 : Finset (ZMod m)).card = 1 from card_singleton _] at small
  obtain ⟨big, start⟩ := seed h0 hb hs ha' hn (by omega)
  let d := (H + B).card - H.card
  have dp : 0 < d := by
    have := card_pos.mpr (show H.Nonempty from ⟨0, h0⟩)
    unfold d
    omega
  have stable : ({a} : Finset (ZMod m)) + H + H ⊆ {a} + H := by
    rw [add_assoc]
    apply add_subset_add (Subset.refl _)
    intro u hu
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hu
    rw [← hs x hx]
    exact add_mem_add (mem_singleton_self _) hy
  have init (u) (hu : u ∈ ({a} : Finset (ZMod m)) + H) :
      ∃ y ∈ AddSubmonoid.closure (A : Set ℕ), (y : ZMod m) = u ∧
        (A.card - 1) * y ≤ 2 * A.card * m := by
    obtain ⟨b, hb', c, hc', rfl⟩ := Finset.mem_add.mp (start hu)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc'
    refine ⟨x + y, add_mem (AddSubmonoid.subset_closure hx) (AddSubmonoid.subset_closure hy),
      Nat.cast_add _ _, ?_⟩
    have h := Nat.mul_le_mul (Nat.sub_le A.card 1) (Nat.add_le_add (ha x hx).2 (ha y hy).2)
    nlinarith
  obtain ⟨y, hy, ey, cy⟩ := grow hb dp (fun S hS hT => by
    have := opt S hS hT
    unfold d
    omega) (fun _ h => cheap (fun x hx => (ha x hx).2) h0 hs rfl hc big h) _
      ⟨_, add_mem_add (mem_singleton_self a) h0⟩ stable _ init z
  refine ⟨y, hy, ey, cy.trans ?_⟩
  have dm := Nat.mul_le_mul_right m (show d ≤ A.card by unfold d; omega)
  have := Nat.mul_le_mul_right m (Nat.sub_le m (({a} : Finset (ZMod m)) + H).card)
  nlinarith

private lemma upper {n g k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (ha : A ⊆ Icc 1 n) (hc : A.card = k) (hg : FrobeniusNumber g (A : Set ℕ)) :
    (k - 1) * g ≤ n * n + 3 * k * n := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  let r := A.max' hn
  have hr : r ∈ A := max'_mem _ _
  have h := mem_Icc.mp (ha hr)
  have : NeZero r := ⟨by omega⟩
  obtain ⟨y, hy, ey, cy⟩ := reach (fun x hx =>
    ⟨(mem_Icc.mp (ha hx)).1, le_max' A x hx⟩) hr hg g
  have lt : g < y := by
    by_contra! le
    have dv := (Nat.modEq_iff_dvd' le).mp ((ZMod.natCast_eq_natCast_iff ..).mp ey)
    obtain ⟨a, ea⟩ := dv
    apply (frobeniusNumber_iff.mp hg).1
    have hsum : y + a • r = g := by rw [smul_eq_mul, mul_comm, ← ea]; omega
    exact hsum ▸ add_mem hy (nsmul_mem (AddSubmonoid.subset_closure hr) a)
  rw [hc] at cy
  exact (Nat.mul_le_mul_left _ lt.le).trans (cy.trans
    (Nat.add_le_add (Nat.mul_le_mul h.2 h.2) (Nat.mul_le_mul_left _ h.2)))

-- Sums of j consecutive-interval generators lie between j times the endpoints.
private lemma lower {k n : ℕ} (hk : 2 ≤ k) (hn : k < n) :
    ∃ g : ℕ, (∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ A.card = k ∧ A.gcd id = 1 ∧
      FrobeniusNumber g (A : Set ℕ)) ∧ n * n ≤ (k - 1) * g + 3 * k * n := by
  let a := n - k + 1
  let A := Icc a n
  have ha : 1 < a := by unfold a; omega
  have he : a + (k - 1) = n := by unfold a; omega
  have h1 : a ∈ A := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2 : a + 1 ∈ A := mem_Icc.mpr ⟨by omega, by omega⟩
  have cop (d : ℕ) (h : ∀ x ∈ A, d ∣ x) : d = 1 :=
    Nat.dvd_one.mp ((Nat.dvd_add_iff_right (h a h1)).mpr (h _ h2))
  obtain ⟨g, hg⟩ := (exists_frobeniusNumber_iff (s := (A : Set ℕ))).mpr
    ⟨cop _ (fun _ h => Nat.setGcd_dvd_of_mem h), fun h => ha.not_ge (mem_Icc.mp h).1⟩
  refine ⟨g, ⟨A, fun x hx => mem_Icc.mpr ⟨ha.le.trans (mem_Icc.mp hx).1,
    (mem_Icc.mp hx).2⟩, ?_, cop _ (fun _ h => gcd_dvd h), hg⟩, ?_⟩
  · unfold A
    rw [Nat.card_Icc]
    omega
  let t := (a - 2) / (k - 1) + 1
  have ht : 1 ≤ t := Nat.succ_pos _
  have hlow : a - 1 ≤ (k - 1) * t := by
    have := Nat.mod_lt (a - 2) (show 0 < k - 1 by omega)
    have := Nat.mod_add_div (a - 2) (k - 1)
    unfold t
    rw [mul_add, mul_one]
    omega
  have gap : (t - 1) * n < t * a - 1 := by
    have h : (k - 1) * (t - 1) ≤ a - 2 := by
      unfold t
      simpa using Nat.mul_div_le (a - 2) (k - 1)
    have e : (t - 1) * n + 2 ≤ t * a := by
      nlinarith [congrArg ((t - 1) * ·) he, congrArg (· * a) (Nat.sub_add_cancel ht),
        Nat.sub_add_cancel (show 2 ≤ a by omega)]
    omega
  have bound : t * a - 1 ≤ g := by
    apply hg.2
    intro h
    have interval (z : ℕ) (hz : z ∈ AddSubmonoid.closure (A : Set ℕ)) :
        ∃ j : ℕ, j * a ≤ z ∧ z ≤ j * n := by
      induction hz using AddSubmonoid.closure_induction with
      | mem x hx => exact ⟨1, by simpa using (mem_Icc.mp hx).1, by simpa using (mem_Icc.mp hx).2⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨i, hi, hi'⟩ := hx
        obtain ⟨j, hj, hj'⟩ := hy
        exact ⟨i + j, by rw [add_mul]; omega, by rw [add_mul]; omega⟩
    obtain ⟨j, hj, hj'⟩ := interval _ h
    rcases lt_or_ge j t with hlt | hge
    · exact gap.not_ge (hj'.trans (Nat.mul_le_mul_right n (by omega)))
    · have := Nat.mul_le_mul_right a hge
      omega
  have ba : t * a ≤ g + 1 := by omega
  have lhs := Nat.mul_le_mul_right a hlow
  have rhs := Nat.mul_le_mul_left (k - 1) ba
  nlinarith [congrArg (· * a) (Nat.sub_add_cancel (show 1 ≤ a by omega)),
    congrArg (· * n) he, congrArg (· * a) he, Nat.mul_le_mul_left (k - 1)
      (show a ≤ n by omega), congrArg (· * n) (Nat.sub_add_cancel (show 1 ≤ k by omega))]

private lemma estimates {k n : ℕ} (hk : 2 ≤ k) (hn : k < n) :
    1 - 3 * (k : ℝ) / n ≤ (maxFrobenius k n : ℝ) / ((n : ℝ) ^ 2 / (k - 1 : ℝ)) ∧
    (maxFrobenius k n : ℝ) / ((n : ℝ) ^ 2 / (k - 1 : ℝ)) ≤ 1 + 3 * (k : ℝ) / n := by
  let S := {g : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ A.card = k ∧ A.gcd id = 1 ∧
    FrobeniusNumber g (A : Set ℕ)}
  obtain ⟨g, hg, lo⟩ := lower hk hn
  have up (y) (hy : y ∈ S) : (k - 1) * y ≤ n * n + 3 * k * n := by
    obtain ⟨A, ha, hc, _, hf⟩ := hy
    exact upper hk ha hc hf
  have bd : BddAbove S := by
    refine ⟨n * n + 3 * k * n, fun y hy => ?_⟩
    exact (Nat.le_mul_of_pos_left y (by omega : 0 < k - 1)).trans (up y hy)
  have hi := up _ (Nat.sSup_mem ⟨g, hg⟩ bd)
  have low := lo.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (k - 1)
    (le_csSup bd (show g ∈ S from hg))) _)
  change (k - 1) * maxFrobenius k n ≤ _ at hi
  change _ ≤ (k - 1) * maxFrobenius k n + _ at low
  have kn : 1 ≤ k := by omega
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi' : ((k : ℝ) - 1) * maxFrobenius k n ≤ (n : ℝ) * n + 3 * k * n := by
    simpa [Nat.cast_sub kn] using
      (Nat.cast_le.mpr hi : (((k - 1) * maxFrobenius k n : ℕ) : ℝ) ≤ ↑(n * n + 3 * k * n))
  have lo' : (n : ℝ) * n ≤ ((k : ℝ) - 1) * maxFrobenius k n + 3 * k * n := by
    simpa [Nat.cast_sub kn] using
      (Nat.cast_le.mpr low : ((n * n : ℕ) : ℝ) ≤ ↑((k - 1) * maxFrobenius k n + 3 * k * n))
  rw [div_div_eq_mul_div]
  constructor <;> field_simp <;> linarith

end Helpers

/--
Resolved true: erdosproblems.com/433 quotes Dixmier: for all 2<=k<n, floor((n-2)/(k-1))(n-k+1)-1
<= g(k,n) <= (floor((n-1)/(k-1))-1)n-1; both sides are n^2/(k-1)(1+o(1)) for fixed k, so the
Lean ratio tends to 1. Lean maxFrobenius takes sSup over k-subsets of [1,n] with gcd 1 having a
Mathlib FrobeniusNumber (sets containing 1 drop out, irrelevant for large n). Polarity holds.
The registry cites the wrong venue for Dixmier. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: Erdos Problems #433,
https://www.erdosproblems.com/433; J. Dixmier, Proof of a conjecture by Erdos and Graham
concerning the problem of Frobenius, J. Number Theory 34 (1990) 198-209,
https://doi.org/10.1016/0022-314X(90)90150-P. Moved from
`OpenConjectures/NumberTheory/ErdosProblem433`.
-/
public theorem erdos433_holds : erdos433 := by
  intro k hk
  have h := tendsto_const_div_atTop_nhds_zero_nat (3 * (k : ℝ))
  have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using one.sub h : Tendsto (fun n : ℕ => 1 - 3 * (k : ℝ) / n) atTop (nhds 1))
    (by simpa using one.add h : Tendsto (fun n : ℕ => 1 + 3 * (k : ℝ) / n) atTop (nhds 1))
  · exact (eventually_gt_atTop k).mono fun _ hn => (estimates hk hn).1
  · exact (eventually_gt_atTop k).mono fun _ hn => (estimates hk hn).2

end MathlibExt.NumberTheory.ErdosProblem433Wanted
