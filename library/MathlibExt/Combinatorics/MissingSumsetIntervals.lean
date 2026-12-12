/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SumsetSetsOfSizeK
import MathlibExt.Combinatorics.Additive.Kneser
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Equiv
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Missing intervals in the sizes of iterated sumsets

Translate the least element to zero and project modulo the largest element. Each occupied
coset supplies a new sum at the next step. If the projected second sumset stabilizes, count
how many representatives fit between the endpoints. Otherwise Kneser's theorem forces enough
cosets in the third sumset for all the remaining increments.

Source: Vincent Schinina, *On the Sumset of Sets of Size k*, Theorem 6, p. 10,
<https://math.colgate.edu/~integers/aa31/aa31.pdf#page=10>; Isaac Rajagopal, *Possible Sizes
of Sumsets*, Theorem 1.3 and §2, pp. 1, 3–4, <https://arxiv.org/pdf/2510.23022v1#page=4>.
-/

namespace MetaMathlibExt
namespace MissingSumsetIntervals
open Finset
open scoped Pointwise

section Tripling
variable {Q : Type*} [AddCommGroup Q] [DecidableEq Q]

-- Unless adding B again changes nothing, B meets at least two cosets of the
-- stabilizer. Kneser then charges at least half of |B| to this addition.
private lemma grows_or_stops (S B : Finset Q) (s0 : 0 ∈ S) (b0 : 0 ∈ B) :
    (S + B) + B = S + B ∨ 2 * S.card + B.card ≤ 2 * (S + B).card := by
  classical
  let T := S + B
  let K := AddAction.stabilizer Q (T : Set Q)
  have t0 : 0 ∈ T := by simpa [T] using add_mem_add s0 b0
  have act {x : Q} (hx : x ∈ K) {t : Q} (ht : t ∈ T) : t + x ∈ T := by
    have h : x +ᵥ (T : Set Q) = T := hx
    have : x +ᵥ t ∈ x +ᵥ (T : Set Q) := Set.vadd_mem_vadd_set ht
    simpa [h, add_comm] using this
  have incK : (K : Set Q) ⊆ T := fun x hx => by simpa using act hx t0
  have finite := T.finite_toSet.subset incK
  let F := finite.toFinset
  have mem (x : Q) : x ∈ F ↔ x ∈ K := finite.mem_toFinset
  have zero : 0 ∈ F := (mem 0).mpr K.zero_mem
  by_cases inside : ∀ x ∈ B, x ∈ K
  · left; apply Subset.antisymm _ (subset_add_left T b0)
    intro x hx; obtain ⟨t, ht, b, hb, rfl⟩ := mem_add.mp hx; exact act (inside b hb) ht
  push Not at inside; obtain ⟨x, hx, out⟩ := inside
  let C := ({x} : Finset Q) + F
  have dis : Disjoint F C := disjoint_left.mpr (by
    intro y hy hc; obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hc; obtain rfl := mem_singleton.mp ha
    apply out; simpa using K.sub_mem ((mem _).mp hy) ((mem _).mp hb))
  have csub : C ⊆ B + F := Finset.add_subset_add (singleton_subset_iff.mpr hx) Subset.rfl
  -- The two distinct cosets of the stabilizer are both contained in B + F.
  have two := card_le_card (union_subset (subset_add_right F b0) csub)
  rw [card_union_of_disjoint dis, show C.card = F.card from card_singleton_add _ _] at two
  have kn := MetaMathlibExt.add_kneser (show S.Nonempty from ⟨_, s0⟩) (show B.Nonempty from ⟨_, b0⟩)
  change ((S : Set Q) + (K : Set Q)).ncard + ((B : Set Q) + (K : Set Q)).ncard ≤
    T.card + Nat.card K at kn
  have cF : (F : Set Q) = (K : Set Q) := by ext; exact mem _
  have cK : Nat.card K = F.card := by
    change Nat.card (K : Set Q) = F.card
    rw [Nat.card_coe_set_eq, ← cF, Set.ncard_coe_finset]
  rw [← cF, ← coe_add, ← coe_add, Set.ncard_coe_finset, Set.ncard_coe_finset, cK] at kn
  have a := card_le_card (subset_add_left S zero); have b := card_le_card (subset_add_left B zero)
  exact .inr (by change _ ≤ 2 * T.card; omega)

-- If the third sumset stabilizes and has size below 2|B|, two |B|-element
-- subsets of it must meet: for z in 3B, intersect B with z-B to get z in 2B.
private lemma triple_dichotomy (B : Finset Q) (b0 : 0 ∈ B) :
    (2 • B) + B = 2 • B ∨ 2 * B.card ≤ (3 • B).card := by
  have tri : 3 • B = B + B + B := by rw [show (3:ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
  have b2 : 0 ∈ B + B := by simpa using add_mem_add b0 b0
  rcases grows_or_stops B B b0 b0 with stop | g1
  · exact .inl (by simpa only [two_nsmul] using stop)
  rcases grows_or_stops (B + B) B b2 b0 with stop | g2
  · by_cases big : 2 * B.card ≤ ((B + B) + B).card
    · exact .inr (tri.symm ▸ big)
    · left; rw [two_nsmul]; apply Subset.antisymm _ (subset_add_left _ b0)
      intro z hz; by_contra miss
      let U := (B + B) + B
      change z ∈ U at hz
      have inc : B ⊆ U := (subset_add_left B b0).trans (subset_add_left (B + B) b0)
      have sub : B.image (fun x => z - x) ⊆ U := by
        intro x hx; obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
        have into : U.image (· + b) ⊆ U := by
          intro t ht; obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
          change v + b ∈ B + B + B; rw [← stop]; exact add_mem_add hv hb
        have onto := eq_of_subset_of_card_le into (by
          rw [card_image_of_injective _ (add_left_injective b)])
        obtain ⟨v, hv, eqn⟩ := mem_image.mp (onto.symm ▸ hz); exact (eq_sub_of_add_eq eqn) ▸ hv
      have dis : Disjoint B (B.image (fun x => z - x)) := disjoint_left.mpr (by
        intro x hx ht; obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
        exact miss (by simpa using add_mem_add hx hv))
      have le := card_le_card (union_subset inc sub)
      rw [card_union_of_disjoint dis,
        card_image_of_injective _ (fun a b e => sub_right_inj.mp e)] at le
      exact big (by change 2 * B.card ≤ U.card; omega)
  · right; rw [tri]; omega

private lemma sum_mono (A : Finset Q) (a0 : 0 ∈ A) {i j : ℕ} (ij : i ≤ j) : i • A ⊆ j • A := by
  have one (t : ℕ) : t • A ⊆ (t + 1) • A := by rw [succ_nsmul]; exact subset_add_left _ a0
  exact monotone_nat_of_le_succ one ij

end Tripling

section Ordered
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private noncomputable abbrev quotientDecEq (u : G) : DecidableEq (G ⧸ AddSubgroup.zmultiples u) :=
  Classical.decEq _
attribute [local instance] quotientDecEq

private abbrev proj (u : G) := QuotientAddGroup.mk' (AddSubgroup.zmultiples u)

private lemma gap {u a b : G} (pos : 0 < u) (ab : a < b) (eqn : proj u a = proj u b) :
    a + u ≤ b := by
  obtain ⟨z, h⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp eqn.symm)
  have hz : 1 ≤ z := by
    by_contra! bad; have h' := zsmul_le_zsmul_left pos.le (show z ≤ 0 by omega)
    rw [zero_zsmul, h] at h'; exact (sub_pos.mpr ab).not_ge h'
  have g := zsmul_le_zsmul_left pos.le hz; rw [h, one_zsmul] at g
  exact (le_sub_iff_add_le'.mp g)

omit [LinearOrder G] [IsOrderedAddMonoid G] in
private lemma zero_proj (u : G) : proj u u = 0 :=
  (QuotientAddGroup.eq_zero_iff u).mpr (AddSubgroup.mem_zmultiples u)

private lemma bounds {A : Finset G} {u : G} (bd : ∀ a ∈ A, 0 ≤ a ∧ a ≤ u) {n : ℕ} {x : G}
    (hx : x ∈ n • A) : 0 ≤ x ∧ x ≤ n • u := by
  obtain ⟨f, rfl⟩ := mem_nsmul.mp hx
  constructor
  · exact List.sum_nonneg (fun a ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact (bd _ (f i).prop).1)
  · simpa only [List.length_ofFn] using List.sum_le_length_nsmul (List.ofFn fun i => (f i).val) u
      (List.forall_mem_ofFn_iff.mpr fun i => (bd _ (f i).prop).2)

private lemma base_size {A : Finset G} {u : G} (pos : 0 < u) (a0 : 0 ∈ A) (au : u ∈ A)
    (bd : ∀ a ∈ A, 0 ≤ a ∧ a ≤ u) : (A.image (proj u)).card + 1 = A.card := by
  classical
  let S := A.erase u
  have inj : Set.InjOn (proj u) (S : Set G) := by
    intro a ha b hb eqn
    have al := bd _ (mem_of_mem_erase ha); have bl := bd _ (mem_of_mem_erase hb)
    have an := (mem_erase.mp ha).1; have bn := (mem_erase.mp hb).1
    by_contra ne; rcases lt_or_gt_of_ne ne with lt | lt
    · exact (bl.2.lt_of_ne bn).not_ge ((le_add_of_nonneg_left al.1).trans (gap pos lt eqn))
    · exact (al.2.lt_of_ne an).not_ge ((le_add_of_nonneg_left bl.1).trans (gap pos lt eqn.symm))
  have eqn : A.image (proj u) = S.image (proj u) := by
    rw [← insert_erase au]; simp only [image_insert, zero_proj]; apply insert_eq_of_mem
    exact mem_image.mpr ⟨0, mem_erase.mpr ⟨pos.ne, a0⟩, map_zero _⟩
  rw [eqn, card_image_of_injOn inj]; exact card_erase_add_one au

-- In every occupied coset a new level appears: if the coset was occupied at
-- the previous step, shift its greatest old representative by u.
private lemma increment {A : Finset G} {u : G} (pos : 0 < u) (a0 : 0 ∈ A) (au : u ∈ A) (i : ℕ) :
    (i • A).card + ((i + 1) • A.image (proj u)).card ≤ ((i + 1) • A).card := by
  classical
  let S := i • A; let T := (i + 1) • A
  have st : S ⊆ T := sum_mono A a0 (Nat.le_succ _)
  have incl : T.image (proj u) ⊆ (T \ S).image (proj u) := by
    intro q hq; obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
    by_cases old : t ∈ S
    · let F := S.filter fun s => proj u s = proj u t
      have ne : F.Nonempty := ⟨t, mem_filter.mpr ⟨old, rfl⟩⟩
      let m := F.max' ne
      obtain ⟨ms, mq⟩ := mem_filter.mp (F.max'_mem ne)
      have same : proj u (m + u) = proj u t := by rw [map_add, zero_proj, add_zero]; exact mq
      refine mem_image.mpr ⟨m + u, mem_sdiff.mpr ⟨?_, ?_⟩, same⟩
      · change m + u ∈ (i + 1) • A; rw [succ_nsmul]; exact add_mem_add ms au
      · intro bad; have := F.le_max' _ (mem_filter.mpr ⟨bad, same⟩)
        exact (lt_add_of_pos_right m pos).not_ge this
    · exact mem_image.mpr ⟨t, mem_sdiff.mpr ⟨ht, old⟩, rfl⟩
  have lc := (card_le_card incl).trans card_image_le
  have card := card_sdiff_add_card_eq_card st
  rw [← image_nsmul]; change S.card + (T.image (proj u)).card ≤ T.card; omega

-- Separate successive half - open strips of width u. Projection is injective in
-- one such strip; only the upper endpoint of the closed interval needs an extra place.
private lemma capacity {A : Finset G} {u : G} (pos : 0 < u)
    (bd : ∀ a ∈ A, 0 ≤ a ∧ a ≤ u) (h : ℕ) :
    (h • A).card ≤ h * (h • A.image (proj u)).card + 1 := by
  classical
  let T := h • A
  let F (i : ℕ) := T.filter fun x => x < i • u
  let C (i : ℕ) := T.filter fun x => i • u ≤ x ∧ x < (i + 1) • u
  have cap (i : ℕ) : (F i).card ≤ i * (T.image (proj u)).card := by
    induction i with
    | zero =>
      have emp : F 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        obtain ⟨xt, lt⟩ := mem_filter.mp hx; rw [zero_nsmul] at lt
        exact lt.not_ge (bounds bd xt).1
      simp [emp]
    | succ i ih =>
      have strip : (C i).card ≤ (T.image (proj u)).card := by
        refine card_le_card_of_injOn (proj u)
          (fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1) ?_
        intro a ha b hb eqn
        obtain ⟨la, ra⟩ := (mem_filter.mp ha).2; obtain ⟨lb, rb⟩ := (mem_filter.mp hb).2
        rw [succ_nsmul] at ra rb
        rcases lt_trichotomy a b with lt | eq | lt
        · exact (rb.not_ge ((show i • u + u ≤ a + u from add_le_add_left la u).trans
            (gap pos lt eqn))).elim
        · exact eq
        · exact (ra.not_ge ((show i • u + u ≤ b + u from add_le_add_left lb u).trans
            (gap pos lt eqn.symm))).elim
      have cover : F (i + 1) ⊆ F i ∪ C i := by
        intro x hx; obtain ⟨xt, lt⟩ := mem_filter.mp hx
        rcases lt_or_ge x (i • u) with l | r
        · exact mem_union_left _ (mem_filter.mpr ⟨xt, l⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨xt, r, lt⟩)
      have lim := (card_le_card cover).trans (card_union_le ..)
      rw [Nat.succ_mul]; omega
  have cover : T ⊆ insert (h • u) (F h) := by
    intro x hx; rcases lt_or_eq_of_le (bounds bd hx).2 with lt | eq
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hx, lt⟩)
    · exact mem_insert.mpr (.inl eq)
  have lim := (card_le_card cover).trans (card_insert_le ..)
  have count := cap h
  rw [← image_nsmul]; change T.card ≤ h * (T.image (proj u)).card + 1; omega

private lemma normalized {A : Finset G} {u : G} (pos : 0 < u) (a0 : 0 ∈ A) (au : u ∈ A)
    (bd : ∀ a ∈ A, 0 ≤ a ∧ a ≤ u) (h k ℓ : ℕ) (size : A.card = k) (lh : ℓ + 3 ≤ h)
    (lk : ℓ + 3 ≤ k) :
    (h • A).card ∉ Set.Icc (h * k - h + 1 + ℓ * h + 1) (h * k - h + 1 + ℓ * h + (h - 2 - ℓ)) := by
  classical
  let B := A.image (proj u)
  have b0 : 0 ∈ B := mem_image.mpr ⟨0, a0, map_zero _⟩
  have bk : B.card + 1 = k := (base_size pos a0 au bd).trans size
  rintro ⟨low, up⟩
  have hk : h ≤ h * k := by nlinarith only [Nat.mul_le_mul_left h (by omega : 1 ≤ k)]
  have cap := capacity pos bd h
  change (h • A).card ≤ h * (h • B).card + 1 at cap
  have enough : k + ℓ ≤ (h • B).card := by
    by_contra! small
    have sm := Nat.mul_le_mul_left h (Nat.succ_le_of_lt small)
    have sub := Nat.sub_add_cancel hk
    change h * k - h + 1 + ℓ * h + 1 ≤ _ at low
    nlinarith
  -- In the stable case every increment from the second onward sees all the
  -- projected cosets. Otherwise the increments from the third onward see
  -- at least 2(k-1) of them; the initial increment already sees k-1.
  have lb : k + (h - 1) * (k + ℓ) ≤ (h • A).card := by
    rcases triple_dichotomy B b0 with fixed | big
    · have stable (i : ℕ) (hi : 2 ≤ i) : i • B = 2 • B := by
        induction i, hi using Nat.le_induction with
        | base => rfl
        | succ i hi ih => rw [succ_nsmul, ih, fixed]
      have need : k + ℓ ≤ (2 • B).card := stable h (by omega) ▸ enough
      have linear (n : ℕ) : k + n * (k + ℓ) ≤ ((n + 1) • A).card := by
        induction n with
        | zero => simp [size]
        | succ n ih =>
          have inc := increment pos a0 au (n + 1)
          change ((n + 1) • A).card + ((n + 2) • B).card ≤ _ at inc
          rw [stable (n + 2) (by omega)] at inc; rw [Nat.succ_mul]; omega
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ h)] using linear (h - 1)
    · have two : k + B.card ≤ (2 • A).card := by
        have m := card_le_card (sum_mono B b0 (by decide : 1 ≤ 2)); rw [one_nsmul] at m
        have inc := increment pos a0 au 1; rw [one_nsmul, size] at inc
        change k + (2 • B).card ≤ (2 • A).card at inc; omega
      have linear (n : ℕ) : k + B.card + n * (2 * B.card) ≤ ((n + 2) • A).card := by
        induction n with
        | zero => simpa using two
        | succ n ih =>
          have b := card_le_card (sum_mono B b0 (by omega : 3 ≤ n + 3))
          have inc := increment pos a0 au (n + 2)
          change ((n + 2) • A).card + ((n + 3) • B).card ≤ ((n + 1 + 2) • A).card at inc
          rw [Nat.succ_mul]; omega
      have hb := linear (h - 2); rw [Nat.sub_add_cancel (by omega : 2 ≤ h)] at hb
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le lk
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le lh
      have hc : B.card = ℓ + 2 + j := by omega
      apply le_trans _ hb
      rw [hi, hj, hc, show ℓ + 3 + i - 1 = ℓ + 2 + i by omega,
        show ℓ + 3 + i - 2 = ℓ + 1 + i by omega]
      apply Nat.le.intro (k := (ℓ + 1) * j + i * (j + 1)); ring
  have sub := Nat.sub_add_cancel hk; have sub' := Nat.sub_add_cancel (by omega : 2 + ℓ ≤ h)
  have eqh : h - 2 - ℓ = h - (2 + ℓ) := Nat.sub_sub ..
  have off := Nat.sub_add_cancel (by omega : 1 ≤ h)
  change _ ≤ h * k - h + 1 + ℓ * h + (h - 2 - ℓ) at up
  have calcBound : k + (h - 1) * (k + ℓ) = h * k - h + 1 + ℓ * h + (h - 2 - ℓ) + 1 := by
    have e : (h - 1 + 1) * (k + ℓ) = h * (k + ℓ) := by rw [off]
    rw [eqh]; nlinarith
  omega

private lemma ordered {A : Finset G} (h k ℓ : ℕ) (size : A.card = k) (lh : ℓ + 3 ≤ h)
    (lk : ℓ + 3 ≤ k) :
    (h • A).card ∉ Set.Icc (h * k - h + 1 + ℓ * h + 1) (h * k - h + 1 + ℓ * h + (h - 2 - ℓ)) := by
  classical
  have ne : A.Nonempty := card_pos.mp (by omega)
  let l := A.min' ne; let v := A.max' ne
  have hl : l ∈ A := A.min'_mem _; have hv : v ∈ A := A.max'_mem _
  have lt : l < v := by
    obtain ⟨b, hb, bn⟩ := exists_mem_ne (by omega : 1 < A.card) l
    exact ((A.min'_le b hb).lt_of_ne bn.symm).trans_le (A.le_max' b hb)
  let T := ({-l} : Finset G) + A
  let u := -l + v
  have pos : 0 < u := by dsimp [u]; simpa [add_comm, sub_eq_add_neg] using sub_pos.mpr lt
  have t0 : 0 ∈ T := by simpa using add_mem_add (mem_singleton_self (-l)) hl
  have tu : u ∈ T := add_mem_add (mem_singleton_self (-l)) hv
  have bd (a) (ha : a ∈ T) : 0 ≤ a ∧ a ≤ u := by
    obtain ⟨j, hj, rfl⟩ : ∃ j∈ A,-l + j = a := by simpa [T, mem_add] using ha
    exact ⟨by simpa [add_comm, sub_eq_add_neg] using sub_nonneg.mpr (A.min'_le _ hj),
      add_le_add_right (A.le_max' _ hj) _⟩
  have sizeT : T.card = k := by simpa [T] using size
  have result := normalized pos t0 tu bd h k ℓ sizeT lh lk
  simpa only [T, nsmul_add, nsmul_singleton, card_singleton_add] using result

end Ordered
end MissingSumsetIntervals

open scoped Pointwise in
/-- **Rajagopal's family of missing sumset sizes.** Let $G$ be a torsion-free additive
commutative group and let $h$, $k$ and $\ell$ be natural numbers with $\ell + 3 \le \min(h, k)$.
For every $k$-element set $A \subseteq G$, the $h$-fold sumset $hA$ (the set of sums of $h$
elements of $A$) does not satisfy
$hk - h + 2 + \ell h \le |hA| \le hk - h + 1 + \ell h + (h - 2 - \ell)$.

Equivalently, writing $R_G(h, k)$ for the set of sizes $|hA|$ of $k$-element sets
$A \subseteq G$, $R_G(h, k)$ misses the interval
$[hk - h + 2 + \ell h, hk - h + 1 + \ell h + (h - 2 - \ell)]$ for each
$0 \le \ell \le \min(h, k) - 3$, stated here one $\ell$ at a time. The journal statement does
not name the group; torsion-freeness is the setting of Theorem 4 and Corollary 1, which this
generalizes ($\ell = 0$ is Theorem 4, here also for $k = 3$).

Source: Vincent Schinina, *On the Sumset of Sets of Size k*, INTEGERS 26 (2026),
Article A31, Theorem 6 (`integers-2026-A31-thm-6`, journal version; credited to Rajagopal,
Theorem 1.3). -/
public theorem card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree
    {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
    (h k ℓ : ℕ) (hℓ : ℓ + 3 ≤ min h k) (A : Finset G) (hA : A.card = k) :
    (h • A).card ∉
      Set.Icc (h * k - h + 1 + ℓ * h + 1) (h * k - h + 1 + ℓ * h + (h - 2 - ℓ)) := by
  classical
  let : HasUniqueDiv G := IsAddTorsionFree.hasUniqueDiv
  -- Only the subgroup spanned by A needs an order. A finite integral basis gives it one.
  let M := Submodule.span ℤ (A : Set G)
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  let e := b.repr.toAddEquiv.trans (toLexAddEquiv (Fin r →₀ ℤ))
  let : LinearOrder M := LinearOrder.lift' e e.injective
  let : IsOrderedAddMonoid M :=
    { add_le_add_left := fun a b hab c => by
        change e (a + c) ≤ e (b + c)
        change e a ≤ e b at hab
        simpa only [map_add] using add_le_add_left hab (e c) }
  let : DecidableEq M := LinearOrder.toDecidableEq
  let B : Finset M := A.subtype (· ∈ M)
  have hmap : B.image M.subtype = A := by
    change B.image (Function.Embedding.subtype _) = A
    rw [← Finset.map_eq_image]
    exact Finset.subtype_map_of_mem fun _ ha => Submodule.subset_span ha
  have hinj : Function.Injective M.subtype := Subtype.val_injective
  have hcard : B.card = k := by
    rwa [← hmap, Finset.card_image_of_injective _ hinj] at hA
  have he := MissingSumsetIntervals.ordered h k ℓ hcard (le_min_iff.mp hℓ).1 (le_min_iff.mp hℓ).2
  have same : (h • B).card = (h • A).card := by
    calc _ = ((h • B).image M.subtype).card := (Finset.card_image_of_injective _ hinj).symm
         _ = _ := by rw [Finset.image_nsmul, hmap]
  rw [←same]; exact he

end MetaMathlibExt
