/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Combinatorics.Additive.CauchyDavenport
import all MathlibExt.Combinatorics.Additive.Kneser
import all MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTermsPlagneMinNsmulCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lev's increment bound for iterated integer sumsets

Project modulo the largest element. Every occupied residue gives a new integer sum.
When the projection is not full, Kneser's bound on the union of stabilizer cosets is
supplemented by counting the integer lifts in one coset absent at the previous step.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*,
INTEGERS 25 (2025), A12, Theorem 13, p. 11,
<https://math.colgate.edu/~integers/z12/z12.pdf#page=11>, attributed there to V. F. Lev.
-/

namespace MetaMathlibExt
namespace LevIncrement

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def coset (H : Finset G) (u : G) := H.image (u + ·)

private lemma mem_coset {H : Finset G} {x u : G} : x ∈ coset H u ↔ x - u ∈ H := by
  constructor
  · intro hx; obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; simpa using hv
  · intro hx; exact mem_image.mpr ⟨_, hx, by abel⟩

private lemma size_coset (H : Finset G) (u : G) : (coset H u).card = H.card :=
  card_image_of_injective _ (add_right_injective u)

private abbrev slice (φ : ℤ →+ G) (S : Finset ℤ) (H : Finset G) (u : G) :=
  S.filter (fun a => φ a ∈ coset H u)

-- At most the total number of holes in B + H can be missing from any one occupied coset.
private lemma slice_one (φ : ℤ →+ G) (A : Finset ℤ) (H : Finset G) (h0 : 0 ∈ H) {u : G}
    (hu : u ∈ A.image φ) : H.card + (A.image φ).card ≤
      (slice φ A H u).card + (A.image φ + H).card := by
  let B := A.image φ
  let C := B + H
  have sub : B ⊆ C := subset_add_left B h0
  have cover : coset H u ⊆ (slice φ A H u).image φ ∪ (C \ B) := by
    intro t ht; by_cases tb : t ∈ B
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp tb
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨ha, ht⟩))
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
      exact mem_union_right _ (mem_sdiff.mpr ⟨add_mem_add hu hv, tb⟩)
  have le := (card_le_card cover).trans (card_union_le ..)
  rw [size_coset] at le
  have im := card_image_le (s := slice φ A H u) (f := φ)
  have diff := card_sdiff_add_card_eq_card sub
  change _ + B.card ≤ _ + C.card; omega

-- In the integers, combining two nonempty fibers loses at most one in their cardinality sum.
private lemma many_lifts (φ : ℤ →+ G) (A : Finset ℤ) (H : Finset G) (h0 : 0 ∈ H)
    (ha : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) (n : ℕ) (t : G) (ht : t ∈ n • A.image φ) :
    (n : ℤ) * ((H.card : ℤ) + (A.image φ).card - (A.image φ + H).card - 1) + 1 ≤
      (slice φ (n • A) H t).card := by
  have nonempty (k : ℕ) {x} (hx : x ∈ k • A.image φ) : (slice φ (k • A) H x).Nonempty := by
    rw [← image_nsmul] at hx; obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact ⟨v, mem_filter.mpr ⟨hv, mem_coset.mpr (by simpa using h0)⟩⟩
  induction n generalizing t with
  | zero =>
    have := card_pos.mpr (nonempty 0 ht)
    simp only [Nat.cast_zero, zero_mul, zero_add]; omega
  | succ n ih =>
    rw [succ_nsmul] at ht
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp ht
    let X := slice φ (n • A) H u; let Y := slice φ A H v
    have le : X + Y ⊆ slice φ ((n + 1) • A) H (u + v) := by
      intro w hw; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hw
      obtain ⟨xa, xb⟩ := mem_filter.mp hx; obtain ⟨ya, yb⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨by rw [succ_nsmul]; exact add_mem_add xa ya, mem_coset.mpr ?_⟩
      rw [map_add, show φ x + φ y - (u + v) = (φ x - u) + (φ y - v) by abel]
      exact ha _ (mem_coset.mp xb) _ (mem_coset.mp yb)
    have hv₁ : v ∈ 1 • A.image φ := by simpa only [one_nsmul] using hv
    have yn : Y.Nonempty := by simpa only [one_nsmul] using nonempty 1 hv₁
    have bound := cauchy_davenport_of_isAddTorsionFree (nonempty n hu) yn
    have card := card_le_card le
    have lo := ih u hu; have one := slice_one φ A H h0 hv
    change X.card + Y.card - 1 ≤ (X + Y).card at bound
    change _ ≤ (X.card : ℤ) at lo
    change _ ≤ Y.card + _ at one
    push_cast; rw [add_mul, one_mul]; omega

-- Kneser's theorem at intermediate powers, using containment of their stabilizers
-- in the final stabilizer. This keeps track of the holes in the original set.
private lemma period_bound (B : Finset G) (b0 : 0 ∈ B) (n : ℕ) (hn : 1 ≤ n) :
    let U := n • B
    let H := U.addStab
    (n : ℤ) * ((B + H).card : ℤ) ≤ U.card + ((n : ℤ) - 1) * H.card := by
  intro U H; let C := B + H
  have bn : B.Nonempty := ⟨0, b0⟩
  have cn : C.Nonempty := bn.add bn.nsmul.addStab
  have eqn : n • C = U := by rw [nsmul_add, nsmul_stabilizer _ n hn, add_addStab]
  have step (j) (hj : 1 ≤ j) (jn : j ≤ n) :
      (j : ℤ) * C.card ≤ (j • C).card + ((j : ℤ) - 1) * H.card := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have prev := ih (by omega)
      have sub : ((j + 1) • C).addStab ⊆ H := by
        have grow : ((j + 1) • C).addStab ⊆ ((j + 1) • C + (n - (j + 1)) • C).addStab :=
          subset_addStab_add_left cn.nsmul
        rwa [← add_nsmul, Nat.add_sub_of_le jn, eqn] at grow
      have kn := Finset.add_kneser (j • C) C
      let J := (j • C + C).addStab
      have j0 : 0 ∈ J := (cn.nsmul.add cn).zero_mem_addStab
      have l := card_le_card (subset_add_left (j • C) j0)
      have r := card_le_card (subset_add_left C j0)
      change ((j • C) + J).card + (C + J).card ≤ (j • C + C).card + J.card at kn
      have card : J.card ≤ H.card := card_le_card (by simpa only [succ_nsmul] using sub)
      rw [succ_nsmul]; push_cast; ring_nf at prev ⊢; omega
  simpa only [eqn] using step n hn le_rfl

-- The endpoint lift is available separately in each residue, regardless of periodicity.
private lemma new_representatives (φ : ℤ →+ G) (A : Finset ℤ) (L : ℤ) (hL : 0 < L)
    (hA : L ∈ A) (kill : φ L = 0) (i : ℕ) :
    ((i + 1) • A).image φ ⊆ (((i + 1) • A) \ (i • A)).image φ := by
  intro u hu; obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  by_cases old : x ∈ i • A
  · let F := (i • A).filter (fun s => φ s = φ x)
    have ne : F.Nonempty := ⟨x, mem_filter.mpr ⟨old, rfl⟩⟩
    let m := F.max' ne
    obtain ⟨hm, eq⟩ := mem_filter.mp (F.max'_mem ne)
    change φ m = φ x at eq
    have nextSum : m + L ∈ (i + 1) • A := by rw [succ_nsmul]; exact add_mem_add hm hA
    refine mem_image.mpr ⟨m + L, mem_sdiff.mpr ⟨nextSum, ?_⟩, by simp [kill, eq]⟩
    intro bad; have le := F.le_max' _ (mem_filter.mpr ⟨bad, by simp [kill, eq]⟩)
    change m + L ≤ m at le; omega
  · exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, old⟩, rfl⟩

-- If every coset was already occupied, adding B fixes U. Its stabilizer then
-- contains a generating set; normalized integer inputs generate the whole residue group.
private lemma new_coset {L : ℕ} [NeZero L] (A : Finset ℤ) (gcd : A.gcd id = 1) (b0 : 0 ∈ A)
    (i : ℕ) :
    let B := A.image (Int.castAddHom (ZMod L))
    let U := (i + 1) • B
    let H := U.addStab
    U = univ ∨ ∃ t ∈ U, t ∉ i • B + H := by
  intro B U H
  have zero : 0 ∈ B := mem_image.mpr ⟨0, b0, map_zero _⟩
  have u0 : 0 ∈ U := zero_mem_nsmul zero
  have un : U.Nonempty := ⟨0, u0⟩
  by_cases full : U ⊆ i • B + H
  · left
    have inside : U + B ⊆ U := by
      calc U + B ⊆ (i • B + H) + B := add_subset_add full Subset.rfl
           _ = U + H := by rw [add_right_comm]; rfl
           _ = U := add_addStab _
    have sub := (add_subset_left_iff un).mp inside
    let K := AddAction.stabilizer (ZMod L) (U : Set (ZMod L))
    have all : AddSubgroup.closure (A : Set ℤ) ≤ K.comap (Int.castAddHom (ZMod L)) := by
      apply (AddSubgroup.closure_le _).mpr; intro x hx
      change (x : ZMod L) ∈ K
      have h := sub (mem_image_of_mem (Int.castAddHom (ZMod L)) hx)
      exact (Set.ext_iff.mp (coe_addStab un) (x : ZMod L)).mp h
    rw [Int.closure_eq_zmultiples_finsetGcd, gcd, Int.zmultiples_one] at all
    apply eq_univ_of_forall; intro x; obtain ⟨z, rfl⟩ := (ZMod.intCast_surjective (n := L)) x
    have mem : (z : ZMod L) ∈ H := by
      change (z : ZMod L) ∈ (U.addStab : Set (ZMod L)); rw [coe_addStab un]
      exact all (show z ∈ (⊤ : AddSubgroup ℤ) by trivial)
    have stay := add_mem_add u0 mem
    rwa [zero_add, add_addStab] at stay
  · right; simpa only [Finset.not_subset] using full

private lemma base_card {L : ℕ} (pos : 0 < L) (A : Finset ℤ) (zero : 0 ∈ A) (last : (L : ℤ) ∈ A)
    (bd : ∀ x ∈ A, 0 ≤ x ∧ x ≤ L) : (A.image (Int.castAddHom (ZMod L))).card + 1 = A.card := by
  let φ := Int.castAddHom (ZMod L)
  let S := A.erase (L : ℤ)
  have neg : (0 : ℤ) ≠ L := by exact_mod_cast pos.ne
  have diff : φ (L : ℤ) = 0 := by simp [φ]
  have eqn : A.image φ = S.image φ := by
    calc A.image φ = (insert (L : ℤ) S).image φ := by rw [insert_erase last]
         _ = S.image φ := by
           rw [image_insert, diff, insert_eq_of_mem]
           exact mem_image.mpr ⟨0, mem_erase.mpr ⟨neg, zero⟩, map_zero _⟩
  have inj : Set.InjOn φ (S : Set ℤ) := by
    intro x hx y hy eq
    obtain ⟨xn, xm⟩ := mem_erase.mp hx; obtain ⟨yn, ym⟩ := mem_erase.mp hy
    have xbd := bd x xm; have ybd := bd y ym
    have same := (ZMod.intCast_eq_intCast_iff x y L).mp eq
    change x % (L : ℤ) = y % L at same
    simpa only [Int.emod_eq_of_lt xbd.1 (lt_of_le_of_ne xbd.2 xn),
      Int.emod_eq_of_lt ybd.1 (lt_of_le_of_ne ybd.2 yn)] using same
  rw [eqn, card_image_of_injOn inj]; exact card_erase_add_one last

private lemma increment_bound {L : ℕ} [NeZero L] (A : Finset ℤ) (a0 : 0 ∈ A) (last : (L : ℤ) ∈ A)
    (bd : ∀ x ∈ A, 0 ≤ x ∧ x ≤ L) (gcd : A.gcd id = 1) (i : ℕ) :
    ((i • A).card : ℤ) + min (L : ℤ) (((i + 1 : ℕ) : ℤ) * ((A.card : ℤ) - 2) + 1) ≤
      ((i + 1) • A).card := by
  let φ := Int.castAddHom (ZMod L)
  let B := A.image φ
  let U := (i + 1) • B
  let H := U.addStab
  let T := (i + 1) • A
  let S := i • A
  let N := T \ S
  have pos := NeZero.pos L
  have zero : 0 ∈ B := mem_image.mpr ⟨0, a0, map_zero _⟩
  have un : U.Nonempty := ⟨0, zero_mem_nsmul zero⟩
  have h0 : 0 ∈ H := un.zero_mem_addStab
  let K := AddAction.stabilizer (ZMod L) (U : Set (ZMod L))
  have period (v : ZMod L) : v ∈ H ↔ v ∈ K := Set.ext_iff.mp (coe_addStab un) v
  have addr : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := fun _ hx _ hy =>
    (period _).mpr (K.add_mem ((period _).mp hx) ((period _).mp hy))
  have st : S ⊆ T := by dsimp [S, T]; rw [succ_nsmul]; exact subset_add_left _ a0
  have diff : N.card + S.card = T.card := card_sdiff_add_card_eq_card st
  have residues : U ⊆ N.image φ := by
    rw [show U = T.image φ from (image_nsmul ..).symm]
    exact new_representatives φ A (L : ℤ) (by exact_mod_cast pos) last (by simp [φ]) i
  have projected : B.card + 1 = A.card := base_card pos A a0 last bd
  rcases new_coset A gcd a0 i (L := L) with eq | ⟨t, ht, fresh⟩
  · have lo := (card_le_card residues).trans card_image_le
    change U = univ at eq; rw [eq, card_univ, ZMod.card] at lo
    change (S.card : ℤ) + min _ _ ≤ T.card
    have cut := min_le_left (L : ℤ) (((i + 1 : ℕ) : ℤ) * ((A.card : ℤ) - 2) + 1)
    omega
  · let D := coset H t
    let F := slice φ T H t
    have dis : F ⊆ N := by
      intro x hx; obtain ⟨xt, xr⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨xt, fun xs => fresh ?_⟩
      have ax : φ x ∈ i • B := by rw [← image_nsmul φ A i]; exact mem_image_of_mem φ xs
      have back := K.neg_mem ((period _).mp (mem_coset.mp xr))
      refine mem_add.mpr ⟨_, ax, _, (period _).mpr back, ?_⟩; abel
    have outside : U \ D ⊆ (N \ F).image φ := by
      intro u hu; obtain ⟨uu, ud⟩ := mem_sdiff.mp hu
      obtain ⟨x, xn, rfl⟩ := mem_image.mp (residues uu)
      exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨xn, fun fx => ud (mem_filter.mp fx).2⟩, rfl⟩
    have out := (card_le_card outside).trans card_image_le
    have rest := card_sdiff_add_card_eq_card dis
    have cover := card_le_card_sdiff_add_card (s := U) (t := D)
    rw [show D.card = H.card from size_coset H t] at cover
    -- Count the new sums outside the chosen coset one residue at a time,
    -- and count every integer lift inside it.
    have count : (U.card : ℤ) + F.card ≤ N.card + H.card := by omega
    have lower := many_lifts φ A H h0 addr (i + 1) t ht
    have kn := period_bound B zero (i + 1) (by omega)
    change ((i + 1 : ℕ) : ℤ) * ((H.card : ℤ) + B.card - (B + H).card - 1) + 1 ≤ F.card at lower
    change ((i + 1 : ℕ) : ℤ) * ((B + H).card : ℤ) ≤ U.card + (((i + 1 : ℕ) : ℤ) - 1) * H.card at kn
    have size : (A.card : ℤ) = B.card + 1 := by exact_mod_cast projected.symm
    change (S.card : ℤ) + min _ _ ≤ T.card
    apply (add_le_add_right (min_le_right ..) _).trans
    rw [size]; push_cast at lower kn ⊢; nlinarith

end LevIncrement

open Finset LevIncrement
open scoped Pointwise

/-- **Lev's lower bound for iterated sumsets.** Let $A$ be a finite set of integers with
$k = |A| \ge 3$ elements, smallest element $\min A = 0$ and $\gcd(A) = 1$. For $n \ge 1$ let
$nA = \{a_1 + \dots + a_n : a_1, \dots, a_n \in A\}$ be the $n$-fold sumset of $A$. Then for
every integer $h \ge 2$,
$$|hA| \ge |(h - 1)A| + \min\{\max A,\ h(k - 2) + 1\}.$$

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 13 (Lev) (`integers-2025-A12-thm-13`). -/
public theorem lev_nsmul_card_ge (A : Finset ℤ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (hnonneg : ∀ a ∈ A, 0 ≤ a) (hgcd : A.gcd id = 1) (h : ℕ) (hh : 2 ≤ h) :
    (((h - 1) • A).card : ℤ) + min (A.max' ⟨0, h0⟩) ((h : ℤ) * (A.card - 2) + 1) ≤
      ((h • A).card : ℤ) := by
  let m := A.max' ⟨0, h0⟩
  have nonneg : 0 ≤ m := A.le_max' _ h0
  have positive : 0 < m := by
    by_contra! bad
    have sub : A ⊆ {0} := by
      intro x hx; have up := A.le_max' _ hx; have low := hnonneg x hx
      apply mem_singleton.mpr; change x ≤ m at up; omega
    have size := card_le_card sub; simp only [card_singleton] at size; omega
  let L := m.toNat
  have eqn : (L : ℤ) = m := Int.toNat_of_nonneg nonneg
  let : NeZero L := ⟨by omega⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  simpa only [Nat.succ_sub_one, eqn, Nat.add_sub_cancel] using increment_bound (L := L) A h0
    (eqn ▸ A.max'_mem _) (fun x hx => ⟨hnonneg _ hx, eqn ▸ A.le_max' _ hx⟩) hgcd i

end MetaMathlibExt
