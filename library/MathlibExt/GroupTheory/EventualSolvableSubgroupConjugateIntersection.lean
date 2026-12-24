/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Eventual trivial intersections of conjugated solvable subgroups

We count even relabelings that separate two solvable permutation groups. At each point
mark the first orbit of size at most four in the descending chain of derived orbits.
A switching argument gives a fixed positive fraction of relabelings for which no two
distinct points in a marked orbit land together in a marked orbit of the other group.

For such a relabeling, if two nonidentity elements match, at least one moves a point
outside its marked orbit. We can then cover both supports of size `m` using at most
`m - 1` representatives in total. This saves a factor of `n` in the count. An exponential
order bound for solvable groups acting on the covers and the cycle-type formula for a
centralizer leave a summable bound over `m`, independent of the groups and the degree.
-/

namespace MathlibExt.GroupTheory.EventualSolvableSubgroupConjugateIntersectionWanted

open Finset Equiv Equiv.Perm MulAction Subgroup
open scoped Pointwise commutatorElement

noncomputable section

section Actions

variable {G X : Type} [Group G] [MulAction G X]

private lemma commutes_on (i : ℕ)
    (h : ∀ a ∈ Subgroup.derivedSeries G (i + 1), ∀ x : X, a • x = x)
    (a b : Subgroup.derivedSeries G i) (x : X) : a • b • x = b • a • x := by
  have e := h _ (commutator_mem_commutator a.property b.property) (b • a • x)
  simpa only [commutatorElement_def, mul_smul, inv_smul_smul, Subgroup.smul_def] using e

variable {A : Subgroup G} [A.Normal]

/-- Suppose the normal subgroup `A` acts by commuting permutations. If `g` fixes `x` and
`t • x`, it fixes `t • y` for every `g`-fixed point `y` in the `A`-orbit of `x`. -/
private lemma translate_fixed (hc : ∀ a b : A, ∀ x : X, a • b • x = b • a • x)
    {g : G} {x y : X} (t : A) (hy : y ∈ orbit A x)
    (hx : g • x = x) (ht : g • t • x = t • x) (hgy : g • y = y) :
    g • t • y = t • y := by
  let u : A := ⟨g * t.val * g⁻¹, Subgroup.Normal.conj_mem _ t.property g⟩
  have hu (z : X) : u • (g • z) = g • t • z := by
    simp only [u, mul_smul, inv_smul_smul, Subgroup.smul_def]
  have hux := hu x
  rw [hx, ht] at hux
  rw [← hu, hgy]
  obtain ⟨a, rfl⟩ := hy
  rw [hc u a, hux, hc a t]

open Classical in
/-- Each extra sample can double the number of points determined by the samples so far. -/
private lemma samples [Fintype X] (hc : ∀ a b : A, ∀ x : X, a • b • x = b • a • x) (x : X) (k : ℕ) :
    ∃ s : Finset X, s ⊆ (orbit A x).toFinset ∧ #s ≤ k + 1 ∧
      ∃ u : Finset X, x ∈ u ∧ u ⊆ (orbit A x).toFinset ∧
        (u = (orbit A x).toFinset ∨ 2 ^ k ≤ #u) ∧
        ∀ g : G, (∀ y ∈ s, g • y = y) → ∀ y ∈ u, g • y = y := by
  let B := (orbit A x).toFinset
  have hx : x ∈ B := Set.mem_toFinset.mpr (mem_orbit_self x)
  induction k with
  | zero =>
    exact ⟨{x}, singleton_subset_iff.mpr hx, by simp, {x}, mem_singleton_self _,
      singleton_subset_iff.mpr hx, Or.inr (by simp), fun _ h ↦ h⟩
  | succ k ih =>
    obtain ⟨s, hs, hsk, u, hxu, hu, hsize, hfix⟩ := ih
    let v := B.filter fun y ↦ ∀ g : G, (∀ z ∈ s, g • z = z) → g • y = y
    have huv : u ⊆ v := fun y hy ↦ mem_filter.mpr ⟨hu hy, fun g hg ↦ hfix g hg y hy⟩
    by_cases he : B ⊆ v
    · exact ⟨s, hs, by omega, B, hx, Subset.rfl, Or.inl rfl,
        fun g hg y hy ↦ (mem_filter.mp (he hy)).2 g hg⟩
    obtain ⟨y, hy, hyv⟩ := not_subset.mp he
    obtain ⟨t, rfl⟩ := Set.mem_toFinset.mp hy
    have hd : Disjoint u (u.image (fun z ↦ t • z)) := by
      refine disjoint_left.mpr ?_
      intro w hw hw'
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw'
      apply hyv
      refine mem_filter.mpr ⟨hy, fun g hg ↦ ?_⟩
      exact translate_fixed hc t (mem_orbit_symm.mp (Set.mem_toFinset.mp (hu hz)))
        (hfix g hg _ hz) (hfix g hg _ hw) (hfix g hg x hxu)
    refine ⟨insert (t • x) s, insert_subset hy hs,
      (card_insert_le _ _).trans (by omega), u ∪ u.image (fun z ↦ t • z),
      mem_union_left _ hxu, union_subset hu ?_, Or.inr ?_, ?_⟩
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
      exact Set.mem_toFinset.mpr (mapsTo_smul_orbit t x (Set.mem_toFinset.mp (hu hz)))
    · have hne : u ≠ B := fun h ↦ he (h ▸ huv)
      rw [card_union_of_disjoint hd, card_image_of_injective _ (MulAction.injective t), pow_succ]
      have := hsize.resolve_left hne
      omega
    · intro g hg w hw
      have hf := hfix g fun z hz ↦ hg z (mem_insert_of_mem hz)
      rcases mem_union.mp hw with hw | hw
      · exact hf w hw
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
      exact translate_fixed hc t (Set.mem_toFinset.mp (hu hz)) (hf x hxu)
        (hg _ (mem_insert_self _ _)) (hf _ hz)

private lemma sample_cost {b : ℕ} (hb : 0 < b) : b ^ (Nat.log 2 b + 1) ≤ 16 ^ (b - 1) := by
  by_cases h : b = 1
  · simp [h]
  have budget (d : ℕ) (hd : 1 ≤ d) : (d + 1) ^ 2 + 4 ≤ 4 * 2 ^ d := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ (2 : ℕ) n]; nlinarith
  calc
    _ ≤ (2 ^ (Nat.log 2 b + 1)) ^ (Nat.log 2 b + 1) :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le _
    _ ≤ (2 ^ 4) ^ (b - 1) := by
      rw [← pow_mul, ← pow_mul, ← sq]
      have := budget _ (Nat.log_pos (by decide : 1 < 2) (show 2 ≤ b by omega))
      have := Nat.pow_log_le_self 2 hb.ne'
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := rfl

private def blocks (A : Subgroup G) [A.Normal] (X : Type) [MulAction G X] :
    SubMulAction G (Set X) where
  carrier := Set.range (orbit A : X → Set X)
  smul_mem' g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨g • x, (smul_orbit_eq_orbit_smul A x g).symm⟩

private def blockOf (A : Subgroup G) [A.Normal] (x : X) : blocks A X :=
  ⟨orbit A x, x, rfl⟩

private lemma blockOf_smul (g : G) (x : X) : blockOf A (g • x) = g • blockOf A x :=
  Subtype.ext (smul_orbit_eq_orbit_smul A x g).symm

private lemma blockOf_eq {x : X} {q : blocks A X} : blockOf A x = q ↔ x ∈ q.val := by
  obtain ⟨_, y, rfl⟩ := q
  exact Subtype.ext_iff.trans orbit_eq_iff

private lemma fixes_blocks (a : G) (ha : a ∈ A) (q : blocks A X) : a • q = q := by
  obtain ⟨_, x, rfl⟩ := q
  exact Subtype.ext (smul_orbit (⟨a, ha⟩ : A) x)

variable [Fintype X]

open Classical in
private lemma block_samples (hc : ∀ a b : A, ∀ x : X, a • b • x = b • a • x)
    (q : blocks A X) : ∃ s : Finset X, s ⊆ q.val.toFinset ∧
      Fintype.card q.val ^ #s ≤ 256 ^ (Fintype.card q.val - 1) ∧
      ∀ g : G, (∀ y ∈ s, g • y = y) → ∀ y ∈ q.val, g • y = y := by
  obtain ⟨_, x, rfl⟩ := q
  let b := #(orbit A x).toFinset
  have hb : 0 < b := card_pos.mpr ⟨x, Set.mem_toFinset.mpr (mem_orbit_self x)⟩
  obtain ⟨s, hs, hk, u, _, hu, hsize, hf⟩ := samples hc x (Nat.log 2 b + 1)
  have he := hsize.resolve_right (not_le_of_gt
    ((card_le_card hu).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b)))
  subst u
  refine ⟨s, hs, ?_, fun g hg y hy ↦ hf g hg y (Set.mem_toFinset.mpr hy)⟩
  change Fintype.card (orbit A x) ^ #s ≤ 256 ^ (Fintype.card (orbit A x) - 1)
  rw [← Set.toFinset_card]
  calc
    b ^ #s ≤ b ^ ((Nat.log 2 b + 1) * 2) := Nat.pow_le_pow_right hb (by omega)
    _ ≤ (16 ^ (b - 1)) ^ 2 := by rw [pow_mul]; exact Nat.pow_le_pow_left (sample_cost hb) _
    _ = 256 ^ (b - 1) := by rw [← pow_mul, mul_comm, pow_mul]; rfl

open Classical in
private lemma sum_blocks [Fintype (blocks A X)] :
    Fintype.card (blocks A X) + ∑ q : blocks A X, (Fintype.card q.val - 1) =
      Fintype.card X := by
  have h := sum_card_fiberwise_eq_card_filter univ univ (blockOf A : X → blocks A X)
  simp only [mem_univ, filter_true, card_univ] at h
  have h1 : Fintype.card (blocks A X) = ∑ _ : blocks A X, (1 : ℕ) := by simp
  rw [← h, h1, ← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  have e : univ.filter (fun x : X ↦ blockOf A x = q) = q.val.toFinset := by
    ext; simp [blockOf_eq]
  rw [e, Set.toFinset_card]
  obtain ⟨_, x, rfl⟩ := q
  have hp : 0 < Fintype.card (orbit A x) := Fintype.card_pos_iff.mpr ⟨⟨x, mem_orbit_self x⟩⟩
  exact Nat.add_sub_of_le hp

/-- Count distinct permutations, not group elements: the action on the blocks need not be
faithful. For each block action choose a lift, so the remaining data are images of samples
under a permutation stabilizing every block. -/
private lemma action_bound (d : ℕ)
    (hd : ∀ a ∈ Subgroup.derivedSeries G d, ∀ x : X, a • x = x)
    {S : Type} [Fintype S] (e : S → G)
    (he : ∀ s t, (∀ x : X, e s • x = e t • x) → s = t) :
    Fintype.card S ≤ 256 ^ Fintype.card X := by
  classical
  induction d generalizing S X with
  | zero =>
    have : Subsingleton S := ⟨fun s t ↦ he s t fun x ↦
      (hd _ (mem_top _) x).trans (hd _ (mem_top _) x).symm⟩
    exact (Fintype.card_le_one_iff_subsingleton.mpr this).trans
      (Nat.succ_le_of_lt (by positivity))
  | succ i ih =>
    let N := Subgroup.derivedSeries G i
    let Q := blocks N X
    let _ : Fintype Q := Fintype.ofFinite _
    let p (s : S) (q : Q) := e s • q
    let P := Set.range p
    let f : S → P := Set.rangeFactorization p
    have hf : Function.Surjective f := Set.rangeFactorization_surjective
    let r := Function.surjInv hf
    have hr (t : P) (q : Q) : e (r t) • q = t.val q :=
      congrFun (congrArg Subtype.val (Function.surjInv_eq hf t)) q
    have hP : Fintype.card P ≤ 256 ^ Fintype.card Q := by
      apply ih (X := Q) (fun a ha ↦ fixes_blocks (A := N) a ha) (e ∘ r)
      exact fun s t h ↦ Subtype.ext (funext fun q ↦ (hr s q).symm.trans ((h q).trans (hr t q)))
    let a (s : S) := (e (r (f s)))⁻¹ * e s
    have ha (s : S) (q : Q) : a s • q = q := by
      unfold a
      rw [mul_smul, inv_smul_eq_iff]
      exact (hr (f s) q).symm
    choose u hu hcost hfix using block_samples (commutes_on i hd)
    let C := (q : Q) → (u q) → q.val
    let code (s : S) : C := fun q z ↦ ⟨a s • (z.val : X), by
      rw [← blockOf_eq, blockOf_smul, (blockOf_eq.mpr (Set.mem_toFinset.mp (hu q z.property))), ha]⟩
    have hinj : Function.Injective (fun s ↦ (f s, code s)) := by
      intro s t h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      apply he
      intro x
      let q := blockOf N x
      have hh : ∀ y ∈ u q, ((a t)⁻¹ * a s) • y = y := by
        intro y hy
        rw [mul_smul, inv_smul_eq_iff]
        exact congrArg Subtype.val (congrFun (congrFun h₂ q) ⟨y, hy⟩)
      have h₃ := hfix q _ hh x (mem_orbit_self x)
      rw [mul_smul, inv_smul_eq_iff] at h₃
      simp only [a, mul_smul, h₁] at h₃
      exact MulAction.injective _ h₃
    have hC : Fintype.card C ≤ 256 ^ (∑ q : Q, (Fintype.card q.val - 1)) := by
      unfold C
      rw [Fintype.card_pi, ← prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod fun q _ ↦ ?_
      rw [Fintype.card_fun, Fintype.card_coe]
      exact hcost q
    have h := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod] at h
    refine h.trans ((Nat.mul_le_mul hP hC).trans_eq ?_)
    rw [← pow_add, sum_blocks]

end Actions

variable {X : Type} [Fintype X] [DecidableEq X]

private lemma supported_count (H : Subgroup (Perm X)) [Group.IsSolvable H]
    (s : Finset (Perm X)) (u : Finset X) (h : ∀ g ∈ s, g ∈ H ∧ g.support ⊆ u) :
    #s ≤ 256 ^ #u := by
  let F := fixingSubgroup H (u : Set X)ᶜ
  let Y := SubMulAction.ofFixingSubgroup H (u : Set X)ᶜ
  let _ : Fintype Y := Fintype.ofFinite _
  have hY : Fintype.card Y = #u := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (↥((u : Set X)ᶜᶜ)) = _
    rw [compl_compl, Nat.card_eq_fintype_card, ← Set.toFinset_card, Finset.toFinset_coe]
  have ho (g : s) (x : X) (hx : x ∉ u) : g.val x = x :=
    notMem_support.mp (fun hm ↦ hx ((h _ g.property).2 hm))
  let e (g : s) : F := ⟨⟨g.val, (h _ g.property).1⟩, (mem_fixingSubgroup_iff H).mpr (ho g)⟩
  obtain ⟨d, hd⟩ := Group.IsSolvable.solvable (G := F)
  rw [← Fintype.card_coe, ← hY]
  apply action_bound (X := Y) d (by simp [hd]) e
  intro g k hk
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  by_cases hx : x ∈ u
  · exact congrArg Subtype.val (hk ⟨x, not_not.mpr hx⟩)
  · exact (ho g x hx).trans (ho k x hx).symm

section Covers

variable (H : Subgroup (Perm X))

section
omit [DecidableEq X]

open Classical in
private def cell (i : ℕ) (x : X) := (orbit (Subgroup.derivedSeries H i) x).toFinset

private lemma cell_self (i : ℕ) (x : X) : x ∈ cell H i x := by
  classical
  exact Set.mem_toFinset.mpr (mem_orbit_self _)

private lemma cell_eq {i : ℕ} {x y : X} (hy : y ∈ cell H i x) : cell H i y = cell H i x := by
  classical
  unfold cell
  rw [orbit_eq_iff.mpr (Set.mem_toFinset.mp hy)]

private lemma cell_nested {i j : ℕ} (hij : i ≤ j) {x y z : X}
    (hz : z ∈ cell H i x) (hz' : z ∈ cell H j y) : cell H j y ⊆ cell H i x := by
  classical
  rw [← cell_eq H hz, ← cell_eq H hz']
  intro w hw
  obtain ⟨a, rfl⟩ := Set.mem_toFinset.mp hw
  exact Set.mem_toFinset.mpr ⟨⟨a.val, Subgroup.derivedSeries_antitone H hij a.property⟩, rfl⟩

variable [Group.IsSolvable H]

private lemma small_exists (x : X) : ∃ i, #(cell H i x) ≤ 4 := by
  classical
  obtain ⟨d, hd⟩ := Group.IsSolvable.solvable (G := H)
  refine ⟨d, le_trans (card_le_one_iff.mpr ?_) (by decide)⟩
  have he {y : X} (hy : y ∈ cell H d x) : y = x := by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Set.mem_toFinset.mp hy
    rw [hd, mem_bot] at ha
    simp [Subgroup.smul_def, ha]
  exact fun _ _ h h' ↦ (he h).trans (he h').symm

private def depth (x : X) := Nat.find (small_exists H x)

private def near (x : X) := cell H (depth H x) x

private lemma near_size (x : X) : #(near H x) ≤ 4 := Nat.find_spec (small_exists H x)

private lemma near_self (x : X) : x ∈ near H x := cell_self H _ _

private lemma near_eq {x y : X} (hy : y ∈ near H x) : near H y = near H x := by
  have e := cell_eq H hy
  have h : depth H y ≤ depth H x :=
    Nat.find_min' (small_exists H y) (e.symm ▸ near_size H x : #(cell H (depth H x) y) ≤ 4)
  have h' : depth H x ≤ depth H y := by
    have hx : x ∈ cell H (depth H y) y :=
      cell_nested H h (cell_self H _ y) hy (cell_self H _ x)
    exact Nat.find_min' (small_exists H x) (by rw [cell_eq H hx]; exact near_size H y)
  unfold near
  rw [le_antisymm h h', e]

end

/-- At the last level before a small orbit, motion to another child displaces at
least half the parent. Otherwise each translation has two fixed endpoints, so on the
child orbits the permutation commutes with all translations and fixes a point. -/
private lemma displacement (g : H) (i : ℕ) (x : X) (h : g.val x ∉ cell H (i + 1) x) :
    #(cell H i x) ≤ 2 * #(cell H i x ∩ g.val.support) := by
  classical
  let A := Subgroup.derivedSeries H i
  let B := Subgroup.derivedSeries H (i + 1)
  let U := cell H i x
  let F := U \ g.val.support
  have hfix {z : X} (hz : z ∈ F) : g • blockOf B z = blockOf B z := by
    rw [← blockOf_smul, show g • z = z from notMem_support.mp (mem_sdiff.mp hz).2]
  by_contra! hn
  have hf : #(U ∩ g.val.support) < #F := by
    have := card_inter_add_card_sdiff U g.val.support
    change 2 * #(U ∩ g.val.support) < #U at hn
    unfold F
    omega
  have pair (t : A) : ∃ z ∈ F, t • z ∈ F := by
    by_contra! he
    apply hf.not_ge
    apply card_le_card_of_injOn (fun z ↦ t • z) _ (MulAction.injective t).injOn
    intro z hz
    have hz' : t • z ∈ U := Set.mem_toFinset.mpr
      (mapsTo_smul_orbit t x (Set.mem_toFinset.mp (mem_sdiff.mp hz).1))
    exact mem_inter.mpr ⟨hz', by_contra fun hh ↦ he z hz (mem_sdiff.mpr ⟨hz', hh⟩)⟩
  obtain ⟨w, hw⟩ := card_pos.mp (Nat.zero_lt_of_lt hf)
  obtain ⟨t, ht⟩ := mem_orbit_symm.mp (Set.mem_toFinset.mp (mem_sdiff.mp hw).1)
  obtain ⟨z, hz, htz⟩ := pair t
  have hp (a : A) (y : X) : a • blockOf B y = blockOf B (a • y) :=
    (blockOf_smul a.val y).symm
  have hwz : blockOf B w ∈ orbit A (blockOf B z) := by
    obtain ⟨a, ha⟩ := Set.mem_toFinset.mp (show w ∈ cell H i z by
      rw [cell_eq H (mem_sdiff.mp hz).1]; exact (mem_sdiff.mp hw).1)
    exact ⟨a, (hp a z).trans (congrArg (blockOf B) ha)⟩
  have he := translate_fixed (commutes_on i (X := blocks B X) (fun a ha ↦ fixes_blocks a ha))
    t hwz (hfix hz) (by rw [hp]; exact hfix htz) (hfix hw)
  change t • w = x at ht
  rw [hp, ht, ← blockOf_smul] at he
  exact h (Set.mem_toFinset.mpr (blockOf_eq.mp he))

variable [Group.IsSolvable H]

private def level (g : Perm X) (x : X) :=
  if g x ∈ near H x then depth H x else depth H x - 1

private def patch (g : Perm X) (x : X) := cell H (level H g x) x

private lemma patch_size {g : Perm X} (hg : g ∈ H) {x : X} (hx : x ∈ g.support) :
    #(patch H g x) ≤ 2 * #(patch H g x ∩ g.support) ∧
    2 ≤ #(patch H g x ∩ g.support) ∧ (g x ∉ near H x → 4 < #(patch H g x)) := by
  classical
  by_cases hy : g x ∈ near H x
  · have hp : patch H g x = near H x := by rw [patch, level, ite_eq_left hy]; rfl
    rw [hp]
    have h2 : 1 < #(near H x ∩ g.support) := by
      refine one_lt_card.mpr ⟨x, mem_inter.mpr ⟨near_self H x, hx⟩, g x,
        mem_inter.mpr ⟨hy, mem_support.mpr ?_⟩, (mem_support.mp hx).symm⟩
      exact g.injective.ne (mem_support.mp hx)
    have := near_size H x
    exact ⟨by omega, h2, fun h ↦ (h hy).elim⟩
  · have h0 : depth H x ≠ 0 := by
      intro he
      apply hy
      unfold near cell
      rw [he]
      exact Set.mem_toFinset.mpr ⟨⟨⟨g, hg⟩, mem_top _⟩, rfl⟩
    let i := depth H x - 1
    have hi : i + 1 = depth H x := by unfold i; omega
    have h4 : 4 < #(cell H i x) := lt_of_not_ge (Nat.find_min (small_exists H x)
      (show i < depth H x by omega))
    have hd := displacement H ⟨g, hg⟩ i x (by rw [hi]; exact hy)
    have hp : patch H g x = cell H i x := by simp [patch, level, hy, i]
    rw [hp]
    exact ⟨hd, by change #(cell H i x) ≤ 2 * #(cell H i x ∩ g.support) at hd; omega,
      fun _ ↦ h4⟩

/-- Take maximal patches first. They are disjoint, since derived orbits are nested or
disjoint. A move outside the small neighborhood forces one patch to use at least three
points of support, including when entire two-point blocks move. -/
private lemma cover_aux {g : Perm X} (hg : g ∈ H) (T : Finset X) (hT : T ⊆ g.support)
    (hclosed : ∀ y ∈ T, patch H g y ∩ g.support ⊆ T) :
    ∃ s : Finset X, T ⊆ s.biUnion (patch H g) ∧ #(s.biUnion (patch H g)) ≤ 2 * #T ∧
      2 * #s ≤ #T ∧ (2 * #s = #T → ∀ y ∈ T, g y ∈ near H y) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp⟩
    obtain ⟨x, hx, hmin⟩ := exists_min_image T (level H g) hne
    let B := patch H g x
    let R := T \ B
    have hsub : R ⊂ T := ssubset_iff_of_subset (sdiff_subset) |>.mpr
      ⟨x, hx, fun h ↦ (mem_sdiff.mp h).2 (cell_self H _ x)⟩
    have hc : ∀ y ∈ R, patch H g y ∩ g.support ⊆ R := by
      intro y hy z hz
      obtain ⟨hyT, hyB⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨hclosed y hyT hz, fun hzB ↦ hyB ?_⟩
      exact cell_nested H (hmin y hyT) hzB (mem_inter.mp hz).1 (cell_self H _ y)
    obtain ⟨s, hs, hsize, hcard, he⟩ := ih R hsub (sdiff_subset.trans hT) hc
    have hsum : #(B ∩ g.support) + #R = #T := by
      have e : B ∩ g.support = T ∩ B := by
        ext y
        exact ⟨fun h ↦ mem_inter.mpr ⟨hclosed x hx h, (mem_inter.mp h).1⟩,
          fun h ↦ mem_inter.mpr ⟨(mem_inter.mp h).2, hT (mem_inter.mp h).1⟩⟩
      rw [e]
      exact card_inter_add_card_sdiff _ _
    obtain ⟨hb, hb2, _⟩ := patch_size H hg (hT hx)
    change #B ≤ 2 * #(B ∩ g.support) at hb
    change 2 ≤ #(B ∩ g.support) at hb2
    have hi := card_insert_le x s
    refine ⟨insert x s, ?_, ?_, by omega, ?_⟩
    · rw [biUnion_insert]
      intro y hy
      exact mem_union.mpr (or_iff_not_imp_left.mpr fun h ↦ hs (mem_sdiff.mpr ⟨hy, h⟩))
    · rw [biUnion_insert]
      exact (card_union_le B _).trans (by omega)
    · intro heq y hy
      by_cases hyB : y ∈ B
      · have hle : patch H g y ⊆ B :=
          cell_nested H (hmin y hy) hyB (cell_self H _ y)
        have := card_le_card hle
        exact by_contra fun h ↦ (show ¬4 < #(patch H g y) by omega)
          ((patch_size H hg (hT hy)).2.2 h)
      · exact he (by omega) y (mem_sdiff.mpr ⟨hy, hyB⟩)

private def covered (S V : Finset X) :=
  S.biUnion fun x ↦ if x ∈ V then near H x else cell H (depth H x - 1) x

private lemma cover_exists {g : Perm X} (hg : g ∈ H) {m j : ℕ}
    (hm : #g.support = m) (hj : j ≤ Fintype.card X) (hk : (m - 1) / 2 ≤ j)
    (he : (∀ y ∈ g.support, g y ∈ near H y) → m / 2 ≤ j) :
    ∃ U ∈ powersetCard j (univ : Finset X), ∃ S ∈ U.powerset, ∃ V ∈ U.powerset,
      g.support ⊆ covered H S V ∧ #(covered H S V) ≤ 2 * m := by
  obtain ⟨s, hs, hsize, hcard, hnear⟩ :=
    cover_aux H hg g.support Subset.rfl (fun _ _ ↦ inter_subset_right)
  have hsj : #s ≤ j := by
    rcases hcard.eq_or_lt with h | h
    · have := he (hnear h)
      omega
    · omega
  obtain ⟨U, hu, hu', hju⟩ := exists_subsuperset_card_eq (subset_univ s) hsj (by simpa using hj)
  let V := s.filter (fun x ↦ g x ∈ near H x)
  refine ⟨U, mem_powersetCard.mpr ⟨hu', hju⟩, s, mem_powerset.mpr hu, V,
    mem_powerset.mpr ((filter_subset _ _).trans hu), ?_⟩
  have hcov : covered H s V = s.biUnion (patch H g) := by
    apply biUnion_congr rfl
    intro x hx
    by_cases h : g x ∈ near H x
    · rw [ite_eq_left (mem_filter.mpr ⟨hx, h⟩), patch, level, ite_eq_left h]; rfl
    · rw [ite_eq_right (show x ∉ V from fun e ↦ h (mem_filter.mp e).2), patch, level,
        ite_eq_right h]
  rw [hcov, ← hm]
  exact ⟨hs, hsize⟩

end Covers

private lemma count_cover {α β : Type} (s : Finset α) (t : Finset β) (p : α → β → Prop)
    [∀ b, DecidablePred (fun a ↦ p a b)] (k : ℕ) (hc : ∀ a ∈ s, ∃ b ∈ t, p a b)
    (hk : ∀ b ∈ t, #(s.filter (fun a ↦ p a b)) ≤ k) : #s ≤ #t * k := by
  classical
  calc
    _ ≤ #(t.biUnion fun b ↦ s.filter (fun a ↦ p a b)) := by
      apply card_le_card
      intro a ha
      obtain ⟨b, hb, hp⟩ := hc a ha
      exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨ha, hp⟩⟩
    _ ≤ _ := card_biUnion_le.trans ((sum_le_sum hk).trans_eq (by simp))

private def factor : ℕ := 2 * 2 * 256 ^ 2

private lemma support_count (H : Subgroup (Perm X)) [Group.IsSolvable H]
    (s : Finset (Perm X)) {m j : ℕ} (hj : j ≤ m) (hn : m ≤ Fintype.card X)
    (hk : (m - 1) / 2 ≤ j) (hs : ∀ g ∈ s, g ∈ H ∧ #g.support = m ∧
      ((∀ y ∈ g.support, g y ∈ near H y) → m / 2 ≤ j)) :
    #s ≤ (Fintype.card X).choose j * factor ^ m := by
  let p (g : Perm X) (S V : Finset X) := g.support ⊆ covered H S V ∧ #(covered H S V) ≤ 2 * m
  let q (g : Perm X) (U S : Finset X) := ∃ V ∈ U.powerset, p g S V
  let r (g : Perm X) (U : Finset X) := ∃ S ∈ U.powerset, q g U S
  have hc (g) (hg : g ∈ s) : ∃ U ∈ powersetCard j univ, r g U :=
    cover_exists H (hs g hg).1 (hs g hg).2.1 (hj.trans hn) hk (hs g hg).2.2
  have hu : #(powersetCard j (univ : Finset X)) = (Fintype.card X).choose j := by simp
  rw [← hu]
  refine count_cover _ _ r _ hc ?_
  intro U hU
  let t := s.filter fun g ↦ r g U
  have hU' : #U.powerset ≤ 2 ^ m := by
    rw [card_powerset, (mem_powersetCard.mp hU).2]
    exact Nat.pow_le_pow_right (by decide) hj
  have eq : factor ^ m = 2 ^ m * (2 ^ m * 256 ^ (2 * m)) := by
    rw [factor, mul_pow, mul_pow, mul_assoc, pow_mul]
  rw [eq]
  refine (count_cover t U.powerset (fun g S ↦ q g U S) (2 ^ m * 256 ^ (2 * m))
    (fun _ hg ↦ (mem_filter.mp hg).2) ?_).trans (Nat.mul_le_mul_right _ hU')
  intro S _
  let w := t.filter fun g ↦ q g U S
  refine (count_cover w U.powerset (fun g V ↦ p g S V) (256 ^ (2 * m))
    (fun _ hg ↦ (mem_filter.mp hg).2) ?_).trans (Nat.mul_le_mul_right _ hU')
  intro V _
  let f := w.filter fun g ↦ p g S V
  rcases f.eq_empty_or_nonempty with he | ⟨g, hg⟩
  · change #f ≤ _
    simp [he]
  refine (supported_count H f (covered H S V) ?_).trans
    (Nat.pow_le_pow_right (by decide) (mem_filter.mp hg).2.2)
  intro a ha
  exact ⟨(hs a (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).1,
    (mem_filter.mp ha).2.1⟩

section Switching

variable (H K : Subgroup (Perm X)) [Group.IsSolvable H] [Group.IsSolvable K]

private def separated (σ : Perm X) (x : X) : Prop :=
  ∀ z ∈ near H x, z ≠ x → σ z ∉ near K (σ x)

open Classical in
private def goodOn (T : Finset X) :=
  univ.filter fun σ : Perm X ↦ ∀ x ∈ T, separated H K σ x

private def evenGood := (goodOn H K univ).filter fun σ ↦ σ.sign = 1

private def excluded (σ : Perm X) (x : X) : Finset X :=
  near H x ∪ ((near H x).biUnion fun z ↦ (near K (σ z)).image σ.symm) ∪
    ((near K (σ x)).biUnion fun z ↦ near H (σ⁻¹ z))

private lemma excluded_size (σ : Perm X) (x : X) : #(excluded H K σ x) ≤ 36 := by
  have h {s : Finset X} {f : X → Finset X} (hs : #s ≤ 4) (hf : ∀ z, #(f z) ≤ 4) :
      #(s.biUnion f) ≤ 16 := by
    refine card_biUnion_le.trans ((sum_le_sum fun z _ ↦ hf z).trans ?_)
    simpa using Nat.mul_le_mul_right 4 hs
  unfold excluded
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (h (near_size K _) fun _ ↦ near_size H _))
  exact (card_union_le _ _).trans (Nat.add_le_add (near_size H x)
    (h (near_size H x) fun _ ↦ card_image_le.trans (near_size K _)))

private lemma switch {σ : Perm X} {x y : X} (hy : y ∉ excluded H K σ x)
    {T : Finset X} (hσ : σ ∈ goodOn H K T) :
    x ≠ y ∧ σ * swap x y ∈ goodOn H K (insert x T) := by
  classical
  have hyx : y ∉ near H x := fun h ↦ hy (mem_union_left _ (mem_union_left _ h))
  have hxy : x ≠ y := fun h ↦ hyx (h ▸ near_self H x)
  have symmH {a b} (h : a ∈ near H b) : b ∈ near H a := by
    rw [near_eq H h]; exact near_self H b
  have symmK {a b} (h : a ∈ near K b) : b ∈ near K a := by
    rw [near_eq K h]; exact near_self K b
  let τ := σ * swap x y
  have hx' : separated H K τ x := by
    intro z hz hzx
    have hzy : z ≠ y := fun e ↦ hyx (e ▸ hz)
    simp only [τ, mul_apply, swap_apply_of_ne_of_ne hzx hzy, swap_apply_left]
    intro h
    exact hy (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨z, hz,
      mem_image.mpr ⟨σ y, symmK h, σ.symm_apply_apply _⟩⟩)))
  have hy' : separated H K τ y := by
    intro z hz hzy
    have hzx : z ≠ x := fun e ↦ hyx (symmH (e ▸ hz))
    simp only [τ, mul_apply, swap_apply_of_ne_of_ne hzx hzy, swap_apply_right]
    intro h
    exact hy (mem_union_right _ (mem_biUnion.mpr ⟨σ z, h, by
      simpa using symmH hz⟩))
  refine ⟨hxy, mem_filter.mpr ⟨mem_univ _, fun a ha ↦ ?_⟩⟩
  by_cases hax : a = x
  · exact hax.symm ▸ hx'
  by_cases hay : a = y
  · exact hay.symm ▸ hy'
  intro z hz hza h
  by_cases hzx : z = x
  · subst z; exact hx' a (symmH hz) hza.symm (symmK h)
  by_cases hzy : z = y
  · subst z; exact hy' a (symmH hz) hza.symm (symmK h)
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hax hay,
    swap_apply_of_ne_of_ne hzx hzy] at h
  exact (mem_filter.mp hσ).2 a ((mem_insert.mp ha).resolve_left hax) z hz hza h

private lemma switch_count (x : X) (s t : Finset (Perm X))
    (hs : ∀ σ ∈ s, ∀ y ∉ excluded H K σ x, σ * swap x y ∈ t) :
    #s * (Fintype.card X - 36) ≤ #t * Fintype.card X := by
  let Y (σ : Perm X) := univ \ excluded H K σ x
  have hinj : Function.Injective (fun p : (σ : Perm X) × X ↦ (p.1 * swap x p.2, p.2)) := by
    rintro ⟨σ, a⟩ ⟨τ, b⟩ h
    obtain ⟨hab, rfl⟩ := Prod.mk.inj h
    exact congrArg (fun u ↦ Sigma.mk (β := fun _ : Perm X ↦ X) u a) (mul_right_cancel hab)
  calc
    _ = ∑ _ ∈ s, (Fintype.card X - 36) := by simp
    _ ≤ #(s.sigma (α := fun _ ↦ X) Y) := by
      rw [card_sigma]
      apply sum_le_sum
      intro σ _
      refine le_trans ?_ (le_card_sdiff _ _)
      rw [card_univ]
      exact Nat.sub_le_sub_left (excluded_size H K σ x) _
    _ ≤ #(t ×ˢ (univ : Finset X)) := by
      apply card_le_card_of_injOn _ _ hinj.injOn
      intro p hp
      obtain ⟨h, hy⟩ := mem_sigma.mp hp
      exact mem_product.mpr ⟨hs _ h _ (mem_sdiff.mp hy).2, mem_univ _⟩
    _ = _ := by rw [card_product, card_univ]

/-- Impose separation one point at a time. Each step retains a fraction at least
`(n - 36) / n`; this gives a uniform positive lower bound after all `n` steps. -/
private lemma good_count (hn : 72 ≤ Fintype.card X) :
    ((Fintype.card X).factorial : ℝ) ≤ Real.exp 72 * #(goodOn H K univ) := by
  let n := Fintype.card X
  have hn' : (72 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have step (T : Finset X) (x : X) : (#(goodOn H K T) : ℝ) ≤
      Real.exp (72 / n) * #(goodOn H K (insert x T)) := by
    have h := switch_count H K x (goodOn H K T) (goodOn H K (insert x T))
      (fun _ hσ _ hy ↦ (switch H K hy hσ).2)
    have hc : (#(goodOn H K T) : ℝ) * (n - (36 : ℝ)) ≤
        #(goodOn H K (insert x T)) * (n : ℝ) := by
      rw [show (n : ℝ) - 36 = ↑(n - 36 : ℕ) by
        rw [Nat.cast_sub (show 36 ≤ n by omega), Nat.cast_ofNat]]
      exact_mod_cast h
    have he : (n : ℝ) ≤ Real.exp (72 / n) * (n - 36) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith))
      field_simp
      nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) - 36 by linarith)
    exact hc.trans (by rw [mul_comm (Real.exp _), mul_assoc]; gcongr)
  have aux (T : Finset X) : (n.factorial : ℝ) ≤
      Real.exp (72 / n) ^ #T * #(goodOn H K T) := by
    induction T using Finset.induction_on with
    | empty => simp [goodOn, Fintype.card_perm, n]
    | @insert x T hx ih =>
      rw [card_insert_of_notMem hx, pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (step T x) (by positivity))
  have h := aux univ
  rw [card_univ, ← Real.exp_nat_mul, mul_div_cancel₀ _ hp.ne'] at h
  exact h

private lemma even_count (hn : 72 ≤ Fintype.card X) :
    ((Fintype.card X).factorial : ℝ) ≤ Real.exp 72 * 3 * #(evenGood H K) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  let s := (goodOn H K univ).filter fun σ ↦ σ.sign ≠ 1
  have h : #s * (Fintype.card X - 36) ≤ #(evenGood H K) * Fintype.card X := by
    apply switch_count H K x
    intro σ hσ y hy
    obtain ⟨hσ, hodd⟩ := mem_filter.mp hσ
    obtain ⟨hne, hgood⟩ := switch H K hy hσ
    rw [insert_eq_of_mem (mem_univ _)] at hgood
    refine mem_filter.mpr ⟨hgood, ?_⟩
    rw [Perm.sign_mul, sign_swap hne, (Int.units_eq_one_or σ.sign).resolve_left hodd]
    simp
  have hs : #s ≤ 2 * #(evenGood H K) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card X - 36 by omega)
    refine h.trans ?_
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hadd : #(evenGood H K) + #s = #(goodOn H K univ) :=
    card_filter_add_card_filter_not (fun σ : Perm X ↦ σ.sign = 1)
  have hc : (#(goodOn H K univ) : ℝ) ≤ 3 * #(evenGood H K) := by exact_mod_cast
    (show #(goodOn H K univ) ≤ 3 * #(evenGood H K) by omega)
  rw [mul_assoc]
  exact (good_count H K hn).trans (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)

end Switching

open scoped Nat

/-- Record the two sets and one extra point inside a single padded `m`-set. -/
private lemma choose_bound {n m j k : ℕ} (hm : m ≤ n) (hjk : j + k + 1 ≤ m) :
    n * (n.choose j * n.choose k) ≤ n.choose m * 8 ^ m := by
  let U : Finset (Fin n) := univ
  let S := U ×ˢ (powersetCard j U ×ˢ powersetCard k U)
  let p (a : Fin n × Finset (Fin n) × Finset (Fin n)) (V : Finset (Fin n)) :=
    a.1 ∈ V ∧ a.2.1 ⊆ V ∧ a.2.2 ⊆ V
  have he : #S = n * (n.choose j * n.choose k) := by simp [S, U]
  have he' : #(powersetCard m U) = n.choose m := by simp [U]
  rw [← he, ← he']
  refine count_cover S (powersetCard m U) p _ ?_ ?_
  · rintro ⟨x, t, u⟩ h
    obtain ⟨_, htu⟩ := mem_product.mp h
    obtain ⟨ht, hu⟩ := mem_product.mp htu
    have ht' := (mem_powersetCard.mp ht).2
    have hu' := (mem_powersetCard.mp hu).2
    have hl : #(insert x (t ∪ u)) ≤ m := (card_insert_le _ _).trans
      ((Nat.add_le_add_right (card_union_le _ _) _).trans (by simpa [ht', hu'] using hjk))
    obtain ⟨v, hv, hv', hmv⟩ := exists_subsuperset_card_eq (subset_univ _) hl (by simpa using hm)
    exact ⟨v, mem_powersetCard.mpr ⟨hv', hmv⟩, hv (mem_insert_self _ _),
      fun _ h ↦ hv (mem_insert_of_mem (mem_union_left _ h)),
      fun _ h ↦ hv (mem_insert_of_mem (mem_union_right _ h))⟩
  · intro V hV
    have hv := (mem_powersetCard.mp hV).2
    refine (card_le_card (t := V ×ˢ (V.powerset ×ˢ V.powerset)) ?_).trans ?_
    · intro a ha
      obtain ⟨hx, ht, hu⟩ := (mem_filter.mp ha).2
      exact mem_product.mpr ⟨hx, mem_product.mpr ⟨mem_powerset.mpr ht, mem_powerset.mpr hu⟩⟩
    · rw [card_product, card_product, card_powerset, hv, show (8 : ℕ) = 2 * (2 * 2) by rfl,
        mul_pow, mul_pow]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

private lemma cycles_bound (s : Multiset ℕ) (h : ∀ a ∈ s, 2 ≤ a) :
    s.prod ≤ 2 ^ s.sum ∧ 2 * s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    obtain ⟨hp, hc⟩ := ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
    have ha := h a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons, pow_add]
    exact ⟨Nat.mul_le_mul Nat.lt_two_pow_self.le hp, by omega⟩

private lemma fiber_bound (g t : Perm X) {m : ℕ} (hm : #g.support = m)
    (s : Finset (Perm X)) (h : ∀ σ ∈ s, σ * g * σ⁻¹ = t) :
    #s ≤ (Fintype.card X - m)! * 2 ^ m * (m / 2)! := by
  rcases s.eq_empty_or_nonempty with he | ⟨τ, hτ⟩
  · simp [he]
  have hc : #s ≤ Nat.card (centralizer {g}) := by
    let f (σ : s) : centralizer {g} := ⟨τ⁻¹ * σ.val, by
      rw [mem_centralizer_singleton_iff]
      change τ⁻¹ * σ.val * g = g * (τ⁻¹ * σ.val)
      have eq := (h _ σ.property).trans (h _ hτ).symm
      calc
        _ = τ⁻¹ * (σ.val * g * σ.val⁻¹) * σ.val := by group
        _ = _ := by rw [eq]; group⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f fun a b hab ↦
      Subtype.ext (mul_left_cancel (congrArg Subtype.val hab))
  rw [nat_card_centralizer, sum_cycleType, hm] at hc
  obtain ⟨hp, hl⟩ := cycles_bound g.cycleType fun _ ↦ two_le_of_mem_cycleType
  rw [sum_cycleType, hm] at hp hl
  have hf := Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.prod_factorial_dvd_factorial_sum g.cycleType.toFinset (fun a ↦ g.cycleType.count a))
  rw [Multiset.sum_count_eq_card (fun _ h ↦ Multiset.mem_toFinset.mpr h)] at hf
  exact hc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
    (hf.trans (Nat.factorial_le (by omega))))

section Matches

variable (H K : Subgroup (Perm X)) [Group.IsSolvable H] [Group.IsSolvable K]

open Classical in
private def layer (m : ℕ) := univ.filter fun g : Perm X ↦ g ∈ H ∧ #g.support = m

private def crossing (m : ℕ) := (layer H m).filter fun g ↦
  ¬∀ y ∈ g.support, g y ∈ near H y

private def candidates (m : ℕ) :=
  (crossing H m ×ˢ layer K m) ∪ (layer H m ×ˢ crossing K m)

private lemma candidate_count {m : ℕ} (hm : m ≤ Fintype.card X) :
    #(candidates H K m) ≤ 2 * ((Fintype.card X).choose ((m - 1) / 2) *
      (Fintype.card X).choose (m / 2)) * (factor ^ m * factor ^ m) := by
  classical
  have ha (L : Subgroup (Perm X)) [Group.IsSolvable L] :
      #(layer L m) ≤ (Fintype.card X).choose (m / 2) * factor ^ m := by
    refine support_count L _ (by omega) hm (by omega) ?_
    intro g hg
    obtain ⟨h, he⟩ := (mem_filter.mp hg).2
    exact ⟨h, he, fun _ ↦ le_rfl⟩
  have hb (L : Subgroup (Perm X)) [Group.IsSolvable L] :
      #(crossing L m) ≤ (Fintype.card X).choose ((m - 1) / 2) * factor ^ m := by
    refine support_count L _ (by omega) hm le_rfl ?_
    intro g hg
    obtain ⟨h, he⟩ := (mem_filter.mp (mem_filter.mp hg).1).2
    exact ⟨h, he, fun h' ↦ ((mem_filter.mp hg).2 h').elim⟩
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_product]
  exact (Nat.add_le_add (Nat.mul_le_mul (hb H) (ha K))
    (Nat.mul_le_mul (ha H) (hb K))).trans_eq (by ring)

open Classical in
private def bad (m : ℕ) := (evenGood H K).filter fun σ ↦
  ∃ g ∈ H, #g.support = m ∧ σ * g * σ⁻¹ ∈ K

private lemma bad_count {m : ℕ} (hm : 2 ≤ m) :
    #(bad H K m) ≤ #(candidates H K m) * ((Fintype.card X - m)! * 2 ^ m * (m / 2)!) := by
  classical
  refine count_cover _ _ (fun σ p ↦ σ * p.1 * σ⁻¹ = p.2) _ ?_ ?_
  · intro σ hσ
    obtain ⟨hgood, g, hg, he, ht⟩ := mem_filter.mp hσ
    let t := σ * g * σ⁻¹
    have h₁ : g ∈ layer H m := mem_filter.mpr ⟨mem_univ _, hg, he⟩
    have h₂ : t ∈ layer K m := mem_filter.mpr ⟨mem_univ _, ht, by
      rw [show t = σ * g * σ⁻¹ from rfl, card_support_conj, he]⟩
    refine ⟨(g, t), mem_union.mpr ?_, rfl⟩
    by_cases h : ∀ y ∈ g.support, g y ∈ near H y
    · right
      refine mem_product.mpr ⟨h₁, mem_filter.mpr ⟨h₂, fun he' ↦ ?_⟩⟩
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #g.support by omega)
      have hx' : t (σ x) = σ (g x) := by simp [t]
      have hne := mem_support.mp hx
      have hm' : σ x ∈ t.support := mem_support.mpr (by rw [hx']; exact σ.injective.ne hne)
      have hs := (mem_filter.mp (mem_filter.mp hgood).1).2 x (mem_univ _)
      exact hs (g x) (h x hx) hne (hx' ▸ he' (σ x) hm')
    · exact Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨h₁, h⟩, h₂⟩)
  · rintro ⟨g, t⟩ hp
    have hg : g ∈ layer H m := by
      rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp (mem_product.mp h).1).1
      · exact (mem_product.mp h).1
    exact fiber_bound g t (mem_filter.mp hg).2.2 _ (fun _ h ↦ (mem_filter.mp h).2)

private def growth : ℕ := 8 * factor * factor * 2

/-- There is one spare point for every pair of candidates. Counting that point along
with their two covers saves a factor of `n` uniformly at every support size. -/
private lemma weighted_count {m : ℕ} (hm : 2 ≤ m) (hn : m ≤ Fintype.card X) :
    Fintype.card X * #(bad H K m) * (m / 2)! ≤
      (Fintype.card X)! * (2 * growth ^ m) := by
  let n := Fintype.card X
  let k := m / 2
  let j := (m - 1) / 2
  have hc := choose_bound hn (show j + k + 1 ≤ m by unfold j k; omega)
  have hf : k ! * k ! ≤ m ! :=
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add k k)).trans
      (Nat.factorial_le (by unfold k; omega))
  have hs := (bad_count H K hm).trans (Nat.mul_le_mul_right _ (candidate_count H K hn))
  calc
    _ ≤ n * (2 * (n.choose j * n.choose k) * (factor ^ m * factor ^ m) *
        ((n - m)! * 2 ^ m * k !)) * k ! := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = (n * (n.choose j * n.choose k)) * (k ! * k !) *
        (2 * (factor ^ m * factor ^ m) * (n - m)! * 2 ^ m) := by ring
    _ ≤ (n.choose m * 8 ^ m) * m ! *
        (2 * (factor ^ m * factor ^ m) * (n - m)! * 2 ^ m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hf)
    _ = (n.choose m * m ! * (n - m)!) * (2 * growth ^ m) := by
      simp only [growth, mul_pow]; ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hn]

end Matches

private def weight (m : ℕ) : ℝ := 2 * (growth : ℝ) ^ m / (m / 2).factorial

private lemma sum_weight : Summable weight := by
  have h := Real.summable_pow_div_factorial ((growth : ℝ) ^ 2)
  apply Summable.even_add_odd
  · simpa [weight, pow_mul, mul_div_assoc] using h.mul_left 2
  · have he : (fun k ↦ weight (2 * k + 1)) =
        (fun k : ℕ ↦ (2 * (growth : ℝ)) * (((growth : ℝ) ^ 2) ^ k / k.factorial)) := by
      funext k
      rw [weight, show (2 * k + 1) / 2 = k by omega, pow_succ, pow_mul]
      ring
    rw [he]
    exact h.mul_left _

private lemma exists_even (H K : Subgroup (Perm X)) [Group.IsSolvable H] [Group.IsSolvable K]
    (hn : 72 ≤ Fintype.card X)
    (hl : Real.exp 72 * 3 * (∑' m, weight m) < (Fintype.card X : ℝ)) :
    ∃ σ : Perm X, σ.sign = 1 ∧ ∀ g ∈ H, σ * g * σ⁻¹ ∈ K → g = 1 := by
  classical
  let n := Fintype.card X
  let I := Icc 2 n
  by_contra! h
  have hsub : evenGood H K ⊆ I.biUnion (bad H K) := by
    intro σ hσ
    obtain ⟨g, hg, ht, hne⟩ := h σ (mem_filter.mp hσ).2
    exact mem_biUnion.mpr ⟨#g.support, mem_Icc.mpr
      ⟨two_le_card_support_of_ne_one hne, card_le_univ _⟩,
      mem_filter.mpr ⟨hσ, g, hg, rfl, ht⟩⟩
  have hbad (m : ℕ) (hm : m ∈ I) :
      (n : ℝ) * #(bad H K m) ≤ n.factorial * weight m := by
    obtain ⟨hm, hm'⟩ := mem_Icc.mp hm
    rw [weight, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast weighted_count H K hm hm'
  have hu : (#(evenGood H K) : ℝ) ≤ ∑ m ∈ I, (#(bad H K m) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have ht : (n : ℝ) * #(evenGood H K) ≤ n.factorial * (∑' m, weight m) := by
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum hbad).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_weight.sum_le_tsum _ (fun m _ ↦ by
      unfold weight; positivity)) (by positivity)
  have le : (n : ℝ) * n.factorial ≤ (Real.exp 72 * 3 * (∑' m, weight m)) * n.factorial := by
    calc
      _ ≤ n * (Real.exp 72 * 3 * #(evenGood H K)) :=
        mul_le_mul_of_nonneg_left (even_count H K hn) (Nat.cast_nonneg n)
      _ = Real.exp 72 * 3 * (n * (#(evenGood H K) : ℝ)) := by ring
      _ ≤ Real.exp 72 * 3 * (n.factorial * (∑' m, weight m)) := by gcongr
      _ = _ := by ring
  exact hl.not_ge (le_of_mul_le_mul_right le (by positivity))

end

@[expose] public section

/-- The right-conjugate `K ^ x = x⁻¹ K x`. -/
def conjugateSubgroup {G : Type} [Group G] (K : Subgroup G) (x : G) : Subgroup G :=
  K.map (MulAut.conj (x⁻¹))

/-- Every pair of solvable subgroups has a conjugate pair with trivial intersection. -/
def SolvableSubgroupsHaveDisjointConjugates (G : Type) [Group G] : Prop :=
  ∀ H K : Subgroup G,
    Group.IsSolvable H → Group.IsSolvable K →
      ∃ x : G, H ⊓ conjugateSubgroup K x = ⊥

/-- For all sufficiently large `n`, the solvable-subgroup conjugate-intersection property holds in
both `Sₙ` and `Aₙ`. -/
def conjecture : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    SolvableSubgroupsHaveDisjointConjugates (Equiv.Perm (Fin n)) ∧
      SolvableSubgroupsHaveDisjointConjugates (alternatingGroup (Fin n))

private lemma lift_even {G X : Type} [Group G] [Fintype X] [DecidableEq X] (f : G →* Perm X)
    (hf : Function.Injective f) (hlift : ∀ σ : Perm X, σ.sign = 1 → ∃ x, f x = σ)
    (hn : 72 ≤ Fintype.card X)
    (hl : Real.exp 72 * 3 * (∑' m, weight m) < (Fintype.card X : ℝ)) :
    SolvableSubgroupsHaveDisjointConjugates G := by
  intro H K hH hK
  have : Group.IsSolvable (H.map f) := Group.isSolvable_of_surjective (f.subgroupMap_surjective H)
  have : Group.IsSolvable (K.map f) := Group.isSolvable_of_surjective (f.subgroupMap_surjective K)
  obtain ⟨σ, hσ, h⟩ := exists_even (H.map f) (K.map f) hn hl
  obtain ⟨x, rfl⟩ := hlift σ hσ
  refine ⟨x, (Subgroup.eq_bot_iff_forall _).mpr ?_⟩
  intro g hg
  obtain ⟨hg, y, hy, rfl⟩ := Subgroup.mem_inf.mp hg
  apply hf
  rw [map_one]
  apply h _ (Subgroup.mem_map.mpr ⟨_, hg, rfl⟩)
  exact Subgroup.mem_map.mpr ⟨y, hy, by simp [mul_assoc]⟩

/--
Resolved true: Answered affirmatively: A. Rizzoli (preprint, 2026), Corollary 4.1, proves that
there is N such that for every n ≥ N and G = S_n or A_n, every pair of soluble subgroups H, K ≤
G admits x ∈ G with H ∩ x⁻¹Kx = 1. The Kourovka Notebook (arXiv:1401.0300v49) marks part a) of
Problem 21.3 solved with this reference; part b), the threshold n ≥ 21, remains open. Source: A.
Rizzoli, The soluble-intersection limit in S_n (preprint, 2026, Kourovka Notebook site),
https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka_21_3a.pdf; E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (20 October 2026), Problem 21.3, https://arxiv.org/abs/1401.0300v49.
Moved from `OpenConjectures/GroupTheory/EventualSolvableSubgroupConjugateIntersection`.
-/
public theorem conjecture_holds : conjecture := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 72 * 3 * (∑' m, weight m))
  refine ⟨max 72 N, fun n hn ↦ ?_⟩
  have h : 72 ≤ Fintype.card (Fin n) := by simpa using (max_le_iff.mp hn).1
  have hl : Real.exp 72 * 3 * (∑' m, weight m) < (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]
    exact hN.trans_le (Nat.cast_le.mpr (max_le_iff.mp hn).2)
  exact ⟨lift_even (MonoidHom.id _) Function.injective_id (fun σ _ ↦ ⟨σ, rfl⟩) h hl,
    lift_even (alternatingGroup (Fin n)).subtype (Subgroup.subtype_injective _)
      (fun σ hσ ↦ ⟨⟨σ, mem_alternatingGroup.mpr hσ⟩, rfl⟩) h hl⟩

end

end MathlibExt.GroupTheory.EventualSolvableSubgroupConjugateIntersectionWanted
