/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.CNF.SupercriticalTradeoffs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth of semantic cutting planes

We use centered cube coordinates: a bit $x_i$ represents $2x_i-1$, so the center is zero.
This invertible affine change of coordinates preserves halfspaces and covers of cube vertices.

For a child with threshold $b$ and normal $a$, assume that fixing any two bits leaves the
center outside the child. Then cube points on opposite sides of $|a\cdot x|<b$ cannot differ
in only two bits. A shortest path between vertices of this open slab can stay inside it:
if all moves toward the destination leave the slab, they must leave on the same side, and
then their sum puts the destination outside as well. This gives a point in both child slabs.
Neither it nor its antipode is covered, although a good parent contains at least one of them.

For the lift, query just the blocks touched by the two fixed coordinates. Two free bits in
each touched block allow either answer while retaining a good halfspace. For the unlifted
bound, keep a closed set of satisfied equations. After each step, absorb a largest affordable
set of new rows (at most three remaining boundary variables per row on average). Maximality
restores strict expansion on the remaining rows. Each absorbed subsystem can be solved by
peeling off a row with two private variables and fixing its parity after all the other rows.

## References

* [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
  (§§5.1–5.2)][fleming2021branchandcutv2] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Logic.SemanticCuttingPlanes

variable {ι : Type*} [Fintype ι]

/-- **Boolean vertices of a halfspace.** For a normal $a$ and threshold $b$, a bit vector
$x$ belongs to the centered halfspace when $\sum_i a_i(2x_i-1)\ge b$.

Source: centered-coordinate convention derived here from the halfspaces in
[N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.1)][fleming2021branchandcutv2] (not read; unverified). -/
def InHalfspace (H : (ι → ℝ) × ℝ) (x : ι → Bool) : Prop :=
  H.2 ≤ ∑ i, if x i then H.1 i else -H.1 i

private def signed (w : ℝ) (x : Bool) : ℝ := if x then w else -w

private def score (a : ι → ℝ) (x : ι → Bool) : ℝ := ∑ i, signed (a i) (x i)

private theorem signed_not (w : ℝ) (x : Bool) : signed w (!x) = -signed w x := by
  cases x <;> simp [signed]

private theorem score_not (a : ι → ℝ) (x : ι → Bool) :
    score a (fun i => !x i) = -score a x := by
  simp [score, signed_not]

private def changes (x y : ι → Bool) : Finset ι := Finset.univ.filter fun i => x i ≠ y i

private theorem update_score [DecidableEq ι] (a : ι → ℝ) (x y : ι → Bool) (i : ι) :
    score a (Function.update x i (y i)) - score a x = signed (a i) (y i) - signed (a i) (x i) := by
  rw [score, score, ← Finset.sum_sub_distrib]
  exact (Finset.sum_eq_single i (fun j _ hji => by simp [Function.update_of_ne hji])
    (by simp)).trans (by simp)

private theorem sparse_gap (a : ι → ℝ) (x y : ι → Bool) (S : Finset ι)
    (heq : ∀ i ∉ S, x i = y i) :
    score a x - score a y ≤ 2 * ∑ i ∈ S, |a i| := by
  classical
  have hterm (i : ι) : signed (a i) (x i) - signed (a i) (y i) ≤
      if i ∈ S then 2 * |a i| else 0 := by
    split_ifs with hi
    · cases x i <;> cases y i <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;>
        linarith [abs_nonneg (a i), le_abs_self (a i), neg_abs_le (a i)]
    · rw [heq i hi, sub_self]
  rw [score, score, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)

private def Wide (a : ι → ℝ) (b : ℝ) : Prop :=
  ∀ S : Finset ι, S.card ≤ 2 → ∑ i ∈ S, |a i| < b

private def Inside (a : ι → ℝ) (b : ℝ) (x : ι → Bool) : Prop :=
  -b < score a x ∧ score a x < b

-- Opposite sides of the open slab cannot meet within Hamming distance two.
private theorem no_jump {a : ι → ℝ} {b : ℝ} (hw : Wide a b) (x y : ι → Bool)
    (S : Finset ι) (hS : S.card ≤ 2) (heq : ∀ i ∉ S, x i = y i)
    (hx : b ≤ score a x) (hy : score a y ≤ -b) : False := by
  linarith [sparse_gap a x y S heq, hw S hS]

private theorem changed_lt [DecidableEq ι] (x y : ι → Bool) {i : ι} (hi : x i ≠ y i) :
    (changes (Function.update x i (y i)) y).card < (changes x y).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩
  · intro j hj
    simp only [changes, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases he : j = i
    · subst j
      simp at hj
    · simpa [Function.update_of_ne he] using hj
  · simpa [changes] using hi
  · simp [changes]

-- A shortest cube path between vertices of a wide slab can stay inside the slab.
private theorem inside_step [DecidableEq ι] {a : ι → ℝ} {b : ℝ} (hw : Wide a b)
    {x y : ι → Bool} (hx : Inside a b x) (hy : Inside a b y) (hne : x ≠ y) :
    ∃ i, x i ≠ y i ∧ Inside a b (Function.update x i (y i)) := by
  classical
  let z (i : ι) := Function.update x i (y i)
  obtain ⟨k, hk⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hne
  by_contra hnone
  have hout (i : ι) (hi : x i ≠ y i) : score a (z i) ≤ -b ∨ b ≤ score a (z i) := by
    by_contra habs
    push Not at habs
    exact hnone ⟨i, hi, habs⟩
  have hexcl (i j : ι) (hp : b ≤ score a (z i)) (hn : score a (z j) ≤ -b) : False := by
    apply no_jump hw (z i) (z j) {i, j} (Finset.card_insert_le .. |>.trans (by simp)) _ hp hn
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [z, Function.update_of_ne ht.1, Function.update_of_ne ht.2]
  rcases hout k hk with hklo | hkhi
  · have hcoord (i : ι) : signed (a i) (y i) ≤ signed (a i) (x i) := by
      by_cases hi : x i = y i
      · rw [hi]
      · have hlo := (hout i hi).resolve_right fun hh => hexcl i k hh hklo
        have hdiff := update_score a x y i
        change score a (z i) - score a x = _ at hdiff
        linarith [hx.1]
    have hle : score a y ≤ score a (z k) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases he : i = k
      · subst i
        simp [z]
      · simpa [z, Function.update_of_ne he] using hcoord i
    exact (not_lt_of_ge (hle.trans hklo)) hy.1
  · have hcoord (i : ι) : signed (a i) (x i) ≤ signed (a i) (y i) := by
      by_cases hi : x i = y i
      · rw [hi]
      · have hhi := (hout i hi).resolve_left fun hh => hexcl k i hkhi hh
        have hdiff := update_score a x y i
        change score a (z i) - score a x = _ at hdiff
        linarith [hx.2]
    have hle : score a (z k) ≤ score a y := by
      apply Finset.sum_le_sum
      intro i _
      by_cases he : i = k
      · subst i
        simp [z]
      · simpa [z, Function.update_of_ne he] using hcoord i
    exact (not_lt_of_ge (hkhi.trans hle)) hy.2

private theorem stay_high {a c : ι → ℝ} {b d : ℝ} (ha : Wide a b) (hc : Wide c d)
    (hsep : ∀ z, Inside a b z → ¬ Inside c d z) (x y : ι → Bool)
    (hx : Inside a b x) (hy : Inside a b y) (hhigh : d ≤ score c x) : d ≤ score c y := by
  classical
  by_cases he : x = y
  · simpa [he] using hhigh
  obtain ⟨i, hi, hz⟩ := inside_step ha hx hy he
  let z := Function.update x i (y i)
  have hnext : d ≤ score c z := by
    by_contra! hsmall
    have hlo : score c z ≤ -d := le_of_not_gt fun h => hsep z hz ⟨h, hsmall⟩
    apply no_jump hc x z {i} (by simp) _ hhigh hlo
    intro j hj
    simp [z, Function.update_of_ne (Finset.notMem_singleton.mp hj)]
  exact stay_high ha hc hsep z y hz hy hnext
termination_by (changes x y).card
decreasing_by classical exact changed_lt x y hi

private theorem inside_meet {a c : ι → ℝ} {b d : ℝ} (ha : Wide a b) (hc : Wide c d)
    {x : ι → Bool} (hx : Inside a b x) : ∃ z, Inside a b z ∧ Inside c d z := by
  by_contra! hn
  let y := fun i => !x i
  have hy : Inside a b y := by
    unfold Inside
    rw [show score a y = -score a x from score_not a x]
    constructor <;> linarith [hx.1, hx.2]
  have hflip : score c y = -score c x := score_not c x
  have hpos : 0 < d := by simpa using hc ∅ (by simp)
  by_cases hhigh : d ≤ score c x
  · linarith [stay_high ha hc hn x y hx hy hhigh]
  · have hlo : score c x ≤ -d := le_of_not_gt fun h => hn x hx ⟨h, lt_of_not_ge hhigh⟩
    have hhigh' : d ≤ score c y := by linarith
    linarith [stay_high ha hc hn y x hy hx hhigh']

private theorem simultaneous_rounding {a c : ι → ℝ} {b d : ℝ} (ha : Wide a b) (hc : Wide c d) :
    ∃ z, Inside a b z ∧ Inside c d z := by
  let zeroRow : ι → ℝ := fun _ => 0
  have hzero : Wide zeroRow 1 := fun S _ => by simp [zeroRow]
  have hstart : Inside zeroRow 1 (fun _ => false) := by norm_num [Inside, score, signed, zeroRow]
  obtain ⟨x, _, hx⟩ := inside_meet hzero ha hstart
  exact inside_meet ha hc hx

private theorem cover_center {u v w : (ι → ℝ) × ℝ} (hu : u.2 ≤ 0)
    (hcov : ∀ x, InHalfspace u x → InHalfspace v x ∨ InHalfspace w x) :
    ∃ H ∈ [v, w], ∃ S : Finset ι, S.card ≤ 2 ∧ H.2 ≤ ∑ i ∈ S, |H.1 i| := by
  by_contra hn
  have hwide (H) (hH : H ∈ [v, w]) : Wide H.1 H.2 := fun S hS =>
    lt_of_not_ge fun hh => hn ⟨H, hH, S, hS, hh⟩
  obtain ⟨x, hv, hw⟩ := simultaneous_rounding (hwide v (by simp)) (hwide w (by simp))
  by_cases hux : u.2 ≤ score u.1 x
  · rcases hcov x hux with hvx | hwx
    · exact (not_le_of_gt hv.2) hvx
    · exact (not_le_of_gt hw.2) hwx
  · let y := fun i => !x i
    have huy : InHalfspace u y := by
      change u.2 ≤ score u.1 y
      rw [show score u.1 y = -score u.1 x from score_not u.1 x]
      linarith
    rcases hcov y huy with hvy | hwy
    · change v.2 ≤ score v.1 y at hvy
      rw [show score v.1 y = -score v.1 x from score_not v.1 x] at hvy
      linarith [hv.1]
    · change w.2 ≤ score w.1 y at hwy
      rw [show score w.1 y = -score w.1 x from score_not w.1 x] at hwy
      linarith [hw.1]

private def part (a : ι → ℝ) (D : Finset ι) (x : ι → Bool) : ℝ := ∑ i ∈ D, signed (a i) (x i)

private def Good (H : (ι → ℝ) × ℝ) (D : Finset ι) (x : ι → Bool) : Prop := H.2 ≤ part H.1 D x

private noncomputable def prefer (a : ι → ℝ) (i : ι) : Bool := decide (0 ≤ a i)

omit [Fintype ι] in
private theorem signed_prefer (a : ι → ℝ) (i : ι) : signed (a i) (prefer a i) = |a i| := by
  by_cases hi : 0 ≤ a i
  · simp [signed, prefer, hi, abs_of_nonneg hi]
  · simp [signed, prefer, hi, abs_of_neg (lt_of_not_ge hi)]

private def patch [DecidableEq ι] (D : Finset ι) (x y : ι → Bool) (i : ι) : Bool :=
  if i ∈ D then x i else y i

omit [Fintype ι] in
private theorem part_extend [DecidableEq ι] (a : ι → ℝ) (D E : Finset ι) (x y : ι → Bool) :
    part a (D ∪ E) (patch D x y) = part a D x + part a (E \ D) y := by
  rw [show D ∪ E = D ∪ (E \ D) by ext; simp]
  unfold part
  rw [Finset.sum_union Finset.disjoint_sdiff]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by simp [patch, hi]
  · exact Finset.sum_congr rfl fun i hi => by simp [patch, (Finset.mem_sdiff.mp hi).2]

private def restricted [DecidableEq ι] (H : (ι → ℝ) × ℝ) (D : Finset ι) (x : ι → Bool) :
    (ι → ℝ) × ℝ := (fun i => if i ∈ D then 0 else H.1 i, H.2 - part H.1 D x)

omit [Fintype ι] in
private theorem sum_mask [DecidableEq ι] {M : Type*} [AddCommMonoid M] (D E : Finset ι)
    (f : ι → M) : (∑ i ∈ E, if i ∈ D then 0 else f i) = ∑ i ∈ E \ D, f i := by
  rw [show E \ D = E.filter (· ∉ D) by ext; simp, Finset.sum_filter]
  simp

private theorem restricted_iff [DecidableEq ι] {H : (ι → ℝ) × ℝ} {D : Finset ι} {x y : ι → Bool} :
    InHalfspace (restricted H D x) y ↔ InHalfspace H (patch D x y) := by
  have hp := part_extend H.1 D Finset.univ x y
  have hm : score (restricted H D x).1 y = part H.1 (Finset.univ \ D) y := by
    unfold score part
    rw [← sum_mask]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ D <;> simp [restricted, hi, signed]
  change H.2 - part H.1 D x ≤ score (restricted H D x).1 y ↔ H.2 ≤ score H.1 (patch D x y)
  have he : score H.1 (patch D x y) = part H.1 D x + part H.1 (Finset.univ \ D) y := by
    simpa [part, score] using hp
  rw [he, hm]
  constructor <;> intro h <;> linarith

private theorem good_child [DecidableEq ι] {u v w : (ι → ℝ) × ℝ} {D : Finset ι} {x : ι → Bool}
    (hu : Good u D x) (hc : ∀ y, InHalfspace u y → InHalfspace v y ∨ InHalfspace w y) :
    ∃ H ∈ [v, w], ∃ S : Finset ι, S.card ≤ 2 ∧ ∃ y : ι → Bool,
      (∀ i ∈ D, y i = x i) ∧ Good H (D ∪ S) y := by
  let R := fun H => restricted H D x
  have hcov (y) (hy : InHalfspace (R u) y) : InHalfspace (R v) y ∨ InHalfspace (R w) y :=
    (hc _ (restricted_iff.mp hy)).imp restricted_iff.mpr restricted_iff.mpr
  obtain ⟨K, hK, S, hS, hk⟩ := cover_center (sub_nonpos.mpr hu : (R u).2 ≤ 0) hcov
  obtain ⟨H, hH, rfl⟩ : ∃ H ∈ [v, w], K = R H := by
    rcases List.mem_cons.mp hK with he | he
    · exact ⟨v, by simp, he⟩
    · exact ⟨w, by simp, List.mem_singleton.mp he⟩
  refine ⟨H, hH, S, hS, patch D x (prefer H.1), fun i hi => by simp [patch, hi], ?_⟩
  change H.2 ≤ part H.1 (D ∪ S) _
  rw [part_extend]
  have he : (∑ i ∈ S, |(R H).1 i|) = part H.1 (S \ D) (prefer H.1) := by
    unfold part
    simp only [signed_prefer, R, restricted, apply_ite abs, abs_zero, sum_mask]
  rw [he] at hk
  exact (sub_le_iff_le_add'.mp hk)

/-- **Binary semantic cutting planes.** Let $\mathcal B$ be the falsifying subcubes of the
input clauses. A depth-zero leaf $H$ has its Boolean vertices in some $B\in\mathcal B$.
A line $H$ with children $V,W$ of depths $p,q$ has depth $1+\max(p,q)$ and its Boolean
vertices lie in $V\cup W$. The root of a refutation is the entire space. Unfolding shared
nodes in a finite directed acyclic proof duplicates lines without changing depth.

Source: [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.1)][fleming2021branchandcutv2] (not read; unverified). -/
inductive Derivation (bad : Set (Set (ι → Bool))) : ((ι → ℝ) × ℝ) → ℕ → Prop where
  /-- **Leaf.** All Boolean points in the halfspace falsify the indicated clause. -/
  | leaf {H B} (input : B ∈ bad) (sound : ∀ x, InHalfspace H x → x ∈ B) : Derivation bad H 0
  /-- **Binary inference.** The two child halfspaces cover the parent's Boolean vertices. -/
  | fork {H V W p q} (cover : ∀ x, InHalfspace H x → InHalfspace V x ∨ InHalfspace W x)
      (left : Derivation bad V p) (right : Derivation bad W q) : Derivation bad H (max p q + 1)

/-- **Parity on a support.** The bit on $S$ is $\bigl(\sum_{i\in S}x_i\bigr)\bmod 2$.

Source: [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.2)][fleming2021branchandcutv2] (not read; unverified). -/
def parity (S : Finset ι) (x : ι → Bool) : Bool := decide ((∑ i ∈ S, (x i).toNat) % 2 = 1)

omit [Fintype ι] in
private theorem sum_pair [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (f : ι → Bool → M) (S : Finset ι) {p q : ι} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
    (x : ι → Bool) (b c : Bool) :
    (∑ i ∈ S, f i (Function.update (Function.update x p b) q c i)) =
      (∑ i ∈ (S.erase p).erase q, f i (x i)) + f q c + f p b := by
  rw [← Finset.sum_erase_add _ _ hp,
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, hq⟩)]
  simp only [Function.update_self, Function.update_of_ne hne]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hiq, hip⟩ := Finset.mem_erase.mp hi
  simp [Function.update_of_ne hiq, Function.update_of_ne (Finset.mem_erase.mp hip).1]

omit [Fintype ι] in
private theorem extend_parity [DecidableEq ι] {H : (ι → ℝ) × ℝ} {D : Finset ι} {x : ι → Bool}
    (hx : Good H D x) (S : Finset ι) (hfree : 2 ≤ (S \ D).card) (b : Bool) :
    ∃ y : ι → Bool, (∀ i ∈ D, y i = x i) ∧ Good H (D ∪ S) y ∧ parity S y = b := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hfree
  obtain ⟨hpS, hpD⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqS, hqD⟩ := Finset.mem_sdiff.mp hq
  let R := (S.erase p).erase q
  let z := patch D x (prefer H.1)
  let y (u v : Bool) := Function.update (Function.update z p u) q v
  let k := ∑ i ∈ R, (z i).toNat
  have hpar (u v : Bool) : parity S (y u v) = decide ((k + v.toNat + u.toNat) % 2 = 1) := by
    unfold parity
    rw [show (∑ i ∈ S, (y u v i).toNat) = _ from sum_pair (fun _ t => t.toNat) S hpS hqS hpq z u v]
  have heq : ((D ∪ S).erase p).erase q = D ∪ R := by
    ext i
    by_cases hip : i = p
    · subst i
      simp [R, hpD]
    by_cases hiq : i = q
    · subst i
      simp [R, hqD]
    simp [R, hip, hiq]
  have hbase : H.2 ≤ part H.1 (D ∪ R) z := by
    rw [show part H.1 (D ∪ R) z = _ from part_extend H.1 D R x (prefer H.1)]
    apply le_add_of_le_of_nonneg hx
    unfold part
    simp only [signed_prefer]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hg (u v : Bool) : part H.1 (D ∪ S) (y u v) =
      part H.1 (D ∪ R) z + signed (H.1 q) v + signed (H.1 p) u := by
    unfold part
    rw [show (∑ i ∈ D ∪ S, signed (H.1 i) (y u v i)) = _ from
      sum_pair (fun i t => signed (H.1 i) t) _ (Finset.mem_union_right D hpS)
        (Finset.mem_union_right D hqS) hpq z u v, heq]
  have hfix (u v : Bool) (i) (hi : i ∈ D) : y u v i = x i := by
    have hip : i ≠ p := fun h => hpD (h ▸ hi)
    have hiq : i ≠ q := fun h => hqD (h ▸ hi)
    simp [y, Function.update_of_ne hiq, Function.update_of_ne hip, z, patch, hi]
  obtain ⟨v, h₀, h₁⟩ : ∃ v : Bool, parity S (y false v) = b ∧ parity S (y true (!v)) = b := by
    cases b <;> by_cases he : k % 2 = 1
    · refine ⟨true, ?_, ?_⟩ <;> simp [hpar, Bool.toNat] <;> omega
    · refine ⟨false, ?_, ?_⟩ <;> simp [hpar, Bool.toNat] <;> omega
    · refine ⟨false, ?_, ?_⟩ <;> simp [hpar, Bool.toNat] <;> omega
    · refine ⟨true, ?_, ?_⟩ <;> simp [hpar, Bool.toNat] <;> omega
  by_cases hgood : Good H (D ∪ S) (y false v)
  · exact ⟨_, hfix false v, hgood, h₀⟩
  · refine ⟨_, hfix true (!v), ?_, h₁⟩
    unfold Good at hgood ⊢
    rw [hg] at hgood ⊢
    rw [signed_not]
    simp only [signed, Bool.false_eq_true, ↓reduceIte] at hgood ⊢
    linarith

private theorem good_point {H : (ι → ℝ) × ℝ} {D : Finset ι} {x : ι → Bool}
    (hx : Good H D x) : ∃ y, (∀ i ∈ D, y i = x i) ∧ InHalfspace H y := by
  classical
  refine ⟨patch D x (prefer H.1), fun i hi => by simp [patch, hi], ?_⟩
  have hp := part_extend H.1 D Finset.univ x (prefer H.1)
  rw [show D ∪ Finset.univ = Finset.univ by ext; simp] at hp
  change H.2 ≤ part H.1 Finset.univ _
  rw [hp]
  refine le_add_of_le_of_nonneg hx ?_
  unfold part
  simp only [signed_prefer]
  exact Finset.sum_nonneg fun i _ => abs_nonneg _

omit [Fintype ι] in
private theorem parity_eq {S : Finset ι} {x y : ι → Bool} (h : ∀ i ∈ S, x i = y i) :
    parity S x = parity S y := by
  unfold parity
  rw [Finset.sum_congr rfl fun i hi => congrArg Bool.toNat (h i hi)]

open Cslib.Logic.LegacyPL
open MathlibExt.Logic.SupercriticalTradeoffsWanted (treeDepth decisionTreeRefutation)

private abbrev Bits (F : CNF) := ↥F.vars × Fin 4

private def block {α : Type*} (i : α) : Finset (α × Fin 4) := {i} ×ˢ Finset.univ

private def blocks {α : Type*} (D : Finset α) : Finset (α × Fin 4) := D ×ˢ Finset.univ

/-- **Clauses of the four-bit parity lift.** For each clause $C\in F$, take all assignments $z$
satisfying $\bigoplus_{j=1}^4 z_{ij}\ne b$ for every literal $(i,b)\in C$. Each contributes
one forbidden subcube $B(C,z)=\{x : x_{ij}=z_{ij}\text{ for all }(i,b)\in C,\ 1\le j\le4\}$.
The corresponding lifted clause excludes exactly $B(C,z)$. In particular, a positive literal
is false at even parity, and a negative literal is false at odd parity.

Source: [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.1, Theorem 5.5)][fleming2021branchandcutv2] (not read; unverified). -/
def xorLift (F : CNF) : Set (Set (↥F.vars × Fin 4 → Bool)) :=
  {B | ∃ C ∈ F, ∃ z : ↥F.vars × Fin 4 → Bool,
    (∀ (i : ↥F.vars) b, (i.val, b) ∈ C → parity ({i} ×ˢ Finset.univ) z ≠ b) ∧
    B = {x | ∀ (i : ↥F.vars) b, (i.val, b) ∈ C → ∀ j, x (i, j) = z (i, j)}}

private def Falsified {F : CNF} (D : Finset ↥F.vars) (s : ↥F.vars → Bool) (C : CNFClause) : Prop :=
  ∀ l ∈ C, ∃ i ∈ D, i.val = l.1 ∧ s i ≠ l.2

private def Search (F : CNF) (D : Finset ↥F.vars) (s : ↥F.vars → Bool) (k : ℕ) : Prop :=
  ∃ C, ∃ t : F.ResolutionTree C, treeDepth t ≤ k ∧ Falsified D s C

private theorem search_query {F : CNF} {D : Finset ↥F.vars} {s : ↥F.vars → Bool} {k : ℕ}
    (i : ↥F.vars) (hi : i ∉ D) (next : ∀ b, Search F (insert i D) (Function.update s i b) k) :
    Search F D s (k + 1) := by
  obtain ⟨A, tA, hdA, hA⟩ := next false
  obtain ⟨B, tB, hdB, hB⟩ := next true
  have erasePivot (b : Bool) {C} (h : Falsified (insert i D) (Function.update s i b) C)
      (l) (hl : l ∈ C) (hn : l ≠ (i.val, !b)) : ∃ j ∈ D, j.val = l.1 ∧ s j ≠ l.2 := by
    obtain ⟨j, hj, he, hv⟩ := h l hl
    rcases Finset.mem_insert.mp hj with hji | hjD
    · subst j
      simp only [Function.update_self] at hv
      obtain ⟨m, c⟩ := l
      cases b <;> cases c <;> simp_all
    · exact ⟨j, hjD, he, by simpa [Function.update_of_ne (ne_of_mem_of_not_mem hjD hi)] using hv⟩
  by_cases ha : (i.val, true) ∈ A
  · by_cases hb : (i.val, false) ∈ B
    · refine ⟨_, .resolve i.val tA tB ha hb, Nat.succ_le_succ (max_le hdA hdB), ?_⟩
      intro l hl
      rcases CNFClause.mem_resolvent.mp hl with ⟨hlA, hn⟩ | ⟨hlB, hn⟩
      · exact erasePivot false hA l hlA hn
      · exact erasePivot true hB l hlB hn
    · exact ⟨B, tB, by omega, fun l hl => erasePivot true hB l hl fun he => hb (he ▸ hl)⟩
  · exact ⟨A, tA, by omega, fun l hl => erasePivot false hA l hl fun he => ha (he ▸ hl)⟩

private theorem query_many {F : CNF} (Q D : Finset ↥F.vars) (s : ↥F.vars → Bool) (k : ℕ)
    (hd : Disjoint Q D) (next : ∀ z, (∀ i ∈ D, z i = s i) → Search F (D ∪ Q) z k) :
    Search F D s (k + Q.card) := by
  induction Q using Finset.induction_on generalizing D s with
  | empty => simpa using next s (fun _ _ => rfl)
  | @insert i Q hi ih =>
    rw [Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
    have hiD : i ∉ D := Finset.disjoint_left.mp hd (Finset.mem_insert_self ..)
    apply search_query i hiD
    intro b
    apply ih (insert i D) (Function.update s i b)
    · simp_all [Finset.disjoint_insert_right, Finset.disjoint_insert_left]
    · intro z hz
      rw [show insert i D ∪ Q = D ∪ insert i Q by ext; simp]
      exact next z fun j hj => (hz j (Finset.mem_insert_of_mem hj)).trans
        (Function.update_of_ne (ne_of_mem_of_not_mem hj hiD) ..)

private theorem free_block {α : Type*} [DecidableEq α] (D : Finset α) (S : Finset (α × Fin 4))
    {i : α} (hi : i ∉ D) (hs : S.card ≤ 2) : 2 ≤ (block i \ (blocks D ∪ S)).card := by
  have he : block i \ (blocks D ∪ S) = block i \ S := by
    ext z
    rcases z with ⟨j, t⟩
    by_cases hji : i = j <;> simp_all [block, blocks]
  rw [he]
  have hcard : (block i).card = 4 := by simp [block]
  have hle := Finset.le_card_sdiff S (block i)
  omega

private theorem fill_blocks {α : Type*} [DecidableEq α] {H : ((α × Fin 4) → ℝ) × ℝ}
    (Q D : Finset α) (S : Finset (α × Fin 4)) (hs : S.card ≤ 2) (s : α → Bool)
    (x : α × Fin 4 → Bool) (hg : Good H (blocks D ∪ S) x)
    (hpar : ∀ i ∈ D, parity (block i) x = s i) (hd : Disjoint Q D) :
    ∃ y, Good H (blocks (D ∪ Q) ∪ S) y ∧ ∀ i ∈ D ∪ Q, parity (block i) y = s i := by
  induction Q using Finset.induction_on generalizing D x with
  | empty => exact ⟨x, by simpa using hg, by simpa using hpar⟩
  | @insert i Q hi ih =>
    obtain ⟨hiD, hQD⟩ := Finset.disjoint_insert_left.mp hd
    obtain ⟨z, hfix, hgood, hz⟩ := extend_parity hg (block i) (free_block D S hiD hs) (s i)
    have hdom : blocks D ∪ S ∪ block i = blocks (insert i D) ∪ S := by
      ext ⟨j, t⟩
      simp [blocks, block, eq_comm (a := i), or_assoc, or_comm, or_left_comm]
    rw [hdom] at hgood
    have hpar' (j) (hj : j ∈ insert i D) : parity (block j) z = s j := by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hz
      · apply (parity_eq ?_).trans (hpar j hj)
        rintro ⟨v, t⟩ hv
        have hloc : j = v := by simpa [block] using hv
        subst v
        exact hfix _ (Finset.mem_union_left _ (by simp [blocks, hj]))
    obtain ⟨y, hy, hyp⟩ := ih (insert i D) z hgood hpar' (by simp [hi, hQD])
    rw [Finset.union_insert]
    rw [Finset.insert_union] at hy hyp
    exact ⟨y, hy, hyp⟩

private theorem leaf_search {F : CNF} {H : (Bits F → ℝ) × ℝ} {B : Set (Bits F → Bool)}
    (hb : B ∈ xorLift F) (hleaf : ∀ x, InHalfspace H x → x ∈ B)
    (D : Finset ↥F.vars) (s : ↥F.vars → Bool) (x : Bits F → Bool) (hg : Good H (blocks D) x)
    (hs : ∀ i ∈ D, parity (block i) x = s i) : Search F D s 0 := by
  obtain ⟨C, hC, z, hbad, rfl⟩ := hb
  refine ⟨C, .ax hC, le_rfl, ?_⟩
  rintro ⟨m, b⟩ hl
  let i : ↥F.vars := ⟨m, CNF.mem_vars.mpr ⟨C, hC, b, hl⟩⟩
  have hpar (v : Bits F → Bool) (hv : InHalfspace H v) : parity (block i) v ≠ b := by
    have he := hleaf v hv
    apply (parity_eq (x := v) (y := z) ?_).symm ▸ hbad i b hl
    rintro ⟨j, t⟩ hj
    have hloc : i = j := by simpa using hj
    subst j
    exact he i b hl t
  by_cases hi : i ∈ D
  · obtain ⟨v, hfix, hv⟩ := good_point hg
    refine ⟨i, hi, rfl, ?_⟩
    rw [← hs i hi, ← parity_eq (x := v) (y := x) (fun j hj => hfix j ?_)]
    · exact hpar v hv
    · obtain ⟨j, t⟩ := j
      simp [block] at hj
      simpa [blocks, hj] using hi
  · have hfree : 2 ≤ (block i \ blocks D).card := by simpa using free_block D ∅ hi (by simp)
    obtain ⟨w, _, hw, hwb⟩ := extend_parity hg (block i) hfree b
    obtain ⟨v, hfix, hv⟩ := good_point hw
    exact False.elim (hpar v hv
      ((parity_eq fun j hj => hfix j (Finset.mem_union_right _ hj)).trans hwb))

private theorem search_mono {F : CNF} {D : Finset ↥F.vars} {s : ↥F.vars → Bool} {a b : ℕ}
    (h : Search F D s a) (hle : a ≤ b) : Search F D s b := by
  obtain ⟨C, t, ht, hf⟩ := h
  exact ⟨C, t, ht.trans hle, hf⟩

private theorem simulate {F : CNF} {H : (Bits F → ℝ) × ℝ} {d : ℕ}
    (t : Derivation (xorLift F) H d) : ∀ D s x, Good H (blocks D) x →
      (∀ i ∈ D, parity (block i) x = s i) → Search F D s (2 * d) := by
  induction t with
  | leaf hb hl => exact leaf_search hb hl
  | @fork H V W p q hc _ _ ihv ihw =>
    intro D s x hg hr
    obtain ⟨K, hK, S, hS, y, hy, hgood⟩ := good_child hg hc
    let Q := S.image Prod.fst \ D
    have hQD : Disjoint Q D := Finset.sdiff_disjoint
    have hsize : Q.card ≤ 2 := (Finset.card_le_card Finset.sdiff_subset).trans
      (Finset.card_image_le.trans hS)
    have hsub : S ⊆ blocks (D ∪ Q) := by
      rintro ⟨j, a⟩ hj
      have hjm : j ∈ S.image Prod.fst := Finset.mem_image.mpr ⟨_, hj, rfl⟩
      by_cases hjD : j ∈ D <;> simp_all [blocks, Q]
    have hrun := query_many Q D s (2 * max p q) hQD fun z hz => by
      have hpy (i) (hi : i ∈ D) : parity (block i) y = z i := by
        rw [hz i hi, ← hr i hi]
        apply parity_eq
        rintro ⟨j, a⟩ hja
        have hji : i = j := by simpa [block] using hja
        subst j
        exact hy _ (by simp [blocks, hi])
      obtain ⟨w, hgw, hpw⟩ := fill_blocks Q D S hS z y hgood hpy hQD
      rw [Finset.union_eq_left.mpr hsub] at hgw
      rcases List.mem_cons.mp hK with rfl | htail
      · exact search_mono (ihv _ _ _ hgw hpw) (Nat.mul_le_mul_left 2 (le_max_left ..))
      · obtain rfl := List.mem_singleton.mp htail
        exact search_mono (ihw _ _ _ hgw hpw) (Nat.mul_le_mul_left 2 (le_max_right ..))
    exact search_mono hrun (by omega)

/-- **Minimum resolution depth.** For an unsatisfiable formula $F$,
$\mathrm{depth}_{\mathrm{Res}}(F)=\min_{T:F\,\vdash_{\mathrm{Res}}\,\bot}\mathrm{depth}(T)$,
where $T$ ranges over resolution trees deriving the empty clause and $\mathrm{depth}(T)$
is the number of edges on a longest branch. An input clause has depth zero.
Unfolding a resolution DAG into a tree preserves the longest branch.

Source: [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.1)][fleming2021branchandcutv2] (not read; unverified). -/
noncomputable def resolutionDepth (F : CNF) (hu : ¬ CNFSat F) : ℕ := by
  classical
  exact Nat.find (p := fun k => ∃ t : F.ResolutionTree [], treeDepth t = k)
    ⟨_, (decisionTreeRefutation F hu).val, rfl⟩

/-- **Lifting resolution depth by four-bit parity.** If a semantic cutting planes refutation
of $F\circ\mathrm{XOR}_4^n$ has depth $d$, then $\mathrm{depth}_{\mathrm{Res}}(F)\le 2d$.
This holds for every unsatisfiable CNF $F$, including one containing the empty clause.

Source: [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.1, Theorem 5.5)][fleming2021branchandcutv2] (not read; unverified). -/
theorem xor_depth_lifting (F : CNF) (hu : ¬ CNFSat F) {d : ℕ}
    (t : Derivation (xorLift F) (0, 0) d) : resolutionDepth F hu ≤ 2 * d := by
  classical
  obtain ⟨C, tree, ht, hf⟩ := simulate t ∅ (fun _ => false) (fun _ => false)
    (by simp [Good, part, blocks]) (by simp)
  have he : C = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
    obtain ⟨i, hi, _⟩ := hf l hl
    exact Finset.notMem_empty i hi
  subst C
  exact (Nat.find_min' _ ⟨tree, rfl⟩).trans ht

section DepthCertificates

open MathlibExt.Logic.SupercriticalTradeoffsWanted (IsDepthAnnotatedStep Refutation refutationDepth)

-- Build a depth-annotated trace in postorder. Appending a subtree never renumbers existing lines.
private def TraceOK (F : CNF) (k : ℕ) (L : List (CNFClause × ℕ)) : Prop :=
  (∀ i (hi : i < L.length), IsDepthAnnotatedStep F (L.take i) L[i]) ∧ ∀ l ∈ L, l.2 ≤ k

private theorem record_line {F : CNF} {k : ℕ} {L : List (CNFClause × ℕ)} {l : CNFClause × ℕ}
    (hL : TraceOK F k L) (hl : IsDepthAnnotatedStep F L l) (hk : l.2 ≤ k) :
    TraceOK F k (L ++ [l]) := by
  constructor
  · intro i hi
    by_cases hpre : i < L.length
    · rw [List.take_append_of_le_length hpre.le, List.getElem_append_left hpre]
      exact hL.1 i hpre
    · have he : i = L.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        omega
      subst i
      simpa using hl
  · intro a ha
    rcases List.mem_append.mp ha with hin | hin
    · exact hL.2 a hin
    · simpa [List.mem_singleton.mp hin] using hk

private theorem record_tree {F : CNF} {C : CNFClause} (t : F.ResolutionTree C) (k : ℕ)
    (ht : treeDepth t ≤ k) (L : List (CNFClause × ℕ)) (hL : TraceOK F k L) :
    ∃ M, TraceOK F k M ∧ L ⊆ M ∧ M.getLast? = some (C, treeDepth t) := by
  induction t generalizing L with
  | ax h =>
    exact ⟨L ++ [(_, 0)], record_line hL (Or.inl ⟨h, rfl⟩) ht,
      fun _ hmem => List.mem_append_left _ hmem, List.getLast?_concat⟩
  | @resolve C D x u v hpos hneg ihu ihv =>
    change max (treeDepth u) (treeDepth v) + 1 ≤ k at ht
    obtain ⟨M, hM, hLM, hu⟩ := ihu (by omega) L hL
    obtain ⟨N, hN, hMN, hv⟩ := ihv (by omega) M hM
    let l := (CNFClause.resolvent x C D, max (treeDepth u) (treeDepth v) + 1)
    have hs : IsDepthAnnotatedStep F N l := Or.inr (Or.inl
      ⟨x, _, hMN (List.mem_of_getLast? hu), _, List.mem_of_getLast? hv, hpos, hneg, rfl, rfl⟩)
    exact ⟨N ++ [l], record_line hN hs ht, fun _ hmem => List.mem_append_left _ (hMN (hLM hmem)),
      List.getLast?_concat⟩
  | @weaken C D u hsub ihu =>
    change treeDepth u + 1 ≤ k at ht
    obtain ⟨M, hM, hLM, hu⟩ := ihu (by omega) L hL
    let l := (D, treeDepth u + 1)
    have hs : IsDepthAnnotatedStep F M l := Or.inr (Or.inr ⟨_, List.mem_of_getLast? hu, hsub, rfl⟩)
    exact ⟨M ++ [l], record_line hM hs ht, fun _ hmem => List.mem_append_left _ (hLM hmem),
      List.getLast?_concat⟩

private theorem erase_step {F : CNF} {L : List (CNFClause × ℕ)} {l : CNFClause × ℕ}
    (h : IsDepthAnnotatedStep F L l) : CNF.IsResolutionStep F (L.map Prod.fst) l.1 := by
  rcases h with ⟨hax, _⟩ | ⟨x, a, ha, b, hb, hp, hn, he, _⟩ | ⟨a, ha, hw, _⟩
  · exact Or.inl hax
  · exact Or.inr (Or.inl ⟨x, _, List.mem_map_of_mem ha, _, List.mem_map_of_mem hb, hp, hn, he⟩)
  · exact Or.inr (Or.inr ⟨_, List.mem_map_of_mem ha, hw⟩)

private theorem trace_bound (L : List (CNFClause × ℕ)) (k : ℕ) (h : ∀ a ∈ L, a.2 ≤ k) :
    (L.map Prod.snd).foldr max 0 ≤ k := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    exact max_le (h a List.mem_cons_self) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- **Depth lifting for general resolution refutations.** Given a semantic cutting planes
refutation of $F\circ\mathrm{XOR}_4^n$ of depth $d$, there exists a depth-annotated resolution
DAG $\pi$ refuting $F$ with $\max_{(C,h)\in\pi} h\le 2d$. Input clauses have depth zero;
each inference adds one to its greatest premise depth.

Source: DAG formulation derived here from [N. Fleming et al., *On the Power and Limitations of
Branch and Cut* (§5.1, Theorem 5.5)][fleming2021branchandcutv2] (not read; unverified). -/
theorem xor_depth_lifting_dag (F : CNF) (hu : ¬ CNFSat F) {d : ℕ}
    (t : Derivation (xorLift F) (0, 0) d) : ∃ π : Refutation F, refutationDepth π ≤ 2 * d := by
  classical
  obtain ⟨u, hmin⟩ : ∃ u : F.ResolutionTree [], treeDepth u = resolutionDepth F hu := by
    unfold resolutionDepth
    exact Nat.find_spec (p := fun k => ∃ v : F.ResolutionTree [], treeDepth v = k) _
  obtain ⟨L, hL, _, hlast⟩ := record_tree u (2 * d) (hmin.le.trans (xor_depth_lifting F hu t)) []
    ⟨by simp, by simp⟩
  have hder : F.IsResolutionDerivation (L.map Prod.fst) := by
    intro i hi
    have hiL : i < L.length := by simpa using hi
    simpa only [List.map_take, List.getElem_map] using erase_step (hL.1 i hiL)
  exact ⟨⟨L, ⟨hder, by simp [List.getLast?_map, hlast]⟩, hL.1⟩, trace_bound L _ hL.2⟩

end DepthCertificates

section Equations

variable {κ : Type*} [DecidableEq κ] [DecidableEq ι]

/-- **Boundary variables.** For row supports $A_j$, the boundary of a set $W$ of rows is
$\partial W=\{i : |\{j\in W : i\in A_j\}|=1\}$: it counts variables belonging to exactly
one of the selected equations.

Source: [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.2, Definition 5.7)][fleming2021branchandcutv2] (not read; unverified). -/
def boundary (A : κ → Finset ι) (W : Finset κ) : Finset ι :=
  W.biUnion fun j => (A j).filter fun i => ∀ k ∈ W, i ∈ A k → k = j

/-- **Boundary expansion.** The supports have expansion $(r,c)$ if every set $W$ of at most
$r$ equations has $|\partial W|\ge c|W|$, including the empty set.

Source: [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.2, Definition 5.7)][fleming2021branchandcutv2] (not read; unverified). -/
def BoundaryExpands (A : κ → Finset ι) (r : ℕ) (c : ℝ) : Prop :=
  ∀ W : Finset κ, W.card ≤ r → c * W.card ≤ (boundary A W).card

/-- **Parity equations as clauses.** The equation $\bigoplus_{i\in A_j} x_i=b_j$ excludes,
for each assignment $z$ of the opposite parity, the subcube $x|_{A_j}=z|_{A_j}$. Each
excluded subcube is the falsifying set of one clause in the canonical CNF.

Source: [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.2, Theorem 5.8)][fleming2021branchandcutv2] (not read; unverified). -/
def paritySystem (A : κ → Finset ι) (b : κ → Bool) : Set (Set (ι → Bool)) :=
  {B | ∃ j z, parity (A j) z ≠ b j ∧ B = {x | ∀ i ∈ A j, x i = z i}}

omit [Fintype ι] in
private theorem bd_single (A : κ → Finset ι) (j : κ) : boundary A {j} = A j := by
  delta boundary
  simp

private abbrev nb (A : κ → Finset ι) (W : Finset κ) := W.biUnion A

omit [Fintype ι] in
private theorem bd_union (A : κ → Finset ι) (W X : Finset κ) (T : Finset ι) :
    boundary A (W ∪ X) \ T ⊆ (boundary A W \ T) ∪ (boundary A X \ (T ∪ nb A W)) := by
  intro i hi
  obtain ⟨hb, ht⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨j, hj, hpriv⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨ha, hu⟩ := Finset.mem_filter.mp hpriv
  by_cases hjW : j ∈ W
  · apply Finset.mem_union_left
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hjW, Finset.mem_filter.mpr
      ⟨ha, fun k hk => hu k (Finset.mem_union_left _ hk)⟩⟩, ht⟩
  · apply Finset.mem_union_right
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j,
      (Finset.mem_union.mp hj).resolve_left hjW,
      Finset.mem_filter.mpr ⟨ha, fun k hk => hu k (Finset.mem_union_right _ hk)⟩⟩, ?_⟩
    intro hin
    rcases Finset.mem_union.mp hin with hit | hit
    · exact ht hit
    · obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hit
      exact hjW (hu k (Finset.mem_union_left _ hk) hik ▸ hk)

omit [Fintype ι] in
private theorem union_cost (A : κ → Finset ι) (W X : Finset κ) (T : Finset ι) :
    (boundary A (W ∪ X) \ T).card ≤ (boundary A W \ T).card +
      (boundary A X \ (T ∪ nb A W)).card :=
  (Finset.card_le_card (bd_union A W X T)).trans (Finset.card_union_le ..)

omit [Fintype ι] in
private theorem peel_row (A : κ → Finset ι) (X : Finset κ) (D : Finset ι) (hne : X.Nonempty)
    (hexp : 2 * X.card ≤ (boundary A X \ D).card) :
    ∃ j ∈ X, 2 ≤ (A j \ (D ∪ nb A (X.erase j))).card := by
  let V (j) := A j \ (D ∪ nb A (X.erase j))
  have hsub : boundary A X \ D ⊆ X.biUnion V := by
    intro i hi
    obtain ⟨hb, hD⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨j, hj, hp⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨ha, hu⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_sdiff.mpr ⟨ha, ?_⟩⟩
    intro hin
    rcases Finset.mem_union.mp hin with hh | hh
    · exact hD hh
    · obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hh
      exact (Finset.mem_erase.mp hk).1 (hu k (Finset.mem_erase.mp hk).2 hik)
  by_contra! hn
  have hcount : (X.biUnion V).card ≤ X.card := calc
    _ ≤ ∑ j ∈ X, (V j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ X, 1 := Finset.sum_le_sum fun j hj => Nat.le_of_lt_succ (hn j hj)
    _ = _ := by simp
  have hpos := Finset.card_pos.mpr hne
  have hbound := (Finset.card_le_card hsub).trans hcount
  omega

omit [Fintype ι] in
private theorem solve_rows (A : κ → Finset ι) (b : κ → Bool) {H : (ι → ℝ) × ℝ}
    (D : Finset ι) (x : ι → Bool) (hx : Good H D x) (X : Finset κ)
    (hexp : ∀ Y ⊆ X, Y.Nonempty → 2 * Y.card ≤ (boundary A Y \ D).card) :
    ∃ y, (∀ i ∈ D, y i = x i) ∧ Good H (D ∪ nb A X) y ∧ ∀ j ∈ X, parity (A j) y = b j := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hX
    · exact ⟨x, fun _ _ => rfl, by simpa [nb] using hx, by simp⟩
    obtain ⟨j, hj, hjfree⟩ := peel_row A X D hX (hexp _ (by rfl) hX)
    obtain ⟨v, hvD, hgv, hvp⟩ := ih (X.erase j) (Finset.erase_ssubset hj)
      fun Y hY => hexp Y (hY.trans (Finset.erase_subset ..))
    obtain ⟨y, hfix, hgy, hpy⟩ := extend_parity hgv (A j) hjfree (b j)
    have he : D ∪ nb A (X.erase j) ∪ A j = D ∪ nb A X := by
      have heSets := Finset.biUnion_insert (s := X.erase j) (a := j) (t := A)
      rw [Finset.insert_erase hj] at heSets
      unfold nb
      rw [heSets, Finset.union_assoc, Finset.union_comm (A j)]
    rw [he] at hgy
    refine ⟨y, fun i hi => (hfix i (Finset.mem_union_left _ hi)).trans (hvD i hi), hgy, ?_⟩
    intro k hk
    by_cases hkj : k = j
    · simpa [hkj] using hpy
    · have hk' := Finset.mem_erase.mpr ⟨hkj, hk⟩
      exact (parity_eq fun i hi => hfix i (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, hk', hi⟩))).trans (hvp k hk')

private def Strong (A : κ → Finset ι) (r : ℕ) (W : Finset κ) (T : Finset ι) : Prop :=
  ∀ Y : Finset κ, Disjoint W Y → W.card + Y.card ≤ r → Y.Nonempty →
    3 * Y.card < (boundary A Y \ (T ∪ nb A W)).card

private def Closed (A : κ → Finset ι) (r : ℕ) (W : Finset κ) (T : Finset ι) : Prop :=
  W.card ≤ r ∧ (boundary A W \ T).card ≤ 3 * W.card ∧ Strong A r W T

omit [Fintype ι] in
private theorem close_rows [Finite κ] (A : κ → Finset ι) (r : ℕ) (W : Finset κ) (T : Finset ι)
    (P : Finset ι) (hc : Closed A r W T) : ∃ X : Finset κ, Disjoint W X ∧ W.card + X.card ≤ r ∧
      Closed A r (W ∪ X) (T ∪ P) := by
  classical
  let instRows : Fintype κ := Fintype.ofFinite κ
  let T' := T ∪ P
  let D := T' ∪ nb A W
  let cheap (Y : Finset κ) := Disjoint W Y ∧ W.card + Y.card ≤ r ∧
    (boundary A Y \ D).card ≤ 3 * Y.card
  let choices := Finset.univ.filter cheap
  have hch (Y : Finset κ) : Y ∈ choices ↔ cheap Y := by simp [choices]
  have hne : choices.Nonempty := by
    refine ⟨∅, (hch _).mpr ⟨by simp, by simpa using hc.1, ?_⟩⟩
    change ((∅ : Finset ι) \ D).card ≤ 3 * 0
    simp
  obtain ⟨X, hX, hmax⟩ := choices.exists_max_image Finset.card hne
  obtain ⟨hd, hr, hcheap⟩ := (hch _).mp hX
  have hcard := Finset.card_union_of_disjoint hd
  refine ⟨X, hd, hr, hcard ▸ hr, ?_, ?_⟩
  · have hcost := union_cost A W X T'
    have hmon : boundary A W \ T' ⊆ boundary A W \ T :=
      Finset.sdiff_subset_sdiff (by rfl) Finset.subset_union_left
    have hwcost := (Finset.card_le_card hmon).trans hc.2.1
    change (boundary A X \ (T' ∪ nb A W)).card ≤ _ at hcheap
    change (boundary A (W ∪ X) \ T').card ≤ _
    omega
  · intro Y hdis hcap hpos
    by_contra! hn
    obtain ⟨hWY, hXY⟩ := Finset.disjoint_union_left.mp hdis
    have hsum := Finset.card_union_of_disjoint hXY
    have hdom : D ∪ nb A X = T' ∪ nb A (W ∪ X) := by
      simp [D, nb, Finset.union_biUnion, Finset.union_assoc]
    have hunion := union_cost A X Y D
    rw [hdom] at hunion
    have hcand : cheap (X ∪ Y) := by
      refine ⟨Finset.disjoint_union_right.mpr ⟨hd, hWY⟩, by omega, ?_⟩
      change (boundary A Y \ (T' ∪ nb A (W ∪ X))).card ≤ _ at hn
      omega
    have hm := hmax _ ((hch _).mpr hcand)
    have hpos' := Finset.card_pos.mpr hpos
    omega

omit [Fintype ι] in
private theorem residual_two (A : κ → Finset ι) {r : ℕ} {W X : Finset κ} {T P : Finset ι}
    (hs : Strong A r W T) (hd : Disjoint W X) (hr : W.card + X.card ≤ r) (hp : P.card ≤ 2)
    (Y : Finset κ) (hY : Y ⊆ X) (hne : Y.Nonempty) :
    2 * Y.card ≤ (boundary A Y \ (T ∪ P ∪ nb A W)).card := by
  have hycard := Finset.card_le_card hY
  have hexp := hs Y (hd.mono_right hY) (by omega) hne
  have hpos := Finset.card_pos.mpr hne
  have hsub := Finset.le_card_sdiff P (boundary A Y \ (T ∪ nb A W))
  have he : (boundary A Y \ (T ∪ nb A W)) \ P = boundary A Y \ (T ∪ P ∪ nb A W) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [he] at hsub
  omega

omit [Fintype ι] in
private theorem room_left (A : κ → Finset ι) {r : ℕ} {s : ℝ} {W : Finset κ} {T : Finset ι}
    (hexp : BoundaryExpands A r (s + 3)) (hc : Closed A r W T) (ht : (T.card : ℝ) < r * s) :
    W.card < r := by
  apply lt_of_le_of_ne hc.1
  intro he
  have hsize := hexp W hc.1
  have hbound : (boundary A W).card ≤ 3 * W.card + T.card := by
    have hgap := Finset.le_card_sdiff T (boundary A W)
    have hcost := hc.2.1
    omega
  rw [he] at hsize hbound
  have hreal : ((boundary A W).card : ℝ) ≤ 3 * r + T.card := by exact_mod_cast hbound
  linarith [show (s + 3) * (r : ℝ) = r * s + 3 * r by ring]

private theorem parity_walk [Finite κ] (A : κ → Finset ι) (b : κ → Bool) {r : ℕ} {s : ℝ}
    (hexp : BoundaryExpands A r (s + 3)) {H : (ι → ℝ) × ℝ} {d : ℕ}
    (tree : Derivation (paritySystem A b) H d) : ∀ W T x, Closed A r W T →
      Good H (T ∪ nb A W) x → (∀ j ∈ W, parity (A j) x = b j) →
      (T.card : ℝ) + 2 * d < r * s → False := by
  induction tree with
  | @leaf H B hb hl =>
    intro W T x hc hg hpar ht
    obtain ⟨j, z, hbad, rfl⟩ := hb
    have hcontra (v : ι → Bool) (hv : InHalfspace H v) (hs : parity (A j) v = b j) : False :=
      hbad ((parity_eq (hl v hv)).symm.trans hs)
    by_cases hj : j ∈ W
    · obtain ⟨v, hvfix, hv⟩ := good_point hg
      exact hcontra v hv ((parity_eq fun i hi => hvfix i (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩))).trans (hpar j hj))
    · have hroom := room_left A hexp hc (by simpa using ht)
      have hfree := hc.2.2 {j} (by simpa using hj)
        (by simp only [Finset.card_singleton]; omega) (by simp)
      have hcount : 2 ≤ (A j \ (T ∪ nb A W)).card := by
        simpa [bd_single] using (le_trans (by decide : 2 ≤ 4) hfree : 2 ≤ _)
      obtain ⟨v, _, hv, hvp⟩ := extend_parity hg (A j) hcount (b j)
      obtain ⟨w, hwfix, hw⟩ := good_point hv
      exact hcontra w hw ((parity_eq fun i hi => hwfix i (Finset.mem_union_right _ hi)).trans hvp)
  | @fork H V L p q hcov _ _ ihv ihl =>
    intro W T x hc hg hpar ht
    obtain ⟨K, hK, P, hP, y, hfix, hgood⟩ := good_child hg hcov
    obtain ⟨X, hd, hr, hc'⟩ := close_rows A r W T P hc
    let D := T ∪ P ∪ nb A W
    have hDOM : T ∪ nb A W ∪ P = D := by simp [D, Finset.union_assoc, Finset.union_comm P]
    rw [hDOM] at hgood
    obtain ⟨v, hvfix, hgv, hvp⟩ := solve_rows A b D y hgood X
      (residual_two A hc.2.2 hd hr hP)
    have hdom' : D ∪ nb A X = T ∪ P ∪ nb A (W ∪ X) := by
      simp [D, nb, Finset.union_assoc, Finset.union_biUnion]
    rw [hdom'] at hgv
    have hp' (j) (hj : j ∈ W ∪ X) : parity (A j) v = b j := by
      rcases Finset.mem_union.mp hj with hw | hnew
      · apply (parity_eq ?_).trans (hpar j hw)
        intro i hi
        have hn : i ∈ nb A W := Finset.mem_biUnion.mpr ⟨j, hw, hi⟩
        exact (hvfix i (Finset.mem_union_right _ hn)).trans (hfix i (Finset.mem_union_right _ hn))
      · exact hvp j hnew
    have hbudget (e : ℕ) (he : e ≤ max p q) : ((T ∪ P).card : ℝ) + 2 * e < r * s := by
      have hn : (T ∪ P).card + 2 * e ≤ T.card + 2 * (max p q + 1) := by
        have hunion := Finset.card_union_le T P
        omega
      exact lt_of_le_of_lt (by exact_mod_cast hn) ht
    rcases List.mem_cons.mp hK with rfl | hh
    · exact ihv _ _ _ hc' hgv hp' (hbudget _ (le_max_left ..))
    · obtain rfl := List.mem_singleton.mp hh
      exact ihl _ _ _ hc' hgv hp' (hbudget _ (le_max_right ..))

/-- **Depth lower bound for expanding parity systems.** Suppose each set of at most $r$
equations has at least $(s+3)$ boundary variables per equation. Any depth-$d$ semantic
cutting planes refutation of the CNF encoding then satisfies $rs\le 2d$. The bound concerns
all refutations, so it applies without any convention for the depth of a satisfiable system.

Source: [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.2, Theorem 5.8)][fleming2021branchandcutv2] (not read; unverified). -/
theorem boundary_expander_depth [Finite κ] (A : κ → Finset ι) (b : κ → Bool) {r : ℕ} {s : ℝ}
    (hexp : BoundaryExpands A r (s + 3)) {d : ℕ} (t : Derivation (paritySystem A b) (0, 0) d) :
    r * s ≤ 2 * (d : ℝ) := by
  by_contra! hsmall
  have hpos : 0 < s := by
    by_contra! hs
    have hnon := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) r) hs
    linarith [Nat.cast_nonneg (α := ℝ) d]
  apply parity_walk A b hexp t ∅ ∅ (fun _ => false) _ (by simp [Good, part, nb])
    (by simp) (by simpa using hsmall)
  refine ⟨by simp, le_rfl, ?_⟩
  intro Y _ hcap hne
  have hy := hexp Y (by simpa using hcap)
  have hcard : (0 : ℝ) < Y.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hs' := mul_pos hpos hcard
  rw [show (∅ : Finset ι) ∪ nb A ∅ = ∅ by simp [nb], Finset.sdiff_empty]
  exact_mod_cast (show 3 * (Y.card : ℝ) < (boundary A Y).card by nlinarith)

end Equations

section Tseitin

variable {V : Type*} [DecidableEq V]

/-- **Support of a Tseitin equation.** At vertex $v$ of a simple graph $G=(V,E)$ the
variables in the parity equation are $I_v=\{e\in E:v\in e\}$, indexed by actual edges.

Source: [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.4)][fleming2021branchandcutv2] (not read; unverified). -/
def incident (G : SimpleGraph V) [Fintype G.edgeSet] (v : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e => v ∈ e.val

/-- **Tseitin depth on edge expanders.** If every set of at most $\lfloor n/2\rfloor$
vertices has at least four leaving edges per vertex, every semantic cutting planes
refutation of the graph parity clauses has depth $d\ge\lfloor n/2\rfloor/2$.
The boundary of vertex rows counts precisely the edges with one endpoint in the set.

Source: consequence of [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.2, Theorem 5.8; §5.4)][fleming2021branchandcutv2] (not read; unverified). -/
theorem tseitin_expander_depth [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : V → Bool) (hexp : BoundaryExpands (incident G) (Fintype.card V / 2) 4)
    {d : ℕ} (t : Derivation (paritySystem (incident G) b) (0, 0) d) :
    Fintype.card V / 2 ≤ 2 * d := by
  have h := boundary_expander_depth (incident G) b (s := 1) (by norm_num; exact hexp) t
  exact_mod_cast (by simpa using h : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ 2 * (d : ℝ))

private theorem incident_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (incident G v).card = G.degree v := by
  have he : (incident G v).image Subtype.val = G.incidenceFinset v := by
    ext e
    rw [G.incidenceFinset_eq_filter]
    delta incident
    simp [and_comm]
  rw [← G.card_incidenceFinset_eq_degree, ← he,
    Finset.card_image_of_injective _ Subtype.val_injective]

/-- **Graphs with linear Tseitin depth.** For every $n\ge 8$ the complete graph on $n$
vertices admits an odd charge vector for which every semantic cutting planes refutation
has depth at least $n/4$. This explicit family uses degree $n-1$, not bounded degree.

Source: derived here from [N. Fleming et al., *On the Power and Limitations of Branch and Cut*
(§5.2, Theorem 5.8)][fleming2021branchandcutv2] (not read; unverified). -/
theorem tseitin_linear_depth (n : ℕ) (hn : 8 ≤ n) :
    ∃ b : Fin n → Bool, (∑ v, (b v).toNat) % 2 = 1 ∧ ∀ d : ℕ,
      Derivation (paritySystem (incident (⊤ : SimpleGraph (Fin n))) b) (0, 0) d → n ≤ 4 * d := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let b := fun v => decide (v = v₀)
  refine ⟨b, ?_, ?_⟩
  · simp [b, Bool.toNat, v₀]
  · intro d t
    let G : SimpleGraph (Fin n) := ⊤
    have hexp : BoundaryExpands (incident G) 1 (((n : ℝ) - 4) + 3) := by
      intro W hW
      rcases W.eq_empty_or_nonempty with rfl | hWpos
      · rw [show boundary (incident G) ∅ = ∅ from rfl]
        simp
      · have hone : W.card = 1 := le_antisymm hW hWpos.card_pos
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
        suffices hbound : (n : ℝ) - 4 + 3 ≤ (incident G v).card by simpa [bd_single] using hbound
        have hdeg : (incident G v).card = n - 1 := by
          rw [incident_card]
          simp [G, SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl]
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hdeg, hcast]
        linarith
    have hl := boundary_expander_depth (incident G) b hexp t
    have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn
    exact_mod_cast (show (n : ℝ) ≤ 4 * d by push_cast at hl; linarith)

end Tseitin

end Cslib.Logic.SemanticCuttingPlanes
