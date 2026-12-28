/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import MathlibExt.Probability.McDiarmid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Dense K₅-free graphs without large triangle-free sets

`MathlibExt.Combinatorics.K5FreeTriangleFreeSubsetWanted.conjecture_refuted` refutes
`MathlibExt.Combinatorics.K5FreeTriangleFreeSubsetWanted.conjecture` at density $1/144$.
For each $c > 0$ we construct arbitrarily large K₅-free graphs on $N$ vertices with at least
$N^2/144$ edges in which every set of at least $cN$ vertices contains a triangle.

The two parts are copies of the set of ternary arrays with $n$ rows and $m$ columns.
Within a part, adjacent arrays differ by a cyclic shift outside at most $2r$ rows.
Concentration of the distance to a set puts a triangle in every sufficiently large set.
Across the parts, we sample one pair of rows in each column and score the sums of their
entries. Averaging over signs gives many cross edges. Sparsity of the sampled pairs
prevents an edge in one part from joining all three vertices of a triangle in the other.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record `EP-533`), CC BY 4.0.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-533`), CC BY 4.0.
-/

@[expose] public section

open Filter SimpleGraph

namespace MathlibExt.Combinatorics.K5FreeTriangleFreeSubsetWanted

open scoped Classical in
/-- **EP-533: linear triangle-free sets in dense $K_5$-free graphs.** The conjecture states that
for every real $\delta > 0$ there is a real $c > 0$ such that, for all sufficiently large $n$,
every $K_5$-free simple graph on $n$ vertices with at least $\delta n^2$ edges has a
triangle-free set of at least $c n$ vertices (a set of vertices no three of which are pairwise
adjacent). -/
def conjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 5 →
      δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
        ∃ S : Finset (Fin n), c * (n : ℝ) ≤ (S.card : ℝ) ∧
          G.CliqueFreeOn (S : Set (Fin n)) 3

open Finset

private abbrev Coord := Fin 3
private abbrev Word (n m : ℕ) := Fin n → Fin m → Coord

variable {n m r : ℕ}

private abbrev Pattern (n m : ℕ) := Fin m → Fin n × Fin n

private def Sparse (p : Pattern n m) (r : ℕ) : Prop :=
  ∀ a b : Finset (Fin n), #a ≤ 6 * r → #b ≤ 6 * r →
    #(univ.filter fun i => p i ∈ a ×ˢ b) ≤ 130 * r

private lemma cover {a : Finset (Fin n)} {d : ℕ} (ha : #a ≤ d) (hd : d ≤ n) :
    ∃ f : Fin d → Fin n, a ⊆ univ.image f := by
  obtain ⟨b, hab, hb⟩ := exists_superset_card_eq ha (by simpa using hd)
  subst d
  refine ⟨fun i => b.equivFin.symm i, fun x hx => ?_⟩
  exact mem_image.mpr ⟨b.equivFin ⟨x, hab hx⟩, mem_univ _, by simp⟩

-- Weight a pattern by k for each column whose pair falls in the given rectangle.
-- Summing over patterns factors by columns. Summing over rectangles then gives a
-- pattern whose weight is below the threshold for every rectangle at once.
private lemma sparse_aux (k : ℕ) (hk : 1 < (k : ℝ)) (hn : 0 < n)
    (hd : 6 * r ≤ n) (hm : (m : ℝ) * k * (6 * r) ^ 2 ≤ 36 * r * n ^ 2)
    (hsize : (n : ℝ) ^ (6 * r) * n ^ (6 * r) * Real.exp (36 * r) <
      (k : ℝ) ^ (130 * r)) :
    ∃ p : Pattern n m, Sparse p r := by
  classical
  let instLocalAuto1 : NeZero n := ⟨hn.ne'⟩
  let F := Fin (6 * r) → Fin n
  let box (z : F × F) := (univ.image z.1) ×ˢ (univ.image z.2)
  let w (z : F × F) (x : Fin n × Fin n) : ℝ := if x ∈ box z then k else 1
  let W (p : Pattern n m) (z : F × F) := ∏ i, w z (p i)
  have bound (z : F × F) :
      ∑ p : Pattern n m, W p z ≤ ((n : ℝ) ^ 2) ^ m * Real.exp (36 * r) := by
    have hb : #(box z) ≤ (6 * r) ^ 2 := by
      rw [show #(box z) = _ from card_product _ _, sq]
      exact Nat.mul_le_mul (by simpa using card_image_le (f := z.1) (s := univ))
        (by simpa using card_image_le (f := z.2) (s := univ))
    let t := (k : ℝ) * (6 * r) ^ 2 / (n : ℝ) ^ 2
    have hw : ∑ x, w z x ≤ (n : ℝ) ^ 2 * Real.exp t := by
      calc
        _ ≤ ∑ x : Fin n × Fin n, ((if x ∈ box z then (1 : ℝ) else 0) * k + 1) := by
          apply sum_le_sum
          intro x _
          unfold w
          split <;> simp
        _ = (#(box z) : ℝ) * k + (n : ℝ) ^ 2 := by
          rw [sum_add_distrib, ← sum_mul, sum_boole]
          simp [sq]
        _ ≤ ((6 : ℝ) * r) ^ 2 * k + (n : ℝ) ^ 2 := by gcongr; exact_mod_cast hb
        _ = (n : ℝ) ^ 2 * (t + 1) := by
          unfold t
          field_simp
        _ ≤ _ := by gcongr; exact Real.add_one_le_exp _
    have ht : (m : ℝ) * t ≤ 36 * r := by
      unfold t
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    change (∑ p : Pattern n m, ∏ i, w z (p i)) ≤ _
    rw [← Fintype.prod_sum (fun _ : Fin m => w z), prod_const, card_univ, Fintype.card_fin]
    refine (pow_le_pow_left₀ (sum_nonneg fun x _ => by unfold w; split <;> positivity)
      hw m).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    gcongr
  have ht : ∑ p : Pattern n m, ∑ z, W p z < ∑ _p : Pattern n m, (k : ℝ) ^ (130 * r) := by
    rw [sum_comm]
    refine (sum_le_sum fun z _ => bound z).trans_lt ?_
    simp only [sum_const, card_univ, F, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← sq]
    convert mul_lt_mul_of_pos_left hsize (show 0 < ((n : ℝ) ^ 2) ^ m by positivity) using 1
    ring
  obtain ⟨p, _, hp⟩ := exists_lt_of_sum_lt ht
  refine ⟨p, fun a b ha hb => ?_⟩
  obtain ⟨f, hf⟩ := cover ha hd
  obtain ⟨g, hg⟩ := cover hb hd
  have hw : W p (f, g) < (k : ℝ) ^ (130 * r) :=
    (single_le_sum (f := W p) (fun z _ => prod_nonneg fun i _ => by
      unfold w
      split <;> positivity) (mem_univ (f, g))).trans_lt hp
  simp only [W, w, prod_ite, prod_const, one_pow, mul_one] at hw
  have h := ((pow_lt_pow_iff_right₀ hk).mp hw).le
  refine le_trans (card_le_card ?_) h
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, product_subset_product hf hg (mem_filter.mp hi).2⟩

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def signedSum (a : Fin m → ℝ) (w : Fin m → Bool) := ∑ i, sign (w i) * a i

private lemma moments (a : Fin m → ℝ) :
    let v := ∑ i, (a i) ^ 2
    (∑ w, signedSum a w ^ 2) = (2 : ℝ) ^ m * v ∧
    (∑ w, signedSum a w ^ 4) ≤ 3 * 2 ^ m * v ^ 2 := by
  induction m with
  | zero => simp [signedSum]
  | succ m ih =>
    let b := fun i : Fin m => a i.succ
    obtain ⟨h₂, h₄⟩ := ih b
    have recSum (j : ℕ) :
        ∑ w, signedSum a w ^ j =
          ∑ w, ((a 0 + signedSum b w) ^ j + (-a 0 + signedSum b w) ^ j) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)),
        Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
      apply sum_congr rfl
      intro w _
      change signedSum a (Fin.cons true w) ^ j + signedSum a (Fin.cons false w) ^ j = _
      simp [signedSum, Fin.sum_univ_succ, sign, b]
    dsimp only
    rw [recSum, recSum, Fin.sum_univ_succ]
    constructor
    · simp_rw [show ∀ x : ℝ, (a 0 + x) ^ 2 + (-a 0 + x) ^ 2 =
        2 * a 0 ^ 2 + 2 * x ^ 2 from fun x => by ring]
      rw [sum_add_distrib, sum_const, ← mul_sum, h₂, card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      unfold b
      ring
    · simp_rw [show ∀ x : ℝ, (a 0 + x) ^ 4 + (-a 0 + x) ^ 4 =
        2 * a 0 ^ 4 + 12 * a 0 ^ 2 * x ^ 2 + 2 * x ^ 4 from fun x => by ring]
      rw [sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, ← mul_sum, h₂,
        card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      unfold b at *
      rw [pow_succ (2 : ℝ)]
      linarith only [h₄, show 0 ≤ (2 : ℝ) ^ m * a 0 ^ 4 by positivity]

-- A polynomial in the signed sum minorizes a multiple of the indicator of a large
-- deviation. Its average can be bounded using just the second and fourth moments.
private lemma many_signs (a : Fin m → ℝ) (ha : ∀ i, 1 ≤ (a i) ^ 2)
    {t : ℝ} (ht : 0 < t) (hm : 6 * t ^ 2 ≤ m) :
    (2 : ℝ) ^ m ≤ 6 * ∑ w, if t ≤ |signedSum a w| then (1 : ℝ) else 0 := by
  let v := ∑ i, (a i) ^ 2
  have hv : 6 * t ^ 2 ≤ v := hm.trans (by
    simpa using sum_le_sum (s := univ) (fun i _ => ha i))
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  obtain ⟨h₂, h₄⟩ := moments a
  have bound (x : ℝ) :
      6 * v * x ^ 2 - x ^ 4 - v ^ 2 ≤
        12 * v ^ 2 * (if t ≤ |x| then (1 : ℝ) else 0) := by
    split
    · nlinarith [sq_nonneg (x ^ 2 - 3 * v)]
    · rename_i h
      have hx : 6 * x ^ 2 ≤ v := by nlinarith [sq_abs x, abs_nonneg x]
      nlinarith [mul_le_mul_of_nonneg_left hx hv'.le, sq_nonneg (x ^ 2)]
  have H := sum_le_sum (s := univ) (fun w _ => bound (signedSum a w))
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, h₂, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_sum] at H
  apply le_of_mul_le_mul_left _ (show 0 < 2 * v ^ 2 by positivity)
  unfold v at *
  linarith only [H, h₄]

private abbrev Labels (m : ℕ) := Fin m → Coord → ℝ

private def Bounded (f : Labels m) := ∀ i a, |f i a| ≤ 2

private def score (f : Labels m) (z : Fin m → Coord) (a : Coord) : ℝ :=
  ∑ i, f i (z i + a)

private def Good (r : ℕ) (f : Labels m) (z : Fin m → Coord) : Prop :=
  score f z 1 + 1000 * r ≤ score f z 0 ∧ score f z 2 + 1000 * r ≤ score f z 0

private def label (w : Fin m → Bool) (q : Coord × Bool) : Labels m :=
  fun i a => sign q.2 * (sign (w i) * ((a + q.1).val : ℝ))

private lemma label_bound (w : Fin m → Bool) (q : Coord × Bool) : Bounded (label w q) := by
  intro i a
  have h : ((a + q.1).val : ℝ) ≤ 2 := by
    exact_mod_cast Nat.le_of_lt_succ (a + q.1).isLt
  unfold label sign
  split <;> split <;> simpa using h

private lemma choose_peak (s : Coord → ℝ) (t : ℝ) (ht : 0 ≤ t) (h : 2 * t ≤ |s 0 - s 1|) :
    ∃ q : Coord × Bool, sign q.2 * s (1 + q.1) + t ≤ sign q.2 * s q.1 ∧
      sign q.2 * s (2 + q.1) + t ≤ sign q.2 * s q.1 := by
  rcases le_abs.mp h with h | h
  · by_cases h' : s 2 + t ≤ s 0
    · exact ⟨(0, true), by norm_num [sign]; constructor <;> linarith⟩
    · refine ⟨(1, false), ?_⟩
      change -1 * s 2 + t ≤ -1 * s 1 ∧ -1 * s 0 + t ≤ -1 * s 1
      constructor <;> linarith
  · by_cases h' : s 2 + t ≤ s 1
    · refine ⟨(1, true), ?_⟩
      change 1 * s 2 + t ≤ 1 * s 1 ∧ 1 * s 0 + t ≤ 1 * s 1
      constructor <;> linarith
    · refine ⟨(0, false), ?_⟩
      change -1 * s 1 + t ≤ -1 * s 0 ∧ -1 * s 2 + t ≤ -1 * s 0
      constructor <;> linarith

private lemma good_of_gap (w : Fin m → Bool) (z : Fin m → Coord)
    (h : 2000 * (r : ℝ) ≤ |signedSum (fun i =>
      (z i).val - ((z i + 1).val : ℝ)) w|) :
    ∃ q, Good r (label w q) z := by
  let s (a : Coord) := ∑ i, sign (w i) * ((z i + a).val : ℝ)
  have hs : 2 * (1000 * (r : ℝ)) ≤ |s 0 - s 1| := by
    simpa [s, signedSum, mul_sub, sum_sub_distrib, ← mul_assoc,
      show (2 : ℝ) * 1000 = 2000 by norm_num] using h
  obtain ⟨q, hq⟩ := choose_peak s _ (by positivity) hs
  have he (a : Coord) : score (label w q) z a = sign q.2 * s (a + q.1) := by
    simp only [score, label, s, mul_sum, add_assoc]
  refine ⟨q, ?_⟩
  simp only [Good, he, zero_add]
  exact hq

-- For each input, at least a sixth of the sign choices separate two scores.
-- One of the six rotations and global signs then makes the unshifted score largest
-- by the required margin. Averaging gives a single labeling for all inputs.
open scoped Classical in
private lemma dense (hr : 0 < r) (hm : 6 * (2000 * (r : ℝ)) ^ 2 ≤ m)
    {X : Type} [Fintype X] (z : X → Fin m → Coord) :
    ∃ f : Labels m, Bounded f ∧ (Fintype.card X : ℝ) ≤
      36 * #(univ.filter fun x => Good r f (z x)) := by
  let I (w : Fin m → Bool) (q : Coord × Bool) (x : X) : ℝ :=
    if Good r (label w q) (z x) then 1 else 0
  have bound (x : X) : (2 : ℝ) ^ m ≤ 6 * ∑ w, ∑ q, I w q x := by
    let a (i : Fin m) : ℝ := (z x i).val - ((z x i + 1).val : ℝ)
    have ha (i) : 1 ≤ (a i) ^ 2 := by
      unfold a
      generalize z x i = j
      fin_cases j <;> norm_num [Fin.add_def]
    refine (many_signs a ha (by positivity) hm).trans ?_
    gcongr with w
    split
    · rename_i hw
      obtain ⟨q, hq⟩ := good_of_gap w (z x) hw
      refine le_trans (b := I w q x) (by simp [I, hq]) ?_
      exact single_le_sum (f := fun q => I w q x) (fun q _ => by
        unfold I
        split <;> norm_num) (mem_univ q)
    · exact sum_nonneg fun q _ => by unfold I; split <;> norm_num
  have H : ∑ _p : (Fin m → Bool) × (Coord × Bool), (Fintype.card X : ℝ) ≤
      ∑ p : (Fin m → Bool) × (Coord × Bool), 36 * ∑ x, I p.1 p.2 x := by
    have h := sum_le_sum (s := univ) fun x _ => bound x
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_comm] at h
    simp_rw [sum_comm (s := (univ : Finset X))
      (t := (univ : Finset (Coord × Bool)))] at h
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Fintype.sum_prod_type]
    simp only [Fintype.card_prod, Fintype.card_fun, Coord, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  obtain ⟨⟨w, q⟩, _, h⟩ := exists_le_of_sum_le univ_nonempty H
  refine ⟨label w q, label_bound _ _, ?_⟩
  simpa only [I, sum_boole] using h

private def Step (r : ℕ) (x y : Word n m) : Prop :=
  ∃ a : Finset (Fin n), #a ≤ 2 * r ∧ ∀ i ∉ a, ∀ j, y i j = x i j + 1

private def Near (r : ℕ) (x y : Word n m) : Prop := Step r x y ∨ Step r y x

private lemma apart {x y : Word n m} (h : Near r x y) :
    ∃ a : Finset (Fin n), #a ≤ 2 * r ∧ ∀ i ∉ a, ∀ j, x i j ≠ y i j := by
  rcases h with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
  · exact ⟨a, ha, fun i hi j => by rw [h i hi j]; simp⟩
  · exact ⟨a, ha, fun i hi j => by rw [h i hi j]; simp⟩

private lemma tri_apart {x y z : Word n m} (h : Near r x y) (g : Near r x z)
    (l : Near r y z) :
    ∃ a : Finset (Fin n), #a ≤ 6 * r ∧ ∀ i ∉ a, ∀ j,
      x i j ≠ y i j ∧ x i j ≠ z i j ∧ y i j ≠ z i j := by
  obtain ⟨a, ha, A⟩ := apart h
  obtain ⟨b, hb, B⟩ := apart g
  obtain ⟨c, hc, C⟩ := apart l
  refine ⟨a ∪ b ∪ c, by have := card_union_le a b; have := card_union_le (a ∪ b) c; omega, ?_⟩
  intro i hi j
  simp only [mem_union, not_or] at hi
  exact ⟨A i hi.1.1 j, B i hi.1.2 j, C i hi.2 j⟩

private lemma no_four (hn : 12 * r < n) (hm : 0 < m) {x y z u : Word n m}
    (h : Near r x y) (g : Near r x z) (l : Near r y z)
    (h' : Near r x u) (g' : Near r y u) (l' : Near r z u) : False := by
  obtain ⟨a, ha, A⟩ := tri_apart h g l
  obtain ⟨b, hb, B⟩ := apart h'
  obtain ⟨c, hc, C⟩ := apart g'
  obtain ⟨d, hd, D⟩ := apart l'
  have hlt : #(a ∪ b ∪ c ∪ d) < #(univ : Finset (Fin n)) := by
    simp only [card_univ, Fintype.card_fin]
    have := card_union_le a b
    have := card_union_le (a ∪ b) c
    have := card_union_le (a ∪ b ∪ c) d
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, not_or] at hi
  let j : Fin m := ⟨0, hm⟩
  exact (by decide : ∀ a b c d : Coord, (a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    a ≠ d → b ≠ d → c ≠ d → False) _ _ _ _ (A i hi.1.1.1 j)
      (B i hi.1.1.2 j) (C i hi.1.2 j) (D i hi.2 j)

private def mix (p : Pattern n m) (x y : Word n m) (i : Fin m) : Coord :=
  x (p i).1 i + y (p i).2 i

private def diff (f : Coord → ℝ) (x u y : Coord) :=
  f (x + y) - f (x + y + 1) + (f (u + y) - f (u + y + 2))

private lemma diff_step (f : Coord → ℝ) (x y : Coord) : diff f x (x + 1) y = 0 := by
  have h : x + 1 + y = x + y + 1 := by ac_rfl
  rw [diff, h, add_assoc (x + y) 1 2, show (1 : Coord) + 2 = 0 by rfl, add_zero]
  ring

private lemma diff_tri (f : Coord → ℝ) (x u y z v : Coord)
    (h : y ≠ z ∧ y ≠ v ∧ z ≠ v) :
    diff f x u y + diff f x u z + diff f x u v = 0 := by
  have hs : ∑ i, diff f x u i = 0 := by
    unfold diff
    have he (a b : Coord) : ∑ i, f (a + i + b) = ∑ i, f (a + i) := by
      simp_rw [add_assoc]
      exact Equiv.sum_comp (Equiv.addRight b) (fun i => f (a + i))
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, he, he]
    ring
  have hu : (univ : Finset Coord) = {y, z, v} := by
    symm
    apply eq_univ_of_card
    simp [h.1, h.2.1, h.2.2, Coord]
  rw [hu, sum_insert (by simp [h.1, h.2.1]), sum_insert (by simp [h.2.2]),
    sum_singleton, ← add_assoc] at hs
  exact hs

-- Six cross edges would give a total score difference of at least 6000r. Each
-- column cancels unless both sampled rows are exceptional, in which case it
-- contributes at most 24. Sparsity leaves at most 130r such columns.
private lemma no_join {p : Pattern n m} (hp : Sparse p r) (hr : 0 < r)
    {f : Labels m} (hf : Bounded f) {x u y z v : Word n m}
    (h : Step r x u) (h₁ : Near r y z) (h₂ : Near r y v) (h₃ : Near r z v)
    (hx : ∀ w, w = y ∨ w = z ∨ w = v → Good r f (mix p x w))
    (hu : ∀ w, w = y ∨ w = z ∨ w = v → Good r f (mix p u w)) : False := by
  obtain ⟨a, ha, A⟩ := h
  obtain ⟨b, hb, B⟩ := tri_apart h₁ h₂ h₃
  let d (w : Word n m) (i : Fin m) :=
    diff (f i) (x (p i).1 i) (u (p i).1 i) (w (p i).2 i)
  have lo (w) (hw : w = y ∨ w = z ∨ w = v) : 2000 * (r : ℝ) ≤ ∑ i, d w i := by
    have e := (hx w hw).1
    have g := (hu w hw).2
    simp only [score, mix, add_zero] at e g
    simp only [d, diff, sum_add_distrib, sum_sub_distrib]
    linarith
  have hi (i) : d y i + d z i + d v i ≤ if p i ∈ a ×ˢ b then (24 : ℝ) else 0 := by
    split
    · have H (w : Word n m) : d w i ≤ 8 := by
        have h (j) := abs_le.mp (hf i j)
        let X := x (p i).1 i
        let Y := w (p i).2 i
        let U := u (p i).1 i
        simp only [d, diff]
        linarith only [(h (X + Y)).2, (h (X + Y + 1)).1,
          (h (U + Y)).2, (h (U + Y + 2)).1]
      linarith only [H y, H z, H v]
    · rename_i h
      by_cases h' : (p i).1 ∈ a
      · exact (diff_tri _ _ _ _ _ _ (B _ (fun h'' => h (mem_product.mpr ⟨h', h''⟩)) i)).le
      · simp only [d, A _ h' i, diff_step, add_zero, le_refl]
  have H := sum_le_sum (s := univ) fun i _ => hi i
  simp only [sum_add_distrib] at H
  have hcard : (#(univ.filter fun i => p i ∈ a ×ˢ b) : ℝ) ≤ 130 * r := by
    exact_mod_cast hp a b (by omega) hb
  rw [← sum_filter, sum_const, nsmul_eq_mul] at H
  linarith only [H, hcard, lo y (by simp), lo z (by simp), lo v (by simp),
    show (0 : ℝ) < r by positivity]

private noncomputable def avg {X : Type} [Fintype X] (f : X → ℝ) :=
  ∑ x, (Fintype.card X : ℝ)⁻¹ * f x

private lemma tail (f : Word n m → ℝ)
    (h : ∀ i, ∀ x y : Word n m, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1)
    {t : ℝ} (ht : 0 < t) (s : Finset (Word n m)) (hs : ∀ x ∈ s, t ≤ f x - avg f) :
    (#s : ℝ) ≤ Real.exp (-2 * t ^ 2 / n) * Fintype.card (Word n m) := by
  classical
  let p := fun _ : Fin m → Coord => (Fintype.card (Fin m → Coord) : ℝ)⁻¹
  have hp : ∑ a, p a = 1 := by
    simp [p]
  have H := MathlibExt.Probability.McDiarmid.mcdiarmid_one_sided_finite_iid
    p (fun _ => by unfold p; positivity) hp f (fun _ => 1) (by simp) t ht
    (fun i x y hxy => h i x y hxy)
  have he (x : Word n m) : ∏ i, p (x i) = (Fintype.card (Word n m) : ℝ)⁻¹ := by
    simp only [p, prod_const, card_univ, Fintype.card_fin, Word, Fintype.card_fun,
      Nat.cast_pow, inv_pow]
  simp only [he, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, decide_eq_true_eq] at H
  rw [← div_le_iff₀ (by positivity), div_eq_mul_inv]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
    (by positivity)) H
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, hs x hx⟩

private def mismatch (x y : Word n m) := univ.filter fun i => x i ≠ y i

private lemma distance (s : Finset (Word n m)) (hs : s.Nonempty) :
    ∃ f : Word n m → ℝ, (∀ x ∈ s, f x = 0) ∧
      (∀ i, ∀ x y : Word n m, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1) ∧
      ∀ x, ∃ y ∈ s, f x = #(mismatch x y) := by
  choose g hg hmin using fun x : Word n m => exists_min_image s
    (fun y => #(mismatch x y)) hs
  let f (x : Word n m) := (#(mismatch x (g x)) : ℝ)
  have le (i : Fin n) (x y : Word n m) (h : ∀ j, j ≠ i → x j = y j) :
      f x ≤ f y + 1 := by
    have hsub : mismatch x (g y) ⊆ insert i (mismatch y (g y)) := by
      intro j hj
      by_cases hji : j = i
      · simp [hji]
      · exact mem_insert_of_mem (by simpa [mismatch, h j hji] using hj)
    have H := (hmin x (g y) (hg y)).trans ((card_le_card hsub).trans (card_insert_le _ _))
    unfold f
    exact_mod_cast H
  refine ⟨f, ?_, fun i x y h => abs_sub_le_iff.mpr ?_, fun x => ⟨g x, hg x, rfl⟩⟩
  · intro x hx
    have h := hmin x x hx
    simp [mismatch] at h
    simp [f, mismatch, h]
  · constructor <;> linarith [le i x y h, le i y x (fun j hj => (h j hj).symm)]

private def shift (a : Coord) (x : Word n m) : Word n m := fun i j => x i j + a

private lemma step_of_shifts {x y z : Word n m} {a b : Coord} (hab : a + 1 = b)
    (h : #(mismatch (shift a x) y) ≤ r) (g : #(mismatch (shift b x) z) ≤ r) :
    Step r y z := by
  refine ⟨_, (card_union_le _ _).trans ((Nat.add_le_add h g).trans (by omega)), ?_⟩
  intro i hi j
  simp only [mem_union, mismatch, mem_filter, mem_univ, true_and, not_or, not_not] at hi
  rw [← hi.1, ← hi.2]
  simp only [shift, add_assoc, hab]

-- The lower tail forces the mean distance to s below r / 2. The upper tail then
-- leaves a word whose three translates all lie within distance r of s.
private lemma triangle (hr : 0 < r) (s : Finset (Word n m))
    (hsmall : 3 * Real.exp (-2 * ((r : ℝ) / 2) ^ 2 / n) < 1)
    (hs : Real.exp (-2 * ((r : ℝ) / 2) ^ 2 / n) * Fintype.card (Word n m) < #s) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, Near r x y ∧ Near r x z ∧ Near r y z := by
  classical
  have hs' : s.Nonempty := card_pos.mp (by
    exact (Nat.cast_pos (α := ℝ)).mp (lt_trans (by positivity) hs))
  obtain ⟨f, hf, hd, hg⟩ := distance s hs'
  have ht : 0 < (r : ℝ) / 2 := by positivity
  have hm : avg f < (r : ℝ) / 2 := by
    by_contra! h
    refine hs.not_ge (tail (fun x => -f x) ?_ ht s ?_)
    · intro i x y hxy
      rw [neg_sub_neg]
      exact hd i y x (fun j hj => (hxy j hj).symm)
    · intro x hx
      simpa [avg, hf x hx] using h
  let bad (a : Coord) := univ.filter fun x => (r : ℝ) < f (shift a x)
  have hb (a : Coord) : (#(bad a) : ℝ) ≤
      Real.exp (-2 * ((r : ℝ) / 2) ^ 2 / n) * Fintype.card (Word n m) := by
    have hi : Function.Injective (shift (m := m) (n := n) a) := by
      intro x y h
      funext i j
      exact add_right_cancel (congrFun (congrFun h i) j : x i j + a = y i j + a)
    rw [← card_image_of_injective (bad a) hi]
    apply tail f hd ht
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    linarith [(mem_filter.mp hy).2]
  have hu : #(bad 0 ∪ bad 1 ∪ bad 2) < #(univ : Finset (Word n m)) := by
    rw [card_univ]
    have H := (card_union_le (bad 0 ∪ bad 1) (bad 2)).trans
      (Nat.add_le_add_right (card_union_le (bad 0) (bad 1)) _)
    refine lt_of_le_of_lt H ?_
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith only [hb 0, hb 1, hb 2, mul_lt_mul_of_pos_right hsmall
      (show (0 : ℝ) < Fintype.card (Word n m) by positivity)]
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hu
  simp only [mem_union, bad, mem_filter, mem_univ, true_and, not_or, not_lt] at hx
  have aux (a : Coord) (ha : f (shift a x) ≤ r) :
      ∃ y ∈ s, #(mismatch (shift a x) y) ≤ r := by
    obtain ⟨y, hy, e⟩ := hg (shift a x)
    exact ⟨y, hy, Nat.cast_le.mp (e ▸ ha : (#(mismatch (shift a x) y) : ℝ) ≤ r)⟩
  obtain ⟨u, hu, A⟩ := aux 0 hx.1.1
  obtain ⟨v, hv, B⟩ := aux 1 hx.1.2
  obtain ⟨w, hw, C⟩ := aux 2 hx.2
  exact ⟨u, hu, v, hv, w, hw, .inl (step_of_shifts rfl A B),
    .inr (step_of_shifts rfl C A), .inl (step_of_shifts rfl B C)⟩

variable {N : ℕ}

private abbrev Numbering (n m N : ℕ) := (Bool × Word n m) ≃ Fin N

private def part (e : Numbering n m N) (s : Finset (Fin N)) (b : Bool) :=
  univ.filter fun x => e (b, x) ∈ s

private lemma part_card (e : Numbering n m N) (s : Finset (Fin N)) :
    #(part e s true) + #(part e s false) = #s := by
  have H := Equiv.sum_comp e (fun i => if i ∈ s then (1 : ℕ) else 0)
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at H
  simpa only [part, sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter] using H

private def link (r : ℕ) (p : Pattern n m) (f : Labels m)
    (a b : Bool × Word n m) : Prop :=
  if a.1 = b.1 then Near r a.2 b.2
  else if a.1 then Good r f (mix p b.2 a.2) else Good r f (mix p a.2 b.2)

private lemma exists_graph (e : Numbering n m N) (p : Pattern n m) (f : Labels m)
    (hn : 12 * r < n) (hm : 0 < m) :
    ∃ G : SimpleGraph (Fin N),
      (∀ b x y, G.Adj (e (b, x)) (e (b, y)) ↔ Near r x y) ∧
      ∀ x y, G.Adj (e (false, x)) (e (true, y)) ↔ Good r f (mix p x y) := by
  have sym (a b : Bool × Word n m) : link r p f a b → link r p f b a := by
    obtain ⟨a, x⟩ := a
    obtain ⟨b, y⟩ := b
    cases a <;> cases b <;> simp [link, Near, or_comm]
  have irr (a : Bool × Word n m) : ¬link r p f a a := by
    simp only [link, ite_true]
    intro h
    exact no_four hn hm h h h h h h
  let G : SimpleGraph (Fin N) :=
    { Adj := fun i j => link r p f (e.symm i) (e.symm j)
      symm := ⟨fun _ _ => sym _ _⟩
      loopless := ⟨fun _ => irr _⟩ }
  exact ⟨G, by simp [G, link], by simp [G, link]⟩

private lemma select_words {s : Finset (Word n m)} {k : ℕ} (h : k ≤ #s) :
    ∃ x : Fin k → Word n m, (∀ i, x i ∈ s) ∧ Function.Injective x := by
  refine ⟨fun i => s.equivFin.symm (Fin.castLE h i), fun i => Subtype.property _, ?_⟩
  exact Subtype.val_injective.comp (s.equivFin.symm.injective.comp (Fin.castLE_injective h))

private lemma no_split {p : Pattern n m} (hp : Sparse p r) (hr : 0 < r)
    {f : Labels m} (hf : Bounded f) {s t : Finset (Word n m)}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Near r x y)
    (ht : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → Near r x y)
    (hc : ∀ x ∈ s, ∀ y ∈ t, Good r f (mix p x y))
    (hs' : 2 ≤ #s) (ht' : 3 ≤ #t) : False := by
  obtain ⟨x, hx, ix⟩ := select_words hs'
  obtain ⟨y, hy, iy⟩ := select_words ht'
  have edge (i j : Fin 3) (h : i ≠ j) := ht _ (hy i) _ (hy j) (iy.ne h)
  have cross (i : Fin 2) (w) (hw : w = y 0 ∨ w = y 1 ∨ w = y 2) :
      Good r f (mix p (x i) w) := by
    apply hc _ (hx i)
    rcases hw with rfl | rfl | rfl <;> apply hy
  rcases hs _ (hx 0) _ (hx 1) (ix.ne (by decide)) with h | h
  · exact no_join hp hr hf h (edge 0 1 (by decide)) (edge 0 2 (by decide))
      (edge 1 2 (by decide)) (cross 0) (cross 1)
  · exact no_join hp hr hf h (edge 0 1 (by decide)) (edge 0 2 (by decide))
      (edge 1 2 (by decide)) (cross 1) (cross 0)

private lemma five_free (e : Numbering n m N) {p : Pattern n m} (hp : Sparse p r)
    {f : Labels m} (hf : Bounded f) (hr : 0 < r) (hn : 12 * r < n) (hm : 0 < m)
    {G : SimpleGraph (Fin N)}
    (inside : ∀ b x y, G.Adj (e (b, x)) (e (b, y)) ↔ Near r x y)
    (across : ∀ x y, G.Adj (e (false, x)) (e (true, y)) ↔ Good r f (mix p x y)) :
    G.CliqueFree 5 := by
  intro s hs
  have h (b) : ∀ x ∈ part e s b, ∀ y ∈ part e s b, x ≠ y → Near r x y := by
    intro x hx y hy hxy
    apply (inside b x y).mp
    exact hs.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by simpa using hxy)
  have bound (b) : #(part e s b) ≤ 3 := by
    by_contra! hb
    obtain ⟨x, hx, ix⟩ := select_words (show 4 ≤ #(part e s b) from hb)
    have a (i j : Fin 4) (hij : i ≠ j) := h b _ (hx i) _ (hx j) (ix.ne hij)
    exact no_four hn hm (a 0 1 (by decide)) (a 0 2 (by decide)) (a 1 2 (by decide))
      (a 0 3 (by decide)) (a 1 3 (by decide)) (a 2 3 (by decide))
  have cross : ∀ x ∈ part e s false, ∀ y ∈ part e s true, Good r f (mix p x y) := by
    intro x hx y hy
    exact (across x y).mp (hs.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by simp))
  have total := (part_card e s).trans hs.2
  by_cases hb : 3 ≤ #(part e s true)
  · exact no_split hp hr hf (h false) (h true) cross (by have := bound true; omega) hb
  let q : Pattern n m := fun i => (p i).swap
  have hq : Sparse q r := by
    intro a b ha hb
    refine le_trans (card_le_card ?_) (hp b a hb ha)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, mem_product.mpr
      (mem_product.mp (mem_filter.mp hi).2).symm⟩
  have he (x y) : mix q y x = mix p x y := by
    funext i
    exact add_comm _ _
  apply no_split hq hr hf (h true) (h false) _ (by have := bound false; omega) (by omega)
  intro y hy x hx
  rw [he]
  exact cross x hx y hy

open scoped Classical in
private lemma count_edges (e : Numbering n m N) {p : Pattern n m} {f : Labels m}
    {G : SimpleGraph (Fin N)}
    (across : ∀ x y, G.Adj (e (false, x)) (e (true, y)) ↔ Good r f (mix p x y))
    (hd : (Fintype.card (Word n m × Word n m) : ℝ) ≤
      36 * #(univ.filter fun z : Word n m × Word n m => Good r f (mix p z.1 z.2))) :
    (1 / 144 : ℝ) * (N : ℝ) ^ 2 ≤ G.edgeFinset.card := by
  let t := univ.filter fun z : Word n m × Word n m => Good r f (mix p z.1 z.2)
  have h : #t ≤ #G.edgeFinset := by
    apply card_le_card_of_injOn (fun z => s(e (false, z.1), e (true, z.2)))
    · intro z hz
      exact mem_edgeFinset.mpr ((G.mem_edgeSet).mpr ((across _ _).mpr (mem_filter.mp hz).2))
    · intro x _ y _ he
      rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact Prod.ext (by simpa using h₁) (by simpa using h₂)
      · simp at h₁
  have hn : 2 * Fintype.card (Word n m) = N := by
    simpa using Fintype.card_congr e
  rw [Fintype.card_prod, Nat.cast_mul] at hd
  rw [← congrArg (Nat.cast : ℕ → ℝ) hn]
  push_cast
  change _ ≤ 36 * (#t : ℝ) at hd
  linarith only [hd, (Nat.cast_le (α := ℝ)).mpr h]

private lemma part_small (e : Numbering n m N) (hr : 0 < r)
    {G : SimpleGraph (Fin N)}
    (inside : ∀ b x y, G.Adj (e (b, x)) (e (b, y)) ↔ Near r x y)
    (hsmall : 3 * Real.exp (-2 * ((r : ℝ) / 2) ^ 2 / n) < 1)
    {s : Finset (Fin N)} (hs : G.CliqueFreeOn (s : Set (Fin N)) 3) (b : Bool) :
    (#(part e s b) : ℝ) ≤ Real.exp (-2 * ((r : ℝ) / 2) ^ 2 / n) * Fintype.card (Word n m) := by
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := triangle hr _ hsmall h
  have clique : G.IsNClique 3 {e (b, x), e (b, y), e (b, z)} :=
    is3Clique_triple_iff.mpr ⟨(inside b x y).mpr hxy, (inside b x z).mpr hxz,
      (inside b y z).mpr hyz⟩
  have sub : (↑({e (b, x), e (b, y), e (b, z)} : Finset (Fin N)) : Set (Fin N)) ⊆ s := by
    intro i hi
    simp only [mem_coe, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp hz).2
  exact hs sub clique

open scoped Classical in
private lemma counterexample {c : ℝ} (hr : 0 < r) (hn : 12 * r < n)
    (hm : 6 * (2000 * (r : ℝ)) ^ 2 ≤ m) {p : Pattern n m} (hp : Sparse p r)
    (hsmall : 3 * Real.exp (-2 * ((r : ℝ) / 2) ^ 2 / n) < 1)
    (hc : Real.exp (-2 * ((r : ℝ) / 2) ^ 2 / n) < c)
    (e : Numbering n m N) :
    ∃ G : SimpleGraph (Fin N), G.CliqueFree 5 ∧ (1 / 144 : ℝ) * N ^ 2 ≤ G.edgeFinset.card ∧
      ∀ s : Finset (Fin N), G.CliqueFreeOn (s : Set (Fin N)) 3 → (s.card : ℝ) < c * N := by
  obtain ⟨f, hf, hd⟩ := dense hr hm (fun z : Word n m × Word n m => mix p z.1 z.2)
  have hm' : 0 < m := (Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) hm)
  obtain ⟨G, inside, across⟩ := exists_graph e p f hn hm'
  refine ⟨G, five_free e hp hf hr hn hm' inside across, count_edges e across hd, ?_⟩
  intro s hs
  have hb := part_small e hr inside hsmall hs
  have he : 2 * Fintype.card (Word n m) = N := by
    simpa using Fintype.card_congr e
  rw [← congrArg (Nat.cast : ℕ → ℝ) he, ← part_card e s]
  push_cast
  linarith only [hb true, hb false, mul_lt_mul_of_pos_right hc
    (show (0 : ℝ) < Fintype.card (Word n m) by positivity)]

private lemma choose_pattern (k : ℕ) (hk : 24000000 < (k : ℝ))
    (hexp : Real.exp 36 < k) :
    ∃ p : Pattern (k ^ 10) (k ^ 13), Sparse p (k ^ 6) := by
  have hk' : 24000000 < k := by exact_mod_cast hk
  have hk0 : 0 < k := by omega
  have hpow : 12 < k ^ 4 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) k)
  apply sparse_aux k (by linarith) (by positivity)
  · rw [show k ^ 10 = k ^ 4 * k ^ 6 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  · push_cast
    exact le_of_eq (by ring)
  · have h : Real.exp 36 < (k : ℝ) ^ 10 :=
      hexp.trans_le (by exact_mod_cast Nat.le_self_pow (by decide : 10 ≠ 0) k)
    have ht := pow_lt_pow_left₀ h (Real.exp_pos _).le
      (show k ^ 6 ≠ 0 by positivity)
    rw [← Real.exp_nat_mul, mul_comm _ (36 : ℝ)] at ht
    push_cast
    push_cast at ht
    refine (mul_lt_mul_of_pos_left ht (by positivity)).trans_eq ?_
    rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring

-- With n = k^10, m = k^13 and r = k^6 the concentration bound is exp(-k² / 2).
-- Also m / r² = k grows, while mkr = n² keeps the rectangle estimate applicable.
private lemma parameters (c : ℝ) (hc : 0 < c) (L : ℕ) :
    ∃ n m r : ℕ, ∃ p : Pattern n m, L ≤ n ∧ 0 < r ∧ 12 * r < n ∧
      6 * (2000 * (r : ℝ)) ^ 2 ≤ m ∧ Sparse p r ∧
      3 * Real.exp (-2 * ((r : ℝ) / 2) ^ 2 / n) < 1 ∧
      Real.exp (-2 * ((r : ℝ) / 2) ^ 2 / n) < c := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max ((L : ℝ) + 24000000) (max (Real.exp 36) c⁻¹))
  obtain ⟨hL, he, hc'⟩ := (max_lt_iff.mp hk).imp_right max_lt_iff.mp
  have hk' : 24000000 < (k : ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) L)]
  obtain ⟨p, hp⟩ := choose_pattern k hk' he
  have hk0 : 0 < k := by exact_mod_cast (show 0 < (k : ℝ) by linarith)
  have hkL : L ≤ k := by exact_mod_cast (show (L : ℝ) ≤ k by linarith)
  have hpow : 12 < k ^ 4 :=
    lt_of_lt_of_le (by exact_mod_cast (show 12 < (k : ℝ) by linarith))
      (Nat.le_self_pow (by decide) k)
  have hbig : (k : ℝ) < Real.exp ((k : ℝ) ^ 2 / 2) := by
    nlinarith [Real.add_one_le_exp ((k : ℝ) ^ 2 / 2), sq_nonneg ((k : ℝ) - 1)]
  refine ⟨k ^ 10, k ^ 13, k ^ 6, p, hkL.trans (Nat.le_self_pow (by decide) _),
    by positivity, ?_, ?_, hp, ?_⟩
  · rw [show k ^ 10 = k ^ 4 * k ^ 6 by ring]
    exact Nat.mul_lt_mul_of_pos_right hpow (by positivity)
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right hk'.le
      (show 0 ≤ (k : ℝ) ^ 12 by positivity)]
  · push_cast
    rw [show -2 * ((k : ℝ) ^ 6 / 2) ^ 2 / (k : ℝ) ^ 10 = -((k : ℝ) ^ 2 / 2) by
      field_simp, Real.exp_neg]
    constructor
    · rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    · rw [inv_lt_comm₀ (by positivity) hc]
      exact hc'.trans hbig

/--
**EP-533 is false: dense $K_5$-free graphs without linear triangle-free sets.** There is a real
$\delta > 0$ such that for every real $c > 0$ there are infinitely many $n$ for which some
$K_5$-free simple graph on $n$ vertices has at least $\delta n^2$ edges and yet has no
triangle-free set of at least $c n$ vertices (a set of vertices no three of which are pairwise
adjacent). In other words, the EP-533 conjecture fails.

Balogh and Lenz (2011) first gave $K_5$-free graphs of positive density with no linear
triangle-free set; Liu, Reiher, Sharifzadeh and Staden (Theorem 1.1 with $p = 3$, $\ell = 1$)
give $K_5$-free graphs on $2n$ vertices with $(1/3 - o(1))n^2$ edges whose largest
triangle-free set has $o(n)$ vertices, refuting $\delta = 1/24$.

Source: Hong Liu, Christian Reiher, Maryam Sharifzadeh and
Katherine Staden, Geometric constructions for Ramsey–Turán theory, J. Eur. Math. Soc. 28 (2026),
arXiv:2103.10423, https://arxiv.org/abs/2103.10423. Moved from
`OpenConjectures/Combinatorics/K5FreeTriangleFreeSubset`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨c, hc, he⟩ := h (1 / 144) (by norm_num)
  obtain ⟨L, hL⟩ := eventually_atTop.mp he
  obtain ⟨n, m, r, p, hLn, hr, hn, hm, hp, hs, hlt⟩ := parameters c hc L
  have hm' : 0 < m := (Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) hm)
  have hN : L ≤ Fintype.card (Bool × Word n m) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Word, Coord, Fintype.card_fun,
      Fintype.card_fin]
    have hbase : 1 < 3 ^ m := lt_of_lt_of_le (by decide) (Nat.le_self_pow hm'.ne' 3)
    have hsize : n < (3 ^ m) ^ n := Nat.lt_pow_self hbase
    omega
  obtain ⟨G, hG, hd, hsmall⟩ := counterexample hr hn hm hp hs hlt
    (Fintype.equivFin (Bool × Word n m))
  obtain ⟨s, hcard, hfree⟩ := hL _ hN G hG hd
  exact (hsmall s hfree).not_ge hcard

end MathlibExt.Combinatorics.K5FreeTriangleFreeSubsetWanted
