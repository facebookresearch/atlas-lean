/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Basic.Real.Basic
import MathlibExt.Probability.FiniteProbability

/-!
# Keeping the first answer that comes twice

A model answers the same question again and again, independently, and one keeps the first answer
that comes twice. How many draws does this take, and how often is the kept answer the most likely
one? The answers form a finite set of $n$ answers, they are drawn from a law $p$, and $e_k$ denotes
the elementary symmetric sums of the probabilities.

* `IsFirstRepeat`: the draw that is the first one equal to an earlier draw.
* `keptLaw`: the law $P$ of the first answer drawn twice, as a sum over the sequences of $n + 1$
  draws.
* `meanDraws`: the mean number of draws until an answer comes twice.
* `keptLaw_eq`: every sequence of $n + 1$ draws has exactly one first repeat,
  $P_i = p_i^2 \sum_k (k + 1)!\, e_k(p \text{ without } i)$, and $\sum_i P_i = 1$.
* `meanDraws_eq`: the mean number of draws is $\sum_k k!\, e_k(p)$, between $2$ and $n + 1$, and at
  most $2/p_i$ for every answer $i$ of positive probability.
* `keptLaw_favours_likely`:
  $P_i p_j - P_j p_i = p_i p_j (p_i - p_j) \sum_k (k + 1)!\, e_k(p \text{ without } i, j)$ for
  $i \ne j$; an answer of largest probability is kept with probability at least its own, and more
  when a less likely answer has positive probability.

**Reading.** Keeping the first answer that comes twice raises the probability of an answer of
largest probability, unless all the answers of positive probability are equally likely, at a cost of
at most $2/\max p$ draws on average. The rule amplifies the most likely answer, right or wrong.
Nothing is claimed on dependent draws, on answers that mean the same but are written differently, or
on the optimality of the rule.

## Implementation notes

The draws are tuples in `Fin (n + 1) → Y` with the product weight; the first $t$ draws have the
weight of $t$ independent draws because the later ones add up to $1$. Grouping the tuples of
distinct draws by their set of values gives $k!\, e_k$, written with Mathlib's `Multiset.esymm`, and
`FiniteProbability.sum_pi_prod_eq_one` gives the total weight $1$. The mean number of draws is the
sum over $m$ of the probability that the first $m$ draws are distinct.

## References

* X. Wang, J. Wei, D. Schuurmans, Q. Le, E. Chi, S. Narang, A. Chowdhery and D. Zhou,
  *Self-Consistency Improves Chain of Thought Reasoning in Language Models*, ICLR 2023 (not read;
  unverified), for the majority vote over sampled answers.
-/

@[expose] public section

namespace MathlibExt.Probability.FirstRepeatedDraw

open Finset

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **First repeat of a sequence of draws.** For a sequence $x_0, \dots, x_{L-1}$ of elements of a
set, the draw $x_t$ is the first repeat when the draws $x_0, \dots, x_{t-1}$ are pairwise distinct
and $x_t$ is equal to one of them. A sequence of $n + 1$ elements of a set of $n$ elements has
exactly one first repeat.

Source: introduced here. -/
def IsFirstRepeat {L : ℕ} (x : Fin L → Y) (t : Fin L) : Prop :=
  (∀ s s' : Fin L, s < t → s' < t → x s = x s' → s = s') ∧ ∃ s < t, x s = x t

/-- **It can be decided whether a draw is the first repeat.** For finitely many draws $x_1, \dots,
x_L$ in a type $Y$ with decidable equality and a draw $t$, the statement that the draws before $t$
are distinct and that one of them equals $x_t$ is a finite combination of comparisons, hence
decidable.

Source: introduced here. -/
instance decidableIsFirstRepeat {L : ℕ} (x : Fin L → Y) (t : Fin L) :
    Decidable (IsFirstRepeat x t) := by
  unfold IsFirstRepeat
  infer_instance

/-- **Law of the first answer drawn twice.** Let $Y$ be a finite set of $n$ answers and $p$ a real
function on $Y$. For an answer $i$ let

$$P_i = \sum_{x \in Y^{n+1}} \Bigl(\prod_{j=0}^{n} p(x_j)\Bigr)\, 1[r(x) = i],$$

the sum over the sequences $x$ of $n + 1$ elements of $Y$, where $r(x)$ is the value of the first
repeat of $x$. When $p$ is a probability law, that is $p \ge 0$ and $\sum_y p(y) = 1$, draw answers
independently from $p$ until one of them appears for the second time, and keep it. This happens by
the $(n + 1)$-th draw, and $P_i$ is the probability that the kept answer is $i$.

Source: introduced here. -/
noncomputable def keptLaw (p : Y → ℝ) (i : Y) : ℝ :=
  ∑ x : Fin (Fintype.card Y + 1) → Y, (∏ j, p (x j)) *
    if ∃ t, IsFirstRepeat x t ∧ x t = i then 1 else 0

/-- **Mean number of draws until an answer comes twice.** Let $Y$ be a finite set of $n$ answers
and $p$ a real function on $Y$. Let

$$M = \sum_{x \in Y^{n+1}} \Bigl(\prod_{j=0}^{n} p(x_j)\Bigr) (t(x) + 1),$$

with $t(x)$ the position, counted from $0$, of the first repeat of the sequence $x$ of $n + 1$
elements of $Y$. When $p$ is a probability law, that is $p \ge 0$ and $\sum_y p(y) = 1$, $M$ is the
mean number of independent draws from $p$ until an answer appears for the second time.

Source: introduced here. -/
noncomputable def meanDraws (p : Y → ℝ) : ℝ :=
  ∑ x : Fin (Fintype.card Y + 1) → Y, (∏ j, p (x j)) *
    ∑ t, if IsFirstRepeat x t then ((t : ℕ) + 1 : ℝ) else 0

/-! ### Elementary symmetric sums -/

-- The elementary symmetric sum of degree `k` of the weights `p` over the set `s`.
private noncomputable def esum (p : Y → ℝ) (s : Finset Y) (k : ℕ) : ℝ :=
  ∑ T ∈ s.powersetCard k, ∏ j ∈ T, p j

omit [Fintype Y] [DecidableEq Y] in
-- The elementary symmetric sums of a multiset of weights are those of the set.
private theorem esymm_eq_esum (p : Y → ℝ) (s : Finset Y) (k : ℕ) :
    (s.val.map p).esymm k = esum p s k :=
  Finset.esymm_map_val p s k

omit [Fintype Y] [DecidableEq Y] in
-- The sum of degree `0` is `1`.
private theorem esum_zero (p : Y → ℝ) (s : Finset Y) : esum p s 0 = 1 := by
  simp [esum]

omit [Fintype Y] [DecidableEq Y] in
-- Sums of degree above the size of the set vanish.
private theorem esum_of_card_lt (p : Y → ℝ) {s : Finset Y} {k : ℕ} (h : s.card < k) :
    esum p s k = 0 := by
  simp [esum, powersetCard_eq_empty.mpr h]

omit [Fintype Y] [DecidableEq Y] in
-- The sums are nonnegative for nonnegative weights.
private theorem esum_nonneg {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (s : Finset Y) (k : ℕ) :
    0 ≤ esum p s k :=
  sum_nonneg fun _ _ => prod_nonneg fun j _ => hp j

omit [Fintype Y] in
-- Adding a point `a` to the set: the subsets that contain `a` and those that do not.
private theorem esum_insert (p : Y → ℝ) {a : Y} {s : Finset Y} (ha : a ∉ s) (k : ℕ) :
    esum p (insert a s) (k + 1) = esum p s (k + 1) + p a * esum p s k := by
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
    rw [disjoint_left]
    intro T hT hT'
    obtain ⟨T', -, rfl⟩ := mem_image.mp hT'
    exact ha ((mem_powersetCard.mp hT).1 (mem_insert_self a T'))
  have hinj : Set.InjOn (insert a) (s.powersetCard k : Set (Finset Y)) := by
    intro T hT T' hT' h
    have h1 : a ∉ T := fun h' => ha ((mem_powersetCard.mp hT).1 h')
    have h2 : a ∉ T' := fun h' => ha ((mem_powersetCard.mp hT').1 h')
    rw [← erase_insert h1, ← erase_insert h2]
    exact congrArg (fun U => U.erase a) h
  rw [esum, powersetCard_succ_insert ha, sum_union hdisj, sum_image hinj, esum, esum, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  rw [prod_insert fun h' => ha ((mem_powersetCard.mp hT).1 h')]

omit [Fintype Y] in
-- Weighted sums of the elementary symmetric sums after adding a point `a`.
private theorem sum_esum_insert (p : Y → ℝ) {a : Y} {s : Finset Y} (ha : a ∉ s) (c : ℕ → ℝ)
    (N : ℕ) : ∑ k ∈ range (N + 1), c k * esum p (insert a s) k =
      ∑ k ∈ range (N + 1), c k * esum p s k + p a * ∑ k ∈ range N, c (k + 1) * esum p s k := by
  rw [sum_range_succ', sum_range_succ' (fun k => c k * esum p s k), esum_zero, esum_zero]
  simp only [esum_insert p ha, mul_add, sum_add_distrib, mul_sum]
  rw [add_right_comm]
  congr 1
  refine sum_congr rfl fun k _ => by ring

-- The subsets of size `k + 1` that contain `i`.
private theorem sum_powersetCard_mem (p : Y → ℝ) (i : Y) (k : ℕ) :
    ∑ T ∈ univ.powersetCard (k + 1), (∏ j ∈ T, p j) * (if i ∈ T then 1 else 0) =
      p i * esum p (univ.erase i) k := by
  have hu : (univ : Finset Y) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  have hi : i ∉ univ.erase i := notMem_erase i univ
  have hdisj : Disjoint ((univ.erase i).powersetCard (k + 1))
      (((univ.erase i).powersetCard k).image (insert i)) := by
    rw [disjoint_left]
    intro T hT hT'
    obtain ⟨T', -, rfl⟩ := mem_image.mp hT'
    exact hi ((mem_powersetCard.mp hT).1 (mem_insert_self i T'))
  have hinj : Set.InjOn (insert i) ((univ.erase i).powersetCard k : Set (Finset Y)) := by
    intro T hT T' hT' h
    have h1 : i ∉ T := fun h' => hi ((mem_powersetCard.mp hT).1 h')
    have h2 : i ∉ T' := fun h' => hi ((mem_powersetCard.mp hT').1 h')
    rw [← erase_insert h1, ← erase_insert h2]
    exact congrArg (fun U => U.erase i) h
  rw [hu, powersetCard_succ_insert hi, sum_union hdisj, sum_image hinj, ← hu, esum, mul_sum]
  have h0 : ∑ T ∈ (univ.erase i).powersetCard (k + 1), (∏ j ∈ T, p j) *
      (if i ∈ T then (1 : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun T hT => ?_
    have hiT : i ∉ T := fun h' => hi ((mem_powersetCard.mp hT).1 h')
    simp [hiT]
  rw [h0, zero_add]
  refine sum_congr rfl fun T hT => ?_
  simp only [mem_insert_self, ↓reduceIte, mul_one]
  rw [prod_insert fun h' => hi ((mem_powersetCard.mp hT).1 h')]

/-! ### Injective tuples -/

-- Grouping injective tuples by their image: each set of size `m` is the image of `m!` of them.
private theorem sum_injective_eq (v : Y → ℝ) (f : Finset Y → ℝ) (m : ℕ) :
    ∑ w : Fin m → Y, (if Function.Injective w then (∏ j, v (w j)) * f (univ.image w) else 0) =
      (m.factorial : ℝ) * ∑ T ∈ univ.powersetCard m, (∏ j ∈ T, v j) * f T := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := univ.powersetCard m)
    (g := fun w => univ.image w) (fun w hw => mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_image_of_injective _ (mem_filter.mp hw).2, card_univ, Fintype.card_fin]⟩), mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hcard : T.card = m := (mem_powersetCard.mp hT).2
  have hval : ∀ w ∈ (univ.filter fun w : Fin m → Y => Function.Injective w).filter
      (fun w => univ.image w = T), (∏ j, v (w j)) * f (univ.image w) = (∏ j ∈ T, v j) * f T := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
    rw [← hw2, prod_image (mem_filter.mp hw1).2.injOn]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  congr 1
  -- the tuples of the fiber are the orderings of `T`
  let e : Fin m ≃ T := (T.equivFinOfCardEq hcard).symm
  have hc : ((univ.filter fun w : Fin m → Y => Function.Injective w).filter
      (fun w => univ.image w = T)).card = (univ : Finset (Equiv.Perm (Fin m))).card := by
    symm
    refine card_bij (fun σ _ => fun j => (e (σ j) : Y)) (fun σ _ => ?_) (fun σ _ σ' _ h => ?_)
      (fun w hw => ?_)
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun a b h => σ.injective
        (e.injective (Subtype.val_injective h))⟩, ?_⟩
      ext y
      simp only [mem_image, mem_univ, true_and]
      refine ⟨fun ⟨j, hj⟩ => hj ▸ (e (σ j)).prop, fun hy => ⟨σ.symm (e.symm ⟨y, hy⟩), ?_⟩⟩
      simp
    · ext j
      have := congrFun h j
      exact congrArg _ (e.injective (Subtype.val_injective this))
    · obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
      have hinj : Function.Injective w := (mem_filter.mp hw1).2
      have hmem : ∀ j, w j ∈ T := fun j => hw2 ▸ mem_image_of_mem w (mem_univ j)
      let g : Fin m → Fin m := fun j => e.symm ⟨w j, hmem j⟩
      have hg : Function.Bijective g := (Finite.injective_iff_bijective).mp fun a b h =>
        hinj (congrArg Subtype.val (e.symm.injective h))
      refine ⟨Equiv.ofBijective g hg, mem_univ _, ?_⟩
      funext j
      simp [g]
  rw [hc, card_univ, Fintype.card_perm, Fintype.card_fin]

/-! ### Draws -/

omit [Fintype Y] [DecidableEq Y] in
-- A sum over `n + 1` draws splits into the draw at `i` and the `n` others.
private theorem sum_insertNth [Fintype Y] (n : ℕ) (i : Fin (n + 1)) (F : (Fin (n + 1) → Y) → ℝ) :
    ∑ x : Fin (n + 1) → Y, F x = ∑ y, ∑ x : Fin n → Y, F (Fin.insertNth i y x) := by
  rw [← (Fin.insertNthEquiv (fun _ => Y) i).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype Y] [DecidableEq Y] in
-- The product of the weights of the draws, after inserting a draw at `i`.
private theorem prod_insertNth (p : Y → ℝ) {n : ℕ} (i : Fin (n + 1)) (y : Y) (x : Fin n → Y) :
    ∏ j, p ((Fin.insertNth i y x : Fin (n + 1) → Y) j) = p y * ∏ j, p (x j) := by
  rw [Fin.prod_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

omit [DecidableEq Y] in
-- The weight of the first `m` draws: the later draws add up to `1`.
private theorem sum_prefix {p : Y → ℝ} (hp1 : ∑ y, p y = 1) {m : ℕ} (g : (Fin m → Y) → ℝ) :
    ∀ (L : ℕ) (h : m ≤ L), ∑ x : Fin L → Y, (∏ j, p (x j)) * g (fun j => x (Fin.castLE h j)) =
      ∑ w : Fin m → Y, (∏ j, p (w j)) * g w := by
  intro L h
  induction L, h using Nat.le_induction with
  | base => rfl
  | succ L hL ih =>
    rw [sum_insertNth L (Fin.last L)]
    have hc : ∀ (y : Y) (x : Fin L → Y), (fun j : Fin m =>
        (Fin.insertNth (Fin.last L) y x : Fin (L + 1) → Y) (Fin.castLE (hL.trans L.le_succ) j)) =
        fun j => x (Fin.castLE hL j) := fun y x => by
      funext j
      have : Fin.castLE (hL.trans L.le_succ) j = (Fin.last L).succAbove (Fin.castLE hL j) := by
        ext
        simp [Fin.succAbove_last]
      rw [this, Fin.insertNth_apply_succAbove]
    simp only [prod_insertNth, hc]
    have e : ∀ y : Y, ∑ x : Fin L → Y, p y * (∏ j, p (x j)) * g (fun j => x (Fin.castLE hL j)) =
        p y * ∑ w : Fin m → Y, (∏ j, p (w j)) * g w := fun y => by
      rw [← ih, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [sum_congr rfl fun y _ => e y, ← sum_mul, hp1, one_mul]

omit [DecidableEq Y] in
-- The weight of the first `t` draws and of draw `t`.
private theorem sum_prefix_draw {p : Y → ℝ} (hp1 : ∑ y, p y = 1) {L : ℕ} (t : Fin L)
    (G : (Fin t → Y) → Y → ℝ) :
    ∑ x : Fin L → Y, (∏ j, p (x j)) * G (fun j => x (Fin.castLE t.isLt.le j)) (x t) =
      ∑ y, ∑ u : Fin t → Y, p y * (∏ j, p (u j)) * G u y := by
  have h := sum_prefix hp1 (m := t + 1) (fun w => G (fun j => w (Fin.castSucc j)) (w (Fin.last t)))
    L t.isLt
  have hl : ∀ x : Fin L → Y, x (Fin.castLE t.isLt (Fin.last t)) = x t := fun x => by
    congr 1
  have hs : ∀ (x : Fin L → Y) (j : Fin t), x (Fin.castLE t.isLt (Fin.castSucc j)) =
      x (Fin.castLE t.isLt.le j) := fun x j => by
    congr 1
  simp only [hl, hs] at h
  rw [h, sum_insertNth t (Fin.last t)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
  rw [prod_insertNth, Fin.insertNth_last', Fin.snoc_last]
  congr 2
  funext j
  simp [Fin.snoc_castSucc]

/-! ### The first repeat -/

omit [Fintype Y] [DecidableEq Y] in
-- A sequence has at most one first repeat.
private theorem isFirstRepeat_unique {L : ℕ} {x : Fin L → Y} {t t' : Fin L}
    (h : IsFirstRepeat x t) (h' : IsFirstRepeat x t') : t = t' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨s, hs, hst⟩ := h.2
    exact (ne_of_lt hs) (h'.1 s t (hs.trans hlt) hlt hst)
  · obtain ⟨s, hs, hst⟩ := h'.2
    exact (ne_of_lt hs) (h.1 s t' (hs.trans hlt) hlt hst)

omit [DecidableEq Y] in
-- A sequence of more draws than answers has a first repeat.
private theorem exists_isFirstRepeat {L : ℕ} (hL : Fintype.card Y < L) (x : Fin L → Y) :
    ∃ t, IsFirstRepeat x t := by
  classical
  have hrep : (univ.filter fun t : Fin L => ∃ s < t, x s = x t).Nonempty := by
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt x (by simpa using hL)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨b, mem_filter.mpr ⟨mem_univ _, a, h, he⟩⟩
    · exact ⟨a, mem_filter.mpr ⟨mem_univ _, b, h, he.symm⟩⟩
  refine ⟨_, fun s s' hs hs' he => ?_, (mem_filter.mp (min'_mem _ hrep)).2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd (min'_le _ s' (mem_filter.mpr ⟨mem_univ _, s, h, he⟩)) (not_le.mpr hs')
  · exact absurd (min'_le _ s (mem_filter.mpr ⟨mem_univ _, s', h, he.symm⟩)) (not_le.mpr hs)

omit [Fintype Y] [DecidableEq Y] in
-- Draw `t` is the first repeat when the first `t` draws are distinct and draw `t` is one of them.
private theorem isFirstRepeat_iff [DecidableEq Y] {L : ℕ} (x : Fin L → Y) (t : Fin L) :
    IsFirstRepeat x t ↔ Function.Injective (fun j : Fin t => x (Fin.castLE t.isLt.le j)) ∧
      x t ∈ univ.image (fun j : Fin t => x (Fin.castLE t.isLt.le j)) := by
  constructor
  · rintro ⟨h1, s, hs, hst⟩
    refine ⟨fun a b hab => ?_, mem_image.mpr ⟨⟨s, hs⟩, mem_univ _, hst⟩⟩
    have := h1 _ _ (show Fin.castLE t.isLt.le a < t from a.isLt)
      (show Fin.castLE t.isLt.le b < t from b.isLt) hab
    exact Fin.castLE_injective _ this
  · rintro ⟨h1, h2⟩
    obtain ⟨j, -, hj⟩ := mem_image.mp h2
    refine ⟨fun s s' hs hs' he => ?_, ⟨Fin.castLE t.isLt.le j, j.isLt, hj⟩⟩
    have := @h1 ⟨s, hs⟩ ⟨s', hs'⟩ he
    exact Fin.ext (Fin.mk.inj this)

omit [Fintype Y] [DecidableEq Y] in
-- The first `m` draws are distinct exactly when `m` is at most the first repeat.
private theorem injective_prefix_iff {L : ℕ} {x : Fin L → Y} {t : Fin L} (h : IsFirstRepeat x t)
    (m : Fin L) : Function.Injective (fun j : Fin m => x (Fin.castLE m.isLt.le j)) ↔ m ≤ t := by
  constructor
  · intro hinj
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨s, hs, hst⟩ := h.2
    have := @hinj ⟨s, hs.trans hlt⟩ ⟨t, hlt⟩ hst
    exact (ne_of_lt hs) (Fin.ext (Fin.mk.inj this))
  · intro hle a b hab
    have := h.1 _ _ (show Fin.castLE m.isLt.le a < t from lt_of_lt_of_le a.isLt hle)
      (show Fin.castLE m.isLt.le b < t from lt_of_lt_of_le b.isLt hle) hab
    exact Fin.castLE_injective _ this

omit [DecidableEq Y] in
-- Every sequence of `n + 1` draws, `n` the number of answers, has exactly one first repeat.
private theorem existsUnique_isFirstRepeat (x : Fin (Fintype.card Y + 1) → Y) :
    ∃! t, IsFirstRepeat x t := by
  obtain ⟨t, ht⟩ := exists_isFirstRepeat (Nat.lt_succ_self _) x
  exact ⟨t, ht, fun t' ht' => isFirstRepeat_unique ht' ht⟩

-- The indicator of the kept answer, as a sum over the positions of the draws.
private theorem ite_exists_eq_sum (x : Fin (Fintype.card Y + 1) → Y) (i : Y) :
    (if ∃ t, IsFirstRepeat x t ∧ x t = i then (1 : ℝ) else 0) =
      ∑ t, if IsFirstRepeat x t ∧ x t = i then 1 else 0 := by
  obtain ⟨t, ht, -⟩ := existsUnique_isFirstRepeat x
  have hiff : (∃ t', IsFirstRepeat x t' ∧ x t' = i) ↔ (IsFirstRepeat x t ∧ x t = i) :=
    ⟨fun ⟨t', h1, h2⟩ => by rw [isFirstRepeat_unique h1 ht] at h2; exact ⟨ht, h2⟩,
      fun h => ⟨t, h⟩⟩
  rw [sum_eq_single t (fun t' _ hne => ite_eq_right_iff.mpr fun h =>
    absurd (isFirstRepeat_unique h.1 ht) hne) (by simp)]
  simp only [hiff]

-- The number of draws, as the number of prefixes of distinct draws.
private theorem sum_ite_isFirstRepeat (x : Fin (Fintype.card Y + 1) → Y) :
    (∑ t, if IsFirstRepeat x t then ((t : ℕ) + 1 : ℝ) else 0) =
      ∑ m : Fin (Fintype.card Y + 1),
        if Function.Injective (fun j : Fin m => x (Fin.castLE m.isLt.le j)) then 1 else 0 := by
  obtain ⟨t, ht, -⟩ := existsUnique_isFirstRepeat x
  rw [sum_eq_single t (fun t' _ hne => ite_eq_right_iff.mpr fun h =>
    absurd (isFirstRepeat_unique h ht) hne) (by simp)]
  simp only [ht, ↓reduceIte, injective_prefix_iff ht]
  rw [sum_boole, filter_ge_eq_Iic, Fin.card_Iic]
  push_cast
  ring

omit [DecidableEq Y] in
-- For nonnegative weights, `k! e_k` is at most the `k`-th power of the total weight.
private theorem factorial_mul_esum_le {v : Y → ℝ} (hv : ∀ y, 0 ≤ v y) (k : ℕ) :
    (k.factorial : ℝ) * esum v univ k ≤ (∑ y, v y) ^ k := by
  classical
  have h := sum_injective_eq v (fun _ => 1) k
  simp only [mul_one] at h
  rw [esum, ← h]
  calc ∑ w : Fin k → Y, (if Function.Injective w then ∏ j, v (w j) else 0) ≤
      ∑ w : Fin k → Y, ∏ j, v (w j) := sum_le_sum fun w _ => by
        split_ifs
        · exact le_rfl
        · exact prod_nonneg fun j _ => hv _
    _ = (∑ y, v y) ^ k := by
        rw [← Fintype.prod_sum (fun (_ : Fin k) y => v y), prod_const, card_univ, Fintype.card_fin]

-- For nonnegative weights of total `1`, `k! e_k` over the answers other than `i` is at most
-- `(1 - p i) ^ k`.
private theorem factorial_mul_esum_erase_le {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) (i : Y) (k : ℕ) :
    (k.factorial : ℝ) * esum p (univ.erase i) k ≤ (1 - p i) ^ k := by
  set v : Y → ℝ := fun y => if y = i then 0 else p y with hv
  have hvn : ∀ y, 0 ≤ v y := fun y => by simp only [hv]; split_ifs <;> simp [hp y]
  have hsum : ∑ y, v y = 1 - p i := by
    rw [← hp1, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
    simp only [hv, ↓reduceIte, zero_add]
    rw [add_sub_cancel_left]
    exact sum_congr rfl fun y hy => by simp [ne_of_mem_erase hy]
  have hR : esum v (univ.erase i) k = esum p (univ.erase i) k :=
    sum_congr rfl fun T hT => prod_congr rfl fun y hy => by
      simp [hv, ne_of_mem_erase ((mem_powersetCard.mp hT).1 hy)]
  have hE : esum v univ k = esum p (univ.erase i) k := by
    rcases k with _ | k
    · rw [esum_zero, esum_zero]
    · rw [← insert_erase (mem_univ i), esum_insert v (notMem_erase i univ), insert_erase
        (mem_univ i)]
      simp only [hv, ↓reduceIte, zero_mul, add_zero]
      exact hR
  rw [← hE, ← hsum]
  exact factorial_mul_esum_le hvn k

omit [Fintype Y] [DecidableEq Y] in
-- `(1 - q)² ∑_{k < K} (k + 1) q^k ≤ 1` for `0 ≤ q ≤ 1`.
private theorem sq_mul_sum_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (K : ℕ) :
    (1 - q) ^ 2 * ∑ k ∈ range K, ((k : ℝ) + 1) * q ^ k ≤ 1 := by
  have h : ∀ K : ℕ, (1 - q) ^ 2 * ∑ k ∈ range K, ((k : ℝ) + 1) * q ^ k =
      1 - (K + 1) * q ^ K + K * q ^ (K + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  rw [h]
  have : 0 ≤ q ^ K * ((K + 1) - K * q) :=
    mul_nonneg (pow_nonneg hq0 K) (by nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  have e : q ^ K * ((K + 1) - K * q) = (K + 1) * q ^ K - K * q ^ (K + 1) := by ring
  linarith

/-- **For draws from a probability law $p$ on a finite set of $n$ answers, every sequence of
$n + 1$ draws has exactly one first repeat, and the answer drawn twice first is $i$ with
probability $P_i = p_i^2 \sum_{k \ge 0} (k + 1)!\, e_k(p \text{ without } i)$; these probabilities
sum to $1$.** Let $Y$ be a finite set of $n$ answers and $p$ a real function on $Y$. Let
$P_i = \sum_x \prod_j p(x_j)\, 1[r(x) = i]$, the sum over the sequences $x$ of $n + 1$ elements of
$Y$, with $r(x)$ the value of the first repeat of $x$. When $p \ge 0$ and $\sum_y p(y) = 1$, $P_i$
is the probability that $i$ is the first answer drawn twice in independent draws from $p$. Write
$e_k(v)$ for the elementary symmetric sum of degree $k$ of a family of weights $v$, the sum over
the sets of $k$ indices of the products of their weights, with $e_0 = 1$. Then:

1. every sequence of $n + 1$ elements of $Y$ has exactly one first repeat;
2. if $\sum_y p(y) = 1$, then $P_i = p_i^2 \sum_{k=0}^{n} (k + 1)!\, e_k((p_y)_{y \ne i})$ for every
   answer $i$;
3. if $\sum_y p(y) = 1$, then $\sum_i P_i = 1$;
4. if $p \ge 0$, then $P_i \ge 0$ for every $i$.

Source: derived here. Keeping the answer on which several sampled answers of a language model agree,
by a majority vote, is the self-consistency of X. Wang, J. Wei, D. Schuurmans, Q. Le, E. Chi, S.
Narang, A. Chowdhery and D. Zhou, *Self-Consistency Improves Chain of Thought Reasoning in Language
Models*, ICLR 2023 (not read; unverified). -/
theorem keptLaw_eq {p : Y → ℝ} :
    (∀ x : Fin (Fintype.card Y + 1) → Y, ∃! t, IsFirstRepeat x t) ∧
    (∑ y, p y = 1 → ∀ i, keptLaw p i = p i ^ 2 * ∑ k ∈ range (Fintype.card Y + 1),
      ((k + 1).factorial : ℝ) * ((univ.erase i).val.map p).esymm k) ∧
    (∑ y, p y = 1 → ∑ i, keptLaw p i = 1) ∧
    ((∀ y, 0 ≤ p y) → ∀ i, 0 ≤ keptLaw p i) := by
  refine ⟨existsUnique_isFirstRepeat, fun hp1 i => ?_, fun hp1 => ?_, fun hp i => ?_⟩
  · -- the probability of each position of the first repeat
    have h1 : keptLaw p i = ∑ t : Fin (Fintype.card Y + 1), ∑ x : Fin (Fintype.card Y + 1) → Y,
        (∏ j, p (x j)) * (if IsFirstRepeat x t ∧ x t = i then 1 else 0) := by
      rw [keptLaw]
      simp only [ite_exists_eq_sum, mul_sum]
      exact sum_comm
    have h2 : ∀ t : Fin (Fintype.card Y + 1), ∑ x : Fin (Fintype.card Y + 1) → Y,
        (∏ j, p (x j)) * (if IsFirstRepeat x t ∧ x t = i then 1 else 0) =
        p i * ((t : ℕ).factorial * ∑ T ∈ univ.powersetCard t,
          (∏ j ∈ T, p j) * (if i ∈ T then 1 else 0)) := by
      intro t
      have hG := sum_prefix_draw hp1 t (fun u y =>
        if (Function.Injective u ∧ y ∈ univ.image u) ∧ y = i then (1 : ℝ) else 0)
      simp only [← isFirstRepeat_iff] at hG
      rw [hG, sum_comm, ← sum_injective_eq p (fun T => if i ∈ T then 1 else 0) t, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_eq_single i (fun y _ hy => by simp [hy]) (by simp)]
      by_cases hu : Function.Injective u
      · simp only [hu, true_and, and_true, ↓reduceIte]
        split_ifs <;> ring
      · simp [hu]
    rw [h1, sum_congr rfl fun t _ => h2 t,
      Fin.sum_univ_eq_sum_range (fun t => p i * ((t.factorial : ℝ) * ∑ T ∈ univ.powersetCard t,
        (∏ j ∈ T, p j) * (if i ∈ T then 1 else 0))) (Fintype.card Y + 1), sum_range_succ']
    simp only [sum_powersetCard_mem, powersetCard_zero, sum_singleton, notMem_empty,
      ↓reduceIte, mul_zero, add_zero, esymm_eq_esum]
    have hn : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [sum_range_succ (fun k => ((k + 1).factorial : ℝ) * esum p (univ.erase i) k),
      esum_of_card_lt p (by rw [card_erase_of_mem (mem_univ i), card_univ]; omega), mul_zero,
      add_zero, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  · -- the kept answers of a sequence of draws
    have h : ∀ x : Fin (Fintype.card Y + 1) → Y,
        ∑ i, (if ∃ t, IsFirstRepeat x t ∧ x t = i then (1 : ℝ) else 0) = 1 := by
      intro x
      obtain ⟨t, ht, -⟩ := existsUnique_isFirstRepeat x
      have hiff : ∀ i, (∃ t', IsFirstRepeat x t' ∧ x t' = i) ↔ x t = i := fun i =>
        ⟨fun ⟨t', h1, h2⟩ => by rw [isFirstRepeat_unique h1 ht] at h2; exact h2,
          fun h => ⟨t, ht, h⟩⟩
      simp only [hiff, sum_ite_eq, mem_univ, ↓reduceIte]
    simp only [keptLaw]
    rw [sum_comm]
    simp only [← mul_sum, h, mul_one]
    exact MathlibExt.Probability.FiniteProbability.sum_pi_prod_eq_one hp1
  · exact sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun j _ => hp _) (by split_ifs <;> norm_num)

/-- **For a probability law $p$ on $n$ answers, the mean number of draws until an answer comes
twice is $\sum_{k \ge 0} k!\, e_k(p)$, it lies between $2$ and $n + 1$, and it is at most $2/p_i$
for every answer $i$ with $p_i > 0$.** Let $Y$ be a finite set of $n$ answers and $p$ a real
function on $Y$. Let $M = \sum_x \prod_j p(x_j)\, (t(x) + 1)$, the sum over the sequences $x$ of
$n + 1$ elements of $Y$, with $t(x)$ the position, counted from $0$, of the first repeat of $x$.
When $p \ge 0$ and $\sum_y p(y) = 1$, $M$ is the mean number of independent draws from $p$ until an
answer comes twice. Write $e_k(v)$ for the elementary symmetric sum of degree $k$ of a family of
weights $v$, the sum over the sets of $k$ indices of the products of their weights, with $e_0 = 1$.
Then:

1. if $\sum_y p(y) = 1$, then $M = \sum_{k=0}^{n} k!\, e_k(p)$;
2. if $p \ge 0$ and $\sum_y p(y) = 1$, then $2 \le M \le n + 1$ and
   $p_i\, M \le 2$ for every answer $i$, so that $M \le 2/\max_y p(y)$.

Source: derived here. -/
theorem meanDraws_eq {p : Y → ℝ} :
    (∑ y, p y = 1 → meanDraws p =
      ∑ k ∈ range (Fintype.card Y + 1), (k.factorial : ℝ) * (univ.val.map p).esymm k) ∧
    ((∀ y, 0 ≤ p y) → ∑ y, p y = 1 → 2 ≤ meanDraws p ∧ meanDraws p ≤ Fintype.card Y + 1 ∧
      ∀ i, p i * meanDraws p ≤ 2) := by
  have hform : ∑ y, p y = 1 → meanDraws p =
      ∑ k ∈ range (Fintype.card Y + 1), (k.factorial : ℝ) * esum p univ k := by
    intro hp1
    rw [meanDraws]
    simp only [sum_ite_isFirstRepeat, mul_sum]
    rw [sum_comm, ← Fin.sum_univ_eq_sum_range (fun k => (k.factorial : ℝ) * esum p univ k)]
    refine sum_congr rfl fun m _ => ?_
    have h := sum_prefix hp1 (m := m) (fun w => if Function.Injective w then (1 : ℝ) else 0)
      (Fintype.card Y + 1) m.isLt.le
    rw [h]
    have h' := sum_injective_eq p (fun _ => 1) m
    simp only [mul_one] at h'
    rw [esum, ← h']
    exact sum_congr rfl fun w _ => by split_ifs <;> simp
  refine ⟨fun hp1 => by rw [hform hp1]; simp only [esymm_eq_esum], fun hp hp1 => ?_⟩
  rw [hform hp1]
  have hY : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card Y = n + 1 :=
    ⟨Fintype.card Y - 1, by have := Fintype.card_pos (α := Y); omega⟩
  have hA : ∀ k, (k.factorial : ℝ) * esum p univ k ≤ 1 := fun k => by
    have := factorial_mul_esum_le hp k
    rwa [hp1, one_pow] at this
  have hA0 : ∀ k, 0 ≤ (k.factorial : ℝ) * esum p univ k := fun k =>
    mul_nonneg (Nat.cast_nonneg _) (esum_nonneg hp univ k)
  have he1 : esum p univ 1 = 1 := by
    rw [esum, powersetCard_one, sum_map]
    simpa using hp1
  refine ⟨?_, ?_, fun i => ?_⟩
  · -- the first two terms are `1`
    rw [hn, sum_range_succ', sum_range_succ', esum_zero, he1]
    have := sum_nonneg fun k (_ : k ∈ range n) => hA0 (k + 1 + 1)
    norm_num
    linarith
  · calc ∑ k ∈ range (Fintype.card Y + 1), (k.factorial : ℝ) * esum p univ k ≤
        ∑ k ∈ range (Fintype.card Y + 1), (1 : ℝ) := sum_le_sum fun k _ => hA k
      _ = Fintype.card Y + 1 := by simp
  · -- split off the answer `i`
    set q := 1 - p i with hq
    have hq0 : 0 ≤ q := by
      have := single_le_sum (fun y _ => hp y) (mem_univ i)
      rw [hp1] at this
      linarith
    have hq1 : q ≤ 1 := by linarith [hp i]
    have hsplit := sum_esum_insert p (notMem_erase i univ) (fun k => (k.factorial : ℝ))
      (Fintype.card Y)
    rw [insert_erase (mem_univ i)] at hsplit
    rw [hsplit, mul_add]
    have hb1 : p i * ∑ k ∈ range (Fintype.card Y + 1),
        (k.factorial : ℝ) * esum p (univ.erase i) k ≤ 1 := by
      calc p i * ∑ k ∈ range (Fintype.card Y + 1), (k.factorial : ℝ) * esum p (univ.erase i) k ≤
          p i * ∑ k ∈ range (Fintype.card Y + 1), q ^ k :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
              factorial_mul_esum_erase_le hp hp1 i k) (hp i)
        _ = 1 - q ^ (Fintype.card Y + 1) := by
            have := geom_sum_mul q (Fintype.card Y + 1)
            rw [hq] at this ⊢
            linarith
        _ ≤ 1 := by linarith [pow_nonneg hq0 (Fintype.card Y + 1)]
    have hb2 : p i * (p i * ∑ k ∈ range (Fintype.card Y),
        ((k + 1).factorial : ℝ) * esum p (univ.erase i) k) ≤ 1 := by
      calc p i * (p i * ∑ k ∈ range (Fintype.card Y),
            ((k + 1).factorial : ℝ) * esum p (univ.erase i) k) ≤
          (1 - q) ^ 2 * ∑ k ∈ range (Fintype.card Y), ((k : ℝ) + 1) * q ^ k := by
            rw [hq, sub_sub_cancel, ← mul_assoc, ← sq]
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (sq_nonneg _)
            rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
            push_cast
            exact mul_le_mul_of_nonneg_left (factorial_mul_esum_erase_le hp hp1 i k)
              (by positivity)
        _ ≤ 1 := sq_mul_sum_le q hq0 hq1 _
    linarith

/-- **For a probability law $p$ on finitely many answers, $P_i p_j - P_j p_i = p_i p_j (p_i - p_j)
\sum_{k \ge 0} (k + 1)!\, e_k(p \text{ without } i, j)$, so that the more likely of two answers
gains in the ratio of the probabilities, and an answer of largest probability is kept with
probability at least its own, strictly when some less likely answer has positive probability.** Let
$Y$ be a finite set of $n$ answers and $p$ a real function on $Y$ with $\sum_y p(y) = 1$. Let
$P_i = \sum_x \prod_j p(x_j)\, 1[r(x) = i]$, the sum over the sequences $x$ of $n + 1$ elements of
$Y$, with $r(x)$ the value of the first repeat of $x$. When $p \ge 0$, $P_i$ is the probability
that $i$ is the first answer drawn twice in independent draws from $p$. Write $e_k(v)$ for the
elementary symmetric sum of degree $k$ of a family of weights $v$, the sum over the sets of $k$
indices of the products of their weights, with $e_0 = 1$. Then:

1. for distinct answers $i$ and $j$,
   $P_i p_j - P_j p_i = p_i p_j (p_i - p_j) \sum_{k=0}^{n} (k + 1)!\, e_k((p_y)_{y \ne i, j})$;
2. if $p \ge 0$ and $p_j \le p_i$, then $P_j p_i \le P_i p_j$, that is $P_i/P_j \ge p_i/p_j$ when
   $p_j > 0$;
3. if $p \ge 0$ and $p_j \le p_m$ for every $j$, then $P_m \ge p_m$, and $P_m > p_m$ when some
   answer $j$ has $0 < p_j < p_m$.

Source: derived here. Keeping the answer on which several sampled answers of a language model agree,
by a majority vote, is the self-consistency of X. Wang, J. Wei, D. Schuurmans, Q. Le, E. Chi, S.
Narang, A. Chowdhery and D. Zhou, *Self-Consistency Improves Chain of Thought Reasoning in Language
Models*, ICLR 2023 (not read; unverified). -/
theorem keptLaw_favours_likely {p : Y → ℝ} (hp1 : ∑ y, p y = 1) :
    (∀ i j, i ≠ j → keptLaw p i * p j - keptLaw p j * p i =
      p i * p j * (p i - p j) * ∑ k ∈ range (Fintype.card Y + 1), ((k + 1).factorial : ℝ) *
        (((univ.erase i).erase j).val.map p).esymm k) ∧
    ((∀ y, 0 ≤ p y) → ∀ i j, p j ≤ p i → keptLaw p j * p i ≤ keptLaw p i * p j) ∧
    ((∀ y, 0 ≤ p y) → ∀ m, (∀ j, p j ≤ p m) → p m ≤ keptLaw p m ∧
      ((∃ j, 0 < p j ∧ p j < p m) → p m < keptLaw p m)) := by
  obtain ⟨-, hlaw, hsum, -⟩ := keptLaw_eq (p := p)
  set S : Finset Y → ℝ := fun s => ∑ k ∈ range (Fintype.card Y + 1),
    ((k + 1).factorial : ℝ) * esum p s k with hS
  set T : Finset Y → ℝ := fun s => ∑ k ∈ range (Fintype.card Y),
    ((k + 1 + 1).factorial : ℝ) * esum p s k with hT
  have hP : ∀ i, keptLaw p i = p i ^ 2 * S (univ.erase i) := fun i => by
    rw [hlaw hp1 i]
    simp only [hS, esymm_eq_esum]
  -- the cross identity
  have hcross : ∀ i j, i ≠ j → keptLaw p i * p j - keptLaw p j * p i =
      p i * p j * (p i - p j) * S ((univ.erase i).erase j) := by
    intro i j hij
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ i⟩
    have h1 : S (univ.erase i) = S ((univ.erase i).erase j) + p j * T ((univ.erase i).erase j) := by
      conv_lhs => rw [← insert_erase hj]
      exact sum_esum_insert p (notMem_erase j _) (fun k => ((k + 1).factorial : ℝ)) _
    have hiR : i ∉ (univ.erase i).erase j := fun h => notMem_erase i univ (mem_of_mem_erase h)
    have hR : insert i ((univ.erase i).erase j) = univ.erase j := by
      rw [erase_right_comm]
      exact insert_erase hi
    have h2 : S (univ.erase j) = S ((univ.erase i).erase j) + p i * T ((univ.erase i).erase j) := by
      rw [← hR]
      exact sum_esum_insert p hiR (fun k => ((k + 1).factorial : ℝ)) _
    rw [hP, hP, h1, h2]
    ring
  refine ⟨fun i j hij => by rw [hcross i j hij]; simp only [hS, esymm_eq_esum], ?_, ?_⟩
  · intro hp i j hji
    rcases eq_or_ne i j with rfl | hij
    · exact le_rfl
    have hS0 : 0 ≤ S ((univ.erase i).erase j) :=
      sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (esum_nonneg hp _ k)
    have := hcross i j hij
    have : 0 ≤ p i * p j * (p i - p j) * S ((univ.erase i).erase j) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hp i) (hp j)) (by linarith)) hS0
    linarith
  · intro hp m hm
    -- every answer satisfies `p m P_j ≤ p j P_m`
    have hS1 : ∀ s, 1 ≤ S s := fun s => by
      have := single_le_sum (f := fun k => ((k + 1).factorial : ℝ) * esum p s k)
        (fun k _ => mul_nonneg (Nat.cast_nonneg _) (esum_nonneg hp s k))
        (mem_range.mpr (Nat.succ_pos (Fintype.card Y)))
      simpa [esum_zero] using this
    have hle : ∀ j, keptLaw p j * p m ≤ keptLaw p m * p j := fun j => by
      rcases eq_or_ne m j with rfl | hmj
      · exact le_rfl
      have := hcross m j hmj
      have : 0 ≤ p m * p j * (p m - p j) * S ((univ.erase m).erase j) :=
        mul_nonneg (mul_nonneg (mul_nonneg (hp m) (hp j)) (by linarith [hm j]))
          (by linarith [hS1 ((univ.erase m).erase j)])
      linarith
    have htot : ∑ j, keptLaw p j * p m = p m := by rw [← sum_mul, hsum hp1, one_mul]
    have htot' : ∑ j, keptLaw p m * p j = keptLaw p m := by rw [← mul_sum, hp1, mul_one]
    refine ⟨?_, fun ⟨j, hj0, hjm⟩ => ?_⟩
    · rw [← htot, ← htot']
      exact sum_le_sum fun j _ => hle j
    · have hmj : m ≠ j := fun h => by rw [h] at hjm; exact lt_irrefl _ hjm
      have hlt : keptLaw p j * p m < keptLaw p m * p j := by
        have := hcross m j hmj
        have : 0 < p m * p j * (p m - p j) * S ((univ.erase m).erase j) :=
          mul_pos (mul_pos (mul_pos (hj0.trans hjm) hj0) (by linarith))
            (by linarith [hS1 ((univ.erase m).erase j)])
        linarith
      rw [← htot, ← htot']
      exact sum_lt_sum (fun j _ => hle j) ⟨j, mem_univ j, hlt⟩

end MathlibExt.Probability.FirstRepeatedDraw
