/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Forcing a 2-regular minor by average degree

`MathlibExt.GraphTheory.TwoRegularMinorForcingWanted.conjecture_holds` proves that a finite
simple graph of average degree at least `4t/3 - 2` contains every 2-regular simple graph
on `t` vertices as a minor. The empty host has average degree zero.

Rounding fractional partitions gives disjoint dense vertex sets for the target cycles.
In each set, rotating a longest path gives a cycle at least as long as the corresponding
target cycle. Contracting the surplus vertices gives the required branch sets.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OPG-59911`), CC BY 4.0.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.GraphTheory.TwoRegularMinorForcingWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OPG-59911`), CC BY 4.0. -/

/-- **Minor via branch sets.** For finite simple graphs $G$ and $H$, $G$ has $H$ as a minor if
there is a family of vertex sets $B_w$ of $G$, one for each vertex $w$ of $H$, such that each
$B_w$ is nonempty and induces a connected subgraph of $G$, the sets $B_u$ and $B_v$ are disjoint
whenever $u \ne v$, and for every edge $uv$ of $H$ some vertex of $B_u$ is adjacent in $G$ to
some vertex of $B_v$. -/
def HasMinor {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) : Prop :=
  ∃ branch : W → Finset V,
    (∀ w, (branch w).Nonempty) ∧
      (∀ w, (G.induce (branch w : Set V)).Connected) ∧
      (∀ u v, u ≠ v → Disjoint (branch u) (branch v)) ∧
      ∀ u v, H.Adj u v → ∃ x ∈ branch u, ∃ y ∈ branch v, G.Adj x y

/-- **Average-degree conjecture for 2-regular minors.** For every natural number $t$, every
finite simple graph whose average degree is at least $4t/3 - 2$ (the average degree of the graph
with no vertices being taken as $0$) contains every 2-regular simple graph on $t$ vertices as a
minor. -/
def conjecture : Prop :=
  ∀ (t : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ((∑ v : V, (G.degree v : ℚ)) / (Fintype.card V : ℚ) ≥ 4 * (t : ℚ) / 3 - 2) →
    ∀ (H : SimpleGraph (Fin t)) [DecidableRel H.Adj], (∀ v, H.degree v = 2) → HasMinor G H

open Finset SimpleGraph

noncomputable section

variable {V : Type} [Fintype V]

-- A vector in the unit cube assigns a weight to each vertex. On an indicator vector,
-- mass counts vertices, row counts neighbors and edges counts unordered edges.
private def mass (x : V → ℚ) := ∑ i, x i

private def sq (x : V → ℚ) := ∑ i, x i ^ 2

private def ind (A : Finset V) (i : V) : ℚ := by
  classical
  exact if i ∈ A then 1 else 0

private def row (G : SimpleGraph V) (x : V → ℚ) (i : V) : ℚ := by
  classical
  exact ∑ j, if G.Adj i j then x j else 0

private def prodG (G : SimpleGraph V) (x y : V → ℚ) := ∑ i, x i * row G y i

private def edges (G : SimpleGraph V) (x : V → ℚ) := prodG G x x / 2

private def Box (x : V → ℚ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

private def frac (x : V → ℚ) := univ.filter fun i => 0 < x i ∧ x i < 1

private lemma mass_ind (A : Finset V) : mass (ind A) = A.card := by
  classical
  simp [mass, ind]

omit [Fintype V] in
private lemma box_ind (A : Finset V) : Box (ind A) := by
  classical
  intro i
  unfold ind
  split <;> norm_num

private lemma prod_sym (G : SimpleGraph V) (x y : V → ℚ) :
    prodG G x y = prodG G y x := by
  classical
  simp only [prodG, row, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [G.adj_comm (v := i), mul_comm]

private lemma prod_line (G : SimpleGraph V) (x y d : V → ℚ) (t : ℚ) :
    prodG G (x + t • d) y = prodG G x y + t * prodG G d y := by
  simp [prodG, add_mul, sum_add_distrib, mul_sum, mul_assoc]

private lemma mass_line (x d : V → ℚ) (t : ℚ) :
    mass (x + t • d) = mass x + t * mass d := by
  simp [mass, sum_add_distrib, mul_sum]

private lemma edges_line (G : SimpleGraph V) (x d : V → ℚ)
    (h : ∀ i j, d i ≠ 0 → d j ≠ 0 → ¬G.Adj i j) (t : ℚ) :
    edges G (x + t • d) = edges G x + t * prodG G d x := by
  classical
  have hz : prodG G d d = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : d i = 0
    · rw [hi, zero_mul]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : d j = 0
    · simp [hj]
    simp [h i j hi hj]
  unfold edges
  rw [prod_line, prod_sym G x, prod_line, prod_sym G d (x + _), prod_line, hz, prod_sym G x d]
  ring

private lemma full_row (G : SimpleGraph V) (x : V → ℚ) (i : V) :
    row G x i + row Gᶜ x i + x i = mass x := by
  classical
  unfold row mass
  rw [← sum_add_distrib, ← Fintype.sum_ite_eq i x, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp
  simp [compl_adj, h]
  split <;> simp

private lemma full_edges (G : SimpleGraph V) (x : V → ℚ) :
    2 * edges G x + 2 * edges Gᶜ x + sq x = mass x ^ 2 := by
  have he : prodG G x x + prodG Gᶜ x x + sq x = mass x * mass x := by
    unfold prodG sq
    conv_rhs => lhs; unfold mass
    rw [← sum_add_distrib, ← sum_add_distrib, Finset.sum_mul]
    exact sum_congr rfl fun i _ => by rw [← full_row G x i]; ring
  unfold edges
  linarith

private lemma edges_nn (G : SimpleGraph V) {x : V → ℚ} (hx : Box x) :
    0 ≤ edges G x := by
  apply div_nonneg _ (by norm_num)
  refine sum_nonneg fun i _ => mul_nonneg (hx i).1 (sum_nonneg fun j _ => ?_)
  split
  · exact (hx j).1
  exact le_rfl

-- Varying the weights of two nonadjacent vertices makes each edge count affine.
-- Choose a nonzero direction in which neither of two affine functions decreases.
private lemma direction (a b c e : ℚ) :
    ∃ p q : ℚ, (p ≠ 0 ∨ q ≠ 0) ∧ 0 ≤ p * a + q * b ∧ 0 ≤ p * c + q * e := by
  by_cases h : b = 0 ∧ a = 0
  · obtain ⟨rfl, rfl⟩ := h
    rcases le_total 0 c with hc | hc
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp, by simpa⟩
    exact ⟨-1, 0, Or.inl (by decide), by simp, by simpa⟩
  have hor := not_and_or.mp h
  rcases le_total (a * e) (b * c) with hl | hl
  · exact ⟨b, -a, by simpa using hor, by linarith, by linarith⟩
  exact ⟨-b, a, by simpa using hor, by linarith, by linarith⟩

private lemma limit {x p : ℚ} (hx : 0 < x ∧ x < 1) (hp : p ≠ 0) :
    ∃ r : ℚ, 0 < r ∧ (x + r * p = 0 ∨ x + r * p = 1) := by
  rcases lt_or_gt_of_ne hp with h | h
  · exact ⟨-x / p, div_pos_of_neg_of_neg (by linarith) h, Or.inl (by field_simp; ring)⟩
  exact ⟨(1 - x) / p, div_pos (by linarith) h, Or.inr (by field_simp; ring)⟩

private lemma step {x d : V → ℚ} (hx : Box x)
    (hd : ∀ i, d i ≠ 0 → i ∈ frac x) (hne : ∃ i, d i ≠ 0) :
    ∃ r : ℚ, 0 < r ∧ (∀ t, 0 ≤ t → t ≤ r → Box (x + t • d)) ∧
      (frac (x + r • d)) ⊂ frac x := by
  classical
  have ex (i : V) : ∃ r : ℚ, d i ≠ 0 → 0 < r ∧ (x i + r * d i = 0 ∨ x i + r * d i = 1) := by
    by_cases hi : d i = 0
    · exact ⟨0, fun h => (h hi).elim⟩
    obtain ⟨r, hr⟩ := limit (mem_filter.mp (hd i hi)).2 hi
    exact ⟨r, fun _ => hr⟩
  choose f hf using ex
  obtain ⟨k, hk⟩ := hne
  obtain ⟨i, hi, hmin⟩ := exists_min_image (univ.filter fun j => d j ≠ 0) f
    ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  have di := (mem_filter.mp hi).2
  refine ⟨f i, (hf i di).1, ?_, ?_⟩
  · intro t ht ht' j
    change 0 ≤ x j + t * d j ∧ x j + t * d j ≤ 1
    by_cases hj : d j = 0
    · simpa [hj] using hx j
    have hle := ht'.trans (hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩))
    rcases le_total 0 (d j) with h | h
    · have := mul_le_mul_of_nonneg_right hle h
      rcases (hf j hj).2 with he | he <;>
        constructor <;> linarith [(hx j).1, mul_nonneg ht h]
    have := mul_le_mul_of_nonpos_right hle h
    rcases (hf j hj).2 with he | he <;>
      constructor <;> linarith [(hx j).2, mul_nonpos_of_nonneg_of_nonpos ht h]
  · constructor
    · intro j hj
      by_cases h : d j = 0
      · simpa [frac, h] using hj
      exact hd j h
    · intro h
      have hh := (mem_filter.mp (h (hd i di))).2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh
      rcases (hf i di).2 with he | he <;> linarith

private def valG (G : SimpleGraph V) (a b : ℚ) (x : V → ℚ) :=
  a * edges G x + b * mass x

private def Valid (G : SimpleGraph V) (a b c l : ℚ) (x : V → ℚ) :=
  Box x ∧ l < mass x ∧ c < valG G a b x

-- The bound at mass l prevents a step that preserves the strict score inequality
-- from crossing the mass threshold.
private lemma advance {G : SimpleGraph V} {a b c l : ℚ} {x d : V → ℚ}
    (hx : Valid G a b c l x)
    (bar : ∀ z, Box z → mass z = l → valG G a b z ≤ c)
    (hind : ∀ i j, d i ≠ 0 → d j ≠ 0 → ¬G.Adj i j)
    (hdir : 0 ≤ a * prodG G d x + b * mass d)
    {r : ℚ} (hr : 0 ≤ r) (hb : ∀ t, 0 ≤ t → t ≤ r → Box (x + t • d)) :
    Valid G a b c l (x + r • d) := by
  obtain ⟨_, hl, hc⟩ := hx
  have hv (t : ℚ) (ht : 0 ≤ t) : c < valG G a b (x + t • d) := by
    unfold valG at *
    rw [edges_line _ _ _ hind, mass_line]
    linarith [mul_nonneg ht hdir]
  refine ⟨hb r hr le_rfl, ?_, hv r hr⟩
  by_contra! hh
  rw [mass_line] at hh
  have hn : mass d < 0 := by
    by_contra! h
    linarith [mul_nonneg hr h]
  let t := (l - mass x) / mass d
  have ht : 0 < t := div_pos_of_neg_of_neg (by linarith) hn
  have htr : t ≤ r := (div_le_iff_of_neg hn).mpr (by linarith)
  exact (hv t ht.le).not_ge (bar _ (hb t ht.le htr) (by
    rw [mass_line, div_mul_cancel₀ _ hn.ne]
    ring))

private lemma delta_prod (G : SimpleGraph V) (x : V → ℚ) (i j : V) (p q : ℚ) :
    prodG G (ind {i} * (fun _ => p) + ind {j} * (fun _ => q)) x =
      p * row G x i + q * row G x j := by
  classical
  simp [prodG, ind, add_mul, sum_add_distrib, ite_mul]

private lemma frac_pair {x y : V → ℚ} {A : Finset V} (hs : x + y = ind A)
    (hx : Box x) (hy : Box y) :
    frac x = frac y := by
  classical
  ext i
  have h := congrFun hs i
  simp only [Pi.add_apply, ind] at h
  simp only [frac, mem_filter, mem_univ, true_and]
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi] at h
    constructor <;> intro hh <;> constructor <;> linarith
  · rw [ite_eq_right hi] at h
    have := (hx i).1
    have hn := (hy i).1
    constructor <;> intro hh <;> constructor <;> linarith

private lemma frac_subset {x y : V → ℚ} {A : Finset V} (hs : x + y = ind A)
    (hy : Box y) : frac x ⊆ A := by
  classical
  intro i hi
  have h := congrFun hs i
  by_contra hn
  simp [ind, hn] at h
  linarith [(mem_filter.mp hi).2.1, (hy i).1]

omit [Fintype V] in
private lemma fixed {x y z w : V → ℚ} {A : Finset V}
    (hs : x + y = ind A) (ht : z + w = ind A) {i : V} (h : z i = x i) :
    w i = y i := by
  have := congrFun (ht.trans hs.symm) i
  simp only [Pi.add_apply] at this
  linarith

-- Change two fractional weights at a time until the remaining fractional vertices
-- form a clique. Each step makes at least one more weight integral.
private lemma reduce {G : SimpleGraph V} {a b c l a' b' c' l' : ℚ}
    {x y : V → ℚ} {A : Finset V} (hs : x + y = ind A)
    (hx : Valid G a b c l x) (hy : Valid G a' b' c' l' y)
    (bx : ∀ z, Box z → mass z = l → valG G a b z ≤ c)
    (by' : ∀ z, Box z → mass z = l' → valG G a' b' z ≤ c') :
    ∃ z w, z + w = ind A ∧ Valid G a b c l z ∧ Valid G a' b' c' l' w ∧
      (∀ i, i ∉ frac x → z i = x i) ∧
      (∀ i ∈ frac z, ∀ j ∈ frac z, i ≠ j → G.Adj i j) := by
  classical
  by_cases h : ∀ i ∈ frac x, ∀ j ∈ frac x, i ≠ j → G.Adj i j
  · exact ⟨x, y, hs, hx, hy, fun _ _ => rfl, h⟩
  push Not at h
  obtain ⟨i, hi, j, hj, hij, hn⟩ := h
  obtain ⟨p, q, hpq, h1, h2⟩ := direction (a * row G x i + b) (a * row G x j + b)
    (-(a' * row G y i + b')) (-(a' * row G y j + b'))
  let d := ind {i} * (fun _ => p) + ind {j} * (fun _ => q)
  have ds (k : V) (hk : d k ≠ 0) : k = i ∨ k = j := by
    by_contra! hh
    simp [d, ind, hh.1, hh.2] at hk
  have df (k : V) (hk : d k ≠ 0) : k ∈ frac x := by
    rcases ds k hk with rfl | rfl <;> assumption
  have di : ∀ k m, d k ≠ 0 → d m ≠ 0 → ¬G.Adj k m := by
    intro k m hk hm
    rcases ds k hk with rfl | rfl <;> rcases ds m hm with rfl | rfl <;>
      first | exact G.loopless.irrefl _ | exact hn | exact fun e => hn e.symm
  have dm : mass d = p + q := by simp [mass, d, ind, sum_add_distrib, ite_mul]
  obtain ⟨r, hr, hb, hd⟩ := step hx.1 df (by
    rcases hpq with hp | hq
    · exact ⟨i, by simp [d, ind, hij, hp]⟩
    exact ⟨j, by simp [d, ind, hij.symm, hq]⟩)
  have eq (t : ℚ) : (x + t • d) + (y + t • -d) = ind A := by
    rw [← hs]
    funext k
    simp
    ring
  have hb' (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ r) : Box (y + t • -d) := by
    intro k
    by_cases hk : d k = 0
    · simpa [hk] using hy.1 k
    have e := congrFun (eq t) k
    rw [Pi.add_apply, ind, ite_eq_left (frac_subset hs hy.1 (df k hk))] at e
    constructor <;> linarith [(hb t ht ht' k).1, (hb t ht ht' k).2]
  have v := advance hx bx di (by rw [dm, delta_prod]; linarith) hr.le hb
  have v' := advance hy by' (d := -d)
    (fun k m hk hm => di k m (by simpa using hk) (by simpa using hm)) (by
      have en : prodG G (-d) y = -prodG G d y := by simp [prodG, neg_mul]
      have mn : mass (-d) = -mass d := by simp [mass]
      rw [en, mn, dm, delta_prod]
      linarith) hr.le hb'
  obtain ⟨z, w, hw, vz, vw, hf, hc⟩ := reduce (eq r) v v' bx by'
  refine ⟨z, w, hw, vz, vw, ?_, hc⟩
  intro k hk
  rw [hf k (fun h => hk (hd.1 h))]
  simp [show d k = 0 from Classical.byContradiction fun h => hk (df k h)]
termination_by (frac x).card
decreasing_by exact card_lt_card hd

-- The offset of one half lets us split the density parameter u + v + 1/2 into u and v.
private def Dense (G : SimpleGraph V) (u : ℚ) (A : Finset V) :=
  A.Nonempty ∧ (u - 1 / 2) * (A.card - 1 : ℚ) < edges G (ind A)

private lemma sq_ind (A : Finset V) : sq (ind A) = A.card := by
  classical
  simp [sq, ind, ite_pow]

private lemma sq_nn (x : V → ℚ) : 0 ≤ sq x :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma initial {G : SimpleGraph V} {u D p : ℚ} {A : Finset V}
    (hp : 0 < p) (hp' : p ≤ 1) (he : p * D = u)
    (h : Dense G (D + 1 / 2) A) :
    Valid G 1 (-u) (-(p * u)) u (p • ind A) := by
  classical
  have hc : 1 ≤ (A.card : ℚ) := by exact_mod_cast h.1.card_pos
  have hd := h.2
  have hb := full_edges G (ind A)
  rw [mass_ind, sq_ind] at hb
  have hsize : D < (A.card : ℚ) := by
    by_contra! hn
    nlinarith [edges_nn Gᶜ (box_ind A), mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hc)]
  have hm : mass (p • ind A) = p * A.card := by
    simpa using mass_line (0 : V → ℚ) (ind A) p |>.trans (by
      rw [mass_ind, show mass (0 : V → ℚ) = 0 by simp [mass], zero_add])
  have hscale : edges G (p • ind A) = p ^ 2 * edges G (ind A) := by
    have ep (x y : V → ℚ) : prodG G (p • x) y = p * prodG G x y := by
      simp [prodG, mul_sum, mul_assoc]
    unfold edges
    rw [ep, prod_sym, ep]
    ring
  refine ⟨fun i => ?_, by rw [hm, ← he]; gcongr, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hp.le (box_ind A i).1,
      (mul_le_of_le_one_left (box_ind A i).1 hp').trans (box_ind A i).2⟩
  unfold valG
  rw [hm, hscale, ← he]
  linarith [mul_lt_mul_of_pos_left hd (sq_pos_of_pos hp)]

private lemma barrier {G : SimpleGraph V} {u D p : ℚ}
    (hu : 3 / 2 ≤ u) (hD : 3 ≤ D) (hp : 0 < p) (he : p * D = u)
    (z : V → ℚ) (hz : Box z) (hm : mass z = u) :
    valG G 1 (-u) z ≤ -(p * u) := by
  have h : 2 * p ≤ u := by nlinarith
  unfold valG
  rw [hm]
  nlinarith [full_edges G z, edges_nn Gᶜ hz, sq_nn z, mul_nonneg
    (sub_nonneg.mpr h) (show 0 ≤ u by linarith), show mass z ^ 2 = u ^ 2 by rw [hm]]

private def part (x : V → ℚ) := ∑ i ∈ frac x, x i

private lemma variance {x y : V → ℚ} {A : Finset V} (hx : Box x) (hy : Box y)
    (hs : x + y = ind A) {u v p : ℚ} (he : p * (u + v) = u)
    (hq : part x ≤ 2 * u) (hr : part y ≤ 2 * v) :
    mass x - sq x ≤ 2 * u * (1 - p) := by
  classical
  have hsum : mass x - sq x = ∑ i ∈ frac x, (x i - x i ^ 2) := by
    rw [mass, sq, ← sum_sub_distrib, frac, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    next hn =>
      rcases (show x i = 0 ∨ x i = 1 by
        by_contra! h
        exact hn ⟨lt_of_le_of_ne (hx i).1 (Ne.symm h.1), lt_of_le_of_ne (hx i).2 h.2⟩)
        with h | h <;> simp [h]
  calc
    _ = _ := hsum
    _ ≤ (1 - p) ^ 2 * part x + p ^ 2 * part y := by
      unfold part
      rw [← frac_pair hs hx hy, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have e := congrFun hs i
      rw [Pi.add_apply, ind, ite_eq_left (frac_subset hs hy hi)] at e
      rw [show y i = 1 - x i by linarith]
      nlinarith [sq_nonneg (x i - p)]
    _ ≤ (1 - p) ^ 2 * (2 * u) + p ^ 2 * (2 * v) := by gcongr
    _ = _ := by linear_combination 2 * p * he

private lemma row_bound {G : SimpleGraph V} {x z : V → ℚ} (hx : Box x) (hz : Box z)
    (hf : ∀ i, i ∉ frac x → z i = x i)
    (hc : ∀ i ∈ frac x, ∀ j ∈ frac x, i ≠ j → G.Adj i j)
    {i : V} (hi : i ∈ frac x) : 0 ≤ row Gᶜ z i ∧ row Gᶜ z i ≤ sq x := by
  classical
  constructor
  · refine sum_nonneg fun j _ => ?_
    split
    · exact (hz j).1
    exact le_rfl
  refine sum_le_sum fun j _ => ?_
  split
  next e =>
    have hj : j ∉ frac x := fun hj => e.2 (hc i hi j hj e.1)
    rw [hf j hj]
    simp only [frac, mem_filter, mem_univ, true_and, not_and] at hj
    rcases eq_or_lt_of_le (hx j).1 with h | h
    · simp [← h]
    have := (hx j).2.antisymm (le_of_not_gt (hj h))
    simp [this]
  exact sq_nonneg _

private lemma stable_frac {x z : V → ℚ}
    (hf : ∀ i, i ∉ frac x → z i = x i) : frac z ⊆ frac x := by
  intro i hi
  by_contra h
  apply h
  simpa [frac, hf i h] using hi

private lemma bump (G : SimpleGraph V) (x : V → ℚ) (i : V) (t : ℚ) (a b : ℚ) :
    valG G a b (x + t • ind {i}) =
      valG G a b x + t * (a * row G x i + b) := by
  classical
  have h : ∀ j k, ind {i} j ≠ 0 → ind {i} k ≠ 0 → ¬G.Adj j k := by
    simp [ind]
  have e : prodG G (ind {i}) x = row G x i := by simp [prodG, ind, ite_mul]
  unfold valG
  rw [mass_line, edges_line _ _ _ h, e, mass_ind, card_singleton]
  push_cast
  ring

private def Fits (G : SimpleGraph V) (u : ℚ) (x : V → ℚ) :=
  ∃ B, Dense G u B ∧ ∀ j ∈ B, x j = 1

private lemma clique_dense {G : SimpleGraph V} {u : ℚ} (hu : 3 / 2 ≤ u)
    {B : Finset V} (hc : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → G.Adj i j)
    (hb : 2 * (u - 1 / 2) < B.card) : Dense G u B := by
  classical
  have h : edges Gᶜ (ind B) = 0 := by
    unfold edges prodG
    rw [sum_eq_zero, zero_div]
    intro i _
    by_cases hi : i ∈ B
    · apply mul_eq_zero_of_right
      refine sum_eq_zero fun j _ => ?_
      split
      next he =>
        have hj : j ∉ B := fun hj => he.2 (hc i hi j hj he.1)
        simp [ind, hj]
      rfl
    simp [ind, hi]
  have he := full_edges G (ind B)
  rw [mass_ind, sq_ind, h] at he
  have hp : 1 < (B.card : ℚ) := by linarith
  exact ⟨card_pos.mp (by exact_mod_cast (show 0 < (B.card : ℚ) by linarith)),
    by nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hp)]⟩

private lemma tangent_dense {G : SimpleGraph V} {u X : ℚ} {B : Finset V}
    (hn : 0 < mass (ind B))
    (h : X ^ 2 / 2 - (u - 1 / 2) < valG Gᶜ (-1) (X - u) (ind B)) :
    Dense G u B := by
  have he := full_edges G (ind B)
  unfold valG at h
  rw [sq_ind, mass_ind] at he
  rw [mass_ind] at h hn
  exact ⟨card_pos.mp (by exact_mod_cast hn), by nlinarith [sq_nonneg (X - B.card)]⟩

private lemma big_fit {G : SimpleGraph V} {u : ℚ} {x : V → ℚ}
    (hu : 3 / 2 ≤ u) (hc : ∀ i ∈ frac x, ∀ j ∈ frac x, i ≠ j → G.Adj i j)
    {B : Finset V} (hf : ∀ j, j ∉ frac x → ind B j = x j)
    (hm : mass x - part x + 2 * u - 1 < mass (ind B)) : Fits G u (ind B) := by
  classical
  refine ⟨B ∩ frac x, clique_dense hu (fun i hi j hj => hc i (mem_inter.mp hi).2 j
    (mem_inter.mp hj).2) ?_, fun j hj => by simp [ind, (mem_inter.mp hj).1]⟩
  have h : mass (ind B) - mass x = ((B ∩ frac x).card : ℚ) - part x := by
    unfold mass part
    rw [← sum_sub_distrib, ← sum_subset (subset_univ (frac x)) (fun j _ hj =>
      sub_eq_zero.mpr (hf j hj)), sum_sub_distrib, inter_comm B]
    simp [ind]
  linarith

-- A single remaining coordinate has a slope m. Rounding in its favour always works.
-- If both fractional parts are small, rounding to the nearest integer also works.
private def Ready (G : SimpleGraph V) (u : ℚ) (x : V → ℚ) (near : Prop) :=
  ∃ a b c : ℚ, Valid Gᶜ a b c 1 x ∧
    (∀ z, Box z → mass z = 1 → valG Gᶜ a b z ≤ c) ∧
    ∀ z, Valid Gᶜ a b c 1 z → (∀ i, i ∉ frac x → z i = x i) →
      ∀ i : V, ∃ m : ℚ, (2 * u < part x → m = 0) ∧
        ∀ (t : ℚ) (B : Finset V), -1 < t → t < 1 → (t ≠ 0 → i ∈ frac x) →
          z + t • ind {i} = ind B →
          (0 ≤ t * m ∨ (near ∧ -1 / 2 ≤ t ∧ t ≤ 1 / 2)) → Fits G u (ind B)

private lemma ready_big {G : SimpleGraph V} {u : ℚ} {x : V → ℚ} {near : Prop}
    (hu : 3 / 2 ≤ u) (hx : Box x)
    (hc : ∀ i ∈ frac x, ∀ j ∈ frac x, i ≠ j → G.Adj i j)
    (hq : 2 * u < part x) : Ready G u x near := by
  classical
  have he : part x ≤ mass x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hx i).1)
  refine ⟨0, 1, mass x - part x + 2 * u, ⟨hx, by linarith, by unfold valG; linarith⟩,
    fun z _ hz => by unfold valG; linarith, ?_⟩
  intro z hz hf i
  refine ⟨0, fun _ => rfl, ?_⟩
  intro t B ht _ hi hB _
  apply big_fit hu hc
  · intro j hj
    rw [← hB]
    by_cases ht' : t = 0
    · simp [ht', hf j hj]
    have hne : j ≠ i := by rintro rfl; exact hj (hi ht')
    simp [ind, hne, hf j hj]
  · rw [← hB, mass_line, mass_ind, card_singleton]
    have hh := hz.2.2
    unfold valG at hh
    push_cast
    linarith

private lemma loss_bound {u X Q p r t : ℚ} (hu : 3 / 2 ≤ u) (hx : u < X)
    (hp : p * u ≤ u - 1 / 2) (hr : 0 ≤ r) (hr' : r ≤ Q)
    (hv : X - Q ≤ 2 * u * (1 - p)) (ht : -1 / 2 ≤ t) (ht' : t ≤ 1 / 2) :
    0 ≤ Q / 2 + (u - 1 / 2) - p * u + t * (-1 * r + (X - u)) := by
  rcases le_total r (X - u) with h | h
  · nlinarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)]
  nlinarith [mul_le_mul_of_nonpos_right ht' (sub_nonpos.mpr h)]

-- A large fractional clique alone can supply a dense set. Otherwise use the tangent
-- to the quadratic mass term in full_edges to control the loss from rounding.
private lemma ready {G : SimpleGraph V} {u p : ℚ} {x : V → ℚ} {near : Prop}
    (hu : 3 / 2 ≤ u) (hp : p * u ≤ u - 1 / 2)
    (hx : Valid G 1 (-u) (-(p * u)) u x)
    (hc : ∀ i ∈ frac x, ∀ j ∈ frac x, i ≠ j → G.Adj i j)
    (hv : near → mass x - sq x ≤ 2 * u * (1 - p)) : Ready G u x near := by
  by_cases hq : 2 * u < part x
  · exact ready_big hu hx.1 hc hq
  obtain ⟨hb, hm, he⟩ := hx
  unfold valG at he
  let L := mass x ^ 2 / 2 - (u - 1 / 2)
  let c := L + sq x / 2 + (u - 1 / 2) - p * u
  have hl : L ≤ c := by unfold c; linarith [sq_nn x]
  refine ⟨-1, mass x - u, c, ⟨hb, by linarith, ?_⟩, ?_, ?_⟩
  · unfold c L valG
    linarith [full_edges G x]
  · intro z hz hz'
    apply le_trans _ hl
    unfold valG L
    rw [hz']
    nlinarith [edges_nn Gᶜ hz, sq_nonneg (mass x - 1)]
  intro z hz hf i
  refine ⟨-1 * row Gᶜ z i + (mass x - u), fun h => (hq h).elim, ?_⟩
  intro t B ht _ hi hB hdir
  refine ⟨B, tangent_dense (X := mass x) ?_ ?_, fun j hj => by classical simp [ind, hj]⟩
  · rw [← hB, mass_line, mass_ind, card_singleton]
    push_cast
    linarith [hz.2.1]
  rw [← hB, bump]
  change L < _
  rcases hdir with h | ⟨hn, ht1, ht2⟩
  · linarith [hz.2.2]
  by_cases h : t = 0
  · rw [h]
    linarith [hz.2.2]
  obtain ⟨hr, hr'⟩ := row_bound hb hz.1 hf hc (hi h)
  have := loss_bound hu hm hp hr hr' (hv hn) ht1 ht2
  have hh := hz.2.2
  unfold c at hh
  linarith

private lemma integrate {z : V → ℚ} (hz : Box z) {i : V}
    (hi : ∀ j ∈ frac z, j = i) {t : ℚ} (ht : z i + t = 0 ∨ z i + t = 1) :
    ∃ B : Finset V, z + t • ind {i} = ind B := by
  classical
  let w := z + t • ind {i}
  refine ⟨univ.filter (fun j => w j = 1), ?_⟩
  funext j
  have h : w j = 0 ∨ w j = 1 := by
    by_cases hji : j = i
    · subst j
      simpa [w, ind] using ht
    have hn : j ∉ frac z := fun h => hji (hi j h)
    simp only [frac, mem_filter, mem_univ, true_and, not_and] at hn
    rw [show w j = z j by simp [w, ind, hji]]
    rcases (hz j).1.eq_or_lt with h | h
    · exact Or.inl h.symm
    exact Or.inr ((hz j).2.antisymm (le_of_not_gt (hn h)))
  change w j = _
  rcases h with h | h <;> simp [ind, h]

private lemma choose_step {a m n : ℚ} {P : Prop} (ha : 0 ≤ a ∧ a ≤ 1)
    (h : P ∨ m = 0 ∨ n = 0) :
    ∃ t : ℚ, -1 < t ∧ t < 1 ∧ (t ≠ 0 → 0 < a ∧ a < 1) ∧
      (a + t = 0 ∨ a + t = 1) ∧ (0 ≤ t * m ∨ P ∧ -1 / 2 ≤ t ∧ t ≤ 1 / 2) ∧
      (0 ≤ -t * n ∨ P ∧ -1 / 2 ≤ -t ∧ -t ≤ 1 / 2) := by
  by_cases ha' : 0 < a ∧ a < 1
  · have down : (m ≤ 0 ∧ 0 ≤ n) ∨ (P ∧ a ≤ 1 / 2) ∨
        (0 ≤ m ∧ n ≤ 0) ∨ (P ∧ 1 / 2 ≤ a) := by
      rcases h with h | h | h
      · rcases le_total a (1 / 2) with l | l
        · exact Or.inr (Or.inl ⟨h, l⟩)
        exact Or.inr (Or.inr (Or.inr ⟨h, l⟩))
      · subst m
        rcases le_total 0 n with l | l
        · exact Or.inl ⟨le_rfl, l⟩
        exact Or.inr (Or.inr (Or.inl ⟨le_rfl, l⟩))
      · subst n
        rcases le_total m 0 with l | l
        · exact Or.inl ⟨l,le_rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨l,le_rfl⟩))
    rcases down with h | h | h | h
    · exact ⟨-a, by linarith, by linarith, fun _ => ha', Or.inl (by ring),
        Or.inl (by nlinarith [h.1]), Or.inl (by nlinarith [h.2])⟩
    · exact ⟨-a, by linarith, by linarith, fun _ => ha', Or.inl (by ring),
        Or.inr ⟨h.1, by linarith [h.2], by linarith⟩, Or.inr ⟨h.1, by linarith, by linarith [h.2]⟩⟩
    · exact ⟨1 - a, by linarith, by linarith, fun _ => ha', Or.inr (by ring),
        Or.inl (by nlinarith [h.1]), Or.inl (by nlinarith [h.2])⟩
    exact ⟨1 - a, by linarith, by linarith, fun _ => ha', Or.inr (by ring),
      Or.inr ⟨h.1, by linarith, by linarith [h.2]⟩, Or.inr ⟨h.1, by linarith [h.2], by linarith⟩⟩
  refine ⟨0, by norm_num, by norm_num, by simp, ?_, by simp, by simp⟩
  by_contra! h'
  exact ha' ⟨lt_of_le_of_ne ha.1 (fun e => h'.1 (by linarith)),
    by linarith [lt_of_le_of_ne ha.2 (fun e => h'.2 (by linarith))]⟩

private def Split (G : SimpleGraph V) (A : Finset V) (u v : ℚ) :=
  ∃ B C : Finset V, B ⊆ A ∧ C ⊆ A ∧ Disjoint B C ∧ Dense G u B ∧ Dense G v C

-- Apply the reduction again in the complement. The remaining fractional vertices
-- form a clique in both graphs, so at most one coordinate still needs rounding.
private lemma finish_split {G : SimpleGraph V} {u v : ℚ} {x y : V → ℚ} {A : Finset V}
    (ha : A.Nonempty) (hs : x + y = ind A)
    (hc : ∀ i ∈ frac x, ∀ j ∈ frac x, i ≠ j → G.Adj i j)
    (rx : Ready G u x (part x ≤ 2 * u ∧ part y ≤ 2 * v))
    (ry : Ready G v y (part x ≤ 2 * u ∧ part y ≤ 2 * v)) : Split G A u v := by
  classical
  obtain ⟨_, _, _, hx, bx, fx⟩ := rx
  obtain ⟨_, _, _, hy, by', fy⟩ := ry
  obtain ⟨z, w, hs', hz, hw, hf, hcl⟩ := reduce hs hx hy bx by'
  have hf' (i : V) (hi : i ∉ frac y) : w i = y i :=
    fixed hs hs' (hf i (by rwa [frac_pair hs hx.1 hy.1]))
  have sub := stable_frac hf
  obtain ⟨i, hi, ho⟩ : ∃ i ∈ A, ∀ j ∈ frac z, j = i := by
    by_cases h : (frac z).Nonempty
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, frac_subset hs' hw.1 hi, fun j hj => Classical.byContradiction
        fun hne => (hcl j hj i hi hne).2 (hc j (sub hj) i (sub hi) hne)⟩
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, hi, fun j hj => (h ⟨j, hj⟩).elim⟩
  obtain ⟨m, hm, fm⟩ := fx z hz hf i
  obtain ⟨n, hn, fn⟩ := fy w hw hf' i
  obtain ⟨t, ht, ht', hti, hz0, md, nd⟩ := choose_step (m := m) (n := n)
    (P := part x ≤ 2 * u ∧ part y ≤ 2 * v) (hz.1 i) (by
      by_cases h : part x ≤ 2 * u
      · rcases le_or_gt (part y) (2 * v) with l | l
        · exact Or.inl ⟨h, l⟩
        exact Or.inr (Or.inr (hn l))
      exact Or.inr (Or.inl (hm (lt_of_not_ge h))))
  have hif (h : t ≠ 0) : i ∈ frac x := sub (mem_filter.mpr ⟨mem_univ _, hti h⟩)
  obtain ⟨B, hb⟩ := integrate hz.1 ho hz0
  have hw0 := congrFun hs' i
  rw [Pi.add_apply, ind, ite_eq_left hi] at hw0
  obtain ⟨C, hC⟩ := integrate hw.1 (i := i) (t := -t)
    (by rwa [← frac_pair hs' hz.1 hw.1]) (by
      rcases hz0 with h | h
      · exact Or.inr (by linarith)
      exact Or.inl (by linarith))
  obtain ⟨U, hu, hU⟩ := fm t B ht ht' hif hb md
  obtain ⟨W, hv, hW⟩ := fn (-t) C (by linarith) (by linarith) (fun h => by
    rw [← frac_pair hs hx.1 hy.1]; exact hif (neg_ne_zero.mp h)) hC nd
  have he (j : V) : ind B j + ind C j = ind A j := by
    rw [← hb, ← hC, ← hs']
    simp
    ring
  refine ⟨U, W, ?_, ?_, disjoint_left.mpr ?_, hu, hv⟩
  · intro j hj
    by_contra h
    have e := he j
    rw [hU j hj, show ind A j = 0 by simp [ind, h]] at e
    linarith [(box_ind C j).1]
  · intro j hj
    by_contra h
    have e := he j
    rw [hW j hj, show ind A j = 0 by simp [ind, h]] at e
    linarith [(box_ind B j).1]
  intro j hj hj'
  linarith [he j, hU j hj, hW j hj', (box_ind A j).2]

-- Start with the same fractional split at every vertex, in the ratio u to v.
private lemma split_dense {G : SimpleGraph V} {u v : ℚ} {A : Finset V}
    (hu : 3 / 2 ≤ u) (hv : 3 / 2 ≤ v) (h : Dense G (u + v + 1 / 2) A) :
    Split G A u v := by
  classical
  let p := u / (u + v)
  let q := v / (u + v)
  have hd : 3 ≤ u + v := by linarith
  have hd' : 0 < u + v := by linarith
  have hp : 0 < p := div_pos (by linarith) hd'
  have hq : 0 < q := div_pos (by linarith) hd'
  have ep : p * (u + v) = u := div_mul_cancel₀ _ hd'.ne'
  have eq : q * (u + v) = v := div_mul_cancel₀ _ hd'.ne'
  have es : p + q = 1 := by unfold p q; rw [← add_div, div_self hd'.ne']
  have hs : p • ind A + q • ind A = ind A := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_mul, es, one_mul]
  obtain ⟨x, y, hxy, hx, hy, _, hc⟩ := reduce hs (initial hp (by linarith) ep h)
    (initial hq (by linarith) eq h) (barrier hu hd hp ep) (barrier hv hd hq eq)
  apply finish_split h.1 hxy hc
  · refine ready hu ?_ hx hc (fun hn => variance hx.1 hy.1 hxy ep hn.1 hn.2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),
      mul_le_mul_of_nonneg_left hv hp.le, mul_le_mul_of_nonneg_left hu hq.le]
  · refine ready hv ?_ hy ?_ (fun hn => variance hy.1 hx.1 ((add_comm y x).trans hxy)
      (by rw [add_comm]; exact eq) hn.2 hn.1)
    · nlinarith [mul_le_mul_of_nonneg_left hv hp.le, mul_le_mul_of_nonneg_left hu hq.le]
    rwa [← frac_pair hxy hx.1 hy.1]

-- Index a path by its first n positions so that reversing a prefix only changes f.
private structure Chain (G : SimpleGraph V) (A : Finset V) (f : ℕ → V) (n : ℕ) : Prop where
  mem : ∀ i, i < n → f i ∈ A
  inj : ∀ i j, i < n → j < n → f i = f j → i = j
  adj : ∀ i, i + 1 < n → G.Adj (f i) (f (i + 1))

omit [Fintype V] in
private lemma Chain.size [DecidableEq V] {G : SimpleGraph V} {A : Finset V} {f : ℕ → V} {n : ℕ}
    (h : Chain G A f n) : ((range n).image f).card = n := by
  classical
  rw [card_image_of_injOn, card_range]
  exact fun i hi j hj => h.inj i j (mem_range.mp hi) (mem_range.mp hj)

omit [Fintype V] in
private lemma longest (G : SimpleGraph V) {A : Finset V} (ha : A.Nonempty) :
    ∃ (n : ℕ) (f : ℕ → V), 0 < n ∧ Chain G A f n ∧
      ∀ g, Chain G A g n → ∀ v ∈ A, G.Adj (g 0) v → ∃ i < n, g i = v := by
  classical
  let S := (range (A.card + 1)).filter fun n => ∃ f, Chain G A f n
  obtain ⟨x, hx⟩ := id ha
  have hs : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by have := ha.card_pos; omega),
    fun _ => x, fun _ _ => hx, fun i j hi hj _ => by omega, fun i hi => by omega⟩
  let n := S.max' ⟨1, hs⟩
  obtain ⟨f, hf⟩ := (mem_filter.mp (show n ∈ S from max'_mem _ _)).2
  refine ⟨n, f, le_max' S 1 hs, hf, ?_⟩
  intro g hg v hv e
  by_contra! h
  let p := fun i : ℕ => if i = 0 then v else g (i - 1)
  have hp : Chain G A p (n + 1) := by
    constructor
    · intro i hi
      unfold p
      split
      · exact hv
      exact hg.mem _ (by omega)
    · intro i j hi hj eq
      unfold p at eq
      split at eq <;> split at eq
      · omega
      · exact (h _ (by omega) eq.symm).elim
      · exact (h _ (by omega) eq).elim
      have := hg.inj _ _ (by omega) (by omega) eq
      omega
    · intro i hi
      cases i with
      | zero => simpa [p] using e.symm
      | succ i => simpa [p] using hg.adj i (by omega)
  have hle : n + 1 ≤ A.card := by
    rw [← hp.size]
    exact card_le_card (image_subset_iff.mpr fun i hi => hp.mem i (mem_range.mp hi))
  have hh : n + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), p, hp⟩
  exact Nat.not_succ_le_self n (le_max' S _ hh)

omit [Fintype V] in
private lemma rotate {G : SimpleGraph V} {A : Finset V} {f : ℕ → V} {n r : ℕ}
    (h : Chain G A f n) (hr : r + 1 < n) (e : G.Adj (f 0) (f (r + 1))) :
    Chain G A (fun i => if i ≤ r then f (r - i) else f i) n := by
  constructor
  · intro i hi
    split <;> exact h.mem _ (by omega)
  · intro i j hi hj eq
    split at eq <;> split at eq <;>
      have := h.inj _ _ (by omega) (by omega) eq <;> omega
  · intro i hi
    split
    next h1 =>
      split
      next h2 =>
        rw [show r - i = r - (i + 1) + 1 by omega]
        exact (h.adj _ (by omega)).symm
      next h2 =>
        rw [show i = r by omega, Nat.sub_self]
        exact e
    next h1 =>
      rw [ite_eq_right (by omega)]
      exact h.adj i hi

private lemma row_ind (G : SimpleGraph V) (A : Finset V) (i : V) [DecidableRel G.Adj] :
    row G (ind A) i = (A.filter (G.Adj i)).card := by
  classical
  have eq (S : Finset V) : (∑ j, if j ∈ S then (1 : ℚ) else 0) = S.card := by simp
  rw [← eq (A.filter (G.Adj i))]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j <;> simp [ind, h]

private lemma edge_bound (G : SimpleGraph V) (A : Finset V) :
    2 * edges G (ind A) ≤ A.card * (A.card - 1 : ℚ) := by
  have h := full_edges G (ind A)
  rw [sq_ind, mass_ind] at h
  linarith [edges_nn Gᶜ (box_ind A)]

private lemma removed {A B : Finset V} [DecidableEq V] (G : SimpleGraph V) (h : B ⊆ A) :
    edges G (ind A) = edges G (ind (A \ B)) + edges G (ind B) +
      ∑ i ∈ B, row G (ind (A \ B)) i := by
  classical
  have e : ind A = ind (A \ B) + (1 : ℚ) • ind B := by
    funext i
    by_cases hi : i ∈ B
    · simp [ind, hi, h hi]
    simp [ind, hi]
  have ep : prodG G (ind B) (ind (A \ B)) = ∑ i ∈ B, row G (ind (A \ B)) i := by
    simp [prodG, ind, ite_mul]
  unfold edges
  rw [e, prod_line, prod_sym G (ind (A \ B)), prod_line, prod_sym G (ind B) (_ + _),
    prod_line, prod_sym G (ind (A \ B)) (ind B), ep]
  ring

private def cost (k : ℕ) : ℚ := 2 * (k : ℚ) / 3 - 1 / 2

private lemma incident {G : SimpleGraph V} [DecidableEq V] {A B P : Finset V}
    (hb : B ⊆ A) (hp : B ⊆ P)
    (hc : ∀ i ∈ B, ∀ j ∈ A, G.Adj i j → j ∈ P) :
    edges G (ind A) ≤ edges G (ind (A \ B)) +
      B.card * ((P.card : ℚ) - (B.card + 1 : ℚ) / 2) := by
  classical
  have hsum : (∑ i ∈ B, row G (ind (A \ B)) i) ≤
      ∑ _i ∈ B, ((P \ B).card : ℚ) := by
    refine sum_le_sum fun i hi => ?_
    rw [row_ind]
    norm_cast
    apply card_le_card
    intro j hj
    obtain ⟨hj', he⟩ := mem_filter.mp hj
    exact mem_sdiff.mpr ⟨hc i hi j (mem_sdiff.mp hj').1 he, (mem_sdiff.mp hj').2⟩
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hp, Nat.cast_sub (card_le_card hp)] at hsum
  rw [removed G hb]
  linarith [edge_bound G B]

private lemma minimal_dense {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hk : 3 ≤ k) (hs : Dense G (cost k) S) :
    ∃ A ⊆ S, Dense G (cost k) A ∧ k ≤ A.card ∧
      ∀ B : Finset V, B ⊂ A → B.Nonempty →
        edges G (ind B) ≤ (cost k - 1 / 2) * (B.card - 1 : ℚ) := by
  classical
  obtain ⟨A, ha, hm⟩ := exists_min_image
    (S.powerset.filter (Dense G (cost k))) card
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hs⟩⟩
  obtain ⟨has, hd⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp has
  refine ⟨A, sub, hd, ?_, ?_⟩
  · have hpos : (1 : ℚ) ≤ A.card := by exact_mod_cast hd.1.card_pos
    have h := hd.2
    unfold cost at h
    by_contra! hlt
    have h1 : (A.card : ℚ) < k := by exact_mod_cast hlt
    have h2 : (3 : ℚ) ≤ k := by exact_mod_cast hk
    have h3 : (A.card : ℚ) ≤ 2 * (2 * (k : ℚ) / 3 - 1) := by
      have : (A.card : ℚ) + 1 ≤ k := by exact_mod_cast hlt
      linarith
    nlinarith [edge_bound G A, mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hpos)]
  · intro B hb hn
    by_contra! h
    exact (card_lt_card hb).not_ge (hm B (mem_filter.mpr
      ⟨mem_powerset.mpr (hb.1.trans sub), hn, h⟩))

private lemma local_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {k : ℕ} (hk : 3 ≤ k) (ha : k ≤ A.card) (hd : Dense G (cost k) A)
    (hm : ∀ B : Finset V, B ⊂ A → B.Nonempty →
      edges G (ind B) ≤ (cost k - 1 / 2) * (B.card - 1 : ℚ)) (i : V) (hi : i ∈ A) :
    cost k - 1 / 2 < ((A.filter (G.Adj i)).card : ℚ) := by
  classical
  have hsub : ({i} : Finset V) ⊆ A := singleton_subset_iff.mpr hi
  have hc : (A \ {i}).card + 1 = A.card := by
    rw [card_sdiff_of_subset hsub, card_singleton]
    omega
  have hn : (A \ {i}).Nonempty := card_pos.mp (by omega)
  have h1 := hm _ ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hi)).2 (mem_singleton_self _)⟩ hn
  have h2 := removed G hsub
  rw [sum_singleton, row_ind] at h2
  have h3 := edge_bound G {i}
  rw [card_singleton] at h3
  have h4 : (((A \ {i}).filter (G.Adj i)).card : ℚ) ≤ (A.filter (G.Adj i)).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
  have he : (A.card : ℚ) = (A \ {i}).card + (1 : ℚ) := by exact_mod_cast hc.symm
  have h5 := hd.2
  rw [he] at h5
  push_cast at h3
  linarith

private structure Circuit (G : SimpleGraph V) (A : Finset V) (f : ℕ → V) (n : ℕ) : Prop where
  path : Chain G A f n
  close : G.Adj (f 0) (f (n - 1))

omit [Fintype V] in
private lemma Chain.closeAt {G : SimpleGraph V} {A : Finset V} {f : ℕ → V} {n j : ℕ}
    (h : Chain G A f n) (hj : j < n) (e : G.Adj (f 0) (f j)) :
    Circuit G A f (j + 1) :=
  ⟨⟨fun i hi => h.mem i (by omega), fun a b ha hb => h.inj a b (by omega) (by omega),
    fun i hi => h.adj i (by omega)⟩, e⟩

-- Without a long cycle, all neighbors of a possible start are in the first k - 1
-- positions. Rotating at a neighbor preserves this prefix as a set.
omit [Fintype V] in
private lemma many_starts {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {k : ℕ}
    (hk : 3 ≤ k) (ha : A.Nonempty) (h : ∀ m, k ≤ m → ∀ f, ¬Circuit G A f m) :
    ∃ (x : V) (B P : Finset V), x ∈ A ∧ B ⊆ A ∧ B ⊆ P ∧ P.card < k ∧
      (A.filter (G.Adj x)).card ≤ B.card ∧
      ∀ i ∈ B, ∀ j ∈ A, G.Adj i j → j ∈ P := by
  classical
  obtain ⟨n, f, hn, hf, hmax⟩ := longest G ha
  have early (g : ℕ → V) (hg : Chain G A g n) (v : V) (hv : v ∈ A)
      (e : G.Adj (g 0) v) : ∃ j < k - 1, g j = v := by
    obtain ⟨j, hj, rfl⟩ := hmax g hg v hv e
    have : ¬k ≤ j + 1 := fun hl => h _ hl _ (hg.closeAt hj e)
    exact ⟨j, by omega, rfl⟩
  let I := (range n).filter fun i => i + 1 < n ∧ G.Adj (f 0) (f (i + 1))
  let P := (range (k - 1)).image f
  have short (i : ℕ) (hi : i ∈ I) : i < k - 1 := by
    obtain ⟨_, hi', e⟩ := mem_filter.mp hi
    have : ¬k ≤ i + 1 + 1 := fun hl => h _ hl _ (hf.closeAt hi' e)
    omega
  refine ⟨f 0, I.image f, P, hf.mem _ hn, ?_, ?_, ?_, ?_, ?_⟩
  · exact image_subset_iff.mpr fun i hi => hf.mem i (mem_range.mp (mem_filter.mp hi).1)
  · exact image_subset_iff.mpr fun i hi => mem_image_of_mem f (mem_range.mpr (short i hi))
  · exact lt_of_le_of_lt (card_image_le.trans_eq (card_range _)) (by omega)
  · rw [card_image_of_injOn (fun i hi j hj => hf.inj i j
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1))]
    apply le_trans _ (card_image_le (f := fun i => f (i + 1)) (s := I))
    apply card_le_card
    intro v hv
    obtain ⟨hv', e⟩ := mem_filter.mp hv
    obtain ⟨i, hi, rfl⟩ := hmax f hf v hv' e
    cases i with
    | zero => exact (e.ne rfl).elim
    | succ i => exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hi, e⟩, rfl⟩
  · intro v hv w hw e
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨_, hi', he⟩ := mem_filter.mp hi
    have hg := rotate hf hi' he
    obtain ⟨j, hj, rfl⟩ := early _ hg w hw (by simpa using e)
    split
    · exact mem_image_of_mem f (mem_range.mpr (by have := short i hi; omega))
    exact mem_image_of_mem f (mem_range.mpr hj)

-- In a minimal dense set, deleting the possible starts must remove more than
-- (2k/3 - 1) edges per deleted vertex. Counting their edges in the prefix rules this out.
private lemma long_cycle {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hk : 3 ≤ k) (hs : Dense G (cost k) S) :
    ∃ m, k ≤ m ∧ ∃ f, Circuit G S f m := by
  classical
  obtain ⟨A, ha, hd, hsize, hm⟩ := minimal_dense hk hs
  by_contra! hn
  obtain ⟨x, B, P, hx, hb, hp, hpk, hdeg, he⟩ :=
    many_starts (G := G) hk hd.1 fun m hm f hf =>
      hn m hm f ⟨⟨fun i hi => ha (hf.path.mem i hi), hf.path.inj, hf.path.adj⟩, hf.close⟩
  have hdg : cost k - 1 / 2 < B.card :=
    (local_degree hk hsize hd hm x hx).trans_le (by exact_mod_cast hdeg)
  have hpos : 0 < (B.card : ℚ) := by
    have h : (3 : ℚ) ≤ k := by exact_mod_cast hk
    unfold cost at hdg
    linarith
  have hb' : B.card < A.card := (card_le_card hp).trans_lt (hpk.trans_le hsize)
  have hc : (A \ B).card + B.card = A.card := by rw [card_sdiff_of_subset hb]; omega
  have hbpos : 0 < B.card := by exact_mod_cast hpos
  have hsmall := hm (A \ B) ⟨sdiff_subset, fun h => by have := card_le_card h; omega⟩
    (card_pos.mp (by omega))
  have hlim : (P.card : ℚ) - (B.card + 1 : ℚ) / 2 ≤ cost k - 1 / 2 := by
    have : (P.card : ℚ) + 1 ≤ k := by exact_mod_cast hpk
    unfold cost at hdg ⊢
    linarith
  have eq : (A.card : ℚ) = (A \ B).card + (B.card : ℚ) := by exact_mod_cast hc.symm
  have hd' := hd.2
  rw [eq] at hd'
  linarith [incident hb hp he, mul_le_mul_of_nonneg_left hlim hpos.le]

-- Each nonempty neighbor-closed part of the target contains a whole cycle.
private def ClosedPart (H : SimpleGraph V) (T : Finset V) :=
  ∀ u ∈ T, ∀ v, H.Adj u v → v ∈ T

private lemma target_cycle {H : SimpleGraph V} [DecidableRel H.Adj]
    (hd : ∀ v, H.degree v = 2) {T : Finset V} (ht : T.Nonempty) (hc : ClosedPart H T) :
    ∃ k, 3 ≤ k ∧ ∃ f, Circuit H T f k := by
  classical
  obtain ⟨n, f, hn, hf, hmax⟩ := longest H ht
  obtain ⟨v, hv, hne⟩ := exists_mem_ne
    (s := H.neighborFinset (f 0)) (by rw [card_neighborFinset_eq_degree, hd]; decide) (f 1)
  have e := (H.mem_neighborFinset _ _).mp hv
  obtain ⟨i, hi, rfl⟩ := hmax f hf v (hc _ (hf.mem 0 hn) _ e) e
  have : i ≠ 0 := fun h => e.ne (congrArg f h.symm)
  have : i ≠ 1 := fun h => hne (congrArg f h)
  exact ⟨i + 1, by omega, f, hf.closeAt hi e⟩

private def Follows (k i j : ℕ) : Prop := i + 1 = j ∨ i + 1 = k ∧ j = 0

omit [Fintype V] in
private lemma Circuit.next {H : SimpleGraph V} {T : Finset V} {k i j : ℕ} {f : ℕ → V}
    (hf : Circuit H T f k) (hj : j < k) (h : Follows k i j) : H.Adj (f i) (f j) := by
  rcases h with rfl | ⟨hi, rfl⟩
  · exact hf.path.adj i hj
  rw [show i = k - 1 by omega]
  exact hf.close.symm

private lemma cycle_neighbors {H : SimpleGraph V} [DecidableRel H.Adj]
    (hd : ∀ v, H.degree v = 2) {T : Finset V} {k : ℕ} (hk : 3 ≤ k) {f : ℕ → V}
    (hf : Circuit H T f k) {i : ℕ} (hi : i < k) {v : V} (e : H.Adj (f i) v) :
    ∃ j < k, f j = v ∧ (Follows k i j ∨ Follows k j i) := by
  classical
  let a := if i = 0 then k - 1 else i - 1
  let b := if i + 1 = k then 0 else i + 1
  have ha : a < k := by unfold a; split <;> omega
  have hb : b < k := by unfold b; split <;> omega
  have hne : f a ≠ f b := by
    intro h
    have eq := hf.path.inj _ _ ha hb h
    unfold a b at eq
    split at eq <;> split at eq <;> omega
  have hleft : Follows k a i := by unfold Follows a; split <;> omega
  have hright : Follows k i b := by unfold Follows b; split <;> omega
  have eq : ({f a, f b} : Finset V) = H.neighborFinset (f i) := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ((H.mem_neighborFinset _ _).mpr (hf.next hi hleft).symm)
        (singleton_subset_iff.mpr ((H.mem_neighborFinset _ _).mpr (hf.next hb hright)))
    rw [card_neighborFinset_eq_degree, hd, card_pair hne]
  have hv := (H.mem_neighborFinset _ _).mpr e
  rw [← eq, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨a, ha, rfl, Or.inr hleft⟩
  exact ⟨b, hb, rfl, Or.inl hright⟩

private lemma cycle_closed [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hd : ∀ v, H.degree v = 2) {T : Finset V} {k : ℕ} (hk : 3 ≤ k) {f : ℕ → V}
    (hf : Circuit H T f k) : ClosedPart H ((range k).image f) := by
  intro u hu v e
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  obtain ⟨j, hj, rfl, _⟩ := cycle_neighbors hd hk hf (mem_range.mp hi) e
  exact mem_image_of_mem _ (mem_range.mpr hj)

-- Contract the surplus vertices of an m-cycle into the last of k branches.
private def block [DecidableEq V] (f : ℕ → V) (m k i : ℕ) :=
  ((range m).filter fun j => min j (k - 1) = i).image f

omit [Fintype V] in
private lemma block_mem [DecidableEq V] {f : ℕ → V} {m k i : ℕ} {v : V} :
    v ∈ block f m k i ↔ ∃ j < m, min j (k - 1) = i ∧ f j = v := by
  simp only [block, mem_image, mem_filter, mem_range, and_assoc]

omit [Fintype V] in
private lemma block_start [DecidableEq V] (f : ℕ → V) {m k i : ℕ} (hm : k ≤ m) (hi : i < k) :
    f i ∈ block f m k i :=
  block_mem.mpr ⟨i, hi.trans_le hm, min_eq_left (by omega), rfl⟩

omit [Fintype V] in
private lemma block_connected [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {f : ℕ → V} {m k i : ℕ} (hf : Chain G S f m) (hm : k ≤ m) (hi : i < k) :
    (G.induce (block f m k i : Set V)).Connected := by
  let U : Set V := block f m k i
  let x : U := ⟨f i, block_start f hm hi⟩
  have reach (j : ℕ) (hj : j < m) (he : min j (k - 1) = i) :
      (G.induce U).Reachable x ⟨f j, block_mem.mpr ⟨j, hj, he, rfl⟩⟩ := by
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst i
      exact Reachable.refl _
    | succ j ih =>
      by_cases h : j + 1 = i
      · have eq : (⟨f (j + 1), block_mem.mpr ⟨j + 1, hj, he, rfl⟩⟩ : U) = x :=
          Subtype.ext (congrArg f h)
        rw [eq]
      have hj' : j < m := by omega
      have he' : min j (k - 1) = i := by omega
      have e : (G.induce U).Adj ⟨f j, block_mem.mpr ⟨j, hj', he', rfl⟩⟩
          ⟨f (j + 1), block_mem.mpr ⟨j + 1, hj, he, rfl⟩⟩ := hf.adj j hj
      exact (ih hj' he').trans e.reachable
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨x, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨j, hj, he, rfl⟩ := block_mem.mp hy
  exact reach j hj he

private def Joined (G : SimpleGraph V) (B C : Finset V) :=
  ∃ x ∈ B, ∃ y ∈ C, G.Adj x y

omit [Fintype V] in
private lemma Joined.symm {G : SimpleGraph V} {B C : Finset V} (h : Joined G B C) :
    Joined G C B := by
  obtain ⟨x, hx, y, hy, e⟩ := h
  exact ⟨y, hy, x, hx, e.symm⟩

omit [Fintype V] in
private lemma block_edge [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {f : ℕ → V} {m k i j : ℕ} (hf : Circuit G S f m) (hm : k ≤ m) (hi : i < k)
    (hj : j < k) (he : Follows k i j) : Joined G (block f m k i) (block f m k j) := by
  rcases he with rfl | ⟨hi', rfl⟩
  · exact ⟨_, block_start f hm hi, _, block_start f hm hj, hf.path.adj _ (hj.trans_le hm)⟩
  exact ⟨f (m - 1), block_mem.mpr ⟨m - 1, by omega, by omega, rfl⟩,
    _, block_start f hm hj, hf.close.symm⟩

variable {W : Type} [Fintype W]

-- A partial minor model on T, with all its branches inside S.
private def Models (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset V) (T : Finset W) :=
  ∃ b : W → Finset V,
    (∀ u ∈ T, b u ⊆ S ∧ (b u).Nonempty ∧ (G.induce (b u : Set V)).Connected) ∧
    (∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (b u) (b v)) ∧
    ∀ u ∈ T, ∀ v ∈ T, H.Adj u v → Joined G (b u) (b v)

private lemma cycle_model [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel H.Adj] (hd : ∀ v, H.degree v = 2)
    {T : Finset W} {k : ℕ} (hk : 3 ≤ k) {f : ℕ → W} (hf : Circuit H T f k)
    {S : Finset V} (hs : Dense G (cost k) S) : Models G H S ((range k).image f) := by
  classical
  obtain ⟨m, hm, g, hg⟩ := long_cycle hk hs
  let U := (range k).image f
  let b (u : W) := if hu : u ∈ U then block g m k (mem_image.mp hu).choose else ∅
  have eq (i : ℕ) (hi : i < k) : b (f i) = block g m k i := by
    have hu : f i ∈ U := mem_image_of_mem _ (mem_range.mpr hi)
    have hv := (mem_image.mp hu).choose_spec
    unfold b
    rw [dite_eq_left hu, hf.path.inj _ i (mem_range.mp hv.1) hi hv.2]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    have hi' := mem_range.mp hi
    rw [eq i hi']
    refine ⟨?_, ⟨g i, block_start g hm hi'⟩, block_connected hg.path hm hi'⟩
    intro x hx
    obtain ⟨j, hj, _, rfl⟩ := block_mem.mp hx
    exact hg.path.mem _ hj
  · intro u hu v hv hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    rw [eq i (mem_range.mp hi), eq j (mem_range.mp hj)]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, ea, rfl⟩ := block_mem.mp hx
    obtain ⟨c, hc, ec, e⟩ := block_mem.mp hy
    have : c = a := hg.path.inj c a hc ha e
    exact hne (congrArg f (by omega))
  intro u hu v _ e
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  have hi' := mem_range.mp hi
  obtain ⟨j, hj, rfl, he⟩ := cycle_neighbors hd hk hf hi' e
  rw [eq i hi', eq j hj]
  rcases he with h | h
  · exact block_edge hg hm hi' hj h
  exact (block_edge hg hm hj hi' h).symm

omit [Fintype V] [Fintype W] in
private lemma merge_models [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {S A B : Finset V} {T U : Finset W}
    (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B) (hc : ClosedPart H U)
    (h₁ : Models G H A U) (h₂ : Models G H B (T \ U)) : Models G H S T := by
  obtain ⟨a, sa, da, ea⟩ := h₁
  obtain ⟨b, sb, db, eb⟩ := h₂
  refine ⟨fun u => if u ∈ U then a u else b u, ?_, ?_, ?_⟩ <;> dsimp only
  · intro u hu
    by_cases h : u ∈ U
    · rw [ite_eq_left h]
      exact ⟨(sa u h).1.trans ha, (sa u h).2⟩
    rw [ite_eq_right h]
    have hu' := mem_sdiff.mpr ⟨hu, h⟩
    exact ⟨(sb u hu').1.trans hb, (sb u hu').2⟩
  · intro u hu v hv hne
    by_cases h : u ∈ U
    · rw [ite_eq_left h]
      by_cases h' : v ∈ U
      · rw [ite_eq_left h']
        exact da u h v h' hne
      rw [ite_eq_right h']
      exact hd.mono (sa u h).1 (sb v (mem_sdiff.mpr ⟨hv, h'⟩)).1
    rw [ite_eq_right h]
    have hu' := mem_sdiff.mpr ⟨hu, h⟩
    by_cases h' : v ∈ U
    · rw [ite_eq_left h']
      exact hd.symm.mono (sb u hu').1 (sa v h').1
    rw [ite_eq_right h']
    exact db u hu' v (mem_sdiff.mpr ⟨hv, h'⟩) hne
  intro u hu v hv e
  by_cases h : u ∈ U
  · have h' := hc u h v e
    rw [ite_eq_left h, ite_eq_left h']
    exact ea u h v h' e
  have h' : v ∉ U := fun h' => h (hc v h' u e.symm)
  rw [ite_eq_right h, ite_eq_right h']
  exact eb u (mem_sdiff.mpr ⟨hu, h⟩) v (mem_sdiff.mpr ⟨hv, h'⟩) e

private lemma cost_lower {k : ℕ} (hk : 3 ≤ k) : 3 / 2 ≤ cost k := by
  have : (3 : ℚ) ≤ k := by exact_mod_cast hk
  unfold cost
  linarith

private lemma part_size {H : SimpleGraph W} [DecidableRel H.Adj]
    (hd : ∀ v, H.degree v = 2) {T : Finset W} (ht : T.Nonempty) (hc : ClosedPart H T) :
    3 ≤ T.card := by
  classical
  obtain ⟨r, hr, g, hg⟩ := target_cycle hd ht hc
  apply hr.trans
  rw [← hg.path.size]
  exact card_le_card (image_subset_iff.mpr fun i hi => hg.path.mem i (mem_range.mp hi))

-- The half-unit in the splitting bound is exactly the correction in cost.
private lemma model_of_dense {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hd : ∀ v, H.degree v = 2) {T : Finset W} (ht : T.Nonempty) (hc : ClosedPart H T)
    {S : Finset V} (hs : Dense G (cost T.card) S) : Models G H S T := by
  classical
  obtain ⟨k, hk, f, hf⟩ := target_cycle hd ht hc
  let U := (range k).image f
  have hu : U ⊆ T :=
    image_subset_iff.mpr fun i hi => hf.path.mem i (mem_range.mp hi)
  have size : U.card = k := hf.path.size
  have hu' : ClosedPart H U := cycle_closed hd hk hf
  by_cases eq : U = T
  · have he : T.card = k := eq ▸ size
    rw [he] at hs
    rw [← eq]
    exact cycle_model hd hk hf hs
  have hlt : U.card < T.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu, eq⟩)
  have hsum : (T \ U).card + k = T.card := by
    rw [card_sdiff_of_subset hu]
    omega
  have hne : (T \ U).Nonempty := card_pos.mp (by omega)
  have hclosed : ClosedPart H (T \ U) := by
    intro x hx y e
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hc x hx y e, fun hy => hx' (hu' y hy x e.symm)⟩
  have hr := part_size hd hne hclosed
  have he : cost T.card = cost k + cost (T \ U).card + 1 / 2 := by
    rw [← hsum]
    unfold cost
    push_cast
    ring
  rw [he] at hs
  obtain ⟨A, B, ha, hb, hab, sa, sb⟩ := split_dense (cost_lower hk) (cost_lower hr) hs
  exact merge_models ha hb hab hu' (cycle_model hd hk hf sa) (model_of_dense hd hne hclosed sb)
termination_by T.card
decreasing_by
  classical
  change (T \ U).card < T.card
  omega

private lemma univ_dense {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (h : (∑ v, (G.degree v : ℚ)) / Fintype.card V ≥ 4 * (k : ℚ) / 3 - 2) :
    Dense G (cost k) univ := by
  classical
  have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hv : 0 < Fintype.card V := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, div_zero] at h
    linarith
  have hsum : prodG G (ind univ) (ind univ) = ∑ v, (G.degree v : ℚ) := by
    refine sum_congr rfl fun i _ => ?_
    rw [row_ind, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
    simp [ind]
  refine ⟨card_pos.mp (by rwa [card_univ]), ?_⟩
  rw [edges, hsum, card_univ]
  have hdeg := (le_div_iff₀ (show 0 < (Fintype.card V : ℚ) by exact_mod_cast hv)).mp h
  unfold cost
  linarith

end

/--
**Csóka–Lo–Norin–Wu–Yepremyan theorem on 2-regular minors.** For every natural number $t$,
every finite simple graph $G$ whose average degree (the sum of the vertex degrees divided by the
number of vertices, taken to be $0$ when $G$ has no vertices) is at least $4t/3 - 2$ contains
every 2-regular simple graph $H$ on $t$ vertices as a minor: there are nonempty, pairwise
disjoint sets of vertices of $G$, one for each vertex of $H$, each inducing a connected subgraph
of $G$, such that whenever two vertices of $H$ are adjacent, some edge of $G$ joins their sets.

Csoka, Lo, Norin, Wu and Yepremyan proved this, verifying a conjecture of Reed and Wood; the
non-strict threshold follows from the form of their bound in Corollary 8 and Lemma 9.

Source: Endre Csoka, Irene Lo, Sergey Norin, Hehui Wu and Liana
Yepremyan, The extremal function for disconnected minors, Journal of Combinatorial Theory Series
B (2017), arXiv:1509.01185, https://arxiv.org/abs/1509.01185. Moved from
`OpenConjectures/GraphTheory/TwoRegularMinorForcing`.
-/
public theorem conjecture_holds : conjecture := by
  intro t V _ G _ h H _ hd
  by_cases ht : (univ : Finset (Fin t)).Nonempty
  · have hc : ClosedPart H univ := fun _ _ _ _ => mem_univ _
    have hs : Dense G (cost (univ : Finset (Fin t)).card) univ := by
      apply univ_dense (part_size hd ht hc)
      rwa [card_univ, Fintype.card_fin]
    obtain ⟨b, hb, disj, adj⟩ := model_of_dense hd ht hc hs
    exact ⟨b, fun v => (hb v (mem_univ v)).2.1, fun v => (hb v (mem_univ v)).2.2,
      fun u v => disj u (mem_univ u) v (mem_univ v),
      fun u v => adj u (mem_univ u) v (mem_univ v)⟩
  have empty (v : Fin t) : False := ht ⟨v, mem_univ v⟩
  exact ⟨fun _ => ∅, fun v => (empty v).elim, fun v => (empty v).elim,
    fun v => (empty v).elim, fun v => (empty v).elim⟩

end MathlibExt.GraphTheory.TwoRegularMinorForcingWanted
