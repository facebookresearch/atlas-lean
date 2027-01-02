/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PowerCycle.Copies
public import MathlibExt.GraphTheory.PowerCycle.Scales
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Two expansion estimates from the density deficit

Minimality of the order gives a global estimate by deleting a set and comparing the
remaining edges. For the much larger deletions needed locally, penalize the marks and
vertices with many neighbors in the deleted pool. In the maximizing subgraph, copy
all edges meeting a small set before invoking minimality. This last estimate requires
the *closed* neighborhood to miss the marks of the selected pool.
-/

@[expose] public section

-- The counts below compare natural powers with exponents up to 50000.
set_option exponentiation.threshold 50000

open SimpleGraph Finset

namespace MathlibExt.GraphTheory.PowerCycle

universe u
variable {V : Type u} {G : SimpleGraph V} {X Y U C H E T J W : Finset V} {N D n : ℕ} {a : ℝ}

open Classical in
/-- Neighbors of `v` in the finite set `X`. -/
noncomputable def nbr (G : SimpleGraph V) (X : Finset V) (v : V) := X.filter (G.Adj v)

/-- Restricted neighbors are exactly the adjacent vertices in `X`, by `Finset.mem_filter`. -/
@[simp] theorem mem_nbr {u v : V} : u ∈ nbr G X v ↔ u ∈ X ∧ G.Adj v u := by
  classical
  exact mem_filter

/-- All neighbors in `Y` of vertices of `U` lie in `C`. -/
def Covers (G : SimpleGraph V) (Y U C : Finset V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ Y, G.Adj x y → y ∈ C

/-- The bound `D(n - n^a/2)` on ordered adjacent pairs within a set of `n` vertices. -/
def Bound (G : SimpleGraph V) (X : Finset V) (D : ℕ) (a : ℝ) : Prop :=
  (size G X : ℝ) ≤ D * ((X.card : ℝ) - (X.card : ℝ) ^ a / 2)

/-- A violation of the density bound of minimum order among two-colorable graphs
avoiding all powers of two with exponent at least `N`. -/
structure Minimal (G : SimpleGraph V) (X : Finset V) (N D : ℕ) (a : ℝ) : Prop where
  colored : ∃ d : V → Bool, ∀ u v, G.Adj u v → d u ≠ d v
  free : Avoids G N
  bad : ¬ Bound G X D a
  less : ∀ {A : Type u} (F : SimpleGraph A) (S : Finset A) (d : A → Bool),
    (∀ u v, F.Adj u v → d u ≠ d v) → Avoids F N → S.card < X.card → Bound F S D a

/-- For `U ⊆ C ⊆ Y` with `1 ≤ m = |U| ≤ y^2100`, if `C` contains every neighbor
of `U` in `Y` and misses `E`, then `C` has at least `m + 1000 m^0.99` vertices. -/
def Growth (G : SimpleGraph V) (Y E : Finset V) (y : ℕ) : Prop :=
  ∀ U C : Finset V, U.Nonempty → U.card ≤ y ^ 2100 → U ⊆ C → C ⊆ Y → Disjoint C E →
    Covers G Y U C → (U.card : ℝ) + 1000 * (U.card : ℝ) ^ (0.99 : ℝ) ≤ C.card

variable [DecidableEq V]

/-- A domain `Y` in `X` outside `H` with disjoint sets of marks `E` and `T`. Marked
vertices in `Y` have at least `y^5000` neighbors there. The unmarked subgraph is nonempty
with minimum degree three. Growth holds in `Y` against `E` and in `Y` minus `E` against `T`. -/
structure Domain (G : SimpleGraph V) (X H : Finset V) (y : ℕ) where
  Y : Finset V
  E : Finset V
  T : Finset V
  sub : Y ⊆ X \ H
  disjoint : Disjoint E T
  inhabited : (Y \ (E ∪ T)).Nonempty
  degree : ∀ v ∈ Y \ (E ∪ T), 3 ≤ (nbr G (Y \ (E ∪ T)) v).card
  marked : ∀ v ∈ Y, v ∈ E ∪ T → y ^ 5000 ≤ (nbr G Y v).card
  first : Growth G Y E y
  second : Growth G (Y \ E) T y

/-- For `v ∈ Y`, the ordered edges removed with `v` count each neighbor in `Y` twice. -/
theorem incident_single {v : V} (hv : v ∈ Y) :
    (incident G Y {v}).card = 2 * (nbr G Y v).card := by
  have eq : incident G Y {v} = ({v} ×ˢ nbr G Y v) ∪ (nbr G Y v ×ˢ {v}) := by
    ext ⟨x, y⟩
    simp only [mem_incident, mem_singleton, mem_union, mem_product, mem_nbr]
    constructor
    · rintro ⟨hx, hy, h, rfl | rfl⟩
      · exact .inl ⟨rfl, hy, h⟩
      · exact .inr ⟨⟨hx, h.symm⟩, rfl⟩
    · rintro (⟨rfl, hy, h⟩ | ⟨⟨hx, h⟩, rfl⟩)
      · exact ⟨hv, hy, h, Or.inl rfl⟩
      · exact ⟨hx, hv, h.symm, Or.inr rfl⟩
  rw [eq, card_union_of_disjoint, card_product, card_product, card_singleton, one_mul, mul_one,
    two_mul]
  apply Finset.disjoint_left.mpr
  rintro ⟨x, y⟩ h1 h2
  obtain ⟨hx, -⟩ := mem_product.mp h1
  have ha := (mem_nbr.mp (mem_product.mp h2).1).2
  exact ha.ne (mem_singleton.mp hx).symm

omit [DecidableEq V] in
private theorem alternating {A B : Finset V} (h : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (k : ℕ) (hk : k < A.card) (hl : k < B.card) :
    ∃ l : List V, Route G x l y ∧ l.Nodup ∧ l.length = 2 * k ∧
      ∀ v ∈ l, v ≠ x ∧ v ≠ y ∧ (v ∈ A ∨ v ∈ B) := by
  classical
  induction k generalizing A B x with
  | zero => exact ⟨[], by simpa [Route] using h x hx y hy, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (A.erase x).card by rw [card_erase_of_mem hx]; omega)
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (B.erase y).card by rw [card_erase_of_mem hy]; omega)
    obtain ⟨hux, huA⟩ := mem_erase.mp hu
    obtain ⟨hvy, hvB⟩ := mem_erase.mp hv
    obtain ⟨l, hc, hd, he, hm⟩ := ih (A := A.erase x) (B := B.erase v)
      (fun a ha b hb => h a (mem_erase.mp ha).2 b (mem_erase.mp hb).2) hu
      (mem_erase.mpr ⟨hvy.symm, hy⟩) (by rw [card_erase_of_mem hx]; omega)
      (by rw [card_erase_of_mem hvB]; omega)
    have hux' := (h u huA y hy).ne
    have hvx := (h x hx v hvB).ne.symm
    have huv := (h u huA v hvB).ne
    have rest (z : V) (hz : z ∈ l) : z ≠ x ∧ z ≠ v ∧ (z ∈ A ∨ z ∈ B) := by
      rcases (hm z hz).2.2 with h' | h'
      · obtain ⟨a, b⟩ := mem_erase.mp h'
        exact ⟨a, (h z b v hvB).ne, .inl b⟩
      · obtain ⟨a, b⟩ := mem_erase.mp h'
        exact ⟨(h x hx z b).ne.symm, a, .inr b⟩
    refine ⟨v :: u :: l, List.IsChain.cons_cons (h x hx v hvB)
      (.cons_cons (h u huA v hvB).symm hc), ?_, by simp; omega, ?_⟩
    · exact List.nodup_cons.mpr ⟨by
        simp [huv.symm, show v ∉ l from fun hv' => (rest _ hv').2.1 rfl],
        List.nodup_cons.mpr ⟨fun hu' => (hm _ hu').1 rfl, hd⟩⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hvx, hvy, .inr hvB⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hux, hux', .inl huA⟩
      exact ⟨(rest z hz).1, (hm z hz).2.1, (rest z hz).2.2⟩

omit [DecidableEq V] in
private theorem few_common (hf : Avoids G N) {A B : Finset V} (ha : A.card = 2 ^ N)
    (h : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) : B.card ≤ 2 ^ N := by
  by_contra! hb
  have hp : 0 < 2 ^ N := by positivity
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (hp.trans hb)
  obtain ⟨l, hc, hd, hl, hm⟩ := alternating h hx hy (2 ^ N - 1) (by omega) (by omega)
  have hn : x ∉ l := fun g => (hm x g).1 rfl
  have hn' : y ∉ l := fun g => (hm y g).2.1 rfl
  have hxy := h x hx y hy
  refine hf (N+1) (by omega) ⟨y, x :: l, List.IsChain.cons_cons hxy.symm hc, ?_, ?_⟩
  · simp [hxy.ne.symm, hn, hn', hd]
  · rw [List.length_cons, pow_succ]; omega

omit [DecidableEq V] in
private theorem penalties (hf : Avoids G N) (X T : Finset V) :
    ∃ W : Finset V, T ⊆ W ∧ W.card ≤ T.card + T.card ^ (2 ^ N) * 2 ^ N ∧
      ∀ v ∈ X, v ∉ W → (nbr G T v).card ≤ 2 ^ N := by
  classical
  let F (A : Finset V) := X.filter fun v => ∀ u ∈ A, G.Adj u v
  let S := T.powersetCard (2 ^ N)
  have hc (A) (h : A ∈ S) : (F A).card ≤ 2 ^ N :=
    few_common hf (mem_powersetCard.mp h).2 (fun u hu _ hv => (mem_filter.mp hv).2 u hu)
  refine ⟨T ∪ S.biUnion F, subset_union_left, (card_union_le _ _).trans ?_, ?_⟩
  · apply Nat.add_le_add_left
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul S _ _ hc).trans
    simp only [S, card_powersetCard, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
  · intro v hv hw
    by_contra! h
    obtain ⟨A, ha, hc⟩ := exists_subset_card_eq h.le
    have hs : A ∈ S := mem_powersetCard.mpr ⟨fun _ g => (mem_nbr.mp (ha g)).1, hc⟩
    exact hw (mem_union_right _ (mem_biUnion.mpr ⟨A, hs, mem_filter.mpr
      ⟨hv, fun u hu => (mem_nbr.mp (ha hu)).2.symm⟩⟩))

private theorem fits (s : Scale N n D a) (h : H.card ≤ s.y ^ 2000)
    (he : E.card ≤ H.card ^ 2 * (s.y ^ 5000) ^ 2)
    (ht : T.card ≤ (H ∪ E).card ^ 2 * (s.y ^ 5000) ^ 2) :
    (H ∪ (E ∪ T)).card ≤ s.y ^ 41000 := by
  have hy := s.big
  have hp : 0 < s.y := by omega
  have step (m : ℕ) (S F : Finset V) (hs : S.card ≤ s.y ^ m)
      (hf : F.card ≤ S.card ^ 2 * (s.y ^ 5000) ^ 2) :
      (S ∪ F).card ≤ s.y ^ (m * 2 + 10000 + 1) := by
    have hf' := hf.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2))
    rw [← pow_mul, ← pow_mul, ← pow_add] at hf'
    have h' := hs.trans (Nat.pow_le_pow_right hp (show m ≤ m * 2 + 10000 by omega))
    refine (card_union_le _ _).trans ((Nat.add_le_add h' hf').trans ?_)
    rw [← mul_two, pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have he' : (H ∪ E).card ≤ s.y ^ 15000 := (step 2000 H E h he).trans
    (Nat.pow_le_pow_right hp (by decide))
  rw [← union_assoc]
  exact (step 15000 _ _ he' ht).trans (Nat.pow_le_pow_right hp (by decide))

omit [DecidableEq V] in
private theorem cheap (s : Scale N n D a) (ht : T.card ≤ s.y ^ 41000)
    (hw : W.card ≤ T.card + T.card ^ (2 ^ N) * 2 ^ N) :
    (s.y : ℝ) ^ 50000 * W.card < (n : ℝ) / s.x / 2 := by
  have hy := s.big
  have hp : 0 < s.y := by omega
  have ht' : 0 < 2 ^ N := by positivity
  have hN : 2 ^ N ≤ s.y := by
    obtain ⟨k, hk, eq⟩ := s.dyadic
    exact eq ▸ Nat.pow_le_pow_right (by decide) hk
  have hw' : W.card ≤ s.y ^ (42000 * 2 ^ N) := by
    have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left ht (2 ^ N)) hN
    rw [← pow_mul, ← pow_succ] at h1
    have h2 := ht.trans (Nat.pow_le_pow_right hp (show 41000 ≤ 41000 * 2 ^ N + 1 by omega))
    refine hw.trans ((Nat.add_le_add h2 h1).trans ?_)
    rw [← mul_two]
    apply (Nat.mul_le_mul_left _ (show 2 ≤ s.y by omega)).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp (by omega)
  have hb : s.y ^ 50000 * W.card * (2 * s.y) * 2 < n := by
    apply lt_of_lt_of_le _ s.order
    calc
      _ ≤ s.y ^ 50000 * s.y ^ (42000 * 2 ^ N) * (s.y * s.y) * s.y :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw')
          (Nat.mul_le_mul_right _ (by omega))) (by omega)
      _ < _ := by
        rw [← pow_add, ← sq, ← pow_add, ← pow_succ]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hx : 0 < s.x := by linarith [s.root_large]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_div_iff₀ hx, mul_right_comm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left s.upper (by positivity)) (by norm_num))
  exact_mod_cast hb

omit [DecidableEq V] in
private theorem small_order (s : Scale N n D a) {m b k : ℕ} (hm : m ≤ s.y ^ 2100)
    (hb : b ≤ 1001 * m) (hk : k ≤ m * 2 ^ N) :
    b * m + k ≤ s.y ^ 5000 ∧ s.y ^ 5000 < n := by
  have hy := s.big
  have hp : 0 < s.y := by omega
  obtain ⟨i, hi, e⟩ := s.dyadic
  have ht : 2 ^ N ≤ s.y := e.symm ▸ Nat.pow_le_pow_right (by decide) hi
  have hb' := hb.trans (Nat.mul_le_mul (show 1001 ≤ s.y by omega) hm)
  have hk' := hk.trans (Nat.mul_le_mul hm ht)
  have h1 := Nat.mul_le_mul hb' hm
  rw [mul_comm s.y, ← pow_succ, ← pow_add] at h1
  rw [← pow_succ] at hk'
  have h2 := hk'.trans (Nat.pow_le_pow_right hp (by decide : 2101 ≤ 4201))
  refine ⟨(Nat.add_le_add h1 h2).trans ?_, (Nat.pow_lt_pow_right (by omega : 1 < s.y)
    (by omega : 5000 < 50010 + 42000 * 2 ^ N)).trans_le s.order⟩
  change s.y ^ 4201 + s.y ^ 4201 ≤ _
  rw [← mul_two]
  refine (Nat.mul_le_mul_left _ (show 2 ≤ s.y by omega)).trans ?_
  rw [← pow_succ]
  exact Nat.pow_le_pow_right hp (by decide)

omit [DecidableEq V] in
/-- For `0 < a < 1`, violating `Bound` on a set of size `n` requires `D < 2n`,
by `SimpleGraph.card_interedges_le_mul`. -/
theorem violation_order (h : ¬ Bound G X D a) (ha : 0 < a) (ha' : a < 1) : D < 2 * X.card := by
  classical
  by_contra! hD
  apply h
  have hh : (X.card : ℝ) ^ a ≤ X.card := by
    by_cases hx : X.card = 0
    · simp [hx, Real.zero_rpow ha.ne']
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx)
      ha'.le).trans_eq (Real.rpow_one _)
  have he : (size G X : ℝ) ≤ (X.card : ℝ) * X.card := by
    exact_mod_cast G.card_interedges_le_mul X X
  have hD' : 2 * (X.card : ℝ) ≤ D := by exact_mod_cast hD
  unfold Bound
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) D)]

omit [DecidableEq V] in
private theorem Minimal.restrict (h : Minimal G X N D a) (hy : Y.card < X.card) :
    Bound G Y D a := by
  obtain ⟨d, hd⟩ := h.colored
  exact h.less G Y d hd h.free hy

omit [DecidableEq V] in
/-- For a minimum-order violation with the indicated scale, the closed neighborhood
in `X` of a set of `1 ≤ m ≤ |X|/2` vertices has at least `m + c m^a` vertices. -/
theorem Minimal.expand (h : Minimal G X N D a) (s : Scale N X.card D a)
    (hp : U.Nonempty) (hs : U ⊆ C) (hc : C ⊆ X) (hu : 2 * U.card ≤ X.card)
    (hn : Covers G X U C) : (U.card : ℝ) + s.c * (U.card : ℝ) ^ a ≤ C.card := by
  classical
  have hx : 0 < s.x := by linarith [s.root_large]
  have hm : (1 : ℝ) ≤ U.card := by exact_mod_cast (card_pos.mpr hp : 1 ≤ U.card)
  have hX : (2 : ℝ) * U.card ≤ X.card := by exact_mod_cast hu
  have hs' := s.half (by linarith : 0 < (U.card : ℝ)) hX
  by_cases hcx : C.card < X.card
  · have hpos : 0 < (X.card : ℝ) := by linarith
    have root : (X.card : ℝ) ^ a = X.card / s.x := by
      rw [← s.root, Real.rpow_sub hpos, Real.rpow_one]
      field_simp
    have hsize := card_sdiff_add_card_eq_card (hs.trans hc)
    have hsize' : (((X \ U).card : ℝ) + U.card) = X.card := by exact_mod_cast hsize
    have hlow : ((X \ U).card : ℝ) / s.x ≤ ((X \ U).card : ℝ) ^ a := by
      apply (div_le_iff₀ hx).mpr
      rw [← s.root]
      have hh := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) (X \ U).card)
        (by linarith : ((X \ U).card : ℝ) ≤ X.card) (sub_nonneg.mpr s.lt_one.le)
      apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity))
      rw [← Real.rpow_add (by linarith : 0 < ((X \ U).card : ℝ)), add_sub_cancel, Real.rpow_one]
    have hu' := card_pos.mpr hp
    have h₁ := h.restrict (Y := X \ U) (by omega)
    have h₂ := h.restrict hcx
    have h₃ := h.bad
    unfold Bound at h₁ h₂ h₃
    rw [root] at h₃
    have sub : incident G X U ⊆ G.interedges C C := by
      rintro ⟨x, y⟩ he
      obtain ⟨hx', hy, adj, hxU | hyU⟩ := mem_incident.mp he
      · exact (G.mk_mem_interedges_iff).mpr ⟨hs hxU, hn x hxU y hy adj, adj⟩
      · exact (G.mk_mem_interedges_iff).mpr ⟨hn y hyU x hx' adj.symm, hs hyU, adj⟩
    have h₄ : (size G X : ℝ) ≤ size G (X \ U) + (size G C : ℝ) := by
      have e := size_remove G X U
      exact_mod_cast (show size G X ≤ size G (X \ U) + size G C from
        e ▸ Nat.add_le_add_left (card_le_card sub) _)
    have hineq : (X.card : ℝ) - X.card / s.x / 2 <
        ((X \ U).card : ℝ) - ((X \ U).card : ℝ) ^ a / 2 +
        ((C.card : ℝ) - (C.card : ℝ) ^ a / 2) := by
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
      rw [mul_add]
      linarith only [h₁, h₂, h₃, h₄]
    have hupper := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) U.card)
      (Nat.cast_le.mpr (card_le_card hs)) s.exponent_pos.le
    have hdiv := congrArg (fun z : ℝ => z / s.x) hsize'
    rw [add_div] at hdiv
    linarith only [hineq, hupper, hsize', hdiv, hlow, hs']
  · have h' : (X.card : ℝ) ≤ C.card := Nat.cast_le.mpr (le_of_not_gt hcx)
    have hm' := (Real.rpow_le_rpow_of_exponent_le hm s.lt_one.le).trans_eq (Real.rpow_one _)
    linarith [show 0 ≤ (U.card : ℝ) / s.x by positivity]

private def Marginal (G : SimpleGraph V) (Y W : Finset V) {n N D : ℕ} {a : ℝ}
    (s : Scale N n D a) : Prop :=
  ∀ U ⊆ Y, D * ((U.card : ℝ) - (U.card : ℝ) / s.x +
    (s.y : ℝ) ^ 50000 * (U ∩ W).card) ≤ (incident G Y U).card

private theorem maximize (h : Minimal G X N D a) (s : Scale N X.card D a)
    (hw : (s.y : ℝ) ^ 50000 * W.card < (X.card : ℝ) / s.x / 2) :
    ∃ Y ⊆ X, s.y ^ 41000 < Y.card ∧ Marginal G Y W s := by
  let f (Z : Finset V) := (size G Z : ℝ) - D * ((Z.card : ℝ) - Z.card / s.x +
    (s.y : ℝ) ^ 50000 * (Z ∩ W).card)
  obtain ⟨Y, hy, hmax⟩ := X.powerset.exists_max_image f ⟨X, mem_powerset_self _⟩
  have hY := mem_powerset.mp hy
  have hx : 0 < s.x := by linarith [s.root_large]
  have hn : 0 < (X.card : ℝ) := by
    have := violation_order h.bad s.exponent_pos s.lt_one
    exact_mod_cast (show 0 < X.card by omega)
  have hroot : (X.card : ℝ) ^ a = X.card / s.x := by
    rw [← s.root, Real.rpow_sub hn, Real.rpow_one]
    field_simp
  have hpos : 0 < f Y := by
    apply lt_of_lt_of_le _ (hmax X (mem_powerset_self _))
    have e := h.bad
    unfold Bound at e
    rw [hroot] at e
    apply sub_pos.mpr
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)) (not_le.mp e)
    have hw' := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (inter_subset_right (s₁ := X) (s₂ := W))) :
        ((X ∩ W).card : ℝ) ≤ W.card) (by positivity : 0 ≤ (s.y : ℝ) ^ 50000)
    linarith
  refine ⟨Y, hY, ?_, ?_⟩
  · by_contra! hs
    have hbound : s.y ^ 41000 < X.card := by
      have hbig := s.big
      exact (Nat.pow_lt_pow_right (show 1 < s.y by omega)
        (show 41000 < 50010 + 42000 * 2 ^ N by omega)).trans_le s.order
    have h' := h.restrict (hs.trans_lt hbound)
    apply hpos.not_ge
    apply sub_nonpos.mpr
    apply le_trans h'
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have ht : 2 * ((Y.card : ℝ) / s.x) ≤ (Y.card : ℝ) ^ a := by
      rcases (Nat.cast_nonneg (α := ℝ) Y.card).eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow s.exponent_pos.ne']; simp
      · exact s.tiny h0 (by exact_mod_cast hs)
    linarith [show 0 ≤ (s.y : ℝ) ^ 50000 * (Y ∩ W).card by positivity]
  · intro U hu
    have h' := hmax (Y \ U) (mem_powerset.mpr (sdiff_subset.trans hY))
    have hd : ((Y \ U).card : ℝ) + U.card = Y.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hu
    have he : ((size G (Y \ U)) : ℝ) + (incident G Y U).card = size G Y := by
      exact_mod_cast size_remove G Y U
    have hi : (((Y \ U) ∩ W).card : ℝ) + (U ∩ W).card = (Y ∩ W).card := by
      have eq : (Y \ U) ∩ W = (Y ∩ W) \ (U ∩ W) := by ext; simp; tauto
      rw [eq]
      exact_mod_cast card_sdiff_add_card_eq_card (inter_subset_inter hu Subset.rfl)
    unfold f at h'
    rw [← he, ← hd, ← hi, add_div] at h'
    linarith only [h']

private theorem degrees (s : Scale N n D a) (hm : Marginal G Y W s)
    (ht : T.card ≤ s.y ^ 41000) (hW : ∀ v ∈ Y, v ∉ W → (nbr G T v).card ≤ 2 ^ N)
    {v : V} (hv : v ∈ Y) :
    1001 * s.m₀ ≤ (nbr G (Y \ T) v).card ∧ (v ∈ W → s.y ^ 5000 ≤ (nbr G (Y \ T) v).card) := by
  have hx := s.root_large
  have hD := s.degree
  have ht' := s.small
  have hp : 0 < 2 ^ N := by positivity
  have hD' : (10000 : ℝ) * s.m₀ ≤ D := by exact_mod_cast hD
  have hD4 : (4 : ℝ) ≤ D := by exact_mod_cast (show 4 ≤ D by omega)
  have h := hm {v} (singleton_subset_iff.mpr hv)
  rw [incident_single hv, card_singleton] at h
  push_cast at h
  have h1 : (1 : ℝ) / s.x ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith : 0 < s.x)]
    linarith
  have h2 : (5000 : ℝ) * s.m₀ + D * ((s.y : ℝ) ^ 50000 * ({v} ∩ W).card) ≤
      2 * (nbr G Y v).card := by
    linarith only [h, hD', mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) D)]
  have hn : (nbr G Y v).card ≤ (nbr G (Y \ T) v).card + (nbr G T v).card := by
    refine (card_le_card (show nbr G Y v ⊆ nbr G (Y \ T) v ∪ nbr G T v from ?_)).trans
      (card_union_le _ _)
    intro u hu
    simp only [mem_nbr, mem_union, mem_sdiff] at hu ⊢
    tauto
  by_cases hw : v ∈ W
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hw), card_singleton,
      Nat.cast_one, mul_one] at h2
    have h3 : 5000 * s.m₀ + 4 * s.y ^ 50000 ≤ 2 * (nbr G Y v).card := by
      exact_mod_cast (add_le_add_right (mul_le_mul_of_nonneg_right hD4
        (by positivity : 0 ≤ (s.y : ℝ) ^ 50000)) _).trans h2
    have hy := s.big
    have h4 := (card_le_card (show nbr G T v ⊆ T from fun _ g => (mem_nbr.mp g).1)).trans ht
    have h5 := Nat.pow_le_pow_right (show 0 < s.y by omega) (by decide : 41000 ≤ 50000)
    have h6 := Nat.pow_le_pow_right (show 0 < s.y by omega) (by decide : 5000 ≤ 50000)
    constructor <;> omega
  · have h3 : 5000 * s.m₀ ≤ 2 * (nbr G Y v).card := by
      exact_mod_cast (le_add_of_nonneg_right (by positivity)).trans h2
    have := hW v hv hw
    exact ⟨by omega, fun hv' => (hw hv').elim⟩

private theorem growth (h : Minimal G X N D a) (s : Scale N X.card D a)
    (hm : Marginal G Y W s) (ht : T.card ≤ s.y ^ 41000)
    (hW : ∀ v ∈ Y, v ∉ W → (nbr G T v).card ≤ 2 ^ N)
    (hj : J ⊆ T) (hd : Disjoint E J) (hs : Safe G J E (s.y ^ 5000)) :
    Growth G (Y \ J) E s.y := by
  intro U C hp hu huc hc he hn
  have hm1 : (1 : ℝ) ≤ U.card := by exact_mod_cast (card_pos.mpr hp : 1 ≤ U.card)
  have hm0 : (0 : ℝ) < U.card := by linarith
  have hpow := (Real.rpow_le_rpow_of_exponent_le hm1
    (by norm_num : (0.99 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  by_contra! bad
  have small : C.card < 1001 * U.card := by
    exact_mod_cast (show (C.card : ℝ) < 1001 * U.card by linarith)
  have hy := s.big
  have huY : U ⊆ Y := huc.trans (hc.trans sdiff_subset)
  have hdeg (v) (hv : v ∈ U) : 1001 * s.m₀ ≤ C.card ∧ (v ∈ W → s.y ^ 5000 ≤ C.card) := by
    have sub : nbr G (Y \ T) v ⊆ C := fun w hw =>
      hn v hv w (sdiff_subset_sdiff Subset.rfl hj (mem_nbr.mp hw).1) (mem_nbr.mp hw).2
    obtain ⟨h₁, h₂⟩ := degrees s hm ht hW (huY hv)
    exact ⟨h₁.trans (card_le_card sub), fun h => (h₂ h).trans (card_le_card sub)⟩
  obtain ⟨v, hv⟩ := hp
  have hm₀ : s.m₀ ≤ U.card := by have := (hdeg v hv).1; omega
  have no (w) (hw : w ∈ U) : w ∉ W := by
    intro h'
    have h₁ := (hdeg w hw).2 h'
    have h₂ := Nat.mul_le_mul hu (by omega : 1001 ≤ s.y)
    rw [← pow_succ] at h₂
    have h₃ := h₂.trans (Nat.pow_le_pow_right (by omega) (by decide : 2101 ≤ 5000))
    rw [mul_comm] at h₃
    omega
  let K := U.biUnion (nbr G J)
  have hk : K ⊆ J := by
    intro w hw
    obtain ⟨u, -, g⟩ := mem_biUnion.mp hw
    exact (mem_nbr.mp g).1
  have hK : K.card ≤ U.card * 2 ^ N := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u g => le_trans (card_le_card ?_) (hW u (huY g) (no u g))
    exact fun w hh => mem_nbr.mpr ⟨hj (mem_nbr.mp hh).1, (mem_nbr.mp hh).2⟩
  have neighbor : ∀ x ∈ U, ∀ y ∈ Y, G.Adj x y → y ∈ C ∨ y ∈ K := by
    intro x hx y hy' adj
    by_cases h' : y ∈ J
    · exact .inr (mem_biUnion.mpr ⟨_, hx, mem_nbr.mpr ⟨h', adj⟩⟩)
    exact .inl (hn _ hx _ (mem_sdiff.mpr ⟨hy', h'⟩) adj)
  have dj : Disjoint C J := Finset.disjoint_left.mpr fun _ g => (mem_sdiff.mp (hc g)).2
  obtain ⟨bound, bn⟩ := small_order s hu small.le hK
  obtain ⟨col, hcol⟩ := h.colored
  obtain ⟨A, F, Z, d, hcolor, hf, hz, hcopy⟩ :=
    copy_edges huc dj hk neighbor he hd hs bound h.free col hcol
  have upper := h.less F Z d hcolor hf (by rw [hz]; exact bound.trans_lt bn)
  have hsmall : U.card ^ 2 ≤ Z.card := by
    rw [sq, hz]
    exact (Nat.mul_le_mul_right _ (card_le_card huc)).trans (Nat.le_add_right _ _)
  have hpower := Real.rpow_le_rpow (by positivity)
    (show (U.card : ℝ) ^ 2 ≤ Z.card by exact_mod_cast hsmall) s.exponent_pos.le
  rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat] at hpower
  have hcnt : (incident G Y U).card * (U.card : ℝ) ≤ size F Z := by exact_mod_cast hcopy
  have hK' : (Z.card : ℝ) ≤ (C.card : ℝ) * U.card + (U.card : ℝ) * 2 ^ N := by
    rw [hz]
    exact_mod_cast Nat.add_le_add_left hK _
  have hlow := hm U huY
  rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr no), card_empty,
    Nat.cast_zero, mul_zero, add_zero] at hlow
  have hD : 0 < (D : ℝ) := by
    have := s.degree
    have := s.small
    have hp : 0 < 2 ^ N := by positivity
    exact_mod_cast (show 0 < D by omega)
  have hlast : ((U.card : ℝ) - U.card / s.x) * U.card ≤
      (C.card : ℝ) * U.card + (U.card : ℝ) * 2 ^ N - (U.card : ℝ) ^ (2 * a) / 2 := by
    apply le_of_mul_le_mul_left _ hD
    rw [← mul_assoc]
    refine ((mul_le_mul_of_nonneg_right hlow hm0.le).trans hcnt).trans (le_trans upper ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only [hK', hpower]) hD.le
  linarith only [hlast, s.deficit hm₀ hu, mul_lt_mul_of_pos_right bad hm0]

/-- With a scale for a minimum-order violation, any deletion of at most `y^2000`
vertices leaves a nonempty search domain with two levels of growth and large degrees
at the surviving marks. -/
theorem Minimal.domain (h : Minimal G X N D a) (s : Scale N X.card D a)
    (hh : H.card ≤ s.y ^ 2000) : Nonempty (Domain G X H s.y) := by
  obtain ⟨E, he, be, se⟩ := exists_safe G H (s.y ^ 5000)
  obtain ⟨T, ht, bt, st⟩ := exists_safe G (H ∪ E) (s.y ^ 5000)
  have b := fits s hh be bt
  obtain ⟨W, hw, bw, dw⟩ := penalties h.free X (H ∪ (E ∪ T))
  obtain ⟨Y, hy, by', hm⟩ := maximize h s (cheap s b bw)
  have hw' := fun v (hv : v ∈ Y) => dw v (hy hv)
  have eq : (Y \ H) \ (E ∪ T) = Y \ (H ∪ (E ∪ T)) := by ext; simp; tauto
  have eq' : (Y \ H) \ E = Y \ (H ∪ E) := by ext; simp; tauto
  refine ⟨⟨Y \ H, E, T, sdiff_subset_sdiff hy Subset.rfl, ht.symm.mono_left subset_union_right,
    ?_, ?_, ?_,
    growth h s hm b hw' subset_union_left he se, ?_⟩⟩
  · rw [eq]
    exact sdiff_nonempty_of_card_lt_card (b.trans_lt by')
  · rw [eq]
    intro v hv
    have hl := (degrees s hm b hw' (mem_sdiff.mp hv).1).1
    have := s.small
    have hp : 0 < 2 ^ N := by positivity
    omega
  · intro v hv hv'
    have hvW := hw (mem_union_right _ hv')
    refine ((degrees s hm b hw' (mem_sdiff.mp hv).1).2 hvW).trans (card_le_card ?_)
    intro u hu
    obtain ⟨hu', ha⟩ := mem_nbr.mp hu
    exact mem_nbr.mpr ⟨sdiff_subset_sdiff Subset.rfl subset_union_left hu', ha⟩
  · rw [eq']
    exact growth h s hm b hw' (union_subset_union Subset.rfl subset_union_left) ht st

end MathlibExt.GraphTheory.PowerCycle
