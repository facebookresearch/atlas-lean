/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PowerCycle.Walks
public import MathlibExt.GraphTheory.PowerCycle.Extremal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Growing restricted balls

Two balls need only cross half the ambient order to meet. The deletion budget depends
on the initial sizes of both balls. Locally, a search which has not yet seen a mark
grows even if each layer loses linearly many neighbors to forbidden paths.
-/

@[expose] public section

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.PowerCycle

variable {V : Type*} {G : SimpleGraph V} {A B X Y R U F E Z : Finset V}
  {u n m i j y N D : ℕ} {a : ℝ} {v : V}

open Classical in
/-- The closed ball of radius `i` from all sources in `R`, using only vertices in `A`. -/
noncomputable def layer (G : SimpleGraph V) (A R : Finset V) (i : ℕ) :=
  A.filter fun v => ∃ r ∈ R, Reach G A r v i

/-- Membership in a restricted ball, by `Finset.mem_filter`. -/
theorem mem_layer : v ∈ layer G A R i ↔ v ∈ A ∧ ∃ r ∈ R, Reach G A r v i := by
  classical
  exact mem_filter

/-- Every allowed source is in every ball. -/
theorem roots_layer (h : R ⊆ A) (G : SimpleGraph V) (i : ℕ) : R ⊆ layer G A R i := by
  exact fun x hx => mem_layer.mpr ⟨h hx, x, hx, Reach.refl (h hx)⟩

/-- Increasing the radius enlarges the ball. -/
theorem layer_mono (h : i ≤ j) : layer G A R i ⊆ layer G A R j := by
  intro x hx
  obtain ⟨ha, r, hr, hp⟩ := mem_layer.mp hx
  exact mem_layer.mpr ⟨ha, r, hr, hp.mono Subset.rfl h⟩

/-- The next ball contains all allowed neighbors. -/
theorem layer_covers (G : SimpleGraph V) (A R : Finset V) (i : ℕ) :
    Covers G A (layer G A R i) (layer G A R (i + 1)) := by
  intro x hx z hz e
  obtain ⟨-, r, hr, hp⟩ := mem_layer.mp hx
  exact mem_layer.mpr ⟨hz, r, hr, hp.step e hz⟩

/-- Each vertex in a ball can be reached from a source without leaving the ball. -/
theorem layer_reach (hv : v ∈ layer G A R i) : ∃ r ∈ R, Reach G (layer G A R i) r v i := by
  induction i generalizing v with
  | zero =>
    obtain ⟨-, r, hr, h⟩ := mem_layer.mp hv
    exact ⟨v, h.zero ▸ hr, Reach.refl hv⟩
  | succ i ih =>
    obtain ⟨-, r, hr, h⟩ := mem_layer.mp hv
    by_cases he : r = v
    · exact ⟨v, he ▸ hr, Reach.refl hv⟩
    obtain ⟨z, hz, h', e⟩ := h.prev he
    obtain ⟨a, ha, p⟩ := ih (mem_layer.mpr ⟨hz, r, hr, h'⟩)
    exact ⟨a, ha, (p.mono (layer_mono (Nat.le_succ i)) le_rfl).step e hv⟩

private theorem doubles (f : ℕ → ℕ) (k r : ℕ) (hk : 0 < k) (h0 : 0 < f 0)
    (step : ∀ i < k * r, (f i : ℝ) + (f i : ℝ) / k ≤ f (i + 1)) : 2 ^ r ≤ f (k * r) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have grow (i) (hi : i ≤ k * r) : (1 + 1 / (k : ℝ)) ^ i ≤ f i := by
    induction i with
    | zero => rw [pow_zero]; exact_mod_cast (show 1 ≤ f 0 from h0)
    | succ i ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans
        (by rw [mul_add, mul_one, ← mul_div_assoc, mul_one]; exact step i hi)
  have h : (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ k := by
    apply le_trans _ (one_add_mul_le_pow (by linarith [show 0 ≤ 1 / (k : ℝ) by positivity]) k)
    field_simp
    norm_num
  have hh := grow _ le_rfl
  rw [pow_mul] at hh
  exact_mod_cast (pow_le_pow_left₀ (by norm_num) h r).trans hh

variable [DecidableEq V]

private theorem crossed (h : Minimal G X N D a) (s : Scale N X.card D a)
    (hp : 0 < u) (ha : u ≤ A.card) (hs : A ⊆ X \ F) (hf : (F.card : ℝ) ≤ s.c * (u : ℝ) ^ a / 2) :
    X.card < 2 * (layer G (X \ F) A (s.y ^ 3 * s.y ^ 2)).card := by
  have hy := s.big
  have hyp : 0 < s.y := by omega
  have hy' : (10000 : ℝ) ≤ s.y := by exact_mod_cast hy
  have hx : 0 < s.x := by linarith [s.root_large]
  have hc : 2 * s.x ≤ s.c * (s.y : ℝ) ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right s.budget (sq_nonneg (s.y : ℝ))
    have hh' := mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg (α := ℝ) s.y)
    linarith only [hh, hh', s.upper, hy']
  let L := layer G (X \ F) A
  have hL (i) : L i ⊆ X := fun v hv => (mem_sdiff.mp (mem_layer.mp hv).1).1
  have hA (i) := ha.trans (card_le_card (roots_layer hs G i))
  by_contra! bad
  have ge : 2 ^ (s.y ^ 2) ≤ (L (s.y ^ 3 * s.y ^ 2)).card := by
    refine doubles (fun i => (L i).card) _ _ (by positivity) (hp.trans_le (hA 0)) ?_
    intro i hi
    let U := L i
    let C := (L (i + 1) ∪ F) ∩ X
    have hU : U ⊆ C := subset_inter
      ((layer_mono (Nat.le_succ i)).trans subset_union_left) (hL i)
    have cover : Covers G X U C := by
      intro x h' v hv adj
      refine mem_inter.mpr ⟨?_, hv⟩
      by_cases g : v ∈ F
      · exact mem_union_right _ g
      exact mem_union_left _ (layer_covers _ _ _ _ _ h' _ (mem_sdiff.mpr ⟨hv, g⟩) adj)
    have hup := (Nat.mul_le_mul_left 2 (card_le_card (layer_mono (G := G) (A := X \ F)
      (R := A) hi.le))).trans bad
    have bound := h.expand s (card_pos.mp (hp.trans_le (hA i))) hU inter_subset_right hup cover
    have hC : (C.card : ℝ) ≤ (L (i + 1)).card + (F.card : ℝ) := by
      exact_mod_cast (card_le_card (show C ⊆ L (i + 1) ∪ F from inter_subset_left)).trans
        (card_union_le _ _)
    have hf' := hf.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (hA i)) s.exponent_pos.le)
      s.coeff_pos.le) (by norm_num))
    have hm : (0 : ℝ) < U.card := by exact_mod_cast hp.trans_le (hA i)
    have ht : (U.card : ℝ) ≤ (U.card : ℝ) ^ a * s.x := by
      rw [← s.root]
      have q := Real.rpow_le_rpow hm.le (Nat.cast_le.mpr (card_le_card (hL i)))
        (sub_nonneg.mpr s.lt_one.le)
      apply le_trans _ (mul_le_mul_of_nonneg_left q (by positivity))
      rw [← Real.rpow_add hm, add_sub_cancel, Real.rpow_one]
    have hdiv : (U.card : ℝ) / (s.y ^ 3 : ℕ) ≤ s.c * (U.card : ℝ) ^ a / 2 := by
      push_cast
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (s.y : ℝ) ^ 3)]
      linarith only [ht, mul_le_mul_of_nonneg_left hc (Real.rpow_pos_of_pos hm a).le]
    change (U.card : ℝ) + _ ≤ ((L (i + 1)).card : ℝ)
    change (F.card : ℝ) ≤ s.c * (U.card : ℝ) ^ a / 2 at hf'
    linarith only [bound, hC, hf', hdiv]
  exact s.log.not_ge (ge.trans (card_le_card (hL _)))

/-- Linkage in a minimum-order violation with a scale. For any disjoint subsets of
`X` outside `F`, each of size at least `u > 0`, if `|F| ≤ c u^a / 2` then a piece in
`X` of cost at most `y^10` joins them and misses both sets and `F` internally. -/
theorem Minimal.link (h : Minimal G X N D a) (s : Scale N X.card D a)
    (hp : 0 < u) (ha : u ≤ A.card) (hb : u ≤ B.card) (hA : A ⊆ X \ F)
    (hB : B ⊆ X \ F) (hd : Disjoint A B) (hf : (F.card : ℝ) ≤ s.c * (u : ℝ) ^ a / 2) :
    ∃ x ∈ A, ∃ z ∈ B, ∃ k ≤ s.y ^ 10, Piece G ((X \ F) \ (A ∪ B)) x z k := by
  let l := s.y ^ 3 * s.y ^ 2
  let L := layer G (X \ F) A l
  let M := layer G (X \ F) B l
  have hl : X.card < 2 * L.card := crossed h s hp ha hA hf
  have hm : X.card < 2 * M.card := crossed h s hp hb hB hf
  have sub : L ∪ M ⊆ X := union_subset (fun _ g => (mem_sdiff.mp (mem_layer.mp g).1).1)
    (fun _ g => (mem_sdiff.mp (mem_layer.mp g).1).1)
  have inter : 0 < (L ∩ M).card := by
    have := card_le_card sub
    have := card_union_add_card_inter L M
    omega
  obtain ⟨z, hz⟩ := card_pos.mp inter
  obtain ⟨-, x, hx, p⟩ := mem_layer.mp (mem_inter.mp hz).1
  obtain ⟨-, w, hw, q⟩ := mem_layer.mp (mem_inter.mp hz).2
  have cost : l + l ≤ s.y ^ 10 := by
    have := s.big
    unfold l
    rw [← pow_add, ← mul_two]
    apply (Nat.mul_le_mul_left _ (show 2 ≤ s.y by omega)).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact trim hd ⟨x, hx, w, hw, (p.trans q.symm).mono Subset.rfl cost⟩

omit [DecidableEq V] in
private theorem margins (hi : (i + 1) ^ 2 ≤ n) (hn : n ≤ y ^ 2100) (hy : 0 < y)
    (h : (n : ℝ) + 1000 * (n : ℝ) ^ (0.99 : ℝ) ≤ m + 20 * ((i : ℝ) + 1)) :
    (i + 1 + 1) ^ 2 ≤ m ∧ (n : ℝ) + (n : ℝ) / (y ^ 21 : ℕ) ≤ m := by
  have hi' : ((i : ℝ) + 1) ^ 2 ≤ n := by exact_mod_cast hi
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hi'
  have lo : (i : ℝ) + 1 ≤ (n : ℝ) ^ (0.99 : ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) hi' (by norm_num))
    rw [← Real.rpow_natCast_mul (by positivity)]
    exact (Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num))
  have hi'' : ((i : ℝ) + 1 + 1) ^ 2 ≤ m := by linarith
  refine ⟨by exact_mod_cast hi'', ?_⟩
  have mb : (n : ℝ) ^ (0.01 : ℝ) ≤ ((y ^ 21 : ℕ) : ℝ) := by
    have := Real.rpow_le_rpow hn'.le (by exact_mod_cast hn : (n : ℝ) ≤ (y : ℝ) ^ 2100)
      (by norm_num : (0 : ℝ) ≤ 0.01)
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(2100 : ℕ) * 0.01 : ℝ) = 21 by norm_num]
      at this
    simpa using this
  have d : (n : ℝ) / (y ^ 21 : ℕ) ≤ (n : ℝ) ^ (0.99 : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (y ^ 21 : ℕ))]
    apply le_trans _ (mul_le_mul_of_nonneg_left mb (by positivity))
    rw [← Real.rpow_add hn', show (0.99 : ℝ) + 0.01 = 1 by norm_num, Real.rpow_one]
  linarith [Nat.cast_nonneg (α := ℝ) i]

/-- A search from nonempty `R ⊆ A ⊆ Y` with `Growth` in `Y` against marks `E ⊆ Z`.
The forbidden vertices of `Y` outside `A` miss `E`. At most `20(i+1)` forbidden vertices
are adjacent to the radius-`i` ball reached from `R` inside `A` minus `Z`. -/
structure Search (G : SimpleGraph V) (A R Y E Z : Finset V) (y : ℕ) : Prop where
  sub : A ⊆ Y
  roots : R ⊆ A
  start : R.Nonempty
  growth : Growth G Y E y
  marks : E ⊆ Z
  clear : Disjoint (Y \ A) E
  contacts : ∀ (i : ℕ) (U : Finset V), (∀ v ∈ U, ∃ r ∈ R, Reach G (A \ Z) r v i) →
    ∃ F : Finset V, F.card ≤ 20 * (i + 1) ∧
      ∀ x ∈ U, ∀ z ∈ Y \ A, G.Adj x z → z ∈ F

private theorem next (h : Search G A R Y E Z y) (hy : 0 < y)
    (hi : (i + 1) ^ 2 ≤ (layer G A R i).card) (hb : (layer G A R i).card ≤ y ^ 2100)
    (hd : Disjoint (layer G A R (i + 1)) Z) :
    (i + 1 + 1) ^ 2 ≤ (layer G A R (i + 1)).card ∧
    ((layer G A R i).card : ℝ) + ((layer G A R i).card : ℝ) / (y ^ 21 : ℕ) ≤
      (layer G A R (i + 1)).card := by
  let U := layer G A R i
  let W := layer G A R (i + 1)
  have sub : U ⊆ W := layer_mono (Nat.le_succ i)
  have clean : U ⊆ A \ Z := fun _ g => mem_sdiff.mpr
    ⟨(mem_layer.mp g).1, Finset.disjoint_left.mp hd (sub g)⟩
  obtain ⟨F, hf, hc⟩ := h.contacts i U (fun _ g => by
    obtain ⟨r, hr, p⟩ := layer_reach g
    exact ⟨r, hr, p.mono clean le_rfl⟩)
  let C := W ∪ (F ∩ (Y \ A))
  have subY : C ⊆ Y := union_subset (fun _ g => h.sub (mem_layer.mp g).1)
    (inter_subset_right.trans sdiff_subset)
  have hE : Disjoint C E := Finset.disjoint_union_left.mpr
    ⟨hd.mono_right h.marks, h.clear.mono_left inter_subset_right⟩
  have cov : Covers G Y U C := by
    intro x hx z hz adj
    by_cases g : z ∈ A
    · exact mem_union_left _ (layer_covers _ _ _ _ _ hx _ g adj)
    have h' := mem_sdiff.mpr ⟨hz, g⟩
    exact mem_union_right _ (mem_inter.mpr ⟨hc _ hx _ h' adj, h'⟩)
  have hg := h.growth U C (h.start.mono (roots_layer h.roots _ _)) hb
    (sub.trans subset_union_left) subY hE cov
  apply margins hi hb hy
  apply hg.trans
  exact_mod_cast (card_union_le W (F ∩ (Y \ A))).trans
    (Nat.add_le_add_left ((card_le_card inter_subset_left).trans hf) _)

/-- For a search at positive `y` with `|A| < 2^(y²)`, if its radius-`y^30` ball
in `A` misses `Z` then that ball has more than `y^2100` vertices. -/
theorem Search.large (h : Search G A R Y E Z y) (hy : 0 < y) (hn : A.card < 2 ^ (y ^ 2))
    (hd : Disjoint (layer G A R (y ^ 30)) Z) : y ^ 2100 < (layer G A R (y ^ 30)).card := by
  by_contra! bad
  have bound : y ^ 21 * y ^ 2 ≤ y ^ 30 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hy (by decide)
  let f (i : ℕ) := (layer G A R i).card
  have h0 : 0 < f 0 := card_pos.mpr (h.start.mono (roots_layer h.roots G _))
  have st (i : ℕ) (hi : i < y ^ 21 * y ^ 2) (h' : (i + 1) ^ 2 ≤ f i) :=
    next h hy h' ((card_le_card (layer_mono (hi.le.trans bound))).trans bad)
      (hd.mono_left (layer_mono (le_trans hi bound)))
  have quad (i : ℕ) (hi : i ≤ y ^ 21 * y ^ 2) : (i + 1) ^ 2 ≤ f i := by
    induction i with
    | zero => exact h0
    | succ i ih => exact (st i hi (ih (by omega))).1
  have ge := doubles f (y ^ 21) (y ^ 2) (by positivity) h0
    (fun i hi => (st i hi (quad _ hi.le)).2)
  exact hn.not_ge (ge.trans (card_le_card (show layer G A R _ ⊆ A from fun _ g =>
    (mem_layer.mp g).1)))

end MathlibExt.GraphTheory.PowerCycle
