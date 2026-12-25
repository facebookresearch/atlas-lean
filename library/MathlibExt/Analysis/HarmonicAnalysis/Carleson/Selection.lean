/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Tiles

/-!
# Selecting trees by density and size

The removal of a tree takes all its tiles. The energy test, by contrast, counts only
those tiles whose upper frequency halves contain the top frequency.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Analysis.HarmonicAnalysis.Carleson

/-- Disjoint trees indexed by their tops, and a remainder. -/
structure Partition (P R T : Finset Tile) (U : Tile → Finset Tile) : Prop where
  cover : P = R ∪ T.biUnion U
  remainder : Disjoint R (T.biUnion U)
  separate : (T : Set Tile).PairwiseDisjoint U
  below : ∀ t ∈ T, ∀ p ∈ U t, p.below t
  nonempty : ∀ t ∈ T, (U t).Nonempty

/-- Selected upper tiles avoid the other top in time if the latter tile has strictly
longer time and its frequency interval is contained in the former's lower half. -/
def Separated (D : ℕ) (T : Finset Tile) (U : Tile → Finset Tile) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T, ∀ p ∈ U t, p.right t.b → ∀ r ∈ U u, r.right u.b →
    r.l < p.l → p.contains r.b → ¬p.right r.b →
      Disjoint (cell D p.l p.j) (cell D u.l u.j)

/-- Each removed tree belongs to the original collection. -/
theorem Partition.subset {P R T : Finset Tile} {U : Tile → Finset Tile}
    (h : Partition P R T U) {t : Tile} (ht : t ∈ T) : U t ⊆ P := by
  intro p hp; rw [h.cover]; exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht, hp⟩)

/-- A top indexing a removed tree is a top for the original collection. -/
private theorem Partition.top {P R T : Finset Tile} {U : Tile → Finset Tile}
    (h : Partition P R T U) {t : Tile} (ht : t ∈ T) : t ∈ tops P := by
  obtain ⟨p, hp⟩ := h.nonempty t ht
  exact mem_tops.mpr ⟨p, h.subset ht hp, h.below t ht p hp⟩

private theorem empty_partition (P : Finset Tile) : Partition P P ∅ (fun _ => ∅) := by
  constructor <;> simp

open Classical in
private theorem extend_partition {P R T : Finset Tile} {U : Tile → Finset Tile}
    {t : Tile} (ht : t ∈ tops P)
    (h : Partition (P.filter fun p => ¬p.below t) R T U) :
    t ∉ T ∧ ∃ V, Partition P R (insert t T) V ∧ V t = P.filter (fun p => p.below t) ∧
      ∀ u ∈ T, V u = U u := by
  classical
  have hnot : t ∉ T := by
    intro hte
    obtain ⟨p, hp, hpt⟩ := mem_tops.mp (h.top hte)
    exact (mem_filter.mp hp).2 hpt
  let V := fun u => if u = t then P.filter (fun p => p.below t) else U u
  have he (u : Tile) (hu : u ∈ T) : V u = U u := ite_eq_right (by rintro rfl; contradiction)
  have hv : V t = P.filter (fun p => p.below t) := ite_eq_left rfl
  have hdist : (insert t T).biUnion V = V t ∪ T.biUnion U := by
    rw [biUnion_insert, biUnion_congr rfl he]
  have hd : Disjoint (V t) (P.filter fun p => ¬p.below t) := by
    rw [hv, disjoint_left]
    exact fun _ hp hq => (mem_filter.mp hq).2 (mem_filter.mp hp).2
  refine ⟨hnot, V, ?_, hv, he⟩
  constructor
  · rw [hdist, union_left_comm, ← h.cover, hv, filter_union_filter_not_eq]
  · rw [hdist, disjoint_union_right]
    exact ⟨hd.symm.mono_left (by rw [h.cover]; exact subset_union_left), h.remainder⟩
  · rw [coe_insert]
    have hv' : (T : Set Tile).PairwiseDisjoint V := by
      intro i hi j hj hne
      change Disjoint (V i) (V j)
      rw [he _ hi, he _ hj]; exact h.separate hi hj hne
    refine hv'.insert fun u hu _ => ?_
    rw [he _ hu]
    exact hd.mono_right (h.subset hu)
  · intro u hu p hp
    rcases mem_insert.mp hu with rfl | hu
    · rw [hv] at hp; exact (mem_filter.mp hp).2
    · rw [he u hu] at hp; exact h.below u hu p hp
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · obtain ⟨p, hp, hpt⟩ := mem_tops.mp ht
      rw [hv]; exact ⟨p, mem_filter.mpr ⟨hp, hpt⟩⟩
    · rw [he u hu]; exact h.nonempty u hu

private def zone {D : ℕ} (τ : ℤ) (m : Point D → ℤ) (t : Tile) (k : ℕ) : Finset (Point D) :=
  univ.filter fun x => base τ t.l (m x) = base τ t.l t.b ∧
    gap x (center D t.l t.j) ≤ width k * len t.l

private theorem witness_zone {D : ℕ} (τ : ℤ) (m : Point D → ℤ) (t : Tile) {δ : ℝ}
    (hδ : 0 < δ) (h : δ * len t.l < densityAt τ m t) :
    ∃ k : ℕ, δ * len t.l ≤ 32 * len k ^ 3 * vol (zone τ m t k) := by
  let y := center D t.l t.j
  let J := range (t.l + 1)
  have hh (x : Point D) : (if base τ t.l (m x) = base τ t.l t.b then
      weight t.l x y ^ 4 else 0) ≤ ∑ k ∈ J, if x ∈ zone τ m t k then 16 * len k ^ 4 else 0 := by
    have hn (k : ℕ) (_ : k ∈ J) : 0 ≤ if x ∈ zone τ m t k then 16 * len k ^ 4 else 0 := by
      split <;> positivity
    split_ifs with hx
    · have hg : gap x y ≤ 1 := by
        rw [gap, len, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
        exact_mod_cast (ZMod.natAbs_valMinAbs_le (x - y)).trans (Nat.div_le_self _ _)
      have hex : ∃ k : ℕ, gap x y ≤ width k * len t.l :=
        ⟨t.l, by rw [len, mul_inv_cancel₀ (by positivity)]; exact hg⟩
      let k := Nat.find hex
      have hk : k ≤ t.l := Nat.find_min' hex (by
        rw [len, mul_inv_cancel₀ (by positivity)]; exact hg)
      have hz : x ∈ zone τ m t k := mem_filter.mpr ⟨mem_univ _, hx, Nat.find_spec hex⟩
      apply le_trans _ (single_le_sum hn (mem_range.mpr (Nat.lt_succ_of_le hk)))
      rw [ite_eq_left hz]
      have hw : weight t.l x y ≤ 2 * len k := by
        by_cases hk0 : k = 0
        · apply (weight_mem _ _ _).2.trans; simp [hk0, len, width]
        have ht := lt_of_not_ge (Nat.find_min hex (show k - 1 < k by omega))
        rw [len, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at ht
        have he : width k = width (k - 1) * 2 := by
          rw [width, width, ← pow_succ, Nat.sub_add_cancel (by omega)]
        have hn' : 0 ≤ gap x y := by unfold gap len; positivity
        rw [weight, len, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
          inv_mul_le_iff₀ (by positivity), he, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      exact (pow_le_pow_left₀ (weight_mem _ _ _).1 hw 4).trans_eq (by ring)
    · exact sum_nonneg hn
  have hu : densityAt τ m t ≤ ∑ k ∈ J, 16 * len k ^ 4 * vol (zone τ m t k) := by
    apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun x _ => hh x))
      (show 0 ≤ len (D + 6) by unfold len; positivity))
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun k _ => le_of_eq ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, vol, mass, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  by_contra! hsmall
  apply (not_lt_of_ge _ ) (h.trans_le hu)
  calc
    _ ≤ ∑ k ∈ J, (δ * len t.l / 2) * len k := by
      refine sum_le_sum fun k _ => ?_
      have he := mul_le_mul_of_nonneg_right (hsmall k).le (show 0 ≤ len k by unfold len; positivity)
      linarith
    _ ≤ δ * len t.l := by
      rw [← mul_sum]
      have he := sum_len_le J 0 (fun _ _ => Nat.zero_le _)
      rw [show len 0 = 1 by simp [len, width]] at he
      exact (mul_le_mul_of_nonneg_left he
        (by unfold len; positivity : 0 ≤ δ * len t.l / 2)).trans_eq (by ring)

private def Rectangles (D : ℕ) (τ : ℤ) (T : Finset Tile) : Prop :=
  ∀ n : ℤ, (↑(T.filter fun t => base τ t.l n = base τ t.l t.b) : Set Tile).PairwiseDisjoint
    (fun t => cell D t.l t.j)

private theorem base_of_overlap {τ n a b : ℤ} {i j : ℕ} (h : i ≤ j)
    (hi : base τ i n = base τ i a) (hj : base τ j n = base τ j b) :
    base τ j a = base τ j b := by
  rw [← base_base τ h a, ← hi, base_base τ h, hj]

private theorem zone_pack {D : ℕ} (τ : ℤ) (m : Point D → ℤ) (k : ℕ) (T : Finset Tile)
    (hr : Rectangles D τ T) (ht : ∀ t ∈ T, t.l ≤ D + 6 ∧ t.j < width t.l)
    {δ : ℝ} (hδ : 0 < δ) (hh : ∀ t ∈ T, δ * len t.l ≤ 32 * len k ^ 3 * vol (zone τ m t k)) :
    ∑ t ∈ T, δ * len t.l ≤ 224 * len k := by
  have hn (t : Tile) (ht : t ∈ T) : (zone τ m t k).Nonempty := by
    by_contra hem
    have he := hh t ht
    rw [not_nonempty_iff_eq_empty.mp hem, vol, mass, sum_empty, mul_zero, mul_zero] at he
    exact (not_le_of_gt (by unfold len; positivity)) he
  have hw : 1 ≤ (width k : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hl : 0 ≤ len k := by unfold len; positivity
  apply le_trans (packing T Tile.l (fun t => zone τ m t k) (fun t => δ * len t.l)
    (fun _ => 224 * len k) (fun _ => by positivity) hn ?_)
  · rw [mass, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
      show len (D + 6) * width (D + 6) = 1 by rw [len, inv_mul_cancel₀ (by positivity)], one_mul]
  intro S hS t htS hmin
  have hsub : S ⊆ T.filter fun u => base τ u.l t.b = base τ u.l u.b := by
    intro u hu
    obtain ⟨hle, hd⟩ := hmin u hu
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hd
    exact mem_filter.mpr ⟨hS hu, base_of_overlap hle (mem_filter.mp hx).2.1 (mem_filter.mp hx').2.1⟩
  have hdis : (S : Set Tile).PairwiseDisjoint (fun u => cell D u.l u.j) :=
    fun _ hu _ hv hne => hr t.b (hsub hu) (hsub hv) hne
  have hvol : ∑ u ∈ S, len u.l ≤ 7 * width k * len t.l := by
    let x := center D t.l t.j
    have hi : (S.biUnion fun u => cell D u.l u.j) ⊆
        univ.filter fun y => gap x y ≤ ↑(3 * width k) * len t.l := by
      intro y hy
      obtain ⟨u, hu, hy⟩ := mem_biUnion.mp hy
      obtain ⟨hle, hd⟩ := hmin u hu
      obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.mp hd
      have hx : gap x z ≤ width k * len t.l := by rw [gap_comm]; exact (mem_filter.mp hz).2.2
      have hzy := (gap_triangle z (center D u.l u.j) y).trans (add_le_add
        (mem_filter.mp hz').2.2 ((gap_comm _ _).le.trans (gap_center_le (ht u (hS hu)).1 hy)))
      have hlu := len_antitone hle
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [Nat.cast_mul, Nat.cast_ofNat]
      nlinarith [gap_triangle x z y, mul_le_mul_of_nonneg_left hlu (Nat.cast_nonneg (width k)),
        mul_le_mul_of_nonneg_right hw (show 0 ≤ len t.l by unfold len; positivity)]
    rw [sum_congr rfl (fun u hu => (vol_cell (ht u (hS hu)).1 (ht u (hS hu)).2).symm),
      ← vol_biUnion hdis]
    apply ((vol_mono hi).trans (vol_ball_le (ht t (hS htS)).1 x (3 * width k))).trans
    apply mul_le_mul_of_nonneg_right _ (by unfold len; positivity)
    rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hvol hδ.le).trans
  have hh' := mul_le_mul_of_nonneg_left (hh t (hS htS)) (show 0 ≤ 7 * (width k : ℝ) by positivity)
  rw [mul_left_comm] at hh'
  apply hh'.trans
  have hsq : len k ^ 2 ≤ len k := pow_le_of_le_one hl (by
    exact inv_le_one_of_one_le₀ hw) (by decide)
  have hw' : (width k : ℝ) * len k = 1 := by rw [len, mul_inv_cancel₀ (by positivity)]
  calc
    _ = 224 * len k ^ 2 * vol (zone τ m t k) := by
      linear_combination 224 * len k ^ 2 * vol (zone τ m t k) * hw'
    _ ≤ 224 * len k * vol (zone τ m t k) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by unfold vol mass len; positivity)
    _ = _ := by simp only [vol, mass, sum_const, nsmul_eq_mul]; ring

/-- A top of a nonempty tree is a valid time index on the grid. -/
theorem valid_top {B D : ℕ} {τ : ℤ} {P : Finset Tile} (hp : P ⊆ tiles B D τ)
    {t : Tile} (ht : t ∈ tops P) : t.l ≤ D + 6 ∧ t.j < width t.l := by
  obtain ⟨p, h, ⟨hl, hj⟩, _⟩ := mem_tops.mp ht
  obtain ⟨⟨_, hd⟩, hi, _⟩ := mem_tiles.mp (hp h)
  refine ⟨by omega, ?_⟩
  rw [← hj, Nat.div_lt_iff_lt_mul (by unfold width; positivity), width, width, ← pow_add,
    Nat.add_sub_of_le hl]
  exact hi

open Classical in
private theorem remove_ssubset {P : Finset Tile} {t : Tile} (h : t ∈ tops P) :
    (P.filter fun p => ¬p.below t) ⊂ P := by
  obtain ⟨p, hp, hpt⟩ := mem_tops.mp h
  exact ⟨filter_subset _ _, fun h' => (mem_filter.mp (h' hp)).2 hpt⟩

private theorem density_partition {B D : ℕ} {τ : ℤ} (m : Point D → ℤ) (δ : ℝ)
    {P : Finset Tile} (hp : P ⊆ tiles B D τ) :
    ∃ R T U, Partition P R T U ∧ Density τ m R δ ∧ Rectangles D τ T ∧
      ∀ t ∈ T, δ * len t.l < densityAt τ m t := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
  let high := fun t : Tile => δ * len t.l < densityAt τ m t
  rcases ((tops P).filter high).eq_empty_or_nonempty with hem | hn
  · refine ⟨P, ∅, fun _ => ∅, empty_partition _, ?_, by simp [Rectangles], by simp⟩
    intro t ht
    exact le_of_not_gt fun he => notMem_empty t (hem ▸
      (show t ∈ (tops P).filter high from mem_filter.mpr ⟨mem_tops.mpr ht, he⟩))
  obtain ⟨t, ht, hmin⟩ := exists_min_image _ Tile.l hn
  obtain ⟨ht', htδ⟩ := mem_filter.mp ht
  let Q := P.filter fun p => ¬p.below t
  have hQ : Q ⊆ P := filter_subset _ _
  obtain ⟨R, T, U, hpart, hr, hd, hδ⟩ := ih Q (remove_ssubset ht') (hQ.trans hp)
  obtain ⟨_, V, hpart', _, _⟩ := extend_partition ht' hpart
  refine ⟨R, insert t T, V, hpart', hr, ?_, fun u hu => ?_⟩
  · intro n
    have hdist (u : Tile) (hu : u ∈ T) (hnt : base τ t.l n = base τ t.l t.b)
        (hnu : base τ u.l n = base τ u.l u.b) : Disjoint (cell D t.l t.j) (cell D u.l u.j) := by
      obtain ⟨p, hpU⟩ := hpart.nonempty u hu
      have hpQ := hpart.subset hu hpU
      have hpu := hpart.below u hu p hpU
      have hpP := hQ hpQ
      have hl := hmin u (mem_filter.mpr ⟨mem_tops.mpr ⟨p, hpP, hpu⟩, hδ u hu⟩)
      have hf := base_of_overlap hl hnt hnu
      refine disjoint_left.mpr fun x hx hy => (mem_filter.mp hpQ).2 ⟨?_, ?_⟩
      · have hut := inside_of_meet (valid_top hp (mem_tops.mpr ⟨p, hpP, hpu⟩)).1 hl hy hx
        refine ⟨hl.trans hpu.1.1, ?_⟩
        rw [← hut.2, ← hpu.1.2, Nat.div_div_eq_div_mul, width, width, width, ← pow_add,
          show p.l - u.l + (u.l - t.l) = p.l - t.l by have := hpu.1.1; omega]
      · rw [contains_iff (hp hpP), ← base_base τ hpu.1.1 t.b, hf, base_base τ hpu.1.1]
        exact (contains_iff (hp hpP)).mp hpu.2
    intro i hi j hj hne
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with h | hj
    · exact (hne h.symm).elim
    · exact hdist j hj hi' hj'
    · subst j; exact (hdist i hi hj' hi').symm
    · exact hd n (mem_filter.mpr ⟨hi, hi'⟩) (mem_filter.mpr ⟨hj, hj'⟩) hne
  · rcases mem_insert.mp hu with rfl | hu
    · exact htδ
    · exact hδ _ hu

/-- A tile collection splits into a remainder of density at most `δ > 0` and trees
whose total top length is at most a constant times `1/δ`. -/
theorem select_density : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} (m : Point D → ℤ)
    {P : Finset Tile}, P ⊆ tiles B D τ → ∀ δ : ℝ, 0 < δ →
    ∃ R T U, Partition P R T U ∧ Density τ m R δ ∧ δ * ∑ t ∈ T, len t.l ≤ C := by
  classical
  refine ⟨448, by norm_num, ?_⟩
  intro B D τ m P hp δ hδ
  obtain ⟨R, T, U, hpart, hr, hd, hh⟩ := density_partition m δ hp
  refine ⟨R, T, U, hpart, hr, ?_⟩
  choose! k hk using fun t ht => witness_zone τ m t hδ (hh t ht)
  rw [mul_sum, ← sum_fiberwise_of_maps_to (t := T.image k) (g := k)
    (fun i hi => mem_image_of_mem k hi)]
  apply le_trans (sum_le_sum (g := fun j => 224 * len j) ?_)
  · rw [← mul_sum]
    have he := sum_len_le (T.image k) 0 (fun _ _ => Nat.zero_le _)
    rw [show len 0 = 1 by simp [len, width]] at he
    linarith
  · intro j _
    apply zone_pack τ m j _ _ (fun t ht => valid_top hp (hpart.top (mem_filter.mp ht).1)) hδ
    · intro t ht; rw [← (mem_filter.mp ht).2]; exact hk _ (mem_filter.mp ht).1
    · intro n i hi r hr hne
      exact hd n (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩)
        (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩) hne

/-- Passing to a subcollection does not increase the upper-tree energy at a given top. -/
theorem upperEnergy_mono {P Q : Finset Tile} (h : P ⊆ Q) (a : Tile → ℂ) (t : Tile) :
    upperEnergy a P t ≤ upperEnergy a Q t := by
  classical
  unfold upperEnergy
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) (fun _ _ _ => sq_nonneg _)

/-- At threshold `s/2`, the remainder satisfies the size bound and the selected trees
have separated upper tiles with upper energy exceeding `(s/2)²` times top length. -/
theorem select_size {B D : ℕ} {τ : ℤ} (a : Tile → ℂ) {P : Finset Tile}
    (hP : P ⊆ tiles B D τ) (s : ℝ) :
    ∃ R T U, Partition P R T U ∧ Size a R (s / 2) ∧ Separated D T U ∧
      ∀ t ∈ T, (s / 2) ^ 2 * len t.l < upperEnergy a (U t) t := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
  let high := fun t : Tile => (s / 2) ^ 2 * len t.l < upperEnergy a P t
  have eligible (t : Tile) (he : high t) : t ∈ tops P := by
    by_contra hn
    have hz : (P.filter fun p => p.below t ∧ p.right t.b) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p hp => hn (mem_tops.mpr
        ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
    unfold high upperEnergy at he
    rw [hz, sum_empty] at he
    exact (not_lt.mpr (by unfold len; positivity)) he
  rcases ((tops P).filter high).eq_empty_or_nonempty with h | h
  · refine ⟨P, ∅, fun _ => ∅, empty_partition _, fun t => le_of_not_gt fun he => ?_,
      by simp [Separated], by simp⟩
    have hm : t ∈ (tops P).filter high := mem_filter.mpr ⟨eligible t he, he⟩
    simp [h] at hm
  obtain ⟨v, hv, hmin⟩ := exists_min_image _ Tile.b h
  obtain ⟨hv', he⟩ := mem_filter.mp hv
  let Q := P.filter fun p => ¬p.below v
  have hQ : Q ⊆ P := filter_subset _ _
  obtain ⟨R, T, U, hpart, hsize, hsep, hheavy⟩ := ih Q (remove_ssubset hv') (hQ.trans hP)
  obtain ⟨_, V, hpart', hvV, hvU⟩ := extend_partition hv' hpart
  have hvmin (u : Tile) (hu : u ∈ insert v T) : v.b ≤ u.b := by
    rcases mem_insert.mp hu with h | h
    · exact h ▸ le_rfl
    · have hx := lt_of_lt_of_le (hheavy u h) (upperEnergy_mono ((hpart.subset h).trans hQ) a u)
      exact hmin u (mem_filter.mpr ⟨eligible u hx, hx⟩)
  refine ⟨R, insert v T, V, hpart', hsize, ?_, ?_⟩
  · intro t ht u hu p hp hpt r hr hru hl hpr hn
    have hp' := hP (hpart'.subset ht hp)
    have hr' := hP (hpart'.subset hu hr)
    have hw : 0 < (width r.l : ℤ) := by unfold width; positivity
    have hnr := nested hr' hp' hl (show r.contains r.b from ⟨le_rfl, by omega⟩) hpr
      (Tile.right_contains hru)
    have hlt : u.b < t.b := by
      have hh := mt hnr.2.mp hn
      have hh' := hnr.1
      unfold Tile.right at hpt hh; unfold Tile.contains at hh'; omega
    have ht' : t ∈ T := (mem_insert.mp ht).resolve_left (by
      intro het; have := hvmin u hu; rw [het] at hlt; omega)
    rw [hvU _ ht'] at hp
    rcases mem_insert.mp hu with hu' | hu'
    · subst u
      apply disjoint_left.mpr
      intro x hx hy
      have hno := (mem_filter.mp (hpart.subset ht' hp)).2
      have hd := (mem_tiles.mp hp').1.2
      have hu' := (hpart'.below v hu r hr).1.1
      exact hno ⟨inside_of_meet (by omega) (by omega) hx hy, hnr.1⟩
    · rw [hvU _ hu'] at hr
      exact hsep t ht' u hu' p hp hpt r hr hru hl hpr hn
  · intro t ht
    rcases mem_insert.mp ht with ht | ht
    · subst t
      simpa [hvV, upperEnergy, filter_filter, high] using he
    · rw [hvU _ ht]; exact hheavy t ht

end MathlibExt.Analysis.HarmonicAnalysis.Carleson
