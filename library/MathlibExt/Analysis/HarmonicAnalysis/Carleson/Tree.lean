/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Smoothing

/-!
# The single-tree estimate

At a stopping cell `J` the scale `2 |J|` is bounded directly by density, not by
passing to a common ancestor. The ancestor used for the larger scales has length `4 |J|`.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Analysis.HarmonicAnalysis.Carleson

/-- A cell is clear if no tile of length at most twice its length has its left endpoint
within four cell lengths. This fixed enlargement avoids choices at endpoints. -/
private def Clear (D : ℕ) (U : Finset Tile) (l j : ℕ) : Prop :=
  ∀ p ∈ U, l ≤ p.l + 1 → 4 * len l < gap (center D l j) (center D p.l p.j)

/-- First clear cell on a dyadic chain: its parent fails the separation test. -/
private def Stops (D : ℕ) (U : Finset Tile) (l j : ℕ) : Prop :=
  0 < l ∧ l ≤ D + 6 ∧ j < width l ∧ Clear D U l j ∧ ¬Clear D U (l - 1) (j / 2)

private theorem len_succ (l : ℕ) : len (l + 1) = len l / 2 := by
  simp only [len, width, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_inv]; ring

private theorem len_mul (l : ℕ) : (width l : ℝ) * len l = 1 := by
  rw [len, mul_inv_cancel₀ (by positivity)]

private theorem len_pos (l : ℕ) : 0 < len l := by unfold len; positivity

private theorem self_gap {D : ℕ} (x : Point D) : gap x x = 0 := by simp [gap]

private theorem gap_sym {D : ℕ} {x y z : Point D} {a b : ℝ}
    (ha : gap x y ≤ a) (hb : gap z y ≤ b) : gap x z ≤ a + b :=
  (gap_triangle x y z).trans (add_le_add ha ((gap_comm _ _).le.trans hb))

private theorem weight_far {D l : ℕ} {x y : Point D} {a : ℝ} (h : a ≤ gap x y) :
    weight l x y * a ≤ len l := by
  rw [weight, inv_mul_le_iff₀ (by unfold gap len; positivity), add_mul, one_mul,
    mul_right_comm, len_mul, one_mul]
  exact h.trans (le_add_of_nonneg_left (len_pos _).le)

private theorem weight_cap {D l : ℕ} {x y : Point D} {a : ℝ} (h : gap x y ≤ a * len l) :
    weight l x y * (1 + a) ≥ 1 := by
  rw [weight, ge_iff_le, le_inv_mul_iff₀ (by unfold gap len; positivity)]
  have ht := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (width l))
  rw [mul_left_comm, len_mul, mul_one] at ht
  linarith

private theorem mass_mono {D : ℕ} {A B : Finset (Point D)} (h : A ⊆ B) {f g : Point D → ℝ}
    (hle : ∀ x ∈ A, f x ≤ g x) (hg : ∀ x, 0 ≤ g x) : mass A f ≤ mass B g := by
  exact mul_le_mul_of_nonneg_left ((sum_le_sum hle).trans
    (sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hg x))) (len_pos _).le

private theorem mass_norm_sum {D : ℕ} (A : Finset (Point D)) (U : Finset Tile)
    (f : Tile → Point D → ℂ) :
    mass A (fun x => ‖∑ p ∈ U, f p x‖) ≤ ∑ p ∈ U, mass A (fun x => ‖f p x‖) := by
  simp only [mass, ← mul_sum]
  conv_rhs => rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => norm_sum_le _ _) (len_pos _).le

private theorem tile_mass : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    U ⊆ tiles B D τ → ∀ {a d : Tile → ℂ} {s δ : ℝ} {m : Point D → ℤ}, 0 < s →
    Size a U s → Density τ m U δ → (∀ p ∈ U, ‖d p‖ ≤ 1) → ∀ (ν : ℤ) (p : Tile), p ∈ U →
    ∀ (A : Finset (Point D)) (L : ℝ), 0 ≤ L →
    (∀ x ∈ A, weight p.l x (center D p.l p.j) ^ 8 ≤ L) →
    mass A (fun x => ‖term a d ν (m x) p x‖) ≤ C * (1 + |(ν : ℝ)|) ^ 12 * s * δ * len p.l * L := by
  obtain ⟨C, hC, hpack⟩ := packet_le
  refine ⟨C, hC, ?_⟩
  intro B D τ U hU a d s δ m hs ha hm hd ν p hp A L hL hw
  obtain ⟨hl, hl'⟩ := (mem_tiles.mp (hU hp)).1
  have hpt : p.below p := by
    exact ⟨⟨le_rfl, by simp [width]⟩, le_rfl, lt_add_of_pos_right _ (by unfold width; positivity)⟩
  have hden := hm p ⟨p, hp, hpt⟩
  let K := C * (1 + |(ν : ℝ)|) ^ 12 * s * L
  have hK : 0 ≤ K := by unfold K; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left hden hK).trans_eq (by unfold K; ring))
  conv_rhs => rw [densityAt, mass, mul_left_comm K, mul_sum]
  apply mass_mono (subset_univ A)
  · intro x hx
    rw [term]
    split_ifs with hright hb hb
    · simp only [norm_mul, norm_phase, mul_one]
      apply (mul_le_mul (mul_le_mul (hd p hp) (coeff_le hU hs.le ha hp) (norm_nonneg _)
        zero_le_one) (hpack ν p hl hl' x) (norm_nonneg _) (by positivity)).trans
      have hf : Real.sqrt (len p.l) * Real.sqrt (width p.l) = 1 := by
        rw [len, Real.sqrt_inv, inv_mul_cancel₀ (by positivity)]
      let w := weight p.l x (center D p.l p.j)
      trans C * (1 + |(ν : ℝ)|) ^ 12 * s * w ^ 8 * w ^ 4
      · apply le_of_eq; unfold w
        linear_combination C * (1 + |(ν : ℝ)|) ^ 12 * s * weight p.l x (center D p.l p.j) ^ 12 * hf
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw x hx)
          (by positivity)) (by positivity)
    · exact (hb (((contains_iff (hU hp)).mp (Tile.right_contains hright)).trans
        ((contains_iff (hU hp)).mp hpt.2).symm)).elim
    · rw [norm_zero]; positivity
    · rw [norm_zero, mul_zero]
  · intro x; split <;> positivity

/-- Time cells no longer than twice the stopping cell are controlled directly. -/
private theorem short_mass_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {a d : Tile → ℂ} {s δ : ℝ} {m : Point D → ℤ}, 0 < s → 0 < δ →
    Size a U s → Density τ m U δ → (∀ p ∈ U, ‖d p‖ ≤ 1) →
    ∀ (ν : ℤ) {l j : ℕ}, Stops D U l j →
      mass (cell D l j) (fun x => ‖model a d ν m (U.filter fun p => l ≤ p.l + 1) x‖) ≤
        C * (1 + |(ν : ℝ)|) ^ 12 * s * δ * len l := by
  obtain ⟨C, hC, htile⟩ := tile_mass
  obtain ⟨E, hE, he⟩ := sum_centers_le
  refine ⟨16 * C * E, by positivity, ?_⟩
  intro B D τ U hU t ht a d s δ m hs hδ ha hm hd ν l j hstop
  let V := U.filter fun p => l ≤ p.l + 1
  let K := C * (1 + |(ν : ℝ)|) ^ 12 * s * δ
  let y := center D l j
  let J := cell D l j
  let F := fun p x => term a d ν (m x) p x
  have hK : 0 ≤ K := by unfold K; positivity
  have hv : V ⊆ U := filter_subset _ _
  apply (mass_norm_sum J V F).trans
  let L := V.image Tile.l
  rw [← sum_fiberwise_of_maps_to (s := V) (t := L) (g := Tile.l)
    (fun p hp => mem_image_of_mem _ hp)]
  have hlevel (k : ℕ) (hk : k ∈ L) :
      ∑ p ∈ V with p.l = k, mass J (fun x => ‖F p x‖) ≤ K * 4 * E * len k := by
    let S := V.filter fun p => p.l = k
    have hsu : S ⊆ U := (filter_subset _ _).trans hv
    obtain ⟨q, hq, hqk⟩ := mem_image.mp hk
    have hlk := (mem_tiles.mp (hU (hv hq))).1.2
    have hsum := (tree_centers (hsu.trans hU) t (fun p hp => ht _ (hsu hp)) k
      (fun _ hp => (mem_filter.mp hp).2) y).trans (he (by omega : k ≤ D + 6) y)
    rw [mul_right_comm _ E]
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) (len_pos k).le))
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpV, hpk⟩ := mem_filter.mp hp
    let z := center D p.l p.j
    rw [← hpk]
    apply le_trans (htile hU hs ha hm hd ν p (hv hpV) J (4 * weight p.l y z ^ 2)
      (by positivity) ?_) (by unfold K z; exact le_of_eq (by ring))
    intro x hx
    have hw := weight_mem p.l x z
    have hgap : gap x y ≤ len l := gap_center_le hstop.2.1 hx
    have hsep : 4 * len l < gap y z := hstop.2.2.2.1 p (hv hpV) (mem_filter.mp hpV).2
    have hdist : gap y z ≤ 2 * gap x z := by
      have htri := gap_triangle y x z
      rw [gap_comm y x] at htri
      linarith [len_pos l]
    have hwt : weight p.l x z ≤ 2 * weight p.l y z := by
      rw [weight, weight, ← div_eq_mul_inv, le_div_iff₀ (by unfold gap len; positivity),
        inv_mul_le_iff₀ (by unfold gap len; positivity)]
      linarith [mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg (width p.l))]
    exact (pow_le_pow_of_le_one hw.1 hw.2 (by decide : 2 ≤ 8)).trans
      ((pow_le_pow_left₀ hw.1 hwt 2).trans_eq (by ring))
  apply (sum_le_sum hlevel).trans
  rw [← mul_sum]
  have hl := sum_len_le L (l - 1) (by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    have := (mem_filter.mp hp).2; omega)
  have heq : len (l - 1) = 2 * len l := by
    have ht := len_succ (l - 1)
    rw [Nat.sub_add_cancel hstop.1] at ht; linarith
  rw [heq] at hl
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ K * 4 * E)).trans_eq (by unfold K; ring)

/-- The selector of the longer scales is supported on a small part of a stopping cell. -/
private theorem long_support_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {δ : ℝ} {m : Point D → ℤ}, 0 < δ → Density τ m U δ → ∀ {l j : ℕ}, Stops D U l j →
    ∃ A ⊆ cell D l j, mass A (fun _ => 1) ≤ C * δ * len l ∧
      ∀ x ∈ cell D l j, ∀ p ∈ U, p.l + 2 ≤ l → p.right (m x) → x ∈ A := by
  refine ⟨2500, by norm_num, ?_⟩
  intro B D τ U hU t ht δ m hδ hd l j hstop
  by_cases hsmall : l < 2
  · exact ⟨∅, empty_subset _, by rw [mass, sum_empty, mul_zero]; unfold len; positivity,
      fun _ _ p _ h => by omega⟩
  have hp := hstop.2.2.2.2
  unfold Clear at hp
  push Not at hp
  obtain ⟨p, hp, hlp, hg⟩ := hp
  let q : Tile := ⟨l - 2, p.j / width (p.l - (l - 2)), t.b⟩
  have hq : p.below q := ⟨⟨by unfold q; dsimp; omega, rfl⟩, (ht p hp).2⟩
  have hparent : len (l - 1) = 2 * len l := by
    have hh := len_succ (l - 1); rw [Nat.sub_add_cancel hstop.1] at hh; linarith
  have hlen : len q.l = 4 * len l := by
    have hh := len_succ (l - 2)
    rw [show l - 2 + 1 = l - 1 by omega, hparent] at hh
    change len (l - 2) = _; linarith
  let A := (cell D l j).filter fun x => base τ q.l (m x) = base τ q.l q.b
  have hsub : A ⊆ cell D l j := filter_subset _ _
  refine ⟨A, hsub, ?_, ?_⟩
  · have he : mass A (fun _ => (1 : ℝ)) ≤ 625 * densityAt τ m q := by
      conv_rhs => rw [densityAt, mass, mul_left_comm (625 : ℝ), mul_sum]
      apply mass_mono (subset_univ _)
      · intro x hx
        rw [ite_eq_left (mem_filter.mp hx).2]
        have hc := hstop.2.1
        have hpar : x ∈ cell D (l - 1) (j / 2) := by
          have h₁ : (Tile.mk l j 0).inside ⟨l - 1, j / 2, 0⟩ := by
            simp only [Tile.inside]; rw [show l - (l - 1) = 1 by omega]; exact ⟨by omega, rfl⟩
          exact cell_subset hc h₁ (hsub hx)
        have hy := gap_center_le (by omega) hpar
        have hz := (gap_triangle _ _ _).trans (add_le_add hy hg)
        obtain ⟨⟨_, hpd⟩, hj, _⟩ := mem_tiles.mp (hU hp)
        have hpd' : p.l ≤ D + 6 := by omega
        have hi := cell_subset hpd' hq.1 (center_mem hpd' hj)
        have hdist := (gap_triangle _ _ _).trans (add_le_add hz
          (gap_center_le (hq.1.1.trans hpd') hi))
        have hw := weight_cap (show gap x (center D q.l q.j) ≤ 4 * len q.l by
          linarith [len_pos l])
        exact (le_of_eq (one_pow 4).symm).trans ((pow_le_pow_left₀ zero_le_one hw 4).trans_eq
          (by ring))
      · intro x; split <;> positivity
    exact he.trans ((mul_le_mul_of_nonneg_left (hd q ⟨p, hp, hq⟩)
      (by norm_num : (0 : ℝ) ≤ 625)).trans_eq (by rw [hlen]; ring))
  · intro x hx r hr hl hright
    have hm := (contains_iff (hU hr)).mp (Tile.right_contains hright)
    have ht' := (contains_iff (hU hr)).mp (ht _ hr).2
    have hle : r.l ≤ q.l := by change r.l ≤ l - 2; omega
    refine mem_filter.mpr ⟨hx, ?_⟩
    change base τ q.l (m x) = base τ q.l t.b
    rw [← base_base τ hle, hm, ← ht', base_base τ hle]

private theorem first_clear {B D : ℕ} {τ : ℤ} {U : Finset Tile}
    (hU : U ⊆ tiles B D τ) (hu : U.Nonempty) (x : Point D) :
    ∃ l : ℕ, let j := x.val / width (D + 6 - l)
      Stops D U l j ∧ ∀ k < l, ¬Clear D U k (x.val / width (D + 6 - k)) := by
  classical
  let P := fun l => Clear D U l (x.val / width (D + 6 - l))
  have hend : P (D + 6) := by
    intro p hp h
    have := (mem_tiles.mp (hU hp)).1.2
    omega
  have hex : ∃ l, P l := ⟨_, hend⟩
  let l := Nat.find hex
  have hl : l ≤ D + 6 := Nat.find_min' hex hend
  have hc : P l := Nat.find_spec hex
  have hmin (k : ℕ) (hk : k < l) : ¬P k := Nat.find_min hex hk
  let j := x.val / width (D + 6 - l)
  have hj : j < width l := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (x.val_lt.trans_eq (width_mul hl).symm)
  have hpos : 0 < l := by
    by_contra! hh
    obtain ⟨p, hp⟩ := hu
    have h := hc p hp (by omega)
    have hg : gap (center D l j) (center D p.l p.j) ≤ 1 := by
      rw [gap, len, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)
    change 4 * len l < gap (center D l j) (center D p.l p.j) at h
    have he : len l = 1 := by rw [show l = 0 by omega]; simp [len, width]
    linarith
  refine ⟨l, ⟨hpos, hl, hj, hc, ?_⟩, hmin⟩
  have he := hmin (l - 1) (by omega)
  have hx : x ∈ cell D l j := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hidx := ancestor_index (p := ⟨l, j, 0⟩) (t := ⟨l - 1, 0, 0⟩) hl (Nat.sub_le _ _) hx
  change x.val / width (D + 6 - (l - 1)) = j / width (l - (l - 1)) at hidx
  rw [show l - (l - 1) = 1 by omega] at hidx
  unfold P at he
  rw [hidx] at he
  exact he

private theorem stopping_cover {B D : ℕ} {τ : ℤ} {U : Finset Tile}
    (hU : U ⊆ tiles B D τ) (hu : U.Nonempty) (t : Tile) (ht : ∀ p ∈ U, p.below t) :
    let J := fun q : ℕ × ℕ => cell D q.1 q.2
    ∃ S : Finset (ℕ × ℕ), (∀ q ∈ S, Stops D U q.1 q.2) ∧ (S : Set _).PairwiseDisjoint J ∧
      vol (S.biUnion J) ≤ 9 * len t.l ∧
      ∀ x : Point D, x ∉ S.biUnion J → 2 * len t.l < gap x (center D t.l t.j) := by
  classical
  intro J
  choose l hl using first_clear hU hu
  let Q := fun x => (l x, x.val / width (D + 6 - l x))
  let A := univ.filter fun x => gap x (center D t.l t.j) ≤ 2 * len t.l
  let S := A.image Q
  have hstop (q : ℕ × ℕ) (hq : q ∈ S) : Stops D U q.1 q.2 := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hq; exact (hl x).1
  have hx (x : Point D) : x ∈ J (Q x) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hmin (q : ℕ × ℕ) (hq : q ∈ S) (k : ℕ) (hk : k < q.1) (z : Point D) (hz : z ∈ J q) :
      ¬Clear D U k (z.val / width (D + 6 - k)) := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hq
    have hn := (hl x).2 k hk
    have hidx (y : Point D) (hy : y ∈ J (Q x)) := ancestor_index
      (p := ⟨(Q x).1, (Q x).2, 0⟩) (t := ⟨k, 0, 0⟩) (hl x).1.2.1 hk.le hy
    rw [hidx z hz, ← hidx x (hx x)]; exact hn
  have hd : (S : Set _).PairwiseDisjoint J := by
    intro p hp q hq hne
    refine disjoint_left.mpr fun z hz hz' => ?_
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · have hn := hmin q hq p.1 h z hz'
      rw [(mem_filter.mp hz).2] at hn; exact hn (hstop p hp).2.2.2.1
    · have hi := (mem_filter.mp hz).2
      rw [h] at hi
      exact hne (Prod.ext h (hi.symm.trans (mem_filter.mp hz').2))
    · have hn := hmin p hp q.1 h z hz
      rw [(mem_filter.mp hz').2] at hn; exact hn (hstop q hq).2.2.2.1
  refine ⟨S, hstop, hd, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hu
    obtain ⟨⟨_, hpD⟩, hj, _⟩ := mem_tiles.mp (hU hp)
    have htop := valid_top hU (mem_tops.mpr ⟨p, hp, ht _ hp⟩)
    have hpd : p.l ≤ D + 6 := by omega
    have hc := gap_center_le htop.1 (cell_subset hpd (ht p hp).1 (center_mem hpd hj))
    have hsub : S.biUnion J ⊆ univ.filter fun z => gap (center D t.l t.j) z ≤
        (↑(4 : ℕ) : ℝ) * len t.l := by
      intro z hz
      obtain ⟨q, hq, hzq⟩ := mem_biUnion.mp hz
      obtain ⟨x, hxa, rfl⟩ := mem_image.mp hq
      have hxt := (mem_filter.mp hxa).2
      have hxl := gap_center_le (hl x).1.2.1 (hx x)
      have hz' := gap_center_le (hl x).1.2.1 hzq
      have hlen : len (l x) ≤ len t.l := by
        by_contra! hlt
        have hle : l x ≤ t.l := le_of_not_gt fun h => hlt.not_ge (len_antitone h.le)
        have hdist := (hl x).1.2.2.2.1 p hp (hle.trans ((ht p hp).1.1.trans (Nat.le_succ _)))
        have hb := gap_sym hxt hc
        have hh := gap_triangle (center D (l x) (Q x).2) x (center D p.l p.j)
        rw [gap_comm _ x] at hh
        linarith
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hh := gap_sym hxl hz'
      rw [Nat.cast_ofNat, gap_comm]
      have hg := gap_triangle z x (center D t.l t.j)
      rw [gap_comm z x] at hg
      linarith
    refine (vol_mono hsub).trans ((vol_ball_le htop.1 _ 4).trans_eq ?_)
    norm_num
  · intro x hnx
    exact lt_of_not_ge fun he => hnx (mem_biUnion.mpr
      ⟨Q x, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, he⟩), hx x⟩)

private theorem outside_mass : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {a d : Tile → ℂ} {s δ : ℝ} {m : Point D → ℤ}, 0 < s → 0 < δ →
    Size a U s → Density τ m U δ → (∀ p ∈ U, ‖d p‖ ≤ 1) → ∀ (ν : ℤ) (A : Finset (Point D)),
    (∀ x ∈ A, 2 * len t.l < gap x (center D t.l t.j)) →
    mass A (fun x => ‖model a d ν m U x‖) ≤ C * (1 + |(ν : ℝ)|) ^ 12 * s * δ * len t.l := by
  obtain ⟨C, hC, htile⟩ := tile_mass
  refine ⟨2 * C, by positivity, ?_⟩
  intro B D τ U hU t ht a d s δ m hs hδ ha hm hd ν A hA
  let K := C * (1 + |(ν : ℝ)|) ^ 12 * s * δ
  have hK : 0 ≤ K := by unfold K; positivity
  let F := fun p x => term a d ν (m x) p x
  apply (mass_norm_sum A U F).trans
  let L := U.image Tile.l
  rw [← sum_fiberwise_of_maps_to (s := U) (t := L) (g := Tile.l)
    (fun p hp => mem_image_of_mem _ hp)]
  have hlevel (l : ℕ) (hl : l ∈ L) :
      ∑ p ∈ U with p.l = l, mass A (fun x => ‖F p x‖) ≤ K * len l := by
    let S := U.filter fun p => p.l = l
    let I := fun p : Tile => cell D p.l p.j
    obtain ⟨p, hp, he⟩ := mem_image.mp hl
    have htop := valid_top hU (mem_tops.mpr ⟨p, hp, ht p hp⟩)
    have hsub (r : Tile) (hr : r ∈ S) : I r ⊆ cell D t.l t.j := by
      have hu := (mem_filter.mp hr).1
      have hd := (mem_tiles.mp (hU hu)).1.2
      exact cell_subset (by omega) (ht r hu).1
    have hi : (S : Set Tile).PairwiseDisjoint I := by
      intro p hp q hq hne
      obtain ⟨hp, hpl⟩ := mem_filter.mp hp
      obtain ⟨hq, hql⟩ := mem_filter.mp hq
      have hh := hpl.trans hql.symm
      have hb := same_base (hU hp) (hU hq) hh (ht _ hp).2 (ht _ hq).2
      refine disjoint_left.mpr fun x hx hy => hne ?_
      have hj := (mem_filter.mp hx).2
      rw [hh] at hj
      have := hj.symm.trans (mem_filter.mp hy).2
      cases p; cases q; simp_all only
    have hv : ∑ p ∈ S, len p.l ≤ len t.l := by
      rw [← vol_cell htop.1 htop.2]
      have hv' (q : Tile) (hq : q ∈ S) : len q.l = vol (I q) := by
        obtain ⟨⟨_, hh⟩, hj, _⟩ := mem_tiles.mp (hU (mem_filter.mp hq).1)
        exact (vol_cell (by omega) hj).symm
      rw [sum_congr rfl hv', ← vol_biUnion hi]
      exact vol_mono (fun _ hx => by
        obtain ⟨q, hq, hh⟩ := mem_biUnion.mp hx; exact hsub q hq hh)
    calc
      _ ≤ ∑ p ∈ S, K * len p.l * (len l / len t.l) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hpU, hpl⟩ := mem_filter.mp hp
        obtain ⟨⟨_, hpd⟩, hj, _⟩ := mem_tiles.mp (hU hpU)
        apply htile hU hs ha hm hd ν p hpU A _ (div_nonneg (len_pos _).le (len_pos _).le)
        intro x hx
        have hh := gap_center_le htop.1 (hsub p hp (center_mem (by omega) hj))
        have hgap := gap_triangle x (center D p.l p.j) (center D t.l t.j)
        have hwt := weight_mem p.l x (center D p.l p.j)
        apply (pow_le_of_le_one hwt.1 hwt.2 (by decide : (8 : ℕ) ≠ 0)).trans
        rw [le_div_iff₀ (len_pos _), ← hpl]
        exact weight_far (by linarith [hA x hx])
      _ ≤ _ := by
        rw [← sum_mul, ← mul_sum]
        apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hK)
          (div_nonneg (len_pos _).le (len_pos _).le)).trans_eq
        have := len_pos t.l
        field_simp
  apply (sum_le_sum hlevel).trans
  rw [← mul_sum]
  have hl := sum_len_le L t.l (by
    intro k hk; obtain ⟨p, hp, rfl⟩ := mem_image.mp hk; exact (ht p hp).1.1)
  exact (mul_le_mul_of_nonneg_left hl hK).trans_eq (by unfold K; ring)

private theorem gap_in_cell {D l j : ℕ} (hl : l ≤ D + 6) {x y : Point D}
    (hx : x ∈ cell D l j) (hy : y ∈ cell D l j) : gap x y ≤ len l := by
  let q := width (D + 6 - l)
  have hq : 0 < q := by unfold q width; positivity
  have hb (z : Point D) (hz : z ∈ cell D l j) : j * q ≤ z.val ∧ z.val < j * q + q := by
    have h : z.val / q = j := (mem_filter.mp hz).2
    rw [← Nat.le_div_iff_mul_le hq, ← Nat.succ_mul, ← Nat.div_lt_iff_lt_mul hq]; omega
  have he : ((x - y).valMinAbs : Point D) = ↑((x.val : ℤ) - y.val) := by simp
  have hi := ZMod.natAbs_min_of_le_div_two _ _ _ he (ZMod.natAbs_valMinAbs_le _)
  have h₁ := hb x hx
  have h₂ := hb y hy
  rw [len, ← one_div, le_div_iff₀ (by positivity), mul_comm, scaled_gap hl,
    div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (show (x - y).valMinAbs.natAbs ≤ q by omega)

private theorem mass_const {D : ℕ} (A : Finset (Point D)) (c : ℝ) :
    mass A (fun _ => c) = vol A * c := by
  simp only [mass, vol, sum_const, nsmul_eq_mul]; ring

private theorem mass_plus {D : ℕ} (A : Finset (Point D)) (c : ℝ) (g : Point D → ℝ) :
    mass A (fun x => c + g x) = vol A * c + mass A g := by
  rw [← mass_const, mass, sum_add_distrib, mul_add]; rfl

private theorem long_mass : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {a d : Tile → ℂ} {s δ : ℝ} {m : Point D → ℤ}, 0 < s → 0 < δ →
    Size a U s → Density τ m U δ → (∀ p ∈ U, ‖d p‖ ≤ 1) → ∀ (ν : ℤ) {l j : ℕ}, Stops D U l j →
    mass (cell D l j) (fun x => ‖model a d ν m (U.filter fun p => p.l + 2 ≤ l) x‖) ≤
      C * δ * mass (cell D l j) (fun x =>
        (1 + |(ν : ℝ)|) ^ 13 * s + maximal (full a d ν t U) x) := by
  obtain ⟨C, hC, hsup⟩ := long_support_le
  obtain ⟨E, hE, hpt⟩ := long_terms_le
  refine ⟨C * E, by positivity, ?_⟩
  intro B D τ U hU t ht a d s δ m hs hδ ha hm hd ν l j hstop
  let J := cell D l j
  let F := model a d ν m (U.filter fun p => p.l + 2 ≤ l)
  let G := fun x : Point D => (1 + |(ν : ℝ)|) ^ 13 * s + maximal (full a d ν t U) x
  obtain ⟨A, hA, hvol, hsel⟩ := hsup hU t ht hδ hm hstop
  have he : mass J (fun x => ‖F x‖) = mass A (fun x => ‖F x‖) := by
    unfold mass
    congr 1; symm
    refine sum_subset hA fun x hx hn => ?_
    rw [norm_eq_zero]
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨hpU, hl⟩ := mem_filter.mp hp
    exact ite_eq_right (fun he => hn (hsel x hx p hpU hl he))
  have hi (y : Point D) (hy : y ∈ J) : mass J (fun x => ‖F x‖) ≤ C * E * δ * len l * G y := by
    have hg : 0 ≤ E * G y := (norm_nonneg _).trans (hpt hU t ht hs ha hd ν m l y y
      ((self_gap y).le.trans (len_pos _).le))
    rw [he]
    have hb : mass A (fun x => ‖F x‖) ≤ mass A (fun _ => E * G y) := by
      apply mass_mono (Subset.refl _) _ (fun _ => hg)
      exact fun x hx => hpt hU t ht hs ha hd ν m l x y (gap_in_cell hstop.2.1 (hA hx) hy)
    rw [mass_const] at hb
    exact (hb.trans (mul_le_mul_of_nonneg_right hvol hg)).trans_eq (by ring)
  apply (mul_le_mul_iff_right₀ (len_pos l)).mp
  have hsum := mul_le_mul_of_nonneg_left (sum_le_sum hi) (len_pos (D + 6)).le
  rw [← mul_sum] at hsum
  have hj : vol J = len l := vol_cell hstop.2.1 hstop.2.2.1
  calc
    _ = mass J (fun _ => mass J (fun x => ‖F x‖)) := by rw [mass_const, hj]
    _ ≤ _ := hsum.trans_eq (by unfold mass J G; ring)

private theorem maximal_full : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    Fits B D → U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {a d : Tile → ℂ} {s : ℝ}, 0 < s → Size a U s → (∀ p ∈ U, ‖d p‖ ≤ 1) →
    ∀ (ν : ℤ) (A : Finset (Point D)), vol A ≤ 9 * len t.l →
    mass A (maximal (full a d ν t U)) ≤ C * s * len t.l := by
  classical
  obtain ⟨C, hC, hmass⟩ := mass_maximal_le
  obtain ⟨E, hE, hgram⟩ := upper_combine_le
  refine ⟨C * 3 * Real.sqrt E, by positivity, ?_⟩
  intro B D τ U h hU t ht a d s hs ha hd ν A hv
  let H : Point D → ℂ := full a d ν t U
  have hH : mass univ (fun x => ‖H x‖ ^ 2) ≤ E * (s ^ 2 * len t.l) := by
    refine (hgram h hU t ht (frozen a d ν t) ν).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (ha t)) hE.le)
    unfold upperEnergy
    refine sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [frozen, norm_mul, norm_phase, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd p (mem_filter.mp hp).1)
  apply (hmass H A).trans
  have ht' := len_pos t.l
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hC.le)
    (Real.sqrt_le_sqrt hH) (Real.sqrt_nonneg _) (by positivity)).trans_eq
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), h9,
    Real.sqrt_mul hE.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  linear_combination C * 3 * Real.sqrt E * s * Real.sq_sqrt ht'.le

/-- On a grid fitting the frequency range, for synthesis multipliers of modulus at most one,
the mean absolute value of one tree is bounded by a constant times the product of its
positive size and density bounds, top length and `(1 + |ν|)¹³`. -/
theorem tree_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    Fits B D → U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {a d : Tile → ℂ} {s δ : ℝ} {m : Point D → ℤ}, 0 < s → 0 < δ →
    Size a U s → Density τ m U δ → (∀ p ∈ U, ‖d p‖ ≤ 1) → ∀ ν : ℤ,
    mass univ (fun x => ‖model a d ν m U x‖) ≤ C * (1 + |(ν : ℝ)|) ^ 13 * s * δ * len t.l := by
  obtain ⟨C, hC, hshort⟩ := short_mass_le
  obtain ⟨E, hE, hlong⟩ := long_mass
  obtain ⟨M, hM, hmax⟩ := maximal_full
  obtain ⟨K, hK, hfar⟩ := outside_mass
  refine ⟨K + 9 * C + E * (9 + M), by positivity, ?_⟩
  intro B D τ U h hU t ht a d s δ m hs hδ ha hm hd ν
  have hlt := len_pos t.l
  rcases U.eq_empty_or_nonempty with rfl | hu
  · simp only [model, sum_empty, norm_zero, mass, sum_const_zero, mul_zero]; positivity
  obtain ⟨S, hstop, hdis, hvol, hcover⟩ := stopping_cover hU hu t ht
  let J := fun q : ℕ × ℕ => cell D q.1 q.2
  let A := S.biUnion J
  let F := fun x => ‖model a d ν m U x‖
  let H : Point D → ℂ := full a d ν t U
  let b := (1 + |(ν : ℝ)|) ^ 13 * s
  let G := fun x => b + maximal H x
  have h₁ : 0 ≤ b := by unfold b; positivity
  have h₂ : s ≤ b := le_mul_of_one_le_left hs.le
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  have h₃ : (1 + |(ν : ℝ)|) ^ 12 * s ≤ b :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _))
      (by decide : 12 ≤ 13)) hs.le
  have hcell (q : ℕ × ℕ) (hq : q ∈ S) :
      mass (J q) F ≤ C * b * δ * vol (J q) + E * δ * mass (J q) G := by
    have hq' := hstop q hq
    let L := U.filter fun p => p.l + 2 ≤ q.1
    let W := U.filter fun p => q.1 ≤ p.l + 1
    have he (x : Point D) : F x ≤ ‖model a d ν m L x‖ + ‖model a d ν m W x‖ := by
      have hsum : model a d ν m L x + model a d ν m W x = model a d ν m U x := by
        have hw : W = U.filter fun p => ¬p.l + 2 ≤ q.1 := by ext p; simp [W]; omega
        rw [hw]; exact sum_filter_add_sum_filter_not _ _ _
      unfold F; rw [← hsum]; exact norm_add_le _ _
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := J q) (fun x _ => he x)) (len_pos _).le).trans
    rw [sum_add_distrib, mul_add, add_comm]
    apply add_le_add _ (hlong hU t ht hs hδ ha hm hd ν hq')
    apply (hshort hU t ht hs hδ ha hm hd ν hq').trans
    rw [show vol (J q) = len q.1 from vol_cell hq'.2.1 hq'.2.2.1, mul_assoc C _ s]
    have := len_pos q.1
    gcongr
  have hnear : mass A F ≤ 9 * C * b * δ * len t.l + E * (9 + M) * b * δ * len t.l := by
    have hm' : mass A G ≤ (9 + M) * b * len t.l := by
      apply le_trans (le_of_eq (mass_plus A b (maximal H)))
      have hmx := hmax h hU t ht hs ha hd ν A hvol
      exact (add_le_add (mul_le_mul_of_nonneg_right hvol h₁) (hmx.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hM.le) hlt.le))).trans_eq
        (by ring)
    have hunion (g : Point D → ℝ) : mass A g = ∑ q ∈ S, mass (J q) g := by
      simp only [mass, A, sum_biUnion hdis, mul_sum, J]
    rw [hunion]
    apply (sum_le_sum hcell).trans
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← vol_biUnion hdis, ← hunion]
    exact (add_le_add (mul_le_mul_of_nonneg_left hvol (by positivity : 0 ≤ C * b * δ))
      (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ E * δ))).trans_eq (by ring)
  have hout : mass Aᶜ F ≤ K * b * δ * len t.l := by
    apply (hfar hU t ht hs hδ ha hm hd ν Aᶜ (fun x hx => hcover x (mem_compl.mp hx))).trans
    rw [mul_assoc K _ s]; gcongr
  have he : mass univ F = mass A F + mass Aᶜ F := by
    rw [mass, mass, mass, ← mul_add, sum_add_sum_compl]
  exact he.le.trans ((add_le_add hnear hout).trans_eq (by unfold b; ring))

end MathlibExt.Analysis.HarmonicAnalysis.Carleson
