/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Budgets
public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Incidences
public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Scores
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Simultaneous charges for a round

Each charge is a function of the current board and time. The lower cut
charge vanishes on inactive cuts. At an active successor the bound on losses
uses both the new pair and every old kept pair. All the other estimates use
only the bounds at the current board.
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

namespace Scale

variable {V : Type} [Fintype V] [DecidableEq V] (s : Scale) {i : ℕ}
  (A : Board V) {w : Weights (Move V)} {F : Finset (Sym2 V)}

/-- Open and kept degree bounds and bounds on the common open, common kept
and mixed counts for distinct vertices at time `i`. -/
structure Good (s : Scale) (i : ℕ) (A : Board V) : Prop where
  free : ∀ x, ((nbr A.free x).card : ℝ) ≤ 2 * s.n * s.q i
  kept : ∀ x, ((nbr A.kept x).card : ℝ) ≤ 3 * s.d
  common : ∀ x y, x ≠ y → ((A.common x y).card : ℝ) ≤ (s.m : ℝ) ^ 5
  both : ∀ x y, x ≠ y → ((A.both x y).card : ℝ) ≤ 2 * s.n * s.q i ^ 2
  mixed : ∀ x y, x ≠ y → ((A.mixed x y).card : ℝ) ≤ 4 * s.d * s.q i

/-- At time `i ≤ steps`, a legal board on `n` vertices satisfying `Good i`
admits balanced weights with acceptance mass `pick i` and closure mass `rate`. -/
theorem weights (hv : Fintype.card V = s.n) (hi : i ≤ s.steps) (hs : A.Legal)
    (h : s.Good i A) : ∃ w, A.Balanced (s.pick i) s.rate w := by
  apply A.balance (s.pick_pos _).le
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have hn : x ≠ y := by rintro rfl; exact hs.free_ne _ he
    have ha := A.threats x y
    have ha' : ((A.free ∩ A.closes s(x, y)).card : ℝ) ≤
        (A.mixed x y).card + ((A.mixed y x).card : ℝ) + 1 := by
      unfold Board.mixed
      exact_mod_cast ha
    rw [Board.discard, sub_nonneg]
    exact (mul_le_mul_of_nonneg_left
      (ha'.trans (by linarith [h.mixed x y hn, h.mixed y x hn.symm]))
      (s.pick_pos i).le).trans (s.pick_safe hi)
  · have hc : A.free.card ≤ s.n ^ 2 := by
      have hu := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := V))
      rw [Fintype.card_prod, hv, ← sq] at hu
      exact (Finset.card_le_univ _).trans hu
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) s.rate_pos.le).trans s.rate_mass

/-- Charge for the open degree. -/
def freeCost (i : ℕ) (x : V) (A : Board V) :=
  charge (s.slope 85) (line i s.n (s.n / 3) (s.slope 85) (s.unit 120) (s.unit 220))
    ((nbr A.free x).card / s.q i)

/-- Charge for a common open count. -/
def bothCost (i : ℕ) (x y : V) (A : Board V) :=
  charge (s.slope 85) (line i s.n (s.n / 3) (s.slope 85) (s.unit 120) (s.unit 220))
    ((A.both x y).card / s.q i ^ 2)

/-- Charge for the kept degree. -/
def degreeCost (i : ℕ) (x : V) (A : Board V) :=
  charge (s.slope 2)
    (line i 0 (s.d / 3) (s.slope 2) (2 * s.n / s.N) (2 * s.n / s.N)) (nbr A.kept x).card

/-- Charge for a common kept count. -/
def commonCost (i : ℕ) (x y : V) (A : Board V) :=
  charge (s.slope 2)
    (line i 0 ((s.m : ℝ) ^ 5 / 3) (s.slope 2) (s.unit 53) (s.unit 53)) (A.common x y).card

/-- Charge for the mixed count. -/
def mixedCost (i : ℕ) (x y : V) (A : Board V) :=
  charge (s.slope 40)
    (line i 0 (s.d / 3) (s.slope 40) (3 * s.n / s.N) (s.unit 125)) ((A.mixed x y).card / s.q i)

/-- Upper charge on the number of open pairs in a family. -/
def openCost (i : ℕ) (F : Finset (Sym2 V)) (A : Board V) :=
  charge (s.slope 40)
    (line i F.card ((s.k : ℝ) ^ 2 / 200) (s.slope 40) 0 (s.unit 175))
    ((A.free ∩ F).card / s.q i)

/-- Upper charge on the number of kept pairs in a family. -/
def keptCost (i : ℕ) (F : Finset (Sym2 V)) (A : Board V) :=
  charge (1 / 2) (line i 0 (s.p * (s.k : ℝ) ^ 2) (1 / 2)
    ((s.k : ℝ) ^ 2 / s.N) ((s.k : ℝ) ^ 2 / s.N)) (A.kept ∩ F).card

/-- Lower charge on the number of kept pairs in a family. -/
def freshCost (i : ℕ) (F : Finset (Sym2 V)) (A : Board V) :=
  charge 1 (-s.target i) (-((A.kept ∩ F).card : ℝ))

/-- Lower charge on the number of open pairs in a family on a cut, set to
zero whenever the cut is inactive. -/
def cutCost (i : ℕ) (F : Finset (Sym2 V)) (X Y : Finset V) (A : Board V) : ℝ := by
  classical
  exact if Active (nbr A.kept) (s.m ^ 30) X Y then
    charge (s.slope 40)
      (line i (-F.card) ((s.k : ℝ) ^ 2 / 200) (s.slope 40) 0 (s.unit 175))
      (-((A.free ∩ F).card / s.q i)) else 0

variable {s A}

private theorem indicator {θ R u x : ℝ} {y : Move V → ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h : w.mean (Board.hit F) ≤ u) (hy : ∀ a, y a - x ≤ Board.hit F a) :
    w.mean (fun a ↦ charge θ (line (i + 1) 0 R θ u u) (y a)) ≤
      charge θ (line i 0 R θ u u) x := by
  refine w.upper (Board.hit F) hθ ?_ h ?_ (line_step _ _ _ _ _ _) hy
  · intro a
    rcases Board.hit_zero_one F a with e | e <;> simp [e, hθ']
  · refine le_trans (w.mean_mono ?_) h
    intro a
    rcases Board.hit_zero_one F a with e | e <;> simp [e]

theorem degree_step (hw : A.Balanced (s.pick i) s.rate w) (h : s.Good i A) (hs : A.Legal)
    (x : V) : w.mean (fun a ↦ s.degreeCost (i + 1) x (A.play a)) ≤ s.degreeCost i x A := by
  unfold degreeCost
  apply indicator (F := Board.star x) (s.slope_pos _).le
    ((s.slope_tiny (by decide)).trans (by norm_num))
  · rw [hw.mean_hit, Board.card_star]
    refine (mul_le_mul_of_nonneg_left (h.free x) (s.pick_pos _).le).trans_eq ?_
    have := s.q_pos i
    rw [pick]
    field_simp
  · intro a
    simpa only [Board.card_star] using (Board.hit_bounds hs (Board.star x) a).2

theorem common_step (hw : A.Balanced (s.pick i) s.rate w) (h : s.Good i A) (hs : A.Legal)
    (hi : i ≤ s.steps) {x y : V} (hne : x ≠ y) :
    w.mean (fun a ↦ s.commonCost (i + 1) x y (A.play a)) ≤ s.commonCost i x y A := by
  unfold commonCost
  refine indicator (s.slope_pos _).le ((s.slope_tiny (by decide)).trans (by norm_num))
    ?_ (A.common_gain hs hne)
  rw [hw.mean_hit]
  refine le_trans ?_ (s.common_drift hi)
  apply mul_le_mul_of_nonneg_left _ (s.pick_pos _).le
  have hc : (A.free ∩ A.commonPairs x y).card ≤
      (nbr A.kept y).card + (nbr A.kept x).card :=
    (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  linarith [h.kept x, h.kept y]

theorem kept_step (hw : A.Balanced (s.pick i) s.rate w) (hs : A.Legal)
    (hf : ((A.free ∩ F).card : ℝ) ≤ (s.k : ℝ) ^ 2 * s.q i) :
    w.mean (fun a ↦ s.keptCost (i + 1) F (A.play a)) ≤ s.keptCost i F A := by
  unfold keptCost
  refine indicator (by norm_num) (by norm_num) ?_ (fun a ↦ (Board.hit_bounds hs F a).2)
  rw [hw.mean_hit]
  refine (mul_le_mul_of_nonneg_left hf (s.pick_pos _).le).trans_eq ?_
  have := s.q_pos i
  rw [pick]
  field_simp

theorem fresh_step (hw : A.Balanced (s.pick i) s.rate w) (hs : A.Legal)
    (hf : (s.k : ℝ) ^ 2 / 50 * s.q i ≤ (A.free ∩ F).card) :
    w.mean (fun a ↦ s.freshCost (i + 1) F (A.play a)) ≤ s.freshCost i F A := by
  have hm : 2 * s.increment ≤ w.mean (Board.hit (A.free ∩ F)) := by
    rw [hw.mean_hit, ← Finset.inter_assoc, Finset.inter_self]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (s.pick_pos _).le)
    have := s.q_pos i
    have := s.N_pos
    rw [increment, pick]
    field_simp
    linarith
  refine le_trans ?_ (w.fresh _ s.increment (s.target i) ((A.kept ∩ F).card : ℝ)
    (Board.hit_zero_one _) hm)
  apply w.mean_mono
  intro a
  rw [freshCost, s.target_step, charge, charge, Real.exp_le_exp]
  linarith [(Board.hit_bounds hs F a).1]

private theorem loss_nonneg (F : Finset (Sym2 V)) (a : Move V) :
    0 ≤ A.loss F a := Nat.cast_nonneg _

private theorem loss_small (A : Board V) (F : Finset (Sym2 V)) (a : Move V) :
    A.loss F a ≤ ((A.removed a).card : ℝ) :=
  Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

private theorem star_variance (h : s.Good i A) {x : ℝ} (hx : x ≤ s.n) {L : Move V → ℝ}
    (hL : ∀ a, 0 ≤ L a) (hb : ∀ a, L a ≤ 2 * (A.removed a).card)
    (hm : w.mean L ≤ 2 * s.rate * x) : w.mean (fun a ↦ L a ^ 2) ≤ s.unit 215 := by
  refine le_trans ?_ (s.star_second hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [← Weights.mean_mul]
  apply w.mean_mono
  intro a
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((hb a).trans (mul_le_mul_of_nonneg_left
    (A.removed_bound h.kept (by positivity) a) (by norm_num))) (hL a)

theorem free_step (hv : Fintype.card V = s.n) (hw : A.Balanced (s.pick i) s.rate w)
    (h : s.Good i A) (hi : i < s.steps) (x : V) :
    w.mean (fun a ↦ s.freeCost (i + 1) x (A.play a)) ≤ s.freeCost i x A := by
  have hx : ((nbr A.free x).card : ℝ) ≤ s.n :=
    Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq hv)
  have hm := hw.mean_loss (Board.star x)
  rw [Board.card_star] at hm
  have hr := s.loss_rate (s.small_count hx)
  have hn := mul_nonneg s.rate_pos.le (Nat.cast_nonneg (α := ℝ) (nbr A.free x).card)
  unfold freeCost
  refine w.normalized (fun _ ↦ 0) (A.loss (Board.star x)) (s.q_pos _) (s.q_pos _)
    (e := s.rate) (pow_succ _ _) (s.slope_pos _).le (by simp) (loss_nonneg _) ?_ ?_ ?_ ?_
    (line_step _ _ _ _ _ _)
  · intro a
    have he := A.loss_sub (Board.star x) a
    rw [Board.card_star, Board.card_star] at he
    linarith
  · exact s.jump (s.survival hi) (by decide) (hr.trans (s.unit_le_one (by decide)))
  · rw [Weights.mean_const, hm, add_zero, sub_self]
    exact mul_nonneg (s.unit_pos _).le (s.q_pos _).le
  · rw [Weights.mean_const]
    refine s.moment (a := 215) (by decide) (s.survival hi) hn (hr.trans (s.unit_mono (by decide)))
      (s.unit_pos _).le (star_variance h hx (loss_nonneg _) ?_ ?_)
    · intro a
      linarith [loss_small A (Board.star x) a, Nat.cast_nonneg (α := ℝ) (A.removed a).card]
    · linarith

theorem both_step (hv : Fintype.card V = s.n) (hw : A.Balanced (s.pick i) s.rate w)
    (h : s.Good i A) (hs : A.Legal) (hi : i < s.steps) {x y : V} (hne : x ≠ y) :
    w.mean (fun a ↦ s.bothCost (i + 1) x y (A.play a)) ≤ s.bothCost i x y A := by
  have hx : ((A.both x y).card : ℝ) ≤ s.n :=
    Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq hv)
  have hm := hw.both_mean hs (s.pick_pos _).le hne (h.common _ _ hne)
  have hr := s.loss_rate (s.small_count hx)
  have hn : 0 ≤ (2 * s.rate - s.rate ^ 2) * (A.both x y).card :=
    mul_nonneg (by nlinarith [s.rate_pos, s.rate_small]) (Nat.cast_nonneg _)
  have hl : (2 * s.rate - s.rate ^ 2) * (A.both x y).card ≤ s.unit 215 := by
    linarith [mul_nonneg (sq_nonneg s.rate) (Nat.cast_nonneg (α := ℝ) (A.both x y).card),
      s.unit_absorb (show 154 < 215 by decide) (by norm_num : (2 : ℝ) ≤ 10 ^ 24)]
  unfold bothCost
  refine w.normalized (fun _ ↦ 0) (A.bothLoss x y) (pow_pos (s.q_pos _) 2)
    (pow_pos (s.q_pos _) 2) (e := 2 * s.rate - s.rate ^ 2) ?_ (s.slope_pos _).le
    (by simp) (fun _ ↦ Nat.cast_nonneg _) ?_ ?_ ?_ ?_ (line_step _ _ _ _ _ _)
  · rw [q, q, pow_succ]
    ring
  · intro a
    rw [A.both_sub]
    linarith
  · exact s.jump (s.survival_sq hi) (by decide) (hl.trans (s.unit_le_one (by decide)))
  · rw [Weights.mean_const]
    linarith [hm.1, s.both_drift hi hx,
      mul_nonneg (sq_nonneg s.rate) (Nat.cast_nonneg (α := ℝ) (A.both x y).card)]
  · rw [Weights.mean_const]
    exact s.moment (a := 215) (by decide) (s.survival_sq hi) hn hl (s.unit_pos _).le
      (star_variance h hx (fun _ ↦ Nat.cast_nonneg _) (A.bothLoss_le x y) hm.2)

theorem mixed_step (hw : A.Balanced (s.pick i) s.rate w) (h : s.Good i A) (hs : A.Legal)
    (hi : i < s.steps) {x y : V} (hne : x ≠ y) :
    w.mean (fun a ↦ s.mixedCost (i + 1) x y (A.play a)) ≤ s.mixedCost i x y A := by
  let L := A.loss ((nbr A.kept y).image (Sym2.mk x))
  let G := Board.hit ((nbr A.free x).image (Sym2.mk y))
  have hm : w.mean L = s.rate * (A.mixed x y).card := by
    unfold L Board.mixed
    rw [hw.mean_loss, Board.star_card]
  have hx := (h.mixed x y hne).trans
    (mul_le_of_le_one_right (by positivity) (s.q_le i))
  have hg : w.mean G ≤ s.pick i * (2 * s.n * s.q i ^ 2) := by
    unfold G
    rw [hw.mean_hit, Board.star_card]
    exact mul_le_mul_of_nonneg_left (h.both _ _ hne.symm) (s.pick_pos _).le
  have hr := s.mixed_rate hx
  unfold mixedCost
  refine w.mixed G L (some (.inl s(x, y))) (s.q_pos _) (s.q_pos _)
    (e := s.rate) (pow_succ _ _) (s.slope_pos _).le ?_ (loss_nonneg _) (A.mixed_gain hs x y)
    hm (c := (s.m : ℝ) ^ 5 + 2) (by positivity) ?_
    (A.mixed_loss_le h.common (by positivity) x y) ?_ ?_ ?_ (line_step _ _ _ _ _ _)
  · intro a
    rcases Board.hit_zero_one ((nbr A.free x).image (Sym2.mk y)) a with he | he <;> simp [G, he]
  · unfold L Board.loss Board.mixed
    rw [← Board.star_card]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  · exact s.jump (s.survival hi) (by decide) (hr.trans (s.unit_le_one (by decide)))
  · refine le_trans (add_le_add hg ?_) (s.mixed_drift hi)
    rw [hw.accept]
    exact mul_le_mul (by split <;> first | exact le_rfl | exact (s.pick_pos _).le)
      hx (Nat.cast_nonneg _) (s.pick_pos _).le
  · refine s.moment (a := 120) (by decide) (s.survival hi)
      (mul_nonneg s.rate_pos.le (Nat.cast_nonneg _)) (hr.trans (s.unit_mono (by decide)))
      (hg.trans ?_) (s.mixed_second hx)
    have he := pow_le_one₀ (s.q_pos i).le (s.q_le i) (n := 2)
    calc
      _ ≤ s.unit 1 * (2 * (s.m : ℝ) ^ 100 * 1) := by
        rw [s.size]
        have := s.unit_pos 1
        gcongr
        exact s.pick_unit hi.le
      _ = 2 * s.unit (1 + 100) := by rw [← s.unit_mul]; ring
      _ ≤ _ := s.unit_absorb (by decide) (by norm_num)

private theorem set_moment (hw : A.Balanced (s.pick i) s.rate w) (h : s.Good i A)
    (hi : i < s.steps) {D : Finset V} (hd : D.card ≤ s.k) (hf : F ⊆ D.sym2) :
    3 * ((s.rate * (A.free ∩ F).card) ^ 2 + 0 + w.mean (fun a ↦ A.loss F a ^ 2)) ≤
      s.unit 175 * s.q (i + 1) ^ 2 ∧ s.rate * (A.free ∩ F).card ≤ 1 := by
  have h1 : ((A.free ∩ F).card : ℝ) ≤ (s.k : ℝ) ^ 2 := by
    have hc := Finset.card_le_card ((Finset.inter_subset_right (s₁ := A.free)).trans hf)
    rw [Finset.sym2_eq_image] at hc
    have hu := hc.trans Finset.card_image_le
    rw [Finset.card_product] at hu
    exact_mod_cast hu.trans (by rw [sq]; exact Nat.mul_le_mul hd hd)
  have h2 := (s.loss_rate (s.small_set h1)).trans (s.unit_mono (show 154 ≤ 170 by decide))
  refine ⟨s.moment (a := 170) (by decide) (s.survival hi)
    (mul_nonneg s.rate_pos.le (Nat.cast_nonneg _)) h2 (s.unit_pos _).le ?_,
    h2.trans (s.unit_le_one (by decide))⟩
  exact (hw.loss_square (s.pick_pos _).le hf h.kept h.common (by positivity)).trans
    (s.set_second hi.le h1 (Nat.cast_le.mpr hd) (Nat.cast_nonneg _))

theorem open_step (hw : A.Balanced (s.pick i) s.rate w) (h : s.Good i A)
    (hi : i < s.steps) {D : Finset V} (hd : D.card ≤ s.k) (hf : F ⊆ D.sym2) :
    w.mean (fun a ↦ s.openCost (i + 1) F (A.play a)) ≤ s.openCost i F A := by
  have hv := set_moment hw h hi hd hf
  unfold openCost
  refine w.normalized (fun _ ↦ 0) (A.loss F) (s.q_pos _) (s.q_pos _) (e := s.rate)
    (pow_succ _ _) (s.slope_pos _).le (by simp) (loss_nonneg _) ?_
    (s.jump (s.survival hi) le_rfl hv.2) ?_ ?_ (line_step _ _ _ _ _ _)
  · intro a
    rw [Board.loss_sub]
    linarith
  · rw [Weights.mean_const, hw.mean_loss]
    simp
  · rw [Weights.mean_const]
    exact hv.1

omit [Fintype V] in
theorem crossing_subset {X Y D : Finset V} (hx : X ⊆ D) (hy : Y ⊆ D) :
    crossing X Y ⊆ D.sym2 := by
  intro e he
  induction e using Sym2.ind with | _ x y =>
  rw [Finset.mk_mem_sym2_iff]
  exact (mem_crossing.mp he).elim (fun h ↦ ⟨hx h.1, hy h.2⟩) (fun h ↦ ⟨hy h.2, hx h.1⟩)

theorem cut_step (hw : A.Balanced (s.pick i) s.rate w) (h : s.Good i A)
    (hi : i < s.steps) {X Y : Finset V} (hx : X.card = s.k / 4) (hy : Y.card = s.k / 4)
    (hd : Disjoint X Y) (hf : F ⊆ crossing X Y) :
    w.mean (fun a ↦ s.cutCost (i + 1) F X Y (A.play a)) ≤ s.cutCost i F X Y A := by
  classical
  have hu : (X ∪ Y).card ≤ s.k :=
    (Finset.card_union_le _ _).trans (by omega)
  have he := (set_moment hw h hi hu (hf.trans (crossing_subset
    Finset.subset_union_left Finset.subset_union_right))).1
  unfold cutCost
  refine w.cut (A.loss F) (c := 2 * (s.m : ℝ) ^ 30 + 1) (s.q_pos _) (s.q_pos _)
    (e := s.rate) (pow_succ _ _) (s.slope_pos _).le (loss_nonneg _) (hw.mean_loss F)
    (by positivity) (fun a ha ↦ ha.mono (nbr_mono (A.kept_subset a))) ?_
    (s.cut_jump hi) (v := s.unit 175) ?_ ?_
  · intro a ha
    have ha' := Board.active_loss hd hf a ha
    push_cast at ha'
    rw [Board.loss_sub, sub_sub_cancel]
    exact ⟨le_rfl, ha'⟩
  · have hv := mul_nonneg (s.unit_pos 175).le (sq_nonneg (s.q (i + 1)))
    linarith
  · simpa only [zero_add] using line_step i (-F.card) ((s.k : ℝ) ^ 2 / 200)
      (s.slope 40) 0 (s.unit 175)

omit [Fintype V] in
/-- On a block of size `k`, upper open charge below one gives at most
`k² * q i` open pairs at the same time `i ≤ steps`. -/
theorem open_bound (hi : i ≤ s.steps) {S : Finset V} (hs : S.card = s.k)
    (h : s.openCost i S.sym2 A < 1) :
    ((A.free ∩ S.sym2).card : ℝ) ≤ (s.k : ℝ) ^ 2 * s.q i := by
  have he := (lt_of_charge_lt_one (s.slope_pos _) h).le.trans (s.set_limit hi _)
  rw [Finset.card_sym2, hs, Nat.choose_two_right, Nat.add_sub_cancel] at he
  have ht : 2 * (((((s.k + 1) * s.k) / 2 : ℕ) : ℝ)) ≤ ((s.k : ℝ) + 1) * s.k := by
    exact_mod_cast Nat.mul_div_le ((s.k + 1) * s.k) 2
  apply (div_le_iff₀ (s.q_pos i)).mp
  linarith [mul_le_mul_of_nonneg_right s.k_large (Nat.cast_nonneg (α := ℝ) s.k),
    Nat.cast_nonneg (α := ℝ) s.k]

/-- If a `k`-set has at most `k² / 100` old pairs, the current neighborhood
bounds and charge below one on every disjoint quarter cut give at least
`k² * q i / 50` fresh open pairs there at time `i ≤ steps`. -/
theorem fresh_bound (hi : i ≤ s.steps) (h : s.Good i A) {S : Finset V} (hs : S.card = s.k)
    {B : Finset (Sym2 V)} (hb : ((B ∩ S.sym2).card : ℝ) ≤ (s.k : ℝ) ^ 2 / 100)
    (hc : ∀ X Y : Finset V, X.card = s.k / 4 → Y.card = s.k / 4 → Disjoint X Y →
      s.cutCost i (crossing X Y \ B) X Y A < 1) :
    (s.k : ℝ) ^ 2 / 50 * s.q i ≤ (A.free ∩ (S.sym2 \ B)).card := by
  have hg (x) : (nbr A.kept x).card ≤ 3 * s.d := by exact_mod_cast h.kept x
  have ht (x y) (hxy : x ≠ y) : (nbr A.kept x ∩ nbr A.kept y).card ≤ s.m ^ 5 := by
    exact_mod_cast h.common x y hxy
  obtain ⟨X, hx, Y, hy, hx', hy', hd, ha⟩ :=
    exists_active (S := S) hg ht (by rw [hs]; exact s.cut_room.1)
      (h := s.k / 4) (by rw [hs]; exact s.cut_room.2)
  have hu := hc X Y hx' hy' hd
  unfold cutCost at hu
  rw [ite_eq_left ha] at hu
  have hu' := (lt_of_charge_lt_one (s.slope_pos _) hu).le.trans (s.set_limit hi _)
  have hsub := crossing_subset hx hy
  have hb' : ((crossing X Y ∩ B).card : ℝ) ≤ (s.k : ℝ) ^ 2 / 100 := by
    rw [Finset.inter_comm]
    exact (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl _) hsub))).trans hb
  have he := congrArg (Nat.cast (R := ℝ)) (Finset.card_sdiff_add_card_inter (crossing X Y) B)
  rw [card_crossing hd, hx', hy', Nat.cast_mul, Nat.cast_add, ← sq] at he
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter
    (Finset.Subset.refl A.free) (Finset.sdiff_subset_sdiff_left B hsub))))
  rw [← le_div_iff₀ (s.q_pos i)]
  linarith [s.cut_size]

end Scale

end MathlibExt.Combinatorics.TriangleRamseyMinimal
