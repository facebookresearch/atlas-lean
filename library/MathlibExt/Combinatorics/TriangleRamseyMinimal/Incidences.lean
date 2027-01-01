/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Update
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Incidence estimates for a single move

We bound the changes of the common and mixed neighborhood counts. The mixed
count has one exceptional acceptance. For a set of pairs inside a vertex set
we estimate the second moment of the loss by counting common neighbors.
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

namespace Board

variable {V : Type} [Fintype V] [DecidableEq V] (s : Board V) {x y z : V}
  {p r g t : ℝ} {w : Weights (Move V)}

/-- Open neighbors of `x` that are kept neighbors of `y`. -/
def mixed (x y : V) := nbr s.free x ∩ nbr s.kept y

/-- Common kept neighbors. -/
def common (x y : V) := nbr s.kept x ∩ nbr s.kept y

/-- Common open neighbors. -/
def both (x y : V) := nbr s.free x ∩ nbr s.free y

/-- All pairs through `x`, including the loop. -/
def star (x : V) := Finset.univ.image (Sym2.mk x)

theorem star_card (E : Finset (Sym2 V)) (x : V) (U : Finset V) :
    (E ∩ U.image (Sym2.mk x)).card = (nbr E x ∩ U).card := by
  have he : E ∩ U.image (Sym2.mk x) = (nbr E x ∩ U).image (Sym2.mk x) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_image, mem_nbr]
    grind
  rw [he, Finset.card_image_of_injective _ (fun _ _ h ↦ Sym2.congr_right.mp h)]

theorem card_star (E : Finset (Sym2 V)) (x : V) :
    (E ∩ star x).card = (nbr E x).card := by simp [star, star_card]

theorem removed_bound (hg : ∀ u, ((nbr s.kept u).card : ℝ) ≤ g) (hg' : 0 ≤ g)
    (a : Move V) : ((s.removed a).card : ℝ) ≤ 2 * g + 1 := by
  rcases a with _ | (e | e)
  · simp only [removed, Finset.card_empty, Nat.cast_zero]
    positivity
  · induction e using Sym2.ind with | _ c d =>
    have hu := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le (s := nbr s.kept d) (f := Sym2.mk c))
        (Finset.card_image_le (s := nbr s.kept c) (f := Sym2.mk d)))
    have hi := (Finset.card_insert_le s(c, d) _).trans (Nat.add_le_add_right hu 1)
    rw [removed, closes_mk]
    refine (Nat.cast_le.mpr hi).trans ?_
    push_cast
    linarith [hg c, hg d]
  · simp only [removed, Finset.card_singleton, Nat.cast_one]
    linarith

/-- Pairs joining one center to a kept neighbor of the other. -/
def commonPairs (x y : V) :=
  (nbr s.kept y).image (Sym2.mk x) ∪ (nbr s.kept x).image (Sym2.mk y)

theorem common_gain (hs : s.Legal) (hne : x ≠ y) (a : Move V) :
    (((s.play a).common x y).card : ℝ) - (s.common x y).card ≤ hit (s.commonPairs x y) a := by
  rcases a with _ | (e | e)
  · simp [common, play, hit]
  · let T := (s.play (some (.inl e))).common x y
    have key (u) (hu : u ∈ T \ s.common x y) :
        (s(x, u) = e ∧ u ∈ nbr s.kept y) ∨ (s(y, u) = e ∧ u ∈ nbr s.kept x) := by
      simp only [T, Finset.mem_sdiff, common, play, Finset.mem_inter, mem_nbr,
        Finset.mem_insert] at hu ⊢
      grind [Sym2.eq_iff]
    have hcard : (T \ s.common x y).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      have h1 := key u hu
      have h2 := key v hv
      have hn := hs.kept_ne
      simp only [mem_nbr] at h1 h2
      grind [Sym2.eq_iff]
    have hh : ((T \ s.common x y).card : ℝ) ≤ hit (s.commonPairs x y) (some (.inl e)) := by
      by_cases h : (T \ s.common x y).Nonempty
      · obtain ⟨u, hu⟩ := h
        have he : e ∈ s.commonPairs x y := by
          apply Finset.mem_union.mpr
          rcases key u hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Finset.mem_image.mpr ⟨u, h2, h1⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨u, h2, h1⟩)
        simp only [hit, he, ↓reduceIte]
        exact_mod_cast hcard
      · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero, hit]
        split <;> simp
    apply le_trans _ hh
    rw [sub_le_iff_le_add, ← Nat.cast_add]
    exact Nat.cast_le.mpr Finset.card_le_card_sdiff_add_card
  · simp [common, play, hit]

/-- On a legal board the mixed count increases by at most the indicator of
accepting a pair from `y` to an old open neighbor of `x`, minus the full
loss of old mixed entries. -/
theorem mixed_gain (hs : s.Legal) (x y : V) (a : Move V) :
    (((s.play a).mixed x y).card : ℝ) - (s.mixed x y).card ≤
      hit ((nbr s.free x).image (Sym2.mk y)) a -
        s.loss ((nbr s.kept y).image (Sym2.mk x)) a := by
  have he := s.loss_sub ((nbr s.kept y).image (Sym2.mk x)) a
  rw [star_card, star_card] at he
  have hu := (hit_bounds hs ((nbr s.free x).image (Sym2.mk y)) a).2
  rw [star_card, star_card] at hu
  let U := nbr (s.play a).free x
  let T := nbr s.free x
  let A := nbr s.kept y
  let B := nbr (s.play a).kept y
  have sub : U ⊆ T := nbr_mono (s.free_subset a) _
  have hab : A ⊆ B := nbr_mono (s.kept_subset a) _
  have hsub : (U ∩ B) ∪ (A ∩ T) ⊆ B ∩ T := by
    exact Finset.union_subset
      (fun _ h ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).2, sub (Finset.mem_inter.mp h).1⟩)
      (Finset.inter_subset_inter hab (by exact le_rfl))
  have hh : (U ∩ B) ∩ (A ∩ T) ⊆ U ∩ A :=
    fun _ h ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp h).2).1⟩
  have h : ((U ∩ B).card : ℝ) + (A ∩ T).card ≤ (B ∩ T).card + ((U ∩ A).card : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← Finset.card_union_add_card_inter]
    exact Nat.cast_le.mpr (Nat.add_le_add (Finset.card_le_card hsub) (Finset.card_le_card hh))
  unfold U B A T at h
  unfold mixed
  linarith

/-- Apart from accepting `xy` itself, the mixed loss is at most two plus
the uniform bound `t ≥ 0` on common kept neighbors at distinct centers. -/
theorem mixed_loss_le (ht : ∀ i j, i ≠ j → ((s.common i j).card : ℝ) ≤ t) (ht' : 0 ≤ t)
    (x y : V) (a : Move V) (ha : a ≠ some (.inl s(x, y))) :
    s.loss ((nbr s.kept y).image (Sym2.mk x)) a ≤ t + 2 := by
  rcases a with _ | (e | e)
  · simp only [loss, removed, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · induction e using Sym2.ind with | _ c d =>
    have hn : s(c, d) ≠ s(x, y) := by simpa using ha
    let F := (s.free ∩ (nbr s.kept y).image (Sym2.mk x)) ∩ s.closes s(c, d)
    have aux (z : V) (hz : (x = c → z = d) ∧ (x = d → z = c)) (hne : y ≠ z) :
        (F.card : ℝ) ≤ t + 2 := by
      have hsub : F ⊆ (insert c (insert d (s.common y z))).image (Sym2.mk x) := by
        intro f hf
        obtain ⟨hh, hl⟩ := Finset.mem_inter.mp hf
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2
        refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
        rw [mem_closes] at hl
        simp only [Finset.mem_insert, common, Finset.mem_inter, mem_nbr] at hu ⊢
        grind [Sym2.eq_iff]
      have h := (Finset.card_le_card hsub).trans Finset.card_image_le
      have h' := h.trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
      refine (Nat.cast_le.mpr h').trans ?_
      push_cast
      linarith [ht y z hne]
    by_cases hc : x = c
    · exact aux d (by grind) (by grind [Sym2.eq_iff])
    by_cases hd : x = d
    · exact aux c (by grind) (by grind [Sym2.eq_iff])
    have hsub : F ⊆ ({c, d} : Finset V).image (Sym2.mk x) := by
      intro f hf
      obtain ⟨hh, hl⟩ := Finset.mem_inter.mp hf
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2
      refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
      rw [mem_closes] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind [Sym2.eq_iff]
    have he := (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (Finset.card_insert_le _ _))
    refine (Nat.cast_le.mpr he).trans ?_
    rw [Finset.card_singleton]
    push_cast
    linarith
  · have hu : s.loss ((nbr s.kept y).image (Sym2.mk x)) (some (.inr e)) ≤ 1 := by
      rw [loss, removed]
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq
        (Finset.card_singleton e)
    linarith

/-- Loss of common open neighbors. -/
def bothLoss (x y : V) (a : Move V) : ℝ :=
  ((s.both x y).filter fun z ↦ s(x, z) ∈ s.removed a ∨ s(y, z) ∈ s.removed a).card

theorem both_sub (x y : V) (a : Move V) :
    (((s.play a).both x y).card : ℝ) = (s.both x y).card - s.bothLoss x y a := by
  let p := fun z ↦ s(x, z) ∈ s.removed a ∨ s(y, z) ∈ s.removed a
  have he : (s.play a).both x y = (s.both x y).filter fun z ↦ ¬ p z := by
    ext
    simp only [both, mem_nbr, Finset.mem_inter, Finset.mem_filter, play, Finset.mem_sdiff, p]
    tauto
  rw [he, bothLoss, eq_sub_iff_add_eq, ← Nat.cast_add, add_comm,
    Finset.card_filter_add_card_filter_not]

theorem bothLoss_le (x y : V) (a : Move V) :
    s.bothLoss x y a ≤ 2 * (s.removed a).card := by
  have h (u : V) : ((s.both x y).filter fun z ↦ s(u, z) ∈ s.removed a).card ≤
      (s.removed a).card := by
    exact Finset.card_le_card_of_injOn (Sym2.mk u) (fun _ h ↦ (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ he ↦ Sym2.congr_right.mp he)
  rw [bothLoss, Finset.filter_or, two_mul, ← Nat.cast_add]
  exact Nat.cast_le.mpr ((Finset.card_union_le _ _).trans (Nat.add_le_add (h x) (h y)))

private def joint (x y z : V) :=
  insert s(x, z) (insert s(y, z) ((s.common x y).image (Sym2.mk z)))

private theorem joint_hit (hs : s.Legal) (hne : x ≠ y) (hz : z ∈ s.both x y)
    (a : Move V) (hx : s(x, z) ∈ s.removed a) (hy : s(y, z) ∈ s.removed a) :
    hit (s.joint x y z) a = 1 := by
  have h1 := mem_nbr.mp (Finset.mem_inter.mp hz).1
  have h2 := mem_nbr.mp (Finset.mem_inter.mp hz).2
  have hxz : x ≠ z := by rintro rfl; exact hs.free_ne _ h1
  have hyz : y ≠ z := by rintro rfl; exact hs.free_ne _ h2
  have hzx : s(z, x) ∉ s.kept := by rw [Sym2.eq_swap]; exact hs.excl _ h1
  have hzy : s(z, y) ∉ s.kept := by rw [Sym2.eq_swap]; exact hs.excl _ h2
  rcases a with _ | (e | e)
  · simp [removed] at hx
  · induction e using Sym2.ind with | _ c d =>
    rw [removed, mem_closes] at hx hy
    suffices s(c, d) ∈ s.joint x y z by simp [hit, this]
    have h (u : V) (he : s(z, u) = s(c, d)) (hx : s(u, x) ∈ s.kept)
        (hy : s(u, y) ∈ s.kept) : s(c, d) ∈ s.joint x y z := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr
        ⟨mem_nbr.mpr (Sym2.eq_swap ▸ hx), mem_nbr.mpr (Sym2.eq_swap ▸ hy)⟩, he⟩
    by_cases hc : z = c
    · have hu := h d (by rw [hc])
      simp only [joint, Finset.mem_insert] at hu ⊢
      grind [Sym2.eq_iff]
    by_cases hd : z = d
    · have hu := h c (by rw [hd, Sym2.eq_swap])
      simp only [joint, Finset.mem_insert] at hu ⊢
      grind [Sym2.eq_iff]
    grind [Sym2.eq_iff]
  · simp only [removed, Finset.mem_singleton] at hx hy
    exact (hne (Sym2.congr_left.mp (hx.trans hy.symm))).elim

variable {s}

private theorem joint_mean (hw : s.Balanced p r w) (hs : s.Legal) (hp : 0 ≤ p)
    (hne : x ≠ y) (ht : ((s.common x y).card : ℝ) ≤ t) (hz : z ∈ s.both x y) :
    let f (a : Move V) := if s(x, z) ∈ s.removed a ∨ s(y, z) ∈ s.removed a then (1 : ℝ) else 0
    2 * r - p * (t + 2) ≤ w.mean f ∧ w.mean f ≤ 2 * r := by
  intro f
  have hx := hw.mean_gone (mem_nbr.mp (Finset.mem_inter.mp hz).1)
  have hy := hw.mean_gone (mem_nbr.mp (Finset.mem_inter.mp hz).2)
  have hm : w.mean (hit (s.joint x y z)) ≤ p * (t + 2) := by
    rw [hw.mean_hit]
    apply mul_le_mul_of_nonneg_left _ hp
    have h := (Finset.card_le_card (Finset.inter_subset_right
      (s₁ := s.free) (s₂ := s.joint x y z))).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right Finset.card_image_le 1)) 1))
    refine (Nat.cast_le.mpr h).trans ?_
    push_cast
    linarith
  let G (a) := s.gone s(x, z) a + s.gone s(y, z) a
  have hg : w.mean G = 2 * r := by rw [show G = _ from rfl, Weights.mean_add, hx, hy, two_mul]
  constructor
  · refine (sub_le_sub hg.ge hm).trans ?_
    rw [← Weights.mean_sub]
    apply w.mean_mono
    intro a
    have hu := s.joint_hit hs hne hz a
    have hj := hit_zero_one (s.joint x y z) a
    unfold f G gone
    split_ifs <;> grind
  · refine le_trans ?_ hg.le
    apply w.mean_mono
    intro a
    unfold f G gone
    split_ifs <;> grind

/-- Assume balanced weights with `p ≥ 0` on a legal board. For distinct vertices
with at most `t` common kept neighbors, the mean loss of common open neighbors
is between `2 * r - p * (t + 2)` and `2 * r` times their common open count. -/
theorem Balanced.both_mean (hw : s.Balanced p r w) (hs : s.Legal) (hp : 0 ≤ p)
    (hne : x ≠ y) (ht : ((s.common x y).card : ℝ) ≤ t) :
    (2 * r - p * (t + 2)) * (s.both x y).card ≤ w.mean (s.bothLoss x y) ∧
      w.mean (s.bothLoss x y) ≤ 2 * r * (s.both x y).card := by
  let f (z : V) (a : Move V) :=
    if s(x, z) ∈ s.removed a ∨ s(y, z) ∈ s.removed a then (1 : ℝ) else 0
  have he : s.bothLoss x y = fun a ↦ ∑ z ∈ s.both x y, f z a := by
    funext a
    simp [bothLoss, f]
  rw [he, Weights.mean_sum]
  have H (z) (hz : z ∈ s.both x y) := joint_mean hw hs hp hne ht hz
  constructor
  · simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum fun z hz ↦ (H z hz).1)
  · simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum fun z hz ↦ (H z hz).2)

variable (s) (D : Finset V)

private theorem sum_codegrees :
    ∑ z, (((D ∩ nbr s.kept z).card : ℝ) ^ 2) =
      ∑ x ∈ D, ∑ y ∈ D, ((s.common x y).card : ℝ) := by
  have h (z) : ((D ∩ nbr s.kept z).card : ℝ) =
      ∑ x ∈ D, if x ∈ nbr s.kept z then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  simp_rw [h, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have he : s.common x y =
      Finset.univ.filter fun z ↦ x ∈ nbr s.kept z ∧ y ∈ nbr s.kept z := by
    ext z
    simp only [common, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbr]
    rw [Sym2.eq_swap (a := x), Sym2.eq_swap (a := y)]
  rw [he, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp_all only [one_mul, zero_mul, and_self, not_true_eq_false,
    and_false, false_and, not_false_eq_true]

/-- For kept degrees at most `g` and common kept counts at distinct centers at
most `t ≥ 0`, the sum of squares of the kept degrees into `D` over all centers
is at most `|D| * (g + |D| * t)`. -/
theorem sum_squares (hg : ∀ x, ((nbr s.kept x).card : ℝ) ≤ g)
    (ht : ∀ x y, x ≠ y → ((s.common x y).card : ℝ) ≤ t) (ht' : 0 ≤ t) :
    ∑ z, (((D ∩ nbr s.kept z).card : ℝ) ^ 2) ≤ D.card * (g + D.card * t) := by
  rw [s.sum_codegrees D]
  refine (Finset.sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul _ _)
  intro x hx
  calc
    _ ≤ ∑ y ∈ D, ((if x = y then g else 0) + t) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases he : x = y
      · subst y
        simpa [common] using (hg x).trans (le_add_of_nonneg_right ht')
      · simpa [he] using ht x y he
    _ = _ := by simp [Finset.sum_add_distrib, hx]

private def cost (c d : V) : ℝ :=
  if c ∈ D then ((D ∩ nbr s.kept d).card : ℝ) else 0

private theorem cost_bound (c d : V) :
    ((D.sym2 ∩ (nbr s.kept d).image (Sym2.mk c)).card : ℝ) ≤ s.cost D c d := by
  by_cases hc : c ∈ D
  · have he : nbr D.sym2 c = D := by ext; simp [hc]
    rw [star_card, he, cost, ite_eq_left hc]
  · have he : nbr D.sym2 c = ∅ := by ext; simp [hc]
    simp [star_card, he, cost, hc]

private theorem cost_sum :
    ∑ c, ∑ d, (s.cost D c d) ^ 2 =
      D.card * ∑ z, (((D ∩ nbr s.kept z).card : ℝ) ^ 2) := by
  simp only [cost, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp [Finset.sum_ite_mem]

private theorem loss_sq_pair {F : Finset (Sym2 V)} (hF : F ⊆ D.sym2) (c d : V) :
    s.loss F (some (.inl s(c, d))) ^ 2 ≤
    3 * ((if c ∈ D ∧ d ∈ D then (1 : ℝ) else 0) +
      (s.cost D c d) ^ 2 + (s.cost D d c) ^ 2) := by
  let a : ℝ := if c ∈ D ∧ d ∈ D then 1 else 0
  have h0 : 0 ≤ s.loss F (some (.inl s(c, d))) := Nat.cast_nonneg _
  have h1 : s.loss F (some (.inl s(c, d))) ≤ a + s.cost D c d + s.cost D d c := by
    have hh := Finset.card_le_card (Finset.inter_subset_inter
      (Finset.inter_subset_right.trans hF) (Finset.Subset.refl (s.closes s(c, d)))
      (s := s.free ∩ F))
    rw [closes_mk] at hh
    have hu := Finset.card_union_le (D.sym2 ∩ (nbr s.kept d).image (Sym2.mk c))
      (D.sym2 ∩ (nbr s.kept c).image (Sym2.mk d))
    rw [← Finset.inter_union_distrib_left] at hu
    have he : s.loss F (some (.inl s(c, d))) ≤
        (((D.sym2 ∩ s.closes s(c, d)).card : ℕ) : ℝ) := Nat.cast_le.mpr hh
    have hl := s.cost_bound D c d
    have hr := s.cost_bound D d c
    rw [closes_mk] at he
    by_cases hc : s(c, d) ∈ D.sym2
    · rw [Finset.inter_insert_of_mem hc] at he
      have hi := (Finset.card_insert_le s(c, d) _).trans (Nat.add_le_add_right hu 1)
      have hm := he.trans (Nat.cast_le.mpr hi)
      push_cast at hm
      have ha : a = 1 := ite_eq_left (Finset.mk_mem_sym2_iff.mp hc)
      linarith
    · rw [Finset.inter_insert_of_notMem hc] at he
      have hm := he.trans (Nat.cast_le.mpr hu)
      push_cast at hm
      have ha : a = 0 := ite_eq_right (mt Finset.mk_mem_sym2_iff.mpr hc)
      linarith
  have ha : a ^ 2 = a := by unfold a; split <;> simp
  change _ ≤ 3 * (a + _ + _)
  nlinarith [pow_le_pow_left₀ h0 h1 2, sq_nonneg (a - s.cost D c d),
    sq_nonneg (a - s.cost D d c), sq_nonneg (s.cost D c d - s.cost D d c)]

private theorem loss_sq_sum {F : Finset (Sym2 V)} (hF : F ⊆ D.sym2)
    (hg : ∀ x, ((nbr s.kept x).card : ℝ) ≤ g)
    (ht : ∀ x y, x ≠ y → ((s.common x y).card : ℝ) ≤ t) (ht' : 0 ≤ t) :
    (∑ e ∈ s.free, s.loss F (some (.inl e)) ^ 2) ≤
      3 * ((D.card : ℝ) ^ 2 + 2 * D.card * (D.card * (g + D.card * t))) := by
  let f (e : Sym2 V) := s.loss F (some (.inl e)) ^ 2
  have h : ∑ e ∈ s.free, f e ≤ ∑ e : V × V, f s(e.1, e.2) := by
    have hsurj := Sym2.mk_surjective (α := V)
    refine Finset.sum_le_sum_of_injOn (Function.surjInv hsurj)
      (Function.injective_surjInv hsurj).injOn (Finset.subset_univ _) ?_
      (fun _ _ _ ↦ sq_nonneg _)
    intro e _
    exact le_of_eq (congrArg f (Function.surjInv_eq hsurj e).symm)
  rw [Fintype.sum_prod_type] at h
  refine h.trans ((Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦
    s.loss_sq_pair D hF c d).trans ?_)
  have hs : (∑ c, ∑ d, if c ∈ D ∧ d ∈ D then (1 : ℝ) else 0) = (D.card : ℝ) ^ 2 := by
    simp_rw [ite_and]
    simp [Finset.sum_ite_irrel, sq]
  have hc : (∑ c, ∑ d, (s.cost D d c) ^ 2) = ∑ c, ∑ d, (s.cost D c d) ^ 2 := Finset.sum_comm
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hs, hc, s.cost_sum]
  have hsq := s.sum_squares D hg ht ht'
  linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) D.card)]

variable {s D}

/-- For a balanced rule with nonnegative acceptance weight, let `F` consist of
pairs inside `D`. With kept degrees at most `g` and common kept counts for distinct
centers at most `t ≥ 0`, the second moment of the open loss is bounded by the
two-star contribution shown here plus the discard bound. -/
theorem Balanced.loss_square (hw : s.Balanced p r w) (hp : 0 ≤ p)
    {F : Finset (Sym2 V)} (hF : F ⊆ D.sym2)
    (hg : ∀ x, ((nbr s.kept x).card : ℝ) ≤ g)
    (ht : ∀ x y, x ≠ y → ((s.common x y).card : ℝ) ≤ t) (ht' : 0 ≤ t) :
    w.mean (fun a ↦ s.loss F a ^ 2) ≤
      p * (3 * ((D.card : ℝ) ^ 2 + 2 * D.card * (D.card * (g + D.card * t)))) +
        r * (s.free ∩ F).card := by
  rw [hw.mean _ (by simp [loss, removed])]
  refine add_le_add (mul_le_mul_of_nonneg_left (s.loss_sq_sum D hF hg ht ht') hp) ?_
  have he : r * (s.free ∩ F).card = ∑ e ∈ s.free, if e ∈ F then r else 0 := by
    simp [Finset.sum_ite_mem, mul_comm]
  rw [he]
  apply Finset.sum_le_sum
  intro e he
  by_cases hf : e ∈ F
  · simp only [loss, removed, Finset.inter_singleton_of_mem (Finset.mem_inter.mpr ⟨he, hf⟩),
      Finset.card_singleton, Nat.cast_one, one_pow, mul_one, hf, ↓reduceIte]
    exact sub_le_self _ (mul_nonneg hp (Nat.cast_nonneg _))
  · have hn : e ∉ s.free ∩ F := by simp [hf]
    simp [loss, removed, Finset.inter_singleton_of_notMem hn, hf]

/-- On an active disjoint cut in the successor board, at most `2 * b + 1`
members of any family of crossing pairs were lost. No restriction on the
old mask or on the weight of the move is needed. -/
theorem active_loss {X Y : Finset V} (hd : Disjoint X Y) {b : ℕ}
    {F : Finset (Sym2 V)} (hf : F ⊆ crossing X Y)
    (a : Move V) (ha : Active (nbr (s.play a).kept) b X Y) :
    s.loss F a ≤ 2 * (b : ℝ) + 1 := by
  rcases a with _ | (e | e)
  · simp only [loss, removed, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · induction e using Sym2.ind with | _ c d =>
    have hm := ha.crossing_loss (c := c) (d := d) hd (nbr_mono (s.kept_subset _))
      (mem_nbr.mpr (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _))
      (mem_nbr.mpr (Finset.mem_insert_self _ _))
    rw [loss, removed, closes_mk]
    exact_mod_cast (Finset.card_le_card (Finset.inter_subset_inter
      (Finset.inter_subset_right.trans hf) (Finset.Subset.refl _))).trans hm
  · rw [loss, removed]
    have h := (Finset.card_le_card (Finset.inter_subset_right
      (s₁ := s.free ∩ F) (s₂ := {e}))).trans_eq (Finset.card_singleton e)
    exact_mod_cast h.trans (Nat.le_add_left 1 (2 * b))

end Board

end MathlibExt.Combinatorics.TriangleRamseyMinimal
