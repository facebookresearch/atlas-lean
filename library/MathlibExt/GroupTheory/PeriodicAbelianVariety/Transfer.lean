/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Entry
import Mathlib.Tactic.Linarith

/-! # Induction of the three marker conditions -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

variable {G H X Y : Type*} [Group G] [Group H] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MulAction G X] [MulAction H Y] {δ A B : ℝ} {m : ℕ} {μ : ℕ → ℕ}
  {φ : G →* H} {π : X → Y} {ht : Y → ℝ}

/-- The movement bounds at which marker comparisons and finite-order tests are lifted. -/
public structure Budget (δ A : ℝ) (m : ℕ) (B : ℝ) : Prop where
  /-- The budget is nonnegative. -/
  pos : 0 ≤ B
  /-- The budget is at least `6 * δ + 6`. -/
  centre : 6 * δ + 6 ≤ B
  /-- Four times the reach is at most half the budget. -/
  cell : 4 * reach δ A m ≤ B / 2
  /-- The reach times `10 ^ 330` is at most half the budget. -/
  marker : 10 ^ 330 * reach δ A m ≤ B / 2

/-- The lift radius can be fixed before assigning the prime orders. -/
public theorem exists_budget (δ A : ℝ) (m : ℕ) : ∃ B, Budget δ A m B := by
  let R := reach δ A m
  let B := max (max 0 (6 * δ + 6)) (max (2 * (4 * R)) (2 * (10 ^ 330 * R)))
  have h₁ : max 0 (6 * δ + 6) ≤ B := le_max_left _ _
  have h₂ : max (2 * (4 * R)) (2 * (10 ^ 330 * R)) ≤ B := le_max_right _ _
  refine ⟨B, (le_max_left _ _).trans h₁, (le_max_right _ _).trans h₁, ?_, ?_⟩
  · change 4 * R ≤ _
    linarith [(le_max_left _ _).trans h₂]
  · change 10 ^ 330 * R ≤ _
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact (le_max_right _ _).trans h₂

/-- A surjective vertex map with commuting short movers above height `B` and prescribed power
relations on images of old markers moving little there. -/
public structure Caps (φ : G →* H) (π : X → Y) (ht : Y → ℝ) (B : ℝ) (μ : ℕ → ℕ) : Prop where
  /-- The vertex map is surjective. -/
  onto : Function.Surjective π
  /-- Movers of size at most `B` at the same vertex above height `B` commute. -/
  cyclic (y : Y) (a b : H) : B < ht y → mv a y ≤ B → mv b y ≤ B → Commute a b
  /-- A marker moving by at most `B` above height `B` satisfies its power relation below. -/
  orders (x : X) (e : Entry G) : B < ht (π x) → mv e.val x ≤ B → φ e.val ^ μ e.k = 1

variable [IsIsometricSMul G X] [IsIsometricSMul H Y]

omit [IsIsometricSMul G X] [IsIsometricSMul H Y] in
private theorem protected_point (p : Caps φ π ht B μ) (b : Budget δ A m B)
    {e : Entry H} {y : Y} (hs : Small e y (reach δ A m)) : ht y ≤ B := by
  have hp : reach δ A m ≤ B := by linarith [b.cell, b.pos]
  exact le_of_not_gt fun h => e.nc (p.cyclic _ _ _ h (hs.left.trans hp) (hs.right.trans hp))

private theorem noncommuting_step (old : Valid G μ) (s : Stage H Y δ A m)
    (p : Projection φ π ht B) (c : Caps φ π ht B μ) (b : Budget δ A m B)
    (e : Entry H) [Nonempty Y] : ¬ Commute e.val e.cell := by
  obtain ⟨y, E, he⟩ := joint_minimum s.vertex e
  rcases le_total (cutoff δ A) E with h₁ | h₁
  · exact (s.high he h₁).2
  obtain ⟨o, rfl⟩ := c.onto y
  have hs : Small e (π o) (reach δ A m) :=
    (Small.mono (e := e) ⟨he.left, he.right⟩ (h₁.trans (cutoff_le_reach _ _ m)))
  obtain ⟨d, _, hd, hcell, hm⟩ := p.entry hs
  intro hcom
  apply old.noncommuting d
  exact p.lift_commute (protected_point c b hs) b.pos (hm.val.trans b.marker)
    (hm.cell.trans b.cell) (by rwa [hd, hcell])

private theorem order_step (old : Valid G μ) (s : Stage H Y δ A m)
    (p : Projection φ π ht B) (c : Caps φ π ht B μ) (b : Budget δ A m B)
    (e : Entry H) [Nonempty Y] (hf : IsOfFinOrder e.val) : e.val ^ μ e.k = 1 := by
  obtain ⟨y, E, he⟩ := joint_minimum s.vertex e
  rcases le_total (cutoff δ A) E with h₁ | h₁
  · exact False.elim ((s.high he h₁).1 hf)
  obtain ⟨o, rfl⟩ := c.onto y
  have hs : Small e (π o) (reach δ A m) :=
    Small.mono (e := e) ⟨he.left, he.right⟩ (h₁.trans (cutoff_le_reach _ _ m))
  obtain ⟨d, hk, hd, _, hm⟩ := p.entry hs
  have h₂ : IsOfFinOrder (φ d.val) := by rwa [hd]
  have h₃ : dist o (d.val • o) + 2 * δ ≤ B := by
    change mv d.val o + 2 * δ ≤ B
    linarith [hm.val.trans b.marker, b.centre, s.hd]
  rw [← hd, ← hk]
  rcases p.detect_finite s.vertex s.hyp (protected_point c b hs) b.centre h₃ h₂ with
    hfin | ⟨z, hz, hmov⟩
  · rw [← map_pow, old.power d hfin, map_one]
  · exact c.orders z d hz hmov

private theorem infinite_old {a : G} (φ : G →* H) (h : ¬ IsOfFinOrder (φ a)) :
    ¬ IsOfFinOrder a := by
  intro he
  obtain ⟨i, hi, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp he
  exact h (isOfFinOrder_iff_pow_eq_one.mpr ⟨i, hi, by rw [← map_pow, hm, map_one]⟩)

private theorem separation_step (old : Valid G μ) (s : Stage H Y δ A m)
    (p : Projection φ π ht B) (c : Caps φ π ht B μ) (b : Budget δ A m B)
    (e d : Entry H) [Nonempty Y] (he : ¬ IsOfFinOrder e.val) (hd : ¬ IsOfFinOrder d.val)
    (hc : Commute e.val d.val) : e.k = d.k := by
  obtain ⟨x, E, hx⟩ := joint_minimum s.vertex e
  obtain ⟨y, D, hy⟩ := joint_minimum s.vertex d
  rcases le_total (cutoff δ A) E with h₁ | h₁
  · exact s.compare hx hy h₁ hd hc
  rcases le_total (cutoff δ A) D with h₂ | h₂
  · exact (s.compare hy hx h₂ he hc.symm).symm
  have he' : Small e x (cutoff δ A) := ⟨hx.left.trans h₁, hx.right.trans h₁⟩
  have hd' : Small d y (cutoff δ A) := ⟨hy.left.trans h₂, hy.right.trans h₂⟩
  obtain ⟨a, hka, hva, hsa⟩ := s.position he' hd' he hd hc
  obtain ⟨o, rfl⟩ := c.onto y
  obtain ⟨u, hu, huv, _, hum⟩ := p.entry hsa
  obtain ⟨w, hw, hwv, _, hwm⟩ := p.entry (hd'.mono (cutoff_le_reach _ _ m))
  have huc : Commute u.val w.val := p.lift_commute (protected_point c b hsa) b.pos
    (hum.val.trans b.marker) (hwm.val.trans b.marker) (by rwa [huv, hva, hwv])
  rw [← hka, ← hu, ← hw]
  exact old.separate u w (infinite_old φ (by rwa [huv, hva])) (infinite_old φ (by rwa [hwv])) huc

/-- Transfer of marker validity under the projected stage, cap and budget hypotheses. -/
public theorem Valid.step [Nonempty Y] (old : Valid G μ) (s : Stage H Y δ A m)
    (p : Projection φ π ht B) (c : Caps φ π ht B μ) (b : Budget δ A m B) : Valid H μ :=
  ⟨fun e => noncommuting_step old s p c b e, fun e d => separation_step old s p c b e d,
    fun e => order_step old s p c b e⟩

/-- A stage in a nonempty space where every entry has large minimum energy is valid for any
labelling. -/
public theorem Valid.initial [Nonempty X] (s : Stage G X δ A m)
    (large : ∀ (e : Entry G) (o : X) (E : ℝ), Balanced e.x e.y o E → cutoff δ A ≤ E) :
    Valid G μ := by
  have high (e : Entry G) : ¬ IsOfFinOrder e.val ∧ ¬ Commute e.val e.cell := by
    obtain ⟨o, E, h⟩ := joint_minimum s.vertex e
    exact s.high h (large e o E h)
  refine ⟨fun e => (high e).2, ?_, fun e hf => False.elim ((high e).1 hf)⟩
  intro e d _ hd hc
  obtain ⟨o, E, h⟩ := joint_minimum s.vertex e
  obtain ⟨o', E', h'⟩ := joint_minimum s.vertex d
  exact s.compare h h' (large e o E h) hd hc

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
