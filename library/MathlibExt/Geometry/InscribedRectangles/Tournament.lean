/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.ReferenceBands
public import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.CharP.Two
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orienting the missing differences

For any prime, a single even grid suffices for all the pair, triple, and simultaneous
rotation identities on the cyclic subgroup. A missing difference is oriented by its
upper core period. The two ends of the reference cylinders order the lower periods,
so the upper periods orient each missing pair and exclude cyclic triangles.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Linking.Bands

open Filter Set Real
open scoped Pointwise

/-- Two bands at phases `x,y` have no point in common. -/
def Separate (B : Bands) (x y : ℝ) : Prop :=
  ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    B.point x u t ≠ B.point y v s

/-- The bands are separated at every translate of the given difference. -/
def Missing (B : Bands) (z : ℝ) := ∀ x, B.Separate x (x + z)

/-- A phase-periodic family with a reference completion for each depth in `[2,4]`.
Separation of upper bands must persist for their completions at distinct depths. -/
structure Completion (B : Bands) where
  radius : ℝ
  large : 2 ≤ radius
  periodic : ∀ x, B.point (x + 1) = B.point x
  track : ℝ → ℝ → Track
  closes : ∀ x d, d ∈ Icc (2 : ℝ) 4 → (track x d).Closes B x
  cap : ∀ x d, d ∈ Icc (2 : ℝ) 4 → (track x d).Reference radius d
  disjoint : ∀ x y d e, d ∈ Icc (2 : ℝ) 4 → e ∈ Icc (2 : ℝ) 4 → d < e → B.Separate x y →
    Disjoint (track x d).carrier (track y e).carrier

variable {B : Bands} (K : B.Completion)

private lemma even_grid {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) :
    ∀ᶠ m in atTop, p (m + m) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨n, fun m hm ↦ hn _ (by omega)⟩

private lemma fine (R : ℝ) : ∀ᶠ m : ℕ in atTop, 4 ≤ m ∧ R * (π / m) < 1 / 4 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * π)
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 4] with m hm h4
  refine ⟨h4, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m))]
  linarith [(Nat.cast_le (α := ℝ)).mpr hm]

include K in
private lemma pair {x y : ℝ} (h : B.Separate x y) :
    ∀ᶠ m : ℕ in atTop, B.linking (m + m) x y + B.linking (m + m) y x = 1 := by
  let P := K.track x 2
  let Q := K.track y 3
  have h₂ : (2:ℝ) ∈ Icc (2:ℝ) 4 := by constructor <;> norm_num
  have h₃ : (3:ℝ) ∈ Icc (2:ℝ) 4 := by constructor <;> norm_num
  have e := K.disjoint x y 2 3 h₂ h₃ (by norm_num) h
  filter_upwards [even_grid (P.eventually_apart Q e), even_grid (Q.eventually_apart P e.symm),
    fine K.radius] with m hp hq hf
  have hn : 0 < m + m := by have := hf.1; omega
  have eq := Cylinder.pair_parity (hp hn) (hq hn)
  have cp : P.Reference K.radius 2 := K.cap x 2 h₂
  have cq : Q.Reference K.radius 3 := K.cap y 3 h₃
  rw [P.upper_period Q (K.closes x 2 h₂) (K.closes y 3 h₃) hn,
    Q.upper_period P (K.closes y 3 h₃) (K.closes x 2 h₂) hn,
    cp.shallow cq K.large h₂ (by norm_num) hf.1 hf.2 hn,
    cq.deep cp (by norm_num) hn, add_zero] at eq
  exact eq

include K in
private lemma triple {x y z : ℝ} (hpq : B.Separate x y) (hqr : B.Separate y z)
    (hrp : B.Separate z x) :
    ∀ᶠ m : ℕ in atTop, ¬(B.linking (m + m) x y = 1 ∧ B.linking (m + m) y z = 1 ∧
      B.linking (m + m) z x = 1) := by
  let P := K.track x 2
  let Q := K.track y 3
  let R := K.track z 4
  have h₂ : (2:ℝ) ∈ Icc (2:ℝ) 4 := by constructor <;> norm_num
  have h₃ : (3:ℝ) ∈ Icc (2:ℝ) 4 := by constructor <;> norm_num
  have h₄ : (4:ℝ) ∈ Icc (2:ℝ) 4 := by constructor <;> norm_num
  have hpr : B.Separate x z := fun u hu t ht v hv s hs ↦ (hrp v hv s hs u hu t ht).symm
  have e := K.disjoint x y 2 3 h₂ h₃ (by norm_num) hpq
  have f := K.disjoint x z 2 4 h₂ h₄ (by norm_num) hpr
  have g := K.disjoint y z 3 4 h₃ h₄ (by norm_num) hqr
  filter_upwards [even_grid (P.eventually_apart Q e), even_grid (Q.eventually_apart P e.symm),
    even_grid (P.eventually_apart R f), even_grid (R.eventually_apart P f.symm),
    even_grid (Q.eventually_apart R g), even_grid (R.eventually_apart Q g.symm),
    even_grid (P.eventually_regular Q R e f g), fine K.radius,
    pair K hpq, pair K hqr, pair K hrp] with m pq qp pr rp qr rq reg hf hxy hyz hzx
  have hn : 0 < m + m := by have := hf.1; omega
  have eq := Cylinder.triple_parity (reg hn) (pq hn) (pr hn) (qp hn) (qr hn) (rp hn) (rq hn)
  have cp : P.Reference K.radius 2 := K.cap x 2 h₂
  have cq : Q.Reference K.radius 3 := K.cap y 3 h₃
  have cr : R.Reference K.radius 4 := K.cap z 4 h₄
  have px : P.Closes B x := K.closes x 2 h₂
  have qy : Q.Closes B y := K.closes y 3 h₃
  have rz : R.Closes B z := K.closes z 4 h₄
  rw [P.upper_period Q px qy hn, P.upper_period R px rz hn, Q.upper_period P qy px hn,
    Q.upper_period R qy rz hn, R.upper_period Q rz qy hn, R.upper_period P rz px hn,
    cp.shallow cq K.large h₂ (by norm_num) hf.1 hf.2 hn,
    cp.shallow cr K.large h₂ (by norm_num) hf.1 hf.2 hn, cq.deep cp (by norm_num) hn,
    cr.deep cq (by norm_num) hn] at eq
  rintro ⟨e₁, e₂, e₃⟩
  simp only [e₁, e₂, e₃, add_eq_left] at hxy hyz hzx
  simp [hxy, hyz, hzx] at eq

variable {p : ℕ} [NeZero p]

/-- The representative `a.val / p` of a phase in the cyclic subgroup of order `p`. -/
def phase (a : ZMod p) : ℝ := a.val / (p : ℝ)

private lemma phase_add (a b : ZMod p) :
    phase a + phase b = phase (a + b) ∨ phase a + phase b = phase (a + b) + 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold phase
  rw [← add_div, ← Nat.cast_add]
  by_cases h : a.val + b.val < p
  · exact Or.inl (by rw [ZMod.val_add_of_lt h])
  · have hu : a.val + b.val = (a + b).val + p := by
      rw [ZMod.val_add, Nat.mod_eq_sub_mod (by omega : p ≤ a.val + b.val),
        Nat.mod_eq_of_lt (by have := a.val_lt; have := b.val_lt; omega : a.val+b.val-p < p)]
      omega
    exact Or.inr (by rw [hu, Nat.cast_add, add_div, div_self hp])

private def missing (B : Bands) (a : ZMod p) : Prop := B.Missing (phase a)

include K in
private lemma move (a b : ZMod p) (h : missing B b) :
    B.Separate (phase a) (phase (a + b)) ∧
    ∀ᶠ m : ℕ in atTop,
      B.linking (m + m) (phase a) (phase (a + b)) = B.linking (m + m) 0 (phase b) := by
  have eq : B.point (phase a + phase b) = B.point (phase (a + b)) := by
    rcases phase_add a b with e | e
    · rw [e]
    · rw [e, K.periodic]
  have he := h (phase a)
  unfold Separate at he
  rw [eq] at he
  refine ⟨he, ?_⟩
  have hj := B.joint_rotation 0 (phase b) (phase a) (by
    intro t ht u hu s hs r hr
    rw [zero_add, add_comm (phase b)]
    exact h _ 1 ⟨zero_le_one, le_rfl⟩ (r/2) ⟨by linarith [hr.1], by linarith [hr.2]⟩ u hu s hs)
  simp only [zero_add, add_comm (phase b) (phase a)] at hj
  unfold linking at hj ⊢
  rw [eq] at hj
  exact even_grid hj

private def out (B : Bands) (m : ℕ) (a : ZMod p) : Prop :=
  missing B a ∧ B.linking (m + m) 0 (phase a) = 1

include K in
private lemma no_cycle (a b : ZMod p) :
    ∀ᶠ m : ℕ in atTop, out B m a → out B m b → ¬ out B m (-(a + b)) := by
  by_cases h : missing B a ∧ missing B b ∧ missing B (-(a + b))
  · obtain ⟨ha,hb,hc⟩ := h
    obtain ⟨e,p₁⟩ := move K 0 a ha
    obtain ⟨f,p₂⟩ := move K a b hb
    obtain ⟨g,p₃⟩ := move K (a + b) (-(a + b)) hc
    rw [zero_add] at e p₁
    rw [add_neg_cancel] at g p₃
    filter_upwards [p₁,p₂,p₃,triple K e f g] with m r s t u ha' hb' hc'
    exact u ⟨r.trans ha'.2, s.trans hb'.2, t.trans hc'.2⟩
  · exact Eventually.of_forall fun _ e f g ↦ h ⟨e.1,f.1,g.1⟩

include K in
private lemma neg_missing {a : ZMod p} (h : missing B a) : missing B (-a) := by
  have e : (fun x ↦ B.point (phase (-a) + phase a + x)) = B.point := by
    funext x
    rcases phase_add (-a) a with e | e
    · rw [e, neg_add_cancel, show phase (0 : ZMod p) = 0 by simp [phase], zero_add]
    · rw [e, neg_add_cancel, show phase (0 : ZMod p) = 0 by simp [phase], zero_add,
        add_comm, K.periodic]
  intro x u hu t ht v hv s hs
  have h' := h (x+phase (-a)) v hv s hs u hu t ht
  rw [show x + phase (-a) + phase a = phase (-a) + phase a + x by ring,
    show B.point (phase (-a) + phase a + x) = B.point x from congrFun e x] at h'
  exact h'.symm

include K in
private lemma cover (a : ZMod p) :
    ∀ᶠ m : ℕ in atTop, missing B a → out B m a ∨ out B m (-a) := by
  by_cases h : missing B a
  · have h' := neg_missing K h
    obtain ⟨e,p₁⟩ := move K 0 a h
    obtain ⟨_,p₂⟩ := move K a (-a) h'
    rw [zero_add] at e p₁
    rw [add_neg_cancel] at p₂
    filter_upwards [p₁,p₂,pair K e] with m r s t _
    rw [r,s] at t
    have bit (u v : ZMod 2) (e : u + v = 1) : u = 1 ∨ v = 1 := by
      have he := CharTwo.natCast_cases (ZMod 2) u.val
      rw [ZMod.natCast_zmod_val] at he
      exact he.elim (fun hu ↦ .inr (by rwa [hu, zero_add] at e)) Or.inl
    exact (bit _ _ t).imp (fun hu ↦ ⟨h,hu⟩) (fun hv ↦ ⟨h',hv⟩)
  · exact Eventually.of_forall fun _ e ↦ (h e).elim

private lemma sumset_bound (hp : p.Prime) {S : Finset (ZMod p)}
    (h : ∀ a ∈ S, ∀ b ∈ S, -(a + b) ∉ S) : 3 * S.card ≤ p + 1 := by
  by_cases hs : S.Nonempty
  · have hd : Disjoint (S+S) (-S) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨c,hc,e⟩ := Finset.mem_neg.mp hx'
      apply h a ha b hb
      rwa [← e, neg_neg]
    have he := ZMod.cauchy_davenport hp hs hs
    have hu := Finset.card_le_univ ((S+S) ∪ (-S))
    rw [Finset.card_union_of_disjoint hd, Finset.card_neg, ZMod.card] at hu
    have := Finset.card_pos.mpr hs
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

include K in
/-- For a family admitting reference completions and prime `p`, at least `(p-2)/6`
distinct integers in `[0,p/2]` have a phase `j/p` at which some translate of the two
bands meets. Zero may be counted. The count uses `ZMod.cauchy_davenport`. -/
theorem many_hits (hp : p.Prime) :
    ∃ T : Finset ℕ, p ≤ 6 * T.card + 2 ∧
      ∀ j ∈ T, 2 * j ≤ p ∧ ¬ B.Missing ((j : ℝ) / p) := by
  classical
  have hn : ∀ᶠ m : ℕ in atTop, ∀ a b : ZMod p,
      out B m a → out B m b → ¬ out B m (-(a + b)) :=
    eventually_all.mpr fun a ↦ eventually_all.mpr fun b ↦ no_cycle K a b
  have hc : ∀ᶠ m : ℕ in atTop, ∀ a : ZMod p, missing B a → out B m a ∨ out B m (-a) :=
    eventually_all.mpr (cover K)
  obtain ⟨m, h, g⟩ := (hn.and hc).exists
  let S := Finset.univ.filter fun a : ZMod p ↦ out B m a
  let T := Finset.univ.filter fun a : ZMod p ↦ 2 * a.val ≤ p ∧ ¬ missing B a
  have s (a : ZMod p) : a ∈ S ↔ out B m a := by simp [S]
  have t (a : ZMod p) : a ∈ T ↔ 2 * a.val ≤ p ∧ ¬ missing B a := by simp [T]
  have hs : 3 * S.card ≤ p + 1 := sumset_bound hp fun a ha b hb hc' ↦
    h a b ((s _).mp ha) ((s _).mp hb) ((s _).mp hc')
  have sub : Finset.univ ⊆ (S ∪ (-S)) ∪ (T ∪ (-T)) := by
    intro a _
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    by_cases e : missing B a
    · rcases g a e with e' | e'
      · exact Or.inl (Or.inl ((s _).mpr e'))
      · exact Or.inl (Or.inr (Finset.mem_neg.mpr ⟨-a,(s _).mpr e',neg_neg a⟩))
    · right
      by_cases hl : 2 * a.val ≤ p
      · exact Or.inl ((t _).mpr ⟨hl,e⟩)
      · have : NeZero a := ⟨by intro h'; simp [h'] at hl⟩
        have hle : 2 * (-a).val ≤ p := by rw [ZMod.val_neg_of_ne_zero]; omega
        have he : ¬missing B (-a) := fun ha ↦ e (by simpa only [neg_neg] using neg_missing K ha)
        exact Or.inr (Finset.mem_neg.mpr ⟨-a,(t _).mpr ⟨hle,he⟩,neg_neg a⟩)
  refine ⟨T.image ZMod.val, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (ZMod.val_injective p)]
    have hu := Finset.card_le_card sub
    rw [Finset.card_univ, ZMod.card] at hu
    have h₁ := Finset.card_union_le (S ∪ (-S)) (T ∪ (-T))
    have h₂ := Finset.card_union_le S (-S)
    have h₃ := Finset.card_union_le T (-T)
    rw [Finset.card_neg] at h₂ h₃
    omega
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact (t a).mp ha

end MathlibExt.Geometry.InscribedRectangles.Linking.Bands
