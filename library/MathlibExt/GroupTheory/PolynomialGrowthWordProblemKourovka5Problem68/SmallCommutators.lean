/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.Balls
public import Mathlib.GroupTheory.Index
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Small commutators in isometric representations of groups of polynomial growth
-/

noncomputable section

namespace MathlibExt.GroupTheory.PolynomialGrowth

variable {G V : Type} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hi : ∀ g x, ‖ρ g x‖ = ‖x‖)

open scoped commutatorElement

private def delta (g : G) : ℝ := ‖ρ g - 1‖

include hi

private lemma norm_bound (g : G) : ‖ρ g‖ ≤ 1 :=
  (ρ g).opNorm_le_bound zero_le_one fun x => by rw [hi, one_mul]

private lemma right_bound (T : V →L[ℝ] V) (g : G) : ‖T * ρ g‖ ≤ ‖T‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_bound ρ hi g))

private lemma left_bound (g : G) (T : V →L[ℝ] V) : ‖ρ g * T‖ ≤ ‖T‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_bound ρ hi g))

/-- Subadditivity of the displacement from `norm_sub_mul_le` for contractions. -/
private lemma delta_mul (a b : G) : delta ρ (a * b) ≤ delta ρ a + delta ρ b := by
  unfold delta
  rw [map_mul, norm_sub_rev, norm_sub_rev (ρ a), norm_sub_rev (ρ b)]
  exact norm_sub_mul_le (norm_bound ρ hi a)

private lemma delta_inv (g : G) : delta ρ g⁻¹ ≤ delta ρ g := by
  have h : ρ g⁻¹ - 1 = (1 - ρ g) * ρ g⁻¹ := by
    rw [sub_mul, one_mul, ← map_mul, mul_inv_cancel, map_one]
  unfold delta
  rw [h, norm_sub_rev (ρ g)]
  exact right_bound ρ hi _ _

private lemma delta_pow (g : G) (j : ℕ) : delta ρ (g ^ j) ≤ j * delta ρ g := by
  induction j with
  | zero => simp [delta]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (delta_mul ρ hi _ _).trans (add_le_add ih le_rfl)

private lemma delta_comm_le (a b : G) : delta ρ ⁅a, b⁆ ≤ ‖ρ a * ρ b - ρ b * ρ a‖ := by
  have h : ρ ⁅a, b⁆ - 1 = (ρ a * ρ b - ρ b * ρ a) * ρ (b * a)⁻¹ := by
    rw [sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one,
      mul_inv_rev, commutatorElement_def, mul_assoc (a * b)]
  rw [delta, h]
  exact right_bound ρ hi _ _

private lemma delta_comm_left (a b : G) : delta ρ ⁅a, b⁆ ≤ 2 * delta ρ b := by
  refine (delta_comm_le ρ hi a b).trans ?_
  have h : ρ a * ρ b - ρ b * ρ a = ρ a * (ρ b - 1) - (ρ b - 1) * ρ a := by
    rw [mul_sub, sub_mul, mul_one, one_mul]; abel
  rw [h, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (left_bound ρ hi _ _) (right_bound ρ hi _ _))

/-- In `norm_commutator_units_sub_one_le`, the inverse isometries have norm at most one. -/
private theorem delta_comm (a b : G) : delta ρ ⁅a, b⁆ ≤ 2 * delta ρ a * delta ρ b := by
  have h := norm_commutator_units_sub_one_le (ρ.toHomUnits a) (ρ.toHomUnits b)
  unfold delta
  rw [commutatorElement_def, map_mul, map_mul, map_mul]
  refine h.trans ?_
  change 2 * ‖ρ a⁻¹‖ * ‖ρ b⁻¹‖ * ‖ρ a - 1‖ * ‖ρ b - 1‖ ≤ _
  have bound : 2 * ‖ρ a⁻¹‖ * ‖ρ b⁻¹‖ ≤ (2 : ℝ) := by
    simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left (norm_bound ρ hi a⁻¹)
      (by norm_num : (0 : ℝ) ≤ 2)) (norm_bound ρ hi b⁻¹) (norm_nonneg _) (by norm_num)
  gcongr

private theorem power_separation (a : G) {j : ℕ} (hj : j * delta ρ a ≤ 1 / 2) :
    j * delta ρ a ≤ 2 * delta ρ (a ^ j) := by
  let T := ρ a - 1
  have ht : ‖T‖ = delta ρ a := rfl
  have err (i : ℕ) (h : i ≤ j) :
      ‖(i : ℝ) • T - (ρ (a ^ i) - 1)‖ ≤ i * delta ρ a / 2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ih' := ih (by omega)
      have hi' : delta ρ (a ^ i) ≤ 1 / 2 :=
        (delta_pow ρ hi _ _).trans ((mul_le_mul_of_nonneg_right
          (show (i : ℝ) ≤ j by exact_mod_cast (show i ≤ j by omega)) (norm_nonneg _)).trans hj)
      have hrem : ‖(ρ (a ^ i) - 1) * T‖ ≤ 1 / 2 * delta ρ a :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hi' (norm_nonneg _))
      have eq : ((i + 1 : ℕ) : ℝ) • T - (ρ (a ^ (i + 1)) - 1) =
          ((i : ℝ) • T - (ρ (a ^ i) - 1)) - (ρ (a ^ i) - 1) * T := by
        rw [Nat.cast_succ, add_smul, one_smul, pow_succ, map_mul]
        unfold T
        rw [sub_mul, one_mul, mul_sub, mul_one]
        abel
      rw [eq, Nat.cast_succ]
      refine (norm_sub_le _ _).trans ?_
      linarith
  have h := norm_sub_le ((j : ℝ) • T - (ρ (a ^ j) - 1)) (-(ρ (a ^ j) - 1))
  rw [sub_neg_eq_add, sub_add_cancel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), ht, norm_neg] at h
  change _ ≤ 2 * ‖ρ (a ^ j) - 1‖
  linarith only [h, err j le_rfl]

private theorem comm_trivial (a b : G) (hb : delta ρ b < 1 / 16)
    (hc : Commute (ρ a) (ρ ⁅a, b⁆)) : Commute (ρ a) (ρ b) := by
  let ψ := ρ.toHomUnits
  have h : Commute (ψ a) ⁅ψ a, ψ b⁆ := by
    rw [← map_commutatorElement]
    exact Units.ext hc.eq
  have small (n : ℕ) : delta ρ (⁅a, b⁆ ^ n) ≤ 2 * delta ρ b := by
    have e : ψ (⁅a, b⁆ ^ n) = ψ ⁅a ^ n, b⁆ := by
      rw [map_pow, map_commutatorElement, h.commutatorElement_pow_left,
        map_commutatorElement, map_pow]
    have e' : ρ (⁅a, b⁆ ^ n) = ρ ⁅a ^ n, b⁆ := congrArg Units.val e
    rw [delta, e']
    exact delta_comm_left ρ hi _ _
  by_cases hz : delta ρ ⁅a, b⁆ = 0
  · have he : ⁅ψ a, ψ b⁆ = 1 := by
      rw [← map_commutatorElement]
      exact Units.ext (sub_eq_zero.mp (norm_eq_zero.mp hz))
    exact congrArg Units.val (commutatorElement_eq_one_iff_mul_comm.mp he)
  have hp : 0 < delta ρ ⁅a, b⁆ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  let t := delta ρ ⁅a, b⁆
  let n := ⌈(1 / 4 : ℝ) / t⌉₊
  have ht : t ≤ 2 * delta ρ b := delta_comm_left ρ hi a b
  have hl : 1 / 4 ≤ (n : ℝ) * t := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have ht' : 0 < t := hp
  have hu : (n : ℝ) < 1 / 4 / t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu' : ((n : ℝ) - 1) * t < 1 / 4 := (lt_div_iff₀ ht').mp (by linarith)
  have hn : (n : ℝ) * t ≤ 1 / 2 := by linarith
  have hh : (n : ℝ) * t ≤ 2 * delta ρ (⁅a, b⁆ ^ n) := power_separation ρ hi _ hn
  exfalso
  linarith only [hl, hh, small n, hb]

private lemma digit_separated (b x y : G) (hp : 0 < delta ρ b)
    (hx : delta ρ x ≤ delta ρ b / 8) (hy : delta ρ y ≤ delta ρ b / 8)
    {i j : ℕ} (hij : i < j) (hj : j * delta ρ b ≤ 1 / 2) : b ^ i * x ≠ b ^ j * y := by
  intro h
  have eq : b ^ (j - i) = x * y⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    apply mul_left_cancel (a := b ^ i)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le, h]
  have h₁ : (1 : ℝ) ≤ (j - i : ℕ) := by exact_mod_cast (show 1 ≤ j - i by omega)
  have h₂ : ((j - i : ℕ) : ℝ) * delta ρ b ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hp.le).trans hj
  have h₃ := power_separation ρ hi b h₂
  rw [eq] at h₃
  linarith only [h₃, hx, hy, delta_mul ρ hi x y⁻¹, delta_inv ρ hi y, hp,
    mul_le_mul_of_nonneg_right h₁ hp.le]

variable {m : ℕ} (P : Group.Generators G (Fin m))

-- Each successive commutator costs at most twice as much in length, while its
-- displacement is so small that the leading digit can still be recovered.
private theorem digits {M : ℕ} (hM : 0 < M) (a : G) (ha : M * delta ρ a < 1 / 64)
    (n : ℕ) (b : G) (hb : M * delta ρ b < 1 / 64) (h : ¬Commute (ρ a) (ρ b)) :
    ∃ F : (Fin n → Fin M) → G, Function.Injective F ∧
      ∀ w, delta ρ (F w) ≤ 2 * M * delta ρ b ∧
        P.wordLength (F w) + M * (P.wordLength b + 2 * P.wordLength a) ≤
          M * (P.wordLength b + 2 * P.wordLength a) * 2 ^ n := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  induction n generalizing b with
  | zero =>
    refine ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _, fun _ => ?_⟩
    simp only [delta, map_one, sub_self, norm_zero, P.wordLength_one, zero_add, pow_zero,
      mul_one, le_refl, and_true]
    positivity
  | succ n ih =>
    have hp : 0 < delta ρ b := by
      refine norm_pos_iff.mpr (fun hz => h ?_)
      rw [sub_eq_zero.mp hz]
      exact Commute.one_right _
    have hδ : delta ρ b ≤ M * delta ρ b := le_mul_of_one_le_left hp.le hM'
    have hc : ¬Commute (ρ a) (ρ ⁅a, b⁆) := fun hh =>
      h (comm_trivial ρ hi a b (by linarith) hh)
    have hd : 2 * M * delta ρ ⁅a, b⁆ ≤ delta ρ b / 8 := by
      linarith only [mul_le_mul_of_nonneg_left (delta_comm ρ hi a b)
        (Nat.cast_nonneg M : (0 : ℝ) ≤ M),
        mul_lt_mul_of_pos_right ha hp, hp]
    obtain ⟨F, inj, hF⟩ := ih ⁅a, b⁆ (by linarith) hc
    let f (p : Fin M × (Fin n → Fin M)) := b ^ p.1.val * F p.2
    have hsmall (w) : delta ρ (F w) ≤ delta ρ b / 8 := (hF w).1.trans hd
    have hdigit (i : Fin M) : (i.val : ℝ) * delta ρ b ≤ (M : ℝ) * delta ρ b :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hp.le
    have hinj : Function.Injective f := by
      rintro ⟨i, v⟩ ⟨j, w⟩ he
      change b ^ i.val * F v = b ^ j.val * F w at he
      rcases lt_trichotomy i.val j.val with hij | hij | hij
      · exact (digit_separated ρ hi b _ _ hp (hsmall v) (hsmall w) hij
          (by linarith [hdigit j]) he).elim
      · obtain rfl := Fin.ext hij
        obtain rfl := inj (mul_left_cancel he)
        rfl
      · exact (digit_separated ρ hi b _ _ hp (hsmall w) (hsmall v) hij
          (by linarith [hdigit i]) he.symm).elim
    let e := (Fin.consEquiv (n := n) fun _ => Fin M).symm
    refine ⟨f ∘ e, hinj.comp e.injective, fun w => ?_⟩
    simp only [Function.comp_apply]
    generalize e w = p
    obtain ⟨i, v⟩ := p
    dsimp only [f]
    constructor
    · refine (delta_mul ρ hi _ _).trans ?_
      linarith only [delta_pow ρ hi b i.val, hdigit i, hsmall v, hδ, hp]
    · have hl : P.wordLength ⁅a, b⁆ + 2 * P.wordLength a ≤
          2 * (P.wordLength b + 2 * P.wordLength a) := by
        rw [commutatorElement_def]
        have h₁ := P.wordLength_mul_le a b
        have h₂ := P.wordLength_mul_le (a * b) a⁻¹
        have h₃ := P.wordLength_mul_le (a * b * a⁻¹) b⁻¹
        rw [P.wordLength_inv] at h₂ h₃
        omega
      have hw := (hF v).2
      have ht := Nat.mul_le_mul_left M hl
      have hpow := Nat.mul_le_mul_right (2 ^ n - 1) ht
      rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one] at hpow
      have h₁ := (power_length P b i.val).trans (Nat.mul_le_mul_right _ i.isLt.le)
      have h₂ := P.wordLength_mul_le (b ^ i.val) (F v)
      have h₃ := Nat.mul_le_mul_left M (Nat.le_add_right (P.wordLength b) (2 * P.wordLength a))
      have hbound (t : ℕ) : t ≤ t * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
      have h₅ := hbound (M * (2 * (P.wordLength b + 2 * P.wordLength a)))
      rw [pow_succ]
      rw [Nat.sub_le_iff_le_add] at hpow
      linarith only [hw, hpow, h₁, h₂, h₃, Nat.sub_add_cancel h₅]

private theorem nearby_commute (hp : P.HasPolynomialGrowth) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b, delta ρ a < η → delta ρ b < η → Commute (ρ a) (ρ b) := by
  obtain ⟨hf, C, d, hg⟩ := hp
  let M := 2 ^ d + 1
  have hM : 0 < M := Nat.succ_pos _
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨(1 / 64) / M, by positivity, fun a b ha hb => ?_⟩
  rw [lt_div_iff₀ hm, mul_comm] at ha hb
  by_contra h
  let L := M * (P.wordLength b + 2 * P.wordLength a)
  have bound (n : ℕ) : M ^ n ≤ (C * (L + 1) ^ d) * (2 ^ d) ^ n := by
    obtain ⟨F, hinj, hF⟩ := digits ρ hi P hM a ha n b hb h
    let f (w : Fin n → Fin M) : {x : G // P.wordLength x ≤ L * 2 ^ n} :=
      ⟨F w, (Nat.le_add_right _ _).trans (hF w).2⟩
    have : Finite {x : G // P.wordLength x ≤ L * 2 ^ n} := hf _
    calc
      M ^ n = Nat.card (Fin n → Fin M) := by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
      _ ≤ P.growth (L * 2 ^ n) := Nat.card_le_card_of_injective f
        (fun _ _ he => hinj (congrArg Subtype.val he))
      _ ≤ C * (L * 2 ^ n + 1) ^ d := hg _
      _ ≤ C * ((L + 1) * 2 ^ n) ^ d := by
        rw [add_mul, one_mul]
        gcongr
        exact Nat.one_le_pow _ _ (by decide)
      _ = _ := by rw [mul_pow, pow_right_comm (2 : ℕ), mul_assoc]
  have he : 1 < (M : ℝ) / 2 ^ d := by
    rw [one_lt_div (by positivity)]
    exact_mod_cast (show 2 ^ d < M by unfold M; omega)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((C : ℝ) * (L + 1) ^ d) he
  rw [div_pow, lt_div_iff₀ (by positivity)] at hn
  exact hn.not_ge (by exact_mod_cast bound n)

/-- A finite-dimensional isometric representation of a group of polynomial growth has
commuting image on a subgroup of finite index. -/
public theorem virtually_commute [FiniteDimensional ℝ V] (hp : P.HasPolynomialGrowth) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ a b : H, Commute (ρ a) (ρ b) := by
  obtain ⟨η, hη, small⟩ := nearby_commute ρ hi P hp
  let ψ := ρ.toHomUnits
  let A := {g | delta ρ g < η}
  let K := Subgroup.closure (ψ '' A)
  let H := K.comap ψ
  refine ⟨H, ?_, ?_⟩
  · have hbd : TotallyBounded (Set.range ρ) := by
      refine (isCompact_closedBall (0 : V →L[ℝ] V) 1).totallyBounded.subset ?_
      rintro _ ⟨g, rfl⟩
      simpa [Metric.mem_closedBall] using norm_bound ρ hi g
    obtain ⟨s, hs, hf, hc⟩ := Metric.finite_approx_of_totallyBounded hbd η hη
    have := hf.to_subtype
    choose g hg using (fun y : s => hs y.property)
    rw [Subgroup.finiteIndex_iff_finite_quotient]
    apply Finite.of_surjective (fun y : s => (g y : G ⧸ H))
    intro q
    induction q using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hc (Set.mem_range_self x))
      obtain ⟨hys, hy⟩ := Set.mem_iUnion.mp hy
      let z : s := ⟨y, hys⟩
      refine ⟨z, QuotientGroup.eq.mpr (Subgroup.subset_closure ⟨_, ?_, rfl⟩)⟩
      have he : ρ ((g z)⁻¹ * x) - 1 = ρ (g z)⁻¹ * (ρ x - ρ (g z)) := by
        rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
      change ‖ρ ((g z)⁻¹ * x) - 1‖ < η
      rw [he]
      refine (left_bound ρ hi _ _).trans_lt ?_
      rw [hg z, ← dist_eq_norm]
      exact hy
  · have hK : IsMulCommutative K := by
      apply Subgroup.isMulCommutative_closure
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
      exact Units.ext (small _ _ ha hb).eq
    intro a b
    have ha : ψ a ∈ K := a.property
    have hb : ψ b ∈ K := b.property
    exact congrArg Units.val (setLike_mul_comm ha hb)

end MathlibExt.GroupTheory.PolynomialGrowth
