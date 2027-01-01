/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.Approximation.ChebyshevMinimax

/-!
# Derivatives of polynomials on connected lemniscates (Erdős Problem 115)

For a monic polynomial of degree `n` with connected filled lemniscate, the derivative there
has modulus at most `(1/2 + ε) n²` for every fixed `ε > 0` and all sufficiently large `n`.

Source: T. F. Bloom, Erdős Problems, Problem #115, https://www.erdosproblems.com/115 (status PROVED
(LEAN)). UnsolvedMath record UM-30006728 (`EP-115`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The statement uses the monic normalization. The original statement notes cite A. Erëmenko,
*A Markov-type inequality for arbitrary plane continua*, Proc. Amer. Math. Soc. 135 (2007),
1505–1510, Theorem A (not read; unverified).
-/

/- Original statement comparison: Compared with the formal-conjectures statement
`ErdosProblems/115.lean` (equivalent; it is also stated for monic `p`; no code imported). -/

@[expose] public section

namespace MathlibExt.Analysis.ConnectedLemniscateDerivativeErdosProblem115Wanted

open Filter

/-- Erdős Problem 115: for every `ε > 0` and all large `n`, every monic complex polynomial `p` of
degree `n` whose filled lemniscate `{z : |p z| ≤ 1}` is connected satisfies `|p' z| ≤ (1/2 + ε) n²`
on that set. -/
def connectedLemniscateDerivativeBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p : Polynomial ℂ, p.Monic → p.natDegree = n →
    IsConnected {z : ℂ | ‖p.eval z‖ ≤ 1} → ∀ z : ℂ, ‖p.eval z‖ ≤ 1 →
      ‖p.derivative.eval z‖ ≤ (1 / 2 + ε) * (n : ℝ) ^ 2

open Polynomial Set Topology
open Polynomial.Chebyshev (T)
open MathlibExt.Analysis.Approximation.ChebyshevMinimax

variable {n : ℕ} {r : Fin n → ℝ} {B : ℝ}

private noncomputable def profile (r : Fin n → ℝ) (x : ℝ) : ℝ := ∏ i, (r i - x)

private noncomputable def slopeSum (r : Fin n → ℝ) : ℝ :=
  ∑ i, ∏ j ∈ Finset.univ.erase i, r j

private def BoundedToRoots (r : Fin n → ℝ) (B : ℝ) : Prop :=
  ∀ i x, 0 ≤ x → r i ≤ x ∨ |profile r x| ≤ B

private lemma profile_root (r : Fin n → ℝ) (i : Fin n) : profile r (r i) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

private lemma factors (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) :
    ∃ a : Fin n → ℂ, p = ∏ i, (X - C (a i)) := by
  have hs := IsAlgClosed.splits p
  have hn : n = p.roots.toList.length := by simp [← hd, hs.natDegree_eq_card_roots]
  rw [hn]
  refine ⟨fun i => p.roots.toList[i.val], ?_⟩
  refine (hs.eq_prod_roots_of_monic hp).trans ?_
  exact (Fin.prod_univ_fun_getElem p.roots.toList (fun a => X - C a)).trans
    (by rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]) |>.symm

-- Radial projection about z contracts every distance and covers each interval to a root.
private lemma radial_reduction (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : IsConnected {z : ℂ | ‖p.eval z‖ ≤ 1}) (z : ℂ) (hz : ‖p.eval z‖ ≤ 1) :
    ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧ (∏ i, d i) ≤ 1 ∧ BoundedToRoots d 1 ∧
      ‖p.derivative.eval z‖ ≤ slopeSum d := by
  obtain ⟨a, ha⟩ := factors p hp hd
  have he (w : ℂ) : ‖p.eval w‖ = ∏ i, ‖w - a i‖ := by
    simp [ha, eval_prod, norm_prod]
  refine ⟨fun i => ‖z - a i‖, fun i => norm_nonneg _, (he z).symm.le.trans hz, ?_, ?_⟩
  · intro i x hx
    by_cases hi : ‖z - a i‖ ≤ x
    · exact Or.inl hi
    right
    have hai : ‖p.eval (a i)‖ ≤ 1 := by
      rw [he, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
      norm_num
    obtain ⟨w, hw, rfl⟩ := hc.isPreconnected.intermediate_value (a := z) (b := a i) hz hai
      (f := fun w => ‖z - w‖) (by fun_prop) (show x ∈ Icc _ _ from ⟨by simpa, le_of_not_ge hi⟩)
    refine le_trans ?_ ((he w).symm.le.trans hw)
    rw [profile, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    simpa only [sub_sub_sub_cancel_left] using abs_norm_sub_norm_le (z - a j) (z - w)
  · rw [ha, derivative_prod_finset, eval_finsetSum]
    refine (norm_sum_le _ _).trans ?_
    simp [slopeSum, eval_prod, norm_prod]

-- Translating all distances up to the first level one can only increase the slope sum.
private lemma normalize (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (hp : (∏ i, d i) ≤ 1)
    (hb : BoundedToRoots d 1) :
    ∃ r : Fin n → ℝ, (∀ i, 0 ≤ r i) ∧ (∏ i, r i) = 1 ∧ BoundedToRoots r 1 ∧
      slopeSum d ≤ slopeSum r := by
  have h1 : 1 ≤ ∏ i, (d i + 1) := Finset.one_le_prod₀ fun i _ => by linarith [hd i]
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (f := fun u => ∏ i, (d i + u)) (by fun_prop)
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by simpa, h1⟩)
  refine ⟨fun i => d i + u, fun i => add_nonneg (hd i) hu.1, he, ?_, ?_⟩
  · intro i x hx
    by_cases h : u ≤ x
    · have heq : profile (fun j => d j + u) x = profile d (x - u) := by
        simp only [profile, sub_sub_eq_add_sub]
      rw [heq]
      exact (hb i (x - u) (sub_nonneg.mpr h)).imp_left fun hle => by linarith
    · right
      rw [profile, abs_of_nonneg (Finset.prod_nonneg fun j _ => by linarith [hd j])]
      exact le_trans (Finset.prod_le_prod₀ (fun j _ => by linarith [hd j])
        (fun j _ => sub_le_self (d j + u) hx)) he.le
  · exact Finset.sum_le_sum fun i _ => Finset.prod_le_prod₀ (fun j _ => hd j)
      fun j _ => le_add_of_nonneg_right hu.1

private noncomputable def realPoly (r : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (1 - r i))

private lemma eval_realPoly (r : Fin n → ℝ) (x : ℝ) :
    (realPoly r).eval (1 - x) = profile r x := by
  simp [realPoly, eval_prod, profile]

private lemma degree_realPoly (r : Fin n → ℝ) : (realPoly r).natDegree = n := by
  rw [realPoly, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

private lemma markov (hB : 0 < B) (hb : ∀ x ∈ Icc (0 : ℝ) 2, |profile r x| ≤ B) :
    slopeSum r ≤ B * (n : ℝ) ^ 2 := by
  have hp : (C B⁻¹ * realPoly r).degree ≤ n := degree_le_of_natDegree_le
    ((natDegree_C_mul_le _ _).trans (degree_realPoly r).le)
  have hnorm (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : |(C B⁻¹ * realPoly r).eval x| ≤ 1 := by
    have hb' := hb (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [← eval_realPoly, sub_sub_cancel] at hb'
    rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hB), inv_mul_le_iff₀ hB, mul_one]
    exact hb'
  have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) le_rfl hp hnorm
  have ht : (derivative (T ℝ n)).eval 1 = (n : ℝ) ^ 2 := by
    simpa using Chebyshev.iterate_derivative_T_eval_one_recurrence (R := ℝ) n 0
  have hd : (derivative (realPoly r)).eval 1 = slopeSum r := by
    simp [realPoly, derivative_prod_finset, eval_finsetSum, eval_prod, slopeSum]
  simpa [derivative_mul, ht, hd, inv_mul_le_iff₀ hB] using h

private def feasible (n : ℕ) (B : ℝ) : Set (Fin n → ℝ) :=
  Icc 0 (fun _ => 2) ∩ {r | (∏ i, r i) = B ∧ BoundedToRoots r B}

private lemma feasible_compact (n : ℕ) (B : ℝ) : IsCompact (feasible n B) := by
  unfold feasible
  apply isCompact_Icc.inter_right
  rw [Set.ofPred_and]
  refine (isClosed_eq (by fun_prop) continuous_const).inter ?_
  simp only [BoundedToRoots, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun _ => ?_
  rw [Set.ofPred_or]
  exact (isClosed_le (continuous_apply i) continuous_const).union
    (isClosed_le (f := fun a => |profile a x|) (by unfold profile; fun_prop) continuous_const)

private lemma pos_of_prod (hB : 0 < B) (h : ∀ i, 0 ≤ r i) (hp : (∏ i, r i) = B)
    (i : Fin n) : 0 < r i := by
  refine lt_of_le_of_ne (h i) fun he => hB.ne ?_
  rw [← hp]
  exact (Finset.prod_eq_zero (Finset.mem_univ i) he.symm).symm

private lemma slopeSum_eq (h : ∀ i, 0 < r i) (hp : (∏ i, r i) = B) :
    slopeSum r = B * ∑ i, (r i)⁻¹ := by
  rw [slopeSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hp, ← Finset.prod_erase_mul _ r (Finset.mem_univ i), mul_assoc,
    mul_inv_cancel₀ (h i).ne', mul_one]

private lemma pair_prod (i j : Fin n) (hne : i ≠ j) (r : Fin n → ℝ) :
    (∏ k, r k) = r i * r j * ∏ k ∈ (Finset.univ.erase i).erase j, r k := by
  rw [mul_assoc, Finset.mul_prod_erase _ r (by simp [hne.symm] : j ∈ Finset.univ.erase i),
    Finset.mul_prod_erase _ r (Finset.mem_univ i)]

private lemma pair_sum (i j : Fin n) (hne : i ≠ j) (r : Fin n → ℝ) :
    (∑ k, r k) = r i + r j + ∑ k ∈ (Finset.univ.erase i).erase j, r k := by
  rw [add_assoc, Finset.add_sum_erase _ r (by simp [hne.symm] : j ∈ Finset.univ.erase i),
    Finset.add_sum_erase _ r (Finset.mem_univ i)]

-- If the level is missed on a whole gap, this persists under small movements of its ends.
private lemma gap_open (i j : Fin n) (hgap : ∀ x ∈ Icc (r i) (r j), |profile r x| < B) :
    ∀ᶠ a in 𝓝 r, ∀ x ∈ Icc (0 : ℝ) 2, x ∈ Icc (a i) (a j) → |profile a x| < B := by
  let U : Set ((Fin n → ℝ) × ℝ) := {p | p.2 < p.1 i ∨ p.1 j < p.2 ∨ |profile p.1 p.2| < B}
  have ho : IsOpen U := by
    simp only [U, Set.ofPred_or]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).union
      ((isOpen_lt (by fun_prop) (by fun_prop)).union
        (isOpen_lt (by unfold profile; fun_prop) continuous_const))
  have hs : {r} ×ˢ Icc (0 : ℝ) 2 ⊆ U := by
    rintro ⟨a, x⟩ ⟨ha, _⟩
    change a = r at ha
    subst a
    exact or_iff_not_imp_left.mpr fun hl => or_iff_not_imp_left.mpr fun hu =>
      hgap x ⟨le_of_not_gt hl, le_of_not_gt hu⟩
  obtain ⟨A, D, hA, _, hr, hD, h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hs
  filter_upwards [hA.mem_nhds (hr (mem_singleton r))] with a ha
  intro x hx hax
  have hx' : (a, x) ∈ U := h ⟨ha, hD hx⟩
  exact (hx'.resolve_left hax.1.not_gt).resolve_left hax.2.not_gt

-- Spreading a pair at fixed product increases the sum of the reciprocal distances.
private lemma spread_increases {a : Fin n → ℝ} {i j : Fin n} (hne : i ≠ j)
    (hrest : ∀ k, k ≠ i → k ≠ j → a k = r k) (hpair : a i * a j = r i * r j)
    (hsum : r i + r j < a i + a j) (hr : ∀ k, 0 < r k) (ha : ∀ k, 0 < a k) :
    (∏ k, a k) = ∏ k, r k ∧ slopeSum r < slopeSum a := by
  have he : (∏ k, a k) = ∏ k, r k := by
    rw [pair_prod i j hne a, pair_prod i j hne r, hpair]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    exact hrest k hk.2.1 hk.1
  refine ⟨he, ?_⟩
  rw [slopeSum_eq hr rfl, slopeSum_eq ha he]
  apply mul_lt_mul_of_pos_left _ (Finset.prod_pos fun k _ => hr k)
  rw [pair_sum i j hne (fun k => (r k)⁻¹), pair_sum i j hne (fun k => (a k)⁻¹)]
  refine add_lt_add_of_lt_of_le ?_ (Finset.sum_le_sum fun k hk => ?_)
  · have hrecip (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : u⁻¹ + v⁻¹ = (u + v) / (u * v) := by
      field_simp
      exact add_comm _ _
    rw [hrecip _ _ (hr i) (hr j), hrecip _ _ (ha i) (ha j), hpair]
    exact div_lt_div_of_pos_right hsum (mul_pos (hr i) (hr j))
  · simp only [Finset.mem_erase] at hk
    rw [hrest k hk.2.1 hk.1]

-- Outside the enlarged gap the quadratic factor is nonnegative and only decreases.
private lemma spread_bounded {a : Fin n → ℝ} {i j : Fin n} (hne : i ≠ j)
    (hrest : ∀ k, k ≠ i → k ≠ j → a k = r k) (hpair : a i * a j = r i * r j)
    (hsum : r i + r j < a i + a j) (hij : a i ≤ a j) (hleft : a i ≤ r i)
    (hhi : a j < 2) (hg : ∀ x ∈ Icc (0 : ℝ) 2, x ∈ Icc (a i) (a j) → |profile a x| < B)
    (hb : BoundedToRoots r B) : BoundedToRoots a B := by
  intro k x hx
  by_cases hk : a k ≤ x
  · exact Or.inl hk
  right
  by_cases h : x ∈ Icc (a i) (a j)
  · exact (hg x ⟨hx, h.2.trans hhi.le⟩ h).le
  have hnonneg : 0 ≤ (a i - x) * (a j - x) := by
    rcases lt_or_ge x (a i) with h₁ | h₁
    · exact mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr (h₁.le.trans hij))
    · have h₂ : a j < x := lt_of_not_ge fun h₂ => h ⟨h₁, h₂⟩
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hij.trans h₂.le)) (sub_nonpos.mpr h₂.le)
  have hle : |(a i - x) * (a j - x)| ≤ |(r i - x) * (r j - x)| := by
    rw [abs_of_nonneg hnonneg]
    exact le_abs.mpr (.inl (by nlinarith [mul_le_mul_of_nonneg_right hsum.le hx]))
  have hbound : |profile r x| ≤ B := by
    by_cases hi : x < r i
    · exact (hb i x hx).resolve_left hi.not_ge
    have hj : a j < x := lt_of_not_ge fun h₂ => h ⟨hleft.trans (le_of_not_gt hi), h₂⟩
    have hki : k ≠ i := by rintro rfl; exact hk (hij.trans hj.le)
    have hkj : k ≠ j := by rintro rfl; exact hk hj.le
    exact (hb k x hx).resolve_left (by rwa [← hrest k hki hkj])
  refine le_trans ?_ hbound
  rw [profile, profile, pair_prod i j hne (fun k => a k - x),
    pair_prod i j hne (fun k => r k - x), abs_mul, abs_mul ((r i - x) * (r j - x))]
  refine mul_le_mul hle (le_of_eq (congrArg abs (Finset.prod_congr rfl fun k hk => ?_)))
    (abs_nonneg _) (abs_nonneg _)
  simp only [Finset.mem_erase] at hk
  rw [hrest k hk.2.1 hk.1]

private lemma saturated_gaps (hr : r ∈ feasible n B) (hB : 0 < B)
    (hlt : ∀ i, r i < 2) (hmax : IsMaxOn slopeSum (feasible n B) r)
    (i j : Fin n) (hne : i ≠ j) (hij : r i ≤ r j) :
    ∃ x ∈ Icc (r i) (r j), B ≤ |profile r x| := by
  by_contra! hgap
  have hpos := pos_of_prod hB hr.1.1 hr.2.1
  let move := fun (t : ℝ) (k : Fin n) => if k = i then r i / t else if k = j then r j * t else r k
  have hm : ContinuousAt move 1 := by
    apply continuousAt_pi.mpr
    intro k
    unfold move
    split_ifs <;> fun_prop (disch := norm_num)
  have hm1 : move 1 = r := by ext k; simp [move]; split_ifs <;> grind
  have ht : Tendsto move (𝓝[>] 1) (𝓝 r) := hm1 ▸ hm.continuousWithinAt
  have hlt' : ∀ᶠ t in 𝓝[>] (1 : ℝ), r j * t < 2 := by
    have h : ContinuousAt (fun t : ℝ => r j * t) 1 := by fun_prop
    exact h.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hlt j))
  obtain ⟨t, ht1, ht2, hg⟩ := (eventually_mem_nhdsWithin.and
    (hlt'.and (ht.eventually (gap_open i j hgap)))).exists
  change 1 < t at ht1
  have ht0 : 0 < t := zero_lt_one.trans ht1
  let a := move t
  have hai : a i = r i / t := by simp [a, move]
  have haj : a j = r j * t := by simp [a, move, hne.symm]
  have hrest (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : a k = r k := by simp [a, move, hki, hkj]
  have hleft : a i ≤ r i := by rw [hai]; exact div_le_self (hpos i).le ht1.le
  have hright : r j < a j := by rw [haj]; exact lt_mul_of_one_lt_right (hpos j) ht1
  have hpair : a i * a j = r i * r j := by rw [hai, haj]; field_simp
  have hsum : r i + r j < a i + a j := by
    apply lt_of_mul_lt_mul_right _ ((hpos j).trans hright).le
    linarith only [hpair, mul_pos (sub_pos.mpr hright) (sub_pos.mpr (hij.trans_lt hright))]
  have ha (k : Fin n) : 0 < a k := by
    by_cases hki : k = i
    · rw [hki, hai]; exact div_pos (hpos i) ht0
    by_cases hkj : k = j
    · rw [hkj]; exact (hpos j).trans hright
    rw [hrest k hki hkj]; exact hpos k
  have hhi : a j < 2 := haj.trans_lt ht2
  obtain ⟨he, hs⟩ := spread_increases hne hrest hpair hsum hpos ha
  apply hs.not_ge
  apply hmax
  refine ⟨⟨fun k => (ha k).le, ?_⟩, he.trans hr.2.1, spread_bounded hne hrest hpair hsum
    (hleft.trans (hij.trans hright.le)) hleft hhi hg hr.2.2⟩
  intro k
  by_cases hki : k = i
  · exact hki ▸ hleft.trans (hlt i).le
  by_cases hkj : k = j
  · exact hkj ▸ hhi.le
  exact (hrest k hki hkj).le.trans (hlt k).le

-- Two points separated by a level point cannot belong to the same intervening interval.
private def Together (S : Set ℝ) (a b : ℝ) : Prop :=
  ∀ u ∈ S, (u ≤ a → u < b) ∧ (a ≤ u → b < u)

private lemma different_intervals {S : Set ℝ}
    (hsep : ∀ i j, i ≠ j → r i ≤ r j → ∃ u ∈ S, u ∈ Icc (r i) (r j))
    {i j : Fin n} {y : ℝ} (hi : Together S (r i) y) (hj : Together S (r j) y) : i = j := by
  by_contra h
  rcases le_total (r i) (r j) with hle | hle
  · obtain ⟨u, hu, hu₁, hu₂⟩ := hsep i j h hle
    exact ((hi u hu).2 hu₁).not_ge ((hj u hu).1 hu₂).le
  · obtain ⟨u, hu, hu₁, hu₂⟩ := hsep j i (Ne.symm h) hle
    exact ((hj u hu).2 hu₁).not_ge ((hi u hu).1 hu₂).le

-- In each interval, a polynomial with the same signs at the level points has a zero.
private lemma root_in_interval {S : Set ℝ} (hc : IsCompact S)
    (hsep : ∀ i j, i ≠ j → r i ≤ r j → ∃ u ∈ S, u ∈ Icc (r i) (r j))
    {q : ℝ[X]} (hsign : ∀ u ∈ S, 0 < profile r u * q.eval (1 - u))
    (i : Fin n) (hl : ∃ l ∈ S, l ≤ r i) (hu : ∃ u ∈ S, r i ≤ u) :
    ∃ y, Together S (r i) y ∧ q.IsRoot (1 - y) := by
  obtain ⟨a, ha⟩ := (hc.inter_right isClosed_Iic).exists_isGreatest hl
  obtain ⟨b, hb⟩ := (hc.inter_right isClosed_Ici).exists_isLeast hu
  have hab : a ≤ b := le_trans ha.1.2 hb.1.2
  let f := fun x => (∏ j ∈ Finset.univ.erase i, (r j - x)) * q.eval (1 - x)
  have hf (u : ℝ) (hu : u ∈ S) : 0 < (r i - u) * f u := by
    unfold f
    rw [← mul_assoc, Finset.mul_prod_erase _ (fun j => r j - u) (Finset.mem_univ i)]
    exact hsign u hu
  have hfa := pos_of_mul_pos_right (hf a ha.1.1) (sub_nonneg.mpr ha.1.2)
  have hfb : f b < 0 := by
    by_contra! h
    exact (hf b hb.1.1).not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.1.2) h)
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc' hab (f := f) (by unfold f; fun_prop)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hfb.le, hfa.le⟩)
  have hay := lt_of_le_of_ne hy.1 (fun h => hfa.ne' (h.symm ▸ he))
  have hyb := lt_of_le_of_ne hy.2 (fun h => hfb.ne (h ▸ he))
  have hy' : Together S (r i) y := fun u hu =>
    ⟨fun h => lt_of_le_of_lt (ha.2 ⟨hu, h⟩) hay, fun h => lt_of_lt_of_le hyb (hb.2 ⟨hu, h⟩)⟩
  refine ⟨y, hy', (mul_eq_zero.mp he).resolve_left ?_⟩
  intro hz
  obtain ⟨j, hj, heq⟩ := Finset.prod_eq_zero_iff.mp hz
  have hj' : Together S (r j) y := by
    rw [← sub_eq_zero.mp heq]
    intro u hu
    have hne : u ≠ r j := by
      rintro rfl
      simpa [profile_root] using hsign _ hu
    exact ⟨fun h => h.lt_of_ne hne, fun h => h.lt_of_ne hne.symm⟩
  exact (Finset.mem_erase.mp hj).1 (different_intervals hsep hj' hy')

private lemma alternating_bound (hB : 0 < B) (hsize : 1 < 2 ^ (n - 1) * B)
    (hpos : ∀ i, 0 < r i) (hp : (∏ i, r i) = B)
    (hgap : ∀ i j, i ≠ j → r i ≤ r j → ∃ x ∈ Icc (r i) (r j), B ≤ |profile r x|)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) (hlt : ∀ i, r i < x) : |profile r x| ≤ B := by
  by_contra! hxB
  let S := Icc (0 : ℝ) x ∩ {u | B ≤ |profile r u|}
  have hc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le continuous_const (by unfold profile; fun_prop))
  have h0 : 0 ∈ S := ⟨⟨le_rfl, hx.1⟩, by simp [profile, hp, le_abs_self]⟩
  have hX : x ∈ S := ⟨⟨hx.1, le_rfl⟩, hxB.le⟩
  have hsep (i j : Fin n) (hne : i ≠ j) (hij : r i ≤ r j) :
      ∃ u ∈ S, u ∈ Icc (r i) (r j) := by
    obtain ⟨u, hu, h⟩ := hgap i j hne hij
    exact ⟨u, ⟨⟨(hpos i).le.trans hu.1, hu.2.trans (hlt j).le⟩, h⟩, hu⟩
  have hcB : ((2 : ℝ) ^ (n - 1))⁻¹ < B := by
    rw [← one_div, div_lt_iff₀ (by positivity)]
    rwa [mul_comm]
  let q := realPoly r - chebyshevMonic n
  have hsign (u : ℝ) (hu : u ∈ S) : 0 < profile r u * q.eval (1 - u) := by
    have hh : 1 - u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1.2, hx.2], by linarith [hu.1.1]⟩
    have ht := (abs_eval_chebyshevMonic_le n hh).trans_lt hcB
    unfold q
    rw [eval_sub, eval_realPoly]
    rcases le_abs.mp (show B ≤ |profile r u| from hu.2) with h | h
    · exact mul_pos (hB.trans_le h) (sub_pos.mpr ((abs_lt.mp ht).2.trans_le h))
    · exact mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr (by linarith [(abs_lt.mp ht).1]))
  have hq : q ≠ 0 := by
    intro h
    simpa [h] using hsign 0 h0
  have hdeg : q.natDegree < n := by
    have hm : (realPoly r).Monic := monic_prod_X_sub_C (fun i => 1 - r i) _
    have ht := chebyshevMonic_monic n
    have hdeg : (realPoly r).degree = n := by rw [degree_eq_natDegree hm.ne_zero, degree_realPoly]
    refine (natDegree_lt_iff_degree_lt hq).mpr (lt_of_lt_of_eq
      (degree_sub_lt_left ?_ hm.ne_zero (hm.trans ht.symm)) hdeg)
    rw [hdeg, degree_eq_natDegree ht.ne_zero, natDegree_chebyshevMonic]
  choose y hy hroot using fun i => root_in_interval hc hsep hsign i
    ⟨0, h0, (hpos i).le⟩ ⟨x, hX, (hlt i).le⟩
  have hinj : Function.Injective (fun i => 1 - y i) := by
    intro i j h
    have he : y i = y j := sub_right_injective h
    exact different_intervals hsep (hy i) (he.symm ▸ hy j)
  have hsub : Finset.univ.image (fun i => 1 - y i) ⊆ q.roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr (hroot i))
  have hk := (Finset.card_le_card hsub).trans (q.roots.toFinset_card_le.trans q.card_roots')
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hk
  exact hdeg.not_ge hk

private lemma real_bound (hB : 0 < B) (hsize : 1 < 2 ^ (n - 1) * B)
    (hpos : ∀ i, 0 ≤ r i) (hp : (∏ i, r i) = B) (hb : BoundedToRoots r B) :
    slopeSum r ≤ B * (n : ℝ) ^ 2 := by
  by_contra! h
  have bad (a : Fin n → ℝ) (ha : BoundedToRoots a B) (hs : B * (n : ℝ) ^ 2 < slopeSum a) :
      ∃ x ∈ Icc (0 : ℝ) 2, B < |profile a x| ∧ ∀ i, a i < x := by
    have hfail : ¬ ∀ x ∈ Icc (0 : ℝ) 2, |profile a x| ≤ B := fun h' => (markov hB h').not_gt hs
    push Not at hfail
    obtain ⟨x, hx, he⟩ := hfail
    refine ⟨x, hx, he, fun i => lt_of_le_of_ne ((ha i x hx.1).resolve_right he.not_ge) ?_⟩
    rintro rfl
    simp [profile_root, hB.not_gt] at he
  obtain ⟨x, hx, _, hlt⟩ := bad r hb h
  have hr : r ∈ feasible n B := ⟨⟨hpos, fun i => (hlt i).le.trans hx.2⟩, hp, hb⟩
  obtain ⟨a, ha, hmax⟩ := (feasible_compact n B).exists_isMaxOn ⟨r, hr⟩
    (f := slopeSum) (by unfold slopeSum; fun_prop)
  obtain ⟨y, hy, hbad, hlt'⟩ := bad a ha.2.2 (h.trans_le (hmax hr))
  have hpos' := pos_of_prod hB ha.1.1 ha.2.1
  exact hbad.not_ge (alternating_bound hB hsize hpos' ha.2.1
    (saturated_gaps ha hB (fun i => (hlt' i).trans_le hy.2) hmax) y hy hlt')

private lemma scaled_bound {s : ℝ} (hs : 0 < s) (hn : 0 < n) (hsize : 2 < (2 * s) ^ n)
    (hpos : ∀ i, 0 ≤ r i) (hp : (∏ i, r i) = 1) (hb : BoundedToRoots r 1) :
    slopeSum r ≤ s * (n : ℝ) ^ 2 := by
  let a := fun i => s * r i
  have hpow : s ^ n = s ^ (n - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hsize' : 1 < 2 ^ (n - 1) * s ^ n := by
    rw [mul_pow, show (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 by
      rw [← pow_succ, Nat.sub_add_cancel hn]] at hsize
    linarith
  have hp' : (∏ i, a i) = s ^ n := by simp [a, Finset.prod_mul_distrib, hp]
  have hb' : BoundedToRoots a (s ^ n) := by
    intro i x hx
    rcases hb i (x / s) (div_nonneg hx hs.le) with hi | hi
    · exact Or.inl (by simpa [a, mul_comm] using (le_div_iff₀ hs).mp hi)
    · right
      have he : profile a x = s ^ n * profile r (x / s) := by
        have eq (j : Fin n) : a j - x = s * (r j - x / s) := by
          rw [mul_sub, mul_div_cancel₀ _ hs.ne']
        simp only [profile, eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [he, abs_mul, abs_of_pos (pow_pos hs _)]
      exact mul_le_of_le_one_right (pow_pos hs _).le hi
  have h := real_bound (pow_pos hs _) hsize' (fun i => mul_nonneg hs.le (hpos i)) hp' hb'
  have he : slopeSum a = s ^ (n - 1) * slopeSum r := by
    simp [slopeSum, a, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [he, hpow, mul_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos hs _)

/--
Resolved true: Erëmenko and Lempert proved that for monic `p` of degree `n` with connected `{|p| ≤
1}`, `|p'| ≤ 2^{1/n - 1} n²` on that set, the value attained by the Chebyshev polynomials; `2^{1/n -
1} n² ≤ (1/2 + ε) n²` once `2^{1/n} ≤ 1 + 2ε`. erdosproblems.com/115 lists the problem as proved.
Source: T. F. Bloom, Erdős Problems, Problem #115, https://www.erdosproblems.com/115 (status PROVED
(LEAN)); resolution: A. Erëmenko and L. Lempert, An extremal problem for polynomials, Proc. Amer.
Math. Soc. 122 (1994), 191-193, main theorem, as restated in A. Erëmenko, Proc. Amer. Math. Soc. 135
(2007), Theorem A: for monic p of degree n with {|p| ≤ 1} connected, sup over that set of |p'| ≤
2^{1/n - 1} n², attained by Chebyshev polynomials (erdosproblems.com/115).
-/
public theorem connectedLemniscateDerivativeBound_holds : connectedLemniscateDerivativeBound := by
  intro ε hε
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show 1 < 2 * (1 / 2 + ε) by linarith)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 2)] with n hn hlarge
  intro p hp hd hc z hz
  obtain ⟨d, hd₀, hd₁, hd₂, hd₃⟩ := radial_reduction p hp hd hc z hz
  obtain ⟨r, hr₀, hr₁, hr₂, hr₃⟩ := normalize d hd₀ hd₁ hd₂
  exact hd₃.trans (hr₃.trans (scaled_bound (by positivity) hn hlarge hr₀ hr₁ hr₂))

end MathlibExt.Analysis.ConnectedLemniscateDerivativeErdosProblem115Wanted
