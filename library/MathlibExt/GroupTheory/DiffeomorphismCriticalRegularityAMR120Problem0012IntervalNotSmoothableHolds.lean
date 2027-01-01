/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Finiteness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Critical Hölder regularity for interval actions

For `0 < α < β < 1`, `intervalNotSmoothable_holds` constructs a finitely generated group of
orientation-preserving interval diffeomorphisms with positive, α-Hölder derivatives. Every
faithful action of this group by interval homeomorphisms has an element that fails the
corresponding condition at exponent β.

Two generators satisfy `a * b = b * b * a`. In a hypothetical smoother action, the common
centralizer of these generators fixes a point moved by `b`. Three more generators transport
this point along a strictly ordered sequence. On a short block of the sequence, the Hölder
bound on the derivatives prevents two successive transports in the prescribed time.

To realize the relations at exponent α, choose `1 < p < 2` with `p * α < β`. Use successive
intervals of lengths proportional to `(i + 1) ^ (-p)` and iteration counts of order
`(i + 1) ^ (p * α)`. Each transport contracts a small neighborhood by a factor of eight.

## References

* A. Navas, Group actions on 1-manifolds: a list of very concrete open questions, Proceedings
  of the International Congress of Mathematicians 2018, Vol. 2, World Scientific (2018),
  2029-2056, arXiv:1712.06462, Question 13.
* S.-h. Kim, T. Koberda, Diffeomorphism groups of critical regularity, Invent. Math. 221
  (2020), 421-501, arXiv:1711.05589, Main Theorem.


## Attribution
Source: A. Navas, Group actions on 1-manifolds: a list of very concrete open questions, Proceedings
of the International Congress of Mathematicians 2018, Vol. 2, World Scientific (2018), 2029-2056,
arXiv:1712.06462, Question 13. UnsolvedMath record UM-00800298 (`AMR-120-0012`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.DiffeomorphismCriticalRegularityAMR120Problem0012Wanted

/-- `f` is an orientation-preserving `C^{1+α}` diffeomorphism of the interval `[0, 1]`: it is
monotone and agrees on `[0, 1]` with a function `F` that is `C¹` on `[0, 1]` (one-sided derivatives
at the endpoints), has positive derivative there, and whose derivative is `α`-Hölder continuous. -/
def IsIntervalDiffOneAlpha (α : ℝ) (f : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) : Prop :=
  Monotone f ∧ ∃ F : ℝ → ℝ, (∀ x : Set.Icc (0 : ℝ) 1, (f x : ℝ) = F x) ∧
    ContDiffOn ℝ 1 F (Set.Icc 0 1) ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < derivWithin F (Set.Icc 0 1) x) ∧
    ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin F (Set.Icc 0 1) x - derivWithin F (Set.Icc 0 1) y| ≤ C * |x - y| ^ α

/-- Navas, Question 13 for the interval: for `0 < α < β < 1` there is a finitely generated group of
orientation-preserving `C^{1+α}` diffeomorphisms of `[0, 1]` that does not embed into the group of
`C^{1+β}` diffeomorphisms of `[0, 1]`. -/
def intervalNotSmoothable : Prop :=
  ∀ α β : ℝ, 0 < α → α < β → β < 1 →
    ∃ G : Subgroup (Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1), G.FG ∧
      (∀ g ∈ G, IsIntervalDiffOneAlpha α g) ∧
      ∀ φ : G →* (Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1), Function.Injective φ →
        ∃ g, ¬ IsIntervalDiffOneAlpha β (φ g)

private abbrev I := Set.Icc (0 : ℝ) 1
private abbrev H := I ≃ₜ I

private theorem secant {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F I) (x y : I) :
    ∃ z : I, |(z : ℝ) - x| ≤ |(y : ℝ) - x| ∧
      F y - F x = derivWithin F I z * ((y : ℝ) - x) := by
  have aux (a b : I) (h : a < b) :
      ∃ z : I, a ≤ z ∧ z ≤ b ∧ F b - F a = derivWithin F I z * ((b : ℝ) - a) := by
    have sub : Set.Icc (a : ℝ) b ⊆ I := Set.Icc_subset_Icc a.property.1 b.property.2
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope F (show (a : ℝ) < b from h)
      (hF.continuousOn.mono sub)
      ((hF.differentiableOn one_ne_zero).mono (Set.Ioo_subset_Icc_self.trans sub))
    refine ⟨⟨z, sub (Set.Ioo_subset_Icc_self hz)⟩, hz.1.le, hz.2.le, ?_⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (a.property.1.trans_lt hz.1)
      (hz.2.trans_le b.property.2))]
    exact ((eq_div_iff (sub_ne_zero.mpr (ne_of_gt (show (b : ℝ) > a from h)))).mp he).symm
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨z, h₁, h₂, he⟩ := aux x y h
    refine ⟨z, ?_, he⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ z from h₁)),
      abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ y from h.le))]
    exact sub_le_sub_right (show (z : ℝ) ≤ y from h₂) _
  · exact ⟨x, le_rfl, by simp⟩
  · obtain ⟨z, h₁, h₂, he⟩ := aux y x h
    refine ⟨z, ?_, ?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr (show (z : ℝ) ≤ x from h₂)),
        abs_of_nonpos (sub_nonpos.mpr (show (y : ℝ) ≤ x from h.le))]
      exact neg_le_neg (sub_le_sub_right (show (y : ℝ) ≤ z from h₁) _)
    · rw [← neg_sub (F x), he, ← neg_sub (x : ℝ), mul_neg]

private theorem displacement {β : ℝ} (hβ : 0 < β) {g : H} (hg : IsIntervalDiffOneAlpha β g) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b z : I, g a = a → g b = b → a ≠ b →
      |(z : ℝ) - a| ≤ |(b : ℝ) - a| →
      |(g z : ℝ) - z| ≤ C * (2 * |(b : ℝ) - a|) ^ β * |(z : ℝ) - a| := by
  obtain ⟨_, F, he, hd, _, K, hk⟩ := hg
  refine ⟨|K| + 1, by positivity, ?_⟩
  intro a b z ha hb hab hz
  obtain ⟨x, hx, h₁⟩ := secant hd a b
  obtain ⟨y, hy, h₂⟩ := secant hd a z
  rw [← he a, ← he b, ha, hb] at h₁
  rw [← he a, ← he z, ha] at h₂
  have h₃ : derivWithin F I x = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (show (b : ℝ) ≠ a from
      fun e ↦ hab (Subtype.ext e.symm)))
    rw [one_mul, ← h₁]
  have h₄ : |(y : ℝ) - x| ≤ 2 * |(b : ℝ) - a| := by
    linarith [abs_sub_le (y : ℝ) a x, abs_sub_comm (a : ℝ) x]
  have h₅ := hk y y.property x x.property
  change |derivWithin F I y - derivWithin F I x| ≤ _ at h₅
  rw [h₃] at h₅
  rw [show (g z : ℝ) - z = (derivWithin F I y - 1) * ((z : ℝ) - a) by
    rw [sub_mul, one_mul, ← h₂]; ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (h₅.trans (mul_le_mul
    (by linarith [le_abs_self K]) (Real.rpow_le_rpow (abs_nonneg _) h₄ hβ.le)
      (by positivity) (by positivity))) (abs_nonneg _)

private def OrderedChain (x : ℕ → I) : Prop := StrictMono x ∨ StrictAnti x

private noncomputable def gap (a b : I) : ℝ := |(b : ℝ) - a|

private theorem gap_comm (a b : I) : gap a b = gap b a := abs_sub_comm _ _

private theorem gap_add {x : ℕ → I} (hx : OrderedChain x) {i j k : ℕ}
    (h : i ≤ j) (h' : j ≤ k) : gap (x i) (x k) = gap (x i) (x j) + gap (x j) (x k) := by
  unfold gap
  rcases hx with hx | hx
  · have p : (x i : ℝ) ≤ x j := hx.monotone h
    have q : (x j : ℝ) ≤ x k := hx.monotone h'
    rw [abs_of_nonneg (sub_nonneg.mpr (p.trans q)), abs_of_nonneg (sub_nonneg.mpr p),
      abs_of_nonneg (sub_nonneg.mpr q)]
    ring
  · have p : (x j : ℝ) ≤ x i := hx.antitone h
    have q : (x k : ℝ) ≤ x j := hx.antitone h'
    rw [abs_of_nonpos (sub_nonpos.mpr (q.trans p)), abs_of_nonpos (sub_nonpos.mpr p),
      abs_of_nonpos (sub_nonpos.mpr q)]
    ring

private theorem gap_nested {x : ℕ → I} (hx : OrderedChain x) {i j k l : ℕ}
    (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l) : gap (x j) (x k) ≤ gap (x i) (x l) := by
  rw [gap_add hx h (h'.trans h''), gap_add hx h' h'']
  exact le_add_of_nonneg_of_le (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))

private def Estimate (β C : ℝ) (g : H) : Prop :=
  ∀ a b z : I, g a = a → g b = b → a ≠ b → gap a z ≤ gap a b →
    gap z (g z) ≤ C * (2 * gap a b) ^ β * gap a z

private theorem iterate_estimate {β C : ℝ} (hβ : 0 < β) (hC : 0 < C)
    {g : H} (hm : Monotone g) (hg : Estimate β C g)
    {a b x y : I} {n : ℕ} (ha : g a = a) (hb : g b = b) (hab : a ≠ b)
    (hy : g^[n] x = y) {d D : ℝ} (hx : gap a x ≤ d) (hy' : gap a y ≤ d)
    (hd : d ≤ gap a b) (hD : gap a b ≤ D) :
    gap x y ≤ n * C * (2 * D) ^ β * d := by
  have hd₀ : 0 ≤ d := (abs_nonneg _).trans hx
  have hD₀ := (hd₀.trans hd).trans hD
  have horb (i : ℕ) (hi : i ≤ n) : gap a (g^[i] x) ≤ d := by
    unfold gap at *
    rw [abs_sub_le_iff] at hx hy' ⊢
    subst y
    rcases le_total x (g x) with h | h
    · have hmono := hm.monotone_iterate_of_le_map h
      have p : (x : ℝ) ≤ g^[i] x := hmono (Nat.zero_le i)
      have q : (g^[i] x : ℝ) ≤ g^[n] x := hmono hi
      constructor <;> linarith
    · have hmono := hm.antitone_iterate_of_map_le h
      have p : (g^[i] x : ℝ) ≤ x := hmono (Nat.zero_le i)
      have q : (g^[n] x : ℝ) ≤ g^[i] x := hmono hi
      constructor <;> linarith
  have aux (i : ℕ) (hi : i ≤ n) : gap x (g^[i] x) ≤ i * C * (2 * D) ^ β * d := by
    induction i with
    | zero => simp [gap]
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have hz := horb i hi'
      have hs := (hg _ _ _ ha hb hab (hz.trans hd)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hd₀.trans hd))
            (mul_le_mul_of_nonneg_left hD (by norm_num)) hβ.le) hC.le)
          hz (abs_nonneg _) (by positivity))
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      have ht : gap x (g (g^[i] x)) ≤ gap (g^[i] x) (g (g^[i] x)) + gap x (g^[i] x) :=
        abs_sub_le _ _ _
      linarith [ih hi']
  rw [← hy]
  exact aux n le_rfl

-- The two middle gaps add to the distance between the two inner fixed points.
-- Estimate both displacements relative to this distance, then cancel it.
private theorem two_steps {β C : ℝ} (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → I} (hx : OrderedChain x) {i m n : ℕ} {f g : H}
    (hf : Estimate β C f) (hg : Estimate β C g) (mf : Monotone f) (mg : Monotone g)
    (fa : f (x i) = x i) (fb : f (x (i + 3)) = x (i + 3))
    (ga : g (x (i + 1)) = x (i + 1)) (gb : g (x (i + 4)) = x (i + 4))
    (fy : f^[m] (x (i + 1)) = x (i + 2)) (gy : g^[n] (x (i + 2)) = x (i + 3)) :
    1 ≤ (m + (n : ℝ)) * C * (2 * gap (x i) (x (i + 4))) ^ β := by
  have inj : Function.Injective x := hx.elim StrictMono.injective StrictAnti.injective
  have hne {j k : ℕ} (h : j ≠ k) : x j ≠ x k := inj.ne h
  let d := gap (x (i + 1)) (x (i + 3))
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr fun e ↦
    hne (show i + 3 ≠ i + 1 by omega) (Subtype.ext e))
  have p := iterate_estimate hβ hC mf hf fb fa (hne (by omega)) fy
    (d := d) (D := gap (x i) (x (i + 4))) (by rw [gap_comm])
    (by rw [gap_comm]; exact gap_nested hx (by omega) (by omega) le_rfl)
    (by rw [gap_comm (x (i + 3))]; exact gap_nested hx (by omega) (by omega) le_rfl)
    (by rw [gap_comm]; exact gap_nested hx le_rfl (by omega) (by omega))
  have q := iterate_estimate hβ hC mg hg ga gb (hne (by omega)) gy
    (d := d) (D := gap (x i) (x (i + 4)))
    (gap_nested hx le_rfl (by omega) (by omega)) le_rfl
    (gap_nested hx le_rfl (by omega) (by omega)) (gap_nested hx (by omega) (by omega) le_rfl)
  apply le_of_mul_le_mul_right _ hd
  have he : d = gap (x (i + 1)) (x (i + 2)) + gap (x (i + 2)) (x (i + 3)) :=
    gap_add hx (by omega) (by omega)
  linarith

private theorem short_block {x : ℕ → I} (hx : OrderedChain x) {N : ℕ} (hN : 0 < N) :
    ∃ k < N, gap (x (4 * k)) (x (4 * k + 4)) ≤ 1 / (N : ℝ) := by
  by_contra! h
  have aux (j : ℕ) (hj : j ≤ N) (hp : 0 < j) :
      (j : ℝ) * (1 / N) < gap (x 0) (x (4 * j)) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [Nat.mul_succ, gap_add hx (Nat.zero_le (4 * j)) (by omega), Nat.cast_succ,
        add_mul, one_mul]
      apply add_lt_add_of_le_of_lt _ (h j hj)
      by_cases hz : j = 0
      · simp [hz, gap]
      exact (ih (by omega) (by omega)).le
  have h₁ := aux N le_rfl hN
  rw [mul_one_div, div_self (by positivity)] at h₁
  have h₂ : gap (x 0) (x (4 * N)) ≤ 1 := by
    rw [gap, abs_sub_le_iff]
    have a := (x 0).property
    have b := (x (4 * N)).property
    simp only [Set.mem_Icc] at a b
    constructor <;> linarith
  exact h₁.not_ge h₂

private def Fast (β : ℝ) (m : ℕ → ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, 0 < N ∧ ∀ k < N,
    ((m (4 * k + 1) : ℝ) + m (4 * k + 2)) * C * (2 * (1 / (N : ℝ))) ^ β < 1

private theorem no_chain {β : ℝ} (hβ : 0 < β) {x : ℕ → I} (hx : OrderedChain x)
    {m : ℕ → ℕ} (hm : Fast β m) {g : ℕ → H} (hg : ∀ i, IsIntervalDiffOneAlpha β (g i))
    (hf : Set.Finite (Set.range g)) (ha : ∀ i, g (i + 1) (x i) = x i)
    (hb : ∀ i, g i (x (i + 2)) = x (i + 2)) (hy : ∀ i, (g i)^[m i] (x i) = x (i + 1)) :
    False := by
  have hp (f : H) (h : f ∈ Set.range g) : ∃ C, 0 < C ∧ Estimate β C f := by
    obtain ⟨i, rfl⟩ := h
    exact displacement hβ (hg i)
  choose! c hc he using hp
  obtain ⟨C, hC⟩ := (hf.image c).bddAbove
  have bound (i : ℕ) : c (g i) ≤ C := hC (Set.mem_image_of_mem _ (Set.mem_range_self i))
  have pos := (hc _ (Set.mem_range_self 0)).trans_le (bound 0)
  have est (i : ℕ) : Estimate β C (g i) := by
    intro a b z h₁ h₂ h₃ h₄
    exact (he _ (Set.mem_range_self i) a b z h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bound i)
        (Real.rpow_nonneg (by unfold gap; positivity) _)) (abs_nonneg _))
  obtain ⟨N, hN, h⟩ := hm C pos
  obtain ⟨k, hk, hs⟩ := short_block hx hN
  have hl := two_steps hβ pos hx (est (4 * k + 1)) (est (4 * k + 2)) (hg _).1 (hg _).1
    (ha (4 * k)) (hb _) (ha _) (hb _) (hy _) (hy _)
  exact (h k hk).not_ge (hl.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by unfold gap; positivity)
      (mul_le_mul_of_nonneg_left hs (by norm_num)) hβ.le) (by positivity)))

open Filter Topology

private theorem slope_limit {β : ℝ} (hβ : 0 < β) {g : H}
    (hg : IsIntervalDiffOneAlpha β g) (p : I) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : ℕ → I, Tendsto x atTop (𝓝 p) → Tendsto y atTop (𝓝 p) →
      ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 D) ∧ ∀ n, 0 < s n ∧
        gap (g (x n)) (g (y n)) = s n * gap (x n) (y n) := by
  obtain ⟨_, F, he, hd, hp, C, hC⟩ := hg
  refine ⟨_, hp p p.property, ?_⟩
  intro x y hx hy
  choose z hz hs using fun n ↦ secant hd (x n) (y n)
  refine ⟨fun n ↦ derivWithin F I (z n), ?_, fun n ↦ ⟨hp _ (z n).property, ?_⟩⟩
  · have h₁ := (continuous_subtype_val.tendsto p).comp hx
    have h₂ := (continuous_subtype_val.tendsto p).comp hy
    have h₃ : Tendsto (fun n ↦ |(z n : ℝ) - p|) atTop (𝓝 0) := by
      have h := (h₂.sub h₁).abs.add (h₁.sub_const (p : ℝ)).abs
      simp only [sub_self, abs_zero, add_zero, Function.comp_def] at h
      exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦
        (abs_sub_le _ (x n : ℝ) _).trans (add_le_add_left (hz n) _)) h
    have h := (h₃.rpow_const (p := β) (Or.inr hβ.le)).const_mul C
    rw [Real.zero_rpow hβ.ne', mul_zero] at h
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by
      rw [Real.dist_eq]; exact hC _ (z n).property _ p.property) h
  · rw [gap, he, he, hs, abs_mul, abs_of_pos (hp _ (z n).property)]
    rfl

private theorem gap_pos {x y : I} (h : y ≠ x) : 0 < gap x y :=
  abs_pos.mpr (sub_ne_zero.mpr fun e ↦ h (Subtype.ext e))

private theorem gap_double {b : H} (hb : Monotone b) (x : I) :
    gap x (b (b x)) = gap x (b x) + gap (b x) (b (b x)) := by
  unfold gap
  rcases le_total x (b x) with h | h
  · have u : (x : ℝ) ≤ b x := h
    have v : (b x : ℝ) ≤ b (b x) := hb h
    rw [abs_of_nonneg (sub_nonneg.mpr (u.trans v)), abs_of_nonneg (sub_nonneg.mpr u),
      abs_of_nonneg (sub_nonneg.mpr v)]
    ring
  · have u : (b x : ℝ) ≤ x := h
    have v : (b (b x) : ℝ) ≤ b x := hb h
    rw [abs_of_nonpos (sub_nonpos.mpr (v.trans u)), abs_of_nonpos (sub_nonpos.mpr u),
      abs_of_nonpos (sub_nonpos.mpr v)]
    ring

private theorem no_decay {r : ℕ → ℝ} {c : ℝ} (hc : 1 < c) (hr : ∀ n, 0 < r n)
    (bound : ∃ B, ∀ᶠ n in atTop, r n ≤ B)
    (growth : ∀ᶠ n in atTop, c * r n ≤ r (n + 1)) : False := by
  obtain ⟨B, hb⟩ := bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.and growth)
  have h (n : ℕ) : c ^ n * r N ≤ r (N + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (hN _ (by omega)).2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / r N) hc
  exact ((div_lt_iff₀ (hr N)).mp hn).not_ge ((h n).trans (hN _ (by omega)).1)

-- At a common fixed point, compare the displacement by b with the distance to the
-- point. The scaling relation forces this bounded ratio to grow along inverse a-orbits.
private theorem limit_moved {a b : H} {β : ℝ} (hβ : 0 < β)
    (ha : IsIntervalDiffOneAlpha β a) (hb : IsIntervalDiffOneAlpha β b)
    (rel : ∀ t, a (b t) = b (b (a t))) {p : I} (ap : a p = p) {x : ℕ → I}
    (hx : Tendsto x atTop (𝓝 p)) (hm : ∀ n, b (x n) ≠ x n)
    (step : (∀ n, a (x (n + 1)) = x n) ∨ (∀ n, a (x n) = x n)) : b p ≠ p := by
  intro bp
  have hne (n : ℕ) : x n ≠ p := fun e ↦ hm n (by rw [e, bp])
  have hax : Tendsto (fun n ↦ a (x n)) atTop (𝓝 p) :=
    ap ▸ (a.continuous.tendsto p).comp hx
  have hbx : Tendsto (fun n ↦ b (x n)) atTop (𝓝 p) :=
    bp ▸ (b.continuous.tendsto p).comp hx
  have hbax : Tendsto (fun n ↦ b (a (x n))) atTop (𝓝 p) :=
    bp ▸ (b.continuous.tendsto p).comp hax
  obtain ⟨A, hA, s⟩ := slope_limit hβ ha p
  obtain ⟨B, hB, t⟩ := slope_limit hβ hb p
  obtain ⟨u, hu, eu⟩ := s x (fun _ ↦ p) hx tendsto_const_nhds
  obtain ⟨v, hv, ev⟩ := s x _ hx hbx
  obtain ⟨w, hw, ew⟩ := t _ _ hax hbax
  obtain ⟨q, hq, eq⟩ := t x (fun _ ↦ p) hx tendsto_const_nhds
  let r (n : ℕ) := gap (x n) (b (x n)) / gap (x n) p
  have hr (n : ℕ) : 0 < r n := div_pos (gap_pos (hm n)) (gap_pos (hne n).symm)
  have hbound : ∃ M, ∀ᶠ n in atTop, r n ≤ M := by
    refine ⟨B + 2, ?_⟩
    filter_upwards [hq.eventually_lt_const (show B < B + 1 by linarith)] with n hn
    have e := (eq n).2
    rw [bp] at e
    apply (div_le_iff₀ (gap_pos (hne n).symm)).mpr
    have tri : gap (x n) (b (x n)) ≤ gap (b (x n)) p + gap (x n) p := by
      rw [gap_comm (b (x n)) p]
      exact abs_sub_le _ _ _
    nlinarith [gap_pos (hne n).symm]
  let c := 1 + B / 2
  have hc : 1 < c := by unfold c; linarith
  have grow : ∀ᶠ n in atTop,
      c * (gap (a (x n)) (b (a (x n))) / gap (a (x n)) p) ≤ r n := by
    have ht := (hu.mul (hw.const_add 1)).sub (hv.const_mul c)
    have ht' : 0 < A * (1 + B) - c * A := by unfold c; nlinarith
    filter_upwards [ht.eventually_const_lt ht'] with n hn
    have e := (ev n).2
    rw [rel, gap_double hb.1, (ew n).2] at e
    have d := (eu n).2
    rw [ap] at d
    have hpos : 0 < gap (a (x n)) p := d.symm ▸ mul_pos (eu n).1 (gap_pos (hne n).symm)
    rw [← mul_div_assoc, div_le_div_iff₀ hpos (gap_pos (hne n).symm), d]
    change 0 < u n * (1 + w n) - c * v n at hn
    apply le_of_mul_le_mul_left _ (ev n).1
    have h₁ := mul_nonneg hn.le (mul_nonneg (show 0 ≤ gap (a (x n)) (b (a (x n))) from
      abs_nonneg _) (gap_pos (hne n).symm).le)
    linear_combination h₁ + u n * gap (x n) p * e
  rcases step with step | step
  · apply no_decay hc hr hbound
    filter_upwards [(tendsto_add_atTop_nat 1).eventually grow] with n hn
    simpa only [step] using hn
  · obtain ⟨n, hn⟩ := grow.exists
    rw [step] at hn
    exact (lt_mul_of_one_lt_left (hr n) hc).not_ge hn

-- Take the rightmost fixed point of a moved by b. The preceding limit argument gives
-- both existence (using an inverse orbit) and attainment of the supremum.
private theorem marker {β : ℝ} (hβ : 0 < β) {a b : H}
    (ha : IsIntervalDiffOneAlpha β a) (hb : IsIntervalDiffOneAlpha β b)
    (rel : a * b = b * b * a) (hne : b ≠ 1) :
    ∃ p : I, b p ≠ p ∧ ∀ k : H, Monotone k → k * a = a * k → k * b = b * k → k p = p := by
  have eq (t : I) : a (b t) = b (b (a t)) := DFunLike.congr_fun rel t
  obtain ⟨z, hz⟩ : ∃ z, b z ≠ z := by
    by_contra! h
    exact hne (Homeomorph.ext h)
  let x (n : ℕ) := a.symm^[n] z
  have step (n : ℕ) : a (x (n + 1)) = x n := by
    simp [x, Function.iterate_succ_apply']
  have hm (n : ℕ) : b (x n) ≠ x n := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      intro h
      have e := eq (x (n + 1))
      rw [h, step] at e
      rcases lt_or_gt_of_ne ih with h' | h'
      · exact ((hb.1 h'.le).trans_lt h').ne e.symm
      · exact (h'.trans_le (hb.1 h'.le)).ne e
  have ma : Monotone a.symm := by
    intro u v h
    apply (ha.1.strictMono_of_injective a.injective).le_iff_le.mp
    simpa using h
  obtain ⟨p, hp⟩ : ∃ p, Tendsto x atTop (𝓝 p) := by
    rcases le_total z (a.symm z) with h | h
    · exact ⟨_, tendsto_atTop_iSup (ma.monotone_iterate_of_le_map h)⟩
    · exact ⟨_, tendsto_atTop_iInf (ma.antitone_iterate_of_map_le h)⟩
  have ap : a p = p := tendsto_nhds_unique
    (((a.continuous.tendsto p).comp (hp.comp (tendsto_add_atTop_nat 1))).congr'
      (Eventually.of_forall step)) hp
  let S : Set I := {t | a t = t ∧ b t ≠ t}
  have hs : S.Nonempty := ⟨p, ap, limit_moved hβ ha hb eq ap hp hm (.inl step)⟩
  obtain ⟨y, _, hy, hys⟩ := exists_seq_tendsto_sSup hs (OrderTop.bddAbove _)
  have ay : a (sSup S) = sSup S := tendsto_nhds_unique
    (((a.continuous.tendsto _).comp hy).congr' (Eventually.of_forall fun n ↦ (hys n).1)) hy
  have by' := limit_moved hβ ha hb eq ay hy (fun n ↦ (hys n).2) (.inr fun n ↦ (hys n).1)
  have aux (k : H) (ka : k * a = a * k) (kb : k * b = b * k) :
      k (sSup S) ≤ sSup S := by
    apply le_sSup (s := S)
    have ea : k (a (sSup S)) = a (k (sSup S)) := DFunLike.congr_fun ka _
    have eb : k (b (sSup S)) = b (k (sSup S)) := DFunLike.congr_fun kb _
    rw [ay] at ea
    exact ⟨ea.symm, eb ▸ k.injective.ne by'⟩
  refine ⟨sSup S, by', fun k mk ka kb ↦ le_antisymm (aux k ka kb) ?_⟩
  have h := mk (aux k⁻¹ (Commute.inv_left ka) (Commute.inv_left kb))
  change k (k.symm _) ≤ _ at h
  simpa using h

private theorem chain_order {g : ℕ → H} (hg : ∀ i, Monotone (g i))
    {m : ℕ → ℕ} {x : ℕ → I} (h₀ : x 0 ≠ x 1)
    (ha : ∀ i, g (i + 1) (x i) = x i) (hb : ∀ i, g i (x (i + 2)) = x (i + 2))
    (hy : ∀ i, (g i)^[m i] (x i) = x (i + 1)) : OrderedChain x := by
  have aux {f : I → I} (hf : StrictMono f) {u v z : I}
      (hu : f u = v) (hz : f z = z) : u < z ↔ v < z := by
    simpa only [hu, hz] using (hf.lt_iff_lt (a := u) (b := z)).symm
  have s (i : ℕ) := (hg i).strictMono_of_injective (g i).injective
  have step (i : ℕ) : x i < x (i + 1) ↔ x (i + 1) < x (i + 2) := by
    have e := (s (i + 1)).iterate (m (i + 1)) |>.lt_iff_lt
      (a := x i) (b := x (i + 1))
    rw [Function.iterate_fixed (ha i), hy] at e
    exact e.symm.trans (aux ((s i).iterate _) (hy i) (Function.iterate_fixed (hb i) _))
  have ne (i : ℕ) : x i ≠ x (i + 1) := by
    induction i with
    | zero => exact h₀
    | succ i ih =>
      intro h
      apply ih
      apply ((s i).iterate (m i)).injective
      rw [hy, h, Function.iterate_fixed (hb i)]
  rcases lt_or_gt_of_ne h₀ with h | h
  · left
    apply strictMono_nat_of_lt_succ
    intro i
    induction i with
    | zero => exact h
    | succ i ih => exact (step i).mp ih
  · right
    apply strictAnti_nat_of_succ_lt
    intro i
    induction i with
    | zero => exact h
    | succ i ih => exact lt_of_le_of_ne (not_lt.mp (mt (step i).mpr ih.not_gt)) (ne _).symm

-- The words w carry the distinguished point to successive positions. Commutation
-- with a and b encodes the fixed points needed on either side of each transport.
private structure Pattern (G : Type) [Group G] (β : ℝ) where
  a : G
  b : G
  g : ℕ → G
  w : ℕ → G
  m : ℕ → ℕ
  finite : (Set.range g).Finite
  fast : Fast β m
  nontriv : b ≠ 1
  scale : a * b = b * b * a
  start : w 0 = 1
  next : ∀ i, w (i + 1) = g i ^ m i * w i
  seed : ∀ t ∈ ({a, b} : Set G), Commute (w 1 * b * (w 1)⁻¹) t
  prev : ∀ i, ∀ t ∈ ({a, b} : Set G), Commute ((w i)⁻¹ * g (i + 1) * w i) t
  after : ∀ i, ∀ t ∈ ({a, b} : Set G), Commute ((w (i + 2))⁻¹ * g i * w (i + 2)) t

private theorem obstruction {G : Type} [Group G] {β : ℝ} (hβ : 0 < β) (P : Pattern G β)
    (φ : G →* H) (hi : Function.Injective φ) : ∃ t, ¬ IsIntervalDiffOneAlpha β (φ t) := by
  by_contra! h
  have rel := congrArg φ P.scale
  simp only [map_mul] at rel
  obtain ⟨p, hp, fix⟩ := marker hβ (h _) (h _) rel (by simpa using hi.ne P.nontriv)
  have central (k : G) (hk : ∀ t ∈ ({P.a, P.b} : Set G), Commute k t) : φ k p = p :=
    fix _ (h k).1 ((hk _ (by simp)).map φ) ((hk _ (by simp)).map φ)
  let x (i : ℕ) := φ (P.w i) p
  have h₀ : x 0 ≠ x 1 := by
    have h₁ := central _ P.seed
    simp only [map_mul, map_inv, Homeomorph.mul_apply] at h₁
    intro he
    simp only [x, P.start, map_one, Homeomorph.one_apply] at he
    have h₂ : (φ (P.w 1))⁻¹ p = p := by
      apply (φ (P.w 1)).injective
      exact ((φ (P.w 1)).apply_symm_apply p).trans he
    rw [h₂] at h₁
    exact hp ((φ (P.w 1)).injective (h₁.trans he))
  have aux (k w : G) (hk : ∀ t ∈ ({P.a, P.b} : Set G), Commute (w⁻¹ * k * w) t) :
      φ k (φ w p) = φ w p := by
    have e := congrArg (φ w) (central _ hk)
    simp only [map_mul, map_inv, Homeomorph.mul_apply] at e
    exact ((φ w).apply_symm_apply _).symm.trans e
  have ha (i : ℕ) : φ (P.g (i + 1)) (x i) = x i := aux _ _ (P.prev i)
  have hb (i : ℕ) : φ (P.g i) (x (i + 2)) = x (i + 2) := aux _ _ (P.after i)
  have hy (i : ℕ) : (φ (P.g i))^[P.m i] (x i) = x (i + 1) := by
    have e (f : H) (n : ℕ) (z : I) : f^[n] z = (f ^ n) z := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Homeomorph.mul_apply, Function.iterate_succ_apply', ih]
    simp only [x, P.next, map_mul, map_pow, Homeomorph.mul_apply, e]
  have hf : (Set.range fun i ↦ φ (P.g i)).Finite := by
    rw [← Function.comp_def, Set.range_comp]
    exact P.finite.image _
  exact no_chain hβ (chain_order (fun i ↦ (h (P.g i)).1) h₀ ha hb hy)
    P.fast (fun i ↦ h (P.g i)) hf ha hb hy

-- Work with extensions to the real line so that composition and inversion also
-- control the one-sided derivatives at the endpoints.
private def Regular (α : ℝ) (g : H) : Prop :=
  ∃ f : ℝ ≃o ℝ, (∀ x : I, (g x : ℝ) = f x) ∧ ContDiff ℝ 1 f ∧
    (∀ x : ℝ, 0 < deriv f x) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x y : I, |deriv f x - deriv f y| ≤ C * gap y x ^ α

private theorem Regular.diff {α : ℝ} {g : H} (h : Regular α g) :
    IsIntervalDiffOneAlpha α g := by
  obtain ⟨f, e, hd, hp, C, _, hc⟩ := h
  have he (x : ℝ) (hx : x ∈ I) : derivWithin f I x = deriv f x :=
    ((hd.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  refine ⟨?_, f, e, hd.contDiffOn, fun x hx ↦ (he x hx).symm ▸ hp x, C, ?_⟩
  · intro x y hxy
    change (g x : ℝ) ≤ g y
    rw [e, e]
    exact f.monotone hxy
  · intro x hx y hy
    change |derivWithin f I x - derivWithin f I y| ≤ _
    rw [he x hx, he y hy]
    exact hc ⟨x, hx⟩ ⟨y, hy⟩

private theorem Regular.one (α : ℝ) : Regular α 1 := by
  refine ⟨OrderIso.refl _, fun _ ↦ rfl, contDiff_id, ?_, 1, zero_lt_one, ?_⟩
  · change ∀ x : ℝ, 0 < deriv id x
    simp
  · intro x y
    change |deriv id (x : ℝ) - deriv id (y : ℝ)| ≤ _
    simp only [deriv_id, sub_self, abs_zero]
    unfold gap
    positivity

private theorem upper {g : H} {f : ℝ ≃o ℝ} (e : ∀ x : I, (g x : ℝ) = f x)
    (hd : ContDiff ℝ 1 f) (hp : ∀ x : ℝ, 0 < deriv f x) :
    ∃ M : ℝ, 0 < M ∧ (∀ x : I, deriv f x ≤ M) ∧
      ∀ x y : I, gap (g x) (g y) ≤ M * gap x y := by
  obtain ⟨p, _, h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (contDiff_one_iff_deriv.mp hd).2.continuousOn
  refine ⟨_, hp p, fun x ↦ h x.property, fun x y ↦ ?_⟩
  obtain ⟨z, _, he⟩ := secant hd.contDiffOn x y
  rw [((hd.differentiable one_ne_zero _).hasDerivAt.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc zero_lt_one z z.property)] at he
  rw [gap, e, e, he, abs_mul, abs_of_pos (hp _)]
  exact mul_le_mul_of_nonneg_right (h z.property) (abs_nonneg _)

private theorem Regular.mul {α : ℝ} (hα : 0 < α) {g k : H} (hg : Regular α g)
    (hk : Regular α k) : Regular α (g * k) := by
  obtain ⟨f, e, hd, hp, C, hc, h⟩ := hg
  obtain ⟨l, e', hd', hp', D, hd₀, h'⟩ := hk
  obtain ⟨M, hm, hM, _⟩ := upper e hd hp
  obtain ⟨N, hn, hN, hl⟩ := upper e' hd' hp'
  have eq (x : ℝ) : deriv (l.trans f) x = deriv f (l x) * deriv l x :=
    (((hd.differentiable one_ne_zero _).hasDerivAt).comp x
      (hd'.differentiable one_ne_zero _).hasDerivAt).deriv
  refine ⟨l.trans f, fun x ↦ ?_, hd.comp hd', fun x ↦ ?_, M * D + N * (C * N ^ α),
    by positivity, ?_⟩
  · rw [Homeomorph.mul_apply, e, e']; rfl
  · rw [eq]; exact mul_pos (hp _) (hp' _)
  intro x y
  rw [eq, eq, ← e', ← e']
  have h₁ := (h (k x) (k y)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (hl y x) hα.le) hc.le)
  rw [Real.mul_rpow hn.le (show 0 ≤ gap y x from abs_nonneg _)] at h₁
  rw [show deriv f (k x) * deriv l x - deriv f (k y) * deriv l y =
    deriv f (k x) * (deriv l x - deriv l y) +
      deriv l y * (deriv f (k x) - deriv f (k y)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (hp _), abs_of_pos (hp' _)]
  exact (add_le_add (mul_le_mul (hM _) (h' x y) (abs_nonneg _) hm.le)
    (mul_le_mul (hN y) h₁ (abs_nonneg _) hn.le)).trans (by ring_nf; exact le_rfl)

private theorem Regular.inv {α : ℝ} (hα : 0 < α) {g : H} (hg : Regular α g) :
    Regular α g⁻¹ := by
  obtain ⟨f, e, hd, hp, C, hc, h⟩ := hg
  have E (x : I) : (g⁻¹ x : ℝ) = f.symm x := by
    apply f.injective
    rw [← e, f.apply_symm_apply]
    exact congrArg Subtype.val (g.apply_symm_apply x)
  have hs (x : ℝ) : HasDerivAt f.symm (deriv f (f.symm x))⁻¹ x :=
    HasDerivAt.of_local_left_inverse (f.symm.continuous.continuousAt)
      (hd.differentiable one_ne_zero _).hasDerivAt (hp _).ne'
      (Eventually.of_forall f.apply_symm_apply)
  have hd' : ContDiff ℝ 1 f.symm := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hs x).differentiableAt, ?_⟩
    rw [show deriv f.symm = fun x ↦ (deriv f (f.symm x))⁻¹ from funext fun x ↦ (hs x).deriv]
    exact ((contDiff_one_iff_deriv.mp hd).2.comp f.symm.continuous).inv₀ (fun _ ↦ (hp _).ne')
  have hp' (x : ℝ) : 0 < deriv f.symm x := (hs x).deriv.symm ▸ inv_pos.mpr (hp _)
  obtain ⟨M, hm, hM, hl⟩ := upper E hd' hp'
  refine ⟨_, E, hd', hp', C * M ^ α * M * M, by positivity, fun x y ↦ ?_⟩
  have h₁ := (h (g⁻¹ x) (g⁻¹ y)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (hl y x) hα.le) hc.le)
  rw [Real.mul_rpow hm.le (show 0 ≤ gap y x from abs_nonneg _), E, E] at h₁
  have eq : deriv f.symm x - deriv f.symm y =
      (deriv f (f.symm y) - deriv f (f.symm x)) * deriv f.symm x * deriv f.symm y := by
    rw [(hs x).deriv, (hs y).deriv]
    have h₁ := (hp (f.symm x)).ne'
    have h₂ := (hp (f.symm y)).ne'
    field_simp
  rw [eq, abs_mul, abs_mul, abs_of_pos (hp' _), abs_of_pos (hp' _), abs_sub_comm]
  exact (mul_le_mul (mul_le_mul h₁ (hM x) (hp' _).le (by unfold gap; positivity))
    (hM y) (hp' _).le (by unfold gap; positivity)).trans (by ring_nf; exact le_rfl)

private theorem from_pattern {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (P : Pattern H β)
    (ha : Regular α P.a) (hb : Regular α P.b) (hg : ∀ i, Regular α (P.g i)) :
    ∃ G : Subgroup H, G.FG ∧ (∀ g ∈ G, IsIntervalDiffOneAlpha α g) ∧
      ∀ φ : G →* H, Function.Injective φ → ∃ g, ¬ IsIntervalDiffOneAlpha β (φ g) := by
  let S := insert P.a (insert P.b (Set.range P.g))
  have hs : S.Finite := (P.finite.insert _).insert _
  let G := Subgroup.closure S
  have ha' : P.a ∈ G := Subgroup.subset_closure (by simp [S])
  have hb' : P.b ∈ G := Subgroup.subset_closure (by simp [S])
  have hg' (i : ℕ) : P.g i ∈ G := Subgroup.subset_closure (by simp [S])
  have hw' (i : ℕ) : P.w i ∈ G := by
    induction i with
    | zero => rw [P.start]; exact G.one_mem
    | succ i ih => rw [P.next]; exact G.mul_mem (G.pow_mem (hg' i) _) ih
  refine ⟨G, ?_, ?_, ?_⟩
  · exact (Subgroup.fg_iff G).mpr ⟨S, rfl, hs⟩
  · intro x hx
    apply Regular.diff
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | ⟨i, rfl⟩
      · exact ha
      · exact hb
      · exact hg i
    | one => exact Regular.one _
    | mul _ _ _ _ h k => exact h.mul hα k
    | inv _ _ h => exact h.inv hα
  let g (i : ℕ) : G := ⟨_, hg' i⟩
  have hf : (Set.range g).Finite :=
    (P.finite.preimage (f := G.subtype) G.subtype_injective.injOn).subset
      (by rintro _ ⟨i, rfl⟩; exact Set.mem_range_self i)
  apply obstruction hβ
  exact {
    a := ⟨_, ha'⟩
    b := ⟨_, hb'⟩
    g := g
    w := fun i ↦ ⟨_, hw' i⟩
    m := P.m
    finite := hf
    fast := P.fast
    nontriv := fun h ↦ P.nontriv (congrArg Subtype.val h)
    scale := Subtype.ext P.scale
    start := Subtype.ext P.start
    next := fun i ↦ Subtype.ext (P.next i)
    seed := by
      rintro t (rfl | h)
      · exact Subtype.ext (P.seed _ (by simp))
      · subst_vars
        exact Subtype.ext (P.seed _ (by simp))
    prev := by
      intro i t ht
      exact Subtype.ext (P.prev i t (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl <;> simp))
    after := by
      intro i t ht
      exact Subtype.ext (P.after i t (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl <;> simp)) }

private def Good (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  (∀ x ∈ S, DifferentiableAt ℝ f x ∧ 0 < deriv f x) ∧
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ S, ∀ y ∈ S, |deriv f x - deriv f y| ≤ K * |x - y|

private noncomputable def splice (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  if x ≤ c then f x else g x

private theorem glue {U : Set ℝ} {c : ℝ} {f g : ℝ → ℝ} {S T : Set ℝ}
    (hf : Good f S) (hg : Good g T) (hc : c ∈ S) (hd : c ∈ T)
    (l : ∀ x ∈ U, x ≤ c → x ∈ S) (r : ∀ x : ℝ, c ≤ x → x ∈ T)
    (e : f c = g c) (d : deriv f c = deriv g c) :
    Good (splice c f g) U := by
  have left (x : ℝ) (hx : x ∈ S) (h : x ≤ c) :
      HasDerivAt (splice c f g) (deriv f x) x := by
    rcases h.eq_or_lt with rfl | h
    · have h₁ : HasDerivWithinAt (splice x f g) (deriv f x) (Set.Iic x) x :=
        (hf.1 x hx).1.hasDerivAt.hasDerivWithinAt.congr
          (fun y hy ↦ ite_eq_left hy) (ite_eq_left le_rfl)
      have h₂ : HasDerivWithinAt (splice x f g) (deriv g x) (Set.Ici x) x := by
        apply (hg.1 x hd).1.hasDerivAt.hasDerivWithinAt.congr
        · intro y hy
          rcases (show x ≤ y from hy).eq_or_lt with rfl | hy
          · exact (ite_eq_left le_rfl).trans e
          exact ite_eq_right hy.not_ge
        exact (ite_eq_left le_rfl).trans e
      rw [← d] at h₂
      simpa [Set.Iic_union_Ici] using h₁.union h₂
    exact (hf.1 x hx).1.hasDerivAt.congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun _ h' ↦ ite_eq_left h'.le)
  have right (x : ℝ) (h : c ≤ x) : HasDerivAt (splice c f g) (deriv g x) x := by
    rcases h.eq_or_lt with rfl | h
    · rw [← d]; exact left _ hc le_rfl
    exact (hg.1 x (r _ h.le)).1.hasDerivAt.congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun _ h' ↦ ite_eq_right h'.not_ge)
  obtain ⟨K, hk, k⟩ := hf.2
  obtain ⟨L, hl, m⟩ := hg.2
  refine ⟨fun x hx ↦ ?_, K + L, by positivity, ?_⟩
  · rcases le_total x c with h | h
    · have u := left x (l _ hx h) h
      exact ⟨u.differentiableAt, u.deriv.symm ▸ (hf.1 _ (l _ hx h)).2⟩
    have u := right x h
    exact ⟨u.differentiableAt, u.deriv.symm ▸ (hg.1 _ (r _ h)).2⟩
  have aux (x y : ℝ) (hx : x ∈ U) (hy' : y ∈ U) (h : x ≤ y) :
      |deriv (splice c f g) x - deriv (splice c f g) y| ≤ (K + L) * |x - y| := by
    by_cases hy : y ≤ c
    · rw [(left _ (l _ hx (h.trans hy)) (h.trans hy)).deriv,
        (left _ (l _ hy' hy) hy).deriv]
      exact (k _ (l _ hx (h.trans hy)) _ (l _ hy' hy)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    have cy := le_of_not_ge hy
    rw [(right y cy).deriv]
    rcases le_total c x with v | v
    · rw [(right x v).deriv]
      exact (m _ (r _ v) _ (r _ cy)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    rw [(left _ (l _ hx v) v).deriv]
    apply (abs_sub_le _ (deriv f c) _).trans
    apply (add_le_add (k _ (l _ hx v) _ hc) (d.symm ▸ m _ hd _ (r _ cy))).trans
    rw [abs_of_nonpos (sub_nonpos.mpr v), abs_of_nonpos (sub_nonpos.mpr cy),
      abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith
  intro x hx y hy
  rcases le_total x y with h | h
  · exact aux x y hx hy h
  rw [abs_sub_comm, abs_sub_comm x]
  exact aux y x hy hx h

private theorem piece {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 f x)
    (hp : ∀ x ∈ Set.Icc a b, 0 < deriv f x) : Good f (Set.Icc a b) := by
  have hd : ContDiffOn ℝ 1 (deriv f) (Set.Icc a b) :=
    fun x hx ↦ ((h x hx).derivWithin (m := 1) (by norm_num)).contDiffWithinAt
  obtain ⟨K, hk⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨fun x hx ↦ ⟨(h x hx).differentiableAt (by norm_num), hp x hx⟩,
    K, K.coe_nonneg, fun x hx y hy ↦ ?_⟩
  simpa only [Real.dist_eq] using hk.dist_le_mul x hx y hy

private theorem good_id (S : Set ℝ) : Good id S := by
  refine ⟨fun x _ ↦ ⟨differentiableAt_id, by simp⟩, 0, le_rfl, ?_⟩
  simp

-- In the coordinate t ↦ t / (1 + |t|), doubling and translation become fractional
-- linear on finitely many pieces. Two cubic pieces extend doubling to the identity.
private noncomputable def scaleMap :=
  splice (-2) id (splice (-1) (fun x ↦ x - (x + 1) * (2 + x) ^ 2 / 2)
    (splice 0 (fun x ↦ 2 * x / (1 - x))
      (splice 1 (fun x ↦ 2 * x / (1 + x))
        (splice 2 (fun x ↦ x - (x - 1) * (2 - x) ^ 2 / 2) id))))

private noncomputable def shiftMap :=
  splice (-1) id (splice (-1 / 2) (fun x ↦ (1 + 2 * x) / (0 - x))
    (splice 0 (fun x ↦ (1 + 2 * x) / (2 + 3 * x)) (splice 1 (fun x ↦ 1 / (2 - x)) id)))

private theorem deriv_splice {c x : ℝ} {f g : ℝ → ℝ} (h : x < c) :
    deriv (splice c f g) x = deriv f x :=
  Filter.EventuallyEq.deriv_eq
    ((eventually_lt_nhds h).mono fun _ hy ↦ ite_eq_left hy.le)

local macro "calcJet" : tactic => `(tactic|
  (simp (disch := first | fun_prop | linarith | norm_num) only
    [deriv_splice, deriv_fun_div, deriv_fun_mul, deriv_fun_pow, deriv_fun_add,
      deriv_fun_sub, deriv_id', deriv_id'', deriv_const']
   <;> norm_num))

local macro "matchJets" : tactic => `(tactic|
  (all_goals first | solve | norm_num [splice, Set.subset_def]
                   | solve | calcJet
                   | (simp only [Set.mem_Icc, Set.mem_Ici, Set.mem_univ]
                      intros
                      constructor <;> linarith)))

private theorem scale_good : Good scaleMap Set.univ := by
  unfold scaleMap
  refine glue (good_id Set.univ) (T := Set.Ici (-2)) ?hg ?_ ?_ ?_ ?_ ?_ ?_
  case hg =>
    refine glue (piece (a := -2) (b := -1) ?_ ?_) (T := Set.Ici (-1)) ?hg ?_ ?_ ?_ ?_ ?_ ?_
    case hg =>
      refine glue (piece (a := -1) (b := 0) ?_ ?_) (T := Set.Ici 0) ?hg ?_ ?_ ?_ ?_ ?_ ?_
      case hg =>
        refine glue (piece (a := 0) (b := 1) ?_ ?_) (T := Set.Ici 1) ?hg ?_ ?_ ?_ ?_ ?_ ?_
        case hg =>
          refine glue (piece (a := 1) (b := 2) ?_ ?_) (good_id Set.univ) ?_ ?_ ?_ ?_ ?_ ?_
          · intros; fun_prop
          · rintro x ⟨h, k⟩
            calcJet
            nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
          matchJets
        · rintro x ⟨h, k⟩; fun_prop (disch := linarith)
        · rintro x ⟨h, k⟩
          calcJet
          positivity
        matchJets
      · rintro x ⟨h, k⟩; fun_prop (disch := linarith)
      · rintro x ⟨h, k⟩
        calcJet
        apply div_pos <;> nlinarith
      matchJets
    · intros; fun_prop
    · rintro x ⟨h, k⟩
      calcJet
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
    matchJets
  matchJets

private theorem shift_good : Good shiftMap Set.univ := by
  unfold shiftMap
  refine glue (good_id Set.univ) (T := Set.Ici (-1)) ?hg ?_ ?_ ?_ ?_ ?_ ?_
  case hg =>
    refine glue (piece (a := -1) (b := -1 / 2) ?_ ?_) (T := Set.Ici (-1 / 2))
      ?hg ?_ ?_ ?_ ?_ ?_ ?_
    case hg =>
      refine glue (piece (a := -1 / 2) (b := 0) ?_ ?_) (T := Set.Ici 0) ?hg ?_ ?_ ?_ ?_ ?_ ?_
      case hg =>
        refine glue (piece (a := 0) (b := 1) ?_ ?_) (good_id Set.univ) ?_ ?_ ?_ ?_ ?_ ?_
        · rintro x ⟨h, k⟩; fun_prop (disch := linarith)
        · rintro x ⟨h, k⟩
          calcJet
          exact sq_pos_of_pos (by linarith)
        matchJets
      · rintro x ⟨h, k⟩; fun_prop (disch := linarith)
      · rintro x ⟨h, k⟩
        calcJet
        apply div_pos <;> nlinarith [sq_pos_of_pos (show 0 < 2 + 3 * x by linarith)]
      matchJets
    · rintro x ⟨h, k⟩; fun_prop (disch := linarith)
    · rintro x ⟨h, k⟩
      calcJet
      exact sq_pos_of_neg (by linarith)
    matchJets
  matchJets

private noncomputable def chart (t : ℝ) := if t ≤ 0 then t / (1 - t) else t / (1 + t)

private theorem chart_bounds (t : ℝ) : -1 < chart t ∧ chart t < 1 := by
  unfold chart
  split
  · have h : 0 < 1 - t := by linarith
    rw [lt_div_iff₀ h, div_lt_iff₀ h]
    constructor <;> linarith
  · have h : 0 < 1 + t := by linarith
    rw [lt_div_iff₀ h, div_lt_iff₀ h]
    constructor <;> linarith

private theorem chart_scale (t : ℝ) : scaleMap (chart t) = chart (2 * t) := by
  obtain ⟨l, r⟩ := chart_bounds t
  simp only [scaleMap, splice, ite_eq_right (by linarith : ¬ chart t ≤ -2),
    ite_eq_right l.not_ge, ite_eq_left r.le]
  by_cases h : t ≤ 0
  · have e : chart t = t / (1 - t) := ite_eq_left h
    have hp : chart t ≤ 0 := by rw [e]; exact div_nonpos_of_nonpos_of_nonneg h (by linarith)
    rw [ite_eq_left hp, e, chart, ite_eq_left (by linarith)]
    have d : 0 < 1 - t := by linarith
    have d' : 0 < 1 - 2 * t := by linarith
    rw [e] at hp
    have v : 0 < 1 - t / (1 - t) := by linarith
    rw [div_eq_div_iff v.ne' d'.ne']
    field_simp
    ring
  have h' := lt_of_not_ge h
  have e : chart t = t / (1 + t) := ite_eq_right h
  have hp : 0 < chart t := by rw [e]; positivity
  rw [ite_eq_right hp.not_ge, e, chart, ite_eq_right (by linarith)]
  field_simp
  ring

private theorem chart_shift (t : ℝ) : shiftMap (chart t) = chart (t + 1) := by
  obtain ⟨l, r⟩ := chart_bounds t
  simp only [shiftMap, splice, ite_eq_right l.not_ge, ite_eq_left r.le]
  by_cases h : t ≤ 0
  · have e : chart t = t / (1 - t) := ite_eq_left h
    have d : 0 < 1 - t := by linarith
    have hp : chart t ≤ 0 := by rw [e]; exact div_nonpos_of_nonpos_of_nonneg h d.le
    rw [ite_eq_left hp]
    by_cases k : t + 1 ≤ 0
    · have u : chart t ≤ -1 / 2 := by rw [e, div_le_iff₀ d]; linarith
      rw [ite_eq_left u, e, chart, ite_eq_left k]
      have v : 0 < 1 - (t + 1) := by linarith
      rw [e] at u
      have w : 0 < 0 - t / (1 - t) := by linarith
      rw [div_eq_div_iff w.ne' v.ne']
      field_simp
      ring
    have u : -1 / 2 < chart t := by rw [e, lt_div_iff₀ d]; linarith
    rw [ite_eq_right u.not_ge, e, chart, ite_eq_right k]
    rw [e] at u
    have v : 0 < 1 + (t + 1) := by linarith
    have w : 0 < 2 + 3 * (t / (1 - t)) := by linarith
    rw [div_eq_div_iff w.ne' v.ne']
    field_simp
    ring
  have h' := lt_of_not_ge h
  have e : chart t = t / (1 + t) := ite_eq_right h
  have hp : 0 < chart t := by rw [e]; positivity
  rw [ite_eq_right (by linarith), ite_eq_right hp.not_ge, e, chart, ite_eq_right (by linarith)]
  rw [e] at r
  have w : 0 < 2 - t / (1 + t) := by linarith
  rw [div_eq_div_iff w.ne' (by positivity)]
  field_simp
  ring

private theorem shift_out (x : ℝ) (h : x ≤ -1 ∨ 1 ≤ x) : shiftMap x = x := by
  rcases h with h | h
  · exact ite_eq_left h
  rcases h.eq_or_lt with rfl | h
  · norm_num [shiftMap, splice]
  simp [shiftMap, splice, show ¬ x ≤ -1 by linarith, show ¬ x ≤ -1 / 2 by linarith,
    show ¬ x ≤ 0 by linarith, h.not_ge]

private theorem scale_shift (x : ℝ) :
    scaleMap (shiftMap x) = shiftMap (shiftMap (scaleMap x)) := by
  by_cases h : x ≤ -1 ∨ 1 ≤ x
  · have hm := (strictMono_of_deriv_pos fun t ↦ (scale_good.1 t trivial).2).monotone
    have k : scaleMap x ≤ -1 ∨ 1 ≤ scaleMap x := h.imp
      (fun u ↦ (hm u).trans (by norm_num [scaleMap, splice]))
      (fun u ↦ le_trans (by norm_num [scaleMap, splice]) (hm u))
    rw [shift_out x h, shift_out _ k, shift_out _ k]
  push Not at h
  obtain ⟨t, rfl⟩ : ∃ t, chart t = x := by
    by_cases k : x ≤ 0
    · have v : 0 < 1 + x := by linarith
      refine ⟨x / (1 + x), ?_⟩
      have u := div_nonpos_of_nonpos_of_nonneg k v.le
      rw [chart, ite_eq_left u]
      have w : 0 < 1 - x / (1 + x) := by linarith
      field_simp
      ring
    have v : 0 < 1 - x := by linarith
    refine ⟨x / (1 - x), ?_⟩
    have u := div_pos (lt_of_not_ge k) v
    rw [chart, ite_eq_right u.not_ge]
    field_simp
    ring
  rw [chart_shift, chart_scale, chart_scale, chart_shift, chart_shift]
  congr 1
  ring

private theorem to_interval {α : ℝ} (ha : 0 < α) {f : ℝ → ℝ}
    (out : ∀ x, x ≤ 0 ∨ 1 ≤ x → f x = x)
    (hd : ∀ x, DifferentiableAt ℝ f x ∧ 0 < deriv f x)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x y, |deriv f x - deriv f y| ≤ C * |x - y| ^ α) :
    ∃ g : H, Regular α g ∧ ∀ x : I, (g x : ℝ) = f x := by
  have hm := strictMono_of_deriv_pos fun x ↦ (hd x).2
  have sur : Function.Surjective f := (continuous_iff_continuousAt.mpr
    fun x ↦ (hd x).1.continuousAt).surjective
      (tendsto_id.congr' ((eventually_ge_atTop 1).mono fun x hx ↦ (out x (.inr hx)).symm))
      (tendsto_id.congr' ((eventually_le_atBot 0).mono fun x hx ↦ (out x (.inl hx)).symm))
  let e := hm.orderIsoOfSurjective f sur
  have eq : Set.Icc (e 0) (e 1) = I := by
    change Set.Icc (f 0) (f 1) = I
    rw [out 0 (.inl le_rfl), out 1 (.inr le_rfl)]
  let g := ((e.Icc 0 1).trans (Set.orderIsoOfEq _ _ eq)).toHomeomorph
  refine ⟨g, ⟨e, fun _ ↦ rfl, ?_, fun x ↦ (hd x).2, C + 1, by positivity, ?_⟩, fun _ ↦ rfl⟩
  · change ContDiff ℝ 1 f
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hd x).1, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have ht := (((show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).sub_const x).abs.rpow_const
      (p := α) (.inr ha.le)).const_mul C
    simp only [sub_self, abs_zero, Real.zero_rpow ha.ne', mul_zero] at ht
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun y ↦ by rw [Real.dist_eq]; exact h y x) ht
  intro x y
  exact (h x y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private theorem small_power {α x : ℝ} (ha : α < 1) (hx : 0 ≤ x) (h : x ≤ 1) :
    x ≤ x ^ α := by
  rcases hx.eq_or_lt with rfl | hp
  · exact Real.rpow_nonneg le_rfl _
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp h ha.le

private theorem insert_map {α c r : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hr : 0 < r) (hl : 2 * r ≤ c) (hu : c + 2 * r ≤ 1)
    {f : ℝ → ℝ} (hf : Good f Set.univ) (ho : ∀ x, 2 ≤ |x| → f x = x) :
    ∃ g : H, Regular α g ∧ (∀ x : I, (g x : ℝ) = c + r * f (((x : ℝ) - c) / r)) ∧
      ∀ x : I, 2 * r ≤ |(x : ℝ) - c| → g x = x := by
  let F (x : ℝ) := c + r * f ((x - c) / r)
  have out (x : ℝ) (h : 2 * r ≤ |x - c|) : F x = x := by
    unfold F
    rw [ho _ (by rw [abs_div, abs_of_pos hr]; exact (le_div_iff₀ hr).mpr h)]
    field_simp
    ring
  have d (x : ℝ) : HasDerivAt F (deriv f ((x - c) / r)) x := by
    have h := (((hf.1 ((x - c) / r) trivial).1.hasDerivAt.comp x
      (((hasDerivAt_id' x).sub_const c).div_const r)).const_mul r).const_add c
    convert h using 1
    · rfl
    field_simp
  obtain ⟨K, hk, hK⟩ := hf.2
  have lip (x y : ℝ) : |deriv F x - deriv F y| ≤ K / r * |x - y| := by
    rw [(d x).deriv, (d y).deriv]
    apply (hK _ trivial _ trivial).trans
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hr]
    exact le_of_eq (by ring)
  have endpoint (x : ℝ) (h : x < 0 ∨ 1 < x) : deriv F x = 1 := by
    suffices F =ᶠ[𝓝 x] id by rw [this.deriv_eq, deriv_id]
    rcases h with h | h
    · filter_upwards [eventually_lt_nhds h] with y hy using
        out y (by linarith [neg_le_abs (y - c)])
    filter_upwards [eventually_gt_nhds h] with y hy using
      out y (by linarith [le_abs_self (y - c)])
  have bounded (x : ℝ) : |deriv F x - 1| ≤ K / r * 2 := by
    by_cases hx : x < 0 ∨ 1 < x
    · rw [endpoint x hx, sub_self, abs_zero]; positivity
    push Not at hx
    rw [← endpoint (-1) (.inl (by norm_num))]
    exact (lip x _).trans (mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith)
      (by positivity))
  obtain ⟨g, hg, eg⟩ := to_interval ha (f := F) (C := K / r * 4)
    (fun x h ↦ out x (by rcases h with h | h <;>
      linarith [le_abs_self (x - c), neg_le_abs (x - c)]))
    (fun x ↦ ⟨(d x).differentiableAt, by rw [(d x).deriv]; exact (hf.1 _ trivial).2⟩)
    (by positivity) (by
      intro x y
      rcases le_total |x - y| 1 with h | h
      · exact (lip x y).trans (mul_le_mul (by linarith [div_nonneg hk hr.le])
          (small_power ha' (abs_nonneg _) h) (abs_nonneg _) (by positivity))
      have p := Real.one_le_rpow h ha.le
      have q := bounded y
      rw [abs_sub_comm] at q
      nlinarith [bounded x, abs_sub_le (deriv F x) 1 (deriv F y), div_nonneg hk hr.le])
  exact ⟨g, hg, eg, fun x h ↦ Subtype.ext ((eg x).trans (out _ h))⟩

private theorem seed_pair {α c s : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hs : 0 < s) (hl : s ≤ c) (hu : c + s ≤ 1) :
    ∃ a b : H, Regular α a ∧ Regular α b ∧ b ≠ 1 ∧ a * b = b * b * a ∧
      ∀ x : I, s ≤ |(x : ℝ) - c| → a x = x ∧ b x = x := by
  have hr : 0 < s / 2 := by positivity
  obtain ⟨a, ha₀, ea, oa⟩ := insert_map (c := c) ha ha' hr (by linarith) (by linarith)
    scale_good (by
      intro x hx
      rcases le_abs.mp hx with h | h
      · rcases h.eq_or_lt with rfl | h
        · norm_num [scaleMap, splice]
        simp [scaleMap, splice, h.not_ge, show ¬ x ≤ 1 by linarith, show ¬ x ≤ 0 by linarith,
          show ¬ x ≤ -1 by linarith, show ¬ x ≤ -2 by linarith]
      exact ite_eq_left (by linarith : x ≤ -2))
  obtain ⟨b, hb, eb, ob⟩ := insert_map (c := c) ha ha' hr
    (by linarith) (by linarith) shift_good (fun x h ↦
      shift_out x (by rcases le_abs.mp h with h | h <;> [right; left] <;> linarith))
  refine ⟨a, b, ha₀, hb, ?_, ?_, fun x hx ↦ ⟨oa x (by linarith), ob x (by linarith)⟩⟩
  · intro h
    have e := eb ⟨c, by constructor <;> linarith⟩
    rw [h] at e
    norm_num [shiftMap, splice] at e
    linarith
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  have eq (z : ℝ) : (c + s / 2 * z - c) / (s / 2) = z := by field_simp; ring
  simp only [Homeomorph.mul_apply, ea, eb, eq, scale_shift]

private theorem profile {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    ∃ (f : ℝ → ℝ) (K : ℝ), 1 ≤ K ∧ Differentiable ℝ f ∧
      (∀ x, |deriv f x| ≤ K) ∧
      (∀ x y, |deriv f x - deriv f y| ≤ K * |x - y| ^ α) ∧
      (∀ x, |x - 1 / 2| ≤ 11 / 20 → f x = 8 / 7 - x) ∧
      ∀ x, 3 / 5 < |x - 1 / 2| → f x = 0 ∧ deriv f x = 0 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨11 / 20, 3 / 5, by norm_num, by norm_num⟩
  let f (x : ℝ) := b x * (8 / 7 - x)
  have hd : ContDiff ℝ (1 + 1) f := (b.contDiff (n := 2)).mul (by fun_prop)
  have hc : HasCompactSupport f := b.hasCompactSupport.mul_right (f' := fun x ↦ 8 / 7 - x)
  obtain ⟨B, hB⟩ := hc.deriv.exists_bound_of_continuous (hd.continuous_deriv (by norm_num))
  obtain ⟨D, hD⟩ := hc.deriv.deriv.exists_bound_of_continuous
    (hd.deriv'.continuous_deriv le_rfl)
  simp only [Real.norm_eq_abs] at hB hD
  let K := 1 + 2 * |B| + |D|
  have hk : 1 ≤ K := by unfold K; linarith [abs_nonneg B, abs_nonneg D]
  have kp : 0 ≤ K := by linarith
  refine ⟨f, K, hk, hd.differentiable (by norm_num), fun x ↦ ?_, ?_, ?_, ?_⟩
  · unfold K
    linarith [hB x, le_abs_self B, abs_nonneg D, abs_nonneg B]
  · have aux (x y : ℝ) (h : x < y) :
        |deriv f x - deriv f y| ≤ K * |x - y| ^ α := by
      rcases le_total |x - y| 1 with h' | h'
      · obtain ⟨z, _, he⟩ := exists_deriv_eq_slope (deriv f) h hd.deriv'.continuous.continuousOn
          (hd.deriv'.differentiable one_ne_zero).differentiableOn
        rw [abs_sub_comm, ← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he,
          abs_mul, abs_sub_comm y]
        exact mul_le_mul (by unfold K; linarith [hD z, le_abs_self D, abs_nonneg B])
          (small_power ha' (abs_nonneg _) h') (abs_nonneg _) kp
      apply (abs_sub _ _).trans
      apply le_trans _ (le_mul_of_one_le_right kp (Real.one_le_rpow h' ha.le))
      unfold K
      linarith [hB x, hB y, le_abs_self B, abs_nonneg D]
    intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · exact aux _ _ h
    · simp [Real.zero_rpow ha.ne']
    rw [abs_sub_comm, abs_sub_comm x]
    exact aux _ _ h
  · intro x hx
    have e := b.one_of_mem_closedBall (x := x) (by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact hx)
    simp [f, e]
  intro x hx
  have he : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt
      (x := x)).eventually (Ioi_mem_nhds hx)] with y hy
    have e := b.zero_of_le_dist (x := y) (by rw [Real.dist_eq]; exact le_of_lt hy)
    simp [f, e]
  exact ⟨he.eq_of_nhds, by rw [he.deriv_eq, deriv_const]⟩

-- At points outside all open supports, the secant to a nearby point uses just one
-- piece. Its derivative vanishes at the base point, so the common Hölder estimate
-- controls the secant even at an accumulation point of the supports.
private theorem paste {ι : Type} {α : ℝ} (ha : 0 < α) {U : ι → Set ℝ}
    (disj : ∀ i j x, x ∈ U i → x ∈ U j → i = j)
    (inside : ∀ i x, x ∈ U i → 0 < x ∧ x < 1)
    (op : ∀ i, IsOpen (U i)) {f : ι → ℝ → ℝ}
    (diff : ∀ i, Differentiable ℝ (f i))
    (pos : ∀ i x, 0 < 1 + deriv (f i) x)
    (zero : ∀ i x, x ∉ U i → f i x = 0 ∧ deriv (f i) x = 0)
    (hold : ∀ i x y, |deriv (f i) x - deriv (f i) y| ≤ |x - y| ^ α) :
    ∃ g : H, Regular α g ∧ (∀ i (x : I), (x : ℝ) ∈ U i → (g x : ℝ) = x + f i x) ∧
      ∀ x : I, (∀ i, (x : ℝ) ∉ U i) → g x = x := by
  classical
  let F (x : ℝ) := if h : ∃ i, x ∈ U i then f h.choose x else 0
  have eq (i : ι) (x : ℝ) (hx : x ∈ U i) : F x = f i x := by
    have h : ∃ i, x ∈ U i := ⟨i, hx⟩
    simp only [F, dite_eq_left h, disj _ i x h.choose_spec hx]
  have out (x : ℝ) (hx : ∀ i, x ∉ U i) : F x = 0 := dite_eq_right (not_exists.mpr hx)
  have din (i : ι) (x : ℝ) (hx : x ∈ U i) : HasDerivAt F (deriv (f i) x) x :=
    (diff i x).hasDerivAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((op i).mem_nhds hx) (eq i))
  have dout (x : ℝ) (hx : ∀ i, x ∉ U i) : HasDerivAt F 0 x := by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun y : ℝ ↦ |y - x| ^ α) (𝓝[≠] x) (𝓝 0) := by
      simpa only [sub_self, abs_zero, Real.zero_rpow ha.ne'] using
        ((show Tendsto (fun y : ℝ ↦ y) (𝓝[≠] x) (𝓝 x) from nhdsWithin_le_nhds).sub_const
          x).abs.rpow_const
          (p := α) (.inr ha.le)
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ ht
    intro y
    rw [Real.dist_eq, sub_zero, slope_def_field, out x hx]
    by_cases hy : ∃ i, y ∈ U i
    · obtain ⟨i, hi⟩ := hy
      rw [eq _ _ hi, ← (zero i x (hx i)).1]
      have aux (a b : ℝ) (h : a < b) :
          ∃ z ∈ Set.Ioo a b, deriv (f i) z = (f i b - f i a) / (b - a) :=
        exists_deriv_eq_slope _ h (diff i).continuous.continuousOn (diff i).differentiableOn
      have bound (z : ℝ) (hz : |z - x| ≤ |y - x|) : |deriv (f i) z| ≤ |y - x| ^ α := by
        have k := hold i z x
        rw [(zero i x (hx i)).2, sub_zero] at k
        exact k.trans (Real.rpow_le_rpow (abs_nonneg _) hz ha.le)
      rcases lt_trichotomy x y with h | rfl | h
      · obtain ⟨z, hz, e⟩ := aux x y h
        rw [← e]
        exact bound z (by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, le_abs_self (y - x)])
      · exact (hx i hi).elim
      obtain ⟨z, hz, e⟩ := aux y x h
      rw [← neg_sub (f i x), ← neg_sub x, neg_div_neg_eq, ← e, neg_sub]
      exact bound z (by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, neg_le_abs (y - x)])
    rw [out y (not_exists.mp hy), sub_zero, zero_div, abs_zero]
    positivity
  have D (x : ℝ) : DifferentiableAt ℝ F x ∧ 0 < 1 + deriv F x := by
    by_cases h : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := h
      exact ⟨(din _ _ hi).differentiableAt, by rw [(din _ _ hi).deriv]; exact pos _ _⟩
    have e := dout x (not_exists.mp h)
    exact ⟨e.differentiableAt, by rw [e.deriv]; norm_num⟩
  have e (x : ℝ) : HasDerivAt (fun y ↦ y + F y) (1 + deriv F x) x :=
    (hasDerivAt_id' x).add (D x).1.hasDerivAt
  have aux (x y : ℝ) (h : ∀ i, x ∈ U i → y ∉ U i) :
      |deriv F x| ≤ |x - y| ^ α := by
    by_cases hx : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hx
      rw [(din _ _ hi).deriv]
      simpa only [(zero i y (h i hi)).2, sub_zero] using hold i x y
    rw [(dout _ (not_exists.mp hx)).deriv, abs_zero]
    positivity
  obtain ⟨g, hg, eg⟩ := to_interval ha (f := fun x ↦ x + F x) (C := 2)
    (fun x h ↦ by
      rw [out x (fun i hi ↦ by
        obtain ⟨l, r⟩ := inside i x hi
        rcases h with h | h <;> linarith), add_zero])
    (fun x ↦ ⟨(e x).differentiableAt, by rw [(e x).deriv]; exact (D x).2⟩) (by norm_num)
    (by
      intro x y
      rw [(e x).deriv, (e y).deriv, add_sub_add_left_eq_sub]
      by_cases h : ∃ i, x ∈ U i ∧ y ∈ U i
      · obtain ⟨i, hi, hj⟩ := h
        rw [(din _ _ hi).deriv, (din _ _ hj).deriv, two_mul]
        exact (hold i x y).trans (le_add_of_nonneg_right (by positivity))
      rw [two_mul]
      have hy := aux y x (fun i hi hj ↦ h ⟨i, hj, hi⟩)
      rw [abs_sub_comm y] at hy
      exact (abs_sub _ _).trans (add_le_add (aux x y (fun i hi hj ↦ h ⟨i, hi, hj⟩)) hy))
  exact ⟨g, hg, fun i x h ↦ by rw [eg, eq i _ h], fun x h ↦ Subtype.ext (by
    rw [eg, out _ h, add_zero])⟩

private theorem fast_ceil {B q β : ℝ} (hb : 0 < B) (hq : 0 < q) (hl : q < β) :
    Fast β (fun i ↦ ⌈B * ((i : ℝ) + 1) ^ q⌉₊) := by
  intro C hc
  let D := (B + 1) * 4 ^ q
  obtain ⟨N, hn⟩ := exists_nat_gt (max 1 ((2 * D * C * 2 ^ β) ^ (β - q)⁻¹))
  obtain ⟨hN, h⟩ := max_lt_iff.mp hn
  have hn₀ : 0 < (N : ℝ) := by linarith
  have hg : 2 * D * C * 2 ^ β < (N : ℝ) ^ (β - q) := by
    have p := Real.rpow_lt_rpow (by unfold D; positivity) h (sub_pos.mpr hl)
    rwa [← Real.rpow_mul (by unfold D; positivity), inv_mul_cancel₀ (sub_pos.mpr hl).ne',
      Real.rpow_one] at p
  refine ⟨N, by exact_mod_cast hn₀, fun k hk ↦ ?_⟩
  have e (i : ℕ) (hi : i + 1 ≤ 4 * N) :
      (⌈B * ((i : ℝ) + 1) ^ q⌉₊ : ℝ) ≤ D * (N : ℝ) ^ q := by
    have h' : (i : ℝ) + 1 ≤ 4 * N := by exact_mod_cast hi
    have u := Real.rpow_le_rpow (by positivity) h' hq.le
    have v := Real.one_le_rpow (show 1 ≤ 4 * (N : ℝ) by linarith) hq.le
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ B * ((i : ℝ) + 1) ^ q)).le.trans
    unfold D
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hn₀.le, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left u hb.le) v
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add (e (4 * k + 1) (by omega)) (e (4 * k + 2) (by omega))) hc.le) (by positivity))
  rw [Real.rpow_sub hn₀] at hg
  have z := (lt_div_iff₀ (by positivity)).mp hg
  rw [mul_one_div, Real.div_rpow (by norm_num) hn₀.le, ← mul_div_assoc,
    div_lt_iff₀ (by positivity)]
  linarith

private structure Layout (α β K : ℝ) where
  c : ℕ → ℝ
  L : ℕ → ℝ
  m : ℕ → ℕ
  lo : ∀ i, 1 / 4 ≤ c i
  hi : ∀ i, c i ≤ 1 / 2
  step : ∀ i, c (i + 1) = c i + L i
  pos : ∀ i, 0 < L i
  anti : Antitone L
  ratio : ∀ i, L i ≤ 4 * L (i + 1)
  speed : Fast β m
  size : ∀ i, 7 * K ≤ (m i : ℝ) * L i ^ α

private theorem layout {α β K : ℝ} (ha : 0 < α) (hab : α < β) (hk : 1 ≤ K) :
    Nonempty (Layout α β K) := by
  obtain ⟨p, hp, hp'⟩ := exists_between (show (1 : ℝ) < min 2 (β / α) from
    lt_min (by norm_num) ((lt_div_iff₀ ha).mpr (by linarith)))
  obtain ⟨h₂, hq⟩ := lt_min_iff.mp hp'
  have hp₀ : 0 < p := by linarith
  let u (i : ℕ) := 1 / ((i : ℝ) + 1) ^ p
  have hs : Summable u := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hu (i : ℕ) : 0 < u i := by unfold u; positivity
  let A := 1 / (4 * (|∑' i, u i| + 1))
  have ha₀ : 0 < A := by unfold A; positivity
  let B := 7 * K / A ^ α
  have hk₀ : 0 < K := by linarith
  have hb : 0 < B := by unfold B; positivity
  let L (i : ℕ) := A * u i
  let c (i : ℕ) := 1 / 4 + A * ∑ j ∈ Finset.range i, u j
  let m (i : ℕ) := ⌈B * ((i : ℝ) + 1) ^ (p * α)⌉₊
  refine ⟨⟨c, L, m, ?_, ?_, ?_, fun i ↦ mul_pos ha₀ (hu i), ?_, ?_,
    fast_ceil hb (mul_pos hp₀ ha) ((lt_div_iff₀ ha).mp hq), ?_⟩⟩
  · exact fun i ↦ le_add_of_nonneg_right (mul_nonneg ha₀.le
      (Finset.sum_nonneg fun j _ ↦ (hu j).le))
  · intro i
    have h := hs.sum_le_tsum (Finset.range i) (fun j _ ↦ (hu j).le)
    have h' : A * ∑ j ∈ Finset.range i, u j ≤ 1 / 4 := by
      unfold A
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [le_abs_self (∑' i, u i)]
    unfold c
    linarith
  · intro i
    simp only [c, L, Finset.sum_range_succ, mul_add, add_assoc]
  · intro i j h
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr h) 1) hp₀.le)) ha₀.le
  · intro i
    have u₁ : (2 : ℝ) ^ p ≤ 4 := by
      apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h₂.le).trans
      norm_num
    have e : ((↑(i + 1 : ℕ) : ℝ) + 1) ^ p ≤ 4 * ((i : ℝ) + 1) ^ p := by
      apply (Real.rpow_le_rpow (by positivity)
        (show (↑(i + 1 : ℕ) : ℝ) + 1 ≤ 2 * (i + 1 : ℝ) by push_cast; linarith) hp₀.le).trans
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right u₁ (by positivity)
    unfold L u
    rw [mul_left_comm (4 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ ha₀.le
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact e
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by unfold L u; positivity))
  unfold B L u
  rw [Real.rpow_mul (by positivity), Real.mul_rpow ha₀.le (by positivity),
    Real.div_rpow zero_le_one (show 0 ≤ ((i : ℝ) + 1) ^ p by positivity) α, Real.one_rpow]
  apply le_of_eq
  field_simp

section

variable {α β K : ℝ}

private theorem length_lt (S : Layout α β K) (i : ℕ) : S.L i < 1 := by
  linarith [S.lo i, S.hi (i + 1), S.step i]

private theorem rates (S : Layout α β K) (hk : 1 ≤ K) :
    ∃ q : ℕ → ℝ, ∀ i, 0 < q i ∧ q i ≤ 1 ∧ q i ^ S.m i = 1 / 8 ∧
      (1 - q i) * K ≤ S.L i ^ α := by
  refine ⟨fun i ↦ (1 / 8 : ℝ) ^ (S.m i : ℝ)⁻¹, fun i ↦ ?_⟩
  have hl := S.pos i
  have size := S.size i
  have mp : 0 < S.m i := by
    by_contra! h
    rw [show S.m i = 0 by omega, Nat.cast_zero, zero_mul] at size
    linarith
  let q := (1 / 8 : ℝ) ^ (S.m i : ℝ)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have he : q ^ S.m i = 1 / 8 := Real.rpow_inv_natCast_pow (by norm_num) mp.ne'
  refine ⟨hq, hq', he, ?_⟩
  have eq : 1 + (1 - q) / q = q⁻¹ := by field_simp; ring
  have h := one_add_mul_le_pow (show -2 ≤ (1 - q) / q from
    (by norm_num : (-2 : ℝ) ≤ 0).trans (div_nonneg (sub_nonneg.mpr hq') hq.le)) (S.m i)
  rw [eq, inv_pow, he] at h
  have h' := le_div_self (sub_nonneg.mpr hq') hq hq'
  have e : (S.m i : ℝ) * (1 - q) ≤ 7 := by
    linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) (S.m i))]
  apply le_of_mul_le_mul_left _ (show 0 < (S.m i : ℝ) by positivity)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right e (by linarith)).trans size

private noncomputable def zone (S : Layout α β K) (i : ℕ) : Set ℝ :=
  Set.Ioo (S.c i - S.L i / 8) (S.c (i + 1) + S.L i / 8)

private def near (S : Layout α β K) (i : ℕ) (x : I) : Prop := |(x : ℝ) - S.c i| ≤ S.L i / 20

private theorem centers (S : Layout α β K) : Monotone S.c := monotone_nat_of_le_succ fun i ↦ by
  rw [S.step]
  exact le_add_of_nonneg_right (S.pos i).le

private theorem separate (S : Layout α β K) {i j : ℕ} (h : i + 2 ≤ j) :
    S.c (i + 1) + S.L i / 8 < S.c j - S.L j / 8 := by
  have u := centers S h
  rw [S.step (i + 1)] at u
  linarith [S.ratio i, S.anti (show i + 1 ≤ j by omega), S.pos (i + 1)]

private theorem avoids (S : Layout α β K) {i j : ℕ} {x : I} (hx : near S j x)
    (h : i % 3 = (j + 1) % 3) : (x : ℝ) ∉ zone S i := by
  obtain ⟨l, r⟩ := abs_le.mp hx
  rintro ⟨hu, hv⟩
  rcases le_or_gt (i + 2) j with k | k
  · linarith [separate S k, S.pos j]
  have hj : j + 1 ≤ i := by omega
  have e := centers S hj
  rw [S.step] at e
  linarith [S.anti (show j ≤ i by omega), S.pos j]

private theorem single_move (S : Layout α β K) (ha : 0 < α)
    {f : ℝ → ℝ} (df : Differentiable ℝ f) (bd : ∀ x, |deriv f x| ≤ K)
    (hf : ∀ x y, |deriv f x - deriv f y| ≤ K * |x - y| ^ α)
    (core : ∀ x, |x - 1 / 2| ≤ 11 / 20 → f x = 8 / 7 - x)
    (out : ∀ x, 3 / 5 < |x - 1 / 2| → f x = 0 ∧ deriv f x = 0)
    (i : ℕ) {q : ℝ} (h1 : q ≤ 1) (hs : (1 - q) * K ≤ S.L i ^ α) :
    ∃ F : ℝ → ℝ, Differentiable ℝ F ∧ (∀ x, 0 < 1 + deriv F x) ∧
      (∀ x, x ∉ zone S i → F x = 0 ∧ deriv F x = 0) ∧
      (∀ x y, |deriv F x - deriv F y| ≤ |x - y| ^ α) ∧
      ∀ x : ℝ, S.c i - S.L i / 20 ≤ x → x ≤ S.c (i + 1) + S.L i / 20 →
        x ∈ zone S i ∧ F x = (1 - q) * (8 / 7 * S.L i - (x - S.c i)) := by
  have hL := S.pos i
  let t (x : ℝ) := (x - S.c i) / S.L i
  let F (x : ℝ) := (1 - q) * S.L i * f (t x)
  have d (x : ℝ) : HasDerivAt F ((1 - q) * deriv f (t x)) x := by
    have e := ((df (t x)).hasDerivAt.comp x
      (((hasDerivAt_id' x).sub_const (S.c i)).div_const (S.L i))).const_mul ((1 - q) * S.L i)
    convert e using 1
    · rfl
    field_simp
  refine ⟨F, fun x ↦ (d x).differentiableAt, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [(d x).deriv]
    have lt := Real.rpow_lt_one hL.le (length_lt S i) ha
    have h := mul_le_mul_of_nonneg_left (neg_le_abs (deriv f (t x)) |>.trans (bd _))
      (sub_nonneg.mpr h1)
    linarith
  · intro x hx
    have h : 3 / 5 < |t x - 1 / 2| := by
      by_contra! he
      obtain ⟨l, r⟩ := abs_le.mp he
      have u : -(1 / 10) ≤ (x - S.c i) / S.L i := by change _ ≤ t x; linarith
      have v : (x - S.c i) / S.L i ≤ 11 / 10 := by change t x ≤ _; linarith
      apply hx
      constructor <;> linarith [(le_div_iff₀ hL).mp u, (div_le_iff₀ hL).mp v, S.step i]
    rw [(d x).deriv]
    simp [F, (out _ h).1, (out _ h).2]
  · intro x y
    rw [(d x).deriv, (d y).deriv, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
    apply (mul_le_mul_of_nonneg_left (hf (t x) (t y)) (sub_nonneg.mpr h1)).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ |t x - t y| ^ α)).trans
    unfold t
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hL,
      Real.div_rpow (abs_nonneg _) hL.le, mul_div_cancel₀ _ (by positivity)]
  intro x l r
  have u := S.step i
  refine ⟨by constructor <;> linarith, ?_⟩
  have h : |t x - 1 / 2| ≤ 11 / 20 := by
    have a : -(1 / 20) ≤ t x := (le_div_iff₀ hL).mpr (by linarith)
    have b : t x ≤ 21 / 20 := (div_le_iff₀ hL).mpr (by linarith)
    rw [abs_le]; constructor <;> linarith
  unfold F
  rw [core _ h]
  unfold t
  field_simp

-- In units of the current interval length, the affine part fixes 8 / 7. Contracting
-- about this point by 1 / 8 sends the left endpoint to the right endpoint.
private theorem travel (S : Layout α β K) (i : ℕ) {q : ℝ} (hq : 0 < q)
    (h1 : q ≤ 1) (he : q ^ S.m i = 1 / 8) {g : H}
    (h : ∀ x : I, S.c i - S.L i / 20 ≤ (x : ℝ) → (x : ℝ) ≤ S.c (i + 1) + S.L i / 20 →
      (g x : ℝ) = x + (1 - q) * (8 / 7 * S.L i - (x - S.c i)))
    (x : I) (hx : near S i x) : near S (i + 1) ((g ^ S.m i) x) := by
  let a := S.c i + 8 / 7 * S.L i
  obtain ⟨l, r⟩ := abs_le.mp hx
  have p := S.pos i
  have e (n : ℕ) (hn : n ≤ S.m i) :
      ((g ^ n) x : ℝ) = a - q ^ n * (a - x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n ≤ S.m i := by omega
      have hax : 0 < a - x := by unfold a; linarith
      have u := mul_le_mul_of_nonneg_right (pow_le_one₀ hq.le h1 (n := n)) hax.le
      have v := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq.le h1 hn') hax.le
      rw [he] at v
      have hl : S.c i - S.L i / 20 ≤ ((g ^ n) x : ℝ) := by rw [ih hn']; linarith
      have hu : ((g ^ n) x : ℝ) ≤ S.c (i + 1) + S.L i / 20 := by
        rw [ih hn', S.step]
        unfold a at *
        linarith
      rw [pow_succ', Homeomorph.mul_apply, h _ hl hu, ih hn', pow_succ]
      unfold a
      ring
  rw [near, e _ le_rfl, he, S.step]
  unfold a
  rw [abs_le]
  constructor <;> linarith [S.ratio i]

-- Group the supports by their index modulo three. Within each class the supports
-- are disjoint, and the third class fixes a neighborhood of each shared endpoint.
private theorem movers (S : Layout α β K) (ha : 0 < α) (hk : 1 ≤ K)
    {f : ℝ → ℝ} (df : Differentiable ℝ f) (bd : ∀ x, |deriv f x| ≤ K)
    (hf : ∀ x y, |deriv f x - deriv f y| ≤ K * |x - y| ^ α)
    (core : ∀ x, |x - 1 / 2| ≤ 11 / 20 → f x = 8 / 7 - x)
    (out : ∀ x, 3 / 5 < |x - 1 / 2| → f x = 0 ∧ deriv f x = 0) :
    ∃ g : ℕ → H, (Set.range g).Finite ∧ (∀ i, Regular α (g i)) ∧
      (∀ i x, near S i x → near S (i + 1) ((g i ^ S.m i) x)) ∧
      (∀ i x, near S i x → g (i + 1) x = x) ∧
      ∀ i x, near S (i + 2) x → g i x = x := by
  obtain ⟨q, hq⟩ := rates S hk
  choose F d p z b a using fun i ↦ single_move S ha df bd hf core out i
    (hq i).2.1 (hq i).2.2.2
  have bundle (j : ℕ) : ∃ g : H, Regular α g ∧
      (∀ i, i % 3 = j → ∀ x, near S i x → near S (i + 1) ((g ^ S.m i) x)) ∧
      ∀ i, (i + 1) % 3 = j → ∀ x, near S i x → g x = x := by
    let J := {i : ℕ // i % 3 = j}
    have disj (i k : J) (x : ℝ) (hi : x ∈ zone S i) (hk : x ∈ zone S k) : i = k := by
      have ei := i.property
      have ek := k.property
      apply Subtype.ext
      by_contra h
      have e : i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val := by omega
      rcases e with e | e
      · exact (separate S e).not_ge (hk.1.trans hi.2).le
      exact (separate S e).not_ge (hi.1.trans hk.2).le
    have inside (i : J) (x : ℝ) (h : x ∈ zone S i) : 0 < x ∧ x < 1 := by
      constructor <;> linarith [h.1, h.2, S.lo i, S.hi (i + 1), length_lt S i]
    obtain ⟨g, hg, eg, og⟩ := paste ha (U := fun i : J ↦ zone S i) disj inside
      (fun _ ↦ isOpen_Ioo) (f := fun i ↦ F i) (fun i ↦ d i) (fun i ↦ p i) (fun i ↦ z i)
      (fun i ↦ b i)
    refine ⟨g, hg, ?_, ?_⟩
    · intro i hi
      apply travel S i (hq i).1 (hq i).2.1 (hq i).2.2.1
      intro x l r
      obtain ⟨h, u⟩ := a i x l r
      rw [eg ⟨i, hi⟩ x h]
      exact congrArg ((x : ℝ) + ·) u
    intro i hi x hx
    exact og x fun k ↦ avoids S hx (k.property.trans hi.symm)
  choose g reg mv fix using bundle
  refine ⟨fun i ↦ g (i % 3), ?_, fun i ↦ reg _, fun i ↦ mv _ i rfl,
    fun i ↦ fix _ i rfl, fun i ↦ fix _ (i + 2) (by omega)⟩
  exact ((Set.finite_Iio (3 : ℕ)).image g).subset
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, Nat.mod_lt i (by decide), rfl⟩)

end

private theorem commute_support {P : I → Prop} {k t : H}
    (hk : ∀ x, P x → k x = x) (ht : ∀ x, ¬ P x → t x = x) : Commute k t := by
  change k * t = t * k
  apply Homeomorph.ext
  intro x
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply]
  by_cases h : P x
  · have h' : P (t x) := by
      by_contra h'
      exact h' ((t.injective (ht _ h')).symm ▸ h)
    rw [hk _ h, hk _ h']
  have h' : ¬ P (k x) := fun h' ↦ h ((k.injective (hk _ h')) ▸ h')
  rw [ht _ h, ht _ h']

private theorem realize {α β : ℝ} (ha : 0 < α) (hab : α < β) (hb : β < 1) :
    ∃ P : Pattern H β, Regular α P.a ∧ Regular α P.b ∧ ∀ i, Regular α (P.g i) := by
  obtain ⟨f, K, hk, df, bd, hf, core, out⟩ := profile ha (hab.trans hb)
  obtain ⟨S⟩ := layout ha hab hk
  obtain ⟨g, fg, rg, mv, prev, after⟩ := movers S ha hk df bd hf core out
  obtain ⟨a, b, ra, rb, ne, rel, off⟩ := seed_pair (c := S.c 0) (s := S.L 0 / 20)
    ha (hab.trans hb) (by linarith [S.pos 0]) (by linarith [S.lo 0, length_lt S 0])
    (by linarith [S.hi 0, length_lt S 0])
  let w : ℕ → H := Nat.rec 1 (fun i u ↦ g i ^ S.m i * u)
  have start : w 0 = 1 := rfl
  have step (i : ℕ) : w (i + 1) = g i ^ S.m i * w i := rfl
  have transport (i : ℕ) (x : I) (hx : near S 0 x) : near S i (w i x) := by
    induction i with
    | zero => exact hx
    | succ i ih => exact mv i _ ih
  have central (k : H) (h : ∀ x, near S 0 x → k x = x) :
      ∀ t ∈ ({a, b} : Set H), Commute k t := by
    intro t ht
    apply commute_support h
    intro x hx
    have u := off x (le_of_not_ge hx)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact u.1
    exact u.2
  have seed : ∀ t ∈ ({a, b} : Set H), Commute (w 1 * b * (w 1)⁻¹) t := by
    apply central
    intro x hx
    have h : ¬ near S 0 ((w 1)⁻¹ x) := by
      intro h
      have hn := transport 1 _ h
      change near S 1 (w 1 ((w 1).symm x)) at hn
      rw [Homeomorph.apply_symm_apply] at hn
      obtain ⟨l, _⟩ := abs_le.mp hn
      linarith [(abs_le.mp hx).2, S.step 0, S.anti (show 0 ≤ 1 by decide), S.pos 0]
    rw [Homeomorph.mul_apply, Homeomorph.mul_apply, (off _ (le_of_not_ge h)).2]
    exact (w 1).apply_symm_apply x
  have conjugate (i : ℕ) (k : H) (h : ∀ x, near S i x → k x = x) :
      ∀ t ∈ ({a, b} : Set H), Commute ((w i)⁻¹ * k * w i) t := by
    apply central
    intro x hx
    rw [Homeomorph.mul_apply, Homeomorph.mul_apply, h _ (transport i x hx)]
    exact (w i).symm_apply_apply x
  exact ⟨⟨a, b, g, w, S.m, fg, S.speed, ne, rel, start, step, seed,
    fun i ↦ conjugate i _ (prev i), fun i ↦ conjugate (i + 2) _ (after i)⟩, ra, rb, rg⟩

/-- **Finitely generated groups of C^(1+α) interval diffeomorphisms of critical regularity.** For
all reals $0 < \alpha < \beta < 1$ there is a finitely generated group of orientation-preserving
$C^{1+\alpha}$ diffeomorphisms of $[0, 1]$ such that every injective homomorphism from it into the
homeomorphism group of $[0, 1]$ has an image element that is not an orientation-preserving
$C^{1+\beta}$ diffeomorphism. A homeomorphism $f$ of $[0, 1]$ is an orientation-preserving
$C^{1+\alpha}$ diffeomorphism if it is non-decreasing and agrees on $[0, 1]$ with a function $F$
that is $C^1$ on $[0, 1]$ (one-sided derivatives at the endpoints) with positive derivative there
and with $|F'(x) - F'(y)| \le C|x - y|^{\alpha}$ for some constant $C$ and all $x, y \in [0, 1]$.
This answers Navas's Question 13 for the interval; it follows from Kim and Koberda's theorem applied
with the exponents $1 + \alpha < 1 + \beta$.

Source: A. Navas, Group actions on 1-manifolds: a list of very concrete open questions, Proceedings
of the International Congress of Mathematicians 2018, Vol. 2, World Scientific (2018), 2029-2056,
arXiv:1712.06462, Question 13; resolution: S.-h. Kim and T. Koberda, Diffeomorphism groups of
critical regularity, Invent. Math. 221 (2020), 421-501, arXiv:1711.05589, Main Theorem. -/
public theorem intervalNotSmoothable_holds : intervalNotSmoothable := by
  intro α β ha hab hb
  obtain ⟨P, ra, rb, rg⟩ := realize ha hab hb
  exact from_pattern ha (ha.trans hab) P ra rb rg

end MathlibExt.GroupTheory.DiffeomorphismCriticalRegularityAMR120Problem0012Wanted
