/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.KomlosSublogUpperBound
public import MathlibExt.Combinatorics.KuniskyKomlosLowerBound
public import MathlibExt.Combinatorics.NikolovVectorColoring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Order

/-!
# Constant bound for the Komlós discrepancy problem

This module proves that the Komlós constant is at most `1201` (`komlosConstant_le_1201`),
establishes the corresponding signing bound `1201` for arbitrary rectangular real `m × n`
matrices with columns in the Euclidean unit ball (`komlos_signing_1201` and
`uniformRectangularBound_holds`), and derives both asymptotic Bansal–Jiang bounds
(`bansalJiang2025QuarterLogUpperBound_holds` and `bansalJiang2025LittleSqrtLogUpperBound_holds`)
from that constant bound without repeating the proof.

## References

The Komlós conjecture was first proved by Shengtao Guo, Ethan X. Fang and Junwei Lu, "Vector
Balancing via Directional Total Variation", arXiv:2609.11189 (2026), with the constant 3√(2π) (not
read; unverified). The proof here follows Sankeerth Rao Karingula and Shachar Lovett, "An
elementary proof of the Komlós conjecture", arXiv:2609.20979 (2026), §3 and §4, in a discrete
integer-grid variant with the constant 1201. An earlier Lean formalisation of the Karingula–Lovett
proof is due to Gabriel Dahia (Komlós conjecture, registered in Palomar as
PALOMAR-2026-09-18-000003, 18 September 2026) (not read; unverified). This proof makes no claim of
independence or priority.

- [Shengtao Guo, Ethan X. Fang and Junwei Lu, *Vector Balancing via Directional Total Variation*,
  arXiv:2609.11189 (2026)][guo2026vector].
- [Sankeerth Rao Karingula and Shachar Lovett, *An elementary proof of the Komlós conjecture*,
  arXiv:2609.20979 (2026) (§3 and §4)][karingula2026elementary].
- Nikhil Bansal and Haotian Jiang, *Decoupling via affine spectral-independence: Beck–Fiala and
  Komlós bounds beyond Banaszczyk*, arXiv:2508.03961 (2025): both asymptotic statements
  (`bansalJiang2025QuarterLogUpperBound_holds` with `p = 0` and
  `bansalJiang2025LittleSqrtLogUpperBound_holds`, i.e., $o(\sqrt{\log n})$) follow directly from
  the dimension-free bound `1201`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MatrixDiscrepancy

namespace KomlosDiscrepancyWanted

/-- **Statement of the Bansal–Jiang Komlós bound.** The proposition that there are a real
constant $c > 0$, a natural number $p$ and a natural number $N \ge 3$ such that for every natural
number $n \ge N$, the Komlós constant in dimension $n$ is at most
$c (\log n)^{1/4} (\log \log n)^p$, where $\log$ is the natural logarithm.

Source: Bansal and Haotian Jiang, arXiv2508.03961, retained abstract lines 1-9
and introduction Theorem `thm:Komlos`. The abstract explicitly defines tilde
as `poly(log log n)`; no degree is invented. -/
def bansalJiang2025QuarterLogUpperBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ p : ℕ, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    dimensionConstant n ≤ ENNReal.ofReal
      (c * (Real.log n) ^ (1 / 4 : ℝ) * (Real.log (Real.log n)) ^ p)

/-- **Statement of the little-o square-root-log Komlós bound.** The proposition that for every
real $\varepsilon > 0$ there is a natural number $N \ge 3$ such that for every natural number
$n \ge N$, the Komlós constant in dimension $n$ is at most $\varepsilon \sqrt{\log n}$, where
$\log$ is the natural logarithm. In other words, the Komlós constant in dimension $n$ is
$o(\sqrt{\log n})$.

Source: optimization catalogue C24a, line 38, and BJ2025's retained abstract. -/
def bansalJiang2025LittleSqrtLogUpperBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    dimensionConstant n ≤ ENNReal.ofReal (ε * Real.sqrt (Real.log n))

noncomputable section

open Finsupp

variable {α β : Type*}

private def avg (p : α →₀ ℝ) (f : α → ℝ) : ℝ := p.sum fun i w => w * f i

private lemma avg_add (p : α →₀ ℝ) (f g : α → ℝ) :
    avg p (f + g) = avg p f + avg p g := by
  simp [avg, Finsupp.sum, mul_add, Finset.sum_add_distrib]

private lemma avg_scale (p : α →₀ ℝ) (a : ℝ) (f : α → ℝ) :
    avg p (a • f) = a * avg p f := by
  simp [avg, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private def integral (p : α →₀ ℝ) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun := avg p
  map_add' := avg_add p
  map_smul' := avg_scale p

private lemma avg_weights_add (p q : α →₀ ℝ) (f : α → ℝ) :
    avg (p + q) f = avg p f + avg q f := by
  exact Finsupp.sum_add_index' (by simp) (by intros; apply add_mul)

private lemma avg_weights_half (p : α →₀ ℝ) (f : α → ℝ) :
    avg ((2 : ℝ)⁻¹ • p) f = 2⁻¹ * avg p f := by
  classical
  simp [avg, Finsupp.sum, Finsupp.support_smul_eq, Finset.mul_sum, mul_assoc]

private lemma avg_move (e : α ≃ β) (p : α →₀ ℝ) (f : β → ℝ) :
    avg (p.equivMapDomain e) f = avg p (f ∘ e) := by
  classical
  simp [avg, Finsupp.sum, Finsupp.equivMapDomain]

private lemma avg_mono_weights {p q : α →₀ ℝ} (h : p ≤ q) :
    avg p 1 ≤ avg q 1 := by
  classical
  apply Finsupp.sum_le_sum_index h <;> simp [Monotone]

private def overlap (e : α ≃ α) (p : α →₀ ℝ) : ℝ :=
  avg (p.equivMapDomain e ⊓ p.equivMapDomain e.symm) 1

-- At each site copy 0 receives half the larger parent mass and the second copy half
-- the smaller one. Thus a site in the second copy can send mass back to either parent.
private def halves (e : α ≃ α) (p : α →₀ ℝ) : α ⊕ α →₀ ℝ :=
  (2 : ℝ)⁻¹ •
    ((p.equivMapDomain e ⊔ p.equivMapDomain e.symm).sumElim
      (p.equivMapDomain e ⊓ p.equivMapDomain e.symm))

private def site : α ⊕ α → α := Sum.elim id id

private def bit : α ⊕ α → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

private lemma avg_halves (e : α ≃ α) (p : α →₀ ℝ) (f : α ⊕ α → ℝ) :
    avg (halves e p) f =
      (avg (p.equivMapDomain e ⊔ p.equivMapDomain e.symm) (f ∘ Sum.inl) +
        avg (p.equivMapDomain e ⊓ p.equivMapDomain e.symm) (f ∘ Sum.inr)) / 2 := by
  rw [halves, avg_weights_half, avg, Finsupp.sum_sumElim]
  simp [avg, Function.comp_def, div_eq_inv_mul]

private lemma avg_site (e : α ≃ α) (p : α →₀ ℝ) (f : α → ℝ) :
    avg (halves e p) (f ∘ site) = (avg p (f ∘ e) + avg p (f ∘ e.symm)) / 2 := by
  rw [avg_halves]
  change (avg _ f + avg _ f) / 2 = _
  rw [← avg_weights_add, show ∀ a b : α →₀ ℝ, a ⊔ b + a ⊓ b = a + b from fun a b => by
    ext x
    exact max_add_min _ _, avg_weights_add, avg_move, avg_move]

private lemma avg_one_halves (e : α ≃ α) (p : α →₀ ℝ) :
    avg (halves e p) 1 = avg p 1 := by
  exact (avg_site e p 1).trans (by change (avg p 1 + avg p 1) / 2 = _; ring)

private lemma avg_bit (e : α ≃ α) (p : α →₀ ℝ) :
    avg (halves e p) bit = overlap e p / 2 := by
  rw [avg_halves]
  change (avg _ 0 + avg _ 1) / 2 = _
  simp [avg, overlap]

private lemma halves_nonneg {p : α →₀ ℝ} (hp : ∀ x, 0 ≤ p x) (e : α ≃ α) :
    ∀ z, 0 ≤ halves e p z := by
  intro z
  cases z with
  | inl x => exact mul_nonneg (by norm_num) (le_sup_of_le_left (hp _))
  | inr x => exact mul_nonneg (by norm_num) (le_inf (hp _) (hp _))

private lemma halves_mono (e : α ≃ α) {p q : α →₀ ℝ} (h : p ≤ q) :
    halves e p ≤ halves e q := by
  intro z
  cases z with
  | inl x => exact mul_le_mul_of_nonneg_left (sup_le_sup (h _) (h _)) (by norm_num)
  | inr x => exact mul_le_mul_of_nonneg_left (inf_le_inf (h _) (h _)) (by norm_num)

private lemma moved_halves (e d : α ≃ α) (hd : Function.Commute e d) (p : α →₀ ℝ) :
    (halves e p).equivMapDomain (d.sumCongr d) = halves e (p.equivMapDomain d) := by
  ext z
  have h₂ : Function.Commute e d.symm := hd.inverses_right d.right_inv d.left_inv
  have h₁ : Function.Commute e.symm d.symm :=
    fun x => (h₂.symm.inverses_right e.right_inv e.left_inv x).symm
  cases z with
  | inl x => simp [Finsupp.equivMapDomain_apply, halves, Finsupp.sup_apply, h₁ x, h₂ x]
  | inr x => simp [Finsupp.equivMapDomain_apply, halves, h₁ x, h₂ x]

private lemma overlap_halves (e d : α ≃ α) (hd : Function.Commute e d) (p : α →₀ ℝ) :
    overlap d p ≤ overlap (d.sumCongr d) (halves e p) := by
  let a := p.equivMapDomain d
  let b := p.equivMapDomain d.symm
  have h : halves e (a ⊓ b) ≤ halves e a ⊓ halves e b :=
    le_inf (halves_mono e inf_le_left) (halves_mono e inf_le_right)
  rw [overlap, overlap, ← avg_one_halves e (a ⊓ b)]
  apply avg_mono_weights
  rw [moved_halves e d hd]
  change _ ≤ _ ⊓ (halves e p).equivMapDomain (d.symm.sumCongr d.symm)
  rwa [moved_halves e d.symm (hd.inverses_right d.right_inv d.left_inv)]

-- Keeping only expectations lets us transport every row observable with the same signing.
private structure Law (p : α →₀ ℝ) where
  mean : (α → ℝ) →ₗ[ℝ] ℝ
  unit_mass : mean 1 = 1
  positive : ∀ f : α → ℝ, (∀ x, p x ≠ 0 → 0 ≤ f x) → 0 ≤ mean f

private def initialLaw (p : α →₀ ℝ) (hp : ∀ x, 0 ≤ p x) (hm : avg p 1 = 1) : Law p where
  mean := integral p
  unit_mass := hm
  positive _f hf := Finset.sum_nonneg fun x hx =>
    mul_nonneg (hp x) (hf x (Finsupp.mem_support_iff.mp hx))

private def orientation (e : α ≃ α) (p : α →₀ ℝ) : α ⊕ α → ℝ :=
  Sum.elim (fun x => if p (e x) = 0 then -1 else 1) (fun _ => 0)

-- The bias c divides mass between the two parents when both are available.
private def pull (e : α ≃ α) (p : α →₀ ℝ) (c : ℝ) :
    (α → ℝ) →ₗ[ℝ] (α ⊕ α → ℝ) where
  toFun f := Sum.elim (fun x => if p (e x) = 0 then f (e.symm x) else f (e x))
    (fun x => (1 + c) / 2 * f (e x) + (1 - c) / 2 * f (e.symm x))
  map_add' f g := by
    ext (x | x)
    · by_cases h : p (e x) = 0 <;> simp [h]
    · simp [mul_add]; ring
  map_smul' a f := by
    ext (x | x)
    · by_cases h : p (e x) = 0 <;> simp [h]
    · simp; ring

private lemma pull_law {e : α ≃ α} {p : α →₀ ℝ} (hp : ∀ x, 0 ≤ p x)
    (L : Law (halves e p)) {c : ℝ} (hc : |c| ≤ 1) :
    ∃ R : Law p, R.mean = L.mean.comp (pull e p c) := by
  refine ⟨⟨_, ?_, ?_⟩, rfl⟩
  · change L.mean (pull e p c 1) = 1
    convert L.unit_mass using 2
    ext (x | x) <;> simp [pull]
    ring
  · intro f hf
    apply L.positive
    rintro (x | x) hx
    · change 0 ≤ if p (e x) = 0 then f (e.symm x) else f (e x)
      split_ifs with h
      · apply hf
        intro h'
        apply hx
        change (2 : ℝ)⁻¹ * max (p (e.symm x)) (p (e x)) = 0
        simp [h, h']
      · exact hf _ h
    · change (2 : ℝ)⁻¹ * min (p (e.symm x)) (p (e x)) ≠ 0 at hx
      have h := (mul_ne_zero_iff.mp hx).2
      have hm := lt_of_le_of_ne (le_min (hp _) (hp _)) (Ne.symm h)
      change 0 ≤ (1 + c) / 2 * f (e x) + (1 - c) / 2 * f (e.symm x)
      obtain ⟨h₁, h₂⟩ := abs_le.mp hc
      exact add_nonneg (mul_nonneg (by linarith) (hf _ (hm.trans_le (min_le_right ..)).ne'))
        (mul_nonneg (by linarith) (hf _ (hm.trans_le (min_le_left ..)).ne'))

private lemma pull_affine (e : α ≃ α) (p : α →₀ ℝ) (c : ℝ) (f : α → ℝ) (t : ℝ)
    (h : ∀ x, f (e x) = f x + t) :
    pull e p c f = f ∘ site + t • (orientation e p + c • bit) := by
  have hs (x : α) : f (e.symm x) = f x - t := by
    simpa using (eq_sub_iff_add_eq.mpr (h (e.symm x)).symm)
  ext (x | x)
  · by_cases hz : p (e x) = 0 <;> simp [pull, site, orientation, bit, hz, hs, h]
    ring
  · simp [pull, site, orientation, bit, hs, h]; ring

private lemma avg_site_affine (e : α ≃ α) (p : α →₀ ℝ) (f : α → ℝ) (t : ℝ)
    (h : ∀ x, f (e x) = f x + t) : avg (halves e p) (f ∘ site) = avg p f := by
  rw [avg_site, ← avg_add]
  have hs : f ∘ e + f ∘ e.symm = (2 : ℝ) • f := by
    ext x
    have h' := h (e.symm x)
    rw [e.apply_symm_apply] at h'
    change f (e x) + f (e.symm x) = 2 * f x
    linarith [h x]
  rw [hs, avg_scale]
  ring

-- The second copy carries at least a third of the mass. Its adjustable contribution can move
-- the expected orientation to either 1/3 or -1/3, whichever is closer.
private lemma choose_parent_bias {e : α ≃ α} {p : α →₀ ℝ} (L : Law (halves e p))
    (hb : 1 / 3 ≤ L.mean bit) : ∃ (s : Fin 2) (c : ℝ), |c| ≤ 1 ∧
      L.mean (orientation e p) + c * L.mean bit = signValue s / 3 := by
  let a := orientation e p
  have hplus := L.positive (1 - bit + a) (by
    rintro (x | x) _
    · by_cases hx : p (e x) = 0 <;> norm_num [a, orientation, bit, hx]
    · norm_num [a, orientation, bit])
  have hminus := L.positive (1 - bit - a) (by
    rintro (x | x) _
    · by_cases hx : p (e x) = 0 <;> norm_num [a, orientation, bit, hx]
    · norm_num [a, orientation, bit])
  simp only [map_add, map_sub, L.unit_mass] at hplus hminus
  have he : ∃ s : Fin 2, |signValue s / 3 - L.mean a| ≤ L.mean bit := by
    by_cases ha : L.mean a ≤ 0
    · refine ⟨0, abs_le.mpr ⟨?_, ?_⟩⟩ <;> norm_num [signValue] <;> linarith
    · refine ⟨1, abs_le.mpr ⟨?_, ?_⟩⟩ <;> norm_num [signValue] <;> linarith
  obtain ⟨s, hs⟩ := he
  have hb' : 0 < L.mean bit := by linarith
  refine ⟨s, (signValue s / 3 - L.mean a) / L.mean bit, ?_, ?_⟩
  · rwa [abs_div, abs_of_pos hb', div_le_one hb']
  · rw [div_mul_cancel₀ _ hb'.ne']
    dsimp [a]
    ring

-- Splitting commutes with the remaining translations and preserves their required overlap.
-- After choosing the other signs by induction, pull the expectation back through this split.
private theorem balance {n : ℕ} (e : Fin n → α ≃ α) (p : α →₀ ℝ)
    (hp : ∀ x, 0 ≤ p x) (hm : avg p 1 = 1)
    (hc : ∀ i j, Function.Commute (e i) (e j)) (ho : ∀ i, 2 / 3 ≤ overlap (e i) p) :
    ∃ (s : Fin n → Fin 2) (L : Law p), ∀ (f : α → ℝ) (w : Fin n → ℝ),
      (∀ i x, f (e i x) = f x + 3 * w i) →
      L.mean f = avg p f + ∑ i, signValue (s i) * w i := by
  induction n generalizing α with
  | zero => exact ⟨Fin.elim0, initialLaw p hp hm, fun f w _ => by simp [initialLaw, integral]⟩
  | succ n ih =>
    let d := e 0
    let q := halves d p
    let g (j : Fin n) := (e j.succ).sumCongr (e j.succ)
    obtain ⟨s, L, hL⟩ := ih g q (halves_nonneg hp d) ((avg_one_halves d p).trans hm)
      (fun i j z => by cases z <;> apply congrArg _ (hc i.succ j.succ _))
      (fun j => (ho j.succ).trans (overlap_halves d _ (hc 0 j.succ) p))
    have hb := hL bit 0 (by rintro j (x | x) <;> simp [g, bit])
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hb
    rw [show avg q bit = overlap d p / 2 from avg_bit d p] at hb
    obtain ⟨s₀, c, hc', hcoeff⟩ := choose_parent_bias L (by linarith [ho 0])
    obtain ⟨R, hR⟩ := pull_law hp L hc'
    refine ⟨Fin.cons s₀ s, R, fun f w hf => ?_⟩
    have hh := hL (f ∘ site) (fun j => w j.succ) (by
      rintro j (x | x) <;> exact hf j.succ x)
    rw [show avg q (f ∘ site) = avg p f from avg_site_affine d p f _ (hf 0)] at hh
    rw [hR, LinearMap.comp_apply, pull_affine d p c f _ (hf 0), map_add, map_smul,
      map_add, map_smul, hh, Fin.sum_univ_succ]
    change _ + (3 * w 0) * (L.mean (orientation d p) + c * L.mean bit) =
      avg p f + (signValue s₀ * w 0 + _)
    rw [hcoeff]
    simp only [Fin.cons_succ]
    ring

private def strip (k : ℕ) : Finset ℤ := Finset.Icc (-(k : ℤ)) k

private lemma strip_mem {k : ℕ} {z : ℤ} : z ∈ strip k ↔ |z| ≤ k := by
  rw [abs_le]
  exact Finset.mem_Icc

private lemma strip_card (k : ℕ) : (strip k).card = 2 * k + 1 := by
  rw [strip, Int.card_Icc]
  omega

private lemma shifted_square_sum {h : ℕ} (u : ℤ → ℝ)
    (hu : ∀ z, z ∉ strip (2 * h) → u z = 0) {s : ℤ} (hs : |s| ≤ h) :
    ∑ z ∈ strip (3 * h), u (z + s) ^ 2 = ∑ z ∈ strip (2 * h), u z ^ 2 := by
  classical
  let I := (strip (3 * h)).image fun z => z + s
  have hsub : strip (2 * h) ⊆ I := by
    intro z hz
    apply Finset.mem_image.mpr
    refine ⟨z - s, ?_, by abel⟩
    have hz' := Finset.mem_Icc.mp hz
    obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
    apply Finset.mem_Icc.mpr
    push_cast at hz' ⊢
    omega
  calc
    _ = ∑ z ∈ I, u z ^ 2 := (Finset.sum_image (by
      intro a _ b _ he
      exact add_right_cancel he)).symm
    _ = _ := (Finset.sum_subset hsub fun z _ hz => by simp [hu z hz]).symm

-- The tent has slope at most one and squared mass at least h³. After normalization, moving
-- either way by s costs at most 28s²/h² in squared distance between the amplitudes.
private lemma tent_window (h : ℕ) (hh : 0 < h) :
    ∃ u : ℤ → ℝ, (∀ z, 0 ≤ u z) ∧ (∀ z, z ∉ strip (2 * h) → u z = 0) ∧
      (∑ z ∈ strip (2 * h), u z ^ 2) = 1 ∧ ∀ s : ℤ, |s| ≤ h →
        ∑ z ∈ strip (3 * h), (u (z + s) - u (z - s)) ^ 2 ≤
          28 * (s : ℝ) ^ 2 / (h : ℝ) ^ 2 := by
  let b (z : ℤ) : ℝ := max (2 * h - |(z : ℝ)|) 0
  let Z := ∑ z ∈ strip (2 * h), b z ^ 2
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hZ : (h : ℝ) ^ 3 ≤ Z := by
    let K := Finset.Icc (0 : ℤ) (h : ℤ)
    have hK : K.card = h + 1 := by
      dsimp [K]
      rw [Int.card_Icc]
      omega
    have hs : K ⊆ strip (2 * h) := by
      intro z hz
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hz
      apply Finset.mem_Icc.mpr
      push_cast
      omega
    calc
      _ ≤ ∑ _z ∈ K, (h : ℝ) ^ 2 := by
        rw [Finset.sum_const, hK, nsmul_eq_mul]
        push_cast
        nlinarith [sq_nonneg (h : ℝ)]
      _ ≤ ∑ z ∈ K, b z ^ 2 := Finset.sum_le_sum fun z hz => by
        obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hz
        have ha' : (0 : ℝ) ≤ z := by exact_mod_cast ha
        have hb' : (z : ℝ) ≤ h := by exact_mod_cast hb
        apply pow_le_pow_left₀ hpos.le _ 2
        exact le_max_of_le_left (by rw [abs_of_nonneg ha']; linarith)
      _ ≤ Z := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  have hZpos : 0 < Z := (pow_pos hpos 3).trans_le hZ
  have hb (z : ℤ) : 0 ≤ b z := le_max_right _ _
  let u (z : ℤ) := b z / Real.sqrt Z
  refine ⟨u, fun z => div_nonneg (hb z) (Real.sqrt_nonneg _), ?_, ?_, ?_⟩
  · intro z hz
    rw [strip_mem, not_le] at hz
    have ha : (2 : ℝ) * h < |(z : ℝ)| := by exact_mod_cast hz
    simp [u, b, max_eq_right (by linarith : 2 * (h : ℝ) - |(z : ℝ)| ≤ 0)]
  · simp only [u, div_pow, Real.sq_sqrt hZpos.le, ← Finset.sum_div]
    exact div_self hZpos.ne'
  · intro s _
    have point (z : ℤ) : (b (z + s) - b (z - s)) ^ 2 ≤ 4 * (s : ℝ) ^ 2 := by
      have hab := abs_max_sub_max_le_abs (2 * (h : ℝ) - |((z + s : ℤ) : ℝ)|)
        (2 * (h : ℝ) - |((z - s : ℤ) : ℝ)|) 0
      change |b (z + s) - b (z - s)| ≤ _ at hab
      have ht : |b (z + s) - b (z - s)| ≤ 2 * |(s : ℝ)| := hab.trans (by
        push_cast
        rw [abs_le]
        constructor <;> grind [abs_eq_max_neg])
      have := sq_le_sq' (by linarith [neg_abs_le (b (z + s) - b (z - s))])
        ((le_abs_self _).trans ht)
      nlinarith [sq_abs (s : ℝ)]
    have hd : 4 * (s : ℝ) ^ 2 / Z ≤ 4 * (s : ℝ) ^ 2 / (h : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hpos _) hZ
    calc
      _ ≤ ∑ _z ∈ strip (3 * h), 4 * (s : ℝ) ^ 2 / (h : ℝ) ^ 3 :=
        Finset.sum_le_sum fun z _ => by
          dsimp only [u]
          rw [← sub_div, div_pow, Real.sq_sqrt hZpos.le]
          exact (div_le_div_of_nonneg_right (point z) hZpos.le).trans hd
      _ = (6 * (h : ℝ) + 1) * (4 * s ^ (2 : ℕ) / (h : ℝ) ^ 3) := by
        simp only [Finset.sum_const, strip_card, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one]
        ring
      _ ≤ _ := by
        have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
        field_simp [hpos.ne']
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (s : ℝ))]

private lemma sum_sq_sub {ι : Type*} (I : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ I, (a i - b i) ^ 2 =
      (∑ i ∈ I, a i ^ 2) + (∑ i ∈ I, b i ^ 2) - 2 * ∑ i ∈ I, a i * b i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma prod_loss {ι : Type*} (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i ≤ 1)
    (I : Finset ι) : 1 - ∏ i ∈ I, r i ≤ ∑ i ∈ I, (1 - r i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hI := Finset.prod_le_one₀ (s := I) (fun j _ => hr j) (fun j _ => hr' j)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hr' i)) (sub_nonneg.mpr hI)]

-- The inner product of two product amplitudes factors over their coordinates. This bounds
-- the loss of overlap by the sum of the one-dimensional squared distances.
private lemma product_overlap {d : ℕ} (J : Finset ℤ) (a b : Fin d → ℤ → ℝ)
    (ha : ∀ i z, 0 ≤ a i z) (hb : ∀ i z, 0 ≤ b i z)
    (ha₁ : ∀ i, ∑ z ∈ J, a i z ^ 2 = 1) (hb₁ : ∀ i, ∑ z ∈ J, b i z ^ 2 = 1)
    (hgap : ∑ i, ∑ z ∈ J, (a i z - b i z) ^ 2 ≤ 1 / 12) :
    2 / 3 ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin d => J),
      min ((∏ i, a i (x i)) ^ 2) ((∏ i, b i (x i)) ^ 2) := by
  let r (i : Fin d) := ∑ z ∈ J, a i z * b i z
  have hr (i : Fin d) : 0 ≤ r i := Finset.sum_nonneg fun z _ => mul_nonneg (ha i z) (hb i z)
  have hsq i : ∑ z ∈ J, (a i z - b i z) ^ 2 = 2 * (1 - r i) := by
    rw [sum_sq_sub, ha₁, hb₁]
    dsimp [r]
    ring
  have hr' (i : Fin d) : r i ≤ 1 := by
    have := Finset.sum_nonneg (s := J) fun z _ => sq_nonneg (a i z - b i z)
    linarith [hsq i]
  simp only [hsq, ← Finset.mul_sum] at hgap
  let S := Fintype.piFinset (fun _ : Fin d => J)
  let A (x : Fin d → ℤ) := ∏ i, a i (x i)
  let B (x : Fin d → ℤ) := ∏ i, b i (x i)
  have hA : ∑ x ∈ S, A x ^ 2 = 1 := by
    simp only [A, S, ← Finset.prod_pow]
    rw [Finset.sum_prod_piFinset J (fun i z => a i z ^ 2)]
    simp [ha₁]
  have hB : ∑ x ∈ S, B x ^ 2 = 1 := by
    simp only [B, S, ← Finset.prod_pow]
    rw [Finset.sum_prod_piFinset J (fun i z => b i z ^ 2)]
    simp [hb₁]
  have hab : ∑ x ∈ S, A x * B x = ∏ i, r i := by
    simp only [A, B, S, ← Finset.prod_mul_distrib]
    exact Finset.sum_prod_piFinset J (fun i z => a i z * b i z)
  have hd : ∑ x ∈ S, (A x - B x) ^ 2 ≤ 1 / 12 := by
    rw [sum_sq_sub, hA, hB, hab]
    linarith [prod_loss r hr hr' Finset.univ]
  have hl : ∀ x, 3 / 8 * (A x ^ 2 + B x ^ 2) - (A x - B x) ^ 2 ≤
      min (A x ^ 2) (B x ^ 2) := fun x => le_min
    (by nlinarith [sq_nonneg (5 * B x - 8 * A x), sq_nonneg (A x)])
    (by nlinarith [sq_nonneg (5 * A x - 8 * B x), sq_nonneg (B x)])
  have H := Finset.sum_le_sum (s := S) (fun x _ => hl x)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hA, hB] at H
  change 2 / 3 ≤ ∑ x ∈ S, min (A x ^ 2) (B x ^ 2)
  linarith

private lemma grid_law (d h : ℕ) (hh : 0 < h) :
    ∃ p : (Fin d → ℤ) →₀ ℝ, (∀ x, 0 ≤ p x) ∧ avg p 1 = 1 ∧
      (∀ x, p x ≠ 0 → ∀ i, |x i| ≤ 2 * (h : ℤ)) ∧
      ∀ v : Fin d → ℤ, (∀ i, |v i| ≤ h) → 28 * (∑ i, (v i : ℝ) ^ 2) / h ^ 2 ≤ 1 / 12 →
        2 / 3 ≤ overlap (Equiv.addRight v) p := by
  classical
  obtain ⟨u, hu, hs, hm, hd⟩ := tent_window h hh
  let box (k : ℕ) := Fintype.piFinset fun _ : Fin d => strip k
  let F (x : Fin d → ℤ) := (∏ i, u (x i)) ^ 2
  have hF {x} (hx : F x ≠ 0) : x ∈ box (2 * h) := by
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_contra hi
    apply hx
    simpa only [F, sq_eq_zero_iff] using
      (Finset.prod_eq_zero (f := fun j => u (x j)) (Finset.mem_univ i) (hs _ hi))
  let p := Finsupp.onFinset (box (2 * h)) F fun _ => hF
  have hp (x : Fin d → ℤ) : p x = F x := rfl
  have hc x (hx : p x ≠ 0) (i : Fin d) : |x i| ≤ 2 * (h : ℤ) := by
    simpa using strip_mem.mp (Fintype.mem_piFinset.mp (hF hx) i)
  refine ⟨p, fun x => sq_nonneg _, ?_, hc, ?_⟩
  · rw [avg, Finsupp.sum_of_support_subset _ (s := box (2 * h))
      (fun x hx => hF (Finsupp.mem_support_iff.mp hx)) _ (by simp)]
    simp only [hp, Pi.one_apply, mul_one, F, box, ← Finset.prod_pow]
    rw [Finset.sum_prod_piFinset _ (fun (_ : Fin d) z => u z ^ 2)]
    simp [hm]
  · intro v hv hv'
    let a (i : Fin d) (z : ℤ) := u (z - v i)
    let b (i : Fin d) (z : ℤ) := u (z + v i)
    let J := strip (3 * h)
    have ha i : ∑ z ∈ J, a i z ^ 2 = 1 := by
      simpa only [a, sub_eq_add_neg] using
        (shifted_square_sum u hs (s := -v i) (by simpa using hv i)).trans hm
    have hb i : ∑ z ∈ J, b i z ^ 2 = 1 := (shifted_square_sum u hs (hv i)).trans hm
    have hgap : ∑ i, ∑ z ∈ J, (a i z - b i z) ^ 2 ≤ 1 / 12 := by
      have hi i : ∑ z ∈ J, (a i z - b i z) ^ 2 ≤ 28 * (v i : ℝ) ^ 2 / h ^ 2 := by
        simpa only [a, b, sub_sq_comm (u (_ + v i))] using hd (v i) (hv i)
      exact (Finset.sum_le_sum fun i _ => hi i).trans (by
        rwa [← Finset.sum_div, ← Finset.mul_sum])
    have H := product_overlap J a b (fun i z => hu _) (fun i z => hu _) ha hb hgap
    let e := Equiv.addRight v
    let m := p.equivMapDomain e ⊓ p.equivMapDomain e.symm
    have hmx (x : Fin d → ℤ) :
        m x = min ((∏ i, a i (x i)) ^ 2) ((∏ i, b i (x i)) ^ 2) := by
      change min (F (x - v)) (F (x + v)) = _
      rfl
    have hmS : m.support ⊆ box (3 * h) := by
      intro x hx
      have hm0 := Finsupp.mem_support_iff.mp hx
      have hx' : p (x - v) ≠ 0 := by
        intro he
        apply hm0
        change min (p (x - v)) (p (x + v)) = 0
        rw [he]
        exact min_eq_left (sq_nonneg _)
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_Icc.mpr
      obtain ⟨hl, hr⟩ := abs_le.mp (hc _ hx' i)
      obtain ⟨hl', hr'⟩ := abs_le.mp (hv i)
      simp only [Pi.sub_apply] at hl hr
      push_cast
      omega
    change 2 / 3 ≤ avg m 1
    rw [avg, Finsupp.sum_of_support_subset _ hmS _ (by simp)]
    simpa only [hmx, Pi.one_apply, mul_one] using H

private lemma law_abs_le {p : α →₀ ℝ} (L : Law p) (f : α → ℝ) (B : ℝ)
    (hf : ∀ x, p x ≠ 0 → |f x| ≤ B) : |L.mean f| ≤ B := by
  have hu := L.positive (B • 1 - f) (fun x hx => by
    change 0 ≤ B * 1 - f x
    linarith [(abs_le.mp (hf x hx)).2])
  have hl := L.positive (B • 1 + f) (fun x hx => by
    change 0 ≤ B * 1 + f x
    linarith [(abs_le.mp (hf x hx)).1])
  simp only [map_sub, map_add, map_smul, L.unit_mass, smul_eq_mul, mul_one] at hu hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma rounded_energy {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) :
    ∑ i, (⌊(n : ℝ) * a i⌋ : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ ∑ i, (2 * (n : ℝ) ^ 2 * (a i) ^ 2 + 2) := Finset.sum_le_sum fun i _ => by
      let t := (n : ℝ) * a i
      have h₁ : 0 ≤ t - ⌊t⌋ := sub_nonneg.mpr (Int.floor_le t)
      have h₂ : t - ⌊t⌋ ≤ 1 := by linarith [Int.lt_floor_add_one t]
      have hsq := sq_le_sq₀ h₁ zero_le_one |>.mpr h₂
      change (⌊t⌋ : ℝ) ^ 2 ≤ _
      have he : 2 * (n : ℝ) ^ 2 * a i ^ 2 = 2 * t ^ 2 := by dsimp [t]; ring
      rw [he]
      nlinarith [sq_nonneg (2 * t - ⌊t⌋)]
    _ = (2 * (n : ℝ) ^ 2) * (∑ i, a i ^ 2) + 2 * n := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm (2 : ℝ) (n : ℝ)]
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h1)]

-- Scale the entries by n before rounding. Each row then incurs at most n units of error,
-- and both the initial and final coordinate expectations lie between -200n and 200n.
private lemma bounded_signing {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ColumnAdmissible A) :
    ∃ s : Fin n → Fin 2, ‖A.mulVec (fun j => signValue (s j))‖ ≤ 1201 := by
  classical
  let h := 100 * n
  let g (j i : Fin n) := ⌊(n : ℝ) * A i j⌋
  let e (j : Fin n) := Equiv.addRight (g j)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < h := Nat.mul_pos (by decide) hn
  obtain ⟨p, hp, hm, hsupp, hov⟩ := grid_law n h hh
  have hnorm j : ∑ i, (g j i : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 :=
    rounded_energy hn (fun i => A i j) (hA j)
  have hgood j : 2 / 3 ≤ overlap (e j) p := by
    apply hov
    · intro i
      have hi := Finset.single_le_sum (f := fun k => (g j k : ℝ) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      have hi' : |(g j i : ℝ)| ≤ (100 : ℝ) * n := by
        apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
        rw [sq_abs]
        nlinarith [hi.trans (hnorm j), sq_nonneg (n : ℝ)]
      exact_mod_cast hi'
    · change 28 * _ / ((100 * n : ℕ) : ℝ) ^ 2 ≤ 1 / 12
      push_cast
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [hnorm j, sq_nonneg (n : ℝ)]
  obtain ⟨s, L, hL⟩ := balance e p hp hm (fun i j x => add_right_comm x (g j) (g i)) hgood
  refine ⟨s, (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_⟩
  let f (x : Fin n → ℤ) : ℝ := x i
  have hf x (hx : p x ≠ 0) : |f x| ≤ 2 * (h : ℝ) := by
    dsimp only [f]
    exact_mod_cast hsupp x hx i
  have h₁ := law_abs_le L f _ hf
  have h₂ : |avg p f| ≤ 2 * (h : ℝ) := law_abs_le (initialLaw p hp hm) f _ hf
  have h₃ := hL f (fun j => (g j i : ℝ) / 3) (fun j x => by
    change ((x i + g j i : ℤ) : ℝ) = _ + _
    push_cast
    dsimp [f]
    ring)
  have heq : ∑ j, signValue (s j) * (g j i : ℝ) = 3 * (L.mean f - avg p f) := by
    rw [h₃, add_sub_cancel_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hg : |∑ j, signValue (s j) * (g j i : ℝ)| ≤ 12 * (h : ℝ) := by
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith [abs_sub (L.mean f) (avg p f)]
  let err (j : Fin n) := (n : ℝ) * A i j - g j i
  have herr j : |err j| ≤ 1 := by
    let t := (n : ℝ) * A i j
    change |t - ⌊t⌋| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using (Int.lt_floor_add_one t).le)
  have hb : |∑ j, signValue (s j) * err j| ≤ n := calc
    _ ≤ ∑ j, |signValue (s j) * err j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
      simpa only [abs_mul, abs_signValue, one_mul] using herr j
    _ = _ := by simp
  have he : (n : ℝ) * A.mulVec (fun j => signValue (s j)) i =
      (∑ j, signValue (s j) * (g j i : ℝ)) + ∑ j, signValue (s j) * err j := by
    rw [← Finset.sum_add_distrib]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp [err]; ring
  have hrow := (abs_add_le _ _).trans (add_le_add hg hb)
  rw [← he, abs_mul, abs_of_pos hnR] at hrow
  rw [Real.norm_eq_abs]
  apply (mul_le_mul_iff_right₀ hnR).mp
  push_cast [h] at hrow
  linarith

end

/-- **Constant upper bound for the Komlós constant.** The Komlós constant is at most `1201`:
for every integer $n \ge 1$ and every real $n \times n$ matrix $A$ whose columns all have
Euclidean norm at most $1$, there are signs $\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$
such that $\|A\varepsilon\|_\infty \le 1201$.

Credit: follows Sankeerth Rao Karingula and Shachar Lovett, *An elementary proof of the Komlós
conjecture*, arXiv:2609.20979v2 (22 September 2026), Sections 3–4, which names the proof of
S. Guo, E. X. Fang, and J. Lu (*Vector balancing via directional total variation*,
arXiv:2609.11189, 2026; credited by its authors to the Odin Automatic AI Research Agent) as its
starting point. The constant `1201` is larger than the paper's `36` because this formalization uses
a simpler discrete variant, which rounds to an integer grid instead of using the paper's continuous
product density. -/
public theorem komlosConstant_le_1201 : komlosConstant ≤ ENNReal.ofReal 1201 := by
  rw [komlosConstant_le_iff]
  intro n hn
  rw [dimensionConstant_le_iff]
  intro A hA
  obtain ⟨s, hs⟩ := bounded_signing (by omega) A hA
  exact (discrepancy_le_signing A s).trans (ENNReal.ofReal_le_ofReal hs)

/-- **Rectangular `m × n` Komlós signing bound of `1201`.** For all natural numbers $m$ and $n$
and every real $m \times n$ matrix $A$ whose columns lie in the closed Euclidean unit ball
($\sum_{i=1}^m A_{ij}^2 \le 1$ for every $j$), there exist signs
$s_1, \dots, s_n \in \{-1, 1\}$ such that $\|As\|_\infty \le 1201$.

Credit: follows Sankeerth Rao Karingula and Shachar Lovett, *An elementary proof of the Komlós
conjecture*, arXiv:2609.20979v2 (22 September 2026), Theorem 1.2 and Sections 3–4 (naming the
proof of S. Guo, E. X. Fang, and J. Lu, arXiv:2609.11189, 2026, as its starting point). The
constant `1201` is larger than the paper's `36` because this formalization uses a simpler discrete
variant, which rounds to an integer grid instead of using the paper's continuous product density. -/
public theorem komlos_signing_1201 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ColumnAdmissible A) :
    ∃ s : Fin n → Fin 2, ‖A.mulVec (fun j => signValue (s j))‖ ≤ 1201 := by
  let N := max 1 (max m n)
  have hm : m ≤ N := (le_max_left m n).trans (le_max_right 1 (max m n))
  have hn : n ≤ N := (le_max_right m n).trans (le_max_right 1 (max m n))
  let row := Fin.castLEEmb hm
  let col := Fin.castLEEmb hn
  have outside {k : ℕ} (hk : k ≤ N) {i : Fin N}
      (hi : i ∉ Set.range (Fin.castLEEmb hk)) : ¬ (i : ℕ) < k := by
    intro hik
    exact hi ⟨⟨i, hik⟩, Fin.ext rfl⟩
  let B : Matrix (Fin N) (Fin N) ℝ := fun i j =>
    if hj : (j : ℕ) < n then
      if hi : (i : ℕ) < m then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0
  have hB : ColumnAdmissible B := by
    intro j
    by_cases hj : (j : ℕ) < n
    · calc
        ∑ i, (B i j) ^ 2 = ∑ i : Fin m, (A i ⟨j, hj⟩) ^ 2 := by
          symm
          apply Fintype.sum_of_injective row row.injective
          · intro i hi
            simp [B, hj, outside hm hi]
          · intro i
            simp [B, hj, row, i.isLt]
        _ ≤ 1 := hA ⟨j, hj⟩
    · simp [B, hj]
  have hdisc := (dimensionConstant_le_iff N _).mp
    ((komlosConstant_le_iff _).mp komlosConstant_le_1201 N (le_max_left _ _)) B hB
  obtain ⟨x, hx⟩ := (discrepancy_le_iff B _).mp hdisc
  have hxn : ‖B.mulVec (fun j => signValue (x j))‖ ≤ 1201 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hx
  refine ⟨fun j => x (col j), (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_⟩
  have hsum : A.mulVec (fun j => signValue (x (col j))) i =
      B.mulVec (fun j => signValue (x j)) (row i) := by
    simp only [Matrix.mulVec, dotProduct]
    apply Fintype.sum_of_injective col col.injective
    · intro j hj
      simp [B, outside hn hj]
    · intro j
      simp [B, row, col, i.isLt, j.isLt]
  rw [hsum]
  exact (norm_le_pi_norm (B.mulVec (fun j => signValue (x j))) (row i)).trans hxn

/-- **Uniform discrepancy bound for vectors in the Euclidean unit ball.** The existential
rectangular formulation `UniformRectangularBound` holds: there is a real constant $C > 0$ such
that for all natural numbers $n$ and $d$ and all vectors $v_1, \dots, v_n \in \mathbb{R}^d$
with $\|v_i\|_2 \le 1$, there exist signs $\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$
with $\left|\sum_{i=1}^n \varepsilon_i v_{ij}\right| \le C$ for every coordinate index $j$.

Derived from finiteness of `komlosConstant` (`komlosConstant_le_1201`) via
`constantFormulationEquivalence_holds` (which uses finiteness and does not preserve the numerical
constant; for the explicit constant $C = 1201$ on arbitrary $m \times n$ matrices, see
`komlos_signing_1201`).
Credit: Sankeerth Rao Karingula and Shachar Lovett, arXiv:2609.20979v2 (22 September 2026),
Sections 3–4 (naming the proof of S. Guo, E. X. Fang, and J. Lu, arXiv:2609.11189, 2026, as its
starting point); the constant `1201` in `komlosConstant_le_1201` and `komlos_signing_1201` is
larger than the paper's `36` because this formalization uses a simpler discrete variant, which
rounds to an integer grid instead of using the paper's continuous product density. -/
public theorem uniformRectangularBound_holds : UniformRectangularBound :=
  constantFormulationEquivalence_holds.mpr
    (komlosConstant_le_1201.trans_lt ENNReal.ofReal_lt_top)

/-- **Bansal–Jiang bound for the Komlós problem.** There are a real constant $c > 0$, a natural
number $p$ and a natural number $N \ge 3$ such that for every natural number $n \ge N$, the
Komlós constant in dimension $n$ is at most $c (\log n)^{1/4} (\log \log n)^p$, where $\log$ is
the natural logarithm.

Source: BJ2025, arXiv2508.03961, abstract and Theorem `thm:Komlos`. -/
public theorem bansalJiang2025QuarterLogUpperBound_holds : bansalJiang2025QuarterLogUpperBound := by
  refine ⟨1201, by norm_num, 0, max 3 ⌈Real.exp 1⌉₊, le_max_left _ _, ?_⟩
  intro n hn
  have hn' : 3 ≤ n := (le_max_left _ _).trans hn
  have hexp : Real.exp 1 ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 ⌈Real.exp 1⌉₊).trans hn)
  have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by positivity)).mpr hexp
  have hroot := Real.one_le_rpow hlog (by norm_num : 0 ≤ (1 / 4 : ℝ))
  have hdim := (komlosConstant_le_iff _).mp komlosConstant_le_1201 n (by omega)
  refine hdim.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [pow_zero, mul_one]
  linarith

/-- **Bansal–Jiang improvement on Banaszczyk's Komlós bound.** For every real $\varepsilon > 0$
there is a natural number $N \ge 3$ such that for every natural number $n \ge N$, the Komlós
constant in dimension $n$ is at most $\varepsilon \sqrt{\log n}$, where $\log$ is the natural
logarithm. In other words, the Komlós constant in dimension $n$ is $o(\sqrt{\log n})$.

Source: BJ2025, arXiv2508.03961, the improvement reported in its abstract. -/
public theorem bansalJiang2025LittleSqrtLogUpperBound_holds :
  bansalJiang2025LittleSqrtLogUpperBound := by
  intro ε hε
  let r := (1201 / ε) ^ 2
  refine ⟨max 3 ⌈Real.exp r⌉₊, le_max_left _ _, fun n hn => ?_⟩
  obtain ⟨hn₃, hnexp⟩ := max_le_iff.mp hn
  have hexp : Real.exp r ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hnexp)
  have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hexp)).mpr hexp
  have hs : 1201 / ε ≤ Real.sqrt (Real.log n) :=
    (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hlog)).mpr hlog
  exact ((komlosConstant_le_iff _).mp komlosConstant_le_1201 n (by omega)).trans
    (ENNReal.ofReal_le_ofReal ((div_le_iff₀' hε).mp hs))

end KomlosDiscrepancyWanted
