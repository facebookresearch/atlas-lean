/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.NumberTheory.ContinuedFractions.CommonPrefix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.LinearCombination

/-!
# The $n$-Markoff spectrum is closed

Theorem `MetaMathlibExt.isClosed_nMarkoffSpectrum` shows that for every $n \ge 1$ the
$n$-Markoff spectrum $M_n$ is a closed subset of $\mathbb{R}$.

The proof moves a nearly maximizing pair $(s, t)$ to $(1, 0)$ by a unimodular change of
variables. This replaces the weight $\gcd(t, n)$ by $\gcd(cs + dt, n)$, which depends only on
$(c, d)$ modulo $n$, and a translation puts the first point in $[0, 1]$. For a sequence in
$M_n$, a pigeonhole argument fixes the weight and compactness gives a convergent subsequence of
normalized pairs. The limit pair is irrational and distinct, and its approximability is the
limit of the sequence.

## References

* Brandon Dong, Soren Dupont, Evan M. O’Dorney, and W. Theo Waitkus,
  *Raney Transducers and the Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025),
  Article A47, Proposition 11.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology

section Helpers

-- The weight `gcd(c s + d t, n)` after a unimodular change of variables.
private def wt (n : ℕ) (c d : ℤ) (q : ℤ × ℤ) : ℕ :=
  Int.gcd (c * q.1 + d * q.2) n

private noncomputable def term (w : ℤ × ℤ → ℕ) (x y : ℝ) (q : ℤ × ℤ) : ℝ :=
  (w q : ℝ) * |x - y| / (|(q.1 : ℝ) - q.2 * x| * |(q.1 : ℝ) - q.2 * y|)

private noncomputable def supTerm (w : ℤ × ℤ → ℕ) (x y : ℝ) : EReal :=
  ⨆ q : {q : ℤ × ℤ // q ≠ 0}, ((term w x y q : ℝ) : EReal)

private theorem markoff_eq_supTerm (n : ℕ) (x y : ℝ) :
    nMarkoffApproximability n x y = supTerm (wt n 0 1) x y := by
  simp only [nMarkoffApproximability, supTerm, term, wt, zero_mul, one_mul, zero_add]

private theorem term_le_supTerm (w : ℤ × ℤ → ℕ) (x y : ℝ) {q : ℤ × ℤ} (hq : q ≠ 0) :
    ((term w x y q : ℝ) : EReal) ≤ supTerm w x y :=
  le_iSup (fun q : {q : ℤ × ℤ // q ≠ 0} => ((term w x y q : ℝ) : EReal)) ⟨q, hq⟩

private theorem term_le_of_supTerm_eq {w : ℤ × ℤ → ℕ} {x y α : ℝ} (h : supTerm w x y = α)
    {q : ℤ × ℤ} (hq : q ≠ 0) : term w x y q ≤ α :=
  EReal.coe_le_coe_iff.mp (h ▸ term_le_supTerm w x y hq)

private theorem term_one_zero (w : ℤ × ℤ → ℕ) (x y : ℝ) :
    term w x y (1, 0) = w (1, 0) * |x - y| := by
  simp [term]

private theorem term_comm (w : ℤ × ℤ → ℕ) (x y : ℝ) (q : ℤ × ℤ) :
    term w x y q = term w y x q := by
  simp only [term, abs_sub_comm x y, mul_comm |(q.1 : ℝ) - q.2 * x|]

private theorem sub_mul_ne_zero {x : ℝ} (hx : Irrational x) {q : ℤ × ℤ} (hq : q ≠ 0) :
    (q.1 : ℝ) - q.2 * x ≠ 0 := by
  refine sub_ne_zero.mpr ?_
  by_cases ht : q.2 = 0
  · intro h
    have hs : (q.1 : ℝ) = 0 := by simpa [ht] using h
    exact hq (Prod.ext (by exact_mod_cast hs) ht)
  · exact ((irrational_intCast_mul_iff.mpr ⟨ht, hx⟩).ne_int _).symm

private theorem wt_pos {n : ℕ} (hn : n ≠ 0) (c d : ℤ) (q : ℤ × ℤ) : 0 < wt n c d q :=
  Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hn)

private theorem wt_congr {n : ℕ} {c d c' d' : ℤ} (hc : (c : ZMod n) = c')
    (hd : (d : ZMod n) = d') : wt n c d = wt n c' d' := by
  funext q
  have h : ((c * q.1 + d * q.2 : ℤ) : ZMod n) = ((c' * q.1 + d' * q.2 : ℤ) : ZMod n) := by
    push_cast
    rw [hc, hd]
  rw [ZMod.intCast_eq_intCast_iff'] at h
  simp only [wt]
  rw [← Int.gcd_emod, h, Int.gcd_emod]

private theorem mob_sub {a b c d : ℤ} (hdet : a * d - b * c = 1) {x y : ℝ}
    (hx : (c : ℝ) * x + d ≠ 0) (hy : (c : ℝ) * y + d ≠ 0) :
    (a * x + b) / (c * x + d) - (a * y + b) / (c * y + d) =
      (x - y) / ((c * x + d) * (c * y + d)) := by
  have h : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  rw [div_sub_div _ _ hx hy]
  congr 1
  linear_combination (x - y) * h

private theorem mob_lin {a b c d : ℤ} (hdet : a * d - b * c = 1) {x : ℝ}
    (hx : (c : ℝ) * x + d ≠ 0) (s t : ℤ) :
    ((a * s + b * t : ℤ) : ℝ) - ((c * s + d * t : ℤ) : ℝ) * ((a * x + b) / (c * x + d)) =
      (s - t * x) / (c * x + d) := by
  have h : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  push_cast
  field_simp
  linear_combination (s - t * x) * h

private theorem term_mobius (n : ℕ) {a b c d : ℤ} (hdet : a * d - b * c = 1) {x y : ℝ}
    (hx : (c : ℝ) * x + d ≠ 0) (hy : (c : ℝ) * y + d ≠ 0) (s t : ℤ) :
    term (wt n 0 1) ((a * x + b) / (c * x + d)) ((a * y + b) / (c * y + d))
        (a * s + b * t, c * s + d * t) = term (wt n c d) x y (s, t) := by
  simp only [term, wt, zero_mul, one_mul, zero_add]
  rw [mob_lin hdet hx, mob_lin hdet hy, mob_sub hdet hx hy, abs_div, abs_div, abs_div, abs_mul,
    div_mul_div_comm, mul_div_assoc,
    div_div_div_cancel_right₀ (mul_pos (abs_pos.mpr hx) (abs_pos.mpr hy)).ne']
  ring

private theorem supTerm_mobius (n : ℕ) {a b c d : ℤ} (hdet : a * d - b * c = 1) {x y : ℝ}
    (hx : (c : ℝ) * x + d ≠ 0) (hy : (c : ℝ) * y + d ≠ 0) :
    nMarkoffApproximability n ((a * x + b) / (c * x + d)) ((a * y + b) / (c * y + d)) =
      supTerm (wt n c d) x y := by
  rw [markoff_eq_supTerm]
  apply le_antisymm
  · refine iSup_le fun p => ?_
    obtain ⟨⟨s, t⟩, hp⟩ := p
    have hq : (d * s - b * t, a * t - c * s) ≠ (0 : ℤ × ℤ) := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h
      exact hp (Prod.mk_eq_zero.mpr ⟨by linear_combination a * h1 + b * h2 - s * hdet,
        by linear_combination c * h1 + d * h2 - t * hdet⟩)
    have hL : (a * (d * s - b * t) + b * (a * t - c * s),
        c * (d * s - b * t) + d * (a * t - c * s)) = (s, t) :=
      Prod.ext (by linear_combination s * hdet) (by linear_combination t * hdet)
    have h := term_mobius n hdet hx hy (d * s - b * t) (a * t - c * s)
    rw [hL] at h
    change ((term _ _ _ (s, t) : ℝ) : EReal) ≤ _
    rw [h]
    exact term_le_supTerm _ _ _ hq
  · refine iSup_le fun p => ?_
    obtain ⟨⟨s, t⟩, hq⟩ := p
    have hp : (a * s + b * t, c * s + d * t) ≠ (0 : ℤ × ℤ) := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h
      exact hq (Prod.mk_eq_zero.mpr ⟨by linear_combination d * h1 - b * h2 - s * hdet,
        by linear_combination a * h2 - c * h1 - t * hdet⟩)
    change ((term _ _ _ (s, t) : ℝ) : EReal) ≤ _
    rw [← term_mobius n hdet hx hy s t]
    exact term_le_supTerm _ _ _ hp

private theorem mob_den_ne {c d : ℤ} (hcd : (c, d) ≠ (0 : ℤ × ℤ)) {x : ℝ} (hx : Irrational x) :
    (c : ℝ) * x + d ≠ 0 := by
  have hq : (d, -c) ≠ (0 : ℤ × ℤ) := by
    intro h
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h
    exact hcd (Prod.mk_eq_zero.mpr ⟨by omega, h1⟩)
  refine fun h0 => sub_mul_ne_zero hx hq ?_
  push_cast
  linear_combination h0

private theorem irrational_of_mob {a b c d : ℤ} {x : ℝ}
    (h : Irrational ((a * x + b) / (c * x + d))) : Irrational x := by
  rintro ⟨r, rfl⟩
  exact h ⟨(a * r + b) / (c * r + d), by push_cast; ring⟩

private theorem irrational_mob {a b c d : ℤ} (hdet : a * d - b * c = 1) {x : ℝ}
    (hx : Irrational x) (hden : (c : ℝ) * x + d ≠ 0) :
    Irrational ((a * x + b) / (c * x + d)) := by
  have h : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  have h1 : (a : ℝ) - c * ((a * x + b) / (c * x + d)) = 1 / (c * x + d) := by
    field_simp
    linear_combination h
  have h2 : (d : ℝ) * ((a * x + b) / (c * x + d)) - b = x / (c * x + d) := by
    rw [eq_div_iff hden, sub_mul, mul_assoc, div_mul_cancel₀ _ hden]
    linear_combination x * h
  rintro ⟨r, hr⟩
  apply hx
  refine ⟨(d * r - b) / (a - c * r), ?_⟩
  push_cast
  rw [hr, h1, h2, div_div_div_cancel_right₀ hden, div_one]

private theorem mob_inv {a b c d : ℤ} (hdet : a * d - b * c = 1) {x : ℝ}
    (hx : (a : ℝ) - c * x ≠ 0) :
    (c : ℝ) * ((d * x - b) / (a - c * x)) + d = 1 / (a - c * x) ∧
      (a * ((d * x - b) / (a - c * x)) + b) / (c * ((d * x - b) / (a - c * x)) + d) = x := by
  have h : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  have h1 : (c : ℝ) * ((d * x - b) / (a - c * x)) + d = 1 / (a - c * x) := by
    field_simp
    linear_combination h
  have h3 : (a : ℝ) * ((d * x - b) / (a - c * x)) + b = x / (a - c * x) := by
    rw [eq_div_iff hx, add_mul, mul_assoc, div_mul_cancel₀ _ hx]
    linear_combination x * h
  refine ⟨h1, ?_⟩
  rw [h1, h3, div_div_div_cancel_right₀ hx, div_one]

-- Dirichlet's theorem gives a term at least `1 / 2`.
private theorem exists_term_ge_half {n : ℕ} (hn : n ≠ 0) {x y : ℝ} (hx : Irrational x)
    (hy : Irrational y) (hne : x ≠ y) :
    ∃ q : ℤ × ℤ, q ≠ 0 ∧ 1 / 2 ≤ term (wt n 0 1) x y q := by
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  by_cases h1 : 1 ≤ |x - y|
  · refine ⟨(1, 0), by simp, ?_⟩
    rw [term_one_zero]
    simp only [wt, mul_one, mul_zero, zero_add, Int.gcd_zero_left, Int.natAbs_natCast]
    nlinarith
  · have h1' : |x - y| < 1 := not_le.mp h1
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊1 / |x - y|⌋₊ := ⟨_, rfl⟩
    have hN1 : 1 ≤ N := hN ▸ Nat.le_floor (by
      rw [Nat.cast_one, le_div_iff₀ hd]
      linarith)
    have hNlt : 1 / |x - y| < N + 1 := hN ▸ Nat.lt_floor_add_one _
    have hNle : (N : ℝ) ≤ 1 / |x - y| := hN ▸ Nat.floor_le (by positivity)
    obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le x (by omega : 0 < N)
    have hq : (j, k) ≠ (0 : ℤ × ℤ) := fun h => hk0.ne' (Prod.mk_eq_zero.mp h).2
    refine ⟨(j, k), hq, ?_⟩
    have hX0 : 0 < |(j : ℝ) - k * x| := abs_pos.mpr (sub_mul_ne_zero hx hq)
    have hY0 : 0 < |(j : ℝ) - k * y| := abs_pos.mpr (sub_mul_ne_zero hy hq)
    have hXle : |(j : ℝ) - k * x| ≤ 1 / (N + 1) := by
      rw [abs_sub_comm]
      exact hjk
    have hNpos : (0 : ℝ) < N + 1 := by positivity
    have hXd : 1 / ((N : ℝ) + 1) < |x - y| := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hd] at hNlt
      linarith
    have hNd : (N : ℝ) * |x - y| ≤ 1 := by
      rw [le_div_iff₀ hd] at hNle
      exact hNle
    have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hinv : 1 / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hNpos]
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hY : |(j : ℝ) - k * y| ≤ 2 := by
      calc
        |(j : ℝ) - k * y| = |((j : ℝ) - k * x) + k * (x - y)| := by ring_nf
        _ ≤ |(j : ℝ) - k * x| + |(k : ℝ) * (x - y)| := abs_add_le _ _
        _ = |(j : ℝ) - k * x| + k * |x - y| := by rw [abs_mul, abs_of_pos hk0']
        _ ≤ 1 + 1 := by
          gcongr
          · exact hXle.trans hinv
          · exact (mul_le_mul_of_nonneg_right hkN' hd.le).trans hNd
        _ = 2 := by norm_num
    simp only [term, wt, zero_mul, one_mul, zero_add]
    rw [le_div_iff₀ (mul_pos hX0 hY0)]
    have hG : (1 : ℝ) ≤ Int.gcd k n := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hn)
    have hXY : |(j : ℝ) - k * x| * |(j : ℝ) - k * y| ≤ |x - y| * 2 :=
      mul_le_mul (hXle.trans hXd.le) hY hY0.le hd.le
    have hGd : |x - y| ≤ (Int.gcd k n : ℝ) * |x - y| := le_mul_of_one_le_left hd.le hG
    linarith

-- Passing to the primitive vector does not decrease the term.
private theorem term_le_term_div {n : ℕ} (hn : n ≠ 0) {x y : ℝ} (hx : Irrational x)
    (hy : Irrational y) {g : ℕ} (hg : 0 < g) {s t : ℤ} (hst : (s, t) ≠ (0 : ℤ × ℤ)) :
    term (wt n 0 1) x y (g * s, g * t) ≤ term (wt n 0 1) x y (s, t) := by
  have hX : 0 < |(s : ℝ) - t * x| := abs_pos.mpr (sub_mul_ne_zero hx hst)
  have hY : 0 < |(s : ℝ) - t * y| := abs_pos.mpr (sub_mul_ne_zero hy hst)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hscale (z : ℝ) : |(((g : ℤ) * s : ℤ) : ℝ) - (((g : ℤ) * t : ℤ) : ℝ) * z| =
      g * |(s : ℝ) - t * z| := by
    rw [show (((g : ℤ) * s : ℤ) : ℝ) - (((g : ℤ) * t : ℤ) : ℝ) * z =
      (g : ℝ) * ((s : ℝ) - t * z) by push_cast; ring, abs_mul, Nat.abs_cast]
  have hgcd : (Int.gcd ((g : ℤ) * t) n : ℝ) ≤ g * g * Int.gcd t n := by
    have h1 : Int.gcd ((g : ℤ) * t) n ∣ Int.gcd ((g : ℤ) * t) ((g : ℤ) * n) :=
      Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (Int.gcd_dvd_left _ _)
        ((Int.gcd_dvd_right _ _).trans (dvd_mul_left _ _)))
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at h1
    have h2 : (Int.gcd ((g : ℤ) * t) n : ℝ) ≤ g * Int.gcd t n := by
      exact_mod_cast Nat.le_of_dvd
        (Nat.mul_pos hg (Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hn))) h1
    have h3 : (g : ℝ) * Int.gcd t n ≤ g * g * Int.gcd t n := by
      have : (0 : ℝ) ≤ Int.gcd t n := Nat.cast_nonneg _
      nlinarith
    exact h2.trans h3
  simp only [term, wt, zero_mul, one_mul, zero_add]
  rw [hscale x, hscale y, div_le_div_iff₀ (mul_pos (mul_pos hg0 hX) (mul_pos hg0 hY))
    (mul_pos hX hY)]
  have hA : 0 ≤ |x - y| := abs_nonneg _
  calc
    (Int.gcd ((g : ℤ) * t) n : ℝ) * |x - y| * (|(s : ℝ) - t * x| * |(s : ℝ) - t * y|) ≤
        (g * g * Int.gcd t n) * |x - y| * (|(s : ℝ) - t * x| * |(s : ℝ) - t * y|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgcd hA) (by positivity)
    _ = _ := by ring

-- A unimodular change of variables moves a nearly maximizing pair to `(1, 0)`.
private theorem normalize {n : ℕ} (hn : n ≠ 0) {ξ ξ' : ℝ} (hξ : Irrational ξ)
    (hξ' : Irrational ξ') {α : ℝ} (hα : nMarkoffApproximability n ξ ξ' = α) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ a b c d : ℤ, ∃ η η' : ℝ, a * d - b * c = 1 ∧ Irrational η ∧ Irrational η' ∧
      η ∈ Set.Icc (0 : ℝ) 1 ∧ supTerm (wt n c d) η η' = α ∧
      α - ε < term (wt n c d) η η' (1, 0) := by
  have hα' := hα
  rw [markoff_eq_supTerm] at hα'
  obtain ⟨⟨⟨s, t⟩, hst⟩, hlt⟩ :
      ∃ q : {q : ℤ × ℤ // q ≠ 0}, ((α - ε : ℝ) : EReal) < term (wt n 0 1) ξ ξ' q := by
    apply lt_iSup_iff.mp
    change _ < supTerm _ _ _
    rw [hα']
    exact_mod_cast (by linarith : α - ε < α)
  replace hlt : α - ε < term (wt n 0 1) ξ ξ' (s, t) := EReal.coe_lt_coe_iff.mp hlt
  obtain ⟨g, hg⟩ : ∃ g, g = Int.gcd s t := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    refine Int.gcd_pos_iff.mpr ?_
    by_contra h
    simp only [ne_eq, not_or, not_not] at h
    exact hst (Prod.mk_eq_zero.mpr h)
  obtain ⟨s0, hs0⟩ := Int.gcd_dvd_left s t
  obtain ⟨t0, ht0⟩ := Int.gcd_dvd_right s t
  rw [← hg] at hs0 ht0
  have hcop : Int.gcd s0 t0 = 1 := by
    have h := Int.gcd_mul_left (g : ℤ) s0 t0
    rw [← hs0, ← ht0, ← hg, Int.natAbs_natCast] at h
    exact Nat.eq_of_mul_eq_mul_left hg0 (h.symm.trans (mul_one g).symm)
  have hst0 : (s0, t0) ≠ (0 : ℤ × ℤ) := by
    intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h
    simp at hcop
  rw [hs0, ht0] at hlt
  have hprim := hlt.trans_le (term_le_term_div hn hξ hξ' hg0 hst0)
  have hbez := Int.gcd_eq_gcd_ab s0 t0
  rw [hcop, Nat.cast_one] at hbez
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℤ, d0 = Int.gcdA s0 t0 := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℤ, b0 = -Int.gcdB s0 t0 := ⟨_, rfl⟩
  have hdet0 : s0 * d0 - b0 * t0 = 1 := by
    rw [hd0, hb0]
    linear_combination -hbez
  have hac : (s0 : ℝ) - t0 * ξ ≠ 0 := sub_mul_ne_zero hξ hst0
  have hac' : (s0 : ℝ) - t0 * ξ' ≠ 0 := sub_mul_ne_zero hξ' hst0
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊((d0 : ℝ) * ξ - b0) / (s0 - t0 * ξ)⌋ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = b0 + k * s0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = d0 + k * t0 := ⟨_, rfl⟩
  have hdet : s0 * d - b * t0 = 1 := by
    rw [hb, hd]
    linear_combination hdet0
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (d * ξ - b) / (s0 - t0 * ξ) := ⟨_, rfl⟩
  obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = (d * ξ' - b) / (s0 - t0 * ξ') := ⟨_, rfl⟩
  obtain ⟨hD, hmob⟩ := mob_inv hdet hac
  obtain ⟨hD', hmob'⟩ := mob_inv hdet hac'
  rw [← hη] at hD hmob
  rw [← hη'] at hD' hmob'
  have hDne : (t0 : ℝ) * η + d ≠ 0 := hD ▸ one_div_ne_zero hac
  have hDne' : (t0 : ℝ) * η' + d ≠ 0 := hD' ▸ one_div_ne_zero hac'
  have hfract : η = Int.fract (((d0 : ℝ) * ξ - b0) / (s0 - t0 * ξ)) := by
    rw [Int.fract, ← hk, hη, hb, hd]
    push_cast
    field_simp
    ring
  refine ⟨s0, b, t0, d, η, η', hdet,
    irrational_of_mob (a := s0) (b := b) (c := t0) (d := d) (by rw [hmob]; exact hξ),
    irrational_of_mob (a := s0) (b := b) (c := t0) (d := d) (by rw [hmob']; exact hξ'),
    hfract ▸ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_, ?_⟩
  · rw [← supTerm_mobius n hdet hDne hDne', hmob, hmob']
    exact hα
  · have h := term_mobius n hdet hDne hDne' 1 0
    simp only [mul_one, mul_zero, add_zero] at h
    rw [hmob, hmob'] at h
    rw [← h]
    exact hprim

-- A limit of the first point of normalized pairs is irrational.
private theorem irrational_lim {w : ℤ × ℤ → ℕ} (hw : ∀ q, 0 < w q) {y y' αs : ℕ → ℝ}
    {e e' α : ℝ} (hy : ∀ k, Irrational (y k)) (hy' : ∀ k, Irrational (y' k))
    (hb : ∀ k q, q ≠ 0 → term w (y k) (y' k) q ≤ αs k)
    (hα : Tendsto αs atTop (𝓝 α)) (he : Tendsto y atTop (𝓝 e))
    (he' : Tendsto y' atTop (𝓝 e')) (hpos : 0 < |e - e'|) : Irrational e := by
  rintro ⟨r, rfl⟩
  have hq : ((r.num, (r.den : ℤ)) : ℤ × ℤ) ≠ 0 := fun h =>
    r.den_nz (by exact_mod_cast (Prod.mk_eq_zero.mp h).2)
  have hineq : ∀ k, |y k - y' k| ≤ αs k * (|(r.num : ℝ) - ((r.den : ℤ) : ℝ) * y k| *
      |(r.num : ℝ) - ((r.den : ℤ) : ℝ) * y' k|) := by
    intro k
    have hX : 0 < |(r.num : ℝ) - ((r.den : ℤ) : ℝ) * y k| :=
      abs_pos.mpr (sub_mul_ne_zero (hy k) hq)
    have hY : 0 < |(r.num : ℝ) - ((r.den : ℤ) : ℝ) * y' k| :=
      abs_pos.mpr (sub_mul_ne_zero (hy' k) hq)
    have h := hb k _ hq
    simp only [term] at h
    rw [div_le_iff₀ (mul_pos hX hY)] at h
    have hw1 : (1 : ℝ) ≤ w (r.num, r.den) := by exact_mod_cast hw _
    linarith [le_mul_of_one_le_left (abs_nonneg (y k - y' k)) hw1]
  have hlim := hα.mul (((tendsto_const_nhds (x := (r.num : ℝ))).sub
    ((tendsto_const_nhds (x := ((r.den : ℤ) : ℝ))).mul he)).abs.mul
    ((tendsto_const_nhds (x := (r.num : ℝ))).sub
    ((tendsto_const_nhds (x := ((r.den : ℤ) : ℝ))).mul he')).abs)
  have hzero : (r.num : ℝ) - ((r.den : ℤ) : ℝ) * r = 0 := by
    have h' : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    push_cast
    linarith
  rw [hzero, abs_zero, zero_mul, mul_zero] at hlim
  have := le_of_tendsto_of_tendsto' ((he.sub he').abs) hlim hineq
  linarith

-- The limit of normalized pairs is a pair of distinct irrationals with the limiting value.
private theorem limit_mem {w : ℤ × ℤ → ℕ} (hw : ∀ q, 0 < w q) {y y' αs : ℕ → ℝ}
    {e e' α : ℝ} (hy : ∀ k, Irrational (y k)) (hy' : ∀ k, Irrational (y' k))
    (hF : ∀ k, supTerm w (y k) (y' k) = αs k)
    (hα : Tendsto αs atTop (𝓝 α)) (he : Tendsto y atTop (𝓝 e))
    (he' : Tendsto y' atTop (𝓝 e')) (hαpos : 0 < α) (hlow : α ≤ w (1, 0) * |e - e'|) :
    Irrational e ∧ Irrational e' ∧ e ≠ e' ∧ supTerm w e e' = α := by
  have hb : ∀ k q, q ≠ 0 → term w (y k) (y' k) q ≤ αs k := fun k q hq =>
    term_le_of_supTerm_eq (hF k) hq
  have hpos : 0 < |e - e'| := by
    by_contra h
    have h0 : |e - e'| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
    rw [h0, mul_zero] at hlow
    linarith
  have hirr := irrational_lim hw hy hy' hb hα he he' hpos
  have hirr' := irrational_lim hw hy' hy
    (fun k q hq => (term_comm w (y' k) (y k) q).trans_le (hb k q hq)) hα he' he
    (by rwa [abs_sub_comm])
  refine ⟨hirr, hirr', fun h => by simp [h] at hpos, le_antisymm ?_ ?_⟩
  · refine iSup_le fun p => ?_
    have hlim : Tendsto (fun k => term w (y k) (y' k) p.1) atTop (𝓝 (term w e e' p.1)) := by
      simp only [term]
      exact (tendsto_const_nhds.mul (he.sub he').abs).div
        (((tendsto_const_nhds.sub (tendsto_const_nhds.mul he)).abs).mul
          ((tendsto_const_nhds.sub (tendsto_const_nhds.mul he')).abs))
        (mul_ne_zero (abs_ne_zero.mpr (sub_mul_ne_zero hirr p.2))
          (abs_ne_zero.mpr (sub_mul_ne_zero hirr' p.2)))
    exact EReal.coe_le_coe_iff.mpr (le_of_tendsto_of_tendsto' hlim hα fun k => hb k p.1 p.2)
  · calc
      (α : EReal) ≤ ((term w e e' (1, 0) : ℝ) : EReal) := by
        rw [term_one_zero]
        exact_mod_cast hlow
      _ ≤ supTerm w e e' := term_le_supTerm w e e' (by simp)

end Helpers

/-- **The $n$-Markoff spectrum is closed.** For every integer $n \ge 1$, the $n$-Markoff spectrum
$M_n$ is a closed subset of $\mathbb{R}$.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Proposition 11 (`integers-2025-A47-prop-11`). -/
public theorem isClosed_nMarkoffSpectrum (n : ℕ) (hn : 1 ≤ n) :
    IsClosed (nMarkoffSpectrum n)
    := by
  have hn0 : n ≠ 0 := by omega
  refine isClosed_of_closure_subset fun α hα => ?_
  obtain ⟨x, hxM, hx⟩ := mem_closure_iff_seq_limit.mp hα
  have hnorm : ∀ k : ℕ, ∃ a b c d : ℤ, ∃ η η' : ℝ, a * d - b * c = 1 ∧ Irrational η ∧
      Irrational η' ∧ η ∈ Set.Icc (0 : ℝ) 1 ∧ supTerm (wt n c d) η η' = x k ∧
      x k - 1 / ((k : ℝ) + 1) < term (wt n c d) η η' (1, 0) := by
    intro k
    obtain ⟨ξ, ξ', hξ, hξ', -, hk⟩ := hxM k
    exact normalize hn0 hξ hξ' hk (by positivity)
  choose a b c d η η' hdet hη hη' hηI hF hlow using hnorm
  have hhalf : ∀ k, 1 / 2 ≤ x k := by
    intro k
    obtain ⟨ξ, ξ', hξ, hξ', hne, hk⟩ := hxM k
    obtain ⟨q, hq, hle⟩ := exists_term_ge_half hn0 hξ hξ' hne
    rw [markoff_eq_supTerm] at hk
    exact hle.trans (term_le_of_supTerm_eq hk hq)
  have hαpos : 0 < α := lt_of_lt_of_le (by norm_num) (ge_of_tendsto' hx hhalf)
  obtain ⟨B, hB⟩ := hx.bddAbove_range
  have hdist : ∀ k, |η k - η' k| ≤ B := by
    intro k
    have h1 := term_le_of_supTerm_eq (hF k) (q := (1, 0)) (by simp)
    rw [term_one_zero] at h1
    have hw : (1 : ℝ) ≤ wt n (c k) (d k) (1, 0) := by exact_mod_cast wt_pos hn0 _ _ _
    calc
      |η k - η' k| ≤ wt n (c k) (d k) (1, 0) * |η k - η' k| :=
        le_mul_of_one_le_left (abs_nonneg _) hw
      _ ≤ x k := h1
      _ ≤ B := hB ⟨k, rfl⟩
  have : NeZero n := ⟨hn0⟩
  obtain ⟨uv, huv⟩ := Finite.exists_infinite_fiber fun k => ((c k : ZMod n), (d k : ZMod n))
  obtain ⟨φ, hφ, hφuv⟩ := extraction_of_frequently_atTop
    (P := fun k => ((c k : ZMod n), (d k : ZMod n)) = uv)
    (Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp huv))
  have hw_eq : ∀ k, wt n (c (φ k)) (d (φ k)) = wt n (c (φ 0)) (d (φ 0)) := by
    intro k
    have h1 := (hφuv k).trans (hφuv 0).symm
    exact wt_congr (congrArg Prod.fst h1) (congrArg Prod.snd h1)
  obtain ⟨⟨e, e'⟩, -, φ2, hφ2, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := fun k => (η (φ k), η' (φ k))) (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-B) (B + 1))
    fun k => by
      obtain ⟨h1, h2⟩ := abs_le.mp (hdist (φ k))
      obtain ⟨h3, h4⟩ := hηI (φ k)
      exact Set.mk_mem_prod ⟨h3, h4⟩ ⟨by linarith, by linarith⟩
  have hψ : StrictMono (φ ∘ φ2) := hφ.comp hφ2
  have he : Tendsto (fun k => η (φ (φ2 k))) atTop (𝓝 e) := (continuous_fst.tendsto _).comp hlim
  have he' : Tendsto (fun k => η' (φ (φ2 k))) atTop (𝓝 e') :=
    (continuous_snd.tendsto _).comp hlim
  have hαs : Tendsto (fun k => x (φ (φ2 k))) atTop (𝓝 α) := hx.comp hψ.tendsto_atTop
  have hF' : ∀ k, supTerm (wt n (c (φ 0)) (d (φ 0))) (η (φ (φ2 k))) (η' (φ (φ2 k))) =
      x (φ (φ2 k)) := fun k => by
    rw [← hw_eq (φ2 k)]
    exact hF _
  have hlow' : α ≤ wt n (c (φ 0)) (d (φ 0)) (1, 0) * |e - e'| := by
    have hε := hαs.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop)
    rw [sub_zero] at hε
    have hT : Tendsto (fun k => (wt n (c (φ 0)) (d (φ 0)) (1, 0) : ℝ) *
        |η (φ (φ2 k)) - η' (φ (φ2 k))|) atTop
        (𝓝 (wt n (c (φ 0)) (d (φ 0)) (1, 0) * |e - e'|)) :=
      tendsto_const_nhds.mul (he.sub he').abs
    refine le_of_tendsto_of_tendsto' hε hT fun k => ?_
    have h := hlow (φ (φ2 k))
    rw [hw_eq (φ2 k), term_one_zero] at h
    exact h.le
  obtain ⟨hirr, hirr', hne, hsup⟩ := limit_mem (fun q => wt_pos hn0 _ _ q)
    (fun k => hη _) (fun k => hη' _) hF' hαs he he' hαpos hlow'
  have hdet0 := hdet (φ 0)
  have hcd : (c (φ 0), d (φ 0)) ≠ (0 : ℤ × ℤ) := fun h => by
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h
    rw [h1, h2] at hdet0
    simp at hdet0
  have hD := mob_den_ne hcd hirr
  have hD' := mob_den_ne hcd hirr'
  rw [mem_nMarkoffSpectrum]
  refine ⟨_, _, irrational_mob hdet0 hirr hD, irrational_mob hdet0 hirr' hD', fun h => ?_,
    (supTerm_mobius n hdet0 hD hD').trans hsup⟩
  have h' := mob_sub hdet0 hD hD'
  rw [h, sub_self] at h'
  exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp h'.symm).resolve_right (mul_ne_zero hD hD')))

end

end MetaMathlibExt
