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
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Sequences

/-!
# Attained suprema in the $n$-Markoff spectrum

For $n \ge 1$, every element $\alpha$ of the $n$-Markoff spectrum is the $n$-Markoff
approximability $\mu_n(\xi, \xi')$ of a pair of distinct irrational numbers for which the
supremum defining $\mu_n(\xi, \xi')$ is attained (`nMarkoffSpectrum_attained`).

The proof writes the summands as $\gcd(t, n) / |F(s, t)|$ for the real binary quadratic form
$F(s, t) = (s - t\xi)(s - t\xi') / (\xi - \xi')$ of discriminant $1$. Along a maximizing
sequence of primitive vectors, unimodular changes of variables bring the forms into a bounded
set while fixing the second row modulo $n$, so that the weights $\gcd(t, n)$ are preserved. A
limit form then attains the supremum, and its roots are the required irrational numbers.

## References

* Brandon Dong, Soren Dupont, Evan M. O'Dorney, and W. Theo Waitkus,
  *Raney Transducers and the Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025),
  Article A47, Proposition 10.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology

section Helpers

/-- The real binary quadratic form `a x² + b x y + c y²`. -/
private def qf (a b c x y : ℝ) : ℝ := a * x ^ 2 + b * x * y + c * y ^ 2

private theorem qf_comp (a b c p q r s x y : ℝ) :
    qf (qf a b c p r) (qf a b c (p + q) (r + s) - qf a b c p r - qf a b c q s) (qf a b c q s)
      x y = qf a b c (p * x + q * y) (r * x + s * y) := by
  unfold qf
  ring

private theorem disc_comp (a b c p q r s : ℝ) :
    (qf a b c (p + q) (r + s) - qf a b c p r - qf a b c q s) ^ 2 -
      4 * qf a b c p r * qf a b c q s = (p * s - q * r) ^ 2 * (b ^ 2 - 4 * a * c) := by
  unfold qf
  ring

private theorem qf_tendsto {A B C : ℕ → ℝ} {a b c : ℝ} (hA : Tendsto A atTop (𝓝 a))
    (hB : Tendsto B atTop (𝓝 b)) (hC : Tendsto C atTop (𝓝 c)) (x y : ℝ) :
    Tendsto (fun k => qf (A k) (B k) (C k) x y) atTop (𝓝 (qf a b c x y)) := by
  unfold qf
  exact ((hA.mul_const _).add ((hB.mul_const _).mul_const _)).add (hC.mul_const _)

private theorem gcd_eq_of_cast_eq {n : ℕ} {u v : ℤ} (h : (u : ZMod n) = v) :
    Int.gcd u n = Int.gcd v n := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u v n).mp h
  rw [show v = u + m * n by linear_combination hm, Int.gcd_add_mul_right_left]

private theorem one_le_gcd {n : ℕ} (hn : 1 ≤ n) (y : ℤ) : (1 : ℝ) ≤ Int.gcd y n := by
  have : 0 < Int.gcd y n := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (by omega : n ≠ 0))
  exact_mod_cast this

private theorem gcd_le {n : ℕ} (hn : 1 ≤ n) (y : ℤ) : (Int.gcd y n : ℝ) ≤ n := by
  have : Int.gcd y n ≤ n := by
    simpa [Int.gcd_eq_natAbs_gcd_natAbs] using
      Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right y.natAbs n)
  exact_mod_cast this

private theorem qf_ne_zero {n : ℕ} (hn : 1 ≤ n) {α a b c : ℝ}
    (hle : ∀ x y : ℤ, (x, y) ≠ 0 → (Int.gcd y n : ℝ) ≤ α * |qf a b c x y|) :
    ∀ x y : ℤ, (x, y) ≠ 0 → qf a b c x y ≠ 0 := by
  intro x y hxy h0
  have := hle x y hxy
  rw [h0, abs_zero, mul_zero] at this
  linarith [one_le_gcd hn y]

private theorem pos_of_le {n : ℕ} (hn : 1 ≤ n) {α a b c : ℝ}
    (hle : ∀ x y : ℤ, (x, y) ≠ 0 → (Int.gcd y n : ℝ) ≤ α * |qf a b c x y|) : 0 < α := by
  have h := hle 1 0 (by simp)
  have := one_le_gcd hn 0
  by_contra! h'
  nlinarith [abs_nonneg (qf a b c ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ))]

private theorem exists_primitive_data {n : ℕ} (hn : 1 ≤ n) {α ε a b c : ℝ} (hε : ε < α)
    (hne : ∀ x y : ℤ, (x, y) ≠ 0 → qf a b c x y ≠ 0)
    (h : ∃ x y : ℤ, (x, y) ≠ 0 ∧ (α - ε) * |qf a b c x y| < Int.gcd y n) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ (α - ε) * |qf a b c p r| < Int.gcd r n ∧
      |qf a b c ((p : ℝ) + q) ((r : ℝ) + s) - qf a b c p r - qf a b c q s| ≤
        |qf a b c p r| := by
  obtain ⟨x, y, hxy, hlt⟩ := h
  have hpos : 0 < Int.gcd x y := Int.gcd_pos_iff.mpr (by
    by_contra! h0
    exact hxy (by rw [h0.1, h0.2]; rfl))
  obtain ⟨g, p, r, hg, hpr, rfl, rfl⟩ := Int.exists_gcd_one' hpos
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hgcd : (Int.gcd (r * g) n : ℝ) ≤ g * Int.gcd r n := by
    have h1 : Int.gcd (r * g) n ∣ Int.gcd r n * Int.gcd g n :=
      Int.gcd_mul_left_dvd_mul_gcd _ _ _
    have h2 : Int.gcd (g : ℤ) n ≤ g := by
      rw [Int.gcd_natCast_natCast]
      exact Nat.gcd_le_left _ hg
    have h3 : 0 < Int.gcd r n * Int.gcd g n :=
      Nat.mul_pos (Int.gcd_pos_of_ne_zero_right _ hn0) (Int.gcd_pos_of_ne_zero_right _ hn0)
    have : Int.gcd (r * g) n ≤ g * Int.gcd r n :=
      (Nat.le_of_dvd h3 h1).trans (by rw [mul_comm (g : ℕ)]; exact Nat.mul_le_mul le_rfl h2)
    exact_mod_cast this
  have hq : qf a b c ((p : ℝ) * g) ((r : ℝ) * g) = (g : ℝ) ^ 2 * qf a b c p r := by
    unfold qf
    ring
  push_cast at hlt
  rw [hq, abs_mul, abs_of_nonneg (sq_nonneg _)] at hlt
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hlt' : (α - ε) * |qf a b c p r| < Int.gcd r n := by
    have e1 : 0 ≤ (α - ε) * |qf a b c p r| := mul_nonneg (by linarith) (abs_nonneg _)
    have e2 : (g : ℝ) * ((α - ε) * |qf a b c p r|) < g * Int.gcd r n := by
      nlinarith [mul_le_mul_of_nonneg_left (show (g : ℝ) ≤ g ^ 2 by nlinarith) e1]
    exact lt_of_mul_lt_mul_left e2 (by positivity)
  have hbez : p * Int.gcdA p r + r * Int.gcdB p r = 1 := by
    have := Int.gcd_eq_gcd_ab p r
    rw [hpr, Nat.cast_one] at this
    linarith
  have hpr0 : (p, r) ≠ 0 := by
    intro h0
    obtain ⟨hp0, hr0⟩ := Prod.mk_eq_zero.mp h0
    rw [hp0, hr0] at hbez
    simp at hbez
  set Q := qf a b c p r with hQ
  have hQ0 : Q ≠ 0 := hne p r hpr0
  set s₁ := Int.gcdA p r
  set q₁ := -Int.gcdB p r
  set B₁ := qf a b c ((p : ℝ) + q₁) ((r : ℝ) + s₁) - Q - qf a b c q₁ s₁ with hB₁
  set j := round (-B₁ / (2 * Q))
  refine ⟨p, q₁ + j * p, r, s₁ + j * r, ?_, hlt', ?_⟩
  · linear_combination hbez
  · have key1 : qf a b c ((p : ℝ) + ((q₁ + j * p : ℤ) : ℝ)) ((r : ℝ) + ((s₁ + j * r : ℤ) : ℝ)) -
        Q - qf a b c ((q₁ + j * p : ℤ) : ℝ) ((s₁ + j * r : ℤ) : ℝ) = B₁ + 2 * j * Q := by
      rw [hB₁, hQ]
      push_cast
      unfold qf
      ring
    have key2 : B₁ + 2 * j * Q = 2 * Q * ((j : ℝ) - (-B₁ / (2 * Q))) := by
      field_simp
      ring
    have h3 : |(j : ℝ) - (-B₁ / (2 * Q))| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round _
    rw [key1, key2, abs_mul, abs_mul, abs_two]
    nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg Q)]

private theorem exists_attained_form {n : ℕ} (hn : 1 ≤ n) {α a₀ b₀ c₀ : ℝ}
    (hdisc : b₀ ^ 2 - 4 * a₀ * c₀ = 1)
    (hle : ∀ x y : ℤ, (x, y) ≠ 0 → (Int.gcd y n : ℝ) ≤ α * |qf a₀ b₀ c₀ x y|)
    (hsup : ∀ ε > 0, ∃ x y : ℤ, (x, y) ≠ 0 ∧ (α - ε) * |qf a₀ b₀ c₀ x y| < Int.gcd y n) :
    ∃ a b c : ℝ, b ^ 2 - 4 * a * c = 1 ∧
      (∀ x y : ℤ, (x, y) ≠ 0 → (Int.gcd y n : ℝ) ≤ α * |qf a b c x y|) ∧
      ∃ x y : ℤ, (x, y) ≠ 0 ∧ (Int.gcd y n : ℝ) = α * |qf a b c x y| := by
  have hα := pos_of_le hn hle
  have hne := qf_ne_zero hn hle
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ∀ k, ε k = α / ((k + 2 : ℕ) : ℝ) := ⟨_, fun _ => rfl⟩
  have hεpos : ∀ k, 0 < ε k := fun k => by rw [hε]; positivity
  have hεle : ∀ k, ε k ≤ α / 2 := fun k => by
    rw [hε]
    exact div_le_div_of_nonneg_left hα.le two_pos
      (by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  choose p q r s hdet hlt hB using fun k : ℕ =>
    exists_primitive_data hn (show ε k < α by linarith [hεle k]) hne (hsup (ε k) (hεpos k))
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ k, A k = qf a₀ b₀ c₀ (p k) (r k) := ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℝ, ∀ k, C k = qf a₀ b₀ c₀ (q k) (s k) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℕ → ℝ, ∀ k,
      B k = qf a₀ b₀ c₀ ((p k : ℝ) + q k) ((r k : ℝ) + s k) - A k - C k := ⟨_, fun _ => rfl⟩
  have hcomp : ∀ k (x y : ℝ), qf (A k) (B k) (C k) x y =
      qf a₀ b₀ c₀ (p k * x + q k * y) (r k * x + s k * y) := by
    intro k x y
    rw [hBd, hA, hC]
    exact qf_comp _ _ _ _ _ _ _ _ _
  have hdk : ∀ k, B k ^ 2 - 4 * A k * C k = 1 := by
    intro k
    have hd : ((p k : ℝ) * s k - q k * r k) = 1 := by exact_mod_cast hdet k
    rw [hBd, hA, hC, disc_comp, hd, hdisc]
    ring
  have hprim : ∀ k, (p k, r k) ≠ 0 := by
    intro k h0
    obtain ⟨hp0, hr0⟩ := Prod.mk_eq_zero.mp h0
    have := hdet k
    rw [hp0, hr0] at this
    simp at this
  set K : ℝ := 2 * n / α with hK
  have hAlow : ∀ k, 1 ≤ α * |A k| := fun k => by
    rw [hA]
    exact (one_le_gcd hn _).trans (hle _ _ (hprim k))
  have hAup : ∀ k, |A k| ≤ K := fun k => by
    have h1 := hlt k
    rw [← hA] at h1
    have h2 := gcd_le hn (r k)
    have h3 := hεle k
    rw [hK, le_div_iff₀ hα]
    nlinarith [abs_nonneg (A k)]
  have hBup : ∀ k, |B k| ≤ |A k| := fun k => by
    have := hB k
    rw [← hA, ← hC, ← hBd] at this
    exact this
  have hCup : ∀ k, |C k| ≤ (K ^ 2 + 1) * α := fun k => by
    have h4 : 4 * |A k| * |C k| ≤ K ^ 2 + 1 := by
      have e1 : 4 * |A k| * |C k| = |B k ^ 2 - 1| := by
        rw [show B k ^ 2 - 1 = 4 * A k * C k by linarith [hdk k], abs_mul, abs_mul]
        norm_num
      have e2 : B k ^ 2 ≤ A k ^ 2 := sq_le_sq.mpr (hBup k)
      have e3 : A k ^ 2 ≤ K ^ 2 :=
        sq_le_sq.mpr ((hAup k).trans (le_abs_self K))
      rw [e1, abs_le]
      constructor <;> nlinarith [sq_nonneg (B k)]
    have := hAlow k
    nlinarith [abs_nonneg (C k), abs_nonneg (A k)]
  set R : ℝ := K + (K ^ 2 + 1) * α with hR
  have hK0 : 0 ≤ K := by positivity
  have hmem : ∀ k, (A k, B k, C k) ∈ Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) := by
    intro k
    have hKR : K ≤ R := by rw [hR]; nlinarith [sq_nonneg K]
    have hCR : (K ^ 2 + 1) * α ≤ R := by rw [hR]; linarith
    simp only [Set.mem_prod, Set.mem_Icc, ← abs_le]
    exact ⟨(hAup k).trans hKR, ((hBup k).trans (hAup k)).trans hKR, (hCup k).trans hCR⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨cl, hcl⟩ := Finite.exists_infinite_fiber
    (fun k : ℕ => ((r k : ZMod n), (s k : ZMod n)))
  obtain ⟨φ₁, hφ₁, hφ₁c⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hcl))
  obtain ⟨L, -, φ₂, hφ₂, hlim⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq
      (x := fun k => (A (φ₁ k), B (φ₁ k), C (φ₁ k))) (fun k => hmem (φ₁ k))
  have hφ : StrictMono (fun k => φ₁ (φ₂ k)) := hφ₁.comp hφ₂
  have hLA : Tendsto (fun k => A (φ₁ (φ₂ k))) atTop (𝓝 L.1) :=
    (continuous_fst.tendsto L).comp hlim
  have hLB : Tendsto (fun k => B (φ₁ (φ₂ k))) atTop (𝓝 L.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto L).comp hlim
  have hLC : Tendsto (fun k => C (φ₁ (φ₂ k))) atTop (𝓝 L.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto L).comp hlim
  set P := p (φ₁ 0)
  set Q₀ := q (φ₁ 0)
  set R₀ := r (φ₁ 0)
  set S := s (φ₁ 0)
  have hdet0 : P * S - Q₀ * R₀ = 1 := hdet _
  have hcrs : ∀ k, (r (φ₁ (φ₂ k)) : ZMod n) = R₀ ∧ (s (φ₁ (φ₂ k)) : ZMod n) = S := by
    intro k
    have h1 : ((r (φ₁ (φ₂ k)) : ZMod n), (s (φ₁ (φ₂ k)) : ZMod n)) = cl := hφ₁c (φ₂ k)
    have h2 : ((R₀ : ZMod n), (S : ZMod n)) = cl := hφ₁c 0
    rw [← h2] at h1
    exact Prod.mk.inj h1
  have hdiscL : L.2.1 ^ 2 - 4 * L.1 * L.2.2 = 1 := by
    have := (hLB.pow 2).sub ((hLA.const_mul 4).mul hLC)
    exact tendsto_nhds_unique (this.congr fun k => hdk _) tendsto_const_nhds
  set a := qf L.1 L.2.1 L.2.2 S (-R₀)
  set c := qf L.1 L.2.1 L.2.2 (-Q₀) P
  set b := qf L.1 L.2.1 L.2.2 ((S : ℝ) + -Q₀) ((-R₀ : ℝ) + P) - a - c
  have hfin : ∀ x y : ℝ, qf a b c x y =
      qf L.1 L.2.1 L.2.2 (S * x + -Q₀ * y) (-R₀ * x + P * y) :=
    fun x y => qf_comp _ _ _ _ _ _ _ _ _
  have hH1 : ∀ x y : ℤ, (x, y) ≠ 0 → (Int.gcd y n : ℝ) ≤ α * |qf a b c x y| := by
    intro x y hxy
    set x' : ℤ := S * x - Q₀ * y with hx'
    set y' : ℤ := -R₀ * x + P * y with hy'
    have hc : qf a b c x y = qf L.1 L.2.1 L.2.2 x' y' := by
      rw [hfin, hx', hy']
      push_cast
      ring_nf
    rw [hc]
    refine ge_of_tendsto' (((qf_tendsto hLA hLB hLC x' y').abs).const_mul α) fun k => ?_
    rw [hcomp]
    set m := φ₁ (φ₂ k)
    have hw : (p m * x' + q m * y', r m * x' + s m * y') ≠ 0 := by
      intro h0
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h0
      have hd := hdet m
      have e1 : x' = 0 := by linear_combination s m * h1 - q m * h2 - x' * hd
      have e2 : y' = 0 := by linear_combination p m * h2 - r m * h1 - y' * hd
      have f1 : x = 0 := by linear_combination P * e1 + Q₀ * e2 - x * hdet0
      have f2 : y = 0 := by linear_combination R₀ * e1 + S * e2 - y * hdet0
      exact hxy (by rw [f1, f2]; rfl)
    have hg : Int.gcd (r m * x' + s m * y') n = Int.gcd y n := by
      apply gcd_eq_of_cast_eq
      have hd0 := congrArg (Int.cast : ℤ → ZMod n) hdet0
      push_cast at hd0 ⊢
      rw [(hcrs k).1, (hcrs k).2, hx', hy']
      push_cast
      linear_combination y * hd0
    have := hle _ _ hw
    rw [hg] at this
    push_cast at this
    exact this
  have hP0 : (P, R₀) ≠ 0 := by
    intro h0
    obtain ⟨hp0, hr0⟩ := Prod.mk_eq_zero.mp h0
    rw [hp0, hr0] at hdet0
    simp at hdet0
  refine ⟨a, b, c, ?_, hH1, P, R₀, hP0, le_antisymm (hH1 P R₀ hP0) ?_⟩
  · have hd : (S : ℝ) * P - (-Q₀) * (-R₀) = 1 := by
      have : ((P * S - Q₀ * R₀ : ℤ) : ℝ) = 1 := by exact_mod_cast hdet0
      push_cast at this
      linarith
    rw [disc_comp, hd, hdiscL]
    ring
  · have hv : qf a b c P R₀ = L.1 := by
      rw [hfin]
      have e1 : (S : ℝ) * P + -Q₀ * R₀ = 1 := by
        have : ((P * S - Q₀ * R₀ : ℤ) : ℝ) = 1 := by exact_mod_cast hdet0
        push_cast at this
        linarith
      have e2 : (-R₀ : ℝ) * P + P * R₀ = 0 := by ring
      rw [e1, e2]
      unfold qf
      ring
    rw [hv]
    have hε0 : Tendsto (fun k => ε (φ₁ (φ₂ k))) atTop (𝓝 0) := by
      have : (fun k => ε (φ₁ (φ₂ k))) = fun k => α / ((φ₁ (φ₂ k) + 2 : ℕ) : ℝ) :=
        funext fun k => hε _
      rw [this]
      exact (tendsto_const_div_atTop_nhds_zero_nat α).comp
        ((tendsto_add_atTop_nat 2).comp hφ.tendsto_atTop)
    have hlim' := (tendsto_const_nhds (x := α)).sub hε0 |>.mul hLA.abs
    rw [sub_zero] at hlim'
    refine le_of_tendsto' hlim' fun k => ?_
    have h1 := hlt (φ₁ (φ₂ k))
    rw [← hA, gcd_eq_of_cast_eq (hcrs k).1] at h1
    exact h1.le

private theorem term_eq {a b c η η' : ℝ}
    (h : ∀ x y : ℝ, qf a b c x y = (x - y * η) * (x - y * η') / (η - η')) (g x y : ℝ) :
    g * |η - η'| / (|x - y * η| * |x - y * η'|) = g / |qf a b c x y| := by
  rw [h, abs_div, abs_mul, div_div_eq_mul_div]

private theorem exists_pair_of_form {n : ℕ} (hn : 1 ≤ n) {α a b c : ℝ}
    (hdisc : b ^ 2 - 4 * a * c = 1)
    (hle : ∀ x y : ℤ, (x, y) ≠ 0 → (Int.gcd y n : ℝ) ≤ α * |qf a b c x y|)
    (hatt : ∃ x y : ℤ, (x, y) ≠ 0 ∧ (Int.gcd y n : ℝ) = α * |qf a b c x y|) :
    ∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧
      nMarkoffApproximability n ξ ξ' = α ∧
        ∃ s t : ℤ, (s, t) ≠ 0 ∧
          (((Int.gcd t n : ℝ) * |ξ - ξ'| /
            (|(s : ℝ) - t * ξ| * |(s : ℝ) - t * ξ'|) : ℝ) : EReal) = α := by
  have hne := qf_ne_zero hn hle
  have hα := pos_of_le hn hle
  have ha : a ≠ 0 := by
    have := hne 1 0 (by simp)
    simpa [qf] using this
  set η := (1 - b) / (2 * a) with hη
  set η' := (-1 - b) / (2 * a) with hη'
  have hdiff : η - η' = 1 / a := by
    rw [hη, hη']
    field_simp
    ring
  have h1 : a * (η + η') = -b := by
    rw [hη, hη']
    field_simp
    ring
  have h2 : a * (η * η') = c := by
    rw [hη, hη']
    field_simp
    linear_combination hdisc
  have hfac : ∀ x y : ℝ, qf a b c x y = (x - y * η) * (x - y * η') / (η - η') := by
    intro x y
    rw [hdiff, div_div_eq_mul_div, div_one]
    unfold qf
    linear_combination (x * y) * h1 - y ^ 2 * h2
  have hirr : ∀ z : ℝ, qf a b c z 1 = 0 → Irrational z := by
    rintro z hz ⟨q, rfl⟩
    have hden : ((q.den : ℤ) : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    apply hne q.num q.den (by simp [q.den_nz])
    have hq : ((q.num : ℤ) : ℝ) = (q : ℝ) * ((q.den : ℤ) : ℝ) := by
      rw [Rat.cast_def]
      push_cast
      field_simp
    rw [hq]
    calc qf a b c ((q : ℝ) * ((q.den : ℤ) : ℝ)) ((q.den : ℤ) : ℝ)
        = ((q.den : ℤ) : ℝ) ^ 2 * qf a b c q 1 := by unfold qf; ring
      _ = 0 := by rw [hz, mul_zero]
  have hη0 : qf a b c η 1 = 0 := by rw [hfac]; ring
  have hη'0 : qf a b c η' 1 = 0 := by rw [hfac]; ring
  have hterm : ∀ x y : ℤ, (Int.gcd y n : ℝ) * |η - η'| / (|(x : ℝ) - y * η| * |(x : ℝ) - y * η'|) =
      Int.gcd y n / |qf a b c x y| := fun x y => term_eq hfac _ _ _
  obtain ⟨x₀, y₀, h0, hatt⟩ := hatt
  have hval0 : (Int.gcd y₀ n : ℝ) / |qf a b c x₀ y₀| = α := by
    rw [hatt, mul_div_assoc, div_self (abs_pos.mpr (hne _ _ h0)).ne', mul_one]
  refine ⟨η, η', hirr η hη0, hirr η' hη'0, ?_, ?_, x₀, y₀, h0, ?_⟩
  · intro h
    rw [h, sub_self] at hdiff
    exact one_div_ne_zero ha hdiff.symm
  · unfold nMarkoffApproximability
    apply le_antisymm
    · refine iSup_le fun st => ?_
      rw [hterm]
      exact EReal.coe_le_coe_iff.mpr
        ((div_le_iff₀ (abs_pos.mpr (hne _ _ st.2))).mpr (hle _ _ st.2))
    · refine le_iSup_of_le ⟨(x₀, y₀), h0⟩ (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
      dsimp only
      rw [hterm, hval0]
  · rw [hterm, hval0]

end Helpers

/-- **Attained suprema in the $n$-Markoff spectrum.** Let $n \ge 1$, let $M_n$ be the $n$-Markoff
spectrum, and let $\mu_n$ be the $n$-Markoff approximability. For every $\alpha \in M_n$ there are
distinct irrational real numbers $\xi$ and $\xi'$ with $\mu_n(\xi, \xi') = \alpha$ at which the
supremum defining $\mu_n(\xi, \xi')$ is attained: some pair of integers $(s, t) \ne (0, 0)$
satisfies
$$\frac{\gcd(t, n)\,|\xi - \xi'|}{|s - t\xi|\,|s - t\xi'|} = \alpha.$$

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Proposition 10 (`integers-2025-A47-prop-10`). -/
public theorem nMarkoffSpectrum_attained (n : ℕ) (hn : 1 ≤ n) :
    ∀ α ∈ nMarkoffSpectrum n, ∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧
      nMarkoffApproximability n ξ ξ' = α ∧
        ∃ s t : ℤ, (s, t) ≠ 0 ∧
          (((Int.gcd t n : ℝ) * |ξ - ξ'| /
            (|(s : ℝ) - t * ξ| * |(s : ℝ) - t * ξ'|) : ℝ) : EReal) = α := by
  rintro α ⟨ξ, ξ', hξ, hξ', hne, hμ⟩
  have hd : ξ - ξ' ≠ 0 := sub_ne_zero.mpr hne
  have hfac : ∀ x y : ℝ, qf (1 / (ξ - ξ')) (-(ξ + ξ') / (ξ - ξ')) (ξ * ξ' / (ξ - ξ')) x y =
      (x - y * ξ) * (x - y * ξ') / (ξ - ξ') := by
    intro x y
    unfold qf
    field_simp
    ring
  have hdisc : (-(ξ + ξ') / (ξ - ξ')) ^ 2 - 4 * (1 / (ξ - ξ')) * (ξ * ξ' / (ξ - ξ')) = 1 := by
    field_simp
    ring
  have hfactor : ∀ z : ℝ, Irrational z → ∀ x y : ℤ, (x, y) ≠ 0 → (x : ℝ) - y * z ≠ 0 := by
    intro z hz x y hxy h
    by_cases hy : y = 0
    · subst hy
      have hx : x = 0 := by simpa using h
      exact hxy (by rw [hx]; rfl)
    · exact (irrational_intCast_mul_iff.mpr ⟨hy, hz⟩).ne_int x (by linarith)
  have hpos : ∀ x y : ℤ, (x, y) ≠ 0 →
      0 < |qf (1 / (ξ - ξ')) (-(ξ + ξ') / (ξ - ξ')) (ξ * ξ' / (ξ - ξ')) x y| := by
    intro x y hxy
    rw [hfac]
    exact abs_pos.mpr (div_ne_zero (mul_ne_zero (hfactor ξ hξ x y hxy) (hfactor ξ' hξ' x y hxy)) hd)
  have hterm := term_eq hfac
  have hle : ∀ x y : ℤ, (x, y) ≠ 0 → (Int.gcd y n : ℝ) ≤
      α * |qf (1 / (ξ - ξ')) (-(ξ + ξ') / (ξ - ξ')) (ξ * ξ' / (ξ - ξ')) x y| := by
    intro x y hxy
    have h : (((Int.gcd y n : ℝ) * |ξ - ξ'| / (|(x : ℝ) - y * ξ| * |(x : ℝ) - y * ξ'|) : ℝ) :
        EReal) ≤ α := by
      rw [← hμ]
      unfold nMarkoffApproximability
      exact le_iSup (fun st : {p : ℤ × ℤ // p ≠ 0} =>
        ((((Int.gcd st.1.2 n : ℝ) * |ξ - ξ'| /
          (|(st.1.1 : ℝ) - st.1.2 * ξ| * |(st.1.1 : ℝ) - st.1.2 * ξ'|)) : ℝ) : EReal))
        ⟨(x, y), hxy⟩
    rw [EReal.coe_le_coe_iff, hterm] at h
    exact (div_le_iff₀ (hpos x y hxy)).mp h
  have hsup : ∀ ε > 0, ∃ x y : ℤ, (x, y) ≠ 0 ∧ (α - ε) *
      |qf (1 / (ξ - ξ')) (-(ξ + ξ') / (ξ - ξ')) (ξ * ξ' / (ξ - ξ')) x y| < Int.gcd y n := by
    intro ε hε
    have h : ((α - ε : ℝ) : EReal) < nMarkoffApproximability n ξ ξ' := by
      rw [hμ]
      exact_mod_cast (by linarith : α - ε < α)
    unfold nMarkoffApproximability at h
    obtain ⟨st, hst⟩ := lt_iSup_iff.mp h
    refine ⟨st.1.1, st.1.2, st.2, ?_⟩
    rw [EReal.coe_lt_coe_iff, hterm] at hst
    exact (lt_div_iff₀ (hpos _ _ st.2)).mp hst
  obtain ⟨a, b, c, h1, h2, h3⟩ := exists_attained_form hn hdisc hle hsup
  exact exists_pair_of_form hn h1 h2 h3

end

end MetaMathlibExt
