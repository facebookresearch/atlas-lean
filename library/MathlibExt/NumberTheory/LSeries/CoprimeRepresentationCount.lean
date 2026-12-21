/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import MathlibExt.NumberTheory.LSeries.PositiveDefiniteFormLatticeSums

/-!
# The coprime representation numbers of a positive definite form

For `q = (a, b, c)` with `a > 0` and `b² - 4ac < 0`, let `r*_q(n)` be the number of `(m, n')` with
`n' ≥ 1`, `gcd(m, n') = 1` and `q(m, n') = n`. For `Re s > 1`, `Σ r*_q(n) n^{-s}` converges
absolutely and
`ζ(2s) (a^{-s} + Σ r*_q(n) n^{-s}) = a^{-s} ζ(2s) + Σ_{(m, n'), n' ≥ 1} q(m, n')^{-s}`.

## Proof

The L-series of `r*_q` is the coprime lattice sum, counted fiberwise (`HasSum.tsum_fiberwise`),
and the identity is `MetaMathlibExt.positiveDefiniteForm_latticeSums`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex
open scoped LSeries.notation

-- The value `q(m, n) = a m² + b m n + c n²` of `q = (a, b, c)`.
def binaryFormValue (q : ℤ × ℤ × ℤ) (m n : ℤ) : ℤ := q.1 * m ^ 2 + q.2.1 * m * n + q.2.2 * n ^ 2

namespace CoprimeRepresentationCount

-- A positive definite form is positive away from `n = 0`.
private theorem binaryFormValue_pos {q : ℤ × ℤ × ℤ} (ha : 0 < q.1)
    (hD : q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0) {m n : ℤ} (hn : n ≠ 0) :
    0 < binaryFormValue q m n := by
  unfold binaryFormValue
  have h4 : 4 * q.1 * (q.1 * m ^ 2 + q.2.1 * m * n + q.2.2 * n ^ 2) =
      (2 * q.1 * m + q.2.1 * n) ^ 2 + (4 * q.1 * q.2.2 - q.2.1 ^ 2) * n ^ 2 := by ring
  have hn2 : 0 < n ^ 2 := by positivity
  have : 0 < 4 * q.1 * (q.1 * m ^ 2 + q.2.1 * m * n + q.2.2 * n ^ 2) := by
    rw [h4]; nlinarith [sq_nonneg (2 * q.1 * m + q.2.1 * n)]
  exact pos_of_mul_pos_right this (by positivity)

-- The coprime representation counts of `q`, fiberwise: their L-series is the coprime lattice sum.
private theorem hasSum_count {q : ℤ × ℤ × ℤ} (ha : 0 < q.1)
    (hD : q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n => ((Nat.card {p : ℤ × ℤ //
        0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n} : ℝ) : ℂ)) s)
      (∑' p : ℤ × ℤ, {p : ℤ × ℤ | 0 < p.2 ∧ IsCoprime p.1 p.2}.indicator
        (fun p => ((binaryFormValue q p.1 p.2 : ℤ) : ℂ) ^ (-s)) p) := by
  set S : Set (ℤ × ℤ) := {p : ℤ × ℤ | 0 < p.2 ∧ IsCoprime p.1 p.2} with hS
  set F : ℤ × ℤ → ℂ := fun p => ((binaryFormValue q p.1 p.2 : ℤ) : ℂ) ^ (-s) with hFdef
  have hF : Summable F := (positiveDefiniteForm_latticeSums ha hD hs).1
  have h1 : HasSum (fun x : S => F x) (∑' p, S.indicator F p) := by
    rw [← tsum_subtype]; exact (hF.subtype (· ∈ S)).hasSum
  have hQpos : ∀ x : S, 0 < binaryFormValue q x.1.1 x.1.2 := fun x =>
    binaryFormValue_pos ha hD x.2.1.ne'
  have h2 := h1.tsum_fiberwise (fun x : S => (binaryFormValue q x.1.1 x.1.2).toNat)
  convert h2 using 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero]
    have : IsEmpty ((fun x : S => (binaryFormValue q x.1.1 x.1.2).toNat) ⁻¹' {0}) :=
      ⟨fun x => by
        have hx : (binaryFormValue q x.1.1.1 x.1.1.2).toNat = 0 := x.2
        have := hQpos x.1
        omega⟩
    rw [tsum_empty]
  · have hfib : ∀ x : ((fun x : S => (binaryFormValue q x.1.1 x.1.2).toNat) ⁻¹' {n}),
        F x.1.1 = (n : ℂ) ^ (-s) := by
      intro x
      have hx : (binaryFormValue q x.1.1.1 x.1.1.2).toNat = n := x.2
      have hpos := hQpos x.1
      have : binaryFormValue q x.1.1.1 x.1.1.2 = n := by omega
      simp only [hFdef, this, Int.cast_natCast]
    rw [tsum_congr hfib, tsum_const, LSeries.term_of_ne_zero hn, nsmul_eq_mul, div_eq_mul_inv,
      ← cpow_neg, ofReal_natCast]
    congr 2
    refine Nat.card_congr
      { toFun := fun p => ⟨⟨p.1, p.2.1, p.2.2.1⟩, by
          change (binaryFormValue q p.1.1 p.1.2).toNat = n
          rw [p.2.2.2, Int.toNat_natCast]⟩
        invFun := fun x => ⟨x.1.1, x.1.2.1, x.1.2.2, by
          have hx : (binaryFormValue q x.1.1.1 x.1.1.2).toNat = n := x.2
          have := hQpos x.1
          omega⟩
        left_inv := fun p => rfl
        right_inv := fun x => rfl }

-- `ζ(2s) (a^{-s} + Σ_{n ≥ 1, gcd(m, n) = 1} q(m, n)^{-s}) = a^{-s} ζ(2s) + Σ_{n ≥ 1} q(m, n)^{-s}`.
private theorem zeta_mul_coprime_sum {q : ℤ × ℤ × ℤ} (ha : 0 < q.1)
    (hD : q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta (2 * s) * ((q.1 : ℂ) ^ (-s) + ∑' p : ℤ × ℤ,
        {p : ℤ × ℤ | 0 < p.2 ∧ IsCoprime p.1 p.2}.indicator
          (fun p => ((binaryFormValue q p.1 p.2 : ℤ) : ℂ) ^ (-s)) p) =
      (q.1 : ℂ) ^ (-s) * riemannZeta (2 * s) + ∑' p : ℕ × ℤ,
        (((q.1 : ℝ) * p.2 ^ 2 + q.2.1 * p.2 * ((p.1 : ℝ) + 1) + q.2.2 * ((p.1 : ℝ) + 1) ^ 2 : ℝ) :
          ℂ) ^ (-s) := by
  obtain ⟨-, h1, h2, h3⟩ := positiveDefiniteForm_latticeSums ha hD hs
  have hinj : Function.Injective fun p : ℕ × ℤ => (p.2, (p.1 : ℤ) + 1) := by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by exact_mod_cast (by linarith [h.2] : (p.1 : ℤ) = p'.1)) h.1
  have hY : ∑' p : ℤ × ℤ, {p : ℤ × ℤ | 0 < p.2}.indicator
      (fun p => ((q.1 * p.1 ^ 2 + q.2.1 * p.1 * p.2 + q.2.2 * p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) p =
      ∑' p : ℕ × ℤ, (((q.1 : ℝ) * p.2 ^ 2 + q.2.1 * p.2 * ((p.1 : ℝ) + 1) +
        q.2.2 * ((p.1 : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^ (-s) := by
    rw [← hinj.tsum_eq]
    · refine tsum_congr fun p => ?_
      rw [Set.indicator_of_mem (s := {p : ℤ × ℤ | 0 < p.2})
        (show (p.2, (p.1 : ℤ) + 1) ∈ {p : ℤ × ℤ | 0 < p.2} by
          simp only [Set.mem_ofPred_eq]; positivity)]
      push_cast; ring_nf
    · intro x hx
      have h0 : 0 < x.2 := by
        by_contra h
        exact hx (Set.indicator_of_notMem (s := {p : ℤ × ℤ | 0 < p.2})
          (show x ∉ {p : ℤ × ℤ | 0 < p.2} from h) _)
      exact ⟨((x.2 - 1).toNat, x.1), Prod.ext rfl (by
        change ((x.2 - 1).toNat : ℤ) + 1 = x.2; omega)⟩
  have h3' : ∑' p : ℤ × ℤ, {p : ℤ × ℤ | 0 < p.2 ∧ IsCoprime p.1 p.2}.indicator
      (fun p => ((binaryFormValue q p.1 p.2 : ℤ) : ℂ) ^ (-s)) p =
      (1 / 2 : ℂ) * ∑' p : ℤ × ℤ, {p : ℤ × ℤ | IsCoprime p.1 p.2}.indicator
        (fun p => ((q.1 * p.1 ^ 2 + q.2.1 * p.1 * p.2 + q.2.2 * p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) p -
        (q.1 : ℂ) ^ (-s) := by
    rw [h3]; unfold binaryFormValue; ring
  rw [h3', ← hY]
  linear_combination (1 / 2 : ℂ) * h2.symm + h1

end CoprimeRepresentationCount

open CoprimeRepresentationCount

/-- **The coprime representation numbers of a positive definite form.** Let
`q(m, n) = a m² + b m n + c n²` with integers `a > 0` and `b² - 4ac < 0`, and let `r*_q(k)` be the
number of `(m, n) ∈ ℤ × ℤ_{≥1}` with `gcd(m, n) = 1` and `q(m, n) = k`. Then for `Re s > 1` the
series `Σ_k r*_q(k) k^{-s}` converges absolutely, and
$$\zeta(2s) \Bigl(a^{-s} + \sum_{k \ge 1} r^*_q(k) k^{-s}\Bigr) = a^{-s} \zeta(2s) +
  \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} q(m, n)^{-s}.$$

Here `gcd(m, n) = 1` is `IsCoprime m n`, `q(m, n)` is
`MetaMathlibExt.binaryFormValue (a, b, c) m n`, `n ≥ 1` on the right is written `k + 1` for
`k : ℕ`, and `ζ` is Mathlib's `riemannZeta`. Background, not proved here: when `-d` is a field
discriminant with `d > 4`, Oesterlé's expansion (1.3.2) of `ζ_K(s)/ζ(2s)` (§1.3, p. 312) has
`a^{-s} + Σ r*_q(k) k^{-s}` as the term of a reduced form `q` of discriminant `-d`, and the identity
is his passage from (1.3.2) to (1.3.1). For instance, for `q = m² + n²` (`d = 4`) the
coefficient at `1` of this series is `2`, against `1` in `ζ_{ℚ(i)}(s)/ζ(2s)`.

Source: recomputed from J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*,
Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.1) and (1.3.2) (§1.3,
p. 312). -/
theorem zeta_mul_LSeries_coprimeRepresentationCount {q : ℤ × ℤ × ℤ} (ha : 0 < q.1)
    (hD : q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((Nat.card {p : ℤ × ℤ //
        0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n} : ℝ) : ℂ)) s ∧
      riemannZeta (2 * s) * ((q.1 : ℂ) ^ (-s) + L (fun n => ((Nat.card {p : ℤ × ℤ //
        0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n} : ℝ) : ℂ)) s) =
        (q.1 : ℂ) ^ (-s) * riemannZeta (2 * s) + ∑' p : ℕ × ℤ,
          (((q.1 : ℝ) * p.2 ^ 2 + q.2.1 * p.2 * ((p.1 : ℝ) + 1) + q.2.2 * ((p.1 : ℝ) + 1) ^ 2 :
            ℝ) : ℂ) ^ (-s) := by
  have h := hasSum_count ha hD hs
  exact ⟨h.summable, by rw [LSeries, h.tsum_eq]; exact zeta_mul_coprime_sum ha hD hs⟩

end MetaMathlibExt
