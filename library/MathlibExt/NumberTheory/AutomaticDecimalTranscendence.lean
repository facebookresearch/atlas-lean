/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Loxton–van der Poorten conjecture on lacunary decimal numbers (Waldschmidt, Conj. 5.4)

M. Waldschmidt, Open Diophantine Problems, Conjecture 5.4 (Loxton and van der Poorten): let
`(n_i)_{i ≥ 0}` be an increasing sequence of positive integers. Assume there is a prime `p` such
that `∑ z^{n_i} ∈ 𝔽_p[[z]]` is algebraic over `𝔽_p(z)` and irrational (not in `𝔽_p(z)`). Then the
real number `∑ 10^{-n_i}` is transcendental.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Rows
import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Period
import MathlibExt.RingTheory.PowerSeries.Christol

/-!
# From finite-field series to real decimal values

`MetaMathlibExt.christol_theorem` gives the finite kernel of the coefficients. Reading its
zeros and ones as rational digits gives a Mahler system. The argument for that system uses
`MetaMathlibExt.nishioka_algebraic_kMahler_is_rational` for the finite extension of relation
coefficients, not for any assertion about real values. A separate argument with decimal tails
rules out rational values.
-/

open scoped RatFunc
open MetaMathlibExt AutomaticDecimalTranscendence

private theorem automatic_indicator (p : ℕ) [Fact p.Prime] (u : ℕ → ℕ)
    (hu : ∀ i, u i ≤ 1)
    (ha : IsAlgebraic (RatFunc (ZMod p))
      (PowerSeries.mk (fun i => (u i : ZMod p)) : LaurentSeries (ZMod p))) :
    IsKAutomatic p (fun i => (u i : ℚ)) := by
  classical
  let F := PowerSeries.mk (fun i => (u i : ZMod p))
  have := polynomialTower (ZMod p)
  have hF : IsAlgebraic (Polynomial (ZMod p)) F := by
    rw [← isAlgebraic_algebraMap_iff (A := LaurentSeries (ZMod p))
      HahnSeries.ofPowerSeries_injective,
      IsFractionRing.isAlgebraic_iff _ (RatFunc (ZMod p)) _]
    exact ha
  obtain ⟨hp, hk⟩ := (christol_theorem (ZMod p) p p 1 Fact.out (Nat.card_zmod p)
    (pow_one _).symm (by decide) F).mp hF
  let readBit := fun x : ZMod p => if x = 0 then (0 : ℚ) else 1
  have he (n : ℕ) : readBit (PowerSeries.coeff n F) = (u n : ℚ) := by
    have hb := hu n
    rcases (show u n = 0 ∨ u n = 1 by omega) with h | h <;> simp [F, readBit, h]
  refine ⟨hp, Set.finite_coe_iff.mpr ?_⟩
  apply ((Set.finite_coe_iff.mp hk).image (fun b => readBit ∘ b)).subset
  rintro _ ⟨e, r, hr, rfl⟩
  exact ⟨fun n => PowerSeries.coeff (p ^ e * n + r) F, ⟨e, r, hr, rfl⟩,
    funext fun n => he _⟩

private theorem indicator_sum (n : ℕ → ℕ) (hn : StrictMono n) (u : ℕ → ℕ)
    (hu : ∀ k, u k = 1 ↔ k ∈ Set.range n) (hb : ∀ k, u k ≤ 1) :
    (∑' i, (10 : ℝ)⁻¹ ^ n i) = ∑' k, (u k : ℝ) * (10 : ℝ)⁻¹ ^ k := by
  let f (k : ℕ) := (u k : ℝ) * (10 : ℝ)⁻¹ ^ k
  have hs : Function.support f ⊆ Set.range n := by
    intro k hk
    apply (hu k).mp
    have h : u k ≠ 0 := by
      intro he
      exact hk (by simp [f, he])
    exact le_antisymm (hb k) (Nat.one_le_iff_ne_zero.mpr h)
  refine Eq.trans ?_ (hn.injective.tsum_eq hs)
  apply tsum_congr
  intro i
  simp [(hu (n i)).mpr (Set.mem_range_self i)]

@[expose] public section

namespace MathlibExt.NumberTheory.LoxtonVanDerPoortenLacunaryAMR86Problem0067Wanted

/-!
Source: M. Waldschmidt, Open Diophantine Problems, Moscow Math. J. 4 (2004), arXiv:math/0312440,
Conjecture 5.4 (Loxton and van der Poorten). UnsolvedMath record UM-08700067 (`AMR-086-0067`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Algebraicity and rationality of `∑ z^{n_i}` are taken in the field `𝔽_p((z))` of Laurent series,
made an `𝔽_p(z)`-algebra by Mathlib's (scoped) `RatFunc.liftAlgebra`, the embedding of `𝔽_p(z)`
extending `𝔽_p[z] ⊆ 𝔽_p((z))`. Increasing means strictly increasing, and positivity is `0 < n 0`.
Transcendental means over `ℚ`.
-/

/-- The real number `∑_i 10^{-n_i}`. -/
noncomputable def decimalLacunary (n : ℕ → ℕ) : ℝ :=
  ∑' i, (10 : ℝ)⁻¹ ^ n i

open Classical in
/-- The power series `∑_i z^{n_i}` with coefficients in `ZMod p` (`ℤ/pℤ`, so in `𝔽_p[[z]]` only when
`p` is prime): the coefficient of `z^k` is `1` if `k` is one of the `n_i` and `0` otherwise. -/
noncomputable def lacunarySeries (p : ℕ) (n : ℕ → ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun k => if k ∈ Set.range n then 1 else 0

open scoped RatFunc in
/-- The conjecture of Loxton and van der Poorten in Waldschmidt's form (Open Diophantine Problems,
Conjecture 5.4): let `(n_i)` be a strictly increasing sequence of positive integers and `p` a prime
such that `∑ z^{n_i} ∈ 𝔽_p[[z]]` is algebraic over `𝔽_p(z)` and not in `𝔽_p(z)` (inside the field of
Laurent series `𝔽_p((z))`, an `𝔽_p(z)`-algebra through Mathlib's scoped `RatFunc.liftAlgebra`); then
`∑ 10^{-n_i}` is transcendental. -/
def loxtonVanDerPoortenConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ → ℕ), StrictMono n → 0 < n 0 →
    IsAlgebraic (RatFunc (ZMod p)) (lacunarySeries p n : LaurentSeries (ZMod p)) →
    (lacunarySeries p n : LaurentSeries (ZMod p)) ∉
      Set.range (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) →
    Transcendental ℚ (decimalLacunary n)

/--
Resolved true: Adamczewski and Bugeaud proved that irrational automatic numbers are transcendental
(Theorem 2) and, with Christol's theorem, that `∑ u_k X^k ∈ 𝔽_p[[X]]` and `∑ u_k b^{-k}` are both
algebraic only when both are rational (Theorem 7); for `u` the indicator of `{n_i}` and `b = 10` an
algebraic irrational series forces `∑ 10^{-n_i}` to be transcendental. Source: M. Waldschmidt, Open
Diophantine Problems, Moscow Math. J. 4 (2004), arXiv:math/0312440, Conjecture 5.4 (Loxton and van
der Poorten); resolution: B. Adamczewski and Y. Bugeaud, On the complexity of algebraic numbers I.
Expansions in integer bases, Ann. of Math. (2) 165 (2007), 547-565, arXiv:math/0511674, Theorem 7
(§7): for b ≥ 2 and p prime, ∑ u_k X^k and ∑ u_k b^{-k} are both algebraic (over 𝔽_p(X) and over ℚ)
if and only if they are rational; with u the indicator of {n_i} and b = 10 this is the conjecture.
Theorem 2 (irrational automatic numbers are transcendental) with Christol's theorem gives Theorem 7,
https://arxiv.org/abs/math/0511674.
-/
public theorem loxtonVanDerPoortenConjecture_holds : loxtonVanDerPoortenConjecture := by
  classical
  -- The argument also allows a digit in position zero.
  intro p _ n hn _hpos ha hr
  let u := fun k => if k ∈ Set.range n then 1 else 0
  have hb (k) : u k ≤ 1 := by unfold u; split <;> simp
  have hf : lacunarySeries p n = PowerSeries.mk (fun k => (u k : ZMod p)) := by
    ext k
    simp only [lacunarySeries, PowerSeries.coeff_mk, u]
    split <;> simp
  rw [hf] at ha hr
  rw [decimalLacunary, indicator_sum n hn u (fun k => by simp [u]) hb]
  have hu (k) : |((u k : ℚ) : ℝ)| ≤ 1 := by
    unfold u
    split <;> norm_num
  have hi (q : ℚ) : (∑' k, ((u k : ℚ) : ℝ) * (10 : ℝ)⁻¹ ^ k) ≠ q := by
    intro he
    apply hr
    apply rational_of_decimal _ u hb q
    simpa only [Rat.cast_natCast] using he
  simpa only [Rat.cast_natCast] using
    automatic_decimal p (fun k => (u k : ℚ)) hu (automatic_indicator p u hb ha) hi

end MathlibExt.NumberTheory.LoxtonVanDerPoortenLacunaryAMR86Problem0067Wanted
