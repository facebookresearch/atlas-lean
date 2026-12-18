/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Defs
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs
public import MathlibExt.NumberTheory.AdmissibleFinsetSmallPrimes
public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.NumberTheory.MaynardSmallGaps.LevelOfDistribution
import MathlibExt.NumberTheory.MaynardSmallGaps.SmoothProfileDensity
import MathlibExt.NumberTheory.MaynardVariationalBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.MaynardSmallGaps.AdmissibleTuples
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.MaynardSieve.Main
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

/-!
# Small gaps between primes: Maynard's and GPY's theorems

Statements from Maynard's *Small gaps between primes* and from Goldston, Pintz and Yıldırım's
*Primes in tuples I* (see the references below).

Throughout, `p_n = Nat.nth Nat.Prime n` is the `n`-th prime counted from `p_0 = 2`, and a
statement `lim inf_n (p_{n+m} - p_n) ≤ B` is written `∃ᶠ n in atTop, p_{n+m} - p_n ≤ B`.

Level of distribution. Both papers assume that the primes have level of distribution `ϑ`: an
averaged Bombieri–Vinogradov estimate for moduli up to `x^{ϑ - ε}` (Maynard (1.3) with `π(x; q, a)`,
GPY (1.3)-(1.4) with `θ(N; q, a)`). Here this hypothesis is the conjunction of the dyadic von
Mangoldt estimates `Polymath8b.ElliottHalberstamAt θ` for all `θ < ϑ`, and the Elliott–Halberstam
conjecture is `Polymath8b.ElliottHalberstam`, as in `WantedExt.NumberTheory.PrimeGapBounds`. So the
papers' hypothesis is in cumulative form, with `π` or `θ`, while the Lean one is in dyadic form,
with `ψ`; passing between these forms is standard but is not formalised here.

The unconditional theorems use the level of distribution `θ < 1/2` that the Bombieri–Vinogradov
theorem (`MetaMathlibExt.NumberTheory.PrimeCounting.bombieriVinogradov`) gives
(`MathlibExt.NumberTheory.MaynardSmallGaps.elliottHalberstamAt_of_bombieriVinogradovBound`). Every
theorem goes through Maynard's sieve asymptotics at a level of distribution
(`MathlibExt.NumberTheory.MaynardSieve.maynardAsymptotics_of_level`: the limits of his
Proposition 4.1 in existential form, for smooth profiles with closed support in the interior of
the simplex and `I_k(F) ≠ 0`, proved by building his weights) and the reductions below.

## References

* [J. Maynard, *Small gaps between primes*][maynard2015smallgaps]
* [D. A. Goldston, J. Pintz and C. Y. Yıldırım, *Primes in tuples I*][goldston2009primestuples]
* [D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many
  primes* (Claim 2.2)][polymath2014variants]
-/

/-!
## Maynard's sieve: from the asymptotics to prime-rich admissible tuples

The combinatorial and limiting steps between weights with Maynard's sieve asymptotics
(`MathlibExt.NumberTheory.MaynardSieve.MaynardAsymptotics θ`) and the theorems of Maynard's paper:
if `ρ < θ M_k / 2` and `H` is an admissible set of `k` shifts, infinitely many `n` have more than
`ρ` of the `n + h`, `h ∈ H`, prime (Maynard's Proposition 4.2, with a smooth profile approximating
`M_k`, whose closed support lies in the interior of the simplex: this approximation is derived
here); `M_k → ∞`; the Bombieri–Vinogradov theorem gives level `1/2`; subsets and translates of
admissible sets are admissible, the number of prime translates is monotone in the set of shifts,
and infinitely many prime-rich translates give one `m`-subset with infinitely many prime
translates.

Source: [J. Maynard, *Small gaps between primes* (Propositions 4.1–4.3 and Section
4)][maynard2015smallgaps].
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSmallGaps

open Filter Topology MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting

/-- **Subsets of admissible sets are admissible.** If `T` is an admissible finite set of integers
and `S ⊆ T`, then `S` is admissible: a residue class missed by `T` is missed by `S`. -/
private theorem isAdmissibleFinset_of_subset {S T : Finset ℤ}
    (hT : MetaMathlibExt.IsAdmissibleFinset T)
    (hST : S ⊆ T) : MetaMathlibExt.IsAdmissibleFinset S :=
  fun p hp => (hT p hp).imp fun _ hr h hh => hr h (hST hh)

/-- **Translates of admissible sets are admissible.** If `S` is an admissible finite set of
integers and `t` is an integer, then `S + t = {s + t : s ∈ S}` is admissible: if `S` misses the
class of `r` modulo `p`, then `S + t` misses the class of `r + t`. -/
private theorem isAdmissibleFinset_image_add {S : Finset ℤ}
    (hS : MetaMathlibExt.IsAdmissibleFinset S)
    (t : ℤ) : MetaMathlibExt.IsAdmissibleFinset (S.image (· + t)) := by
  intro p hp
  obtain ⟨r, hr⟩ := hS p hp
  refine ⟨r + t, fun h hh heq => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hh
  push_cast at heq
  exact hr s hs (add_right_cancel heq)

/-- **`primeShiftCount` is monotone in the set of shifts.** If `H' ⊆ H`, then for every `n` the
number of `h ∈ H'` with `n + h` prime is at most the number of `h ∈ H` with `n + h` prime. -/
private theorem primeShiftCount_mono {H' H : Finset ℕ} (h : H' ⊆ H) (n : ℕ) :
    primeShiftCount H' n ≤ primeShiftCount H n :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- **One `m`-subset catches infinitely many prime translates.** If infinitely many `n` have at
least `m` of the `n + h`, `h ∈ H`, prime, then some `m`-element subset `B ⊆ H` has `n + b` prime
for every `b ∈ B` for infinitely many `n` (pigeonhole over the finitely many `m`-subsets of `H`).

Source: [J. Maynard, *Small gaps between primes* (Section 4, proof of Theorem
1.2)][maynard2015smallgaps]. -/
private theorem exists_subset_card_eq_infinite_of_infinite_le_primeShiftCount (H : Finset ℕ) (m : ℕ)
    (h : {n : ℕ | m ≤ primeShiftCount H n}.Infinite) :
    ∃ B ⊆ H, B.card = m ∧ {n : ℕ | ∀ b ∈ B, (n + b).Prime}.Infinite := by
  classical
  have hsub : ∀ n : {n : ℕ | m ≤ primeShiftCount H n},
      ∃ B ∈ H.powersetCard m, ∀ b ∈ B, (n.1 + b).Prime := by
    rintro ⟨n, hn⟩
    obtain ⟨B, hB, hcard⟩ :=
      Finset.exists_subset_card_eq (s := H.filter fun h => (n + h).Prime) hn
    exact ⟨B, Finset.mem_powersetCard.mpr ⟨hB.trans (Finset.filter_subset _ _), hcard⟩,
      fun b hb => (Finset.mem_filter.mp (hB hb)).2⟩
  choose f hfmem hfprime using hsub
  have : Infinite {n : ℕ | m ≤ primeShiftCount H n} := h.to_subtype
  let g : {n : ℕ | m ≤ primeShiftCount H n} → H.powersetCard m := fun n => ⟨f n, hfmem n⟩
  obtain ⟨B, hB⟩ := Finite.exists_infinite_fiber g
  refine ⟨B.1, (Finset.mem_powersetCard.mp B.2).1, (Finset.mem_powersetCard.mp B.2).2, ?_⟩
  have hinj : Set.InjOn (fun n : {n : ℕ | m ≤ primeShiftCount H n} => n.1) (g ⁻¹' {B}) :=
    fun a _ b _ hab => Subtype.ext hab
  have himg : (fun n : {n : ℕ | m ≤ primeShiftCount H n} => n.1) '' (g ⁻¹' {B}) ⊆
      {n | ∀ b ∈ B.1, (n + b).Prime} := by
    rintro _ ⟨n, hn, rfl⟩ b hb
    have hfn : f n = B.1 := congrArg Subtype.val (Set.mem_singleton_iff.mp hn)
    exact hfprime n b (by rw [hfn]; exact hb)
  exact Set.Infinite.mono himg (Set.Infinite.image hinj (Set.infinite_coe_iff.mp hB))

/-- **Maynard's Proposition 4.2 from the asymptotics of Proposition 4.1.** Let `θ > 0` be such
that Maynard's sieve asymptotics hold at level `θ`, let `H` be an admissible set of `k = #H`
non-negative integers and let `ρ` be real with `2ρ / θ < M_k`. Then infinitely many `n` have more
than `ρ` of the `n + h`, `h ∈ H`, prime. A smooth profile with ratio above `2ρ / θ` exists because
smooth profiles with closed support in the interior of the simplex approximate `M_k`.

Source: [J. Maynard, *Small gaps between primes* (Proposition 4.2 and its
proof)][maynard2015smallgaps], whose proof approximates a Riemann-integrable profile by a smooth
one; the approximation by smooth profiles with closed support in the interior of the simplex is
derived here. -/
private theorem infinite_lt_primeShiftCount_of_maynardAsymptotics {θ : ℝ} (hθ : 0 < θ)
    (hMA : MaynardAsymptotics θ) (H : Finset ℕ)
    (hH : MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ))) (ρ : ℝ)
    (hρ : 2 * ρ / θ < maynardM H.card) :
    {n : ℕ | ρ < primeShiftCount H n}.Infinite := by
  obtain ⟨F, hF, hr⟩ := exists_isSmoothMaynardProfile_lt_maynardRatio H.card _ hρ
  have hI : 0 < maynardI H.card F :=
    lt_of_le_of_ne (MeasureTheory.integral_nonneg fun x => sq_nonneg (F x)) (Ne.symm hF.2.2)
  refine infinite_lt_primeShiftCount_of_maynard_asymptotics H θ ρ (maynardI H.card F)
    (∑ m, maynardJ H.card m F) hI ?_ (θ / 2) (half_pos hθ)
    (fun δ hδ hδlt => hMA H.card H rfl hH F hF δ hδ hδlt)
  have h2 : 2 * ρ < (∑ m, maynardJ H.card m F) / maynardI H.card F * θ :=
    (div_lt_iff₀ hθ).mp hr
  have he : θ / 2 * ((∑ m, maynardJ H.card m F) / maynardI H.card F) =
      (∑ m, maynardJ H.card m F) / maynardI H.card F * θ / 2 := by ring
  rw [he]
  linarith

/-- **`M_k` tends to infinity.** For every real `c` there is `K` with `c < M_k` for all `k ≥ K`;
this follows from `M_k > log k - 2 log log k - 2` for large `k`.

Source: [J. Maynard, *Small gaps between primes* (Proposition 4.3(3))][maynard2015smallgaps]. -/
private theorem exists_lt_maynardM (c : ℝ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → c < maynardM k := by
  obtain ⟨K₀, hK₀⟩ := WantedExt.NumberTheory.MaynardVariationalBounds.eventually_log_sub_lt_maynardM
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun k : ℕ => Real.log (Real.log k) / Real.log k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((hlog.eventually (eventually_ge_atTop (2 * c + 6))).and
      ((hlog.eventually (eventually_gt_atTop 0)).and
        (hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))))
  refine ⟨max K₀ K₁, fun k hk => ?_⟩
  obtain ⟨hL, hL0, hr⟩ := hK₁ k (le_of_max_le_right hk)
  have h := hK₀ k (le_of_max_le_left hk)
  rw [div_lt_iff₀ hL0] at hr
  linarith

/-- **Level `1/2` from the Bombieri–Vinogradov theorem.** If the Bombieri–Vinogradov bound holds
and Maynard's sieve asymptotics hold at every level `θ ≤ 1` at which the primes have level of
distribution `θ'` for all `θ' < θ`, then Maynard's sieve asymptotics hold at level `1/2`: the
Bombieri–Vinogradov theorem says that the primes have level of distribution `θ` for every
`θ < 1/2`.

Source: [J. Maynard, *Small gaps between primes* (the paragraph after
(1.3))][maynard2015smallgaps]. -/
private theorem maynardAsymptotics_half_of_bombieriVinogradovBound (hBV : BombieriVinogradovBound)
    (hMay : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      (∀ θ' : ℝ, 0 < θ' → θ' < θ → WantedExt.NumberTheory.Polymath8b.ElliottHalberstamAt θ') →
        MaynardAsymptotics θ) :
    MaynardAsymptotics (1 / 2) :=
  hMay (1 / 2) (by norm_num) (by norm_num) fun θ' h0 h1 =>
    elliottHalberstamAt_of_bombieriVinogradovBound hBV θ' h0 h1

end MathlibExt.NumberTheory.MaynardSmallGaps

end

/-!
## Small gaps between primes: Maynard's and GPY's theorems from the sieve asymptotics

The theorems below are first proved from two hypotheses, the Bombieri–Vinogradov bound
`MetaMathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovBound` and weights with Maynard's sieve
asymptotics `MathlibExt.NumberTheory.MaynardSieve.MaynardAsymptotics θ` at every level `θ ≤ 1` at
which the primes have level of distribution `θ'` for all `θ' < θ`, and then unconditionally, since
both hypotheses are theorems: bounded gaps between `m + 1` primes and Maynard's Theorem 1.1
(`lim inf (p_{n+m} - p_n) ≪ m³ e^{4m}`); his Theorem 1.2 (a positive proportion of the `m`-subsets
of any large finite set of integers have infinitely many prime translates); his Theorem 1.4
(`lim inf (p_{n+2} - p_n) ≤ 600` under Elliott–Halberstam); and the two sentences of Goldston,
Pintz and Yıldırım's Theorem 1.

Sources: [J. Maynard, *Small gaps between primes* (Theorems 1.1, 1.2 and 1.4 and Section
4)][maynard2015smallgaps]; [D. A. Goldston, J. Pintz and C. Y. Yıldırım, *Primes in tuples I*
(Theorem 1)][goldston2009primestuples].
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSmallGaps

open Filter MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting
  WantedExt.NumberTheory.Polymath8b

/-! ### Elementary inequalities for the choice of `k` in Theorem 1.1 -/

private theorem sub_two_log_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    a - 2 * Real.log a ≤ b - 2 * Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : Real.log b - Real.log a ≤ b / a - 1 := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have h2 : b / a - 1 ≤ (b - a) / 2 := by
    rw [div_sub_one ha0.ne']
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) ha
  linarith

private theorem exp_two_gt : (7.38 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

private theorem key_ineq {m : ℝ} (hm : 3 ≤ m) :
    4 * m < (6 + 2 * Real.log m + 4 * m) - 2 * Real.log (6 + 2 * Real.log m + 4 * m) - 2 := by
  have hm0 : 0 < m := by linarith
  have hlogm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hL : 6 + 2 * Real.log m + 4 * m < Real.exp 2 * m := by
    have := exp_two_gt; nlinarith
  have hL0 : 0 < 6 + 2 * Real.log m + 4 * m := by linarith
  have hlt : Real.log (6 + 2 * Real.log m + 4 * m) < 2 + Real.log m := by
    have := Real.log_lt_log hL0 hL
    rwa [Real.log_mul (Real.exp_pos 2).ne' hm0.ne', Real.log_exp] at this
  linarith

private theorem log_x {m : ℝ} (hm : 0 < m) :
    Real.log (Real.exp 6 * m ^ 2 * Real.exp (4 * m)) = 6 + 2 * Real.log m + 4 * m := by
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (Real.exp_pos _).ne'
    (by positivity), Real.log_exp, Real.log_exp, Real.log_pow]
  push_cast; ring

private theorem large_k_bounds (m : ℕ) (hm : 3 ≤ m) :
    let k := ⌈Real.exp 6 * (m : ℝ) ^ 2 * Real.exp (4 * m)⌉₊
    4 * (m : ℝ) < Real.log k - 2 * Real.log (Real.log k) - 2 ∧ m ≤ k ∧
      (k : ℝ) * Real.log k ≤ 26 * Real.exp 6 * (m : ℝ) ^ 3 * Real.exp (4 * m) := by
  intro k
  set x := Real.exp 6 * (m : ℝ) ^ 2 * Real.exp (4 * m) with hx
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have he6 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have he4 : 1 ≤ Real.exp (4 * m) := Real.one_le_exp (by positivity)
  have hmx : (m : ℝ) ≤ x := by
    have : (m : ℝ) ≤ m ^ 2 := by nlinarith
    calc (m : ℝ) ≤ m ^ 2 := this
      _ = 1 * m ^ 2 * 1 := by ring
      _ ≤ x := by rw [hx]; gcongr
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hxk : x ≤ k := Nat.le_ceil x
  have hk0 : (0 : ℝ) < k := by linarith
  have hkx : (k : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have hlogx := log_x hm0
  rw [← hx] at hlogx
  have hlogk : 6 + 2 * Real.log m + 4 * m ≤ Real.log k := by
    rw [← hlogx]; exact Real.log_le_log hx0 hxk
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hmono := sub_two_log_le (a := 6 + 2 * Real.log m + 4 * m) (b := Real.log k)
      (by linarith) hlogk
    have := key_ineq hm3
    linarith
  · exact_mod_cast hmx.trans hxk
  · have hlogk' : Real.log k ≤ 13 * m := by
      have h1 : Real.log k ≤ Real.log (2 * x) := Real.log_le_log hk0 hkx
      rw [Real.log_mul (by norm_num) hx0.ne', hlogx] at h1
      have h2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      have h3 : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
      linarith
    have hlk0 : 0 ≤ Real.log k := by linarith
    calc (k : ℝ) * Real.log k ≤ (2 * x) * (13 * m) := by gcongr
      _ = 26 * Real.exp 6 * (m : ℝ) ^ 3 * Real.exp (4 * m) := by rw [hx]; ring

/-! ### Counting for Theorem 1.2 -/

private theorem choose_le_mul_card_good (A' : Finset ℤ) (k m : ℕ) (hmk : m ≤ k) (hk : k ≤ A'.card)
    (good : Finset ℤ → Prop) [DecidablePred good]
    (h : ∀ S ⊆ A', S.card = k → ∃ B ⊆ S, B.card = m ∧ good B) :
    A'.card.choose m ≤
      k.choose m * (A'.powerset.filter fun B => B.card = m ∧ good B).card := by
  classical
  set G := A'.powerset.filter fun B => B.card = m ∧ good B
  have hex : ∀ S : Finset ℤ, ∃ B : Finset ℤ,
      S ∈ A'.powersetCard k → B ⊆ S ∧ B.card = m ∧ good B := by
    intro S
    by_cases hS : S ∈ A'.powersetCard k
    · obtain ⟨B, hB, hc, hg⟩ :=
        h S (Finset.mem_powersetCard.mp hS).1 (Finset.mem_powersetCard.mp hS).2
      exact ⟨B, fun _ => ⟨hB, hc, hg⟩⟩
    · exact ⟨∅, fun h' => absurd h' hS⟩
  choose g hg using hex
  set n := (A'.card - m).choose (k - m)
  have hfib : ∀ B ∈ (A'.powersetCard k).image g,
      ((A'.powersetCard k).filter fun S => g S = B).card ≤ n := by
    intro B hB
    obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hBS₀, hBc, -⟩ := hg S₀ hS₀
    have hBA : g S₀ ⊆ A' := hBS₀.trans (Finset.mem_powersetCard.mp hS₀).1
    calc ((A'.powersetCard k).filter fun S => g S = g S₀).card
        ≤ ((A' \ g S₀).powersetCard (k - m)).card := by
          refine Finset.card_le_card_of_injOn (fun S => S \ g S₀) ?_ ?_
          · intro S hS
            obtain ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
            obtain ⟨hSA, hSc⟩ := Finset.mem_powersetCard.mp hS1
            have hBS : g S₀ ⊆ S := hS2 ▸ (hg S hS1).1
            refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSA le_rfl, ?_⟩
            rw [Finset.card_sdiff_of_subset hBS, hSc, hBc]
          · intro S hS T hT hST
            obtain ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
            obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
            have hBS : g S₀ ⊆ S := hS2 ▸ (hg S hS1).1
            have hBT : g S₀ ⊆ T := hT2 ▸ (hg T hT1).1
            have h1 := Finset.sdiff_union_of_subset hBS
            have h2 := Finset.sdiff_union_of_subset hBT
            simp only at hST
            rw [← h1, ← h2, hST]
      _ = n := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hBA, hBc]
  have himg : (A'.powersetCard k).image g ⊆ G := by
    intro B hB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hBS, hBc, hgood⟩ := hg S hS
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hBS.trans (Finset.mem_powersetCard.mp hS).1), hBc, hgood⟩
  have h1 : A'.card.choose k ≤ n * G.card := by
    have := Finset.card_le_mul_card_image (A'.powersetCard k) n hfib
    rw [Finset.card_powersetCard] at this
    exact this.trans (Nat.mul_le_mul_left _ (Finset.card_le_card himg))
  have hn : 0 < n := Nat.choose_pos (by omega)
  have h2 := Nat.choose_mul (n := A'.card) hmk
  have h3 : A'.card.choose m * n ≤ k.choose m * G.card * n := by
    rw [← h2]
    calc A'.card.choose k * k.choose m ≤ n * G.card * k.choose m := Nat.mul_le_mul_right _ h1
      _ = k.choose m * G.card * n := by ring
  exact Nat.le_of_mul_le_mul_right h3 hn

private theorem pow_mul_choose_le {c : ℝ} (hc : 0 < c) (m r r' : ℕ) (hr' : c * r ≤ r')
    (hr : 2 * m ≤ c * r) :
    (c / 2) ^ m * (r.choose m : ℝ) ≤ r'.choose m := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hup : (m.factorial : ℝ) * r.choose m ≤ (r : ℝ) ^ m := by
    have := Nat.descFactorial_le_pow r m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have hlow : ((r' + 1 - m : ℕ) : ℝ) ^ m ≤ (m.factorial : ℝ) * r'.choose m := by
    have := Nat.pow_sub_le_descFactorial r' m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have hbase : c / 2 * r ≤ ((r' + 1 - m : ℕ) : ℝ) := by
    have hm : (m : ℝ) ≤ r' := by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have hm' : m ≤ r' + 1 := by exact_mod_cast (show (m : ℝ) ≤ r' + 1 by linarith)
    rw [Nat.cast_sub hm']
    push_cast
    linarith
  have hcr : 0 ≤ c / 2 * r := by positivity
  calc (c / 2) ^ m * (r.choose m : ℝ) = (c / 2) ^ m * (m.factorial * r.choose m) / m.factorial := by
        field_simp
    _ ≤ (c / 2) ^ m * (r : ℝ) ^ m / m.factorial := by gcongr
    _ = (c / 2 * r) ^ m / m.factorial := by rw [mul_pow]
    _ ≤ ((r' + 1 - m : ℕ) : ℝ) ^ m / m.factorial := by gcongr
    _ ≤ (m.factorial : ℝ) * r'.choose m / m.factorial := by gcongr
    _ = r'.choose m := by field_simp

private theorem exists_good_subset (k m : ℕ) (hm : 1 ≤ m)
    (hgood : ∀ H : Finset ℕ, H.card = k →
      MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ)) →
      ∃ B ⊆ H, B.card = m ∧ {n : ℕ | ∀ b ∈ B, (n + b).Prime}.Infinite)
    (hmk : m ≤ k) (S : Finset ℤ) (hS : MetaMathlibExt.IsAdmissibleFinset S) (hcard : S.card = k) :
    ∃ B ⊆ S, B.card = m ∧ {n : ℤ | ∀ b ∈ B, (n + b).toNat.Prime}.Infinite := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set s₀ := S.min' hne
  have hs₀ : ∀ s ∈ S, s₀ ≤ s := fun s hs => S.min'_le s hs
  set H : Finset ℕ := S.image fun s => (s - s₀).toNat with hHdef
  have hinj : Set.InjOn (fun s : ℤ => (s - s₀).toNat) S := by
    intro a ha b hb hab
    have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr (hs₀ a ha))
    have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr (hs₀ b hb))
    simp only at hab
    omega
  have hHcard : H.card = k := by rw [Finset.card_image_of_injOn hinj, hcard]
  have hHimg : H.image (fun h : ℕ => (h : ℤ)) = S.image (· + -s₀) := by
    rw [hHdef, Finset.image_image]
    refine Finset.image_congr fun s hs => ?_
    simp only [Function.comp_apply]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hs₀ s hs))]
    ring
  obtain ⟨B', hB'H, hB'c, hB'inf⟩ := hgood H hHcard (hHimg ▸ isAdmissibleFinset_image_add hS _)
  refine ⟨B'.image fun b : ℕ => (b : ℤ) + s₀, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hB'H hb)
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hs₀ s hs))]
    simpa using hs
  · rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), hB'c]
  · have himg : (fun n : ℕ => (n : ℤ) - s₀) '' {n : ℕ | ∀ b ∈ B', (n + b).Prime} ⊆
        {n : ℤ | ∀ b ∈ B'.image fun b : ℕ => (b : ℤ) + s₀, (n + b).toNat.Prime} := by
      rintro _ ⟨n, hn, rfl⟩ x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      have : (n : ℤ) - s₀ + ((b : ℤ) + s₀) = ((n + b : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
      exact hn b hb
    exact Set.Infinite.mono himg (hB'inf.image fun a _ b _ hab => by simpa using hab)

/-! ### The theorems -/

/-- At level `1/2`, every admissible `k`-set with `M_k > 4m` has infinitely many translates with
more than `m` primes. -/
private theorem infinite_of_four_mul_lt (hMA : MaynardAsymptotics (1 / 2)) (H : Finset ℕ)
    (hH : MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ))) (ρ : ℝ)
    (hρ : 4 * ρ < maynardM H.card) :
    {n : ℕ | ρ < primeShiftCount H n}.Infinite :=
  infinite_lt_primeShiftCount_of_maynardAsymptotics (by norm_num) hMA H hH ρ
    (by rw [show 2 * ρ / (1 / 2) = 4 * ρ by ring]; exact hρ)

/-- **Maynard–Tao theorem, conditional form.** Assuming the Bombieri–Vinogradov bound and
Maynard's sieve asymptotics at every level of distribution `θ ≤ 1`, for every natural number `m`
there is `B` such that `p_{n+m} - p_n ≤ B` for infinitely many `n`, where `p_n` is the `n`-th
prime counted from `p_0 = 2`.

Source: [J. Maynard, *Small gaps between primes* (abstract and Theorem
1.1)][maynard2015smallgaps]. -/
private theorem frequently_nth_prime_add_sub_le_of_exists_of_bombieriVinogradovBound
    (hBV : BombieriVinogradovBound)
    (hMay : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → (∀ θ' : ℝ, 0 < θ' → θ' < θ → ElliottHalberstamAt θ') →
      MaynardAsymptotics θ) (m : ℕ) :
    ∃ B : ℕ, ∃ᶠ n in atTop, Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n ≤ B := by
  have hMA := maynardAsymptotics_half_of_bombieriVinogradovBound hBV hMay
  obtain ⟨K, hK⟩ := exists_lt_maynardM (4 * m)
  obtain ⟨C, -, hC⟩ := exists_admissible_card_eq_le_mul_log
  obtain ⟨H, hcard, hadm, hle⟩ := hC (max K 2) (le_max_right _ _)
  refine ⟨⌊C * ((max K 2 : ℕ) : ℝ) * Real.log ((max K 2 : ℕ) : ℝ)⌋₊, ?_⟩
  refine frequently_nth_prime_add_sub_le_of_infinite H m _
    (fun a _ b hb => (Nat.le_floor (hle b hb)).trans (Nat.le_add_left _ _)) ?_
  exact infinite_of_four_mul_lt hMA H hadm m (by rw [hcard]; exact hK _ (le_max_left _ _))

/-- The large-`m` case of Theorem 1.1: with `k = ⌈e⁶ m² e^{4m}⌉` and an admissible `k`-set of
diameter `O(k log k)`.

Source: [J. Maynard, *Small gaps between primes* (Section 4, proof of Theorem
1.1)][maynard2015smallgaps]; the explicit choice of `k` is derived here. -/
private theorem large_m (hMA : MaynardAsymptotics (1 / 2)) :
    ∃ m₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, m₀ ≤ m → ∃ᶠ n in atTop,
      ((Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
        C * (m : ℝ) ^ 3 * Real.exp (4 * m) := by
  obtain ⟨K₀, hK₀⟩ := WantedExt.NumberTheory.MaynardVariationalBounds.eventually_log_sub_lt_maynardM
  obtain ⟨C₁, hC₁, hC⟩ := exists_admissible_card_eq_le_mul_log
  refine ⟨max K₀ 3, 26 * C₁ * Real.exp 6, by positivity, fun m hm => ?_⟩
  obtain ⟨h4m, hmk, hklog⟩ := large_k_bounds m (le_of_max_le_right hm)
  set k := ⌈Real.exp 6 * (m : ℝ) ^ 2 * Real.exp (4 * m)⌉₊
  have hk2 : 2 ≤ k := by have := le_of_max_le_right hm; omega
  have hkK : K₀ ≤ k := (le_of_max_le_left hm).trans hmk
  obtain ⟨H, hcard, hadm, hle⟩ := hC k hk2
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hD0 : 0 ≤ C₁ * (k : ℝ) * Real.log k := by positivity
  have hfreq := frequently_nth_prime_add_sub_le_of_infinite H m ⌊C₁ * (k : ℝ) * Real.log k⌋₊
    (fun a _ b hb => (Nat.le_floor (hle b hb)).trans (Nat.le_add_left _ _))
    (infinite_of_four_mul_lt hMA H hadm m (by rw [hcard]; linarith [hK₀ k hkK]))
  refine hfreq.mono fun n hn => ?_
  calc ((Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n : ℕ) : ℝ)
      ≤ (⌊C₁ * (k : ℝ) * Real.log k⌋₊ : ℝ) := by exact_mod_cast hn
    _ ≤ C₁ * (k : ℝ) * Real.log k := Nat.floor_le hD0
    _ = C₁ * ((k : ℝ) * Real.log k) := by ring
    _ ≤ C₁ * (26 * Real.exp 6 * (m : ℝ) ^ 3 * Real.exp (4 * m)) := by gcongr
    _ = 26 * C₁ * Real.exp 6 * (m : ℝ) ^ 3 * Real.exp (4 * m) := by ring

/-- **Maynard's Theorem 1.1, conditional form.** Assuming the Bombieri–Vinogradov bound and
Maynard's sieve asymptotics at every level of distribution `θ ≤ 1`, there is an absolute constant
`C` such that for every natural number `m ≥ 1`, `p_{n+m} - p_n ≤ C m³ e^{4m}` for infinitely many
`n`.

Source: [J. Maynard, *Small gaps between primes* (Theorem 1.1)][maynard2015smallgaps]. -/
private theorem frequently_nth_prime_add_sub_le_cube_mul_exp_of_bombieriVinogradovBound
    (hBV : BombieriVinogradovBound)
    (hMay : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → (∀ θ' : ℝ, 0 < θ' → θ' < θ → ElliottHalberstamAt θ') →
      MaynardAsymptotics θ) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∃ᶠ n in atTop,
      ((Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
        C * (m : ℝ) ^ 3 * Real.exp (4 * m) := by
  obtain ⟨m₀, C₀, hC₀, hlarge⟩ :=
    large_m (maynardAsymptotics_half_of_bombieriVinogradovBound hBV hMay)
  choose B hB using frequently_nth_prime_add_sub_le_of_exists_of_bombieriVinogradovBound hBV hMay
  refine ⟨C₀ + ∑ j ∈ Finset.range m₀, (B j : ℝ), fun m hm => ?_⟩
  have hpow : 1 ≤ (m : ℝ) ^ 3 * Real.exp (4 * m) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hm)
    have h2 : (1 : ℝ) ≤ Real.exp (4 * m) := Real.one_le_exp (by positivity)
    nlinarith
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range m₀, (B j : ℝ) :=
    Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  by_cases hm₀ : m₀ ≤ m
  · refine (hlarge m hm₀).mono fun n hn => hn.trans ?_
    have : C₀ * (m : ℝ) ^ 3 * Real.exp (4 * m) ≤
        (C₀ + ∑ j ∈ Finset.range m₀, (B j : ℝ)) * ((m : ℝ) ^ 3 * Real.exp (4 * m)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show (C₀ + ∑ j ∈ Finset.range m₀, (B j : ℝ)) * ((m : ℝ) ^ 3 * Real.exp (4 * m)) =
      (C₀ + ∑ j ∈ Finset.range m₀, (B j : ℝ)) * (m : ℝ) ^ 3 * Real.exp (4 * m) by ring]
  · refine (hB m).mono fun n hn => ?_
    have hBm : (B m : ℝ) ≤ ∑ j ∈ Finset.range m₀, (B j : ℝ) :=
      Finset.single_le_sum (f := fun j => (B j : ℝ)) (fun j _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have hn' : ((Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤ B m := by
      exact_mod_cast hn
    have hC : 0 ≤ C₀ + ∑ j ∈ Finset.range m₀, (B j : ℝ) := by linarith
    have : (B m : ℝ) ≤
        (C₀ + ∑ j ∈ Finset.range m₀, (B j : ℝ)) * ((m : ℝ) ^ 3 * Real.exp (4 * m)) := by
      nlinarith
    linarith [show (C₀ + ∑ j ∈ Finset.range m₀, (B j : ℝ)) * ((m : ℝ) ^ 3 * Real.exp (4 * m)) =
      (C₀ + ∑ j ∈ Finset.range m₀, (B j : ℝ)) * (m : ℝ) ^ 3 * Real.exp (4 * m) by ring]

/-- **Maynard's Theorem 1.2, conditional form.** Assuming the Bombieri–Vinogradov bound and
Maynard's sieve asymptotics at every level of distribution `θ ≤ 1`, for every natural number
`m ≥ 1` there are `c > 0` and `r₀` such that for every set `A` of `r ≥ r₀` distinct integers, at
least `c · C(r, m)` of the `m`-element subsets `B ⊆ A` have infinitely many integers `n` with
`n + b` prime for every `b ∈ B`; primality of `n + b` is that of the natural number
`(n + b).toNat`.

Source: [J. Maynard, *Small gaps between primes* (Theorem 1.2 and its proof in Section
4)][maynard2015smallgaps]. -/
private theorem exists_pos_mul_choose_le_ncard_prime_translates_of_bombieriVinogradovBound
    (hBV : BombieriVinogradovBound)
    (hMay : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → (∀ θ' : ℝ, 0 < θ' → θ' < θ → ElliottHalberstamAt θ') →
      MaynardAsymptotics θ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ A : Finset ℤ, r₀ ≤ A.card →
      c * (A.card.choose m : ℝ) ≤
        ({B : Finset ℤ | B ⊆ A ∧ B.card = m ∧
          {n : ℤ | ∀ b ∈ B, (n + b).toNat.Prime}.Infinite} : Set (Finset ℤ)).ncard := by
  classical
  have hMA := maynardAsymptotics_half_of_bombieriVinogradovBound hBV hMay
  obtain ⟨K, hK⟩ := exists_lt_maynardM (4 * m)
  set k := max K m
  have hmk : m ≤ k := le_max_right _ _
  have hgood : ∀ H : Finset ℕ, H.card = k →
      MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ)) →
      ∃ B ⊆ H, B.card = m ∧ {n : ℕ | ∀ b ∈ B, (n + b).Prime}.Infinite := by
    intro H hcard hH
    apply exists_subset_card_eq_infinite_of_infinite_le_primeShiftCount
    have hinf := infinite_of_four_mul_lt hMA H hH ((m : ℝ) - 1)
      (by rw [hcard]; linarith [hK k (le_max_left _ _)])
    refine hinf.mono fun n hn => ?_
    simp only [Set.mem_ofPred_eq] at hn ⊢
    have h1 : (m : ℝ) < primeShiftCount H n + 1 := by linarith
    have h2 : m < primeShiftCount H n + 1 := by exact_mod_cast h1
    omega
  obtain ⟨c₁, hc₁, hA⟩ := exists_large_subset_admissible k
  have hkm0 : 0 < (k.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmk
  refine ⟨(c₁ / 2) ^ m / k.choose m, by positivity, ⌈(2 * m + k) / c₁⌉₊, fun A hAr => ?_⟩
  obtain ⟨A', hA'A, hA'card, hA'adm⟩ := hA A
  have hr : (2 * m + k : ℝ) ≤ c₁ * A.card := by
    have h1 : (2 * m + k : ℝ) / c₁ ≤ A.card := (Nat.le_ceil _).trans (by exact_mod_cast hAr)
    rw [div_le_iff₀ hc₁] at h1
    linarith
  have hkA' : k ≤ A'.card := by
    have : (k : ℝ) ≤ A'.card := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact_mod_cast this
  set G := A'.powerset.filter fun B => B.card = m ∧ {n : ℤ | ∀ b ∈ B, (n + b).toNat.Prime}.Infinite
  have hcount := choose_le_mul_card_good A' k m hmk hkA'
    (fun B => {n : ℤ | ∀ b ∈ B, (n + b).toNat.Prime}.Infinite)
    (fun S hS hcard => exists_good_subset k m hm hgood hmk S
      (hA'adm S hS hcard.le) hcard)
  have hGsub : (G : Set (Finset ℤ)) ⊆ {B : Finset ℤ | B ⊆ A ∧ B.card = m ∧
      {n : ℤ | ∀ b ∈ B, (n + b).toNat.Prime}.Infinite} := by
    intro B hB
    obtain ⟨hB1, hB2, hB3⟩ := Finset.mem_filter.mp hB
    exact ⟨(Finset.mem_powerset.mp hB1).trans hA'A, hB2, hB3⟩
  have hfin : ({B : Finset ℤ | B ⊆ A ∧ B.card = m ∧
      {n : ℤ | ∀ b ∈ B, (n + b).toNat.Prime}.Infinite} : Set (Finset ℤ)).Finite :=
    (A.powerset.finite_toSet).subset fun B hB => Finset.mem_coe.mpr (Finset.mem_powerset.mpr hB.1)
  have hGle : (G.card : ℝ) ≤ ({B : Finset ℤ | B ⊆ A ∧ B.card = m ∧
      {n : ℤ | ∀ b ∈ B, (n + b).toNat.Prime}.Infinite} : Set (Finset ℤ)).ncard := by
    rw [← Set.ncard_coe_finset G]
    exact_mod_cast Set.ncard_le_ncard hGsub hfin
  have hratio := pow_mul_choose_le hc₁ m A.card A'.card hA'card
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hcount' : (A'.card.choose m : ℝ) ≤ k.choose m * G.card := by exact_mod_cast hcount
  calc (c₁ / 2) ^ m / k.choose m * (A.card.choose m : ℝ)
      = (c₁ / 2) ^ m * (A.card.choose m : ℝ) / k.choose m := by ring
    _ ≤ (A'.card.choose m : ℝ) / k.choose m := by gcongr
    _ ≤ (k.choose m * G.card : ℝ) / k.choose m := by gcongr
    _ = G.card := by field_simp
    _ ≤ _ := hGle

/-- **Maynard's Theorem 1.4 (second inequality) from the sieve asymptotics.** Assuming Maynard's
sieve asymptotics at every level of distribution `θ ≤ 1`, the dyadic Elliott–Halberstam conjecture
implies `p_{n+2} - p_n ≤ 600` for infinitely many `n`: take `θ = 1`, `M₁₀₅ > 4` and Engelsma's
admissible `105`-tuple of diameter `600`.

Source: [J. Maynard, *Small gaps between primes* (Theorem 1.4, Proposition 4.3(2) and Section
4)][maynard2015smallgaps]. -/
private theorem elliottHalberstam_frequently_nth_prime_add_two_sub_le_600_of_maynardAsymptotics
    (hMay : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → (∀ θ' : ℝ, 0 < θ' → θ' < θ → ElliottHalberstamAt θ') →
      MaynardAsymptotics θ) :
    ElliottHalberstam → ∃ᶠ n in atTop, Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime n ≤ 600 := by
  intro hEH
  have hMA := hMay 1 one_pos le_rfl fun θ' h0 h1 => hEH θ' h0 h1
  refine frequently_nth_prime_add_sub_le_of_infinite engelsmaTuple 2 600
    (fun a _ b hb => (le_600_of_mem_engelsmaTuple b hb).trans (Nat.le_add_left _ _)) ?_
  have h := infinite_lt_primeShiftCount_of_maynardAsymptotics one_pos hMA engelsmaTuple
    isAdmissibleFinset_engelsmaTuple 2 (by
      rw [card_engelsmaTuple]
      have := WantedExt.NumberTheory.MaynardVariationalBounds.four_lt_maynardM_105
      linarith)
  simpa only [Nat.cast_ofNat] using h

/-- **GPY's Theorem 1, first sentence, from the sieve asymptotics.** Assuming Maynard's
sieve asymptotics at every level of distribution `θ ≤ 1`: for every `ϑ > 1/2` there is `k₀` such
that, if the primes have level of distribution `ϑ`, every admissible set `H` of at least `k₀`
non-negative integers has infinitely many `n` with at least two of the `n + h`, `h ∈ H`, prime.
Here `k₀` is chosen with `M_k > 4` for all `k ≥ k₀`.

Sources: [D. A. Goldston, J. Pintz and C. Y. Yıldırım, *Primes in tuples I* (Theorem
1)][goldston2009primestuples]; [J. Maynard, *Small gaps between primes* (Propositions 4.2 and
4.3(3))][maynard2015smallgaps]. -/
private theorem exists_card_two_le_primeShiftCount_of_level_gt_half_of_maynardAsymptotics
    (hMay : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → (∀ θ' : ℝ, 0 < θ' → θ' < θ → ElliottHalberstamAt θ') →
      MaynardAsymptotics θ) (ϑ : ℝ) (hϑ : 1 / 2 < ϑ) :
    ∃ k₀ : ℕ, (∀ θ : ℝ, 0 < θ → θ < ϑ → ElliottHalberstamAt θ) →
      ∀ H : Finset ℕ, MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ)) →
        k₀ ≤ H.card → {n : ℕ | 2 ≤ primeShiftCount H n}.Infinite := by
  obtain ⟨K, hK⟩ := exists_lt_maynardM 4
  refine ⟨K, fun hlevel H hH hk => ?_⟩
  have hθ0 : 0 < min ϑ 1 := lt_min (by linarith) one_pos
  have hθ : 1 / 2 < min ϑ 1 := lt_min hϑ (by norm_num)
  have hMA := hMay (min ϑ 1) hθ0 (min_le_right _ _) fun θ' h0 h1 =>
    hlevel θ' h0 (lt_of_lt_of_le h1 (min_le_left _ _))
  have hM := hK _ hk
  have h := infinite_lt_primeShiftCount_of_maynardAsymptotics hθ0 hMA H hH 1 (by
    rw [div_lt_iff₀ hθ0]
    nlinarith [mul_pos (sub_pos.mpr hM) (sub_pos.mpr hθ)])
  refine h.mono fun n hn => ?_
  have h1 : 1 < primeShiftCount H n := by exact_mod_cast hn
  simp only [Set.mem_ofPred_eq]
  omega

/-- **GPY's Theorem 1, second sentence, from the sieve asymptotics.** Assuming Maynard's
sieve asymptotics at every level of distribution `θ ≤ 1`: if the primes have level of distribution
`ϑ ≥ 0.971`, then every admissible set `H` of at least `6` non-negative integers has infinitely
many `n` with at least two of the `n + h`, `h ∈ H`, prime; it suffices that
`M₆ > 2 / 0.971`.

Sources: [D. A. Goldston, J. Pintz and C. Y. Yıldırım, *Primes in tuples I* (Theorem
1)][goldston2009primestuples]; [J. Maynard, *Small gaps between primes* (Proposition
4.2)][maynard2015smallgaps]. -/
private theorem two_le_primeShiftCount_infinite_of_level_ge_of_maynardAsymptotics
    (hMay : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → (∀ θ' : ℝ, 0 < θ' → θ' < θ → ElliottHalberstamAt θ') →
      MaynardAsymptotics θ) (ϑ : ℝ) (hϑ : 0.971 ≤ ϑ)
    (hlevel : ∀ θ : ℝ, 0 < θ → θ < ϑ → ElliottHalberstamAt θ) (H : Finset ℕ)
    (hH : MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ))) (hk : 6 ≤ H.card) :
    {n : ℕ | 2 ≤ primeShiftCount H n}.Infinite := by
  obtain ⟨H', hH'H, hcard⟩ := Finset.exists_subset_card_eq hk
  have hH' := isAdmissibleFinset_of_subset hH (Finset.image_subset_image hH'H)
  have h0971 : (971 / 1000 : ℝ) ≤ min ϑ 1 := le_min (by norm_num at hϑ; linarith) (by norm_num)
  have hθ0 : 0 < min ϑ 1 := lt_of_lt_of_le (by norm_num) h0971
  have hMA := hMay (min ϑ 1) hθ0 (min_le_right _ _) fun θ' h0 h1 =>
    hlevel θ' h0 (lt_of_lt_of_le h1 (min_le_left _ _))
  have hM := MathlibExt.NumberTheory.MaynardVariationalBounds.two_thousand_div_971_lt_maynardM_six
  have h := infinite_lt_primeShiftCount_of_maynardAsymptotics hθ0 hMA H' hH' 1 (by
    rw [hcard, div_lt_iff₀ hθ0]
    nlinarith [mul_pos (sub_pos.mpr hM) hθ0])
  refine h.mono fun n hn => ?_
  have h1 : 1 < primeShiftCount H' n := by exact_mod_cast hn
  have h2 := primeShiftCount_mono hH'H n
  simp only [Set.mem_ofPred_eq]
  omega

end MathlibExt.NumberTheory.MaynardSmallGaps

end

@[expose] public section

namespace WantedExt.NumberTheory.MaynardSmallGaps

open Filter MathlibExt.NumberTheory.GPYMaynard WantedExt.NumberTheory.Polymath8b
open MathlibExt.NumberTheory.MaynardSieve MetaMathlibExt.NumberTheory.PrimeCounting
open MathlibExt.NumberTheory.MaynardSmallGaps

/-- The Bombieri–Vinogradov theorem in the form of `BombieriVinogradovBound`. -/
private theorem hBV : BombieriVinogradovBound :=
  MetaMathlibExt.NumberTheory.PrimeCounting.bombieriVinogradov

/-- Maynard's sieve asymptotics at every level of distribution `θ ≤ 1`. -/
private theorem hMay : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    (∀ θ' : ℝ, 0 < θ' → θ' < θ → ElliottHalberstamAt θ') → MaynardAsymptotics θ :=
  MathlibExt.NumberTheory.MaynardSieve.maynardAsymptotics_of_level

/-- **Maynard–Tao theorem: bounded gaps between `m + 1` consecutive primes.** For every natural
number `m` there is `B` such that `p_{n+m} - p_n ≤ B` for infinitely many `n`, that is
`lim inf_n (p_{n+m} - p_n) < ∞` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3,
abstract: "`lim inf_n (p_{n+m} - p_n) < ∞` for every integer `m`"; obtained independently by
Tao). -/
theorem frequently_nth_prime_add_sub_le_of_exists (m : ℕ) :
    ∃ B : ℕ, ∃ᶠ n in atTop, Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n ≤ B :=
  frequently_nth_prime_add_sub_le_of_exists_of_bombieriVinogradovBound hBV hMay m

/-- **Maynard's explicit bound for gaps between `m + 1` primes.** There is an absolute constant
`C` such that for every natural number `m ≥ 1`, `p_{n+m} - p_n ≤ C m³ e^{4m}` for infinitely
many `n`, that is `lim inf_n (p_{n+m} - p_n) ≪ m³ e^{4m}` (Maynard, *Small gaps between primes*,
arXiv:1311.4600v3, Theorem 1.1). -/
theorem frequently_nth_prime_add_sub_le_cube_mul_exp :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∃ᶠ n in atTop,
      ((Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
        C * (m : ℝ) ^ 3 * Real.exp (4 * m) :=
  frequently_nth_prime_add_sub_le_cube_mul_exp_of_bombieriVinogradovBound hBV hMay

/-- **A positive proportion of `m`-subsets satisfy the prime `m`-tuples conjecture.** For every
natural number `m ≥ 1` there are `c > 0` and `r₀` such that for every set `A` of `r ≥ r₀` distinct
integers, at least `c · C(r, m)` of the `m`-element subsets `B ⊆ A` have infinitely many integers
`n` with `n + b` prime for every `b ∈ B` (Maynard, *Small gaps between primes*,
arXiv:1311.4600v3, Theorem 1.2). Primality of `n + b` is that of the natural number
`(n + b).toNat`, so negative values are not prime. -/
theorem exists_pos_mul_choose_le_ncard_prime_translates (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ A : Finset ℤ, r₀ ≤ A.card →
      c * (A.card.choose m : ℝ) ≤
        ({B : Finset ℤ | B ⊆ A ∧ B.card = m ∧
          {n : ℤ | ∀ b ∈ B, (n + b).toNat.Prime}.Infinite} : Set (Finset ℤ)).ncard :=
  exists_pos_mul_choose_le_ncard_prime_translates_of_bombieriVinogradovBound hBV hMay m hm

/-- **Three primes in intervals of length 600 under Elliott–Halberstam.** If the primes have
level of distribution `θ` for every `θ < 1` (dyadic Elliott–Halberstam), then
`p_{n+2} - p_n ≤ 600` for infinitely many `n` (Maynard, *Small gaps between primes*,
arXiv:1311.4600v3, Theorem 1.4, second inequality). -/
theorem elliottHalberstam_frequently_nth_prime_add_two_sub_le_600 :
    ElliottHalberstam → ∃ᶠ n in atTop, Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime n ≤ 600 :=
  elliottHalberstam_frequently_nth_prime_add_two_sub_le_600_of_maynardAsymptotics hMay

/-- **GPY: level beyond `1/2` gives two primes in long admissible tuples.** For every `ϑ > 1/2`
there is `k₀` such that, if the primes have level of distribution `ϑ`, every admissible set `H` of
at least `k₀` non-negative integers has infinitely many `n` with at least two of the `n + h`,
`h ∈ H`, prime (Goldston, Pintz and Yıldırım, *Primes in tuples I*, arXiv:math/0508185v1,
Theorem 1, first sentence). The source's `C(ϑ)` is explicitly calculable; that is not
recorded. -/
theorem exists_card_two_le_primeShiftCount_of_level_gt_half (ϑ : ℝ) (hϑ : 1 / 2 < ϑ) :
    ∃ k₀ : ℕ, (∀ θ : ℝ, 0 < θ → θ < ϑ → ElliottHalberstamAt θ) →
      ∀ H : Finset ℕ, MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ)) →
        k₀ ≤ H.card → {n : ℕ | 2 ≤ primeShiftCount H n}.Infinite :=
  exists_card_two_le_primeShiftCount_of_level_gt_half_of_maynardAsymptotics hMay ϑ hϑ

/-- **GPY: level `0.971` gives two primes in every admissible 6-tuple.** If the primes have level
of distribution `ϑ ≥ 0.971`, then every admissible set `H` of at least 6 non-negative integers has
infinitely many `n` with at least two of the `n + h`, `h ∈ H`, prime (Goldston, Pintz and
Yıldırım, *Primes in tuples I*, arXiv:math/0508185v1, Theorem 1, second sentence). With the
admissible 6-tuple `{0, 4, 6, 10, 12, 16}` this gives `lim inf (p_{n+1} - p_n) ≤ 16` (GPY (1.7)),
the conditional bound recorded as `PrimeGapBounds.gpyElliottHalberstamUpperBound`. -/
theorem two_le_primeShiftCount_infinite_of_level_ge (ϑ : ℝ) (hϑ : 0.971 ≤ ϑ)
    (hlevel : ∀ θ : ℝ, 0 < θ → θ < ϑ → ElliottHalberstamAt θ) (H : Finset ℕ)
    (hH : MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ))) (hk : 6 ≤ H.card) :
    {n : ℕ | 2 ≤ primeShiftCount H n}.Infinite :=
  two_le_primeShiftCount_infinite_of_level_ge_of_maynardAsymptotics hMay ϑ hϑ hlevel H hH hk

end WantedExt.NumberTheory.MaynardSmallGaps
