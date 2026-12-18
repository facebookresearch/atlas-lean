/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.TaxationPrinciple
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import MathlibExt.GameTheory.MechanismDesign.VCGTypeDomain
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Uniqueness of Groves payments

A direct quasilinear mechanism that chooses a welfare-maximizing alternative and is
dominant-strategy incentive compatible charges Groves payments, `h i (v₋ᵢ) - ∑_{j ≠ i} v j (f v)`
with `h i` independent of agent `i`'s own report, when the valuations are unrestricted (Green and
Laffont), range over convex domains, or range over connected domains with finitely many
alternatives; on a disconnected domain, such as the integral valuations, it may charge other
payments.

## Main statements

* `exists_grovesPayment_of_isDominantStrategyIncentiveCompatible`: on the unrestricted domain, an
  incentive-compatible welfare maximizer charges Groves payments. Its welfare-maximization
  hypothesis forces finitely many alternatives when there is an agent
  (`finite_of_forall_welfare_le`), so this is Nisan's corollary (i) for the domain of all
  valuations, proved here without connectedness.
* `isDominantStrategyIncentiveCompatible_iff_exists_eq_add`: Nisan's uniqueness of payments: on
  preconnected valuation domains with finitely many alternatives, the payments of an
  incentive-compatible mechanism are determined by its outcome rule up to terms independent of
  the agent's own report; `isDominantStrategyIncentiveCompatible_iff_exists_eq_add_of_convex`:
  the same on convex domains, for any set of alternatives.
* `exists_eq_sub_othersWelfare_of_isPreconnected`, `exists_eq_sub_othersWelfare_of_convex`: hence
  on such domains an incentive-compatible welfare maximizer charges Groves payments.
* `exists_not_isPreconnected_not_groves`: on a domain that is not preconnected, the integral
  valuations, some incentive-compatible welfare maximizer does not charge Groves payments.

## Implementation notes

Incentive compatibility is `IsDominantStrategyIncentiveCompatible` with quasilinear utilities
(`Taxation.quasilinearUtility`), the payments absorbed into the outcome. On the unrestricted
domain it is `VCG.IsIncentiveCompatible` (`VCG.isIncentiveCompatible_iff`), and Groves payments are
`VCG.grovesPayment` with pivot terms `VCG.IndependentOfOwn`. A valuation domain is a set `D i` of
real functions on the alternatives, whose elements are agent `i`'s reports.

On the unrestricted domain the proof needs no connectedness. With the others' reports fixed, the
taxation principle gives prices `π` of the alternatives that agent `i` can obtain. For an
attainable alternative `a`, the others' welfare `W` and `δ > 0`, agent `i`'s report
`δ 1_{a} - W` makes `a` the only welfare-maximizing alternative, and its optimality against any
other attainable alternative `b` gives `π a + W a ≤ π b + W b + δ`. Hence `π + W` is constant on
the attainable alternatives: the payment plus the others' welfare at the outcome does not depend
on agent `i`'s report.

On a restricted domain, for two incentive-compatible payment rules of one outcome rule, the
change of their difference between agent `i`'s reports `x` and `y` is at most
`(y - x) (c') - (y - x) (c)` in absolute value, for the outcomes `c` at `x` and `c'` at `y`
(`abs_sub_payment_sub_le`). With finitely many alternatives, the difference is then a
`2`-Lipschitz function of the report with finitely many values, constant on a preconnected
domain. Along a segment `x + t (y - x)` of a convex domain, the bound is `(t - s) (g t - g s)` for
`g t = (y - x) (c_t)`, so that the increments over a subdivision of `[0, 1]` into `n` intervals
sum to at most `(g 1 - g 0) / n` (`eq_of_abs_sub_le_mul_sub`). The Groves payments with zero pivot
terms are incentive compatible on any domain, which gives the Groves form.

## References

* N. Nisan, "Introduction to mechanism design (for computer scientists)", in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press, 2007, read in the author's version, whose numbering is used here: §1.5.5,
  Theorem 1.37 (p. 29) with its proof, and the remark on connectedness and corollary (i) after it
  (p. 30); §1.8 (notes).
* J. Green and J.-J. Laffont, "Characterization of satisfactory mechanisms for the revelation of
  preferences for public goods", *Econometrica* (1977), 427–438 (cited through Nisan, §1.8).
-/

namespace MathlibExt.GameTheory.MechanismDesign.GrovesUniqueness

open Finset VCG Taxation

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The unrestricted domain -/

omit [DecidableEq ι] in
-- With at least one agent, an outcome rule that maximizes the welfare at every valuation profile
-- forces finitely many alternatives: with infinitely many, a valuation unbounded above has no
-- welfare-maximizing alternative.
theorem finite_of_forall_welfare_le [Nonempty ι] {f : (ι → A → ℝ) → A}
    (hf : ∀ v a, welfare v a ≤ welfare v (f v)) : Finite A := by
  classical
  by_contra hA
  have hA' : Infinite A := not_finite_iff_infinite.mp hA
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : ℕ ↪ A := Infinite.natEmbedding A
  let u : A → ℝ := Function.extend e (fun n => (n : ℝ)) 0
  let v : ι → A → ℝ := fun i => if i = i₀ then u else 0
  have hw : ∀ a, welfare v a = u a := by
    intro a
    simp only [welfare, v]
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i₀) h)]
    simp
  obtain ⟨n, hn⟩ := exists_nat_gt (u (f v))
  have h1 := hf v (e n)
  rw [hw, hw] at h1
  have h2 : u (e n) = n := e.injective.extend_apply _ _ n
  linarith

-- With the others' reports fixed, the payment plus the others' welfare at the outcome does not
-- decrease when agent `i` changes its report, for an incentive-compatible welfare maximizer.
theorem payment_add_othersWelfare_le {f : (ι → A → ℝ) → A} {p : (ι → A → ℝ) → ι → ℝ}
    (hf : ∀ v a, welfare v a ≤ welfare v (f v))
    (hs : IsDominantStrategyIncentiveCompatible (Θ := fun _ => A → ℝ)
      (quasilinearUtility fun _ (v : A → ℝ) => v) fun v => (f v, p v))
    (i : ι) (v : ι → A → ℝ) (w : A → ℝ) :
    p v i + othersWelfare v i (f v) ≤
      p (Function.update v i w) i + othersWelfare v i (f (Function.update v i w)) := by
  classical
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨price, hprice⟩ := (taxationPrinciple_iff.1 hs) i (fun j _ => v j)
  have hrp : ∀ x : A → ℝ,
      reportProfile (V := fun _ => A → ℝ) (fun j _ => v j) x = Function.update v i x :=
    fun x => reportProfile_eq_update v i x
  -- Agent `i`'s report that makes `f v` the only welfare-maximizing alternative.
  let u : A → ℝ := fun c => (if c = f v then δ else 0) - othersWelfare v i c
  have hU : f (Function.update v i u) = f v := by
    by_contra hne
    have hwel : ∀ c, welfare (Function.update v i u) c = if c = f v then δ else 0 := by
      intro c
      rw [welfare_eq _ i c, othersWelfare_update, Function.update_self]
      simp only [u]
      ring
    have h1 := hf (Function.update v i u) (f v)
    rw [hwel, hwel] at h1
    simp [hne] at h1
    linarith
  have hpv : p v i = price (f v) := by
    have h := (hprice (v i)).1
    rwa [hrp, Function.update_eq_self] at h
  have hpw : p (Function.update v i w) i = price (f (Function.update v i w)) := by
    have h := (hprice w).1
    rwa [hrp] at h
  have hopt := (hprice u).2 (f (Function.update v i w)) ⟨w, by simp only [hrp]⟩
  rw [hrp, hU] at hopt
  have hub : -othersWelfare v i (f (Function.update v i w)) ≤ u (f (Function.update v i w)) := by
    simp only [u]
    split_ifs <;> linarith
  have hua : u (f v) = δ - othersWelfare v i (f v) := by simp [u]
  rw [hpv, hpw]
  linarith

/-- **Green–Laffont uniqueness of Groves payments.** Let finitely many agents $i$ report valuations
$v_i : A \to \mathbb{R}$ of a set $A$ of alternatives, any real functions, to a direct mechanism
with quasilinear utilities that chooses the alternative $f(v)$ and charges agent $i$ the payment
$p_i(v)$ for the report profile $v$. If $f(v)$ maximizes the reported welfare $\sum_i v_i(a)$ over
the alternatives $a$ for every profile $v$, and the mechanism is dominant-strategy incentive
compatible (no agent gains by misreporting its valuation, whatever the others report), then its
payments are Groves payments: there are terms $h_i(v)$, each unchanged when agent $i$ alone changes
its report, with $p_i(v)=h_i(v)-\sum_{j\ne i}v_j(f(v))$ for every profile $v$ and agent $i$.

Source's version: Nisan derives it from his Theorem 1.37 for valuation domains that are connected
sets of real functions on a finite set of alternatives; here the domain is that of all real
functions on the alternatives, and the proof uses no connectedness. The hypothesis that $f(v)$
maximizes the welfare for every profile $v$ can hold only when there are finitely many
alternatives or no agents, as a valuation unbounded above has no welfare-maximizing alternative,
so the statement is Nisan's for the domain of all valuations.

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", in *Algorithmic
Game Theory*, Cambridge University Press, 2007, read in the author's version, whose numbering is
used here: §1.5.5, corollary (i) of Theorem 1.37 (p. 30). Nisan, §1.8, credits the result to
J. Green and J.-J. Laffont, *Econometrica* (1977), 427–438. -/
theorem exists_grovesPayment_of_isDominantStrategyIncentiveCompatible
    {f : (ι → A → ℝ) → A} {p : (ι → A → ℝ) → ι → ℝ}
    (hf : ∀ v a, welfare v a ≤ welfare v (f v))
    (hs : IsDominantStrategyIncentiveCompatible (Θ := fun _ => A → ℝ)
      (quasilinearUtility fun _ (v : A → ℝ) => v) fun v => (f v, p v)) :
    ∃ h : ι → (ι → A → ℝ) → ℝ, IndependentOfOwn h ∧ p = grovesPayment f h := by
  refine ⟨fun i v => p v i + othersWelfare v i (f v), fun i v w => ?_, ?_⟩
  · simp only [othersWelfare_update]
    apply le_antisymm
    · have h := payment_add_othersWelfare_le hf hs i (Function.update v i w) (v i)
      rw [Function.update_idem, Function.update_eq_self] at h
      simpa only [othersWelfare_update] using h
    · exact payment_add_othersWelfare_le hf hs i v w
  · funext v i
    simp [grovesPayment]

-- The same with `VCG.IsIncentiveCompatible`.
theorem exists_grovesPayment_of_isIncentiveCompatible {f : (ι → A → ℝ) → A}
    {p : (ι → A → ℝ) → ι → ℝ} (hf : ∀ v a, welfare v a ≤ welfare v (f v))
    (hic : IsIncentiveCompatible f p) :
    ∃ h : ι → (ι → A → ℝ) → ℝ, IndependentOfOwn h ∧ p = grovesPayment f h :=
  exists_grovesPayment_of_isDominantStrategyIncentiveCompatible hf
    (VCG.isIncentiveCompatible_iff.1 hic)

/-! ### Restricted domains -/

section Domains

variable {D : ι → Set (A → ℝ)}

omit [Fintype ι] in
-- For two payment rules that make the mechanism with outcome rule `f` incentive compatible, the
-- change of their difference between two reports `x` and `y` of agent `i`, the others' reports
-- fixed, is at most `(y - x) (c') - (y - x) (c)` in absolute value, for the outcomes `c` at `x` and
-- `c'` at `y`.
theorem abs_sub_payment_sub_le {f : (∀ i, D i) → A} {p q : (∀ i, D i) → ι → ℝ}
    (hp : IsDominantStrategyIncentiveCompatible
      (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) fun b => (f b, p b))
    (hq : IsDominantStrategyIncentiveCompatible
      (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) fun b => (f b, q b))
    (i : ι) (b : ∀ i, D i) (x y : D i) :
    |(q (Function.update b i y) i - p (Function.update b i y) i) -
        (q (Function.update b i x) i - p (Function.update b i x) i)| ≤
      ((y : A → ℝ) (f (Function.update b i y)) - (x : A → ℝ) (f (Function.update b i y))) -
        ((y : A → ℝ) (f (Function.update b i x)) - (x : A → ℝ) (f (Function.update b i x))) := by
  have hic : ∀ r : (∀ j, D j) → ι → ℝ, IsDominantStrategyIncentiveCompatible
      (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) (fun b => (f b, r b)) →
      ∀ x y : D i, (x : A → ℝ) (f (Function.update b i y)) -
        (x : A → ℝ) (f (Function.update b i x)) ≤
          r (Function.update b i y) i - r (Function.update b i x) i := by
    intro r hr x y
    have h := hr i (Function.update b i x) y
    simp only [quasilinearUtility, Function.update_self, Function.update_idem] at h
    linarith
  have h1 := hic p hp x y
  have h2 := hic p hp y x
  have h3 := hic q hq x y
  have h4 := hic q hq y x
  rw [abs_le]
  constructor <;> linarith

-- A function on `[0, 1]` whose increments are bounded by `(t - s) (g t - g s)` for some `g`
-- takes the same value at `0` and `1`.
private theorem eq_of_abs_sub_le_mul_sub {φ g : ℝ → ℝ}
    (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → |φ t - φ s| ≤ (t - s) * (g t - g s)) : φ 1 = φ 0 := by
  have hC : 0 ≤ g 1 - g 0 := by
    have h01 := h 0 1 le_rfl zero_le_one le_rfl
    have := abs_nonneg (φ 1 - φ 0)
    linarith
  have hbound : ∀ n : ℕ, 0 < n → |φ 1 - φ 0| ≤ (g 1 - g 0) * (n : ℝ)⁻¹ := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpt : ∀ k : ℕ, k ≤ n → (0 : ℝ) ≤ k / n ∧ (k : ℝ) / n ≤ 1 := fun k hk =>
      ⟨by positivity, by rw [div_le_one hn']; exact_mod_cast hk⟩
    have htel : ∀ u : ℝ → ℝ, u 1 - u 0 = ∑ k ∈ range n, (u ((k + 1 : ℕ) / n) - u (k / n)) := by
      intro u
      rw [sum_range_sub (fun k : ℕ => u (k / n)) n]
      simp [div_self hn'.ne']
    rw [htel φ, htel g, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have hk := mem_range.1 hk
    obtain ⟨h0s, -⟩ := hpt k hk.le
    obtain ⟨-, ht1⟩ := hpt (k + 1) hk
    have hst : (k : ℝ) / n ≤ (k + 1 : ℕ) / n := by
      apply div_le_div_of_nonneg_right _ hn'.le
      push_cast
      linarith
    have hkn := h _ _ h0s hst ht1
    have hlen : ((k + 1 : ℕ) : ℝ) / n - k / n = (n : ℝ)⁻¹ := by
      push_cast
      field_simp
      ring
    rw [hlen] at hkn
    linarith [mul_comm (g ((k + 1 : ℕ) / n) - g (k / n)) (n : ℝ)⁻¹]
  have hle : |φ 1 - φ 0| ≤ 0 := by
    by_contra hpos
    replace hpos := lt_of_not_ge hpos
    obtain ⟨n, hn⟩ := exists_nat_gt ((g 1 - g 0) / |φ 1 - φ 0|)
    have hn' : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hC hpos.le) hn
    have h1 := hbound n (by exact_mod_cast hn')
    rw [div_lt_iff₀ hpos] at hn
    have h2 : |φ 1 - φ 0| * n ≤ g 1 - g 0 := by
      have := mul_le_mul_of_nonneg_right h1 hn'.le
      rwa [mul_assoc, inv_mul_cancel₀ hn'.ne', mul_one] at this
    linarith [mul_comm (n : ℝ) |φ 1 - φ 0|]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)

-- Groves payments with zero pivot terms make a welfare maximizer incentive compatible on any
-- domain.
theorem isDominantStrategyIncentiveCompatible_groves_zero {f : (∀ i, D i) → A}
    (hf : ∀ b a, ∑ i, (b i : A → ℝ) a ≤ ∑ i, (b i : A → ℝ) (f b)) :
    IsDominantStrategyIncentiveCompatible
      (quasilinearUtility fun i (x : D i) => (x : A → ℝ))
      (fun b => (f b, fun i => -∑ j ∈ univ.erase i, (b j : A → ℝ) (f b))) := by
  intro i b w
  simp only [quasilinearUtility]
  have hw := hf b (f (Function.update b i w))
  have hothers : ∑ j ∈ univ.erase i,
      ((Function.update b i w j : D j) : A → ℝ) (f (Function.update b i w)) =
        ∑ j ∈ univ.erase i, (b j : A → ℝ) (f (Function.update b i w)) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hothers]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)] at hw
  linarith

omit [Fintype ι] in
-- The payments differing from incentive-compatible ones by terms independent of the agent's own
-- report are incentive compatible.
theorem isDominantStrategyIncentiveCompatible_add {f : (∀ i, D i) → A}
    {p q : (∀ i, D i) → ι → ℝ}
    (hp : IsDominantStrategyIncentiveCompatible
      (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) fun b => (f b, p b))
    (h : ι → (∀ i, D i) → ℝ) (hh : ∀ i b w, h i (Function.update b i w) = h i b)
    (hqe : ∀ b i, q b i = p b i + h i b) :
    IsDominantStrategyIncentiveCompatible
      (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) (fun b => (f b, q b)) := by
  intro i b w
  have h1 := hp i b w
  simp only [quasilinearUtility] at h1 ⊢
  simp only [hqe, hh]
  linarith

omit [Fintype ι] in
/-- **Uniqueness of payments on convex domains.** Let agents $i$ report valuations
from domains $D_i$, convex sets of real functions on a set $A$ of alternatives, to a direct
mechanism with quasilinear utilities that chooses the alternative $f(b)$ for the report profile
$b$, and let the payments $p$ make it dominant-strategy incentive compatible. Then the payments
$q$ make it dominant-strategy incentive compatible if and only if there are terms $h_i(b)$, each
unchanged when agent $i$ alone changes its report, with $q_i(b)=p_i(b)+h_i(b)$ for every profile
$b$ and agent $i$.

Source: derived here. N. Nisan, "Introduction to mechanism design (for computer scientists)",
in *Algorithmic Game Theory*, Cambridge University Press, 2007, read in the author's version,
whose numbering is used here, states it for connected domains in the Euclidean space, so with
finitely many alternatives, in §1.5.5, Theorem 1.37 (p. 29). -/
theorem isDominantStrategyIncentiveCompatible_iff_exists_eq_add_of_convex
    (hD : ∀ i, Convex ℝ (D i)) {f : (∀ i, D i) → A} {p q : (∀ i, D i) → ι → ℝ}
    (hp : IsDominantStrategyIncentiveCompatible
      (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) fun b => (f b, p b)) :
    IsDominantStrategyIncentiveCompatible
        (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) (fun b => (f b, q b)) ↔
      ∃ h : ι → (∀ i, D i) → ℝ, (∀ i b w, h i (Function.update b i w) = h i b) ∧
        ∀ b i, q b i = p b i + h i b := by
  refine ⟨fun hq => ?_, fun ⟨h, hh, hqe⟩ => isDominantStrategyIncentiveCompatible_add hp h hh hqe⟩
  refine ⟨fun i b => q b i - p b i, fun i b w => ?_, fun b i => by ring⟩
  -- The difference of the payments as a function of agent `i`'s report.
  let G : D i → ℝ := fun x => q (Function.update b i x) i - p (Function.update b i x) i
  have hGb : G (b i) = q b i - p b i := by simp only [G, Function.update_eq_self]
  change G w = q b i - p b i
  rw [← hGb]
  -- The segment from `b i` to `w`, in the domain by convexity.
  let Z : ℝ → D i := fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    ⟨(b i : A → ℝ) + t • ((w : A → ℝ) - b i), (hD i).add_smul_sub_mem (b i).2 w.2 ht⟩ else b i
  have hZ : ∀ t, t ∈ Set.Icc (0 : ℝ) 1 →
      (Z t : A → ℝ) = (b i : A → ℝ) + t • ((w : A → ℝ) - b i) := by
    intro t ht
    simp only [Z]
    split_ifs
    rfl
  have hZ0 : Z 0 = b i := Subtype.ext (by rw [hZ 0 ⟨le_rfl, zero_le_one⟩]; simp)
  have hZ1 : Z 1 = w := Subtype.ext (by rw [hZ 1 ⟨zero_le_one, le_rfl⟩]; simp)
  have key := eq_of_abs_sub_le_mul_sub (φ := fun t => G (Z t))
    (g := fun t => ((w : A → ℝ) - b i) (f (Function.update b i (Z t)))) (by
      intro s t hs hst ht
      have hb := abs_sub_payment_sub_le hp hq i b (Z s) (Z t)
      rw [hZ s ⟨hs, hst.trans ht⟩, hZ t ⟨hs.trans hst, ht⟩] at hb
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hb
      simp only [G, Pi.sub_apply]
      linarith)
  simp only [hZ0, hZ1] at key
  exact key

/-- **Groves payments on convex domains.** Let finitely many agents $i$ report valuations from
domains $D_i$, convex sets of real functions on a set $A$ of alternatives, to a direct mechanism
with quasilinear utilities that chooses the alternative $f(b)$ and charges agent $i$ the payment
$p_i(b)$ for the report profile $b$. If $f(b)$ maximizes the reported welfare $\sum_i b_i(a)$ over
the alternatives $a$ for every profile $b$, and the mechanism is dominant-strategy incentive
compatible, then its payments are Groves payments: there are terms $h_i(b)$, each unchanged when
agent $i$ alone changes its report, with $p_i(b)=h_i(b)-\sum_{j\ne i}b_j(f(b))$ for every profile
$b$ and agent $i$.

Source: derived here. N. Nisan, "Introduction to mechanism design (for computer scientists)",
in *Algorithmic Game Theory*, Cambridge University Press, 2007, read in the author's version,
whose numbering is used here, states it for connected domains in the Euclidean space, so with
finitely many alternatives, in §1.5.5, corollary (i) of Theorem 1.37 (p. 30). -/
theorem exists_eq_sub_othersWelfare_of_convex (hD : ∀ i, Convex ℝ (D i))
    {f : (∀ i, D i) → A} {p : (∀ i, D i) → ι → ℝ}
    (hf : ∀ b a, ∑ i, (b i : A → ℝ) a ≤ ∑ i, (b i : A → ℝ) (f b))
    (hs : IsDominantStrategyIncentiveCompatible
      (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) fun b => (f b, p b)) :
    ∃ h : ι → (∀ i, D i) → ℝ, (∀ i b w, h i (Function.update b i w) = h i b) ∧
      ∀ b i, p b i = h i b - ∑ j ∈ univ.erase i, (b j : A → ℝ) (f b) := by
  obtain ⟨h, hh, he⟩ := (isDominantStrategyIncentiveCompatible_iff_exists_eq_add_of_convex hD
    (isDominantStrategyIncentiveCompatible_groves_zero hf)).1 hs
  exact ⟨h, hh, fun b i => by rw [he b i]; ring⟩

section Connected

variable [Finite A]

omit [Fintype ι] in
/-- **Uniqueness of payments on connected domains.** Let agents $i$ report
valuations from domains $D_i$, preconnected sets (connected or empty) of real functions on a
finite set $A$ of alternatives, with the usual topology of the real functions on $A$, to a direct
mechanism with quasilinear utilities that chooses the alternative $f(b)$ for the report profile
$b$, and let the payments $p$ make it dominant-strategy incentive compatible. Then the payments
$q$ make it dominant-strategy incentive compatible if and only if there are terms $h_i(b)$, each
unchanged when agent $i$ alone changes its report, with $q_i(b)=p_i(b)+h_i(b)$ for every profile
$b$ and agent $i$.

Source's version: Nisan states it for domains that are connected sets in the usual metric of the
Euclidean space; here they are preconnected, so possibly empty.

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", in *Algorithmic
Game Theory*, Cambridge University Press, 2007, read in the author's version, whose numbering is
used here: §1.5.5, Theorem 1.37 (p. 29) with its proof. -/
theorem isDominantStrategyIncentiveCompatible_iff_exists_eq_add
    (hD : ∀ i, IsPreconnected (D i)) {f : (∀ i, D i) → A} {p q : (∀ i, D i) → ι → ℝ}
    (hp : IsDominantStrategyIncentiveCompatible
      (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) fun b => (f b, p b)) :
    IsDominantStrategyIncentiveCompatible
        (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) (fun b => (f b, q b)) ↔
      ∃ h : ι → (∀ i, D i) → ℝ, (∀ i b w, h i (Function.update b i w) = h i b) ∧
        ∀ b i, q b i = p b i + h i b := by
  have := Fintype.ofFinite A
  refine ⟨fun hq => ?_, fun ⟨h, hh, hqe⟩ => isDominantStrategyIncentiveCompatible_add hp h hh hqe⟩
  refine ⟨fun i b => q b i - p b i, fun i b w => ?_, fun b i => by ring⟩
  -- The difference of the payments as a function of agent `i`'s report.
  let G : D i → ℝ := fun x => q (Function.update b i x) i - p (Function.update b i x) i
  have hGb : G (b i) = q b i - p b i := by simp only [G, Function.update_eq_self]
  change G w = q b i - p b i
  rw [← hGb]
  -- The difference is `2`-Lipschitz.
  have hlip : LipschitzWith 2 G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hb := abs_sub_payment_sub_le hp hq i b x y
    have hxy : ∀ c, |(x : A → ℝ) c - (y : A → ℝ) c| ≤ dist x y := by
      intro c
      rw [Subtype.dist_eq, ← Real.dist_eq]
      exact dist_le_pi_dist _ _ c
    have hc1 := abs_le.1 (hxy (f (Function.update b i x)))
    have hc2 := abs_le.1 (hxy (f (Function.update b i y)))
    rw [Real.dist_eq, NNReal.coe_ofNat, abs_sub_comm]
    refine hb.trans ?_
    linarith [hc1.1, hc1.2, hc2.1, hc2.2]
  -- It takes finitely many values, as the payments depend only on the outcome.
  obtain ⟨πp, hπp⟩ := (taxationPrinciple_iff.1 hp) i (fun j _ => b j)
  obtain ⟨πq, hπq⟩ := (taxationPrinciple_iff.1 hq) i (fun j _ => b j)
  have hG : ∀ x, G x = (πq - πp) (f (Function.update b i x)) := by
    intro x
    have e1 := (hπp x).1
    have e2 := (hπq x).1
    rw [reportProfile_eq_update] at e1 e2
    simp only [G, e1, e2, Pi.sub_apply]
  have hfin : (Set.range G).Finite :=
    (Set.finite_range (πq - πp)).subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, (hG x).symm⟩)
  -- So it is constant on the preconnected domain.
  have := Subtype.preconnectedSpace (hD i)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Set.Icc_infinite hlt (hfin.subset (intermediate_value_univ w (b i) hlip.continuous))
  · exact Set.Icc_infinite hlt (hfin.subset (intermediate_value_univ (b i) w hlip.continuous))

/-- **Groves payments on connected domains.** Let finitely many agents $i$ report valuations from
domains $D_i$, preconnected sets (connected or empty) of real functions on a finite set $A$ of
alternatives, with the usual topology of the real functions on $A$, to a direct mechanism with
quasilinear utilities that chooses the alternative $f(b)$ and charges agent $i$ the payment $p_i(b)$
for the report profile $b$. If $f(b)$ maximizes the reported welfare $\sum_i b_i(a)$ over the
alternatives $a$ for every profile $b$, and the mechanism is dominant-strategy incentive compatible,
then its payments are Groves payments: there are terms $h_i(b)$, each unchanged when agent $i$ alone
changes its report, with $p_i(b)=h_i(b)-\sum_{j\ne i}b_j(f(b))$ for every profile $b$ and agent $i$.

Source's version: Nisan states it for domains that are connected sets in the usual metric of the
Euclidean space; here they are preconnected, so possibly empty.

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", in *Algorithmic
Game Theory*, Cambridge University Press, 2007, read in the author's version, whose numbering is
used here: §1.5.5, corollary (i) of Theorem 1.37 (p. 30). -/
theorem exists_eq_sub_othersWelfare_of_isPreconnected (hD : ∀ i, IsPreconnected (D i))
    {f : (∀ i, D i) → A} {p : (∀ i, D i) → ι → ℝ}
    (hf : ∀ b a, ∑ i, (b i : A → ℝ) a ≤ ∑ i, (b i : A → ℝ) (f b))
    (hs : IsDominantStrategyIncentiveCompatible
      (quasilinearUtility fun i (x : D i) => (x : A → ℝ)) fun b => (f b, p b)) :
    ∃ h : ι → (∀ i, D i) → ℝ, (∀ i b w, h i (Function.update b i w) = h i b) ∧
      ∀ b i, p b i = h i b - ∑ j ∈ univ.erase i, (b j : A → ℝ) (f b) := by
  obtain ⟨h, hh, he⟩ := (isDominantStrategyIncentiveCompatible_iff_exists_eq_add hD
    (isDominantStrategyIncentiveCompatible_groves_zero hf)).1 hs
  exact ⟨h, hh, fun b i => by rw [he b i]; ring⟩

end Connected

end Domains

/-! ### A disconnected domain -/

/-- **Connectedness is necessary for the uniqueness of Groves payments.** For any nonempty finite
set of agents $i$ and two alternatives, there are a valuation domain $D$, a set of real functions on
the alternatives that is not preconnected, an outcome rule $f$ choosing for every report profile $b$
from $D$ an alternative of largest reported welfare $\sum_i b_i(a)$, and payments $p$ that make the
direct mechanism with quasilinear utilities dominant-strategy incentive compatible, such that there
are no terms $h_i(b)$, each unchanged when agent $i$ alone changes its report, with
$p_i(b)=h_i(b)-\sum_{j\ne i}b_j(f(b))$ for every profile $b$ and agent $i$.

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", in *Algorithmic
Game Theory*, Cambridge University Press, 2007, read in the author's version, whose numbering is
used here: §1.5.5, the remark after the proof of Theorem 1.37 (p. 30) that connectedness is
essential, as with integral valuations the payments may be changed by small constants without
losing incentive compatibility; the example, on the integral valuations, is derived here. -/
theorem exists_not_isPreconnected_not_groves [Nonempty ι] :
    ∃ D : Set (Bool → ℝ), ¬ IsPreconnected D ∧
      ∃ (f : (ι → D) → Bool) (p : (ι → D) → ι → ℝ),
        (∀ (b : ι → D) (a : Bool), ∑ i, (b i : Bool → ℝ) a ≤ ∑ i, (b i : Bool → ℝ) (f b)) ∧
        IsDominantStrategyIncentiveCompatible (Θ := fun _ => D)
          (quasilinearUtility fun _ (x : D) => (x : Bool → ℝ)) (fun b => (f b, p b)) ∧
        ¬ ∃ h : ι → (ι → D) → ℝ, (∀ i b w, h i (Function.update b i w) = h i b) ∧
          ∀ b i, p b i = h i b - ∑ j ∈ univ.erase i, (b j : Bool → ℝ) (f b) := by
  classical
  -- The integral valuations, their welfare as an integer, the outcome rule (ties go to `true`)
  -- and the extra charge on `false`.
  let D : Set (Bool → ℝ) := {x | ∀ a, ∃ n : ℤ, x a = n}
  let N : (ι → D) → Bool → ℤ := fun b a => ∑ i, Classical.choose ((b i).2 a)
  have hN : ∀ b a, ∑ i, (b i : Bool → ℝ) a = (N b a : ℝ) := by
    intro b a
    simp only [N, Int.cast_sum]
    exact sum_congr rfl fun i _ => Classical.choose_spec ((b i).2 a)
  let f : (ι → D) → Bool := fun b => if N b true < N b false then false else true
  let e : Bool → ℝ := fun a => if a = false then 1 / 4 else 0
  let p : (ι → D) → ι → ℝ := fun b i => e (f b) - ∑ j ∈ univ.erase i, (b j : Bool → ℝ) (f b)
  have hmax : ∀ b a, N b a ≤ N b (f b) := by
    intro b a
    by_cases hlt : N b true < N b false
    · have hfb : f b = false := by simp [f, hlt]
      rw [hfb]
      cases a
      · exact le_rfl
      · exact hlt.le
    · have hfb : f b = true := by simp [f, hlt]
      rw [hfb]
      cases a
      · exact not_lt.1 hlt
      · exact le_rfl
  have hkey : ∀ b c, (N b c : ℝ) - e c ≤ (N b (f b) : ℝ) - e (f b) := by
    intro b c
    by_cases hlt : N b true < N b false
    · have hfb : f b = false := by simp [f, hlt]
      have h1 : (N b true : ℝ) + 1 ≤ N b false := by exact_mod_cast hlt
      rw [hfb]
      cases c
      · simp [e]
      · simp [e]
        linarith
    · have hfb : f b = true := by simp [f, hlt]
      have h1 : (N b false : ℝ) ≤ N b true := by exact_mod_cast not_lt.1 hlt
      rw [hfb]
      cases c
      · simp [e]
        linarith
      · simp [e]
  have h0 : (0 : Bool → ℝ) ∈ D := fun _ => ⟨0, by simp⟩
  have h1 : (1 : Bool → ℝ) ∈ D := fun _ => ⟨1, by simp⟩
  refine ⟨D, fun hD => ?_, f, p, fun b a => ?_, fun i b w => ?_, ?_⟩
  · -- `D` is not preconnected: its values at `true` would contain `1 / 2`.
    have himg := hD.image (fun x : Bool → ℝ => x true) (continuous_apply true).continuousOn
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc ((fun x : Bool → ℝ => x true) 0)
        ((fun x : Bool → ℝ => x true) 1) := by
      simp only [Pi.zero_apply, Pi.one_apply]
      constructor <;> norm_num
    obtain ⟨x, hx, hx2⟩ := himg.Icc_subset (Set.mem_image_of_mem _ h0)
      (Set.mem_image_of_mem _ h1) hhalf
    obtain ⟨n, hn⟩ := hx true
    have hx2' : x true = 1 / 2 := hx2
    rw [hx2'] at hn
    have h2 : (2 * n : ℤ) = 1 := by
      have : (2 * n : ℝ) = 1 := by rw [← hn]; norm_num
      exact_mod_cast this
    omega
  · rw [hN, hN]
    exact_mod_cast hmax b a
  · simp only [quasilinearUtility, p]
    have hothers : ∑ j ∈ univ.erase i,
        ((Function.update b i w j : D) : Bool → ℝ) (f (Function.update b i w)) =
          ∑ j ∈ univ.erase i, (b j : Bool → ℝ) (f (Function.update b i w)) :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [hothers]
    have hsplit : ∀ c, (b i : Bool → ℝ) c + ∑ j ∈ univ.erase i, (b j : Bool → ℝ) c =
        (N b c : ℝ) := by
      intro c
      rw [add_sum_erase _ (fun j => (b j : Bool → ℝ) c) (mem_univ i), hN]
    have h3 := hkey b (f (Function.update b i w))
    rw [← hsplit, ← hsplit] at h3
    linarith
  · rintro ⟨h, hh, he⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    -- The extra charge is `h i₀` at every profile.
    have hext : ∀ b, h i₀ b = e (f b) := by
      intro b
      have := he b i₀
      simp only [p] at this
      linarith
    let g : D := ⟨fun a => if a = false then 1 else 0, fun a => ⟨if a = false then 1 else 0,
      by rw [Int.cast_ite, Int.cast_one, Int.cast_zero]⟩⟩
    let b₀ : ι → D := fun _ => ⟨0, h0⟩
    let b₁ : ι → D := Function.update b₀ i₀ g
    have hN₀ : ∀ a, N b₀ a = 0 := by
      intro a
      have := hN b₀ a
      simp only [b₀, Pi.zero_apply, sum_const_zero] at this
      exact_mod_cast this.symm
    have hN₁ : ∀ a, N b₁ a = if a = false then 1 else 0 := by
      intro a
      have hs : ∑ i, (b₁ i : Bool → ℝ) a = if a = false then 1 else 0 := by
        rw [sum_eq_single i₀ (fun j _ hj => by simp [b₁, Function.update_of_ne hj, b₀])
          (fun h => absurd (mem_univ i₀) h)]
        simp [b₁, g]
      have := hN b₁ a
      rw [hs] at this
      split_ifs at this ⊢ <;> exact_mod_cast this.symm
    have hf₀ : f b₀ = true := by simp [f, hN₀]
    have hf₁ : f b₁ = false := by simp [f, hN₁]
    have := hh i₀ b₀ g
    rw [hext, hext, hf₁, hf₀] at this
    norm_num [e] at this

end MathlibExt.GameTheory.MechanismDesign.GrovesUniqueness
