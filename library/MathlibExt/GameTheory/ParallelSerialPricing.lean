/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PricedWardropOligopoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prices set by independent providers in series

A path with $n_i+1$ serial links has one provider for each link. Users respond to the sum of
prices, but a provider receives only its own price on the flow using its path. The outside option
is retained both at the proposed equilibrium and after every price deviation.

## References

* [D. Acemoglu and A. Ozdaglar, *Competition in Parallel-Serial Networks*
  (§§II–IV)][acemogluOzdaglar2007parallelSerial].
* [A. Ozdaglar and R. Srikant, *Incentives and Pricing in Communications Networks*
  (Theorem 22.5)][ozdaglarSrikant2007incentives].
-/

@[expose] public section

namespace MathlibExt.GameTheory.SelfishRouting

open Finset Set

variable {ι : Type*} {n : ι → ℕ}

/-- **Latency along a serial path.** At path flow $t$, the delay on path $i$ is
$L_i(t)=\sum_j \ell_{ij}(t)$: the same flow traverses all its links.

Source: [D. Acemoglu and A. Ozdaglar, *Competition in Parallel-Serial Networks*
(§II, Definition 1)][acemogluOzdaglar2007parallelSerial]. -/
noncomputable def serialLatency (ℓ : (i : ι) → Fin (n i + 1) → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  ∑ j, ℓ i j t

/-- **Price along a serial path.** When each provider charges $p_{ij}$ per unit of traffic,
users pay $P_i=\sum_j p_{ij}$ per unit sent on path $i$.

Source: [D. Acemoglu and A. Ozdaglar, *Competition in Parallel-Serial Networks*
(§II, Definition 1)][acemogluOzdaglar2007parallelSerial]. -/
noncomputable def serialPrice (p : (i : ι) → Fin (n i + 1) → ℝ) (i : ι) : ℝ := ∑ j, p i j

/-- **Path prices after one provider changes price.** Replacing the price of link $j$ on path
$i$ by $q$ changes its path price to $P_i-p_{ij}+q$ and leaves every other path price unchanged.

Source: [D. Acemoglu and A. Ozdaglar, *Competition in Parallel-Serial Networks*
(§III, Definition 3)][acemogluOzdaglar2007parallelSerial]. -/
noncomputable def serialDeviation [DecidableEq ι] (p : (i : ι) → Fin (n i + 1) → ℝ)
    (i : ι) (j : Fin (n i + 1)) (q : ℝ) : ι → ℝ :=
  Function.update (serialPrice p) i (serialPrice p i - p i j + q)

variable [Fintype ι] [DecidableEq ι]

/-- **Weak oligopoly equilibrium with serial providers.** Link prices are nonnegative and $x$
is a priced Wardrop flow for the path sums and the outside option of cost $R$. For every link
and every alternative price $q\ge 0$, each Wardrop response $z$ at the changed prices gives its
provider revenue $qz_i\le p_{ij}x_i$.

Source: [D. Acemoglu and A. Ozdaglar, *Competition in Parallel-Serial Networks*
(Definition 3)][acemogluOzdaglar2007parallelSerial]. -/
def IsSerialEquilibrium (ℓ : (i : ι) → Fin (n i + 1) → ℝ → ℝ) (d R : ℝ)
    (p : (i : ι) → Fin (n i + 1) → ℝ) (x : ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ IsPricedWardrop (serialLatency ℓ) (serialPrice p) d R x ∧
    ∀ i j q, 0 ≤ q → ∀ z, IsPricedWardrop (serialLatency ℓ) (serialDeviation p i j q) d R z →
      q * z i ≤ p i j * x i

/-- **Strict oligopoly equilibrium with serial providers.** Link prices are nonnegative and $x$
is a priced Wardrop flow for the path sums and reservation utility $R$. Every unilateral price
$q\ge 0$ different from $p_{ij}$ gives strictly lower revenue $qz_i<p_{ij}x_i$ for every
Wardrop response $z$. Full transmission is not part of strictness.

Source: [D. Acemoglu and A. Ozdaglar, *Competition in Parallel-Serial Networks*
(Definitions 4–5)][acemogluOzdaglar2007parallelSerial]. -/
def IsStrictSerialEquilibrium (ℓ : (i : ι) → Fin (n i + 1) → ℝ → ℝ) (d R : ℝ)
    (p : (i : ι) → Fin (n i + 1) → ℝ) (x : ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ IsPricedWardrop (serialLatency ℓ) (serialPrice p) d R x ∧
    ∀ i j q, 0 ≤ q → q ≠ p i j → ∀ z,
      IsPricedWardrop (serialLatency ℓ) (serialDeviation p i j q) d R z → q * z i < p i j * x i

omit [DecidableEq ι] in
private theorem flow_ge_of_discounted_cost {F : ι → ℝ → ℝ} {P P' x z : ι → ℝ} {d R k : ℝ}
    (hW : IsPricedWardrop F P d R x) (hW' : IsPricedWardrop F P' d R z) (i : ι)
    (hi : 0 < x i) (hk : k < 1) (hother : ∀ s, s ≠ i → P' s = P s)
    (hcost : z i < k * x i → F i (z i) + P' i < F i (x i) + P i) : k * x i ≤ z i := by
  by_contra! hlow
  obtain ⟨L, hused, hlev, hR, -⟩ := hW.exists_level
  obtain ⟨L', hused', hlev', -, hfull'⟩ := hW'.exists_level
  obtain ⟨-, hm, -, hx, hs, -, -⟩ := isPricedWardrop_iff.mp hW
  obtain ⟨-, -, -, hz, -, -, -⟩ := isPricedWardrop_iff.mp hW'
  have hdrop : L' < L := (hlev' i).trans_lt ((hcost hlow).trans_eq (hused i hi))
  have hi' : z i < x i := hlow.trans (by nlinarith [mul_pos (sub_pos.mpr hk) hi])
  have hle (s : ι) : z s ≤ x s := by
    by_cases heq : s = i
    · simpa [heq] using hi'.le
    by_contra! hinc
    have hmon := hm s (hx s) (hz s) hinc.le
    have hcost' := hused' s ((hx s).trans_lt hinc)
    rw [hother s heq] at hcost'
    linarith [hlev s]
  have hsum := sum_lt_sum (s := univ) (fun s _ => hle s) ⟨i, mem_univ i, hi'⟩
  linarith [hfull' (hdrop.trans_le hR)]

variable {ℓ : (i : ι) → Fin (n i + 1) → ℝ → ℝ} {p : (i : ι) → Fin (n i + 1) → ℝ}
  {d R : ℝ} {x : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
private theorem path_chord (i : ι) (hconv : ∀ j, ConvexOn ℝ (Ici 0) (ℓ i j))
    (hzero : ∀ j, ℓ i j 0 = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hts : t ≤ s) :
    serialLatency ℓ i t * s ≤ t * serialLatency ℓ i s := by
  change (∑ j, ℓ i j t) * s ≤ t * ∑ j, ℓ i j s
  rw [sum_mul, mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_convexOn (hconv j) (hzero j) hs ht hts

-- A price below the latency admits a profitable increase. The chord from zero guarantees that
-- at least a fraction k of the traffic stays: below that flow the changed path would be cheaper
-- than the old common cost, even after the increase.
private theorem latency_le_link_price (he : IsStrictSerialEquilibrium ℓ d R p x) (i : ι)
    (hi : 0 < x i) (j : Fin (n i + 1)) (hc : ∀ s, ConvexOn ℝ (Ici 0) (ℓ i s))
    (h0 : ∀ s, ℓ i s 0 = 0) : serialLatency ℓ i (x i) ≤ p i j := by
  by_contra! hbad
  let a := serialLatency ℓ i (x i)
  have ha : 0 < a := (he.1 i j).trans_lt hbad
  obtain ⟨k, hpk, hk⟩ := exists_between ((div_lt_one ha).mpr hbad)
  have hmargin := (div_lt_iff₀ ha).mp hpk
  let q := p i j + (1 - k) * a
  have hraise : p i j < q := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hk) ha)
  have hq := (he.1 i j).trans_lt hraise
  obtain ⟨hcont, hmono, hP, hx, hs, -, -⟩ := isPricedWardrop_iff.mp he.2.1
  have hP' (s : ι) : 0 ≤ serialDeviation p i j q s := by
    by_cases hsi : s = i
    · subst s
      change 0 ≤ Function.update (serialPrice p) i _ i
      rw [Function.update_self]
      linarith [hP i]
    · exact (hP s).trans_eq (Function.update_of_ne hsi ..).symm
  have hd : 0 ≤ d := (sum_nonneg (s := Finset.univ) (fun s _ => hx s)).trans hs
  obtain ⟨z, hz⟩ := ((exists_isPricedWardrop_and_efficiency _ d R hd hcont hmono).1 _ hP').2
  have hzmin : k * x i ≤ z i := by
    apply flow_ge_of_discounted_cost he.2.1 hz i hi hk
    · exact fun s hsi => Function.update_of_ne hsi ..
    intro hzlo
    have hlt : z i < x i := hzlo.trans (by nlinarith [mul_pos (sub_pos.mpr hk) hi])
    have hch := path_chord i hc h0 hi ((isPricedWardrop_iff.mp hz).2.2.2.1 i) hlt.le
    have hlat : serialLatency ℓ i (z i) < k * a := by
      apply (mul_lt_mul_iff_left₀ hi).mp
      change serialLatency ℓ i (z i) * x i ≤ z i * a at hch
      nlinarith [mul_lt_mul_of_pos_right hzlo ha]
    dsimp only [serialDeviation]
    rw [Function.update_self]
    change serialLatency ℓ i (z i) + (serialPrice p i - p i j + (p i j + (1 - k) * a)) <
      a + serialPrice p i
    linarith
  have hbest := he.2.2 i j q hq.le hraise.ne' z hz
  have hgain := mul_pos (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hmargin)) hi
  have hrev := mul_le_mul_of_nonneg_left hzmin hq.le
  dsimp only [q] at hrev hbest
  nlinarith

omit [DecidableEq ι] in
private theorem surplus_le_value {F : ι → ℝ → ℝ} (hF : ∀ i t, 0 ≤ t → 0 ≤ F i t)
    {y : ι → ℝ} (hy : y ∈ pricedFeasible d) : pricedSocialSurplus F R y ≤ max R 0 * d := by
  rw [pricedSocialSurplus_eq]
  have hlat := sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (hy.1 i) (hF i _ (hy.1 i)))
  have hsum := sum_nonneg (s := Finset.univ) (fun i _ => hy.1 i)
  linarith [mul_le_mul_of_nonneg_right (le_max_left R 0) hsum,
    mul_le_mul_of_nonneg_left hy.2 (le_max_right R 0)]

/-- **Half of optimal surplus under full transmission.** Suppose each link's latency is convex,
nondecreasing and differentiable on nonnegative flows, with zero latency at zero. If prices and
flows form a strict equilibrium and $\sum_i x_i=d$, then every feasible comparison flow $y$
satisfies $S(y)\le 2S(x)$. The chord bound used here does not require differentiability.

Source: [D. Acemoglu and A. Ozdaglar, *Competition in Parallel-Serial Networks*
(Theorems 1–2)][acemogluOzdaglar2007parallelSerial]; [A. Ozdaglar and R. Srikant, *Incentives and
Pricing in Communications Networks* (Theorem 22.5)][ozdaglarSrikant2007incentives]. -/
theorem strictSerialSurplus_half (he : IsStrictSerialEquilibrium ℓ d R p x)
    (hfull : ∑ i, x i = d) (hc : ∀ i j, ConvexOn ℝ (Ici 0) (ℓ i j))
    (hm : ∀ i j, MonotoneOn (ℓ i j) (Ici 0)) (h0 : ∀ i j, ℓ i j 0 = 0)
    (_hdiff : ∀ i j, DifferentiableOn ℝ (ℓ i j) (Set.Ici 0)) {y : ι → ℝ}
    (hy : y ∈ pricedFeasible d) :
    pricedSocialSurplus (serialLatency ℓ) R y ≤ 2 * pricedSocialSurplus (serialLatency ℓ) R x := by
  obtain ⟨-, -, hP, hx, -, hused, -⟩ := isPricedWardrop_iff.mp he.2.1
  have hlat (i : ι) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ serialLatency ℓ i t :=
    sum_nonneg fun j _ => nonneg_of_monotoneOn (hm i j) (h0 i j) ht
  refine (surplus_le_value hlat hy).trans ?_
  rw [← hfull, mul_sum, pricedSocialSurplus, mul_sum]
  apply sum_le_sum
  intro i _
  rcases (hx i).eq_or_lt with hi | hi
  · simp [← hi]
  have hp0 := latency_le_link_price he i hi 0 (hc i) (h0 i)
  have htoll : p i 0 ≤ serialPrice p i := single_le_sum (fun j _ => he.1 i j) (mem_univ 0)
  have hu := (hused i hi).2
  rw [max_eq_left (by linarith [hlat i _ hi.le, hP i] : 0 ≤ R)]
  nlinarith [mul_nonneg hi.le (by linarith : 0 ≤ R - 2 * serialLatency ℓ i (x i))]

/-- **A weak equilibrium can destroy all surplus.** Take two paths with two zero-delay links
apiece, $d=R=1$, and price every link at $1$. Sending nothing is a weak equilibrium of surplus
zero. Sending the whole unit on the first path is feasible and optimal, with surplus one. Thus
no positive efficiency factor holds for weak equilibria. This zero-flow example is derived here.

Source: [D. Acemoglu and A. Ozdaglar, *Competition in Parallel-Serial Networks*
(§IV.A, Example 2, for the coordination failure)][acemogluOzdaglar2007parallelSerial]. -/
theorem weakSerialSurplus_zero :
    let ℓ : Bool → Fin 2 → ℝ → ℝ := fun _ _ _ => 0
    let p : Bool → Fin 2 → ℝ := fun _ _ => 1
    let x : Bool → ℝ := fun _ => 0
    let y : Bool → ℝ := fun i => if i then 0 else 1
    IsSerialEquilibrium (n := fun _ => 1) ℓ 1 1 p x ∧
      pricedSocialSurplus (serialLatency (n := fun _ => 1) ℓ) 1 x = 0 ∧ y ∈ pricedFeasible 1 ∧
      IsMaxOn (pricedSocialSurplus (serialLatency (n := fun _ => 1) ℓ) 1) (pricedFeasible 1) y ∧
      pricedSocialSurplus (serialLatency (n := fun _ => 1) ℓ) 1 y = 1 := by
  dsimp only
  have hL (i : Bool) (t : ℝ) : serialLatency (n := fun _ => 1) (fun _ _ _ => 0) i t = 0 := by
    change (∑ _ : Fin 2, (0 : ℝ)) = 0
    simp
  have hP (i : Bool) : serialPrice (n := fun _ => 1) (fun _ _ => 1) i = 2 := by
    change (∑ _ : Fin 2, (1 : ℝ)) = 2
    norm_num
  constructor
  · refine ⟨fun _ _ => zero_le_one, ?_, ?_⟩
    · apply isPricedWardrop_of_level (L := 1)
      · intro i
        change ContinuousOn (fun _ : ℝ => ∑ _ : Fin 2, (0 : ℝ)) _
        exact continuousOn_const
      all_goals norm_num [hL, hP, MonotoneOn]
    intro i j q hq z hz
    obtain ⟨-, -, -, hz0, -, hu, -⟩ := isPricedWardrop_iff.mp hz
    rcases (hz0 i).eq_or_lt with hzi | hzi
    · simp [← hzi]
    have hcap := (hu i hzi).2
    dsimp only [serialDeviation] at hcap
    norm_num [hL, hP] at hcap
    simp [show q = 0 by linarith]
  · dsimp only [pricedFeasible]
    simp [pricedSocialSurplus, hL, isMaxOn_iff]

noncomputable section TwoPaths

-- The first path (false) has m+1 providers; the second has one.
private abbrev counts (m : ℕ) (i : Bool) := if i then 0 else m

private abbrev delays (m : ℕ) (i : Bool) (_ : Fin (counts m i + 1)) (t : ℝ) :=
  if i then t / 2 else 0

private abbrev prices (m : ℕ) (a b : ℝ) (i : Bool) (_ : Fin (counts m i + 1)) :=
  if i then b / 2 else a

private abbrev flows (a b : ℝ) (i : Bool) := if i then b else 2 * a

private theorem tight_latency (m : ℕ) (i : Bool) (t : ℝ) :
    serialLatency (delays m) i t = if i then t / 2 else 0 := by
  dsimp only [serialLatency]
  cases i <;> simp [delays, counts]

private theorem tight_price (m : ℕ) (a b : ℝ) (i : Bool) :
    serialPrice (prices m a b) i = if i then b / 2 else (m + 1 : ℝ) * a := by
  dsimp only [serialPrice]
  cases i <;> simp [prices, counts]

private theorem tight_wardrop (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hfull : b + 2 * a = 1) (hprice : (m + 1 : ℝ) * a = b) :
    IsPricedWardrop (serialLatency (n := counts m) (delays m))
      (serialPrice (n := counts m) (prices m a b)) 1 1 (flows a b) := by
  apply isPricedWardrop_of_level (L := b)
  · intro i
    cases i
    · change ContinuousOn (fun _ : ℝ => ∑ _ : Fin (m + 1), (0 : ℝ)) _
      exact continuousOn_const
    · change ContinuousOn (fun t : ℝ => ∑ _ : Fin 1, t / 2) _
      simpa using (continuous_id.div_const (2 : ℝ)).continuousOn (s := Ici 0)
  · intro i u _ v _ huv
    cases i <;> simp [tight_latency]
    linarith
  · intro i
    cases i <;> simp [tight_price, hprice] <;> linarith
  · intro i
    cases i <;> simp [flows] <;> linarith
  · simpa [flows] using hfull.le
  · intro i _
    cases i <;> simp [tight_latency, tight_price, flows, hprice]
  · intro i
    cases i <;> simp [tight_latency, tight_price, flows, hprice]
  · linarith
  · intro _
    simpa [flows] using hfull

private theorem tight_strict (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hfull : b + 2 * a = 1) (hprice : (m + 1 : ℝ) * a = b) :
    IsStrictSerialEquilibrium (n := counts m) (delays m) 1 1 (prices m a b) (flows a b) := by
  refine ⟨?_, tight_wardrop m ha hb hfull hprice, ?_⟩
  · intro i j
    cases i <;> simp [prices] <;> linarith
  intro i j q hq hne z hz
  obtain ⟨-, -, -, hz0, hs, hu, -⟩ := isPricedWardrop_iff.mp hz
  rw [Fintype.sum_bool] at hs
  rcases (hz0 i).eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    cases i
    · exact mul_pos ha (by positivity : 0 < 2 * a)
    · exact mul_pos (half_pos hb) hb
  cases i
  · have heff : b - a + q ≤ z true / 2 + b / 2 := by
      have hle := (hu false hpos).1 true
      dsimp only [serialDeviation] at hle
      simpa [tight_latency, tight_price, prices, hprice] using hle
    change q ≠ a at hne
    change q * z false < a * (2 * a)
    have hbound : z false ≤ 4 * a - 2 * q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hbound hq, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  · have heff : z true / 2 + q ≤ b := by
      have hle := (hu true hpos).1 false
      dsimp only [serialDeviation] at hle
      simpa [tight_latency, tight_price, prices, hprice] using hle
    change q ≠ b / 2 at hne
    change q * z true < b / 2 * b
    have hbound : z true ≤ 2 * (b - q) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hbound hq, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

/-- **A two-path family of strict equilibria.** One path has $m+1$ independent zero-delay links;
the other has a single link with delay $t/2$. Demand and reservation utility are one. Write
$a=1/(m+3)$ and $b=(m+1)a$. Prices $a$ on each serial link and $b/2$ on the other path support
a strict equilibrium with flows $2a,b$, transmitting all demand. Its surplus is $1-b^2/2$;
sending everything on the zero-delay path attains the optimum of one.

Source: [D. Acemoglu and A. Ozdaglar, *Competition in Parallel-Serial Networks*
(§IV.D, Example 4)][acemogluOzdaglar2007parallelSerial]. -/
theorem strictSerialEquilibrium_twoPaths (m : ℕ) :
    let n := fun i : Bool => if i then 0 else m
    let ℓ := fun (i : Bool) (_ : Fin (n i + 1)) (t : ℝ) => if i then t / 2 else 0
    let a : ℝ := 1 / (m + 3)
    let b := (m + 1 : ℝ) * a
    let p := fun (i : Bool) (_ : Fin (n i + 1)) => if i then b / 2 else a
    let x := fun i : Bool => if i then b else 2 * a
    let y := fun i : Bool => if i then (0 : ℝ) else 1
    IsStrictSerialEquilibrium (n := n) ℓ 1 1 p x ∧ (∑ i, x i) = 1 ∧
      pricedSocialSurplus (serialLatency ℓ) 1 x = 1 - b ^ 2 / 2 ∧ y ∈ pricedFeasible 1 ∧
      IsMaxOn (pricedSocialSurplus (serialLatency ℓ) 1) (pricedFeasible 1) y ∧
      pricedSocialSurplus (serialLatency ℓ) 1 y = 1 := by
  let a : ℝ := 1 / (m + 3)
  let b := (m + 1 : ℝ) * a
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := mul_pos (by positivity) ha
  have hfull : b + 2 * a = 1 := by
    dsimp [b, a]
    field_simp
    ring
  refine ⟨tight_strict m ha hb hfull rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_bool]
    exact hfull
  · change pricedSocialSurplus (serialLatency (delays m)) 1 (flows a b) = 1 - b ^ 2 / 2
    simp only [pricedSocialSurplus, Fintype.sum_bool]
    simp [tight_latency, flows]
    linarith
  · dsimp only [pricedFeasible]
    simp
  · apply isMaxOn_iff.mpr
    intro z hz
    have hlat (i : Bool) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ serialLatency (delays m) i t := by
      cases i
      · simp [tight_latency]
      · simpa [tight_latency] using (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2))
    simpa [pricedSocialSurplus, tight_latency] using surplus_le_value (R := 1) hlat hz
  · simp [pricedSocialSurplus, tight_latency]

/-- **Sharpness of the half-surplus bound.** For every $\varepsilon>0$ there is a two-path
network with smooth convex nondecreasing link delays vanishing at zero, and a strict equilibrium
transmitting the whole unit demand, whose surplus is less than $(1/2+\varepsilon)$ times the
optimum. The optimum is positive (in fact one), and the comparison flow attains it.

Source: [D. Acemoglu and A. Ozdaglar, *Competition in Parallel-Serial Networks*
(Example 4 and Theorem 1)][acemogluOzdaglar2007parallelSerial]. -/
theorem strictSerialSurplus_half_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : Bool → ℕ) (ℓ : (i : Bool) → Fin (n i + 1) → ℝ → ℝ)
      (p : (i : Bool) → Fin (n i + 1) → ℝ) (x y : Bool → ℝ),
      (∀ i j, ConvexOn ℝ (Ici 0) (ℓ i j) ∧ MonotoneOn (ℓ i j) (Ici 0) ∧ ℓ i j 0 = 0 ∧
        Differentiable ℝ (ℓ i j)) ∧ IsStrictSerialEquilibrium ℓ 1 1 p x ∧ (∑ i, x i) = 1 ∧
      y ∈ pricedFeasible 1 ∧
      IsMaxOn (pricedSocialSurplus (serialLatency ℓ) 1) (pricedFeasible 1) y ∧
      pricedSocialSurplus (serialLatency ℓ) 1 y = 1 ∧ pricedSocialSurplus (serialLatency ℓ) 1 x <
        (1 / 2 + ε) * pricedSocialSurplus (serialLatency ℓ) 1 y := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  let a : ℝ := 1 / (m + 3)
  let b := (m + 1 : ℝ) * a
  obtain ⟨he, hfull, hsurp, hy, hmax, hone⟩ := strictSerialEquilibrium_twoPaths m
  refine ⟨counts m, delays m, prices m a b, flows a b, _, ?_, he, hfull, hy, hmax, hone, ?_⟩
  · intro i j
    cases i
    · exact ⟨convexOn_const _ (convex_Ici _), monotoneOn_const, rfl, differentiable_const _⟩
    · refine ⟨⟨convex_Ici _, ?_⟩, ?_, by simp [delays], differentiable_id.div_const _⟩
      · intro u _ v _ s t _ _ _
        change (s * u + t * v) / 2 ≤ s * (u / 2) + t * (v / 2)
        exact le_of_eq (by ring)
      · intro u _ v _ huv
        exact div_le_div_of_nonneg_right huv (by norm_num)
  · change pricedSocialSurplus (serialLatency (delays m)) 1 (flows a b) = 1 - b ^ 2 / 2 at hsurp
    rw [hsurp, hone, mul_one]
    have hden : 0 < (m + 3 : ℝ) := by positivity
    have hsmall : 2 / (m + 3 : ℝ) < ε := by
      apply (div_lt_iff₀ hden).mpr
      nlinarith [(div_lt_iff₀ hε).mp hm]
    have hid : b = 1 - 2 / (m + 3 : ℝ) := by
      dsimp [b, a]
      field_simp
      ring
    nlinarith [sq_nonneg (1 - b)]

end TwoPaths

end MathlibExt.GameTheory.SelfishRouting
