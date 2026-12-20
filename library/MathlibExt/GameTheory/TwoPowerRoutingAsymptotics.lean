/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Light-traffic price of anarchy on two parallel monomial routes

The flow coordinate is the load on the second route. Feasibility then determines the first
load. Demand, loads and exponents are real. All powers in the routing model are taken on
nonnegative loads; division in the price and in the asymptotic statement is at positive demand.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.TwoPowerRouting

open Set Filter
open scoped Topology

/-- **Total travel cost of a split.**
For real demand $M>0$, positive real exponents $p,q$, and a real second-route load
$0\le y\le M$, the first load is $M-y$. Total cost is the sum, over both links, of the
load times its own latency; the latencies are $x^p$ and $y^q$ respectively.

Source: Colini-Baldeschi, Cominetti, Mertikopoulos and Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), arXiv:1703.00927v2,
Proposition 7.1, §7 (10 April 2018), assumes $0<d_1<d_2$ and one source–destination pair.
Appendix C computes total travel cost as load times delay summed over both links. The
unrestricted real-coordinate expression is defined here with the second link as coordinate. -/
def cost (p q M y : ℝ) : ℝ := (M - y) ^ p * (M - y) + y ^ q * y

/-- **Wardrop condition for the two parallel links.**
At positive real demand $M$ and positive real powers $p,q$, a real load $y$ on the second
link is a feasible equilibrium if both loads are nonnegative and neither used link has
strictly greater latency than its alternative. The latencies are $(M-y)^p$ and $y^q$.

Source: Colini-Baldeschi, Cominetti, Mertikopoulos and Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), arXiv:1703.00927v2,
§7, Proposition 7.1 and its proof in Appendix C (10 April 2018), treats two ordered positive
powers at positive inflow and equates the two used-link costs. The predicate on an arbitrary
proposed split, including unused-link cases, is formulated here. -/
def Wardrop (p q M y : ℝ) : Prop := y ∈ Icc 0 M ∧
  (0 < M - y → (M - y) ^ p ≤ y ^ q) ∧ (0 < y → y ^ q ≤ (M - y) ^ p)

-- Solve v + skv^r = 1 in the open unit interval. The inverse need not be differentiable.
/-- **Normalized second-route load.**
For positive real parameters $r,k,s$, select a real $v$ strictly between zero and one with
$v+skv^r=1$. The definition returns zero if there is no such root outside this setting.

Source: Colini-Baldeschi, Cominetti, Mertikopoulos and Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), 10 April 2018, §7,
Proposition 7.1; auxiliary parametrization defined here. -/
def share (r k s : ℝ) : ℝ := by
  classical
  exact if h : ∃ v : ℝ, 0 < v ∧ v < 1 ∧ v + s * k * v ^ r = 1 then h.choose else 0

private lemma share_spec {r k s : ℝ} (hr : 0 < r) (hk : 0 < k) (hs : 0 < s) :
    0 < share r k s ∧ share r k s < 1 ∧ share r k s + s * k * (share r k s) ^ r = 1 := by
  let F (v : ℝ) := v + s * k * v ^ r
  have hF : Continuous F :=
    continuous_id.add (continuous_const.mul (Real.continuous_rpow_const hr.le))
  have hz : F 0 = 0 := by simp [F, Real.zero_rpow hr.ne']
  have ho : 1 < F 1 := by simp [F, mul_pos hs hk]
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hF.continuousOn
    (show 1 ∈ Icc (F 0) (F 1) from ⟨by rw [hz]; norm_num, ho.le⟩)
  have hv0 := lt_of_le_of_ne hv.1 (fun e => by rw [← e, hz] at he; norm_num at he)
  have hv1 := lt_of_le_of_ne hv.2 (fun e => by rw [e] at he; linarith)
  have ex : ∃ v : ℝ, 0 < v ∧ v < 1 ∧ v + s * k * v ^ r = 1 := ⟨v, hv0, hv1, he⟩
  unfold share; rw [dite_eq_left ex]; exact ex.choose_spec

/-- **Second-route load with parameter $k$.**
For real $0<p<q$, $k>0$ and demand $M>0$, the second-link load is $Mv$, where $v$ is the
selected root in $(0,1)$ of $v+kM^{q/p-1}v^{q/p}=1$.

Source: Colini-Baldeschi, Cominetti, Mertikopoulos and Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), 10 April 2018, §7,
Proposition 7.1, whose two-link setting this load parametrizes; the source does not use
this parametrization. -/
def load (p q k M : ℝ) : ℝ := M * share (q / p) k (M ^ (q / p - 1))

private lemma load_spec {p q k M : ℝ} (hp : 0 < p) (hq : p < q) (hk : 0 < k) (hM : 0 < M) :
    let y := load p q k M
    0 < y ∧ y < M ∧ M - y = k * y ^ (q / p) ∧ (M - y) ^ p = k ^ p * y ^ q := by
  let r := q / p
  let v := share r k (M ^ (r - 1))
  have hr : 0 < r := div_pos (hp.trans hq) hp
  obtain ⟨hv, hv1, he⟩ := share_spec hr hk (Real.rpow_pos_of_pos hM (r - 1))
  change v + M ^ (r - 1) * k * v ^ r = 1 at he
  have hpow : M ^ (r - 1) * M = M ^ r := by rw [← Real.rpow_add_one hM.ne']; congr 1; ring
  have hy : 0 < M * v := mul_pos hM hv
  have hxy : M - M * v = k * (M * v) ^ r := by
    rw [Real.mul_rpow hM.le hv.le, ← hpow]; linarith only [congrArg (M * ·) he]
  refine ⟨hy, by simpa [load, r] using mul_lt_mul_of_pos_left hv1 hM, hxy, ?_⟩
  change (M - M * v) ^ p = _
  rw [hxy, Real.mul_rpow hk.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le]
  congr 2; exact div_mul_cancel₀ q hp.ne'

/-- **Unique Wardrop split for unequal positive real powers.**
Let the two parallel links have latencies $x^p$ and $y^q$ at their respective loads, with
real $0<p<q$ and demand $M>0$. Let $v$ be the selected root in $(0,1)$ of
$v+M^{q/p-1}v^{q/p}=1$. A real second-link load $y$, with first-link load $x=M-y$, is
feasible and satisfies Wardrop's used-link condition if and only if $y=Mv$.

Source: Colini-Baldeschi, Cominetti, Mertikopoulos and Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), 10 April 2018, §7,
Proposition 7.1, which gives the price of anarchy (7.2)–(7.4) for these links; the
equilibrium split and its uniqueness are proved here. -/
theorem wardrop_iff {p q M : ℝ} (hp : 0 < p) (hq : p < q) (hM : 0 < M) (y : ℝ) :
    Wardrop p q M y ↔ y = load p q 1 M := by
  obtain ⟨hz, hzM, _, hlat⟩ := load_spec hp hq (by norm_num : (0:ℝ) < 1) hM
  rw [Real.one_rpow, one_mul] at hlat
  constructor
  · rintro ⟨⟨hy, hyM⟩, hl, hr⟩
    rcases lt_trichotomy y (load p q 1 M) with h | h | h
    · have H := hl (by linarith)
      have H₁ := Real.rpow_lt_rpow (by linarith : 0 ≤ M - load p q 1 M) (sub_lt_sub_left h M) hp
      have H₂ := Real.rpow_lt_rpow hy h (hp.trans hq)
      linarith
    · exact h
    · have H := hr (hz.trans h)
      have H₁ := Real.rpow_lt_rpow (sub_nonneg.mpr hyM) (sub_lt_sub_left h M) hp
      have H₂ := Real.rpow_lt_rpow hz.le h (hp.trans hq)
      linarith
  · rintro rfl; exact ⟨⟨hz.le, hzM.le⟩, fun _ => hlat.le, fun _ => hlat.ge⟩

private lemma tangent {p x z : ℝ} (hp : 0 < p) (hx : 0 < x) (hz : 0 ≤ z) :
    (p + 1) * x ^ p * (z - x) ≤ z ^ p * z - x ^ p * x := by
  let f (t : ℝ) := t ^ (p + 1)
  have hd : HasDerivAt f ((p + 1) * x ^ p) x := by
    simpa [f] using Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hx.ne')
  have hc := convexOn_rpow (by linarith : 1 ≤ p + 1)
  have h : (p + 1) * x ^ p * (z - x) ≤ f z - f x := by
    rcases lt_trichotomy x z with h | rfl | h
    · apply (le_div_iff₀ (sub_pos.mpr h)).mp
      simpa only [slope_def_field] using hc.le_slope_of_hasDerivAt hx.le hz h hd
    · simp
    · have hs := hc.slope_le_of_hasDerivAt hz hx.le h hd
      rw [slope_def_field] at hs
      have := (div_le_iff₀ (sub_pos.mpr h)).mp hs; linarith
  have expand (t : ℝ) (ht : 0 ≤ t) : f t = t ^ p * t := by
    rcases ht.eq_or_lt with rfl | ht
    · simp [f, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    · exact Real.rpow_add_one ht.ne' _
  rwa [expand z hz, expand x hx.le] at h

/-- **A global optimum for the routing game.**
For real $0<p<q$ and demand $M>0$, set $k=((q+1)/(p+1))^{1/p}$. Let $v$ be the selected
root in $(0,1)$ of $v+kM^{q/p-1}v^{q/p}=1$, and put $y=Mv$. Then $y\in[0,M]$ and
$C(y)\le C(z)$ for every $z\in[0,M]$, where $C(t)=(M-t)(M-t)^p+t\,t^q$ is the cost of
sending $t$ on the second link and $M-t$ on the first.

Source: Colini-Baldeschi, Cominetti, Mertikopoulos and Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), 10 April 2018, §7,
Proposition 7.1; global minimality verified here. -/
theorem optimal_split {p q M : ℝ} (hp : 0 < p) (hq : p < q) (hM : 0 < M) :
    let k := ((q + 1) / (p + 1)) ^ p⁻¹
    let y := load p q k M
    y ∈ Icc 0 M ∧ ∀ z ∈ Icc 0 M, cost p q M y ≤ cost p q M z := by
  dsimp only
  let c := (q + 1) / (p + 1)
  have hcp : 0 < c := div_pos (by linarith) (by linarith)
  obtain ⟨hy, hyM, _, hlat⟩ := load_spec hp hq (Real.rpow_pos_of_pos hcp p⁻¹) hM
  rw [Real.rpow_inv_rpow hcp.le hp.ne'] at hlat
  let y := load p q (c ^ p⁻¹) M
  have hm : (p + 1) * (M - y) ^ p = (q + 1) * y ^ q := by
    change (M - y) ^ p = c * y ^ q at hlat
    rw [hlat, ← mul_assoc, show (p + 1) * c = q + 1 by dsimp [c]; field_simp]
  refine ⟨⟨hy.le, hyM.le⟩, fun z hz => ?_⟩
  have ha := tangent hp (sub_pos.mpr hyM) (sub_nonneg.mpr hz.2)
  have hb := tangent (hp.trans hq) hy hz.1
  rw [hm] at ha
  dsimp [cost]; linarith only [ha, hb]

/-- **Equilibrium cost divided by optimal cost.**
For positive real demand $M$ and exponents $0<p<q$, the numerator is total cost at the
unique Wardrop split; the denominator is total cost at a global minimizing split. Latencies
are the monomials with coefficient one. No ratio at zero demand is asserted.

Source: Colini-Baldeschi, Cominetti, Mertikopoulos and Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), 10 April 2018, §7,
Proposition 7.1, price of anarchy. -/
def poa (p q M : ℝ) : ℝ := cost p q M (load p q 1 M) /
  cost p q M (load p q (((q + 1) / (p + 1)) ^ p⁻¹) M)

/-- **Price computed from any equilibrium and any optimal split.**
Fix real powers $0<p<q$ and real demand $M>0$. Suppose $w$ is a feasible Wardrop second-link
load and $z$ is a feasible real second-link load minimizing total travel cost among all splits
in $[0,M]$. For the two links with latencies $x^p$ and $y^q$, the optimal cost is positive and
the price of anarchy is the total cost at $w$ divided by that at $z$.

Source: Colini-Baldeschi, Cominetti, Mertikopoulos and Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), arXiv:1703.00927v2,
§7, Proposition 7.1 and Appendix C (10 April 2018), use equilibrium and optimal costs for
ordered positive powers. Positivity of the denominator and agreement of the selected-root ratio
with every admissible equilibrium and minimizing split are proved here. -/
theorem poa_eq_cost_ratio {p q M w z : ℝ} (hp : 0 < p) (hq : p < q) (hM : 0 < M)
    (hw : Wardrop p q M w) (hz : z ∈ Icc 0 M)
    (hmin : ∀ t ∈ Icc 0 M, cost p q M z ≤ cost p q M t) :
    0 < cost p q M z ∧ poa p q M = cost p q M w / cost p q M z := by
  obtain ⟨hfeas, hopt⟩ := optimal_split hp hq hM
  have he := le_antisymm (hopt z hz) (hmin _ hfeas)
  constructor
  · rcases hz.1.eq_or_lt with rfl | hpos
    · simp [cost, mul_pos (Real.rpow_pos_of_pos hM p) hM]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _)
        (sub_nonneg.mpr hz.2)) (mul_pos (Real.rpow_pos_of_pos hpos _) hpos)
  · rw [poa, he, (wardrop_iff hp hq hM w).mp hw]

private def scaled (r q k c s : ℝ) : ℝ :=
  let v := share r k s
  v ^ q * (1 + (c - 1) * (1 - v))

private lemma cost_eq_scaled {p q M k : ℝ} (hp : 0 < p) (hq : p < q) (hM : 0 < M)
    (hk : 0 < k) : cost p q M (load p q k M) =
      (M ^ q * M) * scaled (q / p) q k (k ^ p) (M ^ (q / p - 1)) := by
  obtain ⟨_, _, _, hlat⟩ := load_spec hp hq hk hM
  have hv := (share_spec (div_pos (hp.trans hq) hp) hk
    (Real.rpow_pos_of_pos hM (q / p - 1))).1
  rw [cost, hlat]; unfold scaled load
  rw [Real.mul_rpow hM.le hv.le]; ring

private lemma scaled_limits {r q k : ℝ} (hr : 0 < r) (hk : 0 < k) (c : ℝ) :
    Tendsto (scaled r q k c) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun s => (scaled r q k c s - 1) / s) (𝓝[>] 0) (𝓝 (k * (c - 1 - q))) := by
  let v := share r k
  have pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have spec (s : ℝ) (hs : 0 < s) := share_spec hr hk hs
  have hsk : Tendsto (fun s : ℝ => s * k) (𝓝[>] 0) (𝓝 0) := by
    have H : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using H.mul_const k
  have hdif : Tendsto (fun s => 1 - v s) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ hsk
    · filter_upwards [pos] with s hs using sub_nonneg.mpr (spec s hs).2.1.le
    · filter_upwards [pos] with s hs
      obtain ⟨hv, hv1, he⟩ := spec s hs
      have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_one hv.le hv1.le hr.le) (mul_pos hs hk).le
      dsimp [v]; linarith
  have hv : Tendsto v (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdif
  have hvp (e : ℝ) : Tendsto (fun s => v s ^ e) (𝓝[>] 0) (𝓝 1) := by
    simpa using hv.rpow_const (p := e) (Or.inl one_ne_zero)
  have hpunct : Tendsto v (𝓝[>] 0) (𝓝[≠] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨hv, pos.mono fun s hs => (spec s hs).2.1.ne⟩
  have hsl : Tendsto (fun s => slope (fun t : ℝ => t ^ q) 1 (v s)) (𝓝[>] 0) (𝓝 q) := by
    simpa only [Function.comp_def, Real.one_rpow, mul_one] using
      (Real.hasDerivAt_rpow_const (p := q) (Or.inl one_ne_zero)).tendsto_slope.comp hpunct
  constructor
  · unfold scaled
    simpa [v] using (hvp q).mul ((tendsto_const_nhds (x := (1:ℝ))).add
      (hdif.const_mul (c - 1)))
  · have lim := ((hvp r).const_mul k).mul (((hvp q).const_mul (c - 1)).sub hsl)
    apply (show Tendsto _ _ (𝓝 (k * (c - 1 - q))) from by simpa using lim).congr'
    filter_upwards [pos] with s hs
    obtain ⟨_, hv1, he⟩ := spec s hs
    change v s + s * k * v s ^ r = 1 at he
    have hvne : v s - 1 ≠ 0 := sub_ne_zero.mpr hv1.ne
    unfold scaled
    change k * v s ^ r * ((c - 1) * v s ^ q - slope (fun t : ℝ => t ^ q) 1 (v s)) =
      (v s ^ q * (1 + (c - 1) * (1 - v s)) - 1) / s
    rw [slope_def_field, Real.one_rpow]
    field_simp [hvne, hs.ne']
    linear_combination (norm := ring) ((v s ^ q * c - v s ^ q) * (v s - 1) - (v s ^ q - 1)) * he

/-- **Exact leading excess price in light traffic.**
Consider one commodity of positive real demand $M$ and two parallel links with latency
functions $x^p$ and $y^q$, where $0<p<q$ are real. Write $P(M)$ for the total cost at the
Wardrop equilibrium divided by the least total cost of a feasible split. As $M$ decreases
to zero, $(P(M)-1)/M^{q/p-1}$ tends to $p((1+q)/(1+p))^{1+1/p}-q$.

Source: Colini-Baldeschi, Cominetti, Mertikopoulos and Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), arXiv:1703.00927v2,
§7, Proposition 7.1, (7.2)–(7.4), and Appendix C (10 April 2018), give the light-traffic
expansion and its coefficient for $0<d_1<d_2$, unit monomial coefficients and one
origin–destination pair. The equivalent normalized one-sided limit at zero is proved here. -/
theorem tendsto_normalized_poa {p q : ℝ} (hp : 0 < p) (hq : p < q) :
    Tendsto (fun M : ℝ => (poa p q M - 1) / M ^ (q / p - 1)) (𝓝[>] 0)
      (𝓝 (p * ((1 + q) / (1 + p)) ^ (1 + 1 / p) - q)) := by
  let r := q / p
  let c := (q + 1) / (p + 1)
  let k := c ^ p⁻¹
  have hr : 0 < r := div_pos (hp.trans hq) hp
  have ha : 0 < r - 1 := sub_pos.mpr ((one_lt_div hp).mpr hq)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have hk : 0 < k := Real.rpow_pos_of_pos hc _
  have hs : Tendsto (fun M : ℝ => M ^ (r - 1)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun M : ℝ => M ^ (r - 1)) (𝓝[>] 0) (𝓝 ((0:ℝ) ^ (r - 1))) :=
        (Real.continuous_rpow_const ha.le).continuousAt.continuousWithinAt
      simpa only [Real.zero_rpow ha.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with M (hM : 0 < M) using Real.rpow_pos_of_pos hM _
  obtain ⟨_, e⟩ := scaled_limits (q := q) hr zero_lt_one 1
  obtain ⟨o₀, o⟩ := scaled_limits (q := q) hr hk c
  have lim := (((e.sub o).div o₀ one_ne_zero).comp hs)
  have coeff : (1 * (1 - 1 - q) - k * (c - 1 - q)) / 1 =
      p * ((1 + q) / (1 + p)) ^ (1 + 1 / p) - q := by
    rw [add_comm 1 q, add_comm 1 p, ← show c = (q + 1) / (p + 1) from rfl,
      Real.rpow_add hc, Real.rpow_one, one_div]
    have hc' : c * (p + 1) = q + 1 := div_mul_cancel₀ _ (by linarith : p + 1 ≠ 0)
    change _ = p * (c * k) - q
    rw [div_one]; linear_combination -k * hc'
  rw [← coeff]; apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with M (hM : 0 < M)
  let s := M ^ (r - 1)
  have he := cost_eq_scaled hp hq hM (by norm_num : (0:ℝ) < 1)
  have ho := cost_eq_scaled hp hq hM hk
  rw [Real.one_rpow] at he
  rw [show k ^ p = c from Real.rpow_inv_rpow hc.le hp.ne'] at ho
  have hmul : M ^ q * M ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hM _) hM).ne'
  have hopt : scaled r q k c s ≠ 0 := by
    obtain ⟨hy, hyM, _, _⟩ := load_spec hp hq hk hM
    have hpos : 0 < cost p q M (load p q k M) := by unfold cost; positivity
    exact fun h => by rw [ho, h, mul_zero] at hpos; exact hpos.false
  change ((scaled r q 1 1 s - 1) / s - (scaled r q k c s - 1) / s) / scaled r q k c s = _
  rw [poa, he, ho, mul_div_mul_left _ _ hmul]
  change ((_ - 1) / s - (_ - 1) / s) / scaled r q k c s =
    (scaled r q 1 1 s / scaled r q k c s - 1) / s
  have hsne : s ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
  field_simp [hopt, hsne]; ring

/-- **The leading light-traffic coefficient is strictly positive.**
For any real exponents $0<p<q$, the coefficient $p((1+q)/(1+p))^{1+1/p}-q$ is positive.
Thus the leading term for the excess equilibrium-to-optimum cost ratio does not vanish.

Source: Colini-Baldeschi, Cominetti, Mertikopoulos and Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), 10 April 2018, §7,
Proposition 7.1, equation (7.4). -/
theorem coefficient_pos {p q : ℝ} (hp : 0 < p) (hq : p < q) :
    0 < p * ((1 + q) / (1 + p)) ^ (1 + 1 / p) - q := by
  let c := (1 + q) / (1 + p)
  have hden : 0 < 1 + p := by linarith
  have hc : 1 < c := (one_lt_div hden).mpr (by linarith)
  have he : 1 < 1 + 1 / p := by linarith [one_div_pos.mpr hp]
  have hd := Real.hasDerivAt_rpow_const (p := 1 + 1 / p) (x := 1) (Or.inl one_ne_zero)
  have h := (strictConvexOn_rpow he).lt_slope_of_hasDerivAt (by norm_num : 1 ∈ Ici (0:ℝ))
    (zero_le_one.trans hc.le) hc hd
  rw [slope_def_field, Real.one_rpow, Real.one_rpow, mul_one] at h
  have h' := mul_lt_mul_of_pos_left ((lt_div_iff₀ (sub_pos.mpr hc)).mp h) hp
  have hc' : c * (1 + p) = 1 + q := div_mul_cancel₀ _ hden.ne'
  change 0 < p * c ^ (1 + 1 / p) - q
  have h'' : p * (1 + 1 / p) = p + 1 := by field_simp
  rw [← mul_assoc, h''] at h'
  linarith

end MathlibExt.GameTheory.TwoPowerRouting
