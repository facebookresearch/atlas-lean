/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.CentralEnergy
public import MathlibExt.Combinatorics.Erdos625.PairRegions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real Filter Topology DiscreteGaussian

private noncomputable abbrev A (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev bN (n : ℕ) := A n - retainedWidth n
private noncomputable abbrev tN (n : ℕ) := phaseCap n - 1
private noncomputable abbrev center (n : ℕ) (δ : ℝ) (m : Multiset ℕ) :=
  m.powerset.toFinset.filter (fun l => n ≤ 10000*l.sum ∧ δ*n ≤ ((m-l).sum : ℝ))

private theorem central_error {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    log 4 + 18 * (log n)^2 + (n : ℝ)^(1/2 : ℝ) ≤ e*n := by
  let na := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := na.eventually ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
    (show 0 < e/72 by positivity))
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp na
  filter_upwards [h, hpow.eventually_ge_atTop (4/e), na.eventually_ge_atTop (12/e),
    eventually_ge_atTop 1] with n h h₁ h₂ hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change ‖(log n)^(2 : ℝ)‖ ≤ e/72*‖(n : ℝ)^(1 : ℝ)‖ at h
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_one, norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), norm_eq_abs, abs_of_pos hn'] at h
  change 4/e ≤ (n : ℝ)^(1/2 : ℝ) at h₁
  have hp := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h₁)
    (rpow_nonneg hn'.le (1/2 : ℝ))
  have heq : (n : ℝ)^(1/2 : ℝ)*n^(1/2 : ℝ) = n := by rw [← rpow_add hn']; norm_num
  nlinarith only [h, hp, congrArg (fun t => t*e) heq, (div_le_iff₀ he).mp h₂,
    log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ)), mul_nonneg he.le hn'.le]

/-- **Joint good-pair moment on the central interval.** For a fixed $0<\delta\le1$ and every
large $n$, put $A=\lfloor\alpha_0(n)\rfloor$, $b=A-\lceil8\sqrt{\log n}\rceil$, and let $t$
be one below the active cutoff. Let $m$ be a complete profile of at most $n$ positive classes
of sizes in $[b,t]$. In $G(n,1/2)$, $Z$ counts its unordered homogeneous partitions passing
the three tests at cutoffs $b,A$. Suppose $\mathbb E Z\ge2^{|m|}M(n,m)/2$. For each common
subprofile $l$ with $\sum l\ge n/10000$ and $\sum(m-l)\ge\delta n$, assume the ordinary mean
satisfies $M(n,l)\ge e^{\delta n/20000000}B(l,m-l)^2$. Summed over exactly these common
profiles, the ordered-pair contribution divided by $(\mathbb E Z)^2$ is at most
$e^{-\delta n/40000000}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, Lemma 6.4)][heckelPanagiotou2024] for the middle range of ordinary colorings. The
fixed central interval and its exponential estimate for good homogeneous pairs are derived here. -/
public theorem central_pair_moment {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) : ∀ᶠ n : ℕ in atTop,
    let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    ∀ m : Multiset ℕ, m.sum = n → m.card ≤ n → 0 ∉ m →
    (∀ u ∈ m, b ≤ u ∧ u ≤ phaseCap n - 1) →
    ((2 : ℝ) ^ m.card * profileMean n m) / 2 ≤ goodProfileMean n b a m →
    let J := m.powerset.toFinset.filter (fun l => n ≤ 10000 * l.sum ∧ δ * n ≤ ((m - l).sum : ℝ))
    (∀ l ∈ J, exp (δ * n / 20000000) * (profileMarkings l (m - l) : ℝ) ^ 2 ≤ profileMean n l) →
    goodPairMoment n b a m (fun P Q => (P ∩ Q).val.map Finset.card ∈ J) /
      (goodProfileMean n b a m) ^ 2 ≤ exp (-(δ * n / 40000000)) := by
  filter_upwards [middle_region_from_surplus hδ hδ', central_error
    (show 0 < δ/40000000 by positivity)] with n h hh
  intro a b m hm hkn h0 hs hhalf J hsur
  apply (h m J (δ*n/20000000) hm hkn h0 hs hhalf ?_).trans
  · apply exp_le_exp.mpr; linarith only [hh]
  · intro l hl
    obtain ⟨hmem, _, hres⟩ := mem_filter.mp hl
    exact ⟨Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hmem),hres,hsur _ hl⟩

/-- **Four overlap estimates for a single profile.** There are $\beta,\eta>0$ and $0<\delta<1$
such that for every large $n$ one complete profile has $1\le k\le K-\beta n/(\log n)^3$ classes.
Write $A=\lfloor\alpha_0(n)\rfloor$, $b=A-\lceil8\sqrt{\log n}\rceil$. The active cutoff is
$T=A$ if $\mu_{A-1}\ge n^{21/20}$ and $T=A-1$ otherwise; $K$ is its ordinary first-moment
crossing and $t=T-1$. Class sizes lie in $[\max(2,b),t]$. In $G(n,1/2)$, $Z$ counts unordered
homogeneous partitions of this profile passing the three block tests with cutoffs $b,A$.
Its mean is at least $e^{\eta n/\log n}/2$. For an ordered pair counted in the same graph,
let $\lambda$ be the vertex fraction in identical blocks. Dividing each range contribution
by $(\mathbb E Z)^2$ gives the following upper bounds, including endpoints:

* $\lambda\le(\log n)^{-3}$: $\exp(k_t^2/\mu_t+1030(\log n)^2)$;
* $(\log n)^{-3}\le\lambda\le1/10000$: $\exp(-n/(2000(\log n)^3))$;
* $1/10000\le\lambda\le1-\delta$: $\exp(-\delta n/40000000)$;
* $1-\delta\le\lambda$: $\exp(-\eta n/(2\log n))$.

Here $k_t$ counts classes of size $t$, and $\mu_t$ is the mean number of independent $t$-sets.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1 and §6, (6.2), Lemmas 6.3–6.5)][heckelPanagiotou2024]. The paper analyzes three
ranges of ordinary-coloring pairs under the fixed-edge law. The extra middle split, the
independent-edge argument for homogeneous blocks, and the four explicit bounds are derived here. -/
public theorem four_range_profile_moments : ∃ β η δ : ℝ, 0 < β ∧ 0 < η ∧ 0 < δ ∧ δ < 1 ∧
    ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    let t := phaseCap n - 1
    ∃ (k : ℕ) (m : Multiset ℕ), 0 < k ∧ k ≤ n ∧ m.card = k ∧ m.sum = n ∧
      (∀ u ∈ m, 2 ≤ u ∧ b ≤ u ∧ u ≤ t) ∧
      β * n / (log n) ^ 3 ≤ (threshold n (phaseCap n) : ℝ) - k ∧
      exp (η * n / log n) / 2 ≤ goodProfileMean n b a m ∧
      let Z := goodProfileMean n b a m
      let J := m.powerset.toFinset.filter (fun l => n ≤ (l.sum : ℝ) * (log n) ^ 3 ∧ 10000*l.sum ≤ n)
      let L := m.powerset.toFinset.filter (fun l => n ≤ 10000 * l.sum ∧ δ*n ≤ ((m-l).sum : ℝ))
      goodPairMoment n b a m (fun P Q => (((P ∩ Q).biUnion id).card : ℝ) * (log n)^3 ≤ n) / Z^2 ≤
        exp ((m.count t : ℝ)^2 / setMean n t + 1030 * (log n)^2) ∧
      goodPairMoment n b a m (fun P Q => (P ∩ Q).val.map Finset.card ∈ J) / Z^2 ≤
        exp (-(n / (2000 * (log n)^3))) ∧
      goodPairMoment n b a m (fun P Q => (P ∩ Q).val.map Finset.card ∈ L) / Z^2 ≤
        exp (-(δ*n/40000000)) ∧
      goodPairMoment n b a m (fun P Q => outsideCommon P Q ≤ ⌊δ*n⌋₊) / Z^2 ≤
        exp (-(η*n/log n/2)) := by
  obtain ⟨β,η,δ,hβ,hη,hδ,hD,h⟩ := two_range_profile_moments
  refine ⟨β,η,δ,hβ,hη,hδ,hD,?_⟩
  filter_upwards [h, small_middle_pair_moment, central_pair_moment hδ hD.le,
    central_partial_profile hδ] with n hw hs hc hp
  intro a b t
  obtain ⟨k,m,hk,hkn,hcard,hm,hsize,hgap,hZ,hscr,hnear,hhalf,j,hj,hcap,hr⟩ := hw
  refine ⟨k,m,hk,hkn,hcard,hm,hsize,hgap,hZ,hscr,?_,?_,hnear⟩
  · exact hs m hm (hcard ▸ hkn) (fun h => by have hh := (hsize 0 h).1; omega)
      (fun u h => (hsize u h).2) hhalf
  · apply hc m hm (hcard ▸ hkn) (fun h => by have hh := (hsize 0 h).1; omega)
      (fun u h => (hsize u h).2) hhalf
    intro l hl
    obtain ⟨hmem,hlo,hhi⟩ := mem_filter.mp hl
    have hle := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hmem)
    have hadd := add_tsub_cancel_of_le hle
    obtain ⟨u,y,hmy,hp1,hp2,herr,hlog⟩ := hr
    have hK : k ≤ threshold n (phaseCap n) := by
      exact_mod_cast (sub_nonneg.mp (le_trans (by positivity [hβ, log_natCast_nonneg n]) hgap))
    have hta : t ≤ a := by dsimp only [t,phaseCap,a]; split_ifs <;> omega
    exact hp j k u y l (m-l) hj hcap hk hK (hadd.trans hmy) (by rw [hadd,hcard]) (by rw [hadd,hm])
      (by rw [hadd]; exact fun v hv => ⟨(hsize v hv).1,(hsize v hv).2.1,(hsize v hv).2.2.trans hta⟩)
      hp1 hp2 herr (by rw [hadd]; exact hlog) hlo hhi

/-- **Unrestricted pair sum for the good count below the active crossing.** There is $\beta>0$
such that, for every sufficiently large $n$, one complete profile has $1\le k\le n$ classes
and $k\le K-\beta n/(\log n)^3$. Put $A=\lfloor\alpha_0(n)\rfloor$ and
$b=A-\lceil8\sqrt{\log n}\rceil$. Class sizes lie in $[b,t]$, where $t$ is one less than the
active cutoff and $K$ is the ordinary first-moment crossing for that cutoff. In $G(n,1/2)$,
let $Z$ count the unordered homogeneous partitions of this profile passing all three block
tests with cutoffs $b,A$. Its mean is positive, and
$\mathbb E Z^2/(\mathbb E Z)^2\le\exp(k_t^2/\mu_t+1030(\log n)^2+\log4)$, where $k_t$ is
the top-size multiplicity and $\mu_t$ the independent-set mean. All ordered pairs of these
**good** witnesses are included, even the diagonal; partitions failing a test are not counted.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Proposition 4.4; §6, (6.2))][heckelPanagiotou2024] for the ordinary-coloring second
moment under a fixed-edge law. The bound for good homogeneous families in $G(n,1/2)$,
including its constants, follows here by summing the four vertex-volume ranges. -/
public theorem full_profile_second_moment : ∃ β : ℝ, 0 < β ∧ ∀ᶠ n : ℕ in atTop,
    let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    let t := phaseCap n - 1
    ∃ (k : ℕ) (m : Multiset ℕ), 0 < k ∧ k ≤ n ∧ m.card = k ∧ m.sum = n ∧
      (∀ u ∈ m, b ≤ u ∧ u ≤ t) ∧ β * n / (log n)^3 ≤ (threshold n (phaseCap n) : ℝ) - k ∧
      0 < goodProfileMean n b a m ∧ goodProfileSecond n b a m / (goodProfileMean n b a m)^2 ≤
        exp ((m.count t : ℝ)^2 / setMean n t + 1030 * (log n)^2 + log 4) := by
  obtain ⟨β,η,δ,hβ,hη,hδ,_,h⟩ := four_range_profile_moments
  refine ⟨β,hβ,?_⟩
  filter_upwards [h, phase_top_set_mean, eventually_ge_atTop 2] with n h hμ hn
  intro a b t
  obtain ⟨k,m,hk,hkn,hc,hm,hs,hgap,hZ,h₀,h₁,h₂,h₃⟩ := h
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX := log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  have hM : 0 < setMean n t := (rpow_pos_of_pos hn' _).trans_le hμ
  let q := (m.count t : ℝ)^2 / setMean n t + 1030*(log n)^2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have h0 := one_le_exp hq
  have h₁' := h₁.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have h₂' := h₂.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have h₃' := h₃.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  let Z := goodProfileMean n b a m
  have hp : 0 < Z := (div_pos (exp_pos _) (by norm_num : (0 : ℝ) < 2)).trans_le hZ
  have hsum := div_le_div_of_nonneg_right (four_region_cover b a δ m hm) (sq_nonneg Z)
  simp only [add_div] at hsum
  refine ⟨k,m,hk,hkn,hc,hm,fun u hu => (hs u hu).2,hgap,hp,?_⟩
  change _ ≤ exp (q + log 4)
  rw [exp_add, exp_log (by norm_num : 0 < (4 : ℝ))]
  apply hsum.trans
  linarith only [h₀,h₁',h₂',h₃',h0]

end SimpleGraph.BoundedColoring
