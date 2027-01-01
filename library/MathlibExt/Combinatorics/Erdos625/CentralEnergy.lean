/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.RoundedSelection
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Filter Real Topology DiscreteGaussian

private noncomputable abbrev X (n : ℕ) := log n
private noncomputable abbrev A (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev c := log 2 / 2
private noncomputable abbrev d := 2 / log 2
private noncomputable abbrev H := negMulLog
private theorem hc : 0 < c := half_pos (log_pos (by norm_num))
private theorem cd : c * d = 1 := by dsimp [c,d]; field_simp
private theorem hd : 0 < d := div_pos (by norm_num) (log_pos (by norm_num))

private theorem logfac_tangent (m : ℕ) {q : ℝ} (hq : 0 < q) :
    (m : ℝ) * log q - q ≤ log m.factorial := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simpa only [Nat.cast_zero, zero_mul, zero_sub, Nat.factorial_zero, Nat.cast_one, log_one,
      neg_nonpos] using hq.le
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hh := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at hh
  have h := mul_le_mul_of_nonneg_right hh hp.le
  simp only [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h
  linarith only [h, (factorial_log_remainder m).1]

private theorem one_atom {n a u : ℕ} {ε ρ : ℝ} (hu : 0 < u) (ha : 0 < a) (hn : 1 < n)
    (hε : 0 ≤ ε) (hlo : d * X n - u ≤ ε * u) (hhi : (u : ℝ) ≤ d * X n)
    (hlog : 2 * log a ≤ ε * u) (hmean : meanCenter n ≤ ρ + ε) :
    u * X n - log u.factorial - u.choose 2 * log 2 - log (n / (a : ℝ)^2) ≤
      u + c*ρ*(ρ-u) + 3*ε*u := by
  have hX := log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  have hU : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hY := mul_pos hd hX
  have hh := log_le_sub_one_of_pos (div_pos hY hU)
  rw [log_div hY.ne' hU.ne'] at hh
  have h := mul_le_mul_of_nonneg_right hh hU.le
  simp only [sub_mul, div_mul_cancel₀ _ hU.ne', one_mul] at h
  have hcα : c * (alphaReal n - 1) = X n - log (d*X n) + 1 := by
    dsimp only [alphaReal]; change c * (d * _ + 1 - 1) = _
    rw [add_sub_cancel_right, ← mul_assoc, cd, one_mul]
  have hcu := mul_le_mul_of_nonneg_left hhi hc.le
  rw [← mul_assoc, cd, one_mul] at hcu
  change alphaReal n - (1+d) ≤ ρ+ε at hmean
  rw [log_div (by positivity) (by positivity), log_pow, Nat.cast_choose_two ℝ]
  have hc' : c ≤ 1 := by dsimp [c]; linarith [log_two_lt_d9]
  have hlin := mul_le_mul_of_nonneg_right hmean (mul_nonneg hc.le hU.le)
  have hsq := mul_nonneg hc.le (sq_nonneg (ρ-u))
  have hrem := mul_le_mul_of_nonneg_right hc' (mul_nonneg hε hU.le)
  have hcd := congrArg (fun t => t * (u : ℝ)) cd
  dsimp only [c, X] at hcα hlin hsq hrem hcd hcu ⊢
  nlinarith only [congrArg (fun t => t * (u : ℝ)) hcα, hlin, hsq, h, hlo, hcu,
    hlog, hrem, hcd, (factorial_log_remainder u).1]

/-- **Multiplicity factorials of an ordinary profile.** At every real price $q>0$ and for
all finite sets of size bins $I$ with nonnegative integer counts $m_i$,
$\sum_{i\in I}\log(m_i!)\ge(\sum_{i\in I}m_i)\log q-|I|q$, including empty bins.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
The inequality or limit above is derived here as an auxiliary estimate. -/
public theorem profile_factorials_price (I : Finset ℕ) (m : ℕ → ℕ) {q : ℝ} (hq : 0 < q) :
    (∑ i ∈ I, (m i : ℝ)) * log q - I.card * q ≤ ∑ i ∈ I, log (m i).factorial := by
  have h := sum_le_sum (s := I) fun i _ => logfac_tangent (m i) hq
  simpa only [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul] using h

private theorem mark_bound (l r : Multiset ℕ) : 0 < profileMarkings l r ∧
    log (profileMarkings l r : ℝ) ≤ (l+r).card * log 2 := by
  have hpos : 0 < profileMarkings l r := prod_pos fun _ _ => Nat.choose_pos (by
    rw [Multiset.count_add]; omega)
  have hb : profileMarkings l r ≤ 2^(l+r).card := calc
    _ ≤ ∏ u ∈ (l+r).toFinset, 2 ^ (l+r).count u := prod_le_prod fun _ _ => Nat.choose_le_two_pow ..
    _ = _ := by rw [prod_pow_eq_pow_sum, Multiset.sum_count_eq_card (by simp)]
  have h := log_le_log (Nat.cast_pos.mpr hpos : (0 : ℝ) < profileMarkings l r)
    ((Nat.cast_le (α := ℝ)).mpr hb)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at h; exact ⟨hpos,h⟩

private theorem finite_energy {n a j : ℕ} (v : ℕ → ℕ) {ε ρ : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hs : 0 < (sizesFromDeficits a j v).sum) (hcost : ∀ i ∈ Ico j a, v i ≠ 0 →
      let u := a - i
      u * X n - log u.factorial - u.choose 2 * log 2 - log (n / (a : ℝ) ^ 2) ≤
        u + c * ρ * (ρ - u) + 3 * ε * u) :
    let r := sizesFromDeficits a j v
    let s := r.sum
    0 < profileMean s r ∧ log (profileMean s r) ≤
      -(n * H (s / (n : ℝ))) + c * ρ * (ρ * r.card - s) + 3 * ε * s + 1 + log s + n / (a : ℝ) := by
  intro r s
  let I := Ico j a
  let U (i : ℕ) := a-i
  let q := (n : ℝ) / (a : ℝ)^2
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hq : 0 < q := by dsimp [q]; positivity
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hsum : (∑ i ∈ I, U i * v i) = s := by simp [I,U,s,r,sizesFromDeficits,Multiset.sum_sum,
    mul_comm]
  obtain ⟨hp, hlog⟩ := log_profile_of_counts hsum
  refine ⟨hp, ?_⟩
  have hcard : (∑ i ∈ I, (v i : ℝ)) = r.card := by
    simp only [r, sizesFromDeficits, Multiset.card_sum, Multiset.card_replicate, Nat.cast_sum, I]
  have hsum' : (∑ i ∈ I, (v i : ℝ) * U i) = s := by
    simpa only [Nat.cast_sum, Nat.cast_mul, mul_comm] using congrArg (Nat.cast (R := ℝ)) hsum
  have hatom (i : ℕ) (hi : i ∈ I) :
      (v i : ℝ) * U i * X n - v i * log (U i).factorial -
        v i * ((U i).choose 2 * log 2) - v i * log q ≤
      (v i : ℝ)*U i + (c*ρ*ρ)*(v i : ℝ) - (c*ρ)*((v i : ℝ)*U i) + 3*ε*((v i : ℝ)*U i) := by
    by_cases hz : v i = 0
    · simp [hz]
    · have h := mul_le_mul_of_nonneg_left (hcost i hi hz) (Nat.cast_nonneg (α := ℝ) (v i))
      dsimp only [U,q]; nlinarith only [h]
  have htot := sum_le_sum hatom
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hcard, hsum'] at htot
  have hprice := profile_factorials_price I v hq
  rw [hcard] at hprice
  have hI : (I.card : ℝ) ≤ a := by dsimp [I]; rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le ..
  have hcharge : (I.card : ℝ)*q ≤ n/(a : ℝ) := (mul_le_mul_of_nonneg_right hI hq.le).trans_eq
    (by dsimp [q]; field_simp)
  have he : (n : ℝ)*H (s/(n : ℝ)) = -(s * (log s - log n)) := by
    dsimp only [H,negMulLog]; rw [log_div hs'.ne' hn'.ne']; field_simp
  change log (profileMean s r) = log s.factorial - (∑ i ∈ I, (v i : ℝ)*log (U i).factorial) -
    (∑ i ∈ I, log (v i).factorial) - (∑ i ∈ I, (v i : ℝ)*((U i).choose 2 * log 2)) at hlog
  rw [he]; dsimp only [X] at htot
  linarith only [htot, hlog, hprice, hcharge, (factorial_log_remainder s).2]

/-- **Marked residual log mean at the active crossing.** For any $e>0$, eventually in $n$,
suppose a complete profile of $k\ge1$ classes has sizes in the retained window, with $k$
no larger than the phase crossing. Write it as $l+r$, with $s=\sum r>0$, $z=s/n$,
$\rho=n/k$, and $B=\prod_u\binom{l_u+r_u}{l_u}$. The residual ordinary mean
$M(s,r)$ is strictly positive and satisfies
$\log(B M(s,r))\le nz\log z+(\log2/2)\rho(\rho |r|-s)+6en$, uniformly over such splits.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
The finite factorial and marking estimates used here are derived for the stated cutoffs. -/
public theorem marked_residual_entropy_upper {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    let a := ⌊alphaReal n⌋₊
    ∀ (j k : ℕ) (y : ℕ → ℕ) (l r : Multiset ℕ), 0 < k → k ≤ threshold n (phaseCap n) →
    l + r = sizesFromDeficits a j y → (l + r).card = k → (l + r).sum = n → 0 < r.sum →
    (∀ u ∈ l + r, a - retainedWidth n ≤ u ∧ u ≤ a) →
    let ρ := n / (k : ℝ)
    let z := r.sum / (n : ℝ)
    0 < profileMean r.sum r ∧ log ((profileMarkings l r : ℝ) * profileMean r.sum r) ≤
      -(n * negMulLog z) + log 2 / 2 * ρ * (ρ * r.card - r.sum) + 6 * e * n := by
  filter_upwards [retained_window_relative_errors he, below_crossing_mean_deficit he,
    eventually_ge_atTop 2] with n hg hloc hn
  intro a j k y l r hk hK hfull hcard hsum hs hu ρ z
  let m := l+r
  let b := a - retainedWidth n
  have hgeo := hg.2.2.2
  have hR : r ≤ sizesFromDeficits a j y := hfull ▸ Multiset.le_add_left ..
  obtain ⟨v, _, hvr⟩ := sizesFromDeficits_subprofile hR
  have hcost (i : ℕ) (hi : i ∈ Ico j a) (hv : v i ≠ 0) := by
    have hm : a-i ∈ r := by
      rw [← hvr]; exact Multiset.mem_sum.mpr ⟨i,hi,Multiset.mem_replicate.mpr ⟨hv,rfl⟩⟩
    obtain ⟨hl,hh⟩ := hu _ (Multiset.mem_add.mpr (Or.inr hm))
    obtain ⟨hp,hlo,hhi,hlog,_⟩ := hgeo _ hl hh
    exact one_atom hp hg.1 hn he.le hlo hhi hlog (hloc k hk hK).1
  have hbound := finite_energy (a := a) v (by omega : 0 < n) hg.1 (hvr ▸ hs) hcost
  dsimp only at hbound
  rw [hvr] at hbound
  have hsn : r.sum ≤ n := by rw [Multiset.sum_add] at hsum; omega
  have heN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : 1 + log r.sum ≤ e*n := (add_le_add le_rfl (log_le_log
    (Nat.cast_pos.mpr hs) (Nat.cast_le.mpr hsn))).trans hg.2.1
  have hbins : (n : ℝ)/a ≤ e*n := (div_le_iff₀ (Nat.cast_pos.mpr hg.1)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hg.2.2.1 heN.le])
  have hsmall := Multiset.card_nsmul_le_sum (s := m) (a := b) (fun u h => (hu u h).1)
  change m.card*b ≤ m.sum at hsmall
  have hh : (k : ℝ)*b ≤ n := by rw [← hcard, ← hsum]; exact_mod_cast hsmall
  have hb := (hgeo b le_rfl (Nat.sub_le ..)).2.2.2.2
  have hkS : (k : ℝ) ≤ e*n := by
    nlinarith only [mul_le_mul_of_nonneg_left hh he.le,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨hmpos,hmark⟩ := mark_bound l r
  rw [hcard] at hmark
  refine ⟨hbound.1, ?_⟩
  rw [log_mul (Nat.cast_pos.mpr hmpos).ne' hbound.1.ne']
  have hsl := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hsn) he.le
  have hmk := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) k)
  change _ ≤ -(n * H z) + c*ρ*(ρ*r.card-r.sum) + 6*e*n
  linarith only [hbound.2, hfac, hbins, hsl, hmark, hkS, hmk]

/-- **Exponential ordinary-profile surplus throughout the central interval.** Fix $\delta>0$.
For all sufficiently large $n$, let $m$ be a complete rounded profile of $k\ge1$ classes in
the retained window, with $k$ at most the active crossing and ordinary log mean
at least $-2n/\log n$.
Write $a=\lfloor\alpha_0(n)\rfloor$; the top size $a-j$ is one below the active cutoff,
$j\le2$. The rounding must be within $2(a+1)$ in total count error of the normalized corrected
Gibbs law of mean $a-n/k$. For every split $m=l+r$ with common volume at least $n/10000$
and residual volume at least $\delta n$, the ordinary partial mean satisfies
$M(n,l)\ge B(l,r)^2\exp(\delta n/20000000)$. All splits refer to the same integer profile.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
The finite factorial and marking estimates used here are derived for the stated cutoffs. -/
public theorem central_partial_profile {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    let a := ⌊alphaReal n⌋₊
    ∀ (j k : ℕ) (u : ℝ) (y : ℕ → ℕ) (l r : Multiset ℕ), j ≤ 2 → a - j = phaseCap n - 1 →
    0 < k → k ≤ threshold n (phaseCap n) → l + r = sizesFromDeficits a j y →
    (l + r).card = k → (l + r).sum = n → (∀ v ∈ l + r, 2 ≤ v ∧ a - retainedWidth n ≤ v ∧ v ≤ a) →
    (∑ i ∈ Ico j a, finiteProbability a j u i) = 1 →
    (∑ i ∈ Ico j a, (i : ℝ) * finiteProbability a j u i) = a - n / (k : ℝ) →
    (∑ i ∈ Ico j a, |(y i : ℝ) - k * finiteProbability a j u i|) ≤ 2 * (a + 1 : ℝ) →
    -(2 * n / log n) ≤ log (profileMean n (l + r)) → n ≤ 10000 * l.sum → δ * n ≤ r.sum →
    exp (δ * n / 20000000) * (profileMarkings l r : ℝ) ^ 2 ≤ profileMean n l := by
  let e := δ/200000000
  have he : 0 < e := by dsimp [e]; positivity
  have hx := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [marked_residual_entropy_upper he, rounded_profile_bias he,
    hx.eventually_ge_atTop (2/e), eventually_ge_atTop 2] with n hE hS hX hn
  intro a j k u y l r hj ht hk hK hm hc' hsum hsize hp hmean hdist hlow hleft hright
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs : 0 < r.sum := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hδ hn') hright)
  let z := r.sum / (n : ℝ)
  let ρ := n / (k : ℝ)
  let B := (profileMarkings l r : ℝ)
  have hB : 0 < B := Nat.cast_pos.mpr (mark_bound l r).1
  have hR : r ≤ sizesFromDeficits a j y := hm ▸ Multiset.le_add_left ..
  have hh := hS j k u y hj ht hk hK (hm ▸ hsum) (hm ▸ hc') hp hmean hdist r hR
  have hh' := mul_le_mul_of_nonneg_right hh hn'.le
  have hrat : (c * ((ρ*r.card-r.sum)/k)) * n = c*ρ*(ρ*r.card-r.sum) := by dsimp [ρ]; ring
  change c * ((ρ*r.card-r.sum)/k) * n ≤ (999/1000 * H z + e)*n at hh'
  rw [hrat] at hh'
  obtain ⟨hres,henergy⟩ := hE j k y l r hk hK hm hc' hsum hs (fun v hv => (hsize v hv).2)
  have htotal : (l.sum : ℝ) + r.sum = n := by exact_mod_cast (Multiset.sum_add ..).symm.trans hsum
  have hδz : δ ≤ z := (le_div_iff₀ hn').mpr hright
  have hz : 0 < z := hδ.trans_le hδz
  have hz' : z ≤ 1 - 1/10000 := (div_le_iff₀ hn').mpr (by
    linarith only [htotal, show (n : ℝ) ≤ 10000 * l.sum by exact_mod_cast hleft])
  have hH : δ/10000 ≤ H z := by
    have hlg := log_le_sub_one_of_pos hz
    have h₁ := mul_le_mul_of_nonneg_left hlg hz.le
    have h₂ := mul_le_mul_of_nonneg_left (by linarith only [hz'] : (1/10000 : ℝ) ≤ 1-z) hz.le
    dsimp [H,negMulLog]; nlinarith only [h₁,h₂,hδz]
  have hln := log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  change 2/e ≤ log (n : ℝ) at hX
  have hcut : 2*(n : ℝ)/log n ≤ e*n := (div_le_iff₀ hln).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hX) hn'.le])
  have h0 : 0 ∉ l+r := fun h => (by have hh := (hsize 0 h).1; omega)
  have hl : 0 ∉ l := fun h => h0 (Multiset.mem_add.mpr (Or.inl h))
  have hr : 0 ∉ r := fun h => h0 (Multiset.mem_add.mpr (Or.inr h))
  have hsn : l.sum + r.sum = n := (Multiset.sum_add ..).symm.trans hsum
  have hmark := profileMean_marking n l r hl hr hsn.le
  rw [show n-l.sum = r.sum by omega] at hmark
  change profileMean n l * profileMean r.sum r = B * profileMean n (l+r) at hmark
  have hfull := mean_profile_count (univ : Finset (Fin n)) (l+r) h0 (by simpa using hsum.le)
  have hP : 0 < profileMean n (l+r) := by
    change 0 < profileMeanOn _ _; rw [hfull]
    have hprod : 0 < ((l+r).map Nat.factorial).prod := Multiset.prod_pos fun x hx => by
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx; exact Nat.factorial_pos _
    have hsym : 0 < ∏ v ∈ (l+r).toFinset, ((l+r).count v).factorial :=
      prod_pos fun _ _ => Nat.factorial_pos _
    positivity
  have hdec : exp (δ*n/20000000) * (B * profileMean r.sum r) ≤ profileMean n (l+r) := by
    rw [← log_le_log_iff (mul_pos (exp_pos _) (mul_pos hB hres)) hP,
      log_mul (exp_pos _).ne' (mul_pos hB hres).ne', log_exp]
    change log (B * profileMean r.sum r) ≤ -(n*H z) + c*ρ*(ρ*r.card-r.sum) + 6*e*n at henergy
    have herm := mul_le_mul_of_nonneg_right hH hn'.le
    dsimp only [e] at henergy hh' hcut
    nlinarith only [henergy,hh',hcut,hlow,herm,mul_nonneg hδ.le hn'.le]
  apply le_of_mul_le_mul_right _ hres
  rw [hmark]; convert mul_le_mul_of_nonneg_left hdec hB.le using 1; ring

end SimpleGraph.BoundedColoring
