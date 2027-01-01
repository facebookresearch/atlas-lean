/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ResidualDecay
public import MathlibExt.Combinatorics.Erdos625.GoodMoment
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Filter Real Topology

/-- **Markings of a subprofile.** For size multisets $l,r$, there are
$B(l,r)=\prod_{u:l_u+r_u>0}\binom{l_u+r_u}{l_u}$ ways to mark $l_u$ classes of each size $u$
in an unordered family of profile $l + r$. The empty product is one.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The formula above defines the version used here. -/
@[expose] public def profileMarkings (l r : Multiset ℕ) : ℕ :=
  ∏ u ∈ (l + r).toFinset, ((l + r).count u).choose (l.count u)

private theorem mark_pos (l r : Multiset ℕ) : 0 < profileMarkings l r :=
  prod_pos fun _ _ => Nat.choose_pos (by rw [Multiset.count_add]; omega)

private theorem feasible_pos {n : ℕ} {m : Multiset ℕ} (h0 : 0 ∉ m) (h : m.sum ≤ n) :
    0 < profileMean n m := by
  let V := (univ : Finset (Fin n))
  have hs : V.card = n := by simp [V]
  have hm := mean_profile_count V m h0 (by rw [hs]; exact h)
  change 0 < profileMeanOn V m
  rw [hm]
  have hi : 0 < (m.map Nat.factorial).prod := Multiset.prod_pos fun x hx => by
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx; exact Nat.factorial_pos _
  have hj : 0 < ∏ u ∈ m.toFinset, (m.count u).factorial := prod_pos fun _ _ => Nat.factorial_pos _
  positivity

private theorem coeff_eq {n : ℕ} {l r : Multiset ℕ} (hf : (l + r).sum = n) (h0 : 0 ∉ l + r) :
    let B := (profileMarkings l r : ℝ)
    let U := (2 : ℝ) ^ (l + r).card * profileMean n (l + r)
    B ^ 2 / (2 ^ l.card * profileMean n l) = (2 ^ r.card * (B * profileMean r.sum r)) / U := by
  intro B U
  have hl : 0 ∉ l := fun h => h0 (Multiset.mem_add.mpr (Or.inl h))
  have hr : 0 ∉ r := fun h => h0 (Multiset.mem_add.mpr (Or.inr h))
  have hsum : l.sum + r.sum = n := (Multiset.sum_add ..).symm.trans hf
  have h := profileMean_marking n l r hl hr hsum.le
  change profileMean n l * profileMean (n-l.sum) r = B * profileMean n (l + r) at h
  rw [show n-l.sum = r.sum by omega] at h
  have hp := feasible_pos hl (show l.sum ≤ n by omega)
  have hfull := feasible_pos h0 hf.le
  dsimp only [U]
  rw [Multiset.card_add, pow_add, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -((2 : ℝ)^l.card * 2^r.card * B) * h

private theorem zero_residual (l : Multiset ℕ) :
    profileMarkings l 0 = 1 ∧ profileMean 0 0 = 1 := by
  constructor
  · simp [profileMarkings]
  · have h := mean_profile_count (univ : Finset (Fin 0)) (0 : Multiset ℕ) (by simp) (by simp)
    simpa only [profileMean, card_univ, Fintype.card_fin, Nat.factorial_zero, Multiset.map_zero,
      Multiset.prod_zero, Multiset.toFinset_zero, prod_empty, Nat.one_mul, Multiset.sum_zero,
      Nat.sub_zero, Nat.cast_one, mul_one, pow_zero, div_one] using h

/-- **Suppression of the common-class coefficient.** Given a deficit budget $C>0$ and $D>0$,
there is $0<\delta<1$ such that for every large $n$ and every split $l+r$ of a complete
profile of budget $C$ with $s=\sum r\le\delta n$, one has both $B M(s,r)\le e^{-Ds}$ and
$B^2/(2^{|l|} M(n,l))\le e^{-Ds}/(2^{|l+r|} M(n,l+r))$, with $B$ the marking multiplicity
and $M$ the unordered ordinary coloring mean. The second inequality includes the case $s=0$.
It bounds the coefficient of the residual overlap average, not that average itself.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
Here marked subprofiles are compared using the independent-edge model. -/
public theorem common_profile_factors {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ l r : Multiset ℕ,
    hasDeficitBudget n (l + r) C → (r.sum : ℝ) ≤ δ * n →
    let B := (profileMarkings l r : ℝ)
    B * profileMean r.sum r ≤ exp (-D * r.sum) ∧
      B ^ 2 / (2 ^ l.card * profileMean n l) ≤ exp (-D * r.sum) /
        (2 ^ (l + r).card * profileMean n (l + r)) := by
  obtain ⟨δ, hδ, hδ', hdec⟩ := marked_residual_exp_decay hC (show 0 < D + 1 by linarith)
  refine ⟨δ, hδ, hδ', ?_⟩
  filter_upwards [hdec] with n h
  intro l r hf hsmall B
  have h0 : 0 ∉ l + r := fun hz => (hf.2.1 0 hz).1.false
  have hfull := feasible_pos h0 hf.1.le
  have hres (v : ℕ) (hv : v ∈ r) := hf.2.1 v (Multiset.mem_add.mpr (Or.inr hv))
  have hsize : r.card ≤ r.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := r) (a := 1) (fun v hv => (hres v hv).1)
  have hstrong : B * profileMean r.sum r ≤ exp (-(D + 1) * r.sum) := by
    obtain hz | hs := Nat.eq_zero_or_pos r.sum
    · have he : r = 0 := Multiset.card_eq_zero.mp (by omega)
      subst r; dsimp only [B]; rw [(zero_residual l).1, Nat.cast_one, hz, (zero_residual l).2]
      simp
    · exact h l r hf hs hsmall
  refine ⟨hstrong.trans (exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α := ℝ) r.sum])), ?_⟩
  rw [coeff_eq hf.1 h0]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left hstrong (by positivity : 0 ≤ (2 : ℝ) ^ r.card)).trans
  rw [← exp_log (by positivity : (0 : ℝ) < 2 ^ r.card), log_pow, ← exp_add, exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))])
    (Nat.cast_nonneg (α := ℝ) r.card), (Nat.cast_le (α := ℝ)).mpr hsize]

private theorem middle_partial {n : ℕ} {l r : Multiset ℕ} (h0 : 0 ∉ l + r)
    (hfit : (l + r).sum = n) (hlower : -(2 * (n : ℝ) / log n) ≤ log (profileMean n (l + r)))
    (hrange : 2 * (n : ℝ) / log n ≤ r.sum)
    (hdec : (profileMarkings l r : ℝ) * profileMean r.sum r ≤ exp (-2 * r.sum)) :
    exp (r.sum : ℝ) ≤ profileMean n l / (profileMarkings l r : ℝ) ^ 2 := by
  let s := (r.sum : ℝ)
  let B := (profileMarkings l r : ℝ)
  have hb : 0 < B := Nat.cast_pos.mpr (mark_pos l r)
  have hF := feasible_pos h0 hfit.le
  have hr : 0 ∉ r := fun h => h0 (Multiset.mem_add.mpr (Or.inr h))
  have hl : 0 ∉ l := fun h => h0 (Multiset.mem_add.mpr (Or.inl h))
  have hR := feasible_pos hr le_rfl
  have hsum : l.sum + r.sum = n := (Multiset.sum_add ..).symm.trans hfit
  have hm := profileMean_marking n l r hl hr hsum.le
  rw [show n - l.sum = r.sum by omega] at hm
  change profileMean n l * profileMean r.sum r = B * profileMean n (l + r) at hm
  have hlow : exp (-s) ≤ profileMean n (l + r) := by
    rw [← log_le_log_iff (exp_pos _) hF, log_exp]; linarith only [hlower, hrange]
  apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
  apply le_of_mul_le_mul_right _ hR
  rw [hm]
  calc
    _ = B * (exp s * (B * profileMean r.sum r)) := by ring
    _ ≤ B * (exp s * exp (-2 * s)) := by gcongr
    _ = B * exp (-s) := by rw [← exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hb.le

/-- **Rounded class-profile data.** A multiset $m$ has counts $y_i$ at sizes $a-i$ for
$j\le i<a$. For some tilt $u$ the corrected Gibbs probabilities $p_i$ on those bins sum to
one, have mean $a-n/k$, and obey $\sum_i|y_i-kp_i|\le2(a+1)$. In addition its ordinary
log mean is at least $-2n/\log n$. Real division by zero and the real logarithm at zero are
both defined to be zero; applications use $k>0$ and $n>1$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The formula above defines the version used here. -/
@[expose] public def hasRoundedLaw (n a j k : ℕ) (m : Multiset ℕ) : Prop :=
  ∃ (u : ℝ) (y : ℕ → ℕ), m = sizesFromDeficits a j y ∧
    (∑ i ∈ Ico j a, DiscreteGaussian.finiteProbability a j u i) = 1 ∧
    (∑ i ∈ Ico j a, (i : ℝ) * DiscreteGaussian.finiteProbability a j u i) = a - n / (k : ℝ) ∧
    (∑ i ∈ Ico j a, |(y i : ℝ) - k * DiscreteGaussian.finiteProbability a j u i|) ≤
      2 * (a + 1 : ℝ) ∧ -(2 * n / log n) ≤ log (profileMean n m)

/-- **Near-complete overlap coefficients at the two actual crossings.** For each $j=0,1$ there
are constants $\beta,\eta,C>0$. For any $D>0$ there is $0<\delta<1$ such that for every large
$n$ one can choose a complete rounded profile $m$ of budget $C$ and $k$ classes with
$k\le K_j-\beta n/(\log n)^3$. Write $a=\lfloor\alpha_0(n)\rfloor$ and
$b=a-\lceil8\sqrt{\log n}\rceil$. Its classes have sizes between $b$ and $a-j-1$ and at least
two; its good cocoloring mean is at least $\exp(\eta n/\log n)/2$. For every split $m=l+r$ of
this same profile with $s=\sum r\le\delta n$, the marking multiplicity $B$ satisfies
$B M(s,r)\le e^{-Ds}$ and $B^2/(2^{|l|}M(n,l))\le e^{-Ds-\eta n/\log n}$. Moreover,
$M(n,l)/B^2\ge e^s$ whenever $s\ge2n/\log n$. Here $M$ is the ordinary unordered profile
mean. The witness retains its normalized Gibbs law and rounded counts, and its good mean is
at least half its unrestricted oriented mean $2^k M(n,m)$. This oriented mean is itself at least
$\exp(\eta n/\log n)$. Residual validity events use the same graph.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
Here marked subprofiles are compared using the independent-edge model. -/
public theorem near_complete_profile {j : ℕ} (hj : j ≤ 1) : ∃ β η C : ℝ, 0 < β ∧ 0 < η ∧
    0 < C ∧ ∀ D : ℝ, 0 < D → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ n : ℕ in atTop,
    let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    ∃ (k : ℕ) (m : Multiset ℕ), 0 < k ∧ k ≤ n ∧ m.card = k ∧ hasDeficitBudget n m C ∧
      (∀ v ∈ m, 2 ≤ v ∧ b ≤ v ∧ v ≤ a - (j + 1)) ∧
      β * n / (log n) ^ 3 ≤ (threshold n (a - j) : ℝ) - k ∧
      exp (η * n / log n) / 2 ≤ goodProfileMean n b a m ∧
      exp (η * n / log n) ≤ (2 : ℝ) ^ m.card * profileMean n m ∧
      ((2 : ℝ) ^ m.card * profileMean n m) / 2 ≤ goodProfileMean n b a m ∧
      hasRoundedLaw n a (j + 1) k m ∧
      ∀ l r : Multiset ℕ, l + r = m → (r.sum : ℝ) ≤ δ * n →
        let B := (profileMarkings l r : ℝ)
        B * profileMean r.sum r ≤ exp (-D * r.sum) ∧
        B ^ 2 / (2 ^ l.card * profileMean n l) ≤ exp (-D * r.sum - η * n / log n) ∧
        (2 * (n : ℝ) / log n ≤ r.sum → exp (r.sum : ℝ) ≤ profileMean n l / B ^ 2) := by
  obtain ⟨β, η, R, A, hβ, hη, _, hA, hp⟩ := high_mass_rounded_profile hj
  obtain ⟨C, hC, hbudget⟩ := rounded_deficit_budget (j + 1) R hA
  refine ⟨β, η, C, hβ, hη, hC, fun D hD => ?_⟩
  let D' := max D 2
  obtain ⟨δ, hδ, hδ', hc⟩ := common_profile_factors hC (lt_of_lt_of_le hD (le_max_left D 2))
  refine ⟨δ, hδ, hδ', ?_⟩
  filter_upwards [hp, hc, hbudget, good_first_moment (j + 1) R hA (by norm_num : (0 : ℝ) < 1 / 2),
    retainedWidth_le_alpha] with n hp hc hbudget hgood hw
  intro a b
  obtain ⟨k, hk, hkn, hshift, u, _, y, hsup, hnon, hy, hn, hdist, htail, hstat, hmass, hlow⟩ := hp
  let m := sizesFromDeficits a (j + 1) y
  let U := coProfileMeanOn (univ : Finset (Fin n)) m
  let x := η * n / log n
  have hB : hasDeficitBudget n m C := hbudget k y _ hy hn hsup htail hdist
  have hcard : m.card = k := by
    simpa only [m, sizesFromDeficits, Multiset.card_sum, Multiset.card_replicate] using hy
  have h0 : 0 ∉ m := fun hz => (hB.2.1 0 hz).1.false
  have hF := feasible_pos h0 hB.1.le
  obtain ⟨ho, hg, _⟩ := hgood k y _ hkn hy hn hnon hsup htail hdist
  change U = 2 ^ k * profileMean n m at ho
  have hUp : 0 < U := ho ▸ mul_pos (by positivity) hF
  have hgain : exp x ≤ U := (log_le_log_iff (exp_pos x) hUp).mp (by rw [log_exp]; exact hmass)
  have hhalf : ((2 : ℝ) ^ m.card * profileMean n m) / 2 ≤ goodProfileMean n b a m := by
    rw [hcard, ← ho]
    change (1 - 1 / 2 : ℝ) * U ≤ goodProfileMean n b a m at hg
    linarith only [hg]
  have hon : exp x ≤ (2 : ℝ) ^ m.card * profileMean n m := by rw [hcard, ← ho]; exact hgain
  have hround : hasRoundedLaw n a (j+1) k m := by
    refine ⟨u,y,rfl,hstat.2.1,hstat.2.2,hdist.trans ?_,hlow⟩
    change 16 * retainedWidth n ≤ a at hw
    exact_mod_cast (show 2 * (retainedWidth n - (j+1) + 1) ≤ 2*(a+1) by omega)
  refine ⟨k, m, hk, hkn, hcard, hB, ?_, hshift, ?_, hon, hhalf, hround, ?_⟩
  · intro v hv
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hv
    have he := Multiset.eq_of_mem_replicate hi
    have hne : y i ≠ 0 := fun h0 => by simp [h0] at hi
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp (not_imp_comm.mp (hsup i) hne)
    dsimp only [b]
    exact he ▸ ⟨hnon i hne, by omega, by omega⟩
  · change (1 - 1 / 2 : ℝ) * U ≤ goodProfileMean n b a m at hg
    change exp x / 2 ≤ _; linarith only [hg, hgain]
  · intro l r he hsmall B
    obtain ⟨h1, h2⟩ := hc l r (he ▸ hB) hsmall
    have hrate {v : ℝ} (hv : v ≤ D') : exp (-D' * r.sum) ≤ exp (-v * r.sum) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) (Nat.cast_nonneg r.sum))
    have hred := hrate (le_max_left D 2)
    refine ⟨h1.trans hred, ?_, fun hrange => middle_partial (he ▸ h0) (he ▸ hB.1)
      (he ▸ hlow) hrange (h1.trans (hrate (le_max_right D 2)))⟩
    rw [he, hcard, ← ho] at h2
    exact h2.trans ((div_le_div₀ (exp_pos _).le hred (exp_pos _) hgain).trans_eq (exp_sub ..).symm)

end SimpleGraph.BoundedColoring
