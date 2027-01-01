/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ProfileMass
public import MathlibExt.Combinatorics.Erdos625.AlmostBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Real Finset DiscreteGaussian Filter Topology Set

private noncomputable abbrev aN (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev X (n : ℕ) := log n
private noncomputable abbrev d : ℝ := 2 / log 2
private theorem dp : 0 < d := div_pos (by norm_num) (log_pos (by norm_num))
private theorem Xtop : Tendsto X atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem edge_factor {n : ℕ} (hn : 1 < n) :
    (n : ℝ)^2 ≤ (2 : ℝ) ^ aN n * (d * X n)^2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx : 0 < X n := log_pos (by exact_mod_cast hn)
  have hy : 0 < d * X n := mul_pos dp hx
  have hf := Nat.lt_floor_add_one (alphaReal n)
  change d * (X n - log (d * X n) + 1) + 1 < (aN n : ℝ) + 1 at hf
  have hh := mul_lt_mul_of_pos_right hf h2
  have he : d * log 2 = 2 := div_mul_cancel₀ _ h2.ne'
  rw [← log_le_log_iff (sq_pos_of_pos hn') (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow]
  change 2 * X n ≤ (aN n : ℝ) * log 2 + 2 * log (d * X n)
  have hcancel : d * (X n - log (d * X n) + 1) * log 2 =
      2 * (X n - log (d * X n) + 1) := by rw [mul_right_comm, he]
  linarith only [show d * (X n - log (d * X n) + 1) * log 2 < (aN n : ℝ) * log 2 by
    simpa only [add_mul, one_mul, add_lt_add_iff_right] using hh, hcancel]

private theorem width_error : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k * aN n →
    (2 : ℝ) ^ retainedWidth n * (2 * ((aN n : ℝ) + 1)) ≤ k := by
  obtain ⟨_, _, hg⟩ := alpha_scale_control
  have hpoly := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left 144).eventuallyLE
  filter_upwards [hg, retainedWidth_le_alpha,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hpoly, eventually_ge_atTop 2]
    with n hg hw hp hn
  intro k hk
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hd : d ≤ 4 := (div_le_iff₀ h2).mpr (by linarith [log_two_gt_d9])
  have hx : 1 ≤ X n := hg.2.1
  have hxp : 0 < X n := by linarith
  have ha : (aN n : ℝ) ≤ 8 * X n := by
    nlinarith only [hg.2.2.2.2, mul_le_mul_of_nonneg_right hd hxp.le]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hw' : 16 * (retainedWidth n : ℝ) ≤ aN n := by exact_mod_cast hw
  have he : (2 : ℝ) ^ retainedWidth n ≤ sqrt n := by
    rw [← exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) (retainedWidth n)), log_pow,
      sqrt_eq_rpow, rpow_def_of_pos hn0, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
      (Nat.cast_nonneg (α := ℝ) (retainedWidth n)), hw', ha]
  change ‖144 * (log n) ^ (2 : ℝ)‖ ≤ ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ at hp
  rw [← sqrt_eq_rpow, show (log n) ^ (2 : ℝ) = (log n) ^ (2 : ℕ) from rpow_natCast ..,
    norm_eq_abs, abs_of_nonneg (by positivity), norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)] at hp
  apply le_of_mul_le_mul_right _ (show 0 < 8 * X n by positivity)
  have hka : (n : ℝ) ≤ k * (8 * X n) := (show (n : ℝ) ≤ k * (aN n : ℝ) by exact_mod_cast hk).trans
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k))
  refine le_trans ?_ hka
  calc
    _ ≤ sqrt n * (2 * (9 * X n)) * (8 * X n) := by gcongr; linarith
    _ = sqrt n * (144 * X n ^ 2) := by ring
    _ ≤ sqrt n * sqrt n := mul_le_mul_of_nonneg_left hp (sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hn0.le

/-- **Bounded exponential moment after rounding.** Fix an integer $j\ge0$, $R\in\mathbb R$ and
$D>0$. For all
large $n$, let $a=\lfloor\alpha_0(n)\rfloor$ and $w=\lceil8\sqrt{\log n}\rceil$. Suppose
$n\le ka$, all counts $y_i$ vanish outside $j\le i\le w$, the target coordinates on $j\le i<a$
obey $p_i\le D\exp(Ri-(\log2)i^2/2)$, and the sum of $|y_i-kp_i|$ there is at most $2(w-j+1)$.
Then $\sum_{j\le i<a} y_i 2^i\le Ck$ for a constant $C>0$ independent of $n,k,y,p$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The rounded exponential moment and witness bounds are obtained here. -/
public theorem rounded_exponential_moment (j : ℕ) (R : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k * ⌊alphaReal n⌋₊ →
      ∀ (y : ℕ → ℕ) (p : ℕ → ℝ), (∀ i, i ∉ Finset.Icc j (retainedWidth n) → y i = 0) →
      (∀ i ∈ Finset.Ico j ⌊alphaReal n⌋₊, p i ≤ D * exp (R * i - log 2 / 2 * (i : ℝ)^2)) →
      (∑ i ∈ Finset.Ico j ⌊alphaReal n⌋₊, |(y i : ℝ) - k * p i|) ≤
        2 * (retainedWidth n - j + 1 : ℕ) →
      (∑ i ∈ Finset.Ico j ⌊alphaReal n⌋₊, (y i : ℝ) * 2 ^ i) ≤ C * k := by
  let W (i : ℕ) := exp ((R + log 2) * i - log 2 / 2 * (i : ℝ)^2)
  have hsum : HasSum W (partition 0 (R + log 2)) := by
    simpa only [Nat.zero_add, W] using hasSum_partition 0 (R + log 2)
  have hpos := hsum.nonneg (fun _ => (exp_pos _).le)
  refine ⟨D * partition 0 (R + log 2) + 1, by positivity, ?_⟩
  filter_upwards [width_error, retainedWidth_le_alpha] with n hw hwa
  intro k hk y p hsup hp hdist
  let I := Finset.Ico j (aN n)
  have hpt (i : ℕ) (hi : i ∈ I) : (y i : ℝ) * 2 ^ i ≤ (k : ℝ) * D * W i +
      2 ^ retainedWidth n * |(y i : ℝ) - k * p i| := by
    by_cases hsmall : i ≤ retainedWidth n
    · have he : W i = exp (R * i - log 2 / 2 * (i : ℝ)^2) * 2^i := by
        unfold W
        rw [show (R + log 2) * i - log 2 / 2 * (i : ℝ)^2 =
          (R * i - log 2 / 2 * (i : ℝ)^2) + i * log 2 by ring,
          exp_add, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
      have h1 := mul_le_mul_of_nonneg_left (hp i hi) (Nat.cast_nonneg (α := ℝ) k)
      have h2 := le_abs_self ((y i : ℝ) - k * p i)
      have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsmall)
        (abs_nonneg ((y i : ℝ) - k * p i))
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (2 : ℝ)^i by positivity),
        mul_le_mul_of_nonneg_right h2 (show 0 ≤ (2 : ℝ)^i by positivity), h3]
    · rw [hsup i (fun h => hsmall (Finset.mem_Icc.mp h).2), Nat.cast_zero, zero_mul]
      dsimp [W]; positivity
  have hs := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have htot : ∑ i ∈ I, W i ≤ partition 0 (R + log 2) := by
    rw [← hsum.tsum_eq]; exact hsum.summable.sum_le_tsum _ (fun i _ => (exp_pos _).le)
  have hdist' : (∑ i ∈ I, |(y i : ℝ) - k * p i|) ≤ 2 * ((aN n : ℝ) + 1) :=
    hdist.trans (by exact_mod_cast (show 2 * (retainedWidth n - j + 1) ≤ 2 * (aN n + 1) by
      change 16 * retainedWidth n ≤ aN n at hwa; omega))
  have hpow : (0 : ℝ) ≤ 2 ^ retainedWidth n := by positivity
  have he := (mul_le_mul_of_nonneg_left hdist' hpow).trans (hw k hk)
  have hf := mul_le_mul_of_nonneg_left htot (mul_nonneg (Nat.cast_nonneg k) hD.le)
  nlinarith only [hs, he, hf]

private theorem witness_coeff {n a : ℕ} (ha : 1 ≤ a) (P : Finset (Finset (Fin n)))
    (hd : (P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hs : ∀ S ∈ P, a ≤ 2 * S.card ∧ S.card ≤ a) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∑ S ∈ P, (2 : ℝ) ^ (a - S.card) ≤ C * P.card) :
    2 * ((∑ B ∈ P, (B.card : ℝ)) * ∑ S ∈ P,
      (S.card + 1 : ℕ) * (2 / (2 : ℝ)^S.card)) ≤ 16 * C * n ^ 2 / (2 : ℝ)^a := by
  let v := ∑ B ∈ P, B.card
  have hv : v ≤ n := by simpa only [card_biUnion hd, id_eq, Fintype.card_fin] using
    (card_le_univ (P.biUnion id))
  have hk : P.card * a ≤ 2 * n := by
    have hh := sum_le_sum fun S hS => (hs S hS).1
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum] using hh.trans (by
      simpa only [← mul_sum] using Nat.mul_le_mul_left 2 hv)
  have hest (S : Finset (Fin n)) (hS : S ∈ P) :
      ((S.card + 1 : ℕ) : ℝ) * (2 / (2 : ℝ)^S.card) ≤
        (4 * a / (2 : ℝ)^a) * (2 : ℝ)^(a - S.card) := by
    have he : (2 : ℝ)^a = (2 : ℝ)^S.card * 2 ^ (a - S.card) := by
      rw [← pow_add, Nat.add_sub_of_le (hs S hS).2]
    have hcard : (S.card : ℝ) + 1 ≤ 2 * a := by exact_mod_cast (by have h := hs S hS; omega)
    rw [he, Nat.cast_add, Nat.cast_one]
    field_simp
    nlinarith only [hcard]
  have hsum := Finset.sum_le_sum hest
  rw [← Finset.mul_sum] at hsum
  have hv' : (∑ B ∈ P, (B.card : ℝ)) ≤ n := by exact_mod_cast hv
  have hk' : (P.card : ℝ) * a ≤ 2 * n := by exact_mod_cast hk
  have h1 := hsum.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h2 := mul_le_mul hv' h1 (by positivity) (Nat.cast_nonneg _)
  apply (le_div_iff₀ (by positivity)).mpr
  have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ a)).mp (show
    (∑ B ∈ P, (B.card : ℝ)) * _ ≤ (n * (4 * a) * (C * P.card)) / (2 : ℝ)^a by
      convert h2 using 1; ring)
  nlinarith only [h3, mul_le_mul_of_nonneg_left hk' (mul_nonneg (Nat.cast_nonneg n) hC)]

/-- **Conditional probability of excessive almost-complete witnesses.** For blocks $P$ on $n$
vertices let $Y(G)$ count independent witnesses consisting of one block with at most one vertex
deleted, together with a vertex from a different block, counted with these choices. In the uniform
law on graphs in which all blocks are homogeneous, this is the probability that
$Y(G)+Y(\overline G)>\lfloor(\log n)^3\rfloor$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The formula above defines the version used here. -/
@[expose] public noncomputable def almostWitnessTail {n : ℕ} (P : Finset (Finset (Fin n))) : ℝ :=
  let I := {G : SimpleGraph (Fin n) // ∀ A ∈ P, G.IsIndepSet A ∨ G.IsClique A}
  (Nat.card {G : I // ⌊(log n)^3⌋₊ < almostBlockCount P G.val + almostBlockCount P G.valᶜ} : ℝ) /
    Nat.card I

private theorem finite_tail {n : ℕ} (P : Finset (Finset (Fin n))) {C : ℝ} (hC : 0 ≤ C)
    (hd : (P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hs : ∀ S ∈ P, 2 ≤ S.card ∧ aN n ≤ 2 * S.card ∧ S.card ≤ aN n)
    (hm : ∑ S ∈ P, (2 : ℝ) ^ (aN n - S.card) ≤ C * P.card)
    (ha : 1 ≤ aN n) (hn : 1 < n) (hx : 2 ≤ X n) :
    almostWitnessTail P ≤ (64 * C * d ^ 2) / X n := by
  let q := ⌊(X n)^3 / 2⌋₊
  have hxp : 0 < X n := by linarith
  have hcube : 8 ≤ (X n)^3 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 3]
  have hq := Nat.floor_le (show 0 ≤ (X n)^3 / 2 by positivity)
  have hq' := Nat.lt_floor_add_one ((X n)^3 / 2)
  change (q : ℝ) ≤ _ at hq
  change _ < (q : ℝ) + 1 at hq'
  have hqp : 0 < q := Nat.cast_pos.mp (show (0 : ℝ) < q by linarith)
  have h4 : (X n)^3 ≤ 4 * q := by linarith
  have h2q : 2 * q ≤ ⌊(X n)^3⌋₊ := Nat.le_floor (by push_cast; linarith)
  let I := {G : SimpleGraph (Fin n) // ∀ A ∈ P, G.IsIndepSet A ∨ G.IsClique A}
  let Y (G : I) := almostBlockCount P G.val + almostBlockCount P G.valᶜ
  let inc (g : {G : I // ⌊(X n)^3⌋₊ < Y G}) : {G : I // 2 * q ≤ Y G} :=
    ⟨g.val, h2q.trans g.property.le⟩
  have hi := Nat.card_le_card_of_injective inc (fun _ _ he => Subtype.ext (Subtype.mk.inj he))
  have h := almostBlock_conditional_tail P hqp hd (fun S hS => (hs S hS).1)
  refine ((div_le_div_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg _)).trans h).trans ?_
  have hnum := witness_coeff ha P hd (fun S hS => (hs S hS).2) hC hm
  have hn2 := (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (aN n))).mpr
    ((edge_factor hn).trans_eq (mul_comm ..))
  have hcmp : 16 * C * (n : ℝ)^2 / (2 : ℝ) ^ aN n ≤ 16 * C * (d * X n)^2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hn2 (by positivity)
  refine (div_le_div_of_nonneg_right (hnum.trans hcmp) (Nat.cast_nonneg _)).trans ?_
  rw [div_le_div_iff₀ (show 0 < (q : ℝ) by exact_mod_cast hqp) hxp]
  nlinarith only [mul_le_mul_of_nonneg_left h4 (show 0 ≤ 16 * C * d ^ 2 by positivity)]

/-- **Almost-complete witnesses for a rounded Gaussian profile.** Fix an integer $j\ge0$, a real
$R$, and $D>0$. Write $a=\lfloor\alpha_0(n)\rfloor$, $w=\lceil8\sqrt{\log n}\rceil$. Suppose
$y_i$ are counts supported on $j\le i\le w$ with $\sum_{j\le i<a}y_i=k$ and
$\sum_{j\le i<a}(a-i)y_i=n$. On $j\le i<a$ assume $p_i\le D e^{Ri-(\log2)i^2/2}$ and
$\sum|y_i-kp_i|\le2(w-j+1)$. For all large $n$, uniformly for every partition of these sizes,
conditional on its blocks being homogeneous, the probability of more than $\lfloor(\log n)^3\rfloor$
almost-complete independent and clique witnesses together is at most $M/\log n$, for some $M>0$
independent of $n$ and the profile. A witness uses all but at most one vertex of a block and one
vertex of another. In particular, when all two-block sets under consideration split off a single
vertex, this bounds the exceptional almost-complete splits among them.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The rounded exponential moment and witness bounds are obtained here. -/
public theorem almost_witness_bound_rounded (j : ℕ) (R : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      let a := ⌊alphaReal n⌋₊
      ∀ (k : ℕ) (y : ℕ → ℕ) (p : ℕ → ℝ), (∑ i ∈ Finset.Ico j a, y i) = k →
      (∑ i ∈ Finset.Ico j a, (a - i) * y i) = n →
      (∀ i, i ∉ Finset.Icc j (retainedWidth n) → y i = 0) →
      (∀ i ∈ Finset.Ico j a, p i ≤ D * exp (R * i - log 2 / 2 * (i : ℝ)^2)) →
      (∑ i ∈ Finset.Ico j a, |(y i : ℝ) - k * p i|) ≤ 2 * (retainedWidth n - j + 1 : ℕ) →
      ∀ P ∈ (univ : Finset (Fin n)).profileFamilies (sizesFromDeficits a j y),
      almostWitnessTail P ≤ M / log n := by
  obtain ⟨C, hC, hm⟩ := rounded_exponential_moment j R hD
  refine ⟨64 * C * d ^ 2, by positivity [dp], ?_⟩
  filter_upwards [hm, retainedWidth_le_alpha, alphaFloor_tendsto.eventually_ge_atTop 4,
    Xtop.eventually_ge_atTop 2, eventually_ge_atTop 2] with n hm hw ha hx hn
  intro a k y p hk hcover hsup hp hdist P hP
  have hc := congrArg Multiset.card hP.1
  simp only [Multiset.card_map, sizesFromDeficits, Multiset.card_sum, Multiset.card_replicate,
    hk] at hc
  have hv : n ≤ k * a := by
    rw [← hcover, ← hk, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (Nat.mul_le_mul_right _ (Nat.sub_le a i)).trans_eq
      (mul_comm ..)
  apply finite_tail P hC.le hP.2.2 _ _ ((by decide : 1 ≤ 4).trans ha) hn hx
  · intro S hS
    have hS' : S.card ∈ sizesFromDeficits a j y :=
      hP.1 ▸ Multiset.mem_map_of_mem Finset.card hS
    obtain ⟨i, hi, hy⟩ := Multiset.mem_sum.mp hS'
    have he := Multiset.eq_of_mem_replicate hy
    change S.card = a - i at he
    have hne : y i ≠ 0 := fun h0 => by simp [h0] at hy
    have hiw := (Finset.mem_Icc.mp (not_imp_comm.mp (hsup i) hne)).2
    change 16 * retainedWidth n ≤ a at hw
    change 4 ≤ a at ha
    change 2 ≤ S.card ∧ a ≤ 2 * S.card ∧ S.card ≤ a
    omega
  · rw [block_exponential_moment y P hP.1, show P.card = k from hc]
    exact hm k hv y p hsup hp hdist

end SimpleGraph.BoundedColoring
