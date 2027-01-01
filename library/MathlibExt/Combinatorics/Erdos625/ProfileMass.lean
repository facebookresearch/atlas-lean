/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.RoundedGibbs
public import MathlibExt.Combinatorics.Erdos625.ThresholdGap
public import MathlibExt.Combinatorics.Erdos625.Orientation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real DiscreteGaussian Filter Topology Set

/-- **Block sizes encoded by deficit counts.** For integers $a,j\ge0$ and nonnegative integer
counts $y_i$, form the multiset containing $y_i$ copies of $a-i$ for each $j\le i<a$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The formula above defines the version used here. -/
@[expose] public def sizesFromDeficits (a j : ℕ) (y : ℕ → ℕ) : Multiset ℕ :=
  ∑ i ∈ Finset.Ico j a, Multiset.replicate (y i) (a - i)

private theorem sum_map_bins (I : Finset ℕ) (f y : ℕ → ℕ) {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) : ((∑ i ∈ I, Multiset.replicate (y i) (f i)).map g).sum =
      ∑ i ∈ I, y i • g (f i) := by
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih => simp only [Finset.sum_insert hi, Multiset.map_add, Multiset.sum_add,
      Multiset.map_replicate, Multiset.sum_replicate, ih]

private theorem prod_map_bins (I : Finset ℕ) (f y : ℕ → ℕ) (g : ℕ → ℕ) :
    ((∑ i ∈ I, Multiset.replicate (y i) (f i)).map g).prod = ∏ i ∈ I, g (f i) ^ y i := by
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.map_add,
      Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate, ih]

private theorem size_sum (a j : ℕ) (y : ℕ → ℕ) : (sizesFromDeficits a j y).sum =
    ∑ i ∈ Finset.Ico j a, (a - i) * y i := by
  simp [sizesFromDeficits, Multiset.sum_sum, mul_comm]

private theorem size_count {a j i : ℕ} (y : ℕ → ℕ) (hi : i ∈ Finset.Ico j a) :
    (sizesFromDeficits a j y).count (a - i) = y i := by
  let I := Finset.Ico j a
  have hf : ∀ u ∈ I, a - u = a - i ↔ u = i := by
    intro u hu; have h1 := (Finset.mem_Ico.mp hu).2; have h2 := (Finset.mem_Ico.mp hi).2; omega
  unfold sizesFromDeficits
  change ((I.val.map (fun u => Multiset.replicate (y u) (a - u))).sum).count (a - i) = y i
  rw [Multiset.count_sum]
  change ∑ u ∈ I, (Multiset.replicate (y u) (a - u)).count (a - i) = y i
  simp_rw [Multiset.count_replicate]
  trans ∑ u ∈ I, if u = i then y u else 0
  · exact Finset.sum_congr rfl fun u hu => by simp only [hf u hu]
  · rw [Finset.sum_ite_eq', ite_eq_left hi]

/-- **Subprofiles of a deficit table.** If the multiset $r$ is contained in the multiset
with $y_i$ copies of $a-i$ for $j\le i<a$, there are counts $v_i\le y_i$ on the same
interval that reconstruct $r$ exactly, including repeated class sizes.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count. -/
public theorem sizesFromDeficits_subprofile {a j : ℕ} {y : ℕ → ℕ} {r : Multiset ℕ}
    (hr : r ≤ sizesFromDeficits a j y) : ∃ v : ℕ → ℕ,
    (∀ i ∈ Finset.Ico j a, v i ≤ y i) ∧ sizesFromDeficits a j v = r := by
  let v (i : ℕ) := r.count (a-i)
  refine ⟨v, fun i hi => (Multiset.count_le_of_le _ hr).trans_eq (size_count y hi), ?_⟩
  ext u
  by_cases h : ∃ i ∈ Finset.Ico j a, u = a-i
  · obtain ⟨i, hi, rfl⟩ := h
    exact size_count v hi
  · have hz (q : ℕ → ℕ) : u ∉ sizesFromDeficits a j q := by
      intro hm
      obtain ⟨i, hi, hh⟩ := Multiset.mem_sum.mp hm
      exact h ⟨i, hi, Multiset.eq_of_mem_replicate hh⟩
    rw [Multiset.count_eq_zero_of_notMem (hz v), Multiset.count_eq_zero_of_notMem
      (fun hh => hz y (Multiset.mem_of_le hr hh))]

private theorem multiplicities (a j : ℕ) (y : ℕ → ℕ) :
    let m := sizesFromDeficits a j y
    (∏ u ∈ m.toFinset, (m.count u).factorial) = ∏ i ∈ Finset.Ico j a, (y i).factorial := by
  intro m
  let I := Finset.Ico j a
  let f (i : ℕ) := a - i
  have hsub : m.toFinset ⊆ I.image f := by
    intro u hu
    obtain ⟨i, hi, h⟩ := Multiset.mem_sum.mp (Multiset.mem_toFinset.mp hu)
    exact mem_image.mpr ⟨i, hi, (Multiset.eq_of_mem_replicate h).symm⟩
  rw [Finset.prod_subset hsub (fun u _ hu => by
    simp [Multiset.count_eq_zero_of_notMem (Multiset.mem_toFinset.not.mp hu)])]
  rw [Finset.prod_image (by intro i hi k hk h; dsimp only [f] at h
                            have hi' := (Finset.mem_Ico.mp hi).2
                            have hk' := (Finset.mem_Ico.mp hk).2
                            omega : (I : Set ℕ).InjOn f)]
  exact Finset.prod_congr rfl fun i hi => congrArg Nat.factorial (size_count y hi)

/-- **Logarithmic ordinary mean in deficit coordinates.** For nonnegative counts $y_i$ of
classes of size $a-i$ on $j\le i<a$, covering $n$ vertices, the ordinary profile mean is
positive. Its logarithm is $\log(n!)-\sum_i y_i\log((a-i)!)-\sum_i\log(y_i!)
-(\log2)\sum_i y_i\binom{a-i}{2}$ for unordered classes, including repeated sizes.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count. -/
public theorem log_profile_of_counts {a j n : ℕ} {y : ℕ → ℕ}
    (hn : ∑ i ∈ Finset.Ico j a, (a - i) * y i = n) :
    let F := profileMean n (sizesFromDeficits a j y)
    0 < F ∧ log F = log n.factorial - (∑ i ∈ Finset.Ico j a, y i * log (a - i).factorial) -
      (∑ i ∈ Finset.Ico j a, log (y i).factorial) -
      ∑ i ∈ Finset.Ico j a, y i * (((a - i).choose 2 : ℝ) * log 2) := by
  intro F
  let I := Finset.Ico j a
  let m := sizesFromDeficits a j y
  have hsum : m.sum = n := (size_sum a j y).trans hn
  have hpos : 0 ∉ m := by
    intro h
    obtain ⟨i, hi, h0⟩ := Multiset.mem_sum.mp h
    have he := Multiset.eq_of_mem_replicate h0
    have hil := (Finset.mem_Ico.mp hi).2; omega
  let s : Finset (Fin n) := univ
  have hc : s.card = n := by simp [s]
  have he := mean_profile_count s m hpos (by rw [hc, hsum])
  change F = _ at he
  rw [hc, hsum, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, multiplicities] at he
  have hw := prod_map_bins I (fun i => a - i) y Nat.factorial
  have hp := sum_map_bins I (fun i => a - i) y (fun s => s.choose 2)
  change (m.map Nat.factorial).prod = _ at hw
  change (m.map (fun s => s.choose 2)).sum = _ at hp
  rw [hw, hp] at he
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] at he
  rw [he]
  refine ⟨by positivity, ?_⟩
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_prod (fun _ _ => by positivity),
    log_prod (fun _ _ => by positivity), log_pow]
  simp only [log_pow, Nat.cast_sum, Nat.cast_mul, Nat.cast_id, Finset.sum_mul, mul_assoc, I,
    sub_sub, add_assoc]

private theorem profile_log_at_tilt {n k a j : ℕ} {u : ℝ} {y : ℕ → ℕ} (hk : 0 < k)
    (hy : ∑ i ∈ Finset.Ico j a, y i = k) (hn : ∑ i ∈ Finset.Ico j a, (a - i) * y i = n)
    (hL : saddleLog n k (a - j) = saddleBase n k a +
      k * (log (finitePartition a j u) - u * ((a : ℝ) - n / (k : ℝ)))) :
    log (profileMean n (sizesFromDeficits a j y)) = saddleLog n k (a - j) + log k.factorial +
      (∑ i ∈ Finset.Ico j a, y i * log (finiteProbability a j u i)) -
      ∑ i ∈ Finset.Ico j a, log (y i).factorial := by
  let I := Finset.Ico j a
  let v := log a + ((a : ℝ) - 1 / 2) * log 2 - u
  let ell (s : ℕ) := v * s - log s.factorial - s.choose 2 * log 2
  have hp (i : ℕ) (hi : i ∈ I) : (y i : ℝ) * log (finiteProbability a j u i) =
      v * ((a - i : ℕ) * (y i : ℝ)) - y i * log (a - i).factorial -
      y i * (((a - i).choose 2 : ℝ) * log 2) - y i * (ell a + log (finitePartition a j u)) := by
    have he := log_finiteProbability hi u
    change log (finiteProbability a j u i) = ell (a - i) - ell a - log (finitePartition a j u) at he
    rw [he]; dsimp only [ell]; ring
  have hsum := Finset.sum_congr rfl hp
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul] at hsum
  have hkr : (∑ i ∈ I, (y i : ℝ)) = k := by exact_mod_cast hy
  have hnr : (∑ i ∈ I, ((a - i : ℕ) : ℝ) * y i) = n := by exact_mod_cast hn
  rw [hkr, hnr] at hsum
  rw [(log_profile_of_counts hn).2, hL, saddleBase]
  change _ = _ + (∑ i ∈ I, (y i : ℝ) * log (finiteProbability a j u i)) - _
  rw [hsum]
  have he : (k : ℝ) * (n / (k : ℝ)) = n := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')
  dsimp only [I, ell, v]
  linear_combination -u * he

private theorem entropy_penalty {I : Finset ℕ} {k : ℕ} (hk : 0 < k) (y : ℕ → ℕ) (p : ℕ → ℝ)
    (hy : ∑ i ∈ I, y i = k) {H : ℝ} (hH : 0 ≤ H) (hprob : ∀ i ∈ I, 0 < p i ∧ -log (p i) ≤ H) :
    -((I.card : ℝ) * (1 + log k) + (1 + H) * ∑ i ∈ I, |(y i : ℝ) - k * p i|) ≤
      log k.factorial + (∑ i ∈ I, (y i : ℝ) * log (p i)) - ∑ i ∈ I, log (y i).factorial := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have point (i : ℕ) (hi : i ∈ I) :
      log (y i).factorial - (y i : ℝ) * log (p i) ≤ y i * log k - y i +
        (1 + log k) + (1 + H) * |(y i : ℝ) - k * p i| := by
    have hle : y i ≤ k := hy ▸ single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hpos := (hprob i hi).1
    have hneg := (hprob i hi).2
    have herr := (factorial_log_remainder (y i)).2
    by_cases h0 : y i = 0
    · simp only [h0, Nat.factorial_zero, Nat.cast_one, log_one, Nat.cast_zero, zero_mul,
        sub_zero, zero_sub, abs_neg, zero_add]
      positivity [log_natCast_nonneg k]
    have hyy : 0 < (y i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    let z := (k : ℝ) * p i
    have hz : 0 < z := mul_pos hk' hpos
    have hlogY : log (y i) ≤ log k := log_le_log hyy (Nat.cast_le.mpr hle)
    have hquot : log (y i / z) = log (y i) - log k - log (p i) := by
      rw [log_div hyy.ne' hz.ne', show log z = log k + log (p i) from log_mul hk'.ne' hpos.ne']
      ring
    have hKL : y i * log ((y i : ℝ) / z) ≤ (1 + H) * |(y i : ℝ) - z| := by
      by_cases hl : (y i : ℝ) ≤ z
      · have hq := log_nonpos (div_nonneg hyy.le hz.le) ((div_le_one hz).mpr hl)
        exact (mul_nonpos_of_nonneg_of_nonpos hyy.le hq).trans (by positivity)
      · have hgap : 0 ≤ (y i : ℝ) - z := sub_nonneg.mpr (le_of_not_ge hl)
        rw [abs_of_nonneg hgap]
        have h1 := log_le_sub_one_of_pos (div_pos hyy hz)
        have h2 := mul_le_mul_of_nonneg_left h1 hz.le
        rw [mul_sub, mul_div_cancel₀ _ hz.ne', mul_one] at h2
        have h3 : log ((y i : ℝ) / z) ≤ H := by linarith only [hquot, hlogY, hneg]
        nlinarith only [mul_le_mul_of_nonneg_left h3 hgap, h2]
    change _ ≤ _ + _ + _ * |(y i : ℝ) - z|
    rw [hquot] at hKL
    linarith only [hKL, herr, hlogY]
  have hsum := Finset.sum_le_sum point
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul,
    ← Nat.cast_sum, hy] at hsum
  linarith only [hsum, (factorial_log_remainder k).1]

open scoped Classical in
/-- **Expected number of homogeneous block systems with prescribed sizes.** For a multiset $m$ of
nonnegative sizes and a subset $s$ of a finite vertex set, take the mean over all labeled graphs
on that vertex set of the number of unordered families of disjoint nonempty subsets of $s$ of
sizes $m$, each inducing a clique or an independent set.

Source: [ATLAS contributors, *ATLAS mathematics library*
(Cocolorable graphs)][atlasFiniteGraphProbability], for the types of allowed block. -/
@[expose] public noncomputable def coProfileMeanOn {V : Type*} [Fintype V] (s : Finset V)
    (m : Multiset ℕ) : ℝ :=
  (∑ G : SimpleGraph V, (Nat.card {P : s.profileFamilies m //
    ∀ S ∈ P.val, G.IsIndepSet S ∨ G.IsClique S} : ℝ)) / Nat.card (SimpleGraph V)

private noncomputable abbrev coProfileMean (n : ℕ) := coProfileMeanOn (univ : Finset (Fin n))

private theorem orient {n k a j : ℕ} {y : ℕ → ℕ} (hy : ∑ i ∈ Finset.Ico j a, y i = k)
    (hnon : ∀ i, y i ≠ 0 → 2 ≤ a - i) :
    coProfileMean n (sizesFromDeficits a j y) =
      2 ^ k * profileMean n (sizesFromDeficits a j y) := by
  classical
  let m := sizesFromDeficits a j y
  let I := (univ : Finset (Fin n)).profileFamilies m
  have hcard : m.card = k := by simp only [m, sizesFromDeficits, Multiset.card_sum,
    Multiset.card_replicate, hy]
  have h := expected_homogeneous_eq_pow_mul_independent (V := Fin n) (ι := I)
    (fun P => P.val) k (fun P => by
      have hh := congrArg Multiset.card P.property.1
      rw [Multiset.card_map, hcard] at hh; exact hh) (fun P => P.property.2.2) (fun P S hS => by
      have hh : S.card ∈ m := P.property.1 ▸ Multiset.mem_map_of_mem Finset.card hS
      obtain ⟨i, hi, hm⟩ := Multiset.mem_sum.mp hh
      have he := Multiset.eq_of_mem_replicate hm
      have hne : y i ≠ 0 := fun h0 => by simp [h0] at hm
      exact he ▸ hnon i hne)
  rw [Fintype.card_eq_nat_card] at h
  exact h

private noncomputable abbrev X (n : ℕ) := log n
private noncomputable abbrev aN (n : ℕ) := ⌊alphaReal n⌋₊

-- The rounding loss is polynomial in log n, hence negligible relative to the number of classes.
private theorem penalty_negligible {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ n → n ≤ k * aN n →
      aN n * (1 + log k) + (1 + C * ((aN n : ℝ) + 1)^2) * (2 * ((aN n : ℝ) + 1)) ≤ ε * k := by
  obtain ⟨_, _, hs⟩ := alpha_scale_control
  let M := 16 + 18 * (1 + 81 * C)
  have hM : 0 < M := by dsimp [M]; positivity
  have hpoly := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hx := hpoly.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hx.eventually_lt_const (show 0 < ε / (8 * M) by positivity)
  filter_upwards [hs, hsmall, eventually_ge_atTop 2] with n h hsm hn
  intro k hk hkn hfit
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : 2 / log 2 ≤ (4 : ℝ) := (div_le_iff₀ (log_pos (by norm_num))).mpr
    (by linarith [log_two_gt_d9])
  have hX : 1 ≤ X n := h.2.1
  have hx' : 0 < X n := by linarith
  have ha : (aN n : ℝ) ≤ 8 * X n := by
    nlinarith only [h.2.2.2.2, mul_le_mul_of_nonneg_right hd (log_natCast_nonneg n)]
  have hklog : log k ≤ X n := log_le_log (by exact_mod_cast hk) (by exact_mod_cast hkn)
  have hden : (n : ℝ) ≤ k * (8 * X n) :=
    (show (n : ℝ) ≤ k * (aN n : ℝ) by exact_mod_cast hfit).trans
      (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k))
  change (log n) ^ (4 : ℝ) / (n : ℝ) ^ (1 : ℝ) < _ at hsm
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_one,
    div_lt_div_iff₀ hn' (by positivity)] at hsm
  have htop : M * X n ^ 3 ≤ ε * k := by
    apply le_of_mul_le_mul_right _ (show 0 < 8 * X n by positivity)
    nlinarith only [hsm, mul_le_mul_of_nonneg_left hden hε.le]
  refine le_trans ?_ htop
  have h1 : (aN n : ℝ) * (1 + log k) ≤ (8 * X n) * (2 * X n) := mul_le_mul ha
    (by linarith) (by linarith [log_natCast_nonneg k]) (by positivity)
  have h2 : (aN n : ℝ) + 1 ≤ 9 * X n := by linarith
  have h3 : (1 + C * ((aN n : ℝ) + 1)^2) * (2 * ((aN n : ℝ) + 1)) ≤
      (1 + C * (9 * X n)^2) * (2 * (9 * X n)) := by gcongr
  dsimp only [M]
  nlinarith only [h1, h3, pow_le_pow_right₀ hX (by decide : 2 ≤ 3),
    pow_le_pow_right₀ hX (by decide : 1 ≤ 3)]

/-- **Single integer profiles below each chromatic crossing.** For each $j=0,1$ there exist
$\beta,\eta,R,D>0$ such that for all sufficiently large $n$ there is a class count
$1\le k\le K_j-\beta n/(\log n)^3$ and a complete profile with $y_i$ classes of size $a-i$,
where $a=\lfloor\alpha_0(n)\rfloor$. The profile has $k$ nonempty blocks in total, covers $n$
vertices and has no singletons. Its support lies in $j+1\le i\le w=\lceil8\sqrt{\log n}\rceil$.
At a minimizing tilt $u\in[-R,R]$ for $T=a-n/k$, the normalized finite Gibbs probabilities
$p_i$ satisfy $p_i\le D e^{Ri-(\log2)i^2/2}$ and $\sum_{j+1\le i<a}|y_i-kp_i|\le2(w-j)$.
For this same profile the logarithm of the expected number of unordered cocolorings is at least
$\eta n/\log n$, and that of ordinary colorings is at least $-2n/\log n$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
Here the deficit coordinates and rounding errors are kept in the finite profile calculation.
The error estimate bounds the loss from rounding the maximizing real profile. -/
public theorem high_mass_rounded_profile {j : ℕ} (hj : j ≤ 1) : ∃ β η R D : ℝ,
    0 < β ∧ 0 < η ∧ 0 < R ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      let a := ⌊alphaReal n⌋₊
      ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ β * n / (log n)^3 ≤ (threshold n (a - j) : ℝ) - k ∧
        ∃ u ∈ Icc (-R) R, ∃ y : ℕ → ℕ,
          (∀ i, i ∉ Finset.Icc (j + 1) (retainedWidth n) → y i = 0) ∧
          (∀ i, y i ≠ 0 → 2 ≤ a - i) ∧ (∑ i ∈ Finset.Ico (j + 1) a, y i) = k ∧
          (∑ i ∈ Finset.Ico (j + 1) a, (a - i) * y i) = n ∧
          (∑ i ∈ Finset.Ico (j + 1) a, |(y i : ℝ) - k * finiteProbability a (j + 1) u i|) ≤
            2 * (retainedWidth n - (j + 1) + 1 : ℕ) ∧
          (∀ i ∈ Finset.Ico (j + 1) a, finiteProbability a (j + 1) u i ≤
            D * exp (R * i - log 2 / 2 * (i : ℝ)^2)) ∧
          (finiteEntropy a (j + 1) (a - n / (k : ℝ)) =
            log (finitePartition a (j + 1) u) - u * (a - n / (k : ℝ)) ∧
            (∑ i ∈ Finset.Ico (j + 1) a, finiteProbability a (j + 1) u i) = 1 ∧
            (∑ i ∈ Finset.Ico (j + 1) a, (i : ℝ) * finiteProbability a (j + 1) u i) =
              (a : ℝ) - n / (k : ℝ)) ∧
          let m := sizesFromDeficits a (j + 1) y
          η * n / log n ≤ log (coProfileMeanOn (univ : Finset (Fin n)) m) ∧
          -(2 * n / log n) ≤ log (profileMean n m) := by
  let h := j + 1
  have hh : h ≤ 2 := by dsimp [h]; omega
  obtain ⟨β, e, hβ, he, hband⟩ := below_crossing_margin hj
  obtain ⟨R, D, hR, hD, hround⟩ := rounded_gibbs_profile hh
  obtain ⟨C, hC, hpbound⟩ := finiteProbability_log_lower h hR
  obtain ⟨_, _, hscale⟩ := alpha_scale_control
  have hkpen := penalty_negligible (half_pos he) hC
  refine ⟨β, e / 16, R, D, hβ, by positivity, hR, hD, ?_⟩
  filter_upwards [hband, hround, hkpen, hscale,
    alphaFloor_tendsto.eventually (saddleBase_add_entropy hh),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 20,
    alphaFloor_tendsto.eventually_ge_atTop 10, retainedWidth_le_alpha]
    with n hb hr hp hs hbase hx20 ha10 hw16
  intro a
  obtain ⟨k, hk, hkn, hshift, hT, hgain⟩ := hb
  obtain ⟨u, hu, y, hmin, hsup, hnon, hy, hn, hdist, htail⟩ := hr k hk hkn hT
  refine ⟨k, hk, hkn, hshift, u, hu, y, hsup, hnon, hy, hn, hdist, htail, hmin, ?_⟩
  let I := Finset.Ico h a
  let p := finiteProbability a h u
  let H := C * ((a : ℝ) + 1)^2
  have hL := hbase n k hk _ rfl hT
  rw [hmin.1] at hL
  have hmass := profile_log_at_tilt hk hy hn hL
  have hpen := entropy_penalty hk y p hy (show 0 ≤ H by dsimp [H]; positivity)
    (fun i hi => hpbound a i u hu hi)
  change (∑ i ∈ I, |(y i : ℝ) - k * p i|) ≤ 2 * (retainedWidth n - h + 1 : ℕ) at hdist
  have hw : retainedWidth n ≤ a := by change 16 * retainedWidth n ≤ a at hw16; omega
  have hsum : (∑ i ∈ I, |(y i : ℝ) - k * p i|) ≤ 2 * ((a : ℝ) + 1) := by
    refine hdist.trans ?_
    exact_mod_cast (show 2 * (retainedWidth n - h + 1) ≤ 2 * (a + 1) by omega)
  have hnfit : n ≤ k * a := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hupper : n / (k : ℝ) ≤ a := by linarith [hT.1]
    exact_mod_cast ((div_le_iff₀ hk').mp hupper).trans_eq (mul_comm ..)
  have herr := hp k hk hkn hnfit
  have hI : I.card ≤ a := by dsimp [I]; rw [Nat.card_Ico]; omega
  have hI' := mul_le_mul_of_nonneg_right (show (I.card : ℝ) ≤ a by exact_mod_cast hI)
    (show 0 ≤ 1 + log k by linarith [log_natCast_nonneg k])
  have h2 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 + H by dsimp [H]; positivity)
  have hpLoss : -(e / 2 * k) ≤ log k.factorial + (∑ i ∈ I, (y i : ℝ) * log (p i)) -
      ∑ i ∈ I, log (y i).factorial := by
    change _ + (1 + H) * _ ≤ _ at herr
    linarith only [hpen, hI', h2, herr]
  have hfe : k < n ∧ n ≤ k * (a - h) := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have ha' : (10 : ℝ) ≤ a := by exact_mod_cast ha10
    have hhi : n / (k : ℝ) ≤ a - (h : ℝ) := by
      linarith [hT.1, show (h : ℝ) ≤ 2 by exact_mod_cast hh]
    have hlow : 1 < n / (k : ℝ) := by linarith [hT.2]
    have heq := (div_le_iff₀ hk').mp hhi
    have hh' : h ≤ a := hh.trans (by change 2 ≤ ⌊alphaReal n⌋₊; omega)
    rw [← Nat.cast_sub hh', mul_comm] at heq
    exact ⟨by exact_mod_cast (one_lt_div hk').mp hlow, by exact_mod_cast heq⟩
  let m := sizesFromDeficits a h y
  have hpos : 0 < profileMean n m := (log_profile_of_counts hn).1
  have hco : log (coProfileMean n m) = k * log 2 + log (profileMean n m) := by
    rw [orient hy hnon, log_mul (by positivity) hpos.ne', log_pow]
  have hlarge : e / 2 * k ≤ log (coProfileMean n m) := by
    have hl := (log_expected_le_saddleLog_le hfe.1 hfe.2).1
    change e * k ≤ log (expected n k (a - h)) + _ at hgain
    change log (profileMean n m) = saddleLog n k (a - h) + _ +
      (∑ i ∈ I, (y i : ℝ) * log (p i)) - ∑ i ∈ I, log (y i).factorial at hmass
    linarith only [hgain, hpLoss, hl, hmass, hco]
  have hx : 0 < log n := by change 20 ≤ log n at hx20; linarith
  have htup : (a : ℝ) ≤ 8 * log n := by
    have hd : (2 : ℝ) / log 2 ≤ 4 := (div_le_iff₀ (log_pos (by norm_num))).mpr
      (by linarith [log_two_gt_d9])
    nlinarith only [hs.2.2.2.2, mul_le_mul_of_nonneg_right hd hx.le]
  have htl : log n ≤ (a : ℝ) := by
    have hd : 2 ≤ (2 : ℝ) / log 2 := (le_div_iff₀ (log_pos (by norm_num))).mpr
      (by linarith [log_two_lt_d9])
    nlinarith only [hs.2.2.2.1, mul_le_mul_of_nonneg_right hd hx.le]
  have hn' : (n : ℝ) ≤ k * (8 * log n) := (show (n : ℝ) ≤ k * (a : ℝ) by exact_mod_cast hnfit).trans
    (mul_le_mul_of_nonneg_left htup (Nat.cast_nonneg k))
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : (a : ℝ) - 5 ≤ n / (k : ℝ) := by linarith [hT.2]
  have hkle : (k : ℝ) * log n ≤ 2 * n := by
    change 20 ≤ log n at hx20
    have h1 : log n / 2 ≤ n / (k : ℝ) := by linarith
    nlinarith only [(le_div_iff₀ hk').mp h1]
  constructor
  · refine le_trans ((div_le_iff₀ hx).mpr ?_) hlarge
    nlinarith only [mul_le_mul_of_nonneg_left hn' he.le]
  · change _ ≤ log (profileMean n m)
    have hsmall : -(k : ℝ) ≤ log (profileMean n m) := by
      nlinarith only [hco, hlarge, mul_le_mul_of_nonneg_right log_two_lt_d9.le hk'.le,
        mul_pos he hk', hk']
    exact le_trans (neg_le_neg ((le_div_iff₀ hx).mpr hkle)) hsmall

/-- **Exponential deficit moment of a realized profile.** Let $P$ be a finite block family with
the multiset of sizes specified by $y_i$ copies of $a-i$ for $j\le i<a$. Then
$\sum_{S\in P}2^{a-|S|}=\sum_{j\le i<a}y_i2^i$; the result needs no disjointness assumption.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, (2.1))][heckelPanagiotou2024],
for the distinction between class counts and vertex fractions. -/
public theorem block_exponential_moment {V : Type*} {a j : ℕ} (y : ℕ → ℕ) (P : Finset (Finset V))
    (h : P.val.map Finset.card = sizesFromDeficits a j y) :
    (∑ S ∈ P, (2 : ℝ) ^ (a - S.card)) = ∑ i ∈ Finset.Ico j a, (y i : ℝ) * 2 ^ i := by
  have h1 := congrArg (fun m : Multiset ℕ => (m.map (fun s => (2 : ℝ) ^ (a - s))).sum) h
  have he := sum_map_bins (Finset.Ico j a) (fun i => a - i) y (fun s => (2 : ℝ) ^ (a - s))
  simp only [Multiset.map_map, Function.comp_def] at h1
  change (∑ S ∈ P, (2 : ℝ) ^ (a - S.card)) = _ at h1
  refine h1.trans (he.trans (Finset.sum_congr rfl fun i hi => ?_))
  rw [Nat.sub_sub_self (Finset.mem_Ico.mp hi).2.le, nsmul_eq_mul]

end SimpleGraph.BoundedColoring
