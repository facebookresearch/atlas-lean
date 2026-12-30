/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Shamir.DeletionPaths
public import MathlibExt.Combinatorics.Shamir.ProcessReduction
public import MathlibExt.Combinatorics.Shamir.Sampling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform control of vertex degrees and pair codegrees -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Vertex and pair degrees in the uniform triple system -/

section
open Finset Real Filter Topology

/-- **Degree of a specified vertex set.** For a finite edge family $H$ and finite vertex set $Q$,
this is the number of edges of $H$ containing $Q$. Singletons give degrees, pairs give codegrees,
and the empty set has degree $|H|$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 1, Usage)][kahn2023shamir]. -/
@[expose] def degreeOf {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (Q : Finset α) :=
  (H.filter (Q ⊆ ·)).card

private lemma degree_count_tail {α : Type*} [DecidableEq α] (V Q : Finset α) (hQ : Q ⊆ V)
    (hq₃ : Q.card ≤ 3) {m : ℕ} (hm : m ≤ V.card.choose 3) (hV : 3 ≤ V.card) (θ z : ℝ)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ d, P d → θ * z ≤ θ * (d : ℝ)) :
    let L := (V.powersetCard 3).powersetCard m
    ((L.filter (fun H => P (degreeOf H Q))).card : ℝ) / L.card ≤
      exp ((m * (((V.card - Q.card).choose (3 - Q.card) : ℝ) / V.card.choose 3)) *
        (exp θ - 1) - θ * z) := by
  let K := V.powersetCard 3
  let A := K.filter (Q ⊆ ·)
  have hK : K.card = V.card.choose 3 := card_powersetCard ..
  have hA : A.card = (V.card - Q.card).choose (3 - Q.card) :=
    card_filter_powersetCard_subset Q V 3 hQ hq₃
  rw [← hA, ← hK]
  apply count_tail (filter_subset _ _ : A ⊆ K) (hK ▸ Nat.choose_pos hV) (hK ▸ hm) θ z
  intro H hH h
  have he : H ∩ A = H.filter (Q ⊆ ·) := by
    ext e
    simp only [A, mem_inter, mem_filter]
    exact ⟨fun hh => ⟨hh.1, hh.2.2⟩, fun hh => ⟨hh.1, (mem_powersetCard.mp hH).1 hh.1, hh.2⟩⟩
  rw [he]
  exact hP _ h

private lemma deg_ratio {n : ℕ} (hn : 0 < n) : ((3 * n - 1).choose 2 : ℝ) /
    (3 * n).choose 3 = (n : ℝ)⁻¹ := by
  have h : (3 * n).choose 3 = n * (3 * n - 1).choose 2 := by
    simpa only [Nat.mul_comm n 3] using Nat.choose_mul_right (m := n) (n := 3) (by decide)
  rw [h, Nat.cast_mul]
  have hc : (0 : ℝ) < (3 * n - 1).choose 2 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  field_simp

private lemma pair_ratio {n : ℕ} (hn : 0 < n) : ((3 * n - 2 : ℕ) : ℝ) /
    (3 * n).choose 3 ≤ (2 / n) / (n : ℝ) := by
  have h := deg_ratio hn
  have h₁ := Nat.choose_succ_right_eq (3 * n - 1) 1
  simp only [Nat.choose_one_right, show 3 * n - 1 - 1 = 3 * n - 2 by omega] at h₁
  have ha : ((3 * n - 1).choose 2 : ℝ) * 2 = ((3 * n - 1 : ℕ) : ℝ) * (3 * n - 2 : ℕ) := by
    exact_mod_cast h₁
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK : (0 : ℝ) < (3 * n).choose 3 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hle : (n : ℝ) ≤ (3 * n - 1 : ℕ) := by exact_mod_cast (by omega : n ≤ 3 * n - 1)
  rw [div_le_div_iff₀ hK hn₀, div_mul_eq_mul_div, le_div_iff₀ hn₀]
  have he := (div_eq_iff hK.ne').mp h
  field_simp at he
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
    (Nat.cast_nonneg (α := ℝ) (3 * n - 2))) hn₀.le,
    congrArg (· * (n : ℝ)) ha, he]

/- **Minimum-degree tail at the supercritical scale.** Given $\varepsilon>0$ there is $c>0$
such that, for all sufficiently large $n$, any feasible uniform $m$-edge triple system on $3n$
vertices with $m\geq(1+\varepsilon)n\log n$ has degree below $cm/n$ at a specified vertex with
probability at most $n^{-(1+\varepsilon/2)}$, uniformly in the sample size and vertex.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, (130))][kahn2023shamir]. -/
private lemma low_degree_tail {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (1 + ε) * n * log n ≤ m → m ≤ (3 * n).choose 3 →
      ∀ v : Fin (3 * n), let L := ((univ : Finset (Fin (3 * n))).powersetCard 3).powersetCard m
        ((L.filter (fun H => (degreeOf H {v} : ℝ) < c * (m / (n : ℝ)))).card : ℝ) / L.card ≤
          (n : ℝ) ^ (-(1 + ε / 2)) := by
  let θ := log (4 * (1 + ε) / ε)
  let c := ε / (4 * (1 + ε) * θ)
  have he₀ : 1 < 4 * (1 + ε) / ε := (lt_div_iff₀ hε).mpr (by linarith)
  have hθ : 0 < θ := log_pos he₀
  have hexp : exp (-θ) = ε / (4 * (1 + ε)) := by
    rw [exp_neg, exp_log (zero_lt_one.trans he₀), inv_div]
  have hconst : (exp (-θ) - 1 + θ * c) * (1 + ε) = -(1 + ε / 2) := by
    rw [hexp]; dsimp only [c]; field_simp; ring
  have hneg : exp (-θ) - 1 + θ * c ≤ 0 := by
    by_contra! hpos
    have h := mul_pos hpos (by positivity : 0 < 1 + ε)
    linarith only [h, hconst, hε]
  refine ⟨c, div_pos hε (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro m hm hmK v
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let D := (m : ℝ) / n
  let V := (univ : Finset (Fin (3 * n)))
  have hV : V.card = 3 * n := by simp [V]
  have h := degree_count_tail V {v} (subset_univ _) (by simp) (m := m) (by rwa [hV])
    (by rw [hV]; omega) (-θ) (c * D) (fun k => (k : ℝ) < c * D)
    (fun k hk => mul_le_mul_of_nonpos_left hk.le (neg_nonpos.mpr hθ.le))
  simp only [card_singleton, hV, deg_ratio hn] at h
  apply h.trans
  rw [rpow_def_of_pos hn₀]
  apply exp_le_exp.mpr
  have hD : (1 + ε) * log n ≤ D := (le_div_iff₀ hn₀).mpr (by linarith only [hm])
  have he := mul_le_mul_of_nonpos_left hD hneg
  have hval := congrArg (· * log (n : ℝ)) hconst
  dsimp only [D] at he ⊢
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he, hval]

/- **Upper degree tail at a logarithmic mean.** Let $b>0$, $n>0$, and
$n\log n\leq m\leq\binom{3n}{3}$. At a specified vertex of the uniform $m$-edge triple system
on $3n$ vertices, the probability of degree at least $(e+b)m/n$ is at most $n^{-b}$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, (55), (129))][kahn2023shamir]. -/
private lemma high_degree_tail {b : ℝ} (hb : 0 < b) {n m : ℕ} (hn : 0 < n) (hm : n * log n ≤ m)
    (hmK : m ≤ (3 * n).choose 3) (v : Fin (3 * n)) :
    let L := ((univ : Finset (Fin (3 * n))).powersetCard 3).powersetCard m
    ((L.filter (fun H => (exp 1 + b) * (m / (n : ℝ)) ≤ (degreeOf H {v} : ℝ))).card : ℝ) /
      L.card ≤ (n : ℝ) ^ (-b) := by
  let V := (univ : Finset (Fin (3 * n)))
  have hV : V.card = 3 * n := by simp [V]
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let D := (m : ℝ) / n
  have hD : log (n : ℝ) ≤ D := (le_div_iff₀ hn₀).mpr (by linarith only [hm])
  have h := degree_count_tail V {v} (subset_univ _) (by simp) (m := m) (by rwa [hV])
    (by rw [hV]; omega) 1 ((exp 1 + b) * D) (fun k => (exp 1 + b) * D ≤ (k : ℝ))
    (fun k hk => by simpa only [one_mul] using hk)
  simp only [hV, card_singleton, deg_ratio hn, one_mul, ← div_eq_mul_inv] at h
  apply h.trans
  rw [rpow_def_of_pos hn₀]
  apply exp_le_exp.mpr
  change D * (exp 1 - 1) - (exp 1 + b) * D ≤ _
  have hD₀ : 0 ≤ D := div_nonneg (Nat.cast_nonneg _) hn₀.le
  linarith only [hD₀, mul_le_mul_of_nonneg_left hD hb.le]

/- **Pair-codegree tail at a logarithmic mean degree.** Fix $d,b>0$. For all sufficiently
large $n$, all $m$ between $n\log n$ and $\binom{3n}{3}$, and any pair of vertices, the
probability in the uniform triple system that their codegree is at least $dm/n$ is at most
$n^{-b}$. The threshold is relative to the mean vertex degree, not the mean pair codegree.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, (56), (129))][kahn2023shamir]. -/
private lemma high_codegree_tail {d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n * log n ≤ m → m ≤ (3 * n).choose 3 →
      ∀ Q : Finset (Fin (3 * n)), Q.card = 2 →
        let L := ((univ : Finset (Fin (3 * n))).powersetCard 3).powersetCard m
        ((L.filter (fun H => d * (m / (n : ℝ)) ≤ (degreeOf H Q : ℝ))).card : ℝ) / L.card ≤
          (n : ℝ) ^ (-b) := by
  let θ := (b + 1) / d
  have hθ : 0 < θ := div_pos (by linarith) hd
  have hexp : 0 ≤ exp θ - 1 := sub_nonneg.mpr (one_le_exp hθ.le)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hnat.eventually_ge_atTop (2 * (exp θ - 1))]
    with n hn hbig
  intro m hm hmK Q hq
  let V := (univ : Finset (Fin (3 * n)))
  let D := (m : ℝ) / n
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hV : V.card = 3 * n := by simp [V]
  have hD : log (n : ℝ) ≤ D := (le_div_iff₀ hn₀).mpr (by linarith only [hm])
  have h := degree_count_tail V Q (subset_univ _) (by omega) (m := m) (by rwa [hV])
    (by rw [hV]; omega) θ (d * D) (fun k => d * D ≤ (k : ℝ))
    (fun k hk => mul_le_mul_of_nonneg_left hk hθ.le)
  rw [hV, hq, show 3 - 2 = 1 by decide, Nat.choose_one_right] at h
  apply h.trans
  rw [rpow_def_of_pos hn₀]
  apply exp_le_exp.mpr
  have hgain := mul_le_mul_of_nonneg_right (pair_ratio hn) hexp
  have hcoef : (2 / n) / (n : ℝ) * (exp θ - 1) ≤ (n : ℝ)⁻¹ := by
    field_simp
    exact hbig
  have hscaled := mul_le_mul_of_nonneg_left (hgain.trans hcoef) (Nat.cast_nonneg (α := ℝ) m)
  have hθd : θ * d = b + 1 := div_mul_cancel₀ _ hd.ne'
  rw [mul_assoc, ← mul_assoc θ, hθd]
  apply le_trans (sub_le_sub_right hscaled _)
  change (m : ℝ) * (n : ℝ)⁻¹ - (b + 1) * D ≤ _
  rw [← div_eq_mul_inv]
  change D - (b + 1) * D ≤ _
  linarith only [mul_le_mul_of_nonneg_left hD hb.le]

end

/-! ## The minimum degree simultaneously along the deletion process -/

section
open Finset Real Filter Topology

private lemma remaining_append {α : Type*} [DecidableEq α] (U : Finset α) (x y : List α) :
    remaining U (x ++ y) = remaining (remaining U x) y := by
  induction x generalizing U with
  | nil => rfl
  | cons a x ih => exact ih (U.erase a)

private lemma prefix_subset {α : Type*} [DecidableEq α] (U : Finset α) (L : List α)
    {s t : ℕ} (hst : s ≤ t) : remaining U (L.take t) ⊆ remaining U (L.take s) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [List.take_add, remaining_append]
  exact remaining_subset ..

private lemma dyadic_below {M j K : ℕ} (hM : 0 < M) (hm : M ≤ j) (hj : j ≤ K) :
    ∃ i ≤ Nat.log 2 K, M * 2 ^ i ≤ j ∧ j < 2 * (M * 2 ^ i) := by
  let d := j / M
  have hd : 0 < d := Nat.div_pos hm hM
  have hlow := (Nat.le_div_iff_mul_le hM).mp (Nat.pow_log_le_self 2 hd.ne')
  have hupp := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d)
  refine ⟨Nat.log 2 d, Nat.log_mono_right ((Nat.div_le_self j M).trans hj), ?_, ?_⟩
  · simpa [Nat.mul_comm] using hlow
  · simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hupp

private lemma dyadic_count_bound {n K : ℕ} (hn : 3 ≤ n) (hK : K = (3 * n).choose 3) :
    ((Nat.log 2 K : ℕ) : ℝ) ≤ (6 / log 2) * log n := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hK₀ : 0 < K := hK ▸ Nat.choose_pos (by omega)
  have hpow := Nat.pow_log_le_self 2 hK₀.ne'
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk : K ≤ (3 * n) ^ 3 := hK ▸ Nat.choose_le_pow (3 * n) 3
  have h : (2 : ℝ) ^ (Nat.log 2 K) ≤ (3 * (n : ℝ)) ^ 3 := by exact_mod_cast hpow.trans hk
  have he := log_le_log (by positivity) h
  rw [log_pow, log_pow, log_mul (by norm_num : (3 : ℝ) ≠ 0) hn₀.ne', Nat.cast_ofNat] at he
  have hh := log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hn : (3 : ℝ) ≤ n)
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]; linarith

-- A fixed small lower factor works for all layers simultaneously; the exponent at the last
-- layer is only slightly better than one per vertex, so only a logarithmic grid is charged.
open Classical in
/-- **Minimum degree throughout the upper-threshold process.** For each $\varepsilon>0$ there is
$c>0$ such that, for every feasible sequence of positive terminal sizes $M$ eventually at least
$(1+\varepsilon)n\log n$, the probability of a vertex of degree less than $c|H|/n$ at any
prefix tends to zero. The starting graph comprises all triples on $3n$ vertices and edge
deletions are uniformly ordered without replacement down to size $M$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, (129)–(130))][kahn2023shamir]. -/
lemma process_min_degree {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ → ℕ,
    (∀ᶠ n : ℕ in atTop, 0 < M n ∧ (1 + ε) * n * log n ≤ M n ∧ M n ≤ (3 * n).choose 3) →
    Tendsto (fun n : ℕ => let V := (univ : Finset (Fin (3 * n)))
      let K := V.powersetCard 3
      let T := K.card - M n
      let F := deletionPaths K T
      ((F.filter (fun w => ∃ s ≤ T, ∃ v : Fin (3 * n), let H := remaining K (w.take s)
        (degreeOf H {v} : ℝ) < c * (H.card / (n : ℝ)))).card : ℝ) / F.card) atTop (𝓝 0) := by
  classical
  obtain ⟨c, hc, hTail⟩ := low_degree_tail hε
  refine ⟨c / 2, by positivity, ?_⟩
  intro M hM
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => log n / (n : ℝ) ^ (ε / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (isLittleO_log_rpow_atTop (by linarith : 0 < ε / 2)).tendsto_div_nhds_zero.comp hnat
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < ε / 2)).comp hnat
  let k := 6 / log 2
  have hlim : Tendsto (fun n : ℕ => 3 * (k * (log n / (n : ℝ) ^ (ε / 2)) + n ^ (-(ε / 2))))
      atTop (𝓝 0) := by simpa using (((hsmall.const_mul k).add hpow).const_mul 3)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) _ hlim
  filter_upwards [hM, hTail, eventually_ge_atTop 3] with n hM hTail hn
  let V := (univ : Finset (Fin (3 * n)))
  let K := V.powersetCard 3
  let T := K.card - M n
  let F := deletionPaths K T
  let I := range (Nat.log 2 K.card + 1) ×ˢ V
  let grid := fun i : ℕ => M n * 2 ^ i
  let B := fun z : ℕ × Fin (3 * n) => if grid z.1 ≤ K.card then
    F.filter (fun w => (degreeOf (remaining K (w.take (K.card - grid z.1))) {z.2} : ℝ) <
      c * (grid z.1 / (n : ℝ))) else ∅
  let bad := F.filter (fun w => ∃ s ≤ T, ∃ v : Fin (3 * n), let H := remaining K (w.take s)
    (degreeOf H {v} : ℝ) < c / 2 * (H.card / (n : ℝ)))
  have hK : K.card = (3 * n).choose 3 := by simp [K, V]
  obtain ⟨hm₀, hms, hmK⟩ := hM
  have hmK' : M n ≤ K.card := hK ▸ hmK
  have hFK : 0 < F.card := by
    rw [show F = _ from rfl, count_deletionPaths]
    exact Nat.descFactorial_pos.mpr (Nat.sub_le ..)
  have hF : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFK
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcover : bad ⊆ I.biUnion B := by
    intro w hw
    obtain ⟨hwF, s, hs, v, hl⟩ := mem_filter.mp hw
    let H := remaining K (w.take s)
    have hsize : H.card + s = K.card := size_remaining K (w.take s) (prefix_valid K w hwF hs)
    obtain ⟨i, hi, hlow, hupp⟩ := dyadic_below hm₀ (show M n ≤ H.card by dsimp [T] at hs; omega)
      (show H.card ≤ K.card by omega)
    have hg : grid i ≤ K.card := by exact hlow.trans (Nat.le.intro hsize)
    have hst : s ≤ K.card - grid i := by change grid i ≤ H.card at hlow; omega
    have hsub := prefix_subset K w hst
    have hdeg : degreeOf (remaining K (w.take (K.card - grid i))) {v} ≤ degreeOf H {v} :=
      card_le_card (filter_subset_filter _ hsub)
    refine mem_biUnion.mpr ⟨(i, v), mem_product.mpr ⟨by simpa using hi, mem_univ _⟩, ?_⟩
    simp only [B, ite_eq_left hg]
    apply mem_filter.mpr ⟨hwF, ?_⟩
    apply (Nat.cast_le.mpr hdeg).trans_lt
    change (degreeOf H {v} : ℝ) < c / 2 * (H.card / (n : ℝ)) at hl
    apply hl.trans_le
    have hq : (H.card : ℝ) ≤ 2 * grid i := by exact_mod_cast hupp.le
    have ht := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq hn₀.le) hc.le
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  have hb (z : ℕ × Fin (3 * n)) (hz : z ∈ I) :
      ((B z).card : ℝ) / F.card ≤ (n : ℝ) ^ (-(1 + ε / 2)) := by
    by_cases hg : grid z.1 ≤ K.card
    swap
    · simp [B, hg, Real.rpow_nonneg hn₀.le]
    have hmg : M n ≤ grid z.1 := Nat.le_mul_of_pos_right (M n) (by positivity)
    let s := K.card - grid z.1
    have hs : s ≤ T := Nat.sub_le_sub_left hmg _
    let P := fun H => (degreeOf H {z.2} : ℝ) < c * (grid z.1 / (n : ℝ))
    have he := (prefix_probability K hs (Nat.sub_le ..) (fun w => P (remaining K w))).trans
      (endpoint_probability K (show grid z.1 + s = K.card from Nat.add_sub_of_le hg) P)
    simp only [B, ite_eq_left hg]
    exact he.trans_le (hTail (grid z.1) (hms.trans (Nat.cast_le.mpr hmg)) (hg.trans_eq hK) z.2)
  have hcard := (card_le_card hcover).trans card_biUnion_le
  have hnum : (bad.card : ℝ) / F.card ≤ ∑ z ∈ I, ((B z).card : ℝ) / F.card := by
    rw [← sum_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hF.le
  apply (hnum.trans (sum_le_sum hb)).trans
  have hi : I.card = (Nat.log 2 K.card + 1) * (3 * n) := by simp [I, V]
  rw [sum_const, nsmul_eq_mul, hi, Nat.cast_mul, Nat.cast_add_one, Nat.cast_mul, Nat.cast_ofNat]
  have hl := dyadic_count_bound hn hK
  have he : (n : ℝ) * n ^ (-(1 + ε / 2)) = n ^ (-(ε / 2)) := by
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← rpow_add hn₀]; congr 1; ring
  have hp := mul_le_mul_of_nonneg_right (add_le_add_right hl 1) (rpow_nonneg hn₀.le (-(ε / 2)))
  have hsplit : log n / (n : ℝ) ^ (ε / 2) = log n * (n : ℝ) ^ (-(ε / 2)) := by
    rw [rpow_neg hn₀.le, div_eq_mul_inv]
  rw [hsplit]
  change ((Nat.log 2 K.card : ℕ) + 1 : ℝ) * (3 * n) * (n : ℝ) ^ (-(1 + ε / 2)) ≤ _
  calc
    _ = 3 * ((1 + ((Nat.log 2 K.card : ℕ) : ℝ)) * (n * (n : ℝ) ^ (-(1 + ε / 2)))) := by ring
    _ ≤ 3 * ((1 + k * log n) * (n : ℝ) ^ (-(ε / 2))) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _ := by ring

end

/-! ## Upper bounds for degrees and codegrees throughout the deletion process -/

section
open Finset Real Filter Topology

open Classical in
/-- **Transferring rare events through all triple-system layers.** Let $n\geq28$ and let $M$ be
any feasible terminal size for the complete triple system on $3n$ vertices. Test at most $n^3$
conditions, each of which fails with probability at most $n^{-8}$ in every uniform layer of size
between $M$ and $\binom{3n}{3}$. Then the probability of a failure on any proper prefix of the
uniform deletion path down to $M$ is at most $1/n$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, proof of (20))][kahn2023shamir];
the finite powers are derived here. -/
lemma rare_layer_tests {ι : Type*} {n M : ℕ} (hn : 28 ≤ n) (hM : M ≤ (3 * n).choose 3)
    (I : Finset ι) (hI : I.card ≤ n ^ 3) (P : ι → ℕ → Finset (Edge n) → Prop)
    (h : ∀ m, M ≤ m → m ≤ (3 * n).choose 3 → ∀ i ∈ I,
      let L := ((univ : Finset (Vertex n)).powersetCard 3).powersetCard m
      ((L.filter (P i m)).card : ℝ) / L.card ≤ (n : ℝ) ^ (-(8 : ℝ))) :
    regularityFailure n M (fun H => ∀ i ∈ I, ¬P i H.card H) ≤ 1 / n := by
  classical
  let K := (univ : Finset (Vertex n)).powersetCard 3
  let T := K.card - M
  let F := deletionPaths K T
  have hK : K.card = (3 * n).choose 3 := by simp [K]
  have hMT : K.card - T = M := by dsimp [T]; omega
  have hu := path_layer_union K (show T ≤ K.card from Nat.sub_le ..) I P
    (fun m hm h' i hi => h m (hMT ▸ hm) (h'.trans_eq hK) i hi)
  apply le_trans _ (hu.trans ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    simp only [mem_filter] at hw ⊢
    obtain ⟨hw, s, hs, hbad⟩ := hw
    push Not at hbad
    exact ⟨hw, s, hs.le, hbad⟩
  · have ht : T + 1 ≤ n ^ 4 := by
      have h₁ := (Nat.sub_le K.card M).trans (hK ▸ Nat.choose_le_pow (3 * n) 3)
      have h₂ : 28 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hn
      have hp : 0 < n ^ 3 := pow_pos (by omega) _
      change K.card - M + 1 ≤ n ^ 4
      nlinarith only [h₁, h₂, hp]
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have ht' : (T + 1 : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast ht
    have hi' : (I.card : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hI
    calc
      _ ≤ (n : ℝ) ^ 4 * n ^ 3 * n ^ (-(8 : ℝ)) := mul_le_mul_of_nonneg_right
        (mul_le_mul ht' hi' (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 1 / n := by
        rw [rpow_neg hn₀.le, show (n : ℝ) ^ (8 : ℝ) = (n : ℝ) ^ (8 : ℕ) from rpow_natCast ..]
        field_simp

/-- **Maximum degree throughout the upper-threshold process.** For $n\geq28$ and feasible
$M\geq n\log n$, start with all triples on $3n$ vertices and delete edges in uniform order to
size $M$. The probability that some proper prefix has a vertex of degree at least
$(e+8)|H|/n$ is at most $1/n$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, (55), (129))][kahn2023shamir]. -/
lemma process_max_degree {n M : ℕ} (hn : 28 ≤ n) (hM : M ≤ (3 * n).choose 3)
    (hlog : n * log n ≤ M) : regularityFailure n M (fun H => ∀ v : Vertex n,
      (degreeOf H {v} : ℝ) < (exp 1 + 8) * (H.card / (n : ℝ))) ≤ 1 / n := by
  let P := fun (v : Vertex n) (m : ℕ) (H : Finset (Edge n)) =>
    (exp 1 + 8) * (m / (n : ℝ)) ≤ (degreeOf H {v} : ℝ)
  have hI : (univ : Finset (Vertex n)).card ≤ n ^ 3 := by
    simp only [card_univ, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left n hn, Nat.mul_le_mul_left (n ^ 2) hn]
  have h := rare_layer_tests hn hM univ hI P (fun m hm hk v _ =>
    high_degree_tail (b := 8) (by norm_num) (by omega) (hlog.trans (Nat.cast_le.mpr hm)) hk v)
  simpa only [P, mem_univ, forall_const, not_le] using h

/-- **Maximum pair codegree throughout the upper-threshold process.** Fix $d>0$. For all
sufficiently large $n$ and every feasible terminal size $M\geq n\log n$, the probability that a
pair of distinct vertices has codegree at least $d|H|/n$ at any proper deletion prefix is at most
$1/n$. The bound is simultaneous over all pairs and all prefix times on the same random path.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, (56), (129))][kahn2023shamir]. -/
lemma process_max_codegree {d : ℝ} (hd : 0 < d) : ∀ᶠ n : ℕ in atTop, ∀ M : ℕ,
    M ≤ (3 * n).choose 3 → n * log n ≤ M → regularityFailure n M (fun H =>
      ∀ Q ∈ (univ : Finset (Vertex n)).powersetCard 2,
        (degreeOf H Q : ℝ) < d * (H.card / (n : ℝ))) ≤ 1 / n := by
  filter_upwards [eventually_ge_atTop 28, high_codegree_tail hd (by norm_num : (0 : ℝ) < 8)]
    with n hn htail
  intro M hM hlog
  let I := (univ : Finset (Vertex n)).powersetCard 2
  have hI : I.card ≤ n ^ 3 := by
    have h₁ := Nat.choose_le_pow (3 * n) 2
    have h₂ := Nat.mul_le_mul_right (n ^ 2) hn
    simp only [I, card_powersetCard, card_univ, Fintype.card_fin]
    nlinarith only [h₁, h₂, Nat.zero_le (n ^ 2)]
  let P := fun (Q : Finset (Vertex n)) (m : ℕ) (H : Finset (Edge n)) =>
    d * (m / (n : ℝ)) ≤ (degreeOf H Q : ℝ)
  have h := rare_layer_tests hn hM I hI P (fun m hm hk Q hQ =>
    htail m (hlog.trans (Nat.cast_le.mpr hm)) hk Q (mem_powersetCard.mp hQ).2)
  simpa only [P, not_le] using h

end

end MathlibExt.Combinatorics.Shamir
