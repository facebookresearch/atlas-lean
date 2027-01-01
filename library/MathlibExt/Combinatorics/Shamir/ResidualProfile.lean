/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Shamir.Benchmark
public import MathlibExt.Combinatorics.Shamir.DegreeRegularity
public import MathlibExt.Combinatorics.Shamir.WeightStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inheritance of entropy and codegree bounds -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Stability after deleting a triple of large weight -/

section
open Finset Real

-- Deleting one block can increase mean degree only by the factor lost from the vertex count.
private lemma residual_log_degree {n m m' : ℕ} (hn : 0 < n) (hm' : 0 < m')
    (hle : m' ≤ m) (hD : (1 : ℝ) ≤ m / ((n : ℝ) + 1)) :
    n * log (m' / (n : ℝ)) ≤ ((n : ℝ) + 1) * log (m / ((n : ℝ) + 1)) + 1 := by
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (hm'.trans_le hle)
  have hratio : (m : ℝ) / n = (m / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / n) := by field_simp
  have h₁ := log_le_log (div_pos (Nat.cast_pos.mpr hm') hn₀)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hn₀.le)
  rw [hratio, log_mul (by positivity) (by positivity)] at h₁
  have h₂ := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < n + 1) hn₀)
  have h₃ : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
  rw [h₃] at h₂
  have h₄ := mul_le_mul_of_nonneg_left h₂ hn₀.le
  rw [mul_one_div, div_self hn₀.ne'] at h₄
  linarith only [mul_le_mul_of_nonneg_left h₁ hn₀.le, h₄, log_nonneg hD]

/- **Residual logarithmic benchmark.** For $n>0$ let $H$ be an edge family on the ground set $V$,
let $Z$ be a deletion set, and let $G$ consist of the edges disjoint from $Z$, assumed nonempty.
Suppose $D=|H|/(n+1)\geq1$, $\log\Phi(H)\geq(n+1)\log D-2(n+1)-a$, and
$\log\Phi(G)\geq\log\Phi(H)-b$, where matchings of $G$ cover $V\setminus Z$. Then
$\log\Phi(G)\geq n\log(|G|/n)-2n-(a+b+3)$. Zero matching counts use $\log 0=0$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (88)–(89))][kahn2023shamir]. -/
private lemma heavy_residual_benchmark {α : Type*} [DecidableEq α] (V : Finset α) {n : ℕ}
    (hn : 0 < n)
    (H : Finset (Finset α)) (Z : Finset α) (hres : (survivingEdges H Z).Nonempty)
    (hD : (1 : ℝ) ≤ H.card / ((n : ℝ) + 1)) (a b : ℝ)
    (hA : ((n : ℝ) + 1) * log (H.card / ((n : ℝ) + 1)) - 2 * (n + 1) - a ≤
      log (matchings V H).card)
    (hw : log (matchings V H).card - b ≤ log (matchWeight V H Z)) :
    n * log ((survivingEdges H Z).card / (n : ℝ)) - 2 * n - (a + b + 3) ≤
      log (matchings (V \ Z) (survivingEdges H Z)).card := by
  have h := residual_log_degree hn (card_pos.mpr hres) (card_filter_le ..) hD
  change _ ≤ log (matchWeight V H Z)
  linarith only [h, hA, hw]

end

/-! ## Stability hypotheses shared by the original and induced triple systems -/

section
open Finset Real Filter Topology

/-- **Profile for the forward sampling argument.** A triple system $H$ on a finite ground set
$V$ of size $3n$ has this profile if it has a perfect matching, its log matching count is at
least $n\log D-2n-na$, every vertex degree on $V$ is at most $CD$, and every pair codegree is
at most $rD$, where $D=|H|/n$. The edge family must consist only of triples in $V$. Division
by zero and $\log 0$ are defined as zero. No minimum-degree hypothesis is part of the profile.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Sections 8–9, (76), (88)–(89))][kahn2023shamir];
the finite profile collects only the upper bounds needed here. -/
@[expose] def weightProfile {α : Type*} [DecidableEq α] (V : Finset α) (n : ℕ)
    (H : Finset (Finset α)) (a r C : ℝ) : Prop :=
  let D := H.card / (n : ℝ)
  V.card = 3 * n ∧ H ⊆ V.powersetCard 3 ∧ (matchings V H).Nonempty ∧
  n * log D - 2 * n - n * a ≤ log (matchings V H).card ∧
  (∀ x ∈ V, (degreeOf H {x} : ℝ) ≤ C * D) ∧
  ∀ Q : Finset α, Q.card = 2 → (degreeOf H Q : ℝ) ≤ r * D

/- **Loss of edges after removing a vertex set.** For any finite edge family $H$ and any
finite vertex set $Z$, the number of edges meeting $Z$ is at most the sum of the vertex degrees
on $Z$. In particular the original size is bounded by this sum plus the number of surviving edges.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 5, (57))][kahn2023shamir]. -/
private lemma edge_count_after_vertices {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (Z : Finset α) :
    H.card ≤ (survivingEdges H Z).card + ∑ x ∈ Z, degreeOf H {x} := by
  classical
  let A := fun x => H.filter (x ∈ ·)
  have he : H.filter (fun e => ¬Disjoint e Z) = Z.biUnion A := by
    ext e
    simp only [A, mem_filter, mem_biUnion, not_disjoint_iff]
    tauto
  have hc := card_filter_add_card_filter_not (s := H) (fun e => Disjoint e Z)
  rw [he] at hc
  have hsum : (Z.biUnion A).card ≤ ∑ x ∈ Z, degreeOf H {x} := by
    simpa only [degreeOf, singleton_subset_iff, A] using (card_biUnion_le (s := Z) (t := A))
  exact hc ▸ Nat.add_le_add_left hsum _

/-- **Inheritance of the forward profile.** Suppose $H$ has the profile with parameters $(a,r,C)$
on $3(k+1)$ vertices, $k>0$, $r,C\geq0$, $6C\le k+1$, and $D=|H|/(k+1)\ge1$. Remove a triple
$Z$ of weight at least $e^{-b}\Phi(H)$. At least half the edges survive, and the residual system
on $3k$ vertices has the profile with parameters $(((k+1)a+b+3)/k,2r,2C)$. The same conclusion
holds for every triple meeting the stated cutoff.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Sections 5 and 9, (57),
(88)–(89))][kahn2023shamir]; the finite parameter losses are derived here. -/
lemma profile_after_triple {α : Type*} [DecidableEq α] (V : Finset α) {k : ℕ} (hk : 0 < k)
    (H : Finset (Finset α)) {a r C : ℝ} (h : weightProfile V (k + 1) H a r C)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hbig : 6 * C ≤ (k : ℝ) + 1)
    (hD : 1 ≤ H.card / ((k : ℝ) + 1)) {Z : Finset α} (hZ : Z ∈ V.powersetCard 3) (b : ℝ)
    (hw : (matchings V H).card * exp (-b) ≤ (matchWeight V H Z : ℝ)) :
    let G := survivingEdges H Z
    (H.card : ℝ) ≤ 2 * G.card ∧
      weightProfile (V \ Z) k G ((((k : ℝ) + 1) * a + b + 3) / k) (2 * r) (2 * C) := by
  obtain ⟨hV, hH, hΦ, hA, hmax, hcodeg⟩ := h
  simp only [Nat.cast_succ] at hA hmax hcodeg
  let G := survivingEdges H Z
  let W := V \ Z
  let D := H.card / ((k : ℝ) + 1)
  have hn₀ : 0 < (k : ℝ) + 1 := by positivity
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm : (H.card : ℝ) = ((k : ℝ) + 1) * D := by dsimp only [D]; field_simp
  have hdeg := sum_le_sum (s := Z) (fun x hx => hmax x ((mem_powersetCard.mp hZ).1 hx))
  rw [sum_const, (mem_powersetCard.mp hZ).2, nsmul_eq_mul, Nat.cast_ofNat] at hdeg
  have hh : (H.card : ℝ) ≤ G.card + (∑ x ∈ Z, (degreeOf H {x} : ℝ)) := by
    exact_mod_cast edge_count_after_vertices H Z
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hhalf : (H.card : ℝ) ≤ 2 * G.card := by
    change _ ≤ 3 * (C * D) at hdeg
    linarith only [hh, hdeg, mul_le_mul_of_nonneg_right hbig hD₀, hm]
  have hnon : G.Nonempty := by
    have hp : 0 < (H.card : ℝ) := hm ▸ mul_pos hn₀ (zero_lt_one.trans_le hD)
    exact card_pos.mp (Nat.cast_pos.mp (by linarith : 0 < (G.card : ℝ)))
  have hΦ₀ : (0 : ℝ) < (matchings V H).card := Nat.cast_pos.mpr (card_pos.mpr hΦ)
  have hres := (mul_pos hΦ₀ (exp_pos (-b))).trans_le hw
  have hlog := log_le_log (mul_pos hΦ₀ (exp_pos (-b))) hw
  rw [log_mul hΦ₀.ne' (exp_pos _).ne', log_exp] at hlog
  have hbench := heavy_residual_benchmark V hk H Z hnon hD (((k : ℝ) + 1) * a) b hA (by
    linarith only [hlog])
  have hGsub : G ⊆ W.powersetCard 3 := by
    intro e he
    obtain ⟨hh, hd⟩ := mem_filter.mp he
    obtain ⟨hV', h₃⟩ := mem_powersetCard.mp (hH hh)
    exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hV', hd⟩, h₃⟩
  have hD' : D ≤ 2 * (G.card / (k : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hk₀]
    linarith only [hhalf, hm, hD₀]
  have sub (Q : Finset α) : degreeOf G Q ≤ degreeOf H Q :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  refine ⟨hhalf, ?_, hGsub, card_pos.mp (Nat.cast_pos.mp hres), ?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset (mem_powersetCard.mp hZ).1, (mem_powersetCard.mp hZ).2, hV]; omega
  · have hcancel : (k : ℝ) * ((((k : ℝ) + 1) * a + b + 3) / k) = (k + 1) * a + b + 3 := by
      field_simp
    simpa only [hcancel] using hbench
  · intro x hx
    apply (Nat.cast_le.mpr (sub {x})).trans
    apply (hmax x (mem_sdiff.mp hx).1).trans
    linarith only [mul_le_mul_of_nonneg_left hD' hC]
  · intro Q hq
    apply (Nat.cast_le.mpr (sub Q)).trans
    apply (hcodeg Q hq).trans
    linarith only [mul_le_mul_of_nonneg_left hD' hr]

/-- **Deviation of the distribution of present-edge weights.** In a nonempty profiled family
of triples on $3n$ vertices with $n>0$ and $r\ge0$, normalize each present-edge weight by
$n\Phi(H)$ and subtract the uniform mass $1/|H|$. The square of the sum of absolute deviations
is at most $2(\pi+3)(a+(\pi+2+2\log n)/n)+2(\pi+2)(e^{\pi+3}-1)\sqrt{3r}$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 8, (76)–(79))][kahn2023shamir];
the bound with explicit constants is derived here. -/
lemma profile_gap_bound {α : Type*} [DecidableEq α] (V : Finset α) {n : ℕ} (hn : 0 < n)
    (H : Finset (Finset α)) (hne : H.Nonempty) {a r C : ℝ} (hr : 0 ≤ r)
    (h : weightProfile V n H a r C) :
    (∑ e ∈ H, |(matchWeight V H e : ℝ) / (n * (matchings V H).card : ℝ) - (H.card : ℝ)⁻¹|) ^ 2 ≤
      2 * ((π + 3) * (a + (π + 2 + 2 * log n) / n) +
        (π + 2) * (exp (π + 3) - 1) * √(3 * r)) := by
  obtain ⟨hV, hH, hΦ, hA, _, hdeg⟩ := h
  let κ := ⌊r * (H.card / (n : ℝ))⌋₊
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hk (Q : Finset α) (hq : Q.card = 2) : (H.filter (Q ⊆ ·)).card ≤ κ :=
    Nat.le_floor (hdeg Q hq)
  have h₁ := edge_stability_on V hn hV H hH hne hΦ κ hk a hA
  apply h₁.trans
  have hf : (κ : ℝ) ≤ r * (H.card / (n : ℝ)) := Nat.floor_le (by positivity)
  have h₂ : 3 * n * (κ : ℝ) / H.card ≤ 3 * r := by
    rw [div_le_iff₀ hpos]
    have ht := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 3 * (n : ℝ))
    convert ht using 1
    field_simp
  have hc : 0 ≤ (π + 2) * (exp (π + 3) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_exp (by positivity)))
  linarith only [mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₂) hc]

/-- **From count and regularity to a weight profile.** At any nonempty feasible layer on $3n$
vertices, $n>0$, suppose a triple system satisfies the drift-corrected count event with additive
loss $l$, and degree regularity with parameters $c,C,r$. Then it meets the weight profile with
parameters $l/n,r,C$. In particular no new count or entropy assumption is needed on the original
graph in order to inherit the forward profile on residual systems.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Sections 5 and 8, (53)–(56),
(76))][kahn2023shamir]. -/
lemma profile_of_count {n : ℕ} (hn : 0 < n) (H : Finset (Edge n)) (hne : H.Nonempty)
    (hH : H ⊆ (univ : Finset (Vertex n)).powersetCard 3) {c C r l : ℝ}
    (hR : degreeRegularity n c C r H)
    (hA : countEvent univ n ((univ : Finset (Vertex n)).powersetCard 3) H l) :
    weightProfile univ n H (l / n) r C := by
  obtain ⟨_, hmax, hp, _⟩ := hR
  obtain ⟨hΦ, hc⟩ := hA
  have hK : ((univ : Finset (Vertex n)).powersetCard 3).card = (3 * n).choose 3 := by simp
  rw [hK] at hc
  have hb := entropy_benchmark_of_deletion hn univ (by simp) H hH hne l hc
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨by simp, hH, hΦ, ?_, fun v _ => (hmax v).le, fun Q hq => ?_⟩
  · rwa [show (n : ℝ) * (l / n) = l by field_simp]
  · exact (hp Q (mem_powersetCard.mpr ⟨subset_univ _, hq⟩)).le

end

end MathlibExt.Combinatorics.Shamir
