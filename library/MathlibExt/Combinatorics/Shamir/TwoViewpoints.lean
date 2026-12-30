/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.Shamir.Conditioning
public import MathlibExt.Combinatorics.Shamir.ForwardRetention
public import MathlibExt.Combinatorics.Shamir.Matchings
public import MathlibExt.Combinatorics.Shamir.Sampling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Typicality of weights among present and absent triples -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Aggregating forward retention tests on one deletion sample -/

section
open Finset

open Classical in
private lemma transpose_count {α β : Type*} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [∀ x y, Decidable (R x y)] :
    ∑ x ∈ X, ((Y.filter (R x)).card : ℝ) = ∑ y ∈ Y, ((X.filter (fun x => R x y)).card : ℝ) := by
  classical
  exact_mod_cast sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := Y) R

open Classical in
private lemma large_count {α : Type*} (X : Finset α) (f : α → ℝ) (hf : ∀ x ∈ X, 0 ≤ f x)
    {h : ℝ} : ((X.filter (fun x => h < f x)).card : ℝ) * h ≤ ∑ x ∈ X, f x := by
  classical
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans (sum_le_sum (fun x hx => (mem_filter.mp hx).2.le))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ X) (fun x hx _ => hf x hx)

open Classical in
/- **Separation of sampled and unseen objects.** Let $D$ be a uniform $(s+1)$-subset of a
nonempty finite population $H$. Among the unseen objects in a nonempty set $U$, at least the
fraction $2h$ are initially marked. Let an arbitrary test classify objects as outside an
interval after seeing $D$. For each initially marked unseen object the chance of falling inside
is at most $p$. For each object in $H$, except for a fraction at most $p$, the chance of being
outside conditional on inclusion in $D$ is at most $p$. If $h>0$ and $p\ge0$, the probability
that fewer than $h|U|$ unseen objects are outside or more than $h(s+1)/8$ sampled objects are
outside is at most $17p/h$. The bound is expressed as a count and holds for empty layers as well.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (95)–(99))][kahn2023shamir];
the finite first-moment constants are derived here. -/
private lemma forward_aggregate {α : Type*} [DecidableEq α] (H U bad marked : Finset α) (s : ℕ)
    (hH : H.Nonempty) (hU : U.Nonempty) (hb : bad ⊆ H) (hmark : marked ⊆ U)
    (outside : Finset α → α → Prop) [∀ T x, Decidable (outside T x)]
    {h p : ℝ} (hh : 0 < h) (hp : 0 ≤ p)
    (hbad : (bad.card : ℝ) ≤ p * H.card) (hmany : 2 * h * U.card ≤ (marked.card : ℝ))
    (hin : ∀ x ∈ H, x ∉ bad → (((H.powersetCard (s + 1)).filter
      (fun T => x ∈ T ∧ outside T x)).card : ℝ) ≤ p * ((H.erase x).powersetCard s).card)
    (hout : ∀ x ∈ marked, (((H.powersetCard (s + 1)).filter
      (fun T => ¬outside T x)).card : ℝ) ≤ p * (H.powersetCard (s + 1)).card) :
    let E := H.powersetCard (s + 1)
    ((E.filter (fun T => ¬(h * U.card ≤ ((U.filter (outside T)).card : ℝ) ∧
      ((T.filter (outside T)).card : ℝ) ≤ h * (s + 1) / 8))).card : ℝ) ≤
      (17 * p / h) * E.card := by
  classical
  let E := H.powersetCard (s + 1)
  let O := fun T : Finset α => ((T.filter (outside T)).card : ℝ)
  let I := fun T : Finset α => ((marked.filter (fun x => ¬outside T x)).card : ℝ)
  let c := ((H.card - 1).choose s : ℝ)
  have hc (x : α) (hx : x ∈ H) : (((H.erase x).powersetCard s).card : ℝ) = c := by
    rw [card_powersetCard, card_erase_of_mem hx]
  obtain ⟨x₀, hx₀⟩ := hH
  have hfreq := distinguished_frequency H hx₀ (s := s)
  rw [hc x₀ hx₀] at hfreq
  change c * H.card = (s + 1 : ℝ) * E.card at hfreq
  have ho : (∑ T ∈ E, O T) ≤ (2 * p) * ((s + 1 : ℝ) * E.card) := by
    let P := fun T x => x ∈ T ∧ outside T x
    have ht (T : Finset α) (hT : T ∈ E) : T.filter (outside T) = H.filter (P T) := by
      ext x
      simp only [P, mem_filter]
      exact ⟨fun z => ⟨(mem_powersetCard.mp hT).1 z.1, z⟩, And.right⟩
    have he (T : Finset α) (hT : T ∈ E) : O T = ((H.filter (P T)).card : ℝ) := by
      change ((T.filter (outside T)).card : ℝ) = _
      rw [ht T hT]
    rw [sum_congr rfl he, transpose_count E H P]
    have hub (x : α) (hx : x ∈ H) : ((E.filter (fun T => P T x)).card : ℝ) ≤
        p * c + (if x ∈ bad then c else 0) := by
      by_cases hb' : x ∈ bad
      · rw [ite_eq_left hb']
        have hcnt := distinguished_count H hx s (fun T => outside T x)
        have hu := (Nat.cast_le (α := ℝ)).mpr (hcnt.trans_le (card_filter_le ..))
        rw [hc x hx] at hu
        exact hu.trans (le_add_of_nonneg_left (mul_nonneg hp (Nat.cast_nonneg _)))
      · simpa only [ite_eq_right hb', add_zero, hc x hx] using hin x hx hb'
    apply (sum_le_sum hub).trans
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hs : H.filter (· ∈ bad) = bad := by
      ext x
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hx => hb hx)
    rw [hs]
    have hnon : 0 ≤ c := Nat.cast_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right hbad hnon, congrArg (fun v : ℝ => p * v) hfreq]
  have hi : (∑ T ∈ E, I T) ≤ p * U.card * E.card := by
    rw [show (∑ T ∈ E, I T) = _ from transpose_count E marked (fun T x => ¬outside T x)]
    apply (sum_le_sum hout).trans
    rw [sum_const, nsmul_eq_mul]
    have hs := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hmark))
      (mul_nonneg hp (Nat.cast_nonneg (α := ℝ) E.card))
    linarith only [hs]
  let Bi := E.filter (fun T => h * U.card < I T)
  let Bo := E.filter (fun T => h * (s + 1) / 8 < O T)
  have hsi := (large_count E I (h := h * (U.card : ℝ)) (fun _ _ => Nat.cast_nonneg _)).trans hi
  have hso := (large_count E O (h := h * (s + 1 : ℝ) / 8) (fun _ _ => Nat.cast_nonneg _)).trans ho
  have hu₀ : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hU)
  have ht₀ : 0 < (s : ℝ) + 1 := by positivity
  have hbi : (Bi.card : ℝ) * h ≤ p * E.card := by
    apply le_of_mul_le_mul_right (a := (U.card : ℝ)) _ hu₀
    change (Bi.card : ℝ) * (h * U.card) ≤ _ at hsi
    linarith only [hsi]
  have hbo : (Bo.card : ℝ) * h ≤ 16 * p * E.card := by
    apply le_of_mul_le_mul_right (a := (s : ℝ) + 1) _ ht₀
    change (Bo.card : ℝ) * (h * (s + 1) / 8) ≤ _ at hso
    linarith only [hso]
  let B := E.filter (fun T => ¬(h * U.card ≤ ((U.filter (outside T)).card : ℝ) ∧
    ((T.filter (outside T)).card : ℝ) ≤ h * (s + 1) / 8))
  have hcover : B ⊆ Bi ∪ Bo := by
    intro T hT
    obtain ⟨hT, hnot⟩ := mem_filter.mp hT
    by_cases houter : h * U.card ≤ ((U.filter (outside T)).card : ℝ)
    · exact mem_union_right _ (mem_filter.mpr ⟨hT, lt_of_not_ge (fun he => hnot ⟨houter, he⟩)⟩)
    · apply mem_union_left _ (mem_filter.mpr ⟨hT, ?_⟩)
      have hcnt := card_filter_add_card_filter_not (s := marked) (outside T)
      have h₁ := card_le_card (filter_subset_filter (outside T) hmark)
      have hadd : ((marked.filter (outside T)).card : ℝ) + I T = marked.card := by
        dsimp only [I]
        exact_mod_cast hcnt
      linarith only [hadd, hmany, lt_of_not_ge houter, Nat.cast_le (α := ℝ).mpr h₁]
  have hcnt := (card_le_card hcover).trans (card_union_le ..)
  have hcnt' : (B.card : ℝ) ≤ Bi.card + Bo.card := by exact_mod_cast hcnt
  change (B.card : ℝ) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_right hcnt' hh.le, hbi, hbo]

end

/-! ## Separation of the deleted and unseen matching weights -/

section
universe u

open Finset Real Filter Topology

/-- **Atypical matching weight.** For a candidate triple $Z$, write $w=\Phi(H-Z)$ and
$M=n\Phi(H)/|H|$, with division by zero interpreted as zero. At tolerance $h$ this predicate
means $|w-M|>hM$. It applies whether or not $Z$ belongs to $H$.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Sections 6 and 9, (62), (82))][kahn2023shamir]. -/
@[expose] def weightOutlier {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
    (n : ℕ) (h : ℝ) (Z : Finset α) : Prop :=
  h * referenceWeight V H n < |(matchWeight V H Z : ℝ) - referenceWeight V H n|

open Classical in
/- **Typical weights of present edges.** For any positive error size $h$ and positive exceptional
fraction $p$, in every sufficiently large profiled system with at least one edge, at most the
fraction $p$ of its present edges have atypical weight at tolerance $h$. The profile's entropy
loss and nonnegative relative codegree bound must tend to zero. The cutoff is uniform in the
vertex labels and the maximum-degree factor.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 8, Lemma 6.1)][kahn2023shamir]. -/
private lemma typical_present {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0))
    (hr₀ : ∀ n, 0 ≤ r n) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type u) [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
      (C : ℝ), H.Nonempty → weightProfile V n H (a n) (r n) C →
      ((H.filter (weightOutlier V H n h)).card : ℝ) ≤ p * H.card := by
  classical
  filter_upwards [(profileError_tendsto ha hr).eventually_le_const (mul_pos hh hp),
    eventually_ge_atTop 1] with n hgap hn
  intro α inst V H C hH hprof
  let M := referenceWeight V H n
  let F := H.filter (weightOutlier V H n h)
  let L := (n : ℝ) * (matchings V H).card
  let g := fun Z => |(matchWeight V H Z : ℝ) / L - (H.card : ℝ)⁻¹|
  have hm : (0 : ℝ) < H.card := Nat.cast_pos.mpr (card_pos.mpr hH)
  have hL : 0 < L := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (card_pos.mpr hprof.2.2.1))
  have hM : M = L / H.card := by simp only [M, L, referenceWeight, mul_comm]
  have hg : (∑ Z ∈ H, g Z) ≤ profileError n (a n) (r n) :=
    le_sqrt_of_sq_le (profile_gap_bound V hn H hH (hr₀ _) hprof)
  have hs (Z : Finset α) (hZ : Z ∈ F) : h / (H.card : ℝ) ≤ g Z := by
    have hz := (mem_filter.mp hZ).2
    change h * M < |(matchWeight V H Z : ℝ) - M| at hz
    have he : g Z = |(matchWeight V H Z : ℝ) - M| / L := by
      change |(matchWeight V H Z : ℝ) / L - (H.card : ℝ)⁻¹| = _
      have hid : (matchWeight V H Z : ℝ) / L - (H.card : ℝ)⁻¹ =
          ((matchWeight V H Z : ℝ) - M) / L := by rw [hM]; field_simp
      rw [hid, abs_div, abs_of_pos hL]
    rw [he, le_div_iff₀ hL]
    exact (show h / (H.card : ℝ) * L = h * M by rw [hM]; ring).trans_le hz.le
  have hsum := (sum_le_sum hs).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ H)
    (fun Z _ _ => abs_nonneg _))
  have he := hsum.trans (hg.trans hgap)
  rw [sum_const, nsmul_eq_mul] at he
  change (F.card : ℝ) ≤ _
  field_simp at he
  linarith only [he]

private lemma stable_interval {w y M h : ℝ} (hM : 0 ≤ M) (hh : 0 < h) (hh' : h ≤ 1)
    (he : |y - w| ≤ h / 4 * max w M) :
    (|w - M| ≤ h * M → |y - M| ≤ 2 * h * M) ∧
      (4 * h * M < |w - M| → 2 * h * M < |y - M|) := by
  have hm : max w M ≤ M + |w - M| := max_le (by linarith only [le_abs_self (w - M)])
    (by linarith only [abs_nonneg (w - M)])
  have h₁ := he.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  constructor
  · intro hw
    have h₂ := mul_le_mul_of_nonneg_right hh' hM
    have h₃ := mul_le_mul_of_nonneg_left (hw.trans h₂) hh.le
    linarith only [abs_sub_le y w M, h₁, hw, h₃, mul_nonneg hh.le hM]
  · intro hw
    by_contra! hy
    have h₂ := mul_le_mul_of_nonneg_right hh' (abs_nonneg (w - M))
    have h₃ := abs_sub_le w y M
    rw [abs_sub_comm w y] at h₃
    linarith only [h₁, h₂, h₃, hy, hw, mul_nonneg hh.le hM]

private lemma scale_outside {x M h z : ℝ} (hz : 0 < z) :
    (x < (1 - 2 * h) * M * z ∨ (1 + 2 * h) * M * z < x) ↔ 2 * h * M < |x / z - M| := by
  conv_lhs =>
    rw [← div_lt_iff₀ hz, ← lt_div_iff₀ hz]
  rw [lt_abs]
  constructor <;> rintro (ha | ha)
  · right; linarith only [ha]
  · left; linarith only [ha]
  · right; linarith only [ha]
  · left; linarith only [ha]

open Classical in
/- **Separation by a post-deletion interval.** For $H$ a triple family on $V$ and a set $T$ of
edges, score each triple by its matching weight after removing $T$ from $H$. The event asks for
some closed interval missing at least the fraction $h$ of all triples absent from $H$, and
missing at most $ht/8$ members of $T$. Its endpoints need not be determined by $H$ alone.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (85)–(87))][kahn2023shamir]. -/
private def separatingSample {α : Type*} [DecidableEq α] (V : Finset α)
    (H T : Finset (Finset α)) (t : ℕ) (h : ℝ) : Prop :=
  ∃ l r : ℝ, let U := V.powersetCard 3 \ H
    let out := fun Z => (matchWeight V (H \ T) Z : ℝ) < l ∨ r < (matchWeight V (H \ T) Z : ℝ)
    h * U.card ≤ ((U.filter out).card : ℝ) ∧ ((T.filter out).card : ℝ) ≤ h * t / 8

open Classical in
/- **Forward sampling produces a separating interval.** Fix $0<h\le1$, $q,d,A>0$ and $C\ge0$.
Suppose the profile loss and relative codegree bound tend to zero, with nonnegative codegree
bound. Uniformly for sufficiently large $n$, take a profiled system $H$ on $3n$ vertices with
$m\ge dn\log n$, and $1\le t\le m$ with $2t^2+1\le m$ and $tn/m\le A$. Suppose the complement
of $H$ in the complete triple system is nonempty and at least the fraction $2h$ of its members
have matching weights differing from $n\Phi(H)/m$ by more than $4h$ times that reference weight.
Then a uniform $t$-subset of $H$ fails to give a separating interval with probability at most
$q$. The event is joint over the entire sample, not a collection of one-triple estimates.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (85),
(95)–(100))][kahn2023shamir];
the fixed-error form is proved uniformly for bounded $tn/m$. -/
private lemma forward_separation {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0))
    (hr₀ : ∀ n, 0 ≤ r n) {C density A h q : ℝ} (hC : 0 ≤ C) (hd : 0 < density)
    (hA : 0 < A) (hh : 0 < h) (hh' : h ≤ 1) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type u) [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
      (s : ℕ), weightProfile V n H (a n) (r n) C → density * n * log n ≤ H.card →
      (s + 1 : ℝ) * (n / (H.card : ℝ)) ≤ A → s + 1 ≤ H.card → 2 * (s + 1) ^ 2 + 1 ≤ H.card →
      let U := V.powersetCard 3 \ H
      let E := H.powersetCard (s + 1)
      U.Nonempty → 2 * h * U.card ≤ ((U.filter (weightOutlier V H n (4 * h))).card : ℝ) →
      ((E.filter (fun T => ¬separatingSample V H T (s + 1) h)).card : ℝ) ≤ q * E.card := by
  classical
  let p := q * h / 17
  have hp : 0 < p := by dsimp [p]; positivity
  filter_upwards [forward_retention_laws.{u} ha hr hr₀ hC hd hA
    (by positivity : 0 < h / 4) hp, typical_present.{u} ha hr hr₀ hh hp] with n hret hpres
  intro α inst V H s hprof hm ht hsize hbirth
  dsimp only
  intro hU hbadU
  let U := V.powersetCard 3 \ H
  let E := H.powersetCard (s + 1)
  let M := referenceWeight V H n
  let z := exp (-((s + 1 : ℝ) * (n / (H.card : ℝ))))
  have hz : 0 < z := exp_pos _
  have hM : 0 ≤ M := by dsimp only [M, referenceWeight]; positivity
  let out := fun (T : Finset (Finset α)) (Z : Finset α) =>
    (matchWeight V (H \ T) Z : ℝ) < (1 - 2 * h) * M * z ∨
      (1 + 2 * h) * M * z < (matchWeight V (H \ T) Z : ℝ)
  let bad := H.filter (weightOutlier V H n h)
  let marked := U.filter (weightOutlier V H n (4 * h))
  let fail := fun Z T => retentionFailure V H T Z n z (h / 4)
  obtain ⟨h₁, h₂⟩ := hret α V H s hprof hm ht hsize hbirth
  have hH : H.Nonempty := card_pos.mp (by omega)
  have conv (Z : Finset α) (T : Finset (Finset α)) (hg : ¬fail Z T) :
      (¬weightOutlier V H n h Z → ¬out T Z) ∧ (weightOutlier V H n (4 * h) Z → out T Z) := by
    let x := (matchWeight V (H \ T) Z : ℝ)
    let w := (matchWeight V H Z : ℝ)
    have he := le_of_not_gt hg
    change |x - w * z| ≤ h / 4 * z * max w M at he
    have he' : |x / z - w| ≤ h / 4 * max w M := by
      have hid : x / z - w = (x - w * z) / z := by field_simp
      rw [hid, abs_div, abs_of_pos hz, div_le_iff₀ hz]
      linarith only [he]
    obtain ⟨hnear, hfar⟩ := stable_interval hM hh hh' he'
    have hout := scale_outside (x := x) (M := M) (h := h) hz
    exact ⟨fun h₀ h₃ => (not_lt_of_ge (hnear (le_of_not_gt h₀))) (hout.mp h₃),
      fun h₀ => hout.mpr (hfar h₀)⟩
  have hagg := forward_aggregate H U bad marked s hH hU (filter_subset _ _) (filter_subset _ _)
    out hh hp.le (hpres α V H C hH hprof) hbadU
  have ha' := hagg (fun Z hZ hgood => by
    apply le_trans _ (h₂ Z hZ)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro T hT
    obtain ⟨he, hZT, ho⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨he, hZT, by_contra fun hf => (conv Z T hf).1
      (fun hx => hgood (mem_filter.mpr ⟨hZ, hx⟩)) ho⟩) (fun Z hZ => by
    obtain ⟨hZU, hfar⟩ := mem_filter.mp hZ
    apply le_trans _ (h₁ Z (mem_sdiff.mp hZU).1)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro T hT
    obtain ⟨he, hi⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨he, by_contra fun hf => hi ((conv Z T hf).2 hfar)⟩)
  have heq : 17 * p / h = q := by dsimp [p]; field_simp
  rw [heq] at ha'
  apply le_trans _ ha'
  apply Nat.cast_le.mpr
  apply card_le_card
  intro T hT
  obtain ⟨he, hn⟩ := mem_filter.mp hT
  exact mem_filter.mpr ⟨he, fun hgood => hn ⟨(1 - 2 * h) * M * z, (1 + 2 * h) * M * z,
    hgood.1, by simpa only [Nat.cast_add_one] using hgood.2⟩⟩

end

/-! ## The reversed sampling estimate for graph-dependent weights -/

section
open Finset Real Filter Topology

private lemma two_stage_bound {α : Type*} [DecidableEq α] (K : Finset α) {m t : ℕ}
    (ht : t ≤ m) (hm : m ≤ K.card) (g : Finset α → Finset α → ℝ) (q : ℝ)
    (h : ∀ F ∈ K.powersetCard (m - t),
      ∑ T ∈ (K \ F).powersetCard t, g (F ∪ T) T ≤ q * ((K \ F).powersetCard t).card) :
    (∑ H ∈ K.powersetCard m, ∑ T ∈ H.powersetCard t, g H T) /
      ((K.powersetCard m).card * (m.choose t : ℝ)) ≤ q := by
  have hcnt := two_viewpoint_sum (R := ℝ) K ht (fun _ _ => 1)
  have hl (H : Finset α) (hH : H ∈ K.powersetCard m) :
      (∑ _T ∈ H.powersetCard t, (1 : ℝ)) = m.choose t := by
    simp [(mem_powersetCard.mp hH).2]
  rw [sum_congr rfl hl, sum_const, nsmul_eq_mul] at hcnt
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcnt
  rw [div_le_iff₀ (mul_pos (by simp [Nat.choose_pos hm]) (Nat.cast_pos.mpr (Nat.choose_pos ht))),
    two_viewpoint_sum K ht g, hcnt, mul_sum]
  exact sum_le_sum h

open Classical in
/- **Discrepancy after deleting a subsample.** Uniformly draw $m$ objects $H$ from a finite
universe $K$ and then $t$ of these as $T$, where $1\leq t\leq m\leq |K|$ and $t\leq |K|-m$.
Assign arbitrary real scores to all objects as a function of the remaining set $F=H\setminus T$.
For $p>0$, the probability that an interval misses at least $4p|K\setminus H|$ of the unseen
objects but at most $pt/2$ of the sampled objects is at most $2|K|e^{-pt/8}$. The interval may
depend on the entire pair, not just on $F$. Endpoints are included in the interval.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (81),
(86)–(87))][kahn2023shamir];
the finite bound allows general scores. -/
private lemma reversed_interval_tail {α : Type*} [DecidableEq α] (K : Finset α) {m t : ℕ}
    (ht₀ : 0 < t)
    (ht : t ≤ m) (hm : m ≤ K.card) (hout : t ≤ K.card - m) (w : Finset α → α → ℝ)
    {p : ℝ} (hp : 0 < p) :
    let bad := fun (H T : Finset α) => ∃ l r : ℝ,
      let outside := fun x => w (H \ T) x < l ∨ r < w (H \ T) x
      4 * p * (K \ H).card ≤ (((K \ H).filter outside).card : ℝ) ∧
        ((T.filter outside).card : ℝ) ≤ p * t / 2
    (∑ H ∈ K.powersetCard m, (((H.powersetCard t).filter (bad H)).card : ℝ)) /
      ((K.powersetCard m).card * (m.choose t : ℝ)) ≤ 2 * K.card * exp (-(p * t) / 8) := by
  classical
  let bad := fun (H T : Finset α) => ∃ l r : ℝ,
    let o := fun x => w (H \ T) x < l ∨ r < w (H \ T) x
    4 * p * (K \ H).card ≤ (((K \ H).filter o).card : ℝ) ∧ ((T.filter o).card : ℝ) ≤ p * t / 2
  let g := fun H T => if bad H T then (1 : ℝ) else 0
  have hsum (H : Finset α) : (((H.powersetCard t).filter (bad H)).card : ℝ) =
      ∑ T ∈ H.powersetCard t, g H T := by
    simp only [g, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (∑ H ∈ K.powersetCard m, (((H.powersetCard t).filter (bad H)).card : ℝ)) / _ ≤ _
  rw [sum_congr rfl (fun H _ => hsum H)]
  apply two_stage_bound K ht hm
  intro F hF
  obtain ⟨hFK, hFc⟩ := mem_powersetCard.mp hF
  let U := K \ F
  have hU : U.card = K.card - (m - t) := by rw [show U = _ from rfl, card_sdiff_of_subset hFK, hFc]
  have htu : t ≤ U.card := by omega
  let L := U.powersetCard t
  let goalEvent := fun T : Finset α => ∃ l r : ℝ,
    2 * p * U.card ≤ ((U.filter (fun x => w F x < l ∨ r < w F x)).card : ℝ) ∧
      ((T.filter (fun x => w F x < l ∨ r < w F x)).card : ℝ) ≤ p * t / 2
  have hsub (T : Finset α) (hT : T ∈ L) (hb : bad (F ∪ T) T) : goalEvent T := by
    obtain ⟨htu', htc⟩ := mem_powersetCard.mp hT
    have hdis : Disjoint F T := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (htu' hy)).2 hx
    obtain ⟨l, r, hmany, hfew⟩ := hb
    rw [union_sdiff_cancel_right hdis] at hmany hfew
    let o := fun x => w F x < l ∨ r < w F x
    have hHc : (F ∪ T).card = m := by
      rw [card_union_of_disjoint hdis, hFc, htc, Nat.sub_add_cancel ht]
    have hH : F ∪ T ⊆ K := union_subset hFK (htu'.trans sdiff_subset)
    have houtc := card_sdiff_of_subset hH
    have hcount : U.card ≤ 2 * (K \ (F ∪ T)).card := by omega
    have hcount' : (U.card : ℝ) ≤ 2 * (K \ (F ∪ T)).card := by exact_mod_cast hcount
    have hcap : (K \ (F ∪ T)).filter o ⊆ U.filter o :=
      filter_subset_filter _ (sdiff_subset_sdiff Subset.rfl subset_union_left)
    refine ⟨l, r, ?_, hfew⟩
    apply le_trans _ (hmany.trans (Nat.cast_le.mpr (card_le_card hcap)))
    linarith only [mul_le_mul_of_nonneg_left hcount' hp.le]
  have h₁ : (∑ T ∈ L, g (F ∪ T) T) ≤ ((L.filter goalEvent).card : ℝ) := by
    rw [show ((L.filter goalEvent).card : ℝ) = ∑ T ∈ L, if goalEvent T then 1 else 0 by
      rw [← sum_filter]; simp]
    apply sum_le_sum
    intro T hT
    by_cases hbad : bad (F ∪ T) T
    · simp [g, hbad, hsub T hT hbad]
    · simp [g, hbad]; split <;> norm_num
  have htail := sample_interval_discrepancy U (ht₀.trans_le htu) (w F) htu hp
  have hL₀ : (0 : ℝ) < L.card := by simp [L, Nat.choose_pos htu]
  apply h₁.trans
  apply ((div_le_iff₀ hL₀).mp htail).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by norm_num))
    (exp_pos _).le) hL₀.le

end

/-! ## Typical matching weights among all triples of a fixed-size random system -/

section
universe u

open Finset Real Filter Topology

open Classical in
/-- **Typicality of all triple weights.** Let $K$ be the set of all triples on $V$ and let
$M=n\Phi(H)/|H|$, with $M=0$ when $H$ is empty. For any real $h$, this is the count inequality
$|\{Z\in K:|w_H(Z)-M|>hM\}|\le h|K|$. Both present and absent triples are counted.
If $K$ is nonempty, this bounds the fraction of outliers by $h$ and cannot hold for $h<0$.
If $K$ is empty, the inequality is $0\le 0$ for every $h$, including negative values.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Sections 6 and 9, (80)–(82))][kahn2023shamir]. -/
@[expose] def allTripleTypical {α : Type*} [DecidableEq α] (V : Finset α) (n : ℕ)
    (H : Finset (Finset α)) (h : ℝ) : Prop :=
  let K := V.powersetCard 3
  ((K.filter (weightOutlier V H n h)).card : ℝ) ≤ h * K.card

private lemma sample_window {d h b : ℝ} (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∃ s : ℕ, ∀ m : ℕ, d * n * log n ≤ m →
      s + 1 ≤ m ∧ 2 * (s + 1) ^ 2 + 1 ≤ m ∧ (s + 1 : ℝ) * (n / m) ≤ A ∧
      (s + 1 : ℝ) ≤ h * m ∧ (b + 4) * log n ≤ h * (s + 1) / 32 := by
  let L := 32 * (b + 4) / h
  let C := L + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hLh : h * L = 32 * (b + 4) := by dsimp only [L]; field_simp
  refine ⟨C / d, div_pos hC hd, ?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hr : Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, rpow_one] using
      (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero.comp hn
  filter_upwards [eventually_ge_atTop 1, (tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    hn.eventually_ge_atTop (2 / d), hn.eventually_ge_atTop (C / (h * d)),
    hr.eventually_le_const (by positivity : 0 < d / (4 * C ^ 2))] with n hn' hl hn₂ hscale hlog
  let s := ⌊L * log (n : ℝ)⌋₊
  change 1 ≤ log (n : ℝ) at hl
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  have hfloor := Nat.floor_le (mul_nonneg hL.le (log_natCast_nonneg n))
  have hlow := (Nat.lt_floor_add_one (L * log (n : ℝ))).le
  have hup : (s + 1 : ℝ) ≤ C * log n := by dsimp only [s, C]; linarith only [hfloor, hl]
  have hC' := (div_le_iff₀ (mul_pos hh hd)).mp hscale
  have hlog₂ : log (n : ℝ) * (4 * C ^ 2) ≤ d * n := by
    have hx := (div_le_iff₀ hn₀).mp hlog
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4 * C ^ 2)] at hx
    exact hx
  refine ⟨s, ?_⟩
  intro m hm
  have hm₀ : (0 : ℝ) < m := (mul_pos (mul_pos hd hn₀) (zero_lt_one.trans_le hl)).trans_le hm
  have h₁ : (2 : ℝ) ≤ d * n * log n := by
    have he := (div_le_iff₀ hd).mp hn₂
    nlinarith only [he, mul_le_mul_of_nonneg_left hl (mul_pos hd hn₀).le]
  have hbirth : 2 * (s + 1 : ℝ) ^ 2 + 1 ≤ m := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (s : ℝ) + 1) hup 2,
      mul_le_mul_of_nonneg_right hlog₂ (log_natCast_nonneg n), h₁, hm]
  have hbN : 2 * (s + 1) ^ 2 + 1 ≤ m := by exact_mod_cast hbirth
  refine ⟨by nlinarith only [hbN, Nat.zero_le (s ^ 2)], hbN, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_div_iff₀ hm₀ hd]
    nlinarith only [mul_le_mul_of_nonneg_right hup (mul_pos hn₀ hd).le,
      mul_le_mul_of_nonneg_left hm hC.le]
  · nlinarith only [hup, mul_le_mul_of_nonneg_right hC' (log_natCast_nonneg n),
      mul_le_mul_of_nonneg_left hm hh.le]
  · change L * log n ≤ (s : ℝ) + 1 at hlow
    linarith only [mul_le_mul_of_nonneg_left hlow hh.le, congrArg (· * log (n : ℝ)) hLh]

private lemma absent_count {α : Type*} [DecidableEq α] (K H : Finset α) (hs : H ⊆ K)
    (P : α → Prop) [DecidablePred P] {h : ℝ} (hh : 0 ≤ h)
    (hsmall : ((H.filter P).card : ℝ) ≤ h * H.card)
    (hlarge : 4 * h * K.card < ((K.filter P).card : ℝ)) :
    h * H.card ≤ ((K \ H).card : ℝ) ∧
      2 * h * (K \ H).card ≤ (((K \ H).filter P).card : ℝ) := by
  have he : K.filter P = ((K \ H).filter P) ∪ H.filter P := by
    rw [← filter_union, sdiff_union_of_subset hs]
  have hc : ((K.filter P).card : ℝ) ≤ ((K \ H).filter P).card + (H.filter P).card := by
    rw [he]; exact_mod_cast card_union_le _ _
  have hm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) hh
  have hu := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (sdiff_subset : K \ H ⊆ K))) hh
  have h0 := mul_nonneg hh (Nat.cast_nonneg (α := ℝ) K.card)
  have hb : (((K \ H).filter P).card : ℝ) ≤ (K \ H).card := Nat.cast_le.mpr (card_filter_le ..)
  constructor <;> linarith only [hc, hm, hu, h0, hb, hlarge, hsmall]

open Classical in
private lemma bad_layer_witness {α : Type*} [DecidableEq α] (V : Finset α)
    (B : Finset (Finset (Finset α)))
    {m t : ℕ} (hB : B ⊆ (V.powersetCard 3).powersetCard m) (hm : m ≤ (V.powersetCard 3).card)
    (ht : t ≤ m) (ht₀ : 0 < t) (hout : t ≤ (V.powersetCard 3).card - m) {h : ℝ} (hh : 0 < h)
    (hsep : ∀ H ∈ B, (((H.powersetCard t).filter (fun T => ¬separatingSample V H T t h)).card : ℝ) ≤
      (1 / 2 : ℝ) * (H.powersetCard t).card) :
    (B.card : ℝ) / ((V.powersetCard 3).powersetCard m).card ≤
      4 * (V.powersetCard 3).card * exp (-(h * t) / 32) := by
  classical
  let K := V.powersetCard 3
  let L := K.powersetCard m
  let D := (m.choose t : ℝ)
  let g := fun H : Finset (Finset α) => (((H.powersetCard t).filter
    (fun T => separatingSample V H T t h)).card : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hL : (0 : ℝ) < L.card := by
    apply Nat.cast_pos.mpr
    change 0 < (K.powersetCard m).card
    rw [card_powersetCard]
    exact Nat.choose_pos hm
  have hg (H : Finset (Finset α)) (hH : H ∈ B) : D / 2 ≤ g H := by
    have he := card_filter_add_card_filter_not (s := H.powersetCard t)
      (fun T => separatingSample V H T t h)
    have hs := hsep H hH
    have hd : ((H.powersetCard t).card : ℝ) = D := by
      rw [card_powersetCard, (mem_powersetCard.mp (hB hH)).2]
    have hc : g H + (((H.powersetCard t).filter (fun T => ¬separatingSample V H T t h)).card : ℝ) =
        (H.powersetCard t).card := by dsimp only [g]; exact_mod_cast he
    rw [hd] at hs hc
    linarith only [hs, hc]
  have hnum := (sum_le_sum hg).trans (sum_le_sum_of_subset_of_nonneg hB (fun H _ _ =>
    (Nat.cast_nonneg _ : 0 ≤ g H)))
  rw [sum_const, nsmul_eq_mul] at hnum
  have hr := reversed_interval_tail K ht₀ ht hm hout (fun F Z => (matchWeight V F Z : ℝ))
    (by positivity : 0 < h / 4)
  rw [show 4 * (h / 4) = h by ring, show (h / 4) * t / 2 = h * t / 8 by ring,
    show -((h / 4) * t) / 8 = -(h * t) / 32 by ring] at hr
  change (∑ H ∈ L, g H) / (L.card * D) ≤ 2 * K.card * exp (-(h * t) / 32) at hr
  have hc := hnum.trans ((div_le_iff₀ (mul_pos hL hD)).mp hr)
  change (B.card : ℝ) / L.card ≤ 4 * K.card * exp (-(h * t) / 32)
  rw [div_le_iff₀ hL]
  apply le_of_mul_le_mul_right (a := D) _ hD
  linarith only [hc]

open Classical in
/-- **All-triple typicality in a uniform layer.** Fix a positive density constant $d$, a
nonnegative maximum-degree factor $C$, a tolerance $0<v\le1$, and an exponent $b>0$. Let the
profile loss $a_n$ and relative codegree bound $r_n\ge0$ tend to zero. For all sufficiently
large $n$, uniformly on ground sets of $3n$ vertices and all feasible $m\ge dn\log n$, the
probability that the uniform $m$-edge graph has this profile but fails all-triple typicality
at tolerance $v$ is at most $n^{-b}$. This includes layers arbitrarily close to the complete
graph. The statement is a joint-event bound, not a bound obtained by conditioning on the profile.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Section 6, Lemma 6.2, and Section 9, (80)–(86))][kahn2023shamir]. -/
lemma all_triple_layer_tail {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hr₀ : ∀ n, 0 ≤ r n) {C d v b : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hv : 0 < v)
    (hv' : v ≤ 1) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type u) [DecidableEq α] (V : Finset α), V.card = 3 * n →
      ∀ m : ℕ, d * n * log n ≤ m → m ≤ (3 * n).choose 3 →
        let L := (V.powersetCard 3).powersetCard m
        ((L.filter (fun H => weightProfile V n H (a n) (r n) C ∧
          ¬allTripleTypical V n H v)).card : ℝ) / L.card ≤ (n : ℝ) ^ (-b) := by
  classical
  let h := v / 4
  have hh : 0 < h := div_pos hv (by norm_num)
  have hh' : h ≤ 1 := by dsimp only [h]; linarith
  have h4 : 4 * h = v := by dsimp only [h]; ring
  obtain ⟨A, hA, hwindow⟩ := sample_window hd hh hb
  filter_upwards [hwindow, typical_present.{u} ha hr hr₀ hv hh,
    forward_separation.{u} ha hr hr₀ hC hd hA hh hh' (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 108] with n hw hpres hfwd hn
  intro α inst V hV m hm hmK
  let K := V.powersetCard 3
  let L := K.powersetCard m
  let B := L.filter (fun H => weightProfile V n H (a n) (r n) C ∧ ¬allTripleTypical V n H v)
  have hK : K.card = (3 * n).choose 3 := by simp only [K, card_powersetCard, hV]
  obtain ⟨s, hs⟩ := hw
  obtain ⟨htm, hbirth, hscale, hfrac, hlog⟩ := hs m hm
  have hB : B ⊆ L := filter_subset _ _
  have hrest (H : Finset (Finset α)) (hH : H ∈ B) :
      s + 1 ≤ (K \ H).card ∧ 2 * h * (K \ H).card ≤
        (((K \ H).filter (weightOutlier V H n (4 * h))).card : ℝ) := by
    obtain ⟨hHL, hprof, hnot⟩ := mem_filter.mp hH
    obtain ⟨hHK, hHm⟩ := mem_powersetCard.mp hHL
    have hnH : H.Nonempty := card_pos.mp (by omega)
    have hbig := lt_of_not_ge hnot
    change v * K.card < ((K.filter (weightOutlier V H n v)).card : ℝ) at hbig
    have hbound := absent_count K H hHK (weightOutlier V H n v) hh.le
      (hpres α V H C hnH hprof) (h4 ▸ hbig)
    rw [hHm] at hbound
    exact ⟨by exact_mod_cast hfrac.trans hbound.1, by simpa only [h4] using hbound.2⟩
  change (B.card : ℝ) / L.card ≤ _
  rcases B.eq_empty_or_nonempty with hnil | ⟨H₀, h₀⟩
  · rw [hnil, card_empty, Nat.cast_zero, zero_div]; positivity
  have hend := (hrest H₀ h₀).1
  obtain ⟨h₀sub, h₀c⟩ := mem_powersetCard.mp (hB h₀)
  rw [card_sdiff_of_subset h₀sub, h₀c] at hend
  have hprob := bad_layer_witness V B hB (hmK.trans_eq hK.symm) htm (Nat.succ_pos s) hend hh
    (fun H hH => by
      have hcard := (mem_powersetCard.mp (hB hH)).2
      have hprof := (mem_filter.mp hH).2.1
      obtain ⟨habs, hmark⟩ := hrest H hH
      exact hfwd α V H s hprof (hcard ▸ hm) (hcard ▸ hscale) (hcard ▸ htm) (hcard ▸ hbirth)
        (card_pos.mp ((Nat.succ_pos s).trans_le habs)) hmark)
  apply hprob.trans
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpre : 4 * (K.card : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h₁ := hK.trans_le (Nat.choose_le_pow (3 * n) 3)
    have h₂ : 4 * K.card ≤ n ^ 4 := by nlinarith only [h₁, Nat.mul_le_mul_right (n ^ 3) hn]
    exact_mod_cast h₂
  have hpow : exp (-(h * ((s + 1 : ℕ) : ℝ)) / 32) ≤ (n : ℝ) ^ (-(b + 4)) := by
    rw [rpow_def_of_pos hn₀]
    apply exp_le_exp.mpr
    push_cast
    linarith only [hlog]
  apply (mul_le_mul hpre hpow (exp_pos _).le (by positivity)).trans_eq
  rw [← rpow_natCast (n : ℝ) 4, ← rpow_add hn₀]
  congr 1
  push_cast
  ring

end

end MathlibExt.Combinatorics.Shamir
