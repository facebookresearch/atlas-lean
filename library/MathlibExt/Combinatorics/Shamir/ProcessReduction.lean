/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Shamir.Benchmark
public import MathlibExt.Combinatorics.Shamir.DeletionPaths
public import MathlibExt.Combinatorics.Shamir.MatchingEntropy
public import MathlibExt.Combinatorics.Shamir.StoppedLoss
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction to regularity and first imbalance -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## The failure events on a coupled deletion trajectory -/

section
open Finset Real Filter Topology

/-- **Drift-corrected count event.** For finite edge families $K,H$ on a ground set $V$, natural
$n$, and real $a$, this is the event that $H$ has a perfect matching and its log matching count
is at least $\log\Phi(K)-S-a$, where $S$ is the sum of the predictable losses for the first
$\max(|K|-|H|,0)$ deletions starting at $|K|$. A zero initial count uses $\log 0=0$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (12))][kahn2023shamir]. -/
@[expose]
def countEvent {α : Type*} [DecidableEq α] (V : Finset α) (n : ℕ) (K H : Finset (Finset α))
    (loss : ℝ) : Prop := (matchings V H).Nonempty ∧
  log (matchings V K).card - deletionDrift n K.card (K.card - H.card) - loss ≤
    log (matchings V H).card

/- **First failure in the deletion process.** Start from a triple system $K$ with a perfect
matching on $V$ and follow a legal path of $T$ distinct deletions, leaving $m>0$ edges. Let $C\geq0$
and $Cn/m\leq 1/2$. For any regularity predicate and any real $l$, assume the stopped centered
loss at every prefix is at most $l$; at every proper prefix assume regularity, and assume that
regularity together with the count bound implies all edge losses are at most $C n/|H|$.
Then every prefix has a matching and meets the count bound: its log count is at least the initial
log count minus the predictable drift and minus $l+2C^2n^2/m$. Here $n$ is the parameter used in
the drift and truncation, and $H$ is the current graph.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (19))][kahn2023shamir]. -/
private lemma countEvent_all_prefixes {α : Type*} [DecidableEq α] (V : Finset α) {n : ℕ}
    (K : Finset (Finset α)) (hK : K ⊆ V.powersetCard 3) (hΦ : (matchings V K).Nonempty)
    {T m : ℕ} (hm : 0 < m) (hsize : K.card = m + T) {C l : ℝ} (hC : 0 ≤ C)
    (hsmall : C * (n / (m : ℝ)) ≤ 1 / 2) (R : Finset (Finset α) → Prop)
    (w : List (Finset α)) (hw : w ∈ deletionPaths K T)
    (hM : ∀ s ≤ T, stoppedLoss V n C K (w.take s) ≤ l)
    (hR : ∀ s < T, R (remaining K (w.take s)))
    (hRB : ∀ s < T, let H := remaining K (w.take s)
      countEvent V n K H (l + 2 * C ^ 2 * n ^ 2 / m) → R H → boundedLoss V n C H) :
    ∀ s ≤ T, countEvent V n K (remaining K (w.take s)) (l + 2 * C ^ 2 * n ^ 2 / m) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs
    let W := w.take s
    let H := remaining K W
    have hp : W ∈ deletionPaths K s := prefix_valid K w hw hs
    have hcnt : H.card + s = K.card := size_remaining K W hp
    have hge : m ≤ H.card := by omega
    have hge' : (m : ℝ) ≤ H.card := Nat.cast_le.mpr hge
    have hm' : 0 < H.card := hm.trans_le hge
    have hgood (i : ℕ) (hi : i < s) : boundedLoss V n C (remaining K (W.take i)) := by
      have hiT := hi.trans_le hs
      have h := hRB i hiT (ih i hi hiT.le) (hR i hiT)
      simpa only [W, List.take_take, min_eq_left hi.le] using h
    have hsr : C * (n / (H.card : ℝ)) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hm) hge') hC).trans hsmall
    obtain ⟨hpos, he⟩ := log_count_good_path V K hK C hC hm' hcnt.symm hsr W hp hgood hΦ
    refine ⟨hpos, ?_⟩
    have hD : (H.card : ℝ)⁻¹ - (K.card : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ :=
      (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
        (inv_anti₀ (Nat.cast_pos.mpr hm) hge')
    have hpen := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2 * C ^ 2 * (n : ℝ) ^ 2)
    change log _ - deletionDrift n K.card (K.card - H.card) - _ ≤ log (matchings V H).card
    rw [show K.card - H.card = s by omega, div_eq_mul_inv]
    linarith only [he, hpen, hM s hs]

open Classical in
/- **Maximal stopped-loss tail on the actual deletion path.** For each fixed $C\geq0$ and $b>0$,
for all sufficiently large $n$ and every horizon $T$ leaving at least $n$ edges in the complete
triple system on $3n$ vertices, the probability that any of the first $T+1$ prefix sums, including
the empty sum, has absolute value at least $\sqrt{3n}\log(3n)$ is at most $n^{-b}$. The path is
uniform without replacement and the sum is stopped permanently on first violating the bound of
$C n/|H|$ on the fraction of matchings lost per edge, or when there are no perfect matchings.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (17)–(19))][kahn2023shamir]. -/
private lemma maximal_stopped_loss (C : ℝ) (hC : 0 ≤ C) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ T m : ℕ, n ≤ m → (3 * n).choose 3 = m + T →
      let V := (univ : Finset (Fin (3 * n)))
      let K := V.powersetCard 3
      (((deletionPaths K T).filter (fun w => ∃ s ≤ T, √(3 * n : ℝ) * log (3 * n : ℝ) ≤
        |stoppedLoss V n C K (w.take s)|)).card : ℝ) / (deletionPaths K T).card ≤
          (n : ℝ) ^ (-b) := by
  classical
  filter_upwards [eventually_ge_atTop 28, stopped_loss_overwhelming C hC (b + 4) (by linarith)]
    with n hn htail
  intro T m hnm hsize
  let V := (univ : Finset (Fin (3 * n)))
  let K := V.powersetCard 3
  let F := deletionPaths K T
  let fail := fun L => √(3 * n : ℝ) * log (3 * n : ℝ) ≤ |stoppedLoss V n C K L|
  let B := fun s => F.filter (fun w => fail (w.take s))
  have hK : K.card = (3 * n).choose 3 := by simp [K, V]
  have hTK : T ≤ K.card := by omega
  have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr (by
    rw [show F = _ from rfl, count_deletionPaths]; exact Nat.descFactorial_pos.mpr hTK)
  have hend (s : ℕ) (hs : s ∈ range (T + 1)) : ((B s).card : ℝ) ≤ n ^ (-(b + 4)) * F.card := by
    have hsT : s ≤ T := by simpa using hs
    apply (div_le_iff₀ hcard).mp
    rw [show (B s).card / (F.card : ℝ) = _ from prefix_probability K hsT hTK fail]
    exact htail s (K.card - s) (by omega) (by omega)
  have hsub : F.filter (fun w => ∃ s ≤ T, fail (w.take s)) ⊆ (range (T + 1)).biUnion B := by
    intro w hw
    obtain ⟨hF, s, hs, he⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨s, by simpa using hs, mem_filter.mpr ⟨hF, he⟩⟩
  have hbound := (card_le_card hsub).trans card_biUnion_le
  have hB : ((F.filter (fun w => ∃ s ≤ T, fail (w.take s))).card : ℝ) ≤
      ∑ s ∈ range (T + 1), ((B s).card : ℝ) := by exact_mod_cast hbound
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : (T + 1 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h := Nat.choose_le_pow (3 * n) 3
    have h' : T + 1 ≤ (3 * n) ^ 3 := by omega
    have hu : 27 * n ^ 3 ≤ n ^ 4 := by nlinarith [Nat.mul_le_mul_right (n ^ 3) hn]
    exact_mod_cast (h'.trans (by simpa [mul_pow] using hu))
  have h₁ := hB.trans (sum_le_sum hend)
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one] at h₁
  have he : (n : ℝ) ^ 4 * (n : ℝ) ^ (-(b + 4)) = n ^ (-b) := by
    rw [← rpow_natCast (n : ℝ) 4, ← rpow_add hn₀]; norm_num
  apply (div_le_iff₀ hcard).mpr
  change ((F.filter _).card : ℝ) ≤ _
  apply h₁.trans
  rw [← he, mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end

/-! ## A quantitative reduction of the threshold to regularity and weight balance -/

section
open Finset Real

private lemma probability_union {α β : Type*} [DecidableEq α] (F : Finset α) (I : Finset β)
    (B : β → Finset α) (S : Finset α) (hs : S ⊆ I.biUnion B) :
    (S.card : ℝ) / F.card ≤ ∑ i ∈ I, ((B i).card : ℝ) / F.card := by
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card hs).trans card_biUnion_le

open Classical in
/- **A finite first-failure bound for a matching.** Let $K$ be a triple system on a finite ground
set $V$ admitting a perfect matching, and take $T$ distinct deletions uniformly to leave $m>0$
edges. Let $C\geq0$, $Cn/m\leq 1/2$, and $l$ be real. At layer $s$ write $A$ for positivity
of the matching count and a log count at least its complete starting value minus the predictable
drift and $l+2C^2 n^2/m$. Here the starting value is that of $K$; $n$ is the parameter in the
drift. Let $B$ require a positive count and every edge-loss fraction at most $Cn/|H|$, and let
$R$ be any graph property. The probability of having no perfect matching at the terminal layer
is at most the sum of (i) the probability of failure of $R$ on any proper prefix, (ii) the
probability that any stopped centered prefix loss exceeds $l$, and (iii) over the proper layers,
the uniform fixed-size probabilities of $A\cap R\cap B^c$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (19))][kahn2023shamir]. -/
private lemma no_matching_first_failure {α : Type*} [DecidableEq α] (V : Finset α) {n : ℕ}
    (K : Finset (Finset α)) (hK : K ⊆ V.powersetCard 3) (hΦ : (matchings V K).Nonempty)
    {m T : ℕ} (hm : 0 < m) (hsize : K.card = m + T) {C l : ℝ} (hC : 0 ≤ C)
    (hsafe : C * (n / (m : ℝ)) ≤ 1 / 2) (R : Finset (Finset α) → Prop) :
    let F := deletionPaths K T
    let H := fun (w : List (Finset α)) s => remaining K (w.take s)
    let L := K.powersetCard m
    let bad := fun J => countEvent V n K J (l + 2 * C ^ 2 * n ^ 2 / m) ∧ R J ∧ ¬boundedLoss V n C J
    ((L.filter (fun J => ¬(matchings V J).Nonempty)).card : ℝ) / L.card ≤
      ((F.filter (fun w => ∃ s < T, ¬R (H w s))).card : ℝ) / F.card +
      ((F.filter (fun w => ∃ s ≤ T, l < stoppedLoss V n C K (w.take s))).card : ℝ) / F.card +
      ∑ s ∈ range T, (((K.powersetCard (K.card - s)).filter bad).card : ℝ) /
        (K.powersetCard (K.card - s)).card := by
  classical
  let F := deletionPaths K T
  let J := fun (w : List (Finset α)) s => remaining K (w.take s)
  let bad := fun H => countEvent V n K H (l + 2 * C ^ 2 * n ^ 2 / m) ∧ R H ∧ ¬boundedLoss V n C H
  let B := fun s => F.filter (fun w => bad (J w s))
  let Er := F.filter (fun w => ∃ s < T, ¬R (J w s))
  let Em := F.filter (fun w => ∃ s ≤ T, l < stoppedLoss V n C K (w.take s))
  let Ef := F.filter (fun w => ¬(matchings V (remaining K w)).Nonempty)
  have len (U : Finset (Finset α)) (w : List (Finset α)) (s : ℕ) (hw : w ∈ deletionPaths U s) :
      w.length = s := by
    induction s generalizing U w with
    | zero => obtain rfl := mem_singleton.mp hw; rfl
    | succ s ih =>
      obtain ⟨e, _, he⟩ := mem_biUnion.mp hw
      obtain ⟨tail, htail, rfl⟩ := mem_image.mp he
      simp [ih (U.erase e) tail htail]
  have hsub : Ef ⊆ Er ∪ Em ∪ (range T).biUnion B := by
    intro w hw
    obtain ⟨hF, hnop⟩ := mem_filter.mp hw
    by_contra h
    have hR (s : ℕ) (hs : s < T) : R (J w s) := by
      by_contra hr
      exact h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hF, s, hs, hr⟩)))
    have hX (s : ℕ) (hs : s ≤ T) : stoppedLoss V n C K (w.take s) ≤ l := by
      apply le_of_not_gt fun hx => h (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hF, s, hs, hx⟩)))
    have hb (s : ℕ) (hs : s < T) (ha : countEvent V n K (J w s) (l + 2 * C ^ 2 * n ^ 2 / m))
        (hr : R (J w s)) : boundedLoss V n C (J w s) := by
      by_contra hn
      exact h (mem_union_right _ (mem_biUnion.mpr ⟨s, mem_range.mpr hs,
        mem_filter.mpr ⟨hF, ha, hr, hn⟩⟩))
    have hfull := (countEvent_all_prefixes V K hK hΦ hm hsize hC hsafe R w hF hX hR hb T le_rfl).1
    rw [List.take_of_length_le (len K w T hF).le] at hfull
    exact hnop hfull
  have hcount : Ef.card ≤ Er.card + Em.card + ((range T).biUnion B).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hreal := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hcount)
    (Nat.cast_nonneg F.card)
  rw [Nat.cast_add, Nat.cast_add, add_div, add_div] at hreal
  have hu := probability_union F (range T) B ((range T).biUnion B) Subset.rfl
  let L := fun s => K.powersetCard (K.card - s)
  have hp (s : ℕ) (hs : s ∈ range T) :
      ((B s).card : ℝ) / F.card = (((L s).filter bad).card : ℝ) / (L s).card := by
    have hsT := (mem_range.mp hs).le
    have h₁ := prefix_probability K hsT (by omega) (fun w => bad (remaining K w))
    have h₂ := endpoint_probability K (show (K.card - s) + s = K.card by omega) bad
    exact h₁.trans h₂
  have hsum := sum_congr rfl hp
  rw [hsum] at hu
  have htop := endpoint_probability K hsize.symm (fun J => ¬(matchings V J).Nonempty)
  have he : (Ef.card : ℝ) / F.card = _ := htop
  exact he.symm.trans_le (hreal.trans (add_le_add le_rfl hu))

end

/-! ## From process failure estimates to the supercritical probability -/

section
open Finset Real Filter Topology

/-- **Layer probability of covering by disjoint triples.** For natural $n,m$, this is the fraction
of $m$-edge triple systems on $3n$ vertices admitting a family of pairwise disjoint edges whose
union is the full vertex set. If $m>\binom{3n}{3}$, there are no such systems and the ratio is
zero by the convention for division by zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 1, Theorem 1.2)][kahn2023shamir]. -/
@[expose] noncomputable def perfectLayerProbability (n m : ℕ) : ℝ :=
  let V := (univ : Finset (Vertex n))
  let L := (V.powersetCard 3).powersetCard m
  ((L.filter (fun H => (matchings V H).Nonempty)).card : ℝ) / L.card

/-- **Loss allowance for the deletion count.** For a real $C$ and natural $n,m$, the allowance is
$\sqrt{3n}\log(3n)+2C^2n^2/m$. The second term is zero when $m=0$, and $\log 0=0$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (12),
(17)–(19))][kahn2023shamir];
the explicit allowance is derived here. -/
@[expose] noncomputable def processAllowance (C : ℝ) (n m : ℕ) : ℝ :=
  √(3 * n : ℝ) * log (3 * n : ℝ) + 2 * C ^ 2 * n ^ 2 / m

open Classical in
/-- **Path probability of a regularity failure.** Let $k=\binom{3n}{3}$ and $T=\max(k-m,0)$.
This is the fraction of ordered paths of $T$ distinct edge deletions from the complete system
for which some prefix of length strictly less than $T$ leaves a triple system failing the given
property. If $T=0$ the event is empty. The ratio is defined to be zero for an empty sample space.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (19)–(20))][kahn2023shamir]. -/
@[expose] noncomputable def regularityFailure (n m : ℕ) (R : Finset (Edge n) → Prop) : ℝ :=
  let K := (univ : Finset (Vertex n)).powersetCard 3
  let T := K.card - m
  let F := deletionPaths K T
  ((F.filter (fun L => ∃ s < T, ¬R (remaining K (L.take s)))).card : ℝ) / F.card

open Classical in
/-- **Fixed-layer probability of weight imbalance.** Let $k=\binom{3n}{3}$. Draw $H$ uniformly
with $\max(k-s,0)$ edges. This is the probability that $H$ satisfies a prescribed property, has
a perfect matching, and meets the complete log-count bound with drift and terminal allowance
$\sqrt{3n}\log(3n)+2C^2n^2/m$, but some edge carries more than $Cn/|H|$ of its perfect matchings.
Division by zero and $\log 0$ are both set to zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Sections 2 and 5, (19), (58))][kahn2023shamir]. -/
@[expose] noncomputable def balanceFailure (n m s : ℕ) (C : ℝ) (R : Finset (Edge n) → Prop) : ℝ :=
  let V := (univ : Finset (Vertex n))
  let K := V.powersetCard 3
  let L := K.powersetCard (K.card - s)
  ((L.filter (fun J => countEvent V n K J (processAllowance C n m) ∧ R J ∧
    ¬boundedLoss V n C J)).card : ℝ) / L.card

private lemma K_ge_cube {n : ℕ} (hn : 0 < n) : n ^ 3 ≤ (3 * n).choose 3 := by
  have h : (3 * n).choose 3 = n * (3 * n - 1).choose 2 := by
    simpa only [Nat.mul_comm n 3] using Nat.choose_mul_right (m := n) (n := 3) (by decide)
  have h₁ := Nat.choose_succ_right_eq (3 * n - 1) 1
  simp only [Nat.choose_one_right] at h₁
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [h, show 3 * (a + 1) - 1 = 3 * a + 2 by omega] at *
  have ha : 3 * a + 2 - 1 = 3 * a + 1 := by omega
  rw [ha] at h₁
  nlinarith only [Nat.mul_le_mul_left (a + 1) h₁.ge, Nat.zero_le (a ^ 2), Nat.zero_le (a ^ 3)]

/-- **Feasibility of the supercritical ceiling.** For every fixed $\varepsilon>0$ the integer
$M=\lceil(1+\varepsilon)n\log n\rceil$ eventually satisfies $0<M\leq\binom{3n}{3}$, so the
uniform triple-system layer of size $M$ is nonempty.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Sections 1–2, Theorem 1.5)][kahn2023shamir]. -/
lemma ceiling_layer_feasible {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    0 < ⌈(1 + ε) * n * log n⌉₊ ∧ ⌈(1 + ε) * n * log n⌉₊ ≤ (3 * n).choose 3 := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually_ge_atTop (2 + ε)] with n hlarge
  have hn₁ : (1 : ℝ) < n := by linarith
  have hn₀ := zero_lt_one.trans hn₁
  have hp : 0 < (1 + ε) * (n : ℝ) := by positivity
  refine ⟨Nat.ceil_pos.mpr (mul_pos hp (log_pos hn₁)), ?_⟩
  apply le_trans _ (K_ge_cube (Nat.cast_pos.mp hn₀))
  apply Nat.ceil_le.mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left (log_le_self hn₀.le) hp.le,
    mul_le_mul_of_nonneg_right hlarge (sq_nonneg (n : ℝ)), sq_nonneg (n : ℝ)]

/-- **Reduction of the supercritical matching limit.** Let $C\geq0$, $\varepsilon>0$, and take
$m=\lceil(1+\varepsilon)n\log n\rceil$. For each $n$ choose a regularity predicate on triple
systems on $3n$ vertices. Suppose the probability of seeing its failure on any proper deletion
prefix tends to zero. Suppose also that at every proper layer the probability of regularity and
the count bound but failure of weight balance is at most $n^{-5}$, uniformly for all sufficiently
large $n$. Weight balance requires a positive matching count and deletion fractions at most
$Cn/|H|$; the count bound uses the initial complete matching count, predictable drift, and loss
$\sqrt{3n}\log(3n)+2C^2n^2/m$. Then the uniform $m$-edge triple system has a perfect matching
with probability tending to one. An infeasible layer has probability zero by convention.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (17)–(21))][kahn2023shamir]. -/
lemma supercritical_of_failures {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (R : (n : ℕ) → Finset (Edge n) → Prop)
    (hR : Tendsto (fun n => regularityFailure n ⌈(1 + ε) * n * log n⌉₊ (R n)) atTop (𝓝 0))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ s < (3 * n).choose 3 - ⌈(1 + ε) * n * log n⌉₊,
      balanceFailure n ⌈(1 + ε) * n * log n⌉₊ s C (R n) ≤ 1 / (n : ℝ) ^ 5) :
    Tendsto (fun n => perfectLayerProbability n ⌈(1 + ε) * n * log n⌉₊) atTop (𝓝 1) := by
  classical
  let m := fun n : ℕ => ⌈(1 + ε) * n * log n⌉₊
  have hnreal : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hnreal
  have hsmall : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    have h := hnreal.inv_tendsto_atTop
    change Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) at h
    simpa only [one_div] using h
  have herr : Tendsto (fun n => regularityFailure n (m n) (R n) + 28 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [m, div_eq_mul_inv] using hR.add (hsmall.const_mul 28)
  have hgood : ∀ᶠ n : ℕ in atTop, 0 ≤ 1 - perfectLayerProbability n (m n) ∧
      1 - perfectLayerProbability n (m n) ≤ regularityFailure n (m n) (R n) + 28 / (n : ℝ) := by
    filter_upwards [hB, maximal_stopped_loss C hC 1 (by norm_num), eventually_ge_atTop 2,
      hlog.eventually_ge_atTop (max 1 (2 * C)), ceiling_layer_feasible hε]
      with n hb hmart hn hlogn hcap
    let V := (univ : Finset (Vertex n))
    let K := V.powersetCard 3
    let T := K.card - m n
    let F := deletionPaths K T
    let L := K.powersetCard (m n)
    let l := √(3 * n : ℝ) * log (3 * n : ℝ)
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hK : K.card = (3 * n).choose 3 := by simp [V, K]
    have hlog₁ := (le_max_left 1 (2 * C)).trans hlogn
    have hlogC := (le_max_right 1 (2 * C)).trans hlogn
    change 2 * C ≤ log (n : ℝ) at hlogC
    change 1 ≤ log (n : ℝ) at hlog₁
    have hlow : n * log n ≤ (m n : ℝ) := by
      apply le_trans _ (Nat.le_ceil ((1 + ε) * n * log n))
      nlinarith only [mul_nonneg (mul_nonneg hε.le hn₀.le) (log_natCast_nonneg n)]
    have hmin : n ≤ m n := by
      exact_mod_cast (by nlinarith [mul_le_mul_of_nonneg_left hlog₁ hn₀.le] : (n : ℝ) ≤ m n)
    have hmK : m n ≤ K.card := hcap.2.trans_eq hK.symm
    have hsize : K.card = m n + T := (Nat.add_sub_of_le hmK).symm
    have hm₀ : 0 < (m n : ℝ) := hn₀.trans_le (Nat.cast_le.mpr hmin)
    have hsafe : C * (n / (m n : ℝ)) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ hm₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_le_mul_of_nonneg_left hlogC hn₀.le]
    have hcount := complete_matching_factorial n V (by simp [V])
    have hΦ : (matchings V K).Nonempty := by
      apply card_pos.mp
      by_contra! he
      have hz : (matchings V K).card = 0 := by omega
      change (matchings V K).card * _ * _ = _ at hcount
      rw [hz, zero_mul, zero_mul] at hcount
      exact Nat.factorial_ne_zero _ hcount.symm
    have h := no_matching_first_failure V K Subset.rfl hΦ (Nat.cast_pos.mp hm₀) hsize hC hsafe (R n)
      (l := l)
    have hM := hmart T (m n) hmin (hK.symm.trans hsize)
    have hM' : ((F.filter (fun w => ∃ s ≤ T, l < stoppedLoss V n C K (w.take s))).card : ℝ) /
        F.card ≤ 1 / n := by
      apply le_trans _ (by simpa only [one_div, Real.rpow_neg hn₀.le, Real.rpow_one] using hM)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro w hw
      obtain ⟨hf, s, hs, he⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hf, s, hs, he.le.trans (le_abs_self _)⟩
    have hT : (T : ℝ) ≤ 27 * (n : ℝ) ^ 3 := by
      have hc : T ≤ (3 * n) ^ 3 :=
        (Nat.sub_le K.card (m n)).trans (hK ▸ Nat.choose_le_pow (3 * n) 3)
      exact_mod_cast (by simpa only [mul_pow, show 3 ^ 3 = 27 by decide] using hc : T ≤ 27 * n ^ 3)
    have hsum : ∑ s ∈ range T, balanceFailure n (m n) s C (R n) ≤ 27 / n := by
      have hh := sum_le_sum (s := range T) (fun s hs => hb s (by rw [← hK]; exact mem_range.mp hs))
      rw [sum_const, card_range, nsmul_eq_mul] at hh
      apply hh.trans
      calc
        _ ≤ (27 * (n : ℝ) ^ 3) * (1 / n ^ 5) := mul_le_mul_of_nonneg_right hT (by positivity)
        _ ≤ 27 / n := by field_simp; exact_mod_cast (by omega : 1 ≤ n)
    have hf : (0 : ℝ) < L.card := by
      apply Nat.cast_pos.mpr
      change 0 < (K.powersetCard (m n)).card
      rw [card_powersetCard]
      exact Nat.choose_pos hmK
    have hp := card_filter_add_card_filter_not (s := L) (fun J => (matchings V J).Nonempty)
    have hp' : ((L.filter (fun J => (matchings V J).Nonempty)).card : ℝ) +
        (L.filter (fun J => ¬(matchings V J).Nonempty)).card = L.card := by exact_mod_cast hp
    have he : 1 - perfectLayerProbability n (m n) =
        ((L.filter (fun J => ¬(matchings V J).Nonempty)).card : ℝ) / L.card := by
      change 1 - _ / (L.card : ℝ) = _
      field_simp
      linarith only [hp']
    rw [he]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hf.le, h.trans ?_⟩
    calc
      _ ≤ regularityFailure n (m n) (R n) + (1 / n : ℝ) + 27 / n :=
        add_le_add (add_le_add le_rfl hM') hsum
      _ = _ := by ring
  have hfail := squeeze_zero' (hgood.mono fun _ h => h.1) (hgood.mono fun _ h => h.2) herr
  simpa [m] using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail

end

/-! ## The loss scale of the first-failure count event -/

section
open Filter Topology Real

/-- **Sublinear loss in the count event.** For any real $C$ and any sequence of natural sample
sizes $M(n)$ eventually at least $n\log n$, the ratio of
$\sqrt{3n}\log(3n)+2C^2n^2/M(n)$ to $n$ tends to zero. The second term is taken as zero if
$M(n)=0$, and the entire ratio is zero when $n=0$.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Section 2, (12), (17)–(19))][kahn2023shamir]. -/
lemma processAllowance_sublinear (C : ℝ) (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in atTop, n * log n ≤ M n) :
    Tendsto (fun n : ℕ => processAllowance C n (M n) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h3 := hn.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hscaled := hsmall.comp h3
  have h₁ : Tendsto (fun n : ℕ => √(3 * n : ℝ) * log (3 * n : ℝ) / n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 3 * (log (3 * n : ℝ) / √(3 * n : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ← sqrt_eq_rpow, mul_zero] using hscaled.const_mul 3
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
    have hs : 0 < √(3 * (n : ℝ)) := sqrt_pos.mpr (by positivity)
    field_simp
    nlinarith only [congrArg (· * log (3 * n : ℝ)) (sq_sqrt (by positivity : 0 ≤ 3 * (n : ℝ)))]
  have hlog := Real.tendsto_log_atTop.comp hn
  have hlim : Tendsto (fun n : ℕ => (2 * C ^ 2) / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h₂ : Tendsto (fun n : ℕ => (2 * C ^ 2 * n ^ 2 / M n) / n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
    filter_upwards [hM, hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hm hl hn'
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
    change 0 < log (n : ℝ) at hl
    have hmp : (0 : ℝ) < M n := (mul_pos hnr hl).trans_le hm
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * C ^ 2)]
  simpa only [processAllowance, add_div, add_zero] using h₁.add h₂

end

end MathlibExt.Combinatorics.Shamir
