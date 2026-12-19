/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear cover times for simple random walk

The proof uses only finite weighted paths. Here is the argument for a budget of `B n` visits.

* `Chain.thin`: on deleting `z`, each remaining diagonal entry grows by at least the weight
  of the two-step return through `z`. If these returns have total weight above `ε` times
  the number of states, one deletion increases the mean diagonal by at least `ε` divided by
  the remaining size. The mean is at most one, so a fixed fraction of states survives.
  `Lifts` transports one-step estimates back without constructing a stopped process.
* `Rates.step`: for each target track the accumulated incoming off-diagonal probability `h`.
  While unvisited the test factor is `1 - r exp (2h)`; a hit brings it to one. We freeze at
  one half above a cutoff. Only one target can be hit per step, so the product has
  nonincreasing expectation. The cutoff must be chosen before seeing the path.
* `Rates.round` and `Rates.weighted`: to ignore targets with high hazard, guess the hazard
  vector using a multiset of rows. On columns with small entries, sampling few rows costs
  little squared error. Each wrong inclusion above the cutoff costs at least one unit of
  squared error. Geometric weights pay for summing the tests over all guesses.
* `cover_bound`: if few vertices have low degree, most columns already have small entries.
  Otherwise restrict to low-degree states with few visits on average among covering paths,
  then thin. Reversibility and bounded degrees turn the return estimate into a bound on
  individual entries in most columns. `Rates.cover` needs only the average visit budget,
  so thinning does not require increasing the budget per retained vertex.
-/

open Finset Real

noncomputable section

namespace MathlibExt.Probability.LinearCoverTimeExponentiallyUnlikelyAMR99Problem0083Wanted

/-!
Source: I. Benjamini, Random Planar Metrics, Section 4.1 (cover-time conjecture). UnsolvedMath
record UM-10000083 (`AMR-099-0083`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Graphs are simple graphs on `Fin n`. The probability of covering within `m` steps from `v` is the
sum over vertex sequences `w 0 = v, …, w m` with consecutive entries adjacent and every vertex
visited of `∏_{i < m} 1 / deg(w i)` (simple random walk; a walk at an isolated vertex cannot move,
so such sequences do not occur), with `m = ⌊C n⌋`. Starting from a fixed vertex covers "any rule for
`X₀`" in Dubroff–Kahn by averaging; the bound `≤ cⁿ` and the source's `< cⁿ` are equivalent up to
enlarging `c`. The bound is required only for `n ≥ n₀`: for `n = 1`, or `G = K₂` with `C ≥ 1/2`, the
walk covers `G` with probability `1 > cⁿ`, so the source's all-`n` wording is false and the
statement is asymptotic, as in Dubroff–Kahn, who "always assume `n` is large enough" (§1, usage
notes).
-/

open Classical in
/-- The sum, over vertex sequences `w 0 = v, w 1, …, w m` of exactly `m` steps with consecutive
vertices adjacent that visit every vertex, of `∏_{i < m} 1 / deg(w i)`. When `v` has positive
degree it is the probability that simple random walk on `G` started at `v` visits every vertex
within `m` steps; at an isolated `v` there is no such sequence for `m ≥ 1`, so the value is `0`,
even when `v` is the only vertex. -/
@[expose]
public noncomputable def coverProb {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (m : ℕ) : ℝ :=
  ∑ w : Fin (m + 1) → Fin n with
      w 0 = v ∧ (∀ i : Fin m, G.Adj (w i.castSucc) (w i.succ)) ∧ Function.Surjective w,
    ∏ i : Fin m, ((Finset.univ.filter (G.Adj (w i.castSucc))).card : ℝ)⁻¹

/-- Benjamini's cover-time conjecture (Random Planar Metrics, §4.1): for every `C > 0` there is
`c < 1` such that, for every large `n`, every simple graph `G` on `n` vertices and every start
vertex, simple random walk covers `G` within `⌊C n⌋` steps with probability at most `cⁿ`. -/
@[expose] public def linearCoverTimeExponentiallyUnlikely : Prop :=
  ∀ C : ℝ, 0 < C → ∃ c : ℝ, c < 1 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) (v : Fin n),
    coverProb G v ⌊C * n⌋₊ ≤ c ^ n

variable {V : Type} [DecidableEq V] {S T U : Finset V} {P Q R : V → V → ℝ} {d : V → ℝ}

/-! ## Eliminating states -/

private structure Chain (S : Finset V) (d : V → ℝ) (P : V → V → ℝ) : Prop where
  pos : ∀ x ∈ S, 0 < d x
  nn : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ P x y
  row : ∀ x ∈ S, ∑ y ∈ S, P x y = 1
  bal : ∀ x ∈ S, ∀ y ∈ S, d x * P x y = d y * P y x

/-- A one-step test on the trace extends harmonically to the eliminated states. -/
private def Lifts (S : Finset V) (P : V → V → ℝ) (T : Finset V) (Q : V → V → ℝ) : Prop :=
  ∀ (f : V → ℝ) (a b : ℝ), a ≤ b → (∀ x ∈ T, a ≤ f x ∧ f x ≤ b) →
    ∃ g : V → ℝ, (∀ x ∈ S, a ≤ g x ∧ g x ≤ b) ∧ (∀ x ∈ T, g x = f x) ∧
      ∀ x ∈ S, ∑ y ∈ S, P x y * g y = if x ∈ T then ∑ y ∈ T, Q x y * f y else g x

private lemma lifts_self : Lifts S P S P := by
  intro f a b _ hf
  exact ⟨f, hf, fun _ _ ↦ rfl, fun x hx ↦ by rw [ite_eq_left hx]⟩

private lemma Lifts.trans (h : Lifts S P T Q) (k : Lifts T Q U R) (hu : U ⊆ T) :
    Lifts S P U R := by
  intro f a b hab hf
  obtain ⟨g, hg, eg, rg⟩ := k f a b hab hf
  obtain ⟨j, hj, ej, rj⟩ := h g a b hab hg
  refine ⟨j, hj, fun x hx ↦ (ej x (hu hx)).trans (eg x hx), fun x hx ↦ ?_⟩
  rw [rj x hx]
  by_cases ht : x ∈ T
  · rw [ite_eq_left ht, rg x ht, ej x ht]
  · rw [ite_eq_right ht, ite_eq_right (mt (@hu x) ht)]

omit [DecidableEq V] in
private lemma Chain.le_one (h : Chain S d P) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    P x y ≤ 1 := by
  rw [← h.row x hx]
  exact single_le_sum (h.nn x hx) hy

private def skip (P : V → V → ℝ) (z x y : V) : ℝ :=
  P x y + P x z * P z y / (1 - P z z)

private lemma Chain.delete (h : Chain S d P) {z : V} (hz : z ∈ S) :
    Chain (S.erase z) d (skip P z) ∧ Lifts S P (S.erase z) (skip P z) := by
  let T := S.erase z
  have ht : T ⊆ S := erase_subset _ _
  have row (x : V) (hx : x ∈ S) : ∑ y ∈ T, P x y = 1 - P x z := by
    exact eq_sub_of_add_eq ((sum_erase_add _ _ hz).trans (h.row x hx))
  have hd := sub_nonneg.mpr (h.le_one hz hz)
  have zero (e : 1 - P z z = 0) (x : V) (hx : x ∈ T) : P x z = 0 := by
    have u : P z x ≤ ∑ y ∈ T, P z y := single_le_sum (fun y hy ↦ h.nn z hz y (ht hy)) hx
    rw [row z hz, e] at u
    have b := h.bal x (ht hx) z hz
    rw [le_antisymm u (h.nn z hz x (ht hx)), mul_zero] at b
    exact (mul_eq_zero.mp b).resolve_left (h.pos x (ht hx)).ne'
  constructor
  · refine ⟨fun x hx ↦ h.pos x (ht hx), fun x hx y hy ↦ ?_, fun x hx ↦ ?_,
      fun x hx y hy ↦ ?_⟩
    · exact add_nonneg (h.nn x (ht hx) y (ht hy)) (div_nonneg
        (mul_nonneg (h.nn x (ht hx) z hz) (h.nn z hz y (ht hy))) hd)
    · change (∑ y ∈ T, (P x y + P x z * P z y / (1 - P z z))) = 1
      simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum]
      rw [row x (ht hx), row z hz, ← div_eq_mul_inv]
      by_cases e : 1 - P z z = 0
      · simp [zero e x hx]
      · rw [mul_div_cancel_right₀ _ e, sub_add_cancel]
    · unfold skip
      rw [mul_add, mul_add, h.bal x (ht hx) y (ht hy), ← mul_div_assoc, ← mul_div_assoc,
        ← mul_assoc, ← mul_assoc, h.bal x (ht hx) z hz, h.bal y (ht hy) z hz]
      ring
  · intro f a b hab hf
    let t := if 1 - P z z = 0 then a else (∑ y ∈ T, P z y * f y) / (1 - P z z)
    have lo : (1 - P z z) * a ≤ ∑ y ∈ T, P z y * f y := by
      rw [← row z hz, sum_mul]
      exact sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hf y hy).1 (h.nn z hz y (ht hy))
    have hi : ∑ y ∈ T, P z y * f y ≤ (1 - P z z) * b := by
      rw [← row z hz, sum_mul]
      exact sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hf y hy).2 (h.nn z hz y (ht hy))
    have bt : a ≤ t ∧ t ≤ b := by
      dsimp [t]
      split
      · exact ⟨le_rfl, hab⟩
      · rename_i e
        exact ⟨(le_div_iff₀ (hd.lt_of_ne (Ne.symm e))).2 (by rwa [mul_comm]),
          (div_le_iff₀ (hd.lt_of_ne (Ne.symm e))).2 (by rwa [mul_comm])⟩
    let g := fun x ↦ if x = z then t else f x
    have eg (x : V) (hx : x ∈ T) : g x = f x := ite_eq_right (mem_erase.mp hx).1
    have ez : g z = t := ite_eq_left rfl
    refine ⟨g, fun x hx ↦ ?_, eg, fun x hx ↦ ?_⟩
    · by_cases e : x = z
      · rwa [e, ez]
      · rw [eg x (mem_erase.mpr ⟨e, hx⟩)]
        exact hf x (mem_erase.mpr ⟨e, hx⟩)
    · have decomp : ∑ y ∈ S, P x y * g y = (∑ y ∈ T, P x y * f y) + P x z * t := by
        rw [← sum_erase_add _ _ hz, ez]
        exact congrArg (· + P x z * t) (sum_congr rfl fun y hy ↦ by rw [eg y hy])
      rw [decomp]
      by_cases e : x = z
      · subst x
        rw [ite_eq_right (notMem_erase _ _), ez]
        by_cases u : 1 - P z z = 0
        · rw [u, zero_mul] at lo hi
          rw [le_antisymm hi lo, (sub_eq_zero.mp u).symm, one_mul, zero_add]
        · have eq : t * (1 - P z z) = ∑ y ∈ T, P z y * f y := by
            dsimp [t]; rw [ite_eq_right u, div_mul_cancel₀ _ u]
          linarith
      · rw [ite_eq_left (mem_erase.mpr ⟨e, hx⟩)]
        simp only [skip, add_mul, sum_add_distrib, div_mul_eq_mul_div, mul_assoc]
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
        rw [← div_eq_mul_inv]
        dsimp [t, T]
        split
        · rename_i u
          rw [zero u x (mem_erase.mpr ⟨e, hx⟩), zero_mul, zero_mul, zero_div]
        · rw [mul_div_assoc]

private lemma Chain.restrict (h : Chain S d P) (ht : T ⊆ S) :
    ∃ Q, Chain T d Q ∧ Lifts S P T Q := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    by_cases he : S ⊆ T
    · have := Subset.antisymm he ht
      subst S
      exact ⟨P, h, lifts_self⟩
    obtain ⟨z, hz, hn⟩ := not_subset.mp he
    have hs : T ⊆ S.erase z := fun x hx ↦
      mem_erase.mpr ⟨fun e ↦ hn (e ▸ hx), ht hx⟩
    obtain ⟨k, hk⟩ := h.delete hz
    obtain ⟨Q, hQ, hL⟩ := ih _ (erase_ssubset hz) k hs
    exact ⟨Q, hQ, hk.trans hL hs⟩

private def gain (S : Finset V) (P : V → V → ℝ) (z : V) : ℝ :=
  ∑ x ∈ S.erase z, P x z * P z x

private def diag (S : Finset V) (P : V → V → ℝ) : ℝ :=
  (∑ x ∈ S, P x x) / S.card

private lemma Chain.increase (h : Chain S d P) {z : V} (hz : z ∈ S) :
    (∑ x ∈ S, P x x) - P z z + gain S P z ≤ ∑ x ∈ S.erase z, skip P z x x := by
  rw [← sum_erase_add _ _ hz, add_sub_cancel_right, gain, ← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ add_le_add le_rfl ?_
  have hx' := mem_of_mem_erase hx
  have nn := mul_nonneg (h.nn x hx' z hz) (h.nn z hz x hx')
  rcases (h.le_one hz hz).eq_or_lt with e | e
  · have m : P z x ≤ ∑ y ∈ S.erase z, P z y :=
      single_le_sum (fun y hy ↦ h.nn z hz y (mem_of_mem_erase hy)) hx
    have a : (∑ y ∈ S.erase z, P z y) + P z z = 1 :=
      (sum_erase_add _ _ hz).trans (h.row z hz)
    have : P z x = 0 := by linarith [h.nn z hz x hx']
    simp [this]
  · exact (le_div_iff₀ (sub_pos.mpr e)).2 (mul_le_of_le_one_right nn
      (sub_le_self _ (h.nn z hz z hz)))

/-- If the sum of the two-step returns is large, delete a state to increase the
mean diagonal. The potential compensates for the loss of one state. -/
private lemma Chain.thin (h : Chain S d P) {ε : ℝ} (he : 0 < ε) :
    ∃ T ⊆ S, ∃ Q, Chain T d Q ∧ Lifts S P T Q ∧
      (S.card : ℝ) * exp (diag S P / ε) ≤ T.card * exp (diag T Q / ε) ∧
      ∑ z ∈ T, gain T Q z ≤ ε * T.card := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    by_cases done : ∑ z ∈ S, gain S P z ≤ ε * S.card
    · exact ⟨S, Subset.rfl, P, h, lifts_self, le_rfl, done⟩
    have hn : S.Nonempty := nonempty_iff_ne_empty.mpr (by
      rintro rfl; simp at done)
    have hc : 0 < (S.card : ℝ) := by exact_mod_cast hn.card_pos
    have dm : diag S P * S.card = ∑ x ∈ S, P x x := div_mul_cancel₀ _ hc.ne'
    obtain ⟨z, hz, hl⟩ : ∃ z ∈ S, P z z + ε < diag S P + gain S P z := by
      by_contra! bad
      have u := sum_le_sum bad
      rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul] at u
      exact done (by linarith)
    let T := S.erase z
    have ct : (S.card : ℝ) = T.card + (1 : ℝ) := by
      exact_mod_cast (card_erase_add_one hz).symm
    have hp : 0 < (T.card : ℝ) := by
      by_contra! bad
      have h0 : T = ∅ := card_eq_zero.mp (by exact_mod_cast
        (le_antisymm bad (Nat.cast_nonneg T.card)))
      change P z z + ε < diag S P + ∑ x ∈ T, P x z * P z x at hl
      rw [h0, sum_empty] at hl
      rw [ct, h0, card_empty, Nat.cast_zero, zero_add, mul_one] at dm
      have eq := sum_erase_add S (fun x ↦ P x x) hz
      rw [show S.erase z = ∅ from h0, sum_empty] at eq
      linarith
    obtain ⟨k, hk⟩ := h.delete hz
    obtain ⟨U, hu, R, hr, hR, pot, good⟩ := ih _ (erase_ssubset hz) k
    refine ⟨U, hu.trans (erase_subset _ _), R, hr, hk.trans hR hu, le_trans ?_ pot, good⟩
    have score : ε ≤ (diag T (skip P z) - diag S P) * T.card := by
      have dt : diag T (skip P z) * T.card = ∑ x ∈ T, skip P z x x := div_mul_cancel₀ _ hp.ne'
      rw [ct] at dm
      linarith only [hl, dm, dt, h.increase hz]
    have ratio : 1 ≤ (diag T (skip P z) / ε - diag S P / ε) * T.card := by
      rw [← sub_div, div_mul_eq_mul_div, one_le_div he]
      exact score
    have big := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (diag T (skip P z) / ε - diag S P / ε)) hp.le
    rw [Real.exp_sub, div_mul_eq_mul_div] at big
    rw [mul_comm (T.card : ℝ)]
    exact (le_div_iff₀ (Real.exp_pos _)).mp (by linarith only [ct, ratio, big])

/-! ## Testing for unvisited states

For each target we keep track of the sum of its incoming probabilities so far (its hazard).
The factor in our product test grows to one on a hit, decreases while the target is unvisited,
and drops to one half above a cutoff. At most one factor can benefit from a given step.
-/

private def jump (T : Finset V) (Q : V → V → ℝ) (x y : V) : ℝ :=
  if x ∈ T ∧ x ≠ y then Q x y else 0

private def visits (T : Finset V) (x : V) : ℝ := if x ∈ T then 1 else 0

private structure Rates (K r L t δ : ℝ) : Prop where
  kp : 0 < K
  rp : 0 < r
  lp : 1 ≤ L
  tp : 0 < t
  dp : 0 < δ
  cap : r * exp (2 * (K + 1)) ≤ 1 / 2
  rate : t * K = r
  cost : L * δ ≤ t
  small : δ ≤ 1 / 2
  sparse : exp (-(t * L)) ≤ r / 16

variable {K r L t δ : ℝ} {W Y : Finset V}

private def factor (K r : ℝ) (h : V → ℝ) (A : Finset V) (y : V) : ℝ :=
  if K + 1 < h y then 1 / 2 else if y ∈ A then 1 else 1 - r * exp (2 * h y)

private def test (K r : ℝ) (Y : Finset V) (h : V → ℝ) (A : Finset V) : ℝ :=
  ∏ y ∈ Y, factor K r h A y

private lemma Rates.bounds (u : Rates K r L t δ) (h : V → ℝ) (A : Finset V) (y : V) :
    1 / 2 ≤ factor K r h A y ∧ factor K r h A y ≤ 1 := by
  unfold factor
  split
  · norm_num
  · rename_i he
    split
    · norm_num
    · have hle := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (show 2 * h y ≤ 2 * (K + 1) by linarith)) u.rp.le).trans u.cap
      constructor <;> linarith [mul_pos u.rp (exp_pos (2 * h y))]

private lemma Rates.nn (u : Rates K r L t δ) (h : V → ℝ) (A : Finset V) (y : V) :
    0 ≤ factor K r h A y := le_trans (by norm_num) (u.bounds h A y).1

private lemma Rates.mark (u : Rates K r L t δ) (Y : Finset V) (h : V → ℝ) (A : Finset V) (x : V) :
    test K r Y h A ≤ test K r Y h (insert x A) ∧
      test K r Y h (insert x A) ≤ 2 * test K r Y h A := by
  have same (Z : Finset V) (hz : x ∉ Z) : test K r Z h (insert x A) = test K r Z h A := by
    refine prod_congr rfl fun y hy ↦ ?_
    have hne : y ≠ x := fun e ↦ hz (e ▸ hy)
    simp [factor, hne]
  by_cases hx : x ∈ Y
  · unfold test
    rw [← mul_prod_erase _ _ hx, ← mul_prod_erase Y (factor K r h (insert x A)) hx,
      show (∏ y ∈ Y.erase x, factor K r h (insert x A) y) = _ from
        same _ (notMem_erase _ _), ← mul_assoc]
    have hp := prod_nonneg (s := Y.erase x) (fun y _ ↦ u.nn h A y)
    constructor
    · apply mul_le_mul_of_nonneg_right _ hp
      have hi := (u.bounds h A x).2
      simp only [factor, mem_insert_self, ↓reduceIte] at hi ⊢
      split <;> simp_all
    · exact mul_le_mul_of_nonneg_right (by linarith [(u.bounds h A x).1,
        (u.bounds h (insert x A) x).2]) hp
  · rw [same _ hx]
    exact ⟨le_rfl, le_mul_of_one_le_left (prod_nonneg fun y _ ↦ u.nn h A y) (by norm_num)⟩

private lemma Rates.step (u : Rates K r L t δ) (hQ : Chain T d Q) {x : V} (hx : x ∈ T)
    (hy : Y ⊆ T) (sm : ∀ y ∈ Y, jump T Q x y ≤ δ) (h : V → ℝ) (A : Finset V) (ha : x ∈ A) :
    ∑ z ∈ T, Q x z * test K r Y (h + jump T Q x) (insert z A) ≤ test K r Y h A := by
  let b := h + jump T Q x
  have one (y : V) (hyt : y ∈ T) (hs : jump T Q x y ≤ δ) :
      factor K r b A y + Q x y * (factor K r b (insert y A) y - factor K r b A y) ≤
        factor K r h A y := by
    have bound := (u.bounds h A y).1
    by_cases high : K + 1 < b y
    · simpa [factor, high] using bound
    have low : ¬ K + 1 < h y := by
      have nn : 0 ≤ jump T Q x y := by
        unfold jump
        split
        · exact hQ.nn x hx y hyt
        · exact le_rfl
      change ¬ K + 1 < h y + jump T Q x y at high
      linarith
    simp only [factor, ite_eq_right high, ite_eq_right low, mem_insert_self, ↓reduceIte]
    by_cases seen : y ∈ A
    · simp [seen]
    rw [ite_eq_right seen, ite_eq_right seen]
    have xy : x ≠ y := fun e ↦ seen (e ▸ ha)
    have eq : jump T Q x y = Q x y := ite_eq_left ⟨hx, xy⟩
    rw [eq] at hs
    have hq := hQ.nn x hx y hyt
    have lq := hs.trans u.small
    have key : 1 ≤ (1 - Q x y) * exp (2 * Q x y) := by
      have v := mul_le_mul_of_nonneg_left (add_one_le_exp (2 * Q x y))
        (show 0 ≤ 1 - Q x y by linarith)
      nlinarith
    change 1 - r * exp (2 * (h y + jump T Q x y)) + _ ≤ _
    simp only [b, Pi.add_apply, eq, mul_add (2 : ℝ) (h y), exp_add]
    linarith only [mul_le_mul_of_nonneg_left key (mul_pos u.rp (exp_pos (2 * h y))).le]
  induction Y using Finset.induction_on with
  | empty => simp [test, hQ.row x hx]
  | @insert y Z hn ih =>
    have hm := mem_insert_self y Z
    have hz : Z ⊆ insert y Z := subset_insert _ _
    have sub := ih (hz.trans hy) (fun w hw ↦ sm w (hz hw))
    have hyt := hy hm
    let c := factor K r b A y
    let e := factor K r b (insert y A) y - c
    have ee : 0 ≤ e := by
      simp only [e, c, factor, mem_insert_self, ↓reduceIte]
      split
      · simp
      · split
        · simp
        · linarith [mul_pos u.rp (exp_pos (2 * b y))]
    have base : test K r Z b A ≤ test K r Z h A := by
      refine le_trans ?_ sub
      calc
        _ = ∑ z ∈ T, Q x z * test K r Z b A := by rw [← sum_mul, hQ.row x hx, one_mul]
        _ ≤ _ := sum_le_sum fun z hz' ↦ mul_le_mul_of_nonneg_left (u.mark Z b A z).1
          (hQ.nn x hx z hz')
    have decomp (z : V) : Q x z * test K r (insert y Z) b (insert z A) =
        c * (Q x z * test K r Z b (insert z A)) +
        if y = z then Q x y * e * test K r Z b A else 0 := by
      have ins : test K r (insert y Z) b (insert z A) =
          factor K r b (insert z A) y * test K r Z b (insert z A) := prod_insert hn
      rw [ins]
      by_cases yz : y = z
      · subst z
        have same : test K r Z b (insert y A) = test K r Z b A := by
          refine prod_congr rfl fun w hw ↦ ?_
          have ne : w ≠ y := fun a ↦ hn (a ▸ hw)
          simp [factor, ne]
        rw [same, ite_eq_left rfl]
        dsimp [e]; ring
      · have same : factor K r b (insert z A) y = c := by simp [factor, c, yz]
        rw [same, ite_eq_right yz]; ring
    change (∑ z ∈ T, Q x z * test K r (insert y Z) b (insert z A)) ≤ _
    simp_rw [decomp]
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left hyt]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left sub (u.nn b A y))
      (mul_le_mul_of_nonneg_left base (mul_nonneg (hQ.nn x hx y hyt) ee))) ?_
    rw [← add_mul, show test K r (insert y Z) h A =
      factor K r h A y * test K r Z h A from prod_insert hn]
    exact mul_le_mul_of_nonneg_right (one y hyt (sm y hm)) (prod_nonneg fun z _ ↦ u.nn h A z)

/-! ## Finite path sums -/

private def weight (P : V → V → ℝ) (v : V) {m : ℕ} (w : Fin (m + 1) → V) : ℝ :=
  if w 0 = v then ∏ i : Fin m, P (w i.castSucc) (w i.succ) else 0

private def hazard (T : Finset V) (Q : V → V → ℝ) {l : ℕ} (w : Fin l → V) : V → ℝ :=
  ∑ i, jump T Q (w i)

private def seen (T : Finset V) {l : ℕ} (w : Fin l → V) : Finset V := univ.image w ∩ T

private def recordHit (T A : Finset V) (x : V) : Finset V := if x ∈ T then insert x A else A

private lemma seen_cons (T A : Finset V) {l : ℕ} (w : Fin l → V) (v : V) :
    A ∪ seen T (Fin.cons v w : Fin (l + 1) → V) = recordHit T A v ∪ seen T w := by
  ext y
  by_cases h : v ∈ T
  · simp [seen, recordHit, h, Fin.exists_fin_succ, eq_comm]
    grind
  · simp [seen, recordHit, h, Fin.exists_fin_succ]
    grind

private lemma hazard_cons (T : Finset V) (Q : V → V → ℝ) {l : ℕ} (w : Fin l → V) (v : V) :
    hazard T Q (Fin.cons v w : Fin (l + 1) → V) = jump T Q v + hazard T Q w := by
  simp [hazard, Fin.sum_univ_succ]

variable [Fintype V]

private lemma weight_sum (P : V → V → ℝ) (v : V) {m : ℕ} (f : (Fin (m + 2) → V) → ℝ) :
    ∑ w : Fin (m + 2) → V, weight P v w * f w =
      ∑ z, P v z * ∑ w : Fin (m + 1) → V, weight P z w * f (Fin.cons v w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 2) ↦ V)), Fintype.sum_prod_type]
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  simp [Fin.consEquiv_apply, weight, ite_mul, mul_ite, Fin.prod_univ_succ, mul_assoc]

private lemma Rates.test_bound (u : Rates K r L t δ) (hP : Chain univ d P) (hQ : Chain T d Q)
    (lift : Lifts univ P T Q) (hy : Y ⊆ T) (sm : ∀ x ∈ T, ∀ y ∈ Y, jump T Q x y ≤ δ)
    (v : V) (m : ℕ) :
    ∑ w : Fin (m + 1) → V, weight P v w * test K r Y (hazard T Q w) (seen T w) ≤
      2 * test K r Y 0 ∅ := by
  have ext (h : V → ℝ) (A : Finset V) := lift (fun z ↦ test K r Y h (insert z A))
    (test K r Y h A) (2 * test K r Y h A)
    (le_mul_of_one_le_left (prod_nonneg fun y _ ↦ u.nn h A y) (by norm_num))
    (fun z _ ↦ u.mark Y h A z)
  choose F bound eq row using ext
  have advance (x : V) (h : V → ℝ) (A : Finset V) :
      ∑ z, P x z * F (h + jump T Q x) (recordHit T A x) z ≤ F h A x := by
    rw [row _ _ _ (mem_univ x)]
    by_cases hx : x ∈ T
    · rw [ite_eq_left hx, eq _ _ x hx, recordHit, ite_eq_left hx]
      exact u.step hQ hx hy (sm x hx) h _ (mem_insert_self _ _)
    · have j : jump T Q x = 0 := funext fun y ↦ by simp [jump, hx]
      simp [hx, j, recordHit]
  have main (n : ℕ) (x : V) (h : V → ℝ) (A : Finset V) :
      ∑ w : Fin (n + 1) → V, weight P x w * test K r Y (h + hazard T Q w) (A ∪ seen T w) ≤
        F h A x := by
    induction n generalizing h A x with
    | zero =>
      have a := advance x h A
      have low := sum_le_sum (s := univ) fun z hz ↦ mul_le_mul_of_nonneg_left
        (bound (h + jump T Q x) (recordHit T A x) z hz).1 (hP.nn x (mem_univ x) z hz)
      rw [← sum_mul, hP.row x (mem_univ x), one_mul] at low
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 ↦ V)), Fintype.sum_prod_type]
      have e : A ∪ {x} ∩ T = recordHit T A x := by
        ext y; simp [recordHit]; split <;> grind
      simpa [weight, Fin.consEquiv_apply, seen, hazard, ite_mul, e] using low.trans a
    | succ n ih =>
      rw [weight_sum]
      refine le_trans (sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left ?_
        (hP.nn x (mem_univ x) z hz)) (advance x h A)
      simp_rw [hazard_cons, seen_cons, ← add_assoc]
      exact ih _ _ _
  simpa using (main m v 0 ∅).trans (bound 0 ∅ v (mem_univ v)).2

/-! ## Coding the hazards

One may replace each row by zero or by `L` copies. The average cost of these choices, with
weights `1 - 1/L` and `1/L`, is small: the linear error cancels, and the squared norm of a
row on the target columns is at most `δ`. Only the multiplicities, not the order, are needed.
-/

private def sizeCode (k : V → ℕ) : ℝ := ∑ x, (k x : ℝ)

private def estimate (T : Finset V) (Q : V → V → ℝ) (L : ℝ) (k : V → ℕ) (y : V) : ℝ :=
  ∑ x, L * k x * jump T Q x y

private def loss (W : Finset V) (h p : V → ℝ) : ℝ := ∑ y ∈ W, (h y - p y) ^ 2

private def codes (T : Finset V) (l : ℕ) : Finset (V → ℕ) :=
  Fintype.piFinset fun x ↦ if x ∈ T then range (l + 1) else {0}

private def countIn (T : Finset V) {l : ℕ} (w : Fin l → V) : ℝ := ∑ i, visits T (w i)

omit [Fintype V] in
private lemma Chain.jump_sum (hQ : Chain T d Q) (hw : W ⊆ T) (x : V) :
    ∑ y ∈ W, jump T Q x y ≤ 1 := by
  by_cases hx : x ∈ T
  · rw [← hQ.row x hx]
    refine (sum_le_sum fun y hy ↦ show jump T Q x y ≤ Q x y by
      unfold jump; split <;> first | exact le_rfl | exact hQ.nn x hx y (hw hy)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hw fun y hy _ ↦ hQ.nn x hx y hy
  · simp [jump, hx]

omit [Fintype V] in
private lemma Rates.round_step (u : Rates K r L t δ) (hQ : Chain T d Q) (hw : W ⊆ T)
    (sm : ∀ x ∈ T, ∀ y ∈ W, jump T Q x y ≤ δ) {x : V} (hx : x ∈ T) (h p : V → ℝ) :
    loss W (jump T Q x + h) p ≤ loss W h p + 3 * t ∨
    2 * t * L + loss W (jump T Q x + h) (L • jump T Q x + p) ≤ loss W h p + 3 * t := by
  let q := jump T Q x
  have sq : ∑ y ∈ W, q y ^ 2 ≤ δ := by
    refine le_trans (b := δ * ∑ y ∈ W, q y) ?_
      (mul_le_of_le_one_right u.dp.le (hQ.jump_sum hw x))
    rw [mul_sum]
    refine sum_le_sum fun y hy ↦ ?_
    rw [sq]
    apply mul_le_mul_of_nonneg_right (sm x hx y hy)
    unfold q jump
    split
    · exact hQ.nn x hx y (hw hy)
    · exact le_rfl
  have avg : (L - 1) * loss W (q + h) p + loss W (q + h) (L • q + p) =
      L * loss W h p + L * ((L - 1) * ∑ y ∈ W, q y ^ 2) := by
    unfold loss
    simp only [mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  have sq' := (mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr u.lp)).trans
    ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) u.dp.le).trans u.cost)
  by_contra! bad
  have a := mul_le_mul_of_nonneg_left bad.1.le (sub_nonneg.mpr u.lp)
  have b := mul_le_mul_of_nonneg_left sq' (zero_le_one.trans u.lp)
  linarith only [a, b, avg, bad.2]

private lemma Rates.round (u : Rates K r L t δ) (hQ : Chain T d Q) (hw : W ⊆ T)
    (sm : ∀ x ∈ T, ∀ y ∈ W, jump T Q x y ≤ δ) {l : ℕ} (w : Fin l → V) :
    ∃ k ∈ codes T l, 2 * t * L * sizeCode k + loss W (hazard T Q w) (estimate T Q L k) ≤
      3 * t * countIn T w := by
  induction l with
  | zero =>
    refine ⟨0, Fintype.mem_piFinset.mpr fun x ↦ ?_, ?_⟩
    · by_cases h : x ∈ T <;> simp [h]
    · simp [sizeCode, loss, hazard, estimate, countIn]
  | succ l ih =>
    obtain ⟨x, v, rfl⟩ : ∃ x : V, ∃ v : Fin l → V, w = Fin.cons x v :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    obtain ⟨k, hk, he⟩ := ih v
    have ok (y : V) : k y ∈ if y ∈ T then range (l + 1) else ({0} : Finset ℕ) :=
      Fintype.mem_piFinset.mp hk y
    have ok' : k ∈ codes T (l + 1) := by
      apply Fintype.mem_piFinset.mpr
      intro y
      have m := ok y
      by_cases hy : y ∈ T
      · simp [hy] at m ⊢; omega
      · simpa [hy] using m
    rw [hazard_cons, show countIn T (Fin.cons x v : Fin (l + 1) → V) =
      visits T x + countIn T v by simp [countIn, Fin.sum_univ_succ]]
    by_cases hx : x ∈ T
    · rw [visits, ite_eq_left hx]
      rcases u.round_step hQ hw sm hx (hazard T Q v) (estimate T Q L k) with a | a
      · exact ⟨k, ok', by linarith⟩
      let j := fun y ↦ k y + if x = y then 1 else 0
      have hj : j ∈ codes T (l + 1) := by
        apply Fintype.mem_piFinset.mpr
        intro y
        by_cases hy : x = y
        · subst y
          have m := ok x
          simp [j, hx] at m ⊢; omega
        · simpa [j, hy] using Fintype.mem_piFinset.mp ok' y
      have sz : sizeCode j = sizeCode k + 1 := by
        simp [sizeCode, j, Nat.cast_ite, sum_add_distrib]
      have pred : estimate T Q L j = L • jump T Q x + estimate T Q L k := by
        ext y
        simp [estimate, j, Nat.cast_ite, mul_add, add_mul, sum_add_distrib, mul_ite, ite_mul,
          add_comm]
      refine ⟨j, hj, ?_⟩
      rw [sz, pred]
      linarith
    · exact ⟨k, ok', by simpa [show jump T Q x = 0 by ext; simp [jump, hx], visits, hx] using he⟩

private def selected (W : Finset V) (K : ℝ) (p : V → ℝ) : Finset V := W.filter fun y ↦ p y ≤ K

omit [Fintype V] in
private lemma Rates.finish (u : Rates K r L t δ) {A : Finset V} (hw : W ⊆ A) (h p : V → ℝ) :
    exp (-loss W h p) ≤ test K r (selected W K p) h A := by
  rw [loss, ← sum_neg_distrib, exp_sum, test, selected, prod_filter]
  refine prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) (fun y hy ↦ ?_)
  have small : exp (-((h y - p y) ^ 2)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  split
  · rename_i low
    by_cases high : K + 1 < h y
    · have ge : 2 ≤ exp ((h y - p y) ^ 2) := by
        refine le_trans ?_ (add_one_le_exp _)
        nlinarith [show 1 < h y - p y by linarith]
      rw [exp_neg, inv_eq_one_div]
      exact le_trans (one_div_le_one_div_of_le (by norm_num) ge) (u.bounds h A y).1
    · simpa [factor, high, hw hy] using small
  · exact small

private lemma Rates.start (u : Rates K r L t δ) (hQ : Chain T d Q) (hw : W ⊆ T) (k : V → ℕ) :
    test K r (selected W K (estimate T Q L k)) 0 ∅ ≤
      exp (-r * W.card + t * L * sizeCode k) := by
  let p := estimate T Q L k
  have lp := zero_le_one.trans u.lp
  have pos (y : V) (hy : y ∈ W) : 0 ≤ p y := by
    refine sum_nonneg fun x _ ↦ mul_nonneg (by positivity) ?_
    unfold jump
    split
    · rename_i h
      exact hQ.nn x h.1 y (hw hy)
    · exact le_rfl
  have mass : ∑ y ∈ W, p y ≤ L * sizeCode k := by
    unfold p estimate sizeCode
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) (hQ.jump_sum hw x)
  refine le_trans (b := exp (∑ y ∈ W, (-r + t * p y))) ?_ ?_
  · rw [test, selected, prod_filter, exp_sum]
    refine prod_le_prod₀ (fun y _ ↦ ?_) (fun y hy ↦ ?_)
    · split
      · exact u.nn 0 ∅ y
      · exact zero_le_one
    · have hi := add_one_le_exp (-r + t * p y)
      change (if p y ≤ K then _ else _) ≤ _
      split
      · have a := u.kp
        simp only [factor, Pi.zero_apply, show ¬ K + 1 < 0 by linarith, notMem_empty,
          ↓reduceIte, mul_zero, exp_zero, mul_one]
        linarith [mul_nonneg u.tp.le (pos y hy)]
      · rename_i e
        linarith [mul_le_mul_of_nonneg_left (le_of_not_ge e) u.tp.le, u.rate]
  · rw [exp_le_exp, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left mass u.tp.le]

private lemma Rates.total (u : Rates K r L t δ) (T : Finset V) (l : ℕ) :
    ∑ k ∈ codes T l, exp (-(t * L) * sizeCode k) ≤ exp (r / 8 * T.card) := by
  have rsmall : r ≤ 1 / 2 := by
    have kp := u.kp
    exact (le_mul_of_one_le_right u.rp.le (one_le_exp_iff.mpr
      (show 0 ≤ 2 * (K + 1) by linarith))).trans u.cap
  have geom (n : ℕ) : ∑ i ∈ range n, exp (-(t * L) * (i : ℝ)) ≤ 1 + r / 8 := by
    induction n with
    | zero => simp; linarith [u.rp]
    | succ n ih =>
      rw [sum_range_succ']
      simp only [Nat.cast_add_one, mul_add, mul_one, exp_add, ← sum_mul, Nat.cast_zero,
        mul_zero, exp_zero]
      have h := mul_le_mul_of_nonneg_right ih (exp_pos (-(t * L))).le
      have a := mul_le_mul_of_nonneg_right (show 1 + r / 8 ≤ 2 by linarith) (exp_pos (-(t * L))).le
      linarith only [h, a, u.sparse]
  simp only [sizeCode, mul_sum, exp_sum, codes]
  rw [← prod_univ_sum (fun x : V ↦ if x ∈ T then range (l + 1) else {0})
    (fun _ i ↦ exp (-(t * L) * (i : ℝ)))]
  have eq : exp (r / 8 * T.card) = ∏ x : V, if x ∈ T then exp (r / 8) else 1 := by
    rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const, mul_comm, exp_nat_mul]
  rw [eq]
  refine prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ (exp_pos _).le) (fun x _ ↦ ?_)
  by_cases hx : x ∈ T
  · rw [ite_eq_left hx, ite_eq_left hx]
    exact (geom _).trans (by linarith [add_one_le_exp (r / 8)])
  · simp [hx]

private def ticket (T W : Finset V) (Q : V → V → ℝ) (K r L t : ℝ) (k : V → ℕ)
    {l : ℕ} (w : Fin l → V) : ℝ :=
  exp (-(2 * t * L * sizeCode k)) *
    test K r (selected W K (estimate T Q L k)) (hazard T Q w) (seen T w)

private lemma Rates.win (u : Rates K r L t δ) (hQ : Chain T d Q) (hw : W ⊆ T)
    (sm : ∀ x ∈ T, ∀ y ∈ W, jump T Q x y ≤ δ) {l : ℕ} (w : Fin l → V)
    (cov : Function.Surjective w) :
    exp (-(3 * t * countIn T w)) ≤ ∑ k ∈ codes T l, ticket T W Q K r L t k w := by
  obtain ⟨k, hk, he⟩ := u.round hQ hw sm w
  have sub : W ⊆ seen T w := fun y hy ↦ mem_inter.mpr
    ⟨mem_image.mpr (by obtain ⟨i, hi⟩ := cov y; exact ⟨i, mem_univ _, hi⟩), hw hy⟩
  refine le_trans ?_ (single_le_sum (f := fun k ↦ ticket T W Q K r L t k w)
    (fun _ _ ↦ mul_nonneg (exp_pos _).le (prod_nonneg fun y _ ↦ u.nn _ _ y)) hk)
  refine le_trans (exp_le_exp.mpr (neg_le_neg he)) ?_
  rw [neg_add, exp_add]
  exact mul_le_mul_of_nonneg_left (u.finish sub _ _) (exp_pos _).le

private lemma Rates.weighted (u : Rates K r L t δ) (hP : Chain univ d P) (hQ : Chain T d Q)
    (lift : Lifts univ P T Q) (hw : W ⊆ T) (sm : ∀ x ∈ T, ∀ y ∈ W, jump T Q x y ≤ δ)
    {m : ℕ} (v : V) (M : (Fin (m + 1) → V) → ℝ) (nn : ∀ w, 0 ≤ M w)
    (le : ∀ w, M w ≤ weight P v w) (cov : ∀ w, 0 < M w → Function.Surjective w) :
    ∑ w, M w * exp (-(3 * t * countIn T w)) ≤ 2 * exp (-r * W.card + r / 8 * T.card) := by
  have each (k : V → ℕ) :
      ∑ w : Fin (m + 1) → V, weight P v w * ticket T W Q K r L t k w ≤
        2 * exp (-r * W.card) * exp (-(t * L) * sizeCode k) := by
    have hy := (filter_subset (fun y ↦ estimate T Q L k y ≤ K) W).trans hw
    have e := u.test_bound hP hQ lift hy (fun x hx y h ↦ sm x hx y (mem_filter.mp h).1) v m
    have b := e.trans (mul_le_mul_of_nonneg_left (u.start hQ hw k) (by norm_num))
    simp only [ticket, mul_left_comm (weight P v _) (exp _), ← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left b (exp_pos _).le) ?_
    rw [mul_left_comm, ← exp_add, mul_assoc 2 (exp _) (exp _), ← exp_add]
    apply le_of_eq
    congr 2
    ring
  have point (w : Fin (m + 1) → V) : M w * exp (-(3 * t * countIn T w)) ≤
      ∑ k ∈ codes T (m + 1), weight P v w * ticket T W Q K r L t k w := by
    rw [← mul_sum]
    have pos : 0 ≤ ∑ k ∈ codes T (m + 1), ticket T W Q K r L t k w :=
      sum_nonneg fun k _ ↦ mul_nonneg (exp_pos _).le (prod_nonneg fun y _ ↦ u.nn _ _ y)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le w) pos)
    rcases (nn w).eq_or_lt with e | e
    · rw [← e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (u.win hQ hw sm w (cov w e)) e.le
  refine le_trans (sum_le_sum (fun w _ ↦ point w)) ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum fun k _ ↦ each k) ?_
  rw [← mul_sum, exp_add (-r * W.card), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (u.total T _) (by positivity)

/-- The visit budget need only hold on average over covering paths. -/
private lemma Rates.cover (u : Rates K r L t δ) (hP : Chain univ d P) (hQ : Chain T d Q)
    (lift : Lifts univ P T Q) (hw : W ⊆ T) (sm : ∀ x ∈ T, ∀ y ∈ W, jump T Q x y ≤ δ)
    (large : (T.card : ℝ) ≤ 2 * W.card) {m : ℕ} (v : V) (M : (Fin (m + 1) → V) → ℝ)
    (nn : ∀ w, 0 ≤ M w) (le : ∀ w, M w ≤ weight P v w)
    (cov : ∀ w, 0 < M w → Function.Surjective w)
    (budget : ∑ w, M w * countIn T w ≤ K / 24 * T.card * ∑ w, M w) :
    ∑ w, M w ≤ 2 * exp (-(r / 4 * T.card)) := by
  let a := r / 8 * T.card
  have tangent : ∑ w, M w ≤ exp a * ∑ w, M w * exp (-(3 * t * countIn T w)) := by
    have lin : 3 * t * (∑ w, M w * countIn T w) ≤ a * ∑ w, M w := by
      refine le_trans (mul_le_mul_of_nonneg_left budget (by have := u.tp; positivity)) ?_
      dsimp [a]; rw [← u.rate]; exact le_of_eq (by ring)
    calc
      _ ≤ ∑ w, (a * M w - 3 * t * (M w * countIn T w) + M w) := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
        linarith only [lin]
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun w _ ↦ ?_
        rw [mul_left_comm (exp a), ← exp_add]
        linarith only [mul_le_mul_of_nonneg_left
          (add_one_le_exp (a + -(3 * t * countIn T w))) (nn w)]
  have b := u.weighted hP hQ lift hw sm v M nn le cov
  refine tangent.trans ((mul_le_mul_of_nonneg_left b (exp_pos a).le).trans ?_)
  rw [mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  dsimp [a]
  linarith only [mul_le_mul_of_nonneg_left large u.rp.le]

/-! ## Finding many target columns -/

omit [Fintype V] [DecidableEq V] in
private lemma many_small {f : V → ℝ} {a : ℝ} (ha : 0 < a) (nn : ∀ y ∈ S, 0 ≤ f y)
    (h : 2 * ∑ y ∈ S, f y ≤ a * S.card) :
    (S.card : ℝ) ≤ 2 * (S.filter fun y ↦ f y ≤ a).card := by
  let B := S.filter fun y ↦ ¬ f y ≤ a
  have p : (B.card : ℝ) * a ≤ ∑ y ∈ S, f y := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun y hy ↦ (not_le.mp (mem_filter.mp hy).2).le).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ ↦ nn i hi)
  have eq : ((S.filter fun y ↦ f y ≤ a).card : ℝ) + B.card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (fun y ↦ f y ≤ a) (s := S)
  have b : 2 * (B.card : ℝ) ≤ S.card := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [p, h]
  linarith

omit [Fintype V] in
private lemma Chain.spread (h : Chain S d P) {D : ℝ} (hd : 0 < D) (hp : 0 < δ)
    (lo : ∀ x ∈ S, 1 ≤ d x) (hi : ∀ x ∈ S, d x ≤ D)
    (small : 2 * (∑ y ∈ S, gain S P y) ≤ δ ^ 2 / D * S.card) :
    ∃ W ⊆ S, (S.card : ℝ) ≤ 2 * W.card ∧ ∀ x ∈ S, ∀ y ∈ W, jump S P x y ≤ δ := by
  have nn (y : V) (hy : y ∈ S) (x : V) (hx : x ∈ S.erase y) :=
    mul_nonneg (h.nn x (mem_of_mem_erase hx) y hy) (h.nn y hy x (mem_of_mem_erase hx))
  refine ⟨_, filter_subset _ _, many_small (by positivity) (fun y hy ↦ sum_nonneg (nn y hy))
    small, fun x hx y hy ↦ ?_⟩
  obtain ⟨hys, he⟩ := mem_filter.mp hy
  unfold jump
  split
  · rename_i a
    have z := (single_le_sum (nn y hys) (mem_erase.mpr ⟨a.2, hx⟩)).trans he
    have p := h.nn x hx y hys
    have b : P x y ≤ D * P y x := calc
      _ ≤ d x * P x y := le_mul_of_one_le_left p (lo x hx)
      _ = d y * P y x := h.bal x hx y hys
      _ ≤ _ := mul_le_mul_of_nonneg_right (hi y hys) (h.nn y hys x hx)
    nlinarith only [mul_le_mul_of_nonneg_left b p, (le_div_iff₀ hd).mp z, hp]
  · exact hp.le

private lemma Chain.diffuse (h : Chain (univ : Finset V) d P) (hp : 0 < δ)
    (edge : ∀ x y, x ≠ y → d x * P x y ≤ 1)
    (few : 2 * ((univ.filter fun x ↦ d x ≤ 1 / δ).card : ℝ) ≤ δ * Fintype.card V) :
    ∃ W : Finset V, (Fintype.card V : ℝ) ≤ 2 * W.card ∧
      ∀ x ∈ (univ : Finset V), ∀ y ∈ W, jump univ P x y ≤ δ := by
  let B := univ.filter fun x ↦ d x ≤ 1 / δ
  let f := fun y ↦ ∑ x ∈ B, P x y
  have nn (y : V) (_ : y ∈ (univ : Finset V)) : 0 ≤ f y :=
    sum_nonneg fun x _ ↦ h.nn x (mem_univ _) y (mem_univ _)
  have tot : 2 * ∑ y, f y ≤ δ * (univ : Finset V).card := by
    unfold f
    rw [sum_comm]
    simpa [h.row, B] using (show 2 * (B.card : ℝ) ≤ δ * Fintype.card V from few)
  refine ⟨_, by simpa only [card_univ] using many_small hp nn tot, fun x hx y hy ↦ ?_⟩
  unfold jump
  split
  · rename_i e
    by_cases hb : x ∈ B
    · exact (single_le_sum (fun i _ ↦ h.nn i (mem_univ _) y (mem_univ _)) hb).trans
        (mem_filter.mp hy).2
    · have big : 1 / δ < d x := lt_of_not_ge fun le ↦ hb (mem_filter.mpr ⟨hx, le⟩)
      exact le_of_mul_le_mul_left ((edge x y e.2).trans ((div_lt_iff₀ hp).mp big).le) (h.pos x hx)
  · exact hp.le

private def load {m : ℕ} (M : (Fin (m + 1) → V) → ℝ) (x : V) : ℝ :=
  ∑ w, M w * countIn {x} w

private lemma load_sum {m : ℕ} (M : (Fin (m + 1) → V) → ℝ) (T : Finset V) :
    ∑ x ∈ T, load M x = ∑ w, M w * countIn T w := by
  unfold load countIn
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← mul_sum, sum_comm]
  exact congrArg (M w * ·) (sum_congr rfl fun i _ ↦ by simp [visits])

private lemma count_total {m : ℕ} (M : (Fin (m + 1) → V) → ℝ) :
    ∑ w, M w * countIn univ w = (m + 1 : ℝ) * ∑ w, M w := by
  simp [countIn, visits, ← sum_mul, mul_comm]

private lemma light_states {m : ℕ} (M : (Fin (m + 1) → V) → ℝ) (nn : ∀ w, 0 ≤ M w)
    (pos : 0 < ∑ w, M w) (k : 0 < K) (B : Finset V) (big : 2 * (m + 1 : ℝ) ≤ K / 24 * B.card) :
    ∃ S ⊆ B, (B.card : ℝ) ≤ 2 * S.card ∧
      ∀ T ⊆ S, ∑ w, M w * countIn T w ≤ K / 24 * T.card * ∑ w, M w := by
  have n (x : V) : 0 ≤ load M x := by
    refine sum_nonneg fun w _ ↦ mul_nonneg (nn w) (sum_nonneg fun i _ ↦ ?_)
    unfold visits; split <;> norm_num
  have h : 2 * (∑ x ∈ B, load M x) ≤ K / 24 * (∑ w, M w) * B.card := by
    have b := sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun x _ _ ↦ n x)
    rw [load_sum M univ, count_total] at b
    linarith only [mul_le_mul_of_nonneg_right big pos.le, b]
  refine ⟨_, filter_subset _ _, many_small (by positivity) (fun x _ ↦ n x) h, fun T ht ↦ ?_⟩
  rw [← load_sum]
  refine le_trans (sum_le_sum fun x hx ↦ (mem_filter.mp (ht hx)).2) ?_
  rw [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

omit [Fintype V] [DecidableEq V] in
private lemma Chain.size (h : Chain S d P) : 0 ≤ diag S P ∧ diag S P ≤ 1 := by
  have nn : 0 ≤ ∑ y ∈ S, P y y := sum_nonneg fun y hy ↦ h.nn y hy y hy
  refine ⟨div_nonneg nn (by positivity), ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [diag]
  have p : 0 < (S.card : ℝ) := by exact_mod_cast hs.card_pos
  rw [diag, div_le_iff₀ p, one_mul]
  simpa using sum_le_sum (fun y hy ↦ h.le_one hy hy)

private lemma Chain.thin_bound (h : Chain (univ : Finset V) d P) (lo : ∀ x, 1 ≤ d x)
    {D : ℝ} (hd : 0 < D) (u : Rates K r L t δ) {m : ℕ} (v : V)
    (M : (Fin (m + 1) → V) → ℝ) (nn : ∀ w, 0 ≤ M w) (le : ∀ w, M w ≤ weight P v w)
    (cov : ∀ w, 0 < M w → Function.Surjective w) (pos : 0 < ∑ w, M w)
    (big : 2 * (m + 1 : ℝ) ≤ K / 24 * (univ.filter fun x ↦ d x ≤ D).card) :
    ∑ w, M w ≤ 2 * exp (-(r / 4 * ((univ.filter fun x ↦ d x ≤ D).card /
      (2 * exp (1 / (δ ^ 2 / D / 2)))))) := by
  let B := univ.filter fun x ↦ d x ≤ D
  let ε := δ ^ 2 / D / 2
  have hp : 0 < ε := by have := u.dp; unfold ε; positivity
  obtain ⟨S, hs, bs, budget⟩ := light_states M nn pos u.kp B big
  obtain ⟨Q, hQ, lift⟩ := h.restrict (subset_univ S)
  obtain ⟨T, ht, R, hR, lift', pot, gain'⟩ := hQ.thin hp
  obtain ⟨W, hw, large, sm⟩ := hR.spread hd u.dp (fun x _ ↦ lo x)
    (fun x hx ↦ (mem_filter.mp (hs (ht hx))).2) (by unfold ε at gain'; linarith)
  have lb : (S.card : ℝ) ≤ T.card * exp (1 / ε) := by
    refine le_trans (le_mul_of_one_le_right (by positivity)
      (one_le_exp_iff.mpr (div_nonneg hQ.size.1 hp.le))) (pot.trans ?_)
    gcongr
    exact hR.size.2
  have size : (B.card : ℝ) / (2 * exp (1 / ε)) ≤ T.card := by
    rw [div_le_iff₀ (by positivity)]; linarith only [bs, lb]
  refine (u.cover h hR (lift.trans lift' ht) hw sm large v M nn le cov (budget T ht)).trans ?_
  have := u.rp
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left size (by positivity)))) (by norm_num)

private lemma rates_exist (hk : 0 < K) : ∃ r L t δ, Rates K r L t δ := by
  let r := 1 / 2 / exp (2 * (K + 1))
  let t := r / K
  let L := 1 + 16 / r / t
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < t := by unfold t; positivity
  have hl : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have lp : 0 < L := zero_lt_one.trans_le hl
  refine ⟨r, L, t, min (1 / 2) (t / L), hk, hr, hl, ht, by positivity, ?_,
    div_mul_cancel₀ _ hk.ne', ?_, min_le_left _ _, ?_⟩
  · exact (div_mul_cancel₀ _ (exp_pos _).ne').le
  · rw [mul_comm, ← le_div_iff₀ lp]
    exact min_le_right _ _
  · have h : 16 / r ≤ t * L := by
      rw [mul_comm, ← div_le_iff₀ ht]
      exact le_add_of_nonneg_left zero_le_one
    have h' : 16 / r ≤ exp (t * L) := h.trans ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _))
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [(div_le_iff₀ hr).mp h']

private def PathBound (B a : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : V → ℝ) (P : V → V → ℝ),
    Chain univ d P → (∀ x, 1 ≤ d x) → (∀ x y, x ≠ y → d x * P x y ≤ 1) →
    ∀ (m : ℕ) (v : V) (M : (Fin (m + 1) → V) → ℝ),
      (m + 1 : ℝ) ≤ B * Fintype.card V → (∀ w, 0 ≤ M w) → (∀ w, M w ≤ weight P v w) →
      (∀ w, 0 < M w → Function.Surjective w) → ∑ w, M w ≤ 2 * exp (-(a * Fintype.card V))

/-- For few states of small degree the original chain suffices. Otherwise we first remove
frequently visited states from the low-degree set, then thin its trace. -/
private lemma cover_bound {B : ℝ} (hb : 0 < B) :
    ∃ a : ℝ, 0 < a ∧ PathBound B a := by
  obtain ⟨r, L, t, δ, u⟩ := rates_exist (show 0 < 24 * B by positivity)
  have hp := u.dp
  let D := 1 / δ
  let K := 96 * B / δ
  have hd : 0 < D := by unfold D; positivity
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨s, L', t', η, u'⟩ := rates_exist kp
  have hr := u.rp
  have hs := u'.rp
  let Z := 2 * exp (1 / (η ^ 2 / D / 2))
  have hz : 0 < Z := by unfold Z; positivity
  let a := min (r / 4) (s / 4 * (δ / 2 / Z))
  refine ⟨a, by unfold a; positivity, ?_⟩
  intro V inst de d P h lo edge m v M len nn le cov
  rcases (sum_nonneg (s := univ) (fun w _ ↦ nn w)).eq_or_lt with zero | pos
  · rw [← zero]; positivity
  let S := univ.filter fun x ↦ d x ≤ D
  by_cases few : 2 * (S.card : ℝ) ≤ δ * Fintype.card V
  · obtain ⟨W, large, sm⟩ := h.diffuse hp edge few
    rw [← card_univ] at large
    have budget : ∑ w, M w * countIn univ w ≤ 24 * B / 24 * (univ : Finset V).card * ∑ w, M w := by
      rw [count_total, card_univ]
      exact mul_le_mul_of_nonneg_right (by linarith only [len]) pos.le
    refine (u.cover h h lifts_self (subset_univ W) sm large v M nn le cov budget).trans ?_
    rw [card_univ]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))) (by norm_num)
  · have many : δ / 2 * (Fintype.card V : ℝ) ≤ S.card := by linarith only [few]
    have big : 2 * (m + 1 : ℝ) ≤ K / 24 * S.card := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left many (show 0 ≤ K / 24 by positivity))
      have eq : K / 24 * (δ / 2 * (Fintype.card V : ℝ)) = 2 * (B * Fintype.card V) := by
        unfold K; field_simp; ring
      rw [eq]; linarith only [len]
    refine (h.thin_bound lo hd u' v M nn le cov pos big).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp, neg_le_neg_iff]
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) ?_
    rw [mul_assoc, div_mul_eq_mul_div (δ / 2) Z]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right many hz.le)
      (show 0 ≤ s / 4 by positivity)

/-! ## Applying the estimate to simple graphs -/

variable {n : ℕ}

private lemma graph_bound {a B : ℝ} (general : PathBound B a)
    (G : SimpleGraph (Fin n)) (v : Fin n) (m : ℕ) (len : (m + 1 : ℝ) ≤ B * n) :
    coverProb G v m ≤ 2 * exp (-(a * n)) := by
  classical
  let N := fun x ↦ univ.filter (G.Adj x)
  -- Complete the zero rows at isolated vertices with a self-loop. These extra transitions
  -- never contribute to the sum over adjacent covering paths.
  let d := fun x ↦ if (N x).card = 0 then (1 : ℝ) else ((N x).card : ℝ)
  let P := fun x y ↦ (if G.Adj x y then (d x)⁻¹ else 0) +
    if x = y then (if (N x).card = 0 then 1 else 0) else 0
  have lo (x : Fin n) : 1 ≤ d x := by
    unfold d
    split
    · exact le_rfl
    · rename_i h; exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have pos (x : Fin n) : 0 < d x := zero_lt_one.trans_le (lo x)
  have flow (x y : Fin n) (ne : x ≠ y) : d x * P x y = if G.Adj x y then 1 else 0 := by
    simp [P, ne, mul_ite, (pos x).ne']
  have hp (x y : Fin n) : 0 ≤ P x y := by
    have := pos x
    unfold P; split_ifs <;> positivity
  have chain : Chain univ d P := by
    refine ⟨fun x _ ↦ pos x, fun x _ y _ ↦ hp x y, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · simp only [P, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change (↑(N x).card : ℝ) * (d x)⁻¹ + _ = 1
      by_cases h : (N x).card = 0
      · simp [d, h]
      · rw [ite_eq_right h, add_zero, show d x = ((N x).card : ℝ) from ite_eq_right h]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h)
    · by_cases e : x = y
      · rw [e]
      · rw [flow x y e, flow y x (Ne.symm e), G.adj_comm]
  have edge (x y : Fin n) (ne : x ≠ y) : d x * P x y ≤ 1 := by
    rw [flow x y ne]; split <;> norm_num
  let ok := fun w : Fin (m + 1) → Fin n ↦ w 0 = v ∧
    (∀ i : Fin m, G.Adj (w i.castSucc) (w i.succ)) ∧ Function.Surjective w
  let M := fun w ↦ if ok w then weight P v w else 0
  have nn (w : Fin (m + 1) → Fin n) : 0 ≤ weight P v w := by
    unfold weight
    split
    · exact prod_nonneg fun i _ ↦ hp _ _
    · exact le_rfl
  have b := general (Fin n) d P chain lo edge m v M (by simpa using len)
    (fun w ↦ by unfold M; split <;> first | exact nn w | exact le_rfl)
    (fun w ↦ by unfold M; split <;> first | exact nn w | exact le_rfl)
    (fun w hw ↦ by
      by_cases e : ok w
      · exact e.2.2
      · simp [M, e] at hw)
  rw [Fintype.card_fin] at b
  refine le_trans (le_of_eq ?_) b
  unfold M coverProb
  rw [← sum_filter]
  refine sum_congr rfl fun w hw ↦ ?_
  have h : ok w := (mem_filter.mp hw).2
  rw [weight, ite_eq_left h.1]
  refine prod_congr rfl fun i _ ↦ ?_
  have adj := h.2.1 i
  have deg : (N (w i.castSucc)).card ≠ 0 :=
    (card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, adj⟩⟩).ne'
  change ((N (w i.castSucc)).card : ℝ)⁻¹ = _
  simp [P, d, adj, adj.ne, -Finset.card_eq_zero, deg]

/-! ## The uniform exponential bound -/

/--
Resolved true: Dubroff and Kahn proved Benjamini's conjecture: for every `C` there is `ε > 0` with
`Pr({X₀, …, X_{Cn}} = V) < e^{-εn}` for simple random walk on any simple `n`-vertex graph; here `c =
e^{-ε}`, and the bound is asserted for all large `n`. Source: I. Benjamini, Random Planar Metrics,
Section 4.1 (cover-time conjecture); resolution: Q. Dubroff and J. Kahn, Linear cover time is
exponentially unlikely, Ann. Probab. 53 (2025), doi:10.1214/24-AOP1699, arXiv:2109.01237, Theorem
1.1: for any C there is ε > 0 such that for any simple graph G on V of size n and an ordinary random
walk X₀, X₁, … on G (with any rule for X₀), Pr({X₀, …, X_{Cn}} = V) < e^{-εn}; abstract: "Proving a
2009 conjecture of Itai Benjamini", https://arxiv.org/abs/2109.01237.
-/
public theorem linearCoverTimeExponentiallyUnlikely_holds :
    linearCoverTimeExponentiallyUnlikely := by
  intro C hC
  obtain ⟨a, ha, bound⟩ := cover_bound (show 0 < C + 1 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / a)
  refine ⟨exp (-(a / 2)), exp_lt_one_iff.mpr (by linarith), N + 1, ?_⟩
  intro n hn G v
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2 : 2 / a ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast (show N ≤ n by omega))
  have scale : 2 ≤ exp (a * n / 2) := by
    exact le_trans (by linarith only [(div_le_iff₀ ha).mp hn2]) (add_one_le_exp _)
  have len : (↑⌊C * n⌋₊ : ℝ) + 1 ≤ (C + 1) * n := by
    linarith only [hn1, Nat.floor_le (show 0 ≤ C * n by positivity)]
  refine (graph_bound bound G v _ len).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right scale (exp_pos _).le) ?_
  rw [← exp_add, ← exp_nat_mul]
  exact le_of_eq (congrArg exp (by ring))

end MathlibExt.Probability.LinearCoverTimeExponentiallyUnlikelyAMR99Problem0083Wanted
