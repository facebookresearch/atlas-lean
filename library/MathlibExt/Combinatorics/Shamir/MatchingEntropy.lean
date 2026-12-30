/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Pi
public import MathlibExt.Combinatorics.Shamir.MatchingOrder
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An entropy bound for distributions on triple matchings -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## The joint exposure law of a random matching and an independent order -/

section
open Finset Real

/-- **Labels of the vertices.** For a natural number $n$, the vertex set is the set of integers
$0\le v<3n$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 1, Theorem 1.2)][kahn2023shamir]. -/
abbrev Vertex (n : ℕ) := Fin (3 * n)

/-- **Candidate vertex subsets.** A candidate is a finite subset of the $3n$ labelled vertices.
The condition that it have size three is imposed separately when working with a triple system.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (abstract and Section 1)][kahn2023shamir]
uses all subsets of a fixed size as potential edges. All finite subsets are represented here;
size and incidence conditions are imposed separately. -/
abbrev Edge (n : ℕ) := Finset (Vertex n)

private abbrev OrderSample (n : ℕ) := Equiv.Perm (Vertex n)

/-- **Marginal mass of a matching edge.** For a finite indexed family of layouts with real weights
$p_f$, the marginal mass at $(v,Y)$ is the sum of $p_f$ over layouts in which the row at $v$ is
$Y$. With nonnegative weights summing to one this is a probability. The candidate $Y$ indexes
the full edge rather than just the partner pair: an edge at $v$ is that pair together with $v$.
A candidate that cannot be such an edge has mass zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Section 4, paragraph before (27))][kahn2023shamir]. -/
@[expose] noncomputable def marginal {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (v : Vertex n) (Y : Edge n) := ∑ f, if edgeAt (G f) v = Y then p f else 0

/-- **Mass of partner collisions.** For finitely many layouts with real weights $p_f$, sum $p_f$
over the layouts in which $Y$ does not meet exactly two rows other than the row of $v$. Under a
probability law this is the collision probability used for a candidate triple containing $v$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (34)–(38))][kahn2023shamir]. -/
@[expose] noncomputable def collision {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (v : Vertex n) (Y : Edge n) := ∑ f, if (contacts (G f) v Y).card = 2 then 0 else p f

private noncomputable def allowance {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (j : Fin n) (v : Vertex n) (Y : Edge n) :=
  collision G p v Y + (1 - collision G p v Y) * (((j.val : ℝ) + 1) / n) ^ 2

-- Expectation uses the product of the matching law and the uniform law on vertex orders.
private noncomputable def exposureMean {n : ℕ} {F : Type*} [Fintype F] (p : F → ℝ) :
    ((F × OrderSample n) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ x : F × OrderSample n, (p x.1 / Fintype.card (OrderSample n)) • LinearMap.proj x

private lemma exposureMean_apply {n : ℕ} {F : Type*} [Fintype F] (p : F → ℝ)
    (h : F × OrderSample n → ℝ) :
    exposureMean p h = ∑ f, p f *
      ((∑ σ : OrderSample n, h (f, σ)) / Fintype.card (OrderSample n)) := by
  simp only [exposureMean, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, Fintype.sum_prod_type, ← mul_sum]
  apply sum_congr rfl
  intro f _
  ring

private lemma exposureMean_one {n : ℕ} {F : Type*} [Fintype F] (p : F → ℝ) (h₁ : ∑ f, p f = 1) :
    exposureMean (n := n) p (fun _ => 1) = 1 := by
  rw [exposureMean_apply]
  simpa [Fintype.card_ne_zero] using h₁

/-- **Nonnegative edge marginals.** For a finite family of layouts with $p_f\ge 0$ for every $f$,
the marginal mass of every candidate set $Y$ at every vertex $v$ is nonnegative. The weights need
not sum to one.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Section 4, paragraph before (27))][kahn2023shamir] indexes the marginal by the partner set; the
full edge includes $v$. -/
lemma marginal_nonneg {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) {p : F → ℝ}
    (hp : ∀ f, 0 ≤ p f) (v : Vertex n) (Y : Edge n) : 0 ≤ marginal G p v Y :=
  sum_nonneg fun f _ => ite_nonneg (hp f) le_rfl

/-- **Total edge marginal at a vertex.** If the real weights on a finite family of layouts satisfy
$\sum_f p_f=1$, then at every vertex $v$ the marginal masses over all candidate sets sum to one.
The weights need not be nonnegative.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Section 4, paragraph before (27))][kahn2023shamir] uses partner sets; adding $v$ to each partner
set gives the full edges that contribute to the sum here. -/
lemma marginal_sum {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) {p : F → ℝ}
    (h₁ : ∑ f, p f = 1) (v : Vertex n) : ∑ Y, marginal G p v Y = 1 := by
  unfold marginal
  rw [sum_comm]
  simpa using h₁

private lemma marginal_at_positive {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) {p : F → ℝ}
    (hp : ∀ f, 0 ≤ p f) {f : F} (hf : 0 < p f) (v : Vertex n) :
    0 < marginal G p v (edgeAt (G f) v) := by
  let a := fun g : F => if edgeAt (G g) v = edgeAt (G f) v then p g else 0
  have ha (g : F) : 0 ≤ a g := ite_nonneg (hp g) le_rfl
  have h := single_le_sum (s := univ) (f := a) (fun g _ => ha g) (mem_univ f)
  have he : a f = p f := by simp [a]
  rw [he] at h
  exact hf.trans_le h

/-- **Collision probability is a unit-interval value.** For any finite family of layouts with
nonnegative weights summing to one, the collision mass $\gamma_{vY}$ at every vertex $v$ and
candidate set $Y$ satisfies $0\le\gamma_{vY}\le1$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (34)–(38))][kahn2023shamir]. -/
lemma collision_bounds {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) {p : F → ℝ}
    (hp : ∀ f, 0 ≤ p f) (h₁ : ∑ f, p f = 1) (v : Vertex n) (Y : Edge n) :
    0 ≤ collision G p v Y ∧ collision G p v Y ≤ 1 := by
  unfold collision
  constructor
  · exact sum_nonneg fun f _ => ite_nonneg le_rfl (hp f)
  · rw [← h₁]
    exact sum_le_sum fun f _ => by split_ifs <;> first | exact hp f | rfl

private lemma allowance_pos {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) {p : F → ℝ}
    (hp : ∀ f, 0 ≤ p f) (h₁ : ∑ f, p f = 1) (j : Fin n) (v : Vertex n) (Y : Edge n) :
    0 < allowance G p j v Y := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  obtain ⟨h₀, h₁'⟩ := collision_bounds G hp h₁ v Y
  unfold allowance
  rcases h₀.eq_or_lt with he | he
  · rw [← he]; positivity
  · exact add_pos_of_pos_of_nonneg he (mul_nonneg (sub_nonneg.mpr h₁') (sq_nonneg _))

-- The selected edge conditional on its pivot is the usual one-vertex marginal of the matching.
private lemma chosen_mass {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (j : Fin n) (v : Vertex n) (Y : Edge n) :
    exposureMean p (fun x => if pivot x.2 j (edgeTrace x.2 (G x.1)) = v ∧
      edgeTrace x.2 (G x.1) j = Y then 1 else 0) = marginal G p v Y / (3 * n) := by
  rw [exposureMean_apply, marginal, sum_div]
  apply sum_congr rfl
  intro f _
  have he (σ : OrderSample n) : (pivot σ j (edgeTrace σ (G f)) = v ∧ edgeTrace σ (G f) j = Y) ↔
      pivot σ j (edgeTrace σ (G f)) = v ∧ edgeAt (G f) v = Y := by
    rw [trace_is_pivot_edge]
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  by_cases h : edgeAt (G f) v = Y
  · simp only [he, h, and_true, ↓reduceIte]
    have hc := pivot_probability (G f) v j
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hc, mul_one_div]
  · simp [he, h]

-- Mixing the fixed-layout probabilities yields the exceptional/generic interpolation.
private lemma available_mass_le {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) {p : F → ℝ}
    (hp : ∀ f, 0 ≤ p f) (h₁ : ∑ f, p f = 1) (j : Fin n) (v : Vertex n) (Y : Edge n) :
    exposureMean p (fun x => if pivot x.2 j (edgeTrace x.2 (G x.1)) = v ∧
      Y ⊆ available j (edgeTrace x.2 (G x.1)) then 1 else 0) ≤ allowance G p j v Y / (3 * n) := by
  let k := (((j.val : ℝ) + 1) / n) ^ 2
  rw [exposureMean_apply]
  calc
    _ ≤ ∑ f, p f * ((if (contacts (G f) v Y).card = 2 then k else 1) / (3 * n)) := by
      apply sum_le_sum
      intro f _
      apply mul_le_mul_of_nonneg_left _ (hp f)
      rw [← sum_filter]
      simpa only [sum_const, nsmul_eq_mul, mul_one] using pivot_available_le (G f) v Y j
    _ = (∑ f, (p f * k + (1 - k) * (if (contacts (G f) v Y).card = 2 then 0 else p f))) /
        (3 * n) := by
      rw [sum_div]
      apply sum_congr rfl
      intro f _
      split_ifs <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, h₁]
      change (1 * k + (1 - k) * collision G p v Y) / _ =
        (collision G p v Y + (1 - collision G p v Y) * k) / _
      ring

end

/-! ## Entropy bound for successive revelations with history-dependent scores -/

section
open Finset Real

private lemma code_mass {β : Type*} [Fintype β] [Nonempty β] (n : ℕ)
    (a : Fin n → (Fin n → β) → β → ℝ) (h₀ : ∀ j w y, 0 ≤ a j w y)
    (hs : ∀ j w, ∑ y, a j w y ≤ 1)
    (hd : ∀ j w w', (∀ k, j < k → w k = w' k) → a j w = a j w') :
    ∑ w : Fin n → β, ∏ j, a j w (w j) ≤ 1 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let fill (w : Fin n → β) : Fin (n + 1) → β :=
      Fin.cons (Classical.choice (inferInstance : Nonempty β)) w
    let b := fun (j : Fin n) w => a j.succ (fill w)
    have hi := ih b (fun j w y => h₀ j.succ (fill w) y) (fun j w => hs j.succ (fill w)) (by
      intro j w w' h
      apply hd
      intro k hk
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hk)
      exact h k (Fin.succ_lt_succ_iff.mp hk))
    have he j (x : β) w : a j (Fin.cons x w) = a j (fill w) := by
      apply hd
      intro k hk
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hk)
      simp [fill]
    calc
      _ = ∑ w : Fin n → β, ∑ x : β, a 0 (fill w) x * ∏ j, b j w (w j) := by
        rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => β)).sum_comp, Fintype.sum_prod_type, sum_comm]
        apply sum_congr rfl
        intro w _
        apply sum_congr rfl
        intro x _
        simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_succ, Fin.cons_zero, he, b]
      _ ≤ ∑ w : Fin n → β, ∏ j, b j w (w j) := by
        apply sum_le_sum
        intro w _
        rw [← sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hs 0 (fill w))
          (prod_nonneg fun j _ => h₀ j.succ (fill w) (w j))
      _ ≤ _ := hi

-- The positions of each trace are revealed in decreasing order. A score can depend on all the
-- already revealed positions; no conditional entropy is assigned to an impossible history.
private lemma entropy_of_adaptive_scores {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] {n : ℕ}
    (p : α → ℝ) (hp : ∀ f, 0 ≤ p f) (h₁ : ∑ f, p f = 1)
    (trace : α → Fin n → β) (hinj : Function.Injective trace)
    (s : Fin n → (Fin n → β) → β → ℝ) (hs : ∀ j w y, 0 ≤ s j w y)
    (hd : ∀ j w w', (∀ k, j < k → w k = w' k) → s j w = s j w')
    (ht : ∀ f, 0 < p f → ∀ j, 0 < s j (trace f) (trace f j)) :
    -(∑ f, p f * log (p f)) ≤ ∑ f, p f * ∑ j,
      (-log (s j (trace f) (trace f j)) + (∑ y, s j (trace f) y) - 1) := by
  classical
  let z := fun j w => ∑ y, s j w y
  let a := fun j w y => s j w y / z j w
  let Q := fun w : Fin n → β => ∏ j, a j w (w j)
  have ha j w y : 0 ≤ a j w y := div_nonneg (hs j w y) (sum_nonneg fun x _ => hs j w x)
  have hsum : ∑ w, Q w ≤ 1 := code_mass n a ha (by
    intro j w
    simp only [a, ← sum_div, ← show ∑ y, s j w y = z j w from rfl]
    exact div_self_le_one _) (by
    intro j w w' h
    simp only [a, z, hd j w w' h])
  have hQ : ∑ f, Q (trace f) ≤ 1 := by
    rw [← sum_image hinj.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ =>
      prod_nonneg fun j _ => ha j w (w j))).trans hsum
  have point (f : α) : -p f * log (p f) ≤
      p f * (∑ j, (-log (s j (trace f) (trace f j)) + z j (trace f) - 1)) + Q (trace f) - p f := by
    rcases (hp f).eq_or_lt with h | h
    · simpa [← h, Q] using (prod_nonneg fun j (_ : j ∈ univ) => ha j (trace f) (trace f j))
    have hz j : 0 < z j (trace f) := (ht f h j).trans_le
      (single_le_sum (fun y (_ : y ∈ univ) => hs j (trace f) y) (mem_univ (trace f j)))
    have hpos j : 0 < a j (trace f) (trace f j) := div_pos (ht f h j) (hz j)
    have hq : 0 < Q (trace f) := prod_pos fun j _ => hpos j
    have hlog := log_le_sub_one_of_pos (div_pos hq h)
    rw [log_div hq.ne' h.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog h.le
    have he : p f * (Q (trace f) / p f - 1) = Q (trace f) - p f := by field_simp
    rw [he] at hmul
    have hstep : -(log (Q (trace f))) ≤ ∑ j,
        (-log (s j (trace f) (trace f j)) + z j (trace f) - 1) := by
      rw [show Q (trace f) = _ from rfl, log_prod (fun j _ => (hpos j).ne'), ← sum_neg_distrib]
      apply sum_le_sum
      intro j _
      rw [show a j (trace f) _ = _ from rfl, log_div (ht f h j).ne' (hz j).ne']
      linarith [log_le_sub_one_of_pos (hz j)]
    linarith only [hmul, mul_le_mul_of_nonneg_left hstep h.le]
  have h := sum_le_sum (s := univ) fun f _ => point f
  simp only [neg_mul, sum_neg_distrib, sum_sub_distrib, sum_add_distrib, h₁] at h
  simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib]
  dsimp only [z] at h
  linarith only [h, hQ]

end

/-! ## The numerical entropy loss for triples -/

section
open Finset Real intervalIntegral

private lemma integral_log_quadratic {u N : ℝ} (hu : 0 < u) (hN : 0 < N) :
    (∫ x in 0..N, log (u ^ 2 + (x / N) ^ 2)) =
      N * log (u ^ 2 + 1) - 2 * N + 2 * N * u * arctan (1 / u) := by
  let f := fun x : ℝ => log (u ^ 2 + (x / N) ^ 2)
  let F := fun x : ℝ => x * f x - 2 * x + 2 * N * u * arctan (x / (N * u))
  have hder (x : ℝ) : HasDerivAt F (f x) x := by
    have hpos : 0 < u ^ 2 + (x / N) ^ 2 := by positivity
    have h₁ := ((((hasDerivAt_id x).div_const N).pow 2).const_add (u ^ 2)).log hpos.ne'
    have h₂ := (hasDerivAt_arctan (x / (N * u))).comp x ((hasDerivAt_id x).div_const (N * u))
    have h₃ := (((hasDerivAt_id x).mul h₁).sub ((hasDerivAt_id x).const_mul 2)).add
      (h₂.const_mul (2 * N * u))
    convert h₃ using 1 <;> try rfl
    dsimp [f]
    have h₄ : 1 + (x / (N * u)) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hc : Continuous (fun x : ℝ => u ^ 2 + (x / N) ^ 2) := by fun_prop
  have hcont : Continuous f := hc.log (fun x => by dsimp; positivity)
  have h := integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (hcont.intervalIntegrable 0 N)
  have he : N / (N * u) = 1 / u := by field_simp
  simpa [F, f, he, hN.ne'] using h

-- Moving each sample from its left endpoint to its right costs at most the endpoint difference.
private lemma log_quadratic_sum {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hfloor : (n : ℝ)⁻¹ ≤ u) :
    ∑ i ∈ range n, log (u ^ 2 + (((i : ℝ) + 1) / n) ^ 2) ≤
      -2 * n + (π + 2) * n * u + 2 * log n := by
  let f := fun x : ℝ => log (u ^ 2 + (x / n) ^ 2)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (0 + n)) := by
    intro a ha b _ hab
    apply log_le_log (by positivity)
    exact add_le_add le_rfl (pow_le_pow_left₀ (div_nonneg ha.1 hn₀.le)
      (div_le_div_of_nonneg_right hab hn₀.le) 2)
  have hL : ∑ i ∈ range n, f i ≤ ∫ x in 0..n, f x := by simpa using hmono.sum_le_integral
  have hR : ∑ i ∈ range n, (f ((i : ℝ) + 1) - f i) = f n - f 0 := by
    simpa using sum_range_sub (fun i : ℕ => f i) n
  rw [sum_sub_distrib] at hR
  have hI : (∫ x in 0..n, f x) = _ := integral_log_quadratic hu hn₀
  have hend : log (u ^ 2 + 1) ≤ u := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < u ^ 2 + 1)
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu')]
  have hzero : -(2 * log n) ≤ log (u ^ 2) := by
    have h := log_le_log (inv_pos.mpr hn₀) hfloor
    rw [log_inv] at h
    rw [log_pow, Nat.cast_ofNat]
    linarith
  have hat := mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two (1 / u)).le
    (show 0 ≤ 2 * (n : ℝ) * u by positivity)
  change ∑ i ∈ range n, f ((i : ℝ) + 1) ≤ _
  have hfn : f n = log (u ^ 2 + 1) := by simp [f, hn₀.ne']
  have hfz : f 0 = log (u ^ 2) := by simp [f]
  rw [hfn, hfz] at hR
  linarith only [hR, hI, hL, hzero, hat, mul_le_mul_of_nonneg_left hend hn₀.le, hend,
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (1 : ℝ) ≤ n) hu.le]

-- This is the numerical loss after grouping the available sets by their cardinalities.
private lemma entropy_layer_log_bound {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    (∑ i ∈ range n, log (γ + (1 - γ) * (((i : ℝ) + 1) / n) ^ 2)) / (3 * n) ≤
      -(2 / 3) + (π + 2) / 3 * √γ + (π + 2 + 2 * log n) / (3 * n) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let u := max (√γ) (n : ℝ)⁻¹
  have hu : 0 < u := (inv_pos.mpr hn₀).trans_le (le_max_right ..)
  have hu' : u ≤ 1 := max_le (Real.sqrt_le_one.mpr hγ') (inv_le_one_of_one_le₀ hn₁)
  have hsq : γ ≤ u ^ 2 := by
    rw [← Real.sq_sqrt hγ]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (le_max_left ..) _
  have h₁ := log_quadratic_sum hn hu hu' (le_max_right ..)
  have h₂ : ∑ i ∈ range n, log (γ + (1 - γ) * (((i : ℝ) + 1) / n) ^ 2) ≤
      ∑ i ∈ range n, log (u ^ 2 + (((i : ℝ) + 1) / n) ^ 2) := by
    apply sum_le_sum
    intro i _
    have hpos : 0 < (((i : ℝ) + 1) / n) ^ 2 := by positivity
    apply log_le_log
    · rcases hγ.eq_or_lt with h | h
      · simp [← h, hpos]
      · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr hγ') hpos.le)
    · nlinarith [mul_nonneg hγ hpos.le]
  have hu_add : u ≤ √γ + (n : ℝ)⁻¹ := max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (sqrt_nonneg _))
  have h₃ := mul_le_mul_of_nonneg_left hu_add (show 0 ≤ (π + 2) * n by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hc : (π + 2) * n * (√γ + (n : ℝ)⁻¹) = (π + 2) * n * √γ + (π + 2) := by
    field_simp
  rw [hc] at h₃
  have htarget : (-(2 / 3) + (π + 2) / 3 * √γ + (π + 2 + 2 * log n) / (3 * n)) *
      (3 * n) = -2 * n + (π + 2) * n * √γ + (π + 2 + 2 * log n) := by field_simp
  rw [htarget]
  linarith only [h₂.trans h₁, h₃]

end

/-! ## Entropy from the available partners at each step of an ordering -/

section
open Finset Real

private lemma eval_labels {Ω V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (v : Ω → V) (y : Ω → Y) (k : V → Y → ℝ) :
    L (fun x => k (v x) (y x)) =
      ∑ i, ∑ b, k i b * L (fun x => if v x = i ∧ y x = b then 1 else 0) := by
  have he : (fun x => k (v x) (y x)) = ∑ i, ∑ b,
      k i b • (fun x : Ω => if v x = i ∧ y x = b then (1 : ℝ) else 0) := by
    funext x
    simp [Pi.smul_apply, smul_eq_mul, ite_and, mul_ite, sum_ite_irrel]
  rw [he]
  simp only [map_sum, map_smul, smul_eq_mul]

private lemma eval_available {Ω V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq V]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (v : Ω → V) (ok : Ω → Y → Prop) [∀ x, DecidablePred (ok x)]
    (k : V → Y → ℝ) :
    L (fun x => ∑ b, if ok x b then k (v x) b else 0) =
      ∑ i, ∑ b, k i b * L (fun x => if v x = i ∧ ok x b then 1 else 0) := by
  have he : (fun x => ∑ b, if ok x b then k (v x) b else 0) = ∑ i, ∑ b,
      k i b • (fun x : Ω => if v x = i ∧ ok x b then (1 : ℝ) else 0) := by
    funext x
    rw [sum_comm]
    simp [Pi.smul_apply, smul_eq_mul, ite_and, mul_ite]
  rw [he]
  simp only [map_sum, map_smul, smul_eq_mul]

private noncomputable def offer {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (σ : OrderSample n) (j : Fin n) (w : Fin n → Edge n) (Y : Edge n) :=
  if Y ⊆ available j w then marginal G p (pivot σ j w) Y / allowance G p j (pivot σ j w) Y else 0

private noncomputable def cost {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (j : Fin n) (x : F × OrderSample n) :=
  let w := edgeTrace x.2 (G x.1)
  (-log (offer G p x.2 j w (w j))) + (∑ Y, offer G p x.2 j w Y) - 1

private lemma fixed_order_cost {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n)
    (hinj : Function.Injective (fun f => layoutEdges (G f))) (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (h₁ : ∑ f, p f = 1) (σ : OrderSample n) :
    -(∑ f, p f * log (p f)) ≤ ∑ f, p f * ∑ j, cost G p j (f, σ) := by
  let tr := fun f => edgeTrace σ (G f)
  have ht : Function.Injective tr := fun f g h => hinj <|
    (trace_image σ (G f)).symm.trans
      ((congrArg (fun w => univ.image w) h).trans (trace_image σ (G g)))
  apply entropy_of_adaptive_scores p hp h₁ tr ht (offer G p σ)
  · intro j w Y
    exact ite_nonneg (div_nonneg (marginal_nonneg G hp _ _) (allowance_pos G hp h₁ _ _ _).le) le_rfl
  · intro j w w' h
    funext Y
    simp only [offer, available_depends_on_past j w w' h, pivot_depends_on_past σ j w w' h]
  · intro f hf j
    rw [offer, ite_eq_left (trace_subset_available σ (G f) j)]
    apply div_pos _ (allowance_pos G hp h₁ ..)
    rw [show tr f j = edgeAt (G f) (pivot σ j (tr f)) from trace_is_pivot_edge ..]
    exact marginal_at_positive G hp hf _

private lemma mean_cost {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (hp : ∀ f, 0 ≤ p f) (h₁ : ∑ f, p f = 1) (j : Fin n) :
    exposureMean p (cost G p j) ≤ (∑ v, ∑ Y, marginal G p v Y *
      (-log (marginal G p v Y) + log (allowance G p j v Y))) / (3 * n) := by
  let W := fun x : F × OrderSample n => edgeTrace x.2 (G x.1)
  let V := fun x : F × OrderSample n => pivot x.2 j (W x)
  let M := marginal G p
  let R := allowance G p j
  let k := fun v Y => M v Y / R v Y
  let L := exposureMean (n := n) p
  let a := fun x : F × OrderSample n => -log (k (V x) (W x j))
  let b := fun x : F × OrderSample n => ∑ Y, if Y ⊆ available j (W x) then k (V x) Y else 0
  have heq : cost G p j = a + b - (fun _ => 1) := by
    funext x
    simp only [cost, offer, ite_eq_left (trace_subset_available ..), Pi.sub_apply, Pi.add_apply]
    rfl
  have hmass : L b ≤ 1 := by
    rw [show L b = _ from eval_available L V (fun x Y => Y ⊆ available j (W x)) k]
    calc
      _ ≤ ∑ v, ∑ Y, k v Y * (R v Y / (3 * n)) := by
        apply sum_le_sum
        intro v _
        apply sum_le_sum
        intro Y _
        apply mul_le_mul_of_nonneg_left (available_mass_le G hp h₁ j v Y)
        exact div_nonneg (marginal_nonneg G hp v Y) (allowance_pos G hp h₁ j v Y).le
      _ = ∑ v : Vertex n, (∑ Y, M v Y) / (3 * n) := by
        apply sum_congr rfl
        intro v _
        rw [sum_div]
        apply sum_congr rfl
        intro Y _
        have hR : R v Y ≠ 0 := (allowance_pos G hp h₁ ..).ne'
        dsimp only [k]
        field_simp
      _ = 1 := by
        have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
        simp only [M, marginal_sum G h₁, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_ofNat]
        field_simp
  have hcost := eval_labels L V (fun x => W x j) (fun v Y => -log (k v Y))
  change L a = _ at hcost
  have hmain : L a = (∑ v, ∑ Y, M v Y * (-log (M v Y) + log (R v Y))) / (3 * n) := by
    rw [hcost, sum_div]
    apply sum_congr rfl
    intro v _
    rw [sum_div]
    apply sum_congr rfl
    intro Y _
    rw [chosen_mass]
    by_cases hm : M v Y = 0
    · change -log (k v Y) * (M v Y / _) = _
      simp [hm]
    · rw [show k v Y = M v Y / R v Y from rfl, log_div hm (allowance_pos G hp h₁ ..).ne']
      change _ * (M v Y / _) = _
      ring
  change L (cost G p j) ≤ _
  rw [heq, map_sub, map_add, hmain, exposureMean_one p h₁]
  linarith only [hmass]

-- The entropy of the actual matching is bounded by its vertex marginals plus the availability
-- correction. All probabilities in the correction are computed from the matching law itself.
private lemma matching_entropy_layers {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n)
    (hinj : Function.Injective (fun f => layoutEdges (G f))) (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (h₁ : ∑ f, p f = 1) :
    -(∑ f, p f * log (p f)) ≤ ∑ j : Fin n, (∑ v, ∑ Y, marginal G p v Y *
      (-log (marginal G p v Y) + log (allowance G p j v Y))) / (3 * n) := by
  let O : ℝ := Fintype.card (OrderSample n)
  have hO : 0 < O := Nat.cast_pos.mpr Fintype.card_pos
  let H := -(∑ f, p f * log (p f))
  apply le_trans _ (sum_le_sum (s := univ) (fun j _ => mean_cost G p hp h₁ j))
  calc
    H = (∑ _σ : OrderSample n, H) / O := by simp [O, Fintype.card_ne_zero]
    _ ≤ (∑ σ : OrderSample n, ∑ f, p f * ∑ j, cost G p j (f, σ)) / O :=
      div_le_div_of_nonneg_right (sum_le_sum fun σ _ => fixed_order_cost G hinj p hp h₁ σ) hO.le
    _ = _ := by
      simp only [exposureMean_apply, sum_div, mul_sum, mul_div_assoc]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro f _
      rw [sum_comm]

end

/-! ## Entropy of a random perfect matching of triples -/

section
open Finset Real

private lemma layer_sum_swap {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
    (f : α → β → δ → ℝ) (c : ℝ) :
    (∑ i, (∑ v, ∑ Y, f i v Y) / c) = ∑ v, ∑ Y, (∑ i, f i v Y) / c := by
  simp only [sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- **Entropy of a random perfect triple matching.** Let $n>0$. Give nonnegative total mass one to
a finite family of layouts on $3n$ vertices with distinct underlying matchings. If $p_{vY}$ is the
edge marginal, $H_v$ its entropy and $\gamma_{vY}$ the collision probability, the entropy of the
matching is at most $\frac13\sum_v
H_v-2n+\frac{\pi+2}{3}\sum_{v,Y}p_{vY}\sqrt{\gamma_{vY}}+\pi+2+2\log n$. Entropies use natural
logarithms and $0\log 0=0$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, Theorem 4.2, (28))][kahn2023shamir]
gives asymptotic bounds for the collision and logarithmic error terms. The displayed constants for
triples are derived here. -/
lemma matching_entropy_bound {n : ℕ} (hn : 0 < n) {F : Type*} [Fintype F] (G : F → Layout n)
    (hinj : Function.Injective (fun f => layoutEdges (G f))) (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (h₁ : ∑ f, p f = 1) :
    -(∑ f, p f * log (p f)) ≤ (∑ v, ∑ Y, -(marginal G p v Y * log (marginal G p v Y))) / 3 -
      2 * n + (π + 2) / 3 * (∑ v, ∑ Y, marginal G p v Y * √(collision G p v Y)) +
      (π + 2 + 2 * log n) := by
  let M := marginal G p
  let γ := collision G p
  let r := allowance G p
  let D : ℝ := 3 * n
  let K := π + 2 + 2 * log n
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hD : D ≠ 0 := (mul_pos (by norm_num) hn₀).ne'
  have hsum : (∑ v, ∑ Y, M v Y) = D := by simp [M, marginal_sum G h₁, D]
  have hpoint (v : Vertex n) (Y : Edge n) :
      (∑ j : Fin n, M v Y * (-log (M v Y) + log (r j v Y))) / D ≤
        -(M v Y * log (M v Y)) / 3 - M v Y * (2 / 3) +
          (π + 2) / 3 * (M v Y * √(γ v Y)) + M v Y * (K / D) := by
    obtain ⟨hγ₀, hγ₁⟩ := collision_bounds G hp h₁ v Y
    have he := entropy_layer_log_bound hn hγ₀ hγ₁
    have hlog : (∑ j : Fin n, log (r j v Y)) / D ≤
        -(2 / 3) + (π + 2) / 3 * √(γ v Y) + K / D := by
      change (∑ j : Fin n, log (γ v Y + (1 - γ v Y) * (((j.val : ℝ) + 1) / n) ^ 2)) / D ≤ _
      rw [Fin.sum_univ_eq_sum_range
        (fun i => log (γ v Y + (1 - γ v Y) * (((i : ℝ) + 1) / n) ^ 2)) n]
      exact he
    have hdecomp : (∑ j : Fin n, M v Y * (-log (M v Y) + log (r j v Y))) / D =
        -(M v Y * log (M v Y)) / 3 + M v Y * ((∑ j, log (r j v Y)) / D) := by
      simp only [mul_add, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
        ← mul_sum, D]
      field_simp
    rw [hdecomp]
    linarith only [mul_le_mul_of_nonneg_left hlog (marginal_nonneg G hp v Y)]
  apply (matching_entropy_layers G hinj p hp h₁).trans
  rw [layer_sum_swap]
  apply (sum_le_sum fun v _ => sum_le_sum fun Y _ => hpoint v Y).trans_eq
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← sum_div, hsum]
  change _ = (∑ v, ∑ Y, -(M v Y * log (M v Y))) / 3 - 2 * n +
    (π + 2) / 3 * (∑ v, ∑ Y, M v Y * √(γ v Y)) + K
  rw [mul_div_cancel₀ K hD]
  dsimp only [D]
  ring

end

end MathlibExt.Combinatorics.Shamir
