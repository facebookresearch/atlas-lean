/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Probability.MarkovMixing

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Antiferromagnetic Ising heat-bath dynamics

For every degree `d ≥ 3` and inverse temperature `β > 0` with `(d - 1) tanh β < 1`,
`antiferromagneticIsingFastMixing_holds` proves a uniform `O(n log n)` mixing bound on
`d`-regular graphs. The chain resamples one spin at a time from the zero-field Gibbs law.

The proof bounds the effect of pinning a spin, then interpolates from the independent
measure at inverse temperature zero to obtain entropy factorization. Iterating the resulting
entropy contraction gives the total variation bound for each initial configuration.


## Attribution
Source: AimPL: Markov chain mixing times, Problem 1.3, http://aimpl.org/markovmixing/1/.
UnsolvedMath record UM-20002590 (`AIM-PROBABILITY-0032`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Probability.AntiferromagneticIsingGlauberMixingAIMProbabilityProblem32Wanted

open MathlibExt.Probability.MarkovMixing

/-- The Gibbs weight `exp(β ∑_{uv ∈ E} J σ_u σ_v)` with `J = -1` (zero-field antiferromagnetic Ising
model at inverse temperature `β`) of the spin configuration `σ` on `G`, spins `±1` given by
`sgn`; each edge is counted once. -/
noncomputable def isingWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : ℝ)
    (σ : Fin n → Bool) : ℝ :=
  Real.exp (-β * ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then sgn (σ u) * sgn (σ v) else 0))

/-- The Gibbs distribution `μ(σ) = w(σ) / ∑_τ w(τ)`. -/
noncomputable def isingGibbs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : ℝ)
    (σ : Fin n → Bool) : ℝ :=
  isingWeight G β σ / ∑ τ, isingWeight G β τ

/-- For `n > 0`, the transition matrix of the Glauber (heat-bath) dynamics: pick a uniform vertex
`v` and resample the spin at `v` from the Gibbs distribution given the other spins, so
`P(σ, τ) = (1/n) ∑_v [τ = σ off v] w(τ) / (w(τ) + w(τ with the spin at v flipped))`. For `n = 0`
the factor `1/n` is `0`, so the single entry is `0` and the matrix is not stochastic. -/
noncomputable def glauberMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  fun σ τ => (1 / n : ℝ) * ∑ v, if ∀ u, u ≠ v → τ u = σ u then
    isingWeight G β τ / (isingWeight G β τ + isingWeight G β (Function.update τ v (!τ v)))
    else 0

/-- AimPL Markov chain mixing times, Problem 1.3, as a claim: for `d ≥ 3` and `β > 0` with
`(d - 1) tanh β < 1`, the Glauber dynamics of the zero-field antiferromagnetic Ising model at
inverse temperature `β` mixes in `O(n log n)` steps on every `n`-vertex `d`-regular graph: some `C`
has `1/4`-mixing at time `⌈C n log n⌉`. -/
def antiferromagneticIsingFastMixing : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → (d - 1 : ℝ) * Real.tanh β < 1 →
    ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
      IsMixedAt (glauberMatrix G β) (isingGibbs G β) ⌈C * n * Real.log n⌉₊

noncomputable section

private abbrev Spin (n : ℕ) := Fin n → Bool

open Finset Real

variable {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {i j : Fin n} {S : Finset (Fin n)} {w f g : (Fin n → Bool) → ℝ} {t β : ℝ}

private def flipAt (i : Fin n) (x : Spin n) := Function.update x i (!x i)

@[simp] private lemma flip_self (i : Fin n) (x : Spin n) : flipAt i x i = !x i := by
  simp [flipAt]

private lemma flip_ne (x : Spin n) (h : j ≠ i) : flipAt i x j = x j :=
  Function.update_of_ne h _ _

@[simp] private lemma flip_flip (i : Fin n) (x : Spin n) : flipAt i (flipAt i x) = x := by
  simp [flipAt]

private lemma flip_sum (i : Fin n) (g : Spin n → ℝ) :
    ∑ x, g (flipAt i x) = ∑ x, g x :=
  Equiv.sum_comp (Equiv.ofBijective _ (Function.Involutive.bijective (flip_flip i))) g

private def pin (w : Spin n → ℝ) (i : Fin n) (b : Bool) (x : Spin n) : ℝ :=
  if x i = b then w x else 0

private def ev (w f : Spin n → ℝ) := ∑ x, w x * f x
private def mass (w : Spin n → ℝ) := ∑ x, w x
private def avg (w f : Spin n → ℝ) := ev w f / mass w

private lemma split_ev (w f : Spin n → ℝ) (i : Fin n) :
    ev w f = ev (pin w i false) f + ev (pin w i true) f := by
  unfold ev
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by cases h : x i <;> simp [pin, h]

private lemma split_mass (w : Spin n → ℝ) (i : Fin n) :
    mass w = mass (pin w i false) + mass (pin w i true) := by
  simpa [ev, mass] using split_ev w (fun _ => 1) i

-- The positive support is a subcube with free coordinates `S`. We keep weights unnormalized
-- so that restricting a coordinate just sets some of the weights to zero.
private structure Box (S : Finset (Fin n)) (w : Spin n → ℝ) : Prop where
  nn : ∀ x, 0 ≤ w x
  live : ∃ x, 0 < w x
  free : ∀ i ∈ S, ∀ x, 0 < w x → 0 < w (flipAt i x)
  fixed : ∀ i ∉ S, ∀ x y, 0 < w x → 0 < w y → x i = y i

private lemma Box.pos (h : Box S w) : 0 < mass w :=
  sum_pos' (fun x _ => h.nn x) (by simpa using h.live)

private lemma Box.ev_pos (h : Box S w) (hf : ∀ x, 0 < f x) : 0 < ev w f := by
  obtain ⟨x,hx⟩ := h.live
  exact sum_pos' (fun y _ => mul_nonneg (h.nn y) (hf y).le)
    ⟨x, mem_univ _, mul_pos hx (hf x)⟩

private lemma Box.mean (h : Box S w) (f : Spin n → ℝ) : mass w * avg w f = ev w f :=
  mul_div_cancel₀ _ h.pos.ne'

private lemma Box.restrict (h : Box S w) (hi : i ∈ S) (b : Bool) :
    Box (S.erase i) (pin w i b) := by
  have hp (x) : 0 < pin w i b x ↔ x i = b ∧ 0 < w x := by
    by_cases he : x i = b <;> simp [pin, he]
  refine ⟨fun x => by unfold pin; split <;> simp [h.nn], ?_, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := h.live
    by_cases e : x i = b
    · exact ⟨x,(hp x).2 ⟨e,hx⟩⟩
    · exact ⟨flipAt i x,(hp _).2 ⟨by cases b <;> simp_all, h.free i hi x hx⟩⟩
  · intro j hj x hx
    rw [hp] at hx ⊢
    exact ⟨(flip_ne _ (mem_erase.mp hj).1.symm).trans hx.1, h.free j (mem_erase.mp hj).2 _ hx.2⟩
  · intro j hj x y hx hy
    rw [hp] at hx hy
    by_cases e : j = i
    · subst j
      exact hx.1.trans hy.1.symm
    exact h.fixed j (fun a => hj (mem_erase.mpr ⟨e,a⟩)) _ _ hx.2 hy.2

private def fieldSum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) (x : Spin n) :=
  ∑ j ∈ G.neighborFinset i, sgn (x j)

private def Law (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℝ)
    (S : Finset (Fin n)) (w : Spin n → ℝ) : Prop :=
  ∀ i ∈ S, ∃ c : ℝ, 0 < c ∧ ∀ x, x i = false →
    w (flipAt i x) = w x * (c * exp (-2 * t * fieldSum G i x))

private lemma Law.restrict (h : Law G t S w) (_hi : i ∈ S) (b : Bool) :
    Law G t (S.erase i) (pin w i b) := by
  intro j hj
  obtain ⟨c,hc,e⟩ := h j (mem_erase.mp hj).2
  refine ⟨c,hc,fun x hx => ?_⟩
  simp only [pin, flip_ne x (mem_erase.mp hj).1.symm, e x hx]
  split <;> simp

private def tilt (t : ℝ) (A : Finset (Fin n)) (w : Spin n → ℝ) (x : Spin n) :=
  w x * exp (-2 * t * ∑ j ∈ A, sgn (x j))

private lemma Box.tilted (h : Box S w) (t : ℝ) (A : Finset (Fin n)) :
    Box S (tilt t A w) := by
  have p (x) : 0 < tilt t A w x ↔ 0 < w x := by
    simp [tilt, mul_pos_iff_of_pos_right (exp_pos _)]
  exact ⟨fun x => mul_nonneg (h.nn _) (exp_pos _).le, by simpa only [p] using h.live,
    fun i hi x hx => (p _).2 (h.free i hi x ((p _).1 hx)),
    fun i hi x y hx hy => h.fixed i hi x y ((p _).1 hx) ((p _).1 hy)⟩

private lemma Law.tilted (h : Law G t S w) (A : Finset (Fin n)) :
    Law G t S (tilt t A w) := by
  intro i hi
  obtain ⟨c,hc,e⟩ := h i hi
  refine ⟨c * exp (-2 * t * (if i ∈ A then 2 else 0)), by positivity, fun x hx => ?_⟩
  have he : ∑ j ∈ A, sgn (flipAt i x j) =
      (∑ j ∈ A, sgn (x j)) + if i ∈ A then 2 else 0 := by
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
    by_cases hi' : i ∈ A
    · rw [sum_eq_single_of_mem i hi']
      · norm_num [hi', hx]
      · intro j _ hj
        simp [flip_ne x hj]
    · rw [ite_eq_right hi']
      exact sum_eq_zero fun j hj => sub_eq_zero.mpr (congrArg sgn
        (flip_ne x (ne_of_mem_of_not_mem hj hi')))
  unfold tilt
  rw [e x hx, he, mul_add, exp_add]
  ring

private lemma tilt_bound {a b r x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 1 ≤ r) :
    |(r^2*a*x + b*y)/(r^2*a + b) - (a*x + b*y)/(a+b)| ≤
      (1 - 2/(r+1)) * |x-y| := by
  have rp : 0 < r := by linarith
  have e : (r^2*a*x + b*y)/(r^2*a + b) - (a*x + b*y)/(a+b) =
      ((r-1)*(r+1)*a*b / ((r^2*a+b)*(a+b))) * (x-y) := by field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (by have := sub_nonneg.mpr hr; positivity :
      0 ≤ (r-1)*(r+1)*a*b / ((r^2*a+b)*(a+b)))]
  gcongr
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (r*a-b))]

private lemma tilt_step (hw : Box S w) (ht : 0 ≤ t) (hi : i ∈ S)
    {A : Finset (Fin n)} (ha : i ∉ A) (g : Spin n → ℝ) :
    |avg (tilt t (insert i A) w) g - avg (tilt t A w) g| ≤ tanh t *
      |avg (pin (tilt t A w) i false) g - avg (pin (tilt t A w) i true) g| := by
  let u := tilt t A w
  let v := tilt t (insert i A) w
  let r := exp (2*t)
  have e (f : Spin n → ℝ) : r * ev v f =
      r^2 * ev (pin u i false) f + ev (pin u i true) f := by
    unfold ev
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    dsimp [v,u,pin,tilt,r]
    rw [sum_insert ha, mul_add, exp_add]
    cases h : x i <;> simp [exp_neg] <;> field_simp
  have em : r * mass v = r^2 * mass (pin u i false) + mass (pin u i true) := by
    simpa [ev,mass] using e (fun _ => 1)
  have hu := hw.tilted t A
  have h0 := hu.restrict hi false
  have h1 := hu.restrict hi true
  change |avg v g - avg u g| ≤ _
  rw [avg, ← mul_div_mul_left _ _ (show r ≠ 0 from (exp_pos _).ne'), e, em,
    show avg u g = (ev (pin u i false) g + ev (pin u i true) g) /
      (mass (pin u i false) + mass (pin u i true)) by
        rw [← split_ev, ← split_mass]; rfl, ← h0.mean, ← h1.mean, ← mul_assoc,
    tanh_eq_one_sub_two_div]
  exact tilt_bound h0.pos h1.pos (one_le_exp_iff.mpr (by positivity))

private lemma tilt_full (hl : Law G t S w) (hi : i ∈ S)
    (g : Spin n → ℝ) :
    avg (pin w i true) g =
      avg (tilt t (G.neighborFinset i) (pin w i false)) (g ∘ flipAt i) := by
  obtain ⟨c,hc,e⟩ := hl i hi
  have eq (f : Spin n → ℝ) : ev (pin w i true) f =
      c * ev (tilt t (G.neighborFinset i) (pin w i false)) (f ∘ flipAt i) := by
    unfold ev
    rw [← flip_sum i (fun x => pin w i true x * f x), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    cases hx : x i <;> simp [pin, tilt, hx, e, fieldSum]
    ring
  have em : mass (pin w i true) = c * mass (tilt t (G.neighborFinset i) (pin w i false)) := by
    simpa [ev,mass, Function.comp_def] using eq (fun _ => 1)
  rw [avg, eq, em, mul_div_mul_left _ _ hc.ne']
  rfl

private lemma avg_dist (hw : Box S w) {a : ℝ}
    (he : ∀ x, 0 < w x → |f x - g x| ≤ a) : |avg w f - avg w g| ≤ a := by
  rw [avg, avg, ← sub_div, abs_div, abs_of_pos hw.pos, div_le_iff₀ hw.pos, ev, ev,
    ← sum_sub_distrib, mass, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw.nn x), mul_comm a]
  rcases (hw.nn x).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (he x h) h.le

private lemma tilt_fixed (hw : Box S w) (hi : i ∉ S) (t : ℝ)
    {A : Finset (Fin n)} (ha : i ∉ A) (f : Spin n → ℝ) :
    avg (tilt t (insert i A) w) f = avg (tilt t A w) f := by
  obtain ⟨y,hy⟩ := hw.live
  let c := exp (-2*t*sgn (y i))
  have e (g : Spin n → ℝ) : ev (tilt t (insert i A) w) g = c * ev (tilt t A w) g := by
    unfold ev
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold tilt
    rcases (hw.nn x).eq_or_lt with h|h
    · simp [← h]
    rw [sum_insert ha, hw.fixed i hi x y h hy, mul_add, exp_add]
    unfold c
    ring
  have em : mass (tilt t (insert i A) w) = c * mass (tilt t A w) := by
    simpa [ev,mass] using e (fun _ => 1)
  rw [avg, e, em, mul_div_mul_left _ _ (show c ≠ 0 from (exp_pos _).ne')]
  rfl

private def degIn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    (i : Fin n) : ℝ := ↑(G.neighborFinset i ∩ S).card

private lemma deg_le (hd : G.IsRegularOfDegree d) (S : Finset (Fin n)) (i : Fin n) :
    degIn G S i ≤ d := by
  unfold degIn
  exact_mod_cast (card_le_card inter_subset_left).trans
    ((G.card_neighborFinset_eq_degree i).trans (hd i)).le

private lemma deg_drop (hd : G.IsRegularOfDegree d) (h : G.Adj i j) (S : Finset (Fin n)) :
    degIn G (S.erase i) j ≤ (d : ℝ) - 1 := by
  rw [le_sub_iff_add_le, degIn]
  have hsub : insert i (G.neighborFinset j ∩ S.erase i) ⊆ G.neighborFinset j :=
    insert_subset ((G.mem_neighborFinset j i).mpr h.symm) inter_subset_left
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, hd j] at hcard
  exact_mod_cast hcard

-- Changing a pinned spin tilts its neighbors one by one. After the first step, the previous
-- vertex has been removed, so each recursive call has at most `d - 1` free neighbors.
private lemma influence (hd : G.IsRegularOfDegree d) (ht : 0 ≤ t) (hb : t ≤ β)
    {K a : ℝ} (hk : 0 ≤ K) (hK : 1 + ((d : ℝ) - 1) * tanh β * K ≤ K)
    (ha : 0 ≤ a) (hw : Box S w) (hl : Law G t S w)
    (hg : ∀ i ∈ S, ∀ x, |g (flipAt i x) - g x| ≤ a) (hi : i ∈ S) :
    |avg (pin w i true) g - avg (pin w i false) g| ≤
      (1 + degIn G S i * tanh β * K) * a := by
  have htan : 0 ≤ tanh β := by simpa using strictMono_tanh.monotone (ht.trans hb)
  induction S using Finset.strongInductionOn generalizing i w with
  | _ S ih =>
    let u := pin w i false
    have hu := hw.restrict hi false
    have hlu := hl.restrict hi false
    have aux (A : Finset (Fin n)) (hA : A ⊆ G.neighborFinset i) :
        |avg (tilt t A u) g - avg u g| ≤ ↑(A ∩ S).card * tanh β * K * a := by
      induction A using Finset.induction_on with
      | empty => simp [show tilt t ∅ u = u by ext; simp [tilt]]
      | @insert j A hj ihA =>
        have ha' := ihA (Subset.trans (subset_insert _ _) hA)
        have hji := (G.mem_neighborFinset i j).mp (hA (mem_insert_self j A))
        by_cases hjS : j ∈ S
        · have hj' := mem_erase.mpr ⟨hji.ne.symm, hjS⟩
          have hstep := tilt_step hu ht hj' hj g
          rw [abs_sub_comm (avg (pin _ _ false) _)] at hstep
          have hrec := ih _ (erase_ssubset hi) (hu.tilted t A) (hlu.tilted A)
            (fun k hk => hg k (mem_erase.mp hk).2) hj'
          have hbd : |avg (pin (tilt t A u) j true) g - avg (pin (tilt t A u) j false) g|
              ≤ K * a := by
            apply hrec.trans
            apply mul_le_mul_of_nonneg_right _ ha
            exact le_trans (by gcongr; exact deg_drop hd hji S) hK
          have hstep' := hstep.trans (mul_le_mul (strictMono_tanh.monotone hb) hbd
            (abs_nonneg _) htan)
          have ee : insert j A ∩ S = insert j (A ∩ S) := by ext; simp; grind
          rw [ee, card_insert_of_notMem (by simp [hj]), Nat.cast_add, Nat.cast_one]
          apply (abs_sub_le _ (avg (tilt t A u) g) _).trans
          exact (add_le_add hstep' ha').trans_eq (by ring)
        · have ee : insert j A ∩ S = A ∩ S := by ext; simp; grind
          rw [tilt_fixed hu (fun hj => hjS (mem_erase.mp hj).2) t hj, ee]
          exact ha'
    rw [tilt_full hl hi]
    exact (abs_sub_le _ (avg (tilt t (G.neighborFinset i) u) g) _).trans
      ((add_le_add (avg_dist (hu.tilted t _) (fun x _ => hg i hi x))
        (aux _ Subset.rfl)).trans_eq (by unfold degIn; ring))

private def gap (x y : ℝ) := x * log x - x * log y - x + y

private lemma gap_low {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a : ℝ) :
    a * (x-y) ≤ gap x y + (x+y)*a^2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hy) (sqrt_pos.mpr hx))
  rw [log_div (by positivity) (by positivity), log_sqrt hy.le, log_sqrt hx.le] at h
  have hs := mul_le_mul_of_nonneg_left h hx.le
  rw [show x * (√y / √x - 1) = √x * √y - x by
    rw [mul_sub, mul_one, ← mul_div_assoc, div_eq_iff (by positivity : √x ≠ 0) |>.mpr
      (show x * √y = √x * √y * √x by nlinarith [congrArg (· * √y) (sq_sqrt hx.le)])]] at hs
  have hl : (√x - √y)^2 ≤ gap x y := by
    unfold gap
    nlinarith [sq_sqrt hx.le, sq_sqrt hy.le]
  apply le_trans _ (add_le_add_left hl _)
  conv_lhs => rw [← sq_sqrt hx.le, ← sq_sqrt hy.le]
  nlinarith only [sq_nonneg ((√x - √y) - a * (√x + √y) / 2),
    mul_nonneg (sq_nonneg a) (sq_nonneg (√x - √y)), mul_nonneg (sq_nonneg a)
      (add_nonneg hx.le hy.le), congrArg (· * a^2) (sq_sqrt hx.le),
    congrArg (· * a^2) (sq_sqrt hy.le)]

private lemma gap_nn {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ gap x y := by
  simpa using gap_low hx hy 0

private lemma gap_up {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gap x y ≤ (x-y)^2 / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  unfold gap
  have h' := mul_le_mul_of_nonneg_left h hx.le
  field_simp at h' ⊢
  nlinarith

private def ent (w f : Spin n → ℝ) := ev w (fun x => gap (f x) (avg w f))

private lemma Box.ap (hw : Box S w) (hf : ∀ x, 0 < f x) : 0 < avg w f :=
  div_pos (hw.ev_pos hf) hw.pos

private lemma ev_shift (hw : Box S w) (f : Spin n → ℝ) (a : ℝ) :
    ev w (fun x => gap (f x) a) = ent w f + mass w * gap (avg w f) a := by
  unfold ent ev gap
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← mul_assoc, ← sum_mul]
  have h := hw.mean f
  unfold ev mass at *
  rw [h]
  ring

private lemma ev_cross (hw : Box S w) (f g : Spin n → ℝ) (a b : ℝ) :
    ev w (fun x => (f x - a) * (g x - b)) =
      ev w (fun x => (f x - avg w f) * g x) +
      mass w * ((avg w g - b) * (avg w f - a)) := by
  have hf := hw.mean f
  have hg := hw.mean g
  unfold ev mass at *
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← mul_assoc, ← sum_mul]
  simp_rw [mul_right_comm (w _) (avg w f), mul_right_comm (w _) a, ← sum_mul]
  rw [← hf, ← hg]
  ring

private lemma avg_between (hw : Box S w) (hi : i ∈ S) (g : Spin n → ℝ) (b : Bool) :
    |avg (pin w i b) g - avg w g| ≤
      |avg (pin w i true) g - avg (pin w i false) g| := by
  have e : mass w * (avg (pin w i b) g - avg w g) =
      mass (pin w i (!b)) * (avg (pin w i b) g - avg (pin w i (!b)) g) := by
    rw [mul_sub, hw.mean, split_mass w i, split_ev w g i,
      ← (hw.restrict hi false).mean, ← (hw.restrict hi true).mean]
    cases b <;> simp <;> ring
  apply le_of_mul_le_mul_left _ hw.pos
  rw [← abs_of_pos hw.pos, ← abs_mul, e, abs_mul, abs_of_pos (hw.restrict hi _).pos,
    abs_of_pos hw.pos]
  have h : mass (pin w i (!b)) ≤ mass w := by
    rw [split_mass w i]
    cases b <;> simp [(hw.restrict hi false).pos.le, (hw.restrict hi true).pos.le]
  apply (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
  cases b <;> simp [abs_sub_comm]

private lemma Box.single (hw : Box ∅ w) (x : Spin n) (hx : 0 < w x) (f : Spin n → ℝ) :
    avg w f = f x := by
  apply mul_left_cancel₀ hw.pos.ne'
  rw [hw.mean, ev, mass, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rcases (hw.nn y).eq_or_lt with h|h
  · simp [← h]
  rw [show y = x from funext fun i => hw.fixed i (by simp) y x h hx]

private lemma Box.zero_ent (hw : Box ∅ w) (f : Spin n → ℝ) : ent w f = 0 := by
  apply sum_eq_zero
  intro x _
  rcases (hw.nn x).eq_or_lt with h|h
  · simp [← h]
  simp [hw.single x h, gap]

private def radius (d : ℕ) (β K : ℝ) := 1 + (d : ℝ) * tanh β * K

-- Reveal the coordinate of largest remaining oscillation first. This lets us charge the
-- influence bound to its squared oscillation before recursing on either pinning.
private lemma concentration (hd : G.IsRegularOfDegree d) (ht : 0 ≤ t) (hb : t ≤ β)
    {K : ℝ} (hk : 0 ≤ K) (hK : 1 + ((d : ℝ) - 1) * tanh β * K ≤ K)
    (hw : Box S w) (hl : Law G t S w) (hf : ∀ x, 0 < f x)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hg : ∀ i x, |g (flipAt i x) - g x| ≤ a i) :
    ev w (fun x => (f x - avg w f) * g x) ≤
      ent w f + 2 * ev w f * ∑ i ∈ S, (radius d β K * a i)^2 := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [hw.zero_ent, sum_empty, mul_zero, add_zero]
      apply le_of_eq
      apply sum_eq_zero
      intro x _
      rcases (hw.nn x).eq_or_lt with h|h
      · simp [← h]
      simp [hw.single x h]
    obtain ⟨i, hi, him⟩ := exists_max_image S a hS
    let A := (radius d β K * a i)^2
    let R := ∑ j ∈ S.erase i, (radius d β K * a j)^2
    have aux (b : Bool) :
        ev (pin w i b) (fun x => (f x - avg w f) * (g x - avg w g)) ≤
        ev (pin w i b) (fun x => gap (f x) (avg w f)) +
          2 * ev (pin w i b) f * R + (ev (pin w i b) f + mass (pin w i b) * avg w f) * A := by
      have hu := hw.restrict hi b
      have hrec := ih _ (erase_ssubset hi) hu (hl.restrict hi b)
      have htan : 0 ≤ tanh β := by simpa using strictMono_tanh.monotone (ht.trans hb)
      have hdif : |avg (pin w i b) g - avg w g| ≤ radius d β K * a i := by
        refine (avg_between hw hi g b).trans ((influence hd ht hb hk hK (ha i) hw hl
          (fun j hj x => (hg j x).trans (him j hj)) hi).trans ?_)
        unfold radius
        have := ha i
        gcongr
        exact deg_le hd S i
      have he := (gap_low (hu.ap hf) (hw.ap hf) (avg (pin w i b) g - avg w g)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (sq_le_sq.mpr
          (hdif.trans (le_abs_self _))) (add_nonneg (hu.ap hf).le (hw.ap hf).le)) _)
      have hm := mul_le_mul_of_nonneg_left he hu.pos.le
      rw [ev_cross hu, ev_shift hu]
      change _ ≤ ent _ _ + 2 * ev _ _ * R at hrec
      unfold A
      rw [← hu.mean f] at hrec ⊢
      linarith only [hm,hrec]
    have e := ev_cross hw f g (avg w f) (avg w g)
    simp only [sub_self, mul_zero, add_zero] at e
    rw [← e, split_ev _ _ i, ent, split_ev w (fun x => gap _ _) i, ← add_sum_erase _ _ hi]
    apply (add_le_add (aux false) (aux true)).trans
    change _ ≤ _ + 2 * ev w f * (A + R)
    rw [← hw.mean f, split_mass w i]
    have hm := hw.mean f
    rw [split_mass w i, split_ev w f i] at hm
    linear_combination (2 * R + A) * hm.symm

private def edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  (univ : Finset (Fin n × Fin n)).filter fun e => G.Adj e.1 e.2

private lemma edge_adj {e : Fin n × Fin n} (h : e ∈ edges G) : G.Adj e.1 e.2 :=
  (mem_filter.mp h).2

private lemma esum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n × Fin n → ℝ) :
    (∑ e ∈ edges G, z e) = ∑ i, ∑ j ∈ G.neighborFinset i, z (i,j) := by
  simp only [edges, sum_filter, Fintype.sum_prod_type, G.neighborFinset_eq_filter]

private lemma eswap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n × Fin n → ℝ) :
    (∑ e ∈ edges G, z e.swap) = ∑ e ∈ edges G, z e := by
  rw [esum, esum]
  simp only [G.neighborFinset_eq_filter, sum_filter, Prod.swap_prod_mk]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]

private def event (e : Fin n × Fin n) (x : Spin n) : ℝ :=
  if x e.1 = true ∧ x e.2 = false then 1 else 0

-- Each disagreeing edge contributes two to the score. Differentiation in inverse temperature
-- therefore gives a positive sum of restrictions to oriented edge events.
private def score (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Spin n) :=
  2 * ∑ e ∈ edges G, event e x

private lemma score_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Spin n) :
    score G x = ↑(edges G).card / 2 -
      1 / 2 * ∑ e ∈ edges G, sgn (x e.1) * sgn (x e.2) := by
  have h (e : Fin n × Fin n) :
      event e x + event e.swap x = 1/2 - 1/2 * (sgn (x e.1) * sgn (x e.2)) := by
    cases ha : x e.1 <;> cases hb : x e.2 <;> norm_num [event,ha,hb]
  have he := sum_congr (s₁ := edges G) rfl (fun e _ => h e)
  rw [sum_add_distrib, eswap G (fun e => event e x), sum_sub_distrib,
    ← mul_sum, sum_const, nsmul_eq_mul] at he
  unfold score
  linarith

private lemma score_flip (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n)
    (x : Spin n) :
    score G (flipAt i x) - score G x = 2 * sgn (x i) * fieldSum G i x := by
  let z := fun e : Fin n × Fin n => if e.1 = i then sgn (x i) * sgn (x e.2) else 0
  have hz : ∑ e ∈ edges G, z e = sgn (x i) * fieldSum G i x := by
    rw [esum, sum_eq_single i]
    · simp [z,fieldSum,mul_sum]
    · intro j _ hj
      simp [z,hj]
    · simp
  have he (e : Fin n × Fin n) (h : e ∈ edges G) :
      sgn (flipAt i x e.1) * sgn (flipAt i x e.2) =
      sgn (x e.1) * sgn (x e.2) - 2 * (z e + z e.swap) := by
    have hn := (edge_adj h).ne
    by_cases h1 : e.1 = i
    · have h2 : e.2 ≠ i := by grind
      simp [z, h1, h2, flip_ne x h2]
      cases hxi : x i <;> simp <;> ring
    by_cases h2 : e.2 = i
    · simp [z, h1, h2, flip_ne x h1]
      cases hxi : x i <;> simp <;> ring
    simp [z, h1, h2, flip_ne x h1, flip_ne x h2]
  rw [score_eq, score_eq, sum_congr rfl he, sum_sub_distrib, ← mul_sum, sum_add_distrib,
    eswap G z, hz]
  ring

private def wt (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Spin n → ℝ)
    (t : ℝ) (x : Spin n) := p x * exp (t * score G x)

private def flat (S : Finset (Fin n)) (p : Spin n → ℝ) :=
  ∀ i ∈ S, ∀ x, p (flipAt i x) = p x

variable {p : (Fin n → Bool) → ℝ}

private lemma flat.restrict (hp : flat S p) (i : Fin n) (b : Bool) :
    flat (S.erase i) (pin p i b) := by
  intro j hj x
  simp only [pin, flip_ne x (mem_erase.mp hj).1.symm, hp j (mem_erase.mp hj).2]

private lemma Box.wtBox (hp : Box S p) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℝ) :
    Box S (wt G p t) := by
  have e (x) : 0 < wt G p t x ↔ 0 < p x := by
    simp [wt, mul_pos_iff_of_pos_right (exp_pos _)]
  exact ⟨fun x => mul_nonneg (hp.nn _) (exp_pos _).le, by simpa only [e] using hp.live,
    fun i hi x hx => (e _).2 (hp.free i hi _ ((e _).1 hx)),
    fun i hi x y hx hy => hp.fixed i hi x y ((e _).1 hx) ((e _).1 hy)⟩

private lemma wt_law (hp : flat S p) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℝ) :
    Law G t S (wt G p t) := by
  intro i hi
  refine ⟨1,one_pos,fun x hx => ?_⟩
  unfold wt
  rw [hp i hi, one_mul, mul_assoc, ← exp_add]
  congr 2
  have h := score_flip G i x
  rw [hx, sgn_false] at h
  linear_combination t * h

private lemma field_bound (hd : G.IsRegularOfDegree d) (i : Fin n) (x : Spin n) :
    |fieldSum G i x| ≤ (d : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [show ∀ b, |sgn b| = 1 by intro b; cases b <;> simp, hd i]

private def ratio (d : ℕ) (β : ℝ) := 1 + exp (2 * β * d)

private lemma wt_bound (hd : G.IsRegularOfDegree d) (ht : 0 ≤ t) (hb : t ≤ β)
    (hp : flat S p) (hn : ∀ x, 0 ≤ p x) (hi : i ∈ S) (x : Spin n) :
    wt G p t x + wt G p t (flipAt i x) ≤ ratio d β * wt G p t x := by
  unfold wt ratio
  rw [hp i hi, add_mul, one_mul, add_le_add_iff_left, mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (hn x)
  rw [exp_le_exp]
  have he : sgn (x i) * fieldSum G i x ≤ d := by
    obtain ⟨hl,hu⟩ := abs_le.mp (field_bound hd i x)
    cases x i <;> simp <;> linarith
  have e := score_flip G i x
  nlinarith [mul_le_mul_of_nonneg_left he ht,
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) d), congrArg (t * ·) e]

private def branch (w : Spin n → ℝ) (e : Fin n × Fin n) :=
  pin (pin w e.1 true) e.2 false

private lemma branch_eq (w : Spin n → ℝ) (e : Fin n × Fin n) (x : Spin n) :
    branch w e x = w x * event e x := by
  simp [branch,pin,event]
  split_ifs <;> grind

private lemma wt_pin (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Spin n → ℝ)
    (t : ℝ) (i : Fin n) (b : Bool) :
    wt G (pin p i b) t = pin (wt G p t) i b := by
  ext x
  simp [wt,pin]

private lemma wt_branch (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Spin n → ℝ)
    (t : ℝ) (e : Fin n × Fin n) :
    wt G (branch p e) t = branch (wt G p t) e := by simp only [branch,wt_pin]

private lemma pin_bound (hd : G.IsRegularOfDegree d) (ht : 0 ≤ t) (hb : t ≤ β)
    (hp : Box S p) (hflat : flat S p) (i : Fin n) (b : Bool) :
    pin p i b = 0 ∨
    Box (S.erase i) (pin p i b) ∧ (i ∉ S → pin p i b = p) ∧
      mass (wt G p t) ≤ ratio d β * mass (wt G (pin p i b) t) := by
  by_cases hi : i ∈ S
  · refine Or.inr ⟨hp.restrict hi b, fun h => (h hi).elim, ?_⟩
    rw [wt_pin]
    let w := wt G p t
    have e : mass w = ∑ x, (pin w i b x + pin w i (!b) (flipAt i x)) := by
      rw [sum_add_distrib, flip_sum]
      change mass w = mass _ + mass _
      cases b <;> simp [split_mass w i, add_comm]
    change mass w ≤ _ * mass (pin w i b)
    rw [e, mass, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h : w x + w (flipAt i x) ≤ ratio d β * w x := wt_bound hd ht hb hflat hp.nn hi x
    cases b <;> cases hx : x i <;> simp [pin,hx,h]
  obtain ⟨y,hy⟩ := hp.live
  have e : pin p i b = if y i = b then p else 0 := by
    ext x
    rcases (hp.nn x).eq_or_lt with h|h
    · simp [pin,ite_apply,← h]
    simp [pin,hp.fixed i hi x y h hy,ite_apply]
  rw [e]
  split
  · have hr : 1 ≤ ratio d β := by exact le_add_of_nonneg_right (exp_pos _).le
    exact Or.inr ⟨by rwa [erase_eq_of_notMem hi], fun _ => rfl,
      le_mul_of_one_le_left (hp.wtBox G t).pos.le hr⟩
  exact Or.inl rfl

private lemma branch_bound (hd : G.IsRegularOfDegree d) (ht : 0 ≤ t) (hb : t ≤ β)
    (hp : Box S p) (hflat : flat S p) (e : Fin n × Fin n) :
    branch p e = 0 ∨
    ∃ T ⊆ S, Box T (branch p e) ∧ flat T (branch p e) ∧ (T = S → branch p e = p) ∧
      mass (wt G p t) ≤ (ratio d β)^2 * mass (wt G (branch p e) t) := by
  rcases pin_bound hd ht hb hp hflat e.1 true with h|⟨h1,he1,hm1⟩
  · left
    ext x
    rw [branch,h]
    simp [pin]
  have hf := hflat.restrict e.1 true
  rcases pin_bound hd ht hb h1 hf e.2 false with h|⟨h2,he2,hm2⟩
  · exact Or.inl h
  refine Or.inr ⟨_, Subset.trans (erase_subset _ _) (erase_subset _ _), h2,
    hf.restrict _ _, ?_, ?_⟩
  · intro he
    have h : e.1 ∉ S := by rw [← he]; simp
    have h' : e.2 ∉ S := by rw [← he]; simp
    exact (he2 (fun hm => h' (mem_erase.mp hm).2)).trans (he1 h)
  · rw [sq, mul_assoc]
    exact hm1.trans (mul_le_mul_of_nonneg_left hm2 (by unfold ratio; positivity))

private def osc (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n × Fin n → ℝ) (i : Fin n) :=
  ∑ j ∈ G.neighborFinset i, (|z (i,j)| + |z (j,i)|)

private def observable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n × Fin n → ℝ) (x : Spin n) :=
  ∑ e ∈ edges G, event e x * z e

private lemma obs_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n × Fin n → ℝ) (i : Fin n) (x : Spin n) :
    |observable G z (flipAt i x) - observable G z x| ≤ osc G z i := by
  let a (e : Fin n × Fin n) := if e.1 = i then |z e| else 0
  let b (e : Fin n × Fin n) := if e.1 = i then |z e.swap| else 0
  have he : osc G z i = ∑ e ∈ edges G, (a e + b e.swap) := by
    rw [sum_add_distrib, eswap G b, esum, esum, sum_eq_single_of_mem i (mem_univ _),
      sum_eq_single_of_mem (s := univ) i (mem_univ _)]
    · simp [osc,a,b,sum_add_distrib]
    · intro j _ hj
      simp [b,hj]
    · intro j _ hj
      simp [a,hj]
  unfold observable
  rw [← sum_sub_distrib, he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun e _ => ?_
  rw [← sub_mul, abs_mul]
  have h : |event e (flipAt i x) - event e x| ≤ 1 := by
    unfold event
    split_ifs <;> norm_num
  by_cases h1 : e.1 = i
  · simpa [a,b,h1] using (mul_le_mul_of_nonneg_right h (abs_nonneg (z e))).trans
      (show 1 * |z e| ≤ a e + b e.swap by simp [a,b,h1]; split <;> simp)
  by_cases h2 : e.2 = i
  · simpa [a,b,h1,h2] using mul_le_mul_of_nonneg_right h (abs_nonneg (z e))
  simp [a,b,event,h1,h2,flip_ne x h1,flip_ne x h2]

private lemma osc_sq (hd : G.IsRegularOfDegree d) (z : Fin n × Fin n → ℝ) :
    ∑ i, (osc G z i)^2 ≤ 4 * (d : ℝ) * ∑ e ∈ edges G, (z e)^2 := by
  have h (i : Fin n) : (osc G z i)^2 ≤
      (d : ℝ) * ∑ j ∈ G.neighborFinset i, 2 * (z (i,j)^2 + z (j,i)^2) := by
    unfold osc
    refine le_trans sq_sum_le_card_mul_sum_sq ?_
    rw [G.card_neighborFinset_eq_degree,hd i]
    gcongr with j
    nlinarith [sq_nonneg (|z (i,j)| - |z (j,i)|), sq_abs (z (i,j)), sq_abs (z (j,i))]
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  have he := esum G (fun e => 2 * (z e ^ 2 + z e.swap ^ 2))
  simp only [Prod.swap_prod_mk] at he
  rw [← mul_sum, ← he,
    ← mul_sum, sum_add_distrib, eswap G (fun e => z e ^ 2)]
  exact le_of_eq (by ring)

private def coeff (w f : Spin n → ℝ) (e : Fin n × Fin n) :=
  if 0 < mass (branch w e) then (avg (branch w e) f - avg w f) / avg w f else 0

private def loss (w f : Spin n → ℝ) (e : Fin n × Fin n) :=
  ev (branch w e) (fun x => (f x - avg w f) * coeff w f e)

private lemma loss_bound (hd : G.IsRegularOfDegree d) (ht : 0 ≤ t) (hb : t ≤ β)
    (hp : Box S p) (hflat : flat S p) (hf : ∀ x, 0 < f x)
    (e : Fin n × Fin n) :
    ev (wt G p t) f * (coeff (wt G p t) f e)^2 ≤
      (ratio d β)^2 * loss (wt G p t) f e ∧
    ev (branch (wt G p t) e) (fun x => gap (f x) (avg (wt G p t) f)) ≤
      ent (branch (wt G p t) e) f + loss (wt G p t) f e := by
  have hw := hp.wtBox G t
  have hpos := hw.ap hf
  rcases branch_bound hd ht hb hp hflat e with h|⟨T,_,hu,_,_,hm⟩
  · have he : branch (wt G p t) e = 0 := by rw [← wt_branch, h]; ext; simp [wt]
    simp [coeff,loss,ent,he,ev,mass]
  have hbox := hu.wtBox G t
  rw [wt_branch] at hbox hm
  let u := branch (wt G p t) e
  let w := wt G p t
  have hl : loss w f e = mass u * ((avg u f - avg w f)^2 / avg w f) := by
    have hc : coeff w f e = (avg u f - avg w f) / avg w f := ite_eq_left hbox.pos
    unfold loss
    rw [hc]
    change ev u _ = _
    have h1 := hbox.mean f
    change mass u * avg u f = ev u f at h1
    simp only [ev, ← mul_assoc, ← sum_mul, mul_sub, sum_sub_distrib]
    change (ev u f - mass u * avg w f) * _ = _
    rw [← h1]
    ring
  change ev w f * coeff w f e ^ 2 ≤ _ * loss w f e ∧
    ev u (fun x => gap (f x) (avg w f)) ≤ ent u f + loss w f e
  rw [hl, ev_shift hbox, ← hw.mean]
  refine ⟨?_, add_le_add_right (mul_le_mul_of_nonneg_left
    (gap_up (hbox.ap hf) hpos) hbox.pos.le) _⟩
  rw [show coeff w f e = (avg u f - avg w f) / avg w f from ite_eq_left hbox.pos]
  change mass w * _ * _ ≤ _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hpos.le)
    (sq_nonneg _)).trans
  change (ratio d β)^2 * mass u * _ * _ ≤ _
  have hne : avg w f ≠ 0 := hpos.ne'
  apply le_of_eq
  field_simp
  rfl

private def scale (d : ℕ) (β K : ℝ) := 16 * (radius d β K)^2 * d * (ratio d β)^2

-- Apply concentration to the weighted sum of edge indicators. Choosing the coefficients
-- from the conditional means bounds the sum of the losses by a multiple of entropy.
private lemma loss_sum (hd : G.IsRegularOfDegree d) (hd3 : 3 ≤ d) (ht : 0 ≤ t) (hb : t ≤ β)
    {K : ℝ} (hk : 0 ≤ K) (hK : 1 + ((d : ℝ) - 1) * tanh β * K ≤ K)
    (hp : Box S p) (hflat : flat S p) (hf : ∀ x, 0 < f x) :
    ∑ e ∈ edges G, loss (wt G p t) f e ≤ 2 * scale d β K * ent (wt G p t) f := by
  let w := wt G p t
  let z := coeff w f
  let D := scale d β K
  have hw := hp.wtBox G t
  have hD : 0 < D := by
    have htan : 0 ≤ tanh β := by simpa using strictMono_tanh.monotone (ht.trans hb)
    have hd' : 0 < d := by omega
    unfold D scale ratio radius
    positivity
  have h := concentration hd ht hb hk hK hw (wt_law hflat G t) hf
    (fun i => osc G z i / D) (fun i => div_nonneg
      (sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hD.le)
    (g := fun x => observable G z x / D) (fun i x => by
      rw [← sub_div, abs_div, abs_of_pos hD]
      exact div_le_div_of_nonneg_right (obs_bound G z i x) hD.le)
  have e : ev w (fun x => (f x - avg w f) * (observable G z x / D)) =
      (∑ e ∈ edges G, loss w f e) / D := by
    unfold loss ev observable
    simp only [← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro x _
    rw [branch_eq]
    unfold z
    ring
  have ho := (sum_le_univ_sum_of_nonneg (s := S) (f := fun i => osc G z i ^ 2)
    (fun _ => sq_nonneg _)).trans (osc_sq hd z)
  have hl := sum_le_sum (s := edges G) fun e _ => (loss_bound hd ht hb hp hflat hf e).1
  rw [← mul_sum, ← mul_sum] at hl
  have hbnd : ev w f * (∑ i ∈ S, osc G z i ^ 2) ≤
      4 * d * (ratio d β)^2 * (∑ e ∈ edges G, loss w f e) := by
    apply (mul_le_mul_of_nonneg_left ho (hw.ev_pos hf).le).trans
    rw [mul_left_comm, mul_assoc (4 * (d : ℝ))]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  rw [e] at h
  simp only [← mul_div_assoc,div_pow,mul_pow,← sum_div,← mul_sum] at h
  field_simp at h
  change (∑ e ∈ edges G, loss w f e) ≤ 2 * D * ent w f
  apply le_of_mul_le_mul_left _ hD
  have heq : D * (∑ e ∈ edges G, loss w f e) =
      4 * radius d β K ^ 2 * (4 * d * (ratio d β)^2 * (∑ e ∈ edges G, loss w f e)) := by
    unfold D scale
    ring
  change ev w f * _ ≤ _ at hbnd
  dsimp only [w] at *
  linarith only [h,heq,mul_le_mul_of_nonneg_left hbnd (sq_nonneg (radius d β K))]

private lemma gap_tangent {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    x * log r + y * (1 - r) ≤ gap x y := by
  have h := gap_nn hx (mul_pos hy hr)
  unfold gap at *
  rw [log_mul hy.ne' hr.ne'] at h
  linarith

private lemma gap_avg (hw : Box S w) (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    mass w * gap (avg w f) (avg w g) ≤ ev w (fun x => gap (f x) (g x)) := by
  let r := avg w f / avg w g
  have hp := hw.ap hf
  have hq := hw.ap hg
  have h := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (gap_tangent (hf x) (hg x) (div_pos hp hq)) (hw.nn x)
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul] at h
  change ev w f * log r + ev w g * (1 - r) ≤ _ at h
  apply le_trans _ h
  rw [← hw.mean f, ← hw.mean g]
  unfold gap r
  rw [log_div hp.ne' hq.ne']
  apply le_of_eq
  field_simp
  ring

private lemma flat_avg (h : flat S p) (hi : i ∈ S) (hg : ∀ x, g (flipAt i x) = g x)
    (b : Bool) : avg (pin p i b) g = avg p g := by
  have e (a : Spin n → ℝ) (ha : ∀ x, a (flipAt i x) = a x) :
      ev p a = 2 * ev (pin p i b) a := by
    rw [split_ev p a i]
    have eq : ev (pin p i true) a = ev (pin p i false) a := by
      unfold ev
      rw [← flip_sum i (fun x => pin p i true x * a x)]
      exact sum_congr rfl fun x _ => by simp [pin,ha,h i hi]
    cases b <;> rw [eq] <;> ring
  have em : mass p = 2 * mass (pin p i b) := by
    simpa [mass,ev] using e (fun _ => 1) (fun _ => rfl)
  rw [avg,avg,e g hg,em,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

private def cost (S : Finset (Fin n)) (f : Spin n → ℝ) (u : Fin n → Spin n → ℝ)
    (x : Spin n) := ∑ i ∈ S, gap (f x) (u i x)

variable {u : Fin n → (Fin n → Bool) → ℝ}

-- At inverse temperature zero, split at a free site and use joint convexity of the gap
-- to pay for the entropy of the two conditional means.
private lemma product_ent (hp : Box S p) (h : flat S p) (hf : ∀ x, 0 < f x)
    (hu : ∀ i x, 0 < u i x) (he : ∀ i x, u i (flipAt i x) = u i x) :
    ent p f ≤ ev p (cost S f u) := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [hp.zero_ent,ev,cost]
    obtain ⟨i,hi⟩ := hs
    refine le_trans (show ev p (fun x => gap (f x) (avg p (u i))) ≥ ent p f from by
      rw [ev_shift hp]
      exact le_add_of_nonneg_right (mul_nonneg hp.pos.le (gap_nn (hp.ap hf) (hp.ap (hu i))))) ?_
    rw [split_ev _ _ i, split_ev p (cost S f u) i]
    have aux (b : Bool) :
        ev (pin p i b) (fun x => gap (f x) (avg p (u i))) ≤ ev (pin p i b) (cost S f u) := by
      have hw := hp.restrict hi b
      rw [ev_shift hw, ← flat_avg h hi (he i) b]
      apply (add_le_add (ih _ (erase_ssubset hi) hw (h.restrict i b))
        (gap_avg hw hf (hu i))).trans
      unfold ev cost
      rw [← sum_add_distrib]
      exact sum_le_sum fun x _ => by rw [← mul_add, sum_erase_add _ _ hi]
    exact add_le_add (aux false) (aux true)

private def rate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w g : Spin n → ℝ) :=
  2 * ∑ e ∈ edges G, ev (branch w e) g

private lemma ev_deriv (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p g : Spin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ev (wt G p s) g) (rate G (wt G p t) g) t := by
  have e : rate G (wt G p t) g =
      ∑ x, p x * (exp (t * score G x) * (1 * score G x)) * g x := by
    unfold rate ev
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [branch_eq, ← sum_mul, ← mul_sum]
    unfold wt
    conv_rhs => arg 1; arg 2; arg 2; rw [score]
    ring
  rw [e]
  exact HasDerivAt.fun_sum (A := fun x s => wt G p s x * g x) fun x _ =>
    ((((hasDerivAt_id' t).mul_const (score G x)).exp).const_mul (p x)).mul_const (g x)

private lemma ent_deriv (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hp : Box S p) (hf : ∀ x, 0 < f x) (t : ℝ) :
    HasDerivAt (fun s => ent (wt G p s) f)
      (rate G (wt G p t) (fun x => gap (f x) (avg (wt G p t) f))) t := by
  let F := fun x => f x * log (f x)
  let w := wt G p
  let a := fun s => avg (w s) f
  have hm : HasDerivAt (fun s => mass (w s)) (rate G (w t) (fun _ => 1)) t := by
    simpa [ev,mass,w,rate] using ev_deriv G p (fun _ => 1) t
  have hw := hp.wtBox G t
  have ha := (ev_deriv G p f t).div hm hw.pos.ne'
  have he : (fun s => ent (w s) f) =
      fun s => ev (w s) F - ev (w s) f * log (a s) := by
    funext s
    have h := (hp.wtBox G s).mean f
    change mass (w s) * a s = ev (w s) f at h
    change ev (w s) (fun x => gap (f x) (a s)) = _
    simp only [ev,gap,F,mul_sub,mul_add,← mul_assoc,sum_sub_distrib,sum_add_distrib,← sum_mul]
    unfold mass ev at h
    rw [h]
    ring
  change HasDerivAt (fun s => ent (w s) f) (rate G (w t) (fun x => gap (f x) (a t))) t
  rw [he]
  have e := (ev_deriv G p F t).sub ((ev_deriv G p f t).mul (ha.log (hw.ap hf).ne'))
  have eq : rate G (w t) (fun x => gap (f x) (a t)) =
      rate G (w t) F - rate G (w t) f * log (a t) - rate G (w t) f +
        rate G (w t) (fun _ => 1) * a t := by
    simp only [rate, ev, gap, F, mul_sub, mul_add, ← mul_assoc, sum_sub_distrib,
      sum_add_distrib, ← sum_mul,mul_one]
  rw [eq]
  convert e using 1
  · rfl
  change _ = rate G (w t) F - (rate G (w t) f * log (a t) + ev (w t) f *
    ((rate G (w t) f * mass (w t) - ev (w t) f * rate G (w t) (fun _ => 1)) /
      mass (w t)^2 / a t))
  have h1 : 0 < mass (w t) := hw.pos
  have h2 : 0 < ev (w t) f := hw.ev_pos hf
  unfold a avg
  field_simp
  ring

private lemma comparison {H : ℝ → ℝ} {L : ℝ} (h0 : H 0 ≤ 0)
    (hh : ∀ s, 0 ≤ s → s ≤ β → ∃ v, HasDerivAt H v s ∧ v ≤ L * H s)
    (ht : 0 ≤ t) (hb : t ≤ β) : H t ≤ 0 := by
  let F := fun s => H s * exp (-L * s)
  have h (s) (hs : s ∈ Set.Icc 0 β) : ∃ v, HasDerivAt F v s ∧ v ≤ 0 := by
    obtain ⟨v,hv,he⟩ := hh s hs.1 hs.2
    refine ⟨_, hv.mul (((hasDerivAt_id' s).const_mul (-L)).exp), ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right he (exp_pos (-L * s)).le]
  have ha : AntitoneOn F (Set.Icc 0 β) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (h s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs =>
        (h s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro s hs
    obtain ⟨v,hv,he⟩ := h s (interior_subset hs)
    rwa [hv.deriv]
  have hle := ha (Set.left_mem_Icc.mpr (ht.trans hb)) ⟨ht,hb⟩ ht
  simp only [F,mul_zero,exp_zero,mul_one] at hle
  exact nonpos_of_mul_nonpos_left (hle.trans h0) (exp_pos _)

-- Compare entropy with an exponentially growing multiple of the local cost. In the derivative
-- of their difference, each nonempty edge event either pins a new spin or leaves the weight
-- unchanged. Induction controls the former terms and an integrating factor handles the latter.
private lemma factorization (hd : G.IsRegularOfDegree d) (hd3 : 3 ≤ d)
    {K : ℝ} (hk : 0 ≤ K) (hK : 1 + ((d : ℝ) - 1) * tanh β * K ≤ K)
    (hf : ∀ x, 0 < f x) (hu : ∀ i x, 0 < u i x) (he : ∀ i x, u i (flipAt i x) = u i x)
    (hp : Box S p) (hflat : flat S p) (ht : 0 ≤ t) (hb : t ≤ β) :
    ent (wt G p t) f ≤ exp (4 * scale d β K * t) * ev (wt G p t) (cost univ f u) := by
  classical
  let c := 4 * scale d β K
  let g := cost univ f u
  induction S using Finset.strongInductionOn generalizing p t with
  | _ S ih =>
    let w := wt G p
    let H := fun s => ent (w s) f - exp (c * s) * ev (w s) g
    let a := fun e => if branch p e = p then (1 : ℝ) else 0
    apply sub_nonpos.mp
    refine comparison (H := H) (L := c + 2 * ∑ e ∈ edges G, a e) ?_ ?_ ht hb
    · have e : w 0 = p := by ext; simp [w,wt]
      simp only [H,e,mul_zero,exp_zero,one_mul,sub_nonpos]
      apply (product_ent hp hflat hf hu he).trans
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg
        (fun i => gap_nn (hf x) (hu i x))) (hp.nn x)
    intro s hs hsβ
    have hder := (ent_deriv G hp hf s).sub
      ((((hasDerivAt_id' s).const_mul c).exp).mul (ev_deriv G p g s))
    refine ⟨_,hder,?_⟩
    have hbranch (e) :
        ent (branch (w s) e) f ≤ exp (c * s) * ev (branch (w s) e) g + a e * H s := by
      rw [show branch (w s) e = wt G (branch p e) s from (wt_branch G p s e).symm]
      unfold a
      split
      next eq => rw [eq]; unfold H w; ring_nf; exact le_rfl
      next ne =>
        rw [zero_mul,add_zero]
        rcases branch_bound hd hs hsβ hp hflat e with hz|⟨T,hT,hb',hfl,heq,_⟩
        · simp [hz,wt,ent,ev]
        exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hT,fun h => ne (heq h)⟩) hb' hfl hs hsβ
    have hsum := sum_le_sum (s := edges G) fun e _ =>
      (loss_bound hd hs hsβ hp hflat hf e).2.trans (add_le_add_left (hbranch e) _)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul] at hsum
    have hl := loss_sum hd hd3 hs hsβ hk hK hp hflat hf
    change rate G (w s) (fun x => gap (f x) (avg (w s) f)) -
      (exp (c*s) * (c*1) * ev (w s) g + exp (c*s) * rate G (w s) g) ≤ _ * H s
    unfold rate
    dsimp only [H,w,c] at hsum ⊢
    linarith only [hsum,hl]

private def bath (w f : Spin n → ℝ) (i : Fin n) (x : Spin n) :=
  (w x * f x + w (flipAt i x) * f (flipAt i x)) / (w x + w (flipAt i x))

private def step (w f : Spin n → ℝ) (x : Spin n) :=
  (∑ i, bath w f i x) / (n : ℝ)

private lemma bath_flip (w f : Spin n → ℝ) (i : Fin n) (x : Spin n) :
    bath w f i (flipAt i x) = bath w f i x := by
  simp [bath,add_comm]

private lemma bath_pos (hw : ∀ x, 0 < w x) (hf : ∀ x, 0 < f x) (i : Fin n) (x : Spin n) :
    0 < bath w f i x := by
  unfold bath
  exact div_pos (add_pos (mul_pos (hw _) (hf _)) (mul_pos (hw _) (hf _))) (add_pos (hw _) (hw _))

private lemma step_pos (hn : 0 < n) (hw : ∀ x, 0 < w x) (hf : ∀ x, 0 < f x) (x : Spin n) :
    0 < step w f x := by
  let instLocalAuto1 : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact div_pos (sum_pos (fun i _ => bath_pos hw hf i x) univ_nonempty) (by positivity)

private lemma paired (hw : ∀ x, 0 < w x) (f : Spin n → ℝ) (i : Fin n)
    (hg : ∀ x, g (flipAt i x) = g x) :
    ev w (fun x => (f x - bath w f i x) * g x) = 0 := by
  let z := fun x => w x * ((f x - bath w f i x) * g x)
  have e : ∑ x, (z x + z (flipAt i x)) = 0 := by
    apply sum_eq_zero
    intro x _
    unfold z
    rw [bath_flip,hg]
    have h := div_mul_cancel₀ (w x * f x + w (flipAt i x) * f (flipAt i x))
      (add_pos (hw x) (hw (flipAt i x))).ne'
    unfold bath
    linear_combination -g x * h
  rw [sum_add_distrib,flip_sum] at e
  change ∑ x, z x = 0
  linarith

private lemma step_preserves (hn : 0 < n) (hw : ∀ x, 0 < w x) (f : Spin n → ℝ) :
    ev w (step w f) = ev w f := by
  have e (i : Fin n) : ev w (bath w f i) = ev w f := by
    have h := paired hw f i (g := fun _ => 1) (fun _ => rfl)
    simp only [ev,mul_one,mul_sub,sum_sub_distrib,sub_eq_zero] at h
    exact h.symm
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [ev,step,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  change (∑ i, ev w (bath w f i)) / n = ev w f
  simp [e,hn']

private lemma bath_identity (hw : ∀ x, 0 < w x) (f : Spin n → ℝ) (i : Fin n) (a : ℝ) :
    ev w (fun x => gap (bath w f i x) a) + ev w (fun x => gap (f x) (bath w f i x)) =
      ev w (fun x => gap (f x) a) := by
  have e := paired hw f i (g := fun x => log a - log (bath w f i x))
    (fun x => by rw [bath_flip])
  unfold ev at *
  rw [← sum_add_distrib, ← add_zero (∑ x, w x * gap (f x) a), ← e, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold gap; ring

private lemma step_drop (hn : 0 < n) (hw : ∀ x, 0 < w x) (hf : ∀ x, 0 < f x) :
    (n:ℝ) * ent w (step w f) + ev w (cost univ f (bath w f)) ≤ n * ent w f := by
  let a := avg w f
  have hbox : Box univ w :=
    ⟨fun x => (hw x).le, ⟨fun _ => true, hw _⟩, fun _ _ _ _ => hw _, by simp⟩
  have ha : 0 < a := hbox.ap hf
  have e (x) : (n:ℝ) * gap (step w f x) a ≤ ∑ i, gap (bath w f i x) a := by
    have hx := step_pos hn hw hf x
    have h := sum_le_sum (s := univ) fun i _ =>
      gap_tangent (bath_pos hw hf i x) ha (div_pos hx ha)
    rw [sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      log_div hx.ne' ha.ne'] at h
    have he : ∑ i, bath w f i x = (n:ℝ) * step w f x :=
      (mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm
    rw [he] at h
    apply le_trans _ h
    unfold gap
    apply le_of_eq
    field_simp
    ring
  have he := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (e x) (hw x).le
  simp only [mul_left_comm (w _) (n:ℝ), ← mul_sum] at he
  have eq : avg w (step w f) = a := by rw [avg,step_preserves hn hw]; rfl
  rw [ent,eq]
  apply (add_le_add_left he _).trans
  have h := sum_congr (s₁ := univ) rfl fun i _ => bath_identity hw f i a
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold ev at h
  rw [sum_comm, sum_comm (f := fun i x => w x * gap (f x) (bath w f i x))] at h
  simp only [← mul_sum] at h
  exact h.le

private def weights (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : ℝ) :=
  wt G (fun _ => 1) β

private lemma weights_pos (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : ℝ) (x : Spin n) :
    0 < weights G β x := by simp [weights,wt,exp_pos]

private lemma weights_box (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : ℝ) :
    Box univ (weights G β) :=
  ⟨fun x => (weights_pos G β x).le, ⟨fun _ => true, weights_pos _ _ _⟩,
    fun _ _ _ _ => weights_pos _ _ _, by simp⟩

private lemma weight_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : ℝ) (x : Spin n) :
    isingWeight G β x = exp (-β * (↑(edges G).card / 2)) * weights G β x := by
  unfold isingWeight weights wt
  rw [one_mul,← exp_add,score_eq,esum]
  simp only [G.neighborFinset_eq_filter,sum_filter]
  congr 1
  ring

private lemma gibbs_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : ℝ) (x : Spin n) :
    isingGibbs G β x = weights G β x / mass (weights G β) := by
  simp only [isingGibbs, weight_eq, ← mul_sum, mul_div_mul_left _ _ (exp_pos _).ne',mass]

private lemma two_sites (r : Spin n → ℝ) (i : Fin n) (y : Spin n) :
    (∑ x, if ∀ j, j ≠ i → y j = x j then r x else 0) = r y + r (flipAt i y) := by
  have e (x : Spin n) : (∀ j, j ≠ i → y j = x j) ↔ x = y ∨ x = flipAt i y := by
    constructor
    · intro h
      by_cases hx : x i = y i
      · left
        ext j
        exact if hj : j = i then hj ▸ hx else (h j hj).symm
      right
      ext j
      by_cases hj : j = i
      · subst j
        cases h1 : x i <;> cases h2 : y i <;> simp_all
      rw [flip_ne y hj,h j hj]
    rintro (rfl|rfl) j hj
    · rfl
    exact (flip_ne _ hj).symm
  have ne : y ≠ flipAt i y := by
    intro h
    have h' := congrFun h i
    rw [flip_self] at h'
    cases hy : y i <;> simp [hy] at h'
  have he (x : Spin n) :
      (if ∀ j, j ≠ i → y j = x j then r x else 0) =
      (if x = y then r x else 0) + (if x = flipAt i y then r x else 0) := by
    simp only [e]
    split_ifs <;> grind
  simp only [he,sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true]

private lemma matrix_step (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : ℝ)
    (hn : 0 < n) (r : Spin n → ℝ) (y : Spin n)
    (h : ∀ x, weights G β x * f x = weights G β x + mass (weights G β) * r x) :
    weights G β y * step (weights G β) f y =
      weights G β y + mass (weights G β) * ∑ x, r x * glauberMatrix G β x y := by
  let w := weights G β
  have eq (i : Fin n) :
      (∑ x, r x * (if ∀ j, j ≠ i → y j = x j then
        isingWeight G β y / (isingWeight G β y + isingWeight G β (flipAt i y)) else 0)) =
      (r y + r (flipAt i y)) * (w y / (w y + w (flipAt i y))) := by
    rw [← two_sites r i y,sum_mul]
    simp only [weight_eq,← mul_add,mul_div_mul_left _ _ (exp_pos _).ne',ite_mul,mul_ite,
      zero_mul,mul_zero,w]
  have hh (i : Fin n) : w y * bath w f i y = w y +
      mass w * ((r y + r (flipAt i y)) * (w y / (w y + w (flipAt i y)))) := by
    have hn' := add_pos (weights_pos G β y) (weights_pos G β (flipAt i y))
    unfold bath w
    rw [h,h]
    field_simp
    ring
  have e := sum_congr (s₁ := univ) rfl fun i _ => hh i
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum] at e
  simp only [glauberMatrix, mul_left_comm (r _) (1 / (n:ℝ)), ← mul_sum]
  simp_rw [mul_sum _ _ (r _)]
  rw [sum_comm]
  change w y * ((∑ i, bath w f i y) / n) = w y + mass w * (1 / (n:ℝ) *
    ∑ i, ∑ x, r x * (if ∀ j, j ≠ i → y j = x j then
      isingWeight G β y / (isingWeight G β y + isingWeight G β (flipAt i y)) else 0))
  simp_rw [eq]
  rw [← mul_div_assoc,e]
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp

private def budget (d : ℕ) (β : ℝ) := 2 + 2 * β * d

private lemma weight_log (hd : G.IsRegularOfDegree d) (hb : 0 ≤ β) (hn : 0 < n)
    (x : Spin n) : log (1 + mass (weights G β) / weights G β x) ≤ budget d β * n := by
  let w := weights G β
  have hs (y : Spin n) : 0 ≤ score G y ∧ score G y ≤ 2 * ((n:ℝ) * d) := by
    unfold score
    rw [esum]
    constructor
    · exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => by
        unfold event; split <;> norm_num)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∑ i : Fin n, ∑ _j ∈ G.neighborFinset i, (1:ℝ) := by
        exact sum_le_sum fun i _ => sum_le_sum fun j _ => by unfold event; split <;> norm_num
      _ = _ := by simp [hd _]
  have h1 : 1 ≤ w x := by
    simp only [w,weights,wt,one_mul]
    exact one_le_exp_iff.mpr (mul_nonneg hb (hs x).1)
  have h2 : mass w ≤ (2:ℝ)^n * exp (β * (2 * (n * (d:ℝ)))) := by
    apply le_trans (sum_le_sum (s := univ) (f := w)
      (g := fun _ => exp (β * (2 * (n * (d:ℝ))))) fun y _ => ?_)
    · simp [Spin]
    simp only [w,weights,wt,one_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs y).2 hb)
  have hw : w x ≤ mass w := single_le_sum (fun y _ => (weights_pos G β y).le) (mem_univ x)
  have hm : 0 < mass w := (weights_box G β).pos
  have hx : 0 < w x := weights_pos _ _ _
  have h3 : 1 + mass w / w x ≤ 2 * ((2:ℝ)^n * exp (β * (2 * (n * (d:ℝ))))) := by
    linarith [div_le_self hm.le h1]
  apply (log_le_log (by positivity : 0 < 1 + mass w / w x) h3).trans
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow,log_exp]
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold budget
  nlinarith

-- Add one to the density of the starting point mass so that every logarithm has a positive
-- argument. The resulting density has mean two, which each heat-bath step preserves.
private def start (w : Spin n → ℝ) (x y : Spin n) :=
  if x = y then 1 + mass w / w x else 1

private lemma start_bound (hd : G.IsRegularOfDegree d) (hb : 0 ≤ β) (hn : 0 < n)
    (x : Spin n) :
    ent (weights G β) (start (weights G β) x) ≤
      2 * mass (weights G β) * (budget d β * n) := by
  let w := weights G β
  have hw := weights_box G β
  have hm : 0 < mass w := hw.pos
  have hx : 0 < w x := weights_pos _ _ _
  have hf (y) : 0 < start w x y := by unfold start; split <;> positivity
  have h := ev_shift hw (start w x) 1
  have hnn := mul_nonneg hm.le (gap_nn (hw.ap hf) one_pos)
  change ent w _ ≤ 2 * mass w * _
  apply le_trans (le_add_of_nonneg_right hnn)
  rw [← h,ev,sum_eq_single x]
  · simp only [start,ite_true,gap,log_one,mul_zero,sub_zero]
    have he : w x * (1 + mass w / w x) = w x + mass w := by field_simp
    have hl : 0 ≤ log (1 + mass w / w x) := log_nonneg (by linarith [div_pos hm hx])
    have he' : w x ≤ mass w := single_le_sum (fun y _ => (weights_pos G β y).le) (mem_univ x)
    have hu : log (1 + mass w / w x) ≤ budget d β * n := weight_log hd hb hn x
    nlinarith only [he,hm,mul_le_mul_of_nonneg_right he' hl,
      mul_le_mul_of_nonneg_left hu hm.le,congrArg (· * log (1 + mass w / w x)) he]
  · intro y _ hy
    simp [start,Ne.symm hy,gap]
  simp

private lemma contraction (hd : G.IsRegularOfDegree d) (hd3 : 3 ≤ d) (hn : 0 < n)
    (hb : 0 ≤ β) {K : ℝ} (hk : 0 ≤ K) (hK : 1 + ((d : ℝ) - 1) * tanh β * K ≤ K)
    (hf : ∀ x, 0 < f x) :
    ent (weights G β) (step (weights G β) f) ≤
      ent (weights G β) f * exp (-(1 / (exp (4 * scale d β K * β) * n))) := by
  let w := weights G β
  have hw := weights_pos G β
  have hp : Box univ (fun _ : Spin n => (1:ℝ)) :=
    ⟨by simp, ⟨fun _ => true,one_pos⟩, by simp, by simp⟩
  have he := factorization hd hd3 hk hK hf (bath_pos hw hf) (bath_flip w f) hp
    (fun _ _ _ => rfl) hb le_rfl
  have h := step_drop hn hw hf
  have hnn : 0 ≤ ent w f := sum_nonneg fun x _ =>
    mul_nonneg (hw x).le (gap_nn (hf x) ((weights_box G β).ap hf))
  let A := exp (4 * scale d β K * β)
  have ha : 0 < A := exp_pos _
  have hna : 0 < A * n := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hnn)
  change ent w (step w f) ≤ ent w f * (-(1 / (A * n)) + 1)
  change ent w f ≤ A * ev w _ at he
  change _ * ent w (step w f) + ev w _ ≤ _ * ent w f at h
  rw [mul_add,mul_one,mul_neg,← mul_div_assoc,mul_one,neg_add_eq_sub,le_sub_comm,
    div_le_iff₀ hna]
  linarith only [he,mul_le_mul_of_nonneg_left h ha.le]

private lemma iterate_bound (hd : G.IsRegularOfDegree d) (hd3 : 3 ≤ d) (hn : 0 < n)
    (hb : 0 ≤ β) {K : ℝ} (hk : 0 ≤ K) (hK : 1 + ((d : ℝ) - 1) * tanh β * K ≤ K)
    (x : Spin n) (k : ℕ) :
    ∃ f : Spin n → ℝ, (∀ y, 0 < f y) ∧ ev (weights G β) f = 2 * mass (weights G β) ∧
      (∀ y, weights G β y * f y = weights G β y +
        mass (weights G β) * (glauberMatrix G β ^ k) x y) ∧
      ent (weights G β) f ≤ 2 * mass (weights G β) * (budget d β * n) *
        exp (-(k : ℝ) / (exp (4 * scale d β K * β) * n)) := by
  let w := weights G β
  have hw := weights_pos G β
  have hm : 0 < mass w := (weights_box G β).pos
  induction k with
  | zero =>
    have h (y) : w y * start w x y = w y + if x = y then mass w else 0 := by
      by_cases he : x = y
      · subst y
        have hx : 0 < w x := hw _
        simp only [start,ite_true]
        field_simp
      simp [start,he]
    refine ⟨start w x, fun y => ?_, ?_, fun y => ?_, ?_⟩
    · have hx : 0 < w x := hw _
      unfold start
      split <;> positivity
    · change ev w _ = 2 * mass w
      simp only [ev,h,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
      exact (two_mul _).symm
    · rw [pow_zero,Matrix.one_apply,h]
      simp [w]
    simpa using start_bound hd hb hn x
  | succ k ih =>
    obtain ⟨f,hf,hmf,he,hl⟩ := ih
    refine ⟨step w f,step_pos hn hw hf, (step_preserves hn hw f).trans hmf,fun y => ?_,?_⟩
    · rw [pow_succ,Matrix.mul_apply]
      exact matrix_step G β hn _ y he
    apply (contraction hd hd3 hn hb hk hK hf).trans
    apply (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans
    rw [mul_assoc _ (exp _) (exp _), ← exp_add,Nat.cast_succ]
    apply le_of_eq
    congr 2
    ring

private lemma small_tv (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : ℝ)
    (r : Spin n → ℝ) (hf : ∀ y, 0 < f y) (hmf : ev (weights G β) f = 2 * mass (weights G β))
    (he : ∀ y, weights G β y * f y = weights G β y + mass (weights G β) * r y)
    (hl : ent (weights G β) f ≤ mass (weights G β) / 64) :
    tvDist r (isingGibbs G β) ≤ 1 / 4 := by
  let w := weights G β
  have hm : 0 < mass w := (weights_box G β).pos
  have ha : avg w f = 2 := by rw [avg,hmf,mul_div_cancel_right₀ _ hm.ne']
  have h (y) :
      mass w * |r y - isingGibbs G β y| ≤
      16 * (w y * gap (f y) 2) + (w y * f y + w y * 2) / 16 := by
    have hw : 0 < w y := weights_pos _ _ _
    have e : mass w * (r y - isingGibbs G β y) = w y * (f y - 2) := by
      rw [gibbs_eq,mul_sub,mul_div_cancel₀ _ hm.ne']
      change mass w * r y - w y = _
      rw [mul_sub,he]
      unfold w
      ring
    rw [← abs_of_pos hm, ← abs_mul,e,abs_mul,abs_of_pos hw]
    have aux : |f y - 2| ≤ 16 * gap (f y) 2 + (f y + 2) / 16 := by
      have b := gap_low (hf y) (by norm_num : (0:ℝ) < 2)
      rw [abs_le]
      constructor
      · linarith only [b (-1/16)]
      linarith only [b (1/16)]
    exact (mul_le_mul_of_nonneg_left aux hw.le).trans_eq (by ring)
  have hs := sum_le_sum (s := univ) fun y _ => h y
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_div,sum_add_distrib,← sum_mul] at hs
  change mass w * _ ≤ 16 * ev w (fun y => gap (f y) 2) + (ev w f + mass w * 2) / 16 at hs
  rw [← ha,hmf] at hs
  change mass w * _ ≤ 16 * ent w f + _ at hs
  change ent w f ≤ mass w / 64 at hl
  rw [ha] at hs
  unfold tvDist
  apply le_of_mul_le_mul_left _ hm
  dsimp only [w] at *
  linarith only [hs,hl]

private lemma time_bound {A B M : ℝ} (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (hn : 2 ≤ n) :
    2 * M * (B * n) *
      exp (-((⌈A * (1 + 256 * B) * n * log n⌉₊ : ℕ) : ℝ) / (A * n)) ≤ M / 64 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hlog : 1/2 ≤ log n := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) hn']
  let k := ⌈A * (1 + 256 * B) * n * log n⌉₊
  have ht : 128 * B + log n ≤ (k:ℝ) / (A * n) := by
    apply le_trans _ (div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity))
    rw [le_div_iff₀ (by positivity : 0 < A * n)]
    nlinarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ A * B * n)]
  have he : 128 * B * n ≤ exp ((k:ℝ) / (A * n)) := by
    apply le_trans _ (exp_le_exp.mpr ht)
    rw [exp_add,exp_log hn0]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (128 * B)]) hn0.le
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  change _ ≤ M / 64 * exp ((k:ℝ) / (A * n))
  linarith only [mul_le_mul_of_nonneg_left he hm.le]

end

/--
Resolved true: Chen, Liu and Vigoda proved `O(n log n)` mixing of Glauber dynamics for the Ising
model on all graphs of maximum degree `Δ` whenever their edge weight `b` lies strictly between `(Δ -
2)/Δ` and `Δ/(Δ - 2)` (tree uniqueness); with `b = e^{-2β}` and no field, the zero-field
antiferromagnetic model at `β > 0` is in this region exactly when `(d - 1) tanh β < 1`. Source:
AimPL: Markov chain mixing times, Problem 1.3, http://aimpl.org/markovmixing/1/; resolution: Z.
Chen, K. Liu and E. Vigoda, Optimal mixing of Glauber dynamics: entropy factorization via
high-dimensional expansion, Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of
Computing (STOC 2021), 1537-1550, arXiv:2011.02075, Theorem 1.4: for all Δ ≥ 3 and δ ∈ (0, 1) there
is C = C(Δ, δ) such that for every n-vertex graph of maximum degree at most Δ, every β ∈
[(Δ-2+δ)/(Δ-δ), (Δ-δ)/(Δ-2+δ)] (weight β^{m(σ)}, m the number of monochromatic edges) and every
field λ > 0, Glauber dynamics for the Ising model mixes in at most C n log n steps; the tree
uniqueness threshold of the antiferromagnetic Ising model is β_c(Δ) = (Δ-2)/Δ, and the paper notes
that the theorem yields optimal mixing whenever β is between (Δ-2)/Δ and Δ/(Δ-2),
https://doi.org/10.1145/3406325.3451035.
-/
public theorem antiferromagneticIsingFastMixing_holds : antiferromagneticIsingFastMixing
    := by
  intro d hd3 β hb ht
  let K := (1 - ((d : ℝ) - 1) * Real.tanh β)⁻¹
  have hpos : 0 < 1 - ((d : ℝ) - 1) * Real.tanh β := sub_pos.mpr ht
  have hk : 0 ≤ K := (inv_pos.mpr hpos).le
  have hK : 1 + ((d : ℝ) - 1) * Real.tanh β * K ≤ K := by
    have e := mul_inv_cancel₀ hpos.ne'
    unfold K
    linarith
  let A := Real.exp (4 * scale d β K * β)
  refine ⟨A * (1 + 256 * budget d β), ?_⟩
  intro n G inst hd x
  rcases n.eq_zero_or_pos with rfl | hn
  · have hw : isingWeight G β x ≠ 0 := (Real.exp_pos _).ne'
    have he (y : Fin 0 → Bool) : y = x := Subsingleton.elim _ _
    simp [tvDist, isingGibbs, he, hw]
  have hd' := G.degree_lt_card_verts ⟨0,hn⟩
  rw [hd _, Fintype.card_fin] at hd'
  let k := ⌈A * (1 + 256 * budget d β) * n * Real.log n⌉₊
  obtain ⟨f,hf,hmf,he,hl⟩ := iterate_bound hd hd3 hn hb.le hk hK x k
  exact small_tv G β _ hf hmf he (hl.trans (time_bound (Real.exp_pos _)
    (by unfold budget; positivity) (weights_box G β).pos (by omega)))

end MathlibExt.Probability.AntiferromagneticIsingGlauberMixingAIMProbabilityProblem32Wanted
