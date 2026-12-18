/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The converse of the information limit on lines

On the line `lineGraph n ⌊n ^ β⌋` with `0 < β < 1` and error rate `0 < θ < 1/2`, every sequence of
estimators has worst-case error probability tending to `1` once the expected number of pairwise
samples stays below `(1 - ε) m*`, `m* = max (1/2) β · n log n / (1 - e^{-KL(1/2 ‖ θ)})`. This is the
converse part of Theorem 2 (1) of Chen, Kamath, Suh and Tse.

## Main result

* `lineGraph_worstCaseError_tendsto_one`, in the namespace
  `WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted` of its wanted statement.

## Proof

The proof follows the source's Lemma 10 (Appendix D.1, the case of lines with `r = n ^ β`, and
Appendix F.5), with the steps made explicit.

* **Bayes reduction.** The worst-case error is at least the average error over all labellings.
* **Genie.** Fix a set `S0` of vertices, the multiples of `k` below `k J`. Average the success
  probability over the labellings that differ only on `S0`. Reveal to the estimator the samples on
  the edges of no block (the edges inside `S0` and away from it) and the flips of the vertices of
  `S0` that meet a nonempty edge inside `S0`. For each remaining vertex `v` of `S0`, the samples on
  its edges leaving `S0` (its block) are then the only information about its label. Since an
  estimator returns at most two labellings up to the flips, the average success probability is at
  most `2 E[∏_v (1 - ω_v / 2)]`, the product over the vertices whose inner edges carry no sample,
  where `ω_v` is the overlap `∑ min (P₀, P₁)` of the two laws of the samples of `v`'s block.
* **Markov.** Each nonempty inner edge removes at most two vertices from the product; the expected
  number of nonempty inner edges is at most `λ` times their number, at most `λ |S0| ⌊r / k⌋`.
* **Overlap.** For a block of `d` edges, with `s = √(θ (1 - θ))`, `r_θ = √(θ / (1 - θ))` and
  `T` the number of disagreeing minus agreeing samples, `min (P₀, P₁) = √(P₀ P₁) r_θ ^ |T|` and
  `∑ √(P₀ P₁) = e^{-λ d (1 - 2 s)}`; an exponential-moment bound on `|T|` under the tilted law
  (Poisson-many samples, uniform bits), tilted by `u > 1` close to `1`, gives
  `ω ≥ r_θ ^ m e^{-λ d (1 - 2 s)} / 2` with `m` of order `λ d (u + u⁻¹ - 2) / log u`.
* **Asymptotics.** For `β ≤ 1/2` take `S0` spread over the whole line (`k = ⌈n ^ γ⌉`,
  `J = ⌊n / k⌋`, degrees at most `2 r`); for `β > 1/2` take `S0` in the first `ε r / 8` vertices
  (degrees at most `(1 + ε / 8) r`). In both cases `|S0| ω → ∞` and `λ r / k → 0`, using
  `e^{-KL(1/2 ‖ θ)} = 2 s` and that the line has at least `r (n - 2 r)` edges.

## References

* Yuxin Chen, Govinda Kamath, Changho Suh and David Tse, "Community Recovery in Graphs with
  Locality", ICML 2016, PMLR 48; preprint arXiv:1602.03828, Theorem 2 (1), Appendix D.1 (lines
  with `r = n ^ β`, from Lemma 10) and Appendix F.5 (proof of Lemma 10).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal
open MeasureTheory Nat

namespace Domains.Biology.ComputationalBiology.CommunityRecoveryLocality

section Generic


-- Sum over a finite pi type of a product of coordinate functions.
private theorem tsum_fin_pi_prod : ∀ (n : ℕ) {β : Fin n → Type*} (g : ∀ i, β i → ℝ≥0∞),
    ∑' f : (∀ i, β i), ∏ i, g i (f i) = ∏ i, ∑' b, g i b
  | 0, β, g => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [tsum_eq_single (fun i => Fin.elim0 i) (fun f hf => (hf (funext fun i => Fin.elim0 i)).elim)]
  | n + 1, β, g => by
    rw [← (Fin.consEquiv β).tsum_eq, tsum_prod']
    simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, tsum_fin_pi_prod n (fun i => g i.succ), ENNReal.tsum_mul_right]

private theorem tsum_pi_prod {ι : Type*} [Fintype ι] {β : ι → Type*} (g : ∀ i, β i → ℝ≥0∞) :
    ∑' f : (∀ i, β i), ∏ i, g i (f i) = ∏ i, ∑' b, g i b := by
  classical
  let e := Fintype.equivFin ι
  rw [← (Equiv.piCongrLeft' β e).symm.tsum_eq]
  have h1 : ∀ f : (∀ j : Fin (Fintype.card ι), β (e.symm j)),
      ∏ i, g i ((Equiv.piCongrLeft' β e).symm f i) = ∏ j, g (e.symm j) (f j) := by
    intro f
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Equiv.piCongrLeft'_symm_apply_apply]
  simp_rw [h1]
  rw [tsum_fin_pi_prod, ← e.symm.prod_comp]


variable {E L ι : Type*} [Fintype ι]

-- Splitting `E → L` into the fibres of a block map.
private def blockEquiv (blk : E → Option ι) :
    (E → L) ≃ ({e // blk e = none} → L) × (∀ i, {e // blk e = some i} → L) where
  toFun y := (fun e => y e.1, fun _ e => y e.1)
  invFun p e := match h : blk e with
    | none => p.1 ⟨e, h⟩
    | some i => p.2 i ⟨e, h⟩
  left_inv y := by
    funext e
    dsimp only
    split <;> rfl
  right_inv p := by
    obtain ⟨p1, p2⟩ := p
    refine Prod.ext ?_ ?_
    · funext e
      obtain ⟨e, he⟩ := e
      simp only
      split
      · rfl
      · next i h => exact absurd (he.symm.trans h) (by simp)
    · funext i e
      obtain ⟨e, he⟩ := e
      simp only
      split
      · next h => exact absurd (he.symm.trans h) (by simp)
      · next j h =>
        have hij : j = i := Option.some_injective _ (h.symm.trans he)
        subst hij
        rfl

private theorem tsum_blocks (blk : E → Option ι) (Φ : ({e // blk e = none} → L) → ℝ≥0∞)
    (F : ∀ i, ({e // blk e = none} → L) → ({e // blk e = some i} → L) → ℝ≥0∞) :
    ∑' y : E → L, Φ (fun e => y e.1) * ∏ i, F i (fun e => y e.1) (fun e => y e.1) =
      ∑' w, Φ w * ∏ i, ∑' z, F i w z := by
  rw [← (blockEquiv (L := L) blk).symm.tsum_eq, tsum_prod']
  refine tsum_congr fun w => ?_
  have h := tsum_pi_prod (fun i z => F i w z)
  rw [← h, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  have hwz := (blockEquiv (L := L) blk).apply_symm_apply (w, z)
  simp only [blockEquiv, Equiv.coe_fn_mk, Prod.mk.injEq] at hwz
  obtain ⟨h1, h2⟩ := hwz
  simp only [blockEquiv, Equiv.coe_fn_symm_mk] at h1 h2 ⊢
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [congrFun h2 i]


end Generic

-- Sample lists are lists.
private def sampleListEquiv (α : Type*) : SampleList α ≃ List α where
  toFun l := l.toList
  invFun l := ⟨l⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- Weighted Poisson sum over lists: the total mass of Poisson-many samples with entry weights `w`.
private theorem tsum_poisson_list_prod (lam : ℝ≥0) (w : Bool → ℝ≥0) (hw : 0 < w true + w false) :
    ∑' l : List Bool, ENNReal.ofReal (Real.exp (-lam) * lam ^ l.length / (l.length)!) *
        (l.map fun a => (w a : ℝ≥0∞)).prod =
      ENNReal.ofReal (Real.exp (lam * ((w true + w false : ℝ≥0) - 1))) := by
  set c : ℝ≥0 := w true + w false with hc
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  let μ : PMF Bool := PMF.ofFintype (fun a => ((w a / c : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool, ← ENNReal.coe_add, ← add_div, ← hc, div_self hw.ne', ENNReal.coe_one])
  have h1 := (poissonSamples (lam * c) μ).tsum_coe
  have key : ∀ l : List Bool,
      ENNReal.ofReal (Real.exp (-lam) * lam ^ l.length / (l.length)!) *
        (l.map fun a => (w a : ℝ≥0∞)).prod =
      ENNReal.ofReal (Real.exp (lam * (c - 1))) * poissonSamples (lam * c) μ l := by
    intro l
    rw [poissonSamples_apply]
    have hprod : (l.map fun a => (w a : ℝ≥0∞)).prod =
        (c : ℝ≥0∞) ^ l.length * (l.map μ).prod := by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
        have : (w a : ℝ≥0∞) = c * μ a := by
          simp only [μ, PMF.ofFintype_apply]
          rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hw.ne']
        rw [this]
        ring
    rw [hprod, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg c),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    have hexp : Real.exp (lam * (c - 1)) * Real.exp (-(lam * c)) = Real.exp (-lam) := by
      rw [← Real.exp_add]; ring_nf
    rw [mul_pow, ← hexp]
    field_simp
  simp_rw [key, ENNReal.tsum_mul_left, h1, mul_one]

-- Real-weight version.
private theorem tsum_poisson_list_prod' (lam : ℝ≥0) (w : Bool → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw : 0 < w true + w false) :
    ∑' l : List Bool, ENNReal.ofReal (Real.exp (-lam) * lam ^ l.length / (l.length)!) *
        (l.map fun a => ENNReal.ofReal (w a)).prod =
      ENNReal.ofReal (Real.exp (lam * (w true + w false - 1))) := by
  have hsum : (((w true).toNNReal + (w false).toNNReal : ℝ≥0) : ℝ) = w true + w false := by
    push_cast [Real.coe_toNNReal _ (hw0 true), Real.coe_toNNReal _ (hw0 false)]; rfl
  have h := tsum_poisson_list_prod lam (fun a => (w a).toNNReal) (by
    rw [← NNReal.coe_pos, hsum]; exact hw)
  rw [hsum] at h
  exact h

section Kernel

variable (lam : ℝ≥0) (θ : unitInterval)

-- The law of the samples on one edge of parity `b`, as a mass function on sample lists.
private noncomputable def kk (b : Bool) (l : SampleList Bool) : ℝ≥0∞ :=
  poissonSamples lam (noisyBit θ b) l.toList

private theorem tsum_kk (b : Bool) : ∑' l, kk lam θ b l = 1 := by
  rw [← (sampleListEquiv Bool).symm.tsum_eq]
  exact (poissonSamples lam (noisyBit θ b)).tsum_coe

private theorem kk_nil (b : Bool) : kk lam θ b ⟨[]⟩ = ENNReal.ofReal (Real.exp (-lam)) := by
  simp [kk, poissonSamples_apply]

private theorem kk_nil_indep : kk lam θ true ⟨[]⟩ = kk lam θ false ⟨[]⟩ := by
  rw [kk_nil, kk_nil]

-- The sign of one sample relative to the parity `p`: `+1` when it disagrees with `p`.
private def sgn (p a : Bool) : ℤ := if xor a p then 1 else -1

-- The signed count of disagreeing minus agreeing samples of a list.
private def tau (p : Bool) (l : List Bool) : ℤ := (l.map (sgn p)).sum

private theorem tau_not (p : Bool) (l : List Bool) : tau (!p) l = -tau p l := by
  induction l with
  | nil => simp [tau]
  | cons a t ih =>
    simp only [tau, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, neg_add]
    congr 1
    cases a <;> cases p <;> simp [sgn]

-- Product of real weights over a list, as a power-and-zpow formula.
private theorem prod_map_ofReal_mul_zpow (s r : ℝ) (hs : 0 ≤ s) (hr : 0 < r) (p : Bool)
    (l : List Bool) :
    (l.map fun a => ENNReal.ofReal (s * r ^ sgn p a)).prod =
      ENNReal.ofReal (s ^ l.length * r ^ tau p l) := by
  induction l with
  | nil => simp [tau]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, tau, List.sum_cons]
    rw [← ENNReal.ofReal_mul (mul_nonneg hs (zpow_nonneg hr.le _))]
    congr 1
    rw [zpow_add₀ hr.ne', pow_succ]
    ring

-- `√(θ (1 - θ))` and `√(θ / (1 - θ))`.
private noncomputable def sθ : ℝ := √((θ : ℝ) * (1 - θ))
private noncomputable def rθ : ℝ := √((θ : ℝ) / (1 - θ))

variable {θ}

private theorem sθ_mul_rθ (hθ1 : (θ : ℝ) < 1) : sθ θ * rθ θ = θ := by
  have h1 : (0 : ℝ) < 1 - θ := by linarith
  rw [sθ, rθ, ← Real.sqrt_mul (mul_nonneg θ.2.1 h1.le)]
  rw [show (θ : ℝ) * (1 - θ) * (θ / (1 - θ)) = (θ : ℝ) ^ 2 by field_simp]
  exact Real.sqrt_sq θ.2.1

private theorem sθ_div_rθ (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) : sθ θ * (rθ θ)⁻¹ = 1 - θ := by
  have h1 : (0 : ℝ) < 1 - θ := by linarith
  rw [sθ, rθ, ← Real.sqrt_inv, ← Real.sqrt_mul (mul_nonneg θ.2.1 h1.le)]
  rw [show (θ : ℝ) * (1 - θ) * ((θ : ℝ) / (1 - θ))⁻¹ = (1 - θ) ^ 2 by
    field_simp]
  exact Real.sqrt_sq h1.le

private theorem rθ_pos (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) : 0 < rθ θ :=
  Real.sqrt_pos.mpr (div_pos hθ0 (by linarith))

private theorem sθ_nonneg : 0 ≤ sθ θ := Real.sqrt_nonneg _

private theorem noisyBit_eq (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) (p a : Bool) :
    noisyBit θ p a = ENNReal.ofReal (sθ θ * rθ θ ^ sgn p a) := by
  simp only [noisyBit, PMF.ofFintype_apply, flipMass, sgn]
  split
  · rw [zpow_one, sθ_mul_rθ hθ1]
  · rw [zpow_neg_one, sθ_div_rθ hθ0 hθ1]

private theorem kk_eq (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) (p : Bool) (l : SampleList Bool) :
    kk lam θ p l = ENNReal.ofReal (Real.exp (-lam) * lam ^ l.toList.length / (l.toList.length)!) *
      ENNReal.ofReal (sθ θ ^ l.toList.length * rθ θ ^ tau p l.toList) := by
  rw [kk, poissonSamples_apply]
  congr 1
  rw [← prod_map_ofReal_mul_zpow _ _ sθ_nonneg (rθ_pos hθ0 hθ1)]
  congr 1
  exact List.map_congr_left fun a _ => noisyBit_eq hθ0 hθ1 p a

private theorem sθ_pos (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) : 0 < sθ θ :=
  Real.sqrt_pos.mpr (mul_pos hθ0 (by linarith))

-- The Poisson weight of a list together with a power and a zpow of its sign count.
private noncomputable def edgeWeight (s u : ℝ) (p : Bool) (l : SampleList Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam) * lam ^ l.toList.length / (l.toList.length)!) *
    ENNReal.ofReal (s ^ l.toList.length * u ^ tau p l.toList)

private theorem tsum_edgeWeight {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (p : Bool) :
    ∑' l, edgeWeight lam s u p l = ENNReal.ofReal (Real.exp (lam * (s * (u + u⁻¹) - 1))) := by
  rw [← (sampleListEquiv Bool).symm.tsum_eq]
  have h := tsum_poisson_list_prod' lam (fun a => s * u ^ sgn p a)
    (fun a => mul_nonneg hs.le (zpow_nonneg hu.le _)) (by positivity)
  have hw : s * u ^ sgn p true + s * u ^ sgn p false = s * (u + u⁻¹) := by
    cases p <;> simp [sgn] <;> ring
  rw [hw] at h
  rw [← h]
  refine tsum_congr fun l => ?_
  simp only [edgeWeight, sampleListEquiv, Equiv.coe_fn_symm_mk]
  rw [prod_map_ofReal_mul_zpow s u hs.le hu p l]

-- The elementary inequality behind the overlap bound.
private theorem real_overlap_ineq {r u : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hu : 1 ≤ u) (T : ℤ)
    (m : ℕ) :
    r ^ m ≤ min (r ^ T) (r ^ (-T)) + r ^ m * u ^ (-(m : ℤ)) * (u ^ T + u ^ (-T)) := by
  have hu0 : 0 < u := by linarith
  have hpos : 0 ≤ r ^ m * u ^ (-(m : ℤ)) * (u ^ T + u ^ (-T)) := by positivity
  rcases le_or_gt (|T|) m with h | h
  · have hmin : r ^ (m : ℤ) ≤ min (r ^ T) (r ^ (-T)) := by
      refine le_min ?_ ?_
      · exact zpow_le_zpow_right_of_le_one₀ hr0 hr1 (le_trans (le_abs_self T) h)
      · exact zpow_le_zpow_right_of_le_one₀ hr0 hr1 (le_trans (neg_le_abs T) h)
    rw [zpow_natCast] at hmin
    linarith
  · have hge : u ^ (m : ℤ) ≤ u ^ T + u ^ (-T) := by
      rcases le_total 0 T with hT | hT
      · rw [abs_of_nonneg hT] at h
        have : u ^ (m : ℤ) ≤ u ^ T := zpow_le_zpow_right₀ hu h.le
        have : 0 ≤ u ^ (-T) := by positivity
        linarith
      · rw [abs_of_nonpos hT] at h
        have : u ^ (m : ℤ) ≤ u ^ (-T) := zpow_le_zpow_right₀ hu h.le
        have : 0 ≤ u ^ T := by positivity
        linarith
    have hmin : 0 ≤ min (r ^ T) (r ^ (-T)) := le_min (by positivity) (by positivity)
    have : r ^ m ≤ r ^ m * u ^ (-(m : ℤ)) * (u ^ T + u ^ (-T)) := by
      have h1 : r ^ m * u ^ (-(m : ℤ)) * u ^ (m : ℤ) = r ^ m := by
        rw [mul_assoc, ← zpow_add₀ hu0.ne', neg_add_cancel, zpow_zero, mul_one]
      calc r ^ m = r ^ m * u ^ (-(m : ℤ)) * u ^ (m : ℤ) := h1.symm
        _ ≤ _ := by gcongr
    linarith

section Block

variable {D : Type*} [Fintype D]

omit [Fintype D] in
private theorem zpow_finset_sum {v : ℝ} (hv : v ≠ 0) (t : Finset D) (f : D → ℤ) :
    v ^ (∑ e ∈ t, f e) = ∏ e ∈ t, v ^ f e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hv, ih]

-- The sign-free part of a block's weight.
private noncomputable def blockBase (s : ℝ) (z : D → SampleList Bool) : ℝ≥0∞ :=
  ∏ e, ENNReal.ofReal (Real.exp (-lam) * lam ^ (z e).toList.length / ((z e).toList.length)!) *
    ENNReal.ofReal (s ^ (z e).toList.length)

-- The signed count of a block.
private def blockT (p : D → Bool) (z : D → SampleList Bool) : ℤ := ∑ e, tau (p e) (z e).toList

private theorem prod_edgeWeight {s v : ℝ} (hs : 0 ≤ s) (hv : 0 < v) (p : D → Bool)
    (z : D → SampleList Bool) :
    ∏ e, edgeWeight lam s v (p e) (z e) =
      blockBase lam s z * ENNReal.ofReal (v ^ blockT p z) := by
  classical
  simp only [edgeWeight, blockBase, blockT]
  rw [zpow_finset_sum hv.ne', ENNReal.ofReal_prod_of_nonneg
    (fun e _ => zpow_nonneg hv.le _), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [ENNReal.ofReal_mul (pow_nonneg hs _), mul_assoc]

private theorem tsum_blockBase_mul {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (p : D → Bool) :
    ∑' z : D → SampleList Bool, blockBase lam s z * ENNReal.ofReal (v ^ blockT p z) =
      ENNReal.ofReal (Real.exp (lam * (s * (v + v⁻¹) - 1))) ^ Fintype.card D := by
  simp_rw [← prod_edgeWeight lam hs.le hv p]
  rw [tsum_pi_prod (fun e l => edgeWeight lam s v (p e) l)]
  simp_rw [tsum_edgeWeight lam hs hv]
  rw [Finset.prod_const, Finset.card_univ]

variable {lam}

-- The overlap of the two laws of a block of edges whose parities are all flipped.
private noncomputable def blockOverlap (θ : unitInterval) (p : D → Bool) : ℝ≥0∞ :=
  ∑' z : D → SampleList Bool, min (∏ e, kk lam θ (p e) (z e)) (∏ e, kk lam θ (!p e) (z e))

private theorem blockOverlap_lower (hθ0 : 0 < (θ : ℝ)) (hθh : (θ : ℝ) ≤ 1 / 2) (p : D → Bool)
    {u : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    ENNReal.ofReal (rθ θ ^ m) *
        ENNReal.ofReal (Real.exp (lam * (2 * sθ θ - 1))) ^ Fintype.card D ≤
      blockOverlap (lam := lam) θ p + ENNReal.ofReal (rθ θ ^ m * u ^ (-(m : ℤ))) *
        (2 * ENNReal.ofReal (Real.exp (lam * (sθ θ * (u + u⁻¹) - 1))) ^ Fintype.card D) := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hs := sθ_pos hθ0 hθ1
  have hr := rθ_pos hθ0 hθ1
  have hr1 : rθ θ ≤ 1 := by
    rw [rθ, Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  have hu0 : 0 < u := by linarith
  set c : ℝ := rθ θ ^ m * u ^ (-(m : ℤ)) with hc
  have hc0 : 0 ≤ c := by positivity
  -- the two block laws in terms of the base weight
  have hG : ∀ z : D → SampleList Bool, ∏ e, kk lam θ (p e) (z e) =
      blockBase lam (sθ θ) z * ENNReal.ofReal (rθ θ ^ blockT p z) := by
    intro z
    rw [← prod_edgeWeight lam sθ_nonneg hr]
    exact Finset.prod_congr rfl fun e _ => kk_eq lam hθ0 hθ1 (p e) (z e)
  have hG' : ∀ z : D → SampleList Bool, ∏ e, kk lam θ (!p e) (z e) =
      blockBase lam (sθ θ) z * ENNReal.ofReal (rθ θ ^ (-blockT p z)) := by
    intro z
    rw [← inv_zpow', ← prod_edgeWeight lam sθ_nonneg (inv_pos.mpr hr)]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [kk_eq lam hθ0 hθ1, edgeWeight, tau_not, inv_zpow', zpow_neg]
  -- pointwise inequality
  have hpt : ∀ z : D → SampleList Bool,
      ENNReal.ofReal (rθ θ ^ m) * blockBase lam (sθ θ) z ≤
        min (∏ e, kk lam θ (p e) (z e)) (∏ e, kk lam θ (!p e) (z e)) +
          ENNReal.ofReal c * (blockBase lam (sθ θ) z * ENNReal.ofReal (u ^ blockT p z) +
            blockBase lam (sθ θ) z * ENNReal.ofReal (u⁻¹ ^ blockT p z)) := by
    intro z
    rw [hG, hG', ← mul_min, inv_zpow', ← mul_add, mul_comm (ENNReal.ofReal c), mul_assoc,
      ← mul_add, mul_comm (ENNReal.ofReal (rθ θ ^ m))]
    gcongr
    rw [← ENNReal.ofReal_mono.map_min, ← ENNReal.ofReal_add (by positivity) (by positivity),
      mul_comm, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add (le_min (by positivity)
        (by positivity)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (real_overlap_ineq hr hr1 hu (blockT p z) m)
  -- sum
  have hsum := tsum_le_tsum (f := fun z => ENNReal.ofReal (rθ θ ^ m) * blockBase lam (sθ θ) z) hpt
  rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, tsum_add] at hsum
  have h1 : ∑' z : D → SampleList Bool, blockBase lam (sθ θ) z =
      ENNReal.ofReal (Real.exp (lam * (2 * sθ θ - 1))) ^ Fintype.card D := by
    have := tsum_blockBase_mul lam hs one_pos p
    simp only [one_zpow, ENNReal.ofReal_one, mul_one, inv_one] at this
    rw [this]; congr 3; ring
  rw [h1, tsum_blockBase_mul lam hs hu0 p, tsum_blockBase_mul lam hs (inv_pos.mpr hu0) p,
    inv_inv, add_comm u⁻¹ u, ← two_mul] at hsum
  exact hsum

private theorem blockOverlap_ge_uniform (hθ0 : 0 < (θ : ℝ)) (hθh : (θ : ℝ) ≤ 1 / 2) (p : D → Bool)
    {u : ℝ} (hu : 1 ≤ u) (m : ℕ) {Dmax : ℕ} (hd : Fintype.card D ≤ Dmax)
    (hm : 4 * u ^ (-(m : ℤ)) * Real.exp (lam * Dmax * (sθ θ * (u + u⁻¹) - 2 * sθ θ)) ≤ 1) :
    ENNReal.ofReal (2⁻¹ * rθ θ ^ m * Real.exp (lam * Dmax * (2 * sθ θ - 1))) ≤
      blockOverlap (lam := lam) θ p := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hs := sθ_pos hθ0 hθ1
  have hr := rθ_pos hθ0 hθ1
  have hu0 : 0 < u := by linarith
  have hs1 : 2 * sθ θ ≤ 1 := by
    rw [sθ]
    have : √((θ : ℝ) * (1 - θ)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [sq_nonneg ((θ : ℝ) - 1 / 2)]
    linarith
  have huu : 2 ≤ u + u⁻¹ := by
    have h1 : u + u⁻¹ - 2 = (u - 1) ^ 2 / u := by field_simp; ring
    have : 0 ≤ (u - 1) ^ 2 / u := by positivity
    linarith
  have h := blockOverlap_lower (lam := lam) hθ0 hθh p hu m
  set d := Fintype.card D
  have e1 : ENNReal.ofReal (Real.exp (lam * (2 * sθ θ - 1))) ^ d =
      ENNReal.ofReal (Real.exp (lam * d * (2 * sθ θ - 1))) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring
  have e2 : ENNReal.ofReal (Real.exp (lam * (sθ θ * (u + u⁻¹) - 1))) ^ d =
      ENNReal.ofReal (Real.exp (lam * d * (sθ θ * (u + u⁻¹) - 1))) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring
  rw [e1, e2, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), show (2 : ℝ≥0∞) = ENNReal.ofReal 2
    by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)] at h
  set A := rθ θ ^ m * Real.exp (lam * d * (2 * sθ θ - 1))
  set B := rθ θ ^ m * u ^ (-(m : ℤ)) * (2 * Real.exp (lam * d * (sθ θ * (u + u⁻¹) - 1)))
  have hAB : 2⁻¹ * rθ θ ^ m * Real.exp (lam * Dmax * (2 * sθ θ - 1)) ≤ A - B := by
    have hdD : (d : ℝ) ≤ Dmax := by exact_mod_cast hd
    have hl : (0 : ℝ) ≤ lam := lam.2
    have hexp1 : Real.exp (lam * Dmax * (2 * sθ θ - 1)) ≤ Real.exp (lam * d * (2 * sθ θ - 1)) := by
      apply Real.exp_le_exp.mpr
      have : (lam : ℝ) * d ≤ lam * Dmax := mul_le_mul_of_nonneg_left hdD hl
      nlinarith
    have hexp2 : Real.exp (lam * d * (sθ θ * (u + u⁻¹) - 2 * sθ θ)) ≤
        Real.exp (lam * Dmax * (sθ θ * (u + u⁻¹) - 2 * sθ θ)) := by
      apply Real.exp_le_exp.mpr
      have : (lam : ℝ) * d ≤ lam * Dmax := mul_le_mul_of_nonneg_left hdD hl
      have : 0 ≤ sθ θ * (u + u⁻¹) - 2 * sθ θ := by nlinarith
      nlinarith
    have hsplit : Real.exp (lam * d * (sθ θ * (u + u⁻¹) - 1)) =
        Real.exp (lam * d * (2 * sθ θ - 1)) *
          Real.exp (lam * d * (sθ θ * (u + u⁻¹) - 2 * sθ θ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hum : 0 < u ^ (-(m : ℤ)) := zpow_pos hu0 _
    have key : 2 * (u ^ (-(m : ℤ)) *
        (2 * Real.exp (lam * d * (sθ θ * (u + u⁻¹) - 2 * sθ θ)))) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hexp2 (show 0 ≤ 4 * u ^ (-(m : ℤ)) by positivity)
      nlinarith
    have hE := Real.exp_pos (lam * d * (2 * sθ θ - 1))
    have hR : 0 < rθ θ ^ m := pow_pos hr _
    simp only [A, B]
    rw [hsplit]
    have : rθ θ ^ m * Real.exp (lam * d * (2 * sθ θ - 1)) *
        (1 - u ^ (-(m : ℤ)) * (2 * Real.exp (lam * d * (sθ θ * (u + u⁻¹) - 2 * sθ θ)))) ≥
        rθ θ ^ m * Real.exp (lam * d * (2 * sθ θ - 1)) * 2⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hexp1 hR.le]
  calc ENNReal.ofReal (2⁻¹ * rθ θ ^ m * Real.exp (lam * Dmax * (2 * sθ θ - 1)))
      ≤ ENNReal.ofReal (A - B) := ENNReal.ofReal_le_ofReal hAB
    _ ≤ blockOverlap (lam := lam) θ p := by
        rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right]
        exact h

end Block

end Kernel


section Graph

variable {V : Type*} [DecidableEq V]

-- Flip the labels on a set of vertices.
private def flipOn (S0 : Finset V) (X : V → Bool) (h : S0 → Bool) : V → Bool :=
  fun v => if hv : v ∈ S0 then xor (X v) (h ⟨v, hv⟩) else X v

-- The vertex of `S0` an edge leaves from, when exactly one endpoint lies in `S0`.
private def blkSym (S0 : Finset V) : Sym2 V → Option S0 :=
  Sym2.lift ⟨fun a b =>
    if ha : a ∈ S0 ∧ b ∉ S0 then some ⟨a, ha.1⟩ else
    if hb : b ∈ S0 ∧ a ∉ S0 then some ⟨b, hb.1⟩ else none, by
      intro a b
      by_cases ha : a ∈ S0 <;> by_cases hb : b ∈ S0 <;> simp [ha, hb]⟩

private theorem blkSym_mk (S0 : Finset V) (a b : V) : blkSym S0 s(a, b) =
    if ha : a ∈ S0 ∧ b ∉ S0 then some ⟨a, ha.1⟩ else
    if hb : b ∈ S0 ∧ a ∉ S0 then some ⟨b, hb.1⟩ else none := rfl

private theorem blkSym_eq_some {S0 : Finset V} {a b : V} {v : S0} (h : blkSym S0 s(a, b) = some v) :
    (a = v ∧ b ∉ S0) ∨ (b = v ∧ a ∉ S0) := by
  rw [blkSym_mk] at h
  split at h
  · next ha => simp only [Option.some.injEq] at h; subst h; exact Or.inl ⟨rfl, ha.2⟩
  · split at h
    · next hb => simp only [Option.some.injEq] at h; subst h; exact Or.inr ⟨rfl, hb.2⟩
    · simp at h

private theorem edgeParity_flipOn_of_blk {S0 : Finset V} (X : V → Bool) (h : S0 → Bool) {e : Sym2 V}
    {v : S0} (he : blkSym S0 e = some v) :
    edgeParity (flipOn S0 X h) e = xor (edgeParity X e) (h v) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases blkSym_eq_some he with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · simp only [edgeParity, Sym2.lift_mk, flipOn, v.2, hb, dite_true, dite_false]
      cases X v <;> cases X b <;> cases h v <;> rfl
    · simp only [edgeParity, Sym2.lift_mk, flipOn, v.2, ha, dite_true, dite_false]
      cases X v <;> cases X a <;> cases h v <;> rfl

private theorem edgeParity_flipOn_congr {S0 : Finset V} (X : V → Bool) {h h' : S0 → Bool}
    {e : Sym2 V}
    (hh : ∀ v : S0, (v : V) ∈ e → h v = h' v) :
    edgeParity (flipOn S0 X h) e = edgeParity (flipOn S0 X h') e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hf : ∀ c, c ∈ s(a, b) → flipOn S0 X h c = flipOn S0 X h' c := by
      intro c hc
      simp only [flipOn]
      split
      · next hc' => rw [hh ⟨c, hc'⟩ hc]
      · rfl
    simp only [edgeParity, Sym2.lift_mk]
    rw [hf a (Sym2.mem_mk_left a b), hf b (Sym2.mem_mk_right a b)]

section Model

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S0 : Finset V) (lam : ℝ≥0)
  (θ : unitInterval)

-- The block of an edge.
private def blk : G.edgeSet → Option S0 := fun e => blkSym S0 e.1

private theorem prod_split_blk (f : G.edgeSet → ℝ≥0∞) :
    ∏ e, f e = (∏ e : {e // blk G S0 e = none}, f e.1) *
      ∏ v : S0, ∏ e : {e // blk G S0 e = some v}, f e.1 := by
  classical
  calc ∏ e, f e = ∏ x : (Σ o, {e // blk G S0 e = o}), f x.2.1 :=
        (Fintype.prod_equiv (Equiv.sigmaFiberEquiv (blk G S0)) _ _ (fun _ => rfl)).symm
    _ = ∏ o, ∏ e : {e // blk G S0 e = o}, f e.1 := Fintype.prod_sigma _
    _ = _ := Fintype.prod_option (fun o => ∏ e : {e // blk G S0 e = o}, f e.1)

-- The law of all samples under labels `X`, as a mass function.
private noncomputable def lawW (X : V → Bool) (y : G.edgeSet → SampleList Bool) : ℝ≥0∞ :=
  ∏ e, kk lam θ (edgeParity X e.1) (y e)

-- The weight of the samples on the edges of no block.
private noncomputable def Phi (X : V → Bool) (h : S0 → Bool)
    (w : {e // blk G S0 e = none} → SampleList Bool) : ℝ≥0∞ :=
  ∏ e, kk lam θ (edgeParity (flipOn S0 X h) e.1.1) (w e)

-- The weight of the samples on the edges of the block of `v`, with `v`'s label flipped by `b`.
private noncomputable def Gv (X : V → Bool) (v : S0) (b : Bool)
    (z : {e // blk G S0 e = some v} → SampleList Bool) : ℝ≥0∞ :=
  ∏ e, kk lam θ (xor (edgeParity X e.1.1) b) (z e)

private noncomputable def Mv (X : V → Bool) (v : S0)
    (z : {e // blk G S0 e = some v} → SampleList Bool) : ℝ≥0∞ :=
  max (Gv G S0 lam θ X v false z) (Gv G S0 lam θ X v true z)

-- The vertices of `S0` all of whose edges outside every block carry no sample.
open scoped Classical in
private noncomputable def Iset (w : {e // blk G S0 e = none} → SampleList Bool) : Finset S0 :=
  Finset.univ.filter fun v => ∀ e : {e // blk G S0 e = none}, (v : V) ∈ e.1.1 → w e = ⟨[]⟩

private theorem lawW_flipOn (X : V → Bool) (h : S0 → Bool) (y : G.edgeSet → SampleList Bool) :
    lawW G lam θ (flipOn S0 X h) y = Phi G S0 lam θ X h (fun e => y e.1) *
      ∏ v, Gv G S0 lam θ X v (h v) (fun e => y e.1) := by
  rw [lawW, prod_split_blk G S0]
  congr 1
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun e _ => ?_
  rw [edgeParity_flipOn_of_blk X h e.2]

private theorem tsum_Gv (X : V → Bool) (v : S0) (b : Bool) :
    ∑' z, Gv G S0 lam θ X v b z = 1 := by
  unfold Gv
  rw [tsum_pi_prod (fun (e : {e // blk G S0 e = some v}) (l : SampleList Bool) =>
    kk lam θ (xor (edgeParity X e.1.1) b) l)]
  simp [tsum_kk]

private theorem Phi_congr (X : V → Bool) {h h' : S0 → Bool}
    (w : {e // blk G S0 e = none} → SampleList Bool)
    (hh : ∀ v : S0, v ∉ Iset G S0 w → h v = h' v) :
    Phi G S0 lam θ X h w = Phi G S0 lam θ X h' w := by
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases hw : w e = ⟨[]⟩
  · rw [hw, kk_nil, kk_nil]
  · rw [edgeParity_flipOn_congr X fun v hv => hh v ?_]
    intro hvI
    simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and] at hvI
    exact hw (hvI e hv)

-- Shift the flips on `I` by `g`.
private def shift {I : Finset S0} (h : S0 → Bool) (g : I → Bool) : S0 → Bool :=
  fun v => if hv : v ∈ I then xor (h v) (g ⟨v, hv⟩) else h v

omit [Fintype V] in
private theorem shift_shift {I : Finset S0} (h : S0 → Bool) (g : I → Bool) :
    shift S0 (shift S0 h g) g = h := by
  funext v
  simp only [shift]
  split <;> simp

-- Shifting by `g` permutes the flips.
private def shiftEquiv {I : Finset S0} (g : I → Bool) : (S0 → Bool) ≃ (S0 → Bool) where
  toFun h := shift S0 h g
  invFun h := shift S0 h g
  left_inv h := shift_shift S0 h g
  right_inv h := shift_shift S0 h g

omit [Fintype V] in
private theorem flipOn_shift_injective (X : V → Bool) {I : Finset S0} (h : S0 → Bool) :
    Function.Injective fun g : I → Bool => flipOn S0 X (shift S0 h g) := by
  intro g g' hgg
  funext v
  have := congrFun hgg v.1.1
  simp only [flipOn, v.1.2, dite_true, shift, v.2] at this
  cases hX : X v.1.1 <;> cases hh : h v.1 <;> cases hg : g v <;> cases hg' : g' v <;>
    simp_all

omit [Fintype V] in
open scoped Classical in
private theorem card_recovers_le (X : V → Bool) {I : Finset S0} (h : S0 → Bool) (x : V → Bool) :
    (Finset.univ.filter fun g : I → Bool =>
      RecoversUpToFlip (flipOn S0 X (shift S0 h g)) x).card ≤ 2 := by
  calc _ ≤ ({x, flipLabels x} : Finset (V → Bool)).card := by
        refine Finset.card_le_card_of_injOn (fun g => flipOn S0 X (shift S0 h g)) ?_ ?_
        · intro g hg
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          rcases hg with hg | hg
          · exact Or.inl hg.symm
          · right
            rw [hg, flipLabels_flipLabels]
        · exact (flipOn_shift_injective S0 X h).injOn
    _ ≤ 2 := Finset.card_le_two

-- The genie weight: blocks of vertices whose outer edges are empty are maximized over the flip.
open scoped Classical in
private noncomputable def gam (X : V → Bool) (h : S0 → Bool) (y : G.edgeSet → SampleList Bool) :
    ℝ≥0∞ :=
  Phi G S0 lam θ X h (fun e => y e.1) * ∏ v, if v ∈ Iset G S0 (fun e => y e.1) then
    Mv G S0 lam θ X v (fun e => y e.1) else Gv G S0 lam θ X v (h v) (fun e => y e.1)

open scoped Classical in
private noncomputable def Gam (X : V → Bool) (h : S0 → Bool) (y : G.edgeSet → SampleList Bool) :
    ℝ≥0∞ :=
  Phi G S0 lam θ X h (fun e => y e.1) * ∏ v, if v ∈ Iset G S0 (fun e => y e.1) then
    Mv G S0 lam θ X v (fun e => y e.1) * 2⁻¹ else Gv G S0 lam θ X v (h v) (fun e => y e.1)

private theorem lawW_le_gam (X : V → Bool) (h : S0 → Bool) (y : G.edgeSet → SampleList Bool) :
    lawW G lam θ (flipOn S0 X h) y ≤ gam G S0 lam θ X h y := by
  classical
  rw [lawW_flipOn, gam]
  gcongr with v
  split
  · cases h v
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact le_rfl

private theorem Gam_eq (X : V → Bool) (h : S0 → Bool) (y : G.edgeSet → SampleList Bool) :
    Gam G S0 lam θ X h y =
      gam G S0 lam θ X h y * 2⁻¹ ^ (Iset G S0 (fun e => y e.1)).card := by
  classical
  rw [Gam, gam, mul_assoc]
  congr 1
  have hc : (2⁻¹ : ℝ≥0∞) ^ (Iset G S0 (fun e => y e.1)).card =
      ∏ v, if v ∈ Iset G S0 (fun e => y e.1) then (2⁻¹ : ℝ≥0∞) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  split <;> simp

private theorem gam_shift (X : V → Bool) (h : S0 → Bool) (y : G.edgeSet → SampleList Bool)
    {I : Finset S0} (hI : I = Iset G S0 (fun e => y e.1)) (g : I → Bool) :
    gam G S0 lam θ X (shift S0 h g) y = gam G S0 lam θ X h y := by
  have hoff : ∀ v : S0, v ∉ Iset G S0 (fun e => y e.1) → shift S0 h g v = h v := by
    intro v hv
    rw [← hI] at hv
    simp only [shift, hv, dite_false]
  unfold gam
  rw [Phi_congr G S0 lam θ X _ hoff]
  refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  by_cases hv : v ∈ Iset G S0 (fun e => y e.1)
  · simp only [hv, ite_true]
  · simp only [hv, ite_false, hoff v hv]

open scoped Classical in
private theorem genie_pointwise (X x : V → Bool) (y : G.edgeSet → SampleList Bool) :
    ∑ h, lawW G lam θ (flipOn S0 X h) y *
        (if RecoversUpToFlip (flipOn S0 X h) x then (1 : ℝ≥0∞) else 0) ≤
      2 * ∑ h, Gam G S0 lam θ X h y := by
  set I := Iset G S0 (fun e => y e.1) with hI
  set ind : (S0 → Bool) → ℝ≥0∞ :=
    fun h => if RecoversUpToFlip (flipOn S0 X h) x then (1 : ℝ≥0∞) else 0 with hind
  have step1 : ∑ h, lawW G lam θ (flipOn S0 X h) y * ind h ≤
      ∑ h, gam G S0 lam θ X h y * ind h :=
    Finset.sum_le_sum fun h _ => mul_le_mul_left (lawW_le_gam G S0 lam θ X h y) _
  have hcard : (Fintype.card (I → Bool) : ℝ≥0∞) = 2 ^ I.card := by
    simp [Fintype.card_bool]
  have step2 : (Fintype.card (I → Bool) : ℝ≥0∞) * ∑ h, gam G S0 lam θ X h y * ind h ≤
      2 * ∑ h, gam G S0 lam θ X h y := by
    calc (Fintype.card (I → Bool) : ℝ≥0∞) * ∑ h, gam G S0 lam θ X h y * ind h
        = ∑ g : I → Bool, ∑ h, gam G S0 lam θ X h y * ind h := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ g : I → Bool, ∑ h, gam G S0 lam θ X (shift S0 h g) y * ind (shift S0 h g) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          exact (Equiv.sum_comp (shiftEquiv S0 g)
            (fun h => gam G S0 lam θ X h y * ind h)).symm
      _ = ∑ h, gam G S0 lam θ X h y * ∑ g : I → Bool, ind (shift S0 h g) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [gam_shift G S0 lam θ X h y hI]
      _ ≤ ∑ h, gam G S0 lam θ X h y * 2 := by
          gcongr with h
          rw [hind]
          simp only
          rw [Finset.sum_boole]
          exact_mod_cast card_recovers_le S0 X h x
      _ = 2 * ∑ h, gam G S0 lam θ X h y := by rw [Finset.mul_sum]; simp_rw [mul_comm]
  have hc0 : (2 : ℝ≥0∞) ^ I.card ≠ 0 := pow_ne_zero _ two_ne_zero
  have hct : (2 : ℝ≥0∞) ^ I.card ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc _ ≤ ∑ h, gam G S0 lam θ X h y * ind h := step1
    _ = ((2 : ℝ≥0∞) ^ I.card)⁻¹ * ((2 ^ I.card) * ∑ h, gam G S0 lam θ X h y * ind h) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    _ ≤ ((2 : ℝ≥0∞) ^ I.card)⁻¹ * (2 * ∑ h, gam G S0 lam θ X h y) := by
        rw [← hcard]; gcongr
    _ = 2 * ∑ h, Gam G S0 lam θ X h y := by
        simp_rw [Gam_eq, ← hI, ← Finset.sum_mul, ENNReal.inv_pow]
        ring

private theorem tsum_Gam_le (X : V → Bool) (h : S0 → Bool) {c : ℝ≥0∞}
    (hM : ∀ v : S0, (∑' z, Mv G S0 lam θ X v z) * 2⁻¹ ≤ c) :
    ∑' y, Gam G S0 lam θ X h y ≤
      ∑' w, Phi G S0 lam θ X h w * c ^ (Iset G S0 w).card := by
  classical
  unfold Gam
  rw [tsum_blocks (blk G S0) (Phi G S0 lam θ X h) (fun v w z => if v ∈ Iset G S0 w then
    Mv G S0 lam θ X v z * 2⁻¹ else Gv G S0 lam θ X v (h v) z)]
  refine tsum_le_tsum fun w => ?_
  gcongr
  calc ∏ v, ∑' z, (if v ∈ Iset G S0 w then Mv G S0 lam θ X v z * 2⁻¹ else
        Gv G S0 lam θ X v (h v) z)
      ≤ ∏ v, if v ∈ Iset G S0 w then c else 1 := by
        gcongr with v
        split
        · rw [ENNReal.tsum_mul_right]; exact hM v
        · rw [tsum_Gv]
    _ = c ^ (Iset G S0 w).card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private theorem tsum_lawW_mul (X : V → Bool) (h : S0 → Bool)
    (f : ({e // blk G S0 e = none} → SampleList Bool) → ℝ≥0∞) :
    ∑' y, lawW G lam θ (flipOn S0 X h) y * f (fun e => y e.1) =
      ∑' w, Phi G S0 lam θ X h w * f w := by
  simp_rw [lawW_flipOn, mul_right_comm _ _ (f _)]
  rw [tsum_blocks (blk G S0) (fun w => Phi G S0 lam θ X h w * f w)
    (fun v _ z => Gv G S0 lam θ X v (h v) z)]
  simp [tsum_Gv]

private theorem tsum_Mv_add_overlap (X : V → Bool) (v : S0) :
    (∑' z, Mv G S0 lam θ X v z) +
      blockOverlap (lam := lam) θ (fun e : {e // blk G S0 e = some v} => edgeParity X e.1.1) =
        2 := by
  rw [blockOverlap, ← tsum_add]
  have hpt : ∀ z, Mv G S0 lam θ X v z + min (∏ e : {e // blk G S0 e = some v},
      kk lam θ (edgeParity X e.1.1) (z e)) (∏ e : {e // blk G S0 e = some v},
      kk lam θ (!edgeParity X e.1.1) (z e)) =
      Gv G S0 lam θ X v false z + Gv G S0 lam θ X v true z := by
    intro z
    have h0 : Gv G S0 lam θ X v false z = ∏ e : {e // blk G S0 e = some v},
        kk lam θ (edgeParity X e.1.1) (z e) := by simp [Gv]
    have h1 : Gv G S0 lam θ X v true z = ∏ e : {e // blk G S0 e = some v},
        kk lam θ (!edgeParity X e.1.1) (z e) := by simp [Gv]
    rw [Mv, h0, h1, max_add_min]
  simp_rw [hpt]
  rw [tsum_add, tsum_Gv, tsum_Gv, one_add_one_eq_two]

private theorem tsum_Mv_le (X : V → Bool) (v : S0) {ω₀ : ℝ≥0∞}
    (hω : ω₀ ≤ blockOverlap (lam := lam) θ
      (fun e : {e // blk G S0 e = some v} => edgeParity X e.1.1)) :
    (∑' z, Mv G S0 lam θ X v z) * 2⁻¹ ≤ (2 - ω₀) * 2⁻¹ := by
  gcongr
  have h := tsum_Mv_add_overlap G S0 lam θ X v
  calc ∑' z, Mv G S0 lam θ X v z = 2 - blockOverlap (lam := lam) θ
        (fun e : {e // blk G S0 e = some v} => edgeParity X e.1.1) := by
        rw [← h, ENNReal.add_sub_cancel_right]
        intro htop
        rw [htop, add_top] at h
        exact ENNReal.top_ne_ofNat h
    _ ≤ 2 - ω₀ := tsub_le_tsub_left hω _

-- Edges outside every block that touch `S0`, and those of them that carry samples.
open scoped Classical in
private noncomputable def touchSet : Finset {e // blk G S0 e = none} :=
  Finset.univ.filter fun e => ∃ v : S0, (v : V) ∈ e.1.1

open scoped Classical in
private noncomputable def Kcount (w : {e // blk G S0 e = none} → SampleList Bool) : ℕ :=
  ((touchSet G S0).filter fun e => w e ≠ ⟨[]⟩).card

omit [Fintype V] in
private theorem card_mem_sym2_le (e : Sym2 V) :
    (Finset.univ.filter fun v : S0 => (v : V) ∈ e).card ≤ 2 := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    calc _ ≤ ({a, b} : Finset V).card := by
          refine Finset.card_le_card_of_injOn (fun v : S0 => (v : V)) ?_
            (fun x _ y _ hxy => Subtype.ext hxy)
          intro v hv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
            Sym2.mem_iff] at hv
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          exact hv
      _ ≤ 2 := Finset.card_le_two

private theorem card_S0_le (w : {e // blk G S0 e = none} → SampleList Bool) :
    S0.card ≤ (Iset G S0 w).card + 2 * Kcount G S0 w := by
  classical
  set T := (touchSet G S0).filter fun e => w e ≠ ⟨[]⟩ with hT
  have hcover : (Iset G S0 w)ᶜ ⊆
      T.biUnion fun e => Finset.univ.filter fun v : S0 => (v : V) ∈ e.1.1 := by
    intro v hv
    simp only [Finset.mem_compl, Iset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall] at hv
    obtain ⟨e, hve, hwe⟩ := hv
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨e, ?_, hve⟩
    simp only [hT, touchSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨v, hve⟩, hwe⟩
  have h1 : (Iset G S0 w)ᶜ.card ≤ 2 * T.card := by
    calc _ ≤ _ := Finset.card_le_card hcover
      _ ≤ ∑ e ∈ T, (Finset.univ.filter fun v : S0 => (v : V) ∈ e.1.1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ T, 2 := Finset.sum_le_sum fun e _ => card_mem_sym2_le S0 e.1.1
      _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (Iset G S0 w).card + (Iset G S0 w)ᶜ.card = S0.card := by
    rw [Finset.card_add_card_compl, Fintype.card_coe]
  unfold Kcount
  rw [← hT]
  omega

private theorem pow_Iset_le {c : ℝ≥0∞} (hc : c ≤ 1) (hN : 0 < S0.card)
    (w : {e // blk G S0 e = none} → SampleList Bool) :
    c ^ (Iset G S0 w).card ≤ c ^ (S0.card / 2) + 4 * (Kcount G S0 w : ℝ≥0∞) / S0.card := by
  have hS := card_S0_le G S0 w
  rcases le_or_gt (S0.card / 2) (Iset G S0 w).card with h | h
  · exact le_add_right (pow_le_pow_right_of_le_one' hc h)
  · refine le_add_left (le_trans (pow_le_one₀ zero_le hc) ?_)
    have h4 : S0.card ≤ 4 * Kcount G S0 w := by omega
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hN.ne')) (Or.inl (by simp)), one_mul]
    exact_mod_cast h4

private theorem tsum_Phi (X : V → Bool) (h : S0 → Bool) : ∑' w, Phi G S0 lam θ X h w = 1 := by
  unfold Phi
  rw [tsum_pi_prod (fun (e : {e // blk G S0 e = none}) (l : SampleList Bool) =>
    kk lam θ (edgeParity (flipOn S0 X h) e.1.1) l)]
  simp [tsum_kk]

open scoped Classical in
private theorem tsum_kk_ne_nil (b : Bool) :
    ∑' l, kk lam θ b l * (if l ≠ ⟨[]⟩ then 1 else 0) = 1 - ENNReal.ofReal (Real.exp (-lam)) := by
  classical
  have h := tsum_kk lam θ b
  rw [tsum_eq_add_tsum_ite (⟨[]⟩ : SampleList Bool), kk_nil] at h
  have h2 : ∑' l, kk lam θ b l * (if l ≠ ⟨[]⟩ then 1 else 0) =
      ∑' l, if l = ⟨[]⟩ then 0 else kk lam θ b l := by
    refine tsum_congr fun l => ?_
    by_cases hl : l = ⟨[]⟩ <;> simp [hl]
  rw [h2]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by rw [add_comm]; exact h)

open scoped Classical in
private theorem tsum_Phi_ne_nil (X : V → Bool) (h : S0 → Bool) (e₀ : {e // blk G S0 e = none}) :
    ∑' w, Phi G S0 lam θ X h w * (if w e₀ ≠ ⟨[]⟩ then 1 else 0) =
      1 - ENNReal.ofReal (Real.exp (-lam)) := by
  classical
  have hrw : ∀ w : {e // blk G S0 e = none} → SampleList Bool,
      Phi G S0 lam θ X h w * (if w e₀ ≠ ⟨[]⟩ then 1 else 0) =
        ∏ e, kk lam θ (edgeParity (flipOn S0 X h) e.1.1) (w e) *
          (if e = e₀ then (if w e ≠ ⟨[]⟩ then 1 else 0) else 1) := by
    intro w
    rw [Phi, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [hrw]
  rw [tsum_pi_prod (fun (e : {e // blk G S0 e = none}) (l : SampleList Bool) =>
    kk lam θ (edgeParity (flipOn S0 X h) e.1.1) l *
      (if e = e₀ then (if l ≠ ⟨[]⟩ then 1 else 0) else 1))]
  rw [Finset.prod_eq_single e₀]
  · simp only [ite_true]
    exact tsum_kk_ne_nil lam θ _
  · intro e _ he
    simp [he, tsum_kk]
  · simp

private theorem tsum_Phi_pow_le (X : V → Bool) (h : S0 → Bool) {c : ℝ≥0∞} (hc : c ≤ 1)
    (hN : 0 < S0.card) :
    ∑' w, Phi G S0 lam θ X h w * c ^ (Iset G S0 w).card ≤
      c ^ (S0.card / 2) + 4 * ((touchSet G S0).card * (1 - ENNReal.ofReal (Real.exp (-lam)))) /
        S0.card := by
  classical
  calc ∑' w, Phi G S0 lam θ X h w * c ^ (Iset G S0 w).card
      ≤ ∑' w, Phi G S0 lam θ X h w * (c ^ (S0.card / 2) +
          4 * (Kcount G S0 w : ℝ≥0∞) / S0.card) :=
        tsum_le_tsum fun w => by gcongr; exact pow_Iset_le G S0 hc hN w
    _ = c ^ (S0.card / 2) + 4 * (∑' w, Phi G S0 lam θ X h w * (Kcount G S0 w : ℝ≥0∞)) /
          S0.card := by
        have hpt : ∀ w, Phi G S0 lam θ X h w * (c ^ (S0.card / 2) +
            4 * (Kcount G S0 w : ℝ≥0∞) / S0.card) = c ^ (S0.card / 2) * Phi G S0 lam θ X h w +
              4 / S0.card * (Phi G S0 lam θ X h w * (Kcount G S0 w : ℝ≥0∞)) := by
          intro w
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
        simp_rw [hpt]
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_Phi, mul_one,
          div_eq_mul_inv, div_eq_mul_inv]
        ring
    _ = _ := by
        congr 3
        have hK : ∀ w, (Kcount G S0 w : ℝ≥0∞) =
            ∑ e ∈ touchSet G S0, (if w e ≠ ⟨[]⟩ then 1 else 0) := by
          intro w
          rw [Kcount, Finset.card_filter]
          push_cast
          rfl
        simp_rw [hK, Finset.mul_sum]
        rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        simp_rw [tsum_Phi_ne_nil, Finset.sum_const, nsmul_eq_mul]

-- Probability that `ψ` recovers labels `X` up to a global flip.
open scoped Classical in
private noncomputable def succ (ψ : (G.edgeSet → SampleList Bool) → V → Bool) (X : V → Bool) :
    ℝ≥0∞ :=
  ∑' y, lawW G lam θ X y * (if RecoversUpToFlip X (ψ y) then 1 else 0)

omit [Fintype V] in
private theorem flipOn_flipOn (X : V → Bool) (h : S0 → Bool) : flipOn S0 (flipOn S0 X h) h = X := by
  funext v
  simp only [flipOn]
  split <;> simp

private def flipOnEquiv (h : S0 → Bool) : (V → Bool) ≃ (V → Bool) where
  toFun X := flipOn S0 X h
  invFun X := flipOn S0 X h
  left_inv X := flipOn_flipOn S0 X h
  right_inv X := flipOn_flipOn S0 X h

private theorem sum_succ_le (ψ : (G.edgeSet → SampleList Bool) → V → Bool) {ω₀ : ℝ≥0∞}
    (hω : ∀ (X : V → Bool) (v : S0), ω₀ ≤ blockOverlap (lam := lam) θ
      (fun e : {e // blk G S0 e = some v} => edgeParity X e.1.1))
    (hN : 0 < S0.card) :
    ∑ X, succ G lam θ ψ X ≤ 2 ^ Fintype.card V * (2 * (((2 - ω₀) * 2⁻¹) ^ (S0.card / 2) +
      4 * ((touchSet G S0).card * (1 - ENNReal.ofReal (Real.exp (-lam)))) / S0.card)) := by
  classical
  set B := ((2 - ω₀) * 2⁻¹) ^ (S0.card / 2) +
      4 * ((touchSet G S0).card * (1 - ENNReal.ofReal (Real.exp (-lam)))) / S0.card with hB
  have hc1 : (2 - ω₀) * 2⁻¹ ≤ 1 := by
    calc (2 - ω₀) * 2⁻¹ ≤ 2 * 2⁻¹ := by gcongr; exact tsub_le_self
      _ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  -- the coset bound for each `X`
  have hcoset : ∀ X : V → Bool, ∑ h : S0 → Bool, succ G lam θ ψ (flipOn S0 X h) ≤
      Fintype.card (S0 → Bool) * (2 * B) := by
    intro X
    calc ∑ h : S0 → Bool, succ G lam θ ψ (flipOn S0 X h)
        = ∑' y, ∑ h : S0 → Bool, lawW G lam θ (flipOn S0 X h) y *
            (if RecoversUpToFlip (flipOn S0 X h) (ψ y) then 1 else 0) := by
          unfold succ
          rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      _ ≤ ∑' y, 2 * ∑ h : S0 → Bool, Gam G S0 lam θ X h y :=
          tsum_le_tsum fun y => genie_pointwise G S0 lam θ X (ψ y) y
      _ = 2 * ∑ h : S0 → Bool, ∑' y, Gam G S0 lam θ X h y := by
          rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      _ ≤ 2 * ∑ _h : S0 → Bool, B := by
          gcongr with h
          calc ∑' y, Gam G S0 lam θ X h y
              ≤ ∑' w, Phi G S0 lam θ X h w * ((2 - ω₀) * 2⁻¹) ^ (Iset G S0 w).card :=
                tsum_Gam_le G S0 lam θ X h fun v => tsum_Mv_le G S0 lam θ X v (hω X v)
            _ ≤ B := tsum_Phi_pow_le G S0 lam θ X h hc1 hN
      _ = Fintype.card (S0 → Bool) * (2 * B) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hH0 : (Fintype.card (S0 → Bool) : ℝ≥0∞) ≠ 0 := by
    simp [Fintype.card_bool]
  have hHt : (Fintype.card (S0 → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have key : (Fintype.card (S0 → Bool) : ℝ≥0∞) * ∑ X, succ G lam θ ψ X ≤
      (Fintype.card (S0 → Bool) : ℝ≥0∞) * (2 ^ Fintype.card V * (2 * B)) := by
    calc (Fintype.card (S0 → Bool) : ℝ≥0∞) * ∑ X, succ G lam θ ψ X
        = ∑ _h : S0 → Bool, ∑ X, succ G lam θ ψ X := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ h : S0 → Bool, ∑ X, succ G lam θ ψ (flipOn S0 X h) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          exact (Equiv.sum_comp (flipOnEquiv S0 h) (succ G lam θ ψ)).symm
      _ = ∑ X, ∑ h : S0 → Bool, succ G lam θ ψ (flipOn S0 X h) := Finset.sum_comm
      _ ≤ ∑ _X : V → Bool, Fintype.card (S0 → Bool) * (2 * B) :=
          Finset.sum_le_sum fun X _ => hcoset X
      _ = (Fintype.card (S0 → Bool) : ℝ≥0∞) * (2 ^ Fintype.card V * (2 * B)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]
          push_cast
          ring
  calc ∑ X, succ G lam θ ψ X = (Fintype.card (S0 → Bool) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (S0 → Bool) : ℝ≥0∞) * ∑ X, succ G lam θ ψ X) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hH0 hHt, one_mul]
    _ ≤ (Fintype.card (S0 → Bool) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (S0 → Bool) : ℝ≥0∞) * (2 ^ Fintype.card V * (2 * B))) := by gcongr
    _ = 2 ^ Fintype.card V * (2 * B) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hH0 hHt, one_mul]

private instance countable_sampleList (α : Type*) [Countable α] : Countable (SampleList α) :=
  (sampleListEquiv α).injective.countable

omit [DecidableEq V] in
private theorem pairwiseLaw_singleton_eq (X : V → Bool) (y : G.edgeSet → SampleList Bool) :
    pairwiseLaw G lam θ X {y} = lawW G lam θ X y := by
  rw [pairwiseLaw_singleton]
  rfl

omit [DecidableEq V] in
open scoped Classical in
private theorem pairwiseLaw_recovers (ψ : (G.edgeSet → SampleList Bool) → V → Bool) (X : V → Bool) :
    pairwiseLaw G lam θ X {y | RecoversUpToFlip X (ψ y)} = succ G lam θ ψ X := by
  rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet, succ]
  refine tsum_congr fun y => ?_
  by_cases hy : RecoversUpToFlip X (ψ y)
  · rw [Set.indicator_of_mem (show y ∈ {y | RecoversUpToFlip X (ψ y)} from hy),
      pairwiseLaw_singleton_eq]
    simp [hy]
  · rw [Set.indicator_of_notMem (show y ∉ {y | RecoversUpToFlip X (ψ y)} from hy)]
    simp [hy]

omit [DecidableEq V] in
private theorem succ_le_one (ψ : (G.edgeSet → SampleList Bool) → V → Bool) (X : V → Bool) :
    succ G lam θ ψ X ≤ 1 := by
  rw [← pairwiseLaw_recovers]
  exact prob_le_one

omit [DecidableEq V] in
open scoped Classical in
private theorem errorProb_eq (ψ : (G.edgeSet → SampleList Bool) → V → Bool) (X : V → Bool) :
    errorProb (pairwiseLaw G lam θ) ψ X = 1 - (succ G lam θ ψ X).toReal := by
  rw [errorProb, ← pairwiseLaw_recovers]
  have : {ω | ¬RecoversUpToFlip X (ψ ω)} = {y | RecoversUpToFlip X (ψ y)}ᶜ := rfl
  rw [this, measureReal_compl (Set.to_countable _).measurableSet, probReal_univ]
  rfl

private theorem one_sub_le_worstCaseError (ψ : (G.edgeSet → SampleList Bool) → V → Bool) :
    1 - (∑ X, succ G lam θ ψ X).toReal / 2 ^ Fintype.card V ≤
      worstCaseError (pairwiseLaw G lam θ) ψ := by
  have hn : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  have hle : ∀ X, errorProb (pairwiseLaw G lam θ) ψ X ≤ worstCaseError (pairwiseLaw G lam θ) ψ :=
    fun X => errorProb_le_worstCaseError ψ X
  have hsum : ∑ X : V → Bool, errorProb (pairwiseLaw G lam θ) ψ X ≤
      2 ^ Fintype.card V * worstCaseError (pairwiseLaw G lam θ) ψ := by
    calc _ ≤ ∑ _X : V → Bool, worstCaseError (pairwiseLaw G lam θ) ψ :=
          Finset.sum_le_sum fun X _ => hle X
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            nsmul_eq_mul]
          push_cast; ring
  simp_rw [errorProb_eq] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul, mul_one] at hsum
  rw [ENNReal.toReal_sum fun X _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (succ_le_one G lam θ ψ X)]
  push_cast at hsum
  have h2 : (∑ a, (succ G lam θ ψ a).toReal) / 2 ^ Fintype.card V * 2 ^ Fintype.card V =
      ∑ a, (succ G lam θ ψ a).toReal := div_mul_cancel₀ _ hn.ne'
  nlinarith

private theorem worstCaseError_ge_of_overlap (ψ : (G.edgeSet → SampleList Bool) → V → Bool)
    (hN : 0 < S0.card) {ω₀ : ℝ} (hω0 : 0 ≤ ω₀) (hω1 : ω₀ ≤ 2)
    (hω : ∀ (X : V → Bool) (v : S0), ENNReal.ofReal ω₀ ≤ blockOverlap (lam := lam) θ
      (fun e : {e // blk G S0 e = some v} => edgeParity X e.1.1)) :
    1 - 2 * ((1 - ω₀ / 2) ^ (S0.card / 2) + 4 * ((touchSet G S0).card * lam) / S0.card) ≤
      worstCaseError (pairwiseLaw G lam θ) ψ := by
  have h := sum_succ_le G S0 lam θ ψ hω hN
  have hc : (2 - ENNReal.ofReal ω₀) * 2⁻¹ = ENNReal.ofReal (1 - ω₀ / 2) := by
    have e1 : (2 : ℝ≥0∞) - ENNReal.ofReal ω₀ = ENNReal.ofReal (2 - ω₀) := by
      rw [ENNReal.ofReal_sub _ hω0]; simp
    have e2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
    rw [e1, e2, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hl : 1 - ENNReal.ofReal (Real.exp (-lam)) ≤ ENNReal.ofReal lam := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have := Real.add_one_le_exp (-(lam : ℝ))
    linarith
  set b : ℝ := (1 - ω₀ / 2) ^ (S0.card / 2) + 4 * ((touchSet G S0).card * lam) / S0.card
    with hb
  have hb0 : 0 ≤ b := by
    have : 0 ≤ 1 - ω₀ / 2 := by linarith
    positivity
  have hB : ((2 - ENNReal.ofReal ω₀) * 2⁻¹) ^ (S0.card / 2) +
      4 * ((touchSet G S0).card * (1 - ENNReal.ofReal (Real.exp (-lam)))) / S0.card ≤
      ENNReal.ofReal b := by
    have hq : 0 ≤ 1 - ω₀ / 2 := by linarith
    have hq' : 0 ≤ (1 - ω₀ / 2) ^ (S0.card / 2) := pow_nonneg hq _
    have hr' : 0 ≤ 4 * ((touchSet G S0).card * (lam : ℝ)) / S0.card := by positivity
    rw [hc, hb, ENNReal.ofReal_add hq' hr', ENNReal.ofReal_pow hq]
    gcongr
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    · simp
    · simp
    · simp
  have hsum : (∑ X, succ G lam θ ψ X).toReal ≤ 2 ^ Fintype.card V * (2 * b) := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    calc _ ≤ _ := h
      _ ≤ 2 ^ Fintype.card V * (2 * ENNReal.ofReal b) := by gcongr
      _ = ENNReal.ofReal (2 ^ Fintype.card V * (2 * b)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
          simp
  have hw := one_sub_le_worstCaseError G lam θ ψ
  have hn : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  have : (∑ X, succ G lam θ ψ X).toReal / 2 ^ Fintype.card V ≤ 2 * b := by
    rw [div_le_iff₀ hn]; linarith
  linarith

end Model

section Degrees

variable (G : SimpleGraph V) (S0 : Finset V)

private theorem mem_of_blk {e : G.edgeSet} {v : S0} (h : blk G S0 e = some v) : (v : V) ∈ e.1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    rcases blkSym_eq_some h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _

private theorem card_fiber_le_degree [Fintype V] [DecidableRel G.Adj] (v : S0) :
    Fintype.card {e // blk G S0 e = some v} ≤ G.degree v := by
  classical
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun e => e.1.1) ?_ ?_
  · intro e _
    simp only [Finset.mem_coe, SimpleGraph.mem_incidenceFinset]
    exact ⟨e.1.2, mem_of_blk G S0 e.2⟩
  · intro e _ e' _ h
    exact Subtype.ext (Subtype.ext h)

end Degrees

end Graph


section Line

private theorem lineGraph_degree_le_two_mul {n r : ℕ} (v : Fin n) :
    (lineGraph n r).degree v ≤ 2 * r := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc ((lineGraph n r).neighborFinset v).card
      ≤ ((Finset.Icc ((v : ℕ) - r) ((v : ℕ) + r)).erase (v : ℕ)).card := by
        refine Finset.card_le_card_of_injOn (fun u => (u : ℕ)) ?_ (fun x _ y _ h => Fin.ext h)
        intro u hu
        have hu' : (lineGraph n r).Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
        obtain ⟨h1, h2, h3⟩ := hu'
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc]
        refine ⟨fun h => h1 (Fin.ext h.symm), by omega, by omega⟩
    _ ≤ 2 * r := by
        rw [Finset.card_erase_of_mem (by simp), Nat.card_Icc]
        omega

private theorem lineGraph_degree_le_add {n r : ℕ} (v : Fin n) :
    (lineGraph n r).degree v ≤ v + r := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc ((lineGraph n r).neighborFinset v).card
      ≤ ((Finset.range ((v : ℕ) + r + 1)).erase (v : ℕ)).card := by
        refine Finset.card_le_card_of_injOn (fun u => (u : ℕ)) ?_ (fun x _ y _ h => Fin.ext h)
        intro u hu
        have hu' : (lineGraph n r).Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
        obtain ⟨h1, h2, h3⟩ := hu'
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
        refine ⟨fun h => h1 (Fin.ext h.symm), by omega⟩
    _ = v + r := by
        rw [Finset.card_erase_of_mem (by simp), Finset.card_range]
        omega

-- The multiples of `k` below `k * J`.
private def S0line (n k J : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => k ∣ (v : ℕ) ∧ (v : ℕ) < k * J

private theorem le_card_S0line {n k J : ℕ} (hk : 0 < k) (hJ : k * J ≤ n) :
    J ≤ (S0line n k J).card := by
  classical
  have hlt : ∀ j ∈ Finset.range J, k * j < n := fun j hj =>
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hk) hJ
  calc J = (Finset.range J).attach.card := by rw [Finset.card_attach, Finset.card_range]
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn (fun j => (⟨k * j.1, hlt j.1 j.2⟩ : Fin n)) ?_ ?_
      · intro j _
        simp only [S0line, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨Dvd.intro _ rfl, Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp j.2) hk⟩
      · intro j _ j' _ h
        have := congrArg Fin.val h
        simp only at this
        exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hk this)

private theorem blkSym_none_mem {V : Type*} [DecidableEq V] {S0 : Finset V} {a b : V}
    (h : blkSym S0 s(a, b) = none) (ha : a ∈ S0) : b ∈ S0 := by
  by_contra hb
  rw [blkSym_mk] at h
  simp [ha, hb] at h

private theorem card_mult_window_le {n k r : ℕ} (hk : 0 < k) (S : Finset (Fin n))
    (hS : ∀ v ∈ S, k ∣ (v : ℕ)) (a : Fin n) (ha : k ∣ (a : ℕ)) :
    (S.filter fun b => a < b ∧ (b : ℕ) ≤ a + r).card ≤ r / k := by
  classical
  calc _ ≤ (Finset.Icc 1 (r / k)).card := by
        refine Finset.card_le_card_of_injOn (fun b => ((b : ℕ) - a) / k) ?_ ?_
        · intro b hb
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
          obtain ⟨hbS, hab, hbr⟩ := hb
          have hab' : (a : ℕ) < b := hab
          obtain ⟨i, hi⟩ := hS b hbS
          obtain ⟨j, hj⟩ := ha
          simp only [Finset.coe_Icc, Set.mem_Icc]
          have hji : j < i := Nat.lt_of_mul_lt_mul_left (show k * j < k * i by omega)
          rw [hi, hj, ← Nat.mul_sub, Nat.mul_div_cancel_left _ hk]
          refine ⟨by omega, ?_⟩
          rw [Nat.le_div_iff_mul_le hk, mul_comm, Nat.mul_sub]
          omega
        · intro b hb b' hb' h
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb hb'
          obtain ⟨i, hi⟩ := hS b hb.1
          obtain ⟨i', hi'⟩ := hS b' hb'.1
          obtain ⟨j, hj⟩ := ha
          have h1 : (a : ℕ) < b := hb.2.1
          have h2 : (a : ℕ) < b' := hb'.2.1
          simp only at h
          rw [hi, hi', hj, ← Nat.mul_sub, ← Nat.mul_sub, Nat.mul_div_cancel_left _ hk,
            Nat.mul_div_cancel_left _ hk] at h
          apply Fin.ext
          rw [hi, hi']
          have : j ≤ i := Nat.le_of_mul_le_mul_left (show k * j ≤ k * i by omega) hk
          have : j ≤ i' := Nat.le_of_mul_le_mul_left (show k * j ≤ k * i' by omega) hk
          congr 1
          omega
    _ = r / k := by simp

-- The ordered pair of endpoints of an edge of `Fin n`.
private def ends {n : ℕ} : Sym2 (Fin n) → Fin n × Fin n :=
  Sym2.lift ⟨fun a b => (min a b, max a b), fun a b => by simp [min_comm, max_comm]⟩

private theorem mk_ends {n : ℕ} (z : Sym2 (Fin n)) : s((ends z).1, (ends z).2) = z := by
  induction z using Sym2.ind with
  | _ a b =>
    simp only [ends, Sym2.lift_mk]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

private theorem card_touchSet_line_le {n r k J : ℕ} (hk : 0 < k) :
    (touchSet (lineGraph n r) (S0line n k J)).card ≤ (S0line n k J).card * (r / k) := by
  classical
  set S := S0line n k J with hSdef
  have hS : ∀ v ∈ S, k ∣ (v : ℕ) := fun v hv => by
    simp only [hSdef, S0line, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv.1
  set T := S.biUnion fun a => (S.filter fun b => a < b ∧ (b : ℕ) ≤ a + r).map
    ⟨fun b => (a, b), fun b b' h => (Prod.ext_iff.mp h).2⟩ with hT
  calc (touchSet (lineGraph n r) S).card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun e => ends e.1.1) ?_ ?_
        · intro e he
          simp only [touchSet, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at he
          obtain ⟨v, hv⟩ := he
          obtain ⟨⟨z, hz⟩, hblk⟩ := e
          induction z using Sym2.ind with
          | _ a b =>
            have hadj : (lineGraph n r).Adj a b := (SimpleGraph.mem_edgeSet _).mp hz
            obtain ⟨hab, h1, h2⟩ := hadj
            have hblk' : blkSym S s(a, b) = none := hblk
            have haS : a ∈ S ∧ b ∈ S := by
              rcases Sym2.mem_iff.mp hv with h | h
              · have ha : a ∈ S := h ▸ v.2
                exact ⟨ha, blkSym_none_mem hblk' ha⟩
              · have hb : b ∈ S := h ▸ v.2
                rw [Sym2.eq_swap] at hblk'
                exact ⟨blkSym_none_mem hblk' hb, hb⟩
            rw [Finset.mem_coe]
            simp only [ends, Sym2.lift_mk]
            rw [hT, Finset.mem_biUnion]
            refine ⟨min a b, ?_, ?_⟩
            · rcases le_total a b with h | h
              · rw [min_eq_left h]; exact haS.1
              · rw [min_eq_right h]; exact haS.2
            · rw [Finset.mem_map]
              refine ⟨max a b, ?_, rfl⟩
              rw [Finset.mem_filter]
              refine ⟨?_, ?_, ?_⟩
              · rcases le_total a b with h | h
                · rw [max_eq_right h]; exact haS.2
                · rw [max_eq_left h]; exact haS.1
              · rcases le_total a b with h | h
                · rw [min_eq_left h, max_eq_right h]
                  exact lt_of_le_of_ne h (fun h' => hab h')
                · rw [min_eq_right h, max_eq_left h]
                  exact lt_of_le_of_ne h (fun h' => hab h'.symm)
              · rcases le_total a b with h | h
                · rw [min_eq_left h, max_eq_right h]; exact h2
                · rw [min_eq_right h, max_eq_left h]; exact h1
        · intro e _ e' _ h
          have := congrArg (fun p => s(p.1, p.2)) h
          simp only [mk_ends] at this
          exact Subtype.ext (Subtype.ext this)
    _ ≤ ∑ a ∈ S, ((S.filter fun b => a < b ∧ (b : ℕ) ≤ a + r).map
          ⟨fun b => (a, b), fun b b' h => (Prod.ext_iff.mp h).2⟩).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ S, r / k := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [Finset.card_map]
        exact card_mult_window_le hk S hS a (hS a ha)
    _ = S.card * (r / k) := by rw [Finset.sum_const, smul_eq_mul]

private theorem line_converse_finite {n r k J : ℕ} (hk : 0 < k) (hJ : 0 < J) (hkJ : k * J ≤ n)
    {Dmax : ℕ} (hD : ∀ v ∈ S0line n k J, (lineGraph n r).degree v ≤ Dmax)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθh : (θ : ℝ) ≤ 1 / 2) (lam : ℝ≥0)
    {u : ℝ} (hu : 1 ≤ u) (m : ℕ)
    (hm : 4 * u ^ (-(m : ℤ)) * Real.exp (lam * Dmax * (sθ θ * (u + u⁻¹) - 2 * sθ θ)) ≤ 1)
    (ψ : ((lineGraph n r).edgeSet → SampleList Bool) → Fin n → Bool) :
    1 - 2 * ((1 - 2⁻¹ * rθ θ ^ m * Real.exp (lam * Dmax * (2 * sθ θ - 1)) / 2) ^
        ((S0line n k J).card / 2) + 4 * ((r / k : ℕ) * lam)) ≤
      worstCaseError (pairwiseLaw (lineGraph n r) lam θ) ψ := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hr := rθ_pos hθ0 hθ1
  have hr1 : rθ θ ≤ 1 := by
    rw [rθ, Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  have hs1 : 2 * sθ θ ≤ 1 := by
    rw [sθ]
    have : √((θ : ℝ) * (1 - θ)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [sq_nonneg ((θ : ℝ) - 1 / 2)]
    linarith
  set N := (S0line n k J).card with hNdef
  have hN : 0 < N := lt_of_lt_of_le hJ (le_card_S0line hk hkJ)
  set ω₀ := 2⁻¹ * rθ θ ^ m * Real.exp (lam * Dmax * (2 * sθ θ - 1)) with hω₀
  have hω0 : 0 ≤ ω₀ := by positivity
  have hω2 : ω₀ ≤ 2 := by
    have h1 : rθ θ ^ m ≤ 1 := pow_le_one₀ hr.le hr1
    have h2 : Real.exp (lam * Dmax * (2 * sθ θ - 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ lam * Dmax := by positivity
      nlinarith
    have : rθ θ ^ m * Real.exp (lam * Dmax * (2 * sθ θ - 1)) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    rw [hω₀]; nlinarith
  have hω : ∀ (X : Fin n → Bool) (v : S0line n k J), ENNReal.ofReal ω₀ ≤
      blockOverlap (lam := lam) θ (fun e : {e // blk (lineGraph n r) (S0line n k J) e = some v} =>
        edgeParity X e.1.1) := by
    intro X v
    refine blockOverlap_ge_uniform hθ0 hθh _ hu m ?_ hm
    exact le_trans (card_fiber_le_degree _ _ v) (hD v v.2)
  have hmain := worstCaseError_ge_of_overlap (lineGraph n r) (S0line n k J) lam θ ψ hN hω0 hω2 hω
  have htouch : 4 * (((touchSet (lineGraph n r) (S0line n k J)).card : ℝ) * lam) / N ≤
      4 * ((r / k : ℕ) * lam) := by
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    have h1 : ((touchSet (lineGraph n r) (S0line n k J)).card : ℝ) ≤ N * (r / k : ℕ) := by
      exact_mod_cast card_touchSet_line_le hk
    have hl : (0 : ℝ) ≤ lam := lam.2
    nlinarith
  linarith

private theorem lineGraph_degree_ge {n r : ℕ} (v : Fin n) (hv1 : r ≤ v) (hv2 : (v : ℕ) + r < n) :
    2 * r ≤ (lineGraph n r).degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc 2 * r = ((Finset.Icc ((v : ℕ) - r) ((v : ℕ) + r)).erase (v : ℕ)).card := by
        rw [Finset.card_erase_of_mem (by simp only [Finset.mem_Icc]; omega), Nat.card_Icc]; omega
    _ ≤ (((lineGraph n r).neighborFinset v).image (fun u : Fin n => (u : ℕ))).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_erase, Finset.mem_Icc] at hj
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
        refine ⟨⟨j, by omega⟩, ⟨fun h => hj.1 (by rw [h]), by simp; omega, by simp; omega⟩, rfl⟩
    _ ≤ _ := Finset.card_image_le

private theorem lineGraph_card_edges_ge (n r : ℕ) :
    r * (n - 2 * r) ≤ (lineGraph n r).edgeFinset.card := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (lineGraph n r)
  have hcount : n - 2 * r ≤
      (Finset.univ.filter fun v : Fin n => r ≤ (v : ℕ) ∧ (v : ℕ) + r < n).card := by
    calc n - 2 * r = (Finset.Ico r (n - r)).card := by rw [Nat.card_Ico]; omega
      _ ≤ ((Finset.univ.filter fun v : Fin n => r ≤ (v : ℕ) ∧ (v : ℕ) + r < n).image
            (fun u : Fin n => (u : ℕ))).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_Ico] at hj
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨j, by omega⟩, ⟨hj.1, by simp; omega⟩, rfl⟩
      _ ≤ _ := Finset.card_image_le
  have hlow : 2 * r * (n - 2 * r) ≤ ∑ v : Fin n, (lineGraph n r).degree v := by
    calc 2 * r * (n - 2 * r)
        ≤ 2 * r * (Finset.univ.filter fun v : Fin n => r ≤ (v : ℕ) ∧ (v : ℕ) + r < n).card :=
          Nat.mul_le_mul_left _ hcount
      _ = ∑ _v ∈ (Finset.univ.filter fun v : Fin n => r ≤ (v : ℕ) ∧ (v : ℕ) + r < n), 2 * r := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ (Finset.univ.filter fun v : Fin n => r ≤ (v : ℕ) ∧ (v : ℕ) + r < n),
            (lineGraph n r).degree v := by
          refine Finset.sum_le_sum fun v hv => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact lineGraph_degree_ge v hv.1 hv.2
      _ ≤ ∑ v : Fin n, (lineGraph n r).degree v :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2 : 2 * r * (n - 2 * r) = 2 * (r * (n - 2 * r)) := by ring
  omega

section Asymptotics

variable {θ : unitInterval}

-- The choice of `m` for the overlap bound.
private noncomputable def mChoice (θ : unitInterval) (u x : ℝ) : ℕ :=
  ⌈(Real.log 4 + x * (sθ θ * (u + u⁻¹ - 2))) / Real.log u⌉₊

private theorem mChoice_spec (hθ0 : 0 < (θ : ℝ)) (hθh : (θ : ℝ) < 1 / 2) {u : ℝ} (hu : 1 < u)
    {x : ℝ}
    (hx : 0 ≤ x) :
    4 * u ^ (-(mChoice θ u x : ℤ)) * Real.exp (x * (sθ θ * (u + u⁻¹) - 2 * sθ θ)) ≤ 1 ∧
      rθ θ / 2 * Real.exp (Real.log (rθ θ) / Real.log u * Real.log 4) *
        Real.exp (-x * ((1 - 2 * sθ θ) - sθ θ * (u + u⁻¹ - 2) * (Real.log (rθ θ) / Real.log u))) ≤
      2⁻¹ * rθ θ ^ mChoice θ u x * Real.exp (x * (2 * sθ θ - 1)) := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hr := rθ_pos hθ0 hθ1
  have hs := sθ_pos hθ0 hθ1
  have hu0 : 0 < u := by linarith
  have hlu : 0 < Real.log u := Real.log_pos hu
  have hr1 : rθ θ ≤ 1 := by
    rw [rθ, Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  have hlr : Real.log (rθ θ) ≤ 0 := Real.log_nonpos hr.le hr1
  have huu : 0 ≤ u + u⁻¹ - 2 := by
    have h1 : u + u⁻¹ - 2 = (u - 1) ^ 2 / u := by field_simp; ring
    rw [h1]; positivity
  set y := (Real.log 4 + x * (sθ θ * (u + u⁻¹ - 2))) / Real.log u with hy
  have hy0 : 0 ≤ y := by
    apply div_nonneg _ hlu.le
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hm1 : y ≤ mChoice θ u x := Nat.le_ceil y
  have hm2 : (mChoice θ u x : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  constructor
  · -- `u ^ m ≥ 4 e^{...}`
    have hlog : Real.log 4 + x * (sθ θ * (u + u⁻¹ - 2)) ≤ mChoice θ u x * Real.log u := by
      have := mul_le_mul_of_nonneg_right hm1 hlu.le
      rwa [hy, div_mul_cancel₀ _ hlu.ne'] at this
    have hup : u ^ (-(mChoice θ u x : ℤ)) = Real.exp (-(mChoice θ u x * Real.log u)) := by
      rw [zpow_neg, zpow_natCast, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hu0 _)]
    rw [hup, show (4 : ℝ) = Real.exp (Real.log 4) by rw [Real.exp_log (by norm_num)],
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith
  · have hrm : Real.exp ((y + 1) * Real.log (rθ θ)) ≤ rθ θ ^ mChoice θ u x := by
      rw [← Real.exp_log (pow_pos hr _), Real.log_pow]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexpand : (y + 1) * Real.log (rθ θ) = Real.log (rθ θ) +
        Real.log (rθ θ) / Real.log u * Real.log 4 +
        x * (sθ θ * (u + u⁻¹ - 2) * (Real.log (rθ θ) / Real.log u)) := by
      rw [hy]; field_simp; ring
    rw [hexpand, Real.exp_add, Real.exp_add, Real.exp_log hr] at hrm
    have he : Real.exp (x * (2 * sθ θ - 1)) * Real.exp (x * (sθ θ * (u + u⁻¹ - 2) *
        (Real.log (rθ θ) / Real.log u))) = Real.exp (-x * ((1 - 2 * sθ θ) - sθ θ * (u + u⁻¹ - 2) *
        (Real.log (rθ θ) / Real.log u))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE := Real.exp_pos (x * (2 * sθ θ - 1))
    calc rθ θ / 2 * Real.exp (Real.log (rθ θ) / Real.log u * Real.log 4) *
          Real.exp (-x * ((1 - 2 * sθ θ) - sθ θ * (u + u⁻¹ - 2) * (Real.log (rθ θ) / Real.log u)))
        = 2⁻¹ * (rθ θ * Real.exp (Real.log (rθ θ) / Real.log u * Real.log 4) *
          Real.exp (x * (sθ θ * (u + u⁻¹ - 2) * (Real.log (rθ θ) / Real.log u)))) *
            Real.exp (x * (2 * sθ θ - 1)) := by rw [← he]; ring
      _ ≤ 2⁻¹ * rθ θ ^ mChoice θ u x * Real.exp (x * (2 * sθ θ - 1)) := by gcongr

-- A tilt `u > 1` whose cost is a small multiple of `log u`.
private theorem exists_tilt {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ u : ℝ, 1 < u ∧ A * (u + u⁻¹ - 2) ≤ c * Real.log u := by
  set η := min 1 (c / (2 * A + 1)) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hc (by linarith))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηc : η ≤ c / (2 * A + 1) := min_le_right _ _
  refine ⟨1 + η, by linarith, ?_⟩
  have h1 : (1 + η) + (1 + η)⁻¹ - 2 = η ^ 2 / (1 + η) := by field_simp; ring
  have h2 : η / 2 ≤ Real.log (1 + η) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + η by linarith)
    have h3 : η / 2 ≤ 1 - (1 + η)⁻¹ := by
      rw [show 1 - (1 + η)⁻¹ = η / (1 + η) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    linarith
  rw [h1]
  have h4 : η ^ 2 / (1 + η) ≤ η ^ 2 := div_le_self (by positivity) (by linarith)
  have h5 : A * η ≤ c / 2 := by
    have : A * η ≤ A * (c / (2 * A + 1)) := mul_le_mul_of_nonneg_left hηc hA
    have h6 : A * (c / (2 * A + 1)) ≤ c / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  calc A * (η ^ 2 / (1 + η)) ≤ A * η ^ 2 := mul_le_mul_of_nonneg_left h4 hA
    _ = (A * η) * η := by ring
    _ ≤ (c / 2) * η := mul_le_mul_of_nonneg_right h5 hη0.le
    _ = c * (η / 2) := by ring
    _ ≤ c * Real.log (1 + η) := mul_le_mul_of_nonneg_left h2 hc.le

-- If `w N → ∞` and `t → 0` then the lower bound tends to one.
private theorem tendsto_one_of_bounds {f w t : ℕ → ℝ} {N : ℕ → ℕ}
    (hw0 : ∀ᶠ n in Filter.atTop, 0 ≤ w n) (hw2 : ∀ᶠ n in Filter.atTop, w n ≤ 2)
    (hwN : Filter.Tendsto (fun n => w n * N n) Filter.atTop Filter.atTop)
    (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    (hlow : ∀ᶠ n in Filter.atTop, 1 - 2 * ((1 - w n / 2) ^ (N n / 2) + t n) ≤ f n)
    (hup : ∀ n, f n ≤ 1) : Filter.Tendsto f Filter.atTop (nhds 1) := by
  have hpow : Filter.Tendsto (fun n => (1 - w n / 2) ^ (N n / 2)) Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun n => Real.exp (-(w n * N n) / 4 + 1 / 2)) Filter.atTop
        (nhds 0) := by
      apply Real.tendsto_exp_atBot.comp
      apply Filter.tendsto_atBot_add_const_right
      apply Filter.Tendsto.atBot_div_const (by norm_num)
      exact Filter.tendsto_neg_atTop_atBot.comp hwN
    apply squeeze_zero' _ _ hexp
    · filter_upwards [hw0, hw2] with n h0 h2
      exact pow_nonneg (by linarith) _
    · filter_upwards [hw0, hw2] with n h0 h2
      have hq0 : 0 ≤ 1 - w n / 2 := by linarith
      calc (1 - w n / 2) ^ (N n / 2) ≤ Real.exp (-(w n / 2)) ^ (N n / 2) :=
            pow_le_pow_left₀ hq0 (by have := Real.add_one_le_exp (-(w n / 2)); linarith) _
        _ = Real.exp (-(w n / 2) * (N n / 2 : ℕ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(w n * N n) / 4 + 1 / 2) := by
            apply Real.exp_le_exp.mpr
            have hN2 : ((N n : ℝ) - 1) / 2 ≤ ((N n / 2 : ℕ) : ℝ) := by
              have : N n ≤ 2 * (N n / 2) + 1 := by omega
              have : (N n : ℝ) ≤ 2 * ((N n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
              linarith
            nlinarith
  have hlim : Filter.Tendsto (fun n => 1 - 2 * ((1 - w n / 2) ^ (N n / 2) + t n)) Filter.atTop
      (nhds 1) := by
    have := ((hpow.add ht).const_mul 2).const_sub 1
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow
    (Filter.Eventually.of_forall hup)

private theorem line_tendsto_generic (hθ0 : 0 < (θ : ℝ)) (hθh : (θ : ℝ) < 1 / 2) {u κ a : ℝ}
    (hu : 1 < u) (hκ : 0 ≤ κ)
    (hκu : -(sθ θ * (u + u⁻¹ - 2) * (Real.log (rθ θ) / Real.log u)) ≤ κ * (1 - 2 * sθ θ))
    (r k J Dmax : ℕ → ℕ) (lam : ℕ → ℝ≥0)
    (hk : ∀ᶠ n in Filter.atTop, 0 < k n) (hJ : ∀ᶠ n in Filter.atTop, 0 < J n)
    (hkJ : ∀ᶠ n in Filter.atTop, k n * J n ≤ n)
    (hD : ∀ᶠ n in Filter.atTop, ∀ v ∈ S0line n (k n) (J n), (lineGraph n (r n)).degree v ≤ Dmax n)
    (hx : ∀ᶠ n in Filter.atTop, (lam n : ℝ) * Dmax n * (1 - 2 * sθ θ) ≤ a * Real.log n)
    (hJgrow : Filter.Tendsto (fun n => (J n : ℝ) * (n : ℝ) ^ (-(a * (1 + κ)))) Filter.atTop
      Filter.atTop)
    (hrk : Filter.Tendsto (fun n => ((r n / k n : ℕ) : ℝ) * lam n) Filter.atTop (nhds 0))
    (ψ : ∀ n, ((lineGraph n (r n)).edgeSet → SampleList Bool) → Fin n → Bool) :
    Filter.Tendsto (fun n => worstCaseError (pairwiseLaw (lineGraph n (r n)) (lam n) θ) (ψ n))
      Filter.atTop (nhds 1) := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hr := rθ_pos hθ0 hθ1
  have hs1 : 2 * sθ θ ≤ 1 := by
    rw [sθ]
    have : √((θ : ℝ) * (1 - θ)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [sq_nonneg ((θ : ℝ) - 1 / 2)]
    linarith
  have hr1 : rθ θ ≤ 1 := by
    rw [rθ, Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  set x : ℕ → ℝ := fun n => (lam n : ℝ) * Dmax n with hxdef
  have hx0 : ∀ n, 0 ≤ x n := fun n => by positivity
  set m : ℕ → ℕ := fun n => mChoice θ u (x n) with hmdef
  set w : ℕ → ℝ := fun n => 2⁻¹ * rθ θ ^ m n * Real.exp (lam n * Dmax n * (2 * sθ θ - 1))
    with hwdef
  set C : ℝ := rθ θ / 2 * Real.exp (Real.log (rθ θ) / Real.log u * Real.log 4) with hC
  have hC0 : 0 < C := by positivity
  set N : ℕ → ℕ := fun n => (S0line n (k n) (J n)).card with hNdef
  refine tendsto_one_of_bounds (w := w) (N := N) (t := fun n => 4 * ((r n / k n : ℕ) * lam n))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun n => by positivity
  · refine Filter.Eventually.of_forall fun n => ?_
    have h1 : rθ θ ^ m n ≤ 1 := pow_le_one₀ hr.le hr1
    have h2 : Real.exp (lam n * Dmax n * (2 * sθ θ - 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ lam n * Dmax n := by positivity
      nlinarith
    have : rθ θ ^ m n * Real.exp (lam n * Dmax n * (2 * sθ θ - 1)) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    simp only [hwdef]; nlinarith
  · -- `w N → ∞`
    have hlow : ∀ᶠ n in Filter.atTop, C * ((J n : ℝ) * (n : ℝ) ^ (-(a * (1 + κ)))) ≤ w n * N n := by
      filter_upwards [hk, hkJ, hx, Filter.eventually_ge_atTop 1] with n hkn hkJn hxn hn1
      have hspec := (mChoice_spec hθ0 hθh hu (hx0 n)).2
      have hJN : (J n : ℝ) ≤ N n := by exact_mod_cast le_card_S0line hkn hkJn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hpow : (n : ℝ) ^ (-(a * (1 + κ))) ≤
          Real.exp (-x n * ((1 - 2 * sθ θ) - sθ θ * (u + u⁻¹ - 2) *
            (Real.log (rθ θ) / Real.log u))) := by
        rw [Real.rpow_def_of_pos hn0]
        apply Real.exp_le_exp.mpr
        have h1 : x n * (1 - 2 * sθ θ) ≤ a * Real.log n := hxn
        have h2 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
        have h3 : -x n * ((1 - 2 * sθ θ) - sθ θ * (u + u⁻¹ - 2) *
            (Real.log (rθ θ) / Real.log u)) ≥ -(x n * (1 - 2 * sθ θ)) * (1 + κ) := by
          have := mul_le_mul_of_nonneg_left hκu (hx0 n)
          nlinarith
        nlinarith
      have hw : C * (n : ℝ) ^ (-(a * (1 + κ))) ≤ w n := by
        calc C * (n : ℝ) ^ (-(a * (1 + κ))) ≤ C * Real.exp (-x n * ((1 - 2 * sθ θ) -
              sθ θ * (u + u⁻¹ - 2) * (Real.log (rθ θ) / Real.log u))) :=
              mul_le_mul_of_nonneg_left hpow hC0.le
          _ ≤ w n := hspec
      have hw0 : 0 ≤ w n := by simp only [hwdef]; positivity
      calc C * ((J n : ℝ) * (n : ℝ) ^ (-(a * (1 + κ))))
          = C * (n : ℝ) ^ (-(a * (1 + κ))) * J n := by ring
        _ ≤ w n * N n := mul_le_mul hw hJN (by positivity) hw0
    exact Filter.tendsto_atTop_mono' _ hlow (Filter.Tendsto.const_mul_atTop hC0 hJgrow)
  · have := hrk.const_mul 4
    simpa using this
  · filter_upwards [hk, hJ, hkJ, hD] with n hkn hJn hkJn hDn
    have hspec := (mChoice_spec hθ0 hθh hu (hx0 n)).1
    have := line_converse_finite hkn hJn hkJn hDn hθ0 hθh.le (lam n) hu.le (m n) ?_ (ψ n)
    · simpa [hwdef] using this
    · convert hspec using 3
  · intro n
    exact (worstCaseError_mem_Icc _).2

private theorem tendsto_mul_rpow_of_ge {J : ℕ → ℝ} {A p q B : ℝ} (hA : 0 < A) (hq : 0 ≤ q)
    (hpq : q < p)
    (hJ : ∀ᶠ n : ℕ in Filter.atTop, A * (n : ℝ) ^ p - B ≤ J n) :
    Filter.Tendsto (fun n => J n * (n : ℝ) ^ (-q)) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun n : ℕ => A * (n : ℝ) ^ (p - q) - |B|) Filter.atTop
      Filter.atTop := by
    apply Filter.tendsto_atTop_add_const_right
    exact Filter.Tendsto.const_mul_atTop hA
      ((tendsto_rpow_atTop (sub_pos.2 hpq)).comp tendsto_natCast_atTop_atTop)
  refine Filter.tendsto_atTop_mono' _ ?_ h1
  filter_upwards [hJ, Filter.eventually_ge_atTop 1] with n hJn hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnq : 0 < (n : ℝ) ^ (-q) := Real.rpow_pos_of_pos hn0 _
  have hnq1 : (n : ℝ) ^ (-q) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  have hsplit : (n : ℝ) ^ p * (n : ℝ) ^ (-q) = (n : ℝ) ^ (p - q) := by
    rw [← Real.rpow_add hn0]; ring_nf
  calc A * (n : ℝ) ^ (p - q) - |B| ≤ A * (n : ℝ) ^ (p - q) - B * (n : ℝ) ^ (-q) := by
        have : B * (n : ℝ) ^ (-q) ≤ |B| := by
          calc B * (n : ℝ) ^ (-q) ≤ |B| * (n : ℝ) ^ (-q) :=
                mul_le_mul_of_nonneg_right (le_abs_self B) hnq.le
            _ ≤ |B| * 1 := mul_le_mul_of_nonneg_left hnq1 (abs_nonneg B)
            _ = |B| := mul_one _
        linarith
    _ = (A * (n : ℝ) ^ p - B) * (n : ℝ) ^ (-q) := by rw [← hsplit]; ring
    _ ≤ J n * (n : ℝ) ^ (-q) := mul_le_mul_of_nonneg_right hJn hnq.le

private theorem tendsto_log_div_rpow_nat {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ γ) Filter.atTop (nhds 0) :=
  ((isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private theorem tendsto_floor_rpow_div {β : ℝ} (hβ1 : β < 1) :
    Filter.Tendsto (fun n : ℕ => (⌊(n : ℝ) ^ β⌋₊ : ℝ) / n) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (β - 1)) Filter.atTop (nhds 0) := by
    refine ((tendsto_rpow_neg_atTop (show 0 < 1 - β by linarith)).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, neg_sub]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc (⌊(n : ℝ) ^ β⌋₊ : ℝ) / n ≤ (n : ℝ) ^ β / n :=
        div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hn0.le
    _ = (n : ℝ) ^ (β - 1) := by rw [Real.rpow_sub hn0, Real.rpow_one]

private theorem lineThreshold_eq' (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) (n : ℕ) (β : ℝ) :
    lineThreshold n β θ = max (1 / 2) β * n * Real.log n / (1 - 2 * sθ θ) := by
  rw [lineThreshold, MathlibExt.InformationTheory.exp_neg_bernoulliKL_half hθ0 hθ1, sθ]

private theorem key_bound (hθ0 : 0 < (θ : ℝ)) (hθh : (θ : ℝ) < 1 / 2) {β ε : ℝ} (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ n in Filter.atTop, sampleSize (lineGraph n ⌊(n : ℝ) ^ β⌋₊) (lam n) <
      (1 - ε) * lineThreshold n β θ) :
    ∀ᶠ n in Filter.atTop, (lam n : ℝ) * ⌊(n : ℝ) ^ β⌋₊ * (1 - 2 * sθ θ) ≤
      (1 - ε / 2) * max (1 / 2) β * Real.log n := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hs2 : 2 * sθ θ < 1 := by
    rw [sθ]
    have : √((θ : ℝ) * (1 - θ)) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [sq_nonneg ((θ : ℝ) - 1 / 2)]
    linarith
  have hev := (tendsto_floor_rpow_div hβ1).eventually
    (ge_mem_nhds (show (0 : ℝ) < ε / 4 by linarith))
  filter_upwards [hm, hev, Filter.eventually_ge_atTop 1] with n hmn hrn hn1
  set r := ⌊(n : ℝ) ^ β⌋₊ with hr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hrle : (r : ℝ) ≤ n * (ε / 4) := by
    rw [div_le_iff₀ hn0] at hrn; linarith
  have h2r : 2 * r ≤ n := by
    have : (2 * r : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hcard : (r : ℝ) * (n - 2 * r) ≤ (lineGraph n r).edgeFinset.card := by
    have := lineGraph_card_edges_ge n r
    have h' : ((r * (n - 2 * r) : ℕ) : ℝ) = (r : ℝ) * (n - 2 * r) := by
      push_cast [Nat.cast_sub h2r]; ring
    rw [← h']; exact_mod_cast this
  have hS : (lam n : ℝ) * r * (n - 2 * r) ≤ sampleSize (lineGraph n r) (lam n) := by
    rw [sampleSize, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcard (lam n).2
  rw [lineThreshold_eq' hθ0 hθ1] at hmn
  set M := max (1 / 2) β with hM
  have hM0 : 0 < M := lt_max_of_lt_left (by norm_num)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have h1 : (lam n : ℝ) * r * (n - 2 * r) * (1 - 2 * sθ θ) < (1 - ε) * (M * n * Real.log n) := by
    have := lt_of_le_of_lt hS hmn
    rw [mul_div_assoc', lt_div_iff₀ (by linarith)] at this
    linarith
  have hpos : (0 : ℝ) < n - 2 * r := by nlinarith
  have h2 : (1 - ε) * (M * n * Real.log n) ≤ (1 - ε / 2) * M * Real.log n * (n - 2 * r) := by
    have h3 : (1 - ε) * n ≤ (1 - ε / 2) * (n - 2 * r) := by nlinarith
    have h4 : 0 ≤ M * Real.log n := by positivity
    nlinarith
  have h5 : (lam n : ℝ) * r * (1 - 2 * sθ θ) * (n - 2 * r) <
      (1 - ε / 2) * M * Real.log n * (n - 2 * r) := by nlinarith
  exact (lt_of_mul_lt_mul_right h5 hpos.le).le

private theorem ceil_rpow_bounds {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    0 < ⌈(n : ℝ) ^ γ⌉₊ ∧ (n : ℝ) ^ γ ≤ ⌈(n : ℝ) ^ γ⌉₊ ∧ (⌈(n : ℝ) ^ γ⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ γ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn1 hγ.le
  refine ⟨Nat.ceil_pos.mpr (by linarith), Nat.le_ceil _, ?_⟩
  have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ γ by linarith)
  linarith

private theorem tendsto_div_ceil_mul {γ C : ℝ} (hγ : 0 < γ) (r : ℕ → ℕ) (lam : ℕ → ℝ≥0)
    (hb : ∀ᶠ n in Filter.atTop, (lam n : ℝ) * r n ≤ C * Real.log n) :
    Filter.Tendsto (fun n => ((r n / ⌈(n : ℝ) ^ γ⌉₊ : ℕ) : ℝ) * lam n) Filter.atTop (nhds 0) := by
  have hlim := (tendsto_log_div_rpow_nat hγ).const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [hb, Filter.eventually_ge_atTop 1] with n hbn hn
  obtain ⟨hk0, hk1, _⟩ := ceil_rpow_bounds hγ hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn0 γ
  have hdiv : ((r n / ⌈(n : ℝ) ^ γ⌉₊ : ℕ) : ℝ) ≤ (r n : ℝ) / (n : ℝ) ^ γ := by
    calc ((r n / ⌈(n : ℝ) ^ γ⌉₊ : ℕ) : ℝ) ≤ (r n : ℝ) / (⌈(n : ℝ) ^ γ⌉₊ : ℝ) := Nat.cast_div_le
      _ ≤ (r n : ℝ) / (n : ℝ) ^ γ := div_le_div_of_nonneg_left (by positivity) hpow hk1
  calc ((r n / ⌈(n : ℝ) ^ γ⌉₊ : ℕ) : ℝ) * lam n ≤ (r n : ℝ) / (n : ℝ) ^ γ * lam n :=
        mul_le_mul_of_nonneg_right hdiv (lam n).2
    _ = (lam n * r n) / (n : ℝ) ^ γ := by ring
    _ ≤ (C * Real.log n) / (n : ℝ) ^ γ := div_le_div_of_nonneg_right hbn hpow.le
    _ = C * (Real.log n / (n : ℝ) ^ γ) := by ring

private theorem tilt_spec (hθ0 : 0 < (θ : ℝ)) (hθh : (θ : ℝ) < 1 / 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ u : ℝ, 1 < u ∧
      -(sθ θ * (u + u⁻¹ - 2) * (Real.log (rθ θ) / Real.log u)) ≤ κ * (1 - 2 * sθ θ) := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hr := rθ_pos hθ0 hθ1
  have hr1 : rθ θ ≤ 1 := by
    rw [rθ, Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  have hs2 : 2 * sθ θ < 1 := by
    rw [sθ]
    have : √((θ : ℝ) * (1 - θ)) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [sq_nonneg ((θ : ℝ) - 1 / 2)]
    linarith
  have hlr : Real.log (rθ θ) ≤ 0 := Real.log_nonpos hr.le hr1
  have hA : 0 ≤ sθ θ * -Real.log (rθ θ) := mul_nonneg sθ_nonneg (by linarith)
  obtain ⟨u, hu, hle⟩ := exists_tilt hA (show 0 < κ * (1 - 2 * sθ θ) by
    apply mul_pos hκ; linarith)
  refine ⟨u, hu, ?_⟩
  have hlu : 0 < Real.log u := Real.log_pos hu
  have : -(sθ θ * (u + u⁻¹ - 2) * (Real.log (rθ θ) / Real.log u)) =
      sθ θ * -Real.log (rθ θ) * (u + u⁻¹ - 2) / Real.log u := by
    field_simp
  rw [this, div_le_iff₀ hlu]
  exact hle

private theorem case_small (hθ0 : 0 < (θ : ℝ)) (hθh : (θ : ℝ) < 1 / 2) {β ε : ℝ}
    (hβh : β ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (lam : ℕ → ℝ≥0)
    (hkey : ∀ᶠ n in Filter.atTop, (lam n : ℝ) * ⌊(n : ℝ) ^ β⌋₊ * (1 - 2 * sθ θ) ≤
      (1 - ε / 2) * max (1 / 2) β * Real.log n)
    (ψ : ∀ n : ℕ, ((lineGraph n ⌊(n : ℝ) ^ β⌋₊).edgeSet → SampleList Bool) → Fin n → Bool) :
    Filter.Tendsto (fun n => worstCaseError
      (pairwiseLaw (lineGraph n ⌊(n : ℝ) ^ β⌋₊) (lam n) θ) (ψ n)) Filter.atTop (nhds 1) := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hs2 : 2 * sθ θ < 1 := by
    rw [sθ]
    have : √((θ : ℝ) * (1 - θ)) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [sq_nonneg ((θ : ℝ) - 1 / 2)]
    linarith
  have hM : max (1 / 2 : ℝ) β = 1 / 2 := max_eq_left hβh
  rw [hM] at hkey
  obtain ⟨u, hu, hκu⟩ := tilt_spec hθ0 hθh (show (0 : ℝ) < ε / 4 by linarith)
  set γ : ℝ := ε / 8 with hγ
  have hγ0 : 0 < γ := by positivity
  set rr : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ β⌋₊ with hrr
  set k : ℕ → ℕ := fun n => ⌈(n : ℝ) ^ γ⌉₊ with hk
  have hq0 : 0 ≤ (1 - ε / 2) * (1 + ε / 4) := by nlinarith
  have hqp : (1 - ε / 2) * (1 + ε / 4) < 1 - γ := by rw [hγ]; nlinarith
  have hJ : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2) * (n : ℝ) ^ (1 - γ) - 1 ≤ ((n / k n : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨hk0, _, hk2⟩ := ceil_rpow_bounds hγ0 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn0 γ
    have h1 : (n : ℝ) / k n - 1 ≤ ((n / k n : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := n) hk0
      have hkr : (0 : ℝ) < k n := by exact_mod_cast hk0
      rw [div_sub_one hkr.ne', div_le_iff₀ hkr]
      have : (n : ℝ) < (n / k n : ℕ) * k n + k n := by exact_mod_cast this
      linarith
    have h2 : (1 / 2) * (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) / k n := by
      rw [Real.rpow_sub hn0, Real.rpow_one, le_div_iff₀ (by exact_mod_cast hk0)]
      calc 1 / 2 * ((n : ℝ) / (n : ℝ) ^ γ) * k n ≤ 1 / 2 * ((n : ℝ) / (n : ℝ) ^ γ) *
            (2 * (n : ℝ) ^ γ) := by gcongr
        _ = n := by field_simp
    linarith
  have hJgrow := tendsto_mul_rpow_of_ge (by norm_num) hq0 hqp hJ
  refine line_tendsto_generic hθ0 hθh hu (by positivity) hκu rr k (fun n => n / k n)
    (fun n => 2 * rr n) lam ?_ ?_ ?_ ?_ ?_ hJgrow ?_ ψ
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (ceil_rpow_bounds hγ0 hn).1
  · filter_upwards [hJgrow.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < ((n / k n : ℕ) : ℝ) := by
      by_contra hc
      replace hc := not_lt.mp hc
      have : ((n / k n : ℕ) : ℝ) * (n : ℝ) ^ (-((1 - ε / 2) * (1 + ε / 4))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hn0.le _)
      linarith
    exact_mod_cast this
  · exact Filter.Eventually.of_forall fun n =>
      Nat.div_mul_le_self n (k n) |>.trans' (by rw [mul_comm])
  · exact Filter.Eventually.of_forall fun n v _ => lineGraph_degree_le_two_mul v
  · filter_upwards [hkey] with n hn
    push_cast
    nlinarith
  · exact tendsto_div_ceil_mul hγ0 rr lam (C := (1 - ε / 2) * (1 / 2) / (1 - 2 * sθ θ)) (by
      filter_upwards [hkey] with n hn
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith)

private theorem case_large (hθ0 : 0 < (θ : ℝ)) (hθh : (θ : ℝ) < 1 / 2) {β ε : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hβh : 1 / 2 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (lam : ℕ → ℝ≥0)
    (hkey : ∀ᶠ n in Filter.atTop, (lam n : ℝ) * ⌊(n : ℝ) ^ β⌋₊ * (1 - 2 * sθ θ) ≤
      (1 - ε / 2) * max (1 / 2) β * Real.log n)
    (ψ : ∀ n : ℕ, ((lineGraph n ⌊(n : ℝ) ^ β⌋₊).edgeSet → SampleList Bool) → Fin n → Bool) :
    Filter.Tendsto (fun n => worstCaseError
      (pairwiseLaw (lineGraph n ⌊(n : ℝ) ^ β⌋₊) (lam n) θ) (ψ n)) Filter.atTop (nhds 1) := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hs2 : 2 * sθ θ < 1 := by
    rw [sθ]
    have : √((θ : ℝ) * (1 - θ)) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [sq_nonneg ((θ : ℝ) - 1 / 2)]
    linarith
  have hM : max (1 / 2 : ℝ) β = β := max_eq_right hβh.le
  rw [hM] at hkey
  obtain ⟨u, hu, hκu⟩ := tilt_spec hθ0 hθh (show (0 : ℝ) < ε / 8 by linarith)
  set δ : ℝ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  set γ : ℝ := β * ε / 16 with hγ
  have hγ0 : 0 < γ := by positivity
  set rr : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ β⌋₊ with hrr
  set k : ℕ → ℕ := fun n => ⌈(n : ℝ) ^ γ⌉₊ with hk
  set J : ℕ → ℕ := fun n => ⌊δ * rr n⌋₊ / k n with hJdef
  set a : ℝ := (1 + δ) * (1 - ε / 2) * β with ha
  have hq0 : 0 ≤ a * (1 + ε / 8) := by rw [ha]; have : 0 ≤ 1 - ε / 2 := by linarith
                                       positivity
  have hqp : a * (1 + ε / 8) < β - γ := by
    rw [ha, hδ, hγ]
    have h1 : (1 + ε / 8) * (1 - ε / 2) * (1 + ε / 8) < 1 - ε / 16 := by
      have he : 1 - ε / 16 - (1 + ε / 8) * (1 - ε / 2) * (1 + ε / 8) =
          3 * ε / 16 + 7 * ε ^ 2 / 64 + ε ^ 3 / 128 := by ring
      have : 0 < 3 * ε / 16 + 7 * ε ^ 2 / 64 + ε ^ 3 / 128 := by positivity
      linarith
    nlinarith
  have hfloorδ : ∀ n, (⌊δ * rr n⌋₊ : ℝ) ≤ δ * rr n := fun n =>
    Nat.floor_le (by positivity)
  have hkJ_le : ∀ n, k n * J n ≤ ⌊δ * rr n⌋₊ := fun n => by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hJ : ∀ᶠ n : ℕ in Filter.atTop, δ / 2 * (n : ℝ) ^ (β - γ) - (δ + 3) / 2 ≤ (J n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨hk0, _, hk2⟩ := ceil_rpow_bounds hγ0 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn0 γ
    have hpow1 : 1 ≤ (n : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hn) hγ0.le
    have hkr : (0 : ℝ) < k n := by exact_mod_cast hk0
    have h1 : (⌊δ * rr n⌋₊ : ℝ) / k n - 1 ≤ (J n : ℝ) := by
      have := Nat.lt_div_mul_add (a := ⌊δ * rr n⌋₊) hk0
      rw [div_sub_one hkr.ne', div_le_iff₀ hkr]
      have : (⌊δ * rr n⌋₊ : ℝ) < (J n : ℝ) * k n + k n := by exact_mod_cast this
      linarith
    have h2 : (⌊δ * rr n⌋₊ : ℝ) / (2 * (n : ℝ) ^ γ) ≤ (⌊δ * rr n⌋₊ : ℝ) / k n :=
      div_le_div_of_nonneg_left (by positivity) hkr hk2
    have h3 : δ * rr n - 1 ≤ (⌊δ * rr n⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (δ * rr n); linarith
    have h4 : (n : ℝ) ^ β - 1 ≤ rr n := by
      have := Nat.lt_floor_add_one ((n : ℝ) ^ β); simp only [hrr]; linarith
    have h5 : (δ * rr n - 1) / (2 * (n : ℝ) ^ γ) ≤ (⌊δ * rr n⌋₊ : ℝ) / (2 * (n : ℝ) ^ γ) :=
      div_le_div_of_nonneg_right h3 (by positivity)
    have h6 : δ / 2 * (n : ℝ) ^ (β - γ) - (δ + 1) / 2 ≤ (δ * rr n - 1) / (2 * (n : ℝ) ^ γ) := by
      rw [Real.rpow_sub hn0, le_div_iff₀ (by positivity)]
      have : δ / 2 * ((n : ℝ) ^ β / (n : ℝ) ^ γ) * (2 * (n : ℝ) ^ γ) = δ * (n : ℝ) ^ β := by
        field_simp
      have h7 : (δ + 1) / 2 * (2 * (n : ℝ) ^ γ) ≥ δ + 1 := by nlinarith
      nlinarith
    linarith
  have hJgrow := tendsto_mul_rpow_of_ge (by positivity) hq0 hqp hJ
  refine line_tendsto_generic hθ0 hθh hu (by positivity) hκu rr k J
    (fun n => k n * J n + rr n) lam ?_ ?_ ?_ ?_ ?_ hJgrow ?_ ψ
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (ceil_rpow_bounds hγ0 hn).1
  · filter_upwards [hJgrow.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < (J n : ℝ) := by
      by_contra hc
      replace hc := not_lt.mp hc
      have : (J n : ℝ) * (n : ℝ) ^ (-(a * (1 + ε / 8))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hn0.le _)
      linarith
    exact_mod_cast this
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    calc k n * J n ≤ ⌊δ * rr n⌋₊ := hkJ_le n
      _ ≤ rr n := Nat.floor_le_of_le (by
          have : (0 : ℝ) ≤ rr n := by positivity
          nlinarith)
      _ ≤ n := by
          simp only [hrr]
          apply Nat.floor_le_of_le
          calc (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hβ1.le
            _ = n := Real.rpow_one _
  · refine Filter.Eventually.of_forall fun n v hv => ?_
    simp only [S0line, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have := lineGraph_degree_le_add (r := rr n) v
    omega
  · filter_upwards [hkey] with n hn
    have hkJr : ((k n * J n : ℕ) : ℝ) ≤ δ * rr n :=
      le_trans (by exact_mod_cast hkJ_le n) (hfloorδ n)
    have hl : (0 : ℝ) ≤ lam n := (lam n).2
    have hℓ : 0 < 1 - 2 * sθ θ := by linarith
    push_cast at hkJr ⊢
    have : (lam n : ℝ) * (k n * J n + rr n) * (1 - 2 * sθ θ) ≤
        (1 + δ) * ((lam n : ℝ) * rr n * (1 - 2 * sθ θ)) := by
      have := mul_le_mul_of_nonneg_left hkJr hl
      nlinarith
    rw [ha]
    nlinarith
  · exact tendsto_div_ceil_mul hγ0 rr lam (C := (1 - ε / 2) * β / (1 - 2 * sθ θ)) (by
      filter_upwards [hkey] with n hn
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith)

end Asymptotics

end Line


end Domains.Biology.ComputationalBiology.CommunityRecoveryLocality

namespace WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

open Filter Topology
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality

/-- **Converse of the information limit on lines.** Fix an error rate `θ` with `0 < θ < 1/2`, an
exponent `β` with `0 < β < 1`, `ε > 0` and sampling rates `λ n ≥ 0`, and take the line
`lineGraph n ⌊n ^ β⌋`. If eventually its expected sample size `m = λ |E|` is less than
`(1 - ε) m*`, with `m* = lineThreshold n β θ = max (1/2) β · n log n / (1 - e^{-KL(1/2 ‖ θ)})`,
then for every sequence of estimators `ψ n` the worst-case error probability `P_e(ψ n)` tends
to `1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 2 (1), equation (10), converse part. -/
theorem lineGraph_worstCaseError_tendsto_one {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {ε : ℝ} (hε : 0 < ε)
    (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ n in atTop, sampleSize (lineGraph n ⌊(n : ℝ) ^ β⌋₊) (lam n) <
      (1 - ε) * lineThreshold n β θ)
    (ψ : ∀ n : ℕ, ((lineGraph n ⌊(n : ℝ) ^ β⌋₊).edgeSet → SampleList Bool) → Fin n → Bool) :
    Tendsto (fun n => worstCaseError (pairwiseLaw (lineGraph n ⌊(n : ℝ) ^ β⌋₊) (lam n) θ) (ψ n))
      atTop (𝓝 1) := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hs2 : 2 * sθ θ < 1 := by
    rw [sθ]
    have : √((θ : ℝ) * (1 - θ)) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [sq_nonneg ((θ : ℝ) - 1 / 2)]
    linarith
  set ε' := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hm' : ∀ᶠ n in Filter.atTop, sampleSize (lineGraph n ⌊(n : ℝ) ^ β⌋₊) (lam n) <
      (1 - ε') * lineThreshold n β θ := by
    filter_upwards [hm, Filter.eventually_ge_atTop 1] with n hmn hn
    have hT : 0 ≤ lineThreshold n β θ := by
      rw [lineThreshold_eq' hθ₀ hθ1]
      have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      have : 0 < max (1 / 2 : ℝ) β := lt_max_of_lt_left (by norm_num)
      apply div_nonneg _ (by linarith)
      positivity
    nlinarith
  have hkey := key_bound hθ₀ hθ₁ hβ₁ hε'0 hε'1 lam hm'
  by_cases hβ : β ≤ 1 / 2
  · exact case_small hθ₀ hθ₁ hβ hε'0 hε'1 lam hkey ψ
  · exact case_large hθ₀ hθ₁ hβ₀ hβ₁ (not_le.mp hβ) hε'0 hε'1 lam hkey ψ

end WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

end
