/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticTumourControl
import Domains.Biology.CancerGenomics.ChemotacticSecondVariation.Taylor
import Domains.Biology.CancerGenomics.ChemotacticTumourControlExistsUniqueStateSolution

/-!
# Lipschitz dependence of the tumour linearized and bilinearized states on the control

In the optimal control problem of `Domains.Biology.CancerGenomics.ChemotacticTumourControl`, Colli,
Signori and Sprekels' viscous Cahn–Hilliard–reaction–diffusion tumour model with chemotaxis, and
under `Model.Assumptions`, the solutions of the linearized and of the bilinearized state system
depend Lipschitz continuously on the control at which they are taken, with one constant on each ball
`U_R` of `L^∞(Q)²`.

## Main results

* `WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted.derivatives_lipschitz`: for
  directions `h, k ∈ L^∞(Q)²`, the differences of the linearized solutions in the direction `k` and
  of the bilinearized solutions at two controls `u, u' ∈ U_R` are bounded in `L²(Q)³` by a constant
  times `‖u - u'‖ ‖k‖` and `‖u - u'‖ ‖h‖ ‖k‖`, in the norm of `L²(Q)²`.

Theorems 4.5 and 4.9 of the source state the two estimates in the norm of the space `𝒱` of (2.3),
which bounds the `L²(Q)³` norm. Their `L²(Q)³` form is formalized here; this module makes no claim
of independence or priority.

## References

* P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control problem in
  a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574
  (2020; v2 2023), Theorems 4.5 and 4.9. Published version: ESAIM Control Optim. Calc. Var. 27
  (2021), paper No. 73, <https://doi.org/10.1051/cocv/2021072>.
-/

/-
Each reaction of the state system is a product `f(φ) c` of a function of the phase and a factor:
`P(φ)` and the coupling `σ + χ (1 - φ) - μ`, `𝕙(φ)` and `u₁`, `F'(φ)` and `1`. So one lemma for the
first variation of such a product and one for its second variation serve all three reactions.

* The phases of all strong solutions for controls in `U_R` lie in one compact interval on which `P`,
  `𝕙` and `F'` have bounded derivatives up to order three, and their couplings have one bound
  (`exists_coeffs`).
* `Model.principal_stability` and `phase_sup_bound` bound the response of the zero-initial system to
  terms added to its reactions, that is, the three fields in `L²(Q)` and the phase in `L^∞(Q)`
  (`driven_bound`). This applies to the difference of two states (`state_bound`) and to the system
  linearized at a state (`exists_stable`).
* The difference of two linearized or bilinearized solutions at two states solves the system
  linearized at the first state (`Forced.sub`). The added terms are changes of first and second
  variations. They are sums of products in which one factor is bounded in `L²(Q)` and the others,
  among them all phases, in `L^∞(Q)`. `Maj`, `Pair` and `Load` keep track of these bounds.
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.PDE.NeumannCylinder
open WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted (exists_unique_stateSolution)

namespace Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model
noncomputable section

local notation "Q[" M "]" => volume.restrict (Model.Q M)
private abbrev Field := SpaceTime → ℝ

variable {M : Model} {p : ℝ≥0∞} {I : Set ℝ} {B D d s t δ ε : ℝ} {f g f' g' : Field}

/-! ### Majorants -/

/-- `f` has a majorant of `L^p` size `s`: almost everywhere on the cylinder, `|f|` is at most a
function whose `L^p` norm is at most `s`. -/
private def Maj (M : Model) (p : ℝ≥0∞) (s : ℝ) (f : Field) : Prop :=
  ∃ E : Field, MemLp E p Q[M] ∧ lpNorm E p Q[M] ≤ s ∧ ∀ᵐ w ∂Q[M], |f w| ≤ E w

private theorem Maj.nonneg (h : Maj M p s f) : 0 ≤ s := by
  obtain ⟨E, -, h, -⟩ := h
  exact lpNorm_nonneg.trans h

private theorem Maj.mono (h : Maj M p s f) (hg : ∀ᵐ w ∂Q[M], |g w| ≤ |f w|) : Maj M p s g := by
  obtain ⟨E, hE, h, hf⟩ := h
  exact ⟨E, hE, h, by filter_upwards [hf, hg] with w a b using b.trans a⟩

private theorem Maj.le (h : Maj M p s f) (hs : s ≤ t) : Maj M p t f := by
  obtain ⟨E, hE, h, hf⟩ := h
  exact ⟨E, hE, h.trans hs, hf⟩

private theorem Maj.abs (h : Maj M p s f) : Maj M p s |f| :=
  h.mono (.of_forall fun w => (abs_abs (f w)).le)

private theorem Maj.of_memLp (h : MemLp f p Q[M]) (hs : lpNorm f p Q[M] ≤ s) : Maj M p s f :=
  ⟨|f|, h.abs, by rwa [lpNorm_abs h.aestronglyMeasurable], .of_forall fun _ => le_rfl⟩

private theorem Maj.memLp (h : Maj M p s f) (hf : AEStronglyMeasurable f Q[M]) :
    MemLp f p Q[M] ∧ lpNorm f p Q[M] ≤ s := by
  obtain ⟨E, hE, h, hb⟩ := h
  have hb' : ∀ᵐ w ∂Q[M], ‖f w‖ ≤ ‖E w‖ := hb.mono fun w hw => hw.trans (le_abs_self _)
  exact ⟨hE.mono hf hb', (ENNReal.toReal_mono hE.eLpNorm_ne_top (eLpNorm_mono_ae hf hb')).trans h⟩

private theorem Maj.of_ae_le (hs : 0 ≤ s) (h : ∀ᵐ w ∂Q[M], |f w| ≤ s) : Maj M ⊤ s f :=
  ⟨fun _ => s, memLp_top_const s, ENNReal.toReal_le_of_le_ofReal hs (by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall fun _ => (Real.norm_of_nonneg hs).le)), h⟩

private theorem Maj.ae_le (h : Maj M ⊤ s f) : ∀ᵐ w ∂Q[M], |f w| ≤ s := by
  obtain ⟨E, hE, h, hf⟩ := h
  filter_upwards [hf, ae_le_lpNorm_exponent_top hE] with w a b
  exact a.trans ((le_abs_self _).trans (b.trans h))

private theorem Maj.zero (p : ℝ≥0∞) (hs : 0 ≤ s) : Maj M p s 0 :=
  .of_memLp .zero ((lpNorm_zero _ _).trans_le hs)

private theorem Maj.add [Fact (1 ≤ p)] (h : Maj M p s f) (k : Maj M p t g) :
    Maj M p (s + t) (f + g) := by
  obtain ⟨E, hE, h, hf⟩ := h
  obtain ⟨D, hD, k, hg⟩ := k
  refine ⟨E + D, hE.add hD, (lpNorm_add_le hE Fact.out).trans (add_le_add h k), ?_⟩
  filter_upwards [hf, hg] with w a b using (abs_add_le _ _).trans (add_le_add a b)

private theorem Maj.mul (h : Maj M ⊤ s f) (k : Maj M p t g) : Maj M p (s * t) (f * g) := by
  obtain ⟨E, hE, k, hg⟩ := k
  refine ⟨s • E, hE.const_smul s, ?_, ?_⟩
  · rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg h.nonneg]
    exact mul_le_mul_of_nonneg_left k h.nonneg
  · filter_upwards [h.ae_le, hg] with w a b
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul a b (abs_nonneg _) h.nonneg

private theorem Maj.smul (hs : 0 ≤ s) (h : Maj M p t f) : Maj M p (s * t) (s • f) :=
  (Maj.of_ae_le (f := fun _ => s) hs (.of_forall fun _ => (abs_of_nonneg hs).le)).mul h

/-- `f` and `f'` have majorants of `L^p` size `s`, and `f - f'` has one of `L^p` size `δ`. -/
private def Pair (M : Model) (p : ℝ≥0∞) (s δ : ℝ) (f f' : Field) : Prop :=
  Maj M p s f ∧ Maj M p s f' ∧ Maj M p δ (f - f')

private theorem Maj.pair (h : Maj M p s f) (hδ : 0 ≤ δ) : Pair M p s δ f f :=
  ⟨h, h, by rw [sub_self]; exact .zero p hδ⟩

private theorem Pair.add [Fact (1 ≤ p)] (h : Pair M p s δ f f') (k : Pair M p t ε g g') :
    Pair M p (s + t) (δ + ε) (f + g) (f' + g') :=
  ⟨h.1.add k.1, h.2.1.add k.2.1, by rw [add_sub_add_comm]; exact h.2.2.add k.2.2⟩

private theorem Pair.mul [Fact (1 ≤ p)] (h : Pair M ⊤ s δ f f') (k : Pair M p t ε g g') :
    Pair M p (s * t) (δ * t + s * ε) (f * g) (f' * g') :=
  ⟨h.1.mul k.1, h.2.1.mul k.2.1, by
    rw [show f * g - f' * g' = (f - f') * g + f' * (g - g') by ring]
    exact (h.2.2.mul k.1).add (h.2.1.mul k.2.2)⟩

/-- Terms to be added to the proliferation, drug and potential reactions: all three have majorants
of `L²` size `s`, and the third is also at most `s` in absolute value almost everywhere. -/
private structure Load (M : Model) (s : ℝ) (U V W : Field) : Prop where
  prolif : Maj M 2 s U
  drug : Maj M 2 s V
  potential : Maj M 2 s W
  sup : Maj M ⊤ s W

private theorem Load.zero (hs : 0 ≤ s) : Load M s 0 0 0 :=
  ⟨.zero 2 hs, .zero 2 hs, .zero 2 hs, .zero ⊤ hs⟩

private theorem Load.add {U V W U' V' W' : Field} (h : Load M s U V W) (k : Load M t U' V' W') :
    Load M (s + t) (U + U') (V + V') (W + W') :=
  ⟨h.1.add k.1, h.2.add k.2, h.3.add k.3, h.4.add k.4⟩

/-! ### Responses -/

variable {u u' k h : Control} {μ φ σ μ' φ' σ' x y z x' y' z' U V W U' V' W' : Field}

private theorem Response.mono (h : M.Response M.T x y z s) (hs : s ≤ t) :
    M.Response M.T x y z t :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hs, h.2.2.2.2.mono fun _ h => h.trans hs⟩

private theorem Response.sum (h : M.Response M.T x y z s) : Maj M 2 s (|x| + |y| + |z|) :=
  (((Maj.of_memLp h.1 le_rfl).abs.add (Maj.of_memLp h.2.1 le_rfl).abs).add
    (Maj.of_memLp h.2.2.1 le_rfl).abs).le h.2.2.2.1

private theorem Response.phase (h : M.Response M.T x y z s) : Maj M ⊤ s y :=
  .of_ae_le h.sum.nonneg h.2.2.2.2

private theorem mix_le (hB : 1 + |M.χ| ≤ B) (x y z : Field) (w : SpaceTime) :
    |M.mix x y z w| ≤ B * (|x w| + |y w| + |z w|) := by
  have h := (abs_sub (z w - M.χ * y w) (x w)).trans (add_le_add_left (abs_sub _ _) _)
  rw [abs_mul] at h
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hB (add_nonneg (add_nonneg (abs_nonneg (x w))
    (abs_nonneg (y w))) (abs_nonneg (z w)))
  nlinarith [abs_nonneg (y w), mul_nonneg (abs_nonneg M.χ) (abs_nonneg (x w)),
    mul_nonneg (abs_nonneg M.χ) (abs_nonneg (z w))]

private theorem Response.mix (hD : 1 + |M.χ| ≤ D) (h : M.Response M.T x y z s) :
    Maj M 2 (D * s) (M.mix x y z) :=
  (h.sum.smul ((by positivity : 0 ≤ 1 + |M.χ|).trans hD)).mono
    (.of_forall fun w => (mix_le hD x y z w).trans (le_abs_self _))

private theorem mix_sub : M.mix (x - x') (y - y') (z - z') = M.mix x y z - M.mix x' y' z' := by
  funext w
  simp only [Model.mix, Pi.sub_apply]
  ring

private theorem finite_cylinder (hM : M.Assumptions) : IsFiniteMeasure Q[M] :=
  isFiniteMeasure_restrict.mpr (volume_cylinder_lt_top hM.domain.isBounded M.T).ne

/-- Under `Model.Assumptions`, for every `R ≥ 0` there is `A ≥ 1` such that the following holds. Let
`(x, y, z)` solve the zero-initial system with the reactions `P`, `H` and `W` and the second control
component `k₂`. If almost everywhere the absolute value of each reaction is at most
`R (|x| + |y| + |z|)` plus that of the corresponding term of a load of size `s`, and `k₂` has a
majorant of `L²` size `s`, then the sum of the `L²` norms of the three fields and the essential
supremum of `|y|` are at most `A s`. -/
private theorem driven_bound (hM : M.Assumptions) {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (k : Control) (x y z P H W U V S : Field) (s : ℝ),
      M.Driven k x y z P H W → Maj M 2 s k.2 → Load M s U V S →
      (∀ᵐ w ∂Q[M], |P w| ≤ R * (|x w| + |y w| + |z w|) + |U w| ∧
        |H w| ≤ R * (|x w| + |y w| + |z w|) + |V w| ∧
        |W w| ≤ R * (|x w| + |y w| + |z w|) + |S w|) →
      M.Response M.T x y z (A * s) := by
  have := finite_cylinder hM
  obtain ⟨T, hT, hSob⟩ := spatial_estimate hM.domain
  obtain ⟨D, hD, hsup⟩ := phase_sup_bound hM.domain.isBounded hM.β_pos hT hSob
    (truncation_energy hM.domain hM.β_pos M.T)
  let L := 1 + |M.χ| + 4 * R
  have hL : 0 ≤ L := by positivity
  obtain ⟨C, hC, hstab⟩ := principal_stability hM hL
  let N := lpNorm (1 : Field) 4 Q[M]
  have hN : 0 ≤ N := lpNorm_nonneg
  have hC0 := zero_le_one.trans hC
  have hK : 0 ≤ D * (L * (5 * C) + N) := by positivity
  refine ⟨5 * C + D * (L * (5 * C) + N), by linarith, ?_⟩
  intro k x y z P H W U V S s h hk hl hb
  have hs := hk.nonneg
  obtain ⟨hx, hy, hz, hf, hg, hh, v, K, hY, hphase⟩ := h.fields
  -- a common majorant of the terms that are not linear in the fields
  obtain ⟨E, hE, hEs, hE'⟩ :=
    (((hk.abs.add hl.prolif.abs).add hl.prolif.abs).add hl.drug.abs).add hl.potential.abs
  have hpt : ∀ᵐ w ∂Q[M], |x w + M.χ * z w - W w| ≤ L * (|x w| + |y w| + |z w|) + |S w| ∧
      |(P - H) w| + |x w + M.χ * z w - W w| + |(k.2 - P) w| ≤
        L * (|x w| + |y w| + |z w|) + |E w| := by
    filter_upwards [hb, hE'] with w ⟨h1, h2, h3⟩ h4
    have h5 : |x w + M.χ * z w - W w| ≤ |x w| + |M.χ| * |z w| + |W w| := by
      rw [← abs_mul]
      exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have h6 : |k.2 w| + |U w| + |U w| + |V w| + |S w| ≤ |E w| :=
      (le_abs_self _).trans (h4.trans (le_abs_self _))
    have h7 : 0 ≤ R * (|x w| + |y w| + |z w|) := by positivity
    have h8 : 0 ≤ |M.χ| * (|x w| + |y w|) := by positivity
    have h9 : L * (|x w| + |y w| + |z w|) = |x w| + |y w| + |z w| +
        |M.χ| * (|x w| + |y w|) + |M.χ| * |z w| + 4 * (R * (|x w| + |y w| + |z w|)) := by ring
    simp only [Pi.sub_apply]
    constructor
    · linarith [abs_nonneg (y w), abs_nonneg (z w)]
    · linarith [abs_sub (P w) (H w), abs_sub (k.2 w) (P w), abs_nonneg (y w), abs_nonneg (z w)]
  obtain ⟨hx', hy', hz', hsum⟩ := hstab M.T hM.T_pos le_rfl _ _ _ _ _ _ E h hf hg hh hE
    (hpt.mono fun _ h => h.2)
  have nonneg (q : ℝ≥0∞) : 0 ≤ lpNorm x q Q[M] + lpNorm y q Q[M] + lpNorm z q Q[M] :=
    add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg
  have h1 : lpNorm x 2 Q[M] + lpNorm y 2 Q[M] + lpNorm z 2 Q[M] +
      (lpNorm x 4 Q[M] + lpNorm y 4 Q[M] + lpNorm z 4 Q[M]) ≤ 5 * C * s :=
    (hsum.trans (mul_le_mul_of_nonneg_left hEs hC0)).trans_eq (by ring)
  -- the right-hand side of the phase equation is in `L⁴`
  have h2 : Maj M 4 (L * (lpNorm x 4 Q[M] + lpNorm y 4 Q[M] + lpNorm z 4 Q[M]) + s * N)
      fun w => x w + M.χ * z w - W w := by
    have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    refine ((((Maj.of_memLp hx' le_rfl).abs.add (Maj.of_memLp hy' le_rfl).abs).add
      (Maj.of_memLp hz' le_rfl).abs).smul hL |>.add
        (hl.sup.abs.mul (.of_memLp (memLp_const 1) le_rfl))).mono ?_
    filter_upwards [hpt] with w h
    exact h.1.trans (le_trans (le_of_eq (by simp [mul_add])) (le_abs_self _))
  obtain ⟨h2, h3⟩ := h2.memLp hg.aestronglyMeasurable
  have h4 := mul_nonneg hK hs
  refine ⟨hx, hy, hz, ?_, ?_⟩
  · change lpNorm x 2 Q[M] + lpNorm y 2 Q[M] + lpNorm z 2 Q[M] ≤ _
    rw [add_mul]
    linarith [nonneg 4]
  · filter_upwards [hsup M.T hM.T_pos le_rfl _ _ _ _ _ hY.1 hY.2.choose_spec h2 hphase] with w hw
    refine hw.trans ((mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (show _ ≤ 5 * C * s by linarith [nonneg 2]) hL) _))
      hD.le).trans ?_)
    linarith [mul_nonneg hC0 hs]

/-! ### Uniform coefficients -/

/-- `I` is a convex set of phases in the potential interval, `P`, `𝕙` and `F'` are `C³` on that
interval, and `B` bounds `1 + |χ|` and, on `I`, these functions with their first three
derivatives. -/
private structure Coeffs (M : Model) (I : Set ℝ) (B : ℝ) : Prop where
  convex : Convex ℝ I
  inside : I ⊆ M.interval
  chi : 1 + |M.χ| ≤ B
  prolif : M.RegularOn I B M.P
  drug : M.RegularOn I B M.h
  potential : M.RegularOn I B (deriv M.F)

private theorem Coeffs.one (hc : Coeffs M I B) : 1 ≤ B :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans hc.chi

private theorem exists_regular (hI : IsCompact I) (hs : I ⊆ M.interval) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f M.interval) : ∃ B₀, ∀ B ≥ B₀, M.RegularOn I B f := by
  have ho := M.interval_open
  choose! C hC using fun j (hj : j ≤ 3) => hI.exists_bound_of_continuousOn
    (((hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) ho.uniqueDiffOn).congr
      (iteratedDerivWithin_of_isOpen ho).symm).mono hs)
  refine ⟨∑ j ∈ Finset.range 4, |C j|, fun B hB => ⟨hf, fun a ha => ?_⟩⟩
  have hb (j : ℕ) (hj : j ≤ 3) : |iteratedDeriv j f a| ≤ B :=
    (hC j hj a ha).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |C j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))).trans hB))
  exact ⟨by simpa using hb 0 (by omega), by simpa using hb 1 (by omega), hb 2 (by omega),
    hb 3 le_rfl⟩

/-- For `I` and `B` as in `Coeffs`, if `f` is `C³` on the potential interval and `B` bounds `f` and
its first three derivatives on `I`, then `f` and its first two derivatives are bounded by `B` and
Lipschitz with constant `B` on `I`. -/
private theorem Coeffs.bounds (hc : Coeffs M I B) {f : ℝ → ℝ} (hf : M.RegularOn I B f) {j : ℕ}
    (hj : j ≤ 2) {a : ℝ} (ha : a ∈ I) : |iteratedDeriv j f a| ≤ B ∧
      ∀ b ∈ I, |iteratedDeriv j f a - iteratedDeriv j f b| ≤ B * |a - b| := by
  have hb {i : ℕ} (hi : i ≤ 3) {q : ℝ} (hq : q ∈ I) : |iteratedDeriv i f q| ≤ B := by
    obtain ⟨h0, h1, h2, h3⟩ := hf.2 q hq
    interval_cases i
    · rwa [iteratedDeriv_zero]
    · rwa [iteratedDeriv_one]
    · exact h2
    · exact h3
  have ho := M.interval_open
  refine ⟨hb (by omega) ha, fun b hb' => hc.convex.norm_image_sub_le_of_norm_deriv_le
    (f := iteratedDeriv j f) (fun q hq => ?_) (fun q hq => ?_) hb' ha⟩
  · exact ((hf.1.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : j < 3))
      ho.uniqueDiffOn).congr (iteratedDerivWithin_of_isOpen ho).symm).differentiableAt
        (ho.mem_nhds (hc.inside hq))
  · rw [← iteratedDeriv_succ]
    exact hb (by omega) hq

/-- The coupling `σ + χ (1 - φ) - μ` along the state `(μ, φ, σ)`. -/
private def coup (M : Model) (μ φ σ : Field) : Field := fun w => M.coupling (μ w) (φ w) (σ w)

private theorem coup_sub : M.coup μ φ σ - M.coup μ' φ' σ' = M.mix (μ - μ') (φ - φ') (σ - σ') := by
  funext w
  simp only [Model.mix, coup, coupling, Pi.sub_apply]
  ring

/-- Almost everywhere on the cylinder, `φ` lies in `I`, and `u₁` and the coupling along `(μ, φ, σ)`
are at most `B` in absolute value. -/
private def InRange (M : Model) (I : Set ℝ) (B : ℝ) (u : Control) (μ φ σ : Field) : Prop :=
  ∀ᵐ w ∂Q[M], φ w ∈ I ∧ |u.1 w| ≤ B ∧ |M.coup μ φ σ w| ≤ B

/-- Under `Model.Assumptions`, for every `R` one set of phases and one bound serve for all strong
solutions for controls in `U_R`. -/
private theorem exists_coeffs (hM : M.Assumptions) (R : ℝ) :
    ∃ (I : Set ℝ) (B : ℝ), Coeffs M I B ∧
      ∀ u ∈ M.controlBall R, ∀ μ φ σ, M.IsStateSolution u μ φ σ → InRange M I B u μ φ σ := by
  obtain ⟨a, b, K, ha, hb, h⟩ := exists_unique_stateSolution M hM R
  have hs : Icc a b ⊆ M.interval := fun r hr =>
    ⟨ha.1.trans_le (EReal.coe_le_coe_iff.2 hr.1), (EReal.coe_le_coe_iff.2 hr.2).trans_lt hb.2⟩
  have hF : ContDiffOn ℝ 3 (deriv M.F) M.interval :=
    (hM.F₁_contDiffOn.add hM.F₂_contDiff.contDiffOn).deriv_of_isOpen M.interval_open (by norm_num)
  obtain ⟨B₁, h1⟩ := exists_regular isCompact_Icc hs hM.P_contDiff.contDiffOn
  obtain ⟨B₂, h2⟩ := exists_regular isCompact_Icc hs hM.h_contDiff.contDiffOn
  obtain ⟨B₃, h3⟩ := exists_regular isCompact_Icc hs hF
  obtain ⟨B, hB⟩ := Finset.exists_le
    ({1 + |M.χ|, B₁, B₂, B₃, |R|, 2 * |K| + |M.χ| * (1 + |a| + |b|)} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hB
  obtain ⟨hB, hB₁, hB₂, hB₃, hR, hK⟩ := hB
  have bound {f : Field} {r : ℝ} (hf : eLpNorm f ⊤ Q[M] ≤ ENNReal.ofReal r) :
      ∀ᵐ w ∂Q[M], |f w| ≤ |r| := by
    refine (Maj.of_memLp (p := ⊤) (hf.trans_lt ENNReal.ofReal_lt_top) ?_).ae_le
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans ?_
    rw [ENNReal.toReal_ofReal']
    exact max_le (le_abs_self r) (abs_nonneg r)
  refine ⟨Icc a b, B, ⟨convex_Icc a b, hs, hB, h1 B hB₁, h2 B hB₂, h3 B hB₃⟩,
    fun u hu μ φ σ hy => ?_⟩
  obtain ⟨h4, h5, h6⟩ := (h u hu).2.2 μ φ σ hy
  filter_upwards [bound h5, bound h6, bound ((le_max_left _ _).trans hu.2.2.le),
    ae_restrict_mem (cylinder_open hM).measurableSet] with w hμ hσ hu₁ hw
  have hφ := h4 w (subset_closure hw)
  refine ⟨hφ, hu₁.trans hR, ?_⟩
  have h7 : |1 - φ w| ≤ 1 + |a| + |b| := by
    rw [abs_le]
    constructor <;> linarith [hφ.1, hφ.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have h8 := mul_le_mul_of_nonneg_left h7 (abs_nonneg M.χ)
  rw [← abs_mul] at h8
  have h9 := (abs_sub (σ w + M.χ * (1 - φ w)) (μ w)).trans (add_le_add_left (abs_add_le _ _) _)
  simp only [coup, coupling]
  linarith

/-! ### Differences of states -/

private theorem Coeffs.sub_le (hc : Coeffs M I B) {f : ℝ → ℝ} (hf : M.RegularOn I B f)
    {a a' q q' : ℝ} (ha : a ∈ I) (ha' : a' ∈ I) (hq : |q| ≤ B) :
    |f a * q - f a' * q'| ≤ B * |q - q'| + B ^ 2 * |a - a'| := by
  have h1 := (hc.bounds hf zero_le_two ha).2 a' ha'
  have h2 := (hc.bounds hf zero_le_two ha').1
  simp only [iteratedDeriv_zero] at h1 h2
  rw [show f a * q - f a' * q' = f a' * (q - q') + (f a - f a') * q by ring, sq,
    mul_right_comm B B]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    (mul_le_mul h1 hq (abs_nonneg _) ((abs_nonneg _).trans h1))

/-- Under `Model.Assumptions`, for `I` and `B` as in `Coeffs` there is `A ≥ 1` such that the
difference of two strong solutions that satisfy `InRange` has response at most `A s` whenever both
components of the difference of their controls have majorants of `L²` size `s`. -/
private theorem state_bound (hM : M.Assumptions) (hc : Coeffs M I B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (u u' : Control) (μ φ σ μ' φ' σ' : Field), InRange M I B u μ φ σ →
      InRange M I B u' μ' φ' σ' → M.IsStateSolution u μ φ σ → M.IsStateSolution u' μ' φ' σ' →
      ∀ s : ℝ, Maj M 2 s (u - u').1 → Maj M 2 s (u - u').2 →
      M.Response M.T (μ - μ') (φ - φ') (σ - σ') (A * s) := by
  have hB1 := hc.one
  have hB0 := zero_le_one.trans hB1
  obtain ⟨A, hA, h⟩ := driven_bound hM (R := 2 * B ^ 2) (by positivity)
  refine ⟨A * B, one_le_mul_of_one_le_of_one_le hA hB1, ?_⟩
  intro u u' μ φ σ μ' φ' σ' hg hg' hy hy' s h₁ h₂
  have hs : 0 ≤ B * s := mul_nonneg hB0 h₁.nonneg
  rw [mul_assoc]
  refine h (u - u') _ _ _ _ _ _ 0 (B • |(u - u').1|) 0 _ (state_driven hy' hy)
    (h₂.le (le_mul_of_one_le_left h₁.nonneg hB1))
    ⟨.zero 2 hs, h₁.abs.smul hB0, .zero 2 hs, .zero ⊤ hs⟩ ?_
  filter_upwards [hg, hg'] with w ⟨hφ, hu, hC⟩ ⟨hφ', _⟩
  have hy : B ^ 2 * |φ w - φ' w| ≤ B ^ 2 * (|μ w - μ' w| + |φ w - φ' w| + |σ w - σ' w|) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (μ w - μ' w), abs_nonneg (σ w - σ' w)])
      (sq_nonneg B)
  have h1 := hc.sub_le hc.prolif hφ hφ' hC (q' := M.coup μ' φ' σ' w)
  have h2 := hc.sub_le hc.drug hφ hφ' hu (q' := u'.1 w)
  have h3 := hc.sub_le hc.potential hφ hφ' (q := 1) (q' := 1) (by simpa using hB1)
  have h4 := mul_le_mul_of_nonneg_left (mix_le hc.chi (μ - μ') (φ - φ') (σ - σ') w) hB0
  have h5 : B * |u.1 w - u'.1 w| ≤ |(B • |(u - u').1| : Field) w| := le_abs_self _
  have h6 : 0 ≤ B ^ 2 * (|μ w - μ' w| + |φ w - φ' w| + |σ w - σ' w|) := by positivity
  rw [← coup_sub] at h4
  simp only [mul_one, sub_self, abs_zero, mul_zero, zero_add] at h3
  simp only [Pi.sub_apply, Pi.zero_apply, abs_zero, add_zero] at h4 ⊢
  exact ⟨by unfold coup at h1 h4; linarith, by linarith, by linarith⟩

/-! ### First and second variations of the reactions -/

/-- First variation of the product `f(φ) c` for the increments `y` of `φ` and `q` of `c`. -/
private def lin (f : ℝ → ℝ) (φ c y q : Field) : Field :=
  (iteratedDeriv 0 f ∘ φ) * q + (iteratedDeriv 1 f ∘ φ) * y * c

/-- Second variation of the product `f(φ) c` for the pairs of increments `(ξ, q)` and `(ζ, r)` of
`φ` and `c`. -/
private def bil (f : ℝ → ℝ) (φ c ξ q ζ r : Field) : Field :=
  (iteratedDeriv 1 f ∘ φ) * ξ * r + (iteratedDeriv 2 f ∘ φ) * ξ * ζ * c +
    (iteratedDeriv 1 f ∘ φ) * ζ * q

private theorem Coeffs.lin_le (hc : Coeffs M I B) {f : ℝ → ℝ} (hf : M.RegularOn I B f)
    {φ c y q : Field} {w : SpaceTime} (hφ : φ w ∈ I) (hw : |c w| ≤ B) :
    |lin f φ c y q w| ≤ B * |q w| + B ^ 2 * |y w| := by
  have hB := (abs_nonneg _).trans hw
  simp only [lin, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, sq, mul_right_comm B B]
  exact add_le_add (mul_le_mul_of_nonneg_right (hc.bounds hf zero_le_two hφ).1 (abs_nonneg _))
    (mul_le_mul (mul_le_mul_of_nonneg_right (hc.bounds hf one_le_two hφ).1 (abs_nonneg _)) hw
      (abs_nonneg _) (mul_nonneg hB (abs_nonneg _)))

/-- The system linearized at the state `(μ, φ, σ)` for `u`, in the direction `k`, with the terms
`U`, `V` and `W` added to the first variations of its proliferation, drug and potential
reactions. -/
private def Forced (M : Model) (u : Control) (μ φ σ : Field) (k : Control) (x y z U V W : Field) :
    Prop :=
  M.Driven k x y z (lin M.P φ (M.coup μ φ σ) y (M.mix x y z) + U) (lin M.h φ u.1 y k.1 + V)
    (lin (deriv M.F) φ 1 y 0 + W)

private theorem linearized_forced (h : M.IsLinearizedSolution u μ φ σ k x y z) :
    Forced M u μ φ σ k x y z 0 0 0 := by
  have h' := linearized_iff.mp h
  unfold Forced
  convert h' using 1 <;> funext w <;>
    simp only [lin, prodLin, drugLin, mix, coup, Pi.add_apply, Pi.mul_apply, Pi.zero_apply,
      Pi.one_apply, Function.comp_apply, iteratedDeriv_zero, iteratedDeriv_one,
      iteratedDeriv_succ' (n := 1) (f := M.F)] <;> ring

private theorem bilinearized_forced {η ξ θ η' ξ' θ' : Field}
    (hb : M.IsBilinearizedSolution u μ φ σ h k η ξ θ η' ξ' θ' x y z) :
    Forced M u μ φ σ 0 x y z
      (bil M.P φ (M.coup μ φ σ) ξ' (M.mix η' ξ' θ') ξ (M.mix η ξ θ))
      (bil M.h φ u.1 ξ' k.1 ξ h.1) (bil (deriv M.F) φ 1 ξ' 0 ξ 0) := by
  obtain ⟨xt, yt, zt, Lx, Ly, Lz, Dx, Dy, Dz, h1, h2, h3, h4, h5, h6, he⟩ := hb
  refine ⟨xt, yt, zt, Lx, Ly, Lz, ⟨h1, Dx, h4⟩, ⟨h2, Dy, h5⟩, ⟨h3, Dz, h6⟩, ?_⟩
  filter_upwards [he] with w ⟨a, b, c⟩
  simp only [lin, bil, mix, coup, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply,
    Pi.one_apply, Function.comp_apply, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_succ' (n := 1) (f := M.F), iteratedDeriv_succ' (n := 2) (f := M.F),
    Prod.fst_zero, Prod.snd_zero] at *
  exact ⟨by linarith only [a], by linarith only [b], by linarith only [c]⟩

/-- The difference of the solutions of two such systems, at two states and in the same direction,
solves the system at the first state in the direction `0`. Each added term is the change, between
the two states, of the first variation at the second solution, plus the difference of the two added
terms. -/
private theorem Forced.sub (h : Forced M u μ φ σ k x y z U V W)
    (h' : Forced M u' μ' φ' σ' k x' y' z' U' V' W') :
    Forced M u μ φ σ 0 (x - x') (y - y') (z - z')
      (lin M.P φ (M.coup μ φ σ) y' (M.mix x' y' z') -
        lin M.P φ' (M.coup μ' φ' σ') y' (M.mix x' y' z') + (U - U'))
      (lin M.h φ u.1 y' k.1 - lin M.h φ' u'.1 y' k.1 + (V - V'))
      (lin (deriv M.F) φ 1 y' 0 - lin (deriv M.F) φ' 1 y' 0 + (W - W')) := by
  have hs := Principal.sub (show M.Principal 0 _ _ _ x y z from h)
    (show M.Principal 0 _ _ _ x' y' z' from h')
  unfold Forced Driven
  convert hs using 1 <;> funext w <;>
    simp only [lin, mix, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply] <;> ring

/-- The system linearized at the state `(μ, φ, σ)` for `u` has response at most `A s` whenever both
components of the direction have majorants of `L²` size `s` and the added terms are a load of
size `s`. -/
private def Stable (M : Model) (A : ℝ) (u : Control) (μ φ σ : Field) : Prop :=
  ∀ (k : Control) (x y z U V W : Field) (s : ℝ), Forced M u μ φ σ k x y z U V W →
    Maj M 2 s k.1 → Maj M 2 s k.2 → Load M s U V W → M.Response M.T x y z (A * s)

/-- Under `Model.Assumptions`, for `I` and `B` as in `Coeffs` one constant `A ≥ 1` serves in
`Stable` for all `u` and `(μ, φ, σ)` that satisfy `InRange`. -/
private theorem exists_stable (hM : M.Assumptions) (hc : Coeffs M I B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (u : Control) (μ φ σ : Field),
      InRange M I B u μ φ σ → Stable M A u μ φ σ := by
  have hB1 := hc.one
  have hB0 := zero_le_one.trans hB1
  obtain ⟨A, hA, h⟩ := driven_bound hM (R := 2 * B ^ 2) (by positivity)
  refine ⟨A * (B + 1), one_le_mul_of_one_le_of_one_le hA (by linarith), ?_⟩
  intro u μ φ σ hg k x y z U V W s hs hk₁ hk₂ hl
  have hle : s ≤ (B + 1) * s := le_mul_of_one_le_left hk₁.nonneg (by linarith)
  rw [mul_assoc]
  refine h k x y z _ _ _ U (B • |k.1| + |V|) W _ hs (hk₂.le hle) ⟨hl.prolif.le hle,
    ((hk₁.abs.smul hB0).add hl.drug.abs).le (by linarith), hl.potential.le hle, hl.sup.le hle⟩ ?_
  filter_upwards [hg] with w ⟨hφ, hu, hC⟩
  have hy : B ^ 2 * |y w| ≤ B ^ 2 * (|x w| + |y w| + |z w|) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (x w), abs_nonneg (z w)]) (sq_nonneg B)
  have h1 := hc.lin_le hc.prolif hφ hC (y := y) (q := M.mix x y z)
  have h2 := hc.lin_le hc.drug hφ hu (y := y) (q := k.1)
  have h3 := hc.lin_le hc.potential hφ (c := 1) (by simpa using hB1) (y := y) (q := 0)
  have h4 := mul_le_mul_of_nonneg_left (mix_le hc.chi x y z w) hB0
  have h5 : B * |k.1 w| + |V w| ≤ |(B • |k.1| + |V| : Field) w| := le_abs_self _
  have h6 : 0 ≤ B ^ 2 * (|x w| + |y w| + |z w|) := by positivity
  simp only [Pi.zero_apply, abs_zero, mul_zero, zero_add] at h3
  exact ⟨(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith),
    (abs_add_le _ _).trans (by linarith)⟩

/-! ### Changes of the variations between two states -/

/-- For `j ≤ 2`, the values of the `j`-th derivative of `f` along `φ` and `φ'` are bounded by `D`
and differ by at most `D d`, almost everywhere. The factors `c` and `c'` have majorants of `L^p`
size `D`, and `c - c'` has one of `L^p` size `D d`. -/
private structure Reaction (M : Model) (p : ℝ≥0∞) (D d : ℝ) (f : ℝ → ℝ) (φ φ' c c' : Field) :
    Prop where
  coef : ∀ j ≤ 2, Pair M ⊤ D (D * d) (iteratedDeriv j f ∘ φ) (iteratedDeriv j f ∘ φ')
  factor : Pair M p D (D * d) c c'

private theorem Reaction.lin [Fact (1 ≤ p)] {f : ℝ → ℝ} {c c' q : Field}
    (h : Reaction M p D d f φ φ' c c') (hy : Maj M ⊤ s y) (hq : Maj M p (D * s) q) :
    Maj M p (3 * D ^ 2 * (d * s)) (lin f φ c y q - lin f φ' c' y q) := by
  convert (((h.coef 0 (by norm_num)).mul (hq.pair le_rfl)).add
    (((h.coef 1 (by norm_num)).mul (hy.pair le_rfl)).mul h.factor)).2.2 using 1 <;>
    first | rfl | ring

private theorem Reaction.bil [Fact (1 ≤ p)] {a : ℝ} {f : ℝ → ℝ}
    {c c' ξ ξ' q q' ζ ζ' r r' : Field} (h : Reaction M p D d f φ φ' c c')
    (hξ : Pair M ⊤ s (a * (d * s)) ξ ξ') (hq : Pair M p (D * s) (D * (a * (d * s))) q q')
    (hζ : Pair M ⊤ t (a * (d * t)) ζ ζ') (hr : Pair M p (D * t) (D * (a * (d * t))) r r') :
    Pair M p (3 * D ^ 2 * (s * t)) (D ^ 2 * (4 + 6 * a) * (d * (s * t)))
      (bil f φ c ξ q ζ r) (bil f φ' c' ξ' q' ζ' r') := by
  convert ((((h.coef 1 (by norm_num)).mul hξ).mul hr).add
    ((((h.coef 2 le_rfl).mul hξ).mul hζ).mul h.factor)).add
    (((h.coef 1 (by norm_num)).mul hζ).mul hq) using 1 <;> first | rfl | ring

/-- The coefficients of the three reactions at the states `(μ, φ, σ)` for `u` and `(μ', φ', σ')` for
`u'` are comparable as in `Reaction`, with the factors in `L²`; for the potential reaction, whose
factor is `1`, also with the factor in `L^∞`. Moreover `D ≥ 1 + |χ|` and `d ≥ 0`. -/
private structure Near (M : Model) (D d : ℝ) (u u' : Control) (μ φ σ μ' φ' σ' : Field) :
    Prop where
  chi : 1 + |M.χ| ≤ D
  nonneg : 0 ≤ d
  prolif : Reaction M 2 D d M.P φ φ' (M.coup μ φ σ) (M.coup μ' φ' σ')
  drug : Reaction M 2 D d M.h φ φ' u.1 u'.1
  potential : Reaction M 2 D d (deriv M.F) φ φ' 1 1
  sup : Reaction M ⊤ D d (deriv M.F) φ φ' 1 1

private theorem Near.one (hn : Near M D d u u' μ φ σ μ' φ' σ') : 1 ≤ D :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans hn.chi

/-- Under `Model.Assumptions`, for `I` and `B` as in `Coeffs` one constant `D` serves in `Near` for
all pairs that satisfy `InRange`. There `d` bounds the response of the difference of the two triples
and is the `L²` size of a majorant of the difference of the first control components. -/
private theorem exists_near (hM : M.Assumptions) (hc : Coeffs M I B) :
    ∃ D : ℝ, ∀ (u u' : Control) (μ φ σ μ' φ' σ' : Field) (d : ℝ),
      InRange M I B u μ φ σ → InRange M I B u' μ' φ' σ' → Maj M 2 d (u - u').1 →
      M.Response M.T (μ - μ') (φ - φ') (σ - σ') d → Near M D d u u' μ φ σ μ' φ' σ' := by
  have := finite_cylinder hM
  have hB1 := hc.one
  have hB0 := zero_le_one.trans hB1
  let N := lpNorm (1 : Field) 2 Q[M]
  have hN : 0 ≤ N := lpNorm_nonneg
  have hle : B ≤ B * (1 + N) := le_mul_of_one_le_right hB0 (by linarith)
  refine ⟨B * (1 + N), ?_⟩
  intro u u' μ φ σ μ' φ' σ' d hg hg' hu hr
  have hd := hu.nonneg
  have hd' : B * d ≤ B * (1 + N) * d := mul_le_mul_of_nonneg_right hle hd
  have coef {f : ℝ → ℝ} (hf : M.RegularOn I B f) (j : ℕ) (hj : j ≤ 2) :
      Pair M ⊤ (B * (1 + N)) (B * (1 + N) * d) (iteratedDeriv j f ∘ φ)
        (iteratedDeriv j f ∘ φ') := by
    refine ⟨.of_ae_le (hB0.trans hle) (hg.mono fun w h => (hc.bounds hf hj h.1).1.trans hle),
      .of_ae_le (hB0.trans hle) (hg'.mono fun w h => (hc.bounds hf hj h.1).1.trans hle),
      .of_ae_le (by positivity) ?_⟩
    filter_upwards [hg, hg', hr.phase.ae_le] with w h h' hw
    exact ((hc.bounds hf hj h.1).2 _ h'.1).trans ((mul_le_mul_of_nonneg_left hw hB0).trans hd')
  have value {c : Field} (hc : ∀ᵐ w ∂Q[M], |c w| ≤ B) : Maj M 2 (B * (1 + N)) c := by
    have h := (Maj.of_ae_le hB0 hc).mul (.of_memLp (p := 2) (memLp_const 1) le_rfl)
    rw [show (fun _ => 1 : Field) = 1 from rfl, mul_one] at h
    exact h.le (mul_le_mul_of_nonneg_left (by linarith) hB0)
  have h1 : ∀ᵐ w ∂Q[M], |(1 : Field) w| ≤ B := .of_forall fun _ => by simpa using hB1
  exact ⟨hc.chi.trans hle, hd,
    ⟨coef hc.prolif, value (hg.mono fun _ h => h.2.2), value (hg'.mono fun _ h => h.2.2),
      coup_sub (M := M) ▸ (hr.mix hc.chi).le hd'⟩,
    ⟨coef hc.drug, value (hg.mono fun _ h => h.2.1), value (hg'.mono fun _ h => h.2.1),
      hu.le (le_mul_of_one_le_left hd (hB1.trans hle))⟩,
    ⟨coef hc.potential, (value h1).pair (by positivity)⟩,
    ⟨coef hc.potential, (Maj.of_ae_le (hB0.trans hle) (h1.mono fun _ h => h.trans hle)).pair
      (by positivity)⟩⟩

/-- Take two systems of the form `Forced` in the same direction `k`, at two states as in `Near`, the
first of them as in `Stable`. If `s` bounds the response of the second solution and is the `L²` size
of a majorant of `k₁`, and the differences of the added terms are a load of size `e`, then the
difference of the solutions has response at most `A (3 D² d s + e)`. -/
private theorem Stable.sub {A e : ℝ} (hA : Stable M A u μ φ σ)
    (hn : Near M D d u u' μ φ σ μ' φ' σ') (f : Forced M u μ φ σ k x y z U V W)
    (f' : Forced M u' μ' φ' σ' k x' y' z' U' V' W') (hk : Maj M 2 s k.1)
    (hr : M.Response M.T x' y' z' s) (hl : Load M e (U - U') (V - V') (W - W')) :
    M.Response M.T (x - x') (y - y') (z - z') (A * (3 * D ^ 2 * (d * s) + e)) := by
  have hs := hk.nonneg
  have hd := hn.nonneg
  have h0 : 0 ≤ D * s := mul_nonneg (zero_le_one.trans hn.one) hs
  have h1 : 0 ≤ 3 * D ^ 2 * (d * s) + e := add_nonneg (by positivity) hl.prolif.nonneg
  exact hA 0 _ _ _ _ _ _ _ (f.sub f') (.zero 2 h1) (.zero 2 h1)
    (Load.add ⟨hn.prolif.lin hr.phase (hr.mix hn.chi),
      hn.drug.lin hr.phase (hk.le (le_mul_of_one_le_left hs hn.one)),
      hn.potential.lin hr.phase (.zero 2 h0), hn.sup.lin hr.phase (.zero ⊤ h0)⟩ hl)

/-- Two triples of fields with responses at most `s` whose difference has response at most `δ`, and
a majorant of `L²` size `s` for the first component of the direction `k`. -/
private structure Twin (M : Model) (s δ : ℝ) (k : Control) (x y z x' y' z' : Field) : Prop where
  left : M.Response M.T x y z s
  right : M.Response M.T x' y' z' s
  diff : M.Response M.T (x - x') (y - y') (z - z') δ
  control : Maj M 2 s k.1

/-- At two states as in `Near`, both as in `Stable` with the same constant `A ≥ 1`, the linearized
solutions in a direction `k` whose components have majorants of `L²` size `s` are such triples, of
size `A s` and with a difference of size `3 A D² d A s`. -/
private theorem Stable.twin {A : ℝ} (hA : Stable M A u μ φ σ) (hA' : Stable M A u' μ' φ' σ')
    (h1 : 1 ≤ A) (hn : Near M D d u u' μ φ σ μ' φ' σ')
    (l : M.IsLinearizedSolution u μ φ σ k x y z)
    (l' : M.IsLinearizedSolution u' μ' φ' σ' k x' y' z')
    (hk₁ : Maj M 2 s k.1) (hk₂ : Maj M 2 s k.2) :
    Twin M (A * s) (3 * A * D ^ 2 * (d * (A * s))) k x y z x' y' z' := by
  have hs := hk₁.nonneg
  have hk := hk₁.le (le_mul_of_one_le_left hs h1)
  have hr := hA' k x' y' z' 0 0 0 s (linearized_forced l') hk₁ hk₂ (.zero hs)
  refine ⟨hA k x y z 0 0 0 s (linearized_forced l) hk₁ hk₂ (.zero hs), hr, ?_, hk⟩
  exact (hA.sub hn (linearized_forced l) (linearized_forced l') hk hr (e := 0)
    (by simpa only [sub_self] using .zero le_rfl)).mono (le_of_eq (by ring))

/-- At two states as in `Near`, take triples as in `Twin` in the directions `k` and `h`, of sizes
`s` and `t` and with differences of sizes `a d s` and `a d t`, where `a ≥ 0`. The second variations
at the second state form a load of size `3 D² s t`, and their changes between the two states one of
size `D² (4 + 6 a) d s t`. -/
private theorem Near.bil {a : ℝ} (ha : 0 ≤ a) (hn : Near M D d u u' μ φ σ μ' φ' σ')
    (tk : Twin M s (a * (d * s)) k x y z x' y' z') {ξ η θ ξ' η' θ' : Field}
    (th : Twin M t (a * (d * t)) h ξ η θ ξ' η' θ') :
    Load M (3 * D ^ 2 * (s * t))
      (bil M.P φ' (M.coup μ' φ' σ') y' (M.mix x' y' z') η' (M.mix ξ' η' θ'))
      (bil M.h φ' u'.1 y' k.1 η' h.1) (bil (deriv M.F) φ' 1 y' 0 η' 0) ∧
    Load M (D ^ 2 * (4 + 6 * a) * (d * (s * t)))
      (bil M.P φ (M.coup μ φ σ) y (M.mix x y z) η (M.mix ξ η θ) -
        bil M.P φ' (M.coup μ' φ' σ') y' (M.mix x' y' z') η' (M.mix ξ' η' θ'))
      (bil M.h φ u.1 y k.1 η h.1 - bil M.h φ' u'.1 y' k.1 η' h.1)
      (bil (deriv M.F) φ 1 y 0 η 0 - bil (deriv M.F) φ' 1 y' 0 η' 0) := by
  have hD := hn.one
  have hD0 := zero_le_one.trans hD
  have hd := hn.nonneg
  have phase {s : ℝ} {k : Control} {x y z x' y' z' : Field}
      (h : Twin M s (a * (d * s)) k x y z x' y' z') : Pair M ⊤ s (a * (d * s)) y y' :=
    ⟨h.left.phase, h.right.phase, h.diff.phase⟩
  have mix {s : ℝ} {k : Control} {x y z x' y' z' : Field}
      (h : Twin M s (a * (d * s)) k x y z x' y' z') :
      Pair M 2 (D * s) (D * (a * (d * s))) (M.mix x y z) (M.mix x' y' z') :=
    ⟨h.left.mix hn.chi, h.right.mix hn.chi, mix_sub (M := M) ▸ h.diff.mix hn.chi⟩
  have control {s : ℝ} {k : Control} {x y z x' y' z' : Field}
      (h : Twin M s (a * (d * s)) k x y z x' y' z') :
      Pair M 2 (D * s) (D * (a * (d * s))) k.1 k.1 := by
    have hs := h.control.nonneg
    exact (h.control.le (le_mul_of_one_le_left hs hD)).pair (by positivity)
  have zero (p : ℝ≥0∞) {s : ℝ} (hs : 0 ≤ s) : Pair M p (D * s) (D * (a * (d * s))) 0 0 :=
    (Maj.zero p (by positivity)).pair (by positivity)
  have hs := tk.control.nonneg
  have ht := th.control.nonneg
  have b1 := hn.prolif.bil (phase tk) (mix tk) (phase th) (mix th)
  have b2 := hn.drug.bil (phase tk) (control tk) (phase th) (control th)
  have b3 := hn.potential.bil (phase tk) (zero 2 hs) (phase th) (zero 2 ht)
  have b4 := hn.sup.bil (phase tk) (zero ⊤ hs) (phase th) (zero ⊤ ht)
  exact ⟨⟨b1.2.1, b2.2.1, b3.2.1, b4.2.1⟩, ⟨b1.2.2, b2.2.2, b3.2.2, b4.2.2⟩⟩

/-! ### Lipschitz estimates -/

/-- Under `Model.Assumptions`, for every `R` there is `K` such that the following holds for strong
solutions at `u, u' ∈ U_R`. If the components of `u - u'`, `h` and `k` have majorants of `L²` sizes
`n`, `r` and `t`, then the difference of the linearized solutions in the direction `k` has response
at most `K n t`, and that of the bilinearized solutions in the directions `h, k` has response at
most `K n r t`. -/
private theorem variations_lipschitz (hM : M.Assumptions) (R : ℝ) :
    ∃ K : ℝ, ∀ u ∈ M.controlBall R, ∀ u' ∈ M.controlBall R, ∀ (h k : Control) (n r t : ℝ),
      Maj M 2 n (u - u').1 → Maj M 2 n (u - u').2 → Maj M 2 r h.1 → Maj M 2 r h.2 →
      Maj M 2 t k.1 → Maj M 2 t k.2 → ∀ μ φ σ μ' φ' σ' : Field, M.IsStateSolution u μ φ σ →
      M.IsStateSolution u' μ' φ' σ' → ∀ ηh ξh θh ηk ξk θk ηh' ξh' θh' ηk' ξk' θk' : Field,
      M.IsLinearizedSolution u μ φ σ h ηh ξh θh → M.IsLinearizedSolution u μ φ σ k ηk ξk θk →
      M.IsLinearizedSolution u' μ' φ' σ' h ηh' ξh' θh' →
      M.IsLinearizedSolution u' μ' φ' σ' k ηk' ξk' θk' →
      M.Response M.T (ηk - ηk') (ξk - ξk') (θk - θk') (K * n * t) ∧
      ∀ ν ψ ρ ν' ψ' ρ' : Field,
        M.IsBilinearizedSolution u μ φ σ h k ηh ξh θh ηk ξk θk ν ψ ρ →
        M.IsBilinearizedSolution u' μ' φ' σ' h k ηh' ξh' θh' ηk' ξk' θk' ν' ψ' ρ' →
        M.Response M.T (ν - ν') (ψ - ψ') (ρ - ρ') (K * n * r * t) := by
  obtain ⟨I, B, hc, range⟩ := exists_coeffs hM R
  obtain ⟨A₀, hA₀, state⟩ := state_bound hM hc
  obtain ⟨A, hA, stable⟩ := exists_stable hM hc
  obtain ⟨D, near⟩ := exists_near hM hc
  let a := 3 * A * D ^ 2
  have ha : 0 ≤ a := by positivity
  refine ⟨a * (A₀ * A) + A * D ^ 2 * (4 + 9 * a) * (A₀ * A ^ 2), ?_⟩
  intro u hu u' hu' h k n r t hn₁ hn₂ hr₁ hr₂ ht₁ ht₂ μ φ σ μ' φ' σ' hy hy'
    ηh ξh θh ηk ξk θk ηh' ξh' θh' ηk' ξk' θk' lh lk lh' lk'
  have hn := hn₁.nonneg
  have hr := hr₁.nonneg
  have ht := ht₁.nonneg
  have g := range u hu μ φ σ hy
  have g' := range u' hu' μ' φ' σ' hy'
  have hA' := stable u' μ' φ' σ' g'
  -- the coefficients at the two states, and the linearized solutions
  have N := near u u' μ φ σ μ' φ' σ' (A₀ * n) g g' (hn₁.le (le_mul_of_one_le_left hn hA₀))
    (state u u' μ φ σ μ' φ' σ' g g' hy hy' n hn₁ hn₂)
  have tk := (stable u μ φ σ g).twin hA' hA N lk lk' ht₁ ht₂
  have th := (stable u μ φ σ g).twin hA' hA N lh lh' hr₁ hr₂
  refine ⟨tk.diff.mono ?_, fun ν ψ ρ ν' ψ' ρ' b b' => ?_⟩
  · rw [show 3 * A * D ^ 2 * (A₀ * n * (A * t)) = a * (A₀ * A) * n * t by unfold a; ring]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  -- the bilinearized solutions
  obtain ⟨l, l'⟩ := N.bil ha tk th
  have e := l.prolif.nonneg
  have f' := bilinearized_forced b'
  have hr' := hA' 0 ν' ψ' ρ' _ _ _ _ f' (.zero 2 e) (.zero 2 e) l
  refine ((stable u μ φ σ g).sub N (bilinearized_forced b) f' (.zero 2 hr'.phase.nonneg) hr'
    l').mono ?_
  calc
    _ = A * D ^ 2 * (4 + 9 * a) * (A₀ * A ^ 2) * n * r * t := by unfold a; ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)

private theorem lpNorm_two (hf : MemLp f 2 Q[M]) : lpNorm f 2 Q[M] = √(∫ w in M.Q, f w ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  simp

private theorem control_sizes (h₁ : MemLp k.1 2 Q[M]) (h₂ : MemLp k.2 2 Q[M]) :
    Maj M 2 √(M.l2NormSq k) k.1 ∧ Maj M 2 √(M.l2NormSq k) k.2 := by
  unfold l2NormSq
  constructor
  · refine .of_memLp h₁ ((lpNorm_two h₁).trans_le (Real.sqrt_le_sqrt ?_))
    exact integral_mono h₁.integrable_sq (h₁.integrable_sq.add h₂.integrable_sq)
      fun w => le_add_of_nonneg_right (sq_nonneg _)
  · refine .of_memLp h₂ ((lpNorm_two h₂).trans_le (Real.sqrt_le_sqrt ?_))
    exact integral_mono h₂.integrable_sq (h₁.integrable_sq.add h₂.integrable_sq)
      fun w => le_add_of_nonneg_left (sq_nonneg _)

private theorem Response.sqrt_le (h : M.Response M.T x y z s) :
    √(∫ w in M.Q, (x w ^ 2 + y w ^ 2 + z w ^ 2)) ≤ s := by
  obtain ⟨hx, hy, hz, hs, -⟩ := h
  refine le_trans ?_ hs
  change _ ≤ lpNorm x 2 Q[M] + lpNorm y 2 Q[M] + lpNorm z 2 Q[M]
  have h1 := lpNorm_nonneg (f := x) (p := 2) (μ := Q[M])
  have h2 := lpNorm_nonneg (f := y) (p := 2) (μ := Q[M])
  have h3 := lpNorm_nonneg (f := z) (p := 2) (μ := Q[M])
  have sq {f : Field} (hf : MemLp f 2 Q[M]) : ∫ w in M.Q, f w ^ 2 = lpNorm f 2 Q[M] ^ 2 := by
    rw [lpNorm_two hf, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hi : Integrable (fun w => x w ^ 2 + y w ^ 2) Q[M] := hx.integrable_sq.add hy.integrable_sq
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [integral_add (μ := Q[M]) hi hz.integrable_sq,
    integral_add (μ := Q[M]) hx.integrable_sq hy.integrable_sq, sq hx, sq hy, sq hz]
  nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3]

end
end Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model

namespace WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted

open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- **Lipschitz dependence of the tumour linearized and bilinearized states on the control.**
Under `Model.Assumptions`, for every `R` there is `K` such that for controls `u, u' ∈ U_R` with
strong solutions, directions `h, k ∈ L^∞(Q)²`, linearized solutions `(η, ξ, θ)` at `u` and
`(η', ξ', θ')` at `u'` in the direction `k`, and bilinearized solutions `(ν, ψ, ρ)` at `u` and
`(ν', ψ', ρ')` at `u'` in the directions `h, k`:
`‖(η - η', ξ - ξ', θ - θ')‖_{L²(Q)³} ≤ K ‖u - u'‖_{L²(Q)²} ‖k‖_{L²(Q)²}` and
`‖(ν - ν', ψ - ψ', ρ - ρ')‖_{L²(Q)³} ≤ K ‖u - u'‖_{L²(Q)²} ‖h‖_{L²(Q)²} ‖k‖_{L²(Q)²}`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorems 4.5 and 4.9, (4.65)
and (4.104) (stated there in the norm of the space `𝒱` of (2.3), which bounds the `L²(Q)³`
norm). -/
public theorem derivatives_lipschitz (M : Model) (hM : M.Assumptions) (R : ℝ) :
    ∃ K : ℝ, ∀ u ∈ M.controlBall R, ∀ u' ∈ M.controlBall R, ∀ h k : Control,
      MemLp h.1 ⊤ (volume.restrict M.Q) → MemLp h.2 ⊤ (volume.restrict M.Q) →
      MemLp k.1 ⊤ (volume.restrict M.Q) → MemLp k.2 ⊤ (volume.restrict M.Q) →
      ∀ μb φb σb μb' φb' σb' : SpaceTime → ℝ, M.IsStateSolution u μb φb σb →
        M.IsStateSolution u' μb' φb' σb' →
      ∀ ηh ξh θh ηk ξk θk ηh' ξh' θh' ηk' ξk' θk' : SpaceTime → ℝ,
        M.IsLinearizedSolution u μb φb σb h ηh ξh θh →
        M.IsLinearizedSolution u μb φb σb k ηk ξk θk →
        M.IsLinearizedSolution u' μb' φb' σb' h ηh' ξh' θh' →
        M.IsLinearizedSolution u' μb' φb' σb' k ηk' ξk' θk' →
        √(∫ z in M.Q, ((ηk z - ηk' z) ^ 2 + (ξk z - ξk' z) ^ 2 + (θk z - θk' z) ^ 2)) ≤
            K * √(M.l2NormSq (u - u')) * √(M.l2NormSq k) ∧
        ∀ ν ψ ρ ν' ψ' ρ' : SpaceTime → ℝ,
          M.IsBilinearizedSolution u μb φb σb h k ηh ξh θh ηk ξk θk ν ψ ρ →
          M.IsBilinearizedSolution u' μb' φb' σb' h k ηh' ξh' θh' ηk' ξk' θk' ν' ψ' ρ' →
          √(∫ z in M.Q, ((ν z - ν' z) ^ 2 + (ψ z - ψ' z) ^ 2 + (ρ z - ρ' z) ^ 2)) ≤
            K * √(M.l2NormSq (u - u')) * √(M.l2NormSq h) * √(M.l2NormSq k) := by
  have := Model.finite_cylinder hM
  obtain ⟨K, H⟩ := Model.variations_lipschitz hM R
  refine ⟨K, fun u hu u' hu' h k h₁ h₂ k₁ k₂ μb φb σb μb' φb' σb' hy hy' ηh ξh θh ηk ξk θk ηh' ξh'
    θh' ηk' ξk' θk' lh lk lh' lk' => ?_⟩
  obtain ⟨hn₁, hn₂⟩ := Model.control_sizes (M := M) (k := u - u')
    ((hu.1.sub hu'.1).mono_exponent le_top) ((hu.2.1.sub hu'.2.1).mono_exponent le_top)
  obtain ⟨hh₁, hh₂⟩ := Model.control_sizes (h₁.mono_exponent le_top) (h₂.mono_exponent le_top)
  obtain ⟨hk₁, hk₂⟩ := Model.control_sizes (k₁.mono_exponent le_top) (k₂.mono_exponent le_top)
  obtain ⟨H₁, H₂⟩ := H u hu u' hu' h k _ _ _ hn₁ hn₂ hh₁ hh₂ hk₁ hk₂ μb φb σb μb' φb' σb' hy hy'
    _ _ _ _ _ _ _ _ _ _ _ _ lh lk lh' lk'
  exact ⟨H₁.sqrt_le, fun ν ψ ρ ν' ψ' ρ' b b' => (H₂ ν ψ ρ ν' ψ' ρ' b b').sqrt_le⟩

end WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted
