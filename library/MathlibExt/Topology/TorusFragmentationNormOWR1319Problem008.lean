/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Sheaf.Basic

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The fragmentation norm on `Diff₀` of the torus is unbounded

A diffeomorphism of the two-torus `Circle × Circle` is elementary if its support lies in an open
disc. This module defines elementary diffeomorphisms (`IsElementary`), smooth isotopy to the
identity (`IsIsotopicToId`), products of at most `C` elementary diffeomorphisms
(`IsProductOfElementary`) and the boundedness of the fragmentation norm
(`torusFragmentationBounded`), all in the namespace
`MathlibExt.Topology.TorusFragmentationNormOWR1319Problem008Wanted`, and proves that the
fragmentation norm is unbounded.

## Main results

* `torusFragmentationBounded_refuted`, in the same namespace: no constant `C` makes every
  diffeomorphism of the torus isotopic to the identity a product of at most `C` elementary
  diffeomorphisms.

## Proof

The proof works in the universal cover `ℝ × ℝ`, with homeomorphisms that commute with `ℤ²` acting
on lifts of simple closed curves of slope `(1, -1)`. The displacement of a curve that crosses a
strip in one of the three directions `(1, 0)`, `(0, 1)`, `(1, 1)` is well defined up to `2`, since
two paths that cross a strip in opposite orders meet. A wall is a strip, moved by a homeomorphism,
together with a threshold for this displacement. The maximal number of nested walls that separate
two curves and whose directions increase cyclically, minus the same number for the two curves
exchanged, is an invariant function of two curves that is additive up to `15`. An elementary
diffeomorphism has a lift that fixes one of the curves, so a product of `C` of them moves every
curve by at most `30 * C`, while products of shears with cyclically increasing directions move the
straight curve arbitrarily far.

Source: statement inherited from `WantedExt.Topology.TorusFragmentationNormOWR1319Problem008Wanted`
(UnsolvedMath record UM-30000540 (`OWR-1319-008`), dataset `ulamai/UnsolvedMath v1.8.0`,
CC BY 4.0); proof derived here (D. Burago, with S. Ivanov and L. Polterovich, "Quasi-norms on
groups of geometric origin",
Oberwolfach Reports 3 (2006), no. 33, 2022–2023 (not read; unverified);
J. Bowden, S. Hensel, and R. Webb, "Quasi-morphisms on surface diffeomorphism groups",
J. Amer. Math. Soc. 35 (2022), 211–231 (not read; unverified),
arXiv:1909.07164, Corollary 1.3 (not read; unverified)).
-/

@[expose] public section

namespace MathlibExt.Topology.TorusFragmentationNormOWR1319Problem008Wanted

open scoped Manifold ContDiff

/-- The model with corners of the two-torus `Circle × Circle`: the product of two copies of the
model `𝓡 1` of Mathlib's smooth circle. -/
noncomputable abbrev torusModel :=
  (𝓡 1).prod (𝓡 1)

/-- The open unit ball of `ℝ²`, an open subset and hence a smooth manifold modelled on `𝓡 2`. -/
noncomputable def unitBall : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- A diffeomorphism `h` of the torus is elementary (Burago-Ivanov-Polterovich, Definition 4;
Bowden-Hensel-Webb, Definition 2.3) if its support, the closure of `{x | h x ≠ x}`, lies in an
open subset `U` of the torus that is diffeomorphic to the open unit ball of `ℝ²` (a disc). -/
def IsElementary (h : Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞) :
    Prop :=
  ∃ U : TopologicalSpace.Opens (Circle × Circle),
    Nonempty (Diffeomorph torusModel (𝓡 2) U unitBall ∞) ∧
      closure {x | h x ≠ x} ⊆ (U : Set (Circle × Circle))

/-- A diffeomorphism `f` of the torus is (smoothly) isotopic to the identity: there is a smooth map
`H : ℝ × T² → T²` with `H (0, ·) = id`, `H (1, ·) = f` and every `H (t, ·)` a diffeomorphism. -/
def IsIsotopicToId (f : Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞) :
    Prop :=
  ∃ H : ℝ × (Circle × Circle) → Circle × Circle,
    ContMDiff (𝓘(ℝ).prod torusModel) torusModel ∞ H ∧ (∀ x, H (0, x) = x) ∧
      (∀ x, H (1, x) = f x) ∧
      ∀ t : ℝ, ∃ g : Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞,
        ∀ x, g x = H (t, x)

/-- `f` is a product `h₁ ∘ ⋯ ∘ h_k` of at most `C` elementary diffeomorphisms. -/
def IsProductOfElementary
    (f : Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞) (C : ℕ) : Prop :=
  ∃ l : List (Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞),
    l.length ≤ C ∧ (∀ h ∈ l, IsElementary h) ∧ (⇑f = (l.map (⇑)).foldr (· ∘ ·) id)

/-- The torus question of Burago, Ivanov and Polterovich: there is a constant `C` such that every
diffeomorphism of the two-torus isotopic to the identity is a product of at most `C` elementary
diffeomorphisms (diffeomorphisms supported in discs), i.e. the fragmentation norm is bounded on
`Diff₀(T²)`. -/
def torusFragmentationBounded : Prop :=
  ∃ C : ℕ, ∀ f : Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞,
    IsIsotopicToId f → IsProductOfElementary f C

open Set

/-! ### Two paths across a strip -/

/-- A continuous real function on `[0, 2]` starting at `0` whose sine is nonnegative ends at a
nonnegative value. -/
private lemma nonneg_of_sin_nonneg {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0)
    (hs : ∀ x ∈ Icc (0 : ℝ) 2, 0 ≤ Real.sin (g x)) : 0 ≤ g 2 := by
  by_contra! h
  have hw : max (g 2) (-1) ∈ Icc (g 2) (g 0) := ⟨le_max_left _ _, by rw [h0]; simp [h.le]⟩
  obtain ⟨x, hx, hxw⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2) hg.continuousOn hw
  have h1 := hs x hx
  rw [hxw] at h1
  have h2 : max (g 2) (-1) < 0 := max_lt h (by norm_num)
  have h3 : -Real.pi < max (g 2) (-1) :=
    lt_of_lt_of_le (by linarith [Real.two_le_pi]) (le_max_right _ _)
  linarith [Real.sin_neg_of_neg_of_neg_pi_lt h2 h3]

/-- A continuous nowhere zero map `D : ℝ² → ℂ` cannot have nonpositive imaginary part on the
left and top sides of the unit square and nonnegative imaginary part on the bottom and right
sides while `D (0, 0)` is a negative and `D (1, 1)` a positive real number. -/
private lemma no_square_map {D : ℝ × ℝ → ℂ} (hD : Continuous D) (h0 : ∀ p, D p ≠ 0)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, (D (0, t)).im ≤ 0) (ht : ∀ t ∈ Icc (0 : ℝ) 1, (D (t, 1)).im ≤ 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (D (t, 0)).im) (hr : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (D (1, t)).im)
    (h00 : (D (0, 0)).re < 0) (h11 : 0 < (D (1, 1)).re) : False := by
  obtain ⟨F, hF, hFD⟩ : ∃ F : ℝ × ℝ → ℂ, Continuous F ∧ ∀ p, Complex.exp (F p) = D p := by
    let D' : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨D p, h0 p⟩, by fun_prop⟩
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts D' (0, 0)
      (Complex.log (D (0, 0))) (Subtype.ext (Complex.exp_log (h0 _)))
    exact ⟨F, F.continuous, fun p => congrArg Subtype.val (congrFun hF p)⟩
  have him : ∀ p, (D p).im = Real.exp (F p).re * Real.sin (F p).im := fun p => by
    rw [← hFD, Complex.exp_im]
  have hre : ∀ p, (D p).re = Real.exp (F p).re * Real.cos (F p).im := fun p => by
    rw [← hFD, Complex.exp_re]
  set θ : ℝ := (F (0, 0)).im with hθ
  have hs0 : Real.sin θ = 0 := by
    have h1 := hl 0 (by simp)
    have h2 := hb 0 (by simp)
    have h3 : (D (0, 0)).im = 0 := le_antisymm h1 h2
    rw [him] at h3
    exact (mul_eq_zero.1 h3).resolve_left (Real.exp_pos _).ne'
  have hc0 : Real.cos θ = -1 := by
    have h1 : Real.cos θ < 0 := by
      rw [hre] at h00
      by_contra! h
      exact absurd (mul_nonneg (Real.exp_pos (F (0, 0)).re).le h) (not_le.2 h00)
    have h2 := Real.sin_sq_add_cos_sq θ
    rw [hs0] at h2
    nlinarith
  have hsin : ∀ p, Real.sin ((F p).im - θ) = -Real.sin (F p).im := fun p => by
    rw [Real.sin_sub, hs0, hc0]; ring
  have hcos : ∀ p, Real.cos ((F p).im - θ) = -Real.cos (F p).im := fun p => by
    rw [Real.cos_sub, hs0, hc0]; ring
  have hneg : ∀ p, (D p).im ≤ 0 → 0 ≤ Real.sin ((F p).im - θ) := fun p hp => by
    rw [hsin]
    by_contra! h
    rw [him] at hp
    nlinarith [mul_pos (Real.exp_pos (F p).re) (show 0 < Real.sin (F p).im by linarith)]
  have hpos : ∀ p, 0 ≤ (D p).im → 0 ≤ Real.sin (-((F p).im - θ)) := fun p hp => by
    rw [Real.sin_neg, hsin, neg_neg]
    by_contra! h
    rw [him] at hp
    nlinarith [mul_pos (Real.exp_pos (F p).re) (show 0 < -Real.sin (F p).im by linarith)]
  have hA : 0 ≤ (F (max 0 ((2 : ℝ) - 1), min 2 1)).im - θ := by
    refine nonneg_of_sin_nonneg (g := fun x => (F (max 0 (x - 1), min x 1)).im - θ)
      (by fun_prop) ?_ fun x hx => hneg _ ?_
    · simp [hθ]
    · rcases le_total x 1 with h | h
      · rw [max_eq_left (by linarith), min_eq_left h]
        exact hl x ⟨hx.1, h⟩
      · rw [max_eq_right (by linarith), min_eq_right h]
        exact ht _ ⟨by linarith, by linarith [hx.2]⟩
  have hB : 0 ≤ -((F (min 2 1, max 0 ((2 : ℝ) - 1))).im - θ) := by
    refine nonneg_of_sin_nonneg (g := fun x => -((F (min x 1, max 0 (x - 1))).im - θ))
      (by fun_prop) ?_ fun x hx => hpos _ ?_
    · simp [hθ]
    · rcases le_total x 1 with h | h
      · rw [max_eq_left (by linarith), min_eq_left h]
        exact hb x ⟨hx.1, h⟩
      · rw [max_eq_right (by linarith), min_eq_right h]
        exact hr _ ⟨by linarith, by linarith [hx.2]⟩
  norm_num at hA hB
  have hz : (F (1, 1)).im - θ = 0 := by linarith
  have h1 := hcos (1, 1)
  rw [hz, Real.cos_zero] at h1
  rw [hre] at h11
  nlinarith [Real.exp_pos (F (1, 1)).re]

/-- Two paths `P` and `Q` that cross the strip `0 ≤ y ≤ H` from bottom to top, and whose
endpoints appear in opposite orders on the two sides of the strip, meet. -/
private lemma strip_paths_meet {P Q : ℝ → ℝ × ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {a b c d H : ℝ} (hPa : (P a).2 = 0) (hPb : (P b).2 = H)
    (hPs : ∀ t ∈ uIcc a b, 0 ≤ (P t).2 ∧ (P t).2 ≤ H) (hQc : (Q c).2 = 0) (hQd : (Q d).2 = H)
    (hQs : ∀ t ∈ uIcc c d, 0 ≤ (Q t).2 ∧ (Q t).2 ≤ H) (h1 : (P a).1 < (Q c).1)
    (h2 : (Q d).1 < (P b).1) : ∃ σ ∈ uIcc a b, ∃ τ ∈ uIcc c d, P σ = Q τ := by
  by_contra! hne
  have hmem : ∀ a b x : ℝ, a + max 0 (min 1 x) * (b - a) ∈ uIcc a b := fun a b x => by
    have hx0 : 0 ≤ max 0 (min 1 x) := le_max_left _ _
    have hx1 : max 0 (min 1 x) ≤ 1 := by simp
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      constructor <;> nlinarith
    · rw [uIcc_of_ge h]
      constructor <;> nlinarith
  let D : ℝ × ℝ → ℂ := fun p =>
    ⟨(P (a + max 0 (min 1 p.1) * (b - a))).1 - (Q (c + max 0 (min 1 p.2) * (d - c))).1,
      (P (a + max 0 (min 1 p.1) * (b - a))).2 - (Q (c + max 0 (min 1 p.2) * (d - c))).2⟩
  have hD : Continuous D := by
    have h : D = fun p => (((P (a + max 0 (min 1 p.1) * (b - a))).1 -
        (Q (c + max 0 (min 1 p.2) * (d - c))).1 : ℝ) : ℂ) +
        (((P (a + max 0 (min 1 p.1) * (b - a))).2 -
        (Q (c + max 0 (min 1 p.2) * (d - c))).2 : ℝ) : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp [D]
    rw [h]
    fun_prop
  refine no_square_map hD (fun p hp => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => ?_) ?_ ?_
  · refine hne _ (hmem a b p.1) _ (hmem c d p.2) (Prod.ext ?_ ?_)
    · simpa [D, sub_eq_zero] using congrArg Complex.re hp
    · simpa [D, sub_eq_zero] using congrArg Complex.im hp
  · have := (hQs _ (hmem c d t)).1
    simpa [D, hPa] using this
  · have := (hPs _ (hmem a b t)).2
    simpa [D, hQd] using this
  · have := (hPs _ (hmem a b t)).1
    simpa [D, hQc] using this
  · have := (hQs _ (hmem c d t)).2
    simpa [D, hPb] using this
  · simpa [D] using h1
  · simpa [D] using h2

/-! ### The lattice, the three slopes and curves of slope `(1, -1)` -/

/-- The inclusion of the lattice `ℤ²` in the plane. -/
private def lat (n : ℤ × ℤ) : ℝ × ℝ := (n.1, n.2)

private lemma lat_add (m n : ℤ × ℤ) : lat (m + n) = lat m + lat n := by simp [lat]

private lemma lat_sub (m n : ℤ × ℤ) : lat (m - n) = lat m - lat n := by simp [lat]

private lemma lat_zero : lat 0 = 0 := by simp [lat]

private lemma lat_injective : Function.Injective lat := fun m n h => by
  simpa [lat, Prod.ext_iff] using h

/-- The linear form of index `s mod 3` vanishing on the direction `dir s`. -/
private noncomputable def ht (s : ℕ) (p : ℝ × ℝ) : ℝ :=
  if s % 3 = 0 then p.2 else if s % 3 = 1 then p.1 else p.1 - p.2

/-- The coordinate along the direction `dir s`. -/
private noncomputable def pos (s : ℕ) (p : ℝ × ℝ) : ℝ := if s % 3 = 0 then p.1 else p.2

/-- The three directions `(1, 0)`, `(0, 1)`, `(1, 1)`, indexed by `s mod 3`. -/
private def dir (s : ℕ) : ℤ × ℤ :=
  if s % 3 = 0 then (1, 0) else if s % 3 = 1 then (0, 1) else (1, 1)

/-- A lattice vector complementary to `dir s`. -/
private def tra (s : ℕ) : ℤ × ℤ := if s % 3 = 0 then (0, 1) else (1, 0)

/-- The integer values of `ht s` on the lattice. -/
private def hti (s : ℕ) (n : ℤ × ℤ) : ℤ :=
  if s % 3 = 0 then n.2 else if s % 3 = 1 then n.1 else n.1 - n.2

/-- The slope of the curves on which the maps act. -/
private def slo : ℤ × ℤ := (1, -1)

private lemma ht_add (s : ℕ) (p q : ℝ × ℝ) : ht s (p + q) = ht s p + ht s q := by
  unfold ht; split_ifs <;> simp; ring

private lemma ht_sub (s : ℕ) (p q : ℝ × ℝ) : ht s (p - q) = ht s p - ht s q := by
  unfold ht; split_ifs <;> simp; ring

private lemma ht_smul (s : ℕ) (c : ℝ) (p : ℝ × ℝ) : ht s (c • p) = c * ht s p := by
  unfold ht; split_ifs <;> simp; ring

private lemma ht_lat (s : ℕ) (n : ℤ × ℤ) : ht s (lat n) = hti s n := by
  unfold ht hti lat; split_ifs <;> simp

private lemma pos_add (s : ℕ) (p q : ℝ × ℝ) : pos s (p + q) = pos s p + pos s q := by
  unfold pos; split_ifs <;> simp

private lemma pos_smul (s : ℕ) (c : ℝ) (p : ℝ × ℝ) : pos s (c • p) = c * pos s p := by
  unfold pos; split_ifs <;> simp

private lemma continuous_ht (s : ℕ) : Continuous (ht s) := by
  unfold ht; split_ifs <;> fun_prop

private lemma continuous_pos (s : ℕ) : Continuous (pos s) := by
  unfold pos; split_ifs <;> fun_prop

private lemma ht_dir (s : ℕ) : ht s (lat (dir s)) = 0 := by
  unfold ht dir lat; split_ifs <;> simp

private lemma pos_dir (s : ℕ) : pos s (lat (dir s)) = 1 := by
  unfold pos dir lat; split_ifs <;> simp

private lemma ht_tra (s : ℕ) : ht s (lat (tra s)) = 1 := by
  unfold ht tra lat; split_ifs <;> simp

private lemma pos_tra (s : ℕ) : pos s (lat (tra s)) = 0 := by
  unfold pos tra lat; split_ifs <;> simp

private lemma eq_of_ht_pos (s : ℕ) {p q : ℝ × ℝ} (h1 : ht s p = ht s q) (h2 : pos s p = pos s q) :
    p = q := by
  unfold ht at h1
  unfold pos at h2
  split_ifs at h1 h2 <;> refine Prod.ext ?_ ?_ <;> linarith

private lemma hti_dir_ne {s j : ℕ} (h : s % 3 ≠ j % 3) :
    hti s (dir j) = 1 ∨ hti s (dir j) = -1 := by
  unfold hti dir
  split_ifs <;> first | (exfalso; omega) | simp

private lemma hti_slo (s : ℕ) : hti s slo = -1 ∨ hti s slo = 1 ∨ hti s slo = 2 := by
  unfold hti slo
  split_ifs <;> simp

/-! ### Crossings of a strip -/

/-- The path `P`, restricted to the parameters between `a` and `b`, crosses a strip
`k ≤ ht s ≤ k + 1/2`, with displacement `d` along the direction `dir s`. -/
private def Crosses (s : ℕ) (P : ℝ → ℝ × ℝ) (a b d : ℝ) : Prop :=
  ∃ k : ℤ, ht s (P a) = k ∧ ht s (P b) = k + 1 / 2 ∧
    (∀ t ∈ uIcc a b, (k : ℝ) ≤ ht s (P t) ∧ ht s (P t) ≤ k + 1 / 2) ∧
    pos s (P b) - pos s (P a) = d

/-- Two crossings of a strip whose displacements differ by more than `N` meet, after `N`
consecutive translations of one of them. -/
private lemma Crosses.meet {s : ℕ} {P Q : ℝ → ℝ × ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {a b d₁ c e d₂ : ℝ} (h1 : Crosses s P a b d₁) (h2 : Crosses s Q c e d₂) {N : ℕ}
    (hN : (N : ℝ) < |d₁ - d₂|) :
    ∃ κ : ℤ × ℤ, ∀ i : ℕ, i < N → ∃ σ ∈ uIcc a b, ∃ τ ∈ uIcc c e,
      P σ = Q τ + lat κ + (i : ℝ) • lat (dir s) := by
  obtain ⟨k, hPa, hPb, hPs, rfl⟩ := h1
  obtain ⟨l, hQc, hQe, hQs, rfl⟩ := h2
  have key : ∀ n : ℤ, ((pos s (P a) < pos s (Q c) + n ∧ pos s (Q e) + n < pos s (P b)) ∨
      (pos s (Q c) + n < pos s (P a) ∧ pos s (P b) < pos s (Q e) + n)) →
      ∃ σ ∈ uIcc a b, ∃ τ ∈ uIcc c e,
        P σ = Q τ + ((k - l : ℤ) : ℝ) • lat (tra s) + (n : ℝ) • lat (dir s) := by
    intro n hn
    let P' : ℝ → ℝ × ℝ := fun t => (pos s (P t), ht s (P t) - k)
    let Q' : ℝ → ℝ × ℝ := fun t => (pos s (Q t) + n, ht s (Q t) - l)
    have hP' : Continuous P' := ((continuous_pos s).comp hP).prodMk
      (((continuous_ht s).comp hP).sub continuous_const)
    have hQ' : Continuous Q' := (((continuous_pos s).comp hQ).add continuous_const).prodMk
      (((continuous_ht s).comp hQ).sub continuous_const)
    have hfin : ∀ σ τ, P' σ = Q' τ →
        P σ = Q τ + ((k - l : ℤ) : ℝ) • lat (tra s) + (n : ℝ) • lat (dir s) := by
      intro σ τ h
      have h3 : pos s (P σ) = pos s (Q τ) + n := congrArg Prod.fst h
      have h4 : ht s (P σ) - k = ht s (Q τ) - l := congrArg Prod.snd h
      refine eq_of_ht_pos s ?_ ?_
      · rw [ht_add, ht_add, ht_smul, ht_smul, ht_tra, ht_dir]
        push_cast
        linarith
      · rw [pos_add, pos_add, pos_smul, pos_smul, pos_tra, pos_dir]
        linarith
    have hPs' : ∀ t ∈ uIcc a b, 0 ≤ (P' t).2 ∧ (P' t).2 ≤ 1 / 2 := fun t ht => by
      have := hPs t ht
      constructor <;> simp only [P'] <;> linarith
    have hQs' : ∀ t ∈ uIcc c e, 0 ≤ (Q' t).2 ∧ (Q' t).2 ≤ 1 / 2 := fun t ht => by
      have := hQs t ht
      constructor <;> simp only [Q'] <;> linarith
    rcases hn with hn | hn
    · obtain ⟨σ, hσ, τ, hτ, h⟩ := strip_paths_meet hP' hQ' (H := 1 / 2) (by simp [P', hPa])
        (by simp only [P', hPb]; ring) hPs' (by simp [Q', hQc]) (by simp only [Q', hQe]; ring)
        hQs' hn.1 hn.2
      exact ⟨σ, hσ, τ, hτ, hfin σ τ h⟩
    · obtain ⟨τ, hτ, σ, hσ, h⟩ := strip_paths_meet hQ' hP' (H := 1 / 2) (by simp [Q', hQc])
        (by simp only [Q', hQe]; ring) hQs' (by simp [P', hPa]) (by simp only [P', hPb]; ring)
        hPs' hn.1 hn.2
      exact ⟨σ, hσ, τ, hτ, hfin σ τ h.symm⟩
  have hred : ∀ n₀ : ℤ, (∀ i : ℕ, i < N → ((pos s (P a) < pos s (Q c) + ((n₀ + i : ℤ) : ℝ) ∧
      pos s (Q e) + ((n₀ + i : ℤ) : ℝ) < pos s (P b)) ∨
      (pos s (Q c) + ((n₀ + i : ℤ) : ℝ) < pos s (P a) ∧
        pos s (P b) < pos s (Q e) + ((n₀ + i : ℤ) : ℝ)))) →
      ∃ κ : ℤ × ℤ, ∀ i : ℕ, i < N → ∃ σ ∈ uIcc a b, ∃ τ ∈ uIcc c e,
        P σ = Q τ + lat κ + (i : ℝ) • lat (dir s) := by
    intro n₀ hn₀
    refine ⟨(k - l) • tra s + n₀ • dir s, fun i hi => ?_⟩
    obtain ⟨σ, hσ, τ, hτ, h⟩ := key (n₀ + i) (hn₀ i hi)
    refine ⟨σ, hσ, τ, hτ, h.trans ?_⟩
    simp only [lat]
    ext <;> simp <;> ring
  rcases lt_abs.1 hN with h | h
  · refine hred (⌊pos s (P a) - pos s (Q c)⌋ + 1) fun i hi => Or.inl ?_
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have h3 := Int.lt_floor_add_one (pos s (P a) - pos s (Q c))
    have h4 := Int.floor_le (pos s (P a) - pos s (Q c))
    have h5 : (0 : ℝ) ≤ i := i.cast_nonneg
    push_cast
    constructor <;> linarith
  · refine hred (⌊pos s (P b) - pos s (Q e)⌋ + 1) fun i hi => Or.inr ?_
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have h3 := Int.lt_floor_add_one (pos s (P b) - pos s (Q e))
    have h4 := Int.floor_le (pos s (P b) - pos s (Q e))
    have h5 : (0 : ℝ) ≤ i := i.cast_nonneg
    push_cast
    constructor <;> linarith

/-- Between a point where a continuous function is at most `lo` and one where it is at least `hi`,
it goes from `lo` to `hi` staying between these two values. -/
private lemma exists_rise {f : ℝ → ℝ} (hf : Continuous f) {a b lo hi : ℝ} (ha : f a ≤ lo)
    (hlh : lo ≤ hi) (hb : hi ≤ f b) : ∃ a' ∈ uIcc a b, ∃ b' ∈ uIcc a b, f a' = lo ∧ f b' = hi ∧
      ∀ t ∈ uIcc a' b', lo ≤ f t ∧ f t ≤ hi := by
  have main : ∀ {g : ℝ → ℝ}, Continuous g → ∀ {a b : ℝ}, a ≤ b → g a ≤ lo → hi ≤ g b →
      ∃ a' ∈ Icc a b, ∃ b' ∈ Icc a b, a' ≤ b' ∧ g a' = lo ∧ g b' = hi ∧
        ∀ t ∈ Icc a' b', lo ≤ g t ∧ g t ≤ hi := by
    intro g hg a b hab ha hb
    have hS : IsCompact (Icc a b ∩ g ⁻¹' {hi}) :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
    obtain ⟨x, hx, hxh⟩ := intermediate_value_Icc hab hg.continuousOn ⟨ha.trans hlh, hb⟩
    obtain ⟨b', ⟨hb'1, hb'2⟩, hb'3⟩ := hS.exists_isLeast ⟨x, hx, hxh⟩
    have hT : IsCompact (Icc a b' ∩ g ⁻¹' {lo}) :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
    obtain ⟨y, hy, hyl⟩ := intermediate_value_Icc hb'1.1 hg.continuousOn
      ⟨ha, hlh.trans (le_of_eq hb'2.symm)⟩
    obtain ⟨a', ⟨ha'1, ha'2⟩, ha'3⟩ := hT.exists_isGreatest ⟨y, hy, hyl⟩
    refine ⟨a', ⟨ha'1.1, ha'1.2.trans hb'1.2⟩, b', hb'1, ha'1.2, ha'2, hb'2, fun t ht => ?_⟩
    constructor
    · by_contra! h
      obtain ⟨z, hz, hzl⟩ := intermediate_value_Icc ht.2 hg.continuousOn
        ⟨h.le, hlh.trans (le_of_eq hb'2.symm)⟩
      have h1 : z ≤ a' := ha'3 ⟨⟨ha'1.1.trans (ht.1.trans hz.1), hz.2⟩, hzl⟩
      have h2 : t = a' := le_antisymm (hz.1.trans h1) ht.1
      rw [h2] at h
      exact absurd ha'2 h.ne
    · by_contra! h
      obtain ⟨z, hz, hzl⟩ := intermediate_value_Icc (ha'1.1.trans ht.1) hg.continuousOn
        ⟨ha.trans hlh, h.le⟩
      have h1 : b' ≤ z := hb'3 ⟨⟨hz.1, hz.2.trans (ht.2.trans hb'1.2)⟩, hzl⟩
      have h2 : t = b' := le_antisymm ht.2 (h1.trans hz.2)
      rw [h2] at h
      exact absurd hb'2 h.ne'
  rcases le_total a b with hab | hab
  · obtain ⟨a', ha', b', hb', h1, h2, h3, h4⟩ := main hf hab ha hb
    refine ⟨a', by rwa [uIcc_of_le hab], b', by rwa [uIcc_of_le hab], h2, h3, ?_⟩
    rwa [uIcc_of_le h1]
  · obtain ⟨a', ha', b', hb', h1, h2, h3, h4⟩ := main (g := fun x => f (-x))
      (hf.comp continuous_neg) (neg_le_neg hab) (by simpa using ha) (by simpa using hb)
    refine ⟨-a', ?_, -b', ?_, h2, h3, fun t ht => ?_⟩
    · rw [uIcc_of_ge hab]; constructor <;> linarith [ha'.1, ha'.2]
    · rw [uIcc_of_ge hab]; constructor <;> linarith [hb'.1, hb'.2]
    · rw [uIcc_of_ge (neg_le_neg h1)] at ht
      have := h4 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa using this

/-! ### Curves and maps commuting with the lattice -/

/-- A homeomorphism of the plane that commutes with the translations by `ℤ²`. -/
private def Equi (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) : Prop := ∀ p n, Φ (p + lat n) = Φ p + lat n

private lemma Equi.symm {Φ : ℝ × ℝ ≃ₜ ℝ × ℝ} (h : Equi Φ) : Equi Φ.symm := fun p n => by
  apply Φ.injective
  rw [h, Φ.apply_symm_apply, Φ.apply_symm_apply]

private lemma Equi.trans {Φ Ψ : ℝ × ℝ ≃ₜ ℝ × ℝ} (h : Equi Φ) (h' : Equi Ψ) :
    Equi (Φ.trans Ψ) := fun p n => by
  simp only [Homeomorph.trans_apply, h p n, h' _ n]

/-- A lift to the plane of a simple closed curve of the torus of slope `slo = (1, -1)`. -/
private structure IsCurve (z : ℝ → ℝ × ℝ) : Prop where
  cont : Continuous z
  per : ∀ t, z (t + 1) = z t + lat slo
  simple : ∀ s t n, z s = z t + lat n → ∃ m : ℤ, s = t + m

private lemma IsCurve.comp {Φ : ℝ × ℝ ≃ₜ ℝ × ℝ} (h : Equi Φ) {z : ℝ → ℝ × ℝ} (hz : IsCurve z) :
    IsCurve (Φ ∘ z) where
  cont := Φ.continuous.comp hz.cont
  per t := by simp only [Function.comp_apply, hz.per, h _ _]
  simple s t n hst := by
    refine hz.simple s t n (Φ.injective ?_)
    simpa only [Function.comp_apply, h _ _] using hst

private lemma per_int {P : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (h : ∀ t, P (t + 1) = P t + lat w) (m : ℤ)
    (t : ℝ) : P (t + m) = P t + lat (m • w) := by
  induction m using Int.induction_on with
  | zero => simp [lat]
  | succ i ih =>
    have h1 := h (t + (i : ℤ))
    rw [ih] at h1
    have h2 : t + ((i : ℤ) + 1 : ℤ) = t + (i : ℤ) + 1 := by push_cast; ring
    rw [h2, h1, add_assoc, ← lat_add]
    congr 2
    rw [add_smul, one_smul]
  | pred i ih =>
    have h1 := h (t + ((-i - 1 : ℤ) : ℝ))
    have h2 : t + ((-i - 1 : ℤ) : ℝ) + 1 = t + (-i : ℤ) := by push_cast; ring
    rw [h2, ih] at h1
    have h3 : P (t + ((-i - 1 : ℤ) : ℝ)) = P t + (lat ((-i : ℤ) • w) - lat w) := by
      rw [← add_sub_assoc, h1, add_sub_cancel_right]
    rw [h3, ← lat_sub, sub_smul, one_smul]

/-- A path that is periodic up to a lattice vector transverse to `dir s` crosses the strip of
index `s` within a parameter interval of length at most one. -/
private lemma exists_crosses {P : ℝ → ℝ × ℝ} (hP : Continuous P) {w : ℤ × ℤ}
    (h : ∀ t, P (t + 1) = P t + lat w) {s : ℕ} (hw : hti s w ≠ 0) :
    ∃ a b d, |b - a| ≤ 1 ∧ Crosses s P a b d := by
  have hu : Continuous fun t => ht s (P t) := (continuous_ht s).comp hP
  have hu1 : ∀ t, ht s (P (t + 1)) = ht s (P t) + hti s w := fun t => by
    rw [h, ht_add, ht_lat]
  have fin : ∀ x y : ℝ, |y - x| = 1 → ∀ k : ℤ, ht s (P x) ≤ k → (k : ℝ) + 1 / 2 ≤ ht s (P y) →
      ∃ a b d, |b - a| ≤ 1 ∧ Crosses s P a b d := by
    intro x y hxy k hx hy
    obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := exists_rise hu hx (by linarith) hy
    refine ⟨a, b, _, ?_, k, h1, h2, h3, rfl⟩
    rw [← hxy]
    exact abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc ha hb)
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have h2 : (hti s w : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    obtain ⟨t, -, hte⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hu.continuousOn
      (show ((⌊ht s (P 0)⌋ : ℤ) : ℝ) ∈ Icc (ht s (P 1)) (ht s (P 0)) from
        ⟨by have := hu1 0; rw [zero_add] at this
            linarith [Int.lt_floor_add_one (ht s (P 0))], Int.floor_le _⟩)
    simp only at hte
    refine fin (t + 1) t (by simp) (⌊ht s (P 0)⌋ - 1) ?_ ?_
    · rw [hu1, hte]; push_cast; linarith
    · rw [hte]; push_cast; linarith
  · have h2 : (1 : ℝ) ≤ hti s w := by exact_mod_cast hpos
    obtain ⟨t, -, hte⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hu.continuousOn
      (show ((⌈ht s (P 0)⌉ : ℤ) : ℝ) ∈ Icc (ht s (P 0)) (ht s (P 1)) from
        ⟨Int.le_ceil _, by have := hu1 0; rw [zero_add] at this
                           linarith [Int.ceil_lt_add_one (ht s (P 0))]⟩)
    simp only at hte
    refine fin t (t + 1) (by simp) ⌈ht s (P 0)⌉ (le_of_eq hte) ?_
    rw [hu1, hte]; linarith

/-- For a path satisfying `P (t + 1) = P t + lat w` with nonzero transverse drift
`hti s w ≠ 0`, the parameter interval of a crossing contains no two points differing by a
nonzero integer. -/
private lemma Crosses.eq_zero_of_add {s : ℕ} {P : ℝ → ℝ × ℝ} {a b d : ℝ} (hc : Crosses s P a b d)
    {w : ℤ × ℤ} (h : ∀ t, P (t + 1) = P t + lat w) (hw : hti s w ≠ 0) {σ τ : ℝ} {m : ℤ}
    (hσ : σ ∈ uIcc a b) (hτ : τ ∈ uIcc a b) (hm : σ = τ + m) : m = 0 := by
  by_contra hne
  obtain ⟨k, -, -, h3, -⟩ := hc
  have h1 := h3 σ hσ
  have h2 := h3 τ hτ
  rw [hm, per_int h, ht_add, ht_lat] at h1
  have h4 : hti s (m • w) = m * hti s w := by
    unfold hti; split_ifs <;> simp; ring
  have h5 : 1 ≤ |m * hti s w| := Int.one_le_abs (mul_ne_zero hne hw)
  rw [h4] at h1
  have h6 : (1 : ℝ) ≤ |((m * hti s w : ℤ) : ℝ)| := by exact_mod_cast h5
  have h7 : |((m * hti s w : ℤ) : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [h1.1, h2.2],
    by linarith [h1.2, h2.1]⟩
  linarith

/-- Crossings of a strip by the images of two curves under an equivariant homeomorphism. -/
private lemma meet_equi {Φ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΦ : Equi Φ) {z y : ℝ → ℝ × ℝ} (hz : Continuous z)
    (hy : Continuous y) {s : ℕ} {a b d₁ c e d₂ : ℝ} (h1 : Crosses s (Φ ∘ z) a b d₁)
    (h2 : Crosses s (Φ ∘ y) c e d₂) {N : ℕ} (hN : (N : ℝ) < |d₁ - d₂|) :
    ∃ κ : ℤ × ℤ, ∀ i : ℕ, i < N → ∃ σ ∈ uIcc a b, ∃ τ ∈ uIcc c e,
      z σ = y τ + lat (κ + (i : ℤ) • dir s) := by
  obtain ⟨κ, hκ⟩ := h1.meet (Φ.continuous.comp hz) (Φ.continuous.comp hy) h2 hN
  refine ⟨κ, fun i hi => ?_⟩
  obtain ⟨σ, hσ, τ, hτ, h⟩ := hκ i hi
  refine ⟨σ, hσ, τ, hτ, Φ.injective ?_⟩
  rw [hΦ, lat_add, ← add_assoc]
  refine h.trans (congrArg _ ?_)
  simp [lat]

/-- Two crossings of a strip by the same simple curve have displacements differing by at most
two. -/
private lemma disp_near {Φ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΦ : Equi Φ) {z : ℝ → ℝ × ℝ} (hz : IsCurve z)
    {s : ℕ} {a b d₁ c e d₂ : ℝ} (h1 : Crosses s (Φ ∘ z) a b d₁)
    (h2 : Crosses s (Φ ∘ z) c e d₂) : |d₁ - d₂| ≤ 2 := by
  by_contra! h
  obtain ⟨κ, hκ⟩ := meet_equi hΦ hz.cont hz.cont h1 h2 (N := 2) (by exact_mod_cast h)
  have key : ∀ i : ℕ, i < 2 → ∃ m : ℤ, κ + (i : ℤ) • dir s = m • slo := fun i hi => by
    obtain ⟨σ, -, τ, -, h3⟩ := hκ i hi
    obtain ⟨m, hm⟩ := hz.simple _ _ _ h3
    refine ⟨m, lat_injective ?_⟩
    rw [hm, per_int hz.per] at h3
    exact (add_left_cancel h3).symm
  obtain ⟨m₀, h3⟩ := key 0 (by norm_num)
  obtain ⟨m₁, h4⟩ := key 1 (by norm_num)
  have h5 : dir s = (m₁ - m₀) • slo := by
    rw [sub_smul, ← h3, ← h4]; simp
  have h6 := congrArg Prod.fst h5
  have h7 := congrArg Prod.snd h5
  unfold dir slo at h6 h7
  split_ifs at h6 h7 <;> simp at h6 h7 <;> omega

/-- The curve at height `lev` in the strip coordinates of index `s` given by `Φ`. -/
private noncomputable def core (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (s : ℕ) (lev τ : ℝ) : ℝ × ℝ :=
  Φ.symm (τ • lat (dir s) + lev • lat (tra s))

private lemma continuous_core (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (s : ℕ) (lev : ℝ) :
    Continuous (core Φ s lev) := by
  unfold core
  fun_prop

private lemma core_per {Φ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΦ : Equi Φ) (s : ℕ) (lev τ : ℝ) :
    core Φ s lev (τ + 1) = core Φ s lev τ + lat (dir s) := by
  unfold core
  rw [← hΦ.symm]
  congr 1
  rw [add_smul, one_smul]
  abel

private lemma ht_core (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (s : ℕ) (lev τ : ℝ) :
    ht s (Φ (core Φ s lev τ)) = lev := by
  unfold core
  rw [Φ.apply_symm_apply, ht_add, ht_smul, ht_smul, ht_dir, ht_tra]
  ring

/-- A crossing of the strip of index `s` whose displacement is far from that of the core of a
strip of index `j` with `s % 3 ≠ j % 3` passes through many consecutive integer heights of it. -/
private lemma levels {Φ Ψ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΦ : Equi Φ) (hΨ : Equi Ψ) {s j : ℕ}
    (hsj : s % 3 ≠ j % 3) {z : ℝ → ℝ × ℝ} (hz : Continuous z) {a b d c e β : ℝ}
    (h1 : Crosses s (Φ ∘ z) a b d) (h2 : Crosses s (Φ ∘ core Ψ j 0) c e β) {N : ℕ}
    (hN : ((N + 1 : ℕ) : ℝ) < |d - β|) :
    ∃ k : ℤ, ∃ x ∈ uIcc a b, ∃ y ∈ uIcc a b, ht j (Ψ (z x)) = k ∧ ht j (Ψ (z y)) = k + N := by
  obtain ⟨κ, hκ⟩ := meet_equi hΦ hz (continuous_core Ψ j 0) h1 h2 hN
  obtain ⟨x, hx, τ, -, h3⟩ := hκ 0 (by omega)
  obtain ⟨y, hy, τ', -, h4⟩ := hκ N (by omega)
  have key : ∀ (n : ℤ × ℤ) (x τ : ℝ), z x = core Ψ j 0 τ + lat n → ht j (Ψ (z x)) = hti j n := by
    intro n x τ h
    rw [h, hΨ, ht_add, ht_core, ht_lat, zero_add]
  have h5 := key _ _ _ h3
  have h6 := key _ _ _ h4
  have hlin : ∀ i : ℤ, hti j (κ + i • dir s) = hti j κ + i * hti j (dir s) := fun i => by
    unfold hti; split_ifs <;> simp; ring
  rw [hlin] at h5 h6
  rcases hti_dir_ne (Ne.symm hsj) with h | h
  · rw [h] at h5 h6
    refine ⟨hti j κ, x, hx, y, hy, ?_, ?_⟩
    · rw [h5]; simp
    · rw [h6]; push_cast; ring
  · rw [h] at h5 h6
    refine ⟨hti j κ - N, y, hy, x, hx, ?_, ?_⟩
    · rw [h6]; push_cast; ring
    · rw [h5]; push_cast; ring

/-- A crossing of strip `s` whose displacement is far from that of the core of strip `j`
(with `s % 3 ≠ j % 3`) contains a crossing of strip `j`. -/
private lemma extract {Φ Ψ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΦ : Equi Φ) (hΨ : Equi Ψ) {s j : ℕ}
    (hsj : s % 3 ≠ j % 3) {z : ℝ → ℝ × ℝ} (hz : Continuous z) {a b d c e β : ℝ}
    (h1 : Crosses s (Φ ∘ z) a b d) (h2 : Crosses s (Φ ∘ core Ψ j 0) c e β)
    (hN : 2 < |d - β|) :
    ∃ a' ∈ uIcc a b, ∃ b' ∈ uIcc a b, ∃ d', Crosses j (Ψ ∘ z) a' b' d' := by
  obtain ⟨k, x, hx, y, hy, h3, h4⟩ := levels hΦ hΨ hsj hz h1 h2 (N := 1) (by exact_mod_cast hN)
  have hu : Continuous fun t => ht j ((Ψ ∘ z) t) :=
    (continuous_ht j).comp (Ψ.continuous.comp hz)
  obtain ⟨a', ha', b', hb', h5, h6, h7⟩ := exists_rise hu (a := x) (b := y) (lo := k)
    (hi := k + 1 / 2) (le_of_eq h3) (by linarith)
    (by simp only [Function.comp_apply, h4]; push_cast; linarith)
  have hsub := uIcc_subset_uIcc hx hy
  exact ⟨a', hsub ha', b', hsub hb', _, k, h5, h6, h7, rfl⟩

/-- Two disjoint subintervals: one of them has at most half of the length. -/
private lemma half_length {a b a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ ∈ uIcc a b) (h2 : b₁ ∈ uIcc a b)
    (h3 : a₂ ∈ uIcc a b) (h4 : b₂ ∈ uIcc a b) (h : ∀ t ∈ uIcc a₁ b₁, t ∉ uIcc a₂ b₂) :
    |b₁ - a₁| ≤ |b - a| / 2 ∨ |b₂ - a₂| ≤ |b - a| / 2 := by
  rw [← max_sub_min_eq_abs, ← max_sub_min_eq_abs, ← max_sub_min_eq_abs]
  have h5 := h _ (⟨le_rfl, min_le_max⟩ : min a₁ b₁ ∈ uIcc a₁ b₁)
  have h6 : min a₂ b₂ ∉ uIcc a₁ b₁ := fun h' => h _ h' ⟨le_rfl, min_le_max⟩
  have h7 : min a b ≤ min a₁ b₁ := le_min h1.1 h2.1
  have h8 : min a b ≤ min a₂ b₂ := le_min h3.1 h4.1
  have h9 : max a₁ b₁ ≤ max a b := max_le h1.2 h2.2
  have h10 : max a₂ b₂ ≤ max a b := max_le h3.2 h4.2
  simp only [uIcc, mem_Icc, not_and, not_le] at h5 h6
  by_contra! hcon
  rcases le_total (min a₁ b₁) (min a₂ b₂) with h11 | h11
  · linarith [h6 h11, hcon.1, hcon.2]
  · linarith [h5 h11, hcon.1, hcon.2]

/-- A crossing of strip `s` whose displacement differs by more than `3` from that of the core
of strip `j` (with `s % 3 ≠ j % 3`) yields a crossing of strip `j` of parameter length at most
half as long. -/
private lemma extract_half {Φ Ψ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΦ : Equi Φ) (hΨ : Equi Ψ) {s j : ℕ}
    (hsj : s % 3 ≠ j % 3) {z : ℝ → ℝ × ℝ} (hz : Continuous z) {a b d c e β : ℝ}
    (h1 : Crosses s (Φ ∘ z) a b d) (h2 : Crosses s (Φ ∘ core Ψ j 0) c e β)
    (hN : 3 < |d - β|) :
    ∃ a' b' d', |b' - a'| ≤ |b - a| / 2 ∧ Crosses j (Ψ ∘ z) a' b' d' := by
  obtain ⟨k, x, hx, y, hy, h3, h4⟩ := levels hΦ hΨ hsj hz h1 h2 (N := 2) (by exact_mod_cast hN)
  have hu : Continuous fun t => ht j ((Ψ ∘ z) t) :=
    (continuous_ht j).comp (Ψ.continuous.comp hz)
  have h3' : ht j ((Ψ ∘ z) x) = k := h3
  have h4' : ht j ((Ψ ∘ z) y) = k + 2 := h4
  obtain ⟨a₁, ha₁, b₁, hb₁, h5, h6, h7⟩ := exists_rise hu (a := x) (b := y) (lo := k)
    (hi := k + 1 / 2) (le_of_eq h3') (by linarith) (by rw [h4']; linarith)
  obtain ⟨a₂, ha₂, b₂, hb₂, h8, h9, h10⟩ := exists_rise hu (a := x) (b := y)
    (lo := ((k + 1 : ℤ) : ℝ)) (hi := ((k + 1 : ℤ) : ℝ) + 1 / 2)
    (by rw [h3']; push_cast; linarith) (by linarith) (by rw [h4']; push_cast; linarith)
  have hsub := uIcc_subset_uIcc hx hy
  rcases half_length (hsub ha₁) (hsub hb₁) (hsub ha₂) (hsub hb₂) (fun t ht₁ ht₂ => by
    have h11 := (h7 t ht₁).2
    have h12 := (h10 t ht₂).1
    push_cast at h12
    linarith) with h | h
  · exact ⟨a₁, b₁, _, h, k, h5, h6, h7, rfl⟩
  · exact ⟨a₂, b₂, _, h, k + 1, h8, h9, h10, rfl⟩

/-- For two strips of different residues modulo three, every curve crosses the first like the core
of the second one, or crosses the second one like the core of the first one. -/
private lemma near_or_near {Φ Ψ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΦ : Equi Φ) (hΨ : Equi Ψ) {s j : ℕ}
    (hsj : s % 3 ≠ j % 3) {c e β c' e' α : ℝ} (h1 : Crosses s (Φ ∘ core Ψ j 0) c e β)
    (h2 : Crosses j (Ψ ∘ core Φ s (3 / 4)) c' e' α) {z : ℝ → ℝ × ℝ} (hz : IsCurve z) :
    (∀ a b d, Crosses s (Φ ∘ z) a b d → |d - β| ≤ 2) ∨
      ∀ a b d, Crosses j (Ψ ∘ z) a b d → |d - α| ≤ 3 := by
  by_contra! hcon
  obtain ⟨⟨a, b, d, h3, h4⟩, a₂, b₂, d₂, h5, h6⟩ := hcon
  obtain ⟨a', ha', b', hb', d', h7⟩ := extract hΦ hΨ hsj hz.cont h3 h1 h4
  have h8 := disp_near hΨ hz h7 h5
  have h9 : ((1 : ℕ) : ℝ) < |d' - α| := by
    have := abs_sub_le d₂ d' α
    rw [abs_sub_comm d₂ d'] at this
    push_cast
    linarith
  obtain ⟨κ, hκ⟩ := meet_equi hΨ hz.cont (continuous_core Φ s (3 / 4)) h7 h2 h9
  obtain ⟨σ, hσ, τ, -, h10⟩ := hκ 0 (by norm_num)
  obtain ⟨k, -, -, h11, -⟩ := h3
  have h12 := h11 σ (uIcc_subset_uIcc ha' hb' hσ)
  simp only [Function.comp_apply, h10, hΦ _ _, ht_add, ht_core, ht_lat] at h12
  generalize hti s (κ + ((0 : ℕ) : ℤ) • dir j) = l at h12
  have h13 : k < l + 1 := by
    have : (k : ℝ) < l + 1 := by linarith [h12.1]
    exact_mod_cast this
  have h14 : l < k := by
    have : (l : ℝ) < k := by linarith [h12.2]
    exact_mod_cast this
  omega

/-! ### Walls and chains of walls -/

/-- A wall: an equivariant homeomorphism, the index of a strip, and a threshold for the
displacement of the crossings of that strip. -/
private structure Wall where
  Φ : ℝ × ℝ ≃ₜ ℝ × ℝ
  equi : Equi Φ
  s : ℕ
  t : ℝ

/-- The curve `z` has a crossing of displacement at most the threshold. -/
private def Wall.lo (W : Wall) (z : ℝ → ℝ × ℝ) : Prop :=
  ∃ a b d, Crosses W.s (W.Φ ∘ z) a b d ∧ d ≤ W.t

/-- The curve `z` has a crossing of displacement at least the threshold plus `20`. -/
private def Wall.hi (W : Wall) (z : ℝ → ℝ × ℝ) : Prop :=
  ∃ a b d, Crosses W.s (W.Φ ∘ z) a b d ∧ W.t + 20 ≤ d

/-- Every curve is beyond the first wall or before the second one. -/
private def Wall.Lt (W V : Wall) : Prop := ∀ z, IsCurve z → W.hi z ∨ V.lo z

private lemma Wall.le_of_lo {W : Wall} {z : ℝ → ℝ × ℝ} (hz : IsCurve z) (h : W.lo z) {a b d : ℝ}
    (hc : Crosses W.s (W.Φ ∘ z) a b d) : d ≤ W.t + 2 := by
  obtain ⟨a', b', d', h1, h2⟩ := h
  linarith [(abs_le.1 (disp_near W.equi hz hc h1)).2]

private lemma Wall.le_of_hi {W : Wall} {z : ℝ → ℝ × ℝ} (hz : IsCurve z) (h : W.hi z) {a b d : ℝ}
    (hc : Crosses W.s (W.Φ ∘ z) a b d) : W.t + 18 ≤ d := by
  obtain ⟨a', b', d', h1, h2⟩ := h
  linarith [(abs_le.1 (disp_near W.equi hz hc h1)).1]

private lemma Wall.not_lo_and_hi {W : Wall} {z : ℝ → ℝ × ℝ} (hz : IsCurve z) (h : W.lo z)
    (h' : W.hi z) : False := by
  obtain ⟨a', b', d', h1, h2⟩ := h'
  linarith [W.le_of_lo hz h h1]

private lemma hti_slo_ne (s : ℕ) : hti s slo ≠ 0 := by
  rcases hti_slo s with h | h | h <;> rw [h] <;> decide

private lemma IsCurve.exists_crosses {z : ℝ → ℝ × ℝ} (hz : IsCurve z) {Φ : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hΦ : Equi Φ) (s : ℕ) : ∃ a b d, |b - a| ≤ 1 ∧ Crosses s (Φ ∘ z) a b d :=
  MathlibExt.Topology.TorusFragmentationNormOWR1319Problem008Wanted.exists_crosses
    (hz.comp hΦ).cont (hz.comp hΦ).per (hti_slo_ne s)

private lemma ht_add_dir (s : ℕ) (p : ℝ × ℝ) (c : ℝ) : ht s (p + c • lat (dir s)) = ht s p := by
  rw [ht_add, ht_smul, ht_dir, mul_zero, add_zero]

/-- The shear along `dir s` by `u * sin (π * ht s p) ^ 2`. -/
private noncomputable def shr (s : ℕ) (u : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := p + (u * Real.sin (Real.pi * ht s p) ^ 2) • lat (dir s)
  invFun p := p + (-u * Real.sin (Real.pi * ht s p) ^ 2) • lat (dir s)
  left_inv p := by
    beta_reduce
    rw [ht_add_dir, add_assoc, ← add_smul]
    simp
  right_inv p := by
    beta_reduce
    rw [ht_add_dir, add_assoc, ← add_smul]
    simp
  continuous_toFun := by
    have := continuous_ht s
    fun_prop
  continuous_invFun := by
    have := continuous_ht s
    fun_prop

private lemma shr_apply (s : ℕ) (u : ℝ) (p : ℝ × ℝ) :
    shr s u p = p + (u * Real.sin (Real.pi * ht s p) ^ 2) • lat (dir s) := rfl

private lemma shr_symm_apply (s : ℕ) (u : ℝ) (p : ℝ × ℝ) :
    (shr s u).symm p = p + (-u * Real.sin (Real.pi * ht s p) ^ 2) • lat (dir s) := rfl

private lemma sin_sq_int (k : ℤ) : Real.sin (Real.pi * k) ^ 2 = 0 := by
  rw [mul_comm, Real.sin_int_mul_pi]; norm_num

private lemma sin_sq_half (k : ℤ) : Real.sin (Real.pi * (k + 1 / 2)) ^ 2 = 1 := by
  have h : Real.pi * (k + 1 / 2) = Real.pi / 2 + k * Real.pi := by ring
  rw [h, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, ← zpow_natCast, ← zpow_mul,
    mul_comm, zpow_mul]
  norm_num

private lemma equi_shr (s : ℕ) (u : ℝ) : Equi (shr s u) := fun p n => by
  have h : Real.sin (Real.pi * (ht s p + hti s n)) ^ 2 = Real.sin (Real.pi * ht s p) ^ 2 := by
    rw [mul_add, mul_comm Real.pi (hti s n : ℝ), Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast,
      ← zpow_mul, mul_comm (hti s n), zpow_mul]
    norm_num
  rw [shr_apply, shr_apply, ht_add, ht_lat, h]
  abel

/-- The shear of amount `u` changes the displacement of crossings by `u`. -/
private lemma Crosses.shifted {s : ℕ} {P : ℝ → ℝ × ℝ} {a b d : ℝ} (h : Crosses s P a b d) (u : ℝ) :
    Crosses s (shr s u ∘ P) a b (d + u) := by
  obtain ⟨k, h1, h2, h3, rfl⟩ := h
  have hh : ∀ t, ht s ((shr s u ∘ P) t) = ht s (P t) := fun t => by
    simp only [Function.comp_apply, shr_apply, ht_add_dir]
  refine ⟨k, by rw [hh, h1], by rw [hh, h2], fun t ht' => by rw [hh]; exact h3 t ht', ?_⟩
  simp only [Function.comp_apply, shr_apply, pos_add, pos_smul, pos_dir, h1, h2, sin_sq_int,
    sin_sq_half]
  ring

/-- Curves with a crossing of any prescribed displacement exist. -/
private lemma exists_curve_crosses {Φ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΦ : Equi Φ) (s : ℕ)
    {z : ℝ → ℝ × ℝ} (hz : IsCurve z) (d : ℝ) :
    ∃ y, IsCurve y ∧ ∃ a b, Crosses s (Φ ∘ y) a b d := by
  obtain ⟨a, b, d₀, -, h⟩ := hz.exists_crosses hΦ s
  refine ⟨Φ.symm ∘ (shr s (d - d₀) ∘ (Φ ∘ z)),
    ((hz.comp hΦ).comp (equi_shr _ _)).comp hΦ.symm, a, b, ?_⟩
  have h1 := h.shifted (d - d₀)
  rw [add_sub_cancel] at h1
  have h2 : Φ ∘ (Φ.symm ∘ (shr s (d - d₀) ∘ (Φ ∘ z))) = shr s (d - d₀) ∘ (Φ ∘ z) := by
    funext t
    simp
  rwa [h2]

/-- For two consecutive walls `W.Lt V`, if every curve stays within `3` of `β` at `W` or within
`3` of `α` at `V`, then `W.t + 10 ≤ β` and `α ≤ V.t + 10`. -/
private lemma Wall.Lt.side {W V : Wall} (h : W.Lt V) {z₀ : ℝ → ℝ × ℝ} (hz₀ : IsCurve z₀) {β α : ℝ}
    (hn : ∀ z, IsCurve z → (∀ a b d, Crosses W.s (W.Φ ∘ z) a b d → |d - β| ≤ 3) ∨
      ∀ a b d, Crosses V.s (V.Φ ∘ z) a b d → |d - α| ≤ 3) :
    W.t + 10 ≤ β ∧ α ≤ V.t + 10 := by
  constructor
  · by_contra! hβ
    obtain ⟨z, hz, a, b, hc⟩ := exists_curve_crosses W.equi W.s hz₀ (W.t + 15)
    have h1 : ¬ W.hi z := fun hh => by linarith [W.le_of_hi hz hh hc]
    obtain ⟨a', b', d', h2, h3⟩ := (h z hz).resolve_left h1
    have h4 : α ≤ V.t + 3 := by
      rcases hn z hz with h5 | h5
      · linarith [(abs_le.1 (h5 _ _ _ hc)).2]
      · linarith [(abs_le.1 (h5 _ _ _ h2)).1]
    obtain ⟨y, hy, c, e, hd⟩ := exists_curve_crosses V.equi V.s hz₀ (V.t + 15)
    have h6 : ¬ V.lo y := fun hh => by linarith [V.le_of_lo hy hh hd]
    obtain ⟨c', e', d'', h7, h8⟩ := (h y hy).resolve_right h6
    rcases hn y hy with h5 | h5
    · linarith [(abs_le.1 (h5 _ _ _ h7)).2]
    · linarith [(abs_le.1 (h5 _ _ _ hd)).2]
  · by_contra! hα
    obtain ⟨y, hy, c, e, hd⟩ := exists_curve_crosses V.equi V.s hz₀ (V.t + 5)
    have h6 : ¬ V.lo y := fun hh => by linarith [V.le_of_lo hy hh hd]
    obtain ⟨c', e', d'', h7, h8⟩ := (h y hy).resolve_right h6
    have h4 : W.t + 17 ≤ β := by
      rcases hn y hy with h5 | h5
      · linarith [(abs_le.1 (h5 _ _ _ h7)).2]
      · linarith [(abs_le.1 (h5 _ _ _ hd)).1]
    obtain ⟨z, hz, a, b, hc⟩ := exists_curve_crosses W.equi W.s hz₀ (W.t + 5)
    have h1 : ¬ W.hi z := fun hh => by linarith [W.le_of_hi hz hh hc]
    obtain ⟨a', b', d', h2, h3⟩ := (h z hz).resolve_left h1
    rcases hn z hz with h5 | h5
    · linarith [(abs_le.1 (h5 _ _ _ hc)).1]
    · linarith [(abs_le.1 (h5 _ _ _ h2)).1]

/-- The core of a strip crosses the image of a strip of different residue modulo three. -/
private lemma core_crosses {Φ Ψ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΦ : Equi Φ) (hΨ : Equi Ψ) {s j : ℕ}
    (hsj : s % 3 ≠ j % 3) (lev : ℝ) : ∃ c e β, Crosses s (Φ ∘ core Ψ j lev) c e β := by
  obtain ⟨a, b, d, -, h⟩ := exists_crosses (P := Φ ∘ core Ψ j lev) (w := dir j) (s := s)
    (Φ.continuous.comp (continuous_core Ψ j lev))
    (fun t => by simp only [Function.comp_apply, core_per hΨ, hΦ _ _])
    (by rcases hti_dir_ne hsj with h | h <;> rw [h] <;> decide)
  exact ⟨a, b, d, h⟩

/-- Chains of `n` walls whose indices increase by one modulo three, such that the curves of `A`
are before and those of `B` beyond all walls. -/
private def HasChain (A B : Set (ℝ → ℝ × ℝ)) (n : ℕ) : Prop :=
  ∃ W : ℕ → Wall, (∀ i, i + 1 < n → (W (i + 1)).s % 3 = ((W i).s + 1) % 3 ∧
    (W i).Lt (W (i + 1))) ∧ ∀ i < n, (∀ a ∈ A, (W i).lo a) ∧ ∀ b ∈ B, (W i).hi b

private lemma HasChain.anti {A B A' B' : Set (ℝ → ℝ × ℝ)} {n m : ℕ} (h : HasChain A B n)
    (hA : A' ⊆ A) (hB : B' ⊆ B) (hm : m ≤ n) : HasChain A' B' m := by
  obtain ⟨W, h1, h2⟩ := h
  exact ⟨W, fun i hi => h1 i (by omega), fun i hi =>
    ⟨fun a ha => (h2 i (by omega)).1 a (hA ha), fun b hb => (h2 i (by omega)).2 b (hB hb)⟩⟩

private lemma hasChain_zero (A B : Set (ℝ → ℝ × ℝ)) (z₀ : ℝ → ℝ × ℝ) : HasChain A B 0 :=
  ⟨fun _ => ⟨Homeomorph.refl _, fun _ _ => rfl, 0, (z₀ 0).1⟩, by simp, by simp⟩

/-- A third curve splits a chain. -/
private lemma HasChain.split {a b c : ℝ → ℝ × ℝ} (hc : IsCurve c) {n : ℕ}
    (h : HasChain {a} {b} n) :
    ∃ p q, n ≤ p + q + 1 ∧ HasChain {a} {b, c} p ∧ HasChain {a, c} {b} q := by
  classical
  obtain ⟨W, h1, h2⟩ := h
  by_cases hall : ∀ i < n, (W i).hi c
  · refine ⟨n, 0, by omega, ⟨W, h1, fun i hi => ⟨(h2 i hi).1, ?_⟩⟩, hasChain_zero _ _ c⟩
    rintro x (rfl | rfl)
    · exact (h2 i hi).2 _ rfl
    · exact hall i hi
  · push Not at hall
    have hex : ∃ i, i < n ∧ ¬ (W i).hi c := hall
    obtain ⟨hp, hpn⟩ := Nat.find_spec hex
    have hmin : ∀ i < Nat.find hex, (W i).hi c := fun i hi => by
      by_contra hcon
      exact Nat.find_min hex hi ⟨by omega, hcon⟩
    set p := Nat.find hex
    have hafter : ∀ i, p + i < n → ¬ (W (p + i)).hi c := by
      intro i
      induction i with
      | zero => exact fun _ => hpn
      | succ i ih =>
        intro hi hcon
        have h3 := ((h1 (p + i) (by omega)).2 c hc).resolve_left (ih (by omega))
        exact Wall.not_lo_and_hi hc h3 hcon
    refine ⟨p, n - p - 1, by omega, ⟨W, fun i hi => h1 i (by omega), fun i hi =>
      ⟨(h2 i (by omega)).1, ?_⟩⟩, ⟨fun i => W (p + 1 + i), fun i hi => ?_, fun i hi =>
      ⟨?_, (h2 _ (by omega)).2⟩⟩⟩
    · rintro x (rfl | rfl)
      · exact (h2 i (by omega)).2 _ rfl
      · exact hmin i hi
    · exact h1 (p + 1 + i) (by omega)
    · rintro x (rfl | rfl)
      · exact (h2 _ (by omega)).1 _ rfl
      · have h3 := ((h1 (p + i) (by omega)).2 _ hc).resolve_left (hafter i (by omega))
        have h4 : p + i + 1 = p + 1 + i := by omega
        rwa [h4] at h3

/-- Two walls of different residues modulo three, the first separating `a` from `b, c` and the next
separating `a, c` from `b`: a wall before the first one is before every wall after the second. -/
private lemma lt_of_witness {W V W' V' : Wall} {a b c : ℝ → ℝ × ℝ} (ha : IsCurve a)
    (hb : IsCurve b) (hc : IsCurve c) (hs : W.s % 3 ≠ V.s % 3) (h1 : W.lo a) (h2 : W.hi b)
    (h3 : W.hi c) (h4 : V.lo a) (h5 : V.lo c) (h6 : V.hi b) (hW : W'.Lt W) (hV : V.Lt V') :
    W'.Lt V' := by
  obtain ⟨_, _, β, hβ⟩ := core_crosses W.equi V.equi hs 0
  obtain ⟨_, _, α, hα⟩ := core_crosses V.equi W.equi (Ne.symm hs) (3 / 4)
  have hn := fun z (hz : IsCurve z) => near_or_near W.equi V.equi hs hβ hα hz
  obtain ⟨_, _, _, a1, a2⟩ := h1
  obtain ⟨_, _, _, b1, b2⟩ := h2
  obtain ⟨_, _, _, c1, c2⟩ := h3
  obtain ⟨_, _, _, a3, a4⟩ := h4
  obtain ⟨_, _, _, c3, c4⟩ := h5
  obtain ⟨_, _, _, b3, b4⟩ := h6
  have hβα : W.t + 17 ≤ β ∧ α ≤ V.t + 4 := by
    have ha' := hn a ha
    have hb' := hn b hb
    have hc' := hn c hc
    have a5 : |_ - β| ≤ 2 ∨ |_ - α| ≤ 3 := ha'.imp (fun h => h _ _ _ a1) (fun h => h _ _ _ a3)
    have b5 : |_ - β| ≤ 2 ∨ |_ - α| ≤ 3 := hb'.imp (fun h => h _ _ _ b1) (fun h => h _ _ _ b3)
    have c5 : |_ - β| ≤ 2 ∨ |_ - α| ≤ 3 := hc'.imp (fun h => h _ _ _ c1) (fun h => h _ _ _ c3)
    simp only [abs_le] at a5 b5 c5
    rcases a5 with a5 | a5 <;> rcases b5 with b5 | b5 <;> rcases c5 with c5 | c5 <;>
      constructor <;> linarith [a5.1, a5.2, b5.1, b5.2, c5.1, c5.2]
  intro z hz
  rcases hn z hz with h | h
  · refine Or.inl ((hW z hz).resolve_right fun hlo => ?_)
    obtain ⟨_, _, _, d1, d2⟩ := hlo
    linarith [(abs_le.1 (h _ _ _ d1)).1, hβα.1]
  · refine Or.inr ((hV z hz).resolve_left fun hhi => ?_)
    obtain ⟨_, _, _, d1, d2⟩ := hhi
    linarith [(abs_le.1 (h _ _ _ d1)).2, hβα.2]

/-- Two chains can be merged, up to a loss of at most four walls. -/
private lemma HasChain.merge {a b c : ℝ → ℝ × ℝ} (ha : IsCurve a) (hb : IsCurve b)
    (hc : IsCurve c) {p q : ℕ} (h : HasChain {a} {b, c} p) (h' : HasChain {a, c} {b} q) :
    HasChain {a} {b} (p + q - 4) := by
  by_cases hq : q ≤ 4
  · exact h.anti subset_rfl (by simp) (by omega)
  by_cases hp : p ≤ 1
  · exact h'.anti (by simp) subset_rfl (by omega)
  obtain ⟨W, h1, h2⟩ := h
  obtain ⟨V, h3, h4⟩ := h'
  obtain ⟨r, hr, hrs⟩ : ∃ r ≤ 2, (V r).s % 3 = ((W (p - 1)).s + 2) % 3 := by
    have e1 := (h3 0 (by omega)).1
    have e2 := (h3 1 (by omega)).1
    by_cases h5 : (V 0).s % 3 = ((W (p - 1)).s + 2) % 3
    · exact ⟨0, by omega, h5⟩
    by_cases h6 : (V 1).s % 3 = ((W (p - 1)).s + 2) % 3
    · exact ⟨1, by omega, h6⟩
    · refine ⟨2, le_rfl, ?_⟩
      norm_num at e1 e2
      omega
  have hlt : (W (p - 2)).Lt (V (r + 1)) := by
    have e1 := h2 (p - 1) (by omega)
    have e2 := h4 r (by omega)
    refine lt_of_witness ha hb hc (W := W (p - 1)) (V := V r) (by omega) (e1.1 _ rfl)
      (e1.2 _ (by simp)) (e1.2 _ (by simp)) (e2.1 _ (by simp)) (e2.1 _ (by simp)) (e2.2 _ rfl)
      ?_ (h3 r (by omega)).2
    have e3 := (h1 (p - 2) (by omega)).2
    rwa [show p - 2 + 1 = p - 1 by omega] at e3
  have hlab : (V (r + 1)).s % 3 = ((W (p - 2)).s + 1) % 3 := by
    have e1 := (h3 r (by omega)).1
    have e2 := (h1 (p - 2) (by omega)).1
    rw [show p - 2 + 1 = p - 1 by omega] at e2
    omega
  have hfin : HasChain {a} {b} (p - 1 + (q - r - 1)) := by
    refine ⟨fun i => if i < p - 1 then W i else V (i - (p - 1) + (r + 1)), fun i hi => ?_,
      fun i hi => ?_⟩
    · rcases lt_trichotomy (i + 1) (p - 1) with h5 | h5 | h5
      · simp only [h5, show i < p - 1 by omega, ite_true]
        exact h1 i (by omega)
      · obtain rfl : i = p - 2 := by omega
        simp only [show p - 2 < p - 1 by omega, show ¬ (p - 2 + 1 < p - 1) by omega, ite_true,
          ite_false, show p - 2 + 1 - (p - 1) + (r + 1) = r + 1 by omega]
        exact ⟨hlab, hlt⟩
      · simp only [show ¬ (i < p - 1) by omega, show ¬ (i + 1 < p - 1) by omega, ite_false,
          show i + 1 - (p - 1) + (r + 1) = i - (p - 1) + (r + 1) + 1 by omega]
        exact h3 _ (by omega)
    · by_cases h5 : i < p - 1
      · simp only [h5, ite_true]
        have e1 := h2 i (by omega)
        exact ⟨e1.1, fun x hx => e1.2 x (by rw [hx]; simp)⟩
      · simp only [h5, ite_false]
        have e1 := h4 (i - (p - 1) + (r + 1)) (by omega)
        exact ⟨fun x hx => e1.1 x (by rw [hx]; simp), e1.2⟩
  exact hfin.anti subset_rfl subset_rfl (by omega)

/-! ### Chains between two curves are bounded -/

private lemma IsCurve.uniform {z : ℝ → ℝ × ℝ} (hz : IsCurve z) :
    ∃ δ > 0, ∀ x y : ℝ, |y - x| ≤ δ → dist (z x) (z y) < 1 / 2 := by
  have h1 : UniformContinuousOn z (Icc (-1) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hz.cont.continuousOn
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 (1 / 2) (by norm_num)
  refine ⟨min (δ / 2) 1, by positivity, fun x y hxy => ?_⟩
  have h3 := abs_le.1 (hxy.trans (min_le_right _ _))
  have h4 : |y - x| < δ := lt_of_le_of_lt (hxy.trans (min_le_left _ _)) (by linarith)
  have h5 := Int.floor_le x
  have h6 := Int.lt_floor_add_one x
  have h7 := h2 (x - ⌊x⌋) ⟨by linarith, by linarith⟩ (y - ⌊x⌋)
    ⟨by linarith [h3.1], by linarith [h3.2]⟩
    (by rw [Real.dist_eq, abs_sub_comm, sub_sub_sub_cancel_right]; exact h4)
  have h8 : ∀ w : ℝ, z w = z (w - ⌊x⌋) + lat (⌊x⌋ • slo) := fun w => by
    rw [← per_int hz.per, sub_add_cancel]
  rw [h8 x, h8 y, dist_add_right]
  exact h7

/-- Along a chain, the crossings of a curve before all walls get shorter and shorter. -/
private lemma short_of_lo {W : ℕ → Wall} {n : ℕ} {a : ℝ → ℝ × ℝ} (ha : IsCurve a)
    (h1 : ∀ i, i + 1 < n → (W (i + 1)).s % 3 = ((W i).s + 1) % 3 ∧ (W i).Lt (W (i + 1)))
    (h2 : ∀ i < n, (W i).lo a) (i : ℕ) (hi : i < n) :
    ∃ x y d, |y - x| ≤ (1 / 2) ^ i ∧ Crosses (W i).s ((W i).Φ ∘ a) x y d := by
  induction i with
  | zero =>
    obtain ⟨x, y, d, h, h'⟩ := ha.exists_crosses (W 0).equi (W 0).s
    exact ⟨x, y, d, by simpa using h, h'⟩
  | succ i ih =>
    obtain ⟨x, y, d, h, h'⟩ := ih (by omega)
    obtain ⟨hlab, hlt⟩ := h1 i hi
    have hs : (W i).s % 3 ≠ (W (i + 1)).s % 3 := by omega
    obtain ⟨_, _, β, hβ⟩ := core_crosses (W i).equi (W (i + 1)).equi hs 0
    obtain ⟨_, _, α, hα⟩ := core_crosses (W (i + 1)).equi (W i).equi (Ne.symm hs) (3 / 4)
    have h3 := (hlt.side ha (β := β) (α := α) fun z hz =>
      (near_or_near (W i).equi (W (i + 1)).equi hs hβ hα hz).imp_left
        fun h a b d hd => (h a b d hd).trans (by norm_num)).1
    have h4 := Wall.le_of_lo ha (h2 i (by omega)) h'
    obtain ⟨x', y', d', h5, h6⟩ := extract_half (W i).equi (W (i + 1)).equi hs ha.cont h' hβ
      (by rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _))
    refine ⟨x', y', d', h5.trans ?_, h6⟩
    rw [pow_succ]
    linarith

/-- Along a chain, read backwards, the crossings of a curve beyond all walls get shorter and
shorter. -/
private lemma short_of_hi {W : ℕ → Wall} {n : ℕ} {b : ℝ → ℝ × ℝ} (hb : IsCurve b)
    (h1 : ∀ i, i + 1 < n → (W (i + 1)).s % 3 = ((W i).s + 1) % 3 ∧ (W i).Lt (W (i + 1)))
    (h2 : ∀ i < n, (W i).hi b) (j : ℕ) (hj : j < n) :
    ∃ x y d, |y - x| ≤ (1 / 2) ^ j ∧
      Crosses (W (n - 1 - j)).s ((W (n - 1 - j)).Φ ∘ b) x y d := by
  induction j with
  | zero =>
    obtain ⟨x, y, d, h, h'⟩ := hb.exists_crosses (W (n - 1 - 0)).equi (W (n - 1 - 0)).s
    exact ⟨x, y, d, by simpa using h, h'⟩
  | succ j ih =>
    obtain ⟨x, y, d, h, h'⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i, i = n - 1 - (j + 1) := ⟨_, rfl⟩
    rw [show n - 1 - j = i + 1 by omega] at h'
    rw [← hi]
    obtain ⟨hlab, hlt⟩ := h1 i (by omega)
    have hs : (W i).s % 3 ≠ (W (i + 1)).s % 3 := by omega
    obtain ⟨_, _, α, hα⟩ := core_crosses (W (i + 1)).equi (W i).equi (Ne.symm hs) 0
    obtain ⟨_, _, β, hβ⟩ := core_crosses (W i).equi (W (i + 1)).equi hs (3 / 4)
    have h3 := (hlt.side hb (β := β) (α := α) fun z hz =>
      (near_or_near (W (i + 1)).equi (W i).equi (Ne.symm hs) hα hβ hz).symm.imp_right
        fun h a b d hd => (h a b d hd).trans (by norm_num)).2
    have h4 := Wall.le_of_hi hb (h2 (i + 1) (by omega)) h'
    obtain ⟨x', y', d', h5, h6⟩ := extract_half (W (i + 1)).equi (W i).equi (Ne.symm hs) hb.cont
      h' hα (lt_of_lt_of_le (by linarith) (le_abs_self _))
    refine ⟨x', y', d', h5.trans ?_, h6⟩
    rw [pow_succ]
    linarith

private lemma norm_lat_dir (s : ℕ) : ‖lat (dir s)‖ = 1 := by
  unfold lat dir
  split_ifs <;> simp [Prod.norm_def]

private lemma exists_bound {a b : ℝ → ℝ × ℝ} (ha : IsCurve a) (hb : IsCurve b) :
    ∃ B : ℕ, ∀ n, HasChain {a} {b} n → n ≤ B := by
  obtain ⟨δ, hδ, h1⟩ := ha.uniform
  obtain ⟨δ', hδ', h2⟩ := hb.uniform
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (lt_min hδ hδ') (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨2 * r, fun n hn => ?_⟩
  by_contra! hcon
  obtain ⟨W, h3, h4⟩ := hn.anti subset_rfl subset_rfl (show 2 * r + 1 ≤ n by omega)
  obtain ⟨x, y, d, h5, h6⟩ := short_of_lo ha h3 (fun i hi => (h4 i hi).1 _ rfl) r (by omega)
  obtain ⟨x', y', d', h7, h8⟩ := short_of_hi hb h3 (fun i hi => (h4 i hi).2 _ rfl) r (by omega)
  rw [show 2 * r + 1 - 1 - r = r by omega] at h8
  have h9 := Wall.le_of_lo ha ((h4 r (by omega)).1 _ rfl) h6
  have h10 := Wall.le_of_hi hb ((h4 r (by omega)).2 _ rfl) h8
  obtain ⟨κ, hκ⟩ := meet_equi (W r).equi ha.cont hb.cont h6 h8 (N := 2)
    (by rw [abs_sub_comm]; exact lt_of_lt_of_le (by push_cast; linarith) (le_abs_self _))
  obtain ⟨σ₀, hσ₀, τ₀, hτ₀, e₀⟩ := hκ 0 (by norm_num)
  obtain ⟨σ₁, hσ₁, τ₁, hτ₁, e₁⟩ := hκ 1 (by norm_num)
  have d1 := h1 σ₁ σ₀ ((abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hσ₁ hσ₀)).trans
    (h5.trans (hr.le.trans (min_le_left _ _))))
  have d2 := h2 τ₀ τ₁ ((abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hτ₀ hτ₁)).trans
    (h7.trans (hr.le.trans (min_le_right _ _))))
  have e2 : lat (dir (W r).s) = (a σ₁ - a σ₀) + (b τ₀ - b τ₁) := by
    rw [e₀, e₁, lat_add, lat_add]
    simp only [Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, lat_zero]
    abel
  have e3 := norm_lat_dir (W r).s
  rw [e2] at e3
  rw [dist_eq_norm] at d1 d2
  linarith [norm_add_le (a σ₁ - a σ₀) (b τ₀ - b τ₁)]

/-! ### The counting quasi-cocycle -/

/-- Supremum of lengths of chains separating `A` from `B` (attained as a maximum when each set
contains a valid curve). -/
private noncomputable def cnt (A B : Set (ℝ → ℝ × ℝ)) : ℕ := sSup {n | HasChain A B n}

private lemma le_cnt {A B : Set (ℝ → ℝ × ℝ)} {a b : ℝ → ℝ × ℝ} (ha : IsCurve a) (hb : IsCurve b)
    (hA : a ∈ A) (hB : b ∈ B) {n : ℕ} (h : HasChain A B n) : n ≤ cnt A B := by
  obtain ⟨N, hN⟩ := exists_bound ha hb
  exact le_csSup ⟨N, fun m hm => hN m (hm.anti (by simpa) (by simpa) le_rfl)⟩ h

private lemma hasChain_cnt {A B : Set (ℝ → ℝ × ℝ)} {a b : ℝ → ℝ × ℝ} (ha : IsCurve a)
    (hb : IsCurve b) (hA : a ∈ A) (hB : b ∈ B) : HasChain A B (cnt A B) := by
  obtain ⟨N, hN⟩ := exists_bound ha hb
  exact Nat.sSup_mem (s := {n | HasChain A B n}) ⟨0, hasChain_zero _ _ a⟩
    ⟨N, fun m hm => hN m (hm.anti (by simpa) (by simpa) le_rfl)⟩

private lemma cnt_le {a b c : ℝ → ℝ × ℝ} (ha : IsCurve a) (hb : IsCurve b) (hc : IsCurve c) :
    cnt {a} {b} ≤ cnt {a} {b, c} + cnt {a, c} {b} + 1 := by
  obtain ⟨p, q, h1, h2, h3⟩ := (hasChain_cnt ha hb rfl rfl).split hc
  have h4 := le_cnt ha hb (by simp) (by simp) h2
  have h5 := le_cnt ha hb (by simp) (by simp) h3
  omega

private lemma le_cnt_add {a b c : ℝ → ℝ × ℝ} (ha : IsCurve a) (hb : IsCurve b) (hc : IsCurve c) :
    cnt {a} {b, c} + cnt {a, c} {b} ≤ cnt {a} {b} + 4 := by
  have h1 := le_cnt ha hb rfl rfl ((hasChain_cnt (A := {a}) (B := {b, c}) ha hb rfl
    (by simp)).merge ha hb hc (hasChain_cnt (A := {a, c}) (B := {b}) ha hb (by simp) rfl))
  omega

/-- The antisymmetrized count of chains. -/
private noncomputable def bal (a b : ℝ → ℝ × ℝ) : ℤ := cnt {a} {b} - cnt {b} {a}

private lemma bal_symm (a b : ℝ → ℝ × ℝ) : bal b a = -bal a b := by
  unfold bal
  ring

private lemma bal_add {a b c : ℝ → ℝ × ℝ} (ha : IsCurve a) (hb : IsCurve b) (hc : IsCurve c) :
    |bal a b + bal b c - bal a c| ≤ 15 := by
  have h1 := cnt_le ha hb hc
  have h1' := le_cnt_add ha hb hc
  have h2 := cnt_le hb hc ha
  have h2' := le_cnt_add hb hc ha
  have h3 := cnt_le hc ha hb
  have h3' := le_cnt_add hc ha hb
  have h4 := cnt_le hb ha hc
  have h4' := le_cnt_add hb ha hc
  have h5 := cnt_le hc hb ha
  have h5' := le_cnt_add hc hb ha
  have h6 := cnt_le ha hc hb
  have h6' := le_cnt_add ha hc hb
  rw [Set.pair_comm c a, Set.pair_comm b a] at h2 h2'
  rw [Set.pair_comm c b] at h3 h3'
  rw [Set.pair_comm b a, Set.pair_comm c a] at h5 h5'
  rw [Set.pair_comm c b] at h6 h6'
  unfold bal
  rw [abs_le]
  constructor <;> omega

private lemma HasChain.of_comp {h : ℝ × ℝ ≃ₜ ℝ × ℝ} (hh : Equi h) {a b : ℝ → ℝ × ℝ} {n : ℕ}
    (hc : HasChain {h ∘ a} {h ∘ b} n) : HasChain {a} {b} n := by
  obtain ⟨W, h1, h2⟩ := hc
  refine ⟨fun i => ⟨h.trans (W i).Φ, hh.trans (W i).equi, (W i).s, (W i).t⟩, fun i hi =>
    ⟨(h1 i hi).1, fun z hz => (h1 i hi).2 _ (hz.comp hh)⟩, fun i hi => ⟨?_, ?_⟩⟩
  · rintro x rfl
    exact (h2 i hi).1 _ rfl
  · rintro x rfl
    exact (h2 i hi).2 _ rfl

private lemma cnt_comp {h : ℝ × ℝ ≃ₜ ℝ × ℝ} (hh : Equi h) (a b : ℝ → ℝ × ℝ) :
    cnt {h ∘ a} {h ∘ b} = cnt {a} {b} := by
  unfold cnt
  congr 1
  ext n
  refine ⟨fun hc => hc.of_comp hh, fun hc => ?_⟩
  refine HasChain.of_comp hh.symm ?_
  have h1 : ∀ z : ℝ → ℝ × ℝ, h.symm ∘ (h ∘ z) = z := fun z => by funext t; simp
  rwa [h1, h1]

private lemma bal_comp {h : ℝ × ℝ ≃ₜ ℝ × ℝ} (hh : Equi h) (a b : ℝ → ℝ × ℝ) :
    bal (h ∘ a) (h ∘ b) = bal a b := by
  unfold bal
  rw [cnt_comp hh, cnt_comp hh]

/-- A map that fixes a curve moves every curve a bounded amount. -/
private lemma bal_fixed {h : ℝ × ℝ ≃ₜ ℝ × ℝ} (hh : Equi h) {y z : ℝ → ℝ × ℝ} (hy : IsCurve y)
    (hz : IsCurve z) (hfix : h ∘ y = y) : |bal z (h ∘ z)| ≤ 15 := by
  have h1 := bal_add hz hy (hz.comp hh)
  have h2 := bal_comp hh y z
  rw [hfix] at h2
  rw [h2, bal_symm z y, add_neg_cancel, zero_sub, abs_neg] at h1
  exact h1

private lemma IsCurve.add_lat {z : ℝ → ℝ × ℝ} (hz : IsCurve z) (n : ℤ × ℤ) :
    IsCurve fun t => z t + lat n where
  cont := hz.cont.add continuous_const
  per t := by rw [hz.per]; abel
  simple s t m h := by
    refine hz.simple s t m ?_
    rw [add_right_comm] at h
    exact add_right_cancel h

private lemma crosses_add_lat {Φ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΦ : Equi Φ) {s : ℕ} {z : ℝ → ℝ × ℝ}
    (n : ℤ × ℤ) {a b d : ℝ} (h : Crosses s (Φ ∘ fun t => z t + lat n) a b d) :
    Crosses s (Φ ∘ z) a b d := by
  obtain ⟨k, h1, h2, h3, h4⟩ := h
  simp only [Function.comp_apply, hΦ _ _, ht_add, ht_lat, pos_add] at h1 h2 h3 h4
  refine ⟨k - hti s n, ?_, ?_, fun t hu => ?_, ?_⟩
  · push_cast; simp only [Function.comp_apply]; linarith
  · push_cast; simp only [Function.comp_apply]; linarith
  · have := h3 t hu
    push_cast; simp only [Function.comp_apply]; constructor <;> linarith
  · simp only [Function.comp_apply]; linarith

private lemma bal_add_lat (a b : ℝ → ℝ × ℝ) (n : ℤ × ℤ) :
    bal a (fun t => b t + lat n) = bal a b := by
  have key : ∀ (b : ℝ → ℝ × ℝ) (n : ℤ × ℤ) (m : ℕ),
      (HasChain {a} {fun t => b t + lat n} m → HasChain {a} {b} m) ∧
      (HasChain {fun t => b t + lat n} {a} m → HasChain {b} {a} m) := by
    refine fun b n m => ⟨?_, ?_⟩
    · rintro ⟨W, h1, h2⟩
      refine ⟨W, h1, fun i hi => ⟨(h2 i hi).1, ?_⟩⟩
      rintro x rfl
      obtain ⟨c, e, d, h3, h4⟩ := (h2 i hi).2 _ rfl
      exact ⟨c, e, d, crosses_add_lat (W i).equi n h3, h4⟩
    · rintro ⟨W, h1, h2⟩
      refine ⟨W, h1, fun i hi => ⟨?_, (h2 i hi).2⟩⟩
      rintro x rfl
      obtain ⟨c, e, d, h3, h4⟩ := (h2 i hi).1 _ rfl
      exact ⟨c, e, d, crosses_add_lat (W i).equi n h3, h4⟩
  have hb : (fun t => (fun t => b t + lat n) t + lat (-n)) = b := by
    funext t
    simp [lat, add_assoc]
  have e1 : ∀ m, HasChain {a} {fun t => b t + lat n} m ↔ HasChain {a} {b} m := fun m =>
    ⟨(key b n m).1, fun h => (key (fun t => b t + lat n) (-n) m).1 (by rwa [hb])⟩
  have e2 : ∀ m, HasChain {fun t => b t + lat n} {a} m ↔ HasChain {b} {a} m := fun m =>
    ⟨(key b n m).2, fun h => (key (fun t => b t + lat n) (-n) m).2 (by rwa [hb])⟩
  unfold bal cnt
  simp only [e1, e2]

/-! ### Products of shears move the base curve far away -/

/-- The straight curve of slope `(1, -1)` through the origin. -/
private noncomputable def base (t : ℝ) : ℝ × ℝ := t • lat slo

private lemma isCurve_base : IsCurve base where
  cont := by unfold base; fun_prop
  per t := by unfold base; rw [add_smul, one_smul]
  simple s t n h := by
    refine ⟨n.1, ?_⟩
    have h1 := congrArg Prod.fst h
    simpa [base, lat, slo] using h1

/-- Straight lines with nonzero transverse drift `hti s w ≠ 0` and bounded longitudinal
component `|pos s (lat w)| ≤ 1` cross strips with displacement at most `1 / 2`. -/
private lemma straight {s : ℕ} {w : ℤ × ℤ} {c : ℝ × ℝ} {a b d : ℝ} (hw : hti s w ≠ 0)
    (hp : |pos s (lat w)| ≤ 1) (h : Crosses s (fun t => t • lat w + c) a b d) :
    |d| ≤ 1 / 2 := by
  obtain ⟨k, h1, h2, -, h4⟩ := h
  simp only [ht_add, ht_smul, ht_lat, pos_add, pos_smul] at h1 h2 h4
  have h5 : (b - a) * hti s w = 1 / 2 := by linarith
  have h6 : d * hti s w = 1 / 2 * pos s (lat w) := by rw [← h4, ← h5]; ring
  have h7 : (1 : ℝ) ≤ |(hti s w : ℝ)| := by exact_mod_cast Int.one_le_abs hw
  have h8 := congrArg abs h6
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h8
  nlinarith [abs_nonneg d]

private lemma pos_slo (s : ℕ) : |pos s (lat slo)| ≤ 1 := by
  unfold pos lat slo; split_ifs <;> simp

private lemma pos_dir_le (s j : ℕ) : |pos s (lat (dir j))| ≤ 1 := by
  unfold pos lat dir; split_ifs <;> simp

private lemma hti_dir_ne_zero {s j : ℕ} (h : s % 3 ≠ j % 3) : hti s (dir j) ≠ 0 := by
  rcases hti_dir_ne h with h | h <;> rw [h] <;> decide

/-- The products of shears with cyclically increasing slopes. -/
private noncomputable def gg : ℕ → (ℝ × ℝ ≃ₜ ℝ × ℝ)
  | 0 => Homeomorph.refl _
  | i + 1 => (shr i 27).trans (gg i)

private lemma equi_gg : ∀ i, Equi (gg i)
  | 0 => fun _ _ => rfl
  | i + 1 => (equi_shr i 27).trans (equi_gg i)

private lemma gg_succ (i : ℕ) (p : ℝ × ℝ) : gg (i + 1) p = gg i (shr i 27 p) := rfl

private lemma gg_succ_symm (i : ℕ) (p : ℝ × ℝ) :
    (gg (i + 1)).symm p = (shr i 27).symm ((gg i).symm p) := rfl

/-- The images of the base curve. -/
private noncomputable def zz (i : ℕ) : ℝ → ℝ × ℝ := gg i ∘ base

private lemma isCurve_zz (i : ℕ) : IsCurve (zz i) := isCurve_base.comp (equi_gg i)

/-- The walls separating consecutive images of the base curve. -/
private noncomputable def ww (i : ℕ) : Wall := ⟨(gg i).symm, (equi_gg i).symm, i, 4⟩

private lemma ww_lo (i : ℕ) : (ww i).lo (zz i) := by
  obtain ⟨a, b, d, -, h⟩ := isCurve_base.exists_crosses (Φ := Homeomorph.refl _)
    (fun _ _ => rfl) i
  have h1 : (ww i).Φ ∘ zz i = base := by funext t; simp [ww, zz]
  refine ⟨a, b, d, ?_, ?_⟩
  · rw [h1]; exact h
  · have h2 : Crosses i (fun t => t • lat slo + 0) a b d := by
      simp only [add_zero]
      exact h
    have := (abs_le.1 (straight (hti_slo_ne i) (pos_slo i) h2)).2
    simp only [ww]
    linarith

private lemma ww_hi (i : ℕ) : (ww i).hi (zz (i + 1)) := by
  obtain ⟨a, b, d, -, h⟩ := isCurve_base.exists_crosses (Φ := Homeomorph.refl _)
    (fun _ _ => rfl) i
  have h1 : (ww i).Φ ∘ zz (i + 1) = shr i 27 ∘ base := by
    funext t; simp [ww, zz, gg_succ]
  refine ⟨a, b, d + 27, ?_, ?_⟩
  · rw [h1]; exact Crosses.shifted h 27
  · have h2 : Crosses i (fun t => t • lat slo + 0) a b d := by
      simp only [add_zero]
      exact h
    have := (abs_le.1 (straight (hti_slo_ne i) (pos_slo i) h2)).1
    simp only [ww]
    linarith

private lemma ww_lt (i : ℕ) : (ww i).Lt (ww (i + 1)) := by
  have hs : i % 3 ≠ (i + 1) % 3 := by omega
  have line : ∀ (s j : ℕ), s % 3 ≠ j % 3 → ∀ c : ℝ × ℝ, ∃ a b d,
      Crosses s (fun t => t • lat (dir j) + c) a b d ∧ |d| ≤ 1 / 2 := by
    intro s j hsj c
    obtain ⟨a, b, d, -, h⟩ := exists_crosses (P := fun t : ℝ => t • lat (dir j) + c) (w := dir j)
      (s := s) (by fun_prop) (fun t => by rw [add_smul, one_smul]; abel) (hti_dir_ne_zero hsj)
    exact ⟨a, b, d, h, straight (hti_dir_ne_zero hsj) (pos_dir_le s j) h⟩
  obtain ⟨a, b, d, h1, h2⟩ := line i (i + 1) hs ((0 : ℝ) • lat (tra (i + 1)))
  obtain ⟨a', b', d', h3, h4⟩ := line (i + 1) i (Ne.symm hs) ((3 / 4 : ℝ) • lat (tra i) +
    (-27 * Real.sin (Real.pi * (3 / 4)) ^ 2) • lat (dir i))
  have e1 : (gg i).symm ∘ core (gg (i + 1)).symm (i + 1) 0 =
      shr i 27 ∘ fun t => t • lat (dir (i + 1)) + (0 : ℝ) • lat (tra (i + 1)) := by
    funext t
    simp only [Function.comp_apply, core, Homeomorph.symm_symm, gg_succ,
      Homeomorph.symm_apply_apply]
  have e2 : (gg (i + 1)).symm ∘ core (gg i).symm i (3 / 4) =
      fun t => t • lat (dir i) + ((3 / 4 : ℝ) • lat (tra i) +
        (-27 * Real.sin (Real.pi * (3 / 4)) ^ 2) • lat (dir i)) := by
    funext t
    simp only [Function.comp_apply, core, Homeomorph.symm_symm, gg_succ_symm,
      Homeomorph.symm_apply_apply, shr_symm_apply, ht_add, ht_smul, ht_dir, ht_tra, mul_zero,
      zero_add, mul_one, add_assoc]
  intro z hz
  rcases near_or_near (equi_gg i).symm (equi_gg (i + 1)).symm hs
    (by rw [e1]; exact h1.shifted 27) (by rw [e2]; exact h3) hz with h | h
  · obtain ⟨x, y, δ, -, h5⟩ := hz.exists_crosses (equi_gg i).symm i
    refine Or.inl ⟨x, y, δ, h5, ?_⟩
    simp only [ww]
    linarith [(abs_le.1 (h _ _ _ h5)).1, (abs_le.1 h2).1]
  · obtain ⟨x, y, δ, -, h5⟩ := hz.exists_crosses (equi_gg (i + 1)).symm (i + 1)
    refine Or.inr ⟨x, y, δ, h5, ?_⟩
    simp only [ww]
    linarith [(abs_le.1 (h _ _ _ h5)).2, (abs_le.1 h4).2]

private lemma hasChain_zz (n : ℕ) : HasChain {zz 0} {zz n} n := by
  refine ⟨ww, fun i _ => ⟨by simp [ww], ww_lt i⟩, fun i hi => ⟨?_, ?_⟩⟩
  · rintro x rfl
    clear hi
    induction i with
    | zero => exact ww_lo 0
    | succ i ih =>
      exact (ww_lt i _ (isCurve_zz 0)).resolve_left fun h =>
        Wall.not_lo_and_hi (isCurve_zz 0) ih h
  · rintro x rfl
    have key : ∀ j, j < n → (ww (n - 1 - j)).hi (zz n) := by
      intro j
      induction j with
      | zero =>
        intro h
        have := ww_hi (n - 1)
        rwa [show n - 1 + 1 = n by omega] at this
      | succ j ih =>
        intro h
        have h1 := ih (by omega)
        refine (ww_lt (n - 1 - (j + 1)) _ (isCurve_zz n)).resolve_right fun h2 => ?_
        rw [show n - 1 - (j + 1) + 1 = n - 1 - j by omega] at h2
        exact Wall.not_lo_and_hi (isCurve_zz n) h2 h1
    have := key (n - 1 - i) (by omega)
    rwa [show n - 1 - (n - 1 - i) = i by omega] at this

/-- The images of the base curve and of a line of slope `dir l` cross other strips alike. -/
private lemma base_near_line {Ψ : ℝ × ℝ ≃ₜ ℝ × ℝ} (hΨ : Equi Ψ) {s l : ℕ} (hsl : s % 3 ≠ l % 3)
    {a b d c e β : ℝ} (h1 : Crosses s (Ψ ∘ base) a b d)
    (h2 : Crosses s (Ψ ∘ fun t : ℝ => t • lat (dir l)) c e β) : |d - β| ≤ 3 := by
  by_contra! h
  obtain ⟨κ, hκ⟩ := meet_equi hΨ isCurve_base.cont (by fun_prop) h1 h2 (N := 3)
    (by exact_mod_cast h)
  obtain ⟨σ₀, hσ₀, τ₀, -, e₀⟩ := hκ 0 (by norm_num)
  obtain ⟨σ₂, hσ₂, τ₂, -, e₂⟩ := hκ 2 (by norm_num)
  replace e₀ := congrArg (ht l) e₀
  replace e₂ := congrArg (ht l) e₂
  have h8 : (hti l (dir l) : ℝ) = 0 := by rw [← ht_lat, ht_dir]
  simp only [base, ht_add, ht_smul, ht_lat, lat_add, h8, mul_zero, zero_add] at e₀ e₂
  have h3 : hti l (((2 : ℕ) : ℤ) • dir s) = 2 * hti l (dir s) := by
    unfold hti; split_ifs <;> simp; ring
  have h4 : hti l (((0 : ℕ) : ℤ) • dir s) = 0 := by
    unfold hti; split_ifs <;> simp
  rw [h4] at e₀
  rw [h3] at e₂
  have h5 : ∃ m : ℤ, m ≠ 0 ∧ σ₂ = σ₀ + m := by
    rcases hti_dir_ne (Ne.symm hsl) with h6 | h6 <;> rcases hti_slo l with h7 | h7 | h7 <;>
      rw [h6, h7] at e₂ <;> rw [h7] at e₀ <;> push_cast at e₀ e₂
    · exact ⟨-2, by norm_num, by push_cast; linarith⟩
    · exact ⟨2, by norm_num, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith⟩
    · exact ⟨2, by norm_num, by push_cast; linarith⟩
    · exact ⟨-2, by norm_num, by push_cast; linarith⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
  obtain ⟨m, hm, hm'⟩ := h5
  exact hm (h1.eq_zero_of_add (isCurve_base.comp hΨ).per (hti_slo_ne s) hσ₂ hσ₀ hm')

private lemma step_small (V : Wall) {i : ℕ} (hi : V.s % 3 ≠ i % 3) {a b d a' b' d' : ℝ}
    (h1 : Crosses V.s (V.Φ ∘ zz i) a b d) (h2 : Crosses V.s (V.Φ ∘ zz (i + 1)) a' b' d') :
    |d - d'| ≤ 6 := by
  have hΨ : Equi ((gg i).trans V.Φ) := (equi_gg i).trans V.equi
  have hΨ' : Equi ((gg (i + 1)).trans V.Φ) := (equi_gg (i + 1)).trans V.equi
  obtain ⟨c, e, β, -, h3⟩ := exists_crosses
    (P := ((gg i).trans V.Φ) ∘ fun t : ℝ => t • lat (dir i)) (w := dir i) (s := V.s)
    (((gg i).trans V.Φ).continuous.comp (by fun_prop))
    (fun t => by simp only [Function.comp_apply, add_smul, one_smul, hΨ _ _]) (hti_dir_ne_zero hi)
  have h4 : ((gg (i + 1)).trans V.Φ) ∘ (fun t : ℝ => t • lat (dir i)) =
      ((gg i).trans V.Φ) ∘ fun t : ℝ => t • lat (dir i) := by
    funext t
    simp only [Function.comp_apply, Homeomorph.trans_apply, gg_succ, shr_apply, ht_smul, ht_dir,
      mul_zero, Real.sin_zero]
    simp
  have h5 := base_near_line hΨ hi h1 h3
  have h6 := base_near_line hΨ' hi h2 (by rw [h4]; exact h3)
  have h7 := abs_sub_le d β d'
  rw [abs_sub_comm β d'] at h7
  linarith

/-- A wall crossed between two images of the base curve has the index of a shear in between. -/
private lemma exists_step (V : Wall) {u' u : ℕ} (hu : u' ≤ u) (h1 : V.hi (zz u'))
    (h2 : V.lo (zz (u + 1))) : ∃ p, u' ≤ p ∧ p ≤ u ∧ p % 3 = V.s % 3 := by
  by_contra! hcon
  obtain ⟨a, b, d, h3, h4⟩ := h1
  obtain ⟨a', b', d', h5, h6⟩ := h2
  have h7 : u = u' ∨ u = u' + 1 := by
    by_contra hne
    have c0 := hcon u' le_rfl (by omega)
    have c1 := hcon (u' + 1) (by omega) (by omega)
    have c2 := hcon (u' + 2) (by omega) (by omega)
    omega
  rcases h7 with rfl | rfl
  · have := step_small V (Ne.symm (hcon u le_rfl le_rfl)) h3 h5
    linarith [(abs_le.1 this).2]
  · obtain ⟨x, y, δ, -, h8⟩ := (isCurve_zz (u' + 1)).exists_crosses V.equi V.s
    have h9 := step_small V (Ne.symm (hcon u' le_rfl (by omega))) h3 h8
    have h10 := step_small V (Ne.symm (hcon (u' + 1) (by omega) le_rfl)) h8 h5
    linarith [(abs_le.1 h9).2, (abs_le.1 h10).2]

/-- Chains in the opposite direction have length at most half rounded up (`2 * k ≤ n + 1`). -/
private lemma reversed_le {n k : ℕ} (h : HasChain {zz n} {zz 0} k) : 2 * k ≤ n + 1 := by
  classical
  obtain ⟨V, h1, h2⟩ := h
  have last : ∀ j, j < k → ∀ v, v < n → (∀ i, v < i → i ≤ n → (V j).lo (zz i)) →
      ∃ u p, u ≤ p ∧ p ≤ v ∧ p % 3 = (V j).s % 3 ∧
        ∀ i, u < i → i ≤ n → ¬ (V j).hi (zz i) := by
    intro j hj v hv hlo
    have h0 : (V j).hi (zz 0) := (h2 j hj).2 _ rfl
    have h3 := Nat.findGreatest_spec (P := fun i => (V j).hi (zz i)) (Nat.zero_le v) h0
    have h4 := Nat.findGreatest_le (P := fun i => (V j).hi (zz i)) v
    obtain ⟨p, h5, h6, h7⟩ := exists_step (V j) h4 h3 (hlo (v + 1) (by omega) (by omega))
    refine ⟨_, p, h5, h6, h7, fun i hi hin hhi => ?_⟩
    rcases le_or_gt i v with h8 | h8
    · exact Nat.findGreatest_is_greatest hi h8 hhi
    · exact Wall.not_lo_and_hi (isCurve_zz i) (hlo i h8 hin) hhi
  have key : ∀ j, j < k → ∃ u p, u ≤ p ∧ p + 2 * j + 1 ≤ n ∧ p % 3 = (V j).s % 3 ∧
      ∀ i, u < i → i ≤ n → ¬ (V j).hi (zz i) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact (Wall.not_lo_and_hi (isCurve_zz 0) ((h2 0 hj).1 _ rfl) ((h2 0 hj).2 _ rfl)).elim
        · exact hn
      obtain ⟨u, p, h3, h4, h5, h6⟩ := last 0 hj (n - 1) (by omega) fun i hi hin => by
        obtain rfl : i = n := by omega
        exact (h2 0 hj).1 _ rfl
      exact ⟨u, p, h3, by omega, h5, h6⟩
    | succ j ih =>
      intro hj
      obtain ⟨u, p, h3, h4, h5, h6⟩ := ih (by omega)
      obtain ⟨hlab, hlt⟩ := h1 j hj
      obtain ⟨u', p', h7, h8, h9, h10⟩ := last (j + 1) hj u (by omega) fun i hi hin =>
        (hlt _ (isCurve_zz i)).resolve_left (h6 i hi hin)
      exact ⟨u', p', h7, by omega, h9, h10⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · obtain ⟨u, p, -, h4, -, -⟩ := key (k - 1) (by omega)
    omega

private lemma le_bal_zz (n : ℕ) : (n : ℤ) ≤ 2 * bal base (zz n) + 1 := by
  have h0 : zz 0 = base := rfl
  have h1 := le_cnt (isCurve_zz 0) (isCurve_zz n) rfl rfl (hasChain_zz n)
  have h2 := reversed_le (hasChain_cnt (A := {zz n}) (B := {zz 0}) (isCurve_zz n)
    (isCurve_zz 0) rfl rfl)
  rw [h0] at h1 h2
  unfold bal
  omega

/-- The composition of a list of homeomorphisms. -/
private def compList (l : List (ℝ × ℝ ≃ₜ ℝ × ℝ)) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  l.foldr (fun h k => k.trans h) (Homeomorph.refl _)

/-- A product of few maps fixing curves moves every curve a small amount. -/
private lemma bal_prod {z : ℝ → ℝ × ℝ} (hz : IsCurve z) (l : List (ℝ × ℝ ≃ₜ ℝ × ℝ))
    (hl : ∀ h ∈ l, Equi h ∧ ∃ y, IsCurve y ∧ h ∘ y = y) :
    Equi (compList l) ∧ |bal z (compList l ∘ z)| ≤ 30 * l.length := by
  induction l with
  | nil =>
    refine ⟨fun _ _ => rfl, ?_⟩
    have h1 := bal_symm z z
    have h2 : bal z z = 0 := by omega
    have h3 : (⇑(Homeomorph.refl (ℝ × ℝ)) ∘ z) = z := rfl
    simp only [compList, List.foldr_nil, h3, h2]
    simp
  | cons h l ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => hl k (List.mem_cons_of_mem _ hk)
    obtain ⟨h3, y, hy, hfix⟩ := hl h List.mem_cons_self
    refine ⟨h1.trans h3, ?_⟩
    set k := compList l
    have h4 := bal_fixed h3 hy hz hfix
    have h5 := bal_comp h3 z (k ∘ z)
    have h6 := bal_add hz (hz.comp h3) ((hz.comp h1).comp h3)
    have h7 : compList (h :: l) ∘ z = h ∘ (k ∘ z) := rfl
    simp only [List.length_cons]
    rw [h7]
    rw [h5] at h6
    rw [abs_le] at h2 h4 h6 ⊢
    push_cast
    constructor <;> omega

/-- The key estimate: long products of shears are not short products of maps fixing curves. -/
private lemma length_bound (l : List (ℝ × ℝ ≃ₜ ℝ × ℝ))
    (hl : ∀ h ∈ l, Equi h ∧ ∃ y, IsCurve y ∧ h ∘ y = y) {n : ℕ} {c : ℤ × ℤ}
    (h : ∀ t, compList l (base t) = gg n (base t) + lat c) : (n : ℤ) ≤ 60 * l.length + 1 := by
  have h1 := (bal_prod isCurve_base l hl).2
  have h2 : compList l ∘ base =
      fun t => zz n t + lat c := funext h
  rw [h2, bal_add_lat] at h1
  have h3 := le_bal_zz n
  have h4 := (abs_le.1 h1).2
  omega

/-! ### The torus as a quotient of the plane -/

/-- The covering map from the plane to the torus. -/
private noncomputable def cov (x : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2))

private lemma continuous_cov : Continuous cov := by unfold cov; fun_prop

private lemma cov_add (x y : ℝ × ℝ) : cov (x + y) = cov x * cov y := by
  simp only [cov, Prod.fst_add, Prod.snd_add, mul_add, Circle.exp_add, Prod.mk_mul_mk]

private lemma cov_lat (n : ℤ × ℤ) : cov (lat n) = 1 := by
  have h : ∀ m : ℤ, Circle.exp (2 * Real.pi * m) = 1 := fun m => by
    rw [← Circle.exp_zero, Circle.exp_eq_exp]
    exact ⟨m, by ring⟩
  simp only [cov, lat, h, Prod.mk_one_one]

private lemma exists_of_cov_eq {x y : ℝ × ℝ} (h : cov x = cov y) : ∃ n, x = y + lat n := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [cov, Circle.exp_eq_exp] at h1 h2
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  have hpi := Real.pi_pos
  refine ⟨(m, n), Prod.ext ?_ ?_⟩
  · simp only [lat, Prod.fst_add]
    have : 2 * Real.pi * (x.1 - (y.1 + m)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · simp only [lat, Prod.snd_add]
    have : 2 * Real.pi * (x.2 - (y.2 + n)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith

private lemma cov_sub_eq {x a b : ℝ × ℝ} (h : cov x = cov a) : cov (x + (b - a)) = cov b := by
  have h1 : cov (x + (b - a)) * cov a = cov b * cov a := by
    rw [← cov_add, show x + (b - a) + a = b + x by abel, cov_add, h]
  exact mul_right_cancel h1

/-- The plane that parametrizes discs. -/
private abbrev Pl := EuclideanSpace ℝ (Fin 2)

private lemma lift_circle {f : Pl → Circle} (hf : Continuous f) :
    ∃ g : Pl → ℝ, Continuous g ∧ ∀ v, Circle.exp (g v) = f v := by
  let D : C(Pl, {z : ℂ // z ≠ 0}) := ⟨fun v => ⟨f v, Circle.coe_ne_zero _⟩, by fun_prop⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts D 0
    (Complex.log (f 0)) (Subtype.ext (Complex.exp_log (Circle.coe_ne_zero _)))
  have h1 : ∀ v, Complex.exp (F v) = f v := fun v => congrArg Subtype.val (congrFun hF v)
  refine ⟨fun v => (F v).im, by fun_prop, fun v => Circle.ext ?_⟩
  have h2 : Real.exp (F v).re = 1 := by
    rw [← Complex.norm_exp, h1, Circle.norm_coe]
  have h3 : (F v).re = 0 := by rwa [Real.exp_eq_one_iff] at h2
  rw [Circle.coe_exp, ← h1]
  congr 1
  apply Complex.ext <;> simp [h3]

private lemma exists_section {e : Pl → Circle × Circle} (he : Continuous e) :
    ∃ s : Pl → ℝ × ℝ, Continuous s ∧ ∀ v, cov (s v) = e v := by
  obtain ⟨g, hg, hg'⟩ := lift_circle (continuous_fst.comp he)
  obtain ⟨k, hk, hk'⟩ := lift_circle (continuous_snd.comp he)
  refine ⟨fun v => (g v / (2 * Real.pi), k v / (2 * Real.pi)), by fun_prop, fun v => ?_⟩
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  simp only [cov, mul_div_cancel₀ _ hpi, hg', hk', Function.comp_apply]

open scoped Classical in
/-- The map of the plane that moves the points over `U` by `u`. -/
private noncomputable def glue (U : Set (Circle × Circle)) (u : Circle × Circle → ℝ × ℝ)
    (x : ℝ × ℝ) : ℝ × ℝ := if cov x ∈ U then x + u (cov x) else x

private lemma continuous_glue {U K : Set (Circle × Circle)} {u : Circle × Circle → ℝ × ℝ}
    (hU : IsOpen U) (hu : ContinuousOn u U) (hK : IsClosed K) (hKU : K ⊆ U)
    (h0 : ∀ q ∈ U, q ∉ K → u q = 0) : Continuous (glue U u) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : cov x ∈ U
  · have h1 : glue U u =ᶠ[nhds x] fun x => x + u (cov x) := by
      filter_upwards [(hU.preimage continuous_cov).mem_nhds hx] with y hy
      exact ite_eq_left hy
    refine ContinuousAt.congr ?_ h1.symm
    exact continuousAt_id.add (ContinuousAt.comp (hu.continuousAt (hU.mem_nhds hx))
      continuous_cov.continuousAt)
  · have h1 : glue U u =ᶠ[nhds x] id := by
      filter_upwards [(hK.isOpen_compl.preimage continuous_cov).mem_nhds
        (show cov x ∈ Kᶜ from fun h => hx (hKU h))] with y hy
      unfold glue
      split_ifs with h2
      · rw [h0 _ h2 hy, add_zero]; rfl
      · rfl
    exact continuousAt_id.congr h1.symm

/-- A compactly supported homeomorphism of an open disc in the torus lifts to a homeomorphism of
the plane that commutes with the lattice. -/
private lemma exists_planar {e : Pl → Circle × Circle} (he : Topology.IsOpenEmbedding e)
    {s : Pl → ℝ × ℝ} (hs : Continuous s) (hes : ∀ v, cov (s v) = e v) (Q : Pl ≃ₜ Pl) {R : ℝ}
    (hQ : ∀ v, R < ‖v‖ → Q v = v) :
    ∃ H : ℝ × ℝ ≃ₜ ℝ × ℝ, Equi H ∧ (∀ x, cov x ∉ range e → H x = x) ∧
      ∀ x v, cov x = e v → H x = x + (s (Q v) - s v) := by
  let ι := he.toOpenPartialHomeomorph e
  have hι : ∀ v, ι.symm (e v) = v := fun v =>
    ι.left_inv (by simp [ι, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
  have hιc : ContinuousOn ι.symm (range e) := by
    have := ι.continuousOn_symm
    rwa [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at this
  let u : (Pl ≃ₜ Pl) → Circle × Circle → ℝ × ℝ := fun Q q => s (Q (ι.symm q)) - s (ι.symm q)
  have hval : ∀ (Q : Pl ≃ₜ Pl) x v, cov x = e v →
      glue (range e) (u Q) x = x + (s (Q v) - s v) := fun Q x v h => by
    unfold glue
    rw [ite_eq_left (by rw [h]; exact mem_range_self v)]
    simp only [u, h, hι]
  have hnot : ∀ (Q : Pl ≃ₜ Pl) x, cov x ∉ range e → glue (range e) (u Q) x = x :=
    fun Q x h => ite_eq_right h
  have hcont : ∀ Q : Pl ≃ₜ Pl, (∀ v, R < ‖v‖ → Q v = v) →
      Continuous (glue (range e) (u Q)) := by
    intro Q hQ
    refine continuous_glue (K := e '' Metric.closedBall 0 R) he.isOpen_range ?_
      ((isCompact_closedBall 0 R).image he.continuous).isClosed (image_subset_range _ _) ?_
    · exact ((hs.comp Q.continuous).comp_continuousOn hιc).sub (hs.comp_continuousOn hιc)
    · rintro _ ⟨v, rfl⟩ hv
      have h1 : R < ‖v‖ := by
        by_contra! h
        exact hv ⟨v, by simpa using h, rfl⟩
      simp only [u, hι, hQ v h1, sub_self]
  have hinv : ∀ Q Q' : Pl ≃ₜ Pl, (∀ v, Q' (Q v) = v) → ∀ x,
      glue (range e) (u Q') (glue (range e) (u Q) x) = x := by
    intro Q Q' h x
    by_cases hx : cov x ∈ range e
    · obtain ⟨v, hv⟩ := hx
      rw [hval Q x v hv.symm, hval Q' _ (Q v), h]
      · abel
      · rw [cov_sub_eq (by rw [hes, hv]), hes]
    · rw [hnot Q x hx, hnot Q' x hx]
  have hQ' : ∀ v, R < ‖v‖ → Q.symm v = v := fun v hv => by
    rw [Homeomorph.symm_apply_eq, hQ v hv]
  refine ⟨⟨⟨glue (range e) (u Q), glue (range e) (u Q.symm), hinv _ _ Q.symm_apply_apply,
    hinv _ _ Q.apply_symm_apply⟩, hcont Q hQ, hcont _ hQ'⟩, fun x n => ?_, hnot Q, hval Q⟩
  change glue (range e) (u Q) (x + lat n) = glue (range e) (u Q) x + lat n
  have h1 : cov (x + lat n) = cov x := by rw [cov_add, cov_lat, mul_one]
  unfold glue
  rw [h1]
  split_ifs
  · abel
  · rfl

/-- Homeomorphisms of the plane that rescale the distance to the origin. -/
private lemma exists_radial {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (f0 : f 0 = 0)
    (g0 : g 0 = 0) (hfp : ∀ r, 0 < r → 0 < f r) (hgp : ∀ r, 0 < r → 0 < g r)
    (hgf : ∀ r, 0 < r → g (f r) = r) (hfg : ∀ r, 0 < r → f (g r) = r) :
    ∃ Q : Pl ≃ₜ Pl, ∀ w, Q w = (f ‖w‖ / ‖w‖) • w := by
  have hc : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 →
      Continuous fun w : Pl => (f ‖w‖ / ‖w‖) • w := by
    intro f hf f0
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      have h1 : Filter.Tendsto (fun w : Pl => |f ‖w‖|) (nhds 0) (nhds 0) := by
        have : Continuous fun w : Pl => |f ‖w‖| := by fun_prop
        simpa [f0] using this.tendsto 0
      rw [ContinuousAt, smul_zero]
      refine squeeze_zero_norm (fun w => ?_) h1
      rw [norm_smul, norm_div, norm_norm, Real.norm_eq_abs]
      by_cases hw : ‖w‖ = 0
      · rw [hw]; simp [abs_nonneg]
      · rw [div_mul_cancel₀ _ hw]
    · have h1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      exact ((hf.continuousAt.comp continuous_norm.continuousAt).div
        continuous_norm.continuousAt h1).smul continuousAt_id
  have hinv : ∀ f g : ℝ → ℝ, (∀ r, 0 < r → 0 < f r) → (∀ r, 0 < r → g (f r) = r) → ∀ w : Pl,
      (g ‖(f ‖w‖ / ‖w‖) • w‖ / ‖(f ‖w‖ / ‖w‖) • w‖) • ((f ‖w‖ / ‖w‖) • w) = w := by
    intro f g hfp hgf w
    by_cases hw : w = 0
    · simp [hw]
    · have h1 : 0 < ‖w‖ := norm_pos_iff.2 hw
      have h2 := hfp _ h1
      have h3 : ‖(f ‖w‖ / ‖w‖) • w‖ = f ‖w‖ := by
        rw [norm_smul, norm_div, norm_norm, Real.norm_eq_abs, abs_of_pos h2,
          div_mul_cancel₀ _ h1.ne']
      rw [h3, hgf _ h1, smul_smul, div_mul_div_cancel₀ h2.ne', div_self h1.ne', one_smul]
  exact ⟨⟨⟨fun w => (f ‖w‖ / ‖w‖) • w, fun w => (g ‖w‖ / ‖w‖) • w, hinv f g hfp hgf,
    hinv g f hgp hfg⟩, hc f hf f0, hc g hg g0⟩, fun w => rfl⟩

/-- A compactly supported homeomorphism of the plane that squeezes a large ball into a small
one. -/
private lemma exists_squeeze (c : Pl) {ε : ℝ} (hε : 0 < ε) (R₁ : ℝ) :
    ∃ Q : Pl ≃ₜ Pl, ∃ R, (∀ v, R < ‖v‖ → Q v = v) ∧ ∀ v, ‖v‖ ≤ R₁ → ‖Q v - c‖ < ε := by
  obtain ⟨r, hr1, hr⟩ : ∃ r : ℝ, 1 ≤ r ∧ R₁ + ‖c‖ ≤ r := ⟨max 1 (R₁ + ‖c‖), le_max_left _ _,
    le_max_right _ _⟩
  obtain ⟨A, hA1, hA⟩ : ∃ A : ℝ, 1 ≤ A ∧ r < ε * A := by
    refine ⟨r / ε + 1, by have := div_pos (by linarith : 0 < r) hε; linarith, ?_⟩
    rw [mul_add, mul_div_cancel₀ _ hε.ne']
    linarith
  have hA0 : 0 < A := by linarith
  have hdiv : ∀ x y : ℝ, x / A ≤ y ↔ x ≤ y * A := fun x y => div_le_iff₀ hA0
  have hdiv' : ∀ x y : ℝ, y ≤ x / A ↔ y * A ≤ x := fun x y => le_div_iff₀ hA0
  have hgf : ∀ x : ℝ, 0 < x → max (min x (max (x / A) (2 * x - 2 * r)))
      (min (A * min x (max (x / A) (2 * x - 2 * r)))
        ((min x (max (x / A) (2 * x - 2 * r)) + 2 * r) / 2)) = x := by
    intro x hx
    rcases le_total (2 * r) x with h | h
    · rw [min_eq_left (le_max_of_le_right (by linarith)), max_eq_left]
      exact min_le_of_right_le (by linarith)
    · have h1 : x / A ≤ x := (hdiv _ _).2 (by nlinarith)
      rw [min_eq_right (max_le h1 (by linarith))]
      rcases le_total (2 * x - 2 * r) (x / A) with h2 | h2
      · rw [max_eq_left h2, mul_div_cancel₀ _ hA0.ne', min_eq_left (by linarith), max_eq_right h1]
      · rw [max_eq_right h2, min_eq_right, max_eq_right (by linarith)]
        · ring
        · have := (hdiv _ _).1 h2
          linarith
  have hfg : ∀ x : ℝ, 0 < x → min (max x (min (A * x) ((x + 2 * r) / 2)))
      (max (max x (min (A * x) ((x + 2 * r) / 2)) / A)
        (2 * max x (min (A * x) ((x + 2 * r) / 2)) - 2 * r)) = x := by
    intro x hx
    rcases le_total (2 * r) x with h | h
    · rw [max_eq_left (min_le_of_right_le (by linarith) : min (A * x) ((x + 2 * r) / 2) ≤ x),
        min_eq_left (le_max_of_le_right (by linarith))]
    · have h1 : x ≤ A * x := by nlinarith
      rw [max_eq_right (le_min h1 (by linarith) : x ≤ min (A * x) ((x + 2 * r) / 2))]
      rcases le_total (A * x) ((x + 2 * r) / 2) with h2 | h2
      · rw [min_eq_left h2, mul_div_cancel_left₀ _ hA0.ne', max_eq_left (by linarith),
          min_eq_right h1]
      · rw [min_eq_right h2, max_eq_right, min_eq_right (by linarith)]
        · ring
        · rw [hdiv]
          linarith
  obtain ⟨Q, hQ⟩ := exists_radial (f := fun x => min x (max (x / A) (2 * x - 2 * r)))
    (g := fun x => max x (min (A * x) ((x + 2 * r) / 2))) (by fun_prop) (by fun_prop)
    (by simp only [zero_div, mul_zero, zero_sub]
        rw [max_eq_left (by linarith), min_self])
    (by simp only [mul_zero, zero_add]
        rw [min_eq_left (by linarith), max_self])
    (fun x hx => lt_min hx (lt_max_of_lt_left (div_pos hx hA0)))
    (fun x hx => lt_max_of_lt_left hx) hgf hfg
  refine ⟨((Homeomorph.addRight (-c)).trans Q).trans (Homeomorph.addRight c), 2 * r + ‖c‖,
    fun v hv => ?_, fun v hv => ?_⟩
  · have h1 : 2 * r ≤ ‖v + -c‖ := by
      have := norm_sub_norm_le v c
      rw [← sub_eq_add_neg]
      linarith
    simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight, hQ]
    rw [min_eq_left (le_max_of_le_right (by linarith)), div_self (by linarith), one_smul]
    abel
  · have h1 : ‖v + -c‖ ≤ r := by
      have := norm_sub_le v c
      rw [← sub_eq_add_neg]
      linarith
    simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight, hQ, add_sub_cancel_right]
    set w := v + -c
    by_cases hw : ‖w‖ = 0
    · rw [norm_smul, hw, mul_zero]; exact hε
    · have hw' : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
      have h2 : ‖w‖ / A ≤ ‖w‖ := (hdiv _ _).2 (by nlinarith)
      have h3 := div_pos hw' hA0
      rw [max_eq_left (by linarith), min_eq_right h2, norm_smul, norm_div, norm_norm,
        div_mul_cancel₀ _ hw, Real.norm_of_nonneg h3.le, div_lt_iff₀ hA0]
      linarith

/-- An open disc in the torus contains a small disc that the base curve avoids. -/
private lemma exists_avoid {e : Pl → Circle × Circle} (he : Topology.IsOpenEmbedding e) :
    ∃ c : Pl, ∃ ε > 0, ∀ v, ‖v - c‖ < ε → ∀ t, cov (base t) ≠ e v := by
  have hS : IsClosed {v : Pl | (e v).1 * (e v).2 = 1} :=
    isClosed_eq ((continuous_fst.comp he.continuous).mul (continuous_snd.comp he.continuous))
      continuous_const
  have hbase : ∀ t, (cov (base t)).1 * (cov (base t)).2 = 1 := fun t => by
    simp only [cov, base, lat, slo, ← Circle.exp_add]
    rw [← Circle.exp_zero]
    congr 1
    simp
  obtain ⟨c, hc⟩ : ∃ c : Pl, (e c).1 * (e c).2 ≠ 1 := by
    by_contra! hall
    have h1 : Continuous fun x : ℝ => ((e 0).1 * Circle.exp x, (e 0).2) := by fun_prop
    have h2 : (fun x : ℝ => ((e 0).1 * Circle.exp x, (e 0).2)) ⁻¹' range e ∈ nhds (0 : ℝ) :=
      (he.isOpen_range.preimage h1).mem_nhds (by simp)
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
    have h4 : min (δ / 2) 1 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨v, hv⟩ := h3 h4
    have h5 := hall v
    rw [hv] at h5
    have h6 := hall 0
    simp only at h5
    rw [mul_right_comm, h6, one_mul, ← Circle.exp_zero, Circle.exp_eq_exp] at h5
    obtain ⟨m, hm⟩ := h5
    have h7 : 0 < min (δ / 2) 1 := by positivity
    have h8 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
    have h9 := Real.two_le_pi
    rw [zero_add] at hm
    rw [hm] at h7 h8
    have h10 : (0 : ℝ) < m := by
      by_contra! h
      nlinarith
    have h11 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast h10 : (0 : ℤ) < m)
    nlinarith
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hS.isOpen_compl c hc
  refine ⟨c, ε, hε, fun v hv t h => h1 (show v ∈ Metric.ball c ε by rwa [mem_ball_iff_norm]) ?_⟩
  change (e v).1 * (e v).2 = 1
  rw [← h, hbase]

/-- There is a curve that avoids any given compact part of an open disc. -/
private lemma exists_curve_avoid {e : Pl → Circle × Circle} (he : Topology.IsOpenEmbedding e)
    (R : ℝ) : ∃ y, IsCurve y ∧ ∀ t v, ‖v‖ ≤ R → cov (y t) ≠ e v := by
  obtain ⟨s, hs, hes⟩ := exists_section he.continuous
  obtain ⟨c, ε, hε, h1⟩ := exists_avoid he
  obtain ⟨Q, R', hQ, h2⟩ := exists_squeeze c hε R
  obtain ⟨H, hH, -, h3⟩ := exists_planar he hs hes Q hQ
  refine ⟨H.symm ∘ base, isCurve_base.comp hH.symm, fun t v hv h => ?_⟩
  have h4 := h3 _ v h
  simp only [Function.comp_apply, H.apply_symm_apply] at h4
  refine h1 (Q v) (h2 v hv) t ?_
  rw [h4]
  simp only [Function.comp_apply] at h
  rw [cov_sub_eq (by rw [h, hes]), hes]

/-! ### Lifts of elementary diffeomorphisms -/

private lemma mapsTo_of_support {U : Set (Circle × Circle)} (h : Circle × Circle ≃ₜ Circle × Circle)
    (hU : ∀ q, h q ≠ q → q ∈ U) {q : Circle × Circle} (hq : q ∈ U) : h q ∈ U := by
  by_contra hcon
  have h1 : h (h q) = h q := by
    by_contra h2
    exact hcon (hU _ h2)
  rw [h.injective h1] at hcon
  exact hcon hq

/-- An elementary diffeomorphism of the torus lifts to a homeomorphism of the plane that commutes
with the lattice and fixes a curve pointwise. -/
private lemma exists_lift_of_isElementary
    {h : Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞}
    (hh : IsElementary h) : ∃ H : ℝ × ℝ ≃ₜ ℝ × ℝ, (Equi H ∧ ∃ y, IsCurve y ∧ H ∘ y = y) ∧
      ∀ x, cov (H x) = h (cov x) := by
  obtain ⟨U, ⟨φ⟩, hsupp⟩ := hh
  let ψ : unitBall ≃ₜ Pl := (Homeomorph.unitBall (E := Pl)).symm
  let θ : U ≃ₜ Pl := φ.toHomeomorph.trans ψ
  let e : Pl → Circle × Circle := fun v => (θ.symm v : Circle × Circle)
  have he : Topology.IsOpenEmbedding e :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp θ.symm.isOpenEmbedding
  have hrange : ∀ q, q ∈ range e ↔ q ∈ (U : Set (Circle × Circle)) := fun q => by
    constructor
    · rintro ⟨v, rfl⟩
      exact (θ.symm v).2
    · intro hq
      exact ⟨θ ⟨q, hq⟩, by simp [e]⟩
  have hU : ∀ q, h.toHomeomorph q ≠ q → q ∈ (U : Set (Circle × Circle)) := fun q hq =>
    hsupp (subset_closure hq)
  have hU' : ∀ q, h.toHomeomorph.symm q ≠ q → q ∈ (U : Set (Circle × Circle)) := fun q hq =>
    hU q fun h1 => hq (by rw [Homeomorph.symm_apply_eq, h1])
  have hm : ∀ v, h.toHomeomorph (e v) ∈ (U : Set (Circle × Circle)) := fun v =>
    mapsTo_of_support _ hU (θ.symm v).2
  have hm' : ∀ v, h.toHomeomorph.symm (e v) ∈ (U : Set (Circle × Circle)) := fun v =>
    mapsTo_of_support _ hU' (θ.symm v).2
  have hθe : ∀ (q : Circle × Circle) (hq : q ∈ (U : Set (Circle × Circle))), e (θ ⟨q, hq⟩) = q :=
    fun q hq => by simp [e]
  have heθ : ∀ (v : Pl) (hq : e v ∈ (U : Set (Circle × Circle))), θ ⟨e v, hq⟩ = v :=
    fun v hq => by simp [e]
  let Q : Pl ≃ₜ Pl :=
    { toFun := fun v => θ ⟨h.toHomeomorph (e v), hm v⟩
      invFun := fun v => θ ⟨h.toHomeomorph.symm (e v), hm' v⟩
      left_inv := fun v => by
        apply he.injective
        rw [hθe, hθe, Homeomorph.symm_apply_apply]
      right_inv := fun v => by
        apply he.injective
        rw [hθe, hθe, Homeomorph.apply_symm_apply]
      continuous_toFun := θ.continuous.comp
        ((h.toHomeomorph.continuous.comp he.continuous).subtype_mk _)
      continuous_invFun := θ.continuous.comp
        ((h.toHomeomorph.symm.continuous.comp he.continuous).subtype_mk _) }
  have hQ : ∀ v, e (Q v) = h (e v) := fun v => hθe _ _
  have hcomp : IsCompact (e ⁻¹' closure {x | h x ≠ x}) :=
    (he.isInducing.isCompact_preimage_iff fun q hq => (hrange q).2 (hsupp hq)).2
      isClosed_closure.isCompact
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  have hQR : ∀ v, R < ‖v‖ → Q v = v := fun v hv => by
    apply he.injective
    rw [hQ]
    by_contra hne
    have := hR (show v ∈ e ⁻¹' closure {x | h x ≠ x} from subset_closure hne)
    rw [mem_closedBall_zero_iff] at this
    linarith
  obtain ⟨s, hs, hes⟩ := exists_section he.continuous
  obtain ⟨H, hH, h1, h2⟩ := exists_planar he hs hes Q hQR
  obtain ⟨y, hy, h3⟩ := exists_curve_avoid he R
  refine ⟨H, ⟨hH, y, hy, funext fun t => ?_⟩, fun x => ?_⟩
  · by_cases h4 : cov (y t) ∈ range e
    · obtain ⟨v, hv⟩ := h4
      have h5 : R < ‖v‖ := by
        by_contra! h5
        exact h3 t v h5 hv.symm
      rw [Function.comp_apply, h2 _ v hv.symm, hQR v h5, sub_self, add_zero]
    · exact h1 _ h4
  · by_cases h4 : cov x ∈ range e
    · obtain ⟨v, hv⟩ := h4
      rw [h2 _ v hv.symm, cov_sub_eq (by rw [hes, hv]), hes, hQ, hv]
    · rw [h1 _ h4]
      by_contra hne
      exact h4 ((hrange _).2 (hU _ (Ne.symm hne)))

private lemma exists_lifts
    (l : List (Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞))
    (hl : ∀ h ∈ l, IsElementary h) : ∃ L : List (ℝ × ℝ ≃ₜ ℝ × ℝ), L.length = l.length ∧
      (∀ H ∈ L, Equi H ∧ ∃ y, IsCurve y ∧ H ∘ y = y) ∧
      ∀ x, cov (compList L x) = (l.map (⇑)).foldr (· ∘ ·) id (cov x) := by
  induction l with
  | nil => exact ⟨[], rfl, by simp, fun x => rfl⟩
  | cons h l ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih fun k hk => hl k (List.mem_cons_of_mem _ hk)
    obtain ⟨H, h4, h5⟩ := exists_lift_of_isElementary (hl h List.mem_cons_self)
    refine ⟨H :: L, by simp [h1], ?_, fun x => ?_⟩
    · intro K hK
      rcases List.mem_cons.1 hK with rfl | hK
      · exact h4
      · exact h2 K hK
    · have h6 : compList (H :: L) x = H (compList L x) := rfl
      rw [h6, h5, h3]
      rfl

/-! ### Shears of the torus -/

/-- The character of the torus of index `s`. -/
private noncomputable def chi (s : ℕ) (q : Circle × Circle) : Circle :=
  if s % 3 = 0 then q.2 else if s % 3 = 1 then q.1 else q.1 * q.2⁻¹

/-- The amount of the shear of the torus. -/
private noncomputable def twi (s : ℕ) (u : ℝ) (q : Circle × Circle) : Circle :=
  Circle.exp (u * (Real.pi * (1 - (chi s q : ℂ).re)))

/-- The shear of the torus of index `s` and amount `u`. -/
private noncomputable def tor (s : ℕ) (u : ℝ) (q : Circle × Circle) : Circle × Circle :=
  (q.1 * (if s % 3 = 1 then 1 else twi s u q), q.2 * (if s % 3 = 0 then 1 else twi s u q))

private lemma chi_tor (s : ℕ) (u : ℝ) (q : Circle × Circle) : chi s (tor s u q) = chi s q := by
  unfold chi tor
  by_cases h0 : s % 3 = 0
  · simp [h0]
  by_cases h1 : s % 3 = 1
  · simp [h1]
  · simp only [h0, h1, ite_false]
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one]

private lemma tor_tor (s : ℕ) (u v : ℝ) (q : Circle × Circle) :
    tor s v (tor s u q) = tor s (u + v) q := by
  have h1 : twi s v (tor s u q) = twi s v q := by unfold twi; rw [chi_tor]
  have h2 : twi s (u + v) q = twi s u q * twi s v q := by
    unfold twi; rw [add_mul, Circle.exp_add]
  rw [tor, h1]
  unfold tor
  rw [h2]
  split_ifs <;> simp [mul_assoc]

private lemma tor_zero (s : ℕ) (q : Circle × Circle) : tor s 0 q = q := by
  simp [tor, twi]

private lemma tor_cov (s : ℕ) (u : ℝ) (p : ℝ × ℝ) : tor s u (cov p) = cov (shr s u p) := by
  have h1 : chi s (cov p) = Circle.exp (2 * Real.pi * ht s p) := by
    unfold chi ht cov
    split_ifs
    · rfl
    · rfl
    · rw [mul_sub, Circle.exp_sub, div_eq_mul_inv]
  have h2 : twi s u (cov p) =
      Circle.exp (2 * Real.pi * (u * Real.sin (Real.pi * ht s p) ^ 2)) := by
    unfold twi
    rw [h1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, mul_assoc 2, Real.cos_two_mul,
      Real.cos_sq']
    congr 1
    ring
  rw [shr_apply, cov_add, tor, h2]
  unfold cov dir lat
  split_ifs <;> first | (exfalso; omega) | simp

private lemma contMDiff_tor (s : ℕ) : ContMDiff (𝓘(ℝ).prod torusModel) torusModel ∞
    (fun p : ℝ × (Circle × Circle) => tor s p.1 p.2) := by
  have h1 : ContMDiff (𝓘(ℝ).prod torusModel) (𝓡 1) ∞
      (fun p : ℝ × (Circle × Circle) => p.2.1) := contMDiff_fst.comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ).prod torusModel) (𝓡 1) ∞
      (fun p : ℝ × (Circle × Circle) => p.2.2) := contMDiff_snd.comp contMDiff_snd
  have hchi : ContMDiff (𝓘(ℝ).prod torusModel) (𝓡 1) ∞
      (fun p : ℝ × (Circle × Circle) => chi s p.2) := by
    unfold chi
    split_ifs
    · exact h2
    · exact h1
    · exact h1.mul h2.inv
  have := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  have hre : ContMDiff (𝓘(ℝ).prod torusModel) 𝓘(ℝ) ∞
      (fun p : ℝ × (Circle × Circle) => (chi s p.2 : ℂ).re) :=
    Complex.reCLM.contDiff.contMDiff.comp (hcoe.comp hchi)
  have hfst : ContMDiff (𝓘(ℝ).prod torusModel) 𝓘(ℝ) ∞
      (fun p : ℝ × (Circle × Circle) => p.1) := contMDiff_fst
  have htw : ContMDiff (𝓘(ℝ).prod torusModel) (𝓡 1) ∞
      (fun p : ℝ × (Circle × Circle) => twi s p.1 p.2) :=
    contMDiff_circleExp.comp
      ((show ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * (Real.pi * (1 - p.2)) by fun_prop).contMDiff.comp
        (hfst.prodMk_space hre))
  unfold tor
  refine ContMDiff.prodMk (h1.mul ?_) (h2.mul ?_)
  · split_ifs
    · exact contMDiff_const
    · exact htw
  · split_ifs
    · exact contMDiff_const
    · exact htw

/-- The shear of the torus as a diffeomorphism. -/
private noncomputable def torDiffeo (s : ℕ) (u : ℝ) :
    Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞ where
  toFun := tor s u
  invFun := tor s (-u)
  left_inv q := by rw [tor_tor, add_neg_cancel, tor_zero]
  right_inv q := by rw [tor_tor, neg_add_cancel, tor_zero]
  contMDiff_toFun := (contMDiff_tor s).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_tor s).comp (contMDiff_const.prodMk contMDiff_id)

/-- The products of shears of the torus with cyclically increasing slopes. -/
private noncomputable def ff :
    ℕ → Diffeomorph torusModel torusModel (Circle × Circle) (Circle × Circle) ∞
  | 0 => Diffeomorph.refl _ _ _
  | i + 1 => (torDiffeo i 27).trans (ff i)

private lemma cov_gg (n : ℕ) (p : ℝ × ℝ) : cov (gg n p) = ff n (cov p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [gg_succ, ih, ← tor_cov]
    rfl

private lemma isIsotopicToId_ff (n : ℕ) : IsIsotopicToId (ff n) := by
  induction n with
  | zero => exact ⟨fun p => p.2, contMDiff_snd, fun _ => rfl, fun _ => rfl, fun _ =>
      ⟨Diffeomorph.refl _ _ _, fun _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨H, h1, h2, h3, h4⟩ := ih
    refine ⟨fun p => H (p.1, tor n (p.1 * 27) p.2), ?_, fun q => ?_, fun q => ?_, fun t => ?_⟩
    · have hfst : ContMDiff (𝓘(ℝ).prod torusModel) 𝓘(ℝ) ∞
          (fun p : ℝ × (Circle × Circle) => p.1) := contMDiff_fst
      exact h1.comp (hfst.prodMk ((contMDiff_tor n).comp
        (((show ContDiff ℝ ∞ fun x : ℝ => x * 27 by fun_prop).contMDiff.comp hfst).prodMk
          contMDiff_snd)))
    · simp only [zero_mul, tor_zero, h2]
    · simp only [one_mul, h3]
      rfl
    · obtain ⟨g, hg⟩ := h4 t
      exact ⟨(torDiffeo n (t * 27)).trans g, fun q => hg _⟩

/-! ### Conclusion -/

private lemma int_valued_const {u : ℝ → ℝ} (hu : Continuous u) (h : ∀ t, ∃ m : ℤ, u t = m)
    (t : ℝ) : u t = u 0 := by
  obtain ⟨m, hm⟩ := h t
  obtain ⟨k, hk⟩ := h 0
  by_contra hne
  have h1 : m ≠ k := fun h' => hne (by rw [hm, hk, h'])
  have h2 : ∃ j : ℤ, ((j : ℝ) + 1 / 2) ∈ range u := by
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · have h4 : (m : ℝ) + 1 ≤ k := by exact_mod_cast h3
      exact ⟨m, mem_range_of_exists_le_of_exists_ge hu ⟨t, by rw [hm]; linarith⟩
        ⟨0, by rw [hk]; linarith⟩⟩
    · have h4 : (k : ℝ) + 1 ≤ m := by exact_mod_cast h3
      exact ⟨k, mem_range_of_exists_le_of_exists_ge hu ⟨0, by rw [hk]; linarith⟩
        ⟨t, by rw [hm]; linarith⟩⟩
  obtain ⟨j, x, hx⟩ := h2
  obtain ⟨i, hi⟩ := h x
  rw [hi] at hx
  have h5 : (2 * i : ℝ) = 2 * j + 1 := by linarith
  have h6 : 2 * i = 2 * j + 1 := by exact_mod_cast h5
  omega

private lemma exists_const_lat {P P' : ℝ → ℝ × ℝ} (hP : Continuous P) (hP' : Continuous P')
    (h : ∀ t, cov (P t) = cov (P' t)) : ∃ c, ∀ t, P t = P' t + lat c := by
  have h1 : ∀ t, ∃ n, P t = P' t + lat n := fun t => exists_of_cov_eq (h t)
  obtain ⟨c, hc⟩ := h1 0
  refine ⟨c, fun t => ?_⟩
  have e1 := int_valued_const (u := fun t => (P t).1 - (P' t).1) (by fun_prop) (fun t => by
    obtain ⟨n, hn⟩ := h1 t
    exact ⟨n.1, by simp [hn, lat]⟩) t
  have e2 := int_valued_const (u := fun t => (P t).2 - (P' t).2) (by fun_prop) (fun t => by
    obtain ⟨n, hn⟩ := h1 t
    exact ⟨n.2, by simp [hn, lat]⟩) t
  have e3 := congrArg Prod.fst hc
  have e4 := congrArg Prod.snd hc
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2 e3 e4
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add]; linarith
  · simp only [Prod.snd_add]; linarith

/--
Resolved false: Bowden, Hensel and Webb prove that for every genus `g ≥ 1` the identity component
`Diff₀(S_g)` of the diffeomorphism group of the closed oriented surface `S_g` is not uniformly
perfect and has unbounded fragmentation norm `‖f‖_Frag = min {N | f = h₁ ⋯ h_N, supp(hᵢ) ⊂ Uᵢ ≅
Bⁿ}`, answering the question of Burago, Ivanov and Polterovich; the torus is the case `g = 1`, so no
constant `C` works. Source: D. Burago (joint work with S. Ivanov and L. Polterovich), Quasi-norms on
groups of geometric origin, in Geometric Group Theory, Hyperbolic Dynamics and Symplectic Geometry,
Oberwolfach Reports 3 (2006), no. 33, pp. 2022-2023, Definition 4 and Open Problems, DOI
10.4171/OWR/2006/33; resolution: J. Bowden, S. Hensel and R. Webb, Quasi-morphisms on surface
diffeomorphism groups, J. Amer. Math. Soc. 35 (2022), 211-231, DOI 10.1090/jams/981,
arXiv:1909.07164, Corollary 1.3 (= Corollary 5.2): for g ≥ 1 the group Diff₀(S_g) is not uniformly
perfect and has unbounded fragmentation norm; Definition 2.3 (fragmentation norm); Section 5.2 (the
torus), https://arxiv.org/abs/1909.07164.
-/
public theorem torusFragmentationBounded_refuted : ¬ torusFragmentationBounded := by
  rintro ⟨C, hC⟩
  obtain ⟨l, hlen, hl, hf⟩ := hC (ff (60 * C + 2)) (isIsotopicToId_ff _)
  obtain ⟨L, h1, h2, h3⟩ := exists_lifts l hl
  obtain ⟨c, hc⟩ := exists_const_lat (P := fun t => compList L (base t))
    (P' := fun t => gg (60 * C + 2) (base t)) ((compList L).continuous.comp isCurve_base.cont)
    ((gg (60 * C + 2)).continuous.comp isCurve_base.cont) fun t => by
      rw [h3, cov_gg, hf]
  have h4 := length_bound L h2 hc
  omega

end MathlibExt.Topology.TorusFragmentationNormOWR1319Problem008Wanted
