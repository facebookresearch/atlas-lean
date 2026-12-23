/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sums of caustic-cut segment lengths of odd N-periodics in the elliptic billiard (k₁₁₈)

Reznik, Garcia and Koiller, Eighty New Invariants of N-Periodics in the Elliptic Billiard, Table 2,
invariant `k₁₁₈`: for odd `N`, the sums `∑ l_i` and `∑ r_i` are invariant over the Poncelet family
of `N`-periodic billiard orbits in an ellipse tangent to a fixed confocal caustic, with common value
`L/2`, `L` the perimeter; the caustic contact point `P''_i` of the side `P_i P_{i+1}` cuts it into
`l_i = |P''_i - P_i|` and `r_i = |P_{i+1} - P''_i|`.
-/

module

public import MathlibExt.Dynamics.EllipticBilliardPonceletShared
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathlibExt.Dynamics.EllipticBilliardOddSegmentSumsAMR50Problem0009Wanted

/-!
Source: D. Reznik, R. Garcia and J. Koiller, Eighty New Invariants of N-Periodics in the Elliptic
Billiard, arXiv:2004.12497v11 (2020; Arnold Math. J. 7 (2021), 341-355), Table 2, invariant k₁₁₈.
UnsolvedMath record UM-05100009 (`AMR-050-0009`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The table is the ellipse `x²/a² + y²/b² = 1`, `0 < b < a`, in standard position (the invariant is
unchanged by isometries); the caustic is the confocal ellipse `x²/(a² - λ) + y²/(b² - λ) = 1`, `0 <
λ < b²`; the Poncelet family is the set of `N`-periodic orbits with turning number one
(`PonceletOrbit a b λ N` of `MathlibExt/Dynamics/EllipticBilliardPonceletShared.lean`: vertices `(a
cos tᵢ, b sin tᵢ)` with `t` strictly increasing and `t (i + N) = t i + 2π`, every side touching the
caustic at an interior point `P''_i`). `l_i = |P''_i - P_i|`, `r_i = |P_{i+1} - P''_i|`, sums and
products over one period `i < N`. `N ≥ 3` excludes the degenerate two-periodic orbits along the
axes. Stachel writes `r_i = |Q_{i-1} P_i|`, which is `r_{i-1}` here; the sums over a period are the
same. Only turning number one is formalized (the family the source computes); Stachel's theorem also
covers self-intersecting orbits. Numerically `∑ l_i = ∑ r_i = L/2` on every family checked (`a/b ∈
{1.1, 1.5, 2, 3}`, odd `N ≤ 11`, eight orbits each, spread below `1e-13`).
-/

open MathlibExt.Dynamics.EllipticBilliardPonceletShared

/-- Reznik–Garcia–Koiller, invariant `k₁₁₈`: for odd `N`, the sums `∑ l_i` and `∑ r_i` of the
segment lengths cut on the sides by the caustic contact points both equal half the perimeter, and
they are the same for every orbit of the Poncelet family of `N`-periodic orbits (turning number
one) tangent to a fixed confocal elliptic caustic. -/
@[expose] public def oddSegmentSumsInvariant : Prop :=
  ∀ (a b lam : ℝ) (N : ℕ), 0 < b → b < a → 0 < lam → lam < b ^ 2 → 3 ≤ N → Odd N →
    (∀ O : PonceletOrbit a b lam N,
      ∑ i ∈ Finset.range N, O.l i = O.perimeter / 2 ∧
        ∑ i ∈ Finset.range N, O.r i = O.perimeter / 2) ∧
    ∀ O O' : PonceletOrbit a b lam N,
      ∑ i ∈ Finset.range N, O.l i = ∑ i ∈ Finset.range N, O'.l i ∧
        ∑ i ∈ Finset.range N, O.r i = ∑ i ∈ Finset.range N, O'.r i

open Real

noncomputable section

variable {a b lam : ℝ} {N : ℕ}

-- A and B are the semiaxes of the caustic. Both scale factors exceed one.
structure Axes (a b lam : ℝ) where
  A : ℝ
  B : ℝ
  posA : 0 < A
  posB : 0 < B
  sqA : A ^ 2 = a ^ 2 - lam
  sqB : B ^ 2 = b ^ 2 - lam
  ltA : A < a
  ltB : B < b

namespace Axes

variable (E : Axes a b lam)

def c := a / E.A
def d := b / E.B

theorem hc : 1 < E.c := (one_lt_div E.posA).2 E.ltA
theorem hd : 1 < E.d := (one_lt_div E.posB).2 E.ltB

-- The equation of incidence between an outer vertex and a caustic tangent
-- is symmetric in the eccentric anomalies. A side consists of two such steps.
def score (t s : ℝ) := E.c * cos t * cos s + E.d * sin t * sin s

def Step (t s : ℝ) := E.score t s = 1 ∧ t < s ∧ s < t + π

def gap (t s : ℝ) := euclidDist (ellipsePoint a b t) (ellipsePoint E.A E.B s)

theorem gap_symm (t s : ℝ) : E.gap t s = E.gap s t := by
  unfold gap euclidDist ellipsePoint
  dsimp only
  congr 1
  linear_combination (cos s ^ 2 - cos t ^ 2) * E.sqA + (sin s ^ 2 - sin t ^ 2) * E.sqB +
    lam * sin_sq_add_cos_sq t - lam * sin_sq_add_cos_sq s

-- In the phase coordinate every step is a translation. Its length differs
-- from the corresponding arc of the caustic by a constant.
structure Coordinates where
  phase : ℝ → ℝ
  arc : ℝ → ℝ
  δ : ℝ
  p : ℝ
  k : ℝ
  q : ℝ
  mono : StrictMono phase
  phase_pi : ∀ t, phase (t + π) = phase t + p
  arc_pi : ∀ t, arc (t + π) = arc t + q
  advance : ∀ {t s}, E.Step t s → phase s = phase t + δ
  length : ∀ {t s}, E.Step t s → E.gap t s = arc s - arc t + k

theorem score_symm (t s : ℝ) : E.score t s = E.score s t := by unfold score; ring

theorem score_self (t : ℝ) : 1 < E.score t t := by
  unfold score
  have hc := mul_nonneg (sub_nonneg.mpr E.hc.le) (sq_nonneg (cos t))
  by_cases h : sin t = 0
  · have h' : cos t ^ 2 = 1 := by simpa [h] using sin_sq_add_cos_sq t
    rw [h, mul_zero, add_zero, mul_assoc, ← sq, h', mul_one]
    exact E.hc
  · linarith [mul_pos (sub_pos.mpr E.hd) (sq_pos_of_ne_zero h), sin_sq_add_cos_sq t]

def slope (t s : ℝ) := -(E.c * cos t) * sin s + E.d * sin t * cos s

theorem rotate (t s u : ℝ) :
    E.score t u = E.score t s * cos (u - s) + E.slope t s * sin (u - s) := by
  unfold score slope
  rw [cos_sub, sin_sub]
  linear_combination -(E.c * cos t * cos u + E.d * sin t * sin u) * sin_sq_add_cos_sq s

theorem sign {t s : ℝ} (h : E.score t s = 1) : 0 < E.slope t s * sin (t - s) := by
  have h' := E.rotate t s t
  rw [h, one_mul] at h'
  linarith [E.score_self t, cos_le_one (t - s)]

-- The sum of the two anomalies parametrises all forward steps smoothly.
-- This lets us prove constancy along the whole incidence curve by differentiation.
theorem param : ∃ f g : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ g ∧
    (∀ x, E.Step (f x) (g x)) ∧ ∀ t s, E.Step t s → ∃ x, f x = t ∧ g x = s := by
  let r (x : ℝ) := (2 + (E.d - E.c) * cos x) / (E.c + E.d)
  have hp : 0 < E.c + E.d := by linarith [E.hc, E.hd]
  have hr (x : ℝ) : -1 < r x ∧ r x < 1 := by
    unfold r
    rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
    have hm := neg_one_le_cos x
    have hM := cos_le_one x
    have hc := E.hc
    have hd := E.hd
    rcases le_total E.c E.d with h | h <;>
      constructor <;> nlinarith
  have he (t s : ℝ) : E.score t s = 1 ↔ cos (s - t) = r (t + s) := by
    unfold r score
    rw [eq_div_iff hp.ne', cos_sub, cos_add]
    constructor <;> intro h <;> linarith
  let w (x : ℝ) := arccos (r x)
  have hw : Differentiable ℝ w := by
    have dr : Differentiable ℝ r := by unfold r; fun_prop
    intro x
    exact (differentiableAt_arccos.mpr ⟨(hr x).1.ne', (hr x).2.ne⟩).comp x (dr x)
  refine ⟨fun x => (x - w x) / 2, fun x => (x + w x) / 2, by fun_prop, by fun_prop, ?_, ?_⟩
  · intro x
    have h₁ : 0 < w x := arccos_pos.mpr (hr x).2
    have h₂ : w x < π := arccos_lt_pi.mpr (hr x).1
    refine ⟨(he _ _).mpr ?_, by linarith, by linarith⟩
    rw [show (x + w x) / 2 - (x - w x) / 2 = w x by ring,
      show (x - w x) / 2 + (x + w x) / 2 = x by ring]
    exact cos_arccos (hr x).1.le (hr x).2.le
  · rintro t s ⟨h, ht, hs⟩
    have h' : w (t + s) = s - t := by
      unfold w
      rw [← (he _ _).mp h, arccos_cos (by linarith) (by linarith)]
    refine ⟨t + s, ?_, ?_⟩ <;> simp only [h'] <;> ring

theorem constant {F : ℝ → ℝ} (h : ∀ x, HasDerivAt F 0 x) (x : ℝ) : F x = F 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x 0

theorem primitive {v : ℝ → ℝ} (hv : Continuous v) (hp : ∀ t, v (t + π) = v t) :
    ∃ (F : ℝ → ℝ) (p : ℝ), (∀ t, HasDerivAt F (v t) t) ∧ ∀ t, F (t + π) = F t + p := by
  let F := fun t => ∫ x in (0 : ℝ)..t, v x
  have dF (t : ℝ) : HasDerivAt F (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  refine ⟨F, F (0 + π) - F 0, dF, fun t => ?_⟩
  have h (x : ℝ) : HasDerivAt (fun u => F (u + π) - F u) 0 x := by
    apply (((dF (x + π)).comp x ((hasDerivAt_id' x).add_const π)).sub (dF x)).congr_deriv
    rw [hp]; ring
  have := constant h t
  linarith

def rate (t : ℝ) := √((E.c * cos t) ^ 2 + (E.d * sin t) ^ 2 - 1)

def speed (t : ℝ) := √((E.A * sin t) ^ 2 + (E.B * cos t) ^ 2)

theorem rate_pos (t : ℝ) : 0 < E.rate t := by
  have h := E.score_self t
  unfold score at h
  apply sqrt_pos.mpr
  linarith [sq_nonneg (E.c * cos t - cos t), sq_nonneg (E.d * sin t - sin t), sin_sq_add_cos_sq t]

theorem speed_pos (t : ℝ) : 0 < E.speed t := by
  apply sqrt_pos.mpr
  by_cases h : sin t = 0
  · have h' : cos t ^ 2 = 1 := by simpa [h] using sin_sq_add_cos_sq t
    rw [h, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, mul_pow, h', mul_one]
    exact sq_pos_of_pos E.posB
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero E.posA.ne' h)) (sq_nonneg _)

theorem rate_eq {t s : ℝ} (h : E.score t s = 1) : E.rate t = |E.slope t s| := by
  have hs : E.score t s ^ 2 + E.slope t s ^ 2 = (E.c * cos t) ^ 2 + (E.d * sin t) ^ 2 := by
    unfold score slope
    linear_combination ((E.c * cos t) ^ 2 + (E.d * sin t) ^ 2) * sin_sq_add_cos_sq s
  rw [h] at hs
  unfold rate
  rw [← hs, show (1 : ℝ) ^ 2 + E.slope t s ^ 2 - 1 = E.slope t s ^ 2 by ring, sqrt_sq_eq_abs]

theorem slopes {t s : ℝ} (h : E.Step t s) :
    E.slope t s = -E.rate t ∧ E.slope s t = E.rate s := by
  obtain ⟨h, h₁, h₂⟩ := h
  have h' := (E.score_symm s t).trans h
  have hn := sin_neg_of_neg_of_neg_pi_lt (show t - s < 0 by linarith) (by linarith)
  have hp := sin_pos_of_pos_of_lt_pi (show 0 < s - t by linarith) (by linarith)
  rw [E.rate_eq h, E.rate_eq h', abs_of_neg (neg_of_mul_pos_left (E.sign h) hn.le),
    abs_of_pos (pos_of_mul_pos_left (E.sign h') hp.le), neg_neg]
  exact ⟨rfl, rfl⟩

-- Differentiating the incidence relation gives the invariant phase density.
theorem phase_deriv {f g : ℝ → ℝ} {x u v : ℝ} (df : HasDerivAt f u x) (dg : HasDerivAt g v x)
    (h : ∀ z, E.Step (f z) (g z)) : (1 / E.rate (g x)) * v = (1 / E.rate (f x)) * u := by
  have d : HasDerivAt (fun z => E.score (f z) (g z))
      (E.slope (g x) (f x) * u + E.slope (f x) (g x) * v) x := by
    apply (((df.cos.const_mul E.c).mul dg.cos).add ((df.sin.const_mul E.d).mul dg.sin)).congr_deriv
    unfold slope
    ring
  rw [show (fun z => E.score (f z) (g z)) = fun _ => 1 from funext fun z => (h z).1] at d
  have he := d.unique (hasDerivAt_const x (1 : ℝ))
  rw [(E.slopes (h x)).1, (E.slopes (h x)).2] at he
  field_simp [(E.rate_pos (f x)).ne', (E.rate_pos (g x)).ne']
  linarith

-- The displacement from the contact to the outer vertex is the slope
-- times the velocity vector of the caustic.
theorem tangent {t s : ℝ} (h : E.score t s = 1) :
    a * cos t - E.A * cos s = -E.slope t s * (E.A * sin s) ∧
    b * sin t - E.B * sin s = E.slope t s * (E.B * cos s) := by
  have ha : E.A * E.c = a := mul_div_cancel₀ a E.posA.ne'
  have hb : E.B * E.d = b := mul_div_cancel₀ b E.posB.ne'
  unfold slope
  unfold score at h
  constructor
  · linear_combination E.A * cos s * h - (E.A * E.c * cos t) * sin_sq_add_cos_sq s - cos t * ha
  · linear_combination E.B * sin s * h - (E.B * E.d * sin t) * sin_sq_add_cos_sq s - sin t * hb

def proj (t s : ℝ) := (a * cos t - E.A * cos s) * (E.A * sin s) -
    (b * sin t - E.B * sin s) * (E.B * cos s)

theorem tangent_data {t s : ℝ} (h : E.score t s = 1) :
    E.gap t s = E.rate t * E.speed s ∧ E.proj t s = -E.slope t s * E.speed s ^ 2 := by
  obtain ⟨hx, hy⟩ := E.tangent h
  constructor
  · simp only [gap, euclidDist, ellipsePoint, hx, hy, mul_pow, neg_sq, ← mul_add,
      sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs, E.rate_eq h, speed]
  · unfold proj speed
    rw [hx, hy, sq_sqrt (by positivity)]
    ring

-- Along a forward step the partial derivatives of the gap are the signed
-- caustic speeds. For the first variable, use confocality to exchange the
-- anomalies, so that both derivatives can be computed at a point of tangency.
theorem gap_deriv {f g : ℝ → ℝ} {x u v : ℝ} (df : HasDerivAt f u x) (dg : HasDerivAt g v x)
    (h : E.Step (f x) (g x)) : HasDerivAt (fun z => E.gap (f z) (g z))
      (E.speed (g x) * v - E.speed (f x) * u) x := by
  have h' := (E.score_symm (g x) (f x)).trans h.1
  obtain ⟨hg, hp⟩ := E.tangent_data h.1
  obtain ⟨hg', hp'⟩ := E.tangent_data h'
  rw [E.gap_symm] at hg'
  rw [(E.slopes h).1, neg_neg] at hp
  rw [(E.slopes h).2] at hp'
  have hpos : 0 < E.gap (f x) (g x) := hg.symm ▸ mul_pos (E.rate_pos _) (E.speed_pos _)
  have hs := sqrt_pos.mp hpos
  have hd := (((df.cos.const_mul a).sub (dg.cos.const_mul E.A)).pow 2).add
    (((df.sin.const_mul b).sub (dg.sin.const_mul E.B)).pow 2)
  apply (hd.sqrt hs.ne').congr_deriv
  change _ / (2 * E.gap (f x) (g x)) = _
  rw [div_eq_iff (mul_pos zero_lt_two hpos).ne']
  have h₁ : E.proj (f x) (g x) = E.gap (f x) (g x) * E.speed (g x) := by rw [hp, hg]; ring
  have h₂ : E.proj (g x) (f x) = -(E.gap (f x) (g x) * E.speed (f x)) := by rw [hp', hg']; ring
  unfold proj at h₁ h₂
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply]
  linear_combination 2 * v * h₁ + 2 * u * h₂ +
    (2 * u * sin (f x) * cos (f x)) * E.sqA - (2 * u * sin (f x) * cos (f x)) * E.sqB

theorem coordinates : Nonempty E.Coordinates := by
  obtain ⟨f, g, df, dg, step, cover⟩ := E.param
  have cr : Continuous (fun t => 1 / E.rate t) :=
    continuous_const.div (by unfold rate; fun_prop) (fun t => (E.rate_pos t).ne')
  have cs : Continuous E.speed := by unfold speed; fun_prop
  obtain ⟨F, p, dF, pF⟩ := primitive cr (by intro t; simp [rate, cos_add_pi, sin_add_pi])
  obtain ⟨G, q, dG, pG⟩ := primitive cs (by intro t; simp [speed, cos_add_pi, sin_add_pi])
  refine ⟨F, G, F (g 0) - F (f 0), p, E.gap (f 0) (g 0) - (G (g 0) - G (f 0)), q,
    strictMono_of_hasDerivAt_pos dF (fun t => one_div_pos.mpr (E.rate_pos t)), pF, pG, ?_, ?_⟩
  · have h (x : ℝ) : HasDerivAt (fun z => F (g z) - F (f z)) 0 x := by
      apply (((dF _).comp x (dg x).hasDerivAt).sub ((dF _).comp x (df x).hasDerivAt)).congr_deriv
      exact sub_eq_zero.mpr (E.phase_deriv (df x).hasDerivAt (dg x).hasDerivAt step)
    intro t s hs
    obtain ⟨x, rfl, rfl⟩ := cover t s hs
    have := constant h x
    linarith
  · have h (x : ℝ) : HasDerivAt (fun z => E.gap (f z) (g z) - (G (g z) - G (f z))) 0 x := by
      apply ((E.gap_deriv (df x).hasDerivAt (dg x).hasDerivAt (step x)).sub
        (((dG _).comp x (dg x).hasDerivAt).sub ((dG _).comp x (df x).hasDerivAt))).congr_deriv
      exact sub_self _
    intro t s hs
    obtain ⟨x, rfl, rfl⟩ := cover t s hs
    have := constant h x
    linarith

-- Lift the anomaly of a point on the caustic to the turn beginning at t.
theorem lift_contact {P : ℝ × ℝ} (hp : OnCaustic a b lam P) (t : ℝ) :
    ∃ s, P = ellipsePoint E.A E.B s ∧ t ≤ s ∧ s < t + 2 * π := by
  unfold OnCaustic at hp
  rw [← E.sqA, ← E.sqB, ← div_pow, ← div_pow] at hp
  have circle (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : ∃ z, cos z = x ∧ sin z = y := by
    have hc := cos_arccos (x := x) (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg y])
    have hs : sin (arccos x) ^ 2 = y ^ 2 := by
      have h' := sin_sq_add_cos_sq (arccos x)
      rw [hc] at h'
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs | hs
    · exact ⟨_, hc, hs⟩
    · exact ⟨-arccos x, by rw [cos_neg, hc], by rw [sin_neg, hs, neg_neg]⟩
  obtain ⟨z, hx, hy⟩ := circle _ _ hp
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * π) z t
  rw [zsmul_eq_mul] at hn
  refine ⟨_, ?_, hn⟩
  simp only [ellipsePoint, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, hx, hy,
    mul_div_cancel₀ _ E.posA.ne', mul_div_cancel₀ _ E.posB.ne']

theorem incidence (O : PonceletOrbit a b lam N) (i : ℕ) {s : ℝ}
    (hs : O.contact i = ellipsePoint E.A E.B s) :
    E.score s (O.anomaly i) = 1 ∧ E.score s (O.anomaly (i + 1)) = 1 := by
  let L : ℝ × ℝ → ℝ := fun x => (O.contact i).1 / (a ^ 2 - lam) * x.1 +
    (O.contact i).2 / (b ^ 2 - lam) * x.2
  have h₁ : L (O.contact i) = 1 := by
    unfold L
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sq, ← sq]
    exact O.contact_onCaustic i
  have h₂ : L (O.vertex (i + 1)) = L (O.vertex i) := by
    unfold L PonceletOrbit.vertex
    linear_combination O.side_tangent i
  have h₃ : L (O.vertex i) = 1 := by
    obtain ⟨u, v, _, _, huv, h⟩ := O.contact_mem_side i
    have he : L (O.contact i) = u * L (O.vertex i) + v * L (O.vertex (i + 1)) := by
      conv => lhs; arg 1; rw [← h]
      simp only [L, PonceletOrbit.vertex, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    rw [h₂, ← add_mul, huv, one_mul] at he
    exact he.symm.trans h₁
  have score_eq (j : ℕ) : E.score s (O.anomaly j) = L (O.vertex j) := by
    unfold L score c d PonceletOrbit.vertex
    rw [hs, ← E.sqA, ← E.sqB]
    simp only [ellipsePoint]
    field_simp [E.posA.ne', E.posB.ne']
  rw [score_eq, score_eq, h₂, h₃]
  trivial

-- A chord turning by at most π meets the caustic at an intermediate anomaly.
theorem short_chord {t u : ℝ} {P : ℝ × ℝ} (htu : t < u) (hu : u ≤ t + π)
    (hP : OnCaustic a b lam P)
    (h : ∀ s, P = ellipsePoint E.A E.B s → E.score s t = 1 ∧ E.score s u = 1) :
    ∃ s, P = ellipsePoint E.A E.B s ∧ E.Step t s ∧ E.Step s u := by
  obtain ⟨s, hs, hlo, hhi⟩ := E.lift_contact hP t
  obtain ⟨ht, hu'⟩ := h s hs
  have huπ : u < t + π := by
    apply lt_of_le_of_ne hu
    intro he
    rw [he, score, cos_add_pi, sin_add_pi] at hu'
    unfold score at ht
    linarith
  have sn := sin_pos_of_pos_of_lt_pi (show 0 < u - t by linarith) (by linarith)
  have co : cos (u - t) < 1 := by
    simpa using strictAntiOn_cos (show 0 ∈ Set.Icc (0 : ℝ) π from ⟨le_rfl, pi_pos.le⟩)
      (show u - t ∈ Set.Icc (0 : ℝ) π from ⟨by linarith, by linarith⟩) (by linarith)
  have st : 0 < sin (s - t) := by
    have he := E.rotate s t u
    rw [ht, hu'] at he
    have hpos : 0 < E.slope s t :=
      pos_of_mul_pos_left (by linarith : 0 < E.slope s t * sin (u - t)) sn.le
    exact pos_of_mul_pos_right (E.sign ht) hpos.le
  have su : sin (s - u) < 0 := by
    have he := E.rotate s u t
    rw [ht, hu', ← neg_sub u t, cos_neg, sin_neg] at he
    have hn : E.slope s u < 0 := by
      by_contra! h'
      linarith [mul_nonneg h' sn.le]
    exact neg_of_mul_pos_right (E.sign hu') hn.le
  have hst : s < t + π := by
    by_contra! h'
    have hn := sin_nonpos_of_nonpos_of_neg_pi_le (show s - t - 2 * π ≤ 0 by linarith) (by linarith)
    rw [sin_sub_two_pi] at hn
    exact st.not_ge hn
  have hsu : s < u := by
    by_contra! h'
    exact su.not_ge (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  refine ⟨s, hs, ⟨(E.score_symm t s).trans ht, ?_, hst⟩, hu', hsu, by linarith⟩
  exact lt_of_le_of_ne hlo (by intro he; rw [he, sub_self, sin_zero] at st; exact lt_irrefl _ st)

theorem contact_steps (C : E.Coordinates) (hN : 3 ≤ N) (O : PonceletOrbit a b lam N) (i : ℕ) :
    ∃ s, O.contact i = ellipsePoint E.A E.B s ∧ E.Step (O.anomaly i) s ∧
      E.Step s (O.anomaly (i + 1)) := by
  have hi (j : ℕ) := O.anomaly_strictMono (Nat.lt_succ_self j)
  refine E.short_chord (hi i) ?_ (O.contact_onCaustic i) (fun _ => E.incidence O i)
  -- A longer chord would retrace the next one in reverse, contradicting strict order.
  by_contra! h
  have hlast := O.anomaly_strictMono (show i + 1 + 1 < i + N by omega)
  rw [O.anomaly_add_period] at hlast
  obtain ⟨s, _, h₁, h₂⟩ := E.short_chord (hi (i + 1)) (by linarith)
    (O.contact_onCaustic (i + 1)) (fun _ => E.incidence O (i + 1))
  obtain ⟨z, _, h₃, h₄⟩ := E.short_chord ((hi (i + 1)).trans hlast) (by linarith)
    (O.contact_onCaustic i) (by
      intro z hz
      obtain ⟨hx, hy⟩ := E.incidence O i hz
      exact ⟨hy, by simpa only [score, cos_add_two_pi, sin_add_two_pi] using hx⟩)
  have hlt := C.mono hlast
  rw [C.advance h₂, C.advance h₁, C.advance h₄, C.advance h₃] at hlt
  exact lt_irrefl _ hlt

theorem split_side (O : PonceletOrbit a b lam N) (i : ℕ) :
    euclidDist (O.vertex i) (O.vertex (i + 1)) = O.l i + O.r i := by
  have hc : O.contact i ∈ openSegment ℝ (O.vertex i) (O.vertex (i + 1)) := O.contact_mem_side i
  obtain ⟨u, v, hu, hv, huv, h⟩ := hc
  have mul (w x y : ℝ) (hw : 0 < w) :
      √((w * x) ^ 2 + (w * y) ^ 2) = w * √(x ^ 2 + y ^ 2) := by
    rw [mul_pow, mul_pow, ← mul_add, sqrt_mul (sq_nonneg _), sqrt_sq hw.le]
  have left (x y : ℝ) : u * x + v * y - x = -(v * (x - y)) := by
    linear_combination x * huv
  have right (x y : ℝ) : y - (u * x + v * y) = -(u * (x - y)) := by
    linear_combination -y * huv
  rw [PonceletOrbit.l, PonceletOrbit.r, ← h]
  simp only [euclidDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    left, right, neg_sq]
  rw [mul _ _ _ hv, mul _ _ _ hu, ← add_mul, add_comm v, huv, one_mul]

variable {E}

-- Oddness identifies the contact on a side with the antipode, on the
-- inner ellipse, of a shifted vertex on the outer ellipse.
theorem orbit_sums (C : E.Coordinates) (hN : 3 ≤ N) (hodd : Odd N)
    (O : PonceletOrbit a b lam N) :
    (∑ i ∈ Finset.range N, O.l i) = ∑ i ∈ Finset.range N, O.r i ∧
    O.perimeter = 2 * C.q + N * (2 * C.k) := by
  choose s hs h₁ h₂ using E.contact_steps C hN O
  have hl (i : ℕ) : O.l i = C.arc (s i) - C.arc (O.anomaly i) + C.k := by
    rw [← C.length (h₁ i), PonceletOrbit.l, hs, PonceletOrbit.vertex]
    unfold gap euclidDist
    rw [← neg_sub (ellipsePoint a b (O.anomaly i)).1, neg_sq,
      ← neg_sub (ellipsePoint a b (O.anomaly i)).2, neg_sq]
  have hr (i : ℕ) : O.r i = C.arc (O.anomaly (i + 1)) - C.arc (s i) + C.k := by
    rw [← C.length (h₂ i), E.gap_symm, PonceletOrbit.r, hs]
    rfl
  have hφ (i n : ℕ) : C.phase (O.anomaly (i + n)) = C.phase (O.anomaly i) + n * (2 * C.δ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, C.advance (h₂ _), C.advance (h₁ _), ih, Nat.cast_succ]
      ring
  have hp : (N : ℝ) * C.δ = C.p := by
    have h := hφ 0 N
    rw [O.anomaly_add_period, show ∀ x : ℝ, x + 2 * π = x + π + π by intro; ring,
      C.phase_pi, C.phase_pi] at h
    linarith
  constructor
  · obtain ⟨m, hm⟩ := hodd
    have hm' : (N : ℝ) = 2 * m + 1 := by exact_mod_cast hm
    have shift (i : ℕ) : O.r (i + m) = O.l i := by
      have ht : O.anomaly (i + m + 1) = s i + π := by
        apply C.mono.injective
        rw [C.advance (h₂ _), C.advance (h₁ _), hφ, C.phase_pi, C.advance (h₁ _)]
        rw [hm'] at hp
        linarith
      have hu : s (i + m) = O.anomaly i + π := by
        apply C.mono.injective
        rw [C.advance (h₁ _), hφ, C.phase_pi]
        rw [hm'] at hp
        linarith
      rw [hr, hl, ht, hu, C.arc_pi, C.arc_pi]
      ring
    have per (i : ℕ) : O.r (N + i) = O.r i := by
      have hu : s (i + N) = s i + π + π := by
        apply C.mono.injective
        rw [C.advance (h₁ _), hφ, C.phase_pi, C.phase_pi, C.advance (h₁ _)]
        linarith
      rw [Nat.add_comm N, hr, hr, hu, show i + N + 1 = i + 1 + N by omega,
        O.anomaly_add_period, show ∀ x : ℝ, x + 2 * π = x + π + π by intro; ring]
      simp only [C.arc_pi]
      ring
    have h := Finset.sum_range_add O.r m N
    rw [Nat.add_comm m N, Finset.sum_range_add] at h
    simp only [per, Nat.add_comm m, shift] at h
    linarith
  · have edge (i : ℕ) : euclidDist (O.vertex i) (O.vertex (i + 1)) =
        (C.arc (O.anomaly (i + 1)) - C.arc (O.anomaly i)) + 2 * C.k := by
      rw [split_side, hl, hr]
      ring
    unfold PonceletOrbit.perimeter
    simp only [edge, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_range_sub (fun i => C.arc (O.anomaly i)),
      show O.anomaly N = O.anomaly 0 + 2 * π by simpa using O.anomaly_add_period 0,
      show ∀ x : ℝ, x + 2 * π = x + π + π by intro; ring, C.arc_pi, C.arc_pi]
    ring

end Axes

end

/--
Resolved true: Stachel proves `∑ l_i = ∑ r_i = L/2` for every periodic billiard with odd `N`
(Theorem 4.5) and that the perimeter `L` is the same for all orbits of the family (Lemma 4.4).
Source: D. Reznik, R. Garcia and J. Koiller, Eighty New Invariants of N-Periodics in the Elliptic
Billiard, arXiv:2004.12497v11 (2020; Arnold Math. J. 7 (2021), 341-355), Table 2, invariant k₁₁₈;
resolution: H. Stachel, The geometry of billiards in ellipses and their Poncelet grids, J. Geom. 112
(2021), Paper No. 40; arXiv:2105.03362, Theorem 4.5: in each N-sided periodic billiard opposite
segments are congruent, and for odd N, Σ l_i = Σ r_i = L_e/2; Lemma 4.4: the length L_e of a
periodic N-sided billiard with an ellipse as caustic is independent of the initial vertex; Section
4.2 presents these as new proofs of the invariant k118 of [RGK, Table 2],
https://doi.org/10.1007/s00022-021-00606-2.
-/
public theorem oddSegmentSumsInvariant_holds : oddSegmentSumsInvariant := by
  intro a b lam N hb hab hlam hsmall hN hodd
  have ha := hb.trans hab
  have hA : 0 < a ^ 2 - lam := by nlinarith
  have hB : 0 < b ^ 2 - lam := by linarith
  let E : Axes a b lam := ⟨_, _, sqrt_pos.2 hA, sqrt_pos.2 hB, sq_sqrt hA.le, sq_sqrt hB.le,
    (sq_lt_sq₀ (sqrt_nonneg _) ha.le).mp (by rw [sq_sqrt hA.le]; linarith),
    (sq_lt_sq₀ (sqrt_nonneg _) hb.le).mp (by rw [sq_sqrt hB.le]; linarith)⟩
  obtain ⟨C⟩ := E.coordinates
  have half (O : PonceletOrbit a b lam N) :
      ∑ i ∈ Finset.range N, O.l i = O.perimeter / 2 ∧
        ∑ i ∈ Finset.range N, O.r i = O.perimeter / 2 := by
    have h := (Axes.orbit_sums C hN hodd O).1
    have hsum : O.perimeter = ∑ i ∈ Finset.range N, O.l i + ∑ i ∈ Finset.range N, O.r i := by
      simp only [PonceletOrbit.perimeter, Axes.split_side, Finset.sum_add_distrib]
    constructor <;> linarith
  refine ⟨half, fun O O' => ?_⟩
  rw [(half O).1, (half O).2, (half O').1, (half O').2,
    (Axes.orbit_sums C hN hodd O).2, (Axes.orbit_sums C hN hodd O').2]
  exact ⟨rfl, rfl⟩

end MathlibExt.Dynamics.EllipticBilliardOddSegmentSumsAMR50Problem0009Wanted
