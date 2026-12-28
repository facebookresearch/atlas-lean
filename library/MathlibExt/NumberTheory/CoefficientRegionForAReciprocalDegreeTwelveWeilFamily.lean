/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Real coefficient region of a reciprocal family
-/
namespace ReciprocalWeilRegion
open Complex Polynomial
private def cubic (a b : ℝ) (z : ℂ) : ℂ :=
  z ^ 3 - a * z + b

private noncomputable def pol (a b : ℝ) : ℂ[X] :=
  (X ^ 4 + 4) ^ 3 - C (a : ℂ) * X ^ 4 * (X ^ 4 + 4) + C (b : ℂ) * X ^ 6

private noncomputable def tr (x : ℂ) :=
  x ^ 2 + 4 / x ^ 2

private def good (a b : ℝ) : Prop :=
  0 ≤ a ∧ 27 * b ^ 2 ≤ 4 * a ^ 3 ∧ 4 * a + |b| ≤ 64

private def boundedRoots (a b : ℝ) : Prop :=
  ∀ z, cubic a b z = 0 → ∃ t : ℝ, z = t ∧ -4 ≤ t ∧ t ≤ 4

private lemma factorC (a b : ℝ) :
    ∃ u v w : ℂ,
      u + v + w = 0 ∧
        u * v + u * w + v * w = -(a : ℂ) ∧
          u * v * w = -(b : ℂ) ∧ (∀ z, cubic a b z = (z - u) * (z - v) * (z - w)) := by
  let c : Cubic ℝ := ⟨1, 0, -a, b⟩; let f := Complex.ofRealHom
  have ne : c.a ≠ 0 := one_ne_zero
  obtain ⟨u, v, w, h⟩ :=
    (Cubic.splits_iff_roots_eq_three (φ := f) ne).mp (IsAlgClosed.splits _)
  have h1 := Cubic.b_eq_three_roots ne h; have h2 := Cubic.c_eq_three_roots ne h
  have h3 := Cubic.d_eq_three_roots ne h
  simp [c, f] at h1 h2 h3
  refine ⟨u, v, w, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination -h2
  · linear_combination h3
  · intro z; unfold cubic; linear_combination z ^ 2 * h1 + z * h2 + h3

private lemma realCriterion (a b : ℝ) : boundedRoots a b ↔ good a b := by
  constructor
  · intro h; obtain ⟨u, v, w, h1, h2, h3, f⟩ := factorC a b
    obtain ⟨r, rfl, r1, r2⟩ := h u (by simp [f])
    obtain ⟨s, rfl, s1, s2⟩ := h v (by simp [f])
    obtain ⟨t, rfl, t1, t2⟩ := h w (by simp [f])
    have j : r + s + t = 0 := by exact_mod_cast h1
    have k : r * s + r * t + s * t = -a := by exact_mod_cast h2
    have l : r * s * t = -b := by exact_mod_cast h3
    have fx (x : ℝ) : x ^ 3 - a * x + b = (x - r) * (x - s) * (x - t) := by
      apply Complex.ofReal_injective; push_cast; exact f (x : ℂ)
    have disc : 4 * a ^ 3 - 27 * b ^ 2 = ((r - s) * (r - t) * (s - t)) ^ 2 := by
      rw [show a = -(r * s + r * t + s * t) by linarith,
        show b = -(r * s * t) by linarith, show t = -(r + s) by
      linarith]
      ring
    have q := fx 4; have z := fx (-4)
    have uq : 0 ≤ (4 - r) * (4 - s) * (4 - t) := by positivity
    have vq : 0 ≤ (r + 4) * (s + 4) * (t + 4) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    refine
      ⟨by nlinarith [sq_nonneg r, sq_nonneg s, sq_nonneg t, sq_nonneg (r + s + t)], by
        nlinarith [sq_nonneg ((r - s) * (r - t) * (s - t))], ?_⟩
    rw [← le_sub_iff_add_le', abs_le]; constructor <;> nlinarith
  · rintro ⟨ha, hd, hb⟩ z hz
    have ir := congrArg Complex.im hz; have rr := congrArg Complex.re hz
    simp only [cubic, pow_succ, pow_zero, one_mul, add_im, sub_im, mul_im, mul_re, ofReal_re,
      ofReal_im, zero_mul, add_zero, zero_im, add_re, sub_re, sub_zero, zero_re] at ir rr
    have em : z.im = 0 := by
      by_contra e
      have prod : z.im * (3 * z.re ^ 2 - z.im ^ 2 - a) = 0 := by linear_combination ir
      have ar : a = 3 * z.re ^ 2 - z.im ^ 2 := by
        have := (mul_eq_zero.mp prod).resolve_left e; linarith
      have br : b = 2 * z.re * (z.re ^ 2 + z.im ^ 2) := by
        rw [ar] at rr
        linear_combination rr
      have eq : 4 * a ^ 3 - 27 * b ^ 2 = -4 * z.im ^ 2 * (9 * z.re ^ 2 + z.im ^ 2) ^ 2 :=
        by rw [ar, br]; ring
      have hi : 0 < z.im ^ 2 := sq_pos_of_ne_zero e
      have hp : 0 < 4 * z.im ^ 2 * (9 * z.re ^ 2 + z.im ^ 2) ^ 2 := by positivity
      nlinarith
    have eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using em)
    have cz : z.re ^ 3 - a * z.re + b = 0 := by
      rw [eq] at hz; unfold cubic at hz
      exact_mod_cast hz
    have bl := neg_abs_le b; have bu := le_abs_self b
    have ar : a ≤ 16 := by linarith [abs_nonneg b]
    refine ⟨z.re, eq, ?_, ?_⟩
    · by_contra! h
      have hp : 0 < (-4 - z.re) * (z.re ^ 2 - 4 * z.re + 16 - a) := by
        apply mul_pos (by linarith) (by nlinarith [sq_nonneg z.re])
      nlinarith
    · by_contra! h
      have hp : 0 < (z.re - 4) * (z.re ^ 2 + 4 * z.re + 16 - a) := by
        apply mul_pos (by linarith) (by nlinarith [sq_nonneg z.re])
      nlinarith

private lemma liftTrace (z : ℂ) : ∃ x : ℂ, x ≠ 0 ∧ tr x = z := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 16) (n := 2) (by decide)
  let q : ℂ := (z + y) / 2
  have e : q ^ 2 - z * q + 4 = 0 := by dsimp [q]; linear_combination hy / 4
  have h : q ≠ 0 := by intro H; rw [H] at e; norm_num at e
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq q (n := 2) (by decide)
  refine ⟨x, by intro H; subst x; simp at hx; exact h hx.symm, ?_⟩; unfold tr; rw [hx]
  field_simp; linear_combination e

private lemma circle (x : ℂ) (hx : x ≠ 0) :
    ‖x‖ = Real.sqrt 2 ↔ ∃ t : ℝ, tr x = t ∧ -4 ≤ t ∧ t ≤ 4 := by
  let q := x ^ 2; have qn : q ≠ 0 := pow_ne_zero 2 hx
  have qtr : tr x * q = q ^ 2 + 4 := by dsimp [tr, q]; field_simp
  have eq : ‖x‖ = Real.sqrt 2 ↔ normSq q = 4 := by
    rw [← Complex.sq_norm, show ‖q‖ = ‖x‖ ^ 2 by simp [q]]
    constructor
    · intro h; rw [h, Real.sq_sqrt (by norm_num)]; norm_num
    · intro h; have hn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
      have h2 : ‖x‖ ^ 2 = 2 := by nlinarith [sq_nonneg (‖x‖ ^ 2 - 2)]
      rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  rw [eq]; constructor
  · intro hn
    have hc : q * (star q) = 4 := by
      rw [show star q = starRingEnd ℂ q from rfl, Complex.mul_conj, hn]; norm_num
    have h : tr x = q + star q := by
      apply mul_right_cancel₀ qn; rw [qtr]
      linear_combination -hc
    have hr : q.re ^ 2 + q.im ^ 2 = 4 := by simpa [Complex.normSq_apply, pow_two] using hn
    refine
      ⟨2 * q.re, ?_, by nlinarith [sq_nonneg q.im, sq_nonneg (q.re + 2)], by
        nlinarith [sq_nonneg q.im, sq_nonneg (q.re - 2)]⟩
    rw [h]; apply Complex.ext <;> simp; ring
  · rintro ⟨t, ht, hl, hu⟩; rw [ht] at qtr
    have h1 := congrArg Complex.re qtr
    have h2 := congrArg Complex.im qtr
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, pow_two, add_re, re_ofNat,
      mul_im, add_zero, add_im, im_ofNat] at h1 h2
    change q.re * q.re + q.im * q.im = 4; by_cases e : q.im = 0
    · rw [e] at h1 ⊢
      have d0 : (t - 2 * q.re) ^ 2 = t ^ 2 - 16 := by linear_combination -4 * h1
      have t2 : t ^ 2 ≤ 16 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ t + 4 by linarith)]
      have r : t - 2 * q.re = 0 := by nlinarith [sq_nonneg (t - 2 * q.re)]
      nlinarith [show t = 2 * q.re by linarith, congrArg (· * q.re) r]
    · have eq : q.im * (t - 2 * q.re) = 0 := by linear_combination h2
      have tt := (mul_eq_zero.mp eq).resolve_left e; nlinarith

private lemma ev (a b : ℝ) (x : ℂ) (hn : x ≠ 0) :
    (pol a b).eval x = x ^ 6 * cubic a b (tr x) := by simp [pol, cubic, tr]; field_simp

private lemma unitRoots (a b : ℝ) :
    (∀ x : ℂ, (pol a b).eval x = 0 → ‖x‖ = Real.sqrt 2) ↔ good a b := by
  rw [← realCriterion]; constructor
  · intro h z hz; obtain ⟨x, hx, e⟩ := liftTrace z; rw [← e]; apply (circle x hx).mp
    apply h; rw [ev _ _ _ hx, e, hz, mul_zero]
  · intro h x hx; have hn : x ≠ 0 := by intro e; subst x; norm_num [pol] at hx
    rw [ev _ _ _ hn] at hx; apply (circle x hn).mpr
    exact h _ ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 6 hn))

private lemma deriv (a b : ℝ) (x : ℂ) (hn : x ≠ 0) :
    (pol a b).derivative.eval x =
      6 * x ^ 5 * cubic a b (tr x) + 2 * x * (x ^ 4 - 4) * (3 * (tr x) ^ 2 - a) * x ^ 2 :=
  by simp [pol, cubic, tr, derivative_pow]; field_simp; ring

private lemma endpoints (x : ℂ) (hx : x ≠ 0) : (tr x) ^ 2 = 16 ↔ x ^ 4 = 4 := by
  have eq : ((tr x) ^ 2 - 16) * x ^ 4 = (x ^ 4 - 4) ^ 2 := by unfold tr; field_simp; ring
  constructor
  · intro h; rw [h, sub_self, zero_mul] at eq
    exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp eq.symm)
  · intro h; rw [h, sub_self, zero_pow (by decide : 2 ≠ 0)] at eq
    linear_combination eq / 4

private lemma singular (a b : ℝ) :
    (∃ x : ℂ, (pol a b).eval x = 0 ∧ (pol a b).derivative.eval x = 0) ↔
      4 * a ^ 3 = 27 * b ^ 2 ∨ 64 - 4 * a + b = 0 ∨ -64 + 4 * a + b = 0 := by
  constructor
  · rintro ⟨x, hp, hd⟩; have hn : x ≠ 0 := by intro h; subst x; norm_num [pol] at hp
    rw [ev a b x hn] at hp
    have hc := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 6 hn)
    rw [deriv a b x hn, hc, mul_zero, zero_add] at hd
    rcases
      (by simpa [mul_eq_zero, hn] using hd :
        x ^ 4 - 4 = 0 ∨ 3 * (tr x) ^ 2 - (a : ℂ) = 0) with
      e | e
    · have q := (endpoints x hn).mpr (sub_eq_zero.mp e)
      have z : (tr x - 4) * (tr x + 4) = 0 := by linear_combination q
      rcases mul_eq_zero.mp z with h | h
      · right; left; rw [sub_eq_zero.mp h] at hc; unfold cubic at hc
        apply Complex.ofReal_injective; push_cast; linear_combination hc
      · right; right; have h' : tr x = -4 := by linear_combination h
        rw [h'] at hc; unfold cubic at hc; apply Complex.ofReal_injective; push_cast
        linear_combination hc
    · left; unfold cubic at hc
      have aa : (a : ℂ) = 3 * (tr x) ^ 2 := by linear_combination -e
      have bb : (b : ℂ) = 2 * (tr x) ^ 3 := by rw [aa] at hc; linear_combination hc
      have disc : 4 * (a : ℂ) ^ 3 = 27 * (b : ℂ) ^ 2 := by rw [aa, bb]; ring
      exact_mod_cast disc
  · intro H
    have witness (z : ℂ) (hc : cubic a b z = 0) (e : z ^ 2 = 16 ∨ 3 * z ^ 2 = (a : ℂ)) :
      ∃ x, (pol a b).eval x = 0 ∧ (pol a b).derivative.eval x = 0 := by
      obtain ⟨x, hx, hz⟩ := liftTrace z
      refine ⟨x, by rw [ev a b x hx, hz, hc, mul_zero], ?_⟩
      rw [deriv a b x hx, hz, hc, mul_zero, zero_add]; rcases e with h | h
      · rw [(endpoints _ hx).mp (by rw [hz, h]), sub_self]; ring
      · rw [h, sub_self]; ring
    rcases H with d | l | r
    · by_cases h : a = 0
      · subst a; have j : b = 0 := by nlinarith [sq_nonneg b]
        subst b; exact witness 0 (by norm_num [cubic]) (by norm_num)
      · let z : ℝ := 3 * b / (2 * a)
        have hz : 3 * z ^ 2 = a := by dsimp [z]; field_simp; linear_combination -d
        have az : 2 * a * z = 3 * b := by dsimp [z]; field_simp
        have hc : z ^ 3 - a * z + b = 0 := by linear_combination z * hz / 3 - az / 3
        apply witness (z : ℂ) (by unfold cubic; exact_mod_cast hc); right
        exact_mod_cast hz
    · apply witness 4 _ (by norm_num); unfold cubic; have e := congrArg Complex.ofReal l
      push_cast at e; linear_combination e
    · apply witness (-4) _ (by norm_num); unfold cubic
      have e := congrArg Complex.ofReal r; push_cast at e; linear_combination e

private def integral (p : ℤ × ℤ) : Prop :=
  0 ≤ p.1 ∧ 27 * p.2 ^ 2 ≤ 4 * p.1 ^ 3 ∧ 4 * p.1 + |p.2| ≤ 64

private def interior (p : ℤ × ℤ) : Prop :=
  0 ≤ p.1 ∧ 27 * p.2 ^ 2 < 4 * p.1 ^ 3 ∧ 4 * p.1 + |p.2| < 64

private instance instIntegral (p : ℤ × ℤ) : Decidable (integral p) := by
  unfold integral
  infer_instance

private instance instInterior (p : ℤ × ℤ) : Decidable (interior p) := by
  unfold interior
  infer_instance

private def box : Finset (ℤ × ℤ) :=
  Finset.Icc 0 16 ×ˢ Finset.Icc (-64) 64

private lemma enclosed {p : ℤ × ℤ} (hp : integral p) : p ∈ box := by
  obtain ⟨a, _, c⟩ := hp; have h := abs_nonneg p.2; have hu := le_abs_self p.2
  have hl := neg_abs_le p.2; simp [box]; omega

private lemma count :
    (box.filter integral).card = 229 ∧ (box.filter interior).card = 217 := by
  decide +kernel

/--
**A coefficient region for degree-twelve Weil polynomials.** For $a,b\in\mathbf R$, put
$H_{a,b}(Y)=(Y^2-4)^3-a(Y^2-4)+b$ and let $P_{a,b}(X)=X^6H_{a,b}(X+2/X)$, expanded as a
monic polynomial of degree twelve. All complex roots of $P_{a,b}$ have absolute value
$\sqrt2$ if and only if
$$a\ge0,\qquad 27b^2\le4a^3,\qquad 4a+|b|\le64.$$
Within this region all twelve roots are distinct exactly when both of the last two
inequalities are strict. There are 229 integral pairs in the region; 217 give twelve
distinct roots. The assertion concerns the roots of these polynomials, not the realization
of a polynomial by an abelian variety.

Source: Valentijn Karemaker, [Geometry and arithmetic of moduli spaces of abelian varieties in positive characteristic](https://swc-math.github.io/aws/2024/2024KaremakerNotes.pdf#page=47), §5, project 1(a), p. 47, on degree-twelve Weil polynomials. The reciprocal family, exact coefficient region and lattice counts are derived here.
-/
public theorem coefficient_region_for_a_reciprocal_degree_twelve_weil_family (a b : ℝ) :
    let P (u v : ℝ) : ℂ[X] :=
      (X ^ 4 + 4) ^ 3 - C (u : ℂ) * X ^ 4 * (X ^ 4 + 4) + C (v : ℂ) * X ^ 6
    let W (u v : ℝ) : Prop := ∀ x : ℂ, (P u v).eval x = 0 → ‖x‖ = Real.sqrt 2
    let smooth (u v : ℝ) : Prop :=
      ∀ x : ℂ, (P u v).eval x = 0 → (P u v).derivative.eval x ≠ 0
    (P a b).Monic ∧
      (P a b).natDegree = 12 ∧
        (∀ x : ℂ,
            x ≠ 0 →
              (P a b).eval x =
                x ^ 6 *
                  ((((x + 2 / x) ^ 2 - 4) ^ 3) - (a : ℂ) * ((x + 2 / x) ^ 2 - 4) + b)) ∧
          (W a b ↔ 0 ≤ a ∧ 27 * b ^ 2 ≤ 4 * a ^ 3 ∧ 4 * a + |b| ≤ 64) ∧
            (W a b → (smooth a b ↔ 27 * b ^ 2 < 4 * a ^ 3 ∧ 4 * a + |b| < 64)) ∧
              ∃ R S : Finset (ℤ × ℤ),
                (∀ p : ℤ × ℤ, p ∈ R ↔ W p.1 p.2) ∧
                  (∀ p : ℤ × ℤ, p ∈ S ↔ W p.1 p.2 ∧ smooth p.1 p.2) ∧
                    R.card = 229 ∧ S.card = 217 := by
  intro P W sm; have crit : ∀ u v, W u v ↔ good u v := unitRoots
  have unique (u v : ℝ) (hw : W u v) :
    sm u v ↔ 27 * v ^ 2 < 4 * u ^ 3 ∧ 4 * u + |v| < 64 := by
    have ⟨_, disc, edge⟩ := (crit u v).mp hw
    have e :
      sm u v ↔ ¬(∃ x : ℂ, (pol u v).eval x = 0 ∧ (pol u v).derivative.eval x = 0) := by
      change (∀ x, _ → _ ≠ _) ↔ _; push Not; rfl
    rw [e, singular]; rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h] at edge ⊢; push Not
      constructor <;> intro z <;> grind (splits := 10)
    · rw [abs_of_nonpos h] at edge ⊢; push Not
      constructor <;> intro z <;> grind (splits := 10)
  refine
    ⟨by dsimp [P]; monicity!, by dsimp [P]; compute_degree!, ?_, crit _ _, unique _ _,
      box.filter integral, box.filter interior, ?_, ?_, count⟩
  · intro x hx; change (pol a b).eval x = _; rw [ev _ _ _ hx]; unfold tr cubic
    field_simp; ring
  · intro p; rw [Finset.mem_filter, crit]
    have e : integral p ↔ good p.1 p.2 := by unfold integral good; norm_cast
    exact ⟨fun q => e.mp q.2, fun h => ⟨enclosed (e.mpr h), e.mpr h⟩⟩
  · intro p
    have i : integral p ↔ W p.1 p.2 := by rw [crit]; unfold integral good; norm_cast
    have j :
      interior p ↔
        0 ≤ (p.1 : ℝ) ∧
          27 * (p.2 : ℝ) ^ 2 < 4 * (p.1 : ℝ) ^ 3 ∧ 4 * (p.1 : ℝ) + |(p.2 : ℝ)| < 64 :=
      by unfold interior; norm_cast
    rw [Finset.mem_filter]; constructor
    · rintro ⟨_, h⟩; obtain ⟨x, y, z⟩ := j.mp h
      have hw : W p.1 p.2 := (crit _ _).mpr ⟨x, y.le, z.le⟩
      exact ⟨hw, (unique _ _ hw).mpr ⟨y, z⟩⟩
    · rintro ⟨hw, hs⟩
      exact ⟨enclosed (i.mpr hw), j.mpr ⟨((crit _ _).mp hw).1, (unique _ _ hw).mp hs⟩⟩


end ReciprocalWeilRegion
