/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LorentzianPolynomials
import MathlibExt.Algebra.MvPolynomial.Stable
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Stable homogeneous polynomials are Lorentzian

The logarithmic partial derivative of a stable polynomial takes values in the closed lower
half-plane. On the positive real orthant it is therefore decreasing along the diagonal.
In particular, differentiation cannot destroy positivity at a nonnegative point unless it
annihilates the polynomial. Applying this to indicator vectors gives the support exchange.
-/

public section

namespace MathlibExt.Combinatorics.LorentzianToolboxWanted

open MvPolynomial Finsupp Filter UpperHalfPlane
open scoped Topology
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

variable {n : ℕ}

/-- All coefficients of the real polynomial `p` are nonnegative. -/
abbrev NN (p : MvPolynomial (Fin n) ℝ) := ∀ m, 0 ≤ p.coeff m

private abbrev Stable (p : MvPolynomial (Fin n) ℝ) :=
  MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials.IsStable p

private noncomputable abbrev cx (p : MvPolynomial (Fin n) ℝ) := map (algebraMap ℝ ℂ) p

private lemma eval_cx (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval (fun j => (x j : ℂ)) (cx p) = (eval x p : ℝ) := by
  simpa [cx, Function.comp_def] using (map_eval (algebraMap ℝ ℂ) x p).symm

private lemma stable_cx {p : MvPolynomial (Fin n) ℝ} (hs : Stable p) (hp : p ≠ 0) :
    (cx p).IsStable := by
  intro z hz
  have h := hs.resolve_left hp (fun i => ⟨z i, hz i⟩)
  simpa [cx, eval_map, aeval_def, Function.comp_def] using h

/-- Each partial derivative of a real polynomial with nonnegative coefficients has
nonnegative coefficients. -/
lemma partial_nn {p : MvPolynomial (Fin n) ℝ} (h : NN p) (i : Fin n) :
    NN (pderiv i p) := by
  intro m
  rw [coeff_pderiv]
  exact mul_nonneg (h _) (by positivity)

/-- An exponent `m` occurs in the `i`-th partial derivative of a real polynomial `p` exactly
when `m + eᵢ` occurs in `p`, where `eᵢ` is the `i`-th unit vector. -/
lemma partial_mem (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (m : Fin n →₀ ℕ) :
    m ∈ (pderiv i p).support ↔ m + single i 1 ∈ p.support := by
  simp only [MvPolynomial.mem_support_iff, coeff_pderiv]
  have h : (m i : ℝ) + 1 ≠ 0 := by positivity
  simp [h]

private lemma eval_pos {p : MvPolynomial (Fin n) ℝ} (h : NN p) {x : Fin n → ℝ}
    (hx : ∀ j, 0 ≤ x j) : 0 < eval x p ↔ ∃ m ∈ p.support, ∀ j ∈ m.support, 0 < x j := by
  classical
  have he : eval x p = ∑ m ∈ p.support, p.coeff m * ∏ j ∈ m.support, x j ^ m j := by
    conv_lhs => rw [p.as_sum, map_sum]
    simp [eval_monomial, Finsupp.prod]
  rw [he, Finset.sum_pos_iff_of_nonneg (fun m _ => mul_nonneg (h m)
    (Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _))]
  constructor
  · rintro ⟨m, hm, ht⟩
    refine ⟨m, hm, fun j hj => (hx j).lt_of_ne' ?_⟩
    intro hz
    have hz' : ∏ j ∈ m.support, x j ^ m j = 0 := Finset.prod_eq_zero hj (by
      simp [hz, Finsupp.mem_support_iff.mp hj])
    simp [hz'] at ht
  · rintro ⟨m, hm, ht⟩
    exact ⟨m, hm, mul_pos ((h m).lt_of_ne' (MvPolynomial.mem_support_iff.mp hm))
      (Finset.prod_pos fun j hj => pow_pos (ht j hj) _)⟩

/-- A nonzero real polynomial with nonnegative coefficients takes a positive value at every
point with strictly positive coordinates. -/
lemma eval_pos_strict {p : MvPolynomial (Fin n) ℝ} (h : NN p) (hp : p ≠ 0)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) : 0 < eval x p := by
  obtain ⟨m, hm⟩ := support_nonempty.mpr hp
  exact (eval_pos h fun j => (hx j).le).2 ⟨m, hm, fun j _ => hx j⟩

-- The logarithmic derivative in one variable is a sum of reciprocals of root differences.
private lemma logPartial_im {p : MvPolynomial (Fin n) ℂ} (hp : p.IsStable) (i : Fin n)
    (z : Fin n → ℂ) (hz : ∀ j, 0 < (z j).im) :
    (eval z (pderiv i p) / eval z p).im ≤ 0 := by
  let q := univariateSpecialization i z p
  have hq : q.eval (z i) = eval z p := by simp [q, eval_univariateSpecialization]
  have hd : q.derivative.eval (z i) = eval z (pderiv i p) := by
    rw [← derivative_univariateSpecialization]; simp [eval_univariateSpecialization]
  have hq0 : q ≠ 0 := by
    intro h
    have hne := hq.trans_ne (hp z hz)
    simp [h] at hne
  have hr := hp.roots_im_nonpos_univariateSpecialization i z (fun j _ => (hz j).le) hq0
  rw [← hd, ← hq,
    (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero (hq.trans_ne (hp z hz))]
  change Complex.imAddGroupHom ((q.roots.map _).sum) ≤ 0
  rw [map_multiset_sum, Multiset.map_map]
  have nonpos (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≤ 0) : s.sum ≤ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.sum_cons]
      exact add_nonpos (hs a (by simp)) (ih fun r hr => hs r (by simp [hr]))
  apply nonpos
  intro r h
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp h
  change (1 / (z i - a)).im ≤ 0
  rw [one_div, Complex.inv_im]
  exact div_nonpos_of_nonpos_of_nonneg (by simp only [Complex.sub_im]; linarith [hr a ha, hz i])
    (Complex.normSq_nonneg _)

private noncomputable def along (p : MvPolynomial (Fin n) ℂ) (a b : Fin n → ℝ) : Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun j => Polynomial.C (a j : ℂ) + Polynomial.C (b j : ℂ) * Polynomial.X) p

private lemma along_eval (p : MvPolynomial (Fin n) ℂ) (a b : Fin n → ℝ) (t : ℂ) :
    (along p a b).eval t = eval (fun j => (a j : ℂ) + (b j : ℂ) * t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [along]
  | add p q hp hq => simpa [along] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp => simpa [along] using congrArg (· * ((a i : ℂ) + (b i : ℂ) * t)) hp

private lemma along_real (p : MvPolynomial (Fin n) ℝ) (a b : Fin n → ℝ) (t : ℝ) :
    (along (cx p) a b).eval (t : ℂ) = (eval (fun j => a j + b j * t) p : ℝ) := by
  rw [along_eval, ← eval_cx]; push_cast; rfl

private lemma upper_line {a b : Fin n → ℝ} (hb : ∀ j, 0 < b j) {t : ℂ} (ht : 0 < t.im) :
    ∀ j, 0 < ((a j : ℂ) + (b j : ℂ) * t).im := by
  intro j
  simpa [Complex.add_im, Complex.mul_im] using mul_pos (hb j) ht

-- Specialize the stable pencil w P(t) - Q(t) at w = 0. Unlike a direct application of
-- Gauss--Lucas to a single slice, this does not presume the slice has positive degree.
private lemma partial_stable {p : MvPolynomial (Fin n) ℝ} (hs : Stable p) (hn : NN p)
    (i : Fin n) : Stable (pderiv i p) := by
  classical
  by_cases hz : pderiv i p = 0
  · exact Or.inl hz
  have hp : p ≠ 0 := by intro h; simp [h] at hz
  have hc := stable_cx hs hp
  right
  intro z
  let a (j : Fin n) := (z j : ℂ).re
  let b (j : Fin n) := (z j : ℂ).im
  let P := along (cx p) a b
  let Q := along (cx (pderiv i p)) a b
  let liftP := Polynomial.eval₂RingHom (C : ℂ →+* MvPolynomial (Fin 2) ℂ) (X 0)
  let K : MvPolynomial (Fin 2) ℂ := X 1 * liftP P - liftP Q
  have el (u : Fin 2 → ℂ) (T : Polynomial ℂ) : eval u (liftP T) = T.eval (u 0) := by
    induction T using Polynomial.induction_on' with
    | add f g hf hg => simp [map_add, hf, hg]
    | monomial k c => simp [liftP, Polynomial.eval₂_monomial]
  have hk : K.IsStable := by
    intro u hu hzero
    have hU := upper_line (a := a) (b := b) (fun j => (z j).im_pos) (hu 0)
    have hpU : P.eval (u 0) ≠ 0 := by simpa [P, along_eval] using hc _ hU
    have hl := logPartial_im hc i _ hU
    have he : u 1 * P.eval (u 0) = Q.eval (u 0) := by
      simpa [K, el, sub_eq_zero] using hzero
    have he' := (eq_div_iff hpU).2 he
    have hbad : (Q.eval (u 0) / P.eval (u 0)).im ≤ 0 := by
      simpa [Q, P, along_eval, cx, pderiv_map] using hl
    exact (not_lt_of_ge hbad) (he' ▸ hu 1)
  let g := univariateSpecialization (0 : Fin 2) (fun _ => 0) K
  have hg (t : ℂ) : g.eval t = -Q.eval t := by
    simp [g, eval_univariateSpecialization, K, el, Function.update_of_ne]
  have large : ∀ᶠ t : ℝ in atTop, ∀ j, 0 < a j + b j * t := by
    rw [Filter.eventually_all]; intro j
    filter_upwards [eventually_gt_atTop (-(a j) / b j)] with t ht
    have hb : 0 < b j := (z j).im_pos
    have hprod := (div_lt_iff₀ hb).mp ht
    rw [mul_comm (b j) t]
    linarith
  obtain ⟨t, ht⟩ := large.exists
  have hg0 : g ≠ 0 := by
    intro h
    have hq := hg (t : ℂ)
    simp only [h, Polynomial.eval_zero, zero_eq_neg] at hq
    rw [show Q = along (cx (pderiv i p)) a b from rfl, along_real] at hq
    exact (eval_pos_strict (partial_nn hn i) hz ht).ne' (by exact_mod_cast hq)
  have hr := hk.roots_im_nonpos_univariateSpecialization 0 (fun _ => 0) (by simp) hg0
  have hi : g.eval Complex.I ≠ 0 := by
    intro h
    have hh := hr _ ((Polynomial.mem_roots hg0).2 h)
    norm_num at hh
  have hpoint : (fun j => (a j : ℂ) + (b j : ℂ) * Complex.I) = ((↑) : ℍ → ℂ) ∘ z := by
    funext j; exact Complex.re_add_im _
  simpa [hg, Q, along_eval, hpoint, cx, eval_map, aeval_def] using hi

-- A holomorphic function taking the upper half-plane to the closed lower half-plane
-- has nonpositive real derivative wherever its boundary value is real.
private lemma slope_nonpos {F : ℂ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt F v (t : ℂ))
    (hr : (F t).im = 0) (hu : ∀ z : ℂ, 0 < z.im → (F z).im ≤ 0) : v.re ≤ 0 := by
  let u (s : ℝ) := (s : ℂ) * Complex.I
  have ut : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hu0 : ContinuousAt u 0 := (by fun_prop : Continuous u).continuousAt
      simpa [u] using hu0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [u, (show 0 < s from hs).ne']
  have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp h).comp ut
  apply le_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hpos : 0 < s := hs
  have him := hu ((t : ℂ) + u s) (by simpa [u] using hpos)
  change ((u s)⁻¹ * (F ((t : ℂ) + u s) - F t)).re ≤ 0
  have hre : (u s).re = 0 := by simp [u]
  have him' : (u s).im = s := by simp [u]
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, hre, him', Complex.sub_im,
    hr, sub_zero, zero_div, zero_mul, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (Complex.normSq_nonneg _)) him)

private lemma partial_pos {p : MvPolynomial (Fin n) ℝ} (hs : Stable p) (hn : NN p)
    (i : Fin n) (hq : pderiv i p ≠ 0) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hp : 0 < eval x p) : 0 < eval x (pderiv i p) := by
  let P := along (cx p) x (fun _ => 1)
  let Q := along (cx (pderiv i p)) x (fun _ => 1)
  let F (t : ℂ) := Q.eval t / P.eval t
  have hc := stable_cx hs (by intro h; simp [h] at hp)
  have hu (t : ℂ) (ht : 0 < t.im) : (F t).im ≤ 0 := by
    have hh := logPartial_im hc i (fun j => (x j : ℂ) + (1 : ℝ) * t)
      (upper_line (a := x) (b := fun _ => 1) (by simp) ht)
    simpa [F, Q, P, along_eval, cx, pderiv_map] using hh
  have hP (t : ℝ) : P.eval (t : ℂ) = (eval (fun j => x j + t) p : ℝ) := by
    simpa [P] using along_real p x (fun _ => 1) t
  have hQ (t : ℝ) : Q.eval (t : ℂ) = (eval (fun j => x j + t) (pderiv i p) : ℝ) := by
    simpa [Q] using along_real (pderiv i p) x (fun _ => 1) t
  have hF (t : ℝ) : F (t : ℂ) = ((eval (fun j => x j + t) (pderiv i p) /
      eval (fun j => x j + t) p : ℝ) : ℂ) := by simp [F, hQ, hP]
  have hd (t : ℝ) (ht : 0 ≤ t) : DifferentiableAt ℂ F (t : ℂ) := by
    apply Q.differentiableAt.div P.differentiableAt
    rw [hP, Complex.ofReal_ne_zero]
    rcases ht.eq_or_lt with rfl | h
    · simpa using hp.ne'
    · exact (eval_pos_strict hn (by intro h; simp [h] at hp) fun j =>
        add_pos_of_nonneg_of_pos (hx j) h).ne'
  let r (t : ℝ) := (F t).re
  have dr (t : ℝ) (ht : 0 ≤ t) : HasDerivAt r (deriv F (t : ℂ)).re t :=
    (hd t ht).hasDerivAt.real_of_complex
  have hanti : AntitoneOn r (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (dr t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dr t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(dr t ht').deriv]
      exact slope_nonpos (hd t ht').hasDerivAt (by simp [hF]) hu
  have hle := hanti (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show (1 : ℝ) ∈ Set.Ici 0 by simp) zero_le_one
  have hx' (j) : 0 < x j + 1 := by linarith [hx j]
  have hpos := div_pos (eval_pos_strict (partial_nn hn i) hq hx')
    (eval_pos_strict hn (by intro h; simp [h] at hp) hx')
  apply (div_pos_iff_of_pos_right hp).mp
  apply hpos.trans_le
  simpa [r, hF] using hle

-- Removing a fixed exponent by repeated differentiation translates the support exactly.
private lemma strip (p : MvPolynomial (Fin n) ℝ) (hs : Stable p) (hn : NN p)
    (v : Fin n →₀ ℕ) : ∃ q : MvPolynomial (Fin n) ℝ, Stable q ∧ NN q ∧
      (∀ m, m ∈ q.support ↔ m + v ∈ p.support) ∧
      (∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → 0 < eval x p → q ≠ 0 → 0 < eval x q) := by
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective v
  induction s using Multiset.induction_on with
  | empty => exact ⟨p, hs, hn, by simp, fun _ _ h _ => h⟩
  | cons i s ih =>
    obtain ⟨q, hs', hn', hm, hx⟩ := ih
    refine ⟨pderiv i q, partial_stable hs' hn' i, partial_nn hn' i, ?_, ?_⟩
    · intro m
      rw [partial_mem, hm, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
      simp [add_assoc]
    · intro x hxn hxp hq
      exact partial_pos hs' hn' i hq hxn (hx x hxn hxp (by intro h; simp [h] at hq))

/-- The support of a homogeneous stable polynomial with nonnegative real coefficients is
M-convex. -/
lemma convex_support {d : ℕ} (f : H n d) (hs : IsStable f.1) (hn : NN f.1) :
    IsMConvex (f.1.support : Set (Fin n →₀ ℕ)) := by
  classical
  intro a ha b hb i hi
  change a ∈ f.1.support at ha
  change b ∈ f.1.support at hb
  let c := a ⊓ b
  let x (j : Fin n) : ℝ := if a j < b j then 1 else 0
  have hxn (j) : 0 ≤ x j := by simp [x]; split_ifs <;> norm_num
  have hc : c ≤ a := inf_le_left
  have hc' : c ≤ b := inf_le_right
  have hei : single i 1 ≤ a - c := by
    apply single_le_iff.mpr
    change 1 ≤ a i - min (a i) (b i)
    omega
  let u := a - c - single i 1
  have hu : u + single i 1 + c = a := by rw [tsub_add_cancel_of_le hei, tsub_add_cancel_of_le hc]
  -- After removing the common exponent, the monomial from b survives at x.
  obtain ⟨g, hgs, hgn, hgm, -⟩ := strip f.1 hs hn c
  have hgb : b - c ∈ g.support := (hgm _).2 (by rwa [tsub_add_cancel_of_le hc'])
  have hgx : 0 < eval x g := (eval_pos hgn hxn).2 ⟨_, hgb, fun j hj => by
    have hj' := Finsupp.mem_support_iff.mp hj
    change b j - min (a j) (b j) ≠ 0 at hj'
    simp [x, show a j < b j by omega]⟩
  -- Remove all but one unit from the monomial from a. Positivity at x survives, so
  -- the resulting linear form must contain a variable where a is deficient.
  obtain ⟨q, -, hqn, hqm, hqx⟩ := strip g hgs hgn u
  have hqi : single i 1 ∈ q.support := (hqm _).2 ((hgm _).2 (by rwa [add_comm (single i 1), hu]))
  have hpos := hqx x hxn hgx (support_nonempty.mp ⟨_, hqi⟩)
  obtain ⟨m, hm, hmx⟩ := (eval_pos hqn hxn).1 hpos
  have hm' := (hgm _).1 ((hqm _).1 hm)
  have deg (k : Fin n →₀ ℕ) (hk : k ∈ f.1.support) : k.degree = d := by
    simpa only [Pi.one_def, ← degree_eq_weight_one] using f.2 (MvPolynomial.mem_support_iff.mp hk)
  have h1 : m.degree = 1 := by
    have ha' := deg _ ha
    rw [← hu] at ha'
    have hm'' := deg _ hm'
    simp only [map_add, degree_single] at ha' hm''
    omega
  obtain ⟨l, rfl⟩ := Multiset.toFinsupp.surjective m
  have hcard (s : Multiset (Fin n)) : s.toFinsupp.degree = s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons j s ih =>
      rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, map_add,
        degree_single, ih, Multiset.card_add, Multiset.card_singleton]
  have hl : l.card = 1 := (hcard l).symm.trans h1
  obtain ⟨j, rfl⟩ := Multiset.card_eq_one.mp hl
  simp only [Multiset.toFinsupp_singleton] at hm' hmx
  have hj := hmx j (by simp)
  have haeq : a - single i 1 = u + c := by rw [← hu]; simp [add_right_comm u (single i 1) c]
  refine ⟨j, ?_, ?_⟩
  · by_contra h
    simp [x, h] at hj
  · change a - single i 1 + single j 1 ∈ f.1.support
    rw [haeq]
    simpa only [add_assoc, add_comm, add_left_comm] using hm'

/-- **Stable polynomials are Lorentzian** (Brändén and Huh, *Lorentzian polynomials*, Ann. of
Math. 192 (2020), Proposition 2.2). Every homogeneous stable polynomial of degree `d` in `n`
variables with nonnegative coefficients lies in `L n d`. -/
theorem stable_mem_L {n d : ℕ} (f : H n d) (hf : IsStable f.1)
    (hnn : ∀ m, 0 ≤ f.1.coeff m) : f ∈ L n d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 | 1 | 2 => exact ⟨hf, hnn⟩
    | d + 3 =>
      exact ⟨⟨convex_support f hf hnn, hnn⟩, fun i => ih (d + 2) (by omega)
        ⟨_, f.2.pderiv⟩ (partial_stable hf hnn i) (partial_nn hnn i)⟩

end MathlibExt.Combinatorics.LorentzianToolboxWanted
