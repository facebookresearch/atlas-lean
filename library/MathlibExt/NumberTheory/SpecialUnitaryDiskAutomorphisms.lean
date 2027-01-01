/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Special unitary transformations of the complex disk

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §2, Exercise 2.3.
-/
open Complex Matrix Set Metric Filter Topology
open scoped ComplexConjugate MatrixGroups
namespace Complex
private abbrev M :=
  Matrix (Fin 2) (Fin 2) ℂ

private noncomputable abbrev U (a b : ℂ) : M :=
  !![a, b; conj b, conj a]

private noncomputable abbrev D :=
  ball (0 : ℂ) 1

private noncomputable abbrev H : M :=
  !![1, 0; 0, -1]

private abbrev OK (a b : ℂ) :=
  a * conj a - b * conj b = 1

private noncomputable abbrev den (a b z : ℂ) :=
  conj b * z + conj a

private noncomputable abbrev A (a b z : ℂ) :=
  (a * z + b) / den a b z

private def good (T : M) :=
  T.det = 1 ∧ T.conjTranspose * H * T = H

private noncomputable abbrev mob (T : M) (z : ℂ) :=
  (T 0 0 * z + T 0 1) / (T 1 0 * z + T 1 1)

private lemma detU (a b : ℂ) : (U a b).det = a * conj a - b * conj b := by
  rw [det_fin_two]; rfl

private lemma form (T : M) : good T ↔ ∃ a b : ℂ, T = U a b ∧ OK a b := by
  constructor
  · rintro ⟨d, e⟩; let V : M := !![T 1 1, -T 0 1; -T 1 0, T 0 0]
    have tV : T * V = 1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [det_fin_two, Fin.isValue, Fin.zero_eta, Matrix.mul_apply, of_apply,
            cons_val', cons_val_zero, cons_val_fin_one, Fin.sum_univ_two, cons_val_one,
            mul_neg, one_apply_eq, V] at *
        linear_combination d
      · simp only [det_fin_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply,
            of_apply, cons_val', cons_val_one, cons_val_fin_one, Fin.sum_univ_two,
            cons_val_zero, mul_neg, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, V] at
            *
        ring
      · simp only [det_fin_two, Fin.isValue, Fin.mk_one, Fin.zero_eta, Matrix.mul_apply,
            of_apply, cons_val', cons_val_zero, cons_val_fin_one, Fin.sum_univ_two,
            cons_val_one, mul_neg, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne, V] at
            *
        ring
      · simp only [det_fin_two, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply,
            cons_val', cons_val_one, cons_val_fin_one, Fin.sum_univ_two, cons_val_zero,
            mul_neg, one_apply_eq, V] at *
        linear_combination d
    have z := congrArg (fun x : M => x * V) e
    simp only [Matrix.mul_assoc, tV, mul_one] at z; have z0 := congrFun (congrFun z 0) 0
    have z1 := congrFun (congrFun z 0) 1
    simp only [H, Fin.isValue, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
      of_apply, cons_val', cons_val_zero, cons_val_fin_one, Fin.sum_univ_two, mul_one,
      cons_val_one, mul_zero, add_zero, one_mul, mul_neg, zero_mul, neg_zero, zero_add,
      neg_inj, V] at z0 z1
    have c : T 1 0 = conj (T 0 1) := by rw [← z1]; simp
    have d' : T 1 1 = conj (T 0 0) := z0.symm
    refine ⟨T 0 0, T 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact c
        | exact d'
    · change _ - _ = 1; rw [← c, ← d']; simpa [Matrix.det_fin_two] using d
  · rintro ⟨a, b, rfl, e⟩; dsimp only [OK] at e; refine ⟨(detU ..).trans e, ?_⟩; ext i j
    fin_cases i <;> fin_cases j
    · simp only [U, H, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, conjTranspose_apply,
          of_apply, cons_val', cons_val_zero, cons_val_fin_one, RCLike.star_def,
          Fin.sum_univ_two, cons_val_one, RingHomCompTriple.comp_apply, RingHom.id_apply,
          mul_one, mul_zero, add_zero, mul_neg, zero_add, neg_mul]
      linear_combination e
    · simp only [U, H, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply,
          conjTranspose_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
          RCLike.star_def, Fin.sum_univ_two, cons_val_one, RingHomCompTriple.comp_apply,
          RingHom.id_apply, mul_one, mul_zero, add_zero, mul_neg, zero_add, neg_mul]
      ring
    · simp only [U, H, Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.mul_apply,
          conjTranspose_apply, of_apply, cons_val', cons_val_one, cons_val_fin_one,
          RCLike.star_def, Fin.sum_univ_two, cons_val_zero, RingHomCompTriple.comp_apply,
          RingHom.id_apply, mul_one, mul_zero, add_zero, mul_neg, zero_add, neg_mul]
      ring
    · simp only [U, H, Fin.mk_one, Fin.isValue, Matrix.mul_apply, conjTranspose_apply,
          of_apply, cons_val', cons_val_one, cons_val_fin_one, RCLike.star_def,
          Fin.sum_univ_two, cons_val_zero, RingHomCompTriple.comp_apply, RingHom.id_apply,
          mul_one, mul_zero, add_zero, mul_neg, zero_add, neg_mul]
      linear_combination -e

private lemma invOK {a b : ℂ} (ok : OK a b) : OK (conj a) (-b) := by
  dsimp only [OK] at *
  simp; linear_combination ok

private lemma prodOK {a b c d : ℂ} (h : OK a b) (k : OK c d) :
    OK (a * c + b * conj d) (a * d + b * conj c) := by
  dsimp only [OK] at *
  simp only [map_add, map_mul, starRingEnd_self_apply]
  linear_combination (c * conj c - d * conj d) * h + k

private lemma diff {a b : ℂ} (h : OK a b) (z : ℂ) :
    normSq (den a b z) - normSq (a * z + b) = 1 - normSq z := by
  dsimp only [OK] at h
  apply ofReal_injective; push_cast
  simp only [← Complex.mul_conj, den, map_add, map_mul, starRingEnd_self_apply]
  linear_combination (1 - z * conj z) * h

private lemma diskPos {z : ℂ} (hz : z ∈ D) : 0 < 1 - normSq z := by
  have h := mem_ball_zero_iff.mp hz; rw [← Complex.norm_mul_self_eq_normSq]
  nlinarith [norm_nonneg z]

private lemma denom {a b z : ℂ} (h : OK a b) (hz : z ∈ D) : den a b z ≠ 0 := by
  intro e
  have q := diff h z; rw [e, map_zero] at q
  linarith [normSq_nonneg (a * z + b), diskPos hz]

private lemma maps {a b : ℂ} (h : OK a b) : MapsTo (A a b) D D := by
  intro x hx; apply mem_ball_zero_iff.mpr; have nz := (normSq_pos.mpr (denom h hx))
  have eq := diff h x
  have lt : normSq (A a b x) < 1 := by
    change normSq ((a * x + b) / den a b x) < 1
    rw [map_div₀, div_lt_one nz]; linarith [diskPos hx]
  rw [← Complex.norm_mul_self_eq_normSq] at lt; nlinarith [norm_nonneg (A a b x)]

private lemma hol {a b : ℂ} (h : OK a b) : DifferentiableOn ℂ (A a b) D := by
  apply DifferentiableOn.div <;>
    first
    | fun_prop
    | exact fun z hz => denom h hz

private lemma compA {a b c d z : ℂ} (h : OK a b) (k : OK c d) (hz : z ∈ D) :
    A a b (A c d z) = A (a * c + b * conj d) (a * d + b * conj c) z := by
  have n := denom k hz; have n' := denom h (maps k hz); have n'' := denom (prodOK h k) hz
  apply (div_eq_div_iff n' n'').mpr
  let v := den c d z; have nv : v ≠ 0 := n
  change
    (a * ((c * z + d) / v) + b) * den (a * c + b * conj d) (a * d + b * conj c) z =
      ((a * c + b * conj d) * z + (a * d + b * conj c)) *
        (conj b * ((c * z + d) / v) + conj a)
  field_simp [nv]; dsimp only [v, den]
  simp only [map_add, map_mul, starRingEnd_self_apply]; ring

private lemma invA {a b z : ℂ} (h : OK a b) (hz : z ∈ D) :
    A (conj a) (-b) (A a b z) = z := by
  rw [compA (invOK h) h hz]
  have e : conj a * a + -b * conj b = 1 := by dsimp only [OK] at h; linear_combination h
  have f : conj a * b + -b * conj a = 0 := by ring
  rw [e, f]; simp [A, den]

private lemma invA' {a b z : ℂ} (h : OK a b) (hz : z ∈ D) :
    A a b (A (conj a) (-b) z) = z := by simpa using invA (invOK h) hz

private lemma trans (w : ℂ) (hw : w ∈ D) : ∃ a b : ℂ, OK a b ∧ A a b 0 = w := by
  let r : ℝ := (Real.sqrt (1 - normSq w))⁻¹; have pos := diskPos hw
  have rn : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr pos).ne'
  have e : r ^ 2 * (1 - normSq w) = 1 := by
    rw [← Real.sq_sqrt pos.le]; dsimp [r]
    field_simp
  have c : (r : ℂ) ^ 2 * (1 - w * conj w) = 1 := by rw [mul_conj]; exact_mod_cast e
  refine ⟨r, w * r, ?_, ?_⟩
  · change _ - _ = 1; simp; linear_combination c
  · dsimp [A, den]; simp [rn]

private def auto (f g : ℂ → ℂ) :=
  DifferentiableOn ℂ f D ∧
    DifferentiableOn ℂ g D ∧
      MapsTo f D D ∧ MapsTo g D D ∧ (∀ z ∈ D, g (f z) = z) ∧ ∀ z ∈ D, f (g z) = z

private lemma rot {f g : ℂ → ℂ} (h : auto f g) (z0 : f 0 = 0) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ z ∈ D, f z = t * z := by
  obtain ⟨df, dg, mf, mg, gf, _⟩ := h
  have mem : (0 : ℂ) ∈ D := mem_ball_self (by norm_num)
  have g0 : g 0 = 0 := by simpa only [z0] using gf 0 mem
  have cf : MapsTo f D (closedBall (f 0) 1) := by
    rw [z0]
    exact mf.mono_right ball_subset_closedBall
  have cg : MapsTo g D (closedBall (g 0) 1) := by
    rw [g0]
    exact mg.mono_right ball_subset_closedBall
  let u : ℂ := 1 / 2; have hu : u ∈ D := by norm_num [D, u, mem_ball, dist_eq_norm]
  have un : u ≠ 0 := by norm_num [u]
  have hf := dist_le_div_mul_dist_of_mapsTo_ball df cf hu
  have hg := dist_le_div_mul_dist_of_mapsTo_ball dg cg (mf hu); rw [gf u hu, g0] at hg
  simp only [z0, dist_zero_right, div_one, one_mul] at hf
  simp only [dist_zero_right, div_one, one_mul] at hg; have eq := le_antisymm hf hg
  have sd : ‖dslope f 0 u‖ = 1 / 1 := by
    rw [dslope_of_ne _ un, slope_def_field, z0, sub_zero, sub_zero, norm_div, eq,
      div_self (norm_ne_zero_iff.mpr un), div_one]
  have aff := affine_of_mapsTo_ball_of_norm_dslope_eq_div df cf hu sd
  refine ⟨_, by simpa using sd, ?_⟩; intro z hz; simpa [z0, mul_comm] using aff hz

private lemma realize {f g : ℂ → ℂ} (h : auto f g) :
    ∃ a b : ℂ, OK a b ∧ EqOn f (A a b) D := by
  obtain ⟨df, dg, mf, mg, gf, fg⟩ := h
  have mem : (0 : ℂ) ∈ D := mem_ball_self (by norm_num)
  obtain ⟨a, b, ok, eo⟩ := trans (f 0) (mf mem); let F := A (conj a) (-b) ∘ f
  let G := g ∘ A a b; have rev := invOK ok
  have ass : auto F G :=
    ⟨(hol rev).comp df mf, dg.comp (hol ok) (maps ok), (maps rev).comp mf,
      mg.comp (maps ok), fun z hz => by
      dsimp only [F, G, Function.comp_apply]
      rw [invA' ok (mf hz), gf z hz], fun z hz => by
      dsimp only [F, G, Function.comp_apply]; rw [fg _ (maps ok hz), invA ok hz]⟩
  have z0 : F 0 = 0 := by change A (conj a) (-b) (f 0) = 0; rw [← eo, invA ok mem]
  obtain ⟨t, ln, eq⟩ := rot ass z0
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
  have vn : ‖v‖ ^ 2 = 1 := by rw [← norm_pow, hv, ln]
  have vc : v * conj v = 1 := by
    rw [mul_conj, ← Complex.norm_mul_self_eq_normSq, ← pow_two, vn]; rfl
  have vo : OK v 0 := by simp [OK, vc]
  have av (z : ℂ) : A v 0 z = t * z := by
    dsimp [A, den]; simp only [map_zero, zero_mul, add_zero, zero_add]
    have nz : conj v ≠ 0 := fun e => by rw [e, mul_zero] at vc; exact zero_ne_one vc
    apply (div_eq_iff nz).mpr; rw [← hv]; linear_combination -(v * z) * vc
  refine ⟨_, _, prodOK ok vo, ?_⟩; intro z hz; rw [← compA ok vo hz, av, ← eq z hz]
  exact (invA' ok (mf hz)).symm

private lemma pairprod (a b c d : ℂ) :
    U a b * U c d = U (a * c + b * conj d) (a * d + b * conj c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma pairInv {a b : ℂ} (h : OK a b) : U a b * U (conj a) (-b) = 1 := by
  rw [pairprod]; dsimp only [OK] at h; ext i j
  fin_cases i <;> fin_cases j
  · simp only [U, map_neg, mul_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, map_add,
        map_mul, Fin.zero_eta, Fin.isValue, of_apply, cons_val', cons_val_zero,
        cons_val_fin_one, one_apply_eq]
    linear_combination h
  · simp only [U, map_neg, mul_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, map_add,
        map_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val', cons_val_one,
        cons_val_fin_one, cons_val_zero, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne]
    ring
  · simp only [U, map_neg, mul_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, map_add,
        map_mul, Fin.mk_one, Fin.isValue, Fin.zero_eta, of_apply, cons_val', cons_val_zero,
        cons_val_fin_one, cons_val_one, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne]
    ring
  · simp only [U, map_neg, mul_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, map_add,
        map_mul, Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one,
        one_apply_eq]
    linear_combination h

private lemma kernel {a b : ℂ} (h : OK a b) (e : EqOn (A a b) id D) :
    U a b = 1 ∨ U a b = -1 := by
  have m : (0 : ℂ) ∈ D := mem_ball_self (by norm_num); have nz := denom h m
  have t := e m; change A a b 0 = 0 at t; rw [A, div_eq_iff nz] at t
  simp only [mul_zero, zero_add, zero_mul] at t; subst b
  have u : (1 / 2 : ℂ) ∈ D := by norm_num [D, mem_ball, dist_eq_norm]
  have q := e u; change A a 0 (1 / 2) = 1 / 2 at q; rw [A, div_eq_iff (denom h u)] at q
  simp only [den, map_zero, zero_mul, zero_add, add_zero] at q
  have er : a = conj a := by linear_combination 2 * q
  have sq : a ^ 2 = 1 := by
    change a * conj a - 0 * conj 0 = 1 at h; rw [← er] at h
    linear_combination h
  rcases sq_eq_one_iff.mp sq with rfl | rfl
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [U]

private lemma faithful {S T : M} (s : good S) (t : good T) :
    EqOn (mob S) (mob T) D ↔ S = T ∨ S = -T := by
  obtain ⟨a, b, rfl, hs⟩ := (form _).mp s; obtain ⟨c, d, rfl, ht⟩ := (form _).mp t
  change EqOn (A a b) (A c d) D ↔ _; constructor
  · intro e
    have k :=
      kernel (prodOK (invOK ht) hs)
        (fun z hz => by rw [← compA (invOK ht) hs hz, e hz, invA ht hz]; rfl)
    rw [← pairprod] at k
    rcases k with k | k <;> have q := congrArg (fun W : M => U c d * W) k <;>
        simp only [← Matrix.mul_assoc, pairInv ht, one_mul, mul_one, mul_neg] at q <;>
      tauto
  · rintro (e | e)
    · change EqOn (mob (U a b)) (mob (U c d)) D; rw [e]; exact fun _ _ => rfl
    · change EqOn (mob (U a b)) (mob (U c d)) D; rw [e]; intro z _
      dsimp only [mob, Matrix.neg_apply]
      rw [neg_mul, ← neg_add, neg_mul, ← neg_add, neg_div_neg_eq]

private lemma cayley (θ : ℝ) (z : ℂ) (hz : 0 < z.im) :
    let w := ((Real.cos θ : ℂ) * z + Real.sin θ) / (-(Real.sin θ : ℂ) * z + Real.cos θ)
    (w - I) / (w + I) = Complex.exp (2 * (θ : ℂ) * I) * ((z - I) / (z + I)) := by
  intro w; let c : ℂ := Real.cos θ; let s : ℂ := Real.sin θ
  have circle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have dn : -s * z + c ≠ 0 := by
    intro e; have im := congrArg Complex.im e; have re := congrArg Complex.re e
    simp only [c, s, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, neg_zero, zero_im] at im
    have sz : Real.sin θ = 0 := by
      rcases mul_eq_zero.mp (by linear_combination -im : Real.sin θ * z.im = 0) with h |
        h
      · exact h
      · exact (hz.ne' h).elim
    dsimp only [s, c] at e; rw [sz] at e
    simp only [ofReal_zero, neg_zero, zero_mul, zero_add, ofReal_eq_zero] at e
    have circ := Real.cos_sq_add_sin_sq θ; rw [e, sz] at circ; norm_num at circ
  have zi : z + I ≠ 0 := by intro e; have v := congrArg Complex.im e; simp at v; linarith
  have unit : (c - I * s) * (c + I * s) = 1 := by linear_combination circle - s ^ 2 * I_sq
  have num : w - I = (c + I * s) * (z - I) / (-s * z + c) := by
    change (c * z + s) / (-s * z + c) - I = _; rw [div_sub' dn]; congr 1
    linear_combination s * I_sq
  have denom : w + I = (c - I * s) * (z + I) / (-s * z + c) := by
    change (c * z + s) / (-s * z + c) + I = _; rw [div_add' _ _ _ dn]; congr 1
    linear_combination s * I_sq
  have ex : Complex.exp (2 * (θ : ℂ) * I) = (c + I * s) ^ 2 := by
    rw [show 2 * (θ : ℂ) * I = (θ * I) + (θ * I) by ring, Complex.exp_add,
      Complex.exp_mul_I]
    dsimp only [c, s]; rw [← ofReal_cos, ← ofReal_sin]; ring
  rw [num, denom, div_div_div_cancel_right₀ dn, ex]
  have un : c - I * s ≠ 0 := fun h => zero_ne_one (by simpa only [h, zero_mul] using unit)
  rw [div_eq_iff (mul_ne_zero un zi)]
  calc
    _ = (c + I * s) ^ 2 * ((c - I * s) * (z - I)) := by
      linear_combination -(c + I * s) * (z - I) * unit
    _ = _ := by
      rw [mul_assoc]; congr 1
      rw [mul_comm (c - I * s) (z + I), ← mul_assoc, div_mul_cancel₀ _ zi, mul_comm]

/-- **The special unitary action on the disk, with two matrix representatives per automorphism.**
The determinant-one matrices preserving the Hermitian form with matrix
$\operatorname{diag}(1,-1)$ act on the unit disk by fractional linear transformations. Every
biholomorphic disk automorphism occurs, and its two representatives differ by sign. Under the Cayley
map $z\mapsto(z-i)/(z+i)$ from the upper half-plane to the disk,
$\begin{pmatrix}\cos\theta&\sin\theta\\-\sin\theta&\cos\theta\end{pmatrix}$ acts as $w\mapsto
e^{2i\theta}w$.

Source: posed as an exercise in J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §2, Exercise 2.3(a–c), p.
26; the Cayley coordinate is on p. 25.
-/
public theorem special_unitary_disk_action_biholomorphisms_mod_sign :
    let D := ball (0 : ℂ) 1
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let S (M : Matrix (Fin 2) (Fin 2) ℂ) := M.det = 1 ∧ M.conjTranspose * J * M = J
    let T (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :=
      (M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1)
    (∀ M, S M ↔ ∃ u v : ℂ, M = !![u, v; conj v, conj u] ∧ normSq u - normSq v = 1) ∧
      (∀ M,
          S M →
            DifferentiableOn ℂ (T M) D ∧
              MapsTo (T M) D D ∧
                ∃ N,
                  S N ∧
                    M * N = 1 ∧
                      N * M = 1 ∧ (∀ z ∈ D, T N (T M z) = z) ∧ ∀ z ∈ D, T M (T N z) = z) ∧
        (∀ M N,
            S M →
              S N →
                S (M * N) ∧
                  EqOn (T (M * N)) (T M ∘ T N) D ∧
                    (EqOn (T M) (T N) D ↔ M = N ∨ M = -N)) ∧
          (∀ f g : ℂ → ℂ,
              DifferentiableOn ℂ f D →
                DifferentiableOn ℂ g D →
                  MapsTo f D D →
                    MapsTo g D D →
                      (∀ z ∈ D, g (f z) = z) →
                        (∀ z ∈ D, f (g z) = z) → ∃ M, S M ∧ EqOn f (T M) D) ∧
            ∀ (θ : ℝ) (z : ℂ),
              0 < z.im →
                let w :=
                  ((Real.cos θ : ℂ) * z + Real.sin θ) /
                    (-(Real.sin θ : ℂ) * z + Real.cos θ)
                (w - I) / (w + I) = Complex.exp (2 * (θ : ℂ) * I) * ((z - I) / (z + I)) := by
  intro D J S T; refine ⟨?_, ?_, ?_, ?_, cayley⟩
  · intro M; rw [show S M ↔ _ from form M]; apply exists_congr; intro u
    apply exists_congr; intro v; apply and_congr_right; intro _
    change u * conj u - v * conj v = 1 ↔ _
    rw [mul_conj, mul_conj, ← ofReal_sub, ← ofReal_one, ofReal_inj]
  · intro M m; obtain ⟨a, b, rfl, h⟩ := (form M).mp m
    refine
      ⟨hol h, maps h, U (conj a) (-b), (form _).mpr ⟨_, _, rfl, invOK h⟩, pairInv h, ?_,
        fun _ hz => invA h hz, fun _ hz => invA' h hz⟩
    simpa using pairInv (invOK h)
  · intro M N m n
    refine ⟨?_, ?_, faithful m n⟩ <;> obtain ⟨a, b, rfl, h⟩ := (form _).mp m <;>
        obtain ⟨c, d, rfl, k⟩ := (form _).mp n <;>
      rw [pairprod]
    · exact (form _).mpr ⟨_, _, rfl, prodOK h k⟩
    · intro z hz; exact (compA h k hz).symm
  · intro f g df dg mf mg gf fg; obtain ⟨a, b, h, e⟩ := realize ⟨df, dg, mf, mg, gf, fg⟩
    exact ⟨U a b, (form _).mpr ⟨a, b, rfl, h⟩, e⟩


end Complex
