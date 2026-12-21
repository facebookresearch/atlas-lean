/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Modular.HalfOpenFundamentalDomain
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassCurveUniformizationMetric
import Mathlib.Tactic

/-!
# The shortest vectors in a reduced planar lattice

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Theorem 2.12 and Aside 2.15.
-/
namespace PeriodPair
open Complex UpperHalfPlane ModularGroup
open scoped MatrixGroups Modular Pointwise
private abbrev Λ (z : ℍ) :=
  (ofTau z z.im_pos.ne').lattice

private def reduced (z : ℍ) :=
  z.re ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) ∧ 1 ≤ ‖(z : ℂ)‖ ∧ (0 < z.re → 1 < ‖(z : ℂ)‖)

private lemma changePeriods (g : SL(2, ℤ)) (z : ℍ) :
    ∃ c : ℂˣ, (Λ z : Set ℂ) = c • (Λ (g • z) : Set ℂ) := by
  let a := g 0 0; let b := g 0 1; let s := g 1 0; let t := g 1 1
  let c : ℂˣ :=
    Units.mk0 ((s : ℂ) * z + t) (ModularGroup.denom_apply g z ▸ denom_ne_zero _ z)
  have D : (a : ℂ) * t - b * s = 1 := by
    exact_mod_cast
      (by simpa only [Matrix.det_fin_two] using g.det_coe : a * t - b * s = 1)
  have E : ((g • z : ℍ) : ℂ) * (c : ℂ) = (a : ℂ) * z + b := by
    rw [coe_specialLinearGroup_apply]
    simp only [c, Units.val_mk0, algebraMap_int_eq, eq_intCast, ofReal_intCast]
    exact div_mul_cancel₀ _ c.ne_zero
  have F : (c : ℂ) = (s : ℂ) * z + t := rfl
  refine ⟨c, Set.ext (fun w => ?_)⟩; constructor
  · intro hw; obtain ⟨m, n, rfl⟩ := mem_lattice_ofTau.mp hw
    refine ⟨_, mem_lattice_ofTau.mpr ⟨m * a - n * b, n * t - m * s, rfl⟩, ?_⟩
    change (c : ℂ) * _ = _; push_cast
    linear_combination
      ((n : ℂ) * t - m * s) * E + ((m : ℂ) * a - n * b) * F + ((m : ℂ) + n * z) * D
  · rintro ⟨w, hw, rfl⟩; obtain ⟨m, n, rfl⟩ := mem_lattice_ofTau.mp hw
    apply mem_lattice_ofTau.mpr; refine ⟨m * t + n * b, m * s + n * a, ?_⟩
    change (c : ℂ) * _ = _; push_cast; linear_combination (n : ℂ) * E + (m : ℂ) * F

private lemma geom (z : ℍ) (h : reduced z) : 1 ≤ z.re ^ 2 + z.im ^ 2 ∧ 3 ≤ 4 * z.im ^ 2 := by
  have n := Complex.normSq_eq_norm_sq (z : ℂ); rw [Complex.normSq_apply] at n
  have hh : z.re ^ 2 + z.im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    nlinarith [show z.re * z.re + z.im * z.im = ‖(z : ℂ)‖ ^ 2 from n]
  have fd : z ∈ 𝒟 :=
    ⟨Complex.one_le_normSq_iff.mpr h.2.1,
      abs_le.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩⟩
  exact ⟨by nlinarith [h.2.1], three_le_four_mul_im_sq_of_mem_fd fd⟩

private lemma normCalc (z : ℍ) (m n : ℤ) :
    ‖(m : ℂ) + n * (z : ℂ)‖ ^ 2 = ((m : ℝ) + n * z.re) ^ 2 + ((n : ℝ) * z.im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]; ring

private lemma smallCoords (z : ℍ) (h : reduced z) (m n : ℤ)
    (hn : ‖(m : ℂ) + n * (z : ℂ)‖ ≤ 1) : -1 ≤ m ∧ m ≤ 1 ∧ -1 ≤ n ∧ n ≤ 1 := by
  obtain ⟨_, H⟩ := geom z h; have E := normCalc z m n
  have hp := norm_nonneg ((m : ℂ) + n * (z : ℂ))
  have u : ((m : ℝ) + n * z.re) ^ 2 + ((n : ℝ) * z.im) ^ 2 ≤ 1 := by nlinarith
  have v : (n : ℝ) ^ 2 * 3 ≤ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr H),
      sq_nonneg ((m : ℝ) + n * z.re)]
  have vi : n ^ 2 * 3 ≤ 4 := by exact_mod_cast v
  have V : -1 ≤ n ∧ n ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (n - 1), sq_nonneg (n + 1)]
  have a := h.1.1; have b := h.1.2
  have u' : -1 ≤ (m : ℝ) + n * z.re ∧ (m : ℝ) + n * z.re ≤ 1 := by
    have aa : ((m : ℝ) + n * z.re) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((n : ℝ) * z.im)]
    simpa only [sq_le_sq, abs_one, abs_le] using aa
  have W : (-2 : ℝ) < m ∧ (m : ℝ) < 2 := by
    obtain ⟨l, r⟩ := V
    interval_cases n <;> norm_num at u' <;> constructor <;> linarith [u'.1, u'.2]
  have l : (-2 : ℤ) < m := by exact_mod_cast W.1
  have r : m < (2 : ℤ) := by exact_mod_cast W.2
  exact ⟨by omega, by omega, V⟩

private lemma contactAux (m n : ℤ) (x t u : ℝ) (hm : -1 ≤ m) (hm' : m ≤ 1) (hn : -1 ≤ n)
    (hn' : n ≤ 1) (nz : m ≠ 0 ∨ n ≠ 0) (lo : -(1 / 2) ≤ x) (hi : x < 1 / 2) (ht : 1 ≤ t)
    (hu : 0 ≤ u) (ul : u ≤ 1)
    (e : u ^ 2 = (m : ℝ) ^ 2 + 2 * m * n * x + (n : ℝ) ^ 2 * t ^ 2) :
    u = 1 ∧
      ((n = 0 ∧ (m = 1 ∨ m = -1)) ∨
        (t = 1 ∧
          ((m = 0 ∧ (n = 1 ∨ n = -1)) ∨
            (x = -(1 / 2) ∧ ((m = 1 ∧ n = 1) ∨ (m = -1 ∧ n = -1)))))) := by
  have tl : 1 ≤ t ^ 2 := by nlinarith
  have upper : u ^ 2 ≤ 1 := by nlinarith
  interval_cases m <;> interval_cases n <;> norm_num at e ⊢
  all_goals
    first
    | omega
    | (repeat' apply And.intro)
  all_goals
    first
    | nlinarith
    | (rcases e with e | e <;> linarith)

private lemma shellCoords (z : ℍ) (h : reduced z) (m n : ℤ) (nz : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ ‖(m : ℂ) + n * (z : ℂ)‖ ∧
      (‖(m : ℂ) + n * (z : ℂ)‖ = 1 ↔
        (n = 0 ∧ (m = 1 ∨ m = -1)) ∨
          (‖(z : ℂ)‖ = 1 ∧
            ((m = 0 ∧ (n = 1 ∨ n = -1)) ∨
              (z.re = -(1 / 2) ∧ ((m = 1 ∧ n = 1) ∨ (m = -1 ∧ n = -1)))))) := by
  have H := geom z h; have E := normCalc z m n; have E0 := normCalc z 0 1
  simp only [Int.cast_zero, Int.cast_one, zero_add, one_mul] at E0
  have a := h.1.1; have b := h.1.2; have c := h.2.1; have yn := z.im_pos
  have forward (le : ‖(m : ℂ) + n * (z : ℂ)‖ ≤ 1) :
    ‖(m : ℂ) + n * (z : ℂ)‖ = 1 ∧
      ((n = 0 ∧ (m = 1 ∨ m = -1)) ∨
        (‖(z : ℂ)‖ = 1 ∧
          ((m = 0 ∧ (n = 1 ∨ n = -1)) ∨
            (z.re = -(1 / 2) ∧ ((m = 1 ∧ n = 1) ∨ (m = -1 ∧ n = -1)))))) := by
    obtain ⟨l, r, u, v⟩ := smallCoords z h m n le
    apply contactAux m n z.re ‖(z : ℂ)‖ _ l r u v nz a b c (norm_nonneg _) le
    rw [E, E0]; ring
  constructor
  · by_contra! lt; exact lt.ne (forward lt.le).1
  · constructor
    · intro e; exact (forward e.le).2
    · rintro
            (⟨rfl, rfl | rfl⟩ |
                ⟨eq, (⟨rfl, rfl | rfl⟩ | ⟨re, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩) <;>
          norm_num at E ⊢ <;>
        nlinarith [norm_nonneg ((1 : ℂ) + (z : ℂ)), norm_nonneg ((-1 : ℂ) + -(z : ℂ))]

/-- **The shortest shell and the sharp packing fraction of a reduced planar lattice.**
For every $\tau\in\mathbb H$ there are $\gamma\in\mathrm{SL}(2,\mathbb Z)$ and
$c\in\mathbb C^\times$ such that, with $z=\gamma\tau$, the lattice $\mathbb Z+\mathbb Z\tau$
equals $c\,(\mathbb Z+\mathbb Z z)$, and the following hold. For all integers $m,n$ not both
$0$, $|m+nz|\ge1$; and $|m+nz|=1$ exactly when $(m,n)=\pm(1,0)$, or $|z|=1$ and
$(m,n)=\pm(0,1)$, or $|z|=1$, $\operatorname{Re}z=-1/2$ and $(m,n)=\pm(1,1)$. The disk
fraction $\delta=\pi(1/2)^2/\operatorname{covol}(\mathbb Z+\mathbb Z z)$ equals
$\pi/(4\operatorname{Im}z)$ and satisfies $\delta\le\pi/(2\sqrt3)$, with
$\delta=\pi/(2\sqrt3)$ exactly when $\operatorname{Re}z=-1/2$ and $\operatorname{Im}z=\sqrt3/2$.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §2, Theorem 2.12 and Aside 2.15, pp. 32–34. Milne applies reduction to the hexagonal extremizer. The contact classification and normalized disk fraction are derived here, the fundamental domain and the covolume being taken as known.
-/
public theorem reduced_planar_lattice_shortest_shell_and_packing_equality (τ : ℍ) :
    ∃ (γ : SL(2, ℤ)) (c : ℂˣ),
      let z := γ • τ
      ((ofTau τ τ.im_pos.ne').lattice : Set ℂ) =
          c • ((ofTau z z.im_pos.ne').lattice : Set ℂ) ∧
        (∀ m n : ℤ,
            m ≠ 0 ∨ n ≠ 0 →
              1 ≤ ‖(m : ℂ) + n * (z : ℂ)‖ ∧
                (‖(m : ℂ) + n * (z : ℂ)‖ = 1 ↔
                  (n = 0 ∧ (m = 1 ∨ m = -1)) ∨
                    (‖(z : ℂ)‖ = 1 ∧
                      ((m = 0 ∧ (n = 1 ∨ n = -1)) ∨
                        (z.re = -(1 / 2) ∧ ((m = 1 ∧ n = 1) ∨ (m = -1 ∧ n = -1))))))) ∧
          (let δ := Real.pi * (1 / 2) ^ 2 / (ofTau z z.im_pos.ne').covolume
          δ = Real.pi / (4 * z.im) ∧
            δ ≤ Real.pi / (2 * Real.sqrt 3) ∧
              (δ = Real.pi / (2 * Real.sqrt 3) ↔
                z.re = -(1 / 2) ∧ z.im = Real.sqrt 3 / 2)) := by
  obtain ⟨γ, hγ⟩ := (exists_smul_mem_halfOpen_and_eq τ).1
  obtain ⟨c, hc⟩ := changePeriods γ τ; let z := γ • τ; have H : reduced z := hγ
  refine ⟨γ, c, hc, shellCoords z H, ?_⟩; rw [covolume_ofTau_upperHalfPlane]; dsimp only
  have h := geom z H; have y := z.im_pos
  have r : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have rs := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have low : Real.sqrt 3 ≤ 2 * z.im := by nlinarith [h.2]
  have eq : Real.pi * (1 / 2) ^ 2 / z.im = Real.pi / (4 * z.im) := by ring
  rw [eq]
  refine ⟨rfl, div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith), ?_⟩
  constructor
  · intro e
    have E :=
      (div_eq_div_iff (by positivity : 4 * z.im ≠ 0)
            (by positivity : 2 * Real.sqrt 3 ≠ 0)).mp
        e
    have ey : z.im = Real.sqrt 3 / 2 := by
      have ee :=
        (mul_eq_zero.mp
              (show Real.pi * (2 * Real.sqrt 3 - 4 * z.im) = 0 by
                linear_combination E)).resolve_left
          Real.pi_ne_zero
      linarith
    refine ⟨?_, ey⟩; have a := H.1.1; have b := H.1.2; rw [ey] at h; by_contra! hn
    nlinarith [h.1,
      mul_pos (show 0 < 1 / 2 - z.re by linarith)
        (show 0 < z.re + 1 / 2 by rcases lt_or_gt_of_ne hn with hl | hg <;> linarith)]
  · rintro ⟨_, ey⟩; rw [ey]; ring


end PeriodPair
