/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import MathlibExt.Analysis.InnerProductSpace.KantorovichInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gustafson's first antieigenvalue

The quotient of the Rayleigh numerator by the image norm is the cosine of the turning angle
at a unit vector. To bound it below, apply weighted Kantorovich to the spectral weights tilted
by the eigenvalues. To attain the bound, combine unit eigenvectors at the two ends of the
spectrum, weighting each by the square root of the *opposite* endpoint's fraction.
-/

open Real Finset
open MathlibExt.Analysis.InnerProductSpace.KantorovichInequality

namespace Matrix
namespace Antieigenvalue

-- With the tilted weights pᵢ = wᵢ eᵢ / q, the two Kantorovich factors become s²/q and 1/q.
private lemma lower {n : ℕ} {w e : Fin n → ℝ} {m M q s : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (he : ∀ i, m ≤ e i ∧ e i ≤ M) (hq : q = ∑ i, w i * e i)
    (hs : s ^ 2 = ∑ i, w i * e i ^ 2) (hs0 : 0 < s) :
    2 * sqrt (m * M) / (m + M) ≤ q / s := by
  have hpos : 0 < q := by
    apply hm.trans_le; rw [hq]
    calc m = ∑ i, w i * m := by rw [← sum_mul, hw1, one_mul]
         _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i).1 (hw i)
  let p i := w i * e i / q
  have hp : ∑ i, p i = 1 := by simp only [p, ← sum_div, ← hq, div_self hpos.ne']
  have hk := weighted_kantorovich (w := p) (lam := e)
    (fun i => div_nonneg (mul_nonneg (hw i) (hm.le.trans (he i).1)) hpos.le) hp hm he
  have h1 : ∑ i, p i * e i = s ^ 2 / q := by
    rw [hs, sum_div]; apply sum_congr rfl; intro i _; dsimp [p]; ring
  have h2 : ∑ i, p i / e i = 1 / q := by
    rw [← hw1, sum_div]; apply sum_congr rfl; intro i _
    dsimp [p]; field_simp [(hm.trans_le (he i).1).ne']
  rw [h1, h2] at hk
  have hsq : (2 * sqrt (m * M) * s) ^ 2 ≤ (q * (m + M)) ^ 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * m * M)).mp hk
    field_simp [hpos.ne'] at hh
    nlinarith only [hh, congrArg (fun z : ℝ => 4 * s ^ 2 * z) (sq_sqrt (mul_pos hm hM).le)]
  have hh := le_of_sq_le_sq hsq (mul_nonneg hpos.le (add_pos hm hM).le)
  rwa [div_le_div_iff₀ (add_pos hm hM) hs0]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mix {T : E →ₗ[ℝ] E} {u v : E} {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0) (heu : T u = m • u) (hev : T v = M • v) :
    let x := sqrt (M / (m + M)) • u + sqrt (m / (m + M)) • v
    ‖x‖ = 1 ∧ inner ℝ x (T x) / ‖T x‖ = 2 * sqrt (m * M) / (m + M) := by
  intro x
  let a := sqrt (M / (m + M)); let b := sqrt (m / (m + M))
  have ha : a ^ 2 = M / (m + M) := sq_sqrt (by positivity)
  have hb : b ^ 2 = m / (m + M) := sq_sqrt (by positivity)
  have orth (a b c d : ℝ) : inner ℝ (a • u + b • v) (c • u + d • v) = a * c + b * d := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ho, show inner ℝ v u = 0 by rwa [real_inner_comm], real_inner_self_eq_norm_sq, hu, hv]; ring
  have tx : T x = (a * m) • u + (b * M) • v := by
    simp only [x, map_add, map_smul, heu, hev, smul_smul, a, b]
  have hn : ‖x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; change inner ℝ (a • u + b • v) _ = _
    rw [orth, ← sq, ← sq, ha, hb]; field_simp; ring
  have ht : ‖T x‖ ^ 2 = m * M := by
    rw [← real_inner_self_eq_norm_sq, tx, orth]
    calc a * m * (a * m) + b * M * (b * M) = a ^ 2 * m ^ 2 + b ^ 2 * M ^ 2 := by ring
         _ = _ := by rw [ha, hb]; field_simp
  have hi : inner ℝ x (T x) = 2 * m * M / (m + M) := by
    rw [tx]; change inner ℝ (a • u + b • v) _ = _; rw [orth]
    calc a * (a * m) + b * (b * M) = a ^ 2 * m + b ^ 2 * M := by ring
         _ = _ := by rw [ha, hb]; ring
  have hn' : ‖T x‖ = sqrt (m * M) := by rw [← ht, sqrt_sq (norm_nonneg _)]
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hn), ?_⟩
  rw [hi, hn']; field_simp [ne_of_gt (sqrt_pos.mpr (mul_pos hm hM)), (add_pos hm hM).ne']
  nlinarith [sq_sqrt (mul_pos hm hM).le]

end Antieigenvalue

open Antieigenvalue in
/-- **First antieigenvalue of a real positive definite matrix.** Let $A$ be real symmetric
positive definite of nonzero size, with smallest and largest eigenvalues $m,M$. The least value
of $\langle x,Ax\rangle/\|Ax\|$ over unit vectors $x$ is $2\sqrt{mM}/(m+M)$. There are unit
$m$- and $M$-eigenvectors $u,v$ such that, when $m<M$, the unit vector
$\sqrt{M/(m+M)}\,u+\sqrt{m/(m+M)}\,v$ attains this minimum. When $m=M$, $u$ itself attains it.

Source: K. Gustafson, *Antieigenvalue analysis for continuum mechanics, economics, and number
theory*, Special Matrices 4 (2016), no. 1 (https://doi.org/10.1515/spma-2016-0001). Read in
arXiv:1505.03678v1, §1, (1), (4) and the first formula in (5), pp. 1–2
(https://arxiv.org/pdf/1505.03678v1). The separate witness when the extremes coincide, including
in dimension one, is derived here. -/
public theorem PosDef.first_antieigenvalue {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosDef) :
    let T := A.toEuclideanLin
    let h := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    let e := h.eigenvalues finrank_euclideanSpace_fin
    let m := e (Fin.last n)
    let M := e 0
    let c := 2 * sqrt (m * M) / (m + M)
    let Q (x : EuclideanSpace ℝ (Fin (n + 1))) := inner ℝ x (T x) / ‖T x‖
    IsLeast {r : ℝ | ∃ x, ‖x‖ = 1 ∧ Q x = r} c ∧
      ∃ u v, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ T u = m • u ∧ T v = M • v ∧
        let x := if m = M then u else sqrt (M / (m + M)) • u + sqrt (m / (m + M)) • v
        ‖x‖ = 1 ∧ Q x = c := by
  intro T h e m M c Q
  let dim := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)
  let b := h.eigenvectorBasis dim
  let u := b (Fin.last n); let v := b 0
  have hu : ‖u‖ = 1 := b.norm_eq_one _
  have hv : ‖v‖ = 1 := b.norm_eq_one _
  have heu : T u = m • u := apply_eigenvectorBasis_real h dim _
  have hev : T v = M • v := apply_eigenvectorBasis_real h dim _
  have pos (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ≠ 0) : 0 < inner ℝ x (T x) := by
    have hp := hA.re_dotProduct_pos (x := x.ofLp) (fun hz => hx (WithLp.ofLp_injective 2 hz))
    change 0 < (A *ᵥ x.ofLp) ⬝ᵥ star x.ofLp; rw [dotProduct_comm]; exact hp
  have hm : 0 < m := by
    have hp := pos u (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))
    simpa [heu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] using hp
  have hbounds (i : Fin (n + 1)) : m ≤ e i ∧ e i ≤ M :=
    ⟨h.eigenvalues_antitone dim (Fin.le_last i), h.eigenvalues_antitone dim (Fin.zero_le i)⟩
  have hM := hm.trans_le (hbounds 0).1
  let x := if m = M then u else sqrt (M / (m + M)) • u + sqrt (m / (m + M)) • v
  have attain : ‖x‖ = 1 ∧ Q x = c := by
    by_cases he : m = M
    · rw [show x = u from ite_eq_left he]; refine ⟨hu, ?_⟩
      change inner ℝ u (T u) / ‖T u‖ = 2 * sqrt (m * M) / (m + M)
      rw [heu, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos hm, hu, ← he, Real.sqrt_mul_self hm.le]; field_simp; norm_num
    · have hi : Fin.last n ≠ (0 : Fin (n + 1)) := fun hi => he (congrArg e hi)
      have ho : inner ℝ u v = 0 := b.orthonormal.2 hi
      rw [show x = _ from ite_eq_right he]; exact mix hm hM hu hv ho heu hev
  refine ⟨⟨⟨x, attain⟩, ?_⟩, u, v, hu, hv, heu, hev, attain⟩
  rintro _ ⟨z, hz, rfl⟩
  let w (i : Fin (n + 1)) := (b.repr z i) ^ 2
  have hn : 0 < ‖T z‖ := norm_pos_iff.mpr fun hzero => by
    have hp := pos z (norm_ne_zero_iff.mp (hz ▸ one_ne_zero)); rw [hzero, inner_zero_right] at hp
    exact lt_irrefl _ hp
  apply lower (w := w) (e := e) hm hM (fun i => sq_nonneg _) _ hbounds
    (rayleigh_eq_weighted_sum h dim z) _ hn
  · change ∑ i, (b.repr z i) ^ 2 = 1; rw [sum_weights_eq_norm_sq h dim z, hz, one_pow]
  · calc ‖T z‖ ^ 2 = inner ℝ (T z) (T z) := (real_inner_self_eq_norm_sq _).symm
         _ = inner ℝ z (T (T z)) := h z (T z)
         _ = _ := second_moment_eq_weighted_sum h dim z

end Matrix
