/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import MathlibExt.Analysis.Convex.EllPosition.TrigClass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hilbert-space bound on the complex Mehler pairing

For trigonometric polynomials `ψ` and `G`, the entire function `TrigPoly.pair ψ G` extends to
complex `z` the pairing of `ψ` with `TrigPoly.mehler G ρ` (real `ρ`). That average is defined here
on coefficient lists (frequencies `ρ tⱼ`, coefficients damped by `exp (-(1 - ρ²) ‖tⱼ‖² / 2)`); for
`ρ² + σ² = 1` it is the function `x ↦ ∫ G (ρ x + σ y) dγ(y)`, the classical Mehler
(Ornstein–Uhlenbeck) operator applied to `G` (`TrigPoly.integral_eval_rotation`). The classical
operator itself is not defined in this development. We bound the complex extension on the closed
unit disc: `‖pair ψ G z‖ ≤ ‖ψ‖_{L²} ‖G‖_{L²}` for `‖z‖ ≤ 1`, by expanding `pair ψ G` in a power
series whose `k`-th coefficient is an inner product of `k`-fold tensors.

## References

* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University Press,
  1989, Chapter 2 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open Module
open scoped RealInnerProductSpace Nat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Square-root bound from a family of arithmetic-mean bounds.** Let $a, b \ge 0$ and $X$ be real
numbers. If $X \le (\lambda a + \lambda^{-1} b)/2$ for every $\lambda > 0$, then
$X \le \sqrt{a} \, \sqrt{b}$. -/
theorem _root_.Real.le_sqrt_mul_sqrt_of_forall {X a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → X ≤ (l * a + l⁻¹ * b) / 2) : X ≤ √a * √b := by
  have hsa := Real.sqrt_nonneg a
  have hsb := Real.sqrt_nonneg b
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set δ := ε / (√a + √b + 1) with hδ
  have hden : 0 < √a + √b + 1 := by positivity
  have hδpos : 0 < δ := div_pos hε hden
  have ha' : a / (√a + δ) ≤ √a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.mul_self_sqrt ha, mul_nonneg hsa hδpos.le]
  have hb' : b / (√b + δ) ≤ √b := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.mul_self_sqrt hb, mul_nonneg hsb hδpos.le]
  have hl : 0 < (√b + δ) / (√a + δ) := by positivity
  have h1 : (√b + δ) / (√a + δ) * a ≤ √a * (√b + δ) := by
    rw [show (√b + δ) / (√a + δ) * a = a / (√a + δ) * (√b + δ) by ring]
    exact mul_le_mul_of_nonneg_right ha' (by positivity)
  have h2 : ((√b + δ) / (√a + δ))⁻¹ * b ≤ √b * (√a + δ) := by
    rw [show ((√b + δ) / (√a + δ))⁻¹ * b = b / (√b + δ) * (√a + δ) by rw [inv_div]; ring]
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have hε' : δ * (√a + √b) < ε := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  calc X ≤ ((√b + δ) / (√a + δ) * a + ((√b + δ) / (√a + δ))⁻¹ * b) / 2 := h _ hl
    _ ≤ (√a * (√b + δ) + √b * (√a + δ)) / 2 := by linarith
    _ = √a * √b + δ * (√a + √b) / 2 := by ring
    _ < √a * √b + ε := by nlinarith

namespace TrigPoly

/-- **Coefficients by parity.** Let $E$ be any type. For a trigonometric polynomial $G$ on $E$, that
is, $m \ge 0$ terms with frequencies $t_j \in E$, cosine coefficients $a_j \in E$ and sine
coefficients $b_j \in E$ ($1 \le j \le m$), and for $k \in \mathbb{N}$, this is the family
$c^{(k)}_j$ ($1 \le j \le m$) equal to $a_j$ when $k$ is even and to $b_j$ when $k$ is odd. The
selection uses no structure on $E$.

Source: defined here. -/
noncomputable def coefK (G : TrigPoly E) (k : ℕ) (j : Fin G.m) : E :=
  if Even k then G.cosCoef j else G.sinCoef j

/-- **The $k$-th coefficient tensor of a trigonometric polynomial.** Let $E$ be a finite-dimensional
real inner product space of dimension $n$. Let $e_1, \dots, e_n$ be the orthonormal basis of $E$
fixed once and for all for $E$. Let $G$ be a trigonometric polynomial on $E$ with frequencies $t_j$,
cosine coefficients $a_j$, sine coefficients $b_j$ and Gaussian weights
$w_j = e^{-\lVert t_j\rVert^2/2}$ ($1 \le j \le m$), so that, as a function, $G(x) = \sum_{j=1}^m
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. For $k \in \mathbb{N}$ let
$c^{(k)}_j$ be $a_j$ for even $k$ and $b_j$ for odd $k$. The $k$-th tensor of $G$ is the real-valued
function of an index $i_0 \in \{1, \dots, n\}$ and a tuple $(i_1, \dots, i_k) \in \{1, \dots, n\}^k$
given by $T^{(k)}_G(i_0; i_1, \dots, i_k) = \sum_j w_j \, \langle e_{i_0}, c^{(k)}_j\rangle
\prod_{q=1}^k \langle e_{i_q}, t_j\rangle$.

Source: defined here. -/
noncomputable def tens (G : TrigPoly E) (k : ℕ)
    (p : Fin (finrank ℝ E) × (Fin k → Fin (finrank ℝ E))) : ℝ :=
  ∑ j, G.wt j * ⟪stdOrthonormalBasis ℝ E p.1, G.coefK k j⟫ *
    ∏ m, ⟪stdOrthonormalBasis ℝ E (p.2 m), G.freq j⟫

/-- **Taylor coefficients of the complex pairing.** Let $E$ be a real inner product space. Let
$\psi$ be a trigonometric polynomial on $E$ with frequencies $s_l$, cosine coefficients $\alpha_l$,
sine coefficients $\beta_l$ and Gaussian weights $v_l = e^{-\lVert s_l\rVert^2/2}$, and $G$ one with
frequencies $t_j$, cosine coefficients $a_j$, sine coefficients $b_j$ and weights
$w_j = e^{-\lVert t_j\rVert^2/2}$; as a function,
$G(x) = \sum_j (\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$, and similarly
for $\psi$. For $k \in \mathbb{N}$ write $c^{(k)}_j$ for the cosine coefficient $a_j$ of $G$ when
$k$ is even and for its sine coefficient $b_j$ when $k$ is odd, and similarly $d^{(k)}_l$ for $\psi$
(equal to $\alpha_l$ or $\beta_l$). For $k \in \mathbb{N}$ this is the real number $C_k(\psi, G) =
\sum_{l,j} v_l w_j \, \langle d^{(k)}_l, c^{(k)}_j\rangle \, \langle s_l, t_j\rangle^k$; the number
$C_k(\psi, G)/k!$ is the $k$-th Taylor coefficient at $0$ of the function $\Pi_{\psi,G}$ defined
with the trigonometric polynomials (proved below).

Source: defined here. -/
noncomputable def coefT (ψ G : TrigPoly E) (k : ℕ) : ℝ :=
  ∑ l, ∑ j, ψ.wt l * G.wt j * (⟪ψ.coefK k l, G.coefK k j⟫ * ⟪ψ.freq l, G.freq j⟫ ^ k)

omit [FiniteDimensional ℝ E] in
/-- **Power of an inner product as a sum over coordinate tuples.** Let $E$ be a real inner product
space, $n$ its dimension, and $b_1, \dots, b_n$ an orthonormal basis of $E$. For all $s, t \in E$
and $k \in \mathbb{N}$, $\sum_{\iota} \prod_{m=1}^k \langle b_{\iota(m)}, s\rangle \, \langle
b_{\iota(m)}, t\rangle = \langle s, t\rangle^k$, where the sum runs over all maps
$\iota : \{1, \dots, k\} \to \{1, \dots, n\}$. -/
theorem sum_prod_inner_pow (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (s t : E) (k : ℕ) :
    ∑ ι : Fin k → Fin (finrank ℝ E), ∏ m, (⟪b (ι m), s⟫ * ⟪b (ι m), t⟫) = ⟪s, t⟫ ^ k := by
  have h1 : ∑ i, ⟪b i, s⟫ * ⟪b i, t⟫ = ⟪s, t⟫ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) s]
  calc ∑ ι : Fin k → Fin (finrank ℝ E), ∏ m, (⟪b (ι m), s⟫ * ⟪b (ι m), t⟫)
      = ∑ ι ∈ Fintype.piFinset (fun _ : Fin k ↦ (Finset.univ : Finset (Fin (finrank ℝ E)))),
          ∏ m, (⟪b (ι m), s⟫ * ⟪b (ι m), t⟫) := by rw [Fintype.piFinset_univ]
    _ = ∏ _m : Fin k, ∑ i, ⟪b i, s⟫ * ⟪b i, t⟫ :=
        (Finset.prod_univ_sum (fun _ ↦ Finset.univ) (fun _ i ↦ ⟪b i, s⟫ * ⟪b i, t⟫)).symm
    _ = ⟪s, t⟫ ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]

/-- **Contraction of two coefficient tensors.** Let $E$ be a finite-dimensional real inner product
space of dimension $n$. Let $\psi$ be a trigonometric polynomial on $E$ with frequencies $s_l$,
cosine coefficients $\alpha_l$, sine coefficients $\beta_l$ and Gaussian weights
$v_l = e^{-\lVert s_l\rVert^2/2}$, and $G$ one with frequencies $t_j$, cosine coefficients $a_j$,
sine coefficients $b_j$ and weights $w_j = e^{-\lVert t_j\rVert^2/2}$; as a function, $G(x) = \sum_j
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$, and similarly for $\psi$. For
$k \in \mathbb{N}$ write $c^{(k)}_j$ for the cosine coefficient $a_j$ of $G$ when $k$ is even and
for its sine coefficient $b_j$ when $k$ is odd, and similarly $d^{(k)}_l$ for $\psi$ (equal to
$\alpha_l$ or $\beta_l$). Let $T^{(k)}_\psi$ and $T^{(k)}_G$ be the $k$-th coefficient tensors in
the fixed orthonormal basis $e_1, \dots, e_n$ of $E$, so that $T^{(k)}_G(i_0; i_1, \dots, i_k) =
\sum_j w_j \, \langle e_{i_0}, c^{(k)}_j\rangle \prod_{q=1}^k \langle e_{i_q}, t_j\rangle$, and
similarly for $\psi$. Then the sum of $T^{(k)}_\psi T^{(k)}_G$ over all indices
$i_0, i_1, \dots, i_k$ equals $C_k(\psi, G) = \sum_{l,j} v_l w_j \, \langle d^{(k)}_l,
c^{(k)}_j\rangle \, \langle s_l, t_j\rangle^k$. -/
theorem sum_tens_mul_tens (ψ G : TrigPoly E) (k : ℕ) :
    ∑ p, ψ.tens k p * G.tens k p = coefT ψ G k := by
  unfold tens coefT
  set b := stdOrthonormalBasis ℝ E
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∑ i, ⟪b i, ψ.coefK k l⟫ * ⟪b i, G.coefK k j⟫ = ⟪ψ.coefK k l, G.coefK k j⟫ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) (ψ.coefK k l)]
  have h2 := sum_prod_inner_pow b (ψ.freq l) (G.freq j) k
  rw [Fintype.sum_prod_type]
  dsimp only
  calc _ = ψ.wt l * G.wt j * ((∑ i, ⟪b i, ψ.coefK k l⟫ * ⟪b i, G.coefK k j⟫) *
          ∑ ι : Fin k → Fin (finrank ℝ E), ∏ m, (⟪b (ι m), ψ.freq l⟫ * ⟪b (ι m), G.freq j⟫)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ι _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        ring
    _ = _ := by rw [h1, h2]

/-- **Nonnegativity of the diagonal Taylor coefficients.** Let $E$ be a finite-dimensional real
inner product space of dimension $n$. Let $G$ be a trigonometric polynomial on $E$ with frequencies
$t_j$, cosine coefficients $a_j$, sine coefficients $b_j$ and Gaussian weights
$w_j = e^{-\lVert t_j\rVert^2/2}$ ($1 \le j \le m$), so that, as a function, $G(x) = \sum_{j=1}^m
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. For $k \in \mathbb{N}$ let
$c^{(k)}_j$ be $a_j$ for even $k$ and $b_j$ for odd $k$. Then $C_k(G, G) = \sum_{l,j} w_l w_j \,
\langle c^{(k)}_l, c^{(k)}_j\rangle \, \langle t_l, t_j\rangle^k \ge 0$. -/
theorem coefT_self_nonneg (G : TrigPoly E) (k : ℕ) : 0 ≤ coefT G G k := by
  rw [← sum_tens_mul_tens]
  exact Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _

/-- **Arithmetic-mean bound on the Taylor coefficients of the pairing.** Let $E$ be a
finite-dimensional real inner product space of dimension $n$. Let $\psi$ be a trigonometric
polynomial on $E$ with frequencies $s_l$, cosine coefficients $\alpha_l$, sine coefficients
$\beta_l$ and Gaussian weights $v_l = e^{-\lVert s_l\rVert^2/2}$, and $G$ one with frequencies
$t_j$, cosine coefficients $a_j$, sine coefficients $b_j$ and weights
$w_j = e^{-\lVert t_j\rVert^2/2}$; as a function, $G(x) = \sum_j (\cos\langle x, t_j\rangle\, a_j +
\sin\langle x, t_j\rangle\, b_j)$, and similarly for $\psi$. For $k \in \mathbb{N}$ write
$c^{(k)}_j$ for the cosine coefficient $a_j$ of $G$ when $k$ is even and for its sine coefficient
$b_j$ when $k$ is odd, and similarly $d^{(k)}_l$ for $\psi$ (equal to $\alpha_l$ or $\beta_l$).
Write $C_k(\psi, G) = \sum_{l,j} v_l w_j \, \langle d^{(k)}_l, c^{(k)}_j\rangle \, \langle s_l,
t_j\rangle^k$. Then for every $k \in \mathbb{N}$ and every real $\lambda > 0$, $|C_k(\psi, G)| \le
\bigl(\lambda \, C_k(\psi, \psi) + \lambda^{-1} C_k(G, G)\bigr)/2$. -/
theorem abs_coefT_le (ψ G : TrigPoly E) (k : ℕ) {l : ℝ} (hl : 0 < l) :
    |coefT ψ G k| ≤ (l * coefT ψ ψ k + l⁻¹ * coefT G G k) / 2 := by
  rw [← sum_tens_mul_tens, ← sum_tens_mul_tens, ← sum_tens_mul_tens, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  have hll : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
  have : 0 ≤ l⁻¹ * (l * |ψ.tens k p| - |G.tens k p|) ^ 2 := by positivity
  have key : l⁻¹ * (l * |ψ.tens k p| - |G.tens k p|) ^ 2 = l * (ψ.tens k p * ψ.tens k p) -
      2 * (|ψ.tens k p| * |G.tens k p|) + l⁻¹ * (G.tens k p * G.tens k p) := by
    have h1 : |ψ.tens k p| ^ 2 = ψ.tens k p * ψ.tens k p := by rw [sq_abs, sq]
    have h2 : |G.tens k p| ^ 2 = G.tens k p * G.tens k p := by rw [sq_abs, sq]
    rw [← h1, ← h2]
    field_simp
    ring
  rw [abs_mul]
  linarith [key, this]

omit [FiniteDimensional ℝ E] in
/-- **Value of the complex pairing at one.** Let $E$ be a real inner product space. Let $\psi$ be a
trigonometric polynomial on $E$ with frequencies $s_l$, cosine coefficients $\alpha_l$, sine
coefficients $\beta_l$ and Gaussian weights $v_l = e^{-\lVert s_l\rVert^2/2}$, and $G$ one with
frequencies $t_j$, cosine coefficients $a_j$, sine coefficients $b_j$ and weights
$w_j = e^{-\lVert t_j\rVert^2/2}$; as a function, $G(x) = \sum_j (\cos\langle x, t_j\rangle\, a_j +
\sin\langle x, t_j\rangle\, b_j)$, and similarly for $\psi$. Then $\Pi_{\psi,G}(1)$ is the
closed-form Gaussian pairing $\sum_{l,j} v_l w_j (\langle \alpha_l, a_j\rangle \cosh\langle s_l,
t_j\rangle + \langle \beta_l, b_j\rangle \sinh\langle s_l, t_j\rangle)$ (a real number), where
$\Pi_{\psi,G}$ is the entire function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem pair_one (ψ G : TrigPoly E) : pair ψ G 1 = (inner2 ψ G : ℂ) := by
  simp [pair, inner2, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]

omit [FiniteDimensional ℝ E] in
/-- **Power series of the complex pairing.** Let $E$ be a real inner product space. Let $\psi$ be a
trigonometric polynomial on $E$ with frequencies $s_l$, cosine coefficients $\alpha_l$, sine
coefficients $\beta_l$ and Gaussian weights $v_l = e^{-\lVert s_l\rVert^2/2}$, and $G$ one with
frequencies $t_j$, cosine coefficients $a_j$, sine coefficients $b_j$ and weights
$w_j = e^{-\lVert t_j\rVert^2/2}$; as a function, $G(x) = \sum_j (\cos\langle x, t_j\rangle\, a_j +
\sin\langle x, t_j\rangle\, b_j)$, and similarly for $\psi$. For $k \in \mathbb{N}$ write
$c^{(k)}_j$ for the cosine coefficient $a_j$ of $G$ when $k$ is even and for its sine coefficient
$b_j$ when $k$ is odd, and similarly $d^{(k)}_l$ for $\psi$ (equal to $\alpha_l$ or $\beta_l$).
Write $C_k(\psi, G) = \sum_{l,j} v_l w_j \, \langle d^{(k)}_l, c^{(k)}_j\rangle \, \langle s_l,
t_j\rangle^k$. Then for every complex $z$ the series $\sum_{k \ge 0} \frac{z^k}{k!} C_k(\psi, G)$
converges unconditionally to $\Pi_{\psi,G}(z)$, where $\Pi_{\psi,G}$ is the entire function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem hasSum_pair (ψ G : TrigPoly E) (z : ℂ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k ! : ℂ) * (coefT ψ G k : ℂ)) (pair ψ G z) := by
  have hterm : ∀ l j, HasSum (fun k : ℕ ↦ z ^ k / (k ! : ℂ) *
      ((ψ.wt l * G.wt j * (⟪ψ.coefK k l, G.coefK k j⟫ * ⟪ψ.freq l, G.freq j⟫ ^ k) : ℝ) : ℂ))
      (((ψ.wt l * G.wt j : ℝ) : ℂ) *
        ((⟪ψ.cosCoef l, G.cosCoef j⟫ : ℂ) * Complex.cosh (z * ⟪ψ.freq l, G.freq j⟫) +
          (⟪ψ.sinCoef l, G.sinCoef j⟫ : ℂ) * Complex.sinh (z * ⟪ψ.freq l, G.freq j⟫))) := by
    intro l j
    set u : ℂ := ((⟪ψ.freq l, G.freq j⟫ : ℝ) : ℂ)
    set w : ℂ := ((ψ.wt l * G.wt j : ℝ) : ℂ)
    have he := (Complex.hasSum_cosh (z * u)).mul_left (w * ⟪ψ.cosCoef l, G.cosCoef j⟫)
    have ho := (Complex.hasSum_sinh (z * u)).mul_left (w * ⟪ψ.sinCoef l, G.sinCoef j⟫)
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    refine HasSum.even_add_odd ?_ ?_
    · convert he using 1
      funext k
      simp only [coefK, even_two_mul, ite_true, u, w]
      push_cast
      ring
    · convert ho using 1
      funext k
      simp only [coefK, Nat.not_even_two_mul_add_one, ite_false, u, w]
      push_cast
      ring
  have hs := hasSum_sum (s := Finset.univ) fun l _ ↦
    hasSum_sum (s := Finset.univ) fun j _ ↦ hterm l j
  unfold pair
  convert hs using 1
  funext k
  simp only [coefT, Complex.ofReal_sum, Finset.mul_sum]

omit [FiniteDimensional ℝ E] in
/-- **Series for the closed-form pairing of a trigonometric polynomial with itself.** Let $E$ be a
real inner product space. Let $G$ be a trigonometric polynomial on $E$ with frequencies $t_j$,
cosine coefficients $a_j$, sine coefficients $b_j$ and Gaussian weights
$w_j = e^{-\lVert t_j\rVert^2/2}$ ($1 \le j \le m$), so that, as a function, $G(x) = \sum_{j=1}^m
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. For $k \in \mathbb{N}$ let
$c^{(k)}_j$ be $a_j$ for even $k$ and $b_j$ for odd $k$, and $C_k(G, G) = \sum_{l,j} w_l w_j \,
\langle c^{(k)}_l, c^{(k)}_j\rangle \, \langle t_l, t_j\rangle^k$. Then the series
$\sum_{k \ge 0} C_k(G, G)/k!$ converges unconditionally to the closed-form pairing $\langle G,
G\rangle_2 = \sum_{l,j} w_l w_j (\langle a_l, a_j\rangle \cosh\langle t_l, t_j\rangle + \langle b_l,
b_j\rangle \sinh\langle t_l, t_j\rangle)$. -/
theorem hasSum_coefT_self (G : TrigPoly E) :
    HasSum (fun k : ℕ ↦ coefT G G k / (k ! : ℝ)) (inner2 G G) := by
  have h := hasSum_pair G G 1
  rw [pair_one] at h
  refine Complex.hasSum_ofReal.1 ?_
  convert h using 1
  funext k
  push_cast
  ring

/-- **Hilbert-space bound on the complex pairing.** Let $E$ be a finite-dimensional real inner
product space of dimension $n$. Let $\psi$ be a trigonometric polynomial on $E$ with frequencies
$s_l$, cosine coefficients $\alpha_l$, sine coefficients $\beta_l$ and Gaussian weights
$v_l = e^{-\lVert s_l\rVert^2/2}$, and $G$ one with frequencies $t_j$, cosine coefficients $a_j$,
sine coefficients $b_j$ and weights $w_j = e^{-\lVert t_j\rVert^2/2}$; as a function, $G(x) = \sum_j
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$, and similarly for $\psi$. For
a trigonometric polynomial $H$ with frequencies $r_j$, coefficients $h_j, h'_j$ and weights $u_j$,
write $\langle H, H\rangle_2 = \sum_{l,j} u_l u_j (\langle h_l, h_j\rangle \cosh\langle r_l,
r_j\rangle + \langle h'_l, h'_j\rangle \sinh\langle r_l, r_j\rangle)$, which equals
$\int_E \lVert H(x)\rVert^2 \, d\gamma(x)$ for the standard Gaussian measure $\gamma$ on $E$ with
its Borel $\sigma$-algebra (proved in another file). Then for every complex $z$ with $|z| \le 1$,
$|\Pi_{\psi,G}(z)| \le \sqrt{\langle \psi, \psi\rangle_2} \, \sqrt{\langle G, G\rangle_2}$, where
$\Pi_{\psi,G}$ is the entire function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem norm_pair_le (ψ G : TrigPoly E) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖pair ψ G z‖ ≤ √(inner2 ψ ψ) * √(inner2 G G) := by
  have hψ := hasSum_coefT_self ψ
  have hG := hasSum_coefT_self G
  have hψ0 : 0 ≤ inner2 ψ ψ :=
    hasSum_le (fun k ↦ div_nonneg (coefT_self_nonneg ψ k) (Nat.cast_nonneg _)) hasSum_zero hψ
  have hG0 : 0 ≤ inner2 G G :=
    hasSum_le (fun k ↦ div_nonneg (coefT_self_nonneg G k) (Nat.cast_nonneg _)) hasSum_zero hG
  refine Real.le_sqrt_mul_sqrt_of_forall hψ0 hG0 fun l hl ↦ ?_
  have hg : HasSum (fun k : ℕ ↦ (l * coefT ψ ψ k + l⁻¹ * coefT G G k) / 2 / (k ! : ℝ))
      ((l * inner2 ψ ψ + l⁻¹ * inner2 G G) / 2) := by
    convert ((hψ.mul_left l).add (hG.mul_left l⁻¹)).div_const 2 using 1
    funext k
    ring
  refine (hasSum_pair ψ G z).norm_le_of_bounded hg fun k ↦ ?_
  have hk : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  calc ‖z‖ ^ k / (k ! : ℝ) * |coefT ψ G k| ≤ 1 / (k ! : ℝ) * |coefT ψ G k| := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hz
    _ ≤ 1 / (k ! : ℝ) * ((l * coefT ψ ψ k + l⁻¹ * coefT G G k) / 2) := by
        gcongr
        exact abs_coefT_le ψ G k hl
    _ = _ := by ring

end TrigPoly

end MathlibExt.ConvexGeometry
