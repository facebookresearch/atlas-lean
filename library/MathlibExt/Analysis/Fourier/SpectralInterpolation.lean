/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Analysis.Fourier.SpectralConventions

/-!
# Periodic spectral interpolation

On an even, equally spaced grid, sampling folds Fourier coefficients into residue classes.
The retained modes give an orthogonal error decomposition and a spectral derivative;
splitting the Nyquist mode restores conjugate symmetry.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Analysis.SpectralInterpolationWanted

open MeasureTheory
open scoped BigOperators
open MathlibExt.Analysis.Fourier.SpectralConventions

instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def gridNode (N : ℕ) (j : ZMod N) : ℝ :=
  2 * Real.pi * (j.val : ℝ) / (N : ℝ)

noncomputable def samples (N : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : ZMod N → ℂ :=
  fun j => u (↑(gridNode N j) : AddCircle (2 * Real.pi))

noncomputable def discreteCoeff (N : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) (k : ℤ) : ℂ :=
  normalizedDft (samples N u) (k : ZMod N)

noncomputable def truncation (M : ℕ)
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
    AddCircle.fourierCoeff (⇑u) k • (AddCircle.fourier k) x

noncomputable def sampledFourierSum (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
    discreteCoeff N u k • (AddCircle.fourier k) x

noncomputable def symmetricDeriv (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
    (Complex.I * (k : ℂ) * discreteCoeff N u k) • (AddCircle.fourier k) x

noncomputable def symmetricSampledFourierSum (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => (∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      discreteCoeff N u k • (AddCircle.fourier k) x) +
    (((1 / 2 : ℂ) * discreteCoeff N u (-(M : ℤ))) •
      ((AddCircle.fourier (-(M : ℤ))) x + (AddCircle.fourier (M : ℤ)) x))

private abbrev Torus := AddCircle (2 * Real.pi)

private theorem mode_at_node {N : ℕ} [NeZero N] (j : ZMod N) (k : ℤ) :
    AddCircle.fourier k (gridNode N j : Torus) = ZMod.stdAddChar ((k : ZMod N) * j) := by
  have hcast : (k : ZMod N) * j = ((k * (j.val : ℤ) : ℤ) : ZMod N) := by simp
  rw [hcast, ZMod.stdAddChar_coe, AddCircle.fourier_coe_apply]
  congr 1
  unfold gridNode
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, NeZero.ne (N : ℂ)]

-- The normalized discrete character sum is the indicator of one residue class.
private theorem mode_filter {N : ℕ} [NeZero N] (r k : ℤ) (c : ℂ) :
    (N : ℂ)⁻¹ * (∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) *
      (c • AddCircle.fourier r (gridNode N j : Torus))) = if (r : ZMod N) = k then c else 0 := by
  have h (j : ZMod N) : ZMod.stdAddChar (-(j * (k : ZMod N))) *
        (c • AddCircle.fourier r (gridNode N j : Torus)) =
      c * ZMod.stdAddChar (((r : ZMod N) - (k : ZMod N)) * j) := by
    rw [mode_at_node, smul_eq_mul, mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [h, ← Finset.mul_sum]
  by_cases he : (r : ZMod N) = k
  · simp [he, ZMod.card, mul_left_comm, NeZero.ne (N : ℂ)]
  · have hz : (∑ j : ZMod N, ZMod.stdAddChar (((r : ZMod N) - (k : ZMod N)) * j)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr he))
    simp [hz, he]

private theorem alias_sum {N : ℕ} [NeZero N] (u : C(Torus, ℂ)) (k : ℤ)
    (hsum : Summable (fun r : ℤ => ‖AddCircle.fourierCoeff (⇑u) r‖))
    (hpoint : ∀ x : Torus,
      HasSum (fun r : ℤ => AddCircle.fourierCoeff (⇑u) r • AddCircle.fourier r x) (u x)) :
    discreteCoeff N u k = AddCircle.fourierCoeff (⇑u) k +
      ∑' m : {m : ℤ // m ≠ 0}, AddCircle.fourierCoeff (⇑u) (k + (m : ℤ) * (N : ℤ)) := by
  let c := AddCircle.fourierCoeff (⇑u)
  let index := fun m : ℤ => k + m * (N : ℤ)
  have hinj : Function.Injective index := fun _ _ h =>
    mul_right_cancel₀ (NeZero.ne (N : ℤ)) (add_left_cancel h)
  let selected := fun r : ℤ => if (r : ZMod N) = k then c r else 0
  have hs : HasSum selected (discreteCoeff N u k) := by
    have h := (hasSum_sum (s := Finset.univ) fun (j : ZMod N) _ =>
      (hpoint (gridNode N j : Torus)).mul_left (ZMod.stdAddChar (-(j * (k : ZMod N))))).mul_left
        (N : ℂ)⁻¹
    simp only [discreteCoeff, normalizedDft, ZMod.dft_apply, smul_eq_mul, samples]
    exact h.congr_fun fun r => (mode_filter r k (c r)).symm
  have hout (r : ℤ) (hr : r ∉ Set.range index) : selected r = 0 := by
    apply ite_eq_right
    intro he
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k r N).mp he.symm
    exact hr ⟨m, by dsimp [index]; rw [mul_comm m, ← hm]; abel⟩
  have hselected (m : ℤ) : selected (index m) = c (index m) := by simp [selected, index]
  have hres := (hinj.hasSum_iff hout).mpr hs
  have hall : HasSum (fun m => c (index m)) (discreteCoeff N u k) :=
    hres.congr_fun fun m => (hselected m).symm
  have habs : Summable (fun m => c (index m)) := hsum.of_norm.comp_injective hinj
  have hcompl : ((↑({0} : Finset ℤ) : Set ℤ)ᶜ) = {m : ℤ | m ≠ 0} := by ext; simp
  rw [← hall.tsum_eq, ← habs.sum_add_tsum_compl (s := {0}), hcompl]
  simp [index, c]
  rfl

private def poly (s : Finset ℤ) (a : ℤ → ℂ) : C(Torus, ℂ) :=
  ⟨fun x => ∑ k ∈ s, a k • AddCircle.fourier k x, by fun_prop⟩

private theorem coeff_poly (s : Finset ℤ) (a : ℤ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeff (⇑(poly s a)) k = if k ∈ s then a k else 0 := by
  classical
  let term := fun n : ℤ => a n • (⇑(AddCircle.fourier (T := 2 * Real.pi) n) : Torus → ℂ)
  have he : ⇑(poly s a) = ∑ n ∈ s, term n := by ext x; simp [poly, term]
  have ht (n : ℤ) : Integrable (term n) AddCircle.haarAddCircle :=
    ((AddCircle.fourier n).continuous.const_smul (a n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [he, AddCircle.fourierCoeff_sum s term (fun n _ => ht n), Finset.sum_apply]
  simp only [term, AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_fourier,
    Pi.single_apply, smul_eq_mul]
  simp [mul_ite]

private theorem coeff_sub (f g : C(Torus, ℂ)) (k : ℤ) :
    AddCircle.fourierCoeff (⇑(f - g)) k =
      AddCircle.fourierCoeff (⇑f) k - AddCircle.fourierCoeff (⇑g) k := by
  have hint (v : C(Torus, ℂ)) : Integrable (⇑v) AddCircle.haarAddCircle :=
    v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : AddCircle.fourierCoeff (⇑((f - g) + g)) k =
      AddCircle.fourierCoeff (⇑(f - g)) k + AddCircle.fourierCoeff (⇑g) k :=
    congrFun (AddCircle.fourierCoeff_add (hint (f - g)) (hint g)) k
  rw [sub_add_cancel] at he
  rw [he, add_sub_cancel_right]

private theorem parseval (v : C(Torus, ℂ)) : HasSum (fun k => ‖AddCircle.fourierCoeff (⇑v) k‖ ^ 2)
    (∫ x, ‖v x‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  let v₂ := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ v
  have hs := AddCircle.hasSum_sq_fourierCoeff v₂
  have he : (∫ x, ‖v₂ x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ x, ‖v x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) AddCircle.haarAddCircle (𝕜 := ℂ) v] with x hx
    rw [show v₂ x = v x from hx]
  rw [← he]
  simpa only [v₂, AddCircle.fourierCoeff_toLp] using hs

private theorem split_error (s : Finset ℤ) (u : C(Torus, ℂ)) (a : ℤ → ℂ) :
    (∫ x, ‖(u - poly s a) x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (∫ x, ‖(u - poly s (AddCircle.fourierCoeff (⇑u))) x‖ ^ 2 ∂AddCircle.haarAddCircle) +
      (∫ x, ‖(poly s (AddCircle.fourierCoeff (⇑u)) - poly s a) x‖ ^ 2
        ∂AddCircle.haarAddCircle) := by
  let p := poly s (AddCircle.fourierCoeff (⇑u))
  -- In coefficient space the two errors have disjoint supports.
  have hparts := (parseval (u - p)).add (parseval (p - poly s a))
  refine (parseval (u - poly s a)).unique (hparts.congr_fun ?_)
  intro k
  simp only [coeff_sub, p, coeff_poly]
  by_cases hk : k ∈ s <;> simp [hk]

private theorem mode_deriv (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => AddCircle.fourier k (y : Torus))
      (Complex.I * (k : ℂ) * AddCircle.fourier k (x : Torus)) x := by
  convert AddCircle.hasDerivAt_fourier (2 * Real.pi) k x using 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem poly_deriv (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ k ∈ s, a k • AddCircle.fourier k (y : Torus))
      (∑ k ∈ s, (Complex.I * k * a k) • AddCircle.fourier k (x : Torus)) x := by
  apply HasDerivAt.fun_sum
  intro k _
  simpa only [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
    (mode_deriv k x).const_mul (a k)

private theorem nyquist {N M : ℕ} [NeZero N] (hN : N = 2 * M) (j : ZMod N) :
    AddCircle.fourier (-(M : ℤ)) (gridNode N j : Torus) =
      AddCircle.fourier (M : ℤ) (gridNode N j : Torus) := by
  have h : (M : ZMod N) + M = 0 := by
    rw [← Nat.cast_add, ← two_mul, ← hN, ZMod.natCast_self]
  simp only [mode_at_node, Int.cast_neg, Int.cast_natCast, neg_eq_of_add_eq_zero_left h]

private theorem grid_deriv {N M : ℕ} [NeZero N] (hN : N = 2 * M) (u : C(Torus, ℂ))
    (j : ZMod N) : symmetricDeriv N M u (gridNode N j : Torus) =
      deriv (fun y : ℝ => symmetricSampledFourierSum N M u (y : Torus)) (gridNode N j) := by
  let x := gridNode N j
  have hpair := ((mode_deriv (-(M : ℤ)) x).fun_add (mode_deriv (M : ℤ) x)).const_mul
    ((1 / 2 : ℂ) * discreteCoeff N u (-(M : ℤ)))
  have h := ((poly_deriv (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1))
    (discreteCoeff N u) x).fun_add hpair).deriv
  rw [show deriv (fun y : ℝ => symmetricSampledFourierSum N M u (y : Torus)) x = _ from h]
  simp only [symmetricDeriv, x, nyquist hN j, Int.cast_neg, neg_mul, mul_neg]
  ring

open scoped ComplexConjugate in
private theorem conj_discreteCoeff {N : ℕ} [NeZero N] (u : C(Torus, ℂ))
    (hu : ∀ x, (u x).im = 0) (k : ℤ) : conj (discreteCoeff N u k) = discreteCoeff N u (-k) := by
  simp only [discreteCoeff, normalizedDft, ZMod.dft_apply, smul_eq_mul, samples, map_mul,
    map_inv₀, map_natCast, map_sum, ← AddChar.map_neg_eq_conj, Complex.conj_eq_iff_im.mpr (hu _),
    Int.cast_neg, mul_neg, neg_neg]

open scoped ComplexConjugate in
private theorem symmetric_real {N : ℕ} [NeZero N] (M : ℕ) (u : C(Torus, ℂ))
    (hu : ∀ x, (u x).im = 0) (x : Torus) : (symmetricDeriv N M u x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  simp only [symmetricDeriv, smul_eq_mul, map_sum, map_mul, Complex.conj_I, map_intCast,
    conj_discreteCoeff u hu, ← AddCircle.fourier_neg]
  apply Finset.sum_nbij' (fun k : ℤ => -k) (fun k : ℤ => -k)
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · simp
  · simp
  · intro k _
    rw [Int.cast_neg]
    ring

/-- **Periodic Fourier aliasing, orthogonal error splitting and spectral differentiation.**

Let $N=2M$ with $M\ge1$, and let $u$ be a continuous complex-valued $2\pi$-periodic function
whose absolutely convergent Fourier series sums to $u$ at every point. On the modes
$-M\le k<M$, the projection $P_Nu$ uses the continuous Fourier coefficients $\hat u_k$,
whereas the interpolant $I_Nu$ uses the coefficients $\tilde u_k$ of the $1/N$-normalised
forward DFT of the samples at $x_j=2\pi j/N$, with kernel $e^{-ikx_j}$.

For each retained mode, $\tilde u_k=\hat u_k+\sum_{m\in\mathbb Z,\,m\ne0}\hat u_{k+mN}$.
For the $L^2$ norm with normalised Haar measure,
$\|u-I_Nu\|_2^2=\|u-P_Nu\|_2^2+\|P_Nu-I_Nu\|_2^2$. The derivative of $I_Nu$ is the
trigonometric polynomial with coefficients $ik\tilde u_k$ on the retained modes. The
symmetric derivative keeps these multipliers for $-M<k<M$ and sets the coefficient at
$-M$ to zero. At the grid nodes it agrees with differentiating the interpolant that splits
$\tilde u_{-M}$ equally between modes $-M$ and $M$. For real-valued $u$, this symmetric
derivative is real-valued everywhere.

Source: C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods:
Fundamentals in Single Domains* (2006), §§2.1.2–2.1.3.

Source: L. N. Trefethen, *Spectral Methods in MATLAB* (2000), chapter 3. -/
theorem spectralInterpolationAliasingIdentity
    {N M : ℕ} [NeZero N]
    (hN : N = 2 * M) (hM : 1 ≤ M)
    (u : C(AddCircle (2 * Real.pi), ℂ))
    (hsum : Summable (fun k : ℤ => ‖AddCircle.fourierCoeff (⇑u) k‖))
    (hpoint : ∀ x : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ => AddCircle.fourierCoeff (⇑u) k • (AddCircle.fourier k) x) (u x)) :
    (∀ k : ℤ, k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) →
      discreteCoeff N u k = AddCircle.fourierCoeff (⇑u) k +
        ∑' (m : { m : ℤ // m ≠ 0 }), AddCircle.fourierCoeff (⇑u) (k + (m : ℤ) * (N : ℤ)))
    ∧ ((∫ t, ‖⇑u t - sampledFourierSum N M u t‖ ^ 2 ∂AddCircle.haarAddCircle) =
        (∫ t, ‖⇑u t - truncation M u t‖ ^ 2 ∂AddCircle.haarAddCircle) +
        (∫ t, ‖truncation M u t - sampledFourierSum N M u t‖ ^ 2 ∂AddCircle.haarAddCircle))
    ∧ ((∀ x : ℝ, deriv (fun y : ℝ => sampledFourierSum N M u (↑y : AddCircle (2 * Real.pi))) x =
          ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
            (Complex.I * (k : ℂ) * discreteCoeff N u k) • (AddCircle.fourier k) (↑x : AddCircle (2 *
              Real.pi)))
        ∧ (∀ k : ℤ, k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) → k ≠ -(M : ℤ) →
            AddCircle.fourierCoeff (symmetricDeriv N M u) k =
              Complex.I * (k : ℂ) * discreteCoeff N u k)
        ∧ AddCircle.fourierCoeff (symmetricDeriv N M u) (-(M : ℤ)) = 0
        ∧ (∀ j : ZMod N, symmetricDeriv N M u (↑(gridNode N j) : AddCircle (2 * Real.pi)) =
            deriv (fun y : ℝ => symmetricSampledFourierSum N M u (↑y : AddCircle (2 * Real.pi)))
              (gridNode N j))
        ∧ ((∀ x : AddCircle (2 * Real.pi), (u x).im = 0) →
            ∀ x : AddCircle (2 * Real.pi), (symmetricDeriv N M u x).im = 0)) := by
  let retained := Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)
  let interior := Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)
  let d := discreteCoeff N u
  have hc (k : ℤ) (hk : k ∈ retained) : AddCircle.fourierCoeff (symmetricDeriv N M u) k =
      if k = -(M : ℤ) then 0 else Complex.I * k * d k := by
    change AddCircle.fourierCoeff (⇑(poly interior (fun n => Complex.I * n * d n))) k = _
    rw [coeff_poly]
    by_cases he : k = -(M : ℤ)
    · subst k
      simp [interior]
    · have hi : k ∈ interior := by
        simp only [interior, retained, Finset.mem_Icc] at hk ⊢
        omega
      simp [he, hi]
  refine ⟨fun k _ => alias_sum u k hsum hpoint, split_error retained u d,
    fun x => (poly_deriv retained d x).deriv, fun k hk he => (hc k hk).trans (ite_eq_right he),
    ?_, grid_deriv hN u, symmetric_real M u⟩
  have hm : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hny : -(M : ℤ) ∈ retained := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  simpa using hc _ hny

end WantedExt.Analysis.SpectralInterpolationWanted
