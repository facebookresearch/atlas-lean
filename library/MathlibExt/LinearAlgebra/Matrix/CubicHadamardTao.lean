/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The cubic Hadamard matrix of order six

Encode cubic phases by their exponents modulo three. Two rows are orthogonal when each
residue occurs twice among their differences. After dephasing and fixing the second row,
there are only nine candidates for any further row. Their compatibility leaves a single
permutation class.
-/

public section

namespace Matrix

private abbrev R := Fin 6 → Fin 3

local notation "cubicTable" =>
  (!![0,0,0,0,0,0; 0,0,1,2,2,1; 0,1,0,1,2,2; 0,2,1,0,1,2; 0,2,2,1,0,1; 0,1,2,2,1,0] :
    Matrix (Fin 6) (Fin 6) (Fin 3))

private abbrev exponents := cubicTable

private noncomputable abbrev w := Complex.exp (2 * Real.pi * Complex.I / 3)
private noncomputable abbrev valPhase (t : Fin 3) : ℂ := w ^ t.val

/-- **Tao's cubic Hadamard matrix of order six.**
With $\omega=\exp(2\pi i/3)$, the entries of the matrix are $\omega^{E_{ij}}$. In row order,
$E$ has the six exponent strings $000000,001221,010122,021012,022101,012210$.

Source: T. Tao, *Fuglede's conjecture is false in 5 and higher dimensions*, Mathematical
Research Letters 11 (2004), 251–258, §2, displayed $6\times6$ matrix before Theorem 2.2,
pp. 3–4 of arXiv:math/0306134v2 (https://arxiv.org/pdf/math/0306134v2), up to simultaneous
permutation of the rows and columns. -/
@[expose] noncomputable def taoCubicMatrix : Matrix (Fin 6) (Fin 6) ℂ := fun i j ↦
  Complex.exp (2 * Real.pi * Complex.I / 3) ^ (cubicTable i j).val

private lemma primitive : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by decide)

private lemma unitPhase (x : Fin 3) : ‖valPhase x‖ = 1 := by simp [valPhase, w, Complex.norm_exp]

private lemma phase_add (x y : Fin 3) : valPhase (x + y) = valPhase x * valPhase y := by
  change w ^ ((x.val + y.val) % 3) = _
  rw [← pow_eq_pow_mod _ primitive.pow_eq_one, pow_add]

private lemma phase_sub (x y : Fin 3) : valPhase (x - y) = valPhase x * star (valPhase y) := by
  have hunit : valPhase y * star (valPhase y) = 1 := by
    change valPhase y * (starRingEnd ℂ) (valPhase y) = 1
    rw [Complex.mul_conj', unitPhase]
    norm_num
  calc
    _ = (valPhase (x - y) * valPhase y) * star (valPhase y) := by rw [mul_assoc, hunit, mul_one]
    _ = _ := by rw [← phase_add, sub_add_cancel]

private abbrev count (f : R) (t : Fin 3) := (Finset.univ.filter (fun j ↦ f j = t)).card
private abbrev Balanced (f : R) := ∀ t, count f t = 2

private lemma balanced_iff (f : R) : (∑ j, valPhase (f j)) = 0 ↔ Balanced f := by
  have sum_by (F : Fin 3 → ℂ) : (∑ j, F (f j)) = ∑ t, (count f t : ℂ) * F t := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_fiberwise' Finset.univ f F).symm
  have hsum := sum_by valPhase
  simp only [Fin.sum_univ_three] at hsum
  change _ = (count f 0 : ℂ) * w ^ 0 + (count f 1 : ℂ) * w ^ 1 + (count f 2 : ℂ) * w ^ 2 at hsum
  have wrel : 1 + w + w ^ 2 = 0 := by
    have h := primitive.geom_sum_eq_zero (by decide)
    simpa [Finset.sum_range_succ] using h
  have hi : w.im ≠ 0 := by
    intro h
    have e := congrArg Complex.re wrel
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, sq, Complex.mul_re, h, mul_zero,
      sub_zero] at e
    nlinarith [sq_nonneg (w.re + 1 / 2)]
  have ht : count f 0 + count f 1 + count f 2 = 6 := by
    have h := Finset.sum_fiberwise' Finset.univ f (fun _ ↦ (1 : ℕ))
    simpa [Fin.sum_univ_three] using h
  constructor
  · intro h
    have he : (count f 0 : ℂ) - count f 2 + ((count f 1 : ℂ) - count f 2) * w = 0 := by
      rw [h, pow_zero, pow_one, mul_one] at hsum
      linear_combination -hsum - (count f 2 : ℂ) * wrel
    have his := congrArg Complex.im he
    simp [Complex.mul_im] at his
    have h12 : count f 1 = count f 2 := by
      exact_mod_cast sub_eq_zero.mp (his.resolve_right hi)
    rw [h12, sub_self, zero_mul, add_zero, sub_eq_zero] at he
    have h02 : count f 0 = count f 2 := by exact_mod_cast he
    have h₀ : count f 0 = 2 := by omega
    have h₁ : count f 1 = 2 := by omega
    have h₂ : count f 2 = 2 := by omega
    intro t; fin_cases t <;> assumption
  · intro h; rw [hsum, h 0, h 1, h 2]; push_cast; linear_combination (2 : ℂ) * wrel

private def pool : Fin 9 → R :=
  !![0,0,2,1,1,2; 0,1,0,1,2,2; 0,1,0,2,1,2; 0,1,2,1,2,0; 0,1,2,2,1,0;
     0,2,1,0,1,2; 0,2,1,1,0,2; 0,2,2,0,1,1; 0,2,2,1,0,1]

private def orient (p : Fin 9) : Equiv.Perm (Fin 6) :=
  if p = 2 ∨ p = 3 ∨ p = 6 ∨ p = 7 then Equiv.swap 3 4 else Equiv.refl _

private lemma candidate (f : R) (h0 : f 0 = 0) (hf : Balanced f)
    (hd : Balanced (fun j ↦ f j - exponents 1 j)) : ∃ p, ∀ j, f j = pool p j := by
  -- The leading exponent is zero, leaving just 3^5 words in this finite check.
  have tab : ∀ a b c d e : Fin 3, let r : R := ![0,a,b,c,d,e]
      Balanced r → Balanced (fun j ↦ r j - exponents 1 j) → ∃ p, ∀ j, r j = pool p j := by decide
  have he : f = ![0, f 1, f 2, f 3, f 4, f 5] := by funext j; fin_cases j <;> first | exact h0 | rfl
  specialize tab (f 1) (f 2) (f 3) (f 4) (f 5)
  dsimp only at tab; rw [← he] at tab; exact tab hf hd

-- Distinct orthogonal candidates occupy one of two four-row families. Swapping the
-- fourth and fifth columns identifies the two families. The remaining candidate has no partner.
private lemma compatible : ∀ p q : Fin 9, Balanced (fun j ↦ pool p j - pool q j) →
    (∃ i, ∀ j, pool p j = exponents i (orient p j)) ∧
      (∃ i, ∀ j, pool q j = exponents i (orient p j)) := by decide

private lemma classify_normal (L : Fin 6 → R) (h0 : ∀ j, L 0 j = 0) (h1 : L 1 = exponents 1)
    (hc : ∀ i, L i 0 = 0) (hd : ∀ i k, i ≠ k → Balanced (fun j ↦ L i j - L k j)) :
    ∃ (ρ τ : Equiv.Perm (Fin 6)), ∀ i j, L i j = exponents (ρ i) (τ j) := by
  have cand (i : Fin 6) (hi : i ≠ 0) (hi' : i ≠ 1) : ∃ p, ∀ j, L i j = pool p j :=
    candidate _ (hc i) (by simpa [h0] using hd i 0 hi) (by simpa [h1] using hd i 1 hi')
  obtain ⟨p, hp⟩ := cand 2 (by decide) (by decide)
  have pair (i : Fin 6) (hiz : i ≠ 0) (hio : i ≠ 1) (hit : 2 ≠ i) :
      (∃ a, ∀ j, L 2 j = exponents a (orient p j)) ∧
        (∃ a, ∀ j, L i j = exponents a (orient p j)) := by
    obtain ⟨q, hq⟩ := cand i hiz hio
    simpa only [hp, hq] using compatible p q (by simpa only [hp, hq] using hd 2 i hit)
  have rows (i : Fin 6) : ∃ a, ∀ j, L i j = exponents a (orient p j) := by
    by_cases hi : i = 0
    · subst i; exact ⟨0, fun j ↦ (h0 j).trans ((show ∀ t, (0 : Fin 3) = exponents 0 t by decide) _)⟩
    by_cases hi' : i = 1
    · subst i; refine ⟨1, fun j ↦ ?_⟩; rw [h1]
      exact (show ∀ p j, exponents 1 j = exponents 1 (orient p j) by decide) _ _
    by_cases ht : i = 2
    · subst i; exact (pair 3 (by decide) (by decide) (by decide)).1
    exact (pair i hi hi' (Ne.symm ht)).2
  choose f hf using rows
  have hinj : Function.Injective f := by
    intro i k he; by_contra hn
    have hb := hd i k hn 0
    simp only [hf, he, sub_self] at hb
    norm_num [count] at hb
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj), orient p, hf⟩

private lemma phase_cube (x : Fin 3) : valPhase x ^ 3 = 1 := by
  change (w ^ x.val) ^ 3 = 1
  rw [← pow_mul, Nat.mul_comm, pow_mul, primitive.pow_eq_one, one_pow]

private lemma exists_phase {z : ℂ} (hz : z ^ 3 = 1) : ∃ i : Fin 3, valPhase i = z := by
  obtain ⟨k, hk, e⟩ := primitive.eq_pow_of_pow_eq_one hz
  exact ⟨⟨k, hk⟩, e⟩

private lemma transform_balanced {f : R} (hf : Balanced f) (σ : Equiv.Perm (Fin 6))
    (a : Fin 3) : Balanced (fun j ↦ f (σ j) - a) := by
  intro t
  have h := Equiv.sum_comp σ (fun k ↦ if f k = t + a then (1 : ℕ) else 0)
  simp only [Finset.sum_boole] at h
  simpa [count, sub_eq_iff_eq_add] using h.trans (hf (t + a))

private lemma phase_matrix_iff (L : Fin 6 → R) :
    (of fun i j ↦ valPhase (L i j)).IsHadamard ↔
      ∀ i k, i ≠ k → Balanced (fun j ↦ L i j - L k j) := by
  let H := of fun i j ↦ valPhase (L i j)
  have hrow (i k : Fin 6) : (H * Hᴴ) i k = ∑ j, valPhase (L i j - L k j) := by
    simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, of_apply, phase_sub]
  constructor
  · intro h i k hik
    apply (balanced_iff _).mp
    change H.IsHadamard at h
    rw [← hrow, h.mul_conjTranspose]; simp [hik]
  · intro h; change H.IsHadamard
    apply IsHadamard.of_mul_conjTranspose
    · intro i j; apply Unitary.mem_iff_self_mul_star.mpr
      change valPhase _ * (starRingEnd ℂ) (valPhase _) = 1
      rw [Complex.mul_conj', unitPhase]; norm_num
    · ext i k; rw [hrow]; by_cases hik : i = k
      · subst k; simp [valPhase]
      · rw [(balanced_iff _).mpr (h i k hik)]; simp [hik]
    · norm_num [isRegular_iff_ne_zero]

private lemma tao_balanced :
    ∀ i k : Fin 6, i ≠ k → Balanced (fun j ↦ exponents i j - exponents k j) := by
  decide

private lemma classify_log (L : Fin 6 → R) (hd : ∀ i k, i ≠ k → Balanced (fun j ↦ L i j - L k j)) :
    ∃ (ρ τ : Equiv.Perm (Fin 6)) (a b : Fin 6 → Fin 3),
      ∀ i j, L i j = a i + b j + exponents (ρ i) (τ j) := by
  classical
  let f : R := fun j ↦ L 1 j - L 0 j
  have hcard (t : Fin 3) : Fintype.card {j // exponents 1 j = t} = Fintype.card {j // f j = t} := by
    simp only [Fintype.card_subtype]
    exact ((show ∀ t, count (exponents 1) t = 2 by decide) t).trans (hd 1 0 (by decide) t).symm
  let eqv (t : Fin 3) := Fintype.equivOfCardEq (hcard t)
  let σ := Equiv.ofFiberEquiv eqv
  have sorted (j) : f (σ j) = exponents 1 j := Equiv.ofFiberEquiv_map eqv j
  let b (j : Fin 6) := L 0 j
  let a (i : Fin 6) := L i (σ 0) - b (σ 0)
  let N (i j : Fin 6) := L i (σ j) - b (σ j) - a i
  have top (j) : N 0 j = 0 := by simp [N, a, b]
  have leftCol (i) : N i 0 = 0 := by simp [N, a]
  have second : N 1 = exponents 1 := by
    funext j; change f (σ j) - f (σ 0) = _
    rw [sorted, sorted, show exponents 1 0 = 0 by decide, sub_zero]
  have diff (i k : Fin 6) (hik : i ≠ k) : Balanced (fun j ↦ N i j - N k j) := by
    have e (j : Fin 6) : N i j - N k j = (L i (σ j) - L k (σ j)) - (a i - a k) := by dsimp [N]; abel
    simpa only [e] using transform_balanced (hd i k hik) σ (a i - a k)
  obtain ⟨ρ, τ, hN⟩ := classify_normal N top second leftCol diff
  refine ⟨ρ, σ.symm.trans τ, a, b, ?_⟩
  intro i j; have h := hN i (σ.symm j)
  dsimp only [N] at h; rw [σ.apply_symm_apply] at h
  change L i j = a i + b j + exponents (ρ i) (τ (σ.symm j)); rw [← h]; abel

/-- **Tao's matrix is a complex Hadamard matrix with cubic entries.**
The six rows and the six columns of Tao's matrix are mutually orthogonal within each family,
with squared length six; every entry has modulus one and cube equal to one.

Source: T. Tao, *Fuglede's conjecture is false in 5 and higher dimensions*, Mathematical
Research Letters 11 (2004), 251–258, §2, displayed matrix and discussion before Theorem 2.2,
pp. 3–4 of arXiv:math/0306134v2 (https://arxiv.org/pdf/math/0306134v2). -/
theorem taoCubicMatrix_spec : taoCubicMatrix.IsHadamard ∧ ∀ i j, taoCubicMatrix i j ^ 3 = 1 :=
  ⟨(phase_matrix_iff _).mpr tao_balanced, fun _ _ ↦ phase_cube _⟩

/-- **Classification of cubic Hadamard matrices of order six.**
A complex $6\times6$ matrix is Hadamard with entries whose cubes equal one if and only if
it is obtained from Tao's cubic matrix by independently permuting its rows and columns and
multiplying each row and column by a cube root of unity.

Source: P. H. J. Lampio, P. R. J. Östergård and F. Szöllősi, *Orderly generation of Butson
Hadamard matrices*, Mathematics of Computation 89 (2020), 313–331, §4.1, Theorem 4.1 and
Table 2, entry $(6,3)$, pp. 7–8 of arXiv:1707.02287v1 (https://arxiv.org/pdf/1707.02287v1),
for uniqueness up to monomial equivalence.

Source: T. Tao, *Fuglede's conjecture is false in 5 and higher dimensions*, Mathematical
Research Letters 11 (2004), 251–258, §2, pp. 3–4 of arXiv:math/0306134v2
(https://arxiv.org/pdf/math/0306134v2), for the representative. -/
theorem isHadamard_cubic_iff_equivalent_tao (H : Matrix (Fin 6) (Fin 6) ℂ) :
    (H.IsHadamard ∧ ∀ i j, H i j ^ 3 = 1) ↔
      ∃ (ρ τ : Equiv.Perm (Fin 6)) (u v : Fin 6 → ℂ), (∀ i, u i ^ 3 = 1) ∧
        (∀ j, v j ^ 3 = 1) ∧ ∀ i j, H i j = u i * v j * taoCubicMatrix (ρ i) (τ j) := by
  constructor
  · rintro ⟨hh, hc⟩
    choose L hL using fun i j ↦ exists_phase (hc i j)
    have he : of (fun i j ↦ valPhase (L i j)) = H := by ext i j; exact hL i j
    obtain ⟨ρ, τ, a, b, hb⟩ := classify_log L ((phase_matrix_iff _).mp (he.symm ▸ hh))
    refine ⟨ρ, τ, fun i ↦ valPhase (a i), fun j ↦ valPhase (b j), fun _ ↦ phase_cube _,
      fun _ ↦ phase_cube _, ?_⟩
    intro i j; rw [← hL i j, hb, phase_add, phase_add]; rfl
  · rintro ⟨ρ, τ, u, v, hu, hv, he⟩
    choose a ha using fun i ↦ exists_phase (hu i)
    choose b hb using fun j ↦ exists_phase (hv j)
    let L (i j : Fin 6) := a i + b j + exponents (ρ i) (τ j)
    have hL : of (fun i j ↦ valPhase (L i j)) = H := by
      ext i j; simp only [of_apply, L, phase_add, ha, hb, he, taoCubicMatrix]
    refine ⟨hL ▸ (phase_matrix_iff _).mpr ?_, fun i j ↦ ?_⟩
    · intro i k hik
      have e (j : Fin 6) : L i j - L k j =
          (exponents (ρ i) (τ j) - exponents (ρ k) (τ j)) - (a k - a i) := by dsimp [L]; abel
      simpa only [e] using transform_balanced (tao_balanced _ _ (ρ.injective.ne hik)) τ (a k - a i)
    · rw [← hL]; exact phase_cube _

end Matrix
