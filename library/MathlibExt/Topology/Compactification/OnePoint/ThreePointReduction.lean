/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import MathlibExt.Algebra.Polynomial.BelyiPolynomials
import Mathlib.Algebra.Order.Field.Basic

/-!
# Moving finitely many rational points to `0`, `1` and `∞`

For a finite set `T` of points of `ℙ¹(ℚ) = OnePoint ℚ` there is a map `q : ℙ¹(ℚ) → ℙ¹(ℚ)` with
`q(T) ⊆ {0, 1, ∞}` that is a composite of fractional linear transformations with rational
coefficients (the action of `GL (Fin 2) ℚ`, `OnePoint.instGLAction`) and of the polynomial maps
`q₁ = c z ^ m (1 - z) ^ n`, `m, n ≥ 1` (`Polynomial.belyiPolynomial m n`, extended by `∞ ↦ ∞`:
`OnePoint.belyiPolynomialMap`). See `OnePoint.exists_isThreePointComposite_image_subset`.

The proof is an induction on the number of points of `T` outside `{0, 1, ∞}`. A point `r` of
`T \ {0, 1, ∞}` is moved into the open interval `(0, 1)` by the identity, `z ↦ 1 / z` or
`z ↦ z / (z - 1)`, which map `{0, 1, ∞}` into itself; there it is `m / (m + n)` with `m, n ≥ 1`,
and `q₁` sends `0` and `1` to `0`, `m / (m + n)` to `1` and `∞` to `∞`.

## References

* B. Köck, *Belyi's theorem revisited*, Beitr. Algebra Geom. 45 (2004), no. 1, 253–265,
  arXiv:math/0108222v2, proof of Lemma (3.6), p. 11: the polynomials
  `q₁(z) = (m + n)^{m+n} / (m^m n^n) z^m (1 - z)^n ∈ ℚ[z]`, which map `0, m / (m + n), 1, ∞` onto
  `{0, 1, ∞}`, composed with fractional linear transformations, by induction on the number of
  points of `T`.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial Matrix

namespace OnePoint

-- Köck's polynomial `q₁ = c z ^ m (1 - z) ^ n` on `ℙ¹(ℚ)`, with `∞ ↦ ∞`.
noncomputable def belyiPolynomialMap (m n : ℕ) : OnePoint ℚ → OnePoint ℚ :=
  OnePoint.map fun z => (belyiPolynomial m n).eval z

-- The maps `ℙ¹(ℚ) → ℙ¹(ℚ)` built by composition from fractional linear transformations with
-- rational coefficients and the polynomials `q₁ = c z ^ m (1 - z) ^ n` with `m, n ≥ 1`.
inductive IsThreePointComposite : (OnePoint ℚ → OnePoint ℚ) → Prop
  | smul (g : GL (Fin 2) ℚ) : IsThreePointComposite fun x => g • x
  | belyi {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : IsThreePointComposite (belyiPolynomialMap m n)
  | comp {f g : OnePoint ℚ → OnePoint ℚ} :
      IsThreePointComposite f → IsThreePointComposite g → IsThreePointComposite (f ∘ g)

-- `x ∈ {0, 1, ∞}`.
private def IsZeroOneInfty (x : OnePoint ℚ) : Prop :=
  x = ((0 : ℚ) : OnePoint ℚ) ∨ x = ((1 : ℚ) : OnePoint ℚ) ∨ x = ∞

private lemma belyiPolynomialMap_isZeroOneInfty {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {x : OnePoint ℚ} (hx : IsZeroOneInfty x) : IsZeroOneInfty (belyiPolynomialMap m n x) := by
  rcases hx with rfl | rfl | rfl
  · left
    rw [belyiPolynomialMap, map_some, belyiPolynomial_eval_zero m n hm]
  · left
    rw [belyiPolynomialMap, map_some, belyiPolynomial_eval_one m n hn]
  · right; right
    rw [belyiPolynomialMap, map_infty]

-- `z ↦ 1 / z`.
private noncomputable def invGL : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two_of])

-- `z ↦ z / (z - 1)`.
private noncomputable def divSubOneGL : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [det_fin_two_of])

private lemma invGL_smul_coe {r : ℚ} (hr : r ≠ 0) : invGL • (r : OnePoint ℚ) = ((1 / r : ℚ) :
    OnePoint ℚ) := by
  rw [smul_some_eq_ite, invGL, GeneralLinearGroup.val_mkOfDetNeZero]
  simp [hr]

private lemma divSubOneGL_smul_coe {r : ℚ} (hr : r ≠ 1) :
    divSubOneGL • (r : OnePoint ℚ) = ((r / (r - 1) : ℚ) : OnePoint ℚ) := by
  rw [smul_some_eq_ite, divSubOneGL, GeneralLinearGroup.val_mkOfDetNeZero]
  have : r + -1 ≠ 0 := fun h => hr (by linarith)
  simp [this, sub_eq_add_neg]

private lemma invGL_isZeroOneInfty {x : OnePoint ℚ} (hx : IsZeroOneInfty x) :
    IsZeroOneInfty (invGL • x) := by
  rcases hx with rfl | rfl | rfl
  · right; right
    rw [smul_some_eq_ite, invGL, GeneralLinearGroup.val_mkOfDetNeZero]
    simp
  · right; left
    rw [invGL_smul_coe one_ne_zero, div_one]
  · left
    rw [smul_infty_eq_ite, invGL, GeneralLinearGroup.val_mkOfDetNeZero]
    simp

private lemma divSubOneGL_isZeroOneInfty {x : OnePoint ℚ} (hx : IsZeroOneInfty x) :
    IsZeroOneInfty (divSubOneGL • x) := by
  rcases hx with rfl | rfl | rfl
  · left
    rw [divSubOneGL_smul_coe zero_ne_one, zero_div]
  · right; right
    rw [smul_some_eq_ite, divSubOneGL, GeneralLinearGroup.val_mkOfDetNeZero]
    simp
  · right; left
    rw [smul_infty_eq_ite, divSubOneGL, GeneralLinearGroup.val_mkOfDetNeZero]
    simp

-- A rational point other than `0` and `1` is moved into `(0, 1)` by a fractional linear
-- transformation that maps `{0, 1, ∞}` into itself.
private lemma exists_smul_mem_Ioo {r : ℚ} (h0 : r ≠ 0) (h1 : r ≠ 1) :
    ∃ g : GL (Fin 2) ℚ, (∀ x, IsZeroOneInfty x → IsZeroOneInfty (g • x)) ∧
      ∃ s : ℚ, 0 < s ∧ s < 1 ∧ g • (r : OnePoint ℚ) = s := by
  rcases lt_or_gt_of_ne h0 with hr | hr
  · refine ⟨divSubOneGL, fun x hx => divSubOneGL_isZeroOneInfty hx, r / (r - 1), ?_, ?_,
      divSubOneGL_smul_coe h1⟩
    · exact div_pos_of_neg_of_neg hr (by linarith)
    · rw [div_lt_one_of_neg (by linarith)]
      linarith
  · rcases lt_or_gt_of_ne h1 with hr1 | hr1
    · exact ⟨1, fun x hx => by rwa [one_smul], r, hr, hr1, one_smul _ _⟩
    · refine ⟨invGL, fun x hx => invGL_isZeroOneInfty hx, 1 / r, by positivity, ?_,
        invGL_smul_coe h0⟩
      rw [div_lt_one (by linarith)]
      exact hr1

-- A rational `s ∈ (0, 1)` is `m / (m + n)` with `m, n ≥ 1`.
private lemma exists_eq_div_add {s : ℚ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ s = m / (m + n) := by
  have hnum : 0 < s.num := Rat.num_pos.2 hs0
  have hden : (0 : ℚ) < s.den := by exact_mod_cast s.den_pos
  have hlt : (s.num : ℚ) < s.den := by
    have := hs1
    rw [← Rat.num_div_den s, div_lt_one hden] at this
    exact this
  have hlt' : s.num.toNat < s.den := by
    have h := Int.toNat_of_nonneg hnum.le
    have : (s.num.toNat : ℤ) < s.den := by rw [h]; exact_mod_cast hlt
    exact_mod_cast this
  refine ⟨s.num.toNat, s.den - s.num.toNat, by omega, by omega, ?_⟩
  have hm : ((s.num.toNat : ℕ) : ℚ) = s.num := by
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  rw [Nat.cast_sub hlt'.le, hm, add_sub_cancel, Rat.num_div_den]

/-- **Moving finitely many rational points to $0$, $1$ and $\infty$.** Let $T$ be a finite subset
of $\mathbb{P}^1(\mathbb{Q}) = \mathbb{Q} \cup \{\infty\}$. Then there is a rational function
$q \in \mathbb{Q}(z)$ with $q(T) \subset \{0, 1, \infty\}$ that is a composite of fractional
linear transformations $z \mapsto \frac{az + b}{cz + d}$ with $a, b, c, d \in \mathbb{Q}$ and
$ad - bc \ne 0$, and of polynomials $q_1 = c_{m,n} \, z^m (1 - z)^n$ with $m, n \ge 1$ and
$c_{m,n} = \frac{(m+n)^{m+n}}{m^m n^n}$.

Here $\mathbb{P}^1(\mathbb{Q})$ is `OnePoint ℚ`, and $q$ is recorded by the map it induces on
$\mathbb{P}^1(\mathbb{Q})$: `GL (Fin 2) ℚ` acts by fractional linear transformations
(`OnePoint.instGLAction`), $q_1$ is `Polynomial.belyiPolynomial m n` extended by
$\infty \mapsto \infty$ (`OnePoint.belyiPolynomialMap`), and the composites are
`OnePoint.IsThreePointComposite`. -/
theorem exists_isThreePointComposite_image_subset (T : Finset (OnePoint ℚ)) :
    ∃ q, IsThreePointComposite q ∧ ∀ t ∈ T,
      q t = ((0 : ℚ) : OnePoint ℚ) ∨ q t = ((1 : ℚ) : OnePoint ℚ) ∨ q t = ∞ := by
  classical
  suffices h : ∀ N (T : Finset (OnePoint ℚ)), (T.filter fun x => ¬ IsZeroOneInfty x).card = N →
      ∃ q, IsThreePointComposite q ∧ ∀ t ∈ T, IsZeroOneInfty (q t) from h _ T rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro T hT
    by_cases hempty : (T.filter fun x => ¬ IsZeroOneInfty x) = ∅
    · refine ⟨fun x => (1 : GL (Fin 2) ℚ) • x, .smul 1, fun t ht => ?_⟩
      change IsZeroOneInfty ((1 : GL (Fin 2) ℚ) • t)
      rw [one_smul]
      by_contra hn
      have : t ∈ T.filter fun x => ¬ IsZeroOneInfty x := Finset.mem_filter.2 ⟨ht, hn⟩
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    · obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hempty
      have htT := (Finset.mem_filter.1 ht).1
      have htS := (Finset.mem_filter.1 ht).2
      obtain ⟨r, rfl⟩ : ∃ r : ℚ, t = r := by
        cases t with
        | infty => exact absurd (Or.inr (Or.inr rfl)) htS
        | coe r => exact ⟨r, rfl⟩
      have h0 : r ≠ 0 := fun h => htS (Or.inl (by rw [h]))
      have h1 : r ≠ 1 := fun h => htS (Or.inr (Or.inl (by rw [h])))
      obtain ⟨g, hg, s, hs0, hs1, hgs⟩ := exists_smul_mem_Ioo h0 h1
      obtain ⟨m, n, hm, hn, rfl⟩ := exists_eq_div_add hs0 hs1
      set φ : OnePoint ℚ → OnePoint ℚ := fun x => belyiPolynomialMap m n (g • x) with hφ
      have hφr : φ r = ((1 : ℚ) : OnePoint ℚ) := by
        rw [hφ]
        dsimp only
        rw [hgs, belyiPolynomialMap, map_some, belyiPolynomial_eval_div m n hm hn]
      have hsub : ((T.image φ).filter fun x => ¬ IsZeroOneInfty x) ⊆
          ((T.filter fun x => ¬ IsZeroOneInfty x).erase (r : OnePoint ℚ)).image φ := by
        intro y hy
        obtain ⟨hyT, hyS⟩ := Finset.mem_filter.1 hy
        obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.1 hyT
        refine Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨fun hxr => ?_, ?_⟩, rfl⟩
        · rw [hxr, hφr] at hyS
          exact hyS (Or.inr (Or.inl rfl))
        · refine Finset.mem_filter.2 ⟨hxT, fun hx => hyS ?_⟩
          exact belyiPolynomialMap_isZeroOneInfty hm hn (hg x hx)
      have hlt : ((T.image φ).filter fun x => ¬ IsZeroOneInfty x).card < N := by
        calc _ ≤ (((T.filter fun x => ¬ IsZeroOneInfty x).erase (r : OnePoint ℚ)).image φ).card :=
              Finset.card_le_card hsub
          _ ≤ ((T.filter fun x => ¬ IsZeroOneInfty x).erase (r : OnePoint ℚ)).card :=
              Finset.card_image_le
          _ < N := by rw [← hT]; exact Finset.card_erase_lt_of_mem ht
      obtain ⟨q, hq, hqT⟩ := ih _ hlt (T.image φ) rfl
      refine ⟨q ∘ φ, .comp hq (.comp (.belyi hm hn) (.smul g)), fun x hx => ?_⟩
      exact hqT _ (Finset.mem_image_of_mem _ hx)

end OnePoint

end
