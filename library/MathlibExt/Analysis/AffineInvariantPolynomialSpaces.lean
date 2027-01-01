/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.Analysis.Approximation.GridDifferenceRigidity

/-!
# Finite-dimensional spaces of continuous functions stable under affine substitutions

Let `V` be a finite-dimensional space of continuous functions `ℝ → ℝ` and let `γ` be a real number
with `γ ≠ 0` and `|γ| ≠ 1`. If `V` is stable under `f ↦ f (r + γ ·)` for every real `r`, then `V`
is the space of polynomial functions of degree less than `dim V`
(`mem_iff_polynomial_of_affine_stable`).

The proof: `f ↦ f (γ ·)` is injective on `V`, so bijective, and `V` is stable under the
translations `τ_s f = f (· + s)`. Since `τ_s` and `τ_{γ s}` are conjugate by `f ↦ f (γ ·)`, they
have the same characteristic polynomial; it depends continuously on `s`, because linear functionals
on `V` are continuous, so it is that of `τ_0 = 1`, namely `(X - 1)^d` with `d = dim V`. By
Cayley–Hamilton every `f ∈ V` has vanishing forward differences of order `d` for every step, and
`Real.exists_polynomial_iff_grid_differences`, applied to the translates of `f`, makes `f` a
polynomial of degree less than `d`. The dimensions then agree.
-/

@[expose] public section

open Polynomial Filter Topology

namespace Real

/- Forward differences of step one of the samples `f (n / q)` are the samples of the forward
differences of step `1 / q`. -/
private lemma fwdDiff_iter_grid (q k : ℕ) (f : ℝ → ℝ) :
    (fwdDiff 1)^[k] (fun n : ℕ ↦ f ((n : ℝ) / q)) =
      fun n : ℕ ↦ (fwdDiff (1 / (q : ℝ)))^[k] f ((n : ℝ) / q) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext n
    simp only [fwdDiff, Nat.cast_add, Nat.cast_one, add_div]

/- A continuous function whose forward differences of order `d` vanish for every step is a
polynomial of degree less than `d`. -/
private lemma exists_polynomial_of_fwdDiff_iter {f : ℝ → ℝ} (hf : Continuous f) {d : ℕ}
    (h : ∀ s, (fwdDiff s)^[d] f = 0) : ∃ p : ℝ[X], p.degree < d ∧ f = fun x ↦ p.eval x := by
  rcases d with _ | d
  · refine ⟨0, by simp, ?_⟩
    funext x
    simpa using congrFun (h 1) x
  have hgrid : ∀ c : ℝ, ∃ P : ℝ[X], P.natDegree ≤ d ∧
      ∀ x ∈ Set.Ici (0 : ℝ), P.eval x = f (x + c) := by
    intro c
    refine (exists_polynomial_iff_grid_differences (D := {q | 0 < q}) (fun q hq ↦ hq)
      (not_bddAbove_iff.2 fun N ↦ ⟨N + 1, Nat.succ_pos N, Nat.lt_succ_self N⟩)
      (f := fun x ↦ f (x + c)) (hf.comp (continuous_id.add continuous_const)).continuousOn d).2
      fun q _ ↦ ?_
    have e1 := fwdDiff_iter_grid q (d + 1) (fun x ↦ f (x + c))
    have e2 : (fwdDiff (1 / (q : ℝ)))^[d + 1] (fun x ↦ f (x + c)) =
        fun x ↦ (fwdDiff (1 / (q : ℝ)))^[d + 1] f (x + c) :=
      funext fun x ↦ _root_.fwdDiff_iter_comp_add (1 / (q : ℝ)) f c (d + 1) x
    rw [e1, e2, h]
    rfl
  obtain ⟨p, hp, hp0⟩ := hgrid 0
  refine ⟨p, degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le hp)), ?_⟩
  funext y
  obtain ⟨N, hN⟩ := exists_nat_ge (-y)
  obtain ⟨P, -, hP⟩ := hgrid (-N)
  have hPp : P = p.comp (X - C (N : ℝ)) := by
    refine sub_eq_zero.1 (eq_zero_of_infinite_isRoot _ ((Set.Ici_infinite (N : ℝ)).mono
      fun x hx ↦ ?_))
    have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg N) hx
    simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_comp, eval_X, eval_C]
    rw [hP x hx0, hp0 (x - N) (sub_nonneg.2 hx)]
    ring_nf
  have h1 := hP (y + N) (by simp only [Set.mem_Ici]; linarith)
  rw [hPp] at h1
  simpa using h1.symm

/-- **A finite-dimensional space of continuous functions stable under every substitution $x \mapsto
r + \gamma x$ for fixed $\gamma \ne 0$ with $|\gamma| \ne 1$ is the space of polynomials of degree
less than its dimension.** Let $V$ be a finite-dimensional real vector space of continuous functions
from $\mathbb{R}$ to $\mathbb{R}$, of dimension $d$, and let $\gamma$ be a real number with $\gamma
\ne 0$ and $|\gamma| \ne 1$. Suppose that for every $f \in V$ and every real $r$, the function $x
\mapsto f(r + \gamma x)$ belongs to $V$. Then $V$ is the space of polynomial functions of degree
less than $d$: a function $f : \mathbb{R} \to \mathbb{R}$ belongs to $V$ if and only if $f(x) =
p(x)$ for all $x$, for some real polynomial $p$ of degree less than $d$ (the zero polynomial when $d
= 0$).

Source: derived here. -/
theorem mem_iff_polynomial_of_affine_stable {V : Submodule ℝ (ℝ → ℝ)} [FiniteDimensional ℝ V]
    (hcont : ∀ f ∈ V, Continuous f) {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : |γ| ≠ 1)
    (hV : ∀ f ∈ V, ∀ r : ℝ, (fun x ↦ f (r + γ * x)) ∈ V) (f : ℝ → ℝ) :
    f ∈ V ↔ ∃ p : ℝ[X], p.degree < Module.finrank ℝ V ∧ f = fun x ↦ p.eval x := by
  set d := Module.finrank ℝ V
  -- The scaling `f ↦ f (γ ·)` is injective on `V`, hence bijective.
  let σ : V →ₗ[ℝ] V :=
    { toFun := fun f ↦ ⟨fun x ↦ (f : ℝ → ℝ) (γ * x), by simpa using hV f f.2 0⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hσinj : Function.Injective σ := by
    intro f g hfg
    apply Subtype.ext
    funext y
    have h1 := congrFun (congrArg Subtype.val hfg) (y / γ)
    have h2 : γ * (y / γ) = y := by field_simp
    simpa [σ, h2] using h1
  have hσsurj : Function.Surjective σ := LinearMap.injective_iff_surjective.1 hσinj
  -- So `V` is stable under translations.
  have htrans : ∀ f ∈ V, ∀ s : ℝ, (fun x ↦ f (x + s)) ∈ V := by
    intro f hf s
    obtain ⟨g, hg⟩ := hσsurj ⟨f, hf⟩
    have key : (fun x ↦ f (x + s)) = fun x ↦ (g : ℝ → ℝ) (γ * s + γ * x) := by
      funext x
      have h1 := congrFun (congrArg Subtype.val hg) (x + s)
      simp only [σ, LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [← h1]
      ring_nf
    rw [key]
    exact hV g g.2 (γ * s)
  let T : ℝ → V →ₗ[ℝ] V := fun s ↦
    { toFun := fun f ↦ ⟨fun x ↦ (f : ℝ → ℝ) (x + s), htrans f f.2 s⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hT0 : T 0 = 1 := by
    refine LinearMap.ext fun f ↦ Subtype.ext ?_
    funext x
    simp [T]
  -- `τ_s` and `τ_{γ s}` are conjugate, so they have the same characteristic polynomial.
  have hconj : ∀ s, (T s).charpoly = (T (γ * s)).charpoly := by
    intro s
    let e : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective σ ⟨hσinj, hσsurj⟩
    have hcomm : ∀ f, T s (σ f) = σ (T (γ * s) f) := by
      intro f
      refine Subtype.ext ?_
      funext x
      simp only [T, σ, LinearMap.coe_mk, AddHom.coe_mk]
      ring_nf
    have he : e.conj (T (γ * s)) = T s := by
      refine LinearMap.ext fun f ↦ ?_
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe]
      change σ (T (γ * s) (e.symm f)) = T s f
      rw [← hcomm]
      congr 1
      exact e.apply_symm_apply f
    rw [← he, LinearEquiv.charpoly_conj]
  -- The values of the characteristic polynomial depend continuously on `s`.
  let b := Module.finBasis ℝ V
  have hcontT : ∀ t : ℝ, Continuous fun s ↦ ((T s).charpoly).eval t := by
    intro t
    simp_rw [← LinearMap.charpoly_toMatrix (T _) b, Matrix.eval_charpoly]
    refine Continuous.matrix_det (continuous_const.sub (continuous_matrix fun i j ↦ ?_))
    simp only [LinearMap.toMatrix_apply]
    have h1 : Continuous fun s : ℝ ↦ T s (b j) :=
      Continuous.subtype_mk (continuous_pi fun x ↦
        (hcont _ (b j).2).comp (continuous_const.add continuous_id)) _
    exact (b.coord i).continuous_of_finiteDimensional.comp h1
  obtain ⟨β, hβ1, hβ⟩ : ∃ β : ℝ, |β| < 1 ∧ ∀ s, (T s).charpoly = (T (β * s)).charpoly := by
    rcases lt_or_gt_of_ne hγ1 with h | h
    · exact ⟨γ, h, hconj⟩
    · refine ⟨γ⁻¹, by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h, fun s ↦ ?_⟩
      rw [hconj (γ⁻¹ * s), ← mul_assoc, mul_inv_cancel₀ hγ0, one_mul]
  -- Hence the characteristic polynomial of `τ_s` is that of `τ_0 = 1`.
  have hconst : ∀ s, (T s).charpoly = (T 0).charpoly := by
    intro s
    refine Polynomial.funext fun t ↦ ?_
    have hseq : ∀ n : ℕ, ((T s).charpoly).eval t = ((T (β ^ n * s)).charpoly).eval t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [ih, hβ (β ^ n * s), ← mul_assoc, ← pow_succ']
    have hlim : Tendsto (fun n : ℕ ↦ β ^ n * s) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hβ1).mul_const s
    exact tendsto_nhds_unique (tendsto_const_nhds.congr hseq) (((hcontT t).tendsto 0).comp hlim)
  have hnil : ∀ s, (T s - 1) ^ d = 0 := by
    intro s
    have h := LinearMap.aeval_self_charpoly (T s)
    rw [hconst s, hT0, LinearMap.charpoly_one] at h
    simpa only [map_pow, map_sub, aeval_X, map_one] using h
  have hdiff : ∀ (s : ℝ) (k : ℕ) (f : V), (((T s - 1) ^ k) f : ℝ → ℝ) = (fwdDiff s)^[k] f := by
    intro s k
    induction k with
    | zero => intro f; rfl
    | succ k ih =>
      intro f
      rw [pow_succ, mul_apply_eq_comp, ih, Function.iterate_succ_apply]
      rfl
  -- Every element of `V` is a polynomial of degree less than `d`.
  have hpoly : ∀ f ∈ V, ∃ p : ℝ[X], p.degree < d ∧ f = fun x ↦ p.eval x := by
    intro f hf
    refine exists_polynomial_of_fwdDiff_iter (hcont f hf) fun s ↦ ?_
    have h1 := hdiff s d ⟨f, hf⟩
    rw [hnil s] at h1
    simpa using h1.symm
  -- The polynomial functions of degree less than `d` form a space of dimension `d`.
  let E : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) := LinearMap.pi fun x ↦ Polynomial.leval x
  have hEinj : Function.Injective E := fun p q hpq ↦
    Polynomial.funext fun x ↦ congrFun hpq x
  let W := (Polynomial.degreeLT ℝ d).map E
  have hW : ∀ f, f ∈ W ↔ ∃ p : ℝ[X], p.degree < d ∧ f = fun x ↦ p.eval x := by
    intro f
    simp only [W, Submodule.mem_map, Polynomial.mem_degreeLT]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  have : FiniteDimensional ℝ (Polynomial.degreeLT ℝ d) :=
    LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv ℝ d).symm
  have : FiniteDimensional ℝ W :=
    LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective E hEinj _)
  have hfinW : Module.finrank ℝ W = d := by
    rw [← (Submodule.equivMapOfInjective E hEinj _).finrank_eq,
      (Polynomial.degreeLTEquiv ℝ d).finrank_eq, Module.finrank_fin_fun]
  have hVW : V = W :=
    Submodule.eq_of_le_of_finrank_eq (fun f hf ↦ (hW f).2 (hpoly f hf)) hfinW.symm
  rw [hVW]
  exact hW f

end Real
