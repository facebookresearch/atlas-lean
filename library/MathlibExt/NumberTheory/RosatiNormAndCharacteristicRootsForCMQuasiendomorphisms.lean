/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.BaseChange
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Rosati on the rational multipliers of a complex quadratic order

Use $O=\mathbb Z[\tau]$, where the nonreal period satisfies $\tau^2=a+b\tau$.
The integral degree is the index of the image of multiplication on this rank-two
lattice. On the rationalized endomorphism algebra its extension is the positive norm:
clearing a denominator $d$ multiplies the norm by $d^2$. The scalar of the Rosati
involution is complex conjugation, since multiplication by an integral nonzero scalar
and its conjugate composes to multiplication by its index.
-/

namespace MathlibExt.NumberTheory
open QuadraticAlgebra Complex
noncomputable section

/-- The index of the image of multiplication by `u` in the rank-two lattice
`QuadraticAlgebra ℤ a b`, and `0` for `u = 0`. -/
public def cmPeriodIndex {a b : ℤ} (u : QuadraticAlgebra ℤ a b) : ℕ :=
  if u = 0 then 0 else
    Nat.card (_ ⧸ LinearMap.range (DistribSMul.toLinearMap ℤ (QuadraticAlgebra ℤ a b) u))

/-- **The rational Rosati norm is the integral period index divided by the denominator squared.**
Let $O=\mathbb Z[\omega]$ with $\omega^2=a+b\omega$, embedded in $\mathbb C$ by a nonreal
$\tau$ with $\tau^2=a+b\tau$ (the scalar of $x+y\omega$ is $x+y\tau$). For every $\xi$ in
$\mathbb Q\otimes O$, with image `z` in the rational quadratic algebra and norm $N$: the scalar
of `star z` is the complex conjugate of the scalar of `z`; $0\le N(z)$; $N(z)=0$ iff $\xi=0$;
$N(\mathrm{star}\,z)=N(z)$; $N(zw)=N(z)N(w)$ for all `w`; for nonzero integral `u`, the scalar
of `star u` is `cmPeriodIndex u` divided by the scalar of `u`; both `z` and its Rosati conjugate
`star z` are roots of `X^2 - (trace z) X + norm z`; some positive integer multiple $dz$ is
integral; and whenever $dz$ equals an integral `u` with $d>0$, $N(z)=$ `cmPeriodIndex u`$/d^2$.
The integral degree is a quotient cardinality, not a definition in terms of the norm.

Source: [A. V. Sutherland, *Elliptic Curves, Lecture 13*
(Lemmas 13.8 and 13.11, pp. 4–5)][sutherland2017ec13]; the integer-multiple and denominator
clauses: [A. V. Sutherland, *Elliptic Curves, Lecture 13* (p. 3, the paragraph after
Lemma 13.6, and the proof of Lemma 13.8)][sutherland2017ec13]. This specializes the rational
endomorphism algebra to the complex torus of an imaginary quadratic order. In this model the
degree is the lattice index `cmPeriodIndex`, and its equality with the norm is proved here. -/
public theorem rosati_norm_and_characteristic_roots_for_cm_quasiendomorphisms
    (a b : ℤ) (τ : ℂ) (hn : τ.im ≠ 0) (hτ : τ * τ = (a : ℂ) + b * τ) :
    let O := QuadraticAlgebra ℤ a b
    let Q := QuadraticAlgebra ℚ (a:ℚ) (b:ℚ)
    let scalar (z : Q) : ℂ := z.re + z.im*τ
    let inc := QuadraticAlgebra.mapRingHom (Int.castRingHom ℚ) a b
    ∀ ξ : TensorProduct ℤ ℚ O,
      let z : Q := QuadraticAlgebra.baseChangeEquiv ℚ a b ξ
      scalar (star z) = (starRingEnd ℂ) (scalar z) ∧ 0 ≤ z.norm ∧ (z.norm = 0 ↔ ξ = 0) ∧
      (star z).norm = z.norm ∧ (∀ w : Q, (z*w).norm = z.norm*w.norm) ∧
      (∀ u : O, u ≠ 0 → scalar (star (inc u)) = (cmPeriodIndex u : ℂ)/scalar (inc u)) ∧
      (∀ r ∈ ({z,star z} : Set Q), r^2 - z.trace • r + algebraMap ℚ Q z.norm = 0) ∧
      (∃ (d : ℕ) (u : O), 0 < d ∧ inc u = (d:ℚ) • z) ∧
      (∀ (d : ℕ) (u : O), 0 < d → inc u = (d:ℚ) • z →
        z.norm = (cmPeriodIndex u : ℚ)/d^2) := by
  intro O Q sc inc ξ z
  dsimp only [O,Q] at *
  have rτ : τ.re+τ.re = (b:ℝ) := by
    have im := congrArg Complex.im hτ
    simp [Complex.mul_im] at im; apply mul_right_cancel₀ hn; linarith
  have ct : (starRingEnd ℂ) τ = (b:ℂ)-τ := by
    apply Complex.ext <;> simp; linarith
  have sconj (v : Q) : sc (star v) = (starRingEnd ℂ) (sc v) := by
    change (↑(v.re+(b:ℚ)*v.im) : ℂ) + (↑(-v.im) : ℂ)*τ = _
    simp [sc,ct]; ring
  have scnz (v : Q) : sc v = 0 ↔ v=0 := by
    constructor
    · intro h; have im := congrArg Complex.im h
      simp [sc,Complex.mul_im] at im
      have vi : v.im = 0 := by exact im.resolve_right hn
      have vr : v.re=0 := by simpa [sc,vi] using h
      exact QuadraticAlgebra.ext vr vi
    · rintro rfl; simp [sc]
  let φ : Q →ₐ[ℚ] ℂ := QuadraticAlgebra.lift ⟨τ,by simpa [Algebra.smul_def] using hτ⟩
  have φeq (v : Q) : φ v = sc v := by change v.re • (1:ℂ) + v.im • τ = _; simp [sc,Algebra.smul_def]
  have normEq (v : Q) : (v.norm:ℝ) = Complex.normSq (sc v) := by
    have E := congrArg φ (QuadraticAlgebra.algebraMap_norm_eq_mul_star v)
    rw [AlgHom.commutes,map_mul,φeq,φeq,sconj,Complex.mul_conj] at E
    simpa using congrArg Complex.re E
  have pos (v : Q) : 0 ≤ v.norm := by exact_mod_cast (normEq v ▸ Complex.normSq_nonneg (sc v))
  have nez (v : Q) : v.norm = 0 ↔ v=0 := by
    rw [← scnz,← Complex.normSq_eq_zero,← normEq]; exact_mod_cast Iff.rfl
  have ni (u : O) : (inc u).norm = (u.norm:ℚ) := QuadraticAlgebra.norm_mapRingHom ..
  have ii : Function.Injective inc := QuadraticAlgebra.mapRingHom_injective _ _ _ Int.cast_injective
  have idx (u : O) : (cmPeriodIndex u : ℤ) = u.norm := by
    by_cases uz : u=0
    · subst u; simp [cmPeriodIndex]
    let f := DistribSMul.toLinearMap ℤ O u
    have inj : Function.Injective f := by
      intro x y h; have eq := congrArg (fun w : O ↦ φ (inc w)) h
      change φ (inc (u*x)) = φ (inc (u*y)) at eq; simp only [map_mul] at eq
      have nz : φ (inc u) ≠ 0 := fun h ↦ uz (ii (by
        rw [map_zero]; exact (scnz _).mp ((φeq _).symm.trans h)))
      have heq := mul_left_cancel₀ nz eq
      apply ii; apply sub_eq_zero.mp; apply (scnz _).mp
      rw [← φeq,map_sub,heq,sub_self]
    have card := Submodule.natAbs_det_equiv f.range (LinearEquiv.ofInjective f inj)
    change f.det.natAbs = _ at card
    have nonneg : 0 ≤ u.norm := by exact_mod_cast (ni u ▸ pos (inc u))
    calc
      _ = (Nat.card (O ⧸ f.range) : ℤ) := by simp [cmPeriodIndex,uz,f,O]
      _ = _ := by rw [← card]; simp [f,O,abs_of_nonneg nonneg]
  refine ⟨sconj z,pos z,(nez z).trans ?_,QuadraticAlgebra.norm_star z,
    fun w ↦ map_mul _ _ _,?_,?_,?_,?_⟩
  · exact (QuadraticAlgebra.baseChangeEquiv ℚ a b).map_eq_zero_iff
  · intro u hu
    have nu : sc (inc u) ≠ 0 := fun h ↦ hu (ii ((scnz _).mp h |>.trans inc.map_zero.symm))
    apply (eq_div_iff nu).mpr
    rw [sconj,mul_comm,Complex.mul_conj,← normEq,ni,← idx]; norm_cast
  · intro r hr; rcases Set.mem_insert_iff.mp hr with rfl|h
    · exact sq_sub_trace_smul_add_norm_eq_zero _
    · obtain rfl := Set.mem_singleton_iff.mp h
      simpa! only [trace_star,QuadraticAlgebra.norm_star] using
        sq_sub_trace_smul_add_norm_eq_zero (star z)
  · let d := z.re.den*z.im.den
    refine ⟨d,⟨z.re.num*z.im.den,z.im.num*z.re.den⟩,Nat.mul_pos z.re.den_pos z.im.den_pos,?_⟩
    apply QuadraticAlgebra.ext
    · change ((z.re.num * (z.im.den:ℤ) : ℤ):ℚ) = (d:ℚ)*z.re
      dsimp [d]; push_cast; have := z.re.mul_den_eq_num; linear_combination -(z.im.den:ℚ)*this
    · change ((z.im.num * (z.re.den:ℤ) : ℤ):ℚ) = (d:ℚ)*z.im
      dsimp [d]; push_cast; have := z.im.mul_den_eq_num; linear_combination -(z.re.den:ℚ)*this
  · intro d u hd eq
    have h := congrArg QuadraticAlgebra.norm eq
    rw [ni,QuadraticAlgebra.norm_smul,smul_eq_mul] at h
    rw [eq_div_iff (pow_ne_zero 2 (by exact_mod_cast hd.ne'))]
    rw [← idx] at h; exact_mod_cast (mul_comm z.norm ((d:ℚ)^2)).trans h.symm

end
end MathlibExt.NumberTheory
