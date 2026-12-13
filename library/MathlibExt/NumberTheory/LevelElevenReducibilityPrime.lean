/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.GaloisRepresentation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ElevenResidual
open WeierstrassCurve WeierstrassCurve.Affine
/-- The integral equation y²+y=x³−x², considered over the rationals. -/
@[expose] public def A : WeierstrassCurve ℚ := ⟨0, -1, 1, 0, 0⟩
private abbrev Qbar := AlgebraicClosure ℚ
private abbrev RatPts := (A⁄ℚ).Point
private lemma on (x y : ℚ) (h : y ^ 2 + y = x ^ 3 - x ^ 2) : (A⁄ℚ).Nonsingular x y := by
  let el : (A⁄ℚ).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (by decide +kernel))
  rw [← Affine.equation_iff_nonsingular, equation_iff]; simpa [A,sub_eq_add_neg] using h
private noncomputable def pt (x y : ℚ)
    (h : y ^ 2 + y = x ^ 3 - x ^ 2) : RatPts := .some x y (on x y h)
/-- The point with rational coordinates (0,0). -/
public noncomputable def P : (A⁄ℚ).Point := pt 0 0 (by norm_num)
private lemma multiples : 2 • P=pt 1 (-1) (by norm_num) ∧ 3 • P=pt 1 0 (by norm_num) ∧
    4 • P=pt 0 (-1) (by norm_num) ∧ 5 • P=0 := by decide +kernel
/-- A nonzero vector whose span in the geometric torsion is Galois invariant. -/
public def HasLine (l : ℕ) : Prop := ∃ v : torsionPts A l, v ≠ 0 ∧
  ∀ σ, ∃ c : ZMod l, galLinearMap A l σ v = c • v
private lemma rationalLine : HasLine 5 := by
  classical
  let f := Point.baseChange (W':=A) ℚ Qbar
  let v : torsionPts A 5 := ⟨f P,(mem_torsionPts_iff A 5).mpr (by rw [←map_nsmul,
    multiples.2.2.2,map_zero])⟩
  refine ⟨v, ?_, fun σ => ⟨1,?_⟩⟩
  · intro e; have z : f P=f 0 := (congrArg Subtype.val e).trans (map_zero f).symm
    have h := Point.map_injective (W':=A) (Algebra.ofId ℚ Qbar) z
    exact (by decide +kernel : P≠0) h
  · rw [one_smul]; apply Subtype.ext
    exact Point.map_baseChange (W':=A) (galAlgEquiv σ).toAlgHom P
/-- Prime degrees permitted by Mazur’s rational isogeny theorem. -/
@[expose] public def candidates : List ℕ := [2,3,5,7,11,13,17,19,37,43,67,163]
/-- Point-count expression, p + 1 minus the total count of affine solutions and the point at
infinity; equal to the Frobenius trace at primes p ≠ 11. -/
public def trace (p : ℕ) [NeZero p] : ℤ := (p:ℤ)+1 -
  (1+Fintype.card {u : ZMod p × ZMod p // u.2^2+u.2=u.1^3-u.1^2}:ℕ)
/-- The Cayley–Hamilton consequence of the good-prime trace and determinant theorem. -/
public def Frobenius (l : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ l → p ≠ 11 →
  ∃ σ, ∀ v : torsionPts A l, let M := galLinearMap A l σ
    M (M v) - ((trace p : ℤ):ZMod l) • M v + (p:ZMod l) • v = 0
private lemma obstruction (l p : ℕ) [Fact l.Prime] [Fact p.Prime] (hp : p ≠ l) (good : p ≠ 11)
    (F : Frobenius l) (L : HasLine l) : ∃ c : ZMod l,c^2-(trace p:ZMod l)*c+p=0 := by
  obtain ⟨v,nv,h⟩ := L; obtain ⟨σ,eq⟩ := F p hp good; obtain ⟨c,hc⟩ := h σ
  have e := eq v; dsimp only at e; rw [hc,map_smul,hc] at e
  have w : (c^2-(trace p:ZMod l)*c+p) • v=0 := by
    simpa only [pow_two,add_smul,sub_smul,mul_smul] using e
  exact ⟨_,(smul_eq_zero.mp w).resolve_right nv⟩
local instance prime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma excluded2 : ¬∃ c : ZMod 2, c^2-(trace 3:ZMod 2)*c+3=0 := by decide +kernel
private lemma excluded3 : ¬∃ c : ZMod 3, c^2-(trace 2:ZMod 3)*c+2=0 := by decide +kernel
private lemma excluded7 : ¬∃ c : ZMod 7, c^2-(trace 2:ZMod 7)*c+2=0 := by decide +kernel
private lemma excluded11 : ¬∃ c : ZMod 11, c^2-(trace 2:ZMod 11)*c+2=0 := by decide +kernel
private lemma excluded13 : ¬∃ c : ZMod 13, c^2-(trace 3:ZMod 13)*c+3=0 := by decide +kernel
private lemma excluded17 : ¬∃ c : ZMod 17, c^2-(trace 3:ZMod 17)*c+3=0 := by decide +kernel
private lemma excluded19 : ¬∃ c : ZMod 19, c^2-(trace 2:ZMod 19)*c+2=0 := by decide +kernel
private lemma excluded37 : ¬∃ c : ZMod 37, c^2-(trace 5:ZMod 37)*c+5=0 := by decide +kernel
private lemma excluded43 : ¬∃ c : ZMod 43, c^2-(trace 2:ZMod 43)*c+2=0 := by decide +kernel
private lemma excluded67 : ¬∃ c : ZMod 67, c^2-(trace 2:ZMod 67)*c+2=0 := by decide +kernel
private lemma excluded163 : ¬∃ c : ZMod 163, c^2-(trace 2:ZMod 163)*c+2=0 := by decide +kernel
private lemma unique (l : ℕ) [Fact l.Prime] (mazur : HasLine l → l ∈ candidates)
    (frob : Frobenius l) : HasLine l ↔ l=5 := by
  constructor
  · intro h; have c := mazur h
    simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at c
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exfalso; have o := obstruction 2 3 (by decide) (by decide) frob h
      exact excluded2 o
    · exfalso; have o := obstruction 3 2 (by decide) (by decide) frob h
      exact excluded3 o
    · rfl
    · exfalso; have o := obstruction 7 2 (by decide) (by decide) frob h
      exact excluded7 o
    · exfalso; have o := obstruction 11 2 (by decide) (by decide) frob h
      exact excluded11 o
    · exfalso; have o := obstruction 13 3 (by decide) (by decide) frob h
      exact excluded13 o
    · exfalso; have o := obstruction 17 3 (by decide) (by decide) frob h
      exact excluded17 o
    · exfalso; have o := obstruction 19 2 (by decide) (by decide) frob h
      exact excluded19 o
    · exfalso; have o := obstruction 37 5 (by decide) (by decide) frob h
      exact excluded37 o
    · exfalso; have o := obstruction 43 2 (by decide) (by decide) frob h
      exact excluded43 o
    · exfalso; have o := obstruction 67 2 (by decide) (by decide) frob h
      exact excluded67 o
    · exfalso; have o := obstruction 163 2 (by decide) (by decide) frob h
      exact excluded163 o
  · rintro rfl; exact rationalLine
end ElevenResidual
open ElevenResidual

/-- **The unique reducibility prime of the level-eleven newform.**
The conductor-eleven curve A: y²+y=x³−x² has a Galois-stable line over 𝔽ℓ in A[ℓ]
exactly for ℓ=5. At five, (0,0) generates a rational line: its next three multiples are
(1,−1), (1,0), (0,−1). At 2,3,5 the good-prime traces are −2,−1,1, obtained by counting
points. At every other candidate prime one of the three polynomials T²+2T+2, T²+T+3,
T²−T+5 from these Frobenius elements has no root in 𝔽ℓ; the Frobenius at p=ℓ is not used.

The inputs are Mazur’s restriction of rational prime isogeny degrees to
2,3,5,7,11,13,17,19,37,43,67,163 and the good-prime trace and determinant theorem.
Modularity identifies A with h(q)=q∏(1−qᵐ)²(1−q¹¹ᵐ)², m≥1; passing to semisimplification
does not change reducibility. This identification is input for the interpretation for h,
not a modularity proof.

Source: Kenneth Ribet, *Galois representations and modular forms*,
[§§3–4, pp. 5–8](https://arxiv.org/pdf/math/9503219#page=5) and
[§6, p. 13](https://arxiv.org/pdf/math/9503219#page=13). The elimination of the remaining
candidate primes for this curve is computed here. -/
public theorem the_unique_reducibility_prime_of_the_level_eleven_newform (l : ℕ) [Fact l.Prime]
    (mazur : HasLine l → l ∈ candidates) (frob : Frobenius l) :
    (HasLine l ↔ l=5) ∧ trace 2= -2 ∧ trace 3= -1 ∧ trace 5=1 ∧ addOrderOf P=5 := by
  refine ⟨unique l mazur frob,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  apply (addOrderOf_eq_iff (by decide : 0<5)).mpr; refine ⟨multiples.2.2.2,?_⟩
  intro n h k; interval_cases n <;> decide +kernel
end MetaMathlibExt
