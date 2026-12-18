/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Gaussian multipliers between two rectangular lattices

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 16, §§16.1–16.2.
-/

namespace GaussianInt

/-- **Multipliers between rectangular Gaussian lattices.**
For a nonnegative integer $f$, write $L_f=\mathbb Z+if\mathbb Z\subset\mathbb C$. Write
$f=du$, $g=dv$ with $d>0$ and $u,v$ coprime natural numbers. Then $\lambda L_f\subseteq
L_g$ exactly when $\lambda=vk+igb$ for some integers $k,b$. Thus the real step is
$g/\gcd(f,g)$ and the imaginary step is $g$. Here $i$ is the imaginary unit.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 16](https://math.mit.edu/classes/18.783/2025/LectureNotes16.pdf), Fall 2025, Corollary 16.2 and Theorem 16.4, pp. 2–4. This calculation for two Gaussian lattices is derived here. -/
public theorem gaussian_cm_hom_lattice {d u v : ℕ} (hd : 0 < d) (huv : u.Coprime v) (z : ℂ) :
    let L := fun (f : ℕ) (w : ℂ) => ∃ a b : ℤ, w = ⟨a, (f : ℝ) * b⟩
    (∀ w, L (d*u) w → L (d*v) (z*w)) ↔
      ∃ k b : ℤ, z = ⟨(v : ℝ) * k, (d*v : ℕ) * (b : ℝ)⟩ := by
  intro L
  constructor
  · intro h
    obtain ⟨a,b,hz⟩ := h 1 ⟨1,0,by apply Complex.ext <;> simp⟩
    rw [mul_one] at hz
    obtain ⟨x,y,e⟩ := h (⟨0,(d*u : ℕ)⟩ : ℂ) ⟨0,1,by apply Complex.ext <;> simp⟩
    rw [hz] at e; have hmul := congrArg Complex.im e
    have heq : (a : ℝ)*((d : ℝ)*u) = (d : ℝ)*v*y := by simpa [Complex.mul_im] using hmul
    have eq : a*((d:ℤ)*u) = (d:ℤ)*v*y := by exact_mod_cast heq
    have hh : (v : ℤ) ∣ a*(u:ℤ) := ⟨y,by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℤ) ≠ 0); linear_combination eq⟩
    have cop : IsCoprime (v : ℤ) (u : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using huv.symm)
    obtain ⟨k,hk⟩ := cop.dvd_of_dvd_mul_right hh
    refine ⟨k,b,?_⟩; rw [hz,hk]; push_cast; rfl
  · rintro ⟨k,b,rfl⟩ w ⟨a,c,rfl⟩
    refine ⟨v*k*a-(d*v:ℕ)*b*(d*u:ℕ)*c, b*a+(u:ℤ)*k*c,?_⟩
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

/-- **Index of a Gaussian multiplier image in lattice coordinates.**
Write $f=du$, $g=dv$ for positive integer conductors with $d,u,v>0$. In the bases
$(1,if)$ and $(1,ig)$, multiplication by $\lambda=vk+igb$ with $k,b\in\mathbb Z$ has
matrix $M$ with rows $(vk,-fgb)$ and $(b,uk)$. For $\lambda\ne0$ the index $I$ of the image
in target coordinates, namely $|\mathbb Z^2/M\mathbb Z^2|$, satisfies
$gI=f((vk)^2+(gb)^2)$. Thus $I=f|\lambda|^2/g$.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 16](https://math.mit.edu/classes/18.783/2025/LectureNotes16.pdf), Fall 2025, §§16.1–16.2, pp. 1–4, for lattice multipliers. The coordinate matrix and index formula are derived here. -/
public theorem gaussian_cm_hom_index {d u v : ℤ} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (k b : ℤ) (hn : k ≠ 0 ∨ b ≠ 0) :
    let f := d*u
    let g := d*v
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![v*k, -(f*g*b); b, u*k]
    let coord := fun (m : ℤ) (x : Fin 2 → ℤ) => (⟨x 0, (m : ℝ) * x 1⟩ : ℂ)
    (∀ x, (⟨v*k, (g*b : ℤ)⟩ : ℂ) * coord f x = coord g (M.mulVec x)) ∧
      g * (Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range M.mulVecLin) : ℤ) = f*((v*k)^2+(g*b)^2) := by
  intro f g M coord
  have hdet : M.det = u*v*k^2 + f*g*b^2 := by rw [Matrix.det_fin_two]; dsimp [M]; ring
  constructor
  · intro x; apply Complex.ext <;>
      simp [coord,M,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,f,g] <;>
      ring
  · have hpos : 0 < M.det := by
      rw [hdet]; have hf : 0 < f := mul_pos hd hu; have hg : 0 < g := mul_pos hd hv
      rcases hn with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero h))
          (mul_nonneg (mul_pos hf hg).le (sq_nonneg _))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos hu hv).le (sq_nonneg _))
          (mul_pos (mul_pos hf hg) (sq_pos_of_ne_zero h))
    let e := LinearEquiv.ofInjective M.mulVecLin (M.mulVec_injective_of_det_ne_zero hpos.ne')
    have hc := Submodule.natAbs_det_equiv (LinearMap.range M.mulVecLin) e
    change (LinearMap.det M.mulVecLin).natAbs = _ at hc
    rw [← hc,show LinearMap.det M.mulVecLin = M.det from LinearMap.det_toLin' M,
      Int.natCast_natAbs,abs_of_pos hpos,hdet]
    dsimp [f,g]; ring

end GaussianInt
