/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.ComplexMultiplication
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# Detecting a bounded multiplier on torsion of a complex torus

The real determinant of multiplication by $a$ on the plane is its squared norm. In a
period basis the integral multiplier has the same determinant; for a nonzero multiplier
this is the actual index of its image lattice. Testing the classes of $z/n$ for periods
$z$ shows that the difference of two multipliers agreeing on torsion is divisible by $n$
inside the multiplier ring itself.
-/

namespace MathlibExt.NumberTheory
open Complex Module
noncomputable section

/-- Restriction of multiplication by a period-preserving complex scalar to the integral lattice. -/
@[expose] public def periodMultiplierAction (L : PeriodPair) (a : L.endomorphismRing) :
    L.lattice →ₗ[ℤ] L.lattice where
  toFun x := ⟨a.val*x.val,a.property x.val x.property⟩
  map_add' x y := Subtype.ext (mul_add ..)
  map_smul' c x := Subtype.ext (by
    change a.val*(c • x.val)=c • (a.val*x.val); simp [zsmul_eq_mul]; ring)
private lemma determinant (L : PeriodPair) (a : L.endomorphismRing) :
    ((periodMultiplierAction L a).det : ℝ) = ‖a.val‖^2 := by
  let b := L.latticeBasis; let B := b.ofZLatticeBasis ℝ L.lattice
  let f := Algebra.lmul ℝ ℂ a.val
  have mat : (LinearMap.toMatrix b b (periodMultiplierAction L a)).map (fun x : ℤ ↦ (x : ℝ)) =
      LinearMap.toMatrix B B f := by
    ext i j; rw [Matrix.map_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
    change (b.repr (periodMultiplierAction L a (b j)) i : ℝ) = B.repr (a.val * B j) i
    rw [show B j=(b j : ℂ) from b.ofZLatticeBasis_apply ℝ L.lattice j]
    exact (b.ofZLatticeBasis_repr_apply ℝ L.lattice (periodMultiplierAction L a (b j)) i).symm
  rw [← LinearMap.det_toMatrix b,Int.cast_det,mat,LinearMap.det_toMatrix]
  exact (Algebra.norm_complex_apply a.val).trans (normSq_eq_norm_sq _)
private lemma index (L : PeriodPair) (a : L.endomorphismRing) (ha : a ≠ 0) :
    (Nat.card (L.lattice ⧸ LinearMap.range (periodMultiplierAction L a)) : ℝ) = ‖a.val‖^2 := by
  have inject : Function.Injective (periodMultiplierAction L a) := fun x y h ↦ Subtype.ext
    (mul_left_cancel₀ (show a.val ≠ 0 from fun z ↦ ha (Subtype.ext z)) (congrArg Subtype.val h))
  let e := LinearEquiv.ofInjective (periodMultiplierAction L a) inject
  have h := Submodule.natAbs_det_equiv (LinearMap.range (periodMultiplierAction L a)) e
  change (periodMultiplierAction L a).det.natAbs = _ at h
  rw [← h,Nat.cast_natAbs,Int.cast_abs,determinant,abs_of_nonneg (sq_nonneg _)]

/-- **Bounded complex elliptic endomorphisms agreeing on full n-torsion are equal.**
Let $a,b$ be endomorphisms of a complex torus $\mathbb C/\Lambda$, given by multiplication by
complex numbers preserving $\Lambda$, with degrees at most $m$, and let $n\ge2\sqrt m+1$. If $a$ and
$b$ agree on the $n$-torsion, then $a=b$. The degrees are image-lattice indices (zero for the zero
map). The bound is on both original endomorphisms, not on their difference or on the degree of an
interpolating polynomial.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 7,
Lemma 7.16, pp. 6–7, <https://math.mit.edu/classes/18.783/2017/LectureNotes7.pdf>.
This is the complex period-quotient specialization. The degree coprimality assumptions of
the printed lemma are unnecessary for the lattice argument given here. -/
public theorem bounded_complex_endomorphisms_agree_on_torsion (L : PeriodPair)
    (a b : L.endomorphismRing) (m n : ℕ) :
    let deg (u : L.endomorphismRing) := if u = 0 then 0 else
      Nat.card (L.lattice ⧸ LinearMap.range (periodMultiplierAction L u))
    deg a ≤ m → deg b ≤ m → 2*Real.sqrt m + 1 ≤ n →
      (∀ z : ℂ, n • (QuotientAddGroup.mk z : ℂ ⧸ L.lattice.toAddSubgroup) = 0 →
        (QuotientAddGroup.mk (a.val*z) : ℂ ⧸ L.lattice.toAddSubgroup) =
          QuotientAddGroup.mk (b.val*z)) → a = b := by
  intro deg ha hb hn same
  have np : (0:ℝ)<n := by linarith [Real.sqrt_nonneg (m:ℝ)]
  have nz : (n:ℂ)≠0 := by exact_mod_cast (show n≠0 from fun h ↦ by simp [h] at np)
  have norm_le (u : L.endomorphismRing) (h : deg u ≤ m) : ‖u.val‖ ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le; by_cases z : u=0
    · simp [z]
    · rw [← index L u z]; exact_mod_cast (show Nat.card _ ≤ m from by simpa [deg,z] using h)
  let v := (a.val-b.val)/(n:ℂ)
  have hv : v ∈ L.endomorphismRing := by
    intro z hz
    have tors : n • (QuotientAddGroup.mk (z/n) : ℂ ⧸ L.lattice.toAddSubgroup) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,nsmul_eq_mul]
      rwa [show (n:ℂ) * (z/n) = z by field_simp]
    have eq := QuotientAddGroup.eq_iff_sub_mem.mp (same (z/n) tors)
    change a.val*(z/n)-b.val*(z/n) ∈ L.lattice at eq
    convert eq using 1; dsimp [v]; ring
  by_contra ne
  have vn : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr (fun h ↦ ne (Subtype.ext h))) nz
  have pos := index L ⟨v,hv⟩ (by intro h; exact vn (congrArg Subtype.val h))
  have vp : 0 < Nat.card (L.lattice ⧸ LinearMap.range (periodMultiplierAction L ⟨v,hv⟩)) := by
    exact_mod_cast (pos.symm ▸ sq_pos_of_pos (norm_pos_iff.mpr vn))
  have lo : 1 ≤ ‖v‖ := by
    have : (1:ℝ) ≤ Nat.card (L.lattice ⧸ LinearMap.range (periodMultiplierAction L ⟨v,hv⟩)) := by
      exact_mod_cast vp
    rw [pos] at this; nlinarith [norm_nonneg v]
  rw [norm_div,Complex.norm_natCast,le_div_iff₀ np] at lo
  linarith [norm_sub_le a.val b.val,norm_le a ha,norm_le b hb]

end
end MathlibExt.NumberTheory
