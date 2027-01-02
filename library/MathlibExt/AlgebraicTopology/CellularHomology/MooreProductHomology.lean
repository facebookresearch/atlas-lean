/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.MooreProduct
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Integral homology of the Moore product cellular complex

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.B, Example 3B.4, printed p. 272.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ChainComplex.MooreProduct

variable (m n : ℕ)
local notation "M" => (m : ℤ)
local notation "N" => (n : ℤ)
local notation "q" => m.gcd n
local notation "u" => ((m / q : ℕ) : ℤ)
local notation "v" => ((n / q : ℕ) : ℤ)
local notation "a" => m.gcdA n
local notation "b" => m.gcdB n
local notation "C" k:arg => cycleModule M N k

private abbrev evalAt (k : ℕ) (j : Fin (width k)) : C k →ₗ[ℤ] ℤ :=
  (LinearMap.proj j).comp (outgoing M N k).ker.subtype

private abbrev modp (d : ℕ) : ℤ →ₗ[ℤ] ZMod d := (Int.castAddHom _).toIntLinearMap

lemma qu : (q : ℤ) * u = M := by
  exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)

lemma qv : (q : ℤ) * v = N := by
  exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)

private lemma bezout (hm : 0 < m) : a * u + b * v = 1 := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left n hm).ne'
  apply mul_left_cancel₀ hq
  calc
    (q : ℤ) * (a * u + b * v) = (q * u) * a + (q * v) * b := by ring
    _ = q * 1 := by rw [qu, qv, ← Nat.gcd_eq_gcd_ab, mul_one]

lemma three_cycle_iff (x : V (R := ℤ) 3) : x ∈ C 3 ↔ M * x 1 = N * x 0 := by
  change matrix M N 2 x = 0 ↔ _
  constructor
  · intro h; exact sub_eq_zero.mp (congrFun h 1)
  · intro h; ext j; fin_cases j <;> simp [matrix, h]

private lemma primitive_cycle (hm : 0 < m) (x : C 3) :
    let k := a * x.val 0 + b * x.val 1
    x.val 0 = k * u ∧ x.val 1 = k * v := by
  have h := (three_cycle_iff m n x.val).mp x.property
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left n hm).ne'
  have hrel : u * x.val 1 = v * x.val 0 := by
    apply mul_left_cancel₀ hq; rw [← mul_assoc, ← mul_assoc, qu, qv]; exact h
  have hbez := bezout m n hm
  constructor
  · linear_combination -(x.val 0) * hbez - b * hrel
  · linear_combination -(x.val 1) * hbez + a * hrel

/-- **The integral torsion-product cycle vector.** Put $q=\gcd(m,n)$ for two nonnegative
attaching degrees. For $q>0$, the mixed cells of bidegrees $(1,2)$ and $(2,1)$ have a
cycle with coefficients $k(m/q),k(n/q)$ for each integer $k$. When $m=n=0$ the convention
here gives the zero vector. No claim of a nonzero class is made when $q=1$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for positive attaching degrees
and the primitive integral vector. The zero attaching degree conventions are derived here. -/
@[expose]
def torsionVector (k : ℤ) : C 3 :=
  ⟨![k * u, k * v], (three_cycle_iff m n _).mpr (by
    change M * (k * v) = N * (k * u); rw [← qu m n, ← qv m n]; ring)⟩

private def threeRead : C 3 →ₗ[ℤ] ZMod q :=
  (modp q).comp (a • evalAt m n 3 0 + b • evalAt m n 3 1)

private lemma threeRead_apply (x : C 3) :
    threeRead m n x = ((a * x.val 0 + b * x.val 1 : ℤ) : ZMod q) :=
  rfl

private lemma threeRead_vec (hm : 0 < m) (k : ℤ) : threeRead m n (torsionVector m n k) = k := by
  rw [threeRead_apply]
  change ((a * (k * u) + b * (k * v) : ℤ) : ZMod q) = _
  rw [show a * (k * u) + b * (k * v) = k * (a * u + b * v) by ring, bezout m n hm, mul_one]

private lemma threeSurj (hm : 0 < m) : Function.Surjective (threeRead m n) := by
  intro x; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨torsionVector m n k, threeRead_vec m n hm k⟩

private lemma threeKer (hm : 0 < m) (x : C 3) : threeRead m n x = 0 ↔
    ∃ y : V (R := ℤ) 4, matrix M N 3 y = x.val := by
  rw [threeRead_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨h₁, h₂⟩ := primitive_cycle m n hm x
    refine ⟨![s], ?_⟩; ext j; fin_cases j
    · change M * s = x.val 0; rw [h₁, hs, ← qu m n]; ring
    · change N * s = x.val 1; rw [h₂, hs, ← qv m n]; ring
  · rintro ⟨y, hy⟩; use y 0
    have hx : M * y 0 = x.val 0 := congrFun hy 0
    have hy' : N * y 0 = x.val 1 := congrFun hy 1
    rw [← hx, ← hy', Nat.gcd_eq_gcd_ab]; ring

/-- **The torsion cycle in degree three of the Moore product.** Let $m>0$ and $n\ge0$
be the attaching degrees of the two three-cell Moore complexes and put $q=\gcd(m,n)$. The third
integral homology of their tensor product is $\mathbb Z/q$. In the ordered cells
$e_1\otimes e_2,e_2\otimes e_1$, the cycle $(m/q,n/q)$ represents the residue of one.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for the positive attaching
degrees. The same degree-three calculation allows $n=0$ when $m>0$. -/
def third (hm : 0 < m) : (product M N).homology 3 ≃ₗ[ℤ] ZMod q :=
  classify M N (threeRead m n) (threeSurj m n hm) (threeKer m n hm)

lemma third_class (hm : 0 < m) (k : ℤ) :
    third m n hm (classOf M N 3 (torsionVector m n k)) = (k : ZMod q) :=
  (classify_classOf ..).trans (threeRead_vec m n hm k)

lemma third_read_cycle (hm : 0 < m) (x : C 3) :
    third m n hm (classOf M N 3 x) = ((a * x.val 0 + b * x.val 1 : ℤ) : ZMod q) :=
  classify_classOf ..

private lemma two_cycle_iff (hm : 0 < m) (hn : 0 < n) (x : V (R := ℤ) 2) :
    x ∈ C 2 ↔ x 0 = 0 ∧ x 2 = 0 := by
  change matrix M N 1 x = 0 ↔ _
  constructor
  · intro h
    have h₀ : N * x 0 = 0 := congrFun h 0
    have h₂ : M * x 2 = 0 := congrFun h 1
    exact ⟨(mul_eq_zero.mp h₀).resolve_left (by omega),
      (mul_eq_zero.mp h₂).resolve_left (by omega)⟩
  · rintro ⟨h₀, h₂⟩; ext j; fin_cases j <;> simp [matrix, h₀, h₂]

/-- **The edge-product cycle vector.** In the degree-two cellular tensor chains of two
three-cell Moore complexes with integer attaching degrees $m,n\ge0$, put coefficient $k$
on the product of the two edges and zero on the disk–vertex and vertex–disk cells.
This defines a cycle for every integer $k$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for positive attaching degrees.
The same formula for zero attaching degrees is derived here. -/
@[expose]
def crossVector (k : ℤ) : C 2 := ⟨![0, k, 0], by ext j; fin_cases j <;> simp [outgoing, matrix]⟩

private abbrev twoRead := (modp q).comp (evalAt m n 2 1)

private lemma twoSurj : Function.Surjective (twoRead m n) := by
  intro x; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x; exact ⟨crossVector m n k, rfl⟩

private lemma twoKer (hm : 0 < m) (hn : 0 < n) (x : C 2) : twoRead m n x = 0 ↔
    ∃ y : V (R := ℤ) 3, matrix M N 2 y = x.val := by
  change (x.val 1 : ZMod q) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨h₀, h₂⟩ := (two_cycle_iff m n hm hn _).mp x.property
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨![-b * s, a * s], ?_⟩; ext j; fin_cases j
    · exact h₀.symm
    · change M * (a * s) - N * (-b * s) = x.val 1; rw [hs, Nat.gcd_eq_gcd_ab]; ring
    · exact h₂.symm
  · rintro ⟨y, hy⟩
    have e : M * y 1 - N * y 0 = x.val 1 := congrFun hy 1
    rw [← e, ← qu m n, ← qv m n]; exact ⟨u * y 1 - v * y 0, by ring⟩

/-- **The cross-product generator in degree two.** For positive attaching degrees $m,n$,
the second integral homology of the tensor product of the two three-cell Moore complexes
is cyclic of order $\gcd(m,n)$. The product of the two oriented edges represents one in
this cyclic group.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272. -/
def second (hm : 0 < m) (hn : 0 < n) : (product M N).homology 2 ≃ₗ[ℤ] ZMod q :=
  classify M N (twoRead m n) (twoSurj m n) (twoKer m n hm hn)

lemma second_class (hm : 0 < m) (hn : 0 < n) (k : ℤ) :
    second m n hm hn (classOf M N 2 (crossVector m n k)) = (k : ZMod q) :=
  classify_classOf ..

lemma second_read_cycle (hm : 0 < m) (hn : 0 < n) (x : C 2) :
    second m n hm hn (classOf M N 2 x) = (x.val 1 : ZMod q) := classify_classOf ..

private def oneRead : C 1 →ₗ[ℤ] ZMod m × ZMod n :=
  ((modp m).comp (evalAt m n 1 1)).prod ((modp n).comp (evalAt m n 1 0))

private lemma oneSurj : Function.Surjective (oneRead m n) := by
  rintro ⟨x, y⟩; obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨⟨![j, i], by simp [outgoing, matrix]⟩, rfl⟩

private lemma oneKer (x : C 1) : oneRead m n x = 0 ↔
    ∃ y : V (R := ℤ) 2, matrix M N 1 y = x.val := by
  change (((x.val 1 : ZMod m), (x.val 0 : ZMod n)) = ((0, 0) : ZMod m × ZMod n)) ↔ _
  rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; refine ⟨![j, 0, i], ?_⟩
    ext k; fin_cases k
    · exact hj.symm
    · exact hi.symm
  · rintro ⟨y, hy⟩; exact ⟨⟨y 2, (congrFun hy 1).symm⟩, ⟨y 0, (congrFun hy 0).symm⟩⟩

/-- **The two axis classes in degree one.** For the tensor product of two integral
three-cell Moore complexes of attaching degrees $m,n$, the first homology group is
$\mathbb Z/m\oplus\mathbb Z/n$, in the order of the factors. The coefficients of the two
axis edges give these residues; modulus zero means the integers.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for positive degrees.
The chain-complex extension allowing zero degrees is derived here. -/
def first : (product M N).homology 1 ≃ₗ[ℤ] ZMod m × ZMod n :=
  classify M N (oneRead m n) (oneSurj m n) (oneKer m n)

lemma first_class (x : C 1) :
    first m n (classOf M N 1 x) = ((x.val 1 : ZMod m), (x.val 0 : ZMod n)) :=
  classify_classOf ..

private lemma zeroSurj : Function.Surjective (evalAt m n 0 0) :=
  fun i => ⟨⟨![i], by simp [outgoing]⟩, rfl⟩

private lemma zeroKer (x : C 0) : evalAt m n 0 0 x = 0 ↔
    ∃ y : V (R := ℤ) 1, matrix M N 0 y = x.val := by
  constructor
  · intro h; refine ⟨0, ?_⟩; ext k; fin_cases k; exact h.symm
  · rintro ⟨y, hy⟩; exact (congrFun hy 0).symm

def zeroth : (product M N).homology 0 ≃ₗ[ℤ] ℤ :=
  classify M N (evalAt m n 0 0) (zeroSurj m n) (zeroKer m n)

lemma higher (hm : 0 < m) (k : ℕ) : Limits.IsZero ((product M N).homology (k + 4)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have : Subsingleton (C (k + 4)) := by
    cases k with
    | zero =>
      have z (x : C 4) : x = 0 := by
        apply Subtype.ext; ext j; fin_cases j
        have h := congrFun x.property 0
        change M * x.val 0 = 0 at h
        exact (mul_eq_zero.mp h).resolve_left (by omega)
      exact ⟨fun x y => (z x).trans (z y).symm⟩
    | succ k => exact inferInstanceAs (Subsingleton ((outgoing M N (k + 5)).ker))
  exact (classOf_surjective M N (k + 4)).subsingleton

/-- **Integral homology of the Moore product cellular chains.** Let $m,n$ be positive
integers and $q=\gcd(m,n)$. The tensor of the two integral cellular complexes, each with
one vertex, one edge and one disk of the indicated attaching degree, has ordinary homology
$\mathbb Z$ in degree zero, $\mathbb Z/m\oplus\mathbb Z/n$ in degree one, and $\mathbb Z/q$
in each of degrees two and three. It is zero in every degree at least four.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for the cellular chains of the
product, with the product boundary convention of Proposition 3B.1, printed p. 269. -/
theorem groups (hm : 0 < m) (hn : 0 < n) :
    Nonempty ((product M N).homology 0 ≃ₗ[ℤ] ℤ) ∧
    Nonempty ((product M N).homology 1 ≃ₗ[ℤ] ZMod m × ZMod n) ∧
    Nonempty ((product M N).homology 2 ≃ₗ[ℤ] ZMod q) ∧
    Nonempty ((product M N).homology 3 ≃ₗ[ℤ] ZMod q) ∧
    ∀ k, Limits.IsZero ((product M N).homology (k + 4)) :=
  ⟨⟨zeroth m n⟩, ⟨first m n⟩, ⟨second m n hm hn⟩, ⟨third m n hm⟩, higher m n hm⟩

/-- **Exact order of the torsion product cycle.** In the integral product complex of
attaching degrees $m>0$ and $n\ge0$, put $q=\gcd(m,n)$. The degree-three cycle with coefficients
$(m/q,n/q)$ on the cells of bidegrees $(1,2),(2,1)$ has order exactly $q$ in homology.
Multiplying the cycle by an integer gives a boundary exactly for multiples of $q$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for positive degrees. The extension
to $n=0$ in the chain model is derived here. -/
theorem torsion_order (hm : 0 < m) : addOrderOf (classOf M N 3 (torsionVector m n 1)) = q ∧
    ∀ k : ℤ, (∃ y : V (R := ℤ) 4, matrix M N 3 y = (torsionVector m n k).val) ↔ (q : ℤ) ∣ k := by
  constructor
  · let g := classOf M N 3 (torsionVector m n 1)
    calc
      addOrderOf g = addOrderOf (third m n hm g) := ((third m n hm).toAddEquiv.addOrderOf_eq g).symm
      _ = q := by rw [third_class, Int.cast_one, ZMod.addOrderOf_one]
  · intro k
    rw [← threeKer m n hm, threeRead_vec m n hm, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma torsion_chain (k : ℤ) :
    (coordinates M N 3).symm (torsionVector m n k).val =
      (k * u) • cell M N 1 2 3 + (k * v) • cell M N 2 1 3 := by
  apply (coordinates M N 3).injective
  rw [LinearEquiv.apply_symm_apply, map_add, map_zsmul, map_zsmul]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply]
  erw [coordinates_cell M N (i := 1) (j := 2) (k := 3) rfl (by decide) (by decide),
    coordinates_cell M N (i := 2) (j := 1) (k := 3) rfl (by decide) (by decide)]
  fin_cases j <;> simp [torsionVector]

lemma cross_chain (k : ℤ) : (coordinates M N 2).symm (crossVector m n k).val =
    k • cell M N 1 1 2 := by
  apply (coordinates M N 2).injective
  rw [LinearEquiv.apply_symm_apply, map_zsmul]
  ext j
  simp only [Pi.smul_apply]
  erw [coordinates_cell M N (i := 1) (j := 1) (k := 2) rfl (by decide) (by decide)]
  fin_cases j <;> simp [crossVector]

private lemma disk_cycle_zero (hm : 0 < m) (x : term ℤ 2)
    (hx : (factor M).d 2 1 x = 0) : x = 0 := by
  have e := ChainComplex.of_d (term ℤ) (face M) 1
  change (ChainComplex.of.d (term ℤ) (face M) 2 1).hom x = 0 at hx
  erw [e] at hx; change M * x = 0 at hx
  exact (mul_eq_zero.mp hx).resolve_left (by omega)

/-- **A nonzero degree-three class that is not a product of cycles, for the integral Moore factors
with one cell in each degree $0,1,2$, positive attaching degrees and gcd greater than one.**
For the integral three-cell Moore complexes of positive attaching degrees $m,n$, every
homogeneous pure tensor of cycles of total degree three is already zero as a chain. If
$\gcd(m,n)>1$, the degree-three class represented by $(m/\gcd(m,n),n/\gcd(m,n))$ in the two
mixed cells is nonzero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for the non-product homology
class. The chain-level vanishing for these cellular representatives is derived here. -/
theorem not_cross_product (hm : 0 < m) (hn : 0 < n) :
    (∀ i j (h : i + j = 3) (x : term ℤ i) (y : term ℤ j), (factor M).d i (i - 1) x = 0 →
      (factor N).d j (j - 1) y = 0 →
      HomologicalComplex.ιTensorObj (factor M) (factor N) i j 3 h (x ⊗ₜ[ℤ] y) = 0) ∧
    (1 < q → classOf M N 3 (torsionVector m n 1) ≠ 0) := by
  constructor
  · intro i j h x y hx hy
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> try omega
    · have e : y = 0 := Subsingleton.elim ..; rw [e, TensorProduct.tmul_zero, map_zero]
    · rw [disk_cycle_zero n hn y hy, TensorProduct.tmul_zero, map_zero]
    · rw [disk_cycle_zero m hm x hx, TensorProduct.zero_tmul, map_zero]
    · have e : x = 0 := Subsingleton.elim ..; rw [e, TensorProduct.zero_tmul, map_zero]
  · intro h hzero
    have hz := (torsion_order m n hm).1
    rw [hzero, addOrderOf_zero] at hz; omega

end ChainComplex.MooreProduct
