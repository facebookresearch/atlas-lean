/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Module

/-! # Circle slopes as finite covers of their images in the torus

We use turns modulo one, with the factors of the torus in the order of the winding numbers.
The codomain of the covering map is the curve's image, not the whole torus.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author's
  online edition, §1.2, Example 1.24, printed p. 47 (the parametrization paragraph).
-/

noncomputable section

namespace TorusSlope

open Function Set Topology

/-- **The circle parametrization of a torus slope.**

In turns modulo one, the slope with winding numbers $m,n$ takes $t$ to $(mt,nt)$ on the product
of two circles. Its multiplicative coordinates are the $m$th and $n$th powers of the same point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for positive winding numbers.
The same formula is used here when either winding number is zero. -/
@[expose] public def curve (m n : ℕ) (t : UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (m • t, n • t)

private lemma continuous_curve (m n : ℕ) : Continuous (curve m n) := by unfold curve; fun_prop

/-- **Straightening a primitive slope by a torus homeomorphism.**

For coprime $m,n$, use the extended Euclidean algorithm’s Bézout coefficients $a,b$,
so $ma+nb=1$. The coordinates
$(x,y)\mapsto(ax+by,my-nx)$ give a homeomorphism of the torus. Its inverse sends $(u,v)$
to $(mu-bv,nu+av)$, so it keeps track of both the parameter and the transverse circle.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for the primitive slope
parametrization. The complementary coordinates are derived here. -/
@[expose] public def coordinates {m n : ℕ} (h : m.Coprime n) :
    (UnitAddCircle × UnitAddCircle) ≃ₜ (UnitAddCircle × UnitAddCircle) where
  toFun z := (m.gcdA n • z.1 + m.gcdB n • z.2, (m : ℤ) • z.2 - (n : ℤ) • z.1)
  invFun z := ((m : ℤ) • z.1 - m.gcdB n • z.2, (n : ℤ) • z.1 + m.gcdA n • z.2)
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · change (m : ℤ) • (m.gcdA n • x + m.gcdB n • y) - m.gcdB n • ((m : ℤ) • y - (n : ℤ) • x) = x
      calc _ = ((m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n) • x := by module
           _ = x := by simp only [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one, one_smul]
    · change (n : ℤ) • (m.gcdA n • x + m.gcdB n • y) + m.gcdA n • ((m : ℤ) • y - (n : ℤ) • x) = y
      calc _ = ((m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n) • y := by module
           _ = y := by simp only [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one, one_smul]
  right_inv := by
    rintro ⟨u, v⟩
    apply Prod.ext
    · change m.gcdA n • ((m : ℤ) • u - m.gcdB n • v) + m.gcdB n • ((n : ℤ) • u + m.gcdA n • v) = u
      calc _ = ((m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n) • u := by module
           _ = u := by simp only [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one, one_smul]
    · change (m : ℤ) • ((n : ℤ) • u + m.gcdA n • v) - (n : ℤ) • ((m : ℤ) • u - m.gcdB n • v) = v
      calc _ = ((m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n) • v := by module
           _ = v := by simp only [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one, one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The first straightened coordinate is the original circle parameter.**

In the Bézout coordinates of a coprime slope $(m,n)$, its point at time $t$ has coordinates
$(t,0)$. This is an equality with the original oriented parameter, not just a set equality.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for the primitive embedding.
The parameter normalization is derived here. -/
public theorem coordinates_curve {m n : ℕ} (h : m.Coprime n) (t : UnitAddCircle) :
    coordinates h (curve m n t) = (t, 0) := by
  apply (coordinates h).symm.injective
  rw [(coordinates h).symm_apply_apply]
  change (m • t, n • t) = ((m : ℤ) • t - m.gcdB n • 0, (n : ℤ) • t + m.gcdA n • (0 : UnitAddCircle))
  simp

private lemma inj {m n : ℕ} (h : m.Coprime n) : Injective (curve m n) := by
  intro x y he
  have k := congrArg (coordinates h) he
  rw [coordinates_curve, coordinates_curve] at k
  exact congrArg Prod.fst k

/-- **Which points lie on a primitive torus slope.**

A point $(x,y)$ of the torus of turns modulo one is on the slope with coprime nonnegative
winding numbers $m,n$ exactly when $my=nx$ in the circle group.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for the image parametrization;
the equation testing membership is derived here. -/
public theorem mem_range_iff {m n : ℕ} (h : m.Coprime n) (z : UnitAddCircle × UnitAddCircle) :
    z ∈ range (curve m n) ↔ (m : ℤ) • z.2 = (n : ℤ) • z.1 := by
  rw [← sub_eq_zero]
  change _ ↔ (coordinates h z).2 = 0
  constructor
  · rintro ⟨t, rfl⟩; rw [coordinates_curve]
  · intro hz
    refine ⟨(coordinates h z).1, (coordinates h).injective ?_⟩
    rw [coordinates_curve]
    exact Prod.ext rfl hz.symm

private lemma factor (m n : ℕ) (x : UnitAddCircle) :
    curve m n x = curve (m / m.gcd n) (n / m.gcd n) (m.gcd n • x) := by
  unfold curve
  rw [← mul_smul, ← mul_smul, Nat.div_mul_cancel (Nat.gcd_dvd_left ..),
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]

private lemma eq_iff {m n : ℕ} (h : 0 < m.gcd n) (x y : UnitAddCircle) :
    curve m n x = curve m n y ↔ m.gcd n • (x - y) = 0 := by
  rw [factor m n x, factor m n y, (inj (Nat.coprime_div_gcd_div_gcd h)).eq_iff,
    nsmul_sub, sub_eq_zero]

/-- **Removing the common divisor leaves the same slope circle.**

For nonnegative winding numbers $m,n$, not both zero, the slope curve has exactly the same
image in the torus as the slope with winding numbers $m/d,n/d$, where $d=\gcd(m,n)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for positive winding numbers.
The axis cases are included here. -/
public theorem range_primitive {m n : ℕ} (h : 0 < m.gcd n) :
    range (curve m n) = range (curve (m / m.gcd n) (n / m.gcd n)) := by
  let d := m.gcd n
  have : NeZero d := ⟨h.ne'⟩
  have hs := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) d).toIsQuotientMap
  exact (congrArg range (funext (factor m n))).trans
    (hs.surjective.range_comp (curve (m / d) (n / d)))

private def rangeChart {m n : ℕ} (h : 0 < m.gcd n) : UnitAddCircle ≃ₜ range (curve m n) :=
  let h' := Nat.coprime_div_gcd_div_gcd h
  ((continuous_curve _ _).isClosedEmbedding (inj h')).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_primitive h).symm)

/-- **A torus slope covers its image.**

If the nonnegative winding numbers $m,n$ are not both zero, the parametrization from the circle
onto its image in the two-torus is a covering map for the subspace topology on that image.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for the multiplicity of the
parametrization with positive winding numbers. The covering assertion is derived here. -/
public theorem covering_range {m n : ℕ} (h : 0 < m.gcd n) :
    IsCoveringMap (rangeFactorization (curve m n)) := by
  have : NeZero (m.gcd n) := ⟨h.ne'⟩
  convert (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) (m.gcd n)).isCoveringMap
    |>.homeomorph_comp (rangeChart h) using 1
  funext x; apply Subtype.ext; exact factor m n x

/-- **Residue labels for the parameters of a torus slope over a marked point.**

Fix a parameter $x$ on the slope with winding numbers $m,n$ and let $d=\gcd(m,n)>0$.
The residues modulo $d$ enumerate exactly the parameters with the same image as $x$;
residue $i$ gives $x+i/d$ in turns modulo one.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for the multiplicity with
positive winding numbers. The normalized labeling is derived here. -/
public def sheetEquiv {m n : ℕ} (h : 0 < m.gcd n) (x : UnitAddCircle) :
    ZMod (m.gcd n) ≃ {y : UnitAddCircle // curve m n y = curve m n x} := by
  let d := m.gcd n
  letI : NeZero d := ⟨h.ne'⟩
  let f (i : ZMod d) : {y : UnitAddCircle // curve m n y = curve m n x} :=
    ⟨x + ZMod.toAddCircle i, (eq_iff h ..).mpr (by
      have turn : d • ZMod.toAddCircle i = 0 := by
        rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
      simpa [d] using turn)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    exact ZMod.toAddCircle_injective d (add_left_cancel (congrArg Subtype.val hij))
  · intro y
    have turn : d • (y.val - x) = 0 := (eq_iff h ..).mp y.property
    obtain ⟨j, _, hj⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos d)).mp turn
    let i : ZMod d := j
    have hi : ZMod.toAddCircle i = y.val - x := by
      rw [show i = (j : ZMod d) from rfl, ZMod.toAddCircle_natCast]
      simpa only [mul_one] using hj
    exact ⟨i, Subtype.ext (by change x + ZMod.toAddCircle i = y.val; rw [hi]; abel)⟩

/-- **The point carrying a prescribed sheet label.**

At the marked parameter $x$ of a slope whose winding numbers have positive greatest common
divisor $d$, sheet $i$ is the translate of $x$ by the point $i/d$ of the circle.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for the fiber count with both
exponents positive. The axis cases and the residue labels are derived here. -/
public theorem sheetEquiv_apply {m n : ℕ} (h : 0 < m.gcd n) (x : UnitAddCircle)
    (i : ZMod (m.gcd n)) : (sheetEquiv h x i).val = x + @ZMod.toAddCircle _ ⟨h.ne'⟩ i := by
  exact Eq.refl _

/-- **The number of parameters of a slope over any one of its points.**

For nonnegative winding numbers $m,n$, not both zero, there are exactly $\gcd(m,n)$ parameters
mapping to each point of the image of the slope in the torus.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for positive winding numbers.
The coordinate-axis cases are derived here. -/
public theorem card_fiber {m n : ℕ} (h : 0 < m.gcd n) (x : UnitAddCircle) :
    Nat.card {y : UnitAddCircle // curve m n y = curve m n x} = m.gcd n :=
  (Nat.card_congr (sheetEquiv h x).symm).trans (Nat.card_zmod _)

/-- **A nonconstant torus slope is an embedding exactly in the coprime case.**

For winding numbers $m,n$ not both zero, the circle map $t\mapsto(mt,nt)$ into the product
torus is a closed embedding exactly when $m$ and $n$ are coprime.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for positive winding numbers.
Closedness and the coordinate-axis cases are derived here. -/
public theorem isClosedEmbedding_iff {m n : ℕ} (h : 0 < m.gcd n) :
    IsClosedEmbedding (curve m n) ↔ m.Coprime n := by
  refine ⟨fun hf ↦ ?_, fun hc ↦ (continuous_curve m n).isClosedEmbedding (inj hc)⟩
  have : Unique {y : UnitAddCircle // curve m n y = curve m n 0} :=
    ⟨⟨⟨0, rfl⟩⟩, fun y ↦ Subtype.ext (hf.injective y.property)⟩
  exact (card_fiber h 0).symm.trans Nat.card_unique

/-- **The power-pair map of the complex unit circle is a primitive slope embedding.**

For nonnegative $m,n$ not both zero, the map $z\mapsto(z^m,z^n)$ from the complex unit circle
into its square is a closed embedding if and only if $\gcd(m,n)=1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author's online edition, §1.2, Example 1.24, printed p. 47, for positive exponents. Closedness
and the cases with one zero exponent are derived here. -/
public theorem isClosedEmbedding_powerPair_iff {m n : ℕ} (h : 0 < m.gcd n) :
    IsClosedEmbedding (fun z : Circle ↦ (z ^ m, z ^ n)) ↔ m.Coprime n := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have comm : (fun z : Circle ↦ (z ^ m, z ^ n)) ∘ e = (e.prodCongr e) ∘ curve m n := by
    funext t
    apply Prod.ext <;> simp [curve, e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_nsmul]
  rw [← e.isClosedEmbedding_comp_iff, comm, (e.prodCongr e).comp_isClosedEmbedding_iff]
  exact isClosedEmbedding_iff h

end TorusSlope
