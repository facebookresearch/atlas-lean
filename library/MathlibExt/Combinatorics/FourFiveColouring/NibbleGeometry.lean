/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.PromotionScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform numerical controls at the nominal degree scale. The constants are chosen
before the mesh, and only the lower bound on the number of vertices depends on the mesh. -/

@[expose] public section

namespace FourFiveColouring

namespace NibbleBounds

open Filter TrackedRows NumericTracking TrackingPath MeasuredRound

/-- **Scale bounds for the catalogue and historical charges.** Require $n\geq1$, $R\geq\sqrt n$
and residual degree at most $KR$. With a multiplier $\sqrt n$, bound the star pin, overlap
threshold and duplicate allowance including $384n^2$ by $KR$. For grades $j\leq1$ bound the slot
cap plus one and twice the marked-history cutoff, with the same multiplier, by $KR^{2-j}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
structure Geometry (n : ℕ) (R Q K : ℝ) : Prop where
  /-- **Positive vertex count.** The geometry assumptions require $n\geq1$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  large : 1 ≤ n
  /-- **Minimum normalization scale.** The reference scale satisfies $R\geq\sqrt n$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  scale : Real.sqrt n ≤ R
  /-- **Residual degree compared with nominal degree.** The residual degree scale $D(n)$ satisfies
  $D(n)\leq KR$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  degree : (ResidualProfile.D n : ℝ) ≤ K * R
  /-- **Star-column pin bound.** The one-coordinate column estimate satisfies $\sqrt
  n(1560n^2+1)\leq KR$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  starPin : Real.sqrt n * ((1560*n^2 : ℕ) + (1:ℝ)) ≤ K * R
  /-- **Slot pin at the receiving scale.** At $j\leq1$ the slot cap plus one, multiplied by $\sqrt
  n$, is at most $KR^{2-j}$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  slotPin : ∀ j ≤ 1, Real.sqrt n * ((slotCap n j : ℝ) + 1) ≤ K * R ^ (2 - j)
  /-- **Normalized shared-blocker cutoff.** The common-blocker threshold for $n,Q$, multiplied by
  $\sqrt n$, is at most $KR$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  overlap : Real.sqrt n * DisjointPairEnvelope.threshold n Q ≤ K * R
  /-- **Normalized duplicate and direct-overlap correction.** The duplicate allowance plus
  $384n^2$, multiplied by $\sqrt n$, is at most $KR$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  duplicate : Real.sqrt n * (384*(n:ℝ)^2 + dupBound n Q) ≤ K * R
  /-- **Normalized marked-history correction.** At $j\leq1$ twice the marked-history cutoff times
  $\sqrt n$ is at most $KR^{2-j}$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  picked : ∀ j ≤ 1, Real.sqrt n * (2 * SiblingHistory.pickedCut n j Q) ≤ K * R ^ (2 - j)

/-- **Choosing a common geometric coefficient.** For $g,Q\geq1$ there exists $K\geq1$ such that
for every $n\geq1$, every $R\geq\sqrt n$ with $n^3\leq gR$ satisfies all scale bounds at $Q,K$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem geometry {g Q : ℝ} (g1 : 1 ≤ g) (hQ : 1 ≤ Q) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, Real.sqrt n ≤ R → (n:ℝ)^3 ≤ g*R → Geometry n R Q K := by
  let c := (SquareCodegrees.constant : ℝ)
  let h := TwinSquareRows.factor Q
  let f := DuplicateDiagrams.cost SquareCodegrees.constant Q
  let p := SiblingHistory.pickedCoeff Q
  have Q0 := zero_le_one.trans hQ
  have h0 : 0 ≤ h := by dsimp [h,TwinSquareRows.factor]; positivity
  have f0 : 0 ≤ f := by dsimp [f,DuplicateDiagrams.cost]; positivity
  have p0 : 0 ≤ p := by dsimp [p,SiblingHistory.pickedCoeff]; positivity
  let K := 1 + (696+21*c)*g + 1561*g + (c+1)*g^2 + (21*c+1)*g +
    (24576+3*h)*g + (384+2*f)*g + 2*p*g^2 + 2*p*g
  have cp : 0 ≤ c := Nat.cast_nonneg _
  have gp := zero_le_one.trans g1
  have allpos : 1 ≤ K := by dsimp only [K]; apply sub_nonneg.mp; ring_nf; positivity
  refine ⟨K, allpos, ?_⟩
  intro n hn R sr size
  let x := (n:ℝ)
  let z := Real.sqrt x
  have x1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have z1 : 1 ≤ z := Real.one_le_sqrt.mpr x1
  have xp := zero_le_one.trans x1
  have zp := zero_le_one.trans z1
  have rp : 0 ≤ R := zp.trans sr
  have zx : z ≤ x := Real.sqrt_le_iff.mpr ⟨xp,le_self_pow₀ x1 (by decide)⟩
  have z3 := zx.trans (le_self_pow₀ x1 (by decide : 3 ≠ 0))
  have z6 := zx.trans (le_self_pow₀ x1 (by decide : 6 ≠ 0))
  have z2 := Real.sq_sqrt xp
  have x3 : x^3 ≤ g*R := size
  have x6 : x^6 ≤ g^2*R^2 := by
    calc
      x^6 = (x^3)^2 := by ring
      _ ≤ (g*R)^2 := pow_le_pow_left₀ (pow_nonneg xp 3) x3 2
      _ = _ := mul_pow ..
  have kg (a : ℝ) (hh : 0 ≤ a) (ha : a*g ≤ K) {v : ℝ} (hv : v ≤ a*x^3) : v ≤ K*R :=
    hv.trans ((mul_le_mul_of_nonneg_left x3 hh).trans (by rw [← mul_assoc]; gcongr))
  have kg₂ (a : ℝ) (hh : 0 ≤ a) (ha : a*g^2 ≤ K) {v : ℝ} (hv : v ≤ a*x^6) : v ≤ K*R^2 :=
    hv.trans ((mul_le_mul_of_nonneg_left x6 hh).trans (by rw [← mul_assoc]; gcongr))
  have ink (j : ℕ) (hj : j ≤ 1) : z*((slotCap n j : ℝ)+1) ≤ K*R^(2-j) := by
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    · apply kg₂ (c+1) (by positivity) (by dsimp only [K]; apply sub_nonneg.mp; ring_nf; positivity)
      simp only [slotCap,ite_true,Nat.cast_mul,Nat.cast_pow]
      change z*(c*x^5+1) ≤ (c+1)*x^6
      nlinarith only [mul_le_mul_of_nonneg_right zx (mul_nonneg cp (pow_nonneg xp 5)),z6]
    · simp only [Nat.reduceSub,pow_one]
      apply kg (21*c+1) (by positivity)
          (by dsimp only [K]; apply sub_nonneg.mp; ring_nf; positivity)
      simp only [slotCap,one_ne_zero,ite_false,ite_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      change z*(21*c*x^2+1) ≤ (21*c+1)*x^3
      nlinarith only [mul_le_mul_of_nonneg_right zx (mul_nonneg cp (sq_nonneg x)),z3]
  constructor
  · exact hn
  · exact sr
  · apply kg (696+21*c) (by positivity)
      (by dsimp only [K]; apply sub_nonneg.mp; ring_nf; positivity)
    simp [ResidualProfile.D,c,x]
  · apply kg 1561 (by norm_num) (by dsimp only [K]; apply sub_nonneg.mp; ring_nf; positivity)
    push_cast; change z*(1560*x^2+1) ≤ 1561*x^3
    nlinarith only [mul_le_mul_of_nonneg_right zx (sq_nonneg x), z3]
  · exact ink
  · apply kg (24576+3*h) (by positivity)
      (by dsimp only [K]; apply sub_nonneg.mp; ring_nf; positivity)
    change z*(24576*x^2+3*(h*x^3/z)) ≤ _
    have hz := zero_lt_one.trans_le z1
    field_simp; linarith only [zx]
  · apply kg (384+2*f) (by positivity) (by dsimp only [K]; apply sub_nonneg.mp; ring_nf; positivity)
    change z*(384*x^2+2*(f*x^3/z)) ≤ _
    have hz := zero_lt_one.trans_le z1
    field_simp; linarith only [zx]
  · intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    · apply kg₂ (2*p) (by positivity) (by dsimp only [K]; apply sub_nonneg.mp; ring_nf; positivity)
      change z*(2*(p*x^5*z)) ≤ _
      nlinarith only [congrArg (fun a : ℝ => (2*p*x^5)*a) z2]
    · simp only [Nat.reduceSub,pow_one]; apply kg (2*p) (by positivity)
        (by dsimp only [K]; apply sub_nonneg.mp; ring_nf; positivity)
      change z*(2*(p*x^2*z)) ≤ _
      nlinarith only [congrArg (fun a : ℝ => (2*p*x^2)*a) z2]

end NibbleBounds

end FourFiveColouring
