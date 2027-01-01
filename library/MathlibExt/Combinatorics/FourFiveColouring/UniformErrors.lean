/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.NibbleGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All measured deviations, after division by the receiving scale, have a common quadratic
bound. The constant is independent of the mesh and of the length of the trajectory. -/

@[expose] public section

namespace FourFiveColouring

namespace NibbleBounds

open Filter TrackedRows NumericTracking TrackingPath MeasuredRound

/-- **Simultaneous bounds for the four one-step errors.** Require overlap and the
duplicate-plus-direct allowance to be at most $\eta R$. Under the rate and size caps, the star,
stay, single and double errors are at most $A\eta^2$ times their respective scales
$R,R^{3-j},R^{2-j},R$. The single error includes twice the historical marked-sibling cutoff.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
structure Errors (n : ℕ) (R Q η K A : ℝ) : Prop where
  /-- **Duplicate error at mesh scale.** The historical duplicate bound plus $384n^2$ is at most
  $\eta R$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  duplicate : 384 * (n:ℝ)^2 + dupBound n Q ≤ η * R
  /-- **Overlap error at mesh scale.** The common-blocker threshold at budget $Q$ is at most $\eta
  R$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  overlap : DisjointPairEnvelope.threshold n Q ≤ η * R
  /-- **Normalized star error.** For nonnegative $q,W,U$ with $qR\leq K\eta$, $qD\leq1$, $W\leq
  KR$ and $U\leq3WD$, the star error is at most $A\eta^2 R$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  coordinate : ∀ q W U : ℝ, 0 ≤ q → q * R ≤ K * η → q * ResidualProfile.D n ≤ 1 →
    0 ≤ W → W ≤ K * R → 0 ≤ U → U ≤ 3 * W * ResidualProfile.D n →
    starErr n q W U ≤ A * η^2 * R
  /-- **Normalized same-grade error.** For $j\leq2$ and nonnegative $q,W,U$ with $qR\leq K\eta$,
  $qD\leq1$, $W\leq KR^{3-j}$ and $U\leq3WD$, the row error at the historical overlap threshold is
  at most $A\eta^2 R^{3-j}$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  stay : ∀ j ≤ 2, ∀ q W U : ℝ, 0 ≤ q → q * R ≤ K * η → q * ResidualProfile.D n ≤ 1 →
    0 ≤ W → W ≤ K * R ^ (3 - j) → 0 ≤ U → U ≤ 3 * W * ResidualProfile.D n →
    rowErr n j q W U (DisjointPairEnvelope.threshold n Q) ≤ A * η^2 * R ^ (3 - j)
  /-- **Normalized promotion error.** For $j\leq1$ and nonnegative $q,W$ with $qR\leq K\eta$,
  $qD\leq1$ and $W\leq KR^{3-j}$, the promotion error plus twice the marked-history cutoff is at
  most $A\eta^2R^{2-j}$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  single : ∀ j ≤ 1, ∀ q W : ℝ, 0 ≤ q → q * R ≤ K * η → q * ResidualProfile.D n ≤ 1 →
    0 ≤ W → W ≤ K * R ^ (3 - j) →
    promErr n j q W + 2 * SiblingHistory.pickedCut n j Q ≤ A * η^2 * R ^ (2 - j)
  /-- **Normalized two-slot error.** For nonnegative $q,W$ with $qR\leq K\eta$ and $W\leq KR^3$,
  the two-slot error is at most $A\eta^2R$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  double : ∀ q W : ℝ, 0 ≤ q → q * R ≤ K * η → 0 ≤ W → W ≤ K * R ^ 3 →
    twoErr n q W ≤ A * η^2 * R

private theorem split_scale {j : ℕ} (hj : j ≤ 2) (R : ℝ) : R^(3-j) = R^(2-j)*R := by
  rw [show 3-j = (2-j)+1 by omega, pow_succ]

/-- **A mesh-independent error coefficient.** For $K\geq441$ and $Q\geq1$, there is $A\geq1$ such
that for each $0<\eta\leq1$ all sufficiently large $n$ satisfy every one-step error bound
uniformly over $R$ satisfying the geometric scale bounds.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem prepare {K Q : ℝ} (hK : 441 ≤ K) (hQ : 1 ≤ Q) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, Geometry n R Q K →
      Errors n R Q η K A := by
  let H := 1000 * K^3
  let A := 400 * H^3 + 100
  have k1 : 1 ≤ K := by linarith
  have kp : 0 ≤ K := zero_le_one.trans k1
  have hp : 1 ≤ H := by
    dsimp [H]; nlinarith only [one_le_pow₀ (n := 3) k1]
  have hk : K ≤ H := by
    dsimp [H]; nlinarith only [le_self_pow₀ k1 (by decide : 3 ≠ 0),kp]
  have k2 : K^2 ≤ H := by
    dsimp [H]; nlinarith only [pow_le_pow_right₀ k1 (by decide : 2 ≤ 3),sq_nonneg K]
  have k3 : 3*K^3 ≤ H := by
    dsimp [H]; nlinarith only [pow_nonneg kp 3]
  have k2' : K^2+1 ≤ H := by
    dsimp [H]; nlinarith only [pow_le_pow_right₀ k1 (by decide : 2 ≤ 3),one_le_pow₀ (n := 3) k1]
  have h3 : 3*K ≤ H := by
    dsimp [H]; nlinarith only [le_self_pow₀ k1 (by decide : 3 ≠ 0),kp]
  have hh : 3*K^2 ≤ H := by
    dsimp [H]; nlinarith only [pow_le_pow_right₀ k1 (by decide : 2 ≤ 3),sq_nonneg K]
  refine ⟨A,by dsimp [A]; nlinarith only [one_le_pow₀ (n := 3) hp],?_⟩
  intro η p p'
  have tiny :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (K/η^2)
  filter_upwards [absorbs_eventual (A := 10*H) (by linarith only [hp]) (sq_pos_of_pos p),
    absorbs_eventual (A := 40*H) (by linarith only [hp]) (sq_pos_of_pos p), tiny]
      with n ab ap big R geo
  let z := Real.sqrt (n:ℝ)
  let D := (ResidualProfile.D n : ℝ)
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast geo.large
  have zn : 1 ≤ z := Real.one_le_sqrt.mpr np
  have zp := zero_lt_one.trans_le zn
  have R1 : 1 ≤ R := zn.trans geo.scale
  have Rp := zero_le_one.trans R1
  have dp : 0 ≤ D := Nat.cast_nonneg _
  have big' : K ≤ z*η^2 := (div_le_iff₀ (sq_pos_of_pos p)).mp big
  have shrink (v S : ℝ) (s : 0 ≤ S) (h : z*v ≤ K*S) : v ≤ η^2*S := by
    apply le_of_mul_le_mul_left (a := z) _ zp
    exact h.trans ((mul_le_mul_of_nonneg_right big' s).trans_eq (mul_assoc ..))
  have earlier : η^2*R ≤ η*R := mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_le_of_le_one_right p.le p'] : η^2 ≤ η) Rp
  have proxy : (SquareProxy.D n : ℝ) ≤ D := Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by decide :
    696+5*SquareCodegrees.constant ≤ 696+21*SquareCodegrees.constant))
  have main (S W U V P G d : ℝ) (sr : z ≤ S) (w0 : 0 ≤ W) (v0 : 0 ≤ V) (u0 : 0 ≤ U)
      (g0 : 0 ≤ G) (p0 : 0 ≤ P) (d0 : 0 ≤ d) (w : W ≤ K*S) (v : V ≤ 3*W)
      (u : U ≤ 3*W*D) (pin : z*P ≤ H*S) (g : G*D ≤ H*S) (dlim : d ≤ 3*D)
      (q : ℝ) (q0 : 0 ≤ q) (qR : q*R ≤ K*η) (qs : q*D ≤ 1) :
      stayErr n q W U V P G d ≤ A*η^2*S := by
    have s0 := zp.le.trans sr
    have qD : q*D ≤ K^2*η := by
      nlinarith only [mul_le_mul_of_nonneg_left geo.degree q0,
        mul_le_mul_of_nonneg_left qR kp]
    have qU : q*U ≤ H*η*S := by
      have h := mul_le_mul w qD (mul_nonneg q0 dp) (mul_nonneg kp s0)
      nlinarith only [mul_le_mul_of_nonneg_left u q0,h,
        mul_le_mul_of_nonneg_right k3 (mul_nonneg p.le s0)]
    have hn := geo.large
    have lim := stay_small n hp s0 p p' q0 u0 v0 g0 p0 d0 (ab S sr)
      (Real.sqrt_le_iff.mpr ⟨np.trans' zero_le_one,le_self_pow₀ np (by decide)⟩)
      (by omega : 0 < n) (w.trans (mul_le_mul_of_nonneg_right hk s0))
      (show V ≤ H*S by nlinarith only [v,w,mul_le_mul_of_nonneg_right h3 s0]) qU
      (qD.trans (mul_le_mul_of_nonneg_right k2 p.le)) qs (show q*d ≤ H*η by
        nlinarith only [mul_le_mul_of_nonneg_left dlim q0,qD,mul_le_mul_of_nonneg_right hh p.le])
      pin g
    refine lim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg η)) s0)
    dsimp [A]; nlinarith only [one_le_pow₀ (n := 3) hp]
  constructor
  · exact (shrink _ R Rp geo.duplicate).trans earlier
  · exact (shrink _ R Rp geo.overlap).trans earlier
  · intro q W U q0 qr qs w0 w u0 u
    exact main R W U W _ 1 _ geo.scale w0 w0 u0 zero_le_one (by positivity) (Nat.cast_nonneg _)
      w (by linarith) u (geo.starPin.trans (mul_le_mul_of_nonneg_right hk Rp))
      (by rw [one_mul]; exact geo.degree.trans (mul_le_mul_of_nonneg_right hk Rp))
      (by linarith only [proxy,dp]) q q0 qr qs
  · intro j hj q W U q0 qr qs w0 w u0 u
    let S := R^(3-j)
    let P := (slotCap n j : ℝ)
    have sr : z ≤ S := geo.scale.trans (le_self_pow₀ R1 (by omega : 3-j ≠ 0))
    have s0 := zp.le.trans sr
    have sp : 0 ≤ P := Nat.cast_nonneg _
    have three : ((3-j : ℕ):ℝ) ≤ 3 := by exact_mod_cast Nat.sub_le 3 j
    have pos := positive_overlap n hQ
    have col : 0 ≤ columnCap n j (DisjointPairEnvelope.threshold n Q) := by
      dsimp [columnCap]; split <;> positivity
    have verts : P ≤ K*R^(2-j) := by
      by_cases h : j ≤ 1
      · have a := geo.slotPin j h
        nlinarith only [a,le_mul_of_one_le_left sp zn,zp.le]
      · have eq : j=2 := by omega
        subst j; simpa [P,slotCap] using hK
    have gd := mul_le_mul verts geo.degree dp (by positivity)
    have sz : R^(2-j)*R = S := (split_scale hj R).symm
    have g : P*D ≤ H*S := by
      calc
        _ ≤ K^2*(R^(2-j)*R) := gd.trans_eq (by ring)
        _ ≤ _ := by rw [sz]; exact mul_le_mul_of_nonneg_right k2 s0
    have cap : z*(columnCap n j (DisjointPairEnvelope.threshold n Q)+1) ≤ H*S := by
      have tight : z*columnCap n j (DisjointPairEnvelope.threshold n Q) ≤ K^2*S := by
        by_cases eq : j=2
        · subst j
          have lim := mul_le_mul geo.overlap
            (show (slotCap n 2 : ℝ) ≤ K by simpa [slotCap] using hK)
            (Nat.cast_nonneg _) (mul_nonneg kp Rp)
          change z*(DisjointPairEnvelope.threshold n Q * (slotCap n 2:ℝ)) ≤ K^2*R^1
          rw [pow_one]; linarith only [lim]
        · have a := geo.slotPin j (by omega)
          have q : z*P ≤ K*R^(2-j) := by nlinarith only [a,zp.le]
          have b := mul_le_mul (proxy.trans geo.degree) q (mul_nonneg zp.le sp) (mul_nonneg kp Rp)
          unfold columnCap; rw [ite_eq_right eq,← sz]; nlinarith only [b]
      nlinarith only [tight,sr,mul_le_mul_of_nonneg_right k2' s0]
    exact main S W U _ _ P _ sr w0 (by positivity) u0 sp (by positivity) (Nat.cast_nonneg _)
      w (mul_le_mul_of_nonneg_right three w0) u cap g
      (by push_cast; linarith only [proxy]) q q0 qr qs
  · intro j hj q W q0 qr qs w0 w
    let S := R^(2-j)
    have sr : z ≤ S := geo.scale.trans (le_self_pow₀ R1 (by omega : 2-j ≠ 0))
    have s0 := zp.le.trans sr
    have qw : q*W ≤ H*η*S := by
      rw [split_scale (by omega : j ≤ 2) R] at w
      have b := mul_le_mul_of_nonneg_left w q0
      have h := mul_le_mul_of_nonneg_right qr (mul_nonneg kp s0)
      nlinarith only [b,h,mul_le_mul_of_nonneg_right k2 (mul_nonneg p.le s0)]
    have qD : q*D ≤ H*η := by
      nlinarith only [mul_le_mul_of_nonneg_left geo.degree q0,
        mul_le_mul_of_nonneg_left qr kp, mul_le_mul_of_nonneg_right k2 p.le]
    have prob := prom_small n j s0 hp p p' q0 w0 (ap S sr) geo.large qw qD qs
      ((geo.slotPin j hj).trans (mul_le_mul_of_nonneg_right hk s0))
    have add := shrink _ S s0 (geo.picked j hj)
    have up : 300*H^2+11 ≤ A := by
      dsimp [A]; nlinarith only [pow_le_pow_right₀ hp (by decide : 2 ≤ 3),sq_nonneg H]
    nlinarith only [prob,add,mul_le_mul_of_nonneg_right up (mul_nonneg (sq_nonneg η) s0)]
  · intro q W q0 qr w0 w
    have peak := geo.slotPin 0 (by decide)
    have peak' := geo.slotPin 1 (by decide)
    change z*((slotCap n 0 : ℝ)+1) ≤ K*R^2 at peak
    have a : z*(slotCap n 0:ℝ) ≤ K*R^2 := by nlinarith only [peak,zp.le]
    have b : z*(SquareCodegrees.constant*n^2:ℕ) ≤ K*R := by
      simp [slotCap] at peak'; push_cast
      nlinarith only [peak',zp.le,
        mul_nonneg zp.le (mul_nonneg (Nat.cast_nonneg SquareCodegrees.constant) (sq_nonneg (n:ℝ)))]
    have pin : z*((2*slotCap n 0:ℕ)*q + (SquareCodegrees.constant*n^2:ℕ)) ≤ 10*H*R := by
      push_cast at b ⊢
      have c := mul_le_mul_of_nonneg_right qr (mul_nonneg kp Rp)
      have e := mul_le_mul_of_nonneg_right a q0
      nlinarith only [e,c,b,mul_le_of_le_one_right kp p',mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sq_nonneg K) p') Rp,mul_le_mul_of_nonneg_right k2 Rp,
        mul_le_mul_of_nonneg_right hk Rp,mul_nonneg (zero_le_one.trans hp) Rp]
    have prob := (ab R geo.scale).cut 2 (by decide) _ (3*W*q^2) (by positivity) pin
    have lim := mul_le_mul w (pow_le_pow_left₀ (mul_nonneg q0 Rp) qr 2)
      (sq_nonneg _) (by positivity)
    have mm : W*q^2 ≤ K^3*η^2*R := by
      apply le_of_mul_le_mul_right (a := R^2) _ (sq_pos_of_pos (zero_lt_one.trans_le R1))
      nlinarith only [lim]
    have up : 12*K^3+1 ≤ A := by
      dsimp [A]; nlinarith only [k3,le_self_pow₀ hp (by decide : 3 ≠ 0),pow_nonneg kp 3]
    exact prob.trans (by
      nlinarith only [mm,mul_le_mul_of_nonneg_right up (mul_nonneg (sq_nonneg η) Rp)])

end NibbleBounds

end FourFiveColouring
