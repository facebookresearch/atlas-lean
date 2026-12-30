/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.NibbleStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Propagate the four normalized uncertainties on paths already passing all measured
bounds. All old-to-new transfers use their actual receiving powers of the nominal degree. -/

@[expose] public section

namespace FourFiveColouring

namespace NibbleStability

open Finset FiniteNibble TrackedRows TrackingPath MeasuredRound MarkedTriangleIncidence
open AlternatingSquare CoordinateStar StratumAdvance ExposureSchedule

/-- **Reference trajectory indexed by grade.** At time $t$, use the zero-old reference for $j=0$,
the one-old reference for $j=1$ and the two-old reference otherwise.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def y (ℓ η : ℝ) (t j : ℕ) := if j = 0 then y₀ ℓ η t else if j = 1 then y₁ ℓ η t else y₂ ℓ η t

/-- **Tracking the normalized reference trajectory.** Use the additive tracking inequalities with
physical star centre $Rd_t$ and grade-$j$ centre $R^{3\dotminus j} y_{j,t}$, where subtraction in
the exponent is truncated at zero. Only uncovered coordinates and live roots are tested.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def Tracks {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H : Finset (E V C))
    (X : Finset (Coord V C)) (R ℓ η : ℝ) (t : ℕ) (δ : ℝ) :=
  Close B M H X R (R * ExposureSchedule.star ℓ η t) (fun j => R^(3-j) * y ℓ η t j) δ

private theorem scaled {X x u k s e f : ℝ} (hx : |X - k * x| ≤ e * s) (kh : |k| ≤ 1)
    (h : |x - s * u| ≤ f * s) : |X - s * (k * u)| ≤ (e + f) * s := by
  have sum := (abs_sub_le X (k*x) (s*(k*u))).trans (add_le_add hx
    (show |k*x-s*(k*u)| ≤ f*s by rw [show k*x-s*(k*u) = k*(x-s*u) by ring, abs_mul]
                                 exact (mul_le_of_le_one_left (abs_nonneg _) kh).trans h))
  exact sum.trans_eq (by ring)

private theorem shift {x c goal s err f : ℝ} (s₀ : 0 ≤ s) (h : |x - s * c| ≤ err)
    (d : |goal - c| ≤ f) : |x - s * goal| ≤ err + f * s := by
  have a : |s*c-s*goal| ≤ f*s := by
    rw [← mul_sub, abs_mul, abs_of_nonneg s₀, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left d s₀).trans_eq (mul_comm ..)
  exact (abs_sub_le x _ _).trans (add_le_add h a)

private theorem trans_single {x u W q s R θ δ e : ℝ} (q0 : 0 ≤ q) (s0 : 0 ≤ s)
    (rp : 0 ≤ R) (δ0 : 0 ≤ δ)
    (hθ : q * R = θ) {r : ℝ} (r0 : 0 ≤ r) (r3 : r ≤ 3)
    (h : |x - q * (r * W)| ≤ e * s) (hw : |W - (s * R) * u| ≤ δ * (s * R)) :
    |x - s * (r * θ * u)| ≤ (e + 3 * θ * δ) * s := by
  have b := mul_le_mul_of_nonneg_left hw (mul_nonneg q0 r0)
  have eq : q*(r*W)-s*(r*θ*u) = (q*r)*(W-(s*R)*u) := by rw [← hθ]; ring
  have up : |q*(r*W)-s*(r*θ*u)| ≤ 3*θ*δ*s := by
    rw [eq,abs_mul,abs_of_nonneg (mul_nonneg q0 r0)]
    have θ0 : 0 ≤ θ := hθ ▸ mul_nonneg q0 rp
    nlinarith only [b,hθ,mul_le_mul_of_nonneg_right r3 (mul_nonneg (mul_nonneg θ0 δ0) s0),
      congrArg (fun a : ℝ => r*δ*s*a) hθ]
  exact ((abs_sub_le x _ _).trans (add_le_add h up)).trans_eq (by ring)

/-- **Propagating the tracking allowance by one step.** Let $i\leq2m$, $0\leq\ell\leq U$,
$0<\eta\leq1/2$, $\eta(8+3U)\leq1/4$, and $R,q,\delta,a\geq0$. Suppose new and surviving labels
lie in the old pool, $qR=\eta/d_i\leq K\eta$, tracking holds with tolerance $\delta$, and the step
has drift tolerance $a$ at $z=\eta\beta_i$. Then the new state tracks the next reference with
tolerance $\delta+3a+3K\eta\delta+12(1+U)(8+3U)^2\eta^2$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem advance {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H N L : Finset (E V C))
    (X : Finset (Coord V C)) {R ℓ U η K q δ er : ℝ} (m i : ℕ) (time : i ≤ 2 * m)
    (hl : 0 ≤ ℓ) (ul : ℓ ≤ U) (p : 0 < η) (small : η * (8 + 3 * U) ≤ 1 / 4) (p' : η ≤ 1 / 2)
    (rp : 0 ≤ R) (δp : 0 ≤ δ) (erp : 0 ≤ er) (q0 : 0 ≤ q) (hN : N ⊆ H) (hL : L ⊆ H)
    (qR : q * R = η / ExposureSchedule.star ℓ η i) (qr : q * R ≤ K * η)
    (cl : Tracks B M H X R ℓ η i δ)
    (step : Drift B M H N L X R (η * beta ℓ η i) η q er) :
    Tracks B (M ∪ N) L X R ℓ η (i + 1) (δ + 3 * er + 3 * K * η * δ + defect U * η ^ 2) := by
  let z := η*beta ℓ η i
  let θ := η/ExposureSchedule.star ℓ η i
  let D := defect U*η^2
  have b := beta_bounds hl ul p.le (by linarith) i
  have zp : η ≤ z := le_mul_of_one_le_right p.le (by linarith only [b.1])
  have z0 := p.le.trans zp
  have z1 : z ≤ 1/4 := (mul_le_mul_of_nonneg_left b.2 p.le).trans small
  have thle : θ ≤ K*η := qR.ge.trans qr
  have extra : 0 ≤ 3*K*η*δ := by nlinarith only [mul_nonneg ((mul_nonneg q0 rp).trans qr) δp]
  have ref := reference_step hl ul p p' (small.trans (by norm_num)) m i time
  have sum (e : E V C) (j : ℕ) := recurrence B M H N L hN hL e j
  constructor
  · intro x hx hnew
    have ho : x ∉ M.biUnion (chart V C).support := fun hh => hnew (by
      obtain ⟨g,hg,hit⟩ := mem_biUnion.mp hh; exact mem_biUnion.mpr ⟨g,mem_union_left _ hg,hit⟩)
    have a := scaled (step.coordinate x hx hnew) (show |1-z+η| ≤ 1 by
      apply abs_le.mpr; constructor <;> linarith)
      (cl.coord x hx ho)
    have r : |ExposureSchedule.star ℓ η (i+1) - (1-z+η)*ExposureSchedule.star ℓ η i| ≤ D := by
      dsimp only [z,D]; convert ref.1 using 2; ring
    exact (shift rp a r).trans (by nlinarith only [mul_nonneg erp rp, mul_nonneg extra rp])
  · intro e he j hj
    let mv := fun j k => ((moved B M H N L e j k).card : ℝ)
    let Y := fun j => y ℓ η i j
    have same (j : ℕ) (hj : j ≤ 2) : |mv j 0-R^(3-j)*((1-(3-j:ℕ)*z)*Y j)| ≤ (er+δ)*R^(3-j) := by
      have h3 : ((3-j:ℕ):ℝ) ≤ 3 := by exact_mod_cast Nat.sub_le 3 j
      refine scaled (step.stay e he j hj) (abs_le.mpr ⟨?_,?_⟩) (cl.rows e (hL he) j hj)
      · nlinarith only [mul_le_mul_of_nonneg_right h3 z0,z1]
      · nlinarith only [mul_nonneg (Nat.cast_nonneg (3-j)) z0]
    have one (j : ℕ) (hj : j ≤ 1) : |mv j 1-R^(2-j)*((3-j:ℕ)*θ*Y j)| ≤ (er+3*θ*δ)*R^(2-j) := by
      apply trans_single q0 (pow_nonneg rp _) rp δp qR (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.sub_le 3 j)
        (step.single e he j hj)
      rw [← pow_succ,show 2-j+1=3-j by omega]; exact cl.rows e (hL he) j (by omega)
    have dest (j : ℕ) : TrackingPath.count B (M ∪ N) L e j = ∑ a ∈ range (j+1), mv a (j-a) := by
      dsimp only [TrackingPath.count,mv]; exact_mod_cast sum e j
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
    · rw [dest]; simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_self]
      have h := same 0 (by decide)
      change |mv 0 0 - R^3*((1-3*z)*y₀ ℓ η i)| ≤ (er+δ)*R^3 at h
      have u := shift (pow_nonneg rp 3) h ref.2.1
      simp only [Nat.sub_zero]
      refine u.trans ?_
      nlinarith only [mul_nonneg erp (pow_nonneg rp 3), mul_nonneg extra (pow_nonneg rp 3)]
    · rw [dest]; simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,Nat.sub_self]
      have a := same 1 (by decide); have b := one 0 (by decide)
      change |mv 1 0 - R^2*((1-2*z)*y₁ ℓ η i)| ≤ (er+δ)*R^2 at a
      change |mv 0 1 - R^2*(3*θ*y₀ ℓ η i)| ≤ (er+3*θ*δ)*R^2 at b
      have h := (abs_add_le (mv 1 0 - _) (mv 0 1 - _)).trans (add_le_add a b)
      have bnd : |mv 0 1+mv 1 0 - R^2*((1-2*z)*y₁ ℓ η i + 3*θ*y₀ ℓ η i)| ≤
          (er+δ)*R^2+(er+3*θ*δ)*R^2 := by
        convert h using 2; ring
      have u := shift (pow_nonneg rp 2) bnd ref.2.2.1
      change |mv 0 1+mv 1 0 - R^2*y₁ ℓ η (i+1)| ≤ _
      refine u.trans ?_
      nlinarith only [mul_nonneg erp (sq_nonneg R),mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right thle δp) (sq_nonneg R)]
    · rw [dest]; simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,Nat.sub_self]
      have a := same 2 (by decide); have b := one 1 (by decide); have c := step.double e he
      simp only [Nat.reduceSub,Nat.cast_one,Nat.cast_ofNat,pow_one,one_mul] at a b
      have hh : |mv 0 2| ≤ er*R := by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact c
      have h := (abs_add_le ..).trans (add_le_add hh ((abs_add_le ..).trans (add_le_add a b)))
      change |mv 0 2+mv 1 1+mv 2 0 - R^1*y₂ ℓ η (i+1)| ≤ _
      rw [pow_one]
      have bnd : |mv 0 2+mv 1 1+mv 2 0 - R*((1-z)*y₂ ℓ η i + 2*θ*y₁ ℓ η i)| ≤
          er*R+((er+δ)*R+(er+3*θ*δ)*R) := by
        change |mv 0 2 + (mv 2 0 - R*((1-z)*y₂ ℓ η i) + (mv 1 1 - R*(2*θ*y₁ ℓ η i)))| ≤ _ at h
        convert h using 2; ring
      have u := shift rp bnd ref.2.2.2
      refine u.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right thle δp) rp]

end NibbleStability

attribute [inherit_doc NibbleStability.y] NibbleStability.y.eq_1

end FourFiveColouring
