/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.ExposedPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the finite deterministic schedule for the initialized retained catalogue and
certify that the mass of the graph-edge exposure event exceeds the terminal exception. -/

@[expose] public section

namespace FourFiveColouring

namespace ExposureSolution

open Finset Filter MarkedTriangleIncidence MarkedTriangleDegrees NibbleBounds NibbleStability
open MeasuredRound TrackingPath ExposureSchedule RootInitialization HistoryUnion HistoricalEnvelope
open unitInterval ExposureBridge TrackedRows MergedPalette

private theorem grow {r : I} (hr : (5 / 6 : ℝ) ≤ r) (hr' : (r : ℝ) < 1) :
    ∃ g : ℝ, 1 ≤ g ∧ ∀ᶠ n : ℕ in atTop,
      Real.sqrt n ≤ nominal r n ∧ (n : ℝ) ^ 3 ≤ g * nominal r n := by
  let s := (r : ℝ)^4*(1-r)
  have r0 : 0 < (r:ℝ) := by linarith
  have sp : 0 < s := mul_pos (pow_pos r0 _) (sub_pos.mpr hr')
  let g := 1+1/s
  have g1 : 1 ≤ g := by dsimp [g]; linarith only [div_pos (by norm_num : (0:ℝ)<1) sp]
  refine ⟨g,g1,?_⟩
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop g]
    with n hn gn
  have h0 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have rp := (palette_bounds r hr n hn).2.2.1
  have bound : (n : ℝ)^3*s ≤ nominal r n := by
    have h := mul_le_mul_of_nonneg_right rp (by positivity : 0 ≤ (n:ℝ)^2*s)
    change _ ≤ 5/2*(n:ℝ)^2*palette r n*(r:ℝ)^4*(1-r)
    dsimp [s] at h ⊢; nlinarith only [h,mul_nonneg (pow_nonneg (zero_le_one.trans h0) 3) sp.le]
  have b : (n : ℝ)^3 ≤ g*nominal r n := by
    have u := mul_le_mul_of_nonneg_left bound (zero_le_one.trans g1)
    have eq : g*((n:ℝ)^3*s) = (n:ℝ)^3+(n:ℝ)^3*s := by dsimp [g]; field_simp; ring
    rw [eq] at u; linarith only [u,mul_nonneg (pow_nonneg (zero_le_one.trans h0) 3) sp.le]
  refine ⟨(Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h0,le_self_pow₀ h0 (by decide)⟩).trans ?_,b⟩
  apply le_of_mul_le_mul_left (a := g) _ (zero_lt_one.trans_le g1)
  exact (mul_le_mul_of_nonneg_right gn (zero_le_one.trans h0)).trans
    ((show (n:ℝ)*n ≤ (n:ℝ)^3 by simpa [sq] using pow_le_pow_right₀ h0 (by decide : 2 ≤ 3)).trans b)

private theorem larger {n : ℕ} {R Q k K : ℝ} (geo : Geometry n R Q k) (hk : k ≤ K) :
    Geometry n R Q K := by
  have rp := (Real.sqrt_nonneg (n:ℝ)).trans geo.scale
  have mul := mul_le_mul_of_nonneg_right hk rp
  exact ⟨geo.large,geo.scale,geo.degree.trans mul,geo.starPin.trans mul,
    fun j h => (geo.slotPin j h).trans (mul_le_mul_of_nonneg_right hk (pow_nonneg rp _)),
    geo.overlap.trans mul,geo.duplicate.trans mul,
    fun j h => (geo.picked j h).trans (mul_le_mul_of_nonneg_right hk (pow_nonneg rp _))⟩

private theorem schedule {n m : ℕ} {R ℓ K g h f η : ℝ} (rp : 0 < R) (gp : 0 ≤ g)
    (p : 0 < η)
    (time : (m : ℝ) * η = h) (k0 : 1 ≤ K) (fp : 0 < f) (inv : 1 / f ≤ K)
    (floor : ∀ t : Fin (2 * m), f ≤ ExposureSchedule.star ℓ η t)
    (cap : (ResidualProfile.D n : ℝ) ≤ K * R) (large : 1 ≤ n) (size : (n : ℝ) ^ 3 ≤ g * R)
    (sm : K ^ 2 * η ≤ 1 / 48) :
    ∃ q : Fin (2 * m) → I, (∀ t, (q t : ℝ) * R = η / ExposureSchedule.star ℓ η t) ∧
      (∀ t, (q t : ℝ) * R ≤ K * η) ∧ (∀ t, (q t : ℝ) * ResidualProfile.D n ≤ 1 / 48) ∧
      (∑ t, (q t : ℝ)) * (n : ℝ) ^ 3 ≤ 1 + 2 * h * g / f := by
  let rate (t : Fin (2*m)) := (η / ExposureSchedule.star ℓ η t) / R
  have pos (t : Fin (2*m)) : 0 < ExposureSchedule.star ℓ η t := fp.trans_le (floor t)
  have non (t : Fin (2*m)) : 0 ≤ rate t := div_nonneg (div_nonneg p.le (pos t).le) rp.le
  have equal (t : Fin (2*m)) : rate t * R = η / ExposureSchedule.star ℓ η t :=
    div_mul_cancel₀ _ rp.ne'
  have up (t : Fin (2*m)) : rate t * R ≤ η/f := by rw [equal]; gcongr; exact floor t
  have ku (t : Fin (2*m)) : rate t * R ≤ K*η := (up t).trans (by
    simpa only [div_eq_mul_inv,one_mul,mul_comm η] using mul_le_mul_of_nonneg_right inv p.le)
  have sr (t : Fin (2*m)) : rate t * ResidualProfile.D n ≤ 1/48 := by
    have a := mul_le_mul_of_nonneg_left cap (non t)
    have b := mul_le_mul_of_nonneg_left (ku t) (zero_le_one.trans k0)
    nlinarith only [a,b,sm]
  have np : 1 ≤ n^3 := one_le_pow₀ large
  have d : 1 ≤ (ResidualProfile.D n : ℝ) := by
    have h : 1 ≤ ResidualProfile.D n := np.trans (Nat.le_mul_of_pos_left _ (by decide))
    exact_mod_cast h
  refine ⟨fun t => ⟨rate t,non t,
    (le_mul_of_one_le_right (non t) d).trans ((sr t).trans (by norm_num))⟩,
    equal,ku,sr,?_⟩
  change (∑ t, rate t)*(n:ℝ)^3 ≤ _
  rw [sum_mul]
  have unif (t : Fin (2*m)) : rate t*(n:ℝ)^3 ≤ η/f*g := by
    have a := mul_le_mul_of_nonneg_left size (non t)
    nlinarith only [a,mul_le_mul_of_nonneg_right (up t) gp]
  refine (sum_le_sum fun t _ => unif t).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,Nat.cast_ofNat]
  rw [show (2:ℝ)*m*(η/f*g)=2*((m:ℝ)*η)*g/f by ring,time]; linarith

/-- **Existence of graph-edge exposure on both windows.** Fix $5/6\leq r<1$ and $b>0$. There are
$m$ and $0\leq c<1$ with $8c^m<b$ such that, for all sufficiently large $n$, a retained
marked-triangle catalogue with $\lfloor5n/(6r)\rfloor$ colours admits deterministic rates with
$q_iD(n)\leq1/48$ and a dummy-deletion schedule $Z$ for which the following event has probability
greater than $12m(n+n^2)/n^{10}$: at each round $i$, every still-uncovered edge has available
degree $d$ satisfying $q_i d\geq2(1-c)$. The statement requires only that such a schedule exist;
the proof takes $Z_i=\varnothing$ for every $i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem input (r : I) (hr : (5 / 6 : ℝ) ≤ r) (hr' : (r : ℝ) < 1) (b : ℝ) (hb : 0 < b) :
    ExposureBridge.Input r b := by
  classical
  obtain ⟨g,g1,growN⟩ := grow hr hr'
  let U := (SquareCodegrees.constant : ℝ)*g^3
  have gp := zero_lt_one.trans_le g1
  have up : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨h,hp,dur⟩ := duration hb
  let f := Real.exp (-4*h*(8+3*U))
  have fp : 0 < f := Real.exp_pos _
  let Q := 1+2*h*g/f
  have Q1 : 1 ≤ Q := by dsimp [Q]; linarith only [div_nonneg (by positivity : 0 ≤ 2*h*g) fp.le]
  obtain ⟨k₀,k1,geoN⟩ := geometry g1 Q1
  let K := max (max 441 k₀) (max (1/f) (3*U+1))
  have minK : 441 ≤ K := (le_max_left ..).trans (le_max_left ..)
  have kK : k₀ ≤ K := (le_max_right ..).trans (le_max_left ..)
  have invK : 1/f ≤ K := (le_max_left ..).trans (le_max_right ..)
  have ky : 3*U+1 ≤ K := (le_max_right ..).trans (le_max_right ..)
  have kp : 1 ≤ K := by linarith only [minK]
  obtain ⟨A,A1,errsN⟩ := prepare minK Q1
  let C := speed K A U
  have C1 : 1 ≤ C := by
    dsimp [C,speed]; have ha := zero_le_one.trans A1; have hk := zero_le_one.trans kp
    have dp : 0 ≤ defect U := by dsimp [defect]; positivity
    nlinarith only [dp,A1,kp,sq_nonneg K]
  obtain ⟨m,η,p,half,time,lim,sm,cp,cu,budget,tubes⟩ := mesh hp fp C1 kp up dur
  refine ⟨1-η/4,m,cp,cu,budget,?_⟩
  let tol := η/g^3
  have tol0 : 0 < tol := div_pos p (pow_pos gp _)
  have big := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_ge_atTop (1/η)
  filter_upwards [InitialState.exists_regular r hr hr' tol0, growN, errsN η p (by linarith),
    big, eventually_ge_atTop 4, prob_gap (2*m)] with n init ng errN scale hn gap
  let k := palette r n
  let instLabels := NibbleSquareEnvelope.enumeration (Fin n) (Fin k)
  obtain ⟨ρ, mass₀, pos₀, top₀, graph, copy, grade, empty⟩ := init
  let B := base ρ
  let X := active ρ
  let R := nominal r n
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have R1 : 1 ≤ R := (Real.one_le_sqrt.mpr n1).trans ng.1
  have rp := zero_lt_one.trans_le R1
  let ℓ := mass₀ / R^3
  have ℓ0 : 0 ≤ ℓ := div_nonneg pos₀ (pow_nonneg rp.le _)
  have powN : (n:ℝ)^9 ≤ g^3*R^3 := by
    have eq : (n:ℝ)^9 = ((n:ℝ)^3)^3 := by ring
    rw [eq,← mul_pow]; exact pow_le_pow_left₀ (by positivity) ng.2 3
  have ul : ℓ ≤ U := (div_le_iff₀ (pow_pos rp _)).mpr (top₀.trans (by
    dsimp only [U]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left powN (Nat.cast_nonneg _)))
  have fbound (t : Fin (2*m)) : f ≤ ExposureSchedule.star ℓ η t := by
    have e := (floor_bound ℓ0 ul p.le (by linarith) (lim.trans (by norm_num)) m t (by omega)).2.1
    simpa only [f,show -4*(m:ℝ)*η = -4*h by linarith only [time]] using e
  have geo := larger (geoN n (by omega) R ng.1 ng.2) kK
  obtain ⟨q,rate,qr,sr,qs⟩ := schedule rp gp.le p time kp fp invK fbound geo.degree
    (by omega) ng.2 sm
  have hinit : Tracks B ∅ B X R ℓ η 0 η := by
    constructor
    · intro x hx _
      have ref : R*ExposureSchedule.star ℓ η 0 = R := by simp [ExposureSchedule.star,u,availability]
      rw [ref]
      have h : |deg B x - R| ≤ R / Real.sqrt (Real.sqrt (n:ℝ)) := by
        cases x with
        | inl e => exact graph e (mem_powersetCard.mp (inl_mem_disjSum.mp hx)).2
        | inr z => exact copy z.1 z.2 (mem_filter.mp (inr_mem_disjSum.mp hx)).2
      have pos : 0 < Real.sqrt (Real.sqrt (n:ℝ)) := by
        have hnPos := zero_lt_one.trans_le n1; positivity
      have zs : 1 ≤ Real.sqrt (Real.sqrt (n:ℝ))*η := (div_le_iff₀ p).mp scale
      refine h.trans ((div_le_iff₀ pos).mpr ?_)
      nlinarith only [mul_le_mul_of_nonneg_right zs rp.le]
    · intro e he j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
      · have equal : R^3*ℓ = mass₀ := by dsimp [ℓ]; field_simp
        have hi := grade e he
        change |TrackingPath.count B ∅ B e 0 - mass₀| ≤ tol*(n:ℝ)^9 at hi
        simp only [y,ite_true,y₀,availability,one_pow,mul_one,Nat.sub_zero,equal]
        refine hi.trans ((mul_le_mul_of_nonneg_left powN tol0.le).trans_eq ?_)
        dsimp [tol]; field_simp
      · have eq : stratum B ∅ B e 1 = ∅ := empty e 1 (by omega)
        simp [TrackingPath.count, eq,y,y₁,u,availability,mul_nonneg p.le (sq_nonneg R)]
      · have eq : stratum B ∅ B e 2 = ∅ := empty e 2 (by omega)
        simp [TrackingPath.count, eq,y,y₂,u,availability,mul_nonneg p.le rp.le]
  have hk := (palette_bounds r hr n hn).1
  have err := errN R geo
  have a (ω : E (Fin n) (Fin k) → Fin (2*m) → Bool) (hg : Controlled B q Q ω) :
      Exposed B q (fun _ => ∅) (1-η/4) ω := by
    apply exposed ρ B rp fp q rate fbound (fun i hi => (tubes i hi).2) ω
    exact trace B X (by simpa using hk) (active_sub ρ) (fun e he => support_active ρ he) m
      rp ℓ0 ul p half lim (by linarith only [minK]) ky Q1 A1
      (by simpa only [Fintype.card_fin] using err)
      q (by simpa only [Fintype.card_fin] using sr) rate qr ω hg hinit (fun i hi => (tubes i hi).1)
  have fail := TrackingPath.failure B (by simpa using hk) (by simp; omega) q Q1
    (by simpa only [Fintype.card_fin] using qs) (by simpa only [Fintype.card_fin] using sr)
  simp only [Fintype.card_fin] at fail
  exact ⟨ρ,B,q,fun _ => ∅,fun e he => (mem_filter.mp he).2,sr,
    gap.trans_le (mass_floor _ (weight_nonneg _ (fun i => (q i).2.1) (fun i => (q i).2.2))
      (total_weight _) _ _ a fail)⟩

end ExposureSolution

end FourFiveColouring
