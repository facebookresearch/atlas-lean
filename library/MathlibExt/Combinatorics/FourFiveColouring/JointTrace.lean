/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.ChooseMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite induction on the actual no-dummy process. Coordinates may be uncovered even
when no gadget through them survives: no nonempty-star assumption is used. -/

@[expose] public section

namespace FourFiveColouring

namespace NibbleStability

open Finset FiniteNibble TrackedRows TrackingPath MeasuredRound MarkedTriangleIncidence
open AlternatingSquare CoordinateStar StratumAdvance NibbleBounds unitInterval HistoricalEnvelope

private theorem y_upper {ℓ U η : ℝ} {m i : ℕ} (hl : 0 ≤ ℓ) (ul : ℓ ≤ U) (p : 0 ≤ η) (p' : η < 1)
    (small : η * (8 + 3 * U) ≤ 1 / 2) (time : i ≤ 2 * m) (j : ℕ) : y ℓ η i j ≤ 3 * U := by
  let h := ExposureSchedule.u η i
  let a := ExposureSchedule.availability ℓ η i
  have h0 : 0 ≤ h := pow_nonneg (sub_pos.mpr p').le _
  have h1 : h ≤ 1 := pow_le_one₀ (sub_pos.mpr p').le (sub_le_self _ p)
  have bounds := ExposureSchedule.floor_bound hl ul p p' small m i time
  have a0 : 0 ≤ a := (Real.exp_pos _).le.trans bounds.1
  have a1 : a ≤ 1 := by
    have hpos : 0 < h := pow_pos (sub_pos.mpr p') _
    exact ((div_le_iff₀ hpos).mp bounds.2.2).trans ((one_mul h).le.trans h1)
  have upp (b c : ℕ) : 3*ℓ*(1-h)^b*a^c ≤ 3*U := by
    have x := pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self _ h0) (n := b)
    have y' := pow_le_one₀ a0 a1 (n := c)
    refine (mul_le_of_le_one_right (by positivity) y').trans ?_
    exact (mul_le_of_le_one_right (by positivity) x).trans
      (mul_le_mul_of_nonneg_left ul (by norm_num))
  unfold y; split
  · exact (mul_le_of_le_one_right hl (pow_le_one₀ a0 a1)).trans (by linarith)
  · split
    · simpa only [pow_one,h,a,ExposureSchedule.y₁] using upp 1 2
    · simpa only [pow_one,h,a,ExposureSchedule.y₂] using upp 2 1

private theorem enlarge {V C : Type*} [DecidableEq V] [DecidableEq C] {B M H : Finset (E V C)}
    {X : Finset (Coord V C)} {R ℓ η ε δ : ℝ} {i : ℕ} (rp : 0 ≤ R) (up : ε ≤ δ)
    (h : Tracks B M H X R ℓ η i ε) : Tracks B M H X R ℓ η i δ := by
  exact ⟨fun x hx hd => (h.coord x hx hd).trans (mul_le_mul_of_nonneg_right up rp),
    fun e he j hj => (h.rows e he j hj).trans (mul_le_mul_of_nonneg_right up (pow_nonneg rp _))⟩

/-- **Tracking a controlled table through both windows.** Use a catalogue with no more colours
than vertices, and coordinates containing all its supports and lying among graph edges and copies.
Take $R>0$, $0\leq\ell\leq U$, $0<\eta\leq1/2$, $\eta(8+3U)\leq1/4$, $K\geq\max(2,3U+1)$ and
$Q,A\geq1$. Assume the uniform error bounds, deterministic rates with $q_tD\leq1/48$ and
$q_tR=\eta/d_t\leq K\eta$, initial tolerance $\eta$, and a controlled table. If the prescribed
mesh allowance stays at most one through $2m$, then every actual state up to $2m$ tracks its
reference within that allowance.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem trace {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset (E V C)) (X : Finset (Coord V C)) (hk : Fintype.card C ≤ Fintype.card V)
    (xc : X ⊆ coords V C) (inc : ∀ e ∈ B, (chart V C).support e ⊆ X) (m : ℕ)
    {R ℓ U K Q A η : ℝ} (rp : 0 < R) (hl : 0 ≤ ℓ) (ul : ℓ ≤ U) (p : 0 < η) (p' : η ≤ 1 / 2)
    (lim : η * (8 + 3 * U) ≤ 1 / 4) (k2 : 2 ≤ K) (ky : 3 * U + 1 ≤ K) (hQ : 1 ≤ Q) (a1 : 1 ≤ A)
    (errs : Errors (Fintype.card V) R Q η K A) (q : Fin (2 * m) → I)
    (small : ∀ t, (q t : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1 / 48)
    (rate : ∀ t : Fin (2 * m), (q t : ℝ) * R = η / ExposureSchedule.star ℓ η t)
    (qr : ∀ t, (q t : ℝ) * R ≤ K * η) (ω : E V C → Fin (2 * m) → Bool) (good : Controlled B q Q ω)
    (init : Tracks B ∅ B X R ℓ η 0 η) (tubeSmall : ∀ i ≤ 2 * m, tube (speed K A U) η i ≤ 1) :
    ∀ i ≤ 2 * m, Tracks B (Old B ω i) (Pool B ω i) X R ℓ η i (tube (speed K A U) η i) := by
  classical
  let C₀ := speed K A U
  have u0 := hl.trans ul
  have ap := zero_le_one.trans a1
  have kp : 0 ≤ K := by linarith
  have dp : 0 ≤ ExposureSchedule.defect U := by dsimp [ExposureSchedule.defect]; positivity
  have cp : 0 ≤ C₀ := by dsimp [C₀,speed]; positivity
  intro i hi
  induction i with
  | zero => simpa only [Old, Pool, state, tube, pow_zero, Nat.cast_zero, mul_zero, zero_mul,
      add_zero, one_mul] using init
  | succ i ih =>
    let t : Fin (2*m) := ⟨i,by omega⟩
    let H := Pool B ω i; let M := Old B ω i; let N := New B ω i; let L := Pool B ω (i+1)
    let W := ExposureSchedule.star ℓ η i
    let d := R*W; let z := η*ExposureSchedule.beta ℓ η i
    let Y := fun j => R^(3-j)*y ℓ η i j
    let δ := tube C₀ η i
    let er := A*η^2 + 40*K^2*(η*δ+η^2)
    have δp : 0 ≤ δ := by dsimp only [δ,tube]; positivity
    have erp : 0 ≤ er := by dsimp only [er]; positivity
    have old := ih (by omega)
    have bound := ExposureSchedule.floor_bound hl ul p.le (by linarith) (lim.trans (by norm_num))
      m i (by omega)
    have wp : 0 < W := (Real.exp_pos _).trans_le bound.2.1
    have qd : (q t : ℝ)*d = η := by
      change (q t : ℝ)*(R*W) = η; rw [← mul_assoc,rate]
      exact div_mul_cancel₀ _ wp.ne'
    have zEq : (q t : ℝ)*(8*d+Y 2) = z := by
      have haz := ExposureSchedule.hazard ℓ η (by linarith) i
      change (q t : ℝ)*(8*(R*W)+R^1*ExposureSchedule.y₂ ℓ η i) = _
      rw [pow_one,show 8*(R*W)+R*ExposureSchedule.y₂ ℓ η i = R*(ExposureSchedule.beta ℓ η i*W) by
        rw [haz]; ring,← mul_assoc,rate]
      change (η/W)*(ExposureSchedule.beta ℓ η i*W) = η*ExposureSchedule.beta ℓ η i
      field_simp
    have starLim (x : Coord V C) (hx : x ∈ X) (hn : x ∉ M.biUnion (chart V C).support) :
        deg H x ≤ K*R := by
      have h := (abs_le.mp (old.coord x hx hn)).2
      have ε : δ ≤ 1 := tubeSmall i (by omega)
      change _ - R*W ≤ δ*R at h
      nlinarith only [h,mul_le_mul_of_nonneg_right ε rp.le,
        mul_le_mul_of_nonneg_left bound.2.2 rp.le,mul_le_mul_of_nonneg_right k2 rp.le]
    have rowLim (e : E V C) (he : e ∈ H) (j : ℕ) (hj : j ≤ 2) :
        TrackingPath.count B M H e j ≤ K*R^(3-j) := by
      have h := (abs_le.mp (old.rows e he j hj)).2
      have ε : δ ≤ 1 := tubeSmall i (by omega)
      change _-R^(3-j)*y ℓ η i j ≤ δ*R^(3-j) at h
      have yb := y_upper hl ul p.le (by linarith) (lim.trans (by norm_num)) (m := m) (i := i)
        (by omega) j
      nlinarith only [h,mul_le_mul_of_nonneg_right ε (pow_nonneg rp.le (3-j)),
        mul_le_mul_of_nonneg_left yb (pow_nonneg rp.le (3-j)),
        mul_le_mul_of_nonneg_right ky (pow_nonneg rp.le (3-j))]
    have sub : activate H ω i ⊆ H := by unfold activate; split <;> simp
    have ins := step_inputs (chart V C).support (system B) M H _ ∅ sub
    have v := TestTrajectory.valid B ω (fun _ => ∅) i
    have meas := drift B M H N L X R d δ η Q K A (q t) Y (by linarith) rp.le p.le δp (q t).2.1
      (qr t) qd ((small t).trans (by norm_num)) hk v.1 v.2 ins.2.1
      (fun e he => inc e (pool_subset B ω i he)) xc hQ errs old starLim rowLim
      (fun e he => good.duplicate t e (pool_subset B ω i he)) (good.overlap t) (good.picked t)
      (good.measurements t)
    rw [zEq] at meas
    have adv := advance B M H N L X m i (by omega) hl ul p lim p' rp.le δp erp (q t).2.1
      ins.1 ins.2.1 (rate t) (qr t) old meas
    apply enlarge rp.le _ adv
    refine le_trans ?_ (tube_next cp p.le i)
    change δ+3*er+3*K*η*δ+ExposureSchedule.defect U*η^2 ≤ (1+C₀*η)*δ+C₀*η^2
    dsimp only [er,C₀,speed]
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg K) p.le) δp,
      mul_nonneg (mul_nonneg ap p.le) δp,mul_nonneg (mul_nonneg dp p.le) δp,
      mul_nonneg p.le δp,mul_nonneg kp (sq_nonneg η),sq_nonneg η]

end NibbleStability

end FourFiveColouring
