/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.PriceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A first-order criterion for a high-probability comparison

The first-order drift is tested at balanced quiet states. It requires no explicit collision
estimate or conditional distribution. A uniform strict margin absorbs the finite-population
errors for sufficiently large populations.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Filter Topology Occupancy Rates

variable {n : ℕ} {x y : Census n} {L : Toll} {m M B T ε : ℝ} {s : Scale}

/-- The averaged fluid change of an affine score, before introducing pending prices. -/
def fluid (q : Quotas) (x : Census n) (w : TestFn) (L : Toll) :=
  q.two x * L.two + q.three x * L.three + q.degrees x L.test - schedule w L.test

/-- An affine test touching the scaled continuation with a quadratic error bound. -/
structure Tangent (x : Census n) (g : Census n → ℝ) (B : ℝ) (L : Toll) : Prop where
  /-- Coefficients independent of pending queues are bounded. -/
  input : InputBound L B
  /-- The value at the centre is nonnegative. -/
  pos : 0 ≤ g x
  /-- The affine approximation is exact at the centre. -/
  touch : L.eval x = n*g x
  /-- A uniform quadratic error suffices at all possible quiet endpoints. -/
  error : ∀ z, z.Below x → z.Balanced → z.Quiet → n*g z ≤ L.eval z + B*(x.spent z)^2/n
  /-- Pure variables do not contribute to the test. -/
  mixed : Mixed L.test
  /-- Variables of a missing degree type have zero marginal value. -/
  supp : Supported x L.test

/-- A drift comparison at balanced quiet states below one where idling does not suffice. -/
def FirstOrder (m M B T ε : ℝ) (f g : Census n → ℝ) : Prop :=
  ∀ x, x.Balanced → x.Quiet → f x < 1 → f x < g x →
    x.Interior m M ∧ ∃ (q : Quotas) (w : TestFn) (L : Toll),
      Feasible q x w T ∧ Tangent x g B L ∧
      fluid q x w L + T*(n*g x - n*f x) ≤ -ε

private theorem adequate_exists (hm : 0 < m) (hM : 0 < M) (hB : 0 < B)
    (hT : 0 < T) (hε : 0 < ε) : ∃ s : Scale, s.Adequate m M ∧ s.B = priceBound m M B ∧
    T * (s.r * s.initial^4) < ε := by
  let E := priceBound m M B
  let D := M/(m/2)
  let A := 20+(3+13*D)/m
  let C := 1+4*E+(A+2)+1/(m/2)
  let S := 1+7*(1+fourth A D)
  let I := S+32*(A+1)
  let r := min 1 (ε/(1+T*I^4))
  have hE : 0 < E := by unfold E priceBound; positivity
  have hD : 0 < D := by unfold D; positivity
  have ha : 20 ≤ A := by unfold A; exact le_add_of_nonneg_right (by positivity)
  have hA : 0 < A := by linarith
  have hS : 1 ≤ S := by unfold S fourth; exact le_add_of_nonneg_right (by positivity)
  have hr : 0 < r := by unfold r; positivity
  have hj : r ≤ 1 := min_le_left _ _
  have ht : 0 < 1/(m/2) := by positivity
  have hu : r*(1+T*I^4) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨⟨A,E,C,D,S,r,1⟩,⟨⟨ha,hr,zero_lt_one,hD.le,?_,?_,?_,hS,?_⟩,hm,hM,?_,?_,?_⟩,rfl,?_⟩
  · change r ≤ C; unfold C; linarith
  · change 4*E ≤ C; unfold C; linarith
  · change A+2 ≤ C; unfold C; linarith
  · change 7*(1+fourth A D) ≤ S; unfold S; linarith
  · change 1 ≤ C*(m/2); rw [← div_le_iff₀ (by positivity)]; unfold C; linarith
  · change M ≤ D*(m/2); exact le_of_eq (div_mul_cancel₀ _ (by positivity : m/2 ≠ 0)).symm
  · change 3+13*D ≤ A*m; rw [← div_le_iff₀ hm]; unfold A; linarith
  · change T*(r*I^4) < ε; linarith only [hr,hu]

private theorem tangent_finish {g : Census n → ℝ} (h : Tangent y g B L) (hs : s.Valid)
    (hn : 0 < (n : ℝ)) (hn' : B / s.r ≤ n) (hx : x.Below y) (hb : x.Balanced) (hq : x.Quiet) :
    n*g x ≤ (y.priced L).eval x + s.r * (s.S+y.spent x)^4 := by
  rw [priced_eval _ hq]
  refine (h.error x hx hb hq).trans (add_le_add_right ?_ _)
  have hr := hs.pos
  have h₁ : 1 ≤ s.S + y.spent x := hs.start.trans (le_add_of_nonneg_right hx.spent_nonneg)
  have h₂ : y.spent x ≤ s.S + y.spent x := le_add_of_nonneg_left (zero_le_one.trans hs.start)
  have h₃ := (pow_le_pow_left₀ hx.spent_nonneg h₂ 2).trans
    (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 4))
  have h₄ : B/n ≤ s.r := (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact (div_le_iff₀ hr).mp hn')
  rw [mul_div_right_comm]
  exact mul_le_mul h₄ h₃ (sq_nonneg _) hr.le

-- The uniform first-order criterion implies the exact single-tick comparison.
private theorem first_order_step (hm : 0 < m) (hM : 0 < M) (hB : 0 < B) (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f g : Census n → ℝ, FirstOrder m M B T ε f g → Propagate f g := by
  obtain ⟨s,hs,hb,he⟩ := adequate_exists hm hM hB hT hε
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [Scale.propagate hs.toValid,hs.local_bounds,hn.eventually (eventually_gt_atTop 0),
    hn.eventually (eventually_ge_atTop (B/s.r))] with n hprop hlocal hpos hlarge
  intro f g h
  apply hprop f g
  intro y hy hq hf hfg
  obtain ⟨hi,q,w,L,hqf,hL,hchange⟩ := h y hy hq hf hfg
  obtain ⟨heq,hbound⟩ := hi.prices hy hq hm hM hpos hL.input
  rw [← hb] at hbound
  have hc := fun x (hx : s.Near y x) => hlocal y x (y.priced L) hi hq hx hbound heq hL.mixed
  have hy' : (y.priced L).eval y = n*g y := (priced_eval _ hq L).trans hL.touch
  refine ⟨y.priced L,hbound,hy'.symm ▸ (mul_nonneg hpos.le hL.pos),fun x hx _ => (hc x hx).1,
    fun x p hx => (hc x hx).2 p,fun _ => tangent_finish hL hs.toValid hpos hlarge,?_⟩
  apply hqf.pick (L := y.priced L) hs.toValid hq hL.mixed hL.supp
  · rw [hy']; exact mul_le_mul_of_nonneg_left hfg.le hpos.le
  · have hnet : net q y w (y.priced L) = fluid q y w L := by
      rw [net,q.price_identity heq (hi.subcritical hm hpos).1]; rfl
    rw [hnet,hy']
    linarith only [he,hchange]

/-- A finite barrier with a uniform drift margin in the fluid criterion. -/
def FluidBarrier (s : Slab) (R : ℝ) (K : ℕ) (δ : ℝ) (J : ℕ) (γ ε : ℝ)
    (m M B T η : ℝ) (n : ℕ) : Prop :=
  ∃ l : ℕ, ∃ f : ℕ → Census n → ℝ,
    (∀ i < l, FirstOrder m M B T η (f i) (f (i+1))) ∧
    (∀ x, x.Balanced → x.Quiet → Close x (point s 0) R K δ → f 0 x ≤ ε) ∧
    (∀ x, x.Balanced → x.Quiet → ε/2 ≤ f l x ∧ (f l x < 1 → Close x (point s 1) R J γ))

/-- Uniform first-order barriers with positive slack for all large populations. -/
def Smooth (s : Slab) : Prop := ∀ R : ℝ, 0 < R → ∀ J : ℕ, ∀ γ ε : ℝ, 0 < γ → 0 < ε →
    ∃ (K : ℕ) (δ m M B T η : ℝ), 0 < δ ∧ 0 < m ∧ 0 < M ∧ 0 < B ∧ 0 < T ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, FluidBarrier s R K δ J γ ε m M B T η n

-- Convert the smooth first-order criterion into a count barrier.
theorem Smooth.hasBarrier {s : Slab} (h : Smooth s) : HasBarrier s := by
  intro R hR J γ ε hγ hε
  obtain ⟨K,δ,m,M,B,T,η,hδ,hm,hM,hB,hT,hη,hb⟩ := h R hR J γ ε hγ hε
  refine ⟨K,δ,hδ,?_⟩
  filter_upwards [hb,first_order_step hm hM hB hT hη] with n hn he
  obtain ⟨l,f,hstep,hstart,hend⟩ := hn
  exact ⟨l,f,fun i hi => he _ _ (hstep i hi),hstart,hend⟩

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
