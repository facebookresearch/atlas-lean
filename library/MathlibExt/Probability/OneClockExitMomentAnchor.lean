/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering a tick from an anchored passage moment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, p. 36. Vadhan describes finite walk transitions. This
inverse for a held interval with an unknown physical time unit is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneClockExitMomentAnchor

/-- **Expected one-step drop per unit of physical time.** A held step contributes zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, p. 36. Vadhan uses a walk transition operator. The local
physical-rate difference is defined here. -/
def dropAt (a b : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  a*(f (i+1)-f i)+b*(f (i+1)-f (i+2))

/-- **Physical first-step equations on an absorbing interval.** Interior site
$i+1$ moves down or up with probabilities $u a_i,u b_i$ per tick of duration $u>0$;
the remaining probability holds. For the moment interpretation, assume the exit time
has finite second moment from every interior state. Then $h,m,v$ denote right-exit
probability, physical mean time and physical raw second moment. Multiplying out the
first-step equations and dividing by the tick gives the three equations below. Boundary data are
specified separately. The algebraic model also accepts unrestricted rates and any real $u$;
it describes a walk only when the tick is strictly positive and the resulting transition
probabilities are valid.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, p. 36. Vadhan represents a random walk by transition
probabilities. The physical-time interval model and its moment equations are defined here. -/
def fits (n : ℕ) (a b : ℕ → ℝ) (u : ℝ) (h m v : ℕ → ℝ) : Prop :=
  ∀ i<n,dropAt (a i) (b i) h i=0 ∧ dropAt (a i) (b i) m i=1 ∧
    dropAt (a i) (b i) v i=2*m (i+1)-u

private theorem harmonic (n : ℕ) (a b h w : ℕ → ℝ) (nz : ∀ i < n, b i ≠ 0)
    (hb : h 0 = 0 ∧ h (n + 1) = 1 ∧ h 1 ≠ 0)
    (wb : w 0 = 0 ∧ w (n + 1) = 0)
    (hz : ∀ i < n, dropAt (a i) (b i) h i = 0)
    (wz : ∀ i < n, dropAt (a i) (b i) w i = 0) :
    ∀ j ≤ n+1,w j=0 := by
  let t := w 1/h 1
  have one : w 1=t*h 1 := (div_mul_cancel₀ _ hb.2.2).symm
  have step j (bound : j ≤ n) : w j=t*h j ∧ w (j+1)=t*h (j+1) := by
    induction j with
    | zero => exact ⟨by rw [hb.1,wb.1,mul_zero],one⟩
    | succ j ih =>
      have hj : j < n := by omega
      obtain ⟨x,y⟩ := ih (by omega); refine ⟨y,?_⟩
      have A := hz j hj; have B := wz j hj; dsimp only [dropAt] at A B
      apply mul_left_cancel₀ (nz j hj); linear_combination t*A-B+(a j+b j)*y-a j*x
  have last := (step n le_rfl).2; rw [wb.2,hb.2.1,mul_one] at last
  intro j bj; by_cases eq : j=n+1
  · rw [eq,wb.2]
  · rw [(step j (by omega)).1,←last,zero_mul]

/-- **One interior raw second moment identifies the unknown tick.** Assume a strictly
increasing exit profile, nonzero right rates, the usual zero time moments at both
ends, and one starting site with nonzero physical mean. Rival fits share the exit
profile and the mean throughout. Equal second moments at that same nonzero-mean site then fix the
tick, both move rates everywhere and the entire second-moment profile. Without that anchor, changing
the tick by any amount changes the fitted second moment by a known multiple of the mean, leaving the
other records unchanged. This last identity describes a walk whenever the replacement tick is
strictly positive and the resulting transition probabilities are valid.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, p. 36. Vadhan studies finite walk transitions. The
calibration from one second-moment anchor, rather than an all-target passage table, is derived
here. -/
theorem calibrate (n o : ℕ) (a b A B h m v V : ℕ → ℝ) (u U : ℝ)
    (bo : o ≤ n + 1) (live : m o ≠ 0) (right : ∀ i < n, b i ≠ 0)
    (rise : ∀ i ≤ n, h i < h (i + 1)) (hb : h 0 = 0 ∧ h (n + 1) = 1)
    (endpts : m 0 = 0 ∧ m (n + 1) = 0 ∧ v 0 = 0 ∧ v (n + 1) = 0 ∧
      V 0 = 0 ∧ V (n + 1) = 0)
    (base : fits n a b u h m v) (alt : fits n A B U h m V) :
    ((v o=V o) ↔ u=U ∧ (∀ i<n,a i=A i ∧ b i=B i) ∧ ∀ i≤n+1,v i=V i) ∧
      ∀ t,fits n a b t h m (fun j ↦ v j+(u-t)*m j) := by
  have rates i (hi : i<n) : a i=A i ∧ b i=B i := by
    let x := h (i+1)-h i; let y := h (i+1)-h (i+2)
    let z := m (i+1)-m i; let w := m (i+1)-m (i+2)
    obtain ⟨l,k,_⟩ := base i hi; obtain ⟨L,K,_⟩ := alt i hi
    change a i*x+b i*y=0 at l; change A i*x+B i*y=0 at L
    change a i*z+b i*w=1 at k; change A i*z+B i*w=1 at K
    have det : x*w-y*z≠0 := by
      intro e; have bad : x=0 := by linear_combination b i*e-x*k+z*l
      exact (sub_pos.mpr (rise i (by omega))).ne' bad
    constructor
    · apply mul_right_cancel₀ det; linear_combination w*(l-L)-y*(k-K)
    · apply mul_right_cancel₀ det; linear_combination x*(k-K)-z*(l-L)
  let d := fun j ↦ v j-V j+(u-U)*m j
  have hp := rise 0 (Nat.zero_le _); rw [hb.1] at hp
  have dz := harmonic n a b h d right ⟨hb.1,hb.2,hp.ne'⟩
    ⟨by simp [d,endpts],by simp [d,endpts]⟩ (fun i hi ↦ (base i hi).1) (by
      intro i hi; have m0 := (base i hi).2.1; have va := (base i hi).2.2; have vb := (alt i hi).2.2
      rw [←(rates i hi).1,←(rates i hi).2] at vb; dsimp only [dropAt,d] at *
      linear_combination va-vb+(u-U)*m0)
  constructor
  · constructor
    · intro e; have t := dz o bo; dsimp only [d] at t; rw [e,sub_self,zero_add] at t
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right live)
      refine ⟨eq,rates,?_⟩; intro j hj
      have h := dz j hj; dsimp only [d] at h; rw [eq] at h; linarith
    · exact fun h ↦ h.2.2 o bo
  · intro t i hi; obtain ⟨l,k,vv⟩ := base i hi; refine ⟨l,k,?_⟩
    dsimp only [dropAt] at *; linear_combination vv+(u-t)*k

end MathlibExt.Probability.OneClockExitMomentAnchor
