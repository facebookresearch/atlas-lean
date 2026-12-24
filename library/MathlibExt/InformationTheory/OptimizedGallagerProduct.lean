/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.GallagerExponent
public import MathlibExt.InformationTheory.MutualInformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

open scoped BigOperators ENNReal
open MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

private noncomputable def mass {A : Type*} (p : PMF A) (a : A) : ℝ :=
  (p a).toReal

-- The quantity inside the negative logarithm, extended homogeneously
-- to nonnegative input weights that need not sum to one.
private noncomputable def raw {A Y : Type*} [Fintype A] [Fintype Y]
    (W : A → PMF Y) (ρ : ℝ) (u : A → ℝ) : ℝ :=
  ∑ y, (∑ a, u a * ((W a) y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ)

private theorem raw_pos {A Y : Type*} [Fintype A] [Fintype Y]
    (p : PMF A) (W : A → PMF Y) (ρ : ℝ) : 0 < raw W ρ (mass p) :=
  sum_gallagerInner_rpow_pos p W ρ

private theorem raw_min {A Y : Type*} [Fintype A] [Fintype Y]
    {p q : PMF A} {W : A → PMF Y} {ρ : ℝ}
    (h : gallagerE0 q W ρ ≤ gallagerE0 p W ρ) :
    raw W ρ (mass p) ≤ raw W ρ (mass q) := by
  change -Real.log (raw W ρ (mass q)) ≤ -Real.log (raw W ρ (mass p)) at h
  exact (Real.log_le_log_iff (raw_pos p W ρ) (raw_pos q W ρ)).mp
    (neg_le_neg_iff.mp h)

private theorem raw_scale {A Y : Type*} [Fintype A] [Fintype Y]
    (W : A → PMF Y) (ρ : ℝ) (u : A → ℝ) (hu : ∀ a, 0 ≤ u a)
    (c : ℝ) (hc : 0 ≤ c) :
    raw W ρ (fun a => c * u a) = c ^ (1 + ρ) * raw W ρ u := by
  unfold raw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hinner : 0 ≤ ∑ a, u a * ((W a) y).toReal ^ (1 / (1 + ρ)) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hu a) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rw [← Real.mul_rpow hc hinner]
  apply congrArg (fun z : ℝ => z ^ (1 + ρ))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem raw_weighted_lower {A Y : Type*} [Fintype A] [Fintype Y]
    (W : A → PMF Y) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : PMF A)
    (hp : ∀ q : PMF A, gallagerE0 q W ρ ≤ gallagerE0 p W ρ)
    (t : A → ℝ) (ht : ∀ a, 0 ≤ t a) :
    (∑ a, t a) ^ (1 + ρ) * raw W ρ (mass p) ≤ raw W ρ t := by
  classical
  let s := ∑ a, t a
  have hs : 0 ≤ s := Finset.sum_nonneg fun a _ => ht a
  change s ^ (1 + ρ) * raw W ρ (mass p) ≤ _
  rcases hs.eq_or_lt with hz | hpos
  · rw [← hz, Real.zero_rpow (by linarith : 1 + ρ ≠ 0), zero_mul]
    exact Finset.sum_nonneg fun y _ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg (ht a) (Real.rpow_nonneg ENNReal.toReal_nonneg _)) _
  · have hnorm : (∑ a, t a / s) = 1 := by
      rw [← Finset.sum_div]
      exact div_self hpos.ne'
    let q : PMF A := PMF.ofFintype (fun a => ENNReal.ofReal (t a / s)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => div_nonneg (ht a) hpos.le),
        hnorm, ENNReal.ofReal_one])
    have hq (a : A) : mass q a = t a / s :=
      ENNReal.toReal_ofReal (div_nonneg (ht a) hpos.le)
    have hrec : t = fun a => s * mass q a := by
      funext a
      rw [hq]
      field_simp [hpos.ne']
    calc
      _ ≤ s ^ (1 + ρ) * raw W ρ (mass q) :=
        mul_le_mul_of_nonneg_left (raw_min (hp q)) (Real.rpow_nonneg hpos.le _)
      _ = raw W ρ (fun a => s * mass q a) :=
        (raw_scale W ρ (mass q) (fun _ => ENNReal.toReal_nonneg) s hpos.le).symm
      _ = raw W ρ t := congrArg (raw W ρ) hrec.symm

variable {A B Y Z : Type*} [Fintype A] [Fintype B] [Fintype Y] [Fintype Z]

private noncomputable def pairW (W : A → PMF Y) (V : B → PMF Z)
    (x : A × B) : PMF (Y × Z) := prodJoint (W x.1) (V x.2)

private noncomputable def slice (s : PMF (A × B)) (W : A → PMF Y)
    (ρ : ℝ) (y : Y) (b : B) : ℝ :=
  ∑ a, mass s (a, b) * ((W a) y).toReal ^ (1 / (1 + ρ))

private theorem split_raw (s : PMF (A × B)) (W : A → PMF Y) (V : B → PMF Z) (ρ : ℝ) :
    raw (pairW W V) ρ (mass s) = ∑ y, raw V ρ (slice s W ρ y) := by
  unfold raw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  apply congrArg (fun t : ℝ => t ^ (1 + ρ))
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [slice, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [pairW, prodJoint_apply, ENNReal.toReal_mul,
    Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  ring

omit [Fintype Y] in
private theorem slice_total (s : PMF (A × B)) (W : A → PMF Y) (ρ : ℝ) (y : Y) :
    (∑ b, slice s W ρ y b) = gallagerInner (s.map Prod.fst) W ρ y := by
  unfold slice gallagerInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, PMF.toReal_map_fst_apply]
  rfl

private theorem product_raw (p : PMF A) (q : PMF B) (W : A → PMF Y) (V : B → PMF Z)
    (ρ : ℝ) :
    raw (pairW W V) ρ (mass (prodJoint p q)) = raw W ρ (mass p) * raw V ρ (mass q) := by
  have hs (y : Y) :
      slice (prodJoint p q) W ρ y = fun b => gallagerInner p W ρ y * mass q b := by
    funext b
    unfold slice gallagerInner mass
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [prodJoint_apply, ENNReal.toReal_mul]
    ring
  rw [split_raw]
  calc
    _ = ∑ y, gallagerInner p W ρ y ^ (1 + ρ) * raw V ρ (mass q) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hs]
      exact raw_scale V ρ (mass q) (fun _ => ENNReal.toReal_nonneg) _
        (gallagerInner_nonneg p W ρ y)
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-- **Optimization of Gallager's function tensorizes.**
Fix $\rho\ge0$ and two
channels $W$ from a finite set $A$ to a finite set $Y$ and $V$ from a finite
set $B$ to a finite set $Z$, each row $W(\cdot\mid a)$ and $V(\cdot\mid b)$ a
probability law. Write $E_0(\rho,p;W)$ for
[Gallager's function](random-coding-bound-and-gallager-s-exponent/gallager-e0.md),
the finite sum with the natural logarithm. The product channel $U$ from
$A\times B$ to $Y\times Z$ has rows
$U(y,z\mid a,b)=W(y\mid a)\,V(z\mid b)$, so the two outputs are independent
conditionally on the input pair. If $p$ maximizes $E_0(\rho,\cdot\,;W)$ over
all laws on $A$ and $q$ maximizes $E_0(\rho,\cdot\,;V)$ over all laws on $B$,
then every law $s$ on $A\times B$, including a correlated one, satisfies
$E_0(\rho,s;U)\le E_0(\rho,p;W)+E_0(\rho,q;V)$, and the product law
$p\otimes q$ attains equality. Neither full support nor uniqueness of the
optimizers is required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
§22.4, p. 431, the displayed definition of $E_0$, the paragraph immediately
after it, and footnote 2. The source states tensorization, including the
optimization, for repeated uses of one DMC. The two-channel form for
possibly different finite DMCs is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem optimized_gallager_product (W : A → PMF Y) (V : B → PMF Z)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (p : PMF A) (q : PMF B)
    (hp : ∀ r : PMF A, gallagerE0 r W ρ ≤ gallagerE0 p W ρ)
    (hq : ∀ r : PMF B, gallagerE0 r V ρ ≤ gallagerE0 q V ρ) :
    let U := fun x : A × B => prodJoint (W x.1) (V x.2)
    (∀ s : PMF (A × B), gallagerE0 s U ρ ≤ gallagerE0 p W ρ + gallagerE0 q V ρ) ∧
      gallagerE0 (prodJoint p q) U ρ = gallagerE0 p W ρ + gallagerE0 q V ρ := by
  classical
  have ha := raw_pos p W ρ
  have hb := raw_pos q V ρ
  constructor
  · intro s
    have hbig : raw W ρ (mass p) * raw V ρ (mass q) ≤ raw (pairW W V) ρ (mass s) := by
      calc
        _ ≤ raw W ρ (mass (s.map Prod.fst)) * raw V ρ (mass q) :=
          mul_le_mul_of_nonneg_right (raw_min (hp _)) hb.le
        _ = ∑ y, (∑ b, slice s W ρ y b) ^ (1 + ρ) * raw V ρ (mass q) := by
          simp only [slice_total, ← Finset.sum_mul]
          rfl
        _ ≤ ∑ y, raw V ρ (slice s W ρ y) := by
          refine Finset.sum_le_sum fun y _ => raw_weighted_lower V hρ q hq _ ?_
          intro b
          exact Finset.sum_nonneg fun a _ =>
            mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ = _ := (split_raw s W V ρ).symm
    have h := Real.log_le_log (mul_pos ha hb) hbig
    rw [Real.log_mul ha.ne' hb.ne'] at h
    change -Real.log (raw (pairW W V) ρ (mass s)) ≤
      -Real.log (raw W ρ (mass p)) + -Real.log (raw V ρ (mass q))
    linarith
  · change -Real.log (raw (pairW W V) ρ (mass (prodJoint p q))) =
      -Real.log (raw W ρ (mass p)) + -Real.log (raw V ρ (mass q))
    rw [product_raw, Real.log_mul ha.ne' hb.ne']
    ring

end InformationTheory
