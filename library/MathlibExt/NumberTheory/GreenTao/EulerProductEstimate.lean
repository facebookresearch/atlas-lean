/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Local densities and the Euler product estimate for the Green–Tao majorant

This file proves the arithmetic input of the linear forms estimate for the Goldston–Yıldırım
majorant in the proof of the Green–Tao theorem, following Section 9 of Conlon, Fox and Zhao,
*The Green–Tao theorem: an exposition*, EMS Surv. Math. Sci. 1 (2014), 257–291
(arXiv:1403.2957v2); compare Goldston and Yıldırım (2005) and Tao (2006).

For a system `L` of `m` integer linear forms in `t` variables, the `W`-tricked forms are
`θ_j(x) = W * L_j(x) + b_j` (`thetaForm`), where `W = primorial w`. For a tuple of divisors
`d : Fin m × Bool → ℕ`, `localDensity W L b d` is the proportion of residues `x mod lcm d` at
which `d (j, i) ∣ θ_j(x)` for all `j` and `i`.

* `abs_box_divisibility_sub_localDensity_le`: counting points of an integer box with the
  divisibility conditions recovers the local density up to `∑_r lcm d / S_r`.
* `sum_sqfree_localDensity_rpow_le`: the squarefree real Dirichlet series
  `∑_d ρ(d) ∏_k d_k ^ (-1 / log R)` is `O((log R) ^ K)` uniformly in `w` and `b`.
* `euler_product_dirichlet_asymptotic`: the complex series
  `∑_d ρ(d) ∏_k μ(d_k) d_k ^ (-z_k)` with `z_k = (1 - 2πiξ_k) / log R` is asymptotic to
  `(W / φ(W)) ^ m ∏_j z_{j,0} z_{j,1} / (z_{j,0} + z_{j,1})`.

The proofs use the Chinese remainder theorem to factor `localDensity` over primes, exact
counts of solutions of one or two linear congruences modulo a large prime, the Euler product of
the Riemann zeta function and its simple pole at `1`.

Note: the box estimate states its error as `∑ r, ((Finset.univ.lcm d : ℕ) : ℝ) / S r`, with the
least common multiple computed in `ℕ`.
-/

namespace MathlibExt.NumberTheory.GreenTao

open Finset Filter Topology

@[expose] public section

/-- A system of `m` integer linear forms in `t` variables, no one zero and no two proportional. -/
public def NoProportionalForms {m t : ℕ} (L : Fin m → Fin t → ℤ) : Prop :=
  (∀ j, ∃ r, L j r ≠ 0) ∧
  ∀ j₁ j₂, j₁ ≠ j₂ → ∀ c₁ c₂ : ℤ, (∀ r, c₁ * L j₁ r + c₂ * L j₂ r = 0) → c₁ = 0 ∧ c₂ = 0
/-- The `W`-tricked affine linear form `θ_j(x) = W * (∑ r, L j r * x r) + b j`. -/
public def thetaForm {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (j : Fin m) (x : Fin t → ℤ) : ℤ :=
  (W : ℤ) * (∑ r : Fin t, L j r * x r) + b j
/-- Local divisibility density on `(ZMod D)^t` where `D = lcm_{k} d k`.
For `d : Fin m × Bool → ℕ` with `∀ k, 1 ≤ d k` (so `D ≥ 1`), this is the fraction of
`x : Fin t → Fin D` satisfying `∀ k, (d k : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))`. -/
public noncomputable def localDensity {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (d : Fin m × Bool → ℕ) : ℝ :=
  let D : ℕ := Finset.univ.lcm d
  if D = 0 then 0
  else
    (((Finset.univ : Finset (Fin t → Fin D)).filter fun x =>
      ∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))).card : ℝ) /
      ((D : ℝ) ^ t)
/-- The complex exponent `(1 - 2πiξ) / log R` that the Fourier representation of the smooth
cutoff attaches to a divisor variable (Conlon–Fox–Zhao, Section 9). -/
public noncomputable def zParam (R : ℝ) (ξ : ℝ) : ℂ :=
  ((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) / (Real.log R : ℂ)

private theorem sum_range_shift_period (D : ℕ) (h : ℤ → ℝ) (hper : ∀ x, h (x + D) = h x) (c : ℤ) :
    ∑ i ∈ range D, h (c + i) = ∑ i ∈ range D, h i := by
  have step : ∀ c : ℤ, ∑ i ∈ range D, h (c + 1 + i) = ∑ i ∈ range D, h (c + i) := by
    intro c
    cases D with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h1 : h (c + 1 + (n : ℕ)) = h (c + ((0 : ℕ) : ℤ)) := by
        rw [← hper (c + ((0:ℕ):ℤ))]; congr 1; push_cast; ring
      rw [h1]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; push_cast; ring
  induction c using Int.induction_on with
  | zero => simp
  | succ k ih => rw [step, ih]
  | pred k ih => rw [← ih, ← step]; congr 1; ext i; congr 1; ring

private theorem abs_sum_range_sub_le (D : ℕ) (hD : 0 < D) (h : ℤ → ℝ) (h0 : ∀ x, 0 ≤ h x)
    (h1 : ∀ x, h x ≤ 1) (hper : ∀ x, h (x + D) = h x) (a : ℤ) (S : ℕ) :
    |∑ i ∈ range S, h (a + i) - (S : ℝ) / D * ∑ i ∈ range D, h i| ≤ D := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hA0 : 0 ≤ ∑ i ∈ range D, h i := Finset.sum_nonneg fun i _ => h0 _
  have hA1 : ∑ i ∈ range D, h i ≤ D := by
    calc ∑ i ∈ range D, h i ≤ ∑ i ∈ range D, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 _
      _ = D := by simp
  induction S using Nat.strong_induction_on with
  | _ S ih =>
    by_cases hS : S < D
    · have hs0 : 0 ≤ ∑ i ∈ range S, h (a + i) := Finset.sum_nonneg fun i _ => h0 _
      have hs1 : ∑ i ∈ range S, h (a + i) ≤ S := by
        calc ∑ i ∈ range S, h (a + i) ≤ ∑ i ∈ range S, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 _
          _ = S := by simp
      have hq0 : 0 ≤ (S : ℝ) / D * ∑ i ∈ range D, h i := by positivity
      have hq1 : (S : ℝ) / D * ∑ i ∈ range D, h i ≤ S := by
        calc (S : ℝ) / D * ∑ i ∈ range D, h i ≤ (S : ℝ) / D * D := by gcongr
          _ = S := by field_simp
      have hSD : (S : ℝ) ≤ D := by exact_mod_cast hS.le
      rw [abs_le]; constructor <;> linarith
    · rw [not_lt] at hS
      obtain ⟨S', rfl⟩ : ∃ S', S = D + S' := ⟨S - D, by omega⟩
      have hlt : S' < D + S' := by omega
      have key := ih S' hlt
      rw [Finset.sum_range_add, sum_range_shift_period D h hper a]
      have hshift : ∑ x ∈ range S', h (a + ((D + x : ℕ) : ℤ)) = ∑ x ∈ range S', h (a + x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hper (a + i)]; congr 1; push_cast; ring
      rw [hshift]
      have : (((D + S' : ℕ) : ℝ) / D) * ∑ i ∈ range D, h i
          = ∑ i ∈ range D, h i + (S' : ℝ) / D * ∑ i ∈ range D, h i := by
        push_cast; field_simp
      rw [this]
      convert key using 2
      ring

private theorem sum_Ico_eq_sum_range_int (f : ℤ → ℝ) (a : ℤ) (S : ℕ) :
    ∑ x ∈ Ico a (a + S), f x = ∑ i ∈ range S, f (a + i) := by
  have : Ico a (a + S) = (range S).image (fun i : ℕ => a + i) := by
    ext x; simp only [mem_Ico, mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(x - a).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [this, Finset.sum_image]
  intro i _ j _ hij; simpa using hij

private theorem sum_piFinset_succ {t : ℕ} {β : Type*} (s : Fin (t + 1) → Finset β)
    (f : (Fin (t + 1) → β) → ℝ) :
    ∑ x ∈ Fintype.piFinset s, f x =
      ∑ x₀ ∈ s 0, ∑ x' ∈ Fintype.piFinset (fun i : Fin t => s i.succ), f (Fin.cons x₀ x') := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (x 0, Fin.tail x)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Fintype.mem_piFinset, mem_product] at hx ⊢
    exact ⟨hx 0, fun i => hx i.succ⟩
  · intro p hp
    simp only [Fintype.mem_piFinset, mem_product] at hp ⊢
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hp.1
    · simpa using hp.2 i
  · intro x _; simp
  · intro p _; simp
  · intro x _; simp

private theorem cons_cast {t D : ℕ} (y₀ : Fin D) (y' : Fin t → Fin D) :
    (fun r => (((Fin.cons y₀ y' : Fin (t + 1) → Fin D) r : ℕ) : ℤ)) =
      Fin.cons ((y₀ : ℕ) : ℤ) (fun r => ((y' r : ℕ) : ℤ)) := by
  funext r; refine Fin.cases ?_ (fun i => ?_) r <;> simp

private theorem box_avg (D : ℕ) (hD : 0 < D) : ∀ (t : ℕ) (f : (Fin t → ℤ) → ℝ), (∀ x, 0 ≤ f x) →
    (∀ x, f x ≤ 1) → (∀ x y, (∀ r, x r ≡ y r [ZMOD D]) → f x = f y) →
    ∀ (a : Fin t → ℤ) (S : Fin t → ℕ), (∀ r, 1 ≤ S r) →
    |(∑ x ∈ Fintype.piFinset (fun r => Ico (a r) (a r + S r)), f x) / ∏ r, (S r : ℝ)
      - (∑ y : Fin t → Fin D, f (fun r => ((y r : ℕ) : ℤ))) / (D : ℝ) ^ t| ≤
        ∑ r, (D : ℝ) / S r := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  intro t
  induction t with
  | zero =>
    intro f _ _ hper a S _
    have : ∀ x y : Fin 0 → ℤ, f x = f y := fun x y => by congr 1; funext r; exact r.elim0
    simp [this _ (fun r => r.elim0)]
  | succ t ih =>
    intro f hf0 hf1 hper a S hS
    set E' : ℝ := ∑ r : Fin t, (D : ℝ) / S r.succ with hE'
    -- inner averages
    set g : ℤ → ℝ := fun x₀ => (∑ y' : Fin t → Fin D, f (Fin.cons x₀ (fun r => ((y' r : ℕ) : ℤ))))
        / (D : ℝ) ^ t
      with hg
    have hS0 : (1 : ℝ) ≤ S 0 := by exact_mod_cast hS 0
    have hprodS' : 0 < ∏ r : Fin t, (S r.succ : ℝ) :=
      Finset.prod_pos fun r _ => by have := hS r.succ; positivity
    have hinner : ∀ x₀ : ℤ,
        |(∑ x' ∈ Fintype.piFinset (fun r : Fin t => Ico (a r.succ) (a r.succ + S r.succ)),
            f (Fin.cons x₀ x')) / ∏ r : Fin t, (S r.succ : ℝ) - g x₀| ≤ E' := by
      intro x₀
      have := ih (fun x' => f (Fin.cons x₀ x')) (fun x' => hf0 _) (fun x' => hf1 _)
        (fun x y hxy => hper _ _ (fun r => by
          refine Fin.cases ?_ (fun i => ?_) r
          · simp
          · simpa using hxy i)) (fun r => a r.succ) (fun r => S r.succ) (fun r => hS r.succ)
      simpa [hg, hE'] using this
    have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (Finset.sum_nonneg fun _ _ => hf0 _)
        (by positivity)
    have hg1 : ∀ x, g x ≤ 1 := by
      intro x
      rw [hg, div_le_one (by positivity)]
      calc ∑ y' : Fin t → Fin D, f (Fin.cons x (fun r => ((y' r : ℕ) : ℤ)))
          ≤ ∑ y' : Fin t → Fin D, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hf1 _
        _ = (D : ℝ) ^ t := by simp
    have hgper : ∀ x, g (x + D) = g x := by
      intro x; simp only [hg]; congr 1
      refine Finset.sum_congr rfl fun y' _ => hper _ _ (fun r => ?_)
      refine Fin.cases ?_ (fun i => ?_) r
      · simp [Int.ModEq]
      · simp
    have h1d := abs_sum_range_sub_le D hD g hg0 hg1 hgper (a 0) (S 0)
    -- the full periodic average
    have hfull : (∑ y : Fin (t + 1) → Fin D, f (fun r => ((y r : ℕ) : ℤ))) / (D : ℝ) ^ (t + 1)
        = (1 / (D : ℝ)) * ∑ i ∈ range D, g i := by
      have e1 : (∑ y : Fin (t + 1) → Fin D, f (fun r => ((y r : ℕ) : ℤ))) =
          ∑ y₀ : Fin D, ∑ y' : Fin t → Fin D, f
              (Fin.cons ((y₀ : ℕ) : ℤ) (fun r => ((y' r : ℕ) : ℤ))) := by
        rw [← Fintype.piFinset_univ, sum_piFinset_succ]
        simp only [Fintype.piFinset_univ]
        refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [cons_cast]
      rw [e1, ← Fin.sum_univ_eq_sum_range (fun i => g i), Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y₀ _ => ?_
      simp only [hg]; rw [pow_succ]; field_simp
    have hsplit : (∑ x ∈ Fintype.piFinset (fun r => Ico (a r) (a r + S r)), f x) / ∏ r, (S r : ℝ)
        = (1 / (S 0 : ℝ)) * ∑ i ∈ range (S 0), ((∑ x' ∈ Fintype.piFinset
            (fun r : Fin t => Ico (a r.succ) (a r.succ + S r.succ)), f (Fin.cons (a 0 + i) x')) /
              ∏ r : Fin t, (S r.succ : ℝ)) := by
      rw [sum_piFinset_succ, Fin.prod_univ_succ]
      rw [sum_Ico_eq_sum_range_int (fun x₀ => ∑ x' ∈ Fintype.piFinset
            (fun r : Fin t => Ico (a r.succ) (a r.succ + S r.succ)), f (Fin.cons x₀ x')),
        ← Finset.sum_div]
      field_simp
    rw [hsplit, hfull, Fin.sum_univ_succ]
    have hA : |(1 / (S 0 : ℝ)) * ∑ i ∈ range (S 0), ((∑ x' ∈ Fintype.piFinset
            (fun r : Fin t => Ico (a r.succ) (a r.succ + S r.succ)), f (Fin.cons (a 0 + i) x')) /
              ∏ r : Fin t, (S r.succ : ℝ)) - (1 / (S 0 : ℝ)) * ∑ i ∈ range (S 0), g (a 0 + i)| ≤
                  E' := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
      calc 1 / (S 0 : ℝ) * |∑ i ∈ range (S 0), _| ≤ 1 / (S 0 : ℝ) * ∑ i ∈ range (S 0), E' := by
            gcongr
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hinner _)
        _ = E' := by simp; field_simp
    have hB : |(1 / (S 0 : ℝ)) * ∑ i ∈ range (S 0), g (a 0 + i) -
        (1 / (D : ℝ)) * ∑ i ∈ range D, g i|
        ≤ (D : ℝ) / S 0 := by
      have : (1 / (S 0 : ℝ)) * ∑ i ∈ range (S 0), g (a 0 + i) - (1 / (D : ℝ)) * ∑ i ∈ range D, g i
          = (1 / (S 0 : ℝ)) *
              (∑ i ∈ range (S 0), g (a 0 + i) - (S 0 : ℝ) / D * ∑ i ∈ range D, g i) := by
        field_simp
      rw [this, abs_mul, abs_of_pos (by positivity), div_eq_mul_one_div (D : ℝ), mul_comm (D : ℝ)]
      gcongr
    calc _ ≤ |(1 / (S 0 : ℝ)) * ∑ i ∈ range (S 0), ((∑ x' ∈ Fintype.piFinset
            (fun r : Fin t => Ico (a r.succ) (a r.succ + S r.succ)), f (Fin.cons (a 0 + i) x')) /
              ∏ r : Fin t, (S r.succ : ℝ)) - (1 / (S 0 : ℝ)) * ∑ i ∈ range (S 0), g (a 0 + i)|
          + |(1 / (S 0 : ℝ)) * ∑ i ∈ range (S 0), g (a 0 + i) -
            (1 / (D : ℝ)) * ∑ i ∈ range D, g i| :=
          abs_sub_le _ _ _
      _ ≤ E' + (D : ℝ) / S 0 := add_le_add hA hB
      _ = _ := by rw [hE']; ring

private theorem thetaForm_sub {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (j : Fin m)
    (x y : Fin t → ℤ) :
    thetaForm W L b j x - thetaForm W L b j y = (W : ℤ) * ∑ r, L j r * (x r - y r) := by
  unfold thetaForm; simp only [mul_sub, Finset.sum_sub_distrib]; ring

private theorem dvd_thetaForm_iff_of_modEq {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (j : Fin m)
    {n e : ℤ} (he : e ∣ n) {x y : Fin t → ℤ} (h : ∀ r, x r ≡ y r [ZMOD n]) :
    e ∣ thetaForm W L b j x ↔ e ∣ thetaForm W L b j y := by
  have hd : e ∣ thetaForm W L b j x - thetaForm W L b j y := by
    rw [thetaForm_sub]
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right ?_ _) _
    exact he.trans (Int.ModEq.dvd (h r).symm)
  constructor
  · intro hx; have := dvd_sub hx hd; simpa using this
  · intro hy; have := dvd_add hy hd; simpa using this

private theorem localDensity_eq {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (d : Fin m × Bool → ℕ)
    {D : ℕ} (hD : Finset.univ.lcm d = D) (hD0 : D ≠ 0) :
    localDensity W L b d = (((Finset.univ : Finset (Fin t → Fin D)).filter fun x =>
      ∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))).card : ℝ) /
      ((D : ℝ) ^ t) := by
  subst hD; simp [localDensity, hD0]

private theorem lcm_ne_zero_of_one_le {m : ℕ} {d : Fin m × Bool → ℕ} (hd : ∀ k, 1 ≤ d k) :
    Finset.univ.lcm d ≠ 0 := by
  rw [Ne, Finset.lcm_eq_zero_iff]; rintro ⟨k, -, hk⟩; have := hd k; omega

/-- **Box-to-local-density approximation** (Conlon–Fox–Zhao, p. 20, Eq. (28) to (29)).
The proportion of points of an integer box `∏ r, [a r, a r + S r)` at which every
`d k` divides the corresponding `W`-tricked form differs from the local density by at most
`∑ r, D / S r`, where `D = lcm_k d k` is the period of the divisibility conditions.

The box sides must be positive (`∀ r, 1 ≤ S r`) and the divisors positive (`∀ k, 1 ≤ d k`), so
that `D ≥ 1`. Without the second hypothesis the statement would be false in general:
`localDensity` returns `0` by convention when `lcm d = 0`. -/
public theorem abs_box_divisibility_sub_localDensity_le {m t : ℕ}
    (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (a : Fin t → ℤ) (S : Fin t → ℕ) (hS : ∀ r, 1 ≤ S r)
    (d : Fin m × Bool → ℕ) (hd : ∀ k, 1 ≤ d k) :
    |(((Fintype.piFinset (fun r : Fin t => Finset.Ico (a r) (a r + (S r : ℤ)))).filter
        fun x => ∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 x).card : ℝ) /
        (∏ r : Fin t, (S r : ℝ))
      - localDensity W L b d|
      ≤ ∑ r : Fin t, (((Finset.univ.lcm d : ℕ) : ℝ) / (S r : ℝ)) := by
  classical
  set D := Finset.univ.lcm d with hDdef
  have hD0 : D ≠ 0 := lcm_ne_zero_of_one_le hd
  rw [localDensity_eq W L b d hDdef.symm hD0]
  set f : (Fin t → ℤ) → ℝ := fun x => if (∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 x)
      then 1 else 0
    with hf
  have hper : ∀ x y : Fin t → ℤ, (∀ r, x r ≡ y r [ZMOD D]) → f x = f y := by
    intro x y hxy
    have : (∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 x) ↔
        (∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 y) :=
      forall_congr' fun k => dvd_thetaForm_iff_of_modEq W L b k.1
        (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_univ k))) hxy
    simp only [hf, this]
  have key := box_avg D (Nat.pos_of_ne_zero hD0) t f
      (fun x => by simp only [hf]; split_ifs <;> norm_num)
    (fun x => by simp only [hf]; split_ifs <;> norm_num) hper a S hS
  have e1 : (((Fintype.piFinset (fun r : Fin t => Finset.Ico (a r) (a r + (S r : ℤ)))).filter
        fun x => ∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 x).card : ℝ) =
      ∑ x ∈ Fintype.piFinset (fun r => Ico (a r) (a r + S r)), f x := by
    simp only [hf]; rw [Finset.sum_boole]
  have e2 : (((Finset.univ : Finset (Fin t → Fin D)).filter fun x =>
      ∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))).card : ℝ) =
      ∑ y : Fin t → Fin D, f (fun r => ((y r : ℕ) : ℤ)) := by
    simp only [hf]; rw [Finset.sum_boole]
  rw [e1, e2]; exact key

private theorem natModEq_cast {n a b : ℕ} (h : a ≡ b [MOD n]) : (a : ℤ) ≡ b [ZMOD n] := by
  unfold Nat.ModEq at h; unfold Int.ModEq; rw [← Int.natCast_mod, ← Int.natCast_mod, h]

private theorem lcm_mul_of_coprime {m : ℕ} (d d' : Fin m × Bool → ℕ)
    (h : Nat.Coprime (univ.lcm d) (univ.lcm d')) :
    univ.lcm (d * d') = univ.lcm d * univ.lcm d' := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun k _ => Nat.mul_dvd_mul (Finset.dvd_lcm (mem_univ k))
      (Finset.dvd_lcm (mem_univ k))
  · refine h.mul_dvd_of_dvd_of_dvd (Finset.lcm_dvd fun k _ => ?_) (Finset.lcm_dvd fun k _ => ?_)
    · exact (Dvd.intro _ rfl).trans (Finset.dvd_lcm (s := univ) (f := d * d') (mem_univ k))
    · exact (Dvd.intro_left _ rfl).trans (Finset.dvd_lcm (s := univ) (f := d * d') (mem_univ k))

/-- CRT: the solution counts multiply over coprime moduli. -/
private theorem card_filter_mul {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (d d' : Fin m × Bool → ℕ) {D D' : ℕ} (hD : 0 < D) (hD' : 0 < D') (hco : Nat.Coprime D D')
    (hdD : ∀ k, d k ∣ D) (hdD' : ∀ k, d' k ∣ D') :
    ((univ : Finset (Fin t → Fin (D * D'))).filter fun x =>
        ∀ k : Fin m × Bool, ((d * d') k : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))).card =
      ((univ : Finset (Fin t → Fin D)).filter fun x =>
        ∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))).card *
      ((univ : Finset (Fin t → Fin D')).filter fun x =>
        ∀ k : Fin m × Bool, (d' k : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))).card := by
  classical
  rw [← Finset.card_product]
  have hDD : 0 < D * D' := Nat.mul_pos hD hD'
  refine Finset.card_nbij' (fun x => ((fun r => ⟨(x r : ℕ) % D, Nat.mod_lt _ hD⟩ : Fin t → Fin D),
      (fun r => ⟨(x r : ℕ) % D', Nat.mod_lt _ hD'⟩ : Fin t → Fin D')))
    (fun p => fun r => ⟨(Nat.chineseRemainder hco (p.1 r) (p.2 r) : ℕ),
      Nat.chineseRemainder_lt_mul hco _ _ hD.ne' hD'.ne'⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, coe_product, Set.mem_prod] at hx ⊢
    constructor
    · intro k
      have hmod : ∀ r, (((x r : ℕ) % D : ℕ) : ℤ) ≡ ((x r : ℕ) : ℤ) [ZMOD (D : ℤ)] :=
        fun r => natModEq_cast (Nat.mod_modEq _ _)
      rw [dvd_thetaForm_iff_of_modEq W L b k.1 (Int.natCast_dvd_natCast.mpr (hdD k)) hmod]
      exact (Int.natCast_dvd_natCast.mpr (Dvd.intro _ rfl)).trans (hx k)
    · intro k
      have hmod : ∀ r, (((x r : ℕ) % D' : ℕ) : ℤ) ≡ ((x r : ℕ) : ℤ) [ZMOD (D' : ℤ)] :=
        fun r => natModEq_cast (Nat.mod_modEq _ _)
      rw [dvd_thetaForm_iff_of_modEq W L b k.1 (Int.natCast_dvd_natCast.mpr (hdD' k)) hmod]
      exact (Int.natCast_dvd_natCast.mpr (Dvd.intro_left _ rfl)).trans (hx k)
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, coe_product, Set.mem_prod] at hp ⊢
    intro k
    have h1 : ∀ r, ((Nat.chineseRemainder hco (p.1 r) (p.2 r) : ℕ) : ℤ) ≡ ((p.1 r : ℕ) : ℤ)
        [ZMOD (D : ℤ)] :=
      fun r => natModEq_cast (Nat.chineseRemainder hco (p.1 r) (p.2 r)).2.1
    have h2 : ∀ r, ((Nat.chineseRemainder hco (p.1 r) (p.2 r) : ℕ) : ℤ) ≡ ((p.2 r : ℕ) : ℤ)
        [ZMOD (D' : ℤ)] :=
      fun r => natModEq_cast (Nat.chineseRemainder hco (p.1 r) (p.2 r)).2.2
    have hcop : IsCoprime ((d k : ℕ) : ℤ) ((d' k : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((hco.coprime_dvd_left (hdD k)).coprime_dvd_right (hdD' k))
    simp only [Pi.mul_apply, Nat.cast_mul]
    refine hcop.mul_dvd ?_ ?_
    · rw [dvd_thetaForm_iff_of_modEq W L b k.1 (Int.natCast_dvd_natCast.mpr (hdD k)) h1]
      exact hp.1 k
    · rw [dvd_thetaForm_iff_of_modEq W L b k.1 (Int.natCast_dvd_natCast.mpr (hdD' k)) h2]
      exact hp.2 k
  · intro x _
    funext r
    apply Fin.ext
    simp only
    refine Nat.ModEq.eq_of_lt_of_lt ?_ (Nat.chineseRemainder_lt_mul hco _ _ hD.ne' hD'.ne') (x r).2
    exact (Nat.chineseRemainder_modEq_unique hco (Nat.mod_modEq _ _).symm
        (Nat.mod_modEq _ _).symm).symm
  · intro p _
    ext r
    · simp only
      have := (Nat.chineseRemainder hco (p.1 r) (p.2 r)).2.1
      rw [Nat.ModEq] at this; rw [this, Nat.mod_eq_of_lt (p.1 r).2]
    · simp only
      have := (Nat.chineseRemainder hco (p.1 r) (p.2 r)).2.2
      rw [Nat.ModEq] at this; rw [this, Nat.mod_eq_of_lt (p.2 r).2]

private theorem localDensity_mul {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (d d' : Fin m × Bool → ℕ) (hd : ∀ k, 1 ≤ d k) (hd' : ∀ k, 1 ≤ d' k)
    (hco : Nat.Coprime (univ.lcm d) (univ.lcm d')) :
    localDensity W L b (d * d') = localDensity W L b d * localDensity W L b d' := by
  have h0 := lcm_ne_zero_of_one_le hd
  have h0' := lcm_ne_zero_of_one_le hd'
  rw [localDensity_eq W L b (d * d') (lcm_mul_of_coprime d d' hco) (Nat.mul_ne_zero h0 h0'),
    localDensity_eq W L b d rfl h0, localDensity_eq W L b d' rfl h0',
    card_filter_mul W L b d d' (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h0') hco
      (fun k => Finset.dvd_lcm (mem_univ k)) (fun k => Finset.dvd_lcm (mem_univ k))]
  push_cast; rw [mul_pow]; field_simp

private theorem sum_divisors_pi_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (Φ : (ι → ℕ) → R) {N N' : ℕ} (hN : N ≠ 0) (hN' : N' ≠ 0) (hco : Nat.Coprime N N')
    (hΦ : ∀ d ∈ Fintype.piFinset (fun _ : ι => N.divisors),
      ∀ d' ∈ Fintype.piFinset (fun _ : ι => N'.divisors), Φ (d * d') = Φ d * Φ d') :
    ∑ d ∈ Fintype.piFinset (fun _ : ι => (N * N').divisors), Φ d =
      (∑ d ∈ Fintype.piFinset (fun _ : ι => N.divisors), Φ d) *
        (∑ d ∈ Fintype.piFinset (fun _ : ι => N'.divisors), Φ d) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 * p.2)
      (fun d => (fun k => Nat.gcd (d k) N, fun k => Nat.gcd (d k) N'))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset, Nat.mem_divisors] at hp ⊢
    intro k
    exact ⟨Nat.mul_dvd_mul (hp.1 k).1 (hp.2 k).1, Nat.mul_ne_zero hN hN'⟩
  · intro d hd
    simp only [mem_product, Fintype.mem_piFinset, Nat.mem_divisors] at hd ⊢
    exact ⟨fun k => ⟨Nat.gcd_dvd_right _ _, hN⟩, fun k => ⟨Nat.gcd_dvd_right _ _, hN'⟩⟩
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset, Nat.mem_divisors] at hp
    ext k
    · simp only [Pi.mul_apply]
      rw [Nat.Coprime.gcd_mul_right_cancel _ ((hco.symm.coprime_dvd_left (hp.2 k).1))]
      exact Nat.gcd_eq_left (hp.1 k).1
    · simp only [Pi.mul_apply]
      rw [Nat.Coprime.gcd_mul_left_cancel _ ((hco.coprime_dvd_left (hp.1 k).1))]
      exact Nat.gcd_eq_left (hp.2 k).1
  · intro d hd
    simp only [Fintype.mem_piFinset, Nat.mem_divisors] at hd
    funext k
    simp only [Pi.mul_apply]
    rw [← Nat.Coprime.gcd_mul _ hco, Nat.gcd_eq_left (hd k).1]
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset, Nat.mem_divisors] at hp
    exact (hΦ p.1 (by simpa [Nat.mem_divisors] using fun k => ⟨(hp.1 k).1, hN⟩)
      p.2 (by simpa [Nat.mem_divisors] using fun k => ⟨(hp.2 k).1, hN'⟩)).symm

private theorem sum_divisors_pi_prod_primes {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R]
    (Φ : (ι → ℕ) → R) (hΦ1 : Φ 1 = 1)
    (hΦ : ∀ N N' : ℕ, N ≠ 0 → N' ≠ 0 → Nat.Coprime N N' →
      ∀ d ∈ Fintype.piFinset (fun _ : ι => N.divisors),
      ∀ d' ∈ Fintype.piFinset (fun _ : ι => N'.divisors), Φ (d * d') = Φ d * Φ d')
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ d ∈ Fintype.piFinset (fun _ : ι => (∏ p ∈ P, p).divisors), Φ d =
      ∏ p ∈ P, ∑ d ∈ Fintype.piFinset (fun _ : ι => p.divisors), Φ d := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [prod_empty, Nat.divisors_one]
    rw [show (Fintype.piFinset fun _ : ι => ({1} : Finset ℕ)) = {1} from by
      ext d; simp [funext_iff]]
    simp [hΦ1]
  | insert q P hq ih =>
    have hqP : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hqpr : q.Prime := hP q (mem_insert_self _ _)
    rw [prod_insert hq, prod_insert hq, ← ih hqP]
    have hne : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hqP p hp).ne_zero
    have hco : Nat.Coprime q (∏ p ∈ P, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hqpr (hqP p hp)).mpr (fun h => hq (h ▸ hp))
    exact sum_divisors_pi_mul Φ hqpr.ne_zero hne hco (hΦ _ _ hqpr.ne_zero hne hco)

private theorem localDensity_one {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) :
    localDensity W L b 1 = 1 := by
  have h1 : Finset.univ.lcm (1 : Fin m × Bool → ℕ) = 1 := by
    apply Nat.dvd_one.mp; exact Finset.lcm_dvd fun k _ => by simp
  rw [localDensity_eq W L b 1 h1 one_ne_zero]
  simp

/-- The tuple with entry `p` where `e` is true and `1` elsewhere. -/
private def iotaP (p : ℕ) {m : ℕ} (e : Fin m × Bool → Bool) : Fin m × Bool → ℕ :=
  fun k => if e k then p else 1

private theorem iotaP_false (p : ℕ) {m : ℕ} : iotaP p (fun _ : Fin m × Bool => false) = 1 := by
  funext k; simp [iotaP]

private theorem localDensity_iotaP {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) {p : ℕ}
    (hp : p.Prime)
    (e : Fin m × Bool → Bool) :
    localDensity W L b (iotaP p e) =
      (((univ : Finset (Fin t → Fin p)).filter fun x =>
        ∀ k : Fin m × Bool, e k = true →
          (p : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))).card : ℝ) /
        (p : ℝ) ^ t := by
  classical
  by_cases he : ∃ k, e k = true
  · obtain ⟨k₀, hk₀⟩ := he
    have hlcm : univ.lcm (iotaP p e) = p := by
      apply Nat.dvd_antisymm
      · exact Finset.lcm_dvd fun k _ => by unfold iotaP; split_ifs <;> simp
      · have := Finset.dvd_lcm (s := univ) (f := iotaP p e) (mem_univ k₀)
        simpa [iotaP, hk₀] using this
    rw [localDensity_eq W L b _ hlcm hp.ne_zero]
    congr 3
    refine Finset.filter_congr fun x _ => forall_congr' fun k => ?_
    unfold iotaP; cases e k <;> simp
  · push Not at he
    have he' : e = fun _ => false := funext fun k => by simpa using he k
    subst he'
    rw [iotaP_false, localDensity_one]
    have : (p : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    simp [this]

private theorem cast_thetaForm {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (p : ℕ)
    (j : Fin m)
    (x : Fin t → ℤ) :
    ((thetaForm W L b j x : ℤ) : ZMod p) =
      (W : ZMod p) * ∑ r, (L j r : ZMod p) * (x r : ZMod p) + (b j : ZMod p) := by
  unfold thetaForm; push_cast; rfl

private theorem card_le_of_agree {t p : ℕ} (R : Finset (Fin t)) (A : Finset (Fin t → Fin p))
    (h : ∀ x ∈ A, ∀ y ∈ A, (∀ r ∉ R, x r = y r) → x = y) : A.card ≤ p ^ (t - R.card) := by
  classical
  have hc : Fintype.card ({r // r ∉ R} → Fin p) = p ^ (t - R.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_fin]
  rw [← hc, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun x => fun r : {r // r ∉ R} => x r.1)
    (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  intro x hx y hy hxy
  exact h x hx y hy fun r hr => congrFun hxy ⟨r, hr⟩

private theorem fin_eq_of_cast_eq {p : ℕ} {a c : Fin p}
    (h : (((a : ℕ) : ℤ) : ZMod p) = (((c : ℕ) : ℤ) : ZMod p)) : a = c := by
  apply Fin.ext
  have h' : ((a : ℕ) : ZMod p) = ((c : ℕ) : ZMod p) := by exact_mod_cast h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt c.2] at h'

/-- Each fiber of a nondegenerate affine form has at most `p ^ (t - 1)` points. -/
private theorem card_fiber_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) {p : ℕ}
    [Fact p.Prime] (hW : ¬ p ∣ W) (j : Fin m) (r₀ : Fin t) (hL : ¬ (p : ℤ) ∣ L j r₀)
    (c : ZMod p) :
    ((univ : Finset (Fin t → Fin p)).filter fun x =>
      ((thetaForm W L b j (fun r => (x r : ℤ)) : ℤ) : ZMod p) = c).card ≤ p ^ (t - 1) := by
  classical
  have hWz : (W : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hLz : (L j r₀ : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := card_le_of_agree (p := p) {r₀}
    ((univ : Finset (Fin t → Fin p)).filter fun x =>
      ((thetaForm W L b j (fun r => (x r : ℤ)) : ℤ) : ZMod p) = c) ?_
  · simpa using this
  intro x hx y hy hxy
  simp only [mem_filter, mem_univ, true_and] at hx hy
  have hdiff := congrArg (fun z : ℤ => (z : ZMod p))
      (thetaForm_sub W L b j (fun r => (x r : ℤ)) (fun r => (y r : ℤ)))
  simp only [Int.cast_sub, hx, hy, sub_self] at hdiff
  push_cast at hdiff
  rw [Finset.sum_eq_single r₀] at hdiff
  · have h0 : ((((x r₀ : ℕ) : ℤ) : ZMod p) - (((y r₀ : ℕ) : ℤ) : ZMod p)) = 0 := by
      have := hdiff.symm
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hWz
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hLz
        · simpa using h
    have hx0 : x r₀ = y r₀ := fin_eq_of_cast_eq (sub_eq_zero.mp h0)
    funext r
    by_cases hr : r = r₀
    · subst hr; exact hx0
    · exact hxy r (by simpa using hr)
  · intro r _ hr
    rw [hxy r (by simpa using hr), sub_self, mul_zero]
  · intro h; exact absurd (mem_univ r₀) h

/-- A nondegenerate affine form vanishes mod `p` at exactly `p ^ (t - 1)` points. -/
private theorem card_zero_eq {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) {p : ℕ}
    [hp : Fact p.Prime] (hW : ¬ p ∣ W) (j : Fin m) (r₀ : Fin t) (hL : ¬ (p : ℤ) ∣ L j r₀) :
    ((univ : Finset (Fin t → Fin p)).filter fun x =>
      (p : ℤ) ∣ thetaForm W L b j (fun r => (x r : ℤ))).card = p ^ (t - 1) := by
  classical
  have ht : 1 ≤ t := Fin.pos_iff_nonempty.mpr ⟨r₀⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin t → Fin p)))
    (t := (univ : Finset (ZMod p)))
    (f := fun x => ((thetaForm W L b j (fun r => (x r : ℤ)) : ℤ) : ZMod p)) (fun _ _ => mem_univ _)
  have htot : ∑ c : ZMod p, p ^ (t - 1) = (univ : Finset (Fin t → Fin p)).card := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul, ← pow_succ']
    congr 1; omega
  rw [hsum] at htot
  have hall := (Finset.sum_eq_sum_iff_of_le (s := (univ : Finset (ZMod p)))
    (fun c _ => card_fiber_le W L b hW j r₀ hL c)).mp htot.symm
  have h0 := hall 0 (mem_univ _)
  rw [← h0]
  congr 1
  refine Finset.filter_congr fun x _ => ?_
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Two forms with a nonvanishing `2 × 2` minor mod `p` vanish together at
`≤ p ^ (t - 2)` points. -/
private theorem card_two_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) {p : ℕ}
    [Fact p.Prime] (hW : ¬ p ∣ W) (j₁ j₂ : Fin m) (r₁ r₂ : Fin t)
    (hM : ¬ (p : ℤ) ∣ (L j₁ r₁ * L j₂ r₂ - L j₁ r₂ * L j₂ r₁)) :
    ((univ : Finset (Fin t → Fin p)).filter fun x =>
      (p : ℤ) ∣ thetaForm W L b j₁ (fun r => (x r : ℤ)) ∧
        (p : ℤ) ∣ thetaForm W L b j₂ (fun r => (x r : ℤ))).card ≤ p ^ (t - 2) := by
  classical
  have hr : r₁ ≠ r₂ := by
    rintro rfl; apply hM; simp
  have hWz : (W : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hMz : ((L j₁ r₁ : ZMod p) * (L j₂ r₂ : ZMod p) -
      (L j₁ r₂ : ZMod p) * (L j₂ r₁ : ZMod p)) ≠ 0 := by
    have : ((L j₁ r₁ * L j₂ r₂ - L j₁ r₂ * L j₂ r₁ : ℤ) : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at this; exact this
  have := card_le_of_agree (p := p) {r₁, r₂}
    ((univ : Finset (Fin t → Fin p)).filter fun x =>
      (p : ℤ) ∣ thetaForm W L b j₁ (fun r => (x r : ℤ)) ∧
        (p : ℤ) ∣ thetaForm W L b j₂ (fun r => (x r : ℤ))) ?_
  · rwa [Finset.card_pair hr] at this
  intro x hx y hy hxy
  simp only [mem_filter, mem_univ, true_and] at hx hy
  set δ₁ : ZMod p := ((x r₁ : ℕ) : ZMod p) - ((y r₁ : ℕ) : ZMod p)
  set δ₂ : ZMod p := ((x r₂ : ℕ) : ZMod p) - ((y r₂ : ℕ) : ZMod p)
  have key : ∀ j, (p : ℤ) ∣ thetaForm W L b j (fun r => (x r : ℤ)) →
      (p : ℤ) ∣ thetaForm W L b j (fun r => (y r : ℤ)) →
      (L j r₁ : ZMod p) * δ₁ + (L j r₂ : ZMod p) * δ₂ = 0 := by
    intro j h1 h2
    have hd : (p : ℤ) ∣ thetaForm W L b j (fun r => (x r : ℤ)) - thetaForm W L b j
        (fun r => (y r : ℤ)) :=
      dvd_sub h1 h2
    rw [thetaForm_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    push_cast at hd
    rw [Finset.sum_eq_add r₁ r₂ hr] at hd
    · rcases mul_eq_zero.mp hd with h | h
      · exact absurd h hWz
      · exact h
    · intro c _ hc
      rw [hxy c (by simp [hc.1, hc.2]), sub_self, mul_zero]
    · intro h; exact absurd (mem_univ _) h
    · intro h; exact absurd (mem_univ _) h
  have e1 := key j₁ hx.1 hy.1
  have e2 := key j₂ hx.2 hy.2
  have hδ₁ : δ₁ = 0 := by
    have : ((L j₁ r₁ : ZMod p) * (L j₂ r₂ : ZMod p) - (L j₁ r₂ : ZMod p) * (L j₂ r₁ : ZMod p)) * δ₁
        = 0 := by
      linear_combination (L j₂ r₂ : ZMod p) * e1 - (L j₁ r₂ : ZMod p) * e2
    exact (mul_eq_zero.mp this).resolve_left hMz
  have hδ₂ : δ₂ = 0 := by
    have : ((L j₁ r₁ : ZMod p) * (L j₂ r₂ : ZMod p) - (L j₁ r₂ : ZMod p) * (L j₂ r₁ : ZMod p)) * δ₂
        = 0 := by
      linear_combination (L j₁ r₁ : ZMod p) * e2 - (L j₂ r₁ : ZMod p) * e1
    exact (mul_eq_zero.mp this).resolve_left hMz
  funext r
  by_cases h1 : r = r₁
  · subst h1; exact fin_eq_of_cast_eq (by push_cast; exact sub_eq_zero.mp hδ₁)
  by_cases h2 : r = r₂
  · subst h2; exact fin_eq_of_cast_eq (by push_cast; exact sub_eq_zero.mp hδ₂)
  exact hxy r (by simp [h1, h2])

/-- Non-proportional rows have a nonvanishing `2 × 2` minor. -/
private theorem exists_minor_ne_zero {m t : ℕ} {L : Fin m → Fin t → ℤ} (hL : NoProportionalForms L)
    {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    ∃ r₁ r₂, L j₁ r₁ * L j₂ r₂ - L j₁ r₂ * L j₂ r₁ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r₀, hr₀⟩ := hL.1 j₁
  have := hL.2 j₁ j₂ hj (L j₂ r₀) (-L j₁ r₀) (fun r => by linear_combination -(hcon r₀ r))
  exact hr₀ (neg_eq_zero.mp this.2)

/-- A size bound for the coefficients and the `2 × 2` minors of `L`. -/
private def coeffBound {m t : ℕ} (L : Fin m → Fin t → ℤ) : ℕ :=
  ∑ j, ∑ r, (L j r).natAbs +
    ∑ j₁, ∑ j₂, ∑ r₁, ∑ r₂, (L j₁ r₁ * L j₂ r₂ - L j₁ r₂ * L j₂ r₁).natAbs

private theorem not_dvd_of_natAbs_lt {z : ℤ} {p : ℕ} (hz : z ≠ 0) (hlt : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp h)
  omega

private theorem natAbs_le_coeffBound {m t : ℕ} (L : Fin m → Fin t → ℤ) (j : Fin m) (r : Fin t) :
    (L j r).natAbs ≤ coeffBound L := by
  unfold coeffBound
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_univ j))
  exact Finset.single_le_sum (f := fun r => (L j r).natAbs) (fun r _ => Nat.zero_le _) (mem_univ r)

private theorem minor_le_coeffBound {m t : ℕ} (L : Fin m → Fin t → ℤ) (j₁ j₂ : Fin m)
    (r₁ r₂ : Fin t) :
    (L j₁ r₁ * L j₂ r₂ - L j₁ r₂ * L j₂ r₁).natAbs ≤ coeffBound L := by
  unfold coeffBound
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_univ j₁))
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_univ j₂))
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_univ r₁))
  exact Finset.single_le_sum (f := fun r₂ => (L j₁ r₁ * L j₂ r₂ - L j₁ r₂ * L j₂ r₁).natAbs)
    (fun r _ => Nat.zero_le _) (mem_univ r₂)

private theorem localDensity_nonneg {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (d : Fin m × Bool → ℕ) :
    0 ≤ localDensity W L b d := by
  unfold localDensity; simp only; split_ifs <;> positivity

private theorem localDensity_iotaP_le_one {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    {p : ℕ}
    (hp : p.Prime) (e : Fin m × Bool → Bool) : localDensity W L b (iotaP p e) ≤ 1 := by
  classical
  rw [localDensity_iotaP W L b hp e, div_le_one (by have := hp.pos; positivity)]
  calc (((univ : Finset (Fin t → Fin p)).filter _).card : ℝ) ≤
      ((univ : Finset (Fin t → Fin p)).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ = (p : ℝ) ^ t := by simp

private theorem localDensity_iotaP_eq_zero {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) {p : ℕ}
    (hp : p.Prime) (hpW : p ∣ W) (hpb : ∀ j, ¬ (p : ℤ) ∣ b j) (e : Fin m × Bool → Bool)
    (he : ∃ k, e k = true) : localDensity W L b (iotaP p e) = 0 := by
  classical
  rw [localDensity_iotaP W L b hp e]
  obtain ⟨k, hk⟩ := he
  have : ((univ : Finset (Fin t → Fin p)).filter fun x =>
      ∀ k : Fin m × Bool, e k = true → (p : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    apply hpb k.1
    have h1 := hx k hk
    unfold thetaForm at h1
    have h2 : (p : ℤ) ∣ (W : ℤ) * ∑ r, L k.1 r * (x r : ℤ) :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpW) _
    have := dvd_sub h1 h2
    simpa using this
  rw [this]; simp

private theorem pow_sub_div {p : ℕ} (hp : 0 < p) {t a : ℕ} (ha : a ≤ t) :
    ((p : ℝ) ^ (t - a)) / (p : ℝ) ^ t = 1 / (p : ℝ) ^ a := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨c, rfl⟩ : ∃ c, t = c + a := ⟨t - a, by omega⟩
  rw [Nat.add_sub_cancel, pow_add]; field_simp

private theorem localDensity_iotaP_le_inv {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (hL : NoProportionalForms L) {p : ℕ} (hp : p.Prime) (hW : ¬ p ∣ W) (hM : coeffBound L < p)
    (e : Fin m × Bool → Bool) (he : ∃ k, e k = true) :
    localDensity W L b (iotaP p e) ≤ 1 / (p : ℝ) := by
  classical
  have := Fact.mk hp
  obtain ⟨k, hk⟩ := he
  obtain ⟨r₀, hr₀⟩ := hL.1 k.1
  have hLp : ¬ (p : ℤ) ∣ L k.1 r₀ :=
    not_dvd_of_natAbs_lt hr₀ ((natAbs_le_coeffBound L k.1 r₀).trans_lt hM)
  have ht : 1 ≤ t := Fin.pos_iff_nonempty.mpr ⟨r₀⟩
  rw [localDensity_iotaP W L b hp e]
  have hcard : ((univ : Finset (Fin t → Fin p)).filter fun x =>
      ∀ k : Fin m × Bool, e k = true → (p : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))).card
        ≤ p ^ (t - 1) := by
    rw [← card_zero_eq W L b hW k.1 r₀ hLp]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun x _ hx => hx k hk)
  calc _ ≤ ((p : ℝ) ^ (t - 1)) / (p : ℝ) ^ t := by
        gcongr; exact_mod_cast hcard
    _ = 1 / (p : ℝ) := by rw [pow_sub_div hp.pos ht, pow_one]

private theorem localDensity_iotaP_eq_inv {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (hL : NoProportionalForms L) {p : ℕ} (hp : p.Prime) (hW : ¬ p ∣ W) (hM : coeffBound L < p)
    (e : Fin m × Bool → Bool) (j : Fin m) (hej : ∀ k, e k = true → k.1 = j)
    (he : ∃ k, e k = true) :
    localDensity W L b (iotaP p e) = 1 / (p : ℝ) := by
  classical
  have := Fact.mk hp
  obtain ⟨r₀, hr₀⟩ := hL.1 j
  have hLp : ¬ (p : ℤ) ∣ L j r₀ :=
    not_dvd_of_natAbs_lt hr₀ ((natAbs_le_coeffBound L j r₀).trans_lt hM)
  have ht : 1 ≤ t := Fin.pos_iff_nonempty.mpr ⟨r₀⟩
  rw [localDensity_iotaP W L b hp e]
  have hset : ((univ : Finset (Fin t → Fin p)).filter fun x =>
      ∀ k : Fin m × Bool, e k = true → (p : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))) =
      ((univ : Finset (Fin t → Fin p)).filter fun x => (p : ℤ) ∣ thetaForm W L b j
          (fun r => (x r : ℤ))) := by
    refine Finset.filter_congr fun x _ => ⟨fun h => ?_, fun h k hk => ?_⟩
    · obtain ⟨k, hk⟩ := he; have := hej k hk; subst this; exact h k hk
    · rw [hej k hk]; exact h
  rw [hset, card_zero_eq W L b hW j r₀ hLp]
  push_cast
  rw [pow_sub_div hp.pos ht, pow_one]

private theorem localDensity_iotaP_le_inv_sq {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ)
    (hL : NoProportionalForms L) {p : ℕ} (hp : p.Prime) (hW : ¬ p ∣ W) (hM : coeffBound L < p)
    (e : Fin m × Bool → Bool) (k₁ k₂ : Fin m × Bool) (h1 : e k₁ = true) (h2 : e k₂ = true)
    (hne : k₁.1 ≠ k₂.1) :
    localDensity W L b (iotaP p e) ≤ 1 / (p : ℝ) ^ 2 := by
  classical
  have := Fact.mk hp
  obtain ⟨r₁, r₂, hmin⟩ := exists_minor_ne_zero hL hne
  have hMp := not_dvd_of_natAbs_lt hmin ((minor_le_coeffBound L k₁.1 k₂.1 r₁ r₂).trans_lt hM)
  have hr : r₁ ≠ r₂ := by rintro rfl; apply hmin; ring
  have ht : 2 ≤ t := by
    have := Finset.card_le_univ ({r₁, r₂} : Finset (Fin t))
    rw [Finset.card_pair hr, Fintype.card_fin] at this; exact this
  rw [localDensity_iotaP W L b hp e]
  have hcard : ((univ : Finset (Fin t → Fin p)).filter fun x =>
      ∀ k : Fin m × Bool, e k = true → (p : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))).card
        ≤ p ^ (t - 2) := by
    refine le_trans ?_ (card_two_le W L b hW k₁.1 k₂.1 r₁ r₂ hMp)
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun x _ hx => ⟨hx k₁ h1, hx k₂ h2⟩)
  calc _ ≤ ((p : ℝ) ^ (t - 2)) / (p : ℝ) ^ t := by
        gcongr; exact_mod_cast hcard
    _ = 1 / (p : ℝ) ^ 2 := pow_sub_div hp.pos ht

private theorem tsum_nat_rpow_neg_le {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  apply Real.tsum_le_of_sum_range_le (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Finset.sum_range_zero]; positivity
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
    rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith)
  rw [h0, add_zero]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [Finset.sum_range_zero]; positivity
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hM]
  simp only [zero_add, Nat.cast_one, Real.one_rpow]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc ((1 : ℕ) : ℝ) (M : ℝ)) := by
    intro x hx y hy hxy
    simp only [Nat.cast_one, Set.mem_Icc] at hx hy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hint := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x ^ (-s)) hM hanti
  have hval : ∫ x in ((1 : ℕ) : ℝ)..(M : ℝ), x ^ (-s) = ((M : ℝ) ^ (-s + 1) - 1) / (-s + 1) := by
    rw [integral_rpow]
    · simp
    · right; refine ⟨by intro h; linarith, ?_⟩
      simp only [Nat.cast_one]
      rw [Set.uIcc_of_le (by exact_mod_cast hM)]
      intro h; simp only [Set.mem_Icc] at h; linarith [h.1]
  have hMs : 0 ≤ (M : ℝ) ^ (-s + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have : ((M : ℝ) ^ (-s + 1) - 1) / (-s + 1) ≤ 1 / (s - 1) := by
    have e1 : ((M : ℝ) ^ (-s + 1) - 1) / (-s + 1) = (1 - (M : ℝ) ^ (-s + 1)) / (s - 1) := by
      have : (-s + 1) ≠ 0 := by linarith
      field_simp; ring
    rw [e1]; gcongr; linarith
  linarith [hint, hval ▸ hint]

/-- `n ↦ n ^ (-s)` as a monoid homomorphism `ℕ →* ℝ`. -/
private noncomputable def rpowNegHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' a b := by push_cast; exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem summable_nat_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ => (n : ℝ) ^ (-s) := by
  have := Real.summable_nat_rpow_inv.mpr hs
  refine this.congr fun n => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg n)]

private theorem prod_primesLE_inv_le {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-s))⁻¹ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  have hlt : ∀ {p : ℕ}, p.Prime → ‖rpowNegHom s p‖ < 1 := by
    intro p hp
    simp only [rpowNegHom, MonoidHom.coe_mk, OneHom.coe_mk, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hlt
      (N + 1)).2
  rw [Nat.primesBelow_eq_primesLE_sub_one, Nat.add_sub_cancel] at h
  simp only [rpowNegHom, MonoidHom.coe_mk, OneHom.coe_mk] at h
  rw [← h.tsum_eq]
  exact Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-s)) _
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) (summable_nat_rpow_neg hs)

private theorem sum_divisors_prime_pi {m : ℕ} {R : Type*} [AddCommMonoid R] {p : ℕ} (hp : p.Prime)
    (F : (Fin m × Bool → ℕ) → R) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => p.divisors), F d =
      ∑ e : Fin m × Bool → Bool, F (iotaP p e) := by
  classical
  have hp1 : p ≠ 1 := hp.one_lt.ne'
  refine Finset.sum_nbij' (fun d => fun k => decide (d k = p)) (iotaP p) ?_ ?_ ?_ ?_ ?_
  · intro d _; exact mem_univ _
  · intro e _
    simp only [Fintype.mem_piFinset, hp.divisors, mem_insert, mem_singleton, iotaP]
    intro k; cases e k <;> simp
  · intro d hd
    simp only [Fintype.mem_piFinset, hp.divisors, mem_insert, mem_singleton] at hd
    funext k
    simp only [iotaP]
    rcases hd k with h | h
    · simp [h, hp1.symm]
    · simp [h]
  · intro e _
    funext k
    simp only [iotaP]
    by_cases h : e k = true <;> simp [h, hp1.symm]
  · intro d hd
    simp only [Fintype.mem_piFinset, hp.divisors, mem_insert, mem_singleton] at hd
    congr 1
    funext k
    simp only [iotaP]
    rcases hd k with h | h
    · simp [h, hp1.symm]
    · simp [h]

private theorem prod_iotaP_apply {m : ℕ} {R : Type*} [CommMonoid R] (p : ℕ)
    (e : Fin m × Bool → Bool)
    (ψ : Fin m × Bool → ℕ → R) (hψ : ∀ k, ψ k 1 = 1) :
    ∏ k, ψ k (iotaP p e k) = ∏ k, (if e k then ψ k p else 1) := by
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [iotaP]; split_ifs <;> simp [hψ]

/-- The real local factor at a prime `p`. -/
private noncomputable def realFactor {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (σ : ℝ)
    (p : ℕ) :
    ℝ :=
  ∑ e : Fin m × Bool → Bool,
    localDensity W L b (iotaP p e) * ∏ k, (if e k then (p : ℝ) ^ (-σ) else 1)

private theorem realFactor_le_card {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) {σ : ℝ}
    (hσ : 0 ≤ σ)
    {p : ℕ} (hp : p.Prime) :
    realFactor W L b σ p ≤ (Fintype.card (Fin m × Bool → Bool) : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hx1 : (p : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hx0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
  unfold realFactor
  calc _ ≤ ∑ e : Fin m × Bool → Bool, (1 : ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h1 := localDensity_iotaP_le_one W L b hp e
        have h2 : ∏ k, (if e k then (p : ℝ) ^ (-σ) else 1) ≤ 1 :=
          Finset.prod_le_one₀ (fun k _ => by split_ifs <;> linarith)
              (fun k _ => by split_ifs <;> linarith)
        have h3 : 0 ≤ ∏ k, (if e k then (p : ℝ) ^ (-σ) else 1) :=
          Finset.prod_nonneg fun k _ => by split_ifs <;> linarith
        exact (mul_le_mul h1 h2 h3 zero_le_one).trans_eq (one_mul 1)
    _ = _ := by simp

private theorem realFactor_le_one_add {m t : ℕ} (w : ℕ) (L : Fin m → Fin t → ℤ)
    (hL : NoProportionalForms L)
    (b : Fin m → ℤ) (hb : ∀ j, Nat.Coprime (b j).natAbs (primorial w)) {σ : ℝ} (hσ : 0 ≤ σ)
    {p : ℕ} (hp : p.Prime) (hM : coeffBound L < p) :
    realFactor (primorial w) L b σ p ≤
      1 + (Fintype.card (Fin m × Bool → Bool) : ℝ) * (p : ℝ) ^ (-(1 + σ)) := by
  classical
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hx1 : (p : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hx0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
  have hrw : (p : ℝ) ^ (-(1 + σ)) = 1 / (p : ℝ) * (p : ℝ) ^ (-σ) := by
    rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one]; ring
  have hterm : ∀ e : Fin m × Bool → Bool,
      localDensity (primorial w) L b (iotaP p e) * ∏ k, (if e k then (p : ℝ) ^ (-σ) else 1) ≤
        if e = (fun _ => false) then 1 else (p : ℝ) ^ (-(1 + σ)) := by
    intro e
    split_ifs with he
    · subst he; simp [iotaP_false, localDensity_one]
    · have hex : ∃ k, e k = true := by
        by_contra h; push Not at h; exact he (funext fun k => by simpa using h k)
      obtain ⟨k₀, hk₀⟩ := hex
      have hρ : localDensity (primorial w) L b (iotaP p e) ≤ 1 / (p : ℝ) := by
        by_cases hpW : p ∣ primorial w
        · have hpb : ∀ j, ¬ (p : ℤ) ∣ b j := by
            intro j h
            have h1 : p ∣ (b j).natAbs := Int.natCast_dvd.mp h
            have h2 : p ∣ 1 := (Nat.Coprime.gcd_eq_one (hb j)) ▸ Nat.dvd_gcd h1 hpW
            exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
          rw [localDensity_iotaP_eq_zero _ L b hp hpW hpb e ⟨k₀, hk₀⟩]; positivity
        · exact localDensity_iotaP_le_inv _ L b hL hp hpW hM e ⟨k₀, hk₀⟩
      have hprod : ∏ k, (if e k then (p : ℝ) ^ (-σ) else 1) ≤ (p : ℝ) ^ (-σ) := by
        rw [← Finset.mul_prod_erase _ _ (mem_univ k₀)]
        simp only [hk₀, ↓reduceIte]
        refine mul_le_of_le_one_right hx0
            (Finset.prod_le_one₀ (fun k _ => by split_ifs <;> linarith)
          (fun k _ => by split_ifs <;> linarith))
      rw [hrw]
      exact mul_le_mul hρ hprod (Finset.prod_nonneg fun k _ => by split_ifs <;> linarith)
          (by positivity)
  unfold realFactor
  calc _ ≤ ∑ e : Fin m × Bool → Bool,
      (if e = (fun _ => false) then (1 : ℝ) else (p : ℝ) ^ (-(1 + σ))) :=
        Finset.sum_le_sum fun e _ => hterm e
    _ ≤ ∑ e : Fin m × Bool → Bool,
        ((if e = (fun _ => false) then (1 : ℝ) else 0) + (p : ℝ) ^ (-(1 + σ))) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have : 0 ≤ (p : ℝ) ^ (-(1 + σ)) := Real.rpow_nonneg (by linarith) _
        split_ifs <;> linarith
    _ = 1 + (Fintype.card (Fin m × Bool → Bool) : ℝ) * (p : ℝ) ^ (-(1 + σ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ (fun _ => false)]
        simp

private theorem weight_mul {m t : ℕ} {R : Type*} [CommRing R] (φ : ℝ →+* R) (W : ℕ)
    (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) (ψ : Fin m × Bool → ℕ → R)
    (hψ : ∀ k a c, Nat.Coprime a c → ψ k (a * c) = ψ k a * ψ k c) {N N' : ℕ} (hN : N ≠ 0)
    (hN' : N' ≠ 0) (hco : Nat.Coprime N N')
    (d : Fin m × Bool → ℕ) (hd : d ∈ Fintype.piFinset (fun _ : Fin m × Bool => N.divisors))
    (d' : Fin m × Bool → ℕ) (hd' : d' ∈ Fintype.piFinset (fun _ : Fin m × Bool => N'.divisors)) :
    φ (localDensity W L b (d * d')) * ∏ k, ψ k ((d * d') k) =
      (φ (localDensity W L b d) * ∏ k, ψ k (d k)) *
          (φ (localDensity W L b d') * ∏ k, ψ k (d' k)) := by
  simp only [Fintype.mem_piFinset, Nat.mem_divisors] at hd hd'
  have h1 : ∀ k, 1 ≤ d k := fun k => Nat.pos_of_ne_zero fun h => hN (by simpa [h] using (hd k).1)
  have h1' : ∀ k, 1 ≤ d' k := fun k => Nat.pos_of_ne_zero fun h => hN'
      (by simpa [h] using (hd' k).1)
  have hlcm : Nat.Coprime (univ.lcm d) (univ.lcm d') :=
    (hco.coprime_dvd_left (Finset.lcm_dvd fun k _ => (hd k).1)).coprime_dvd_right
      (Finset.lcm_dvd fun k _ => (hd' k).1)
  rw [localDensity_mul W L b d d' h1 h1' hlcm, map_mul]
  have : ∏ k, ψ k ((d * d') k) = (∏ k, ψ k (d k)) * ∏ k, ψ k (d' k) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    exact hψ k _ _ ((hco.coprime_dvd_left (hd k).1).coprime_dvd_right (hd' k).1)
  rw [this]; ring

private theorem sum_weight_primorial {m t : ℕ} {R : Type*} [CommRing R] (φ : ℝ →+* R) (W : ℕ)
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (ψ : Fin m × Bool → ℕ → R)
    (hψ : ∀ k a c, Nat.Coprime a c → ψ k (a * c) = ψ k a * ψ k c) (hψ1 : ∀ k, ψ k 1 = 1) (N : ℕ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => (_root_.primorial N).divisors),
        φ (localDensity W L b d) * ∏ k, ψ k (d k) =
      ∏ p ∈ N.primesLE, ∑ e : Fin m × Bool → Bool,
        φ (localDensity W L b (iotaP p e)) * ∏ k, (if e k then ψ k p else 1) := by
  classical
  rw [primorial_eq_prod_primesLE,
    sum_divisors_pi_prod_primes (fun d => φ (localDensity W L b d) * ∏ k, ψ k (d k))
      (by simp [localDensity_one, hψ1])
      (fun N N' hN hN' hco d hd d' hd' => weight_mul φ W L b ψ hψ hN hN' hco d hd d' hd')
      N.primesLE (fun p hp => Nat.prime_of_mem_primesLE hp)]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [sum_divisors_prime_pi (Nat.prime_of_mem_primesLE hp)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [prod_iotaP_apply p e ψ hψ1]

private theorem realFactor_nonneg {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) {σ : ℝ}
    {p : ℕ} :
    0 ≤ realFactor W L b σ p := by
  have hx0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold realFactor
  exact Finset.sum_nonneg fun e _ => mul_nonneg (localDensity_nonneg _ _ _ _)
    (Finset.prod_nonneg fun k _ => by split_ifs <;> linarith)

private theorem prod_realFactor_le {m t : ℕ} (w : ℕ) (L : Fin m → Fin t → ℤ)
    (hL : NoProportionalForms L)
    (b : Fin m → ℤ) (hb : ∀ j, Nat.Coprime (b j).natAbs (primorial w)) {σ : ℝ} (hσ : 0 < σ)
    (N : ℕ) :
    ∏ p ∈ N.primesLE, realFactor (primorial w) L b σ p ≤
      (Fintype.card (Fin m × Bool → Bool) : ℝ) ^ coeffBound L *
        (1 + 1 / σ) ^ Fintype.card (Fin m × Bool → Bool) := by
  classical
  set A : ℕ := Fintype.card (Fin m × Bool → Bool) with hA
  set M : ℕ := coeffBound L
  have hA1 : (1 : ℝ) ≤ A := by
    have : 0 < A := Fintype.card_pos
    exact_mod_cast this
  set x : ℕ → ℝ := fun p => (p : ℝ) ^ (-(1 + σ)) with hx
  have hx0 : ∀ p, 0 ≤ x p := fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx1 : ∀ p : ℕ, p.Prime → x p < 1 := fun p hp =>
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  -- local bound
  have hloc : ∀ p ∈ N.primesLE, realFactor (primorial w) L b σ p ≤
      (if p ≤ M then (A : ℝ) else 1) * (1 + A * x p) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primesLE hp
    have hAx : 0 ≤ (A : ℝ) * x p := mul_nonneg (by linarith) (hx0 p)
    split_ifs with hpM
    · calc realFactor (primorial w) L b σ p ≤ A := realFactor_le_card _ L b hσ.le hpr
        _ ≤ A * (1 + A * x p) := le_mul_of_one_le_right (by linarith) (by linarith)
    · rw [one_mul]
      exact realFactor_le_one_add w L hL b hb hσ.le hpr (by omega)
  calc ∏ p ∈ N.primesLE, realFactor (primorial w) L b σ p
      ≤ ∏ p ∈ N.primesLE, ((if p ≤ M then (A : ℝ) else 1) * (1 + A * x p)) :=
        Finset.prod_le_prod₀ (fun p _ => realFactor_nonneg _ L b) hloc
    _ = (∏ p ∈ N.primesLE, (if p ≤ M then (A : ℝ) else 1)) * ∏ p ∈ N.primesLE, (1 + A * x p) :=
        Finset.prod_mul_distrib
    _ ≤ (A : ℝ) ^ M * (1 + 1 / σ) ^ A := by
        apply mul_le_mul
        · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          apply pow_le_pow_right₀ hA1
          calc (N.primesLE.filter (· ≤ M)).card ≤ (Finset.Icc 1 M).card := by
                apply Finset.card_le_card
                intro p hp
                simp only [mem_filter] at hp
                simp only [mem_Icc]
                exact ⟨(Nat.prime_of_mem_primesLE hp.1).one_lt.le, hp.2⟩
            _ = M := by simp
        · calc ∏ p ∈ N.primesLE, (1 + A * x p) ≤ ∏ p ∈ N.primesLE, ((1 - x p)⁻¹) ^ A := by
                refine Finset.prod_le_prod₀ (fun p _ => by have := hx0 p; positivity) fun p hp => ?_
                have hpr := Nat.prime_of_mem_primesLE hp
                have h1 : 1 + (A : ℝ) * x p ≤ (1 + x p) ^ A :=
                  one_add_mul_le_pow (by linarith [hx0 p]) A
                have h2 : 1 + x p ≤ (1 - x p)⁻¹ := by
                  have hpos : 0 < 1 - x p := by linarith [hx1 p hpr]
                  rw [le_inv_comm₀ (by linarith [hx0 p]) hpos]
                  rw [inv_eq_one_div, le_div_iff₀ (by linarith [hx0 p])]
                  nlinarith [hx0 p]
                exact h1.trans (pow_le_pow_left₀ (by linarith [hx0 p]) h2 A)
            _ = (∏ p ∈ N.primesLE, (1 - x p)⁻¹) ^ A := Finset.prod_pow _ _ _
            _ ≤ (1 + 1 / σ) ^ A := by
                apply pow_le_pow_left₀
                · exact Finset.prod_nonneg fun p hp => by
                    have := hx1 p (Nat.prime_of_mem_primesLE hp); simp only [inv_nonneg]; linarith
                · have h1 := prod_primesLE_inv_le (s := 1 + σ) (by linarith) N
                  have h2 := tsum_nat_rpow_neg_le (s := 1 + σ) (by linarith)
                  simp only [add_sub_cancel_left] at h2
                  exact h1.trans h2
        · exact Finset.prod_nonneg fun p hp => by have := hx0 p; positivity
        · positivity

/-- Finite partial sums of the squarefree real Dirichlet series are bounded by the Euler product. -/
private theorem sum_finset_sqfree_le {m t : ℕ} (w : ℕ) (L : Fin m → Fin t → ℤ)
    (hL : NoProportionalForms L)
    (b : Fin m → ℤ) (hb : ∀ j, Nat.Coprime (b j).natAbs (primorial w)) {σ : ℝ} (hσ : 0 < σ)
    (T : Finset (Fin m × Bool → ℕ)) :
    ∑ d ∈ T, (if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
        localDensity (primorial w) L b d * ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-σ)) else 0) ≤
      (Fintype.card (Fin m × Bool → Bool) : ℝ) ^ coeffBound L *
        (1 + 1 / σ) ^ Fintype.card (Fin m × Bool → Bool) := by
  classical
  set N : ℕ := T.sup fun d => univ.sup d
  have hΦ0 : ∀ d : Fin m × Bool → ℕ,
      0 ≤ localDensity (primorial w) L b d * ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-σ)) := fun d =>
    mul_nonneg (localDensity_nonneg _ _ _ _)
      (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [← Finset.sum_filter]
  calc ∑ d ∈ T.filter (fun d => ∀ k, 1 ≤ d k ∧ Squarefree (d k)),
        localDensity (primorial w) L b d * ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-σ))
      ≤ ∑ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => (_root_.primorial N).divisors),
        (RingHom.id ℝ) (localDensity (primorial w) L b d) * ∏ k, (fun _ n => (n : ℝ) ^ (-σ)) k
            (d k) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hΦ0 d)
        intro d hd
        simp only [mem_filter] at hd
        simp only [Fintype.mem_piFinset, Nat.mem_divisors]
        intro k
        refine ⟨(hd.2 k).2.dvd_primorial.trans (primorial_dvd_primorial ?_), primorial_ne_zero N⟩
        exact (Finset.le_sup (f := d) (mem_univ k)).trans
          (Finset.le_sup (f := fun d => univ.sup d) hd.1)
    _ = ∏ p ∈ N.primesLE, realFactor (primorial w) L b σ p := by
        rw [sum_weight_primorial (RingHom.id ℝ) (primorial w) L b (fun _ n => (n : ℝ) ^ (-σ))
          (fun k a c _ => by push_cast; exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (fun k => by simp) N]
        rfl
    _ ≤ _ := prod_realFactor_le w L hL b hb hσ N

/-- **Real tail bound** (Conlon–Fox–Zhao, pp. 22–23, Estimate (32)). For a system `L` with
`NoProportionalForms L` (every row nonzero, `∀ j, ∃ r, L j r ≠ 0`, and no two rows proportional),
the squarefree Dirichlet series `∑_d ρ(d) ∏_k d_k ^ (-1 / log R)` converges and is
`O((log R) ^ K)` for every `R ≥ exp 1`, uniformly in `w` and in shifts `b j` with
`Nat.Coprime (b j).natAbs (primorial w)` for every `j`.
The proof factors the series into local factors by the Chinese remainder theorem and compares
their product with `ζ(1 + 1 / log R) ^ K ≤ (1 + log R) ^ K`. -/
public theorem sum_sqfree_localDensity_rpow_le {m t : ℕ}
    (L : Fin m → Fin t → ℤ) (hL : NoProportionalForms L) :
    ∃ C > 0, ∃ K : ℕ, ∀ (w : ℕ) (b : Fin m → ℤ), (∀ j, Nat.Coprime (b j).natAbs (primorial w)) →
      ∀ {R : ℝ}, Real.exp 1 ≤ R →
        (Summable fun d : Fin m × Bool → ℕ =>
          if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
            localDensity (primorial w) L b d *
              ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-(1 / Real.log R)))
          else 0) ∧
        (∑' d : Fin m × Bool → ℕ,
          if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
            localDensity (primorial w) L b d *
              ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-(1 / Real.log R)))
          else 0) ≤ C * (Real.log R) ^ K := by
  classical
  set A : ℕ := Fintype.card (Fin m × Bool → Bool)
  refine ⟨(A : ℝ) ^ coeffBound L * 2 ^ A, by positivity, A, ?_⟩
  intro w b hb R hR
  have hlog : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hR
  have hσ : 0 < 1 / Real.log R := by positivity
  have hB : (A : ℝ) ^ coeffBound L * (1 + 1 / (1 / Real.log R)) ^ A ≤
      (A : ℝ) ^ coeffBound L * 2 ^ A * Real.log R ^ A := by
    rw [one_div_one_div, mul_assoc, ← mul_pow]
    gcongr
    · linarith
  have hfin := sum_finset_sqfree_le w L hL b hb hσ
  have hnn : ∀ d : Fin m × Bool → ℕ, 0 ≤ (if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
      localDensity (primorial w) L b d * ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-(1 / Real.log R)))
      else 0) := by
    intro d; split_ifs
    · exact mul_nonneg (localDensity_nonneg _ _ _ _)
        (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  exact ⟨summable_of_sum_le hnn hfin,
    Real.tsum_le_of_sum_le hnn fun T => ((hfin T).trans hB).trans' le_rfl⟩

/-- The complex local Euler factor at `p`. -/
private noncomputable def cFactor {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (z : Fin m × Bool → ℂ)
    (p : ℕ) : ℂ :=
  ∑ e : Fin m × Bool → Bool,
    (localDensity W L b (iotaP p e) : ℂ) * ∏ k, (if e k then -((p : ℂ) ^ (-(z k))) else 1)

/-- The summand of the squarefree Dirichlet series. -/
private noncomputable def cTerm {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (z : Fin m × Bool → ℂ)
    (d : Fin m × Bool → ℕ) : ℂ :=
  if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
    (localDensity W L b d : ℂ) *
      ∏ k : Fin m × Bool, ((ArithmeticFunction.moebius (d k) : ℂ) * ((d k : ℂ) ^ (-(z k))))
  else 0

private theorem norm_cTerm_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    {z : Fin m × Bool → ℂ}
    {σ : ℝ} (hz : ∀ k, σ ≤ (z k).re) (d : Fin m × Bool → ℕ) :
    ‖cTerm W L b z d‖ ≤ (if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
        localDensity W L b d * ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-σ)) else 0) := by
  unfold cTerm
  split_ifs with hd
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (localDensity_nonneg _ _ _ _), norm_prod]
    gcongr with k
    · exact localDensity_nonneg _ _ _ _
    · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hd k).1]
      have h1 : ‖(ArithmeticFunction.moebius (d k) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h2 : (d k : ℝ) ^ (-(z k)).re ≤ (d k : ℝ) ^ (-σ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hd k).1)
        simp only [Complex.neg_re]; linarith [hz k]
      calc ‖(ArithmeticFunction.moebius (d k) : ℂ)‖ * (d k : ℝ) ^ (-(z k)).re
          ≤ 1 * (d k : ℝ) ^ (-σ) := mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              zero_le_one
        _ = _ := one_mul _
  · simp

private theorem summable_cTerm {m t : ℕ} (w : ℕ) (L : Fin m → Fin t → ℤ)
    (hL : NoProportionalForms L)
    (b : Fin m → ℤ) (hb : ∀ j, Nat.Coprime (b j).natAbs (primorial w)) {z : Fin m × Bool → ℂ}
        {σ : ℝ} (hσ : 0 < σ)
    (hz : ∀ k, σ ≤ (z k).re) : Summable (cTerm (primorial w) L b z) := by
  classical
  have hnn : ∀ d : Fin m × Bool → ℕ, 0 ≤ (if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
      localDensity (primorial w) L b d * ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-σ)) else 0) := by
    intro d; split_ifs
    · exact mul_nonneg (localDensity_nonneg _ _ _ _)
        (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  exact Summable.of_norm_bounded (summable_of_sum_le hnn (sum_finset_sqfree_le w L hL b hb hσ))
    (norm_cTerm_le _ L b hz)

/-- Finite Euler product expansion of the complex series. -/
private theorem sum_cTerm_primorial {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (z : Fin m × Bool → ℂ)
    (N : ℕ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => (_root_.primorial N).divisors),
        cTerm W L b z d =
      ∏ p ∈ N.primesLE, cFactor W L b z p := by
  classical
  have h1 : ∀ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => (_root_.primorial N).divisors),
      cTerm W L b z d = Complex.ofRealHom (localDensity W L b d) *
        ∏ k, (fun k (n : ℕ) => (ArithmeticFunction.moebius n : ℂ) * ((n : ℂ) ^ (-(z k)))) k
            (d k) := by
    intro d hd
    simp only [Fintype.mem_piFinset, Nat.mem_divisors] at hd
    have : ∀ k, 1 ≤ d k ∧ Squarefree (d k) := fun k =>
      ⟨Nat.pos_of_ne_zero fun h => primorial_ne_zero N (by simpa [h] using (hd k).1),
        (squarefree_primorial N).squarefree_of_dvd (hd k).1⟩
    unfold cTerm
    split_ifs
    rfl
  rw [Finset.sum_congr rfl h1, sum_weight_primorial Complex.ofRealHom W L b
    (fun k (n : ℕ) => (ArithmeticFunction.moebius n : ℂ) * ((n : ℂ) ^ (-(z k)))) ?_ ?_ N]
  · refine Finset.prod_congr rfl fun p hp => ?_
    unfold cFactor
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Complex.ofRealHom_eq_coe]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primesLE hp)]
    simp
  · intro k a c hac
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hac]
    push_cast
    rw [Complex.natCast_mul_natCast_cpow]; ring
  · intro k; simp

private theorem tendsto_prod_cFactor {m t : ℕ} (w : ℕ) (L : Fin m → Fin t → ℤ)
    (hL : NoProportionalForms L)
    (b : Fin m → ℤ) (hb : ∀ j, Nat.Coprime (b j).natAbs (primorial w)) {z : Fin m × Bool → ℂ}
        {σ : ℝ} (hσ : 0 < σ)
    (hz : ∀ k, σ ≤ (z k).re) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesLE, cFactor (primorial w) L b z p) atTop
      (𝓝 (∑' d, cTerm (primorial w) L b z d)) := by
  classical
  have hsum := (summable_cTerm w L hL b hb hσ hz).hasSum
  set S : ℕ → Finset (Fin m × Bool → ℕ) := fun N =>
    Fintype.piFinset (fun _ : Fin m × Bool => (_root_.primorial N).divisors)
  set B : ℕ → Finset (Fin m × Bool → ℕ) := fun N => Fintype.piFinset
      (fun _ : Fin m × Bool => range (N + 1))
  have hU : Tendsto (fun N => S N ∪ B N) atTop atTop := by
    apply Filter.tendsto_atTop_finset_of_monotone
    · intro N N' hNN' d hd
      simp only [S, B, mem_union, Fintype.mem_piFinset, Nat.mem_divisors, mem_range] at hd ⊢
      rcases hd with hd | hd
      · exact Or.inl fun k => ⟨(hd k).1.trans (primorial_dvd_primorial hNN'), primorial_ne_zero _⟩
      · exact Or.inr fun k => by have := hd k; omega
    · intro d
      refine ⟨univ.sup d, mem_union_right _ ?_⟩
      simp only [B, Fintype.mem_piFinset, mem_range]
      intro k; exact Nat.lt_succ_of_le (Finset.le_sup (f := d) (mem_univ k))
  have hlim := hsum.comp hU
  refine hlim.congr fun N => ?_
  simp only [Function.comp]
  rw [← sum_cTerm_primorial]
  symm
  refine Finset.sum_subset Finset.subset_union_left fun d hd hdS => ?_
  unfold cTerm
  split_ifs with hsq
  · exfalso
    apply hdS
    simp only [Fintype.mem_piFinset, Nat.mem_divisors]
    intro k
    refine ⟨(hsq k).2.dvd_primorial.trans (primorial_dvd_primorial ?_), primorial_ne_zero N⟩
    simp only [mem_union] at hd
    rcases hd with hd | hd
    · exact absurd hd hdS
    · simp only [B, Fintype.mem_piFinset, mem_range] at hd; have := hd k; omega
  · rfl

/-- The model Euler factor at `p`, built from three zeta Euler factors per form. -/
private noncomputable def zFactor {m : ℕ} (z : Fin m × Bool → ℂ) (p : ℕ) : ℂ :=
  ∏ j : Fin m, ((1 - (p : ℂ) ^ (-(1 + z (j, false)))) * (1 - (p : ℂ) ^ (-(1 + z (j, true)))) *
    (1 - (p : ℂ) ^ (-(1 + z (j, false) + z (j, true))))⁻¹)

/-- The zeta-function ratio that the model Euler product converges to. -/
private noncomputable def zetaRatio {m : ℕ} (z : Fin m × Bool → ℂ) : ℂ :=
  ∏ j : Fin m, riemannZeta (1 + z (j, false) + z (j, true)) /
    (riemannZeta (1 + z (j, false)) * riemannZeta (1 + z (j, true)))

private theorem tendsto_prod_primesLE_inv {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesLE, (1 - (p : ℂ) ^ (-s))⁻¹) atTop (𝓝 (riemannZeta s)) := by
  have h := (riemannZeta_eulerProduct hs).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun N => ?_
  simp only [Function.comp, Nat.primesBelow_eq_primesLE_sub_one, Nat.add_sub_cancel]

private theorem tendsto_prod_primesLE {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesLE, (1 - (p : ℂ) ^ (-s))) atTop (𝓝 (riemannZeta s)⁻¹) := by
  have h := (tendsto_prod_primesLE_inv hs).inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
  refine h.congr fun N => ?_
  rw [Finset.prod_inv_distrib, inv_inv]

private theorem tendsto_prod_zFactor {m : ℕ} {z : Fin m × Bool → ℂ} (hz : ∀ k, 0 < (z k).re) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesLE, zFactor z p) atTop (𝓝 (zetaRatio z)) := by
  have hre : ∀ j : Fin m, 1 < (1 + z (j, false)).re ∧ 1 < (1 + z (j, true)).re ∧
      1 < (1 + z (j, false) + z (j, true)).re := by
    intro j
    simp only [Complex.add_re, Complex.one_re]
    have := hz (j, false); have := hz (j, true)
    refine ⟨by linarith, by linarith, by linarith⟩
  have h : Tendsto
      (fun N : ℕ => ∏ j : Fin m, ((∏ p ∈ N.primesLE, (1 - (p : ℂ) ^ (-(1 + z (j, false))))) *
      (∏ p ∈ N.primesLE, (1 - (p : ℂ) ^ (-(1 + z (j, true))))) *
      (∏ p ∈ N.primesLE, (1 - (p : ℂ) ^ (-(1 + z (j, false) + z (j, true))))⁻¹)))
      atTop (𝓝 (∏ j : Fin m,
          ((riemannZeta (1 + z (j, false)))⁻¹ * (riemannZeta (1 + z (j, true)))⁻¹ *
        riemannZeta (1 + z (j, false) + z (j, true))))) := by
    apply tendsto_finsetProd
    intro j _
    exact ((tendsto_prod_primesLE (hre j).1).mul (tendsto_prod_primesLE (hre j).2.1)).mul
      (tendsto_prod_primesLE_inv (hre j).2.2)
  have e1 : (∏ j : Fin m, ((riemannZeta (1 + z (j, false)))⁻¹ * (riemannZeta (1 + z (j, true)))⁻¹ *
        riemannZeta (1 + z (j, false) + z (j, true)))) = zetaRatio z := by
    unfold zetaRatio
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [e1] at h
  refine h.congr fun N => ?_
  unfold zFactor
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- The density of the "independent forms" model at `p`. -/
private noncomputable def modelDensity {m : ℕ} (p : ℕ) (e : Fin m × Bool → Bool) : ℝ :=
  ∏ j : Fin m, (if (e (j, false) || e (j, true)) then 1 / (p : ℝ) else 1)

/-- The model local factor `∏ⱼ (1 - (uⱼ + vⱼ - uⱼ vⱼ) / p)`. -/
private noncomputable def modelFactor {m : ℕ} (z : Fin m × Bool → ℂ) (p : ℕ) : ℂ :=
  ∏ j : Fin m, (1 - ((p : ℂ) ^ (-(z (j, false))) + (p : ℂ) ^ (-(z (j, true))) -
    (p : ℂ) ^ (-(z (j, false))) * (p : ℂ) ^ (-(z (j, true)))) / (p : ℂ))

private theorem sum_modelDensity {m : ℕ} (z : Fin m × Bool → ℂ) (p : ℕ) :
    ∑ e : Fin m × Bool → Bool, (modelDensity p e : ℂ) *
      ∏ k, (if e k then -((p : ℂ) ^ (-(z k))) else 1) = modelFactor z p := by
  classical
  set g : Fin m → (Bool → Bool) → ℂ := fun j f =>
    (if (f false || f true) then 1 / (p : ℂ) else 1) *
      ((if f true then -((p : ℂ) ^ (-(z (j, true)))) else 1) *
        (if f false then -((p : ℂ) ^ (-(z (j, false)))) else 1)) with hg
  have h1 : ∀ e : Fin m × Bool → Bool, (modelDensity p e : ℂ) *
      ∏ k, (if e k then -((p : ℂ) ^ (-(z k))) else 1) = ∏ j, g j (fun β => e (j, β)) := by
    intro e
    unfold modelDensity
    rw [Fintype.prod_prod_type]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.prod_bool]
    simp only [hg]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun e _ => h1 e]
  rw [← Equiv.sum_comp (Equiv.curry (Fin m) Bool Bool).symm]
  simp only [Equiv.curry_symm_apply, Function.uncurry_apply_pair]
  rw [← Fintype.prod_sum]
  unfold modelFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.boolArrowEquivProd Bool).symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Equiv.boolArrowEquivProd_symm_apply, hg]
  simp only [Bool.or_true, Bool.or_false, ite_true, Bool.false_eq_true, ite_false]
  ring

private theorem norm_signs_le {m : ℕ} {z : Fin m × Bool → ℂ} (hz : ∀ k, 0 ≤ (z k).re) {p : ℕ}
    (hp : 1 ≤ p)
    (e : Fin m × Bool → Bool) :
    ‖∏ k, (if e k then -((p : ℂ) ^ (-(z k))) else 1)‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun k _ => norm_nonneg _) fun k _ => ?_
  split_ifs
  · rw [norm_neg, Complex.norm_natCast_cpow_of_pos hp]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp)
    simp only [Complex.neg_re]; linarith [hz k]
  · simp

private theorem abs_localDensity_sub_modelDensity_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ)
    (hL : NoProportionalForms L) {p : ℕ} (hp : p.Prime) (hW : ¬ p ∣ W) (hM : coeffBound L < p)
    (e : Fin m × Bool → Bool) :
    |localDensity W L b (iotaP p e) - modelDensity p e| ≤ 1 / (p : ℝ) ^ 2 := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp0]; exact_mod_cast hp.one_lt.le
  set J := (univ : Finset (Fin m)).filter fun j => (e (j, false) || e (j, true)) = true with hJ
  have hmodel : modelDensity p e = (1 / (p : ℝ)) ^ J.card := by
    unfold modelDensity
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hmemJ : ∀ k : Fin m × Bool, e k = true → k.1 ∈ J := by
    intro k hk
    simp only [hJ, mem_filter, mem_univ, true_and]
    rcases k with ⟨j, β⟩
    cases β <;> simp [hk]
  rcases Nat.lt_or_ge J.card 2 with hc | hc
  · interval_cases hcard : J.card
    · -- no active form
      have he : e = fun _ => false := by
        funext k
        by_contra hk
        have := hmemJ k (by simpa using hk)
        rw [Finset.card_eq_zero] at hcard
        simp [hcard] at this
      subst he
      rw [hmodel, iotaP_false, localDensity_one]; simp
    · -- exactly one active form
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
      have hej : ∀ k, e k = true → k.1 = j₀ := fun k hk => by
        have := hmemJ k hk; rw [hj₀] at this; simpa using this
      have hj₀J : j₀ ∈ J := by rw [hj₀]; exact mem_singleton_self _
      have he : ∃ k, e k = true := by
        simp only [hJ, mem_filter, mem_univ, true_and, Bool.or_eq_true] at hj₀J
        rcases hj₀J with h | h
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      rw [localDensity_iotaP_eq_inv W L b hL hp hW hM e j₀ hej he, hmodel, pow_one, sub_self,
          abs_zero]
      positivity
  · obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
    have hex : ∀ j ∈ J, ∃ β, e (j, β) = true := by
      intro j hj
      simp only [hJ, mem_filter, mem_univ, true_and, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    obtain ⟨β₁, hβ₁⟩ := hex j₁ hj₁
    obtain ⟨β₂, hβ₂⟩ := hex j₂ hj₂
    have hρ := localDensity_iotaP_le_inv_sq W L b hL hp hW hM e (j₁, β₁) (j₂, β₂) hβ₁ hβ₂ hne
    have hρ0 := localDensity_nonneg W L b (iotaP p e)
    have hm : modelDensity p e ≤ 1 / (p : ℝ) ^ 2 := by
      rw [hmodel, ← one_div_pow]
      exact pow_le_pow_of_le_one (by positivity) hp1 hc
    have hm0 : 0 ≤ modelDensity p e := by rw [hmodel]; positivity
    rw [abs_le]; constructor <;> linarith

private theorem norm_cFactor_sub_modelFactor_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ)
    (hL : NoProportionalForms L) {z : Fin m × Bool → ℂ} (hz : ∀ k, 0 ≤ (z k).re) {p : ℕ}
    (hp : p.Prime) (hW : ¬ p ∣ W) (hM : coeffBound L < p) :
    ‖cFactor W L b z p - modelFactor z p‖ ≤
      (Fintype.card (Fin m × Bool → Bool) : ℝ) / (p : ℝ) ^ 2 := by
  rw [← sum_modelDensity, cFactor, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ e : Fin m × Bool → Bool, ‖(localDensity W L b (iotaP p e) : ℂ) *
        ∏ k, (if e k then -((p : ℂ) ^ (-(z k))) else 1) - (modelDensity p e : ℂ) *
        ∏ k, (if e k then -((p : ℂ) ^ (-(z k))) else 1)‖ := norm_sum_le _ _
    _ ≤ ∑ e : Fin m × Bool → Bool, 1 / (p : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ 1 / (p : ℝ) ^ 2 * 1 := mul_le_mul
              (abs_localDensity_sub_modelDensity_le W L b hL hp hW hM e)
              (norm_signs_le hz hp.one_lt.le e) (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

private theorem norm_prod_sub_prod_le' {ι : Type*} (s : Finset ι) (a c : ι → ℂ) {B : ℝ} (hB : 1 ≤ B)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ B) (hc : ∀ i ∈ s, ‖c i‖ ≤ B) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, c i‖ ≤ B ^ s.card * ∑ i ∈ s, ‖a i - c i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ha' : ∀ j ∈ s, ‖a j‖ ≤ B := fun j hj => ha j (mem_insert_of_mem hj)
    have hc' : ∀ j ∈ s, ‖c j‖ ≤ B := fun j hj => hc j (mem_insert_of_mem hj)
    have hB0 : 0 ≤ B := by linarith
    have hpa : ‖∏ j ∈ s, a j‖ ≤ B ^ s.card := by
      rw [norm_prod]
      calc ∏ j ∈ s, ‖a j‖ ≤ ∏ j ∈ s, B := Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) ha'
        _ = B ^ s.card := Finset.prod_const _
    rw [prod_insert hi, prod_insert hi, sum_insert hi, card_insert_of_notMem hi]
    have e : a i * ∏ j ∈ s, a j - c i * ∏ j ∈ s, c j =
        (a i - c i) * ∏ j ∈ s, a j + c i * (∏ j ∈ s, a j - ∏ j ∈ s, c j) := by ring
    rw [e]
    have hBs : B ^ s.card ≤ B ^ (s.card + 1) := pow_le_pow_right₀ hB (Nat.le_succ _)
    calc ‖(a i - c i) * ∏ j ∈ s, a j + c i * (∏ j ∈ s, a j - ∏ j ∈ s, c j)‖
        ≤ ‖a i - c i‖ * B ^ s.card + B * (B ^ s.card * ∑ j ∈ s, ‖a j - c j‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hpa (norm_nonneg _)
          · rw [norm_mul]
            exact mul_le_mul (hc i (mem_insert_self _ _)) (ih ha' hc') (norm_nonneg _) hB0
      _ ≤ B ^ (s.card + 1) * (‖a i - c i‖ + ∑ j ∈ s, ‖a j - c j‖) := by
          have h1 : 0 ≤ ∑ j ∈ s, ‖a j - c j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
          have h2 : 0 ≤ ‖a i - c i‖ := norm_nonneg _
          rw [pow_succ]
          have h3 : ‖a i - c i‖ * B ^ s.card ≤ B ^ s.card * B * ‖a i - c i‖ := by
            have := mul_nonneg (mul_nonneg h2 (pow_nonneg hB0 s.card)) (sub_nonneg.mpr hB)
            nlinarith
          nlinarith

/-- The per-form comparison of the zeta factor with the model factor. -/
private theorem norm_zeta_local_sub_model_le {x u v : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) :
    ‖(1 - x * u) * (1 - x * v) * (1 - x * u * v)⁻¹ - (1 - (u + v - u * v) * x)‖ ≤ 8 * ‖x‖ ^ 2 := by
  have hxuv : ‖x * u * v‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_mul]
    calc ‖x‖ * ‖u‖ * ‖v‖ ≤ (1 / 2) * 1 * 1 := by gcongr
      _ = 1 / 2 := by ring
  have hden : 1 / 2 ≤ ‖1 - x * u * v‖ := by
    have := norm_sub_norm_le (1 : ℂ) (x * u * v)
    simp only [norm_one] at this; linarith
  have hne : (1 - x * u * v) ≠ 0 := by
    intro h; rw [h, norm_zero] at hden; norm_num at hden
  have e : (1 - x * u) * (1 - x * v) * (1 - x * u * v)⁻¹ - (1 - (u + v - u * v) * x) =
      x ^ 2 * u * v * (1 - u) * (1 - v) * (1 - x * u * v)⁻¹ := by
    field_simp; ring
  rw [e, norm_mul, norm_inv]
  have h1u : ‖1 - u‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; linarith)
  have h1v : ‖1 - v‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; linarith)
  have hinv : ‖1 - x * u * v‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖x ^ 2 * u * v * (1 - u) * (1 - v)‖ * ‖1 - x * u * v‖⁻¹
      ≤ (‖x‖ ^ 2 * 1 * 1 * 2 * 2) * 2 := by
        gcongr
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
          gcongr
    _ = 8 * ‖x‖ ^ 2 := by ring

private theorem norm_zeta_local_le {x u v : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖(1 - x * u) * (1 - x * v) * (1 - x * u * v)⁻¹‖ ≤ 5 := by
  have hxuv : ‖x * u * v‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_mul]
    calc ‖x‖ * ‖u‖ * ‖v‖ ≤ (1 / 2) * 1 * 1 := by gcongr
      _ = 1 / 2 := by ring
  have hden : 1 / 2 ≤ ‖1 - x * u * v‖ := by
    have := norm_sub_norm_le (1 : ℂ) (x * u * v)
    simp only [norm_one] at this; linarith
  have hxu : ‖1 - x * u‖ ≤ 3 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    nlinarith [norm_nonneg x, norm_nonneg u]
  have hxv : ‖1 - x * v‖ ≤ 3 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    nlinarith [norm_nonneg x, norm_nonneg v]
  have hinv : ‖1 - x * u * v‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [norm_mul, norm_mul, norm_inv]
  calc ‖1 - x * u‖ * ‖1 - x * v‖ * ‖1 - x * u * v‖⁻¹ ≤ (3 / 2) * (3 / 2) * 2 := by gcongr
    _ ≤ 5 := by norm_num

private theorem norm_model_local_le {x u v : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖1 - (u + v - u * v) * x‖ ≤ 5 ∧ ‖(1 - (u + v - u * v) * x) - 1‖ ≤ 3 * ‖x‖ := by
  have huv : ‖u + v - u * v‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := norm_add_le u v
    nlinarith [norm_nonneg u, norm_nonneg v]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    nlinarith [norm_nonneg x, norm_nonneg (u + v - u * v)]
  · rw [sub_sub_cancel_left, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right huv (norm_nonneg _)

private theorem zFactor_eq {m : ℕ} (z : Fin m × Bool → ℂ) {p : ℕ} (hp : p ≠ 0) :
    zFactor z p = ∏ j : Fin m, ((1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(z (j, false)))) *
      (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(z (j, true)))) *
      (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(z (j, false))) * (p : ℂ) ^ (-(z (j, true))))⁻¹) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  unfold zFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  have e1 : ∀ w : ℂ, (p : ℂ) ^ (-(1 + w)) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-w) := by
    intro w
    rw [show -(1 + w) = -1 + -w by ring, Complex.cpow_add _ _ hp', Complex.cpow_neg_one]
  have e2 : (p : ℂ) ^ (-(1 + z (j, false) + z (j, true))) =
      (p : ℂ)⁻¹ * (p : ℂ) ^ (-(z (j, false))) * (p : ℂ) ^ (-(z (j, true))) := by
    rw [show -(1 + z (j, false) + z (j, true)) = -1 + -(z (j, false)) + -(z (j, true)) by ring,
      Complex.cpow_add _ _ hp', Complex.cpow_add _ _ hp', Complex.cpow_neg_one]
  rw [e1, e1, e2]

private theorem norm_cpow_neg_le_one {p : ℕ} (hp : 1 ≤ p) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖(p : ℂ) ^ (-w)‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp)
  simp only [Complex.neg_re]; linarith

private theorem norm_inv_natCast_le {p : ℕ} (hp : 2 ≤ p) : ‖(p : ℂ)⁻¹‖ ≤ 1 / 2 := by
  rw [norm_inv, Complex.norm_natCast, inv_le_comm₀ (by positivity) (by norm_num)]
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

private theorem norm_zFactor_sub_modelFactor_le {m : ℕ} {z : Fin m × Bool → ℂ}
    (hz : ∀ k, 0 ≤ (z k).re)
    {p : ℕ} (hp : 2 ≤ p) :
    ‖zFactor z p - modelFactor z p‖ ≤ 5 ^ m * (m * (8 / (p : ℝ) ^ 2)) := by
  have hx := norm_inv_natCast_le hp
  have hu : ∀ k, ‖(p : ℂ) ^ (-(z k))‖ ≤ 1 := fun k => norm_cpow_neg_le_one (by omega) (hz k)
  rw [zFactor_eq z (by omega)]
  unfold modelFactor
  set a : Fin m → ℂ := fun j => (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(z (j, false)))) *
      (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(z (j, true)))) *
      (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(z (j, false))) * (p : ℂ) ^ (-(z (j, true))))⁻¹ with ha
  set c : Fin m → ℂ := fun j => 1 - ((p : ℂ) ^ (-(z (j, false))) + (p : ℂ) ^ (-(z (j, true))) -
      (p : ℂ) ^ (-(z (j, false))) * (p : ℂ) ^ (-(z (j, true)))) / (p : ℂ) with hc
  have key := norm_prod_sub_prod_le' (univ : Finset (Fin m)) a c (B := 5) (by norm_num)
    (fun j _ => norm_zeta_local_le hx (hu _) (hu _))
    (fun j _ => by simp only [hc]; rw [div_eq_mul_inv]; exact
        (norm_model_local_le hx (hu _) (hu _)).1)
  refine key.trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  gcongr
  calc ∑ j : Fin m, ‖a j - c j‖ ≤ ∑ j : Fin m, 8 / (p : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [ha, hc]
        rw [div_eq_mul_inv]
        refine (norm_zeta_local_sub_model_le hx (hu _) (hu _)).trans_eq ?_
        rw [norm_inv, Complex.norm_natCast]; ring
    _ = m * (8 / (p : ℝ) ^ 2) := by simp

private theorem norm_modelFactor_sub_one_le {m : ℕ} {z : Fin m × Bool → ℂ} (hz : ∀ k, 0 ≤ (z k).re)
    {p : ℕ} (hp : 2 ≤ p) :
    ‖modelFactor z p - 1‖ ≤ 5 ^ m * (m * (3 / (p : ℝ))) := by
  have hx := norm_inv_natCast_le hp
  have hu : ∀ k, ‖(p : ℂ) ^ (-(z k))‖ ≤ 1 := fun k => norm_cpow_neg_le_one (by omega) (hz k)
  unfold modelFactor
  have := norm_prod_sub_prod_le' (univ : Finset (Fin m))
    (fun j => 1 - ((p : ℂ) ^ (-(z (j, false))) + (p : ℂ) ^ (-(z (j, true))) -
      (p : ℂ) ^ (-(z (j, false))) * (p : ℂ) ^ (-(z (j, true)))) / (p : ℂ)) (fun _ => 1) (B := 5)
    (by norm_num)
    (fun j _ => by rw [div_eq_mul_inv]; exact (norm_model_local_le hx (hu _) (hu _)).1)
    (fun j _ => by simp)
  rw [Finset.prod_const_one] at this
  refine this.trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  gcongr
  calc ∑ j : Fin m, ‖(1 - ((p : ℂ) ^ (-(z (j, false))) + (p : ℂ) ^ (-(z (j, true))) -
      (p : ℂ) ^ (-(z (j, false))) * (p : ℂ) ^ (-(z (j, true)))) / (p : ℂ)) - 1‖
      ≤ ∑ j : Fin m, 3 / (p : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [div_eq_mul_inv]
        refine (norm_model_local_le hx (hu _) (hu _)).2.trans_eq ?_
        rw [norm_inv, Complex.norm_natCast]; ring
    _ = m * (3 / (p : ℝ)) := by simp

/-- The constant in the per-prime comparison. -/
private noncomputable def ratioConst (m : ℕ) : ℝ :=
  2 * ((Fintype.card (Fin m × Bool → Bool) : ℝ) + 8 * m * 5 ^ m)

private theorem norm_zFactor_sub_one_le_half {m : ℕ} {z : Fin m × Bool → ℂ} (hz : ∀ k, 0 ≤ (z k).re)
    {p : ℕ} (hp : 2 ≤ p) (hP : 14 * m * 5 ^ m ≤ p) : ‖zFactor z p - 1‖ ≤ 1 / 2 := by
  have h1 := norm_zFactor_sub_modelFactor_le hz hp
  have h2 := norm_modelFactor_sub_one_le hz hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpP : (14 * m * 5 ^ m : ℝ) ≤ p := by exact_mod_cast hP
  have hp0 : (0 : ℝ) < p := by linarith
  have : ‖zFactor z p - 1‖ ≤ 5 ^ m * (m * (8 / (p : ℝ) ^ 2)) + 5 ^ m * (m * (3 / (p : ℝ))) := by
    calc ‖zFactor z p - 1‖ = ‖(zFactor z p - modelFactor z p) + (modelFactor z p - 1)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
  refine this.trans ?_
  have h8 : 8 / (p : ℝ) ^ 2 ≤ 4 / p := by
    rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith
  have hm0 : (0 : ℝ) ≤ 5 ^ m * m := by positivity
  calc 5 ^ m * (m * (8 / (p : ℝ) ^ 2)) + 5 ^ m * (m * (3 / (p : ℝ)))
      ≤ 5 ^ m * (m * (4 / (p : ℝ))) + 5 ^ m * (m * (3 / (p : ℝ))) := by gcongr
    _ = 7 * (5 ^ m * m) / p := by ring
    _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp0 (by norm_num)]
        nlinarith

private theorem norm_cFactor_div_zFactor_sub_one_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ)
    (hL : NoProportionalForms L) {z : Fin m × Bool → ℂ} (hz : ∀ k, 0 ≤ (z k).re) {p : ℕ}
    (hp : p.Prime) (hW : ¬ p ∣ W) (hM : coeffBound L < p) (hP : 14 * m * 5 ^ m ≤ p) :
    ‖cFactor W L b z p / zFactor z p - 1‖ ≤ ratioConst m / (p : ℝ) ^ 2 := by
  have hp2 := hp.two_le
  have hhalf := norm_zFactor_sub_one_le_half hz hp2 hP
  have hZ : 1 / 2 ≤ ‖zFactor z p‖ := by
    have := norm_sub_norm_le (1 : ℂ) (zFactor z p)
    rw [norm_one, norm_sub_rev] at this; linarith
  have hZ0 : zFactor z p ≠ 0 := by intro h; rw [h, norm_zero] at hZ; norm_num at hZ
  have h1 := norm_cFactor_sub_modelFactor_le W L b hL hz hp hW hM
  have h2 := norm_zFactor_sub_modelFactor_le hz hp2
  have e : cFactor W L b z p / zFactor z p - 1 =
      (cFactor W L b z p - zFactor z p) / zFactor z p := by
    field_simp
  rw [e, norm_div]
  have hnum : ‖cFactor W L b z p - zFactor z p‖ ≤
      (Fintype.card (Fin m × Bool → Bool) : ℝ) / (p : ℝ) ^ 2 + 5 ^ m * (m * (8 / (p : ℝ) ^ 2)) := by
    calc ‖cFactor W L b z p - zFactor z p‖ =
        ‖(cFactor W L b z p - modelFactor z p) - (zFactor z p - modelFactor z p)‖ := by ring_nf
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [div_le_div_iff₀ (by linarith) (by have := hp.pos; positivity)]
  unfold ratioConst
  have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by have := hp.pos; positivity
  have : ‖cFactor W L b z p - zFactor z p‖ * (p : ℝ) ^ 2 ≤
      (Fintype.card (Fin m × Bool → Bool) : ℝ) + 8 * m * 5 ^ m := by
    have := mul_le_mul_of_nonneg_right hnum hp0.le
    rw [add_mul, div_mul_cancel₀ _ hp0.ne'] at this
    calc _ ≤ _ := this
      _ = _ := by field_simp
  have hX : 0 ≤ (Fintype.card (Fin m × Bool → Bool) : ℝ) + 8 * m * 5 ^ m := by positivity
  have := mul_le_mul_of_nonneg_left hZ hX
  nlinarith

private theorem cFactor_eq_one {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (z : Fin m × Bool → ℂ)
    {p : ℕ} (hp : p.Prime) (hpW : p ∣ W) (hpb : ∀ j, ¬ (p : ℤ) ∣ b j) :
    cFactor W L b z p = 1 := by
  classical
  unfold cFactor
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [iotaP_false, localDensity_one]
  · intro e _ he
    have hex : ∃ k, e k = true := by
      by_contra h; push Not at h; exact he (funext fun k => by simpa using h k)
    rw [localDensity_iotaP_eq_zero W L b hp hpW hpb e hex]; simp
  · intro h; exact absurd (mem_univ _) h

private theorem zFactor_ne_zero {m : ℕ} {z : Fin m × Bool → ℂ} (hz : ∀ k, 0 ≤ (z k).re) {p : ℕ}
    (hp : 2 ≤ p) : zFactor z p ≠ 0 := by
  have hx := norm_inv_natCast_le hp
  have hu : ∀ k, ‖(p : ℂ) ^ (-(z k))‖ ≤ 1 := fun k => norm_cpow_neg_le_one (by omega) (hz k)
  have hne : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → (1 - w) ≠ 0 := by
    intro w hw h
    have : w = 1 := by linear_combination -h
    rw [this, norm_one] at hw; norm_num at hw
  rw [zFactor_eq z (by omega)]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  have h1 : ‖(p : ℂ)⁻¹ * (p : ℂ) ^ (-(z (j, false)))‖ ≤ 1 / 2 := by
    rw [norm_mul]
    have := mul_le_mul hx (hu (j, false)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have h2 : ‖(p : ℂ)⁻¹ * (p : ℂ) ^ (-(z (j, true)))‖ ≤ 1 / 2 := by
    rw [norm_mul]
    have := mul_le_mul hx (hu (j, true)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have h3 : ‖(p : ℂ)⁻¹ * (p : ℂ) ^ (-(z (j, false))) * (p : ℂ) ^ (-(z (j, true)))‖ ≤ 1 / 2 := by
    rw [norm_mul]
    have := mul_le_mul h1 (hu (j, true)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [norm_mul] at h1
    linarith
  exact mul_ne_zero (mul_ne_zero (hne _ h1) (hne _ h2)) (inv_ne_zero (hne _ h3))

/-- The tail of the ratio product is close to `1`, uniformly in `N`. -/
private theorem norm_prod_tail_sub_one_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (hL : NoProportionalForms L) {z : Fin m × Bool → ℂ} (hz : ∀ k, 0 ≤ (z k).re) {w : ℕ}
    (hwW : ∀ p : ℕ, p.Prime → w < p → ¬ p ∣ W) (hwM : coeffBound L ≤ w) (hwP : 14 * m * 5 ^ m ≤ w)
    (N : ℕ) :
    ‖∏ p ∈ (N.primesLE).filter (w < ·), (cFactor W L b z p / zFactor z p) - 1‖ ≤
      Real.exp (ratioConst m * (2 / ((w : ℝ) + 1))) - 1 := by
  classical
  have h := Finset.norm_prod_one_add_sub_one_le ((N.primesLE).filter (w < ·))
    (fun p => cFactor W L b z p / zFactor z p - 1)
  simp only [add_sub_cancel] at h
  refine h.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) _)
  have hC : 0 ≤ ratioConst m := by unfold ratioConst; positivity
  calc ∑ p ∈ (N.primesLE).filter (w < ·), ‖cFactor W L b z p / zFactor z p - 1‖
      ≤ ∑ p ∈ (N.primesLE).filter (w < ·), ratioConst m * ((p : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [mem_filter] at hp
        have hpr := Nat.prime_of_mem_primesLE hp.1
        rw [← div_eq_mul_inv]
        exact norm_cFactor_div_zFactor_sub_one_le W L b hL hz hpr (hwW p hpr hp.2) (by omega)
            (by omega)
    _ ≤ ∑ p ∈ Finset.Ioo w (N + 1), ratioConst m * ((p : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
        intro p hp
        simp only [mem_filter] at hp
        simp only [mem_Ioo]
        exact ⟨hp.2, Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp.1)⟩
    _ = ratioConst m * ∑ p ∈ Finset.Ioo w (N + 1), ((p : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ ratioConst m * (2 / ((w : ℝ) + 1)) := by
        gcongr; exact sum_Ioo_inv_sq_le w (N + 1)

private theorem zetaRatio_ne_zero {m : ℕ} {z : Fin m × Bool → ℂ} (hz : ∀ k, 0 < (z k).re) :
    zetaRatio z ≠ 0 := by
  unfold zetaRatio
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  have h0 := hz (j, false); have h1 := hz (j, true)
  refine div_ne_zero (riemannZeta_ne_zero_of_one_lt_re ?_)
    (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re ?_) (riemannZeta_ne_zero_of_one_lt_re ?_)) <;>
    simp only [Complex.add_re, Complex.one_re] <;> linarith

private theorem norm_tsum_div_zetaRatio_sub_le {m t : ℕ} (w : ℕ) (L : Fin m → Fin t → ℤ)
    (hL : NoProportionalForms L) (b : Fin m → ℤ) (hb : ∀ j, Nat.Coprime (b j).natAbs (primorial w))
    {z : Fin m × Bool → ℂ} {σ : ℝ} (hσ : 0 < σ) (hzσ : ∀ k, σ ≤ (z k).re)
    (hwM : coeffBound L ≤ w) (hwP : 14 * m * 5 ^ m ≤ w) :
    ‖(∑' d, cTerm (primorial w) L b z d) / zetaRatio z - ∏ p ∈ w.primesLE, (zFactor z p)⁻¹‖ ≤
      ‖∏ p ∈ w.primesLE, (zFactor z p)⁻¹‖ *
          (Real.exp (ratioConst m * (2 / ((w : ℝ) + 1))) - 1) := by
  classical
  have hz : ∀ k, 0 < (z k).re := fun k => hσ.trans_le (hzσ k)
  have hz0 : ∀ k, 0 ≤ (z k).re := fun k => (hz k).le
  set V := ∏ p ∈ w.primesLE, (zFactor z p)⁻¹
  have hP := tendsto_prod_cFactor w L hL b hb hσ hzσ
  have hQ := tendsto_prod_zFactor hz
  have hlim := (hP.div hQ (zetaRatio_ne_zero hz)).sub_const V |>.norm
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop w] with N hN
  -- split the finite product
  have hwW : ∀ p : ℕ, p.Prime → w < p → ¬ p ∣ primorial w := fun p hp hwp h =>
    absurd (hp.dvd_primorial_iff.mp h) (by omega)
  have hsplit : (∏ p ∈ N.primesLE, cFactor (primorial w) L b z p) / ∏ p ∈ N.primesLE, zFactor z p =
      V * ∏ p ∈ (N.primesLE).filter (w < ·), (cFactor (primorial w) L b z p / zFactor z p) := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_filter_mul_prod_filter_not (N.primesLE) (· ≤ w)]
    congr 1
    · have hset : (N.primesLE).filter (· ≤ w) = w.primesLE := by
        ext p; simp only [mem_filter, Nat.mem_primesLE]; constructor
        · rintro ⟨⟨_, hp⟩, hpw⟩; exact ⟨hpw, hp⟩
        · rintro ⟨hpw, hp⟩; exact ⟨⟨hpw.trans hN, hp⟩, hpw⟩
      rw [hset]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primesLE hp
      have hpW : p ∣ primorial w := hpr.dvd_primorial_iff.mpr (Nat.le_of_mem_primesLE hp)
      have hpb : ∀ j, ¬ (p : ℤ) ∣ b j := by
        intro j h
        have h1 : p ∣ (b j).natAbs := Int.natCast_dvd.mp h
        have h2 : p ∣ 1 := (Nat.Coprime.gcd_eq_one (hb j)) ▸ Nat.dvd_gcd h1 hpW
        exact hpr.one_lt.ne' (Nat.dvd_one.mp h2)
      rw [cFactor_eq_one _ L b z hpr hpW hpb, one_div]
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p; simp only [mem_filter, not_le]
  simp only [Pi.div_apply]
  rw [hsplit, ← mul_sub_one, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_prod_tail_sub_one_le _ L b hL hz0 hwW hwM hwP N) (norm_nonneg _)

private theorem tendsto_mul_riemannZeta_one_add :
    Tendsto (fun u : ℂ => u * riemannZeta (1 + u)) (𝓝[≠] 0) (𝓝 1) := by
  have hmap : Tendsto (fun u : ℂ => 1 + u) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun u : ℂ => 1 + u) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  refine (riemannZeta_residue_one.comp hmap).congr fun u => ?_
  simp

/-- The set of complex parameters with positive real parts. -/
private def posRe (m : ℕ) : Set (Fin m × Bool → ℂ) := {z | ∀ k, 0 < (z k).re}

private theorem tendsto_coord_posRe {m : ℕ} (k : Fin m × Bool) :
    Tendsto (fun z : Fin m × Bool → ℂ => z k) (𝓝[posRe m] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((continuous_apply k).tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    intro h; have := hz k; rw [show z k = 0 from h] at this; simp at this

private theorem tendsto_coord_add_posRe {m : ℕ} (j : Fin m) :
    Tendsto (fun z : Fin m × Bool → ℂ => z (j, false) + z (j, true)) (𝓝[posRe m] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun z : Fin m × Bool → ℂ => z (j, false) + z (j, true)) (𝓝 0) (𝓝 (0 + 0)) :=
      ((continuous_apply (j, false)).tendsto 0).add ((continuous_apply (j, true)).tendsto 0)
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    intro h
    have h1 := hz (j, false); have h2 := hz (j, true)
    have := congrArg Complex.re (show z (j, false) + z (j, true) = 0 from h)
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith

private theorem tendsto_zetaRatio_div {m : ℕ} :
    Tendsto (fun z : Fin m × Bool → ℂ => zetaRatio z /
      ∏ j : Fin m, (z (j, false) * z (j, true) / (z (j, false) + z (j, true))))
      (𝓝[posRe m] 0) (𝓝 1) := by
  have hφ := tendsto_mul_riemannZeta_one_add
  have h : Tendsto (fun z : Fin m × Bool → ℂ => ∏ j : Fin m,
      ((z (j, false) + z (j, true)) * riemannZeta (1 + (z (j, false) + z (j, true)))) /
        ((z (j, false) * riemannZeta (1 + z (j, false))) *
            (z (j, true) * riemannZeta (1 + z (j, true)))))
      (𝓝[posRe m] 0) (𝓝 (∏ _j : Fin m, (1 : ℂ) / (1 * 1))) := by
    apply tendsto_finsetProd
    intro j _
    exact (hφ.comp (tendsto_coord_add_posRe j)).div
      ((hφ.comp (tendsto_coord_posRe (j, false))).mul (hφ.comp (tendsto_coord_posRe (j, true))))
      (by norm_num)
  simp only [div_one, mul_one, Finset.prod_const_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  unfold zetaRatio
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h0 : z (j, false) ≠ 0 := fun h => by have := hz (j, false); rw [h] at this; simp at this
  have h1 : z (j, true) ≠ 0 := fun h => by have := hz (j, true); rw [h] at this; simp at this
  have h01 : z (j, false) + z (j, true) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith [hz (j, false), hz (j, true)]
  have hre : ∀ w : ℂ, 0 < w.re → riemannZeta (1 + w) ≠ 0 := fun w hw =>
    riemannZeta_ne_zero_of_one_lt_re (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have hz0 := hre _ (hz (j, false))
  have hz1 := hre _ (hz (j, true))
  rw [add_assoc]
  field_simp

private theorem zFactor_zero {m : ℕ} {p : ℕ} (hp : 2 ≤ p) :
    zFactor (0 : Fin m × Bool → ℂ) p = (1 - (p : ℂ)⁻¹) ^ m := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hx : (1 - (p : ℂ)⁻¹) ≠ 0 := by
    intro h
    have h1 : (p : ℂ)⁻¹ = 1 := by linear_combination -h
    have := norm_inv_natCast_le hp
    rw [h1, norm_one] at this; norm_num at this
  unfold zFactor
  simp only [Pi.zero_apply, add_zero, Complex.cpow_neg_one]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  field_simp

private theorem tendsto_zFactor {m : ℕ} {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun z : Fin m × Bool → ℂ => zFactor z p) (𝓝 0)
        (𝓝 (zFactor (0 : Fin m × Bool → ℂ) p)) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hco : ∀ k : Fin m × Bool, Tendsto (fun z : Fin m × Bool → ℂ => z k) (𝓝 0) (𝓝 0) :=
    fun k => (continuous_apply k).tendsto 0
  have hx : (1 - (p : ℂ) ^ (-(1 + (0 : ℂ) + 0))) ≠ 0 := by
    simp only [add_zero, Complex.cpow_neg_one]
    intro h
    have h1 : (p : ℂ)⁻¹ = 1 := by linear_combination -h
    have := norm_inv_natCast_le hp
    rw [h1, norm_one] at this; norm_num at this
  unfold zFactor
  apply tendsto_finsetProd
  intro j _
  have t0 : Tendsto (fun z : Fin m × Bool → ℂ => 1 - (p : ℂ) ^ (-(1 + z (j, false)))) (𝓝 0)
      (𝓝 (1 - (p : ℂ) ^ (-(1 + (0 : ℂ))))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.add (hco _)).neg.const_cpow (Or.inl hp'))
  have t1 : Tendsto (fun z : Fin m × Bool → ℂ => 1 - (p : ℂ) ^ (-(1 + z (j, true)))) (𝓝 0)
      (𝓝 (1 - (p : ℂ) ^ (-(1 + (0 : ℂ))))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.add (hco _)).neg.const_cpow (Or.inl hp'))
  have t2 : Tendsto
      (fun z : Fin m × Bool → ℂ => (1 - (p : ℂ) ^ (-(1 + z (j, false) + z (j, true))))⁻¹)
      (𝓝 0) (𝓝 (1 - (p : ℂ) ^ (-(1 + (0 : ℂ) + 0)))⁻¹) :=
    (tendsto_const_nhds.sub (((tendsto_const_nhds.add (hco _)).add (hco _)).neg.const_cpow
      (Or.inl hp'))).inv₀ hx
  simpa using (t0.mul t1).mul t2

private theorem prod_one_sub_inv_primesLE (w : ℕ) :
    ∏ p ∈ w.primesLE, (1 - (p : ℂ)⁻¹) = (Nat.totient (primorial w) : ℂ) / (primorial w : ℂ) := by
  have h := Nat.totient_mul_prod_primeFactors (primorial w)
  rw [primeFactors_primorial] at h
  have hW : ((_root_.primorial w : ℕ) : ℂ) ≠ 0 := by exact_mod_cast primorial_ne_zero w
  have hP : (∏ p ∈ w.primesLE, (p : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero
  have hc : ((Nat.totient (_root_.primorial w) : ℕ) : ℂ) * ∏ p ∈ w.primesLE, (p : ℂ) =
      ((_root_.primorial w : ℕ) : ℂ) * ∏ p ∈ w.primesLE, ((p : ℂ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℂ)) h
    push_cast at this
    rw [this]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primesLE hp).one_lt.le, Nat.cast_one]
  rw [eq_div_iff hW]
  have e : ∏ p ∈ w.primesLE, (1 - (p : ℂ)⁻¹) =
      (∏ p ∈ w.primesLE, ((p : ℂ) - 1)) / ∏ p ∈ w.primesLE, (p : ℂ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero
    field_simp
  rw [e, div_mul_eq_mul_div, div_eq_iff hP]
  linear_combination -hc

private theorem tendsto_smallPrimes {m : ℕ} (w : ℕ) :
    Tendsto (fun z : Fin m × Bool → ℂ => ∏ p ∈ w.primesLE, (zFactor z p)⁻¹) (𝓝 0)
      (𝓝 (((primorial w : ℂ) / (Nat.totient (primorial w) : ℂ)) ^ m)) := by
  have hlim : Tendsto (fun z : Fin m × Bool → ℂ => ∏ p ∈ w.primesLE, (zFactor z p)⁻¹) (𝓝 0)
      (𝓝 (∏ p ∈ w.primesLE, (zFactor (0 : Fin m × Bool → ℂ) p)⁻¹)) := by
    apply tendsto_finsetProd
    intro p hp
    have hp2 := (Nat.prime_of_mem_primesLE hp).two_le
    exact (tendsto_zFactor hp2).inv₀ (zFactor_ne_zero (fun k => le_rfl) hp2)
  convert hlim using 2
  rw [Finset.prod_congr rfl fun p hp => by rw [zFactor_zero (Nat.prime_of_mem_primesLE hp).two_le],
    Finset.prod_inv_distrib, Finset.prod_pow, prod_one_sub_inv_primesLE, ← inv_pow, inv_div]

private theorem zParam_re (R ξ : ℝ) : (zParam R ξ).re = 1 / Real.log R := by
  unfold zParam
  rw [Complex.div_ofReal_re]
  simp

private theorem norm_zParam_le {R : ℝ} (hR : 0 < Real.log R) (ξ : ℝ) :
    ‖zParam R ξ‖ ≤ (1 + 2 * Real.pi * |ξ|) / Real.log R := by
  unfold zParam
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  simp

private theorem norm_three_sub_one_le {a c e : ℂ} {ε : ℝ} (hε : 0 < ε) (ha : ‖a‖ ≤ min ε 1 / 4)
    (hc : ‖c‖ ≤ min ε 1 / 4) (he : ‖e‖ ≤ min ε 1 / 4) :
    ‖(1 + a) * (1 + c) * (1 + e) - 1‖ ≤ ε := by
  set δ := min ε 1 / 4 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by rw [hδ]; have := min_le_right ε 1; linarith
  have hδε : 4 * δ ≤ ε := by rw [hδ]; have := min_le_left ε 1; linarith
  have e1 : (1 + a) * (1 + c) * (1 + e) - 1 = a + c + e + (a * c + a * e + c * e) + a * c * e := by
      ring
  rw [e1]
  have hac : ‖a * c‖ ≤ δ * δ := by rw [norm_mul]; exact mul_le_mul ha hc (norm_nonneg _) hδ0
  have hae : ‖a * e‖ ≤ δ * δ := by rw [norm_mul]; exact mul_le_mul ha he (norm_nonneg _) hδ0
  have hce : ‖c * e‖ ≤ δ * δ := by rw [norm_mul]; exact mul_le_mul hc he (norm_nonneg _) hδ0
  have hace : ‖a * c * e‖ ≤ δ * δ * δ := by
    rw [norm_mul]; exact mul_le_mul hac he (norm_nonneg _) (by positivity)
  calc ‖a + c + e + (a * c + a * e + c * e) + a * c * e‖
      ≤ ‖a‖ + ‖c‖ + ‖e‖ + (‖a * c‖ + ‖a * e‖ + ‖c * e‖) + ‖a * c * e‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))) le_rfl)
    _ ≤ δ + δ + δ + (δ * δ + δ * δ + δ * δ) + δ * δ * δ := by gcongr
    _ ≤ 4 * δ := by nlinarith
    _ ≤ ε := hδε

/-- **Euler product asymptotic** (Conlon–Fox–Zhao, Eqs. (32)–(40); Goldston–Yıldırım;
Tao). For a system `L` with `NoProportionalForms L` (every row nonzero, `∀ j, ∃ r, L j r ≠ 0`,
and no two rows proportional) and every `ε > 0`, there is `w₀` such that for every `w ≥ w₀` there
is `R₀ ≥ exp 1` such that for every `R ≥ R₀`, the complex squarefree Dirichlet series attached to
the `W`-tricked forms converges and is within relative error `ε` of
`(W / φ(W)) ^ m ∏_j z_{j,0} z_{j,1} / (z_{j,0} + z_{j,1})`, uniformly in shifts `b j` with
`Nat.Coprime (b j).natAbs (primorial w)` for every `j` and in frequencies `|ξ_k| ≤ √(log R)`,
where `W = primorial w` and `z = zParam R ξ`. -/
public theorem euler_product_dirichlet_asymptotic {m t : ℕ}
    (L : Fin m → Fin t → ℤ) (hL : NoProportionalForms L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧
      ∀ (R : ℝ), R₀ ≤ R →
      ∀ (b : Fin m → ℤ), (∀ j, Nat.Coprime (b j).natAbs (primorial w)) →
      ∀ (ξ : Fin m × Bool → ℝ), (∀ k, |ξ k| ≤ Real.sqrt (Real.log R)) →
        let W := primorial w
        (Summable fun d : Fin m × Bool → ℕ =>
          if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
            (localDensity W L b d : ℂ) *
              ∏ k : Fin m × Bool, ((ArithmeticFunction.moebius (d k) : ℂ) *
                ((d k : ℂ) ^ (-(zParam R (ξ k)))))
          else 0) ∧
        ‖(∑' d : Fin m × Bool → ℕ,
            if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
              (localDensity W L b d : ℂ) *
                ∏ k : Fin m × Bool, ((ArithmeticFunction.moebius (d k) : ℂ) *
                  ((d k : ℂ) ^ (-(zParam R (ξ k)))))
            else 0)
          - (((W : ℂ) / (Nat.totient W : ℂ)) ^ m *
             ∏ j : Fin m,
               (zParam R (ξ (j, false)) * zParam R (ξ (j, true)) /
                 (zParam R (ξ (j, false)) + zParam R (ξ (j, true)))))‖
          ≤ ε * (((W : ℝ) / (Nat.totient W : ℝ)) ^ m *
             ∏ j : Fin m,
               (‖zParam R (ξ (j, false))‖ * ‖zParam R (ξ (j, true))‖ /
                 ‖zParam R (ξ (j, false)) + zParam R (ξ (j, true))‖)) := by
  classical
  set δε : ℝ := min ε 1 / 4 with hδε
  have hδε0 : 0 < δε := by positivity
  set C : ℝ := ratioConst m with hC
  have hC0 : 0 ≤ C := by rw [hC]; unfold ratioConst; positivity
  have hlog1 : 0 < Real.log (1 + δε) := Real.log_pos (by linarith)
  refine ⟨max (coeffBound L) (max (14 * m * 5 ^ m) ⌈2 * C / Real.log (1 + δε)⌉₊), ?_⟩
  intro w hw
  have hwM : coeffBound L ≤ w := le_trans (le_max_left _ _) hw
  have hwP : 14 * m * 5 ^ m ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
  have hwC : 2 * C / Real.log (1 + δε) ≤ w := by
    have h1 : ⌈2 * C / Real.log (1 + δε)⌉₊ ≤ w :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  -- tail bound
  have hη : Real.exp (C * (2 / ((w : ℝ) + 1))) - 1 ≤ δε := by
    have : C * (2 / ((w : ℝ) + 1)) ≤ Real.log (1 + δε) := by
      rw [div_le_iff₀ hlog1] at hwC
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have := Real.exp_le_exp.mpr this
    rw [Real.exp_log (by linarith)] at this
    linarith
  -- the small-prime factor
  set V₀ : ℂ := ((primorial w : ℂ) / (Nat.totient (primorial w) : ℂ)) ^ m with hV₀
  have hφ0 : (Nat.totient (primorial w) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (primorial_pos w)).ne'
  have hV₀0 : V₀ ≠ 0 := pow_ne_zero _ (div_ne_zero (by exact_mod_cast (primorial_pos w).ne') hφ0)
  have hV₀pos : 0 < ‖V₀‖ := norm_pos_iff.mpr hV₀0
  obtain ⟨δ₁, hδ₁, hV⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_smallPrimes (m := m) w) (δε * ‖V₀‖)
    (by positivity)
  obtain ⟨δ₂, hδ₂, hZ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_zetaRatio_div (m := m)) δε hδε0
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  set K : ℝ := max 1 (((1 + 2 * Real.pi) / δ) ^ 2 + 1) with hK
  refine ⟨Real.exp K, Real.exp_le_exp.mpr (le_max_left _ _), ?_⟩
  intro R hR b hb ξ hξ
  have hRpos : 0 < R := (Real.exp_pos K).trans_le hR
  have hlogR : K ≤ Real.log R := by
    rw [← Real.log_exp K]; exact Real.log_le_log (Real.exp_pos K) hR
  have hL1 : 1 ≤ Real.log R := (le_max_left _ _).trans hlogR
  have hL0 : 0 < Real.log R := by linarith
  set z : Fin m × Bool → ℂ := fun k => zParam R (ξ k) with hz
  have hzre : ∀ k, (z k).re = 1 / Real.log R := fun k => zParam_re R (ξ k)
  have hσ : (0 : ℝ) < 1 / Real.log R := by positivity
  have hzσ : ∀ k, 1 / Real.log R ≤ (z k).re := fun k => (hzre k).ge
  have hzpos : ∀ k, 0 < (z k).re := fun k => by rw [hzre k]; exact hσ
  -- smallness of z
  have hsmall : ∀ k, ‖z k‖ < δ := by
    intro k
    have h1 := norm_zParam_le hL0 (ξ k)
    have hsq : Real.sqrt (Real.log R) ^ 2 = Real.log R := Real.sq_sqrt hL0.le
    have hs1 : 1 ≤ Real.sqrt (Real.log R) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hL1
    have hspos : 0 < Real.sqrt (Real.log R) := by linarith
    have h2 : (1 + 2 * Real.pi * |ξ k|) / Real.log R ≤ (1 + 2 * Real.pi) / Real.sqrt
        (Real.log R) := by
      rw [div_le_div_iff₀ hL0 hspos]
      have hξk := hξ k
      have := Real.pi_pos
      nlinarith [mul_le_mul_of_nonneg_left hξk (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have h3 : (1 + 2 * Real.pi) / Real.sqrt (Real.log R) < δ := by
      rw [div_lt_iff₀ hspos]
      have hK2 : ((1 + 2 * Real.pi) / δ) ^ 2 < Real.log R :=
        lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hlogR)
      have : (1 + 2 * Real.pi) / δ < Real.sqrt (Real.log R) := by
        rw [← hsq] at hK2
        exact lt_of_pow_lt_pow_left₀ 2 hspos.le hK2
      rw [div_lt_iff₀ hδ0] at this
      linarith
    exact h1.trans_lt (h2.trans_lt h3)
  have hdist : dist z 0 < δ := by
    rw [dist_pi_lt_iff hδ0]
    intro k; rw [Pi.zero_apply, dist_zero_right]; exact hsmall k
  have hdist₁ : dist z 0 < δ₁ := hdist.trans_le (min_le_left _ _)
  have hdist₂ : dist z 0 < δ₂ := hdist.trans_le (min_le_right _ _)
  -- the three closeness facts
  set V : ℂ := ∏ p ∈ w.primesLE, (zFactor z p)⁻¹ with hVdef
  have hV0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    inv_ne_zero (zFactor_ne_zero (fun k => (hzpos k).le) (Nat.prime_of_mem_primesLE hp).two_le)
  have hVc : ‖V - V₀‖ < δε * ‖V₀‖ := by
    have := hV hdist₁; rwa [dist_eq_norm] at this
  set Y : ℂ := ∏ j : Fin m, (z (j, false) * z (j, true) / (z (j, false) + z (j, true))) with hYdef
  have hZc : ‖zetaRatio z / Y - 1‖ < δε := by
    have := hZ (show z ∈ posRe m from hzpos) hdist₂; rwa [dist_eq_norm] at this
  have hY0 : Y ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h0 : z (j, false) ≠ 0 := fun h => by have := hzpos (j, false); rw [h] at this; simp at this
    have h1 : z (j, true) ≠ 0 := fun h => by have := hzpos (j, true); rw [h] at this; simp at this
    have h01 : z (j, false) + z (j, true) ≠ 0 := by
      intro h; have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.zero_re] at this
      linarith [hzpos (j, false), hzpos (j, true)]
    exact div_ne_zero (mul_ne_zero h0 h1) h01
  have hZ0 := zetaRatio_ne_zero hzpos
  set S : ℂ := ∑' d, cTerm (primorial w) L b z d with hSdef
  have hSc := norm_tsum_div_zetaRatio_sub_le w L hL b hb hσ hzσ hwM hwP
  rw [← hSdef, ← hVdef] at hSc
  -- assemble
  have hstmt : (fun d : Fin m × Bool → ℕ =>
      if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
        (localDensity (primorial w) L b d : ℂ) *
          ∏ k : Fin m × Bool,
              ((ArithmeticFunction.moebius (d k) : ℂ) * ((d k : ℂ) ^ (-(zParam R (ξ k)))))
      else 0) = cTerm (primorial w) L b z := rfl
  simp only []
  rw [hstmt]
  refine ⟨summable_cTerm w L hL b hb hσ hzσ, ?_⟩
  rw [← hSdef]
  set a : ℂ := zetaRatio z / Y - 1
  set c : ℂ := V / V₀ - 1
  set e : ℂ := S / (zetaRatio z * V) - 1
  have ha : ‖a‖ ≤ δε := hZc.le
  have hc : ‖c‖ ≤ δε := by
    have : c = (V - V₀) / V₀ := by simp only [c]; field_simp
    rw [this, norm_div, div_le_iff₀ hV₀pos]; exact hVc.le
  have he : ‖e‖ ≤ δε := by
    have : e = (S / zetaRatio z - V) / V := by simp only [e]; field_simp
    rw [this, norm_div, div_le_iff₀ (norm_pos_iff.mpr hV0)]
    calc ‖S / zetaRatio z - V‖ ≤ ‖V‖ * (Real.exp (C * (2 / ((w : ℝ) + 1))) - 1) := hSc
      _ ≤ ‖V‖ * δε := by gcongr
      _ = δε * ‖V‖ := mul_comm _ _
  have hkey : S - V₀ * Y = V₀ * Y * ((1 + a) * (1 + c) * (1 + e) - 1) := by
    simp only [a, c, e]; field_simp; ring
  have hnormV₀ : ‖V₀‖ = ((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) ^ m := by
    rw [hV₀, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hnormY : ‖Y‖ = ∏ j : Fin m,
      (‖z (j, false)‖ * ‖z (j, true)‖ / ‖z (j, false) + z (j, true)‖) := by
    rw [hYdef, norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_div, norm_mul]
  calc ‖S - V₀ * Y‖ = ‖V₀‖ * ‖Y‖ * ‖(1 + a) * (1 + c) * (1 + e) - 1‖ := by
        rw [hkey, norm_mul, norm_mul]
    _ ≤ ‖V₀‖ * ‖Y‖ * ε := by gcongr; exact norm_three_sub_one_le hε ha hc he
    _ = ε * (((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) ^ m *
          ∏ j : Fin m, (‖z (j, false)‖ * ‖z (j, true)‖ / ‖z (j, false) + z (j, true)‖)) := by
        rw [hnormV₀, hnormY]; ring

end

end MathlibExt.NumberTheory.GreenTao
