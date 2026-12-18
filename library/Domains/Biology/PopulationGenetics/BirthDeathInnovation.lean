/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.ODE.PathDiffusionDecay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Equilibrium of the birth, death and innovation model

The master birth, death and innovation model (BDIM) of Karev, Wolf, Rzhetsky, Berezovskaya and
Koonin (2002) follows the numbers `f i` of gene families with `i` members, `1 ≤ i ≤ N`: a family
of size `i` gains a member at rate `lam i` and loses one at rate `del i`, a singleton that loses
its member disappears, and new singletons arise at rate `ν`. The model is the linear system
`f' = bdimField N lam del ν f` (`IsSolution`), and the simple BDIM is the case `lam i = b i`,
`del i = d i`, with per-member rates `b` and `d` (the source's `λ` and `δ`).

## Main definitions

* `bdimField N lam del ν f i`: the right-hand side of the master BDIM.
* `bdimEquilibrium lam del ν i`: `(ν / del i) ∏_{j=1}^{i-1} lam j / del j`.
* `IsSolution N lam del ν f`: `f` solves the master BDIM on `[0, ∞)`.

## Main results

* `bdim_equilibrium_spec`: for `N ≥ 2` and positive rates, `bdimEquilibrium` is the unique
  equilibrium of the master BDIM, it is positive, the total `F = ∑ f i` of every solution obeys
  `F' = ν - del 1 f 1`, and the equilibrium is globally exponentially stable, with explicit rate
  and constants. For the simple BDIM with `θ = b / d`, `f i = (ν / b) θ ^ i / i`, the
  frequencies are `p i = (θ ^ i / i) / ∑ θ ^ j / j`, the balanced case `θ = 1` gives
  `p i = (i ∑ 1 / j)⁻¹`, and the frequencies follow a power law `C i ^ (-γ)` only for `θ = 1` and
  `γ = 1`, exactly for `N ≥ 3` and asymptotically as `i → ∞`.

## Implementation notes

Classes are natural numbers and sums run over `Finset.Icc 1 N`. The model is linear, and the
deviation `x = f - f_eq` of a solution from the equilibrium is a weighted diffusion on the path
`1, …, N` with an absorbing end: with `a i = del i f_eq i`, which equals
`lam (i - 1) f_eq (i - 1)` by the flux balance of the equilibrium, the net flux from class `i - 1`
into class `i` is
`lam (i - 1) x (i - 1) - del i x i = a i (x (i - 1) / f_eq (i - 1) - x i / f_eq i)`. Its energy
`∑ x i² / f_eq i` decays at the explicit rate of
`MathlibExt.Analysis.ODE.PathDiffusion.pathDiffusion_decay`, which proves global exponential
stability without computing the spectrum of the system matrix (the source argues through the
signs of its leading principal minors). Solutions are taken on `[0, ∞)`, with derivatives within
`[0, ∞)`, and they may take any real values.

On `{1, 2}` every positive distribution is a power law `C i ^ (-γ)`, so the exact power-law
reading needs `N ≥ 3`. The asymptotic reading uses the source's notation `q i ~ s i` for
`q i / s i → c` with `0 < c < ∞`, applied to the equilibrium sizes of the simple BDIM, which do
not depend on `N`.

## References

* G. P. Karev, Y. I. Wolf, A. Y. Rzhetsky, F. S. Berezovskaya and E. V. Koonin, "Birth and death
  of protein domains: a simple model of evolution explains power law behavior", BMC Evol. Biol. 2
  (2002) 18, Eqs. (2.1)–(2.3), (3.1)–(3.8), Propositions 1 and 2.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Real
open scoped Topology

namespace Domains.Biology.PopulationGenetics.BirthDeathInnovation

/-- **Right-hand side of the master birth, death and innovation model.** For a natural number
$N$, birth rates $\lambda : \mathbb{N} \to \mathbb{R}$ (`lam`), death rates
$\delta : \mathbb{N} \to \mathbb{R}$ (`del`), an innovation rate $\nu$, class sizes
$f : \mathbb{N} \to \mathbb{R}$ and a class $i$, the number
$-(\lambda_1 + \delta_1) f_1 + \delta_2 f_2 + \nu$ if $i = 1$,
$\lambda_{i-1} f_{i-1} - (\lambda_i + \delta_i) f_i + \delta_{i+1} f_{i+1}$ if $i \ne 1$ and
$i < N$, and $\lambda_{N-1} f_{N-1} - \delta_N f_N$ otherwise.

Source: introduced here, for the master BDIM of G. P. Karev, Y. I. Wolf, A. Y. Rzhetsky,
F. S. Berezovskaya and E. V. Koonin, "Birth and death of protein domains: a simple model of
evolution explains power law behavior", BMC Evol. Biol. 2 (2002) 18, Eq. (2.2), which is stated
there for the classes $1 \le i \le N$ of families with $i$ domains, with birth rates $\lambda_i$,
death rates $\delta_i$ and innovation rate $\nu$. -/
noncomputable def bdimField (N : ℕ) (lam del : ℕ → ℝ) (ν : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 1 then -(lam 1 + del 1) * f 1 + del 2 * f 2 + ν
  else if i < N then lam (i - 1) * f (i - 1) - (lam i + del i) * f i + del (i + 1) * f (i + 1)
  else lam (N - 1) * f (N - 1) - del N * f N

/-- **Equilibrium of the master birth, death and innovation model.** For birth rates
$\lambda : \mathbb{N} \to \mathbb{R}$ (`lam`), death rates $\delta : \mathbb{N} \to \mathbb{R}$
(`del`), an innovation rate $\nu$ and a class $i$, the number
$(\nu / \delta_i) \prod_{j=1}^{i-1} \lambda_j / \delta_j$, with $x / 0$ read as $0$.

Source: introduced here, for the equilibrium (3.2) of the master BDIM in G. P. Karev et al.,
BMC Evol. Biol. 2 (2002) 18, Proposition 1, which is stated there for the classes
$1 \le i \le N$. -/
noncomputable def bdimEquilibrium (lam del : ℕ → ℝ) (ν : ℝ) (i : ℕ) : ℝ :=
  ν / del i * ∏ j ∈ Ico 1 i, lam j / del j

/-- **Solution of the master birth, death and innovation model.** A function
$f : \mathbb{R} \to \mathbb{N} \to \mathbb{R}$ solves the master BDIM with $N$ classes, birth
rates `lam`, death rates `del` and innovation rate $\nu$ if, at every time $t \ge 0$ and for
every class $1 \le i \le N$, the class size $s \mapsto f(s)(i)$ has derivative
`bdimField N lam del ν (f t) i` within $[0, \infty)$.

Source: introduced here, for the solutions of the master BDIM (2.2) of G. P. Karev et al.,
BMC Evol. Biol. 2 (2002) 18, which is stated there for class sizes $f_i(t)$ that are functions
of continuous time $t$. -/
def IsSolution (N : ℕ) (lam del : ℕ → ℝ) (ν : ℝ) (f : ℝ → ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ i ∈ Icc 1 N,
    HasDerivWithinAt (fun s => f s i) (bdimField N lam del ν (f t) i) (Set.Ici 0) t

/-! ### The flux form of the model -/

-- The net flux from class `i - 1` into class `i`; class `0` stands for the extinct families.
private noncomputable def bdimFlux (N : ℕ) (lam del f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 1 then -(del 1 * f 1) else if i ≤ N then lam (i - 1) * f (i - 1) - del i * f i else 0

private theorem bdimFlux_succ_N {N : ℕ} (hN : 1 ≤ N) (lam del f : ℕ → ℝ) :
    bdimFlux N lam del f (N + 1) = 0 := by
  have h1 : N ≠ 0 := by omega
  simp [bdimFlux, h1]

-- Every equation of the model is innovation plus the net flux in minus the net flux out.
private theorem bdimField_eq_flux {N : ℕ} (hN : 2 ≤ N) (lam del : ℕ → ℝ) (ν : ℝ) (f : ℕ → ℝ)
    {i : ℕ} (hi : i ∈ Icc 1 N) :
    bdimField N lam del ν f i =
      (if i = 1 then ν else 0) + bdimFlux N lam del f i - bdimFlux N lam del f (i + 1) := by
  have hi' := mem_Icc.1 hi
  by_cases h1 : i = 1
  · subst h1
    have h2 : 1 + 1 ≤ N := hN
    simp [bdimField, bdimFlux, h2]
    ring
  · by_cases hlt : i < N
    · have hle : i + 1 ≤ N := hlt
      have hi0 : i ≠ 0 := by omega
      simp [bdimField, bdimFlux, h1, hlt, hle, hi'.2, hi0]
      ring
    · have hiN : i = N := by omega
      have hN1 : N ≠ 1 := by omega
      have hnle : ¬N + 1 ≤ N := by omega
      have hN0 : N ≠ 0 := by omega
      rw [hiN]
      simp [bdimField, bdimFlux, hN1, hnle, hN0]

private theorem sum_sub_succ (N : ℕ) (B : ℕ → ℝ) :
    ∑ i ∈ Icc 1 N, (B i - B (i + 1)) = B 1 - B (N + 1) := by
  rw [← Ico_add_one_right_eq_Icc, ← zero_add 1, ← sum_Ico_add' (fun i => B i - B (i + 1)) 0 N 1,
    ← range_eq_Ico]
  exact sum_range_sub' (fun k => B (k + 1)) N

-- Summing the equations: the total changes by innovation minus the death of singletons.
private theorem sum_bdimField {N : ℕ} (hN : 2 ≤ N) (lam del : ℕ → ℝ) (ν : ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 N, bdimField N lam del ν f i = ν - del 1 * f 1 := by
  rw [sum_congr rfl fun i hi => bdimField_eq_flux hN lam del ν f hi]
  have h1 : (1 : ℕ) ∈ Icc 1 N := mem_Icc.2 ⟨le_rfl, by omega⟩
  simp_rw [add_sub_assoc, sum_add_distrib, sum_sub_succ]
  rw [bdimFlux_succ_N (by omega), sum_ite_eq' (Icc 1 N) 1 fun _ => ν]
  simp [h1, bdimFlux]
  ring

/-! ### The equilibrium -/

section Equilibrium

variable {N : ℕ} {lam del : ℕ → ℝ} {ν : ℝ}

private theorem del_mul_bdimEquilibrium {i : ℕ} (hi : del i ≠ 0) :
    del i * bdimEquilibrium lam del ν i = ν * ∏ j ∈ Ico 1 i, lam j / del j := by
  rw [bdimEquilibrium]
  field_simp

-- The flux balance of the equilibrium.
private theorem bdimEquilibrium_balance {i : ℕ} (hi : 2 ≤ i) (hdi : del i ≠ 0)
    (hdi' : del (i - 1) ≠ 0) :
    lam (i - 1) * bdimEquilibrium lam del ν (i - 1) = del i * bdimEquilibrium lam del ν i := by
  rw [del_mul_bdimEquilibrium hdi, bdimEquilibrium]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [prod_Ico_succ_top (by omega : 1 ≤ k), Nat.add_sub_cancel]
  rw [Nat.add_sub_cancel] at hdi'
  field_simp

private theorem bdimEquilibrium_pos (hlam : ∀ i ∈ Ico 1 N, 0 < lam i)
    (hdel : ∀ i ∈ Icc 1 N, 0 < del i) (hν : 0 < ν) {i : ℕ} (hi : i ∈ Icc 1 N) :
    0 < bdimEquilibrium lam del ν i := by
  have hi' := mem_Icc.1 hi
  refine mul_pos (div_pos hν (hdel i hi)) (prod_pos fun j hj => ?_)
  have hj' := mem_Ico.1 hj
  exact div_pos (hlam j (mem_Ico.2 ⟨hj'.1, by omega⟩)) (hdel j (mem_Icc.2 ⟨hj'.1, by omega⟩))

private theorem bdimFlux_bdimEquilibrium (hdel : ∀ i ∈ Icc 1 N, 0 < del i) {i : ℕ}
    (hi : 2 ≤ i) (hiN : i ≤ N) : bdimFlux N lam del (bdimEquilibrium lam del ν) i = 0 := by
  have h1 : i ≠ 1 := by omega
  simp only [bdimFlux, h1, hiN, ↓reduceIte]
  rw [bdimEquilibrium_balance hi (hdel i (mem_Icc.2 ⟨by omega, hiN⟩)).ne'
    (hdel (i - 1) (mem_Icc.2 ⟨by omega, by omega⟩)).ne', sub_self]

private theorem bdimFlux_one_bdimEquilibrium (hdel : ∀ i ∈ Icc 1 N, 0 < del i) (hN : 1 ≤ N) :
    bdimFlux N lam del (bdimEquilibrium lam del ν) 1 = -ν := by
  simp only [bdimFlux, ↓reduceIte]
  rw [del_mul_bdimEquilibrium (hdel 1 (mem_Icc.2 ⟨le_rfl, hN⟩)).ne']
  simp

private theorem bdimField_bdimEquilibrium (hN : 2 ≤ N) (hdel : ∀ i ∈ Icc 1 N, 0 < del i)
    {i : ℕ} (hi : i ∈ Icc 1 N) : bdimField N lam del ν (bdimEquilibrium lam del ν) i = 0 := by
  have hi' := mem_Icc.1 hi
  rw [bdimField_eq_flux hN lam del ν _ hi]
  have hnext : bdimFlux N lam del (bdimEquilibrium lam del ν) (i + 1) = 0 := by
    rcases Nat.lt_or_ge i N with h | h
    · exact bdimFlux_bdimEquilibrium hdel (by omega) h
    · rw [show i = N by omega]
      exact bdimFlux_succ_N (by omega) lam del _
  rw [hnext]
  by_cases h1 : i = 1
  · subst h1
    rw [bdimFlux_one_bdimEquilibrium hdel (by omega)]
    simp
  · rw [bdimFlux_bdimEquilibrium hdel (by omega) hi'.2]
    simp [h1]

-- Every equilibrium is `bdimEquilibrium`: the flux balance runs downwards from class `N`, and
-- the first equation then fixes `f 1 = ν / δ 1`.
private theorem eq_bdimEquilibrium (hN : 2 ≤ N) (hdel : ∀ i ∈ Icc 1 N, 0 < del i)
    {g : ℕ → ℝ} (hg : ∀ i ∈ Icc 1 N, bdimField N lam del ν g i = 0) :
    ∀ i ∈ Icc 1 N, g i = bdimEquilibrium lam del ν i := by
  have hB : ∀ k i, i + k = N + 1 → 2 ≤ i → bdimFlux N lam del g i = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hik _
      rw [show i = N + 1 by omega]
      exact bdimFlux_succ_N (by omega) lam del g
    | succ k ih =>
      intro i hik hi2
      have hnext := ih (i + 1) (by omega) (by omega)
      have hfield := hg i (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [bdimField_eq_flux hN lam del ν g (mem_Icc.2 ⟨by omega, by omega⟩), hnext] at hfield
      have h1 : i ≠ 1 := by omega
      simpa [h1] using hfield
  have hB' : ∀ i, 2 ≤ i → i ≤ N + 1 → bdimFlux N lam del g i = 0 :=
    fun i hi hiN => hB (N + 1 - i) i (by omega) hi
  have h1 : g 1 = bdimEquilibrium lam del ν 1 := by
    have hfield := hg 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
    rw [bdimField_eq_flux hN lam del ν g (mem_Icc.2 ⟨le_rfl, by omega⟩), hB' 2 le_rfl (by omega)]
      at hfield
    have hd1 := (hdel 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)).ne'
    simp only [bdimFlux, ↓reduceIte] at hfield
    rw [bdimEquilibrium]
    field_simp
    simp
    linarith
  intro i hi
  have hi' := mem_Icc.1 hi
  induction i, hi'.1 using Nat.le_induction with
  | base => exact h1
  | succ k hk ih =>
    have hkN : k + 1 ≤ N := hi'.2
    have ihk := ih (mem_Icc.2 ⟨hk, by omega⟩) ⟨hk, by omega⟩
    have hflux := hB' (k + 1) (by omega) (by omega)
    have hk1 : k + 1 ≠ 1 := by omega
    simp only [bdimFlux, hk1, hkN, ↓reduceIte, Nat.add_sub_cancel] at hflux
    have hbal := bdimEquilibrium_balance (lam := lam) (ν := ν) (i := k + 1) (by omega)
      (hdel (k + 1) (mem_Icc.2 ⟨by omega, hkN⟩)).ne'
      (by rw [Nat.add_sub_cancel]; exact (hdel k (mem_Icc.2 ⟨hk, by omega⟩)).ne')
    rw [Nat.add_sub_cancel] at hbal
    have hdk := (hdel (k + 1) (mem_Icc.2 ⟨by omega, hkN⟩)).ne'
    rw [ihk] at hflux
    apply mul_left_cancel₀ hdk
    linarith

end Equilibrium

/-! ### The deviation from the equilibrium is a weighted diffusion on a path -/

section Stability

open MathlibExt.Analysis.ODE.PathDiffusion

variable {N : ℕ} {lam del : ℕ → ℝ} {ν : ℝ}

private theorem pathFlux_eq_bdimFlux (hN : 2 ≤ N) (hlam : ∀ i ∈ Ico 1 N, 0 < lam i)
    (hdel : ∀ i ∈ Icc 1 N, 0 < del i) (hν : 0 < ν) (x : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i)
    (hiN : i ≤ N + 1) :
    pathFlux N (bdimEquilibrium lam del ν) (fun k => del k * bdimEquilibrium lam del ν k) x i =
      bdimFlux N lam del x i := by
  rcases Nat.lt_or_ge N i with h | h
  · rw [show i = N + 1 by omega, bdimFlux_succ_N (by omega)]
    simp [pathFlux]
  · have hpos := bdimEquilibrium_pos hlam hdel hν (mem_Icc.2 ⟨hi, h⟩)
    have h0 : ¬N < i := by omega
    have hi0 : i ≠ 0 := by omega
    by_cases h1 : i = 1
    · subst h1
      simp only [pathFlux, bdimFlux, h0, hi0, false_or, ↓reduceIte]
      field_simp
      ring
    · have hpos' := bdimEquilibrium_pos hlam hdel hν (ν := ν)
        (mem_Icc.2 ⟨(by omega : 1 ≤ i - 1), (by omega : i - 1 ≤ N)⟩)
      have hbal := bdimEquilibrium_balance (lam := lam) (ν := ν) (by omega : 2 ≤ i)
        (hdel i (mem_Icc.2 ⟨hi, h⟩)).ne' (hdel (i - 1) (mem_Icc.2 ⟨by omega, by omega⟩)).ne'
      simp only [pathFlux, bdimFlux, h0, hi0, h1, h, false_or, ↓reduceIte]
      have hq : del i * bdimEquilibrium lam del ν i *
          (x (i - 1) / bdimEquilibrium lam del ν (i - 1)) = lam (i - 1) * x (i - 1) := by
        rw [← hbal]
        field_simp
      have hr : del i * bdimEquilibrium lam del ν i * (x i / bdimEquilibrium lam del ν i)
          = del i * x i := by
        field_simp
      rw [mul_sub, hq, hr]

-- The deviation from the equilibrium obeys the weighted diffusion.
private theorem bdimField_eq_pathFlux (hN : 2 ≤ N) (hlam : ∀ i ∈ Ico 1 N, 0 < lam i)
    (hdel : ∀ i ∈ Icc 1 N, 0 < del i) (hν : 0 < ν) (f : ℕ → ℝ) {i : ℕ} (hi : i ∈ Icc 1 N) :
    bdimField N lam del ν f i =
      pathFlux N (bdimEquilibrium lam del ν) (fun k => del k * bdimEquilibrium lam del ν k)
          (fun k => f k - bdimEquilibrium lam del ν k) i -
        pathFlux N (bdimEquilibrium lam del ν) (fun k => del k * bdimEquilibrium lam del ν k)
          (fun k => f k - bdimEquilibrium lam del ν k) (i + 1) := by
  have hi' := mem_Icc.1 hi
  rw [pathFlux_eq_bdimFlux hN hlam hdel hν _ hi'.1 (by omega),
    pathFlux_eq_bdimFlux hN hlam hdel hν _ (by omega) (by omega)]
  have hf := bdimField_eq_flux hN lam del ν f hi
  have he := bdimField_eq_flux hN lam del ν (bdimEquilibrium lam del ν) hi
  rw [bdimField_bdimEquilibrium hN hdel hi] at he
  have hlin : ∀ j, bdimFlux N lam del (fun k => f k - bdimEquilibrium lam del ν k) j =
      bdimFlux N lam del f j - bdimFlux N lam del (bdimEquilibrium lam del ν) j := by
    intro j
    simp only [bdimFlux]
    split_ifs <;> ring
  rw [hlin, hlin, hf]
  linarith

end Stability

/-! ### The simple BDIM -/

section Simple

variable {b d ν : ℝ}

private theorem simple_bdimEquilibrium (hb : 0 < b) (hd : 0 < d) {i : ℕ} (hi : 1 ≤ i) :
    bdimEquilibrium (fun j : ℕ => b * j) (fun j : ℕ => d * j) ν i = ν / b * (b / d) ^ i / i := by
  have hprod : ∏ j ∈ Ico 1 i, (b * (j : ℝ)) / (d * j) = (b / d) ^ (i - 1) := by
    rw [prod_congr rfl fun j hj => ?_, prod_const, Nat.card_Ico]
    have hj : (j : ℝ) ≠ 0 := by
      have := (mem_Ico.1 hj).1
      positivity
    field_simp
  rw [bdimEquilibrium, hprod]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  push_cast
  field_simp

-- The equilibrium frequencies of the simple BDIM.
private theorem simple_frequency (hb : 0 < b) (hd : 0 < d) (hν : 0 < ν) {N i : ℕ}
    (hi : i ∈ Icc 1 N) :
    bdimEquilibrium (fun j : ℕ => b * j) (fun j : ℕ => d * j) ν i /
        ∑ j ∈ Icc 1 N, bdimEquilibrium (fun j : ℕ => b * j) (fun j : ℕ => d * j) ν j =
      (b / d) ^ i / i / ∑ j ∈ Icc 1 N, (b / d) ^ j / j := by
  rw [simple_bdimEquilibrium hb hd (mem_Icc.1 hi).1,
    sum_congr rfl fun j hj => simple_bdimEquilibrium hb hd (mem_Icc.1 hj).1]
  have hpos : 0 < ∑ j ∈ Icc 1 N, (b / d) ^ j / (j : ℝ) :=
    sum_pos (fun j hj => by
      have := (mem_Icc.1 hj).1
      positivity) ⟨i, hi⟩
  have hsum : ∑ j ∈ Icc 1 N, ν / b * (b / d) ^ j / (j : ℝ) =
      ν / b * ∑ j ∈ Icc 1 N, (b / d) ^ j / (j : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hνb : ν / b ≠ 0 := (div_pos hν hb).ne'
  field_simp

-- On three classes, a power law forces `θ = 1` and exponent `-1`.
private theorem eq_of_power_law (hb : 0 < b) (hd : 0 < d) {K C γ : ℝ} (hK : 0 < K)
    (h1 : K * (b / d) ^ 1 / 1 = C * (1 : ℝ) ^ (-γ))
    (h2 : K * (b / d) ^ 2 / 2 = C * (2 : ℝ) ^ (-γ))
    (h3 : K * (b / d) ^ 3 / 3 = C * (3 : ℝ) ^ (-γ)) : b = d ∧ γ = 1 := by
  set θ := b / d with hθ
  have hθpos : 0 < θ := div_pos hb hd
  rw [Real.one_rpow, mul_one, pow_one, div_one] at h1
  rw [← h1] at h2 h3
  have h2' : θ / 2 = (2 : ℝ) ^ (-γ) := by
    have := hK.ne'
    have := hθpos.ne'
    field_simp at h2 ⊢
    nlinarith [h2]
  have h3' : θ ^ 2 / 3 = (3 : ℝ) ^ (-γ) := by
    have := hK.ne'
    have := hθpos.ne'
    field_simp at h3 ⊢
    nlinarith [h3]
  have l2 := congrArg Real.log h2'
  have l3 := congrArg Real.log h3'
  rw [Real.log_div hθpos.ne' two_ne_zero, Real.log_rpow two_pos] at l2
  rw [Real.log_div (pow_pos hθpos 2).ne' three_ne_zero, Real.log_pow,
    Real.log_rpow three_pos] at l3
  have hlog : Real.log 3 < 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos, show ((2 : ℝ) ^ (2 : ℝ)) = 4 by norm_num]
    exact Real.log_lt_log three_pos (by norm_num)
  have hγ : γ = 1 := by
    have hprod : (1 - γ) * (2 * Real.log 2 - Real.log 3) = 0 := by
      push_cast at l3
      linarith
    rcases mul_eq_zero.1 hprod with h | h
    · linarith
    · linarith
  subst hγ
  have hlogθ : Real.log θ = 0 := by linarith
  have hθ1 : θ = 1 := Real.eq_one_of_pos_of_log_eq_zero hθpos hlogθ
  refine ⟨?_, rfl⟩
  rw [hθ, div_eq_one_iff_eq hd.ne'] at hθ1
  exact hθ1

-- Asymptotically, the equilibrium sizes of the simple BDIM follow a power law only for `θ = 1`
-- and exponent `-1`.
private theorem asymptotic_power_law (hb : 0 < b) (hd : 0 < d) (hν : 0 < ν) (γ : ℝ) :
    (∃ C : ℝ, 0 < C ∧ Tendsto (fun i : ℕ =>
        bdimEquilibrium (fun j : ℕ => b * j) (fun j : ℕ => d * j) ν i * (i : ℝ) ^ γ)
        atTop (𝓝 C)) ↔ b = d ∧ γ = 1 := by
  set θ := b / d with hθ
  have hθpos : 0 < θ := div_pos hb hd
  have hform : ∀ i : ℕ, 1 ≤ i →
      bdimEquilibrium (fun j : ℕ => b * j) (fun j : ℕ => d * j) ν i * (i : ℝ) ^ γ =
        ν / b * θ ^ i * (i : ℝ) ^ (γ - 1) := by
    intro i hi
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    rw [simple_bdimEquilibrium hb hd hi, Real.rpow_sub hi', Real.rpow_one, hθ]
    field_simp
  constructor
  · rintro ⟨C, hC, hlim⟩
    set r : ℕ → ℝ := fun i =>
      bdimEquilibrium (fun j : ℕ => b * j) (fun j : ℕ => d * j) ν i * (i : ℝ) ^ γ with hr
    -- The ratio of consecutive terms tends to `1` and to `θ`.
    have hratio : Tendsto (fun i : ℕ => r (i + 1) / r i) atTop (𝓝 (C / C)) :=
      ((tendsto_add_atTop_iff_nat 1).2 hlim).div hlim hC.ne'
    rw [div_self hC.ne'] at hratio
    have hfrac : Tendsto (fun i : ℕ => (((i : ℝ) + 1) / i) ^ (γ - 1)) atTop (𝓝 1) := by
      have hq : Tendsto (fun i : ℕ => ((i : ℝ) + 1) / i) atTop (𝓝 1) := by
        have := tendsto_natCast_div_add_atTop (1 : ℝ)
        have h' : Tendsto (fun i : ℕ => 1 + 1 / (i : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at h'
        refine h'.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with i hi
        have hi' : (i : ℝ) ≠ 0 := by positivity
        field_simp
      have hc := (Real.continuousAt_rpow_const 1 (γ - 1) (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at hc
      exact hc.comp hq
    have hθlim : Tendsto (fun i : ℕ => r (i + 1) / r i) atTop (𝓝 θ) := by
      have h' := (tendsto_const_nhds (x := θ)).mul hfrac
      rw [mul_one] at h'
      refine h'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with i hi
      have hi' : (0 : ℝ) < i := by exact_mod_cast hi
      have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by linarith
      simp only [hr]
      rw [hform i hi, hform (i + 1) (by omega)]
      push_cast
      rw [Real.div_rpow hi1.le hi'.le]
      have : (0 : ℝ) < (i : ℝ) ^ (γ - 1) := Real.rpow_pos_of_pos hi' _
      have : (0 : ℝ) < θ ^ i := pow_pos hθpos i
      have : (0 : ℝ) < ν / b := div_pos hν hb
      field_simp
      ring
    have hθ1 : θ = 1 := tendsto_nhds_unique hθlim hratio
    have hbd : b = d := by
      rw [hθ, div_eq_one_iff_eq hd.ne'] at hθ1
      exact hθ1
    refine ⟨hbd, ?_⟩
    -- With `θ = 1`, `r i = (ν / b) i ^ (γ - 1)` tends to a positive limit only for `γ = 1`.
    have hpow : Tendsto (fun i : ℕ => ((i : ℝ) ^ (γ - 1))) atTop (𝓝 (C / (ν / b))) := by
      have h' := hlim.div_const (ν / b)
      refine h'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with i hi
      simp only [hr]
      rw [hform i hi, hθ1, one_pow, mul_one]
      field_simp
    by_contra hγ
    rcases lt_or_gt_of_ne hγ with h | h
    · have h0 : Tendsto (fun i : ℕ => ((i : ℝ) ^ (γ - 1))) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop (y := 1 - γ) (by linarith)).comp
          tendsto_natCast_atTop_atTop
        refine this.congr' (Eventually.of_forall fun i => ?_)
        simp [Function.comp]
      have := tendsto_nhds_unique hpow h0
      have : 0 < C / (ν / b) := div_pos hC (div_pos hν hb)
      linarith
    · have htop : Tendsto (fun i : ℕ => ((i : ℝ) ^ (γ - 1))) atTop atTop :=
        (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      exact not_tendsto_nhds_of_tendsto_atTop htop _ hpow
  · rintro ⟨hbd, hγ⟩
    refine ⟨ν / b, div_pos hν hb, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hθ1 : θ = 1 := by rw [hθ, hbd, div_self hd.ne']
    rw [hform i hi, hθ1, hγ, one_pow, sub_self, Real.rpow_zero, mul_one, mul_one]

end Simple

/-- **Equilibrium of the birth, death and innovation model.** Let `N ≥ 2` and `ν > 0`; all sums
below run over `1, …, N`.

Master BDIM: let `lam del : ℕ → ℝ` with `lam i > 0` for `1 ≤ i ≤ N - 1` and `del i > 0` for
`1 ≤ i ≤ N`, let `f_eq = bdimEquilibrium lam del ν`, so
`f_eq i = (ν / del i) ∏_{j=1}^{i-1} lam j / del j`, and let `F_eq = ∑ᵢ f_eq i` and
`c = 1 / (F_eq ∑ₖ 1 / (del k f_eq k))`. Then:
* `bdimField N lam del ν f_eq i = 0` for `1 ≤ i ≤ N`, and every `g : ℕ → ℝ` with
  `bdimField N lam del ν g i = 0` for `1 ≤ i ≤ N` has `g i = f_eq i` for `1 ≤ i ≤ N`;
* `f_eq 1 = ν / del 1`, `f_eq i > 0` for `1 ≤ i ≤ N`, and
  `F_eq = ν ∑ᵢ (1 / del i) ∏_{j=1}^{i-1} lam j / del j`;
* for every solution `f` (`IsSolution N lam del ν f`) and `t ≥ 0`, the total `s ↦ ∑ᵢ f s i` has
  derivative `ν - del 1 * f t 1` at `t` within `[0, ∞)`;
* `c > 0`, and every solution satisfies
  `∑ᵢ (f t i - f_eq i)² / f_eq i ≤ e^{-2ct} ∑ᵢ (f 0 i - f_eq i)² / f_eq i` for `t ≥ 0`;
* there is `K` such that every solution satisfies
  `|f t i - f_eq i| ≤ K e^{-ct} ∑ⱼ |f 0 j - f_eq j|` for `t ≥ 0` and `1 ≤ i ≤ N`;
* for every `ε > 0` there is `η > 0` such that every solution with `|f 0 j - f_eq j| < η` for
  `1 ≤ j ≤ N` has `|f t i - f_eq i| < ε` for `t ≥ 0` and `1 ≤ i ≤ N`;
* every solution has `f t i → f_eq i` as `t → ∞`, for `1 ≤ i ≤ N`;
* the frequencies `p i = f_eq i / F_eq`, `1 ≤ i ≤ N`, are positive and sum to `1`.

Simple BDIM: let `b d > 0`, `θ = b / d`, `f_eq = bdimEquilibrium (j ↦ b j) (j ↦ d j) ν` and
`p i = f_eq i / ∑ⱼ f_eq j`. Then:
* `f_eq i = (ν / b) θ ^ i / i` and `p i = (θ ^ i / i) / ∑ⱼ θ ^ j / j` for `1 ≤ i ≤ N`;
* if `b = d`, then `p i = (i ∑ⱼ 1 / j)⁻¹` for `1 ≤ i ≤ N`;
* if `N ≥ 3`, then for every real `γ`: some `C` gives `p i = C i ^ (-γ)` for all `1 ≤ i ≤ N`
  if and only if `b = d` and `γ = 1`;
* for every real `γ`: some `C > 0` gives `f_eq i * i ^ γ → C` as `i → ∞` if and only if
  `b = d` and `γ = 1`.

Source's version: Karev et al. state the truncated logarithmic distribution of the frequencies of
the simple BDIM for `θ < 1`.

Source: G. P. Karev, Y. I. Wolf, A. Y. Rzhetsky, F. S. Berezovskaya and E. V. Koonin, "Birth and
death of protein domains: a simple model of evolution explains power law behavior",
BMC Evol. Biol. 2 (2002) 18: Proposition 1 (Eqs. (3.2) and (3.3), and global asymptotic
stability, that is, stability and the convergence of every solution, with exponential approach),
Eq. (2.3), Proposition 2 (Eqs. (3.4), (3.6) and (3.8)), and the remarks after Proposition 2 (a
balanced simple BDIM has a power law of degree `-1`; a power asymptotic of the equilibrium
frequencies needs asymptotically equal birth and death rates, and one of degree other than `-1`
rules out a simple BDIM). Derived here: the positivity of the equilibrium and of the frequencies,
the explicit rate `c` and the uniform constant `K` of the exponential bounds, and the exact
power-law clause for `N ≥ 3`. -/
theorem bdim_equilibrium_spec {N : ℕ} (hN : 2 ≤ N) {ν : ℝ} (hν : 0 < ν) :
    (∀ lam del : ℕ → ℝ, (∀ i ∈ Ico 1 N, 0 < lam i) → (∀ i ∈ Icc 1 N, 0 < del i) →
      let fEq := bdimEquilibrium lam del ν
      let FEq := ∑ i ∈ Icc 1 N, fEq i
      let c := (FEq * ∑ k ∈ Icc 1 N, 1 / (del k * fEq k))⁻¹
      (∀ i ∈ Icc 1 N, bdimField N lam del ν fEq i = 0) ∧
      (∀ g : ℕ → ℝ, (∀ i ∈ Icc 1 N, bdimField N lam del ν g i = 0) →
        ∀ i ∈ Icc 1 N, g i = fEq i) ∧
      fEq 1 = ν / del 1 ∧ (∀ i ∈ Icc 1 N, 0 < fEq i) ∧
      FEq = ν * ∑ i ∈ Icc 1 N, 1 / del i * ∏ j ∈ Ico 1 i, lam j / del j ∧
      (∀ f, IsSolution N lam del ν f → ∀ t, 0 ≤ t →
        HasDerivWithinAt (fun s => ∑ i ∈ Icc 1 N, f s i) (ν - del 1 * f t 1) (Set.Ici 0) t) ∧
      0 < c ∧
      (∀ f, IsSolution N lam del ν f → ∀ t, 0 ≤ t →
        ∑ i ∈ Icc 1 N, (f t i - fEq i) ^ 2 / fEq i ≤
          exp (-(2 * c) * t) * ∑ i ∈ Icc 1 N, (f 0 i - fEq i) ^ 2 / fEq i) ∧
      (∃ K : ℝ, ∀ f, IsSolution N lam del ν f → ∀ t, 0 ≤ t → ∀ i ∈ Icc 1 N,
        |f t i - fEq i| ≤ K * exp (-(c * t)) * ∑ j ∈ Icc 1 N, |f 0 j - fEq j|) ∧
      (∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∀ f, IsSolution N lam del ν f →
        (∀ j ∈ Icc 1 N, |f 0 j - fEq j| < η) →
          ∀ t, 0 ≤ t → ∀ i ∈ Icc 1 N, |f t i - fEq i| < ε) ∧
      (∀ f, IsSolution N lam del ν f → ∀ i ∈ Icc 1 N,
        Tendsto (fun t => f t i) atTop (𝓝 (fEq i))) ∧
      (∀ i ∈ Icc 1 N, 0 < fEq i / FEq) ∧ ∑ i ∈ Icc 1 N, fEq i / FEq = 1) ∧
    (∀ b d : ℝ, 0 < b → 0 < d →
      let fEq := bdimEquilibrium (fun j : ℕ => b * j) (fun j : ℕ => d * j) ν
      let p := fun i => fEq i / ∑ j ∈ Icc 1 N, fEq j
      (∀ i ∈ Icc 1 N, fEq i = ν / b * (b / d) ^ i / i) ∧
      (∀ i ∈ Icc 1 N, p i = (b / d) ^ i / i / ∑ j ∈ Icc 1 N, (b / d) ^ j / j) ∧
      (b = d → ∀ i ∈ Icc 1 N, p i = (i * ∑ j ∈ Icc 1 N, (1 : ℝ) / j)⁻¹) ∧
      (3 ≤ N → ∀ γ : ℝ, (∃ C : ℝ, ∀ i ∈ Icc 1 N, p i = C * (i : ℝ) ^ (-γ)) ↔ b = d ∧ γ = 1) ∧
      (∀ γ : ℝ, (∃ C : ℝ, 0 < C ∧ Tendsto (fun i : ℕ => fEq i * (i : ℝ) ^ γ) atTop (𝓝 C)) ↔
        b = d ∧ γ = 1)) := by
  refine ⟨fun lam del hlam hdel => ?_, fun b d hb hd => ?_⟩
  · intro fEq FEq c
    have hpos : ∀ i ∈ Icc 1 N, 0 < fEq i := fun i hi => bdimEquilibrium_pos hlam hdel hν hi
    have hN1 : (1 : ℕ) ∈ Icc 1 N := mem_Icc.2 ⟨le_rfl, by omega⟩
    have hF : 0 < FEq := sum_pos hpos ⟨1, hN1⟩
    have hS : 0 < ∑ k ∈ Icc 1 N, 1 / (del k * fEq k) :=
      sum_pos (fun k hk => one_div_pos.2 (mul_pos (hdel k hk) (hpos k hk))) ⟨1, hN1⟩
    have hc : 0 < c := inv_pos.2 (mul_pos hF hS)
    -- The deviation of a solution solves the weighted diffusion on the path.
    have hdecay : ∀ f, IsSolution N lam del ν f → ∀ t, 0 ≤ t →
        ∑ i ∈ Icc 1 N, (f t i - fEq i) ^ 2 / fEq i ≤
          exp (-(2 * c) * t) * ∑ i ∈ Icc 1 N, (f 0 i - fEq i) ^ 2 / fEq i ∧
        ∀ i ∈ Icc 1 N, (f t i - fEq i) ^ 2 ≤ fEq i * (∑ j ∈ Icc 1 N, 1 / fEq j) *
          exp (-(2 * c) * t) * (∑ j ∈ Icc 1 N, |f 0 j - fEq j|) ^ 2 := by
      intro f hf t ht
      have hx : ∀ s, 0 ≤ s → ∀ i ∈ Icc 1 N, HasDerivWithinAt (fun s => f s i - fEq i)
          (MathlibExt.Analysis.ODE.PathDiffusion.pathFlux N fEq (fun k => del k * fEq k)
              (fun k => f s k - fEq k) i -
            MathlibExt.Analysis.ODE.PathDiffusion.pathFlux N fEq (fun k => del k * fEq k)
              (fun k => f s k - fEq k) (i + 1)) (Set.Ici 0) s := by
        intro s hs i hi
        rw [← bdimField_eq_pathFlux hN hlam hdel hν (f s) hi]
        exact (hf s hs i hi).sub_const _
      exact MathlibExt.Analysis.ODE.PathDiffusion.pathDiffusion_decay
        (x := fun s k => f s k - fEq k) hpos (fun k hk => mul_pos (hdel k hk) (hpos k hk))
        hx ht
    -- A constant for the pointwise bound.
    set K := Real.sqrt (FEq * ∑ j ∈ Icc 1 N, 1 / fEq j) with hK
    have hK0 : 0 ≤ K := Real.sqrt_nonneg _
    have hpt : ∀ f, IsSolution N lam del ν f → ∀ t, 0 ≤ t → ∀ i ∈ Icc 1 N,
        |f t i - fEq i| ≤ K * exp (-(c * t)) * ∑ j ∈ Icc 1 N, |f 0 j - fEq j| := by
      intro f hf t ht i hi
      have h := (hdecay f hf t ht).2 i hi
      have hT : 0 ≤ ∑ j ∈ Icc 1 N, |f 0 j - fEq j| := sum_nonneg fun j _ => abs_nonneg _
      have hS' : 0 ≤ ∑ j ∈ Icc 1 N, 1 / fEq j :=
        sum_nonneg fun j hj => (one_div_pos.2 (hpos j hj)).le
      have hfi : fEq i ≤ FEq := single_le_sum (fun j hj => (hpos j hj).le) hi
      apply abs_le_of_sq_le_sq _ (by positivity)
      calc (f t i - fEq i) ^ 2 ≤ fEq i * (∑ j ∈ Icc 1 N, 1 / fEq j) *
            exp (-(2 * c) * t) * (∑ j ∈ Icc 1 N, |f 0 j - fEq j|) ^ 2 := h
        _ ≤ FEq * (∑ j ∈ Icc 1 N, 1 / fEq j) *
            exp (-(2 * c) * t) * (∑ j ∈ Icc 1 N, |f 0 j - fEq j|) ^ 2 := by gcongr
        _ = (K * exp (-(c * t)) * ∑ j ∈ Icc 1 N, |f 0 j - fEq j|) ^ 2 := by
            rw [mul_pow, mul_pow, hK, Real.sq_sqrt (mul_nonneg hF.le hS'), ← Real.exp_nat_mul]
            ring_nf
    refine ⟨fun i hi => bdimField_bdimEquilibrium hN hdel hi,
      fun g hg => eq_bdimEquilibrium hN hdel hg, ?_, hpos, ?_, ?_, hc,
      fun f hf t ht => (hdecay f hf t ht).1, ⟨K, hpt⟩, ?_, ?_, ?_, ?_⟩
    · simp [fEq, bdimEquilibrium]
    · simp only [FEq, fEq, bdimEquilibrium, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    · intro f hf t ht
      have h := HasDerivWithinAt.fun_sum (u := Icc 1 N) (A := fun i s => f s i)
        fun i hi => hf t ht i hi
      rwa [sum_bdimField hN lam del ν (f t)] at h
    · intro ε hε
      set n : ℝ := ((Icc 1 N).card : ℝ) with hn
      refine ⟨ε / (K * n + 1), div_pos hε (by positivity), fun f hf h0 t ht i hi => ?_⟩
      have hsum : ∑ j ∈ Icc 1 N, |f 0 j - fEq j| ≤ n * (ε / (K * n + 1)) := by
        have := sum_le_sum fun j hj => (h0 j hj).le
        simpa [hn, mul_comm] using this
      have hexp : exp (-(c * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hT : 0 ≤ ∑ j ∈ Icc 1 N, |f 0 j - fEq j| := sum_nonneg fun j _ => abs_nonneg _
      calc |f t i - fEq i| ≤ K * exp (-(c * t)) * ∑ j ∈ Icc 1 N, |f 0 j - fEq j| :=
            hpt f hf t ht i hi
        _ ≤ K * 1 * (n * (ε / (K * n + 1))) := by gcongr
        _ = K * n / (K * n + 1) * ε := by field_simp
        _ < 1 * ε := by
            gcongr
            rw [div_lt_one (by positivity)]
            linarith
        _ = ε := one_mul ε
    · intro f hf i hi
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun t => K * exp (-(c * t)) * ∑ j ∈ Icc 1 N, |f 0 j - fEq j|)
          atTop (𝓝 0) := by
        have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hc)).const_mul K |>.mul_const
            (∑ j ∈ Icc 1 N, |f 0 j - fEq j|)
        simpa [Function.comp_def] using h
      refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Real.norm_eq_abs]
      exact hpt f hf t ht i hi
    · exact fun i hi => div_pos (hpos i hi) hF
    · rw [← sum_div, div_self hF.ne']
  · intro fEq p
    have hpi : ∀ i ∈ Icc 1 N, p i = (b / d) ^ i / i / ∑ j ∈ Icc 1 N, (b / d) ^ j / j :=
      fun i hi => simple_frequency hb hd hν hi
    refine ⟨fun i hi => simple_bdimEquilibrium hb hd (mem_Icc.1 hi).1, hpi, ?_, ?_,
      asymptotic_power_law hb hd hν⟩
    · intro hbd i hi
      rw [hpi i hi, hbd, div_self hd.ne']
      simp only [one_pow]
      rw [div_div, inv_eq_one_div]
    · intro hN3 γ
      constructor
      · rintro ⟨C, hC⟩
        set K := (∑ j ∈ Icc 1 N, (b / d) ^ j / (j : ℝ))⁻¹ with hKdef
        have hK : 0 < K := inv_pos.2 (sum_pos (fun j hj => by
          have := (mem_Icc.1 hj).1
          positivity) ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩⟩)
        have hpK : ∀ i ∈ Icc 1 N, p i = K * (b / d) ^ i / i := fun i hi => by
          rw [hpi i hi, hKdef]
          ring
        have e : ∀ i : ℕ, 1 ≤ i → i ≤ N → K * (b / d) ^ i / i = C * (i : ℝ) ^ (-γ) :=
          fun i h1 hiN => by rw [← hpK i (mem_Icc.2 ⟨h1, hiN⟩), hC i (mem_Icc.2 ⟨h1, hiN⟩)]
        have e1 := e 1 le_rfl (by omega)
        have e2 := e 2 (by norm_num) (by omega)
        have e3 := e 3 (by norm_num) hN3
        push_cast at e1 e2 e3
        exact eq_of_power_law hb hd hK e1 e2 e3
      · rintro ⟨hbd, hγ⟩
        refine ⟨(∑ j ∈ Icc 1 N, (1 : ℝ) / j)⁻¹, fun i hi => ?_⟩
        have hi' : (0 : ℝ) < i := by exact_mod_cast (mem_Icc.1 hi).1
        rw [hpi i hi, hbd, div_self hd.ne', hγ, Real.rpow_neg_one]
        simp only [one_pow]
        field_simp

end Domains.Biology.PopulationGenetics.BirthDeathInnovation
