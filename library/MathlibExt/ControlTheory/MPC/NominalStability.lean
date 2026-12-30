/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.MPC.FiniteHorizon
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# Nominal model predictive control: value decrease and stability

For a positive horizon and exact feasible minimizers of a positive-definite quadratic stage cost
with a nonnegative terminal cost, `ControlTheory.MPC.nominal_value_and_stability` gives value
decrease, quadratic bounds, recursive feasibility, convergence, and a stability radius. The
admissible terminal feedback keeps the terminal set inside itself and satisfies terminal cost
decrease; the terminal set lies in the state constraint set and contains an open ball about zero
on which the terminal cost has a nonnegative quadratic upper bound (together with positive
definiteness, these imply `0 ∈ Xf`, `Vf 0 = 0`, `κ 0 = 0`, and `f 0 0 = 0` without assuming them
separately).

## References

* James B. Rawlings, David Q. Mayne and Moritz M. Diehl, *Model Predictive Control: Theory,
  Computation, and Design*, 2nd ed., Nob Hill Publishing, 2017, §2.4, Assumption 2.14,
  Proposition 2.18, the descent calculation, and Theorem 2.19 (pp. 114–120). This is the
  roadmap's quadratic specialization with an explicit radius and no continuity assumptions.
  <https://sites.engineering.ucsb.edu/~jbraw/mpc/MPC-book-2nd-edition-1st-printing.pdf>
* `MathlibExt.ControlTheory.MPC.FiniteHorizon` supplies the finite-horizon model and the
  shift-and-append trajectory and feasibility lemmas used in the descent calculation.
-/

open Filter Matrix Set
open scoped BigOperators Topology

@[expose] public section

namespace ControlTheory.MPC

open scoped MatrixOrder in
private theorem spectral_lower_bound {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {α : ℝ} (hα : ∀ i, α ≤ hQ.eigenvalues i)
    (x : EuclideanSpace ℝ (Fin n)) : α * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
  have hle : algebraMap ℝ _ α ≤ Q := algebraMap_le_of_le_spectrum
    (by simpa [hQ.spectrum_real_eq_range_eigenvalues] using hα) hQ
  have h := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, Algebra.algebraMap_eq_smul_one,
    smul_mulVec, one_mulVec, dotProduct_smul] at h
  simpa only [EuclideanSpace.real_norm_sq_eq, dotProduct, ← pow_two, smul_eq_mul] using h

private theorem shift_cost {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (κ : X → U) (x : X) {N : ℕ} (hN : 0 < N) (u : Fin N → U) :
    let y := traj f x u N le_rfl
    Cost f ℓ Vf (f x (u ⟨0, hN⟩)) N (shiftAppend f x u κ) =
      Cost f ℓ Vf x N u - ℓ x (u ⟨0, hN⟩) + (ℓ y (κ y) + Vf (f y (κ y)) - Vf y) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  dsimp only
  let z := f x (u ⟨0, hN⟩)
  let w := shiftAppend f x u κ
  let a (i : Fin (n + 1)) := ℓ (traj f z w i i.isLt.le) (w i)
  let b (i : Fin (n + 1)) := ℓ (traj f x u i i.isLt.le) (u i)
  have hmid (i : Fin n) : a i.castSucc = b i.succ := by
    dsimp [a, b]
    rw [traj_shiftAppend f x hN u κ (i : ℕ) (by omega)]
    simp [w, shiftAppend, i.isLt]
    rfl
  have hlast : a (Fin.last n) = ℓ (traj f x u (n + 1) le_rfl) (κ (traj f x u (n + 1) le_rfl)) := by
    dsimp [a]
    rw [traj_shiftAppend f x hN u κ n le_rfl]
    simp [w, shiftAppend]
  have hend : traj f z w (n + 1) le_rfl =
      f (traj f x u (n + 1) le_rfl) (κ (traj f x u (n + 1) le_rfl)) := by
    rw [traj, traj_shiftAppend f x hN u κ n le_rfl]
    simp [w, shiftAppend]
  change (∑ i, a i) + Vf (traj f z w (n + 1) le_rfl) =
    (∑ i, b i) + Vf (traj f x u (n + 1) le_rfl) - ℓ x (u ⟨0, hN⟩) + _
  rw [Fin.sum_univ_castSucc a, Fin.sum_univ_succ b, hend, hlast]
  simp only [hmid]
  change _ = ℓ x (u ⟨0, hN⟩) + _ + _ - ℓ x (u ⟨0, hN⟩) + _
  abel

private theorem sum_iterate_le {X : Type*} {g : X → X} {S : Set X} {v c : X → ℝ}
    (hg : MapsTo g S S) (h : ∀ x ∈ S, c x ≤ v x - v (g x)) {x : X} (hx : x ∈ S) (M : ℕ) :
    ∑ k ∈ Finset.range M, c (g^[k] x) ≤ v x - v (g^[M] x) := by
  refine (Finset.sum_le_sum fun k _ => ?_).trans_eq
    (Finset.sum_range_sub' (fun k => v (g^[k] x)) M)
  simpa only [Function.iterate_succ_apply'] using h _ (hg.iterate k hx)

private theorem terminal_plan {X U : Type*} {f : X → U → X} {ℓ : X → U → ℝ} {Vf : X → ℝ}
    {Xs Xf : Set X} {Us : Set U} {κ : X → U} (hsub : Xf ⊆ Xs) (hκU : ∀ x ∈ Xf, κ x ∈ Us)
    (hκf : ∀ x ∈ Xf, f x (κ x) ∈ Xf) (hterm : ∀ x ∈ Xf, Vf (f x (κ x)) - Vf x ≤ -ℓ x (κ x))
    {x : X} (hx : x ∈ Xf) (N : ℕ) :
    ∃ u, Feasible f x Us Xs Xf N u ∧ Cost f ℓ Vf x N u ≤ Vf x := by
  let g y := f y (κ y)
  have hg : MapsTo g Xf Xf := hκf
  let u (i : Fin N) := κ (g^[i] x)
  have ht (k : ℕ) (hk : k ≤ N) : traj f x u k hk = g^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [traj, ih, Function.iterate_succ_apply']
  refine ⟨u, ⟨fun i => hκU _ (hg.iterate i hx), fun k hk => hsub (ht k hk.le ▸ hg.iterate k hx),
    ht N le_rfl ▸ hg.iterate N hx⟩, ?_⟩
  have h := sum_iterate_le (v := Vf) (c := fun y => ℓ y (κ y)) hg
    (fun y hy => by linarith [hterm y hy]) hx N
  simpa only [Cost, ht, u, Finset.sum_range, le_sub_iff_add_le] using h

/-- **Nominal MPC value decrease, recursive feasibility and stability.** Let `f` be real
Euclidean state/input dynamics and horizon `N > 0`. Let `Xs`, `Us` be state and input constraint
sets and `Xf ⊆ Xs` a terminal set. The stage cost `ℓ` is $x^T Q x + u^T R u$ for positive-definite
matrices `Q` and `R`; `α` is the smallest eigenvalue of `Q` (so the state dimension is positive and
`α > 0`). The terminal cost `Vf` is nonnegative on `Xf`. On `Xf`, the terminal feedback `κ` is
admissible, takes successors into `Xf`, and satisfies `Vf (f x (κ x)) - Vf x ≤ -ℓ x (κ x)`. The
open ball `‖x‖ < r` for `r > 0` lies in `Xf`, with `Vf x ≤ β * ‖x‖ ^ 2` there and `β ≥ 0`. (These
assumptions already imply `0 ∈ Xf ⊆ Xs`, `Vf 0 = 0`, `κ 0 = 0`, `0 ∈ Us`, and `f 0 0 = 0`, so none
of them are assumed separately.)

`XN` consists of states admitting a `Feasible` plan. At each such state `opt` picks a feasible
minimizer of `Cost`, so its cost `V` is the attained infimum. The one-step closed loop `next`
applies the first input of that plan. Then:

1. `next` preserves `XN`, and `V (next x) ≤ V x - ℓ x (opt x ⟨0, hN⟩)` on `XN`.
2. `α * ‖x‖ ^ 2 ≤ V x` on `XN`; on `‖x‖ < r`, `x ∈ XN` and
   `V x ≤ Vf x ≤ β * ‖x‖ ^ 2`.
3. All iterates from `XN` stay in `XN` and converge to zero.
4. For every `ε > 0`, `δ = min r (ε * √(α / β))` if `β ≠ 0`, or `δ = r` if `β = 0`, is
   positive. All iterates from feasible states initially of norm `< δ` have norm `< ε`.

`Vf` and `κ` are expressed as total extensions of their values on `Xf`; `opt` is unrestricted
outside `XN`. No continuity or uniqueness of minimizers is required. This is the roadmap's
quadratic specialization of Rawlings, Mayne and Diehl, *Model Predictive Control: Theory,
Computation, and Design*, 2nd ed. (2017), §2.4, Assumption 2.14, Proposition 2.18 and
Theorem 2.19 (pp. 114–120), with the explicit stability radius. -/
theorem nominal_value_and_stability {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Xs Xf : Set (EuclideanSpace ℝ (Fin n))} {Us : Set (EuclideanSpace ℝ (Fin m))}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Vf : EuclideanSpace ℝ (Fin n) → ℝ} {κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {r β α : ℝ} (hN : 0 < N)
    (hsub : Xf ⊆ Xs) (hQ : Q.PosDef) (hR : R.PosDef)
    (hα : IsLeast (range hQ.isHermitian.eigenvalues) α) (hVf : ∀ x ∈ Xf, 0 ≤ Vf x)
    (hκU : ∀ x ∈ Xf, κ x ∈ Us)
    (hκf : ∀ x ∈ Xf, f x (κ x) ∈ Xf) (hr : 0 < r) (hβ : 0 ≤ β)
    (hlocal : ∀ x, ‖x‖ < r → x ∈ Xf ∧ Vf x ≤ β * ‖x‖ ^ 2)
    (opt : EuclideanSpace ℝ (Fin n) → Fin N → EuclideanSpace ℝ (Fin m)) :
    let ℓ := fun (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) =>
      x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)
    let XN := {x | ∃ u, Feasible f x Us Xs Xf N u}
    let V := fun x => Cost f ℓ Vf x N (opt x)
    let next := fun x => f x (opt x ⟨0, hN⟩)
    (∀ x ∈ Xf, Vf (f x (κ x)) - Vf x ≤ -ℓ x (κ x)) →
    (∀ x ∈ XN, Feasible f x Us Xs Xf N (opt x) ∧
      IsMinOn (Cost f ℓ Vf x N) {u | Feasible f x Us Xs Xf N u} (opt x)) →
    (∀ x ∈ XN, next x ∈ XN ∧ V (next x) ≤ V x - ℓ x (opt x ⟨0, hN⟩)) ∧
    ((∀ x ∈ XN, α * ‖x‖ ^ 2 ≤ V x) ∧
      ∀ x, ‖x‖ < r → x ∈ XN ∧ V x ≤ Vf x ∧ Vf x ≤ β * ‖x‖ ^ 2) ∧
    (∀ x₀ ∈ XN, (∀ k, (next^[k]) x₀ ∈ XN) ∧
      Tendsto (fun k => (next^[k]) x₀) atTop (𝓝 0)) ∧
    (∀ ε > 0, let δ := if β = 0 then r else min r (ε * Real.sqrt (α / β))
      0 < δ ∧ ∀ x₀ ∈ XN, ‖x₀‖ < δ → ∀ k, ‖(next^[k]) x₀‖ < ε) := by
  intro ℓ XN V next hterm hopt
  have hαpos : 0 < α := by
    obtain ⟨i, rfl⟩ := hα.1
    exact hQ.eigenvalues_pos i
  have hstage x u : α * ‖x‖ ^ 2 ≤ ℓ x u := by
    have hx := spectral_lower_bound hQ.isHermitian (fun i => hα.2 (mem_range_self i)) x
    have hu := hR.posSemidef.dotProduct_mulVec_nonneg u.ofLp
    rw [star_trivial] at hu
    exact hx.trans (le_add_of_nonneg_right hu)
  have hsq (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ α * ‖x‖ ^ 2 := by positivity
  have hnonneg x u : 0 ≤ ℓ x u := (hsq x).trans (hstage x u)
  have hstep x (hx : x ∈ XN) : next x ∈ XN ∧ V (next x) ≤ V x - ℓ x (opt x ⟨0, hN⟩) := by
    have hu := (hopt x hx).1
    let w := shiftAppend f x (opt x) κ
    have hw : Feasible f (next x) Us Xs Xf N w :=
      feasible_shift f x Us Xs Xf hN hsub κ hκU hκf (opt x) hu
    have hnext : next x ∈ XN := ⟨w, hw⟩
    refine ⟨hnext, (isMinOn_iff.mp (hopt (next x) hnext).2 w hw).trans ?_⟩
    rw [shift_cost f ℓ Vf κ x hN (opt x)]
    have h := hterm _ hu.2.2
    change _ ≤ Cost f ℓ Vf x N (opt x) - ℓ x (opt x ⟨0, hN⟩)
    linarith
  have hlo x (hx : x ∈ XN) : α * ‖x‖ ^ 2 ≤ V x := by
    have hVₙ := hVf _ (hopt x hx).1.2.2
    let a (i : Fin N) := ℓ (traj f x (opt x) i i.isLt.le) (opt x i)
    have hsum : a ⟨0, hN⟩ ≤ ∑ i, a i :=
      Finset.single_le_sum (f := a) (fun i _ => hnonneg _ _) (Finset.mem_univ _)
    exact (hstage x _).trans (hsum.trans (le_add_of_nonneg_right hVₙ))
  have hup x (hx : ‖x‖ < r) : x ∈ XN ∧ V x ≤ Vf x ∧ Vf x ≤ β * ‖x‖ ^ 2 := by
    obtain ⟨hxf, hvf⟩ := hlocal x hx
    obtain ⟨u, hu, hc⟩ := terminal_plan hsub hκU hκf hterm hxf N
    have hxn : x ∈ XN := ⟨u, hu⟩
    exact ⟨hxn, (isMinOn_iff.mp (hopt x hxn).2 u hu).trans hc, hvf⟩
  have hmaps : MapsTo next XN XN := fun x hx => (hstep x hx).1
  have hsum x (hx : x ∈ XN) M : ∑ k ∈ Finset.range M, α * ‖next^[k] x‖ ^ 2 ≤ V x := by
    have hM := hlo _ (hmaps.iterate M hx)
    refine (sum_iterate_le (c := fun y => α * ‖y‖ ^ 2) hmaps (fun y hy => ?_) hx M).trans
      (sub_le_self _ ((hsq _).trans hM))
    exact (hstage _ _).trans (le_sub_comm.mp (hstep y hy).2)
  refine ⟨hstep, ⟨hlo, hup⟩, fun x hx => ⟨fun k => hmaps.iterate k hx, ?_⟩, fun ε hε => ?_⟩
  · have h := (summable_of_sum_range_le (fun _ => hsq _) (hsum x hx)).tendsto_atTop_zero
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa [hαpos.ne'] using (h.const_mul α⁻¹).sqrt
  · intro δ
    suffices h : 0 < δ ∧ ∀ x, ‖x‖ < δ → ‖x‖ < r ∧ β * ‖x‖ ^ 2 < α * ε ^ 2 by
      refine ⟨h.1, fun x hx hxδ k => ?_⟩
      obtain ⟨hxr, hxε⟩ := h.2 x hxδ
      have hk := (Finset.single_le_sum (fun _ _ => hsq _) (Finset.self_mem_range_succ k)).trans
        (hsum x hx (k + 1))
      have hV := (hup x hxr).2
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left
        ((hk.trans (hV.1.trans hV.2)).trans_lt hxε) hαpos.le)
    by_cases hb : β = 0
    · simp [δ, hb, hr, hαpos, hε]
    · have hs := div_pos hαpos (hβ.lt_of_ne' hb)
      simp only [δ, ite_eq_right hb, lt_min_iff]
      refine ⟨⟨hr, by positivity⟩, fun x hx => ⟨hx.1, ?_⟩⟩
      calc
        β * ‖x‖ ^ 2 < β * (ε * √(α / β)) ^ 2 := by gcongr; exact hx.2
        _ = α * ε ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.le]; field_simp

end ControlTheory.MPC
