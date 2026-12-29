/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Large-population limit of the spectrum of a killed birth–death process

A birth–death process with carrying capacity `K` has birth rate `K * b (n / K)` and death rate
`K * d (n / K)` at population `n`, and is killed at extinction. This module defines its killed
generator on weighted `ℓ²` and proves that, as `K → ∞`, the ordered negatives `ρ K j` of its
generator eigenvalues (`−ρ K j`) converge to the ordered union, with multiplicity, of two
arithmetic progressions (interpreted in the source as the spectra of two local models: an
Ornstein–Uhlenbeck operator at the positive equilibrium and a linear branching process killed at
extinction).

## Main definitions

* `WantedExt.Biology.KilledBirthDeathSpectrumWanted.populationRate`: the rate `K * f (n / K)`.
* `WantedExt.Biology.KilledBirthDeathSpectrumWanted.populationWeight`: the reversible weight.
* `WantedExt.Biology.KilledBirthDeathSpectrumWanted.killedAction`: the killed generator on sequences
  indexed by positive populations.
* `WantedExt.Biology.KilledBirthDeathSpectrumWanted.PopulationHilbert`: ordinary real `ℓ²`.
* `WantedExt.Biology.KilledBirthDeathSpectrumWanted.killedGraph`: the graph, in ordinary
  `ℓ²`, of the closure of the generator from finitely supported sequences.
* `WantedExt.Biology.KilledBirthDeathSpectrumWanted.IsKilledEigenvalueEnumeration`: the increasing
  enumeration of the negatives of the eigenvalues.
* `WantedExt.Biology.KilledBirthDeathSpectrumWanted.IsLimitEnumeration`: the nondecreasing
  enumeration of the limit set with multiplicity.
* `WantedExt.Biology.KilledBirthDeathSpectrumWanted.potential`: the function
  `H(x) = ∫_{xstar}^{x} log (d s / b s) ds`.

## Main results

* `WantedExt.Biology.KilledBirthDeathSpectrumWanted.eigenvalues_tendsto`: for each fixed `j`, the
  `j`-th enumerated negative `ρ K j` of a generator eigenvalue (`−ρ K j`) converges to `η j`,
  the `j`-th element of the limit enumeration.

## Proof outline

In ordinary `ℓ²` the negative of the generator is a Jacobi operator. For a two-term difference
operator `D` its quadratic form is `|D u|²` near `xstar` and `|Dᵀ w|²` near `0`. Exchanging `D` and
`Dᵀ` shifts the rates by one site and adds a potential that is close to `d'(xstar) - b'(xstar)` near
`xstar` and to `b'(0) - d'(0)` near `0`. Iterating this exchange, with the Cauchy–Schwarz inequality
at each step, bounds the local forms below outside finite codimension, and above on trial spaces
that are cut off after each step. A partition of unity `cos² + sin² = 1` separates the two wells,
since the form is large away from them.

The lower bounds on the eigenvalues follow by testing a combination of the first eigenvectors. For
the upper bounds, a trial space gives low eigenvectors of every large finite truncation. These
decay geometrically, uniformly in the truncation, so along a chosen ultrafilter they converge in
`ℓ²` to eigenvectors of the closed operator with distinct eigenvalues.

The proof does not use the uniqueness of the equilibrium as a separate hypothesis, the
integrability of `1 / d`, the hypotheses on the potential `H`, or the growth conditions on `log b`
and `log d`; these are kept because they belong to the standing assumptions of the source.

## References

* J.-R. Chazottes, P. Collet and S. Méléard, "Large population limit of the spectrum of killed
  birth-and-death processes", Journal of Functional Analysis 285 (2023), 110092,
  https://doi.org/10.1016/j.jfa.2023.110092; arXiv:2204.10748, Section 2 and Theorem 1.2.
-/

@[expose] public section

namespace WantedExt.Biology.KilledBirthDeathSpectrumWanted

open Filter MeasureTheory
open scoped BigOperators Topology

/-- The rate `K * f (n / K)` at population `n` for carrying capacity `K` (the birth rate for
`f = b`, the death rate for `f = d`). The process uses `K > 0`; real division is totalized at
`K = 0`. -/
noncomputable def populationRate (f : ℝ → ℝ) (K n : ℕ) : ℝ :=
  (K : ℝ) * f ((n : ℝ) / (K : ℝ))

/-- The reversible weight at population `n + 1`, including the weight `1 / μ₁` at `n = 0`.
The index `n` represents positive population `n + 1`. -/
noncomputable def populationWeight (b d : ℝ → ℝ) (K n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, populationRate b K (i + 1)) /
    (∏ i ∈ Finset.range (n + 1), populationRate d K (i + 1))

/-- The killed generator on positive populations, with index `n` representing population
`n + 1`. The missing predecessor at `n = 0` has value zero, implementing killing at extinction. -/
noncomputable def killedAction (b d : ℝ → ℝ) (K : ℕ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  populationRate b K (n + 1) * (v (n + 1) - v n) +
    populationRate d K (n + 1) * ((if n = 0 then 0 else v (n - 1)) - v n)

/-- Ordinary real ℓ², used as coordinates for weighted ℓ² through
`u n = sqrt (populationWeight b d K n) * v n`. -/
abbrev PopulationHilbert := lp (fun _ : ℕ => ℝ) 2

/-- The graph of the closed killed generator, transported from weighted ℓ² to ordinary ℓ².
It is the closure in the product Hilbert space of the graph on finitely supported sequences.
Thus its first-coordinate projection specifies the operator domain. Under positive rates the
coordinate transformation is unitary; no bounded-operator realization is imposed. -/
noncomputable def killedGraph (b d : ℝ → ℝ) (K : ℕ) :
    Set (PopulationHilbert × PopulationHilbert) :=
  closure {z | (Function.support (fun n => z.1 n)).Finite ∧
    ∀ n, z.2 n = Real.sqrt (populationWeight b d K n) *
      killedAction b d K
        (fun i => z.1 i / Real.sqrt (populationWeight b d K i)) n}

/-- `ρ` lists precisely the negatives of the eigenvalues of the closed killed generator,
in strictly increasing order. Every listed value is positive, and the graph condition includes
the operator domain. -/
def IsKilledEigenvalueEnumeration (b d : ℝ → ℝ) (K : ℕ) (ρ : ℕ → ℝ) : Prop :=
  StrictMono ρ ∧ (∀ j, 0 < ρ j) ∧
    ∀ r : ℝ, (∃ u : PopulationHilbert, u ≠ 0 ∧
      (u, (-r) • u) ∈ killedGraph b d K) ↔ ∃ j, ρ j = r

/-- The nondecreasing enumeration of `a * ℕ` and `c * ℕ_{>0}` with multiplicity.
The disjoint branch indices make a common value occur twice. -/
def IsLimitEnumeration (a c : ℝ) (η : ℕ → ℝ) : Prop :=
  η 0 = 0 ∧ Monotone η ∧
    ∃ e : ℕ ≃ (ℕ ⊕ ℕ), ∀ j, η j =
      match e j with
      | Sum.inl n => a * (n : ℝ)
      | Sum.inr n => c * ((n : ℝ) + 1)

/-- The potential `H(x) = ∫_{xstar}^{x} log (d s / b s) ds`, normalised by `H(xstar) = 0`. -/
noncomputable def potential (b d : ℝ → ℝ) (xstar x : ℝ) : ℝ :=
  ∫ s in xstar..x, Real.log (d s / b s)

local notation "ℋ" => PopulationHilbert

section Chains

open Finset

/-- The real sequences supported on `[0, N)`. -/
private def supp (N : ℕ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {u | ∀ i, N ≤ i → u i = 0}
  add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun i _ => rfl
  smul_mem' := fun c a ha i hi => by simp [ha i hi]

private theorem mem_supp {N : ℕ} {u : ℕ → ℝ} : u ∈ supp N ↔ ∀ i, N ≤ i → u i = 0 := Iff.rfl

private theorem supp_mono {M N : ℕ} (h : M ≤ N) : supp M ≤ supp N :=
  fun _ hu i hi => hu i (h.trans hi)

private def suppEquiv (N : ℕ) : supp N ≃ₗ[ℝ] (Fin N → ℝ) where
  toFun u i := u.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun i => if h : i < N then v ⟨i, h⟩ else 0, fun i hi => by
    simp [Nat.not_lt.mpr hi]⟩
  left_inv u := by
    ext i
    by_cases h : i < N
    · simp [h]
    · simp [h, u.2 i (Nat.not_lt.mp h)]
  right_inv v := by
    ext i
    simp

private instance instFiniteDimensionalSupp (N : ℕ) : FiniteDimensional ℝ (supp N) :=
  (suppEquiv N).symm.finiteDimensional

/-- The space of sequences supported on `[0, N)` has dimension `N`. -/
private theorem finrank_supp (N : ℕ) : Module.finrank ℝ (supp N) = N := by
  rw [(suppEquiv N).finrank_eq]; simp

/-- Codimension does not grow under preimages. -/
private theorem finrank_comap {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y] (f : X →ₗ[ℝ] Y) (W : Submodule ℝ Y) :
    Module.finrank ℝ X + Module.finrank ℝ W ≤
      Module.finrank ℝ (W.comap f) + Module.finrank ℝ Y := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (W.mkQ.comp f)
  have h2 : LinearMap.ker (W.mkQ.comp f) = W.comap f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h3 := Submodule.finrank_quotient_add_finrank W
  have h4 : Module.finrank ℝ (LinearMap.range (W.mkQ.comp f)) ≤ Module.finrank ℝ (Y ⧸ W) :=
    Submodule.finrank_le _
  rw [h2] at h1
  omega

/-- Submodules of `supp M` with a linear map `f` sending `supp M` to `supp N`. -/
private theorem finrank_comap_supp {M N : ℕ} (f : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ))
    (hf : ∀ u ∈ supp M, f u ∈ supp N) (W : Submodule ℝ (ℕ → ℝ)) (hW : W ≤ supp N) :
    M + Module.finrank ℝ W ≤ Module.finrank ℝ (W.comap f ⊓ supp M : Submodule ℝ (ℕ → ℝ)) + N := by
  have h := finrank_comap (f.restrict hf) (W.comap (supp N).subtype)
  rw [finrank_supp, finrank_supp] at h
  have e1 : Module.finrank ℝ (W.comap (supp N).subtype) = Module.finrank ℝ W :=
    (Submodule.comapSubtypeEquivOfLe hW).finrank_eq
  have e2 : Module.finrank ℝ ((W.comap (supp N).subtype).comap (f.restrict hf)) =
      Module.finrank ℝ (W.comap f ⊓ supp M : Submodule ℝ (ℕ → ℝ)) := by
    have : (W.comap (supp N).subtype).comap (f.restrict hf) =
        (W.comap f ⊓ supp M).comap (supp M).subtype := by
      ext u
      simp
    rw [this]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
  omega

/-- The edge operator `D` on `N` edges: `(D u) i = q (i + 1) * u (i + 1) - p i * u i`. -/
private def dn (p q : ℕ → ℝ) (N : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun u i := if i < N then q (i + 1) * u (i + 1) - p i * u i else 0
  map_add' u v := by ext i; by_cases h : i < N <;> simp [h]; ring
  map_smul' c v := by ext i; by_cases h : i < N <;> simp [h]; ring

/-- The transpose `Dᵀ`: `(Dᵀ w) i = q i * w (i - 1) - p i * w i`, without the first term at
`i = 0`. -/
private def up (p q : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun w i := q i * (if i = 0 then 0 else w (i - 1)) - p i * w i
  map_add' u v := by ext i; by_cases h : i = 0 <;> simp [h] <;> ring
  map_smul' c v := by ext i; by_cases h : i = 0 <;> simp [h] <;> ring

/-- `‖u‖²` on `[0, N)`. -/
private def sqn (N : ℕ) (u : ℕ → ℝ) : ℝ := ∑ i ∈ range N, u i ^ 2

private theorem sqn_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ sqn N u := sum_nonneg fun _ _ => sq_nonneg _

private theorem sqn_eq_of_mem {M N : ℕ} (h : M ≤ N) {u : ℕ → ℝ} (hu : u ∈ supp M) :
    sqn N u = sqn M u := by
  refine (sum_subset (range_mono h) fun i _ hi => ?_).symm
  simp [hu i (by simpa using hi)]

private theorem eq_zero_of_sqn {N : ℕ} {u : ℕ → ℝ} (hu : u ∈ supp N) (h : sqn N u = 0) : u = 0 := by
  ext i
  by_cases hi : i < N
  · have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp h i (by simpa using hi)
    simpa using this
  · exact hu i (by omega)

private theorem dn_mem (p q : ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) : dn p q N u ∈ supp N := fun i hi => by
  simp [dn, Nat.not_lt.mpr hi]

private theorem up_mem (p q : ℕ → ℝ) {N : ℕ} {w : ℕ → ℝ} (hw : w ∈ supp N) : up p q w ∈ supp
    (N + 1) :=
  fun i hi => by
    have h0 : i ≠ 0 := by omega
    simp [up, h0, hw i (by omega), hw (i - 1) (by omega)]

private theorem adj_aux (p q u w : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), u i * up p q w i =
      ∑ i ∈ range n, (q (i + 1) * u (i + 1) - p i * u i) * w i - p n * u n * w n := by
  induction n with
  | zero => simp [up]; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp [up]; ring

/-- `D` and `Dᵀ` are transposes of each other. -/
private theorem adj (p q u : ℕ → ℝ) {N : ℕ} {w : ℕ → ℝ} (hw : w ∈ supp N) :
    ∑ i ∈ range (N + 1), u i * up p q w i = ∑ i ∈ range N, dn p q N u i * w i := by
  rw [adj_aux, hw N le_rfl, mul_zero, sub_zero]
  refine sum_congr rfl fun i hi => ?_
  simp [dn, mem_range.mp hi]

/-- Cauchy–Schwarz swap: small forms pull back. -/
private theorem swap_upper (p q : ℕ → ℝ) {N : ℕ} {t : ℝ} (ht : 0 ≤ t) {u : ℕ → ℝ}
    (h : sqn (N + 1) (up p q (dn p q N u)) ≤ t * sqn N (dn p q N u)) :
    sqn N (dn p q N u) ≤ t * sqn (N + 1) u := by
  set w := dn p q N u with hw
  have h1 : sqn N w = ∑ i ∈ range (N + 1), u i * up p q w i := by
    rw [adj p q u (dn_mem p q N u)]
    exact sum_congr rfl fun i _ => by rw [sq]
  have h2 : (sqn N w) ^ 2 ≤ sqn (N + 1) u * sqn (N + 1) (up p q w) := by
    rw [h1]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  rcases (sqn_nonneg N w).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg ht (sqn_nonneg _ _)
  · have h3 := mul_le_mul_of_nonneg_left h (sqn_nonneg (N + 1) u)
    nlinarith

/-- Cauchy–Schwarz swap: lower bounds push forward along `Dᵀ`. -/
private theorem swap_lower (p q : ℕ → ℝ) {N : ℕ} {t : ℝ} (ht : 0 ≤ t) {w : ℕ → ℝ} (hw : w ∈ supp N)
    (h : t * sqn N w ≤ sqn (N + 1) (up p q w)) :
    t * sqn (N + 1) (up p q w) ≤ sqn N (dn p q N (up p q w)) := by
  set u := up p q w with hu
  have h1 : sqn (N + 1) u = ∑ i ∈ range N, dn p q N u i * w i := by
    rw [← adj p q u hw]
    exact sum_congr rfl fun i _ => by rw [sq]
  have h2 : (sqn (N + 1) u) ^ 2 ≤ sqn N (dn p q N u) * sqn N w := by
    rw [h1]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  rcases (sqn_nonneg (N + 1) u).eq_or_lt with h0 | h0
  · rw [← h0]; simpa using sqn_nonneg _ _
  · have h3 := mul_le_mul_of_nonneg_left h2 ht
    have h4 := mul_le_mul_of_nonneg_left h (sqn_nonneg N (dn p q N u))
    nlinarith

/-- The coefficient `√(L (i + k))` of the edge operator at level `k`. -/
private noncomputable def rt (L : ℕ → ℝ) (k i : ℕ) : ℝ := √(L (i + k))

/-- The potential `Vₖ i = (M (i + 1) - M i) - (L (i + k + 1) - L (i + k))` created when `Dₖ` and
`Dₖᵀ` are swapped. -/
private def curv (L M : ℕ → ℝ) (k i : ℕ) : ℝ := M (i + 1) - M i - (L (i + k + 1) - L (i + k))

private theorem rt_sq {L : ℕ → ℝ} (hL : ∀ i, 0 ≤ L i) (k i : ℕ) : rt L k i ^ 2 = L (i + k) :=
  Real.sq_sqrt (hL _)

private theorem edgeAdj_identity_aux {L M : ℕ → ℝ} (hL : ∀ i, 0 ≤ L i) (hM : ∀ i, 0 ≤ M i) (k n : ℕ)
    (w : ℕ → ℝ) :
    sqn (n + 1) (up (rt L k) (rt M 0) w) = sqn n (dn (rt L (k + 1)) (rt M 0) n w) +
      ∑ i ∈ range (n + 1), curv L M k i * w i ^ 2 + M 0 * w 0 ^ 2 +
      L (n + k + 1) * w n ^ 2 - M (n + 1) * w n ^ 2 := by
  have e : ∀ n, sqn n (dn (rt L (k + 1)) (rt M 0) n w) =
      ∑ i ∈ range n, (rt M 0 (i + 1) * w (i + 1) - rt L (k + 1) i * w i) ^ 2 := fun n =>
    sum_congr rfl fun i hi => by simp [dn, mem_range.mp hi]
  rw [e]
  induction n with
  | zero =>
    have h := rt_sq hL k 0
    simp only [sqn, up, curv, zero_add, range_one, sum_singleton, LinearMap.coe_mk,
      AddHom.coe_mk, range_zero, sum_empty] at h ⊢
    simp only [ite_true]
    linear_combination w 0 ^ 2 * h
  | succ n ih =>
    rw [sqn, sum_range_succ, ← sqn, ih,
      sum_range_succ (fun i => (rt M 0 (i + 1) * w (i + 1) - rt L (k + 1) i * w i) ^ 2) n,
      sum_range_succ (fun i => curv L M k i * w i ^ 2) (n + 1)]
    have h1 := rt_sq hL k (n + 1)
    have h2 := rt_sq hL (k + 1) n
    have h3 := rt_sq hM 0 (n + 1)
    have h4 : rt L (k + 1) n = rt L k (n + 1) := by simp only [rt]; congr 2; ring
    have e1 : n + 1 + k = n + k + 1 := by ring
    simp only [up, curv, LinearMap.coe_mk, AddHom.coe_mk, Nat.add_sub_cancel, Nat.succ_ne_zero,
      ite_false, h4, e1, add_zero] at h1 h2 h3 ⊢
    linear_combination (w (n + 1) ^ 2 - w n ^ 2) * h1 + (w n ^ 2 - w (n + 1) ^ 2) * h3

/-- The factorisation identity `|Dₖᵀ w|² = |Dₖ₊₁ w|² + ∑ Vₖ w² + boundary`. -/
private theorem edgeAdj_identity {L M : ℕ → ℝ} (hL : ∀ i, 0 ≤ L i) (hM : ∀ i, 0 ≤ M i) (k n : ℕ)
    {w : ℕ → ℝ}
    (hw : w ∈ supp (n + 1)) :
    sqn (n + 2) (up (rt L k) (rt M 0) w) = sqn n (dn (rt L (k + 1)) (rt M 0) n w) +
      ∑ i ∈ range (n + 1), curv L M k i * w i ^ 2 + M 0 * w 0 ^ 2 +
      L (n + k + 1) * w n ^ 2 := by
  rw [sqn, sum_range_succ, ← sqn, edgeAdj_identity_aux hL hM]
  have h3 := rt_sq hM 0 (n + 1)
  simp only [up, LinearMap.coe_mk, AddHom.coe_mk, Nat.add_sub_cancel, Nat.succ_ne_zero,
      ite_false, hw (n + 1) le_rfl, add_zero] at h3 ⊢
  linear_combination w n ^ 2 * h3

/-- One exchange step for lower bounds: the swap potential adds `s`. -/
private theorem lower_up {L M : ℕ → ℝ} (hL : ∀ i, 0 ≤ L i) (hM : ∀ i, 0 ≤ M i) {k n : ℕ} {s t : ℝ}
    (hV : ∀ i ≤ n, s ≤ curv L M k i) {w : ℕ → ℝ} (hw : w ∈ supp (n + 1))
    (h : t * sqn (n + 1) w ≤ sqn n (dn (rt L (k + 1)) (rt M 0) n w)) :
    (t + s) * sqn (n + 1) w ≤ sqn (n + 2) (up (rt L k) (rt M 0) w) := by
  rw [edgeAdj_identity hL hM k n hw]
  have h1 : s * sqn (n + 1) w ≤ ∑ i ∈ range (n + 1), curv L M k i * w i ^ 2 := by
    rw [sqn, mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (hV i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (sq_nonneg _)
  have h2 := mul_nonneg (hM 0) (sq_nonneg (w 0))
  have h3 := mul_nonneg (hL (n + k + 1)) (sq_nonneg (w n))
  linarith

/-- A map with trivial kernel on `W` preserves the dimension of `W`. -/
private theorem finrank_map_inj {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X →ₗ[ℝ] X) (W : Submodule ℝ X) (h : ∀ w ∈ W, f w = 0 → w = 0) :
    Module.finrank ℝ (W.map f) = Module.finrank ℝ W := by
  have : W.map f = LinearMap.range (f.domRestrict W) := by
    rw [LinearMap.range_domRestrict]
  rw [this]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).mpr fun w hw => ?_)
  exact Subtype.ext (h w w.2 hw)

/-- Lower bound: if every swap potential is at least `s`, then outside codimension `j`, the
level-`k` form is at least `j * s`. -/
private theorem exists_codim_lower {L M : ℕ → ℝ} (hL : ∀ i, 0 ≤ L i) (hM : ∀ i, 0 ≤ M i) {s : ℝ}
    (hs : 0 < s) (j : ℕ) : ∀ k n, (∀ k' < k + j, ∀ i ≤ n, s ≤ curv L M k' i) →
      ∃ W : Submodule ℝ (ℕ → ℝ), W ≤ supp (n + 1) ∧ n + 1 ≤ Module.finrank ℝ W + j ∧
        ∀ w ∈ W, j * s * sqn (n + 1) w ≤ sqn n (dn (rt L k) (rt M 0) n w) := by
  induction j with
  | zero =>
    intro k n _
    refine ⟨supp (n + 1), le_rfl, (finrank_supp _).ge, fun w _ => ?_⟩
    simpa using sqn_nonneg _ _
  | succ j ih =>
    intro k n hV
    cases n with
    | zero => exact ⟨⊥, bot_le, by simp, fun w hw => by simp [(Submodule.mem_bot ℝ).mp hw, sqn]⟩
    | succ n =>
      obtain ⟨W, hW, hdim, hform⟩ := ih (k + 1) n fun k' hk' i hi =>
        hV k' (by omega) i (by omega)
      have hup : ∀ w ∈ W, (j * s + s) * sqn (n + 1) w ≤ sqn (n + 2) (up (rt L k) (rt M 0) w) :=
        fun w hw => lower_up hL hM (fun i hi => hV k (by omega) i (by omega)) (hW hw)
          (hform w hw)
      have hpos : 0 < j * s + s := by positivity
      refine ⟨W.map (up (rt L k) (rt M 0)), ?_, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact up_mem _ _ (hW hw)
      · have hinj : Module.finrank ℝ (W.map (up (rt L k) (rt M 0))) = Module.finrank ℝ W := by
          refine finrank_map_inj _ _ fun w hw hk => ?_
          have h := hup w hw
          rw [hk] at h
          have h0 : sqn (n + 2) (0 : ℕ → ℝ) = 0 := by simp [sqn]
          rw [h0] at h
          exact eq_zero_of_sqn (hW hw) (le_antisymm
            (by nlinarith [sqn_nonneg (n + 1) w]) (sqn_nonneg _ _))
        rw [hinj]; omega
      · rintro _ ⟨w, hw, rfl⟩
        have := swap_lower (rt L k) (rt M 0) hpos.le (hW hw) (hup w hw)
        push_cast
        rw [add_mul (j : ℝ) 1 s, one_mul]
        exact this

/-- Pointwise multiplication. -/
private def mulL (χ : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun u i := χ i * u i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp; ring

/-- The edge energy. -/
private def en (p q : ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, (q (i + 1) * u (i + 1) - p i * u i) ^ 2

private theorem en_eq (p q : ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) : sqn N (dn p q N u) = en p q N u :=
  sum_congr rfl fun i hi => by simp [dn, mem_range.mp hi]

/-- The partition of unity `cos² + sin² = 1` splits the square sum. -/
private theorem sqn_split (θ : ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) :
    sqn N (mulL (fun i => Real.cos (θ i)) u) + sqn N (mulL (fun i => Real.sin (θ i)) u) =
      sqn N u := by
  rw [sqn, sqn, sqn, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mulL, LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination u i ^ 2 * Real.sin_sq_add_cos_sq (θ i)

/-- The localisation inequality. -/
private theorem energy_localize {p q : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (θ : ℕ → ℝ)
    (N : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (hθ : ∀ i < N, q (i + 1) * p i * (θ (i + 1) - θ i) ^ 2 ≤ ε) (u : ℕ → ℝ) :
    en p q N (mulL (fun i => Real.cos (θ i)) u) + en p q N (mulL (fun i => Real.sin (θ i)) u) ≤
      en p q N u + ε * sqn (N + 1) u := by
  have h1 : ∀ i ∈ range N,
      (q (i + 1) * (Real.cos (θ (i + 1)) * u (i + 1)) - p i * (Real.cos (θ i) * u i)) ^ 2 +
      (q (i + 1) * (Real.sin (θ (i + 1)) * u (i + 1)) - p i * (Real.sin (θ i) * u i)) ^ 2 ≤
      (q (i + 1) * u (i + 1) - p i * u i) ^ 2 + (ε / 2) * (u i ^ 2 + u (i + 1) ^ 2) := by
    intro i hi
    have h := hθ i (mem_range.mp hi)
    have hc := Real.one_sub_sq_div_two_le_cos (x := θ (i + 1) - θ i)
    rw [Real.cos_sub] at hc
    have e1 := Real.sin_sq_add_cos_sq (θ i)
    have e2 := Real.sin_sq_add_cos_sq (θ (i + 1))
    set C := Real.cos (θ (i + 1)) * Real.cos (θ i) + Real.sin (θ (i + 1)) * Real.sin (θ i)
      with hC
    have hC1 : C ≤ 1 := by
      rw [hC, ← Real.cos_sub]; exact Real.cos_le_one _
    have hpq : 0 ≤ q (i + 1) * p i := mul_nonneg (hq _) (hp _)
    have h2 : q (i + 1) * p i * (1 - C) ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left hc hpq
      linarith
    have h3 : 2 * (u (i + 1) * u i) ≤ u i ^ 2 + u (i + 1) ^ 2 := by
      nlinarith [sq_nonneg (u i - u (i + 1))]
    have h4 : 0 ≤ q (i + 1) * p i * (1 - C) := mul_nonneg hpq (by linarith)
    have h5 : q (i + 1) * p i * (1 - C) * (2 * (u (i + 1) * u i)) ≤
        ε / 2 * (u i ^ 2 + u (i + 1) ^ 2) :=
      (mul_le_mul_of_nonneg_left h3 h4).trans
        (mul_le_mul_of_nonneg_right h2 (by positivity))
    have h6 : (q (i + 1) * (Real.cos (θ (i + 1)) * u (i + 1)) - p i * (Real.cos (θ i) * u i)) ^ 2 +
      (q (i + 1) * (Real.sin (θ (i + 1)) * u (i + 1)) - p i * (Real.sin (θ i) * u i)) ^ 2 =
      (q (i + 1) * u (i + 1) - p i * u i) ^ 2 +
        q (i + 1) * p i * (1 - C) * (2 * (u (i + 1) * u i)) := by
      rw [hC]
      linear_combination (p i ^ 2 * u i ^ 2) * e1 + (q (i + 1) ^ 2 * u (i + 1) ^ 2) * e2
    linarith
  have hsum := sum_le_sum h1
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib] at hsum
  have h7 : ∑ i ∈ range N, u i ^ 2 ≤ sqn (N + 1) u := by
    rw [sqn, sum_range_succ]; linarith [sq_nonneg (u N)]
  have h8 : ∑ i ∈ range N, u (i + 1) ^ 2 ≤ sqn (N + 1) u := by
    rw [sqn, sum_range_succ']; linarith [sq_nonneg (u 0)]
  simp only [en, mulL, LinearMap.coe_mk, AddHom.coe_mk]
  nlinarith

/-- The one-edge estimate behind the coercivity bound. -/
private theorem edge_aux {r x y P : ℝ} (hr : 0 < r) (hr1 : r < 1) (h : y ^ 2 ≤ r ^ 2 * P) :
    (1 - r) * x ^ 2 - r * (1 - r) * P ≤ (y - x) ^ 2 := by
  have h1 : 0 ≤ r * ((y - x) ^ 2 - ((1 - r) * x ^ 2 - r * (1 - r) * P)) := by
    have h2 : r * ((y - x) ^ 2 - ((1 - r) * x ^ 2 - r * (1 - r) * P)) =
        (y - r * x) ^ 2 + (1 - r) * (r ^ 2 * P - y ^ 2) := by ring
    rw [h2]
    have := mul_nonneg (sub_nonneg.mpr hr1.le) (sub_nonneg.mpr h)
    positivity
  have := nonneg_of_mul_nonneg_right h1 hr
  linarith

/-- Coercivity away from the two wells. -/
private theorem energy_coercive {p q : ℕ → ℝ} {r g : ℝ} (hr : 0 < r) (hr1 : r < 1) {s N : ℕ}
    (hsN : s ≤ N)
    {w : ℕ → ℝ} (hs : w s = 0)
    (hlow : ∀ i < s, w i ≠ 0 → q i ^ 2 ≤ r ^ 2 * p i ^ 2 ∧ g ≤ (1 - r) ^ 2 * p i ^ 2)
    (htop : ∀ i, s < i → i ≤ N → w i ≠ 0 → p i ^ 2 ≤ r ^ 2 * q i ^ 2 ∧ g ≤ (1 - r) ^ 2 * q i ^ 2) :
    g * sqn (N + 1) w ≤ en p q N w := by
  let A : ℕ → ℝ := fun i => if i < s then (1 - r) * (p i ^ 2 * w i ^ 2) else
    - (r * (1 - r) * (q i ^ 2 * w i ^ 2))
  let B : ℕ → ℝ := fun i => if i < s then - (r * (1 - r) * (p i ^ 2 * w i ^ 2)) else
    (1 - r) * (q i ^ 2 * w i ^ 2)
  have hr2 : 0 < 1 - r := by linarith
  have hlow' : ∀ i < s, q i ^ 2 * w i ^ 2 ≤ r ^ 2 * (p i ^ 2 * w i ^ 2) := by
    intro i hi
    by_cases h : w i = 0
    · simp [h]
    · nlinarith [mul_le_mul_of_nonneg_right (hlow i hi h).1 (sq_nonneg (w i))]
  have htop' : ∀ i, s ≤ i → i ≤ N → p i ^ 2 * w i ^ 2 ≤ r ^ 2 * (q i ^ 2 * w i ^ 2) := by
    intro i hi hiN
    by_cases h : w i = 0
    · simp [h]
    · have : s < i := lt_of_le_of_ne hi (by rintro rfl; exact h hs)
      nlinarith [mul_le_mul_of_nonneg_right (htop i this hiN h).1 (sq_nonneg (w i))]
  have hnode : ∀ i ∈ range (N + 1), g * w i ^ 2 ≤ A i + B i := by
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases h : w i = 0
    · simp [A, B, h]
    · by_cases his : i < s
      · have := mul_le_mul_of_nonneg_right (hlow i his h).2 (sq_nonneg (w i))
        simp only [A, B, his, ite_true]
        nlinarith
      · have hs' : s < i := lt_of_le_of_ne (not_lt.mp his) (by rintro rfl; exact h hs)
        have := mul_le_mul_of_nonneg_right (htop i hs' hiN h).2 (sq_nonneg (w i))
        simp only [A, B, his, ite_false]
        nlinarith
  have hedge : ∀ i ∈ range N, A i + B (i + 1) ≤ (q (i + 1) * w (i + 1) - p i * w i) ^ 2 := by
    intro i hi
    have hiN : i < N := mem_range.mp hi
    by_cases his : i < s
    · have hy : (q (i + 1) * w (i + 1)) ^ 2 ≤ r ^ 2 * (p (i + 1) ^ 2 * w (i + 1) ^ 2) := by
        rw [mul_pow]
        rcases (show i + 1 ≤ s from his).eq_or_lt with h | h
        · rw [h, hs]; simp
        · exact hlow' _ h
      have hb : B (i + 1) ≤ - (r * (1 - r) * (p (i + 1) ^ 2 * w (i + 1) ^ 2)) := by
        rcases (show i + 1 ≤ s from his).eq_or_lt with h | h
        · simp only [B, h, hs]; simp
        · simp only [B, h, ite_true]; exact le_rfl
      have := edge_aux (x := p i * w i) hr hr1 hy
      simp only [A, his, ite_true]
      nlinarith
    · have hy := htop' i (not_lt.mp his) hiN.le
      rw [← mul_pow] at hy
      have := edge_aux (x := q (i + 1) * w (i + 1)) hr hr1 hy
      have h2 : ¬ i + 1 < s := by omega
      simp only [A, B, his, h2, ite_false]
      nlinarith
  have h1 : g * sqn (N + 1) w ≤ ∑ i ∈ range (N + 1), A i + ∑ i ∈ range (N + 1), B i := by
    rw [sqn, mul_sum, ← sum_add_distrib]; exact sum_le_sum hnode
  have h2 := sum_le_sum hedge
  rw [sum_add_distrib] at h2
  rw [sum_range_succ, sum_range_succ' B] at h1
  have hA : A N ≤ 0 := by
    simp only [A, not_lt.mpr hsN, ite_false]
    have : 0 ≤ r * (1 - r) * (q N ^ 2 * w N ^ 2) := by positivity
    linarith
  have hB : B 0 ≤ 0 := by
    by_cases h : 0 < s
    · simp only [B, h, ite_true]
      have : 0 ≤ r * (1 - r) * (p 0 ^ 2 * w 0 ^ 2) := by positivity
      linarith
    · have h0 : s = 0 := by omega
      subst h0
      simp [B, hs]
  rw [en]
  linarith

/-- One exchange step for upper bounds: the swap potential adds at most `s`. -/
private theorem upper_up {L M : ℕ → ℝ} (hL : ∀ i, 0 ≤ L i) (hM : ∀ i, 0 ≤ M i) {k n : ℕ} {s t : ℝ}
    (hV : ∀ i ≤ n, curv L M k i ≤ s) {w : ℕ → ℝ} (hw : w ∈ supp n) (hw0 : M 0 * w 0 ^ 2 = 0)
    (h : en (rt L (k + 1)) (rt M 0) (n + 1) w ≤ t * sqn (n + 2) w) :
    sqn (n + 2) (up (rt L k) (rt M 0) w) ≤ (t + s) * sqn (n + 1) w := by
  rw [edgeAdj_identity hL hM k n (supp_mono (Nat.le_succ n) hw), hw0, hw n le_rfl, en_eq]
  have h1 : ∑ i ∈ range (n + 1), curv L M k i * w i ^ 2 ≤ s * sqn (n + 1) w := by
    rw [sqn, mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (hV i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (sq_nonneg _)
  have h2 : en (rt L (k + 1)) (rt M 0) n w ≤ en (rt L (k + 1)) (rt M 0) (n + 1) w := by
    rw [en, en, sum_range_succ]; linarith [sq_nonneg (rt M 0 (n + 1) * w (n + 1) -
      rt L (k + 1) n * w n)]
  rw [sqn_eq_of_mem (by omega : n + 1 ≤ n + 2) (supp_mono (Nat.le_succ n) hw)] at h
  have h3 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [h3]
  linarith

/-- Trial spaces: if every swap potential is at most `s`, there are `m` dimensions on which the
level-`k` form is at most `m (s + ε) - s`. -/
private theorem exists_trial_upper {L M : ℕ → ℝ} (hL : ∀ i, 0 ≤ L i) (hM : ∀ i, 0 ≤ M i)
    {s ε r g : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (hr : 0 < r) (hr1 : r < 1) {n s₀ m₀ : ℕ}
    (hs₀ : s₀ ≤ n + 1)
    (hg : m₀ * (s + ε) < g) (θ : ℕ → ℝ)
    (hV : ∀ k < m₀, ∀ i ≤ n, curv L M k i ≤ s)
    (hθ0 : M 0 * Real.cos (θ 0) = 0) (hθn : ∀ i, n ≤ i → Real.cos (θ i) = 0)
    (hθs : Real.sin (θ s₀) = 0)
    (hθ : ∀ k < m₀, ∀ i < n + 1, rt M 0 (i + 1) * rt L k i * (θ (i + 1) - θ i) ^ 2 ≤ ε)
    (hlow : ∀ k < m₀, ∀ i < s₀, Real.sin (θ i) ≠ 0 →
      M i ≤ r ^ 2 * L (i + k) ∧ g ≤ (1 - r) ^ 2 * L (i + k))
    (htop : ∀ k < m₀, ∀ i, s₀ < i → i ≤ n + 1 → Real.sin (θ i) ≠ 0 →
      L (i + k) ≤ r ^ 2 * M i ∧ g ≤ (1 - r) ^ 2 * M i) (m : ℕ) :
    ∀ k, k + m ≤ m₀ → ∃ W : Submodule ℝ (ℕ → ℝ), m ≤ Module.finrank ℝ W ∧
      (∀ w ∈ W, ∀ i, Real.cos (θ i) = 0 → w i = 0) ∧
      ∀ w ∈ W, en (rt L k) (rt M 0) (n + 1) w ≤ (m * (s + ε) - s) * sqn (n + 2) w := by
  induction m with
  | zero =>
    intro k _
    refine ⟨⊥, by simp, fun w hw i _ => by simp [(Submodule.mem_bot ℝ).mp hw], fun w hw => ?_⟩
    simp [(Submodule.mem_bot ℝ).mp hw, en, sqn]
  | succ m ih =>
    intro k hk
    obtain ⟨W, hdim, hsup, hform⟩ := ih (k + 1) (by omega)
    have hWn : W ≤ supp n := fun w hw i hi => hsup w hw i (hθn i hi)
    have hWN : W ≤ supp (n + 1) := hWn.trans (supp_mono (Nat.le_succ n))
    set D := dn (rt L k) (rt M 0) (n + 1) with hD
    set t : ℝ := m * (s + ε) with ht
    have ht0 : 0 ≤ t := by positivity
    have hdim' := finrank_comap_supp (M := n + 2) (N := n + 1) D (fun u _ => dn_mem _ _ _ u) W hWN
    set W' := W.comap D ⊓ supp (n + 2) with hW'
    have hform' : ∀ u ∈ W', en (rt L k) (rt M 0) (n + 1) u ≤ t * sqn (n + 2) u := by
      intro u hu
      have hw : D u ∈ W := hu.1
      rw [← en_eq]
      refine swap_upper _ _ ht0 ?_
      have hw0 : M 0 * (D u) 0 ^ 2 = 0 := by
        rcases mul_eq_zero.mp hθ0 with h | h
        · simp [h]
        · simp [hsup _ hw 0 h]
      have := upper_up hL hM (hV k (by omega)) (hWn hw) hw0 (hform _ hw)
      simpa [ht] using this
    have hmain : ∀ u ∈ W', en (rt L k) (rt M 0) (n + 1) (mulL (fun i => Real.cos (θ i)) u) +
        (g - (t + ε)) * sqn (n + 2) (mulL (fun i => Real.sin (θ i)) u) ≤
        (t + ε) * sqn (n + 2) (mulL (fun i => Real.cos (θ i)) u) := by
      intro u hu
      have h1 := energy_localize (p := rt L k) (q := rt M 0) (fun _ => Real.sqrt_nonneg _)
        (fun _ => Real.sqrt_nonneg _) θ (n + 1) hε (hθ k (by omega)) u
      have h2 : g * sqn (n + 2) (mulL (fun i => Real.sin (θ i)) u) ≤
          en (rt L k) (rt M 0) (n + 1) (mulL (fun i => Real.sin (θ i)) u) := by
        refine energy_coercive hr hr1 hs₀ (by simp [mulL, hθs]) (fun i hi hw => ?_)
          fun i hi hiN hw => ?_
        · rw [rt_sq hL, rt_sq hM]
          exact hlow k (by omega) i hi (left_ne_zero_of_mul hw)
        · rw [rt_sq hL, rt_sq hM]
          exact htop k (by omega) i hi hiN (left_ne_zero_of_mul hw)
      have h3 := sqn_split θ (n + 2) u
      have h4 := hform' u hu
      rw [← h3] at h1 h4
      linarith
    have hgt : 0 < g - (t + ε) := by
      have h1 : ((m : ℝ) + 1) ≤ m₀ := by exact_mod_cast (by omega : m + 1 ≤ m₀)
      have h2 := mul_le_mul_of_nonneg_right h1 (add_nonneg hs hε)
      rw [ht]; linarith
    refine ⟨W'.map (mulL fun i => Real.cos (θ i)), ?_, ?_, ?_⟩
    · rw [finrank_map_inj]
      · omega
      · intro u hu hu0
        have h := hmain u hu
        have h3 := sqn_split θ (n + 2) u
        rw [hu0] at h h3
        have e1 : sqn (n + 2) (0 : ℕ → ℝ) = 0 := by simp [sqn]
        have e2 : en (rt L k) (rt M 0) (n + 1) (0 : ℕ → ℝ) = 0 := by simp [en]
        rw [e1] at h h3
        rw [e2] at h
        refine eq_zero_of_sqn hu.2 (le_antisymm ?_ (sqn_nonneg _ _))
        nlinarith [sqn_nonneg (n + 2) (mulL (fun i => Real.sin (θ i)) u)]
    · rintro _ ⟨u, _, rfl⟩ i hi
      simp [mulL, hi]
    · rintro _ ⟨u, hu, rfl⟩
      have h := hmain u hu
      have h5 := mul_nonneg hgt.le (sqn_nonneg (n + 2) (mulL (fun i => Real.sin (θ i)) u))
      have e : ((m + 1 : ℕ) : ℝ) * (s + ε) - s = t + ε := by push_cast; rw [ht]; ring
      rw [e]
      linarith

/-- The coordinate map. -/
private def coords : ℋ →ₗ[ℝ] (ℕ → ℝ) where
  toFun u n := u n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coords_apply (u : ℋ) (n : ℕ) : coords u n = u n := rfl

/-- The symmetrised Jacobi action `D Dᵀ`. -/
private def act (p q u : ℕ → ℝ) (i : ℕ) : ℝ :=
  q (i + 1) * up p q u (i + 1) - p i * up p q u i

/-- The three-term form of the Jacobi action. -/
private theorem act_eq (p q u : ℕ → ℝ) (i : ℕ) :
    act p q u i = (p i ^ 2 + q (i + 1) ^ 2) * u i - p i * q i * (if i = 0 then 0 else u (i - 1)) -
      q (i + 1) * p (i + 1) * u (i + 1) := by
  simp only [act, up, LinearMap.coe_mk, AddHom.coe_mk, Nat.succ_ne_zero, ite_false,
    Nat.add_sub_cancel]
  ring

/-- The quadratic form of the Jacobi action is that of `Dᵀ`. -/
private theorem act_pair (p q u : ℕ → ℝ) {N : ℕ} {w : ℕ → ℝ} (hw : w ∈ supp N) :
    ∑ i ∈ range N, act p q u i * w i = ∑ i ∈ range (N + 1), up p q u i * up p q w i := by
  rw [adj p q _ hw]
  exact sum_congr rfl fun i hi => by simp [dn, act, mem_range.mp hi]

private theorem act_mem (p q : ℕ → ℝ) {N : ℕ} {u : ℕ → ℝ} (hu : u ∈ supp N) :
    act p q u ∈ supp (N + 1) := fun i hi => by
  have := up_mem p q hu
  simp [act, this i hi, this (i + 1) (by omega)]

private theorem act_add (p q u v : ℕ → ℝ) : act p q (u + v) = act p q u + act p q v := by
  ext i; simp only [act, map_add, Pi.add_apply]; ring

private theorem act_smul (p q : ℕ → ℝ) (c : ℝ) (u : ℕ → ℝ) : act p q (c • u) = c • act p q u := by
  ext i; simp only [act, map_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- The graph on finitely supported sequences. -/
private def finiteGraph (p q : ℕ → ℝ) : Submodule ℝ (ℋ × ℋ) where
  carrier := {z | (Function.support (coords z.1)).Finite ∧ coords z.2 = - act p q (coords z.1)}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_add, map_add]
      exact (ha.union hb).subset (Function.support_add _ _)
    · rw [Prod.fst_add, Prod.snd_add, map_add, map_add, act_add, ha', hb', neg_add]
  zero_mem' := by
    refine ⟨by simp, ?_⟩
    ext n
    simp [act]
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.smul_fst, map_smul]
      exact ha.subset (Function.support_const_smul_subset c _)
    · rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, act_smul, ha', smul_neg]

private theorem exists_supp {u : ℕ → ℝ} (h : (Function.support u).Finite) (N : ℕ) :
    ∃ M, N ≤ M ∧ u ∈ supp M := by
  obtain ⟨B, hB⟩ := h.bddAbove
  refine ⟨max N (B + 1), le_max_left _ _, fun i hi => ?_⟩
  by_contra h0
  have := hB (Function.mem_support.mpr h0)
  have := le_max_right N (B + 1)
  omega

private theorem continuous_coord (n : ℕ) : Continuous fun u : ℋ => coords u n :=
  ((continuous_apply n).comp (lp.uniformContinuous_coe (p := 2)).continuous : _)

private theorem inner_lp (u w : ℋ) : inner ℝ u w = ∑' n, coords u n * coords w n := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun n => by simp [mul_comm, coords_apply]

private theorem inner_fin {u w : ℋ} {N : ℕ} (hw : coords w ∈ supp N) :
    inner ℝ u w = ∑ n ∈ range N, coords u n * coords w n := by
  rw [inner_lp]
  exact tsum_eq_sum fun n hn => by simp [hw n (by simpa using hn)]

private theorem norm_fin {u : ℋ} {N : ℕ} (hu : coords u ∈ supp N) : ‖u‖ ^ 2 = sqn N (coords u) := by
  rw [← real_inner_self_eq_norm_sq, inner_fin hu]
  exact sum_congr rfl fun i _ => by ring

private theorem gr_symm {p q : ℕ → ℝ} {z z' : ℋ × ℋ} (h : z ∈ finiteGraph p q)
    (h' : z' ∈ finiteGraph p q) :
    inner ℝ z.2 z'.1 = inner ℝ z.1 z'.2 := by
  obtain ⟨M, -, hM⟩ := exists_supp h.1 0
  obtain ⟨N, hMN, hN⟩ := exists_supp h'.1 M
  have hM' := supp_mono hMN hM
  rw [inner_fin hN, real_inner_comm, inner_fin hM']
  have e1 : ∑ n ∈ range N, coords z.2 n * coords z'.1 n =
      -∑ n ∈ range N, act p q (coords z.1) n * coords z'.1 n := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [h.2]; simp
  have e2 : ∑ n ∈ range N, coords z'.2 n * coords z.1 n =
      -∑ n ∈ range N, act p q (coords z'.1) n * coords z.1 n := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [h'.2]; simp
  rw [e1, e2, act_pair _ _ _ hN, act_pair _ _ _ hM']
  congr 1
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The closed operator is symmetric. -/
private theorem cl_symm {p q : ℕ → ℝ} {z z' : ℋ × ℋ}
    (h : z ∈ closure (finiteGraph p q : Set (ℋ × ℋ)))
    (h' : z' ∈ closure (finiteGraph p q : Set (ℋ × ℋ))) : inner ℝ z.2 z'.1 = inner ℝ z.1 z'.2 := by
  have key : ∀ y ∈ (finiteGraph p q : Set (ℋ × ℋ)), ∀ z' ∈ closure (finiteGraph p q : Set (ℋ × ℋ)),
      inner ℝ y.2 z'.1 = inner ℝ y.1 z'.2 := fun y hy z' hz' => by
    refine closure_minimal (s := (finiteGraph p q : Set (ℋ × ℋ)))
      (t := {z' : ℋ × ℋ | inner ℝ y.2 z'.1 = inner ℝ y.1 z'.2}) (fun x hx => gr_symm hy hx) ?_ hz'
    exact isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (finiteGraph p q : Set (ℋ × ℋ)))
    (t := {z : ℋ × ℋ | inner ℝ z.2 z'.1 = inner ℝ z.1 z'.2}) (fun x hx => key x hx z' h') ?_ h
  exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem continuous_up (p q : ℕ → ℝ) (n : ℕ) : Continuous fun u : ℋ => up p q
    (coords u) n := by
  simp only [up, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 := continuous_coord n
  by_cases h : n = 0
  · simp only [h, ite_true]
    rw [h] at h1
    exact continuous_const.sub (continuous_const.mul h1)
  · have h2 := continuous_coord (n - 1)
    simp only [h, ite_false]
    exact (continuous_const.mul h2).sub (continuous_const.mul h1)

/-- The closed operator acts coordinatewise by the Jacobi action. -/
private theorem cl_act {p q : ℕ → ℝ} {z : ℋ × ℋ} (h : z ∈ closure (finiteGraph p q : Set (ℋ × ℋ)))
    (n : ℕ) :
    coords z.2 n = - act p q (coords z.1) n := by
  refine closure_minimal (s := (finiteGraph p q : Set (ℋ × ℋ)))
    (t := {z : ℋ × ℋ | coords z.2 n = - act p q (coords z.1) n}) (fun x hx => congrFun hx.2 n) ?_ h
  refine isClosed_eq ((continuous_coord n).comp continuous_snd) ?_
  have h1 := (continuous_up p q n).comp (continuous_fst (X := ℋ) (Y := ℋ))
  have h2 := (continuous_up p q (n + 1)).comp (continuous_fst (X := ℋ) (Y := ℋ))
  simp only [act]
  exact ((continuous_const.mul h2).sub (continuous_const.mul h1)).neg

/-- The localised energy inequality on the closed graph. -/
private theorem cl_energy {p q : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (θ : ℕ → ℝ) {N : ℕ} (hθN : ∀ i, N ≤ i → Real.cos (θ i) = 0) {ε r g : ℝ} (hε : 0 ≤ ε)
    (hr : 0 < r) (hr1 : r < 1) {s : ℕ} (hs : Real.sin (θ s) = 0)
    (hθ : ∀ i, p (i + 1) * q (i + 1) * (θ (i + 1) - θ i) ^ 2 ≤ ε)
    (hlow : ∀ i < s, Real.sin (θ i) ≠ 0 →
      p i ^ 2 ≤ r ^ 2 * q (i + 1) ^ 2 ∧ g ≤ (1 - r) ^ 2 * q (i + 1) ^ 2)
    (htop : ∀ i, s < i → Real.sin (θ i) ≠ 0 →
      q (i + 1) ^ 2 ≤ r ^ 2 * p i ^ 2 ∧ g ≤ (1 - r) ^ 2 * p i ^ 2)
    {z : ℋ × ℋ} (h : z ∈ closure (finiteGraph p q : Set (ℋ × ℋ))) :
    sqn (N + 1) (up p q (mulL (fun i => Real.cos (θ i)) (coords z.1))) +
      g * (‖z.1‖ ^ 2 - sqn N (mulL (fun i => Real.cos (θ i)) (coords z.1))) - ε * ‖z.1‖ ^ 2 ≤
      -inner ℝ z.2 z.1 := by
  refine closure_minimal (s := (finiteGraph p q : Set (ℋ × ℋ)))
    (t := {z : ℋ × ℋ | sqn (N + 1) (up p q (mulL (fun i => Real.cos (θ i)) (coords z.1))) +
      g * (‖z.1‖ ^ 2 - sqn N (mulL (fun i => Real.cos (θ i)) (coords z.1))) - ε * ‖z.1‖ ^ 2 ≤
      -inner ℝ z.2 z.1}) ?_ ?_ h
  · rintro z hz
    obtain ⟨M, hM, hu⟩ := exists_supp hz.1 (max N s)
    have hsM : s ≤ M := (le_max_right _ _).trans hM
    have hNM : N ≤ M := (le_max_left _ _).trans hM
    set u : ℕ → ℝ := coords z.1 with hudef
    set c : ℕ → ℝ := mulL (fun i => Real.cos (θ i)) u with hc
    set d : ℕ → ℝ := mulL (fun i => Real.sin (θ i)) u with hd
    have hcN : c ∈ supp N := fun i hi => by simp [hc, mulL, hθN i hi]
    have hdM : d ∈ supp M := fun i hi => by simp [hd, mulL, hu i hi]
    have e1 : -inner ℝ z.2 z.1 = sqn (M + 1) (up p q u) := by
      rw [inner_fin hu]
      have : ∑ n ∈ range M, coords z.2 n * coords z.1 n = - ∑ n ∈ range M, act p q u n * u n := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [hz.2]; simp [hudef]
      rw [this, neg_neg, act_pair _ _ _ hu]
      exact sum_congr rfl fun i _ => by ring
    have e2 : ∀ v : ℕ → ℝ, sqn (M + 1) (up p q v) =
        en (fun i => q (i + 1)) p M v + p 0 ^ 2 * v 0 ^ 2 := by
      intro v
      rw [sqn, sum_range_succ', en]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        simp only [up, LinearMap.coe_mk, AddHom.coe_mk, Nat.succ_ne_zero, ite_false,
          Nat.add_sub_cancel]
        ring
      · simp [up]; ring
    have h1 := energy_localize (p := fun i => q (i + 1)) (q := p) (fun _ => hq _) hp θ M hε
      (fun i _ => hθ i) u
    have h2 : g * sqn (M + 1) d ≤ en (fun i => q (i + 1)) p M d :=
      energy_coercive hr hr1 hsM (by simp [hd, mulL, hs])
        (fun i hi hw => hlow i hi (left_ne_zero_of_mul hw))
        fun i hi _ hw => htop i hi (left_ne_zero_of_mul hw)
    have h3 := sqn_split θ (M + 1) u
    have h4 : c 0 ^ 2 + d 0 ^ 2 = u 0 ^ 2 := by
      simp only [hc, hd, mulL, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination u 0 ^ 2 * Real.sin_sq_add_cos_sq (θ 0)
    have h5 : sqn (N + 1) (up p q c) = sqn (M + 1) (up p q c) :=
      (sqn_eq_of_mem (by omega) (up_mem p q hcN)).symm
    have h6 : ‖z.1‖ ^ 2 = sqn (M + 1) u := by
      rw [norm_fin hu, sqn_eq_of_mem (Nat.le_succ M) hu]
    have h7 : sqn N c = sqn (M + 1) c := (sqn_eq_of_mem (by omega) hcN).symm
    simp only [Set.mem_ofPred_eq]
    rw [e1, h5, h6, h7, e2, e2, ← h3, ← h4]
    rw [← hc, ← hd] at h1 h3
    have h8 := mul_nonneg (sq_nonneg (p 0)) (sq_nonneg (d 0))
    have h9 : g * (sqn (M + 1) u - sqn (M + 1) c) = g * sqn (M + 1) d := by rw [← h3]; ring
    rw [h3, h9]
    linarith
  · have hcc : ∀ i, Continuous fun u : ℋ => mulL (fun i => Real.cos (θ i)) (coords u) i := fun i =>
      continuous_const.mul (continuous_coord i)
    have hcu : ∀ i, Continuous fun u : ℋ =>
        up p q (mulL (fun i => Real.cos (θ i)) (coords u)) i := by
      intro i
      simp only [up, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : i = 0
      · simp only [h, ite_true]
        exact continuous_const.sub (continuous_const.mul (hcc 0))
      · simp only [h, ite_false]
        exact (continuous_const.mul (hcc (i - 1))).sub (continuous_const.mul (hcc i))
    have h1 : Continuous fun z : ℋ × ℋ =>
        sqn (N + 1) (up p q (mulL (fun i => Real.cos (θ i)) (coords z.1))) :=
      continuous_finsetSum _ fun i _ => ((hcu i).comp continuous_fst).pow 2
    have h2 : Continuous fun z : ℋ × ℋ => sqn N (mulL (fun i => Real.cos (θ i)) (coords z.1)) :=
      continuous_finsetSum _ fun i _ => ((hcc i).comp continuous_fst).pow 2
    have h3 : Continuous fun z : ℋ × ℋ => ‖z.1‖ ^ 2 := (continuous_norm.comp continuous_fst).pow 2
    have h4 : Continuous fun z : ℋ × ℋ => -inner ℝ z.2 z.1 :=
      (continuous_snd.inner continuous_fst).neg
    exact isClosed_le ((h1.add (continuous_const.mul (h3.sub h2))).sub (continuous_const.mul h3)) h4

/-- A form lower bound outside codimension `m` bounds the largest of `m + 1` eigenvalues below. -/
private theorem lower_concl {p q : ℕ → ℝ} {N m : ℕ} {χ : ℕ → ℝ} {t ε g : ℝ} (hgt : t ≤ g)
    (hen : ∀ z ∈ closure (finiteGraph p q : Set (ℋ × ℋ)),
      sqn (N + 1) (up p q (mulL χ (coords z.1))) + g * (‖z.1‖ ^ 2 - sqn N (mulL χ (coords z.1))) -
        ε * ‖z.1‖ ^ 2 ≤ -inner ℝ z.2 z.1)
    (hχN : ∀ i, N ≤ i → χ i = 0) (hχ : ∀ i, χ i ^ 2 ≤ 1)
    {W : Submodule ℝ (ℕ → ℝ)} (hW : W ≤ supp N) (hdim : N ≤ Module.finrank ℝ W + m)
    (hform : ∀ v ∈ W, (∀ i, χ i = 0 → v i = 0) → t * sqn N v ≤ sqn (N + 1) (up p q v))
    (e : Fin (m + 1) → ℋ) (ρ : Fin (m + 1) → ℝ) {R : ℝ} (hR : ∀ i, ρ i ≤ R)
    (hρ : Function.Injective ρ) (he : ∀ i, e i ≠ 0)
    (hmem : ∀ i, (e i, (-(ρ i)) • e i) ∈ closure (finiteGraph p q : Set (ℋ × ℋ))) : t - ε ≤ R := by
  -- the eigenvectors are orthogonal
  have horth : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = 0 := by
    intro i j hij
    have h := cl_symm (hmem i) (hmem j)
    simp only [inner_smul_left, inner_smul_right] at h
    simp only [conj_trivial, neg_mul, neg_inj, mul_eq_mul_right_iff] at h
    exact h.resolve_left (hρ.ne hij)
  let S : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℋ := Fintype.linearCombination ℝ e
  have hS : ∀ c, S c = ∑ i, c i • e i := fun c => Fintype.linearCombination_apply ℝ e c
  let f : (Fin (m + 1) → ℝ) →ₗ[ℝ] (ℕ → ℝ) := (mulL χ).comp (coords.comp S)
  have hf : ∀ c, f c ∈ supp N := fun c i hi => by simp [f, mulL, hχN i hi]
  have h1 := finrank_comap (f.codRestrict (supp N) hf) (W.comap (supp N).subtype)
  have e1 : Module.finrank ℝ (W.comap (supp N).subtype) = Module.finrank ℝ W :=
    (Submodule.comapSubtypeEquivOfLe hW).finrank_eq
  rw [finrank_supp, e1, Module.finrank_fin_fun] at h1
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := (W.comap (supp N).subtype).comap (f.codRestrict (supp N) hf)) (by
      intro hbot
      rw [hbot, finrank_bot] at h1
      omega)
  have hcW : f c ∈ W := by simpa using hc
  set u : ℋ := S c with hu
  have hmemu : (u, -∑ i, (ρ i * c i) • e i) ∈ closure (finiteGraph p q : Set (ℋ × ℋ)) := by
    have h2 : ∑ i, c i • ((e i, (-(ρ i)) • e i) : ℋ × ℋ) ∈ (finiteGraph p q).topologicalClosure :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
    have h3 : ∑ i, c i • ((e i, (-(ρ i)) • e i) : ℋ × ℋ) = (u, -∑ i, (ρ i * c i) • e i) := by
      ext1
      · rw [Prod.fst_sum, hu, hS]; rfl
      · rw [Prod.snd_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Prod.smul_snd, smul_smul, ← neg_smul]
        congr 1; ring
    rw [h3] at h2
    exact h2
  have hnorm : ‖u‖ ^ 2 = ∑ i, c i ^ 2 * ‖e i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hu, hS, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; ring
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, horth i j hji.symm]; simp
    · simp
  have hinner : -inner ℝ (-∑ i, (ρ i * c i) • e i) u = ∑ i, ρ i * (c i ^ 2 * ‖e i‖ ^ 2) := by
    rw [inner_neg_left, neg_neg, hu, hS, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; ring
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, horth i j hji.symm]; simp
    · simp
  have hpos : 0 < ‖u‖ ^ 2 := by
    rw [hnorm]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, ?_⟩
    have h2 : 0 < ‖e i‖ := norm_pos_iff.mpr (he i)
    have h3 : 0 < c i ^ 2 := by have : c i ≠ 0 := hi; positivity
    positivity
  have hle : -inner ℝ (-∑ i, (ρ i * c i) • e i) u ≤ R * ‖u‖ ^ 2 := by
    rw [hinner, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hR i) (by positivity)
  have h4 := hen _ hmemu
  have h5 : mulL χ (coords u) = f c := rfl
  have h6 := hform (f c) hcW fun i hi => by simp [f, mulL, hi]
  have h7 : sqn N (f c) ≤ ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_lp]
    have hsum : Summable fun n => coords u n * coords u n := by
      simpa [coords_apply, ← sq] using lp.summable_inner (𝕜 := ℝ) u u
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hsum.sum_le_tsum (range N)
      fun i _ => mul_self_nonneg _)
    have : f c i = χ i * coords u i := rfl
    rw [this, mul_pow, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (hχ i)
  simp only [h5] at h4
  have h8 := mul_le_mul_of_nonneg_left h7 (sub_nonneg.mpr hgt)
  have h9 : (t - ε) * ‖u‖ ^ 2 ≤ R * ‖u‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_right h9 hpos

/-- Extension by zero. -/
private def exl (M : ℕ) : EuclideanSpace ℝ (Fin M) →ₗ[ℝ] (ℕ → ℝ) where
  toFun x i := if h : i < M then x ⟨i, h⟩ else 0
  map_add' x y := by ext i; by_cases h : i < M <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i < M <;> simp [h]

private theorem exl_mem (M : ℕ) (x : EuclideanSpace ℝ (Fin M)) : exl M x ∈ supp M := fun i hi => by
  simp [exl, Nat.not_lt.mpr hi]

private theorem exl_fin (M : ℕ) (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) : exl M x i = x i := by
  simp [exl]

private theorem inner_exl (M : ℕ) (x y : EuclideanSpace ℝ (Fin M)) :
    inner ℝ x y = ∑ i ∈ range M, exl M x i * exl M y i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => exl M x i * exl M y i), PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [exl_fin, mul_comm]

/-- The truncated Jacobi operator. -/
private def tr (p q : ℕ → ℝ) (M : ℕ) : EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) where
  toFun x := WithLp.toLp 2 fun i => act p q (exl M x) i
  map_add' x y := by ext i; simp [act_add]
  map_smul' c x := by ext i; simp [act_smul]

private theorem inner_tr (p q : ℕ → ℝ) (M : ℕ) (x y : EuclideanSpace ℝ (Fin M)) :
    inner ℝ (tr p q M x) y =
      ∑ i ∈ range (M + 1), up p q (exl M x) i * up p q (exl M y) i := by
  rw [← act_pair _ _ _ (exl_mem M y),
    ← Fin.sum_univ_eq_sum_range (fun i => act p q (exl M x) i * exl M y i), PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [exl_fin, mul_comm, tr]

private theorem tr_symm (p q : ℕ → ℝ) (M : ℕ) : (tr p q M).IsSymmetric := fun x y => by
  rw [inner_tr, real_inner_comm, inner_tr]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- Low eigenvectors of the truncated operator produced by a trial space. -/
private theorem exists_truncated_eigenvectors {p q : ℕ → ℝ} {M m : ℕ} {t : ℝ}
    {W : Submodule ℝ (ℕ → ℝ)} (hW : W ≤ supp M)
    (hdim : m ≤ Module.finrank ℝ W)
    (hform : ∀ w ∈ W, sqn (M + 1) (up p q w) ≤ t * sqn M w) :
    ∃ (y : Fin m → ℕ → ℝ) (θ : Fin m → ℝ), (∀ a, y a ∈ supp M) ∧
      (∀ a b, ∑ i ∈ range M, y a i * y b i = if a = b then 1 else 0) ∧
      (∀ a, 0 ≤ θ a ∧ θ a ≤ t) ∧ ∀ a, ∀ i < M, act p q (y a) i = θ a * y a i := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = M := by simp
  set b := (tr_symm p q M).eigenvectorBasis hn with hb
  set ev := (tr_symm p q M).eigenvalues hn with hev
  have hbe : ∀ i, tr p q M (b i) = ev i • b i := fun i =>
    (tr_symm p q M).apply_eigenvectorBasis hn i
  classical
  let I : Finset (Fin M) := univ.filter fun i => ev i ≤ t
  have hI : m ≤ I.card := by
    by_contra hlt
    push Not at hlt
    -- a vector of the trial space orthogonal to all low eigenvectors
    have hWe : W = (W.comap (exl M)).map (exl M) := by
      ext w
      simp only [Submodule.mem_map, Submodule.mem_comap]
      constructor
      · intro hw
        have h1 : exl M (WithLp.toLp 2 fun i : Fin M => w i) = w := by
          ext i
          by_cases h : i < M
          · simp [exl, h]
          · simp [exl, h, hW hw i (not_lt.mp h)]
        exact ⟨_, by rw [h1]; exact hw, h1⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    have h1 : m ≤ Module.finrank ℝ (W.comap (exl M)) := by
      refine hdim.trans ?_
      conv_lhs => rw [hWe]
      exact Submodule.finrank_map_le _ _
    let F : (W.comap (exl M)) →ₗ[ℝ] (I → ℝ) :=
      LinearMap.pi fun i => (innerₛₗ ℝ (b i)).comp (W.comap (exl M)).subtype
    have h2 : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; omega)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    have hxI : ∀ i, ev i ≤ t → inner ℝ (b i) (x : EuclideanSpace ℝ (Fin M)) = 0 := by
      intro i hi
      have := congrFun (LinearMap.mem_ker.mp hx) ⟨i, by simp [I, hi]⟩
      simpa [F] using this
    have hx0' : (x : EuclideanSpace ℝ (Fin M)) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have h3 : inner ℝ (tr p q M x) (x : EuclideanSpace ℝ (Fin M)) =
        ∑ i, ev i * inner ℝ (b i) (x : EuclideanSpace ℝ (Fin M)) ^ 2 := by
      rw [← b.sum_inner_mul_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [tr_symm p q M, hbe, inner_smul_right, real_inner_comm]; ring
    have h4 : ‖(x : EuclideanSpace ℝ (Fin M))‖ ^ 2 =
        ∑ i, inner ℝ (b i) (x : EuclideanSpace ℝ (Fin M)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
      exact sum_congr rfl fun i _ => by rw [real_inner_comm]; ring
    have h5 := hform _ x.2
    have h6 : sqn (M + 1) (up p q (exl M x)) =
        inner ℝ (tr p q M x) (x : EuclideanSpace ℝ (Fin M)) := by
      rw [inner_tr]; exact sum_congr rfl fun i _ => by ring
    have h7 : sqn M (exl M x) = ‖(x : EuclideanSpace ℝ (Fin M))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_exl]; exact sum_congr rfl fun i _ => by ring
    rw [h6, h7, h3, h4, mul_sum, ← sub_nonneg, ← sum_sub_distrib] at h5
    have h8 : ∀ i, inner ℝ (b i) (x : EuclideanSpace ℝ (Fin M)) = 0 := by
      have hle : ∀ i ∈ (univ : Finset (Fin M)),
          t * inner ℝ (b i) (x : EuclideanSpace ℝ (Fin M)) ^ 2 -
            ev i * inner ℝ (b i) (x : EuclideanSpace ℝ (Fin M)) ^ 2 ≤ 0 := by
        intro i _
        by_cases hi : ev i ≤ t
        · simp [hxI i hi]
        · nlinarith [sq_nonneg (inner ℝ (b i) (x : EuclideanSpace ℝ (Fin M)))]
      have h9 := (sum_eq_zero_iff_of_nonpos hle).mp (le_antisymm (sum_nonpos hle) h5)
      intro i
      by_cases hi : ev i ≤ t
      · exact hxI i hi
      · have h10 := h9 i (mem_univ _)
        have h11 : (t - ev i) * inner ℝ (b i) (x : EuclideanSpace ℝ (Fin M)) ^ 2 = 0 := by
          linarith
        have h12 : t - ev i ≠ 0 := by intro h; exact hi (by linarith)
        simpa using (mul_eq_zero.mp h11).resolve_left h12
    refine hx0' (norm_eq_zero.mp ?_)
    simpa [h8] using h4
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq hI
  let σ := J.equivFinOfCardEq hJc
  refine ⟨fun a => exl M (b (σ.symm a)), fun a => ev (σ.symm a), fun a => exl_mem _ _,
    fun a c => ?_, fun a => ⟨?_, ?_⟩, fun a i hi => ?_⟩
  · rw [← inner_exl, b.inner_eq_ite]
    simp [Subtype.ext_iff.symm]
  · have h1 : ev (σ.symm a) = inner ℝ (tr p q M (b (σ.symm a))) (b (σ.symm a)) := by
      rw [hbe, inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one]; simp
    change 0 ≤ ev (σ.symm a)
    rw [h1, inner_tr]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  · exact (mem_filter.mp (hJ (σ.symm a).2)).2
  · have h1 := congrArg (fun x => exl M x i) (hbe (σ.symm a))
    have h2 : exl M (tr p q M (b (σ.symm a))) i = act p q (exl M (b (σ.symm a))) i := by
      simp [exl, tr, hi]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h2, h1]

/-- Decay of the truncated eigenvectors. -/
private theorem decay {p q : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i) {i₀ M : ℕ} {t θ : ℝ}
    (hi₀ : 1 ≤ i₀) {y : ℕ → ℝ} (hy : y ∈ supp M) (hact : ∀ i < M, act p q y i = θ * y i)
    (hθ : θ ≤ t) (hbig : ∀ i, i₀ ≤ i → 4 * t ≤ p i ^ 2 ∧ 4 * q (i + 1) ≤ p i) (d : ℕ) :
    ∀ i, i + d = M → i₀ ≤ i → p i * |y i| ≤ 2 * (q i * |y (i - 1)|) := by
  induction d with
  | zero =>
    intro i hi _
    rw [hy i (by omega), abs_zero, mul_zero]
    have := hq i
    positivity
  | succ d ih =>
    intro i hi hi0
    have h1 := ih (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h1
    obtain ⟨h2, h3⟩ := hbig i hi0
    have h4 := hact i (by omega)
    rw [act_eq, ite_eq_right (by omega : i ≠ 0)] at h4
    have h5 : (p i ^ 2 + q (i + 1) ^ 2 - θ) * |y i| ≤
        p i * q i * |y (i - 1)| + q (i + 1) * (p (i + 1) * |y (i + 1)|) := by
      have h6 : (p i ^ 2 + q (i + 1) ^ 2 - θ) * y i =
          p i * q i * y (i - 1) + q (i + 1) * p (i + 1) * y (i + 1) := by linarith
      have h7 : 0 ≤ p i ^ 2 + q (i + 1) ^ 2 - θ := by
        nlinarith [sq_nonneg (q (i + 1)), sq_nonneg (p i)]
      calc _ = |(p i ^ 2 + q (i + 1) ^ 2 - θ) * y i| := by rw [abs_mul, abs_of_nonneg h7]
        _ ≤ |p i * q i * y (i - 1)| + |q (i + 1) * p (i + 1) * y (i + 1)| := by
          rw [h6]; exact abs_add_le _ _
        _ = _ := by
          rw [abs_mul, abs_mul (q (i + 1) * p (i + 1)),
            abs_of_nonneg (mul_nonneg (hp i).le (hq i)),
            abs_of_nonneg (mul_nonneg (hq _) (hp _).le)]
          ring
    have h8 := mul_le_mul_of_nonneg_left h1 (hq (i + 1))
    have h9 : (4 * q (i + 1)) ^ 2 ≤ p i ^ 2 :=
      pow_le_pow_left₀ (by have := hq (i + 1); positivity) h3 2
    have h10 : p i ^ 2 / 2 * |y i| ≤ p i * q i * |y (i - 1)| := by
      have h11 : p i ^ 2 / 2 ≤ p i ^ 2 + q (i + 1) ^ 2 - θ - 2 * q (i + 1) ^ 2 := by
        nlinarith [sq_nonneg (p i)]
      have h12 := mul_le_mul_of_nonneg_right h11 (abs_nonneg (y i))
      nlinarith
    have h13 : p i * (p i * |y i|) ≤ p i * (2 * (q i * |y (i - 1)|)) := by nlinarith
    exact le_of_mul_le_mul_left h13 (hp i)

/-- Uniform geometric decay of truncated eigenvectors and of their boundary terms. -/
private theorem decay_all {p q : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i) {i₀ M : ℕ} {t θ : ℝ}
    (hi₀ : 1 ≤ i₀) {y : ℕ → ℝ} (hy : y ∈ supp M) (hact : ∀ i < M, act p q y i = θ * y i)
    (hθ : θ ≤ t) (hbig : ∀ i, i₀ ≤ i → 4 * t ≤ p i ^ 2 ∧ 4 * q (i + 1) ≤ p i ∧ 4 * q i ≤ p i ∧
      4 * (p (i + 1) * q (i + 1)) ≤ p i ^ 2) (hy1 : ∀ i, |y i| ≤ 1) :
    (∀ i, |y i| ≤ (1 / 2 : ℝ) ^ (i - i₀)) ∧
      ∀ d, p (i₀ + d) * q (i₀ + d) * |y (i₀ + d - 1)| ≤ (1 / 2 : ℝ) ^ d * (p i₀ * q i₀) := by
  have h : ∀ i, i₀ ≤ i → p i * |y i| ≤ 2 * (q i * |y (i - 1)|) := by
    intro i hi
    by_cases hiM : i ≤ M
    · exact decay hp hq hi₀ hy hact hθ (fun i hi => ⟨(hbig i hi).1, (hbig i hi).2.1⟩) (M - i) i
        (by omega) hi
    · rw [hy i (by omega), abs_zero, mul_zero]
      have := hq i
      positivity
  constructor
  · have h1 : ∀ d, |y (i₀ + d)| ≤ (1 / 2 : ℝ) ^ d := by
      intro d
      induction d with
      | zero => simpa using hy1 i₀
      | succ d ih =>
        have h2 := h (i₀ + (d + 1)) (by omega)
        have e : i₀ + (d + 1) - 1 = i₀ + d := by omega
        rw [e] at h2
        have h3 := (hbig (i₀ + (d + 1)) (by omega)).2.2.1
        have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (y (i₀ + d)))
        have h5 : p (i₀ + (d + 1)) * |y (i₀ + (d + 1))| ≤
            p (i₀ + (d + 1)) * (1 / 2 * |y (i₀ + d)|) := by linarith
        have h6 := le_of_mul_le_mul_left h5 (hp _)
        rw [pow_succ]; linarith
    intro i
    by_cases hi : i₀ ≤ i
    · have := h1 (i - i₀)
      rwa [Nat.add_sub_cancel' hi] at this
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simpa using hy1 i
  · intro d
    induction d with
    | zero =>
      have h1 := mul_nonneg (hp i₀).le (hq i₀)
      simpa using mul_le_mul_of_nonneg_left (hy1 (i₀ - 1)) h1
    | succ d ih =>
      have h2 := h (i₀ + d) (by omega)
      have h3 := (hbig (i₀ + d) (by omega)).2.2.2
      have e : i₀ + (d + 1) - 1 = i₀ + d := by omega
      rw [e, ← add_assoc]
      have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (y (i₀ + d)))
      have h5 := mul_le_mul_of_nonneg_left h2 (hp (i₀ + d)).le
      rw [pow_succ]
      nlinarith

/-- A formal eigenvector that vanishes at the first site is zero. -/
private theorem recur_zero {p q y : ℕ → ℝ} {θ : ℝ} (hpq : ∀ i, q (i + 1) * p (i + 1) ≠ 0)
    (h : ∀ i, act p q y i = θ * y i) (h0 : y 0 = 0) : y = 0 := by
  have h1 : ∀ i, y i = 0 ∧ y (i + 1) = 0 := by
    intro i
    induction i with
    | zero =>
      have h2 := h 0
      rw [act_eq, h0] at h2
      simp only [ite_true, mul_zero, zero_sub, zero_add, sub_zero, neg_eq_zero] at h2
      exact ⟨h0, (mul_eq_zero.mp h2).resolve_left (hpq 0)⟩
    | succ i ih =>
      have h2 := h (i + 1)
      rw [act_eq, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, ih.1, ih.2] at h2
      simp only [mul_zero, zero_sub, sub_zero, neg_eq_zero] at h2
      exact ⟨ih.2, (mul_eq_zero.mp h2).resolve_left (hpq (i + 1))⟩
  ext i
  exact (h1 i).1

/-- Dominated coordinatewise convergence implies convergence in `ℓ²`. -/
private theorem tendsto_lp {U : Filter ℕ} [U.NeBot] {f : ℕ → ℋ} {g : ℋ} {bd : ℕ → ℝ}
    (hbd : Summable fun n => bd n ^ 2) (hf : ∀ M n, |coords (f M) n| ≤ bd n)
    (hlim : ∀ n, Tendsto (fun M => coords (f M) n) U (𝓝 (coords g n))) : Tendsto f U (𝓝 g) := by
  have hg : ∀ n, |coords g n| ≤ bd n := fun n =>
    le_of_tendsto (hlim n).abs (Eventually.of_forall fun M => hf M n)
  have h1 : Tendsto (fun M => ∑' n, (coords (f M) n - coords g n) ^ 2) U
      (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n => 4 * bd n ^ 2)
      (hbd.mul_left 4) (fun n => ?_) (Eventually.of_forall fun M n => ?_)
    · have := ((hlim n).sub_const (coords g n)).pow 2
      simpa using this
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h2 := abs_sub (coords (f M) n) (coords g n)
      have h3 : |coords (f M) n - coords g n| ≤ 2 * bd n := by linarith [hf M n, hg n]
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h4
      nlinarith
  have h2 : ∀ M, ∑' n, (coords (f M) n - coords g n) ^ 2 = ‖f M - g‖ ^ 2 := fun M => by
    rw [← real_inner_self_eq_norm_sq, inner_lp]
    exact tsum_congr fun n => by rw [map_sub, Pi.sub_apply]; ring
  simp only [h2, tsum_zero] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := h1.sqrt
  simpa using h3

/-- An element of `ℓ²` from a square-summable sequence. -/
private def mkH (u : ℕ → ℝ) (h : Summable fun n => u n ^ 2) : ℋ :=
  ⟨u, memℓp_gen (by simpa using h)⟩

private theorem coords_mkH (u : ℕ → ℝ) (h : Summable fun n => u n ^ 2) : coords (mkH u h) = u := rfl

private theorem summable_supp {M : ℕ} {u : ℕ → ℝ} (hu : u ∈ supp M) : Summable fun n => u n ^ 2 :=
  summable_of_ne_finset_zero (s := range M) fun n hn => by simp [hu n (by simpa using hn)]

/-- Bounded real sequences converge along an ultrafilter. -/
private theorem exists_lim (U : Ultrafilter ℕ) {a b : ℝ} {x : ℕ → ℝ} (hx : ∀ M, x M ∈ Set.Icc a b) :
    ∃ l ∈ Set.Icc a b, Tendsto x U (𝓝 l) := by
  obtain ⟨l, hl, h⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map x)
    (le_principal_iff.mpr (Ultrafilter.mem_map.mpr (Filter.univ_mem' hx)))
  exact ⟨l, hl, h⟩

/-- Trial spaces produce eigenvectors of the closed operator. -/
private theorem exists_closed_eigenvectors {p q : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i)
    (hq' : ∀ i, 0 < q (i + 1)) {i₀ : ℕ} {t : ℝ} (hi₀ : 1 ≤ i₀)
    (hbig : ∀ i, i₀ ≤ i → 4 * t ≤ p i ^ 2 ∧ 4 * q (i + 1) ≤ p i ∧ 4 * q i ≤ p i ∧
      4 * (p (i + 1) * q (i + 1)) ≤ p i ^ 2) {N m : ℕ} {W : Submodule ℝ (ℕ → ℝ)}
    (hW : W ≤ supp N) (hdim : m ≤ Module.finrank ℝ W)
    (hform : ∀ w ∈ W, sqn (N + 1) (up p q w) ≤ t * sqn N w) :
    ∃ (e : Fin m → ℋ) (θ : Fin m → ℝ), Function.Injective θ ∧ (∀ a, θ a ≤ t) ∧
      (∀ a, e a ≠ 0) ∧ ∀ a, (e a, (-(θ a)) • e a) ∈ closure (finiteGraph p q : Set (ℋ × ℋ)) := by
  have htr : ∀ M : ℕ, _ := fun M => exists_truncated_eigenvectors (p := p) (q := q)
    (M := N + i₀ + M) (m := m) (t := t)
    (hW.trans (supp_mono (by omega))) hdim fun w hw => by
      rw [sqn_eq_of_mem (by omega : N ≤ N + i₀ + M) (hW hw),
        sqn_eq_of_mem (by omega : N + 1 ≤ N + i₀ + M + 1) (up_mem p q (hW hw))]
      exact hform w hw
  choose y θ hysupp horth hθ hact using htr
  have hy1 : ∀ M a i, |y M a i| ≤ 1 := by
    intro M a i
    by_cases hi : i < N + i₀ + M
    · have h1 := horth M a a
      rw [ite_eq_left rfl] at h1
      have h2 : y M a i * y M a i ≤ 1 := by
        rw [← h1]
        exact single_le_sum (f := fun i => y M a i * y M a i) (fun j _ => mul_self_nonneg _)
          (mem_range.mpr hi)
      exact abs_le_one_iff_mul_self_le_one.mpr h2
    · rw [hysupp M a i (by omega)]; simp
  have hdec := fun M a => decay_all hp hq hi₀ (hysupp M a) (hact M a) (hθ M a).2 hbig (hy1 M a)
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hylim : ∀ a n, ∃ l ∈ Set.Icc (-1 : ℝ) 1, Tendsto (fun M => y M a n) U (𝓝 l) := fun a n =>
    exists_lim U fun M => abs_le.mp (hy1 M a n)
  have hθlim : ∀ a, ∃ l ∈ Set.Icc (0 : ℝ) t, Tendsto (fun M => θ M a) U (𝓝 l) := fun a =>
    exists_lim U fun M => hθ M a
  choose Y _ hY using hylim
  choose Θ hΘ hΘlim using hθlim
  set bd : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n - i₀) with hbd
  have hbds : Summable fun n => bd n ^ 2 := by
    refine (summable_nat_add_iff i₀).mp ?_
    have : (fun n => bd (n + i₀) ^ 2) = fun n => (1 / 4 : ℝ) ^ n := by
      ext n
      simp only [hbd, Nat.add_sub_cancel]
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [this]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hYbd : ∀ a n, |Y a n| ≤ bd n := fun a n =>
    le_of_tendsto (hY a n).abs (Eventually.of_forall fun M => (hdec M a).1 n)
  have hYs : ∀ a, Summable fun n => Y a n ^ 2 := fun a =>
    Summable.of_nonneg_of_le (fun n => sq_nonneg _)
      (fun n => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hYbd a n) 2) hbds
  let f : ℕ → Fin m → ℋ := fun M a => mkH (y M a) (summable_supp (hysupp M a))
  let e : Fin m → ℋ := fun a => mkH (Y a) (hYs a)
  have hfe : ∀ a, Tendsto (fun M => f M a) U (𝓝 (e a)) := fun a =>
    tendsto_lp hbds (fun M n => (hdec M a).1 n) (hY a)
  -- orthonormality passes to the limit
  have hee : ∀ a b, inner ℝ (e a) (e b) = if a = b then (1 : ℝ) else 0 := by
    intro a b
    refine tendsto_nhds_unique ((hfe a).inner (hfe b)) ?_
    have : (fun M => inner ℝ (f M a) (f M b)) = fun _ => if a = b then (1 : ℝ) else 0 := by
      ext M
      rw [inner_fin (hysupp M b), ← horth M a b]; rfl
    rw [this]
    exact tendsto_const_nhds
  have he0 : ∀ a, e a ≠ 0 := fun a h => by
    have := hee a a
    rw [h] at this
    simp at this
  -- the limits belong to the closed graph
  have hmem : ∀ a, (e a, (-(Θ a)) • e a) ∈ closure (finiteGraph p q : Set (ℋ × ℋ)) := by
    intro a
    let β : ℕ → ℝ := fun M => p (N + i₀ + M) * q (N + i₀ + M) * y M a (N + i₀ + M - 1)
    have hβ : Tendsto β U (𝓝 0) := by
      refine Tendsto.mono_left ?_ hU
      refine squeeze_zero_norm (a := fun M => (1 / 2 : ℝ) ^ (N + M) * (p i₀ * q i₀))
        (fun M => ?_) ?_
      · have h1 := (hdec M a).2 (N + M)
        have e1 : i₀ + (N + M) = N + i₀ + M := by ring
        rw [e1] at h1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hp _).le (hq _))]
        exact h1
      · have h2 : Tendsto (fun M => (1 / 2 : ℝ) ^ (N + M)) atTop (𝓝 0) := by
          have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
            (by norm_num)).comp (tendsto_add_atTop_nat N)
          refine h3.congr fun M => ?_
          simp only [Function.comp_apply]; rw [add_comm]
        simpa using h2.mul_const (p i₀ * q i₀)
    let g : ℕ → ℋ := fun M => (-(θ M a)) • f M a + (β M) • lp.single 2 (N + i₀ + M) (1 : ℝ)
    have hg : Tendsto g U (𝓝 ((-(Θ a)) • e a)) := by
      have h1 : Tendsto (fun M => (-(θ M a)) • f M a) U (𝓝 ((-(Θ a)) • e a)) :=
        (hΘlim a).neg.smul (hfe a)
      have h2 : Tendsto (fun M => (β M) • (lp.single 2 (N + i₀ + M) (1 : ℝ) : ℋ)) U (𝓝 0) := by
        refine squeeze_zero_norm (a := fun M => |β M|) (fun M => ?_) (by simpa using hβ.abs)
        rw [norm_smul, lp.norm_single (by norm_num)]; simp
      have h3 := h1.add h2
      rwa [add_zero] at h3
    refine mem_closure_of_tendsto ((hfe a).prodMk_nhds hg) (Eventually.of_forall fun M => ?_)
    refine ⟨(Set.finite_Iio (N + i₀ + M)).subset fun i hi => ?_, ?_⟩
    · by_contra h
      exact hi (hysupp M a i (not_lt.mp h))
    · ext i
      have e0 : coords (g M) i = -(θ M a) * y M a i +
          β M * coords (lp.single 2 (N + i₀ + M) (1 : ℝ) : ℋ) i := rfl
      have e1 : coords (lp.single 2 (N + i₀ + M) (1 : ℝ) : ℋ) i =
          if i = N + i₀ + M then 1 else 0 := by
        rw [coords_apply, lp.single_apply]
        by_cases h : i = N + i₀ + M
        · subst h; simp
        · simp [h]
      change coords (g M) i = -act p q (y M a) i
      rw [e0, e1]
      rcases lt_trichotomy i (N + i₀ + M) with h | h | h
      · rw [hact M a i h, ite_eq_right h.ne]; ring
      · rw [ite_eq_left h, act_eq, h, ite_eq_right (by omega), hysupp M a _ le_rfl,
          hysupp M a _ (Nat.le_succ _)]
        simp only [β]; ring
      · rw [ite_eq_right h.ne', act_mem p q (hysupp M a) i h, hysupp M a i h.le]; ring
  refine ⟨e, Θ, fun a b hab => ?_, fun a => (hΘ a).2, he0, hmem⟩
  by_contra hne
  have hA : ∀ a i, act p q (Y a) i = Θ a * Y a i := by
    intro a i
    have h1 := cl_act (hmem a) i
    have h2 : coords ((-(Θ a)) • e a) i = -(Θ a) * Y a i := rfl
    have h3 : coords (e a) = Y a := rfl
    simp only [h2, h3] at h1
    linarith
  have h1 : (Y a 0) • Y b - (Y b 0) • Y a = 0 := by
    refine recur_zero (p := p) (q := q) (θ := Θ a) (fun i => (mul_pos (hq' i) (hp _)).ne') ?_ ?_
    · intro i
      have h2 := congrFun (act_add p q (Y a 0 • Y b) (-(Y b 0) • Y a)) i
      rw [act_smul, act_smul] at h2
      have h3 : (Y a 0) • Y b - (Y b 0) • Y a = Y a 0 • Y b + -(Y b 0) • Y a := by
        rw [neg_smul, sub_eq_add_neg]
      rw [h3, h2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA, ← hab]
      ring
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : Y a 0 • e b - Y b 0 • e a = 0 := by
    ext i
    exact congrFun h1 i
  have h3 := congrArg (fun v => inner ℝ (e a) v) h2
  have h4 := hee a a
  have h5 := hee a b
  rw [ite_eq_left rfl] at h4
  rw [ite_eq_right hne] at h5
  simp only [inner_sub_right, inner_smul_right, h4, h5, inner_zero_right] at h3
  have hb0 : Y b 0 = 0 := by linarith
  have h6 : Y b = 0 := recur_zero (fun i => (mul_pos (hq' i) (hp _)).ne') (hA b) hb0
  exact he0 b (by ext i; exact congrFun h6 i)

/-- Restriction to `[0, n)`. -/
private def res (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := mulL fun i => if i < n then 1 else 0

/-- Left shift. -/
private def shl (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun v i := v (n + i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right shift. -/
private def shr (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun v i := if i < n then 0 else v (i - n)
  map_add' u v := by ext i; by_cases h : i < n <;> simp [h]
  map_smul' c v := by ext i; by_cases h : i < n <;> simp [h]

private theorem res_apply (n : ℕ) (v : ℕ → ℝ) (i : ℕ) : res n v i = if i < n then v i else 0 := by
  by_cases h : i < n <;> simp [res, mulL, h]

private theorem res_mem (n : ℕ) (v : ℕ → ℝ) : res n v ∈ supp n := fun i hi => by
  rw [res_apply, ite_eq_right (not_lt.mpr hi)]

/-- The square sum splits over the two wells. -/
private theorem split_sqn {n₁ n₀ n₃ : ℕ} (h10 : n₁ ≤ n₀) {v : ℕ → ℝ}
    (hv : ∀ i, n₁ ≤ i → i ≤ n₀ → v i = 0) :
    sqn (n₀ + n₃) v = sqn n₁ (res n₁ v) + sqn n₃ (shl n₀ v) := by
  rw [sqn, sum_range_add, ← sqn_eq_of_mem h10 (res_mem n₁ v)]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [res_apply]
  by_cases h : i < n₁
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, hv i (not_lt.mp h) (mem_range.mp hi).le]

/-- The energy splits over the two wells. -/
private theorem split_up (lam mu : ℕ → ℝ) {n₁ n₀ n₃ : ℕ} (h10 : n₁ ≤ n₀) {v : ℕ → ℝ}
    (hv : ∀ i, n₁ ≤ i → i ≤ n₀ → v i = 0) :
    sqn (n₀ + n₃ + 1) (up (rt (fun i => mu (i + 1)) 0) (rt lam 0) v) =
      sqn (n₁ + 1) (up (rt (fun i => mu (i + 1)) 0) (rt lam 0) (res n₁ v)) +
      en (rt (fun i => lam (n₀ + i + 1)) 0) (rt (fun i => mu (n₀ + i + 1)) 0) n₃ (shl n₀ v) := by
  have e : n₀ + n₃ + 1 = n₀ + 1 + n₃ := by ring
  have hr : ∀ i ≤ n₀, res n₁ v i = v i := fun i hi => by
    rw [res_apply]
    by_cases h : i < n₁
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, hv i (not_lt.mp h) hi]
  rw [e, sqn, sum_range_add, ← sqn_eq_of_mem (by omega : n₁ + 1 ≤ n₀ + 1)
    (up_mem _ _ (res_mem n₁ v))]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n₀ := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp only [up, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hr i hi', hr (i - 1) (by omega)]
  · refine sum_congr rfl fun j _ => ?_
    have h1 : n₀ + 1 + j = n₀ + j + 1 := by omega
    rw [h1]
    simp only [up, LinearMap.coe_mk, AddHom.coe_mk, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel, shl, rt, add_zero, ← add_assoc]
    ring

/-- The conditions under which the two wells decouple, for birth rates `lam` and death rates `mu`
indexed by population. The angle `φ` is `0` at the centres of both wells and `π / 2` outside
them; the well at `0` occupies the sites below `n₁`, the well at the equilibrium the sites from
`n₀` to `n₀ + n₃`, with centre `n₀ + s₃`. At the first `m₀` levels the swap potentials are within
`ε` of `c` and `a` (`curv0`, `curv3`), the localisation errors are at most `ε` (`cut0`, `cut3`),
and where `sin φ` is not `0` the smaller rate is at most `r ^ 2` times the larger, whose multiple
by `(1 - r) ^ 2` is at least `g` (`coer0`, `coer3l`, `coer3t`, `coerl`, `coert`). -/
private structure Zones (lam mu : ℕ → ℝ) (m₀ : ℕ) (a c ε r g : ℝ) (φ : ℕ → ℝ)
    (n₁ n₀ n₃ s₃ : ℕ) : Prop where
  lam0 : lam 0 = 0
  lam_nonneg : ∀ i, 0 ≤ lam i
  mu_nonneg : ∀ i, 0 ≤ mu i
  eps_pos : 0 < ε
  r_pos : 0 < r
  r_lt : r < 1
  m₀_pos : 2 ≤ m₀
  n₁_pos : 1 ≤ n₁
  h10 : n₁ < n₀
  hs₃ : s₃ ≤ n₃
  phi_mid : ∀ i, n₁ ≤ i → i ≤ n₀ → φ i = Real.pi / 2
  phi_out : ∀ i, n₀ + n₃ ≤ i → φ i = Real.pi / 2
  phi_zero : φ 0 = 0
  phi_star : φ (n₀ + s₃) = 0
  curv0 : ∀ k < m₀, ∀ i ≤ n₁, |curv (fun i => mu (i + 1)) lam k i - c| ≤ ε
  curv3 : ∀ k < m₀, ∀ i ≤ n₃,
    |curv (fun i => lam (n₀ + i + 1)) (fun i => mu (n₀ + i + 1)) k i - a| ≤ ε
  cut0 : ∀ k < m₀, ∀ i ≤ n₁, rt lam 0 (i + 1) * rt (fun i => mu (i + 1)) k i *
    (φ (i + 1) - φ i) ^ 2 ≤ ε
  cut3 : ∀ k < m₀, ∀ i ≤ n₃, rt (fun i => mu (n₀ + i + 1)) 0 (i + 1) *
    rt (fun i => lam (n₀ + i + 1)) k i * (φ (n₀ + (i + 1)) - φ (n₀ + i)) ^ 2 ≤ ε
  coer0 : ∀ k < m₀, ∀ i, 0 < i → i ≤ n₁ + 1 → Real.sin (φ i) ≠ 0 →
    mu (i + k + 1) ≤ r ^ 2 * lam i ∧ g ≤ (1 - r) ^ 2 * lam i
  coer3l : ∀ k < m₀, ∀ i < s₃, Real.sin (φ (n₀ + i)) ≠ 0 →
    mu (n₀ + i + 1) ≤ r ^ 2 * lam (n₀ + (i + k) + 1) ∧ g ≤ (1 - r) ^ 2 * lam (n₀ + (i + k) + 1)
  coer3t : ∀ k < m₀, ∀ i, s₃ < i → i ≤ n₃ + 1 → Real.sin (φ (n₀ + i)) ≠ 0 →
    lam (n₀ + (i + k) + 1) ≤ r ^ 2 * mu (n₀ + i + 1) ∧ g ≤ (1 - r) ^ 2 * mu (n₀ + i + 1)
  coerl : ∀ i < n₀ + s₃, Real.sin (φ i) ≠ 0 →
    mu (i + 1) ≤ r ^ 2 * lam (i + 1) ∧ g ≤ (1 - r) ^ 2 * lam (i + 1)
  coert : ∀ i, n₀ + s₃ < i → Real.sin (φ i) ≠ 0 →
    lam (i + 1) ≤ r ^ 2 * mu (i + 1) ∧ g ≤ (1 - r) ^ 2 * mu (i + 1)

namespace Zones
variable {lam mu : ℕ → ℝ} {m₀ : ℕ} {a c ε r g : ℝ} {φ : ℕ → ℝ} {n₁ n₀ n₃ s₃ : ℕ}

private theorem cos_mid (Z : Zones lam mu m₀ a c ε r g φ n₁ n₀ n₃ s₃) {i : ℕ} (h : n₁ ≤ i)
    (h' : i ≤ n₀) : Real.cos (φ i) = 0 := by rw [Z.phi_mid i h h', Real.cos_pi_div_two]

private theorem cos_out (Z : Zones lam mu m₀ a c ε r g φ n₁ n₀ n₃ s₃) {i : ℕ} (h : n₀ + n₃ ≤ i) :
    Real.cos (φ i) = 0 := by rw [Z.phi_out i h, Real.cos_pi_div_two]

/-- The localisation error is at most `ε` on every edge. -/
private theorem cut (Z : Zones lam mu m₀ a c ε r g φ n₁ n₀ n₃ s₃) (i : ℕ) :
    rt (fun i => mu (i + 1)) 0 (i + 1) * rt lam 0 (i + 1) * (φ (i + 1) - φ i) ^ 2 ≤ ε := by
  by_cases h1 : i < n₁
  · have h := Z.cut0 1 (by have := Z.m₀_pos; omega) i h1.le
    refine le_of_eq_of_le ?_ h
    simp only [rt, add_zero]; ring
  · by_cases h2 : i < n₀
    · rw [Z.phi_mid i (by omega) h2.le, Z.phi_mid (i + 1) (by omega) h2]
      simpa using Z.eps_pos.le
    · by_cases h3 : i < n₀ + n₃
      · have h := Z.cut3 0 (by have := Z.m₀_pos; omega) (i - n₀) (by omega)
        refine le_of_eq_of_le ?_ h
        have e1 : n₀ + (i - n₀) = i := by omega
        have e2 : n₀ + (i - n₀ + 1) = i + 1 := by omega
        simp only [rt, add_zero, e1, e2]
      · rw [Z.phi_out i (by omega), Z.phi_out (i + 1) (by omega)]
        simpa using Z.eps_pos.le

/-- The global lower bound, from the lower bounds in the two wells. -/
private theorem low (Z : Zones lam mu m₀ a c ε r g φ n₁ n₀ n₃ s₃) {m₁ m₃ : ℕ} (h1 : m₁ + 1 < m₀)
    (h3 : m₃ < m₀) (hc : ε < c) (ha : ε < a) {t : ℝ} (ht1 : t ≤ (m₁ + 1) * (c - ε))
    (ht3 : t ≤ m₃ * (a - ε)) :
    ∃ W : Submodule ℝ (ℕ → ℝ), W ≤ supp (n₀ + n₃) ∧ n₀ + n₃ ≤ Module.finrank ℝ W + (m₁ + m₃) ∧
      ∀ v ∈ W, (∀ i, Real.cos (φ i) = 0 → v i = 0) → t * sqn (n₀ + n₃) v ≤
        sqn (n₀ + n₃ + 1) (up (rt (fun i => mu (i + 1)) 0) (rt lam 0) v) := by
  obtain ⟨n, hn⟩ : ∃ n, n₁ = n + 1 := ⟨n₁ - 1, by have := Z.n₁_pos; omega⟩
  have hL1 : ∀ i, 0 ≤ (fun i => mu (i + 1)) i := fun i => Z.mu_nonneg _
  have hL3 : ∀ i, 0 ≤ (fun i => lam (n₀ + i + 1)) i := fun i => Z.lam_nonneg _
  have hM3 : ∀ i, 0 ≤ (fun i => mu (n₀ + i + 1)) i := fun i => Z.mu_nonneg _
  obtain ⟨W₁, hW1, hd1, hf1⟩ := exists_codim_lower hL1 Z.lam_nonneg (sub_pos.mpr hc) m₁ 1 n
    fun k hk i hi => by
      have := (abs_le.mp (Z.curv0 k (by omega) i (by omega))).1
      linarith
  obtain ⟨W₃, hW3, hd3, hf3⟩ := exists_codim_lower hL3 hM3 (sub_pos.mpr ha) m₃ 0 n₃
    fun k hk i hi => by
      have := (abs_le.mp (Z.curv3 k (by omega) i hi)).1
      linarith
  rw [← hn] at hW1 hd1
  have hA1 := finrank_comap_supp (M := n₀ + n₃) (N := n₁) (res n₁) (fun u _ => res_mem _ _) W₁ hW1
  have hA3 := finrank_comap_supp (M := n₀ + n₃) (N := n₃ + 1) (shl n₀)
    (fun u hu i hi => hu (n₀ + i) (by omega)) W₃ hW3
  set A₁ := W₁.comap (res n₁) ⊓ supp (n₀ + n₃) with hA₁
  set A₃ := W₃.comap (shl n₀) ⊓ supp (n₀ + n₃) with hA₃
  have : FiniteDimensional ℝ A₁ := Submodule.finiteDimensional_of_le inf_le_right
  have : FiniteDimensional ℝ A₃ := Submodule.finiteDimensional_of_le inf_le_right
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₃
  have hsup : Module.finrank ℝ (A₁ ⊔ A₃ : Submodule ℝ (ℕ → ℝ)) ≤ n₀ + n₃ := by
    rw [← finrank_supp (n₀ + n₃)]
    exact Submodule.finrank_mono (sup_le inf_le_right inf_le_right)
  refine ⟨A₁ ⊓ A₃, inf_le_left.trans inf_le_right, by omega, fun v hv hv0 => ?_⟩
  have hvm : ∀ i, n₁ ≤ i → i ≤ n₀ → v i = 0 := fun i hi hi' => hv0 i (Z.cos_mid hi hi')
  have hw1 : res n₁ v ∈ W₁ := hv.1.1
  have hw3 : shl n₀ v ∈ W₃ := hv.2.1
  have hvN : v ∈ supp (n₀ + n₃) := hv.1.2
  rw [split_sqn Z.h10.le hvm, split_up lam mu Z.h10.le hvm]
  have e1 := hf1 _ hw1
  have e2 := lower_up hL1 Z.lam_nonneg (k := 0) (n := n) (s := c - ε) (t := m₁ * (c - ε))
    (fun i hi => by
      have := (abs_le.mp (Z.curv0 0 (by omega) i (by omega))).1
      linarith) (w := res n₁ v) (by rw [← hn]; exact res_mem _ _) e1
  have e3 := hf3 _ hw3
  rw [en_eq] at e3
  have e4 : sqn (n₃ + 1) (shl n₀ v) = sqn n₃ (shl n₀ v) :=
    sqn_eq_of_mem (Nat.le_succ _) fun i hi => hvN (n₀ + i) (by omega)
  rw [e4] at e3
  have e5 : n + 2 = n₁ + 1 := by omega
  rw [e5, ← hn] at e2
  have e6 := mul_le_mul_of_nonneg_right ht1 (sqn_nonneg n₁ (res n₁ v))
  have e7 := mul_le_mul_of_nonneg_right ht3 (sqn_nonneg n₃ (shl n₀ v))
  have e8 : (m₁ * (c - ε) + (c - ε)) = (m₁ + 1) * (c - ε) := by ring
  rw [e8] at e2
  linarith

/-- The global trial space, from the trial spaces in the two wells. -/
private theorem high (Z : Zones lam mu m₀ a c ε r g φ n₁ n₀ n₃ s₃) {m₁ m₃ : ℕ} (h1 : m₁ + 1 ≤ m₀)
    (h3 : m₃ ≤ m₀) (hc : 0 ≤ c) (ha : 0 ≤ a) (hgc : m₀ * (c + 2 * ε) < g)
    (hga : m₀ * (a + 2 * ε) < g) {t : ℝ} (ht1 : m₁ * (c + 2 * ε) ≤ t)
    (ht3 : m₃ * (a + 2 * ε) - (a + ε) ≤ t) :
    ∃ W : Submodule ℝ (ℕ → ℝ), W ≤ supp (n₀ + n₃) ∧ m₁ + m₃ ≤ Module.finrank ℝ W ∧
      ∀ v ∈ W, sqn (n₀ + n₃ + 1) (up (rt (fun i => mu (i + 1)) 0) (rt lam 0) v) ≤
        t * sqn (n₀ + n₃) v := by
  have hε := Z.eps_pos
  have hL1 : ∀ i, 0 ≤ (fun i => mu (i + 1)) i := fun i => Z.mu_nonneg _
  have hL3 : ∀ i, 0 ≤ (fun i => lam (n₀ + i + 1)) i := fun i => Z.lam_nonneg _
  have hM3 : ∀ i, 0 ≤ (fun i => mu (n₀ + i + 1)) i := fun i => Z.mu_nonneg _
  have hc1 : ∀ k < m₀, ∀ i ≤ n₁, curv (fun i => mu (i + 1)) lam k i ≤ c + ε := fun k hk i hi => by
    linarith [(abs_le.mp (Z.curv0 k hk i hi)).2]
  -- the well at `0`
  let φ₁ : ℕ → ℝ := fun i => if i ≤ n₁ then φ i else Real.pi / 2
  have hφ1 : ∀ i ≤ n₁, φ₁ i = φ i := fun i hi => by simp [φ₁, hi]
  have hφ1' : ∀ i, n₁ ≤ i → φ₁ i = Real.pi / 2 := fun i hi => by
    by_cases h : i ≤ n₁
    · rw [hφ1 i h, Z.phi_mid i hi (h.trans Z.h10.le)]
    · simp [φ₁, h]
  obtain ⟨W₁, hd1, hz1, hf1⟩ := exists_trial_upper hL1 Z.lam_nonneg (s := c + ε) (ε := ε)
    (r := r) (g := g)
    (by positivity) hε.le Z.r_pos Z.r_lt (n := n₁) (s₀ := 0) (m₀ := m₀) (by omega)
    (by have : c + ε + ε = c + 2 * ε := by ring
        rw [this]; exact hgc) φ₁ hc1 (by simp [Z.lam0])
    (fun i hi => by rw [hφ1' i hi, Real.cos_pi_div_two])
    (by rw [hφ1 0 (by omega), Z.phi_zero, Real.sin_zero])
    (fun k hk i hi => by
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h | h
      · rw [hφ1' (i + 1) (by omega), hφ1' i (by omega)]; simpa using hε.le
      · rw [hφ1 (i + 1) (by omega), hφ1 i (by omega)]; exact Z.cut0 k hk i h.le)
    (fun k _ i hi => absurd hi (Nat.not_lt_zero i))
    (fun k hk i hi hi' hsin => by
      refine Z.coer0 k hk i hi hi' ?_
      rcases hi'.eq_or_lt with h | h
      · rw [Z.phi_mid i (by omega) (by have := Z.h10; omega), Real.sin_pi_div_two]
        exact one_ne_zero
      · rwa [hφ1 i (by omega)] at hsin) m₁ 1 (by omega)
  -- the well at the equilibrium
  obtain ⟨W₃, hd3, hz3, hf3⟩ := exists_trial_upper hL3 hM3 (s := a + ε) (ε := ε) (r := r) (g := g)
    (by positivity) hε.le Z.r_pos Z.r_lt (n := n₃) (s₀ := s₃) (m₀ := m₀)
    (by have := Z.hs₃; omega)
    (by have : a + ε + ε = a + 2 * ε := by ring
        rw [this]; exact hga) (fun i => φ (n₀ + i))
    (fun k hk i hi => by linarith [(abs_le.mp (Z.curv3 k hk i hi)).2])
    (by rw [Z.cos_mid (i := n₀ + 0) (by have := Z.h10; omega) (by omega), mul_zero])
    (fun i hi => Z.cos_out (by omega))
    (by rw [Z.phi_star, Real.sin_zero])
    (fun k hk i hi => Z.cut3 k hk i (by omega))
    (fun k hk i hi hsin => Z.coer3l k hk i hi hsin)
    (fun k hk i hi hi' hsin => Z.coer3t k hk i hi hi' hsin) m₃ 0 (by omega)
  have hW1 : W₁ ≤ supp n₁ := fun w hw i hi => hz1 w hw i (by rw [hφ1' i hi, Real.cos_pi_div_two])
  have hW3 : W₃ ≤ supp n₃ := fun w hw i hi => hz3 w hw i (Z.cos_out (by omega))
  have hW30 : ∀ w ∈ W₃, w 0 = 0 := fun w hw => hz3 w hw 0
    (Z.cos_mid (i := n₀ + 0) (by have := Z.h10; omega) (by omega))
  have hshr : ∀ w i, i ≤ n₀ → w 0 = 0 → shr n₀ w i = 0 := by
    intro w i hi hw
    rcases hi.eq_or_lt with h | h
    · simp [shr, h, hw]
    · simp [shr, h]
  have hshr' : ∀ w i, shr n₀ w (n₀ + i) = w i := fun w i => by simp [shr]
  have hinj : Module.finrank ℝ (W₃.map (shr n₀)) = Module.finrank ℝ W₃ :=
    finrank_map_inj _ _ fun w _ h => by ext i; rw [← hshr' w i, h]; rfl
  have hdisj : W₁ ⊓ W₃.map (shr n₀) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hv, w, hw, rfl⟩
    rw [Submodule.mem_bot]
    ext i
    by_cases h : i ≤ n₀
    · exact hshr w i h (hW30 w hw)
    · exact hW1 hv i (by have := Z.h10; omega)
  have : FiniteDimensional ℝ W₁ := Submodule.finiteDimensional_of_le hW1
  have : FiniteDimensional ℝ W₃ := Submodule.finiteDimensional_of_le hW3
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W₁ (W₃.map (shr n₀))
  rw [hdisj, finrank_bot, hinj] at hsum
  refine ⟨W₁ ⊔ W₃.map (shr n₀), ?_, by omega, ?_⟩
  · refine sup_le (hW1.trans (supp_mono (by have := Z.h10; omega))) ?_
    rintro _ ⟨w, hw, rfl⟩ i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = n₀ + j := ⟨i - n₀, by omega⟩
    rw [hshr']
    exact hW3 hw j (by omega)
  · intro v hv
    obtain ⟨w₁, hw1, w', ⟨w₃, hw3, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
    have hvm : ∀ i, n₁ ≤ i → i ≤ n₀ → (w₁ + shr n₀ w₃) i = 0 := fun i hi hi' => by
      rw [Pi.add_apply, hW1 hw1 i hi, hshr w₃ i hi' (hW30 w₃ hw3), add_zero]
    have e1 : res n₁ (w₁ + shr n₀ w₃) = w₁ := by
      ext i
      rw [res_apply]
      by_cases h : i < n₁
      · rw [ite_eq_left h, Pi.add_apply, hshr w₃ i (by have := Z.h10; omega) (hW30 w₃ hw3),
          add_zero]
      · rw [ite_eq_right h, hW1 hw1 i (not_lt.mp h)]
    have e3 : shl n₀ (w₁ + shr n₀ w₃) = w₃ := by
      ext i
      change w₁ (n₀ + i) + shr n₀ w₃ (n₀ + i) = w₃ i
      rw [hshr', hW1 hw1 _ (by have := Z.h10; omega), zero_add]
    rw [split_sqn Z.h10.le hvm, split_up lam mu Z.h10.le hvm, e1, e3]
    have f1 := upper_up hL1 Z.lam_nonneg (k := 0) (n := n₁) (s := c + ε)
      (hc1 0 (by have := Z.m₀_pos; omega)) (hW1 hw1) (by simp [Z.lam0]) (hf1 w₁ hw1)
    have f3 := hf3 w₃ hw3
    have g1 : sqn (n₁ + 2) (up (rt (fun i => mu (i + 1)) 0) (rt lam 0) w₁) =
        sqn (n₁ + 1) (up (rt (fun i => mu (i + 1)) 0) (rt lam 0) w₁) :=
      sqn_eq_of_mem (by omega) (up_mem _ _ (hW1 hw1))
    have g2 : sqn (n₁ + 1) w₁ = sqn n₁ w₁ := sqn_eq_of_mem (by omega) (hW1 hw1)
    have g3 : sqn (n₃ + 2) w₃ = sqn n₃ w₃ := sqn_eq_of_mem (by omega) (hW3 hw3)
    have g4 : en (rt (fun i => lam (n₀ + i + 1)) 0) (rt (fun i => mu (n₀ + i + 1)) 0) n₃ w₃ ≤
        en (rt (fun i => lam (n₀ + i + 1)) 0) (rt (fun i => mu (n₀ + i + 1)) 0) (n₃ + 1) w₃ := by
      rw [en, en, sum_range_succ]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [g1, g2] at f1
    rw [g3] at f3
    have k1 := mul_le_mul_of_nonneg_right ht1 (sqn_nonneg n₁ w₁)
    have k3 := mul_le_mul_of_nonneg_right ht3 (sqn_nonneg n₃ w₃)
    have k4 : m₁ * (c + ε + ε) - (c + ε) + (c + ε) = m₁ * (c + 2 * ε) := by ring
    have k5 : m₃ * (a + ε + ε) - (a + ε) = m₃ * (a + 2 * ε) - (a + ε) := by ring
    rw [k4] at f1
    rw [k5] at f3
    linarith

end Zones

/-- The killed graph is the closure of the graph of the Jacobi operator. -/
private theorem killedGraph_eq {b d : ℝ → ℝ} {K : ℕ}
    (hlam : ∀ i, 0 < populationRate b K (i + 1)) (hmu : ∀ i, 0 < populationRate d K (i + 1)) :
    killedGraph b d K = closure (finiteGraph (rt (fun i => populationRate d K (i + 1)) 0)
      (rt (populationRate b K) 0) : Set (ℋ × ℋ)) := by
  set p := rt (fun i => populationRate d K (i + 1)) 0 with hp
  set q := rt (populationRate b K) 0 with hq
  have hp0 : ∀ i, 0 < p i := fun i => Real.sqrt_pos.mpr (hmu i)
  have hq0 : ∀ i, 0 < q (i + 1) := fun i => Real.sqrt_pos.mpr (hlam i)
  have hp2 : ∀ i, p i ^ 2 = populationRate d K (i + 1) := fun i => Real.sq_sqrt (hmu i).le
  have hq2 : ∀ i, q (i + 1) ^ 2 = populationRate b K (i + 1) := fun i => Real.sq_sqrt (hlam i).le
  set S : ℕ → ℝ := fun n => √(populationWeight b d K n) with hS
  have hW : ∀ n, 0 < populationWeight b d K n := fun n =>
    div_pos (prod_pos fun i _ => hlam i) (prod_pos fun i _ => hmu i)
  have hS0 : ∀ n, 0 < S n := fun n => Real.sqrt_pos.mpr (hW n)
  have hrec : ∀ n, S (n + 1) * p (n + 1) = S n * q (n + 1) := by
    intro n
    simp only [hS, hp, hq, rt, add_zero]
    rw [← Real.sqrt_mul (hW _).le, ← Real.sqrt_mul (hW _).le]
    congr 1
    simp only [populationWeight]
    rw [prod_range_succ (fun i => populationRate b K (i + 1)) n,
      prod_range_succ (fun i => populationRate d K (i + 1)) (n + 1)]
    have h1 : (∏ i ∈ range (n + 1), populationRate d K (i + 1)) ≠ 0 :=
      (prod_pos fun i _ => hmu i).ne'
    have h2 := (hmu (n + 1)).ne'
    field_simp
  have hact : ∀ (u : ℕ → ℝ) n, S n * killedAction b d K (fun i => u i / S i) n =
      - act p q u n := by
    intro u n
    rw [act_eq, hp2, hq2, killedAction, ← hp2 n, ← hq2 n]
    have h1 := (hS0 n).ne'
    have h2 := (hS0 (n + 1)).ne'
    have h3 : S n * (q (n + 1) ^ 2 * (u (n + 1) / S (n + 1))) =
        q (n + 1) * p (n + 1) * u (n + 1) := by
      field_simp
      linear_combination (-(q (n + 1) * u (n + 1))) * hrec n
    have h4 : S n * (p n ^ 2 * (if n = 0 then 0 else u (n - 1) / S (n - 1))) =
        p n * q n * (if n = 0 then 0 else u (n - 1)) := by
      cases n with
      | zero => simp
      | succ n =>
        have h5 := (hS0 n).ne'
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        field_simp
        linear_combination (p (n + 1) * u n) * hrec n
    have h5 : S n * (u n / S n) = u n := by field_simp
    linear_combination h3 + h4 - (q (n + 1) ^ 2 + p n ^ 2) * h5
  have hset : {z : ℋ × ℋ | (Function.support (fun n => z.1 n)).Finite ∧
      ∀ n, z.2 n = Real.sqrt (populationWeight b d K n) *
        killedAction b d K (fun i => z.1 i / Real.sqrt (populationWeight b d K i)) n} =
      (finiteGraph p q : Set (ℋ × ℋ)) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      ext n
      rw [Pi.neg_apply, ← hact]
      exact h2 n
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun n => ?_⟩
      have h3 := congrFun h2 n
      rw [Pi.neg_apply, ← hact] at h3
      exact h3
  rw [← hset]
  rfl

section
variable {b d : ℝ → ℝ} {K : ℕ} {m₀ : ℕ} {a c ε r g : ℝ} {φ : ℕ → ℝ} {n₁ n₀ n₃ s₃ : ℕ} {ρ : ℕ → ℝ}

/-- The finite-capacity lower bound on the eigenvalues. -/
private theorem rho_ge (hlam : ∀ i, 0 < populationRate b K (i + 1))
    (hmu : ∀ i, 0 < populationRate d K (i + 1))
    (Z : Zones (populationRate b K) (populationRate d K) m₀ a c ε r g φ n₁ n₀ n₃ s₃)
    (hρ : IsKilledEigenvalueEnumeration b d K ρ) {m₁ m₃ : ℕ} (h1 : m₁ + 1 < m₀) (h3 : m₃ < m₀)
    (hc : ε < c) (ha : ε < a) {t : ℝ} (ht1 : t ≤ (m₁ + 1) * (c - ε)) (ht3 : t ≤ m₃ * (a - ε))
    (hgt : t ≤ g) : t - ε ≤ ρ (m₁ + m₃) := by
  obtain ⟨W, hW, hdim, hform⟩ := Z.low h1 h3 hc ha ht1 ht3
  obtain ⟨hmono, -, hiff⟩ := hρ
  rw [killedGraph_eq hlam hmu] at hiff
  have hex : ∀ i : Fin (m₁ + m₃ + 1), ∃ u : ℋ, u ≠ 0 ∧ (u, (-(ρ i)) • u) ∈
      closure (finiteGraph (rt (fun i => populationRate d K (i + 1)) 0)
        (rt (populationRate b K) 0) : Set (ℋ × ℋ)) := fun i => (hiff (ρ i)).mpr ⟨i, rfl⟩
  choose e he hmem using hex
  refine lower_concl (χ := fun i => Real.cos (φ i)) (g := g) hgt (fun z hz => ?_)
    (fun i hi => Z.cos_out hi) (fun i => ?_) hW hdim hform e (fun i => ρ i)
    (fun i => hmono.monotone (by omega)) (fun i j hij => Fin.ext (hmono.injective hij)) he hmem
  · refine cl_energy (p := rt (fun i => populationRate d K (i + 1)) 0)
      (q := rt (populationRate b K) 0) (r := r) (s := n₀ + s₃) (fun _ => Real.sqrt_nonneg _)
      (fun _ => Real.sqrt_nonneg _) φ (fun i hi => Z.cos_out hi) Z.eps_pos.le Z.r_pos Z.r_lt
      (by rw [Z.phi_star, Real.sin_zero]) Z.cut (fun i hi hs => ?_) (fun i hi hs => ?_) hz
    · rw [rt_sq (fun i => Z.mu_nonneg (i + 1)), rt_sq Z.lam_nonneg]
      exact Z.coerl i hi hs
    · rw [rt_sq (fun i => Z.mu_nonneg (i + 1)), rt_sq Z.lam_nonneg]
      exact Z.coert i hi hs
  · rw [← Real.sin_sq_add_cos_sq (φ i)]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The finite-capacity upper bound on the eigenvalues. -/
private theorem rho_le (hlam : ∀ i, 0 < populationRate b K (i + 1))
    (hmu : ∀ i, 0 < populationRate d K (i + 1))
    (Z : Zones (populationRate b K) (populationRate d K) m₀ a c ε r g φ n₁ n₀ n₃ s₃)
    (hρ : IsKilledEigenvalueEnumeration b d K ρ) {m₁ m₃ j : ℕ} (hj : j < m₁ + m₃)
    (h1 : m₁ + 1 ≤ m₀) (h3 : m₃ ≤ m₀) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hgc : m₀ * (c + 2 * ε) < g) (hga : m₀ * (a + 2 * ε) < g) {t : ℝ}
    (ht1 : m₁ * (c + 2 * ε) ≤ t) (ht3 : m₃ * (a + 2 * ε) - (a + ε) ≤ t) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hbig : ∀ i, i₀ ≤ i → 4 * t ≤ populationRate d K (i + 1) ∧
      16 * populationRate b K (i + 1) ≤ populationRate d K (i + 1) ∧
      16 * populationRate b K i ≤ populationRate d K (i + 1) ∧
      16 * (populationRate d K (i + 2) * populationRate b K (i + 1)) ≤
        populationRate d K (i + 1) ^ 2) : ρ j ≤ t := by
  obtain ⟨W, hW, hdim, hform⟩ := Z.high h1 h3 hc ha hgc hga ht1 ht3
  obtain ⟨hmono, -, hiff⟩ := hρ
  rw [killedGraph_eq hlam hmu] at hiff
  have hsq : ∀ x y : ℝ, 0 ≤ x → 16 * x ≤ y → 4 * √x ≤ √y := fun x y hx hxy => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hx]; linarith
  obtain ⟨e, θ, hinj, hθ, he, hmem⟩ := exists_closed_eigenvectors
    (p := rt (fun i => populationRate d K (i + 1)) 0)
    (q := rt (populationRate b K) 0) (fun i => Real.sqrt_pos.mpr (hmu i))
    (fun _ => Real.sqrt_nonneg _) (fun i => Real.sqrt_pos.mpr (hlam i)) hi₀
    (fun i hi => by
      obtain ⟨k1, k2, k3, k4⟩ := hbig i hi
      refine ⟨?_, hsq _ _ (hlam i).le k2, hsq _ _ (Z.lam_nonneg i) k3, ?_⟩
      · rw [rt_sq (fun i => (hmu i).le)]; exact k1
      · rw [rt_sq (fun i => (hmu i).le)]
        simp only [rt, add_zero]
        rw [← Real.sqrt_mul (hmu (i + 1)).le]
        have := hsq _ _ (mul_nonneg (hmu (i + 1)).le (hlam i).le) k4
        rwa [Real.sqrt_sq (hmu i).le] at this) hW hdim hform
  have hex : ∀ a, ∃ k, ρ k = θ a := fun a => (hiff (θ a)).mp ⟨e a, he a, hmem a⟩
  choose κ hκ using hex
  have hκinj : Function.Injective κ := fun x y hxy => hinj (by rw [← hκ x, ← hκ y, hxy])
  -- some listed index is at least `j`
  obtain ⟨x, hx⟩ : ∃ x, j ≤ κ x := by
    by_contra hcon
    push Not at hcon
    have h5 := Fintype.card_le_of_injective (fun x : Fin (m₁ + m₃) => (⟨κ x, hcon x⟩ : Fin j))
      fun x y hxy => hκinj (by simpa using hxy)
    simp at h5
    omega
  calc ρ j ≤ ρ (κ x) := hmono.monotone hx
    _ = θ x := hκ x
    _ ≤ t := hθ x
end

end Chains

section Rates

section
variable {f : ℝ → ℝ} {z : ℝ}

private theorem rate_pos (hpos : ∀ x > 0, 0 < f x / x) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have := mul_pos (hpos x hx) hx
  rwa [div_mul_cancel₀ _ hx.ne'] at this

/-- The rates are strictly differentiable at positive points. -/
private theorem rate_strict (h0 : f 0 = 0) (hdiff : ∀ m : ℕ, m < 2 →
      DifferentiableOn ℝ (iteratedDerivWithin m (fun x => if x = 0 then z else f x / x)
        (Set.Ici 0)) (Set.Ici 0)) {x : ℝ} (hx : 0 < x) : HasStrictDerivAt f (deriv f x) x := by
  set F : ℝ → ℝ := fun x => if x = 0 then z else f x / x with hF
  have h1 := hdiff 0 (by norm_num)
  have h2 := hdiff 1 (by norm_num)
  rw [iteratedDerivWithin_zero] at h1
  rw [iteratedDerivWithin_one] at h2
  have hfF : f = fun x => x * F x := by
    ext y
    by_cases hy : y = 0
    · simp [hy, h0]
    · simp only [hF, hy, ite_false]; field_simp
  have h3 : HasStrictDerivAt F (derivWithin F (Set.Ici 0) x) x := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := derivWithin F (Set.Ici 0)) ?_ ?_
    · filter_upwards [lt_mem_nhds hx] with y hy
      exact ((h1 y hy.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds hy)
    · exact (h2 x hx.le).continuousWithinAt.continuousAt (Ici_mem_nhds hx)
  have h4 := (hasStrictDerivAt_id x).mul h3
  have h5 : HasStrictDerivAt f (1 * F x + id x * derivWithin F (Set.Ici 0) x) x := by
    rw [hfF]; exact h4
  rwa [h5.hasDerivAt.deriv]

/-- The rates are nondecreasing. -/
private theorem rate_mono (h0 : f 0 = 0) (hpos : ∀ x > 0, 0 < f x / x)
    (hmono : MonotoneOn (fun x => f x / x) (Set.Ioi 0)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    f x ≤ f y := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [h0]
    rcases hxy.eq_or_lt with rfl | hy
    · exact h0.ge
    · exact (rate_pos hpos hy).le
  · have hy := hx.trans_le hxy
    have h1 : f x / x ≤ f y / y := hmono hx hy hxy
    have h2 := mul_le_mul h1 hxy hx.le (hpos y hy).le
    rwa [div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hy.ne'] at h2

private theorem rate_slope (h0 : f 0 = 0) (hder : HasDerivWithinAt f z (Set.Ici 0) 0) :
    Tendsto (fun y => f y / y) (𝓝[>] 0) (𝓝 z) := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (hder.mono Set.Ioi_subset_Ici_self)
  refine h1.congr fun y => ?_
  simp [slope_def_field, h0]

/-- The rates dominate their linearisation at `0`. -/
private theorem rate_ge (h0 : f 0 = 0) (hmono : MonotoneOn (fun x => f x / x) (Set.Ioi 0))
    (hder : HasDerivWithinAt f z (Set.Ici 0) 0) {x : ℝ} (hx : 0 < x) : z * x ≤ f x := by
  have h1 : z ≤ f x / x := by
    refine le_of_tendsto (rate_slope h0 hder) ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    exact hmono hy.1 hx hy.2.le
  rwa [le_div_iff₀ hx] at h1

/-- At a fixed population the rates converge to those of the linear branching process. -/
private theorem rate_lim (h0 : f 0 = 0) (hder : HasDerivWithinAt f z (Set.Ici 0) 0) (n : ℕ) :
    Tendsto (fun K : ℕ => populationRate f K n) atTop (𝓝 (z * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [populationRate, h0]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : Tendsto (fun K : ℕ => (n : ℝ) / (K : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with K hK
      have : (0 : ℝ) < K := by exact_mod_cast hK
      exact div_pos hn' this
    refine (((rate_slope h0 hder).comp h1).mul_const (n : ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have : (0 : ℝ) < K := by exact_mod_cast hK
    simp only [Function.comp_apply, populationRate]
    field_simp

/-- The death rate grows at most exponentially. -/
private theorem rate_growth (h0 : f 0 = 0) (hpos : ∀ x > 0, 0 < f x / x) (hdiff : ∀ m : ℕ, m < 2 →
      DifferentiableOn ℝ (iteratedDerivWithin m (fun x => if x = 0 then z else f x / x)
        (Set.Ici 0)) (Set.Ici 0)) {C : ℝ} (hC : ∀ x > 0, deriv f x / f x - 1 / x ≤ C)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : f y ≤ y / x * Real.exp (C * (y - x)) * f x := by
  have hd : ∀ w > 0, HasDerivAt (fun w => Real.log (f w) - Real.log w - C * w)
      (deriv f w / f w - 1 / w - C) w := fun w hw => by
    have h1 := (rate_strict h0 hdiff hw).hasDerivAt.log (rate_pos hpos hw).ne'
    have h2 := Real.hasDerivAt_log hw.ne'
    have h3 := (hasDerivAt_id w).const_mul C
    have h4 := (h1.sub h2).sub h3
    exact (h4.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hanti : AntitoneOn (fun w => Real.log (f w) - Real.log w - C * w) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun w hw => (hd w hw).continuousAt.continuousWithinAt)
      (fun w hw => (hd w (by simpa using hw)).differentiableAt.differentiableWithinAt)
      fun w hw => ?_
    rw [interior_Ioi] at hw
    rw [(hd w hw).deriv]
    linarith [hC w hw]
  have hy := hx.trans_le hxy
  have h1 := hanti hx hy hxy
  simp only at h1
  have h2 : Real.log (f y) ≤ Real.log (y / x * Real.exp (C * (y - x)) * f x) := by
    rw [Real.log_mul (by positivity) (rate_pos hpos hx).ne', Real.log_mul (by positivity)
      (Real.exp_pos _).ne', Real.log_exp, Real.log_div hy.ne' hx.ne']
    linarith
  exact (Real.log_le_log_iff (rate_pos hpos hy) (by
    have := rate_pos hpos hx
    positivity)).mp h2

end

section
variable {b d : ℝ → ℝ} {xstar : ℝ}

private theorem ratio_mono (hb : ∀ x > 0, 0 < b x / x) (hd : ∀ x > 0, 0 < d x / x)
    (hlog : StrictMonoOn (fun x => Real.log (d x / b x)) (Set.Ioi 0)) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : d x / b x ≤ d y / b y :=
  (Real.log_le_log_iff (div_pos (rate_pos hd hx) (rate_pos hb hx))
    (div_pos (rate_pos hd (hx.trans_le hxy)) (rate_pos hb (hx.trans_le hxy)))).mp
    (hlog.monotoneOn hx (hx.trans_le hxy : (0 : ℝ) < y) hxy)

private theorem ratio_lt (hb : ∀ x > 0, 0 < b x / x) (hd : ∀ x > 0, 0 < d x / x)
    (hlog : StrictMonoOn (fun x => Real.log (d x / b x)) (Set.Ioi 0)) {x y : ℝ} (hx : 0 < x)
    (hxy : x < y) : d x / b x < d y / b y :=
  (Real.log_lt_log_iff (div_pos (rate_pos hd hx) (rate_pos hb hx))
    (div_pos (rate_pos hd (hx.trans hxy)) (rate_pos hb (hx.trans hxy)))).mp
    (hlog hx (hx.trans hxy : (0 : ℝ) < y) hxy)

/-- To the left of the equilibrium deaths are a proper fraction of births. -/
private theorem ratio_left (hb : ∀ x > 0, 0 < b x / x) (hd : ∀ x > 0, 0 < d x / x)
    (hlog : StrictMonoOn (fun x => Real.log (d x / b x)) (Set.Ioi 0)) (heq : b xstar = d xstar)
    {x₁ : ℝ} (h1 : 0 < x₁) (h1' : x₁ < xstar) :
    ∃ s < 1, 0 < s ∧ ∀ x, 0 < x → x ≤ x₁ → d x ≤ s * b x := by
  have h2 := ratio_lt hb hd hlog h1 h1'
  rw [← heq, div_self (rate_pos hb (h1.trans h1')).ne'] at h2
  refine ⟨d x₁ / b x₁, h2, div_pos (rate_pos hd h1) (rate_pos hb h1), fun x hx hx1 => ?_⟩
  exact (div_le_iff₀ (rate_pos hb hx)).mp (ratio_mono hb hd hlog hx hx1)

/-- To the right of the equilibrium births are a proper fraction of deaths. -/
private theorem ratio_right (hb : ∀ x > 0, 0 < b x / x) (hd : ∀ x > 0, 0 < d x / x)
    (hlog : StrictMonoOn (fun x => Real.log (d x / b x)) (Set.Ioi 0)) (heq : b xstar = d xstar)
    (hx : 0 < xstar) {x₂ : ℝ} (h2 : xstar < x₂) :
    ∃ s < 1, 0 < s ∧ ∀ x, x₂ ≤ x → b x ≤ s * d x := by
  have h20 := hx.trans h2
  have h3 := ratio_lt hb hd hlog hx h2
  rw [← heq, div_self (rate_pos hb hx).ne'] at h3
  refine ⟨b x₂ / d x₂, ?_, div_pos (rate_pos hb h20) (rate_pos hd h20), fun x hx2 => ?_⟩
  · rw [div_lt_one (rate_pos hd h20)]
    rwa [one_lt_div (rate_pos hb h20)] at h3
  · have h4 := ratio_mono hb hd hlog h20 hx2
    have hx0 := h20.trans_le hx2
    rw [div_le_div_iff₀ (rate_pos hb h20) (rate_pos hb hx0)] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ (rate_pos hd h20)]
    linarith

/-- The equilibrium is attracting. -/
private theorem slope_pos (hb : ∀ x > 0, 0 < b x / x) (hd : ∀ x > 0, 0 < d x / x)
    (hlog : StrictMonoOn (fun x => Real.log (d x / b x)) (Set.Ioi 0)) (heq : b xstar = d xstar)
    (hx : 0 < xstar) (hb' : HasDerivAt b (deriv b xstar) xstar)
    (hd' : HasDerivAt d (deriv d xstar) xstar) (hne : deriv b xstar ≠ deriv d xstar) :
    0 < deriv d xstar - deriv b xstar := by
  refine lt_of_le_of_ne ?_ (by intro h; exact hne (by linarith))
  have h1 := (hd'.sub hb').hasDerivWithinAt (s := Set.Ioi xstar)
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp h1
  refine ge_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : xstar < y := hy
  have h3 := ratio_lt hb hd hlog hx hy'
  rw [← heq, div_self (rate_pos hb hx).ne', one_lt_div (rate_pos hb (hx.trans hy'))] at h3
  rw [slope_def_field]
  refine div_nonneg ?_ (sub_nonneg.mpr hy'.le)
  simp only [Pi.sub_apply, heq]
  linarith
end

/-- Clamp to `[0, 1]`. -/
private noncomputable def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clamp_nonneg (t : ℝ) : 0 ≤ clamp t := le_max_left _ _
private theorem clamp_le (t : ℝ) : clamp t ≤ 1 := max_le zero_le_one (min_le_left _ _)
private theorem clamp_zero {t : ℝ} (h : t ≤ 0) : clamp t = 0 :=
  max_eq_left ((min_le_right _ _).trans h)
private theorem clamp_one {t : ℝ} (h : 1 ≤ t) : clamp t = 1 := by
  rw [clamp, min_eq_left h, max_eq_right zero_le_one]
private theorem clamp_lip (s t : ℝ) : |clamp s - clamp t| ≤ |s - t| := by
  rw [clamp, clamp, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- The localisation angle. -/
private noncomputable def ang (R : ℕ) (κ xstar : ℝ) (K i : ℕ) : ℝ :=
  min (Real.pi / 2 * clamp (((i : ℝ) - R) / R))
    (Real.pi / 2 * clamp ((|((i : ℝ) + 1) / K - xstar| - κ) / κ))

section
variable {R : ℕ} {κ xstar : ℝ} {K i : ℕ}

private theorem ang_zero_left (h : i ≤ R) : ang R κ xstar K i = 0 := by
  have h1 : ((i : ℝ) - R) / R ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) (Nat.cast_nonneg _)
  rw [ang, clamp_zero h1, mul_zero]
  exact min_eq_left (mul_nonneg (by positivity) (clamp_nonneg _))

private theorem ang_zero_star (hκ : 0 < κ) (h : |((i : ℝ) + 1) / K - xstar| ≤ κ) :
    ang R κ xstar K i = 0 := by
  have h1 : (|((i : ℝ) + 1) / K - xstar| - κ) / κ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hκ.le
  rw [ang, clamp_zero h1, mul_zero]
  exact min_eq_right (mul_nonneg (by positivity) (clamp_nonneg _))

private theorem ang_right (hR : 1 ≤ R) (h : 2 * R ≤ i) : ang R κ xstar K i =
    Real.pi / 2 * clamp ((|((i : ℝ) + 1) / K - xstar| - κ) / κ) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : 1 ≤ ((i : ℝ) - R) / R := by
    rw [le_div_iff₀ hR']
    have : (2 : ℝ) * R ≤ i := by exact_mod_cast h
    linarith
  rw [ang, clamp_one h1, mul_one]
  exact min_eq_right (mul_le_of_le_one_right (by positivity) (clamp_le _))

private theorem ang_left (hκ : 0 < κ) (h : 2 * κ ≤ |((i : ℝ) + 1) / K - xstar|) :
    ang R κ xstar K i =
    Real.pi / 2 * clamp (((i : ℝ) - R) / R) := by
  have h1 : 1 ≤ (|((i : ℝ) + 1) / K - xstar| - κ) / κ := by
    rw [le_div_iff₀ hκ]; linarith
  rw [ang, clamp_one h1, mul_one]
  exact min_eq_left (mul_le_of_le_one_right (by positivity) (clamp_le _))

private theorem ang_half (hκ : 0 < κ) (hR : 1 ≤ R) (h : 2 * R ≤ i)
    (h' : 2 * κ ≤ |((i : ℝ) + 1) / K - xstar|) : ang R κ xstar K i = Real.pi / 2 := by
  have h1 : 1 ≤ (|((i : ℝ) + 1) / K - xstar| - κ) / κ := by
    rw [le_div_iff₀ hκ]; linarith
  rw [ang_right hR h, clamp_one h1, mul_one]

/-- The angle vanishes near both wells. -/
private theorem ang_sin (hκ : 0 < κ) (h : Real.sin (ang R κ xstar K i) ≠ 0) :
    R < i ∧ κ < |((i : ℝ) + 1) / K - xstar| := by
  constructor
  · by_contra h1
    exact h (by rw [ang_zero_left (not_lt.mp h1), Real.sin_zero])
  · by_contra h1
    exact h (by rw [ang_zero_star hκ (not_lt.mp h1), Real.sin_zero])

private theorem ang_diff_left (hκ : 0 < κ) (hR : 1 ≤ R) (h : 2 * κ ≤ |((i : ℝ) + 1) / K - xstar|)
    (h' : 2 * κ ≤ |(((i + 1 : ℕ) : ℝ) + 1) / K - xstar|) :
    (ang R κ xstar K (i + 1) - ang R κ xstar K i) ^ 2 ≤ 10 / (4 * (R : ℝ) ^ 2) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  rw [ang_left hκ h, ang_left hκ h', ← mul_sub, mul_pow]
  have h1 := clamp_lip ((((i + 1 : ℕ) : ℝ) - R) / R) (((i : ℝ) - R) / R)
  have h2 : (((i + 1 : ℕ) : ℝ) - R) / R - ((i : ℝ) - R) / R = 1 / R := by
    push_cast; field_simp; ring
  rw [h2, abs_of_pos (show (0 : ℝ) < 1 / R by positivity)] at h1
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h3
  have h4 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc _ ≤ (Real.pi / 2) ^ 2 * (1 / (R : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Real.pi ^ 2 / (4 * (R : ℝ) ^ 2) := by field_simp; ring
    _ ≤ _ := by gcongr

private theorem ang_diff_star (hκ : 0 < κ) (hR : 1 ≤ R) (hK : 0 < (K : ℝ)) (h : 2 * R ≤ i) :
    (ang R κ xstar K (i + 1) - ang R κ xstar K i) ^ 2 ≤ 10 / (4 * κ ^ 2 * (K : ℝ) ^ 2) := by
  rw [ang_right hR h, ang_right hR (by omega : 2 * R ≤ i + 1), ← mul_sub, mul_pow]
  set x := ((i : ℝ) + 1) / K - xstar with hx
  set y := (((i + 1 : ℕ) : ℝ) + 1) / K - xstar with hy
  have hxy : y - x = 1 / K := by rw [hx, hy]; push_cast; field_simp; ring
  have h1 := clamp_lip ((|y| - κ) / κ) ((|x| - κ) / κ)
  have h2 : |(|y| - κ) / κ - (|x| - κ) / κ| ≤ 1 / (κ * K) := by
    have e : (|y| - κ) / κ - (|x| - κ) / κ = (|y| - |x|) / κ := by field_simp; ring
    rw [e, abs_div, abs_of_pos hκ, div_le_iff₀ hκ]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [hxy, abs_of_pos (by positivity)]
    apply le_of_eq; field_simp
  have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
  rw [sq_abs] at h3
  have h4 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc _ ≤ (Real.pi / 2) ^ 2 * (1 / (κ * (K : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Real.pi ^ 2 / (4 * κ ^ 2 * (K : ℝ) ^ 2) := by field_simp; ring
    _ ≤ _ := by gcongr
end

/-- Rate increments near the equilibrium. -/
private theorem incr {f : ℝ → ℝ} {f' xstar κ ε : ℝ} {K : ℕ} (hK : 0 < (K : ℝ))
    (h : ∀ x y, |x - xstar| ≤ 4 * κ → |y - xstar| ≤ 4 * κ →
      |f y - f x - f' * (y - x)| ≤ ε * |y - x|) {n k : ℕ}
    (h1 : |(n : ℝ) / K - xstar| ≤ 4 * κ) (h2 : |((n + k : ℕ) : ℝ) / K - xstar| ≤ 4 * κ) :
    |populationRate f K (n + k) - populationRate f K n - f' * k| ≤ ε * k := by
  have h3 := h _ _ h1 h2
  have e1 : ((n + k : ℕ) : ℝ) / K - (n : ℝ) / K = k / K := by push_cast; field_simp; ring
  rw [e1, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / K)] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hK.le
  have e2 : (K : ℝ) * (ε * (k / K)) = ε * k := by field_simp
  rw [e2, ← abs_of_pos hK, ← abs_mul, abs_of_pos hK] at h4
  refine le_of_eq_of_le ?_ h4
  congr 1
  simp only [populationRate]
  field_simp

/-- Placement of the three marker nodes. -/
private theorem nodes {K R m₀ : ℕ} {κ xstar : ℝ} (hK : 0 < (K : ℝ)) (hκ : 0 < κ)
    (hκx : 5 * κ ≤ xstar)
    (hKκ : m₀ + 4 ≤ K * κ) (hKR : 2 * R + 2 ≤ K * (xstar - 3 * κ)) :
    ∃ n₀ ns nt : ℕ, 2 * R < n₀ ∧ n₀ ≤ ns ∧ ns ≤ nt ∧
      (∀ n : ℕ, n₀ ≤ n → n ≤ nt + m₀ + 2 → |(n : ℝ) / K - xstar| ≤ 4 * κ) ∧
      (∀ i : ℕ, i ≤ n₀ → 2 * κ ≤ |((i : ℝ) + 1) / K - xstar|) ∧
      (∀ i : ℕ, nt ≤ i → 2 * κ ≤ |((i : ℝ) + 1) / K - xstar|) ∧
      |((ns : ℝ) + 1) / K - xstar| ≤ κ ∧ (∀ i : ℕ, i < ns → ((i : ℝ) + 1) / K ≤ xstar) ∧
      ∀ i : ℕ, ns < i → xstar ≤ ((i : ℝ) + 1) / K := by
  have hx0 : 0 < xstar := by linarith
  have hm0' : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hKx : K * (xstar - 3 * κ) = K * xstar - 3 * (K * κ) := by ring
  have hKx' : K * (xstar + 3 * κ) = K * xstar + 3 * (K * κ) := by ring
  obtain ⟨n₀, hn0, hn0'⟩ : ∃ n : ℕ, (n : ℝ) ≤ K * (xstar - 3 * κ) ∧ K * (xstar - 3 * κ) < n + 1 :=
    ⟨⌊K * (xstar - 3 * κ)⌋₊, Nat.floor_le (mul_nonneg hK.le (by linarith)), Nat.lt_floor_add_one _⟩
  obtain ⟨nt, hnt, hnt'⟩ : ∃ n : ℕ, K * (xstar + 3 * κ) ≤ n ∧ (n : ℝ) < K * (xstar + 3 * κ) + 1 :=
    ⟨⌈K * (xstar + 3 * κ)⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg hK.le (by linarith))⟩
  obtain ⟨ns, hns, hns'⟩ : ∃ n : ℕ, (n : ℝ) + 1 ≤ K * xstar ∧ K * xstar < n + 2 := by
    have h1 : 1 ≤ ⌊K * xstar⌋₊ := Nat.one_le_floor_iff _ |>.mpr (by linarith)
    refine ⟨⌊K * xstar⌋₊ - 1, ?_, ?_⟩
    · have := Nat.floor_le (mul_nonneg hK.le hx0.le)
      rw [Nat.cast_sub h1]; push_cast; linarith
    · have := Nat.lt_floor_add_one (K * xstar)
      rw [Nat.cast_sub h1]; push_cast; linarith
  rw [hKx] at hn0 hn0' hKR
  rw [hKx'] at hnt hnt'
  generalize hA : (K : ℝ) * κ = A at *
  generalize hX : (K : ℝ) * xstar = X at *
  have m1 : ∀ c : ℝ, (xstar + c * κ) * K = X + c * A := fun c => by rw [← hA, ← hX]; ring
  refine ⟨n₀, ns, nt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((2 * R : ℕ) : ℝ) < n₀ := by push_cast; linarith
    exact_mod_cast this
  · have : ((n₀ : ℕ) : ℝ) < (ns + 1 : ℕ) := by push_cast; linarith
    have : n₀ < ns + 1 := by exact_mod_cast this
    omega
  · have : (ns : ℝ) ≤ nt := by linarith
    exact_mod_cast this
  · intro n hn hn'
    have e1 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    have e2 : (n : ℝ) ≤ nt + m₀ + 2 := by exact_mod_cast hn'
    have e3 : xstar + (-4) * κ ≤ (n : ℝ) / K := by rw [le_div_iff₀ hK, m1]; linarith
    have e4 : (n : ℝ) / K ≤ xstar + 4 * κ := by rw [div_le_iff₀ hK, m1]; linarith
    rw [abs_le]; constructor <;> linarith
  · intro i hi
    have e1 : (i : ℝ) ≤ n₀ := by exact_mod_cast hi
    have e4 : ((i : ℝ) + 1) / K ≤ xstar + (-2) * κ := by rw [div_le_iff₀ hK, m1]; linarith
    exact le_trans (by linarith) (neg_le_abs _)
  · intro i hi
    have e1 : (nt : ℝ) ≤ i := by exact_mod_cast hi
    have e4 : xstar + 2 * κ ≤ ((i : ℝ) + 1) / K := by rw [le_div_iff₀ hK, m1]; linarith
    exact le_trans (by linarith) (le_abs_self _)
  · have e3 : xstar + (-1) * κ ≤ ((ns : ℝ) + 1) / K := by rw [le_div_iff₀ hK, m1]; linarith
    have e4 : ((ns : ℝ) + 1) / K ≤ xstar + 1 * κ := by rw [div_le_iff₀ hK, m1]; linarith
    rw [abs_le]; constructor <;> linarith
  · intro i hi
    have e3 : (i : ℝ) + 1 ≤ ns := by exact_mod_cast hi
    rw [div_le_iff₀ hK, mul_comm, hX]; linarith
  · intro i hi
    have e3 : (ns : ℝ) + 1 ≤ i := by exact_mod_cast hi
    rw [le_div_iff₀ hK, mul_comm, hX]; linarith

/-- The two wells decouple once `K` satisfies finitely many explicit inequalities. -/
private theorem zones_of_large {b d : ℝ → ℝ} {K R m₀ : ℕ} {κ xstar b' d' bzero dzero ε r s g Cm : ℝ}
    (hK : 0 < (K : ℝ)) (hR : 1 ≤ R) (hκ : 0 < κ) (hκx : 5 * κ ≤ xstar) (hε : 0 < ε)
    (hr : 0 < r) (hr1 : r < 1) (hm₀ : 2 ≤ m₀) (hb0 : b 0 = 0)
    (hbn : ∀ x, 0 ≤ x → 0 ≤ b x) (hdn : ∀ x, 0 ≤ x → 0 ≤ d x)
    (hbm : ∀ x y, 0 ≤ x → x ≤ y → b x ≤ b y)
    (hdm : ∀ x y, 0 ≤ x → x ≤ y → d x ≤ d y)
    (hbz : ∀ x, 0 ≤ x → dzero * x ≤ b x) (hdz : ∀ x, 0 ≤ x → dzero * x ≤ d x)
    (hz : 0 < dzero)
    (hKκ : m₀ + 4 ≤ K * κ) (hKR : 2 * R + 2 ≤ K * (xstar - 3 * κ))
    (hbd : ∀ x y, |x - xstar| ≤ 4 * κ → |y - xstar| ≤ 4 * κ →
      |b y - b x - b' * (y - x)| ≤ ε / 2 * |y - x|)
    (hdd : ∀ x y, |x - xstar| ≤ 4 * κ → |y - xstar| ≤ 4 * κ →
      |d y - d x - d' * (y - x)| ≤ ε / 2 * |y - x|)
    (hbC : b (xstar + 4 * κ) ≤ Cm) (hdC : d (xstar + 4 * κ) ≤ Cm)
    (hcut3 : Cm * 10 ≤ ε * (4 * κ ^ 2) * K)
    (hleft : ∀ x, 0 < x → x ≤ xstar - κ → d x ≤ r ^ 2 * b x)
    (hright : ∀ x, xstar + κ ≤ x → b x ≤ s * d x) (hsr : s ≤ r ^ 2)
    (hrk : (|b'| + ε) * m₀ ≤ K * ((r ^ 2 - s) * d xstar))
    (hg : g ≤ (1 - r) ^ 2 * (dzero * R))
    (hcurv0 : ∀ k < m₀, ∀ i ≤ 2 * R, |curv (fun i => populationRate d K (i + 1))
      (populationRate b K) k i - (bzero - dzero)| ≤ ε)
    (hcut0 : ∀ k < m₀, ∀ i ≤ 2 * R, rt (populationRate b K) 0 (i + 1) *
      rt (fun i => populationRate d K (i + 1)) k i * (10 / (4 * (R : ℝ) ^ 2)) ≤ ε)
    (hcoer0 : ∀ k < m₀, ∀ i, R < i → i ≤ 2 * R + 1 →
      populationRate d K (i + k + 1) ≤ r ^ 2 * populationRate b K i) :
    ∃ φ n₁ n₀ n₃ s₃, Zones (populationRate b K) (populationRate d K) m₀ (d' - b')
      (bzero - dzero) ε r g φ n₁ n₀ n₃ s₃ := by
  have hx0 : 0 < xstar := by linarith
  obtain ⟨n₀, ns, nt, h1, h2, h3, hreg, hmid, hout, hstar, hleft', hright'⟩ :=
    nodes hK hκ hκx hKκ hKR
  -- positions
  have hpos : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) / K := fun n => by positivity
  have hlamn : ∀ i, 0 ≤ populationRate b K i := fun i => mul_nonneg hK.le (hbn _ (hpos i))
  have hmun : ∀ i, 0 ≤ populationRate d K i := fun i => mul_nonneg hK.le (hdn _ (hpos i))
  have hlamz : ∀ i : ℕ, dzero * i ≤ populationRate b K i := fun i => by
    have := mul_le_mul_of_nonneg_left (hbz _ (hpos i)) hK.le
    refine le_of_eq_of_le ?_ this
    field_simp
  have hmuz : ∀ i : ℕ, dzero * i ≤ populationRate d K i := fun i => by
    have := mul_le_mul_of_nonneg_left (hdz _ (hpos i)) hK.le
    refine le_of_eq_of_le ?_ this
    field_simp
  have hlamm : ∀ i j : ℕ, i ≤ j → populationRate b K i ≤ populationRate b K j := fun i j hij =>
    mul_le_mul_of_nonneg_left (hbm _ _ (hpos i) (by gcongr)) hK.le
  have hmum : ∀ i j : ℕ, i ≤ j → populationRate d K i ≤ populationRate d K j := fun i j hij =>
    mul_le_mul_of_nonneg_left (hdm _ _ (hpos i) (by gcongr)) hK.le
  have hgl : ∀ i : ℕ, R ≤ i → g ≤ (1 - r) ^ 2 * (dzero * i) := fun i hi =>
    hg.trans (by gcongr)
  have hsub : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) / K = ((n : ℝ) + 1) / K := fun n => by push_cast; rfl
  have hsl : ∀ i, i < ns → Real.sin (ang R κ xstar K i) ≠ 0 →
      R < i ∧ ((i + 1 : ℕ) : ℝ) / K ≤ xstar - κ := by
    intro i hi hsin
    obtain ⟨e1, e2⟩ := ang_sin hκ hsin
    refine ⟨e1, ?_⟩
    have e4 : ((i : ℝ) + 1) / K - xstar ≤ 0 := sub_nonpos.mpr (hleft' i hi)
    rw [abs_of_nonpos e4] at e2
    rw [hsub]; linarith
  have hst : ∀ i, ns < i → Real.sin (ang R κ xstar K i) ≠ 0 →
      R < i ∧ xstar + κ ≤ ((i + 1 : ℕ) : ℝ) / K := by
    intro i hi hsin
    obtain ⟨e1, e2⟩ := ang_sin hκ hsin
    refine ⟨e1, ?_⟩
    have e4 : 0 ≤ ((i : ℝ) + 1) / K - xstar := sub_nonneg.mpr (hright' i hi)
    rw [abs_of_nonneg e4] at e2
    rw [hsub]; linarith
  have hd0 : 0 ≤ d xstar := hdn _ hx0.le
  refine ⟨ang R κ xstar K, 2 * R, n₀, nt - n₀, ns - n₀, ?_⟩
  have e0 : n₀ + (nt - n₀) = nt := by omega
  have es : n₀ + (ns - n₀) = ns := by omega
  refine
    { lam0 := by simp [populationRate, hb0]
      lam_nonneg := hlamn
      mu_nonneg := hmun
      eps_pos := hε
      r_pos := hr
      r_lt := hr1
      m₀_pos := hm₀
      n₁_pos := by omega
      h10 := h1
      hs₃ := by omega
      phi_mid := fun i hi hi' => ang_half hκ hR hi (hmid i hi')
      phi_out := fun i hi => ang_half hκ hR (by omega) (hout i (by omega))
      phi_zero := ang_zero_left (Nat.zero_le _)
      phi_star := ?_
      curv0 := hcurv0
      curv3 := ?_
      cut0 := ?_
      cut3 := ?_
      coer0 := ?_
      coer3l := ?_
      coer3t := ?_
      coerl := ?_
      coert := ?_ }
  · rw [es]
    exact ang_zero_star hκ hstar
  · intro k hk i hi
    have f1 := incr hK hdd (n := n₀ + i + 1) (k := 1) (hreg _ (by omega) (by omega))
      (hreg _ (by omega) (by omega))
    have f2 := incr hK hbd (n := n₀ + (i + k) + 1) (k := 1) (hreg _ (by omega) (by omega))
      (hreg _ (by omega) (by omega))
    simp only [curv, Nat.cast_one, mul_one] at f1 f2 ⊢
    have g1 : n₀ + (i + 1) + 1 = n₀ + i + 1 + 1 := by ring
    have g2 : n₀ + (i + k + 1) + 1 = n₀ + (i + k) + 1 + 1 := by ring
    rw [g1, g2]
    rw [abs_le] at f1 f2 ⊢
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2]
  · intro k hk i hi
    refine le_trans ?_ (hcut0 k hk i hi)
    exact mul_le_mul_of_nonneg_left (ang_diff_left hκ hR (hmid i (by omega))
      (hmid (i + 1) (by omega))) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · intro k hk i hi
    have hCm : 0 ≤ Cm := (hbn _ (by linarith)).trans hbC
    have f0 : ∀ n : ℕ, n₀ ≤ n → n ≤ nt + m₀ + 2 → populationRate b K n ≤ K * Cm ∧
        populationRate d K n ≤ K * Cm := by
      intro n hn hn'
      have := (abs_le.mp (hreg n hn hn')).2
      exact ⟨mul_le_mul_of_nonneg_left ((hbm _ _ (hpos n) (by linarith)).trans hbC) hK.le,
        mul_le_mul_of_nonneg_left ((hdm _ _ (hpos n) (by linarith)).trans hdC) hK.le⟩
    have f1 : rt (fun i => populationRate d K (n₀ + i + 1)) 0 (i + 1) ≤ √(K * Cm) :=
      Real.sqrt_le_sqrt (f0 _ (by omega) (by omega)).2
    have f2 : rt (fun i => populationRate b K (n₀ + i + 1)) k i ≤ √(K * Cm) :=
      Real.sqrt_le_sqrt (f0 _ (by omega) (by omega)).1
    have f3 := mul_le_mul f1 f2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (mul_nonneg hK.le hCm)] at f3
    have f4 := ang_diff_star (xstar := xstar) hκ hR hK (i := n₀ + i) (by omega)
    refine (mul_le_mul f3 f4 (sq_nonneg _) (mul_nonneg hK.le hCm)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hcut3 hK.le]
  · intro k hk i hi hi' hsin
    have f1 := (ang_sin hκ hsin).1
    exact ⟨hcoer0 k hk i f1 hi', (hgl i f1.le).trans
      (mul_le_mul_of_nonneg_left (hlamz i) (sq_nonneg _))⟩
  · intro k hk i hi hsin
    obtain ⟨f1, f2⟩ := hsl (n₀ + i) (by omega) hsin
    have f3 := mul_le_mul_of_nonneg_left (hleft _ (by positivity) f2) hK.le
    have f4 := hlamm (n₀ + i + 1) (n₀ + (i + k) + 1) (by omega)
    refine ⟨?_, (hgl (n₀ + (i + k) + 1) (by omega)).trans
      (mul_le_mul_of_nonneg_left (hlamz _) (sq_nonneg _))⟩
    calc _ ≤ K * (r ^ 2 * b (((n₀ + i + 1 : ℕ) : ℝ) / K)) := f3
      _ = r ^ 2 * populationRate b K (n₀ + i + 1) := by rw [populationRate]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left f4 (sq_nonneg _)
  · intro k hk i hi hi' hsin
    obtain ⟨f1, f2⟩ := hst (n₀ + i) (by omega) hsin
    refine ⟨?_, (hgl (n₀ + i + 1) (by omega)).trans
      (mul_le_mul_of_nonneg_left (hmuz _) (sq_nonneg _))⟩
    have f3 := mul_le_mul_of_nonneg_left (hright _ f2) hK.le
    have f4 := incr hK hbd (n := n₀ + i + 1) (k := k) (hreg _ (by omega) (by omega))
      (hreg _ (by omega) (by omega))
    have g1 : n₀ + (i + k) + 1 = n₀ + i + 1 + k := by ring
    rw [g1]
    have f5 := (abs_le.mp f4).2
    have f6 : b' * k ≤ |b'| * m₀ := by
      have hkm : (k : ℝ) ≤ m₀ := by exact_mod_cast hk.le
      exact (mul_le_mul_of_nonneg_right (le_abs_self b') (Nat.cast_nonneg _)).trans (by gcongr)
    have f7 : ε / 2 * k ≤ ε * m₀ := by
      have hkm : (k : ℝ) ≤ m₀ := by exact_mod_cast hk.le
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    have f8 : d xstar ≤ d (((n₀ + i + 1 : ℕ) : ℝ) / K) := hdm _ _ hx0.le (by linarith)
    have f9 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left f8 (sub_nonneg.mpr hsr)) hK.le
    have f10 : populationRate d K (n₀ + i + 1) = K * d (((n₀ + i + 1 : ℕ) : ℝ) / K) := rfl
    have f11 : populationRate b K (n₀ + i + 1) = K * b (((n₀ + i + 1 : ℕ) : ℝ) / K) := rfl
    rw [f10]
    rw [f11] at f5
    nlinarith
  · intro i hi hsin
    rw [es] at hi
    obtain ⟨f1, f2⟩ := hsl i hi hsin
    have f3 := mul_le_mul_of_nonneg_left (hleft _ (by positivity) f2) hK.le
    refine ⟨?_, (hgl (i + 1) (by omega)).trans
      (mul_le_mul_of_nonneg_left (hlamz _) (sq_nonneg _))⟩
    refine f3.trans (le_of_eq ?_)
    rw [populationRate]; ring
  · intro i hi hsin
    rw [es] at hi
    obtain ⟨f1, f2⟩ := hst i hi hsin
    have f3 := mul_le_mul_of_nonneg_left (hright _ f2) hK.le
    refine ⟨?_, (hgl (i + 1) (by omega)).trans
      (mul_le_mul_of_nonneg_left (hmuz _) (sq_nonneg _))⟩
    have f4 := mul_le_mul_of_nonneg_right hsr (hmun (i + 1))
    have f5 : (K : ℝ) * (s * d (((i + 1 : ℕ) : ℝ) / K)) = s * populationRate d K (i + 1) := by
      rw [populationRate]; ring
    exact (f3.trans f5.le).trans f4

private theorem ev_ge (A : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ K : ℕ in atTop, A ≤ K * c :=
  ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hc).eventually_ge_atTop A

private theorem ev_lt {p : ℕ → ℕ → Prop} {m : ℕ} (h : ∀ k < m, ∀ᶠ K in atTop, p k K) :
    ∀ᶠ K in atTop, ∀ k < m, p k K :=
  (eventually_all_finite (Set.finite_lt_nat m)).mpr h

/-- Strict differentiability as a uniform estimate on a ball. -/
private theorem strict_region {f : ℝ → ℝ} {f' x : ℝ} (h : HasStrictDerivAt f f' x) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v, |u - x| < δ → |v - x| < δ → |f v - f u - f' * (v - u)| ≤ ε * |v - u| := by
  have h1 := h.hasStrictFDerivAt.isLittleO.def hε
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨δ, hδ, fun u v hu hv => ?_⟩
  have h3 := @h2 (v, u) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨hv, hu⟩)
  simpa [mul_comm] using h3

/-- The two wells decouple for all large `K`. -/
private theorem eventually_zones {b d : ℝ → ℝ} {xstar bzero dzero : ℝ}
    (hb0 : b 0 = 0) (hd0 : d 0 = 0)
    (hb : ∀ x > 0, 0 < b x / x) (hd : ∀ x > 0, 0 < d x / x)
    (hbm : MonotoneOn (fun x => b x / x) (Set.Ioi 0))
    (hdm : MonotoneOn (fun x => d x / x) (Set.Ioi 0))
    (hbz : HasDerivWithinAt b bzero (Set.Ici 0) 0) (hdz : HasDerivWithinAt d dzero (Set.Ici 0) 0)
    (hz : 0 < dzero) (hzz : dzero < bzero) (hx : 0 < xstar) (heq : b xstar = d xstar)
    (hlog : StrictMonoOn (fun x => Real.log (d x / b x)) (Set.Ioi 0))
    (hbs : HasStrictDerivAt b (deriv b xstar) xstar)
    (hds : HasStrictDerivAt d (deriv d xstar) xstar)
    {m₀ : ℕ} (hm₀ : 2 ≤ m₀) {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    ∃ r, ∀ᶠ K : ℕ in atTop, ∃ φ n₁ n₀ n₃ s₃, Zones (populationRate b K) (populationRate d K) m₀
      (deriv d xstar - deriv b xstar) (bzero - dzero) ε r g φ n₁ n₀ n₃ s₃ := by
  obtain ⟨δ₁, hδ₁, hr₁⟩ := strict_region hbs (half_pos hε)
  obtain ⟨δ₂, hδ₂, hr₂⟩ := strict_region hds (half_pos hε)
  obtain ⟨κ, hκ, hκ1, hκ2, hκx⟩ : ∃ κ > 0, 4 * κ < δ₁ ∧ 4 * κ < δ₂ ∧ 5 * κ ≤ xstar := by
    refine ⟨min (min δ₁ δ₂) xstar / 5, by positivity, ?_, ?_, ?_⟩
    · have := (min_le_left (min δ₁ δ₂) xstar).trans (min_le_left _ _); linarith
    · have := (min_le_left (min δ₁ δ₂) xstar).trans (min_le_right _ _); linarith
    · have := min_le_right (min δ₁ δ₂) xstar; linarith
  obtain ⟨s₁, hs₁, hs₁0, hleft⟩ := ratio_left hb hd hlog heq (x₁ := xstar - κ) (by linarith)
    (by linarith)
  obtain ⟨s₂, hs₂, hs₂0, hright⟩ := ratio_right hb hd hlog heq hx (x₂ := xstar + κ) (by linarith)
  have hbz0 : 0 < bzero := hz.trans hzz
  have hs₃ : dzero / bzero < 1 := (div_lt_one hbz0).mpr hzz
  obtain ⟨r, hr, hr1, hrs₁, hrs₂, hrs₃⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ s₁ ≤ r ^ 2 ∧ s₂ < r ^ 2 ∧
      dzero / bzero < r ^ 2 := by
    set s := max (max s₁ s₂) (dzero / bzero) with hs
    have h1 : s < 1 := max_lt (max_lt hs₁ hs₂) hs₃
    have h2 : 0 < s := lt_of_lt_of_le hs₁0 ((le_max_left _ _).trans (le_max_left _ _))
    have h3 : √((1 + s) / 2) ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
    have h4 : s₁ ≤ s := (le_max_left _ _).trans (le_max_left _ _)
    have h5 : s₂ ≤ s := (le_max_right _ _).trans (le_max_left _ _)
    have h6 : dzero / bzero ≤ s := le_max_right _ _
    refine ⟨√((1 + s) / 2), Real.sqrt_pos.mpr (by linarith), ?_, ?_, ?_, ?_⟩
    · rw [Real.sqrt_lt' one_pos]; linarith
    all_goals rw [h3]; linarith
  rw [div_lt_iff₀ hbz0] at hrs₃
  have hw : 0 < r ^ 2 * bzero - dzero := sub_pos.mpr hrs₃
  have hr' : 0 < (1 - r) ^ 2 * dzero := mul_pos (pow_pos (sub_pos.mpr hr1) 2) hz
  obtain ⟨R, hR⟩ := exists_nat_ge ((m₀ + 1 : ℝ) + |g| / ((1 - r) ^ 2 * dzero) +
    8 * (bzero + 1) / ε + dzero * m₀ / (r ^ 2 * bzero - dzero))
  have t1 : 0 ≤ |g| / ((1 - r) ^ 2 * dzero) := by positivity
  have t2 : 0 ≤ 8 * (bzero + 1) / ε := by positivity
  have t3 : 0 ≤ dzero * m₀ / (r ^ 2 * bzero - dzero) := by positivity
  have t4 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  have hRm : m₀ + 1 ≤ R := by
    have : ((m₀ + 1 : ℕ) : ℝ) ≤ R := by push_cast; linarith
    exact_mod_cast this
  have hR0 : (0 : ℝ) < R := by linarith
  have hRg : g ≤ (1 - r) ^ 2 * (dzero * R) := by
    have h1 : |g| / ((1 - r) ^ 2 * dzero) ≤ R := by linarith
    rw [div_le_iff₀ hr'] at h1
    linarith [le_abs_self g]
  have hRε : 8 * (bzero + 1) ≤ ε * R := by
    have h1 : 8 * (bzero + 1) / ε ≤ R := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  have hRw : dzero * m₀ ≤ (r ^ 2 * bzero - dzero) * R := by
    have h1 : dzero * m₀ / (r ^ 2 * bzero - dzero) ≤ R := by linarith
    rw [div_le_iff₀ hw] at h1
    linarith
  have hlb := rate_lim hb0 hbz
  have hld := rate_lim hd0 hdz
  have hdpos : 0 < d xstar := rate_pos hd hx
  have hnn : ∀ {f : ℝ → ℝ}, f 0 = 0 → (∀ x > 0, 0 < f x / x) → ∀ x, 0 ≤ x → 0 ≤ f x := by
    intro f h0 hf x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h0.ge
    · exact (rate_pos hf hx).le
  have hge : ∀ {f : ℝ → ℝ} {z : ℝ}, f 0 = 0 → MonotoneOn (fun x => f x / x) (Set.Ioi 0) →
      HasDerivWithinAt f z (Set.Ici 0) 0 → ∀ x, 0 ≤ x → z * x ≤ f x := by
    intro f z h0 hm hder x hx
    rcases hx.eq_or_lt with rfl | hx
    · rw [h0, mul_zero]
    · exact rate_ge h0 hm hder hx
  -- the finitely many conditions near extinction
  have hcurv : ∀ᶠ K : ℕ in atTop, ∀ k < m₀, ∀ i < 2 * R + 1,
      |curv (fun i => populationRate d K (i + 1)) (populationRate b K) k i - (bzero - dzero)| ≤
        ε := by
    refine ev_lt fun k _ => ev_lt fun i _ => ?_
    have h1 : Tendsto (fun K : ℕ => curv (fun i => populationRate d K (i + 1))
        (populationRate b K) k i) atTop (𝓝 (bzero - dzero)) := by
      have h2 := ((hlb (i + 1)).sub (hlb i)).sub ((hld (i + k + 1 + 1)).sub (hld (i + k + 1)))
      have e : bzero * ((i + 1 : ℕ) : ℝ) - bzero * i - (dzero * ((i + k + 1 + 1 : ℕ) : ℝ) -
          dzero * ((i + k + 1 : ℕ) : ℝ)) = bzero - dzero := by push_cast; ring
      rwa [e] at h2
    have h3 := (h1.sub_const (bzero - dzero)).abs
    rw [sub_self, abs_zero] at h3
    exact (h3.eventually_lt_const hε).mono fun K hK => hK.le
  have hcut : ∀ᶠ K : ℕ in atTop, ∀ k < m₀, ∀ i < 2 * R + 1,
      rt (populationRate b K) 0 (i + 1) * rt (fun i => populationRate d K (i + 1)) k i *
        (10 / (4 * (R : ℝ) ^ 2)) ≤ ε := by
    refine ev_lt fun k hk => ev_lt fun i hi => ?_
    have hi' : (i : ℝ) + 1 ≤ 3 * R := by exact_mod_cast (by omega : i + 1 ≤ 3 * R)
    have hk' : (i : ℝ) + k + 1 ≤ 3 * R := by exact_mod_cast (by omega : i + k + 1 ≤ 3 * R)
    have h1 : bzero * ((i + 1 : ℕ) : ℝ) < (bzero + 1) * (3 * R) := by
      push_cast; nlinarith
    have h2 : dzero * ((i + k + 1 : ℕ) : ℝ) < (bzero + 1) * (3 * R) := by
      push_cast
      have : dzero * ((i : ℝ) + k + 1) ≤ dzero * (3 * R) := mul_le_mul_of_nonneg_left hk' hz.le
      nlinarith
    filter_upwards [(hlb (i + 1)).eventually_lt_const h1,
      (hld (i + k + 1)).eventually_lt_const h2] with K hK1 hK2
    have h3 : rt (populationRate b K) 0 (i + 1) ≤ √((bzero + 1) * (3 * R)) :=
      Real.sqrt_le_sqrt hK1.le
    have h4 : rt (fun i => populationRate d K (i + 1)) k i ≤ √((bzero + 1) * (3 * R)) :=
      Real.sqrt_le_sqrt hK2.le
    have h5 := mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by positivity)] at h5
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h6 := mul_le_mul_of_nonneg_right hRε hR0.le
    have h7 : 0 ≤ (bzero + 1) * R := by positivity
    linarith
  have hcoer : ∀ᶠ K : ℕ in atTop, ∀ k < m₀, ∀ i < 2 * R + 2, R < i →
      populationRate d K (i + k + 1) ≤ r ^ 2 * populationRate b K i := by
    refine ev_lt fun k hk => ev_lt fun i _ => ?_
    by_cases hi : R < i
    · have hi' : (R : ℝ) < i := by exact_mod_cast hi
      have hk' : (k : ℝ) + 1 ≤ m₀ := by exact_mod_cast hk
      have h1 : dzero * ((i + k + 1 : ℕ) : ℝ) < r ^ 2 * (bzero * i) := by
        push_cast
        have h2 := mul_lt_mul_of_pos_left hi' hw
        have h3 := mul_le_mul_of_nonneg_left hk' hz.le
        nlinarith
      exact ((hld (i + k + 1)).eventually_lt ((hlb i).const_mul _) h1).mono fun K hK _ => hK.le
    · exact Eventually.of_forall fun K h => absurd h hi
  refine ⟨r, ?_⟩
  filter_upwards [hcurv, hcut, hcoer, eventually_gt_atTop 0, ev_ge (m₀ + 4 : ℝ) hκ,
    ev_ge (2 * R + 2 : ℝ) (by linarith : 0 < xstar - 3 * κ),
    ev_ge ((|deriv b xstar| + ε) * m₀) (mul_pos (sub_pos.mpr hrs₂) hdpos),
    ev_ge (max (b (xstar + 4 * κ)) (d (xstar + 4 * κ)) * 10)
      (by positivity : 0 < ε * (4 * κ ^ 2))] with K q1 q2 q3 q4 q5 q6 q7 q8
  have hK : (0 : ℝ) < K := by exact_mod_cast q4
  exact zones_of_large hK (by omega) hκ hκx hε hr hr1 hm₀ hb0 (hnn hb0 hb) (hnn hd0 hd)
    (fun x y h h' => rate_mono hb0 hb hbm h h') (fun x y h h' => rate_mono hd0 hd hdm h h')
    (fun x h => (mul_le_mul_of_nonneg_right hzz.le h).trans (hge hb0 hbm hbz x h))
    (hge hd0 hdm hdz) hz q5 q6
    (fun x y h h' => hr₁ x y (h.trans_lt hκ1) (h'.trans_lt hκ1))
    (fun x y h h' => hr₂ x y (h.trans_lt hκ2) (h'.trans_lt hκ2))
    (le_max_left _ _) (le_max_right _ _) (by linarith)
    (fun x h h' => (hleft x h h').trans
      (mul_le_mul_of_nonneg_right hrs₁ (rate_pos hb h).le))
    hright hrs₂.le q7 hRg
    (fun k hk i hi => q1 k hk i (by omega)) (fun k hk i hi => q2 k hk i (by omega))
    (fun k hk i hi hi' => q3 k hk i (by omega) hi)

/-- For a fixed capacity the death rates eventually dominate. -/
private theorem big_ev {b d : ℝ → ℝ} {bzero dzero C : ℝ} (hb0 : b 0 = 0) (hd0 : d 0 = 0)
    (hb : ∀ x > 0, 0 < b x / x) (hd : ∀ x > 0, 0 < d x / x)
    (hbm : MonotoneOn (fun x => b x / x) (Set.Ioi 0))
    (hdm : MonotoneOn (fun x => d x / x) (Set.Ioi 0))
    (hdz : HasDerivWithinAt d dzero (Set.Ici 0) 0) (hz : 0 < dzero)
    (hdiff : ∀ m : ℕ, m < 2 →
      DifferentiableOn ℝ (iteratedDerivWithin m (fun x => if x = 0 then bzero else d x / x)
        (Set.Ici 0)) (Set.Ici 0))
    (hC : ∀ x > 0, deriv d x / d x - 1 / x ≤ C)
    (hratio : Tendsto (fun x => b x / d x) atTop (𝓝 0)) {K : ℕ} (hK : 0 < K) (t : ℝ) :
    ∃ i₀, 1 ≤ i₀ ∧ ∀ i, i₀ ≤ i → 4 * t ≤ populationRate d K (i + 1) ∧
      16 * populationRate b K (i + 1) ≤ populationRate d K (i + 1) ∧
      16 * populationRate b K i ≤ populationRate d K (i + 1) ∧
      16 * (populationRate d K (i + 2) * populationRate b K (i + 1)) ≤
        populationRate d K (i + 1) ^ 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set Γ : ℝ := max 1 (2 * Real.exp (C * (1 / K))) with hΓ
  have hΓ1 : 1 ≤ Γ := le_max_left _ _
  have hx : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ) / K) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_div_const hK'
  have h1 := (hratio.comp hx).eventually_lt_const (by positivity : 0 < 1 / (16 * Γ))
  have h2 : ∀ᶠ i : ℕ in atTop, 4 * t ≤ i * dzero := ev_ge _ hz
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨max 1 i₀, le_max_left _ _, fun i hi => ?_⟩
  obtain ⟨h3, h4⟩ := hi₀ i ((le_max_right _ _).trans hi)
  simp only [Function.comp_apply] at h3
  have hpos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) / K := by positivity
  have hdp := rate_pos hd hpos
  have hbp := rate_pos hb hpos
  rw [div_lt_div_iff₀ hdp (by positivity)] at h3
  have h5 : 16 * Γ * populationRate b K (i + 1) ≤ populationRate d K (i + 1) := by
    have := mul_le_mul_of_nonneg_left h3.le hK'.le
    simp only [populationRate]
    linarith
  have hb1 : 0 ≤ populationRate b K (i + 1) := mul_nonneg hK'.le hbp.le
  have hd1 : 0 ≤ populationRate d K (i + 1) := mul_nonneg hK'.le hdp.le
  have h6 : 16 * populationRate b K (i + 1) ≤ populationRate d K (i + 1) := by nlinarith
  refine ⟨?_, h6, ?_, ?_⟩
  · refine h4.trans ?_
    have h7 := mul_le_mul_of_nonneg_left (rate_ge hd0 hdm hdz hpos) hK'.le
    refine le_trans ?_ h7
    have e : (K : ℝ) * (dzero * (((i + 1 : ℕ) : ℝ) / K)) = (i + 1) * dzero := by
      push_cast; field_simp
    rw [e]; nlinarith
  · refine le_trans ?_ h6
    have h7 := mul_le_mul_of_nonneg_left (rate_mono hb0 hb hbm (x := ((i : ℕ) : ℝ) / K)
      (y := ((i + 1 : ℕ) : ℝ) / K) (by positivity) (by gcongr; omega)) hK'.le
    simp only [populationRate] at h7 ⊢
    linarith
  · have h7 : populationRate d K (i + 2) ≤ Γ * populationRate d K (i + 1) := by
      have h8 := rate_growth hd0 hd hdiff hC hpos (y := ((i + 2 : ℕ) : ℝ) / K)
        (by gcongr; omega)
      have e1 : ((i + 2 : ℕ) : ℝ) / K / (((i + 1 : ℕ) : ℝ) / K) ≤ 2 := by
        rw [div_div_div_cancel_right₀ hK'.ne', div_le_iff₀ (by positivity)]
        push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have e2 : ((i + 2 : ℕ) : ℝ) / K - ((i + 1 : ℕ) : ℝ) / K = 1 / K := by
        push_cast; field_simp; ring
      rw [e2] at h8
      have h9 : d (((i + 2 : ℕ) : ℝ) / K) ≤ Γ * d (((i + 1 : ℕ) : ℝ) / K) := by
        refine h8.trans (mul_le_mul_of_nonneg_right ?_ hdp.le)
        exact (mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le).trans (le_max_right _ _)
      have h10 := mul_le_mul_of_nonneg_left h9 hK'.le
      simp only [populationRate]
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hb1
    have h9 := mul_le_mul_of_nonneg_right h5 hd1
    nlinarith

/-- Counting below a level: exists_codim_lower half. -/
private theorem count_low {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {η : ℕ → ℝ}
    (hη : IsLimitEnumeration a c η) (j : ℕ) :
    ∃ m₁ m₃ : ℕ, m₁ + m₃ ≤ j ∧ η j ≤ (m₁ + 1) * c ∧ η j ≤ m₃ * a := by
  obtain ⟨-, hmono, e, he⟩ := hη
  have ex1 : ∃ n : ℕ, η j ≤ (n + 1) * c := by
    obtain ⟨n, hn⟩ := exists_nat_ge (η j / c)
    refine ⟨n, ?_⟩
    rw [div_le_iff₀ hc] at hn
    linarith
  have ex3 : ∃ n : ℕ, η j ≤ n * a := by
    obtain ⟨n, hn⟩ := exists_nat_ge (η j / a)
    exact ⟨n, by rwa [div_le_iff₀ ha] at hn⟩
  classical
  refine ⟨Nat.find ex1, Nat.find ex3, ?_, Nat.find_spec ex1, Nat.find_spec ex3⟩
  have h1 : ∀ n < Nat.find ex1, η (e.symm (Sum.inr n)) < η j := fun n hn => by
    have := Nat.find_min ex1 hn
    rw [he]; simp only [Equiv.apply_symm_apply]; linarith
  have h3 : ∀ n < Nat.find ex3, η (e.symm (Sum.inl n)) < η j := fun n hn => by
    have := Nat.find_min ex3 hn
    rw [he]; simp only [Equiv.apply_symm_apply]; linarith
  let f : Fin (Nat.find ex1) ⊕ Fin (Nat.find ex3) → Fin j := fun x => match x with
    | Sum.inl n => ⟨e.symm (Sum.inr n), hmono.reflect_lt (h1 n n.2)⟩
    | Sum.inr n => ⟨e.symm (Sum.inl n), hmono.reflect_lt (h3 n n.2)⟩
  have hf : Function.Injective f := by
    rintro (x | x) (y | y) hxy <;> simp only [f, Fin.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hxy
    · rw [Fin.ext hxy]
    · rw [Fin.ext hxy]
  simpa using Fintype.card_le_of_injective f hf

/-- Counting below a level: exists_trial_upper half. -/
private theorem count_up {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {η : ℕ → ℝ}
    (hη : IsLimitEnumeration a c η) (j : ℕ) :
    ∃ m₁ m₃ : ℕ, j < m₁ + m₃ ∧ m₁ * c ≤ η j ∧ (m₃ - 1) * a ≤ η j := by
  obtain ⟨h0, hmono, e, he⟩ := hη
  have hj0 : 0 ≤ η j := h0 ▸ hmono (Nat.zero_le j)
  have ex1 : ∃ n : ℕ, η j < (n + 1) * c := by
    obtain ⟨n, hn⟩ := exists_nat_ge (η j / c)
    refine ⟨n, ?_⟩
    rw [div_le_iff₀ hc] at hn
    linarith
  have ex3 : ∃ n : ℕ, η j < n * a := by
    obtain ⟨n, hn⟩ := exists_nat_gt (η j / a)
    exact ⟨n, by rwa [div_lt_iff₀ ha] at hn⟩
  classical
  refine ⟨Nat.find ex1, Nat.find ex3, ?_, ?_, ?_⟩
  · have hle : ∀ i ≤ j, η i ≤ η j := fun i hi => hmono hi
    have h1 : ∀ i ≤ j, ∀ n, e i = Sum.inr n → n < Nat.find ex1 := fun i hi n hn => by
      by_contra hcon
      have h2 := hle i hi
      rw [he, hn] at h2
      have h3 := Nat.find_spec ex1
      have h4 : ((Nat.find ex1 : ℕ) : ℝ) ≤ n := by exact_mod_cast not_lt.mp hcon
      have h5 := mul_le_mul_of_nonneg_right h4 hc.le
      simp only at h2
      linarith
    have h3 : ∀ i ≤ j, ∀ n, e i = Sum.inl n → n < Nat.find ex3 := fun i hi n hn => by
      by_contra hcon
      have h2 := hle i hi
      rw [he, hn] at h2
      have h3 := Nat.find_spec ex3
      have h4 : ((Nat.find ex3 : ℕ) : ℝ) ≤ n := by exact_mod_cast not_lt.mp hcon
      have h5 := mul_le_mul_of_nonneg_right h4 ha.le
      simp only at h2
      linarith
    let f : Fin (j + 1) → Fin (Nat.find ex1) ⊕ Fin (Nat.find ex3) := fun i =>
      match h : e i with
      | Sum.inl n => Sum.inr ⟨n, h3 i (Nat.lt_succ_iff.mp i.2) n h⟩
      | Sum.inr n => Sum.inl ⟨n, h1 i (Nat.lt_succ_iff.mp i.2) n h⟩
    let g : Fin (Nat.find ex1) ⊕ Fin (Nat.find ex3) → ℕ := fun x => match x with
      | Sum.inl n => e.symm (Sum.inr n)
      | Sum.inr n => e.symm (Sum.inl n)
    have hgf : ∀ i, g (f i) = i := by
      intro i
      simp only [f]
      split <;> rename_i n h <;> simp [g, ← h]
    have hf : Function.Injective f := fun x y hxy => Fin.ext (by rw [← hgf x, ← hgf y, hxy])
    have := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin, Fintype.card_sum] at this
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find ex1) with h | h
    · rw [h]; simpa using hj0
    · have h2 := Nat.find_min ex1 (Nat.sub_lt h one_pos)
      rwa [Nat.cast_pred h, not_lt, sub_add_cancel] at h2
  · have h : 0 < Nat.find ex3 := by
      rw [Nat.pos_iff_ne_zero]
      intro h
      have h2 := Nat.find_spec ex3
      rw [h] at h2
      simp only [Nat.cast_zero, zero_mul] at h2
      linarith
    have h2 := Nat.find_min ex3 (Nat.sub_lt h one_pos)
    rwa [Nat.cast_pred h, not_lt] at h2

end Rates

set_option linter.unusedVariables false in
/-- **Large-population limit of the spectrum of a killed birth–death process.**
Under the standing assumptions of Section 2 of the source: `b(0) = d(0) = 0`; the per-capita
rates `b(x)/x` and `d(x)/x` are positive and increasing for `x > 0` and, extended at `0` by
their limits `bzero = b'(0)` and `dzero = d'(0)`, twice differentiable on `[0, ∞)`;
`b/d → 0` at infinity; `b'(0) > d'(0) > 0`; `xstar > 0` is the unique positive equilibrium
`b(xstar) = d(xstar)`, and it is transverse; `1/d` is integrable on `[xstar/2, ∞)`;
`d'/d - 1/x` is bounded above for `x > 0`; `log (d/b)` is strictly increasing for `x > 0`;
the potential `H` is three times differentiable on `[0, ∞)` with
`sup_{x ≥ 0} (1 + x²) |H'''(x)| < ∞`; and `log b(x) / x → 0`, `log d(x) / x → 0` at infinity.
For positive integer carrying capacity `K`, let `ρ K` enumerate the negatives of the
closed killed generator's eigenvalues. Then every fixed eigenvalue index converges to the
ordered union of `(d'(xstar) - b'(xstar)) * ℕ` and `(b'(0) - d'(0)) * ℕ_{>0}`, counting common
values twice. The closure is taken from finitely supported sequences in weighted ℓ².
Monotonicity is stated on the positive half-line.
The capacity-zero values are totalized and do not affect the limit along `ℕ` at infinity.

Source: J.-R. Chazottes, P. Collet and S. Méléard, "Large population limit of the spectrum
of killed birth-and-death processes", Journal of Functional Analysis 285 (2023), 110092,
https://doi.org/10.1016/j.jfa.2023.110092; arXiv:2204.10748, Section 2 and Theorem 1.2. -/
public theorem eigenvalues_tendsto (b d : ℝ → ℝ) (xstar bzero dzero : ℝ)
    (ρ : ℕ → ℕ → ℝ) (η : ℕ → ℝ)
    (hb_zero : b 0 = 0) (hd_zero : d 0 = 0)
    (hb_positive : ∀ x > 0, 0 < b x / x)
    (hd_positive : ∀ x > 0, 0 < d x / x)
    (hb_differentiable : ∀ m : ℕ, m < 2 →
      DifferentiableOn ℝ (iteratedDerivWithin m (fun x => if x = 0 then bzero else b x / x)
        (Set.Ici 0)) (Set.Ici 0))
    (hd_differentiable : ∀ m : ℕ, m < 2 →
      DifferentiableOn ℝ (iteratedDerivWithin m (fun x => if x = 0 then dzero else d x / x)
        (Set.Ici 0)) (Set.Ici 0))
    (hb_monotone : MonotoneOn (fun x => b x / x) (Set.Ioi 0))
    (hd_monotone : MonotoneOn (fun x => d x / x) (Set.Ioi 0))
    (h_ratio : Tendsto (fun x => b x / d x) atTop (𝓝 0))
    (hb_deriv_zero : HasDerivWithinAt b bzero (Set.Ici 0) 0)
    (hd_deriv_zero : HasDerivWithinAt d dzero (Set.Ici 0) 0)
    (h_repelling : 0 < dzero ∧ dzero < bzero)
    (h_xstar : 0 < xstar) (h_equilibrium : b xstar = d xstar)
    (h_unique : ∀ x > 0, b x = d x → x = xstar)
    (h_transverse : deriv b xstar ≠ deriv d xstar)
    (h_integrable : IntegrableOn (fun x => 1 / d x) (Set.Ici (xstar / 2)))
    (h_death_bound : ∃ C : ℝ, ∀ x > 0, deriv d x / d x - 1 / x ≤ C)
    (h_log_monotone : StrictMonoOn (fun x => Real.log (d x / b x)) (Set.Ioi 0))
    (h_potential_differentiable : ∀ m : ℕ, m < 3 →
      DifferentiableOn ℝ
        (iteratedDerivWithin m (potential b d xstar) (Set.Ici 0)) (Set.Ici 0))
    (h_potential_bound : ∃ C : ℝ, ∀ x ≥ 0,
      (1 + x ^ 2) * |iteratedDerivWithin 3 (potential b d xstar) (Set.Ici 0) x| ≤ C)
    (h_log_birth : Tendsto (fun x => Real.log (b x) / x) atTop (𝓝 0))
    (h_log_death : Tendsto (fun x => Real.log (d x) / x) atTop (𝓝 0))
    (h_spectrum : ∀ K : ℕ, 0 < K → IsKilledEigenvalueEnumeration b d K (ρ K))
    (h_limit : IsLimitEnumeration (deriv d xstar - deriv b xstar) (bzero - dzero) η) :
    ∀ j : ℕ, Tendsto (fun K : ℕ => ρ K j) atTop (𝓝 (η j)) := by
  intro j
  obtain ⟨hz, hzz⟩ := h_repelling
  obtain ⟨C, hC⟩ := h_death_bound
  have hbs := rate_strict hb_zero hb_differentiable h_xstar
  have hds := rate_strict hd_zero hd_differentiable h_xstar
  have ha := slope_pos hb_positive hd_positive h_log_monotone h_equilibrium h_xstar
    hbs.hasDerivAt hds.hasDerivAt h_transverse
  have hc : 0 < bzero - dzero := sub_pos.mpr hzz
  set a := deriv d xstar - deriv b xstar with hadef
  set c := bzero - dzero with hcdef
  have hlam : ∀ K : ℕ, 0 < K → ∀ i, 0 < populationRate b K (i + 1) := fun K hK i => by
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact mul_pos hK' (rate_pos hb_positive (by positivity))
  have hmu : ∀ K : ℕ, 0 < K → ∀ i, 0 < populationRate d K (i + 1) := fun K hK i => by
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact mul_pos hK' (rate_pos hd_positive (by positivity))
  have hzones : ∀ {m₀ : ℕ}, 2 ≤ m₀ → ∀ {ε : ℝ}, 0 < ε → ∀ g : ℝ, ∃ r, ∀ᶠ K : ℕ in atTop,
      ∃ φ n₁ n₀ n₃ s₃, Zones (populationRate b K) (populationRate d K) m₀ a c ε r g
        φ n₁ n₀ n₃ s₃ := fun hm ε hε g =>
    eventually_zones hb_zero hd_zero hb_positive hd_positive hb_monotone hd_monotone hb_deriv_zero
      hd_deriv_zero hz hzz h_xstar h_equilibrium h_log_monotone hbs hds hm hε g
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨m₁, m₃, hm, h1, h3⟩ := count_low ha hc h_limit j
    obtain ⟨ε, hε, hεa, hεc, hεl⟩ : ∃ ε > 0, ε < a ∧ ε < c ∧ (m₁ + m₃ + 2) * ε < η j - l := by
      have hD : (0 : ℝ) < m₁ + m₃ + 3 := by positivity
      refine ⟨min (min (a / 2) (c / 2)) ((η j - l) / (m₁ + m₃ + 3)), ?_, ?_, ?_, ?_⟩
      · have : 0 < (η j - l) / (m₁ + m₃ + 3) := div_pos (sub_pos.mpr hl) hD
        positivity
      · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self ha)
      · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hc)
      · have h4 : min (min (a / 2) (c / 2)) ((η j - l) / (m₁ + m₃ + 3)) * (m₁ + m₃ + 3) ≤
            η j - l := (le_div_iff₀ hD).mp (min_le_right _ _)
        have h5 : 0 < min (min (a / 2) (c / 2)) ((η j - l) / (m₁ + m₃ + 3)) := by
          have : 0 < (η j - l) / (m₁ + m₃ + 3) := div_pos (sub_pos.mpr hl) hD
          positivity
        linarith
    obtain ⟨r, hr⟩ := hzones (m₀ := m₁ + m₃ + 2) (by omega) hε (η j)
    filter_upwards [hr, eventually_gt_atTop 0] with K hK hK0
    obtain ⟨φ, n₁, n₀, n₃, s₃, Z⟩ := hK
    have k1 : (0 : ℝ) ≤ m₁ * ε := by positivity
    have k3 : (0 : ℝ) ≤ m₃ * ε := by positivity
    have h4 := rho_ge (hlam K hK0) (hmu K hK0) Z (h_spectrum K hK0) (m₁ := m₁) (m₃ := m₃)
      (by omega) (by omega) hεc hεa (t := η j - (m₁ + m₃ + 1) * ε) (by linarith) (by linarith)
      (by linarith)
    have h5 := (h_spectrum K hK0).1.monotone hm
    linarith
  · obtain ⟨m₁, m₃, hm, h1, h3⟩ := count_up ha hc h_limit j
    obtain ⟨ε, hε, hεu⟩ : ∃ ε > 0, 2 * (m₁ + m₃) * ε < u - η j := by
      have hD : (0 : ℝ) < 2 * (m₁ + m₃) + 1 := by positivity
      have h4 : 0 < (u - η j) / (2 * (m₁ + m₃) + 1) := div_pos (sub_pos.mpr hu) hD
      refine ⟨_, h4, ?_⟩
      have h5 : (u - η j) / (2 * (m₁ + m₃) + 1) * (2 * (m₁ + m₃) + 1) = u - η j :=
        div_mul_cancel₀ _ hD.ne'
      linarith
    obtain ⟨r, hr⟩ := hzones (m₀ := m₁ + m₃ + 2) (by omega) hε
      (((m₁ + m₃ + 2 : ℕ) : ℝ) * (a + c + 2 * ε) + 1)
    filter_upwards [hr, eventually_gt_atTop 0] with K hK hK0
    obtain ⟨φ, n₁, n₀, n₃, s₃, Z⟩ := hK
    have k1 : (0 : ℝ) ≤ m₁ * ε := by positivity
    have k3 : (0 : ℝ) ≤ m₃ * ε := by positivity
    have k0 : (0 : ℝ) ≤ ((m₁ + m₃ + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have ka := mul_nonneg k0 ha.le
    have kc := mul_nonneg k0 hc.le
    obtain ⟨i₀, hi₀, hbig⟩ := big_ev hb_zero hd_zero hb_positive hd_positive hb_monotone hd_monotone
      hd_deriv_zero hz hd_differentiable hC h_ratio hK0 (η j + 2 * (m₁ + m₃) * ε)
    have h4 := rho_le (hlam K hK0) (hmu K hK0) Z (h_spectrum K hK0) hm (by omega) (by omega)
      hc.le ha.le (by linarith) (by linarith) (t := η j + 2 * (m₁ + m₃) * ε)
      (by linarith) (by linarith) hi₀ hbig
    linarith

end WantedExt.Biology.KilledBirthDeathSpectrumWanted
