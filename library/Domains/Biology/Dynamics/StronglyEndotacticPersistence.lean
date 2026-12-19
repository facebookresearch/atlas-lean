/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.RealExponent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Permanence of strongly endotactic reaction networks (Gopalkrishnan–Miller–Shiu)

A reaction network on a finite species set `S` with finitely many reactions `ρ` and real
complexes `src r, prod r : S → ℝ` is **endotactic** if for every direction `w : S → ℝ`, every
`w`-essential reaction (`w ⬝ᵥ (prod r - src r) ≠ 0`) whose reactant maximizes `w ⬝ᵥ src r`
among `w`-essential reactions satisfies `w ⬝ᵥ (prod r - src r) < 0`. It is **strongly
endotactic** if moreover for every `w` not orthogonal to the stoichiometric subspace `H`, some
reaction achieves `w ⬝ᵥ (prod r - src r) < 0` with a reactant maximizing `w ⬝ᵥ src r` over all
reactions.

For any compact tempering `[lo r, hi r] ⊆ (0, ∞)` and positive base point `x₀`, the mass-action
differential inclusion on `(x₀ + H) ∩ ℝ_{>0}^S` is **permanent**: every trajectory on an
interval `I ⊆ [0, ∞)` containing its left endpoint stays in a compact subset of `ℝ_{>0}^S`, and
there is a single compact `Ω ⊆ ℝ_{>0}^S` that every trajectory on a ray eventually enters and
remains in.

## Main results

* `isStronglyEndotactic_of_isWeaklyReversible_of_hasOneLinkageClass`: every weakly reversible
  network with one linkage class is strongly endotactic.
* `isPermanent_of_isStronglyEndotactic`: every strongly endotactic network is permanent
  (Gopalkrishnan–Miller–Shiu 2014, Theorem 1.1).
* `isPermanent_of_isWeaklyReversible_of_hasOneLinkageClass`: every weakly reversible network
  with one linkage class is permanent (Gopalkrishnan–Miller–Shiu 2014, Theorem 1.3).

## Proof overview

1. An unbounded sequence of log-concentrations `uₙ = log xₙ` in `(x₀ + H) ∩ ℝ_{>0}^S` has an
   orthonormal flag subsequence `uₙ = ∑ᵢ λᵢ(n) wᵢ + bₙ` with `λ₀ ≫ … ≫ λₘ → ∞` and bounded `bₙ`.
   Conservation along `H^⊥` forces `w₀ ∉ H^⊥`. Perturbing `w₀, …, wⱼ` into `w^{(j)}(ε)` and
   applying strong endotacticity and endotacticity shows that any bounded shift `ũₙ` of `uₙ`
   eventually satisfies `ũₙ ⬝ᵥ vₙ < 0` for all `vₙ` in the fiber.
2. Taking `ũ = log x` yields exterior strict decay of the pseudo-Helmholtz energy
   `G(x) = ∑ s, (x s * log (x s) - x s + 1)` outside a compact ball in log-coordinates.
3. Taking `ũ = 1_Z · log x` for nonempty subsets `Z ⊆ S` yields strict decay of the face
   energy `g_Z(x) = ∑ s ∈ Z, (x s * log (x s) - x s)` near each face. Descending induction on
   `|Z|` from `|S|` down to `1` yields uniform compact forward containment from any positive
   box, proving both persistence and uniform trapping.
4. Combined with persistence, exterior decay of `G` forces every ray trajectory into the
   log-ball in finite time, after which uniform forward containment traps it inside `Ω`.

## References

* M. Gopalkrishnan, E. Miller, and A. Shiu, *A geometric approach to the global attractor
  conjecture*, SIAM J. Appl. Dyn. Syst. 13 (2014), 758–797 (arXiv:1305.5303),
  Theorems 1.1 and 1.3.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted

open MathlibExt.Biology.Dynamics Filter Topology
open scoped RealInnerProductSpace

variable {S ρ : Type*} [Fintype S] (N : RealExponentNetwork S ρ)

/-- For finite species `S` (`[Fintype S]`), reaction `r` is `w`-essential: its reaction vector
is not orthogonal to `w`, that is, `⟨w, y' - y⟩ ≠ 0` for `r : y → y'`, where
`⟨w, y⟩ = ∑_{s : S} w_s y_s` is the dot product. -/
def IsEssential (w : S → ℝ) (r : ρ) : Prop :=
  w ⬝ᵥ N.reactionVector r ≠ 0

/-- For finite species `S` (`[Fintype S]`), the reactant of `r` is `≤_w`-maximal among the
reactants of `w`-essential reactions, where `y ≤_w y'` means `⟨w, y⟩ ≤ ⟨w, y'⟩` for the dot
product `⟨w, y⟩ = ∑_{s : S} w_s y_s`. For a `w`-essential reaction `r` this says that its
reactant lies in the `w`-support; the predicate itself does not require `r` to be
`w`-essential. -/
def InSupport (w : S → ℝ) (r : ρ) : Prop :=
  ∀ r', IsEssential N w r' → w ⬝ᵥ N.src r' ≤ w ⬝ᵥ N.src r

/-- For finite species `S` (`[Fintype S]`), the network is endotactic: for every `w`, every
`w`-essential reaction whose reactant lies in the `w`-support has `⟨w, y' - y⟩ < 0`, where
`⟨w, y⟩ = ∑_{s : S} w_s y_s`. -/
def IsEndotactic : Prop :=
  ∀ w r, IsEssential N w r → InSupport N w r → w ⬝ᵥ N.reactionVector r < 0

/-- For finite species `S` (`[Fintype S]`), the network is strongly endotactic: it is endotactic,
and for every `w` not orthogonal to the stoichiometric subspace some reaction `y → y'` has
`⟨w, y' - y⟩ < 0` and a reactant `y` that is `≤_w`-maximal among all reactants, where
`⟨w, y⟩ = ∑_{s : S} w_s y_s`. -/
def IsStronglyEndotactic : Prop :=
  IsEndotactic N ∧ ∀ w, (∃ r, w ⬝ᵥ N.reactionVector r ≠ 0) →
    ∃ r, w ⬝ᵥ N.reactionVector r < 0 ∧ ∀ r', w ⬝ᵥ N.src r' ≤ w ⬝ᵥ N.src r

/-- The network has exactly one linkage class: it has a complex, and any two complexes are joined
by an undirected path of reactions. -/
def HasOneLinkageClass : Prop :=
  N.complexes.Nonempty ∧ ∀ y ∈ N.complexes, ∀ y' ∈ N.complexes, Relation.EqvGen N.Reacts y y'

/-- For finite species (`[Fintype S]`) and finite reactions (`[Fintype ρ]`), the fiber of the
mass-action differential inclusion over `x`, for the tempering `[lo r, hi r]` and the invariant
polyhedron of `x₀`: empty unless `x` lies in the relative interior `(x₀ + H) ∩ ℝ_{>0}^S`, and
otherwise the set of mass-action vectors `∑_{r : ρ} k_r x^{src r} (prod r - src r)`, where
`x^{src r} = ∏_{s : S} x_s ^ (src r s)` with real powers, for `k_r ∈ [lo r, hi r]`. -/
def fiber [Fintype ρ] (lo hi : ρ → ℝ) (x₀ x : S → ℝ) : Set (S → ℝ) :=
  {v | (∀ s, 0 < x s) ∧ x - x₀ ∈ N.stoichiometricSubspace ∧
    ∃ k : ρ → ℝ, (∀ r, lo r ≤ k r ∧ k r ≤ hi r) ∧ v = N.massActionField k x}

/-- `f` is a trajectory of the mass-action differential inclusion on the interval `I`: `I` is a
nonempty interval in `[0, ∞)` containing its left endpoint `a`, and `f` is differentiable along
`I` with tangent vectors in the fiber. -/
def IsTrajectory [Fintype ρ] (lo hi : ρ → ℝ) (x₀ : S → ℝ) (I : Set ℝ) (a : ℝ)
    (f : ℝ → S → ℝ) : Prop :=
  0 ≤ a ∧ a ∈ I ∧ I.OrdConnected ∧ (∀ t ∈ I, a ≤ t) ∧
    ∀ t ∈ I, ∃ v ∈ fiber N lo hi x₀ (f t), HasDerivWithinAt f v I t

/-- The network is permanent: for every tempering `[lo r, hi r] ⊆ (0, ∞)` and every positive
`x₀`, every trajectory stays in a compact subset of `ℝ_{>0}^S` (persistence), and there is a
compact `Ω ⊆ ℝ_{>0}^S` such that every trajectory on a ray is eventually in `Ω`. -/
def IsPermanent [Fintype ρ] : Prop :=
  ∀ lo hi : ρ → ℝ, (∀ r, 0 < lo r ∧ lo r ≤ hi r) → ∀ x₀ : S → ℝ, (∀ s, 0 < x₀ s) →
    (∀ I a f, IsTrajectory N lo hi x₀ I a f →
      ∃ K : Set (S → ℝ), IsCompact K ∧ (∀ y ∈ K, ∀ s, 0 < y s) ∧ f '' I ⊆ K) ∧
    ∃ Ω : Set (S → ℝ), IsCompact Ω ∧ (∀ y ∈ Ω, ∀ s, 0 < y s) ∧
      ∀ a f, IsTrajectory N lo hi x₀ (Set.Ici a) a f → ∃ T, ∀ t ≥ T, f t ∈ Ω

/-! ### Section 1: Weakly reversible single-linkage networks are strongly endotactic -/

omit [Fintype S] in
private theorem reflTransGen_reacts_symm {N : RealExponentNetwork S ρ}
    (hwr : N.IsWeaklyReversible) {y y' : S → ℝ}
    (h : Relation.ReflTransGen N.Reacts y y') :
    Relation.ReflTransGen N.Reacts y' y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨r, rfl, rfl⟩
    exact Relation.ReflTransGen.trans (hwr r) ih

omit [Fintype S] in
private theorem reflTransGen_of_eqvGen_reacts {N : RealExponentNetwork S ρ}
    (hwr : N.IsWeaklyReversible) {y y' : S → ℝ}
    (h : Relation.EqvGen N.Reacts y y') :
    Relation.ReflTransGen N.Reacts y y' := by
  induction h with
  | rel _ _ hr => exact Relation.ReflTransGen.single hr
  | refl _ => exact Relation.ReflTransGen.refl
  | symm _ _ _ ih => exact reflTransGen_reacts_symm hwr ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.ReflTransGen.trans ih1 ih2

omit [Fintype S] in
private theorem exists_src_eq_prod_of_isWeaklyReversible {N : RealExponentNetwork S ρ}
    (hwr : N.IsWeaklyReversible) (r : ρ) :
    ∃ r', N.src r' = N.prod r := by
  rcases Relation.ReflTransGen.cases_head (hwr r) with heq | ⟨z, ⟨r', hr', _⟩, _⟩
  · exact ⟨r, heq.symm⟩
  · exact ⟨r', hr'⟩

private theorem exists_decreasing_reaction_along_path {N : RealExponentNetwork S ρ}
    (w : S → ℝ) {u v : S → ℝ} (hpath : Relation.ReflTransGen N.Reacts u v)
    (hdrop : w ⬝ᵥ v < w ⬝ᵥ u) :
    ∃ r, w ⬝ᵥ u ≤ w ⬝ᵥ N.src r ∧ w ⬝ᵥ N.reactionVector r < 0 := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact (lt_irrefl _ hdrop).elim
  | @head a b hab _ ih =>
    rcases hab with ⟨r, rfl, rfl⟩
    by_cases hlt : w ⬝ᵥ N.prod r < w ⬝ᵥ N.src r
    · refine ⟨r, le_rfl, ?_⟩
      simpa [RealExponentNetwork.reactionVector, dotProduct_sub] using sub_neg.mpr hlt
    · push Not at hlt
      obtain ⟨r', hle, hneg⟩ := ih (lt_of_lt_of_le hdrop hlt)
      exact ⟨r', hlt.trans hle, hneg⟩

/-- **Weakly reversible networks are endotactic.** Every weakly reversible real-exponent
reaction network on finitely many species is endotactic.

Source: derived here in general real-exponent form; proved for two-species networks in
[G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action and
power-law dynamical systems* (Lemma 4.4, p. 10)][craciun2013persistence] and stated for
general networks in [M. Gopalkrishnan, E. Miller and A. Shiu, *A geometric approach to the
global attractor conjecture* (proof of Lemma 3.18, p. 14)][gopalkrishnan2014endotactic]. -/
theorem isEndotactic_of_isWeaklyReversible {N : RealExponentNetwork S ρ}
    (hwr : N.IsWeaklyReversible) : IsEndotactic N := by
  intro w r hess hsupp
  by_contra hge
  push Not at hge
  have hpos : 0 < w ⬝ᵥ N.reactionVector r := lt_of_le_of_ne hge hess.symm
  have hdrop : w ⬝ᵥ N.src r < w ⬝ᵥ N.prod r := by
    rw [RealExponentNetwork.reactionVector, dotProduct_sub] at hpos
    linarith
  obtain ⟨r', hle, hneg⟩ := exists_decreasing_reaction_along_path w (hwr r) hdrop
  have hle' : w ⬝ᵥ N.src r' ≤ w ⬝ᵥ N.src r := hsupp r' (ne_of_lt hneg)
  linarith

/-- **Single-linkage weakly reversible networks are strongly endotactic.** Every weakly
reversible real-exponent reaction network on finitely many species and finitely many
reactions that has one linkage class is strongly endotactic.

Source: [M. Gopalkrishnan, E. Miller and A. Shiu, *A geometric approach to the global
attractor conjecture* (Corollary 3.20, p. 15)][gopalkrishnan2014endotactic]. -/
theorem isStronglyEndotactic_of_isWeaklyReversible_of_hasOneLinkageClass [Finite ρ]
    {N : RealExponentNetwork S ρ} (hwr : N.IsWeaklyReversible) (hone : HasOneLinkageClass N) :
    IsStronglyEndotactic N := by
  have : Fintype ρ := Fintype.ofFinite ρ
  refine ⟨isEndotactic_of_isWeaklyReversible hwr, ?_⟩
  intro w ⟨r₀, hr₀⟩
  have hne : (Finset.univ : Finset ρ).Nonempty := ⟨r₀, Finset.mem_univ r₀⟩
  obtain ⟨rmax, -, hrmax⟩ := Finset.exists_max_image Finset.univ (fun r => w ⬝ᵥ N.src r) hne
  have hall : ∀ r', w ⬝ᵥ N.src r' ≤ w ⬝ᵥ N.src rmax := fun r' => hrmax r' (Finset.mem_univ r')
  have hprod_le : w ⬝ᵥ N.prod r₀ ≤ w ⬝ᵥ N.src rmax := by
    obtain ⟨r', hr'⟩ := exists_src_eq_prod_of_isWeaklyReversible hwr r₀
    rw [← hr']
    exact hall r'
  have hne_pair : w ⬝ᵥ N.prod r₀ ≠ w ⬝ᵥ N.src r₀ := by
    intro heq
    apply hr₀
    rw [RealExponentNetwork.reactionVector, dotProduct_sub, heq, sub_self]
  have hv : ∃ v ∈ N.complexes, w ⬝ᵥ v < w ⬝ᵥ N.src rmax := by
    by_cases hs : w ⬝ᵥ N.src r₀ < w ⬝ᵥ N.src rmax
    · exact ⟨N.src r₀, Or.inl ⟨r₀, rfl⟩, hs⟩
    · have hs_eq : w ⬝ᵥ N.src r₀ = w ⬝ᵥ N.src rmax := le_antisymm (hall r₀) (not_lt.mp hs)
      refine ⟨N.prod r₀, Or.inr ⟨r₀, rfl⟩, lt_of_le_of_ne hprod_le ?_⟩
      rwa [← hs_eq]
  obtain ⟨v, hv_mem, hv_lt⟩ := hv
  have heqv := hone.2 (N.src rmax) (Or.inl ⟨rmax, rfl⟩) v hv_mem
  have hpath := reflTransGen_of_eqvGen_reacts hwr heqv
  obtain ⟨r', hle, hneg⟩ := exists_decreasing_reaction_along_path w hpath hv_lt
  exact ⟨r', hneg, fun r'' => (hall r'').trans hle⟩

/-! ### Section 2: Orthonormal flag extraction for unbounded sequences -/

private theorem exists_strictMono_tendsto_atTop_of_unbounded {E : Type*} [NormedAddCommGroup E]
    (v : ℕ → E) (hunb : ¬ ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => ‖v (φ n)‖) atTop atTop := by
  have hstep : ∀ k : ℕ, ∃ m, k < m ∧ (k : ℝ) < ‖v m‖ := by
    intro k
    by_contra hall
    push Not at hall
    let B : ℝ := max (k : ℝ) ((Finset.range (k + 1)).sup' (by simp) fun i => ‖v i‖)
    apply hunb
    refine ⟨B, fun n => ?_⟩
    by_cases hn : n ≤ k
    · exact le_trans
        (Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
        (le_max_right _ _)
    · exact le_trans (hall n (Nat.lt_of_not_ge hn)) (le_max_left _ _)
  let pick : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ)
    (Classical.choose (hstep 0)) (fun _ prev => Classical.choose (hstep prev)) n
  have hpick_succ : ∀ n, pick n < pick (n + 1) ∧ (pick n : ℝ) < ‖v (pick (n + 1))‖ :=
    fun n => Classical.choose_spec (hstep (pick n))
  have hmono : StrictMono pick := strictMono_nat_of_lt_succ fun n => (hpick_succ n).1
  refine ⟨pick, hmono, ?_⟩
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : (pick (N + k) : ℝ) < ‖v (pick (N + k + 1))‖ := (hpick_succ (N + k)).2
  have h2 : (N + k : ℕ) ≤ pick (N + k) := hmono.id_le (N + k)
  have h3 : b < (pick (N + k) : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (Nat.le_add_right N k) h2)
  have heq : N + 1 + k = N + k + 1 := by omega
  rw [heq]
  exact h3.le.trans h1.le

private theorem exists_orthonormal_flag_aux (d : ℕ) :
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ S)) (_ : Module.finrank ℝ V ≤ d)
      (v : ℕ → EuclideanSpace ℝ S) (_ : ∀ n, v n ∈ V),
      ∃ (m : ℕ) (φ : ℕ → ℕ) (w : Fin m → EuclideanSpace ℝ S) (lam : Fin m → ℕ → ℝ)
        (b : ℕ → EuclideanSpace ℝ S) (C : ℝ),
        StrictMono φ ∧ (∀ i, w i ∈ V) ∧
        (∀ i j, ⟪w i, w j⟫ = if i = j then 1 else 0) ∧
        (∀ i, Tendsto (lam i) atTop atTop) ∧
        (∀ i j : Fin m, i < j → Tendsto (fun n => lam j n / lam i n) atTop (nhds 0)) ∧
        (∀ n, ‖b n‖ ≤ C) ∧
        (∀ n, v (φ n) = (∑ i : Fin m, lam i n • w i) + b n) := by
  induction d with
  | zero =>
    intro V hdim v hv
    have hV : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hdim)
    refine ⟨0, id, Fin.elim0, Fin.elim0, v, 0, strictMono_id, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩
    · intro n
      have h0 : v n = 0 := by simpa [hV] using hv n
      simp [h0]
    · intro n; simp
  | succ d ih =>
    intro V hdim v hv
    by_cases hbdd : ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C
    · obtain ⟨C, hC⟩ := hbdd
      exact ⟨0, id, Fin.elim0, Fin.elim0, v, C, strictMono_id, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hC, fun n => by simp⟩
    · obtain ⟨φ₁, hφ₁_mono, hφ₁_top⟩ := exists_strictMono_tendsto_atTop_of_unbounded v hbdd
      have hpos_ev : ∀ᶠ n in atTop, 0 < ‖v (φ₁ n)‖ :=
        hφ₁_top.eventually (eventually_gt_atTop 0)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hpos_ev
      let ψ₁ : ℕ → ℕ := fun n => φ₁ (n + N₀)
      have hψ₁_mono : StrictMono ψ₁ := hφ₁_mono.comp (strictMono_id.add_const N₀)
      have hψ₁_pos : ∀ n, 0 < ‖v (ψ₁ n)‖ := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
      have hψ₁_top : Tendsto (fun n => ‖v (ψ₁ n)‖) atTop atTop :=
        hφ₁_top.comp (tendsto_add_atTop_nat N₀)
      let u : ℕ → EuclideanSpace ℝ S := fun n => (‖v (ψ₁ n)‖)⁻¹ • v (ψ₁ n)
      have hu_mem : ∀ n, u n ∈ Metric.sphere (0 : EuclideanSpace ℝ S) 1 ∩ (V : Set _) := by
        intro n
        refine ⟨?_, V.smul_mem _ (hv (ψ₁ n))⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hψ₁_pos n)), inv_mul_cancel₀ (hψ₁_pos n).ne']
      have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ S) 1 ∩ (V : Set _)) :=
        (isCompact_sphere 0 1).inter_right (Submodule.isClosed_of_finiteDimensional V)
      obtain ⟨w₀, hw₀_mem, φ₂, hφ₂_mono, hφ₂_tend⟩ := hcomp.tendsto_subseq hu_mem
      have hw₀_norm : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere] using hw₀_mem.1
      have hw₀_V : w₀ ∈ V := hw₀_mem.2
      have hw₀_inner : ⟪w₀, w₀⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hw₀_norm, one_pow]
      let ψ₂ : ℕ → ℕ := ψ₁ ∘ φ₂
      have hψ₂_mono : StrictMono ψ₂ := hψ₁_mono.comp hφ₂_mono
      have hψ₂_pos : ∀ n, 0 < ‖v (ψ₂ n)‖ := fun n => hψ₁_pos (φ₂ n)
      have hψ₂_top : Tendsto (fun n => ‖v (ψ₂ n)‖) atTop atTop :=
        hψ₁_top.comp hφ₂_mono.tendsto_atTop
      let α : ℕ → ℝ := fun n => ⟪v (ψ₂ n), w₀⟫
      let r : ℕ → EuclideanSpace ℝ S := fun n => v (ψ₂ n) - α n • w₀
      let V' : Submodule ℝ (EuclideanSpace ℝ S) := V ⊓ (Submodule.span ℝ {w₀})ᗮ
      have hr_mem : ∀ n, r n ∈ V' := by
        intro n
        refine ⟨V.sub_mem (hv (ψ₂ n)) (V.smul_mem _ hw₀_V), ?_⟩
        change r n ∈ (Submodule.span ℝ {w₀})ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        simp only [r, α, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hw₀_inner,
          mul_one, sub_self]
      have hV'_lt : V' < V := lt_of_le_of_ne inf_le_left fun heq => by
        have hw₀_in : w₀ ∈ V' := heq.symm ▸ hw₀_V
        have hzero : ⟪w₀, w₀⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw₀_in.2
        linarith
      have hV'_dim : Module.finrank ℝ V' ≤ d :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hV'_lt) hdim)
      have hα_div : Tendsto (fun n => α n / ‖v (ψ₂ n)‖) atTop (nhds 1) := by
        have h1 : Tendsto (fun n => ⟪u (φ₂ n), w₀⟫) atTop (nhds ⟪w₀, w₀⟫) :=
          (continuous_id.inner continuous_const).tendsto w₀ |>.comp hφ₂_tend
        rw [hw₀_inner] at h1
        refine h1.congr fun n => ?_
        simp only [u, α, ψ₂, Function.comp_apply, inner_smul_left, RCLike.conj_to_real,
          div_eq_inv_mul]
      have hα_top : Tendsto α atTop atTop := by
        have hmul : Tendsto (fun n => (α n / ‖v (ψ₂ n)‖) * ‖v (ψ₂ n)‖) atTop atTop :=
          Filter.Tendsto.pos_mul_atTop zero_lt_one hα_div hψ₂_top
        exact hmul.congr fun n => div_mul_cancel₀ (α n) (hψ₂_pos n).ne'
      have hr_div_norm : Tendsto (fun n => ‖r n‖ / ‖v (ψ₂ n)‖) atTop (nhds 0) := by
        have hvec : Tendsto (fun n => u (φ₂ n) - (α n / ‖v (ψ₂ n)‖) • w₀) atTop
            (nhds (w₀ - (1 : ℝ) • w₀)) :=
          hφ₂_tend.sub (hα_div.smul_const w₀)
        rw [one_smul, sub_self] at hvec
        have hnorm := hvec.norm
        rw [norm_zero] at hnorm
        refine hnorm.congr fun n => ?_
        have hpos := hψ₂_pos n
        have hrew : u (φ₂ n) - (α n / ‖v (ψ₂ n)‖) • w₀ = (‖v (ψ₂ n)‖)⁻¹ • r n := by
          simp only [u, r, ψ₂, Function.comp_apply, smul_sub, smul_smul, div_eq_inv_mul]
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]
      have hr_div_α : Tendsto (fun n => ‖r n‖ / α n) atTop (nhds 0) := by
        have hq := hr_div_norm.div hα_div one_ne_zero
        rw [zero_div] at hq
        refine hq.congr' ?_
        filter_upwards [hα_top.eventually (eventually_gt_atTop 0)] with n hn
        have hp : ‖v (ψ₂ n)‖ ≠ 0 := (hψ₂_pos n).ne'
        simp only [Pi.div_apply]
        exact div_div_div_cancel_right₀ hp ‖r n‖ (α n)
      obtain ⟨m', φ₃, w', lam', b, C, hφ₃_mono, hw'_V', hw'_orth, hlam'_top, hlam'_ratio,
        hb_bdd, hr_eq⟩ := ih V' hV'_dim r hr_mem
      refine ⟨m' + 1, ψ₂ ∘ φ₃, Fin.cons w₀ w', Fin.cons (α ∘ φ₃) lam', b, C,
        hψ₂_mono.comp hφ₃_mono, ?_, ?_, ?_, ?_, hb_bdd, ?_⟩
      · intro i
        refine Fin.cases hw₀_V (fun j => (hw'_V' j).1) i
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [Fin.cons_zero, ↓reduceIte]
            exact hw₀_inner
          · have hne : (0 : Fin (m' + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
            simp only [Fin.cons_zero, Fin.cons_succ, hne, ↓reduceIte]
            rw [real_inner_comm]
            exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hw'_V' j').2
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
            exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hw'_V' i').2
          · simpa [Fin.succ_inj] using hw'_orth i' j'
      · intro i
        refine Fin.cases (hα_top.comp hφ₃_mono.tendsto_atTop) hlam'_top i
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j' _ => ?_) j
          simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
          have hbound : ∀ n, |lam' j' n| ≤ ‖r (φ₃ n)‖ + C := by
            intro n
            have hinner : ⟪r (φ₃ n) - b n, w' j'⟫ = lam' j' n := by
              rw [hr_eq n, add_sub_cancel_right, sum_inner]
              rw [Finset.sum_eq_single j']
              · rw [inner_smul_left, RCLike.conj_to_real, hw'_orth j' j']
                simp
              · intro k _ hkj
                simp [inner_smul_left, hw'_orth k j', hkj]
              · intro h; exact (h (Finset.mem_univ j')).elim
            have h1 : |lam' j' n| ≤ ‖r (φ₃ n) - b n‖ * ‖w' j'‖ := by
              rw [← hinner]
              exact abs_real_inner_le_norm _ _
            have hwn : ‖w' j'‖ = 1 := by
              have hsq : ‖w' j'‖ ^ 2 = 1 := by
                rw [← real_inner_self_eq_norm_sq, hw'_orth j' j']
                simp
              nlinarith [norm_nonneg (w' j')]
            rw [hwn, mul_one] at h1
            exact h1.trans ((norm_sub_le _ _).trans (add_le_add le_rfl (hb_bdd n)))
          have htop : Tendsto (fun n => α (φ₃ n)) atTop atTop :=
            hα_top.comp hφ₃_mono.tendsto_atTop
          have h1 : Tendsto (fun n => ‖r (φ₃ n)‖ / α (φ₃ n)) atTop (nhds 0) :=
            hr_div_α.comp hφ₃_mono.tendsto_atTop
          have h2 : Tendsto (fun n => C / α (φ₃ n)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop htop
          have hsum : Tendsto (fun n => (‖r (φ₃ n)‖ + C) / α (φ₃ n)) atTop (nhds 0) := by
            simpa [add_div] using h1.add h2
          refine squeeze_zero_norm' ?_ hsum
          filter_upwards [htop.eventually (eventually_gt_atTop 0)] with n hn
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hn]
          exact div_le_div_of_nonneg_right (hbound n) hn.le
        · refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun j' h => ?_) j
          exact hlam'_ratio i' j' (Fin.succ_lt_succ_iff.mp h)
      · intro n
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
        have h := hr_eq n
        simp only [r] at h
        rw [add_assoc, ← h, add_sub_cancel]

private theorem exists_orthonormal_flag (u : ℕ → S → ℝ)
    (htop : Tendsto (fun n => ‖WithLp.toLp 2 (u n)‖) atTop atTop) :
    ∃ (m : ℕ) (φ : ℕ → ℕ) (w : Fin (m + 1) → S → ℝ) (lam : Fin (m + 1) → ℕ → ℝ)
      (b : ℕ → S → ℝ) (C : ℝ),
      StrictMono φ ∧ w 0 ≠ 0 ∧
      (∀ i, Tendsto (lam i) atTop atTop) ∧
      (∀ i j : Fin (m + 1), i < j → Tendsto (fun n => lam j n / lam i n) atTop (nhds 0)) ∧
      (∀ n, ‖WithLp.toLp 2 (b n)‖ ≤ C) ∧
      (∀ n, u (φ n) = (∑ i : Fin (m + 1), lam i n • w i) + b n) := by
  let v : ℕ → EuclideanSpace ℝ S := fun n => WithLp.toLp 2 (u n)
  obtain ⟨m, φ, w, lam, b, C, hφ, -, hw_orth, hlam_top, hlam_ratio, hb_bdd, hv_eq⟩ :=
    exists_orthonormal_flag_aux (Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ S)))
      ⊤ le_rfl v (fun _ => Submodule.mem_top)
  cases m with
  | zero =>
    exfalso
    have hle : ∀ n, ‖v (φ n)‖ ≤ C := fun n => by
      have h := hv_eq n
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
      rw [h]
      exact hb_bdd n
    obtain ⟨n, hn⟩ := ((htop.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop C)).exists
    dsimp only [Function.comp_apply] at hn
    have hle' : ‖WithLp.toLp 2 (u (φ n))‖ ≤ C := hle n
    linarith
  | succ m =>
    refine ⟨m, φ, fun i => WithLp.ofLp (w i), lam, fun n => WithLp.ofLp (b n), C, hφ, ?_,
      hlam_top, hlam_ratio, hb_bdd, ?_⟩
    · intro h0
      have hw0 : w 0 = 0 := by ext s; exact congrFun h0 s
      have h1 : ⟪w 0, w 0⟫ = 1 := by simpa using hw_orth 0 0
      simp [hw0] at h1
    · intro n
      ext s
      have h := congrArg (fun z : EuclideanSpace ℝ S => WithLp.ofLp z s) (hv_eq n)
      simpa [v] using h

/-! ### Section 3: Conservation direction exclusion and master flag negativity -/

private theorem dotProduct_eq_zero_of_mem_stoichiometricSubspace {N : RealExponentNetwork S ρ}
    {w : S → ℝ} (hw : ∀ r, w ⬝ᵥ N.reactionVector r = 0) {v : S → ℝ}
    (hv : v ∈ N.stoichiometricSubspace) : w ⬝ᵥ v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩
    exact hw r
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

private theorem exists_reactionVector_dot_ne_zero {N : RealExponentNetwork S ρ}
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) {x : ℕ → S → ℝ}
    (hx_pos : ∀ n s, 0 < x n s) (hx_sub : ∀ n, x n - x₀ ∈ N.stoichiometricSubspace)
    {m : ℕ} {w : Fin (m + 1) → S → ℝ} (hw0 : w 0 ≠ 0)
    {lam : Fin (m + 1) → ℕ → ℝ} (hlam0 : Tendsto (lam 0) atTop atTop)
    (hlam_ratio : ∀ i : Fin (m + 1), 0 < i →
      Tendsto (fun n => lam i n / lam 0 n) atTop (nhds 0))
    {b : ℕ → S → ℝ} {C : ℝ} (hb : ∀ n, ‖WithLp.toLp 2 (b n)‖ ≤ C)
    (hu : ∀ n, (fun s => Real.log (x n s)) = (∑ i : Fin (m + 1), lam i n • w i) + b n) :
    ∃ r, w 0 ⬝ᵥ N.reactionVector r ≠ 0 := by
  by_contra horth
  push Not at horth
  have hconst : ∀ n, w 0 ⬝ᵥ x n = w 0 ⬝ᵥ x₀ := fun n => by
    have h0 := dotProduct_eq_zero_of_mem_stoichiometricSubspace horth (hx_sub n)
    rw [dotProduct_sub] at h0
    linarith
  have hcoord : ∀ s, Tendsto (fun n => Real.log (x n s) / lam 0 n) atTop (nhds (w 0 s)) := by
    intro s
    have hsum : Tendsto (fun n => w 0 s +
        ∑ i : Fin m, (lam i.succ n / lam 0 n) * w i.succ s + b n s / lam 0 n)
        atTop (nhds (w 0 s + ∑ _i : Fin m, (0 : ℝ) * w _i.succ s + 0)) := by
      refine (tendsto_const_nhds.add ?_).add ?_
      · exact tendsto_finsetSum _ fun i _ =>
          (hlam_ratio i.succ (Fin.succ_pos i)).mul_const _
      · have hb_s : ∀ n, |b n s| ≤ C := fun n => by
          have h1 : ‖b n s‖ ≤ ‖WithLp.toLp 2 (b n)‖ := PiLp.norm_apply_le (WithLp.toLp 2 (b n)) s
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (hb n)
        refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hlam0)
        filter_upwards [hlam0.eventually (eventually_gt_atTop 0)] with n hn
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hn]
        exact div_le_div_of_nonneg_right (hb_s n) hn.le
    simp only [zero_mul, Finset.sum_const_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hlam0.eventually (eventually_gt_atTop 0)] with n hn
    have h := congrFun (hu n) s
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ] at h
    rw [h]
    have hne := hn.ne'
    rw [add_div, add_div, mul_div_cancel_left₀ _ hne, Finset.sum_div]
    simp only [mul_div_right_comm]
  have hterm_pos : ∀ s, 0 < w 0 s → Tendsto (fun n => w 0 s * x n s) atTop atTop := by
    intro s hs
    have hlog_top : Tendsto (fun n => Real.log (x n s)) atTop atTop := by
      have h1 := Filter.Tendsto.pos_mul_atTop hs (hcoord s) hlam0
      refine h1.congr' ?_
      filter_upwards [hlam0.eventually (eventually_gt_atTop 0)] with n hn
      exact div_mul_cancel₀ _ hn.ne'
    have hx_top : Tendsto (fun n => x n s) atTop atTop :=
      (Real.tendsto_exp_atTop.comp hlog_top).congr fun n => Real.exp_log (hx_pos n s)
    exact Filter.Tendsto.const_mul_atTop hs hx_top
  have hterm_neg : ∀ s, w 0 s < 0 → Tendsto (fun n => w 0 s * x n s) atTop (nhds 0) := by
    intro s hs
    have hneg : Tendsto (fun n => -Real.log (x n s) / lam 0 n) atTop (nhds (-w 0 s)) := by
      simpa [neg_div] using (hcoord s).neg
    have hneg_top : Tendsto (fun n => -Real.log (x n s)) atTop atTop := by
      have h1 := Filter.Tendsto.pos_mul_atTop (neg_pos.mpr hs) hneg hlam0
      refine h1.congr' ?_
      filter_upwards [hlam0.eventually (eventually_gt_atTop 0)] with n hn
      exact div_mul_cancel₀ _ hn.ne'
    have hlog_bot : Tendsto (fun n => Real.log (x n s)) atTop atBot :=
      tendsto_neg_atTop_iff.mp hneg_top
    have hx_zero : Tendsto (fun n => x n s) atTop (nhds 0) :=
      (Real.tendsto_exp_atBot.comp hlog_bot).congr fun n => Real.exp_log (hx_pos n s)
    simpa using hx_zero.const_mul (w 0 s)
  by_cases hex_pos : ∃ s₀, 0 < w 0 s₀
  · obtain ⟨s₀, hs₀⟩ := hex_pos
    have hneg_sum : Tendsto (fun n => ∑ s ∈ Finset.univ.filter (fun s => w 0 s < 0),
        w 0 s * x n s) atTop (nhds 0) := by
      simpa using tendsto_finsetSum _ fun s hs => hterm_neg s (Finset.mem_filter.mp hs).2
    have hge : ∀ n, w 0 s₀ * x n s₀ +
        ∑ s ∈ Finset.univ.filter (fun s => w 0 s < 0), w 0 s * x n s ≤ w 0 ⬝ᵥ x n := by
      intro n
      have hsplit : w 0 ⬝ᵥ x n =
          (∑ s ∈ Finset.univ.filter (fun s => 0 ≤ w 0 s), w 0 s * x n s) +
          (∑ s ∈ Finset.univ.filter (fun s => w 0 s < 0), w 0 s * x n s) := by
        rw [dotProduct]
        simpa [not_le] using (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun s => 0 ≤ w 0 s) (fun s => w 0 s * x n s)).symm
      rw [hsplit]
      gcongr
      exact Finset.single_le_sum (fun s hs =>
        mul_nonneg (Finset.mem_filter.mp hs).2 (hx_pos n s).le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀.le⟩)
    have hlb_top : Tendsto (fun n => w 0 s₀ * x n s₀ +
        ∑ s ∈ Finset.univ.filter (fun s => w 0 s < 0), w 0 s * x n s) atTop atTop :=
      Filter.Tendsto.atTop_add (hterm_pos s₀ hs₀) hneg_sum
    have hdot_top : Tendsto (fun n => w 0 ⬝ᵥ x n) atTop atTop :=
      tendsto_atTop_mono hge hlb_top
    obtain ⟨n, hn⟩ := (hdot_top.eventually (eventually_gt_atTop (w 0 ⬝ᵥ x₀))).exists
    linarith [hconst n]
  · push Not at hex_pos
    have hex_neg : ∃ s₀, w 0 s₀ < 0 := by
      by_contra hno
      push Not at hno
      apply hw0
      ext s
      exact le_antisymm (hex_pos s) (hno s)
    obtain ⟨s₀, hs₀⟩ := hex_neg
    have hdot_zero : Tendsto (fun n => w 0 ⬝ᵥ x n) atTop (nhds 0) := by
      have hsum : Tendsto (fun n => ∑ s : S, w 0 s * x n s) atTop (nhds (∑ _s : S, (0 : ℝ))) := by
        refine tendsto_finsetSum _ fun s _ => ?_
        rcases lt_or_eq_of_le (hex_pos s) with hlt | heq
        · exact hterm_neg s hlt
        · simp [heq]
      simpa [dotProduct] using hsum
    have hconst_tend : Tendsto (fun n => w 0 ⬝ᵥ x n) atTop (nhds (w 0 ⬝ᵥ x₀)) := by
      simp [hconst]
    have hzero_eq : w 0 ⬝ᵥ x₀ = 0 := tendsto_nhds_unique hconst_tend hdot_zero
    have hlt_zero : w 0 ⬝ᵥ x₀ < 0 := by
      classical
      have h1 : w 0 ⬝ᵥ x₀ ≤ w 0 s₀ * x₀ s₀ := by
        rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
        have hnp : ∑ s ∈ Finset.univ.erase s₀, w 0 s * x₀ s ≤ 0 :=
          Finset.sum_nonpos fun s _ => mul_nonpos_of_nonpos_of_nonneg (hex_pos s) (hx₀ s).le
        linarith
      exact lt_of_le_of_lt h1 (mul_neg_of_neg_of_pos hs₀ (hx₀ s₀))
    linarith

private def polyWeight {m : ℕ} (w : Fin (m + 1) → S → ℝ) (j : Fin (m + 1)) (ε : ℝ) : S → ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ j), ε ^ i.val • w i

private theorem polyWeight_dotProduct {m : ℕ} (w : Fin (m + 1) → S → ℝ) (j : Fin (m + 1))
    (ε : ℝ) (v : S → ℝ) :
    polyWeight w j ε ⬝ᵥ v = ∑ i ∈ Finset.univ.filter (· ≤ j), ε ^ i.val * (w i ⬝ᵥ v) := by
  simp only [polyWeight, sum_dotProduct, smul_dotProduct, smul_eq_mul]

private theorem polyWeight_eq_zero_of_forall_zero {m : ℕ} (w : Fin (m + 1) → S → ℝ)
    (j : Fin (m + 1)) (ε : ℝ) (v : S → ℝ) (h : ∀ i ≤ j, w i ⬝ᵥ v = 0) :
    polyWeight w j ε ⬝ᵥ v = 0 := by
  rw [polyWeight_dotProduct]
  exact Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_filter.mp hi).2, mul_zero]

private theorem eventually_polyWeight_pos {m : ℕ} (w : Fin (m + 1) → S → ℝ)
    (j i₀ : Fin (m + 1)) (v : S → ℝ) (hi₀_le : i₀ ≤ j)
    (hbefore : ∀ i < i₀, w i ⬝ᵥ v = 0) (hpos : 0 < w i₀ ⬝ᵥ v) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 0 < polyWeight w j ε ⬝ᵥ v := by
  have htail : Tendsto (fun ε : ℝ =>
      ∑ i ∈ Finset.univ.filter (fun i => i₀ < i ∧ i ≤ j),
        ε ^ (i.val - i₀.val) * (w i ⬝ᵥ v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsum : Tendsto (fun ε : ℝ =>
        ∑ i ∈ Finset.univ.filter (fun i => i₀ < i ∧ i ≤ j),
          ε ^ (i.val - i₀.val) * (w i ⬝ᵥ v)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ _i ∈ Finset.univ.filter (fun i => i₀ < i ∧ i ≤ j), (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun i hi => ?_
      have hgt : i₀.val < i.val := (Finset.mem_filter.mp hi).2.1
      have hne : i.val - i₀.val ≠ 0 := Nat.sub_ne_zero_of_lt hgt
      have hp : Tendsto (fun ε : ℝ => ε ^ (i.val - i₀.val)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (0 ^ (i.val - i₀.val))) :=
        (continuous_pow (i.val - i₀.val)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [zero_pow hne] at hp
      simpa using hp.mul_const (w i ⬝ᵥ v)
    simpa using hsum
  have hgt_ev := htail.eventually (eventually_gt_nhds (neg_lt_zero.mpr hpos))
  filter_upwards [self_mem_nhdsWithin, hgt_ev] with ε hε_pos htail_gt
  rw [polyWeight_dotProduct]
  have hsplit : ∑ i ∈ Finset.univ.filter (· ≤ j), ε ^ i.val * (w i ⬝ᵥ v) =
      ε ^ i₀.val * (w i₀ ⬝ᵥ v +
        ∑ i ∈ Finset.univ.filter (fun i => i₀ < i ∧ i ≤ j),
          ε ^ (i.val - i₀.val) * (w i ⬝ᵥ v)) := by
    rw [mul_add, Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.univ.filter (· ≤ j), ε ^ i.val * (w i ⬝ᵥ v) =
        ∑ i ∈ Finset.univ.filter (fun i => i₀ ≤ i ∧ i ≤ j), ε ^ i.val * (w i ⬝ᵥ v) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
      · intro i hi hni
        have hlt : i < i₀ := by
          by_contra hge
          exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge,
            (Finset.mem_filter.mp hi).2⟩)
        rw [hbefore i hlt, mul_zero]
    rw [h1]
    have hmem : i₀ ∈ Finset.univ.filter (fun i => i₀ ≤ i ∧ i ≤ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, le_rfl, hi₀_le⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    have herase : (Finset.univ.filter (fun i => i₀ ≤ i ∧ i ≤ j)).erase i₀ =
        Finset.univ.filter (fun i => i₀ < i ∧ i ≤ j) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hle, hj⟩; exact ⟨lt_of_le_of_ne hle (Ne.symm hne), hj⟩
      · rintro ⟨hlt, hj⟩; exact ⟨ne_of_gt hlt, hlt.le, hj⟩
    rw [herase]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i₀.val ≤ i.val := (Finset.mem_filter.mp hi).2.1.le
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  rw [hsplit]
  exact mul_pos (pow_pos hε_pos i₀.val) (by linarith)

private theorem eventually_polyWeight_neg {m : ℕ} (w : Fin (m + 1) → S → ℝ)
    (j i₀ : Fin (m + 1)) (v : S → ℝ) (hi₀_le : i₀ ≤ j)
    (hbefore : ∀ i < i₀, w i ⬝ᵥ v = 0) (hneg : w i₀ ⬝ᵥ v < 0) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), polyWeight w j ε ⬝ᵥ v < 0 := by
  have h := eventually_polyWeight_pos w j i₀ (-v) hi₀_le
    (fun i hi => by simp [hbefore i hi]) (by simpa using neg_pos.mpr hneg)
  filter_upwards [h] with ε hε
  simpa using hε

private theorem exists_first_nonzero_le {m : ℕ} (P : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    (hex : ∃ i ≤ j, P i ≠ 0) :
    ∃ i₀ ≤ j, (∀ i < i₀, P i = 0) ∧ P i₀ ≠ 0 := by
  let s : Finset (Fin (m + 1)) := Finset.univ.filter fun i => i ≤ j ∧ P i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hij, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, hi⟩⟩
  let i₀ := s.min' hs
  have hi₀_mem : i₀ ∈ s := Finset.min'_mem s hs
  have hi₀_spec := (Finset.mem_filter.mp hi₀_mem).2
  refine ⟨i₀, hi₀_spec.1, fun i hi => ?_, hi₀_spec.2⟩
  by_contra hne
  have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.le.trans hi₀_spec.1, hne⟩
  exact not_lt_of_ge (Finset.min'_le s i hi_mem) hi

private theorem flag_linear_asymptotic {m : ℕ} {w : Fin (m + 1) → S → ℝ}
    {lam : Fin (m + 1) → ℕ → ℝ} (hlam_top : ∀ i, Tendsto (lam i) atTop atTop)
    (hlam_ratio : ∀ i j : Fin (m + 1), i < j →
      Tendsto (fun n => lam j n / lam i n) atTop (nhds 0))
    {b : ℕ → S → ℝ} {C : ℝ} (hb : ∀ n, ‖WithLp.toLp 2 (b n)‖ ≤ C)
    {z : ℕ → S → ℝ} (hz : ∀ n, z n = (∑ i : Fin (m + 1), lam i n • w i) + b n)
    (v : S → ℝ) (j : Fin (m + 1)) (hbefore : ∀ i < j, w i ⬝ᵥ v = 0) :
    Tendsto (fun n => (z n ⬝ᵥ v) / lam j n) atTop (nhds (w j ⬝ᵥ v)) := by
  have htail : Tendsto (fun n =>
      ∑ i ∈ Finset.univ.filter (j < ·), (lam i n / lam j n) * (w i ⬝ᵥ v))
      atTop (nhds 0) := by
    have hsum : Tendsto (fun n =>
        ∑ i ∈ Finset.univ.filter (j < ·), (lam i n / lam j n) * (w i ⬝ᵥ v))
        atTop (nhds (∑ _i ∈ Finset.univ.filter (j < ·), (0 : ℝ))) :=
      tendsto_finsetSum _ fun i hi => by
        simpa using (hlam_ratio j i (Finset.mem_filter.mp hi).2).mul_const (w i ⬝ᵥ v)
    simpa using hsum
  have hb_zero : Tendsto (fun n => (b n ⬝ᵥ v) / lam j n) atTop (nhds 0) := by
    have hbd : ∀ n, |b n ⬝ᵥ v| ≤ C * ‖WithLp.toLp 2 v‖ := fun n => by
      have h1 : b n ⬝ᵥ v = ⟪WithLp.toLp 2 (b n), WithLp.toLp 2 v⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct_comm]
      rw [h1]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := C * ‖WithLp.toLp 2 v‖)).div_atTop (hlam_top j))
    filter_upwards [(hlam_top j).eventually (eventually_gt_atTop 0)] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right (hbd n) hn.le
  have htotal : Tendsto (fun n => w j ⬝ᵥ v +
      (∑ i ∈ Finset.univ.filter (j < ·), (lam i n / lam j n) * (w i ⬝ᵥ v)) +
      (b n ⬝ᵥ v) / lam j n) atTop (nhds (w j ⬝ᵥ v + 0 + 0)) :=
    (tendsto_const_nhds.add htail).add hb_zero
  simp only [add_zero] at htotal
  refine htotal.congr' ?_
  filter_upwards [(hlam_top j).eventually (eventually_gt_atTop 0)] with n hn
  rw [hz n, add_dotProduct, sum_dotProduct, add_div]
  congr 1
  have hsum : (∑ i : Fin (m + 1), (lam i n • w i) ⬝ᵥ v) =
      lam j n * (w j ⬝ᵥ v) +
      ∑ i ∈ Finset.univ.filter (j < ·), lam i n * (w i ⬝ᵥ v) := by
    simp only [smul_dotProduct, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    refine (Finset.sum_subset ?_ ?_).symm
    · intro i hi
      exact Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hi).2, Finset.mem_univ i⟩
    · intro i hi hni
      have hlt : i < j := by
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        rcases lt_trichotomy i j with h | h | h
        · exact h
        · exact (hne h).elim
        · exact (hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)).elim
      rw [hbefore i hlt, mul_zero]
  rw [hsum, add_div, mul_div_cancel_left₀ _ hn.ne', Finset.sum_div]
  simp only [mul_div_right_comm]

private theorem dotProduct_massActionField_eq_sum [Fintype ρ] {N : RealExponentNetwork S ρ}
    (k : ρ → ℝ) {x : S → ℝ} (hx : ∀ s, 0 < x s) (u_tilde : S → ℝ) :
    u_tilde ⬝ᵥ N.massActionField k x =
      ∑ r, k r * Real.exp ((fun s => Real.log (x s)) ⬝ᵥ N.src r) *
        (u_tilde ⬝ᵥ N.reactionVector r) := by
  rw [RealExponentNetwork.massActionField, dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  congr 1
  congr 1
  rw [dotProduct, Real.exp_sum]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Real.rpow_def_of_pos (hx s)]

private theorem master_flag_negativity [Fintype ρ] {N : RealExponentNetwork S ρ}
    (hse : IsStronglyEndotactic N) {lo hi : ρ → ℝ}
    (hlo : ∀ r, 0 < lo r ∧ lo r ≤ hi r) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s)
    {x : ℕ → S → ℝ} (hx_pos : ∀ n s, 0 < x n s)
    (hx_sub : ∀ n, x n - x₀ ∈ N.stoichiometricSubspace)
    {k : ℕ → ρ → ℝ} (hk : ∀ n r, lo r ≤ k n r ∧ k n r ≤ hi r)
    {u_tilde : ℕ → S → ℝ}
    (htop : Tendsto (fun n => ‖WithLp.toLp 2 (fun s => Real.log (x n s))‖) atTop atTop)
    {Cdiff : ℝ}
    (hdiff : ∀ n, ‖WithLp.toLp 2 (u_tilde n - fun s => Real.log (x n s))‖ ≤ Cdiff) :
    ∃ n, u_tilde n ⬝ᵥ N.massActionField (k n) (x n) < 0 := by
  classical
  obtain ⟨m, φ, w, lam, b, Cb, hφ_mono, hw0, hlam_top, hlam_ratio, hb_bdd, hu_eq⟩ :=
    exists_orthonormal_flag (fun n s => Real.log (x n s)) htop
  let b_tilde : ℕ → S → ℝ := fun n => b n + (u_tilde (φ n) - fun s => Real.log (x (φ n) s))
  have hb_tilde_bdd : ∀ n, ‖WithLp.toLp 2 (b_tilde n)‖ ≤ Cb + Cdiff := fun n => by
    have heq : WithLp.toLp 2 (b_tilde n) = WithLp.toLp 2 (b n) +
        WithLp.toLp 2 (u_tilde (φ n) - fun s => Real.log (x (φ n) s)) := rfl
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hb_bdd n) (hdiff (φ n)))
  have hu_tilde_eq : ∀ n, u_tilde (φ n) = (∑ i : Fin (m + 1), lam i n • w i) + b_tilde n :=
    fun n => by
      ext s
      have h := congrFun (hu_eq n) s
      simp only [b_tilde, Pi.add_apply, Pi.sub_apply] at h ⊢
      linarith
  have hnot_orth : ∃ r, w 0 ⬝ᵥ N.reactionVector r ≠ 0 :=
    exists_reactionVector_dot_ne_zero hx₀ (fun n s => hx_pos (φ n) s)
      (fun n => hx_sub (φ n)) hw0 (hlam_top 0) (fun i hi => hlam_ratio 0 i hi) hb_bdd hu_eq
  have hε_rv : ∀ j : Fin (m + 1), ∀ r : ρ, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      (∀ i₀ ≤ j, (∀ i < i₀, w i ⬝ᵥ N.reactionVector r = 0) →
        (0 < w i₀ ⬝ᵥ N.reactionVector r → 0 < polyWeight w j ε ⬝ᵥ N.reactionVector r) ∧
        (w i₀ ⬝ᵥ N.reactionVector r < 0 → polyWeight w j ε ⬝ᵥ N.reactionVector r < 0)) := by
    intro j r
    rw [Filter.eventually_all]
    intro i₀
    by_cases hcond : i₀ ≤ j ∧ (∀ i < i₀, w i ⬝ᵥ N.reactionVector r = 0)
    · rcases lt_trichotomy (w i₀ ⬝ᵥ N.reactionVector r) 0 with hneg | hzero | hpos
      · filter_upwards [eventually_polyWeight_neg w j i₀ (N.reactionVector r)
          hcond.1 hcond.2 hneg] with ε hε _ _
        exact ⟨fun h => (lt_asymm hneg h).elim, fun _ => hε⟩
      · exact Eventually.of_forall fun _ _ _ => ⟨fun h => by linarith, fun h => by linarith⟩
      · filter_upwards [eventually_polyWeight_pos w j i₀ (N.reactionVector r)
          hcond.1 hcond.2 hpos] with ε hε _ _
        exact ⟨fun _ => hε, fun h => (lt_asymm hpos h).elim⟩
    · exact Eventually.of_forall fun _ h1 h2 => (hcond ⟨h1, h2⟩).elim
  have hε_src : ∀ j : Fin (m + 1), ∀ r r' : ρ, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      (∀ i₀ ≤ j, (∀ i < i₀, w i ⬝ᵥ (N.src r - N.src r') = 0) →
        (0 < w i₀ ⬝ᵥ (N.src r - N.src r') →
          0 < polyWeight w j ε ⬝ᵥ (N.src r - N.src r')) ∧
        (w i₀ ⬝ᵥ (N.src r - N.src r') < 0 →
          polyWeight w j ε ⬝ᵥ (N.src r - N.src r') < 0)) := by
    intro j r r'
    rw [Filter.eventually_all]
    intro i₀
    by_cases hcond : i₀ ≤ j ∧ (∀ i < i₀, w i ⬝ᵥ (N.src r - N.src r') = 0)
    · rcases lt_trichotomy (w i₀ ⬝ᵥ (N.src r - N.src r')) 0 with hneg | hzero | hpos
      · filter_upwards [eventually_polyWeight_neg w j i₀ (N.src r - N.src r')
          hcond.1 hcond.2 hneg] with ε hε _ _
        exact ⟨fun h => (lt_asymm hneg h).elim, fun _ => hε⟩
      · exact Eventually.of_forall fun _ _ _ => ⟨fun h => by linarith, fun h => by linarith⟩
      · filter_upwards [eventually_polyWeight_pos w j i₀ (N.src r - N.src r')
          hcond.1 hcond.2 hpos] with ε hε _ _
        exact ⟨fun _ => hε, fun h => (lt_asymm hpos h).elim⟩
    · exact Eventually.of_forall fun _ h1 h2 => (hcond ⟨h1, h2⟩).elim
  have hε_all : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      (∀ j r i₀, i₀ ≤ j → (∀ i < i₀, w i ⬝ᵥ N.reactionVector r = 0) →
        (0 < w i₀ ⬝ᵥ N.reactionVector r → 0 < polyWeight w j ε ⬝ᵥ N.reactionVector r) ∧
        (w i₀ ⬝ᵥ N.reactionVector r < 0 → polyWeight w j ε ⬝ᵥ N.reactionVector r < 0)) ∧
      (∀ j r r' i₀, i₀ ≤ j → (∀ i < i₀, w i ⬝ᵥ (N.src r - N.src r') = 0) →
        (0 < w i₀ ⬝ᵥ (N.src r - N.src r') →
          0 < polyWeight w j ε ⬝ᵥ (N.src r - N.src r')) ∧
        (w i₀ ⬝ᵥ (N.src r - N.src r') < 0 →
          polyWeight w j ε ⬝ᵥ (N.src r - N.src r') < 0)) := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all]
      intro j
      rw [Filter.eventually_all]
      exact hε_rv j
    · rw [Filter.eventually_all]
      intro j
      rw [Filter.eventually_all]
      intro r
      rw [Filter.eventually_all]
      exact hε_src j r
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  obtain ⟨ε, hε_rv_spec, hε_src_spec⟩ := hε_all.exists
  let jlast : Fin (m + 1) := Fin.last m
  let wfull : S → ℝ := polyWeight w jlast ε
  have hwfull_ess : ∃ r, wfull ⬝ᵥ N.reactionVector r ≠ 0 := by
    obtain ⟨r₀, hr₀⟩ := hnot_orth
    refine ⟨r₀, ?_⟩
    rcases lt_or_gt_of_ne hr₀ with hneg | hpos
    · exact ne_of_lt ((hε_rv_spec jlast r₀ 0 (Fin.zero_le _)
        (fun i hi => (Fin.not_lt_zero i hi).elim)).2 hneg)
    · exact ne_of_gt ((hε_rv_spec jlast r₀ 0 (Fin.zero_le _)
        (fun i hi => (Fin.not_lt_zero i hi).elim)).1 hpos)
  obtain ⟨rstar, hrstar_neg, hrstar_max⟩ := hse.2 wfull hwfull_ess
  have hrstar_ex : ∃ i ≤ jlast, w i ⬝ᵥ N.reactionVector rstar ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := polyWeight_eq_zero_of_forall_zero w jlast ε (N.reactionVector rstar) hall
    linarith
  obtain ⟨jstar, -, hjstar_bef, hjstar_ne⟩ :=
    exists_first_nonzero_le (fun i => w i ⬝ᵥ N.reactionVector rstar) jlast hrstar_ex
  have hjstar_neg : w jstar ⬝ᵥ N.reactionVector rstar < 0 := by
    rcases lt_or_gt_of_ne hjstar_ne with hneg | hpos
    · exact hneg
    · have := (hε_rv_spec jlast rstar jstar (Fin.le_last _) hjstar_bef).1 hpos
      linarith
  let cstar : ℝ := -(w jstar ⬝ᵥ N.reactionVector rstar)
  have hcstar : 0 < cstar := neg_pos.mpr hjstar_neg
  have hlo_rstar : 0 < lo rstar := (hlo rstar).1
  let term : ρ → ℕ → ℝ := fun r n =>
    k (φ n) r * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) *
      (u_tilde (φ n) ⬝ᵥ N.reactionVector r)
  let D : ℕ → ℝ := fun n =>
    (lo rstar * cstar / 2) * lam jstar n *
      Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar)
  have hD_pos : ∀ᶠ n in atTop, 0 < D n := by
    filter_upwards [(hlam_top jstar).eventually (eventually_gt_atTop 0)] with n hlam
    exact mul_pos (mul_pos (by positivity) hlam) (Real.exp_pos _)
  have hterm_rstar : ∀ᶠ n in atTop, term rstar n ≤ -D n := by
    have hlim := flag_linear_asymptotic hlam_top hlam_ratio hb_tilde_bdd hu_tilde_eq
      (N.reactionVector rstar) jstar hjstar_bef
    have hlt : w jstar ⬝ᵥ N.reactionVector rstar < -(cstar / 2) := by
      simp only [cstar]; linarith
    filter_upwards [hlim.eventually (eventually_lt_nhds hlt),
      (hlam_top jstar).eventually (eventually_gt_atTop 0)] with n hratio hlam
    have hudot : u_tilde (φ n) ⬝ᵥ N.reactionVector rstar ≤ -(cstar / 2) * lam jstar n := by
      have h1 := mul_le_mul_of_nonneg_right hratio.le hlam.le
      rwa [div_mul_cancel₀ _ hlam.ne'] at h1
    have hexp_pos : 0 < Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) :=
      Real.exp_pos _
    have hk_ge : lo rstar ≤ k (φ n) rstar := (hk (φ n) rstar).1
    have hlo_pos : 0 < lo rstar := (hlo rstar).1
    have h1 : k (φ n) rstar * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) *
        (u_tilde (φ n) ⬝ᵥ N.reactionVector rstar) ≤
        k (φ n) rstar * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) *
          (-(cstar / 2) * lam jstar n) :=
      mul_le_mul_of_nonneg_left hudot (mul_nonneg (hlo_pos.le.trans hk_ge) hexp_pos.le)
    have h2 : k (φ n) rstar * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) *
        (-(cstar / 2) * lam jstar n) ≤
        lo rstar * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) *
          (-(cstar / 2) * lam jstar n) := by
      have hpos_fac : 0 ≤ Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) *
          ((cstar / 2) * lam jstar n) := by positivity
      nlinarith
    have heq : lo rstar * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) *
        (-(cstar / 2) * lam jstar n) = -D n := by
      simp only [D]; ring
    exact h1.trans (h2.trans heq.le)
  let δ : ℝ := 1 / ((Fintype.card ρ : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hterm_other : ∀ r : ρ, ∀ᶠ n in atTop, term r n ≤ δ * D n := by
    intro r
    by_cases hall_zero : ∀ i : Fin (m + 1), w i ⬝ᵥ N.reactionVector r = 0
    · have hdrift_bdd : ∀ n, |u_tilde (φ n) ⬝ᵥ N.reactionVector r| ≤
          (Cb + Cdiff) * ‖WithLp.toLp 2 (N.reactionVector r)‖ := fun n => by
        rw [hu_tilde_eq n, add_dotProduct, sum_dotProduct]
        have hsum0 : ∑ i : Fin (m + 1), (lam i n • w i) ⬝ᵥ N.reactionVector r = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, hall_zero i, smul_zero]
        rw [hsum0, zero_add]
        have h1 : b_tilde n ⬝ᵥ N.reactionVector r =
            ⟪WithLp.toLp 2 (b_tilde n), WithLp.toLp 2 (N.reactionVector r)⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct_comm]
        rw [h1]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hb_tilde_bdd n) (norm_nonneg _))
      have hexp_bdd : ∃ M : ℝ, ∀ᶠ n in atTop,
          (fun s => Real.log (x (φ n) s)) ⬝ᵥ (N.src r - N.src rstar) ≤ M := by
        by_cases hsrc_zero : ∀ i : Fin (m + 1), w i ⬝ᵥ (N.src r - N.src rstar) = 0
        · refine ⟨Cb * ‖WithLp.toLp 2 (N.src r - N.src rstar)‖,
            Eventually.of_forall fun n => ?_⟩
          rw [hu_eq n, add_dotProduct, sum_dotProduct]
          have hsum0 : ∑ i : Fin (m + 1), (lam i n • w i) ⬝ᵥ (N.src r - N.src rstar) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, hsrc_zero i, smul_zero]
          rw [hsum0, zero_add]
          have h1 : b n ⬝ᵥ (N.src r - N.src rstar) =
              ⟪WithLp.toLp 2 (b n), WithLp.toLp 2 (N.src r - N.src rstar)⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct_comm]
          rw [h1]
          exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hb_bdd n) (norm_nonneg _)))
        · push Not at hsrc_zero
          obtain ⟨i, hi⟩ := hsrc_zero
          obtain ⟨i₀, -, hi₀_bef, hi₀_ne⟩ := exists_first_nonzero_le
            (fun i => w i ⬝ᵥ (N.src r - N.src rstar)) jlast ⟨i, Fin.le_last i, hi⟩
          have hi₀_neg : w i₀ ⬝ᵥ (N.src r - N.src rstar) < 0 := by
            rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
            · exact hneg
            · have hgt := (hε_src_spec jlast r rstar i₀ (Fin.le_last _) hi₀_bef).1 hpos
              have hle := hrstar_max r
              rw [dotProduct_sub] at hgt
              linarith
          have hlim := flag_linear_asymptotic hlam_top hlam_ratio hb_bdd hu_eq
            (N.src r - N.src rstar) i₀ hi₀_bef
          refine ⟨0, ?_⟩
          filter_upwards [hlim.eventually (eventually_lt_nhds hi₀_neg),
            (hlam_top i₀).eventually (eventually_gt_atTop 0)] with n hratio hlam
          have h1 := mul_lt_mul_of_pos_right hratio hlam
          rw [div_mul_cancel₀ _ hlam.ne', zero_mul] at h1
          exact h1.le
      obtain ⟨M, hM_ev⟩ := hexp_bdd
      let K : ℝ := hi r * Real.exp M *
        ((Cb + Cdiff) * ‖WithLp.toLp 2 (N.reactionVector r)‖)
      have hK_ev : ∀ᶠ n in atTop, K / ((lo rstar * cstar / 2) * lam jstar n) ≤ δ := by
        have hten : Tendsto (fun n => K / ((lo rstar * cstar / 2) * lam jstar n))
            atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.Tendsto.const_mul_atTop (by positivity) (hlam_top jstar))
        exact hten.eventually (eventually_le_nhds hδ_pos)
      filter_upwards [hM_ev, hK_ev, (hlam_top jstar).eventually (eventually_gt_atTop 0)] with
        n hM hK hlam
      have hratio_exp : Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) ≤
          Real.exp M * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [dotProduct_sub] at hM
        linarith
      have hkr_pos : 0 ≤ k (φ n) r := (hlo r).1.le.trans (hk (φ n) r).1
      have hhi_pos : 0 ≤ hi r := (hlo r).1.le.trans (hlo r).2
      have hcb_nn : 0 ≤ (Cb + Cdiff) * ‖WithLp.toLp 2 (N.reactionVector r)‖ :=
        (abs_nonneg _).trans (hdrift_bdd n)
      have h1 : term r n ≤ hi r * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) *
          ((Cb + Cdiff) * ‖WithLp.toLp 2 (N.reactionVector r)‖) := by
        have ht1 : u_tilde (φ n) ⬝ᵥ N.reactionVector r ≤
            (Cb + Cdiff) * ‖WithLp.toLp 2 (N.reactionVector r)‖ :=
          (le_abs_self _).trans (hdrift_bdd n)
        have ht2 : k (φ n) r * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) ≤
            hi r * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) :=
          mul_le_mul_of_nonneg_right (hk (φ n) r).2 (Real.exp_pos _).le
        calc term r n
            ≤ k (φ n) r * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) *
                ((Cb + Cdiff) * ‖WithLp.toLp 2 (N.reactionVector r)‖) :=
              mul_le_mul_of_nonneg_left ht1 (mul_nonneg hkr_pos (Real.exp_pos _).le)
          _ ≤ hi r * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) *
                ((Cb + Cdiff) * ‖WithLp.toLp 2 (N.reactionVector r)‖) :=
              mul_le_mul_of_nonneg_right ht2 hcb_nn
      have h2 : hi r * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) *
          ((Cb + Cdiff) * ‖WithLp.toLp 2 (N.reactionVector r)‖) ≤
          K * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio_exp hhi_pos) hcb_nn
        simpa [K, mul_assoc, mul_left_comm, mul_comm] using this
      have hden_pos : 0 < (lo rstar * cstar / 2) * lam jstar n :=
        mul_pos (by positivity) hlam
      have h3 : K ≤ δ * ((lo rstar * cstar / 2) * lam jstar n) :=
        (div_le_iff₀ hden_pos).mp hK
      have h4 : K * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) ≤ δ * D n := by
        simpa [D, mul_assoc] using
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      exact h1.trans (h2.trans h4)
    · push Not at hall_zero
      obtain ⟨i, hwi⟩ := hall_zero
      obtain ⟨j, -, hj_bef, hj_ne⟩ := exists_first_nonzero_le
        (fun i => w i ⬝ᵥ N.reactionVector r) jlast ⟨i, Fin.le_last i, hwi⟩
      rcases lt_or_gt_of_ne hj_ne with hj_neg | hj_pos
      · have hlim := flag_linear_asymptotic hlam_top hlam_ratio hb_tilde_bdd hu_tilde_eq
          (N.reactionVector r) j hj_bef
        filter_upwards [hlim.eventually (eventually_lt_nhds (show w j ⬝ᵥ N.reactionVector r < 0
            from hj_neg)), (hlam_top j).eventually (eventually_gt_atTop 0), hD_pos] with
          n hratio hlam hDp
        have hudot : u_tilde (φ n) ⬝ᵥ N.reactionVector r < 0 := by
          have h1 := mul_lt_mul_of_pos_right hratio hlam
          rw [div_mul_cancel₀ _ hlam.ne', zero_mul] at h1
          exact h1
        have hkr_pos : 0 < k (φ n) r := lt_of_lt_of_le (hlo r).1 (hk (φ n) r).1
        have ht_neg : term r n ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hkr_pos.le (Real.exp_pos _).le) hudot.le
        exact ht_neg.trans (mul_nonneg hδ_pos.le hDp.le)
      · let wj : S → ℝ := polyWeight w j ε
        have hwj_pos : 0 < wj ⬝ᵥ N.reactionVector r :=
          (hε_rv_spec j r j le_rfl hj_bef).1 hj_pos
        have hnot_supp : ¬ InSupport N wj r := fun hsupp =>
          lt_asymm hwj_pos (hse.1 wj r (ne_of_gt hwj_pos) hsupp)
        simp only [InSupport, not_forall, not_le] at hnot_supp
        obtain ⟨r', _, hr'_gt⟩ := hnot_supp
        have hr'_le_rstar : wj ⬝ᵥ (N.src r' - N.src rstar) ≤ 0 := by
          by_cases hall : ∀ i ≤ j, w i ⬝ᵥ (N.src r' - N.src rstar) = 0
          · exact (polyWeight_eq_zero_of_forall_zero w j ε _ hall).le
          · push Not at hall
            obtain ⟨i, hi_le, hi_ne⟩ := hall
            obtain ⟨i₀, hi₀_le, hi₀_bef, hi₀_ne⟩ := exists_first_nonzero_le
              (fun i => w i ⬝ᵥ (N.src r' - N.src rstar)) j ⟨i, hi_le, hi_ne⟩
            rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
            · exact ((hε_src_spec j r' rstar i₀ hi₀_le hi₀_bef).2 hneg).le
            · have hfull_pos :=
                (hε_src_spec jlast r' rstar i₀ (Fin.le_last _) hi₀_bef).1 hpos
              have hle := hrstar_max r'
              rw [dotProduct_sub] at hfull_pos
              linarith
        have hsrc_wj_neg : wj ⬝ᵥ (N.src r - N.src rstar) < 0 := by
          have h1 : wj ⬝ᵥ (N.src r - N.src r') < 0 := by
            rw [dotProduct_sub]; linarith
          have h2 : N.src r - N.src rstar =
              (N.src r - N.src r') + (N.src r' - N.src rstar) := by abel
          rw [h2, dotProduct_add]
          linarith
        have hsrc_ex : ∃ i ≤ j, w i ⬝ᵥ (N.src r - N.src rstar) ≠ 0 := by
          by_contra hall
          push Not at hall
          have h0 := polyWeight_eq_zero_of_forall_zero w j ε _ hall
          linarith
        obtain ⟨ℓ, hℓ_le, hℓ_bef, hℓ_ne⟩ := exists_first_nonzero_le
          (fun i => w i ⬝ᵥ (N.src r - N.src rstar)) j hsrc_ex
        have hℓ_neg : w ℓ ⬝ᵥ (N.src r - N.src rstar) < 0 := by
          rcases lt_or_gt_of_ne hℓ_ne with hneg | hpos
          · exact hneg
          · have := (hε_src_spec j r rstar ℓ hℓ_le hℓ_bef).1 hpos
            linarith
        let dr : ℝ := -(w ℓ ⬝ᵥ (N.src r - N.src rstar))
        have hdr : 0 < dr := neg_pos.mpr hℓ_neg
        have hlim_src := flag_linear_asymptotic hlam_top hlam_ratio hb_bdd hu_eq
          (N.src r - N.src rstar) ℓ hℓ_bef
        have hlim_rv := flag_linear_asymptotic hlam_top hlam_ratio hb_tilde_bdd hu_tilde_eq
          (N.reactionVector r) j hj_bef
        have hlam_cmp : ∀ᶠ n in atTop, lam j n ≤ lam ℓ n := by
          rcases eq_or_lt_of_le hℓ_le with rfl | hlt
          · exact Eventually.of_forall fun _ => le_rfl
          · filter_upwards [(hlam_ratio ℓ j hlt).eventually (eventually_le_nhds zero_lt_one),
              (hlam_top ℓ).eventually (eventually_gt_atTop 0)] with n hrat hpos
            have := mul_le_mul_of_nonneg_right hrat hpos.le
            rwa [div_mul_cancel₀ _ hpos.ne', one_mul] at this
        let cr : ℝ := 2 * (w j ⬝ᵥ N.reactionVector r)
        have hcr : 0 < cr := by positivity
        let coeff : ℝ := hi r * cr / (lo rstar * cstar / 2)
        have hdecay : Tendsto (fun n => coeff * lam ℓ n * Real.exp (-(dr / 2) * lam ℓ n))
            atTop (nhds 0) := by
          have h1 : Tendsto (fun t : ℝ => t ^ 1 * Real.exp (-t)) atTop (nhds 0) :=
            Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have h2 := h1.comp (Filter.Tendsto.const_mul_atTop (half_pos hdr) (hlam_top ℓ))
          have h3 := h2.const_mul (coeff * (2 / dr))
          rw [mul_zero] at h3
          refine h3.congr fun n => ?_
          simp only [Function.comp_apply, pow_one, neg_mul]
          field_simp [hdr.ne']
        have hlt_src : w ℓ ⬝ᵥ (N.src r - N.src rstar) < -(dr / 2) := by
          simp only [dr]; linarith
        have hlt_rv : w j ⬝ᵥ N.reactionVector r < cr := by
          simp only [cr]; linarith
        filter_upwards [hlim_src.eventually (eventually_lt_nhds hlt_src),
          hlim_rv.eventually (eventually_lt_nhds hlt_rv),
          hlam_cmp,
          (hlam_top ℓ).eventually (eventually_gt_atTop 0),
          (hlam_top j).eventually (eventually_gt_atTop 0),
          (hlam_top jstar).eventually (eventually_ge_atTop 1),
          hdecay.eventually (eventually_le_nhds hδ_pos)] with
          n hsrc_r hrv_r hj_le_ℓ hlamℓ hlamj hlamstar hdec
        have hdiff_src : (fun s => Real.log (x (φ n) s)) ⬝ᵥ (N.src r - N.src rstar) ≤
            -(dr / 2) * lam ℓ n := by
          have h1 := mul_le_mul_of_nonneg_right hsrc_r.le hlamℓ.le
          rwa [div_mul_cancel₀ _ hlamℓ.ne'] at h1
        have hrv_ub : u_tilde (φ n) ⬝ᵥ N.reactionVector r ≤ cr * lam j n := by
          have h1 := mul_le_mul_of_nonneg_right hrv_r.le hlamj.le
          rwa [div_mul_cancel₀ _ hlamj.ne'] at h1
        have hkr_nn : 0 ≤ k (φ n) r := (hlo r).1.le.trans (hk (φ n) r).1
        have hhi_nn : 0 ≤ hi r := (hlo r).1.le.trans (hlo r).2
        have hexp_bound : Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) ≤
            Real.exp (-(dr / 2) * lam ℓ n) *
              Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [dotProduct_sub] at hdiff_src
          linarith
        have h1 : term r n ≤ hi r *
            (Real.exp (-(dr / 2) * lam ℓ n) *
              Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar)) *
            (cr * lam ℓ n) := by
          have hrv_ub' : u_tilde (φ n) ⬝ᵥ N.reactionVector r ≤ cr * lam ℓ n :=
            hrv_ub.trans (mul_le_mul_of_nonneg_left hj_le_ℓ hcr.le)
          have ht1 : term r n ≤ k (φ n) r *
              Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) * (cr * lam ℓ n) :=
            mul_le_mul_of_nonneg_left hrv_ub' (mul_nonneg hkr_nn (Real.exp_pos _).le)
          have ht2 : k (φ n) r * Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src r) ≤
              hi r * (Real.exp (-(dr / 2) * lam ℓ n) *
                Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar)) :=
            (mul_le_mul_of_nonneg_right (hk (φ n) r).2 (Real.exp_pos _).le).trans
              (mul_le_mul_of_nonneg_left hexp_bound hhi_nn)
          exact ht1.trans (mul_le_mul_of_nonneg_right ht2 (mul_nonneg hcr.le hlamℓ.le))
        have hden_pos : 0 < lo rstar * cstar / 2 := by positivity
        have h2 : hi r * (Real.exp (-(dr / 2) * lam ℓ n) *
            Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar)) * (cr * lam ℓ n) =
            (coeff * lam ℓ n * Real.exp (-(dr / 2) * lam ℓ n)) *
              ((lo rstar * cstar / 2) *
                Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar)) := by
          simp only [coeff]
          field_simp [hden_pos.ne']
        have h3 : (coeff * lam ℓ n * Real.exp (-(dr / 2) * lam ℓ n)) *
            ((lo rstar * cstar / 2) *
              Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar)) ≤
            δ * ((lo rstar * cstar / 2) *
              Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar)) :=
          mul_le_mul_of_nonneg_right hdec (mul_nonneg hden_pos.le (Real.exp_pos _).le)
        have h4 : δ * ((lo rstar * cstar / 2) *
            Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar)) ≤ δ * D n := by
          have hle_D : (lo rstar * cstar / 2) *
              Real.exp ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar) ≤ D n := by
            simp only [D]
            nlinarith [mul_pos hden_pos (Real.exp_pos
              ((fun s => Real.log (x (φ n) s)) ⬝ᵥ N.src rstar))]
          exact mul_le_mul_of_nonneg_left hle_D hδ_pos.le
        exact h1.trans (h2.le.trans (h3.trans h4))
  have hall_other : ∀ᶠ n in atTop, ∀ r : ρ, term r n ≤ δ * D n :=
    Filter.eventually_all.mpr hterm_other
  obtain ⟨n, hDp, hrstar_le, hother_le⟩ :=
    (hD_pos.and (hterm_rstar.and hall_other)).exists
  refine ⟨φ n, ?_⟩
  rw [dotProduct_massActionField_eq_sum (k (φ n)) (hx_pos (φ n))]
  change ∑ r : ρ, term r n < 0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rstar)]
  have hsum_le : ∑ r ∈ Finset.univ.erase rstar, term r n ≤
      ((Finset.univ.erase rstar).card : ℝ) * (δ * D n) := by
    calc ∑ r ∈ Finset.univ.erase rstar, term r n
        ≤ ∑ _r ∈ Finset.univ.erase rstar, (δ * D n) :=
          Finset.sum_le_sum fun r _ => hother_le r
      _ = ((Finset.univ.erase rstar).card : ℝ) * (δ * D n) := by simp
  have hcard_le : ((Finset.univ.erase rstar).card : ℝ) < (Fintype.card ρ : ℝ) + 1 := by
    have h1 : (Finset.univ.erase rstar).card ≤ Fintype.card ρ := by
      exact Finset.card_le_univ (Finset.univ.erase rstar)
    exact_mod_cast Nat.lt_succ_of_le h1
  have hprod_lt : ((Finset.univ.erase rstar).card : ℝ) * (δ * D n) < D n := by
    have h1 : ((Finset.univ.erase rstar).card : ℝ) * δ < 1 := by
      simp only [δ]
      rw [mul_one_div, div_lt_one (by positivity)]
      exact hcard_le
    nlinarith
  linarith

/-! ### Section 4: Exterior negativity (Theorem 7.5) and face-drift lemma -/

private theorem exists_radius_log_dot_neg [Fintype ρ] {N : RealExponentNetwork S ρ}
    (hse : IsStronglyEndotactic N) {lo hi : ρ → ℝ}
    (hlo : ∀ r, 0 < lo r ∧ lo r ≤ hi r) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : S → ℝ, (∀ s, 0 < x s) →
      x - x₀ ∈ N.stoichiometricSubspace →
      R₀ ≤ ‖WithLp.toLp 2 (fun s => Real.log (x s))‖ →
      ∀ v ∈ fiber N lo hi x₀ x, (fun s => Real.log (x s)) ⬝ᵥ v < 0 := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ x : S → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ N.stoichiometricSubspace ∧
      ((n : ℝ) + 1) ≤ ‖WithLp.toLp 2 (fun s => Real.log (x s))‖ ∧
      ∃ k : ρ → ℝ, (∀ r, lo r ≤ k r ∧ k r ≤ hi r) ∧
        0 ≤ (fun s => Real.log (x s)) ⬝ᵥ N.massActionField k x := by
    intro n
    obtain ⟨x, hx_pos, hx_sub, hnorm, v, hv_mem, hv_ge⟩ := hno ((n : ℝ) + 1) (by positivity)
    obtain ⟨_, _, k, hk, rfl⟩ := hv_mem
    exact ⟨x, hx_pos, hx_sub, hnorm, k, hk, hv_ge⟩
  choose x hx_pos hx_sub hx_norm k hk hge using hseq
  have htop : Tendsto (fun n => ‖WithLp.toLp 2 (fun s => Real.log (x n s))‖) atTop atTop :=
    tendsto_atTop_mono hx_norm (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨n, hlt⟩ := master_flag_negativity hse hlo hx₀ hx_pos hx_sub hk
    (u_tilde := fun n s => Real.log (x n s)) htop (Cdiff := 0) (fun n => by simp)
  linarith [hge n]

private theorem exists_eps_face_drift_neg [DecidableEq S] [Fintype ρ]
    {N : RealExponentNetwork S ρ}
    (hse : IsStronglyEndotactic N) {lo hi : ρ → ℝ}
    (hlo : ∀ r, 0 < lo r ∧ lo r ≤ hi r) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s)
    (Z : Finset S) (hZ : Z.Nonempty) {δ B : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < min δ 1 ∧ ∀ x : S → ℝ, (∀ s, 0 < x s) → (∀ s, x s ≤ B) →
      x - x₀ ∈ N.stoichiometricSubspace →
      (∀ s ∈ Z, x s ≤ ε) → (∀ s ∉ Z, δ ≤ x s) →
      ∀ v ∈ fiber N lo hi x₀ x,
        (fun s => if s ∈ Z then Real.log (x s) else 0) ⬝ᵥ v < 0 := by
  by_contra hno
  push Not at hno
  have hm_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hseq : ∀ n : ℕ, ∃ x : S → ℝ, (∀ s, 0 < x s) ∧ (∀ s, x s ≤ B) ∧
      x - x₀ ∈ N.stoichiometricSubspace ∧
      (∀ s ∈ Z, x s ≤ min δ 1 / ((n : ℝ) + 2)) ∧ (∀ s ∉ Z, δ ≤ x s) ∧
      ∃ k : ρ → ℝ, (∀ r, lo r ≤ k r ∧ k r ≤ hi r) ∧
        0 ≤ (fun s => if s ∈ Z then Real.log (x s) else 0) ⬝ᵥ N.massActionField k x := by
    intro n
    have hε_pos : 0 < min δ 1 / ((n : ℝ) + 2) := by positivity
    have hε_lt : min δ 1 / ((n : ℝ) + 2) < min δ 1 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
    obtain ⟨x, hx_pos, hx_B, hx_sub, hx_Z, hx_nZ, v, hv_mem, hv_ge⟩ :=
      hno (min δ 1 / ((n : ℝ) + 2)) hε_pos hε_lt
    obtain ⟨_, _, k, hk, rfl⟩ := hv_mem
    exact ⟨x, hx_pos, hx_B, hx_sub, hx_Z, hx_nZ, k, hk, hv_ge⟩
  choose x hx_pos hx_B hx_sub hx_Z hx_nZ k hk hge using hseq
  obtain ⟨s₀, hs₀⟩ := hZ
  have htop : Tendsto (fun n => ‖WithLp.toLp 2 (fun s => Real.log (x n s))‖) atTop atTop := by
    have hneg_log : Tendsto (fun n : ℕ => -Real.log (min δ 1 / ((n : ℝ) + 2))) atTop atTop := by
      have h0 : Tendsto (fun n : ℕ => min δ 1 / ((n : ℝ) + 2)) atTop
          (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n => div_pos hm_pos (by positivity))
      exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h0)
    refine tendsto_atTop_mono (fun n => ?_) hneg_log
    have hle : Real.log (x n s₀) ≤ Real.log (min δ 1 / ((n : ℝ) + 2)) :=
      Real.log_le_log (hx_pos n s₀) (hx_Z n s₀ hs₀)
    have hnorm := PiLp.norm_apply_le (WithLp.toLp 2 (fun s => Real.log (x n s))) s₀
    rw [Real.norm_eq_abs] at hnorm
    exact le_trans (by linarith [neg_le_abs (Real.log (x n s₀))]) hnorm
  let u_tilde : ℕ → S → ℝ := fun n s => if s ∈ Z then Real.log (x n s) else 0
  let M : ℝ := max |Real.log δ| |Real.log B|
  have hdiff : ∀ n, ‖WithLp.toLp 2 (u_tilde n - fun s => Real.log (x n s))‖ ≤
      Real.sqrt ((Fintype.card S : ℝ) * M ^ 2) := by
    intro n
    have hcoord : ∀ s, ‖(u_tilde n - fun s => Real.log (x n s)) s‖ ≤ M := by
      intro s
      simp only [u_tilde, Pi.sub_apply, Real.norm_eq_abs]
      by_cases hs : s ∈ Z
      · simp only [hs, ↓reduceIte, sub_self, abs_zero]
        exact le_trans (abs_nonneg _) (le_max_left _ _)
      · simp only [hs, ↓reduceIte, zero_sub, abs_neg]
        have hlo_log : Real.log δ ≤ Real.log (x n s) := Real.log_le_log hδ (hx_nZ n s hs)
        have hhi_log : Real.log (x n s) ≤ Real.log B := Real.log_le_log (hx_pos n s) (hx_B n s)
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (Real.log δ)]),
          le_trans hhi_log (le_trans (le_abs_self _) (le_max_right _ _))⟩
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc ∑ s : S, ‖(u_tilde n - fun s => Real.log (x n s)) s‖ ^ 2
        ≤ ∑ _s : S, M ^ 2 := Finset.sum_le_sum fun s _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hcoord s) 2
      _ = (Fintype.card S : ℝ) * M ^ 2 := by simp
  obtain ⟨n, hlt⟩ := master_flag_negativity hse hlo hx₀ hx_pos hx_sub hk htop hdiff
  linarith [hge n]

/-! ### Section 5: Pseudo-Helmholtz energy, barriers, and uniform forward containment -/

private noncomputable def phi (r : ℝ) : ℝ :=
  r * Real.log r - r

private theorem hasDerivAt_phi {r : ℝ} (hr : 0 < r) : HasDerivAt phi (Real.log r) r := by
  have h := (Real.hasDerivAt_mul_log hr.ne').fun_sub (hasDerivAt_id r)
  rw [add_sub_cancel_right] at h
  exact h

private theorem phi_add_one_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ phi r + 1 := by
  have h := Real.self_sub_one_le_mul_log hr.le
  simp only [phi]
  linarith

private theorem phi_neg_of_pos_of_lt_one {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : phi r < 0 := by
  have hlog : Real.log r < 0 := Real.log_neg h0 h1
  have hmul : r * Real.log r < 0 := mul_neg_of_pos_of_neg h0 hlog
  simp only [phi]
  linarith

private theorem phi_antitoneOn : AntitoneOn phi (Set.Ioc 0 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn phi (Set.Icc a b) :=
      (Real.continuous_mul_log.sub continuous_id).continuousOn
    have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt phi (Real.log x) x :=
      fun x hx => hasDerivAt_phi (lt_trans ha.1 hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope phi (fun x => Real.log x) hlt hcont hdiff
    have hlog_neg : Real.log c < 0 :=
      Real.log_neg (lt_trans ha.1 hc.1) (lt_of_lt_of_le hc.2 hb.2)
    have hsub : (phi b - phi a) / (b - a) < 0 := hslope ▸ hlog_neg
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hneg : phi b - phi a < 0 := by
      have := mul_neg_of_neg_of_pos hsub hpos
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    linarith

private theorem tendsto_phi_zero_right : Tendsto phi (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : Continuous phi := Real.continuous_mul_log.sub continuous_id
  have h0 : phi 0 = 0 := by simp [phi]
  simpa [h0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private theorem le_max_exp_two_of_phi_add_one_le {r M : ℝ} (hr : 0 < r) (hM : phi r + 1 ≤ M) :
    r ≤ max (Real.exp 2) M := by
  by_cases h : r ≤ Real.exp 2
  · exact h.trans (le_max_left _ _)
  · push Not at h
    have hlog : 2 < Real.log r := by
      have := Real.log_lt_log (Real.exp_pos 2) h
      rwa [Real.log_exp] at this
    have hgt : r < phi r + 1 := by
      simp only [phi]
      nlinarith
    exact (hgt.le.trans hM).trans (le_max_right _ _)

private noncomputable def energyG (x : S → ℝ) : ℝ :=
  ∑ s : S, (phi (x s) + 1)

private noncomputable def faceEnergy (Z : Finset S) (x : S → ℝ) : ℝ :=
  ∑ s ∈ Z, phi (x s)

private theorem energyG_nonneg {x : S → ℝ} (hx : ∀ s, 0 < x s) : 0 ≤ energyG x :=
  Finset.sum_nonneg fun s _ => phi_add_one_nonneg (hx s)

private theorem hasDerivWithinAt_energyG {I : Set ℝ} {f : ℝ → S → ℝ} {v : S → ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f v I t) (hpos : ∀ s, 0 < f t s) :
    HasDerivWithinAt (fun τ => energyG (f τ)) ((fun s => Real.log (f t s)) ⬝ᵥ v) I t := by
  have hsum : HasDerivWithinAt (fun τ => ∑ s : S, (phi (f τ s) + 1))
      (∑ s : S, Real.log (f t s) * v s) I t := by
    refine HasDerivWithinAt.fun_sum fun s _ => ?_
    have hcoord := (hasDerivWithinAt_pi.mp hf) s
    have hcomp := ((hasDerivAt_phi (hpos s)).add_const 1).comp_hasDerivWithinAt t hcoord
    simpa [Function.comp_def] using hcomp
  simpa [energyG, dotProduct] using hsum

private theorem hasDerivWithinAt_faceEnergy [DecidableEq S] (Z : Finset S)
    {I : Set ℝ} {f : ℝ → S → ℝ}
    {v : S → ℝ} {t : ℝ} (hf : HasDerivWithinAt f v I t) (hpos : ∀ s, 0 < f t s) :
    HasDerivWithinAt (fun τ => faceEnergy Z (f τ))
      ((fun s => if s ∈ Z then Real.log (f t s) else 0) ⬝ᵥ v) I t := by
  have hsum : HasDerivWithinAt (fun τ => ∑ s ∈ Z, phi (f τ s))
      (∑ s ∈ Z, Real.log (f t s) * v s) I t := by
    refine HasDerivWithinAt.fun_sum fun s _ => ?_
    have hcoord := (hasDerivWithinAt_pi.mp hf) s
    exact (hasDerivAt_phi (hpos s)).comp_hasDerivWithinAt t hcoord
  have heq : (fun s => if s ∈ Z then Real.log (f t s) else 0) ⬝ᵥ v =
      ∑ s ∈ Z, Real.log (f t s) * v s := by
    simp only [dotProduct, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [heq]
  exact hsum

private theorem barrier_le_of_deriv_neg {I : Set ℝ} {a M : ℝ} {g : ℝ → ℝ}
    (ha : a ∈ I) (hord : I.OrdConnected) (hle : ∀ t ∈ I, a ≤ t)
    (hga : g a ≤ M)
    (hder : ∀ t ∈ I, ∃ d, HasDerivWithinAt g d I t ∧ (M < g t → d < 0)) :
    ∀ t ∈ I, g t ≤ M := by
  intro t₁ ht₁
  by_contra hgt
  push Not at hgt
  have ha_lt : a < t₁ := lt_of_le_of_ne (hle t₁ ht₁) (fun heq => by linarith [heq ▸ hga])
  have hIcc : Set.Icc a t₁ ⊆ I := hord.out ha ht₁
  have hcont : ContinuousOn g (Set.Icc a t₁) := fun t ht =>
    let ⟨_, hd, _⟩ := hder t (hIcc ht)
    hd.continuousWithinAt.mono hIcc
  let A : Set ℝ := {t ∈ Set.Icc a t₁ | g t ≤ M}
  have hA_ne : A.Nonempty := ⟨a, ⟨le_rfl, ha_lt.le⟩, hga⟩
  have hA_bdd : BddAbove A := ⟨t₁, fun _ ht => ht.1.2⟩
  have hA_closed : IsClosed A :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₀ : ℝ := sSup A
  have ht₀_mem : t₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have ht₀_lt : t₀ < t₁ :=
    lt_of_le_of_ne ht₀_mem.1.2 (fun heq => by linarith [heq ▸ ht₀_mem.2])
  have hgt_open : ∀ t ∈ Set.Ioo t₀ t₁, M < g t := by
    intro t ht
    by_contra hle_M
    push Not at hle_M
    have ht_in : t ∈ A := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩, hle_M⟩
    exact not_lt_of_ge (le_csSup hA_bdd ht_in) ht.1
  have hIoo_sub : Set.Ioo t₀ t₁ ⊆ I :=
    (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht₀_mem.1.1)).trans hIcc
  have hhasDeriv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt g (deriv g t) t ∧ deriv g t < 0 := by
    intro t ht
    obtain ⟨d, hd, hneg⟩ := hder t (hIoo_sub ht)
    have hda : HasDerivAt g d t :=
      hd.hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hIoo_sub)
    exact ⟨hda.deriv ▸ hda, hda.deriv.symm ▸ hneg (hgt_open t ht)⟩
  have hcont' : ContinuousOn g (Set.Icc t₀ t₁) :=
    hcont.mono (Set.Icc_subset_Icc_left ht₀_mem.1.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht₀_lt hcont'
    (fun t ht => (hhasDeriv t ht).1)
  have hpos : 0 < (g t₁ - g t₀) / (t₁ - t₀) :=
    div_pos (by linarith [ht₀_mem.2]) (sub_pos.mpr ht₀_lt)
  linarith [(hhasDeriv c hc).2, hslope]

private theorem barrier_face_le_of_deriv_neg {I : Set ℝ} {a ε θ : ℝ} {Mfn g : ℝ → ℝ}
    (ha : a ∈ I) (hord : I.OrdConnected) (hle : ∀ t ∈ I, a ≤ t)
    (hcontM : ContinuousOn Mfn I) (hcontg : ContinuousOn g I)
    (hinit : Mfn a ≤ ε → g a ≤ θ)
    (hbdry : ∀ t ∈ I, Mfn t = ε → g t ≤ θ)
    (hder : ∀ t ∈ I, Mfn t ≤ ε → ∃ d, HasDerivWithinAt g d I t ∧ d < 0) :
    ∀ t ∈ I, Mfn t ≤ ε → g t ≤ θ := by
  intro t₁ ht₁ hMt₁
  by_contra hgt
  push Not at hgt
  have ha_lt : a < t₁ := lt_of_le_of_ne (hle t₁ ht₁) fun heq => by
    subst heq
    linarith [hinit hMt₁]
  have hIcc : Set.Icc a t₁ ⊆ I := hord.out ha ht₁
  have hcontM' : ContinuousOn Mfn (Set.Icc a t₁) := hcontM.mono hIcc
  have hcontg' : ContinuousOn g (Set.Icc a t₁) := hcontg.mono hIcc
  let A : Set ℝ := {t ∈ Set.Icc a t₁ | ε ≤ Mfn t ∨ g t ≤ θ}
  have hA_ne : A.Nonempty := by
    refine ⟨a, ⟨le_rfl, ha_lt.le⟩, ?_⟩
    rcases le_or_gt ε (Mfn a) with h | h
    · exact Or.inl h
    · exact Or.inr (hinit h.le)
  have hA_bdd : BddAbove A := ⟨t₁, fun _ ht => ht.1.2⟩
  have hA_closed : IsClosed A := by
    have h1 : IsClosed {t ∈ Set.Icc a t₁ | ε ≤ Mfn t} :=
      hcontM'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have h2 : IsClosed {t ∈ Set.Icc a t₁ | g t ≤ θ} :=
      hcontg'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have heq : A = {t ∈ Set.Icc a t₁ | ε ≤ Mfn t} ∪ {t ∈ Set.Icc a t₁ | g t ≤ θ} := by
      ext t; simp only [A, Set.mem_union, Set.mem_ofPred_eq]; tauto
    rw [heq]
    exact h1.union h2
  let t₀ : ℝ := sSup A
  have ht₀_mem : t₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have ht₀_lt : t₀ < t₁ := by
    refine lt_of_le_of_ne ht₀_mem.1.2 fun heq => ?_
    have hmem := heq ▸ ht₀_mem
    rcases hmem.2 with hMge | hgle
    · linarith [hbdry t₁ ht₁ (le_antisymm hMt₁ hMge)]
    · linarith
  have hopen : ∀ t ∈ Set.Ioo t₀ t₁, Mfn t < ε ∧ θ < g t := by
    intro t ht
    have hnotin : t ∉ A := fun hmem => not_lt_of_ge (le_csSup hA_bdd hmem) ht.1
    have ht_Icc : t ∈ Set.Icc a t₁ := ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩
    simp only [A, Set.mem_ofPred_eq, ht_Icc, true_and, not_or, not_le] at hnotin
    exact hnotin
  have hMt₀_le : Mfn t₀ ≤ ε := by
    have hseq : Tendsto (fun n : ℕ => t₀ + (t₁ - t₀) / ((n : ℝ) + 2)) atTop (nhds t₀) := by
      have h0 : Tendsto (fun n : ℕ => (t₁ - t₀) / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hmem_Ioo : ∀ n : ℕ, t₀ + (t₁ - t₀) / ((n : ℝ) + 2) ∈ Set.Ioo t₀ t₁ := fun n => by
      have hpos : 0 < t₁ - t₀ := sub_pos.mpr ht₀_lt
      have hdiv_pos : 0 < (t₁ - t₀) / ((n : ℝ) + 2) := by positivity
      have hdiv_lt : (t₁ - t₀) / ((n : ℝ) + 2) < t₁ - t₀ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        nlinarith
      exact ⟨by linarith, by linarith⟩
    have hmem_Icc : ∀ n : ℕ, t₀ + (t₁ - t₀) / ((n : ℝ) + 2) ∈ Set.Icc a t₁ := fun n =>
      ⟨ht₀_mem.1.1.trans (hmem_Ioo n).1.le, (hmem_Ioo n).2.le⟩
    have hcont_at : ContinuousWithinAt Mfn (Set.Icc a t₁) t₀ := hcontM' t₀ ht₀_mem.1
    have hM_tend : Tendsto (fun n : ℕ => Mfn (t₀ + (t₁ - t₀) / ((n : ℝ) + 2)))
        atTop (nhds (Mfn t₀)) :=
      hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hseq (Eventually.of_forall hmem_Icc))
    exact le_of_tendsto hM_tend (Eventually.of_forall fun n => (hopen _ (hmem_Ioo n)).1.le)
  have hgt₀_le : g t₀ ≤ θ := by
    rcases ht₀_mem.2 with hMge | hgle
    · exact hbdry t₀ (hIcc ht₀_mem.1) (le_antisymm hMt₀_le hMge)
    · exact hgle
  have hIoo_sub : Set.Ioo t₀ t₁ ⊆ I :=
    (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht₀_mem.1.1)).trans hIcc
  have hhasDeriv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt g (deriv g t) t ∧ deriv g t < 0 := by
    intro t ht
    obtain ⟨d, hd, hneg⟩ := hder t (hIoo_sub ht) (hopen t ht).1.le
    have hda : HasDerivAt g d t :=
      hd.hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hIoo_sub)
    exact ⟨hda.deriv ▸ hda, hda.deriv.symm ▸ hneg⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht₀_lt
    (hcontg'.mono (Set.Icc_subset_Icc_left ht₀_mem.1.1)) (fun t ht => (hhasDeriv t ht).1)
  have hpos : 0 < (g t₁ - g t₀) / (t₁ - t₀) :=
    div_pos (by linarith) (sub_pos.mpr ht₀_lt)
  linarith [(hhasDeriv c hc).2, hslope]

omit [Fintype S] in
private theorem continuousOn_finset_sup' {I : Set ℝ} {f : ℝ → S → ℝ}
    (hf : ContinuousOn f I) (Z : Finset S) (hZ : Z.Nonempty) :
    ContinuousOn (fun t => Z.sup' hZ fun s => f t s) I := by
  induction Z using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hZ).elim
  | cons a s ha ih =>
    by_cases hs : s.Nonempty
    · have h1 : ContinuousOn (fun t => f t a) I := (continuous_apply a).comp_continuousOn hf
      have h2 : ContinuousOn (fun t => s.sup' hs fun b => f t b) I := ih hs
      simpa [Finset.sup'_cons hs] using h1.sup h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa [Function.comp_def] using (continuous_apply a).comp_continuousOn hf

private theorem uniform_box_containment [Fintype ρ] {N : RealExponentNetwork S ρ}
    (hse : IsStronglyEndotactic N) {lo hi : ρ → ℝ}
    (hlo : ∀ r, 0 < lo r ∧ lo r ≤ hi r) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ α' β' : ℝ, 0 < α' ∧ α' ≤ β' ∧
      ∀ I a f, IsTrajectory N lo hi x₀ I a f →
        (∀ s, α ≤ f a s ∧ f a s ≤ β) →
        ∀ t ∈ I, ∀ s, α' ≤ f t s ∧ f t s ≤ β' := by
  classical
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_radius_log_dot_neg hse hlo hx₀
  let M₀ : ℝ := (Fintype.card S : ℝ) * (Real.exp R₀ * R₀ + 1)
  let Mbox : ℝ := (Fintype.card S : ℝ) * (β * |Real.log β| + β * |Real.log α| + 1)
  let M : ℝ := max M₀ Mbox
  let B : ℝ := max (Real.exp 2) M
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _)
  have hupper : ∀ I a f, IsTrajectory N lo hi x₀ I a f →
      (∀ s, α ≤ f a s ∧ f a s ≤ β) → ∀ t ∈ I, ∀ s, f t s ≤ B := by
    intro I a f htraj hinit
    have hga : energyG (f a) ≤ M := by
      refine le_trans ?_ (le_max_right M₀ Mbox)
      calc energyG (f a)
          = ∑ s : S, (f a s * Real.log (f a s) - f a s + 1) := by
            simp [energyG, phi]
        _ ≤ ∑ _s : S, (β * |Real.log β| + β * |Real.log α| + 1) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hpos_s : 0 < f a s := lt_of_lt_of_le hα (hinit s).1
          have hlog_le : Real.log (f a s) ≤ |Real.log β| :=
            (Real.log_le_log hpos_s (hinit s).2).trans (le_abs_self _)
          have hmul : f a s * Real.log (f a s) ≤ β * |Real.log β| := by
            rcases le_or_gt (Real.log (f a s)) 0 with hln | hlp
            · exact (mul_nonpos_of_nonneg_of_nonpos hpos_s.le hln).trans
                (mul_nonneg (hα.le.trans hαβ) (abs_nonneg _))
            · exact mul_le_mul (hinit s).2 hlog_le hlp.le (hα.le.trans hαβ)
          have h2 : 0 ≤ β * |Real.log α| := mul_nonneg (hα.le.trans hαβ) (abs_nonneg _)
          linarith
        _ = Mbox := by simp [Mbox]; ring
    have hG_le : ∀ t ∈ I, energyG (f t) ≤ M := by
      refine barrier_le_of_deriv_neg htraj.2.1 htraj.2.2.1 htraj.2.2.2.1 hga fun t ht => ?_
      obtain ⟨v, hv_mem, hderiv⟩ := htraj.2.2.2.2 t ht
      refine ⟨(fun s => Real.log (f t s)) ⬝ᵥ v,
        hasDerivWithinAt_energyG hderiv hv_mem.1, fun hgt => ?_⟩
      refine hR₀ (f t) hv_mem.1 hv_mem.2.1 ?_ v hv_mem
      by_contra hlt
      push Not at hlt
      have hG_le_M0 : energyG (f t) ≤ M₀ := by
        calc energyG (f t)
            = ∑ s : S, (f t s * Real.log (f t s) - f t s + 1) := by
              simp [energyG, phi]
          _ ≤ ∑ _s : S, (Real.exp R₀ * R₀ + 1) := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hnorm_s : |Real.log (f t s)| ≤ R₀ := by
              have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (fun s => Real.log (f t s))) s
              rw [Real.norm_eq_abs] at h1
              exact h1.trans hlt.le
            have hlog_ub : Real.log (f t s) ≤ R₀ := (le_abs_self _).trans hnorm_s
            have hf_ub : f t s ≤ Real.exp R₀ := by
              rw [← Real.exp_log (hv_mem.1 s)]
              exact Real.exp_le_exp.mpr hlog_ub
            have hmul : f t s * Real.log (f t s) ≤ Real.exp R₀ * R₀ := by
              rcases le_or_gt (Real.log (f t s)) 0 with hln | hlp
              · exact (mul_nonpos_of_nonneg_of_nonpos (hv_mem.1 s).le hln).trans
                  (mul_nonneg (Real.exp_pos R₀).le hR₀_pos.le)
              · exact mul_le_mul hf_ub hlog_ub hlp.le (Real.exp_pos R₀).le
            linarith [hv_mem.1 s]
          _ = M₀ := by simp [M₀]; ring
      linarith [le_max_left M₀ Mbox]
    intro t ht s
    have hft_pos : ∀ s', 0 < f t s' := (htraj.2.2.2.2 t ht).choose_spec.1.1
    have hs_le : phi (f t s) + 1 ≤ M := by
      have h1 : phi (f t s) + 1 ≤ ∑ s' : S, (phi (f t s') + 1) :=
        Finset.single_le_sum (fun s' _ => phi_add_one_nonneg (hft_pos s')) (Finset.mem_univ s)
      exact h1.trans (hG_le t ht)
    exact le_max_exp_two_of_phi_add_one_le (hft_pos s) hs_le
  have hind : ∀ j : ℕ, j ≤ Fintype.card S →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ I a f, IsTrajectory N lo hi x₀ I a f →
          (∀ s, α ≤ f a s ∧ f a s ≤ β) →
          ∀ t ∈ I, ∀ Z : Finset S, Z.card = Fintype.card S + 1 - j →
            ∃ s ∈ Z, δ < f t s := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨1 / 2, by norm_num, by norm_num, fun _ _ _ _ _ _ _ Z hcard => ?_⟩
      exfalso
      have hle := Finset.card_le_univ Z
      omega
    | succ j ih =>
      intro hj
      obtain ⟨δprev, hδprev_pos, -, hprev⟩ := ih (Nat.le_of_succ_le hj)
      let k : ℕ := Fintype.card S - j
      have hk_eq : Fintype.card S + 1 - (j + 1) = k := by omega
      have hk_prev : Fintype.card S + 1 - j = k + 1 := by omega
      have hk_pos : 0 < k := by omega
      have hZ_step : ∀ Z : Finset S, Z.card = k →
          ∃ δZ : ℝ, 0 < δZ ∧ δZ < 1 ∧
            ∀ I a f, IsTrajectory N lo hi x₀ I a f →
              (∀ s, α ≤ f a s ∧ f a s ≤ β) →
              ∀ t ∈ I, ∃ s ∈ Z, δZ < f t s := by
        intro Z hZcard
        have hZne : Z.Nonempty := Finset.card_pos.mp (hZcard.symm ▸ hk_pos)
        obtain ⟨ε, hε_pos, hε_lt, hdrift⟩ :=
          exists_eps_face_drift_neg hse hlo hx₀ Z hZne hδprev_pos
        have hε_lt_δ : ε < δprev := lt_of_lt_of_le hε_lt (min_le_left _ _)
        have hε_lt_1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_right _ _)
        let θ : ℝ := phi (min α ε)
        have hmin_pos : 0 < min α ε := lt_min hα hε_pos
        have hmin_lt_1 : min α ε < 1 := lt_of_le_of_lt (min_le_right _ _) hε_lt_1
        have hθ_neg : θ < 0 := phi_neg_of_pos_of_lt_one hmin_pos hmin_lt_1
        have hscaled : Tendsto (fun r => (Z.card : ℝ) * phi r)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using tendsto_phi_zero_right.const_mul (Z.card : ℝ)
        have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
        have hδZ_ev : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0),
            0 < r ∧ r < ε ∧ θ < (Z.card : ℝ) * phi r :=
          Filter.Eventually.and self_mem_nhdsWithin
            (Filter.Eventually.and
              ((eventually_lt_nhds hε_pos).filter_mono nhdsWithin_le_nhds)
              (hscaled.eventually (eventually_gt_nhds hθ_neg)))
        obtain ⟨δZ, hδZ_pos, hδZ_lt_ε, hδZ_phi⟩ := hδZ_ev.exists
        refine ⟨δZ, hδZ_pos, hδZ_lt_ε.trans hε_lt_1, fun I a f htraj hinit => ?_⟩
        have hcontf : ContinuousOn f I := fun t ht =>
          (htraj.2.2.2.2 t ht).choose_spec.2.continuousWithinAt
        have hcontM : ContinuousOn (fun t => Z.sup' hZne fun s => f t s) I :=
          continuousOn_finset_sup' hcontf Z hZne
        have hcontg : ContinuousOn (fun t => faceEnergy Z (f t)) I :=
          continuousOn_finsetSum Z fun s _ =>
            (Real.continuous_mul_log.sub continuous_id).comp_continuousOn
              ((continuous_apply s).comp_continuousOn hcontf)
        have hface_le : ∀ t ∈ I, (Z.sup' hZne fun s => f t s) ≤ ε →
            faceEnergy Z (f t) ≤ θ := by
          refine barrier_face_le_of_deriv_neg htraj.2.1 htraj.2.2.1 htraj.2.2.2.1
            hcontM hcontg ?_ ?_ ?_
          · intro hMa
            obtain ⟨s₀, hs₀⟩ := hZne
            have hs₀_le : f a s₀ ≤ ε :=
              (Finset.le_sup' (fun s => f a s) hs₀).trans hMa
            have hα_le_ε : α ≤ ε := (hinit s₀).1.trans hs₀_le
            have hmin_eq : min α ε = α := min_eq_left hα_le_ε
            have hterm : phi (f a s₀) ≤ θ := by
              rw [show θ = phi α by simp [θ, hmin_eq]]
              exact phi_antitoneOn ⟨hα, hα_le_ε.trans hε_lt_1.le⟩
                ⟨lt_of_lt_of_le hα (hinit s₀).1, hs₀_le.trans hε_lt_1.le⟩ (hinit s₀).1
            have hrest : ∀ s ∈ Z, phi (f a s) ≤ 0 := fun s hs =>
              (phi_neg_of_pos_of_lt_one (lt_of_lt_of_le hα (hinit s).1)
                (((Finset.le_sup' (fun s => f a s) hs).trans hMa).trans_lt hε_lt_1)).le
            have hsum_le : faceEnergy Z (f a) ≤ phi (f a s₀) := by
              rw [faceEnergy, ← Finset.add_sum_erase _ _ hs₀]
              have hnonpos : ∑ s ∈ Z.erase s₀, phi (f a s) ≤ 0 :=
                Finset.sum_nonpos fun s hs => hrest s (Finset.mem_of_mem_erase hs)
              linarith
            exact hsum_le.trans hterm
          · intro t ht hMt
            obtain ⟨s₀, hs₀, hs₀_eq⟩ := Finset.exists_mem_eq_sup' hZne (fun s => f t s)
            have hf_pos := (htraj.2.2.2.2 t ht).choose_spec.1.1
            have hterm : phi (f t s₀) ≤ θ := by
              rw [← hs₀_eq, hMt]
              exact phi_antitoneOn ⟨hmin_pos, hmin_lt_1.le⟩
                ⟨hε_pos, hε_lt_1.le⟩ (min_le_right α ε)
            have hrest : ∀ s ∈ Z, phi (f t s) ≤ 0 := fun s hs =>
              (phi_neg_of_pos_of_lt_one (hf_pos s)
                (((Finset.le_sup' (fun s => f t s) hs).trans hMt.le).trans_lt hε_lt_1)).le
            have hsum_le : faceEnergy Z (f t) ≤ phi (f t s₀) := by
              rw [faceEnergy, ← Finset.add_sum_erase _ _ hs₀]
              have hnonpos : ∑ s ∈ Z.erase s₀, phi (f t s) ≤ 0 :=
                Finset.sum_nonpos fun s hs => hrest s (Finset.mem_of_mem_erase hs)
              linarith
            exact hsum_le.trans hterm
          · intro t ht hMt
            obtain ⟨v, hv_mem, hderiv⟩ := htraj.2.2.2.2 t ht
            refine ⟨(fun s => if s ∈ Z then Real.log (f t s) else 0) ⬝ᵥ v,
              hasDerivWithinAt_faceEnergy Z hderiv hv_mem.1, ?_⟩
            have hZ_le : ∀ s ∈ Z, f t s ≤ ε := fun s hs =>
              (Finset.le_sup' (fun s => f t s) hs).trans hMt
            have hnZ_ge : ∀ s ∉ Z, δprev ≤ f t s := by
              intro s hs
              have hcard_ins : (insert s Z).card = Fintype.card S + 1 - j := by
                rw [Finset.card_insert_of_notMem hs, hZcard, hk_prev]
              obtain ⟨s', hs', hs'_gt⟩ := hprev I a f htraj hinit t ht (insert s Z) hcard_ins
              rcases Finset.mem_insert.mp hs' with rfl | hs'_Z
              · exact hs'_gt.le
              · exfalso
                linarith [hZ_le s' hs'_Z, hε_lt_δ]
            exact hdrift (f t) hv_mem.1 (hupper I a f htraj hinit t ht) hv_mem.2.1
              hZ_le hnZ_ge v hv_mem
        intro t ht
        by_contra hall
        push Not at hall
        have hM_le_δ : (Z.sup' hZne fun s => f t s) ≤ δZ :=
          Finset.sup'_le hZne _ hall
        have hg_le : faceEnergy Z (f t) ≤ θ := hface_le t ht (hM_le_δ.trans hδZ_lt_ε.le)
        have hf_pos := (htraj.2.2.2.2 t ht).choose_spec.1.1
        have hg_ge : (Z.card : ℝ) * phi δZ ≤ faceEnergy Z (f t) := by
          calc (Z.card : ℝ) * phi δZ
              = ∑ _s ∈ Z, phi δZ := by simp
            _ ≤ ∑ s ∈ Z, phi (f t s) := Finset.sum_le_sum fun s hs =>
                phi_antitoneOn ⟨hf_pos s, (hall s hs).trans (hδZ_lt_ε.trans hε_lt_1).le⟩
                  ⟨hδZ_pos, (hδZ_lt_ε.trans hε_lt_1).le⟩ (hall s hs)
        linarith
      let δfn : Finset S → ℝ := fun Z =>
        if h : Z.card = k then (hZ_step Z h).choose else 1 / 2
      have hδfn_pos : ∀ Z, 0 < δfn Z := fun Z => by
        simp only [δfn]
        split_ifs with h
        · exact (hZ_step Z h).choose_spec.1
        · norm_num
      have hδfn_lt : ∀ Z, δfn Z < 1 := fun Z => by
        simp only [δfn]
        split_ifs with h
        · exact (hZ_step Z h).choose_spec.2.1
        · norm_num
      let δnext : ℝ := Finset.univ.inf' Finset.univ_nonempty δfn
      refine ⟨δnext, ?_, ?_, fun I a f htraj hinit t ht Z hZcard => ?_⟩
      · obtain ⟨Z₀, -, hZ₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δfn
        rw [show δnext = δfn Z₀ from hZ₀]
        exact hδfn_pos Z₀
      · exact lt_of_le_of_lt (Finset.inf'_le δfn (Finset.mem_univ ∅)) (hδfn_lt ∅)
      · have hkZ : Z.card = k := hk_eq ▸ hZcard
        obtain ⟨s, hs, hs_gt⟩ := (hZ_step Z hkZ).choose_spec.2.2 I a f htraj hinit t ht
        have hle_next : δnext ≤ (hZ_step Z hkZ).choose := by
          have h : δnext ≤ δfn Z := Finset.inf'_le δfn (Finset.mem_univ Z)
          simpa only [δfn, hkZ, ↓reduceDIte] using h
        exact ⟨s, hs, lt_of_le_of_lt hle_next hs_gt⟩
  obtain ⟨δ₁, hδ₁_pos, -, hlow⟩ := hind (Fintype.card S) le_rfl
  refine ⟨min δ₁ B, B, lt_min hδ₁_pos hB_pos, min_le_right _ _,
    fun I a f htraj hinit t ht s => ?_⟩
  refine ⟨?_, hupper I a f htraj hinit t ht s⟩
  have hcard1 : ({s} : Finset S).card = Fintype.card S + 1 - Fintype.card S := by
    rw [Finset.card_singleton]; omega
  obtain ⟨s', hs', hs'_gt⟩ := hlow I a f htraj hinit t ht {s} hcard1
  rw [Finset.mem_singleton] at hs'
  subst hs'
  exact (min_le_left δ₁ B).trans hs'_gt.le

/-! ### Section 6: Permanence of strongly endotactic and weakly reversible networks -/

private theorem exists_hit_log_ball [Fintype ρ] {N : RealExponentNetwork S ρ}
    {lo hi : ρ → ℝ} {x₀ : S → ℝ}
    {R₀ : ℝ} (hR₀ : ∀ x : S → ℝ, (∀ s, 0 < x s) → x - x₀ ∈ N.stoichiometricSubspace →
      R₀ ≤ ‖WithLp.toLp 2 (fun s => Real.log (x s))‖ →
      ∀ v ∈ fiber N lo hi x₀ x, (fun s => Real.log (x s)) ⬝ᵥ v < 0)
    {a : ℝ} {f : ℝ → S → ℝ} (htraj : IsTrajectory N lo hi x₀ (Set.Ici a) a f)
    {L : Set (S → ℝ)} (hL_comp : IsCompact L) (hL_pos : ∀ y ∈ L, ∀ s, 0 < y s)
    (hL_sub : f '' Set.Ici a ⊆ L) :
    ∃ T ≥ a, ‖WithLp.toLp 2 (fun s => Real.log (f T s))‖ ≤ R₀ := by
  by_contra hno
  push Not at hno
  let L' : Set (S → ℝ) :=
    {y ∈ L | y - x₀ ∈ N.stoichiometricSubspace ∧
      R₀ ≤ ‖WithLp.toLp 2 (fun s => Real.log (y s))‖}
  have hL'_comp : IsCompact L' := by
    have hclosed_sub : IsClosed {y : S → ℝ | y - x₀ ∈ N.stoichiometricSubspace} :=
      (Submodule.isClosed_of_finiteDimensional N.stoichiometricSubspace).preimage
        (continuous_id.sub continuous_const)
    have hcont_norm : ContinuousOn
        (fun y : S → ℝ => ‖WithLp.toLp 2 (fun s => Real.log (y s))‖) L := by
      have h1 : ContinuousOn (fun y : S → ℝ => fun s => Real.log (y s)) L :=
        continuousOn_pi.mpr fun s =>
          ContinuousOn.log ((continuous_apply s).continuousOn) fun y hy => (hL_pos y hy s).ne'
      exact continuous_norm.comp_continuousOn
        ((PiLp.continuous_toLp 2 (fun _ : S => ℝ)).comp_continuousOn h1)
    have hclosed_norm : IsCompact {y ∈ L | R₀ ≤ ‖WithLp.toLp 2 (fun s => Real.log (y s))‖} :=
      hL_comp.of_isClosed_subset
        (hcont_norm.preimage_isClosed_of_isClosed hL_comp.isClosed isClosed_Ici)
        (fun _ hy => hy.1)
    have heq : L' = {y ∈ L | R₀ ≤ ‖WithLp.toLp 2 (fun s => Real.log (y s))‖} ∩
        {y : S → ℝ | y - x₀ ∈ N.stoichiometricSubspace} := by
      ext y; simp only [L', Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]
    exact hclosed_norm.inter_right hclosed_sub
  let Krates : Set (ρ → ℝ) := Set.pi Set.univ fun r => Set.Icc (lo r) (hi r)
  have hKrates_comp : IsCompact Krates := isCompact_univ_pi fun _ => isCompact_Icc
  let F : (S → ℝ) × (ρ → ℝ) → ℝ := fun p =>
    (fun s => Real.log (p.1 s)) ⬝ᵥ N.massActionField p.2 p.1
  have hF_cont : ContinuousOn F (L' ×ˢ Krates) := by
    have hlog_c : ContinuousOn (fun p : (S → ℝ) × (ρ → ℝ) => fun s => Real.log (p.1 s))
        (L' ×ˢ Krates) :=
      continuousOn_pi.mpr fun s => ContinuousOn.log
        ((continuous_apply s).comp continuous_fst).continuousOn
        fun p hp => (hL_pos p.1 hp.1.1 s).ne'
    have hfield_c : ContinuousOn (fun p : (S → ℝ) × (ρ → ℝ) => N.massActionField p.2 p.1)
        (L' ×ˢ Krates) := by
      unfold RealExponentNetwork.massActionField
      refine continuousOn_finsetSum _ fun r _ => ?_
      have hcoeff : ContinuousOn (fun p : (S → ℝ) × (ρ → ℝ) =>
          p.2 r * ∏ s, p.1 s ^ N.src r s) (L' ×ˢ Krates) := by
        refine ((continuous_apply r).comp continuous_snd).continuousOn.mul ?_
        refine continuousOn_finsetProd _ fun s _ => ?_
        have hlog_s : ContinuousOn (fun p : (S → ℝ) × (ρ → ℝ) => Real.log (p.1 s))
            (L' ×ˢ Krates) :=
          ContinuousOn.log ((continuous_apply s).comp continuous_fst).continuousOn
            fun p hp => (hL_pos p.1 hp.1.1 s).ne'
        have hexp_s : ContinuousOn (fun p : (S → ℝ) × (ρ → ℝ) =>
            Real.exp (Real.log (p.1 s) * N.src r s)) (L' ×ˢ Krates) :=
          Real.continuous_exp.comp_continuousOn (hlog_s.mul continuousOn_const)
        exact hexp_s.congr fun p hp => Real.rpow_def_of_pos (hL_pos p.1 hp.1.1 s) _
      exact hcoeff.smul (g := fun _ => N.reactionVector r) continuousOn_const
    exact continuousOn_finsetSum _ fun s _ =>
      ((continuous_apply s).comp_continuousOn hlog_c).mul
        ((continuous_apply s).comp_continuousOn hfield_c)
  obtain ⟨va, hva_mem, _⟩ := htraj.2.2.2.2 a htraj.2.1
  obtain ⟨_, ha_sub, ka, hka, _⟩ := hva_mem
  have hne_prod : (L' ×ˢ Krates).Nonempty :=
    ⟨(f a, ka), ⟨hL_sub ⟨a, le_rfl, rfl⟩, ha_sub, (hno a le_rfl).le⟩,
      fun r _ => hka r⟩
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := (hL'_comp.prod hKrates_comp).exists_isMaxOn hne_prod hF_cont
  have hmax_neg : F pmax < 0 :=
    hR₀ pmax.1 (hL_pos pmax.1 hpmax_mem.1.1) hpmax_mem.1.2.1 hpmax_mem.1.2.2
      (N.massActionField pmax.2 pmax.1)
      ⟨hL_pos pmax.1 hpmax_mem.1.1, hpmax_mem.1.2.1, pmax.2,
        fun r => hpmax_mem.2 r (Set.mem_univ r), rfl⟩
  let γ : ℝ := -F pmax
  have hγ : 0 < γ := neg_pos.mpr hmax_neg
  let b : ℝ := a + (energyG (f a) + 1) / γ
  have hfa_pos : ∀ s, 0 < f a s := (htraj.2.2.2.2 a htraj.2.1).choose_spec.1.1
  have hab : a < b := by
    have : 0 < (energyG (f a) + 1) / γ := div_pos (by linarith [energyG_nonneg hfa_pos]) hγ
    linarith
  have hcontG : ContinuousOn (fun t => energyG (f t)) (Set.Icc a b) := fun t ht =>
    let ⟨v, hv, hd⟩ := htraj.2.2.2.2 t ht.1
    (hasDerivWithinAt_energyG hd hv.1).continuousWithinAt.mono (fun _ h => h.1)
  have hderG : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun τ => energyG (f τ)) (deriv (fun τ => energyG (f τ)) t) t ∧
      deriv (fun τ => energyG (f τ)) t ≤ -γ := by
    intro t ht
    obtain ⟨v, hv_mem, hd⟩ := htraj.2.2.2.2 t ht.1.le
    have hdg := hasDerivWithinAt_energyG hd hv_mem.1
    have hda : HasDerivAt (fun τ => energyG (f τ)) ((fun s => Real.log (f t s)) ⬝ᵥ v) t :=
      hdg.hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ h => h.1.le))
    obtain ⟨_, ht_sub, kt, hkt, rfl⟩ := hv_mem
    have hpt_mem : (f t, kt) ∈ L' ×ˢ Krates :=
      ⟨⟨hL_sub ⟨t, ht.1.le, rfl⟩, ht_sub, (hno t ht.1.le).le⟩, fun r _ => hkt r⟩
    have hle_max : F (f t, kt) ≤ -γ := by
      simpa [γ] using hpmax hpt_mem
    exact ⟨hda.deriv ▸ hda, hda.deriv.symm ▸ hle_max⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => energyG (f t))
    (deriv (fun t => energyG (f t))) hab hcontG (fun t ht => (hderG t ht).1)
  have h1 : (energyG (f b) - energyG (f a)) / (b - a) ≤ -γ := hslope ▸ (hderG c hc).2
  have h2 : energyG (f b) - energyG (f a) ≤ -γ * (b - a) := (div_le_iff₀ (sub_pos.mpr hab)).mp h1
  have h3 : -γ * (b - a) = -(energyG (f a) + 1) := by
    simp only [b, add_sub_cancel_left]
    field_simp [hγ.ne']
  have hfb_pos : ∀ s, 0 < f b s := (htraj.2.2.2.2 b hab.le).choose_spec.1.1
  linarith [energyG_nonneg hfb_pos]

/-- **Strongly endotactic networks are permanent** (Gopalkrishnan–Miller–Shiu 2014,
Theorem 1.1). Every strongly endotactic reaction network with real complexes and finitely many
species and reactions is permanent: for every tempering by compact intervals in `(0, ∞)` and every
positive `x₀`, every trajectory of the mass-action differential inclusion stays in a compact
subset of the positive orthant, and some compact subset of the positive orthant eventually
contains every trajectory defined on a ray.

Source: M. Gopalkrishnan, E. Miller, A. Shiu, SIAM J. Appl. Dyn. Syst. 13 (2014) 758–797,
Theorem 1.1. -/
theorem isPermanent_of_isStronglyEndotactic {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : RealExponentNetwork S ρ) (h : IsStronglyEndotactic N) :
    IsPermanent N := by
  classical
  intro lo hi hlo x₀ hx₀
  rcases isEmpty_or_nonempty S with hEmpty | hNonempty
  · refine ⟨fun _ _ _ _ => ⟨Set.univ, isCompact_univ, fun _ _ s => hEmpty.elim s,
      Set.subset_univ _⟩, Set.univ, isCompact_univ, fun _ _ s => hEmpty.elim s,
      fun a _ _ => ⟨a, fun _ _ => Set.mem_univ _⟩⟩
  · have hpers : ∀ I a f, IsTrajectory N lo hi x₀ I a f →
        ∃ K : Set (S → ℝ), IsCompact K ∧ (∀ y ∈ K, ∀ s, 0 < y s) ∧ f '' I ⊆ K := by
      intro I a f htraj
      have hfa_pos : ∀ s, 0 < f a s := (htraj.2.2.2.2 a htraj.2.1).choose_spec.1.1
      let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (f a)
      let β : ℝ := Finset.univ.sup' Finset.univ_nonempty (f a)
      have hα_pos : 0 < α := by
        obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (f a)
        rw [show α = f a s₀ from hs₀]
        exact hfa_pos s₀
      have hαβ : α ≤ β := by
        obtain ⟨s₀⟩ := hNonempty
        exact (Finset.inf'_le (f a) (Finset.mem_univ s₀)).trans
          (Finset.le_sup' (f a) (Finset.mem_univ s₀))
      obtain ⟨α', β', hα'_pos, -, hbox⟩ := uniform_box_containment h hlo hx₀ hα_pos hαβ
      refine ⟨Set.pi Set.univ fun _ => Set.Icc α' β',
        isCompact_univ_pi fun _ => isCompact_Icc,
        fun y hy s => lt_of_lt_of_le hα'_pos (hy s (Set.mem_univ s)).1, ?_⟩
      rintro _ ⟨t, ht, rfl⟩ s _
      exact hbox I a f htraj
        (fun s' => ⟨Finset.inf'_le (f a) (Finset.mem_univ s'),
          Finset.le_sup' (f a) (Finset.mem_univ s')⟩) t ht s
    refine ⟨hpers, ?_⟩
    obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_radius_log_dot_neg h hlo hx₀
    have hexp_le : Real.exp (-R₀) ≤ Real.exp R₀ := Real.exp_le_exp.mpr (by linarith)
    obtain ⟨α', β', hα'_pos, -, hbox⟩ :=
      uniform_box_containment h hlo hx₀ (Real.exp_pos (-R₀)) hexp_le
    refine ⟨Set.pi Set.univ fun _ => Set.Icc α' β',
      isCompact_univ_pi fun _ => isCompact_Icc,
      fun y hy s => lt_of_lt_of_le hα'_pos (hy s (Set.mem_univ s)).1, ?_⟩
    intro a f htraj
    obtain ⟨L, hL_comp, hL_pos, hL_sub⟩ := hpers (Set.Ici a) a f htraj
    obtain ⟨T, hT_ge, hT_norm⟩ := exists_hit_log_ball hR₀ htraj hL_comp hL_pos hL_sub
    have htrajT : IsTrajectory N lo hi x₀ (Set.Ici T) T f := by
      refine ⟨htraj.1.trans hT_ge, le_rfl, Set.ordConnected_Ici, fun _ ht => ht, fun t ht => ?_⟩
      obtain ⟨v, hv, hd⟩ := htraj.2.2.2.2 t (hT_ge.trans ht)
      exact ⟨v, hv, hd.mono (Set.Ici_subset_Ici.mpr hT_ge)⟩
    have hinitT : ∀ s, Real.exp (-R₀) ≤ f T s ∧ f T s ≤ Real.exp R₀ := by
      intro s
      have hfT_pos : 0 < f T s := (htraj.2.2.2.2 T hT_ge).choose_spec.1.1 s
      have hnorm_s : |Real.log (f T s)| ≤ R₀ := by
        have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (fun s => Real.log (f T s))) s
        rw [Real.norm_eq_abs] at h1
        exact h1.trans hT_norm
      have hbounds := abs_le.mp hnorm_s
      rw [← Real.exp_log hfT_pos]
      exact ⟨Real.exp_le_exp.mpr hbounds.1, Real.exp_le_exp.mpr hbounds.2⟩
    refine ⟨T, fun t ht s _ => hbox (Set.Ici T) T f htrajT hinitT t ht s⟩

/-- **Weakly reversible networks with one linkage class are permanent** (Gopalkrishnan–Miller–
Shiu 2014, Theorem 1.3). Every weakly reversible reaction network with real complexes, finitely
many species and reactions, and exactly one linkage class is permanent: for every tempering by
compact intervals in `(0, ∞)` and every positive `x₀`, every trajectory of the mass-action
differential inclusion stays in a compact subset of the positive orthant, and some compact subset
of the positive orthant eventually contains every trajectory defined on a ray.

Source: M. Gopalkrishnan, E. Miller, A. Shiu, SIAM J. Appl. Dyn. Syst. 13 (2014) 758–797,
Theorem 1.3. -/
theorem isPermanent_of_isWeaklyReversible_of_hasOneLinkageClass {S ρ : Type*}
    [Fintype S] [Fintype ρ] (N : RealExponentNetwork S ρ) (hwr : N.IsWeaklyReversible)
    (hone : HasOneLinkageClass N) :
    IsPermanent N :=
  isPermanent_of_isStronglyEndotactic N
    (isStronglyEndotactic_of_isWeaklyReversible_of_hasOneLinkageClass hwr hone)

end WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted
