/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.MassActionTiers
import Domains.Biology.Dynamics.DeficiencyZero.API
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bounded trajectories of every weakly reversible network with one linkage class

Anderson states his boundedness theorem and his permanence corollary for chemical reaction networks
in his sense: every species occurs in some complex, no reaction has equal source and product, and no
two reactions have the same source and product (arXiv:1104.4992v2, Definition 2.1)
(not read; unverified). Each theorem here says that one of these two results, assumed for all such
networks, implies the same result for every weakly reversible network with finitely many species and
reactions and exactly one linkage class; that conclusion is the first or the second statement of the
ATLAS roadmap page *Bounded trajectories of weakly reversible single-linkage-class mass action
systems*.

## Main results

* `limsup_norm_lt_top_of_reduced`: if the boundedness theorem holds for every network meeting the
  three conditions, it holds for every weakly reversible network with one linkage class.
* `exists_lt_liminf_and_limsup_lt_of_reduced`: if the permanence corollary holds for every network
  meeting the three conditions, it holds for every weakly reversible network with one linkage
  class.

## References

* [D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class reaction
  systems* (arXiv:1104.4992v2)][anderson2011boundedness] (not read; unverified)
-/

public section

open Filter MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork

namespace Domains.Biology.Dynamics.WeaklyReversibleBoundedness

universe u v

variable {S : Type u} {ρ : Type v}

/-! ### The reduced network -/

-- The reduced network keeps the species that occur in a reaction with different source and
-- product, and the reactions with different source and product, merged when their restricted
-- complexes agree; merged reactions add their rates.

-- The species occurring in a reaction whose source and product differ.
private def Used (N : ReactionNetwork S ρ) (s : S) : Prop :=
  ∃ r, N.src r ≠ N.prod r ∧ (N.src r s ≠ 0 ∨ N.prod r s ≠ 0)

-- The pair of restricted complexes of a reaction whose source and product differ.
private def pairOf (N : ReactionNetwork S ρ) (r : {r : ρ // N.src r ≠ N.prod r}) :
    ({s // Used N s} → ℕ) × ({s // Used N s} → ℕ) :=
  (fun s => N.src r.1 s, fun s => N.prod r.1 s)

private abbrev RedReaction (N : ReactionNetwork S ρ) := Quotient (Setoid.ker (pairOf N))

private noncomputable instance instDecidablePredUsed (N : ReactionNetwork S ρ) :
    DecidablePred (Used N) :=
  Classical.decPred _

private noncomputable instance instDecidableEqRedReaction (N : ReactionNetwork S ρ) :
    DecidableEq (RedReaction N) :=
  Classical.decEq _

private noncomputable instance instFintypeRedReaction [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) : Fintype (RedReaction N) :=
  @Quotient.fintype _ _ _ (Classical.decRel _)

private def reduced (N : ReactionNetwork S ρ) :
    ReactionNetwork {s // Used N s} (RedReaction N) where
  src := Quotient.lift (fun r => (pairOf N r).1) fun _ _ h => congrArg Prod.fst h
  prod := Quotient.lift (fun r => (pairOf N r).2) fun _ _ h => congrArg Prod.snd h

private noncomputable def mergedRates [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (q : RedReaction N) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : {r : ρ // N.src r ≠ N.prod r} => Quotient.mk _ r = q), k r.1

variable {N : ReactionNetwork S ρ}

private theorem reactionVector_eq_zero_of_not_used (r : ρ) {s : S} (hs : ¬Used N s) :
    (N.prod r s : ℝ) - N.src r s = 0 := by
  by_cases hr : N.src r = N.prod r
  · rw [hr, sub_self]
  · have h1 : N.src r s = 0 := by_contra fun h => hs ⟨r, hr, Or.inl h⟩
    have h2 : N.prod r s = 0 := by_contra fun h => hs ⟨r, hr, Or.inr h⟩
    simp [h1, h2]

private theorem massActionField_eq_zero_of_not_used [Fintype S] [Fintype ρ] (k : ρ → ℝ)
    (x : S → ℝ) {s : S} (hs : ¬Used N s) : N.massActionField k x s = 0 :=
  Finset.sum_eq_zero fun r _ => by rw [reactionVector_eq_zero_of_not_used r hs, mul_zero]

private theorem prod_used [Fintype S] {r : ρ} (hr : N.src r ≠ N.prod r) (x : S → ℝ) :
    ∏ s : {s // Used N s}, x s ^ N.src r s = ∏ s, x s ^ N.src r s := by
  refine (Finset.prod_subtype (p := Used N) (Finset.univ.filter (Used N)) (fun s => by simp)
    (fun s => x s ^ N.src r s)).symm.trans ?_
  exact Finset.prod_filter_of_ne fun s _ h =>
    ⟨r, hr, Or.inl fun h0 => h (by rw [h0, pow_zero])⟩

private theorem massActionField_reduced [Fintype S] [Fintype ρ] (k : ρ → ℝ) (x : S → ℝ)
    (s : {s // Used N s}) :
    (reduced N).massActionField (mergedRates N k) (fun s' => x s') s =
      N.massActionField k x s := by
  have hinner : ∀ q : RedReaction N, ∑ r ∈ Finset.univ.filter
      (fun r : {r : ρ // N.src r ≠ N.prod r} => Quotient.mk _ r = q),
      k r.1 * (∏ s' : {s // Used N s}, x s' ^ (reduced N).src q s') *
        (((reduced N).prod q s : ℝ) - (reduced N).src q s) =
      ∑ r ∈ Finset.univ.filter
        (fun r : {r : ρ // N.src r ≠ N.prod r} => Quotient.mk _ r = q),
      k r.1 * (∏ s', x s' ^ N.src r.1 s') * ((N.prod r.1 s : ℝ) - N.src r.1 s) := by
    intro q
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain rfl := (Finset.mem_filter.1 hr).2
    rw [← prod_used r.2]
    rfl
  simp only [ReactionNetwork.massActionField, mergedRates, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun q _ => hinner q).trans ?_
  rw [Finset.sum_fiberwise Finset.univ (fun r => Quotient.mk (Setoid.ker (pairOf N)) r)
    (fun r : {r : ρ // N.src r ≠ N.prod r} =>
      k r.1 * (∏ s', x s' ^ N.src r.1 s') * ((N.prod r.1 s : ℝ) - N.src r.1 s))]
  rw [← Finset.sum_filter_of_ne (p := fun r : ρ => N.src r ≠ N.prod r) fun r _ h hr => h (by
    rw [hr, sub_self, mul_zero])]
  exact (Finset.sum_subtype (p := fun r : ρ => N.src r ≠ N.prod r)
    (Finset.univ.filter fun r : ρ => N.src r ≠ N.prod r) (fun r => by simp)
    (fun r => k r * (∏ s', x s' ^ N.src r s') * ((N.prod r s : ℝ) - N.src r s))).symm

private theorem hasBoundedKinetics_merged [Fintype S] [Fintype ρ] {κ : ℝ → ρ → ℝ}
    (hκ : HasBoundedKinetics κ) : HasBoundedKinetics fun t => mergedRates N (κ t) := by
  obtain ⟨η, hη, h⟩ := hasBoundedKinetics_iff.1 hκ
  have hm : (1 : ℝ) ≤ Fintype.card ρ + 1 := by linarith [(Fintype.card ρ).cast_nonneg (α := ℝ)]
  refine hasBoundedKinetics_iff.2 ⟨η / (Fintype.card ρ + 1), by positivity, fun t ht q => ?_⟩
  induction q using Quotient.ind with
  | _ r₀ =>
  have hmem : r₀ ∈ Finset.univ.filter (fun r : {r : ρ // N.src r ≠ N.prod r} =>
      Quotient.mk (Setoid.ker (pairOf N)) r = Quotient.mk (Setoid.ker (pairOf N)) r₀) := by simp
  have hpos : ∀ r, 0 < κ t r := fun r => hη.trans (h t ht r).1
  constructor
  · calc η / (Fintype.card ρ + 1) ≤ η := div_le_self hη.le hm
      _ < κ t r₀.1 := (h t ht r₀.1).1
      _ ≤ mergedRates N (κ t) (Quotient.mk _ r₀) :=
        Finset.single_le_sum (f := fun r => κ t r.1) (fun r _ => (hpos r.1).le) hmem
  · calc mergedRates N (κ t) (Quotient.mk _ r₀)
        < ∑ _r ∈ Finset.univ.filter (fun r : {r : ρ // N.src r ≠ N.prod r} =>
          Quotient.mk (Setoid.ker (pairOf N)) r = Quotient.mk (Setoid.ker (pairOf N)) r₀), 1 / η :=
          Finset.sum_lt_sum_of_nonempty ⟨r₀, hmem⟩ fun r _ => (h t ht r.1).2
      _ ≤ Fintype.card ρ * (1 / η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.card_filter_le _ _).trans
            ((Finset.card_univ).trans_le (Fintype.card_subtype_le _))
      _ ≤ (Fintype.card ρ + 1) * (1 / η) := by gcongr; linarith
      _ = 1 / (η / (Fintype.card ρ + 1)) := by field_simp

/-! ### Structure of the reduced network -/

private theorem reduced_species (s : {s // Used N s}) :
    ∃ q, (reduced N).src q s ≠ 0 ∨ (reduced N).prod q s ≠ 0 := by
  obtain ⟨r, hr, h⟩ := s.2
  exact ⟨Quotient.mk _ ⟨r, hr⟩, h⟩

private theorem reduced_src_ne_prod (q : RedReaction N) :
    (reduced N).src q ≠ (reduced N).prod q := by
  induction q using Quotient.ind with
  | _ r =>
  intro h
  obtain ⟨s, hs⟩ := Function.ne_iff.1 r.2
  have hu : Used N s := by
    by_cases h0 : N.src r.1 s = 0
    · exact ⟨r.1, r.2, Or.inr fun h1 => hs (h0.trans h1.symm)⟩
    · exact ⟨r.1, r.2, Or.inl h0⟩
  exact hs (congrFun h ⟨s, hu⟩)

private theorem reduced_injective :
    Function.Injective fun q => ((reduced N).src q, (reduced N).prod q) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.ind with
  | _ a =>
  induction q₂ using Quotient.ind with
  | _ b => exact Quotient.sound h

private theorem exists_eq_of_mem_complexes_reduced {c : {s // Used N s} → ℕ}
    (hc : c ∈ (reduced N).complexes) :
    ∃ y ∈ N.complexes, c = fun s : {s // Used N s} => y s := by
  rcases hc with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> induction q using Quotient.ind
  · exact ⟨_, src_mem_complexes _, rfl⟩
  · exact ⟨_, prod_mem_complexes _, rfl⟩

private theorem reflTransGen_reduced {y y' : S → ℕ} (h : Relation.ReflTransGen N.Reacts y y') :
    Relation.ReflTransGen (reduced N).Reacts (fun s : {s // Used N s} => y s)
      (fun s : {s // Used N s} => y' s) := by
  refine Relation.ReflTransGen.lift' (p := (reduced N).Reacts)
    (fun y : S → ℕ => fun s : {s // Used N s} => y s) (fun a b hab => ?_) _ _ h
  obtain ⟨r, rfl, rfl⟩ := hab
  change Relation.ReflTransGen (reduced N).Reacts (fun s : {s // Used N s} => N.src r s)
    (fun s : {s // Used N s} => N.prod r s)
  by_cases hr : N.src r = N.prod r
  · rw [hr]
  · exact .single ⟨Quotient.mk (Setoid.ker (pairOf N)) ⟨r, hr⟩, rfl, rfl⟩

private theorem reflTransGen_of_isWeaklyReversible [Finite ρ] (hwr : N.IsWeaklyReversible)
    (hone : N.numLinkageClasses = 1) {y y' : S → ℕ} (hy : y ∈ N.complexes)
    (hy' : y' ∈ N.complexes) : Relation.ReflTransGen N.Reacts y y' := by
  have hsub := (Nat.card_eq_one_iff_unique.1 hone).1
  exact isWeaklyReversible_iff_reachable.1 hwr ⟨y, hy⟩ ⟨y', hy'⟩
    (SimpleGraph.ConnectedComponent.eq.1 (Subsingleton.elim _ _))

private theorem isWeaklyReversible_and_numLinkageClasses {S' ρ' : Type*} [Finite ρ']
    {N' : ReactionNetwork S' ρ'} (hne : N'.complexes.Nonempty)
    (h : ∀ y ∈ N'.complexes, ∀ y' ∈ N'.complexes, Relation.ReflTransGen N'.Reacts y y') :
    N'.IsWeaklyReversible ∧ N'.numLinkageClasses = 1 := by
  refine ⟨fun r => h _ (prod_mem_complexes r) _ (src_mem_complexes r), ?_⟩
  obtain ⟨c, hc⟩ := hne
  rw [numLinkageClasses, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun C D => ?_⟩, ⟨N'.linkageGraph.connectedComponentMk ⟨c, hc⟩⟩⟩
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h a =>
  induction D using SimpleGraph.ConnectedComponent.ind with
  | h b =>
    exact SimpleGraph.ConnectedComponent.eq.2 (reachable_of_reflTransGen (h _ a.2 _ b.2) a.2).2

private theorem reduced_isWeaklyReversible [Finite ρ] (hwr : N.IsWeaklyReversible)
    (hone : N.numLinkageClasses = 1) (hmov : ∃ r, N.src r ≠ N.prod r) :
    (reduced N).IsWeaklyReversible ∧ (reduced N).numLinkageClasses = 1 := by
  classical
  obtain ⟨r₀, hr₀⟩ := hmov
  refine isWeaklyReversible_and_numLinkageClasses
    ⟨_, src_mem_complexes (Quotient.mk (Setoid.ker (pairOf N)) ⟨r₀, hr₀⟩)⟩ fun c hc c' hc' => ?_
  obtain ⟨y, hy, rfl⟩ := exists_eq_of_mem_complexes_reduced hc
  obtain ⟨y', hy', rfl⟩ := exists_eq_of_mem_complexes_reduced hc'
  exact reflTransGen_reduced (reflTransGen_of_isWeaklyReversible hwr hone hy hy')

/-! ### Stoichiometric subspaces and trajectories -/

private theorem eq_zero_of_mem_stoichiometricSubspace {v : S → ℝ}
    (hv : v ∈ N.stoichiometricSubspace) {s : S} (hs : ¬Used N s) : v s = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨r, rfl⟩ := hv; exact reactionVector_eq_zero_of_not_used r hs
  | zero => rfl
  | add u w _ _ hu hw => simp [hu, hw]
  | smul c u _ hu => simp [hu]

private theorem restrict_mem_stoichiometricSubspace {v : S → ℝ}
    (hv : v ∈ N.stoichiometricSubspace) :
    (fun s : {s // Used N s} => v s) ∈ (reduced N).stoichiometricSubspace := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, rfl⟩ := hv
    by_cases hr : N.src r = N.prod r
    · have h0 : (fun s : {s // Used N s} => (N.prod r s : ℝ) - N.src r s) = 0 := by
        funext s; simp [hr]
      rw [h0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨Quotient.mk _ ⟨r, hr⟩, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add u w _ _ hu hw => exact Submodule.add_mem _ hu hw
  | smul c u _ hu => exact Submodule.smul_mem _ c hu

private theorem extend_mem_stoichiometricSubspace {v : {s // Used N s} → ℝ}
    (hv : v ∈ (reduced N).stoichiometricSubspace) :
    (fun s => if h : Used N s then v ⟨s, h⟩ else 0) ∈ N.stoichiometricSubspace := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨q, rfl⟩ := hv
    induction q using Quotient.ind with
    | _ r =>
    have hmem : (fun s => (N.prod r.1 s : ℝ) - N.src r.1 s) ∈ N.stoichiometricSubspace :=
      Submodule.subset_span ⟨r.1, rfl⟩
    convert hmem using 1
    funext s
    split_ifs with h
    · rfl
    · exact (reactionVector_eq_zero_of_not_used r.1 h).symm
  | zero => convert Submodule.zero_mem _ using 1; funext s; split_ifs <;> rfl
  | add u w _ _ hu hw =>
    convert Submodule.add_mem _ hu hw using 1; funext s; by_cases h : Used N s <;> simp [h]
  | smul c u _ hu =>
    convert Submodule.smul_mem _ c hu using 1; funext s; by_cases h : Used N s <;> simp [h]

private theorem trajectory_eq_of_not_used [Fintype S] [Fintype ρ] {κ : ℝ → ρ → ℝ}
    {x₀ : S → ℝ} {φ : ℝ → S → ℝ} (hφ : N.IsMassActionTrajectory κ x₀ φ) {s : S}
    (hs : ¬Used N s) {t : ℝ} (ht : 0 ≤ t) : φ t s = x₀ s := by
  have hd : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun τ => φ τ s) 0 (Set.Ici 0) τ := fun τ hτ => by
    have h := hasDerivWithinAt_pi.1 ((isMassActionTrajectory_iff.1 hφ).2 τ hτ) s
    rwa [massActionField_eq_zero_of_not_used _ _ hs] at h
  have hc : ContinuousOn (fun τ => φ τ s) (Set.Icc 0 t) := fun τ hτ =>
    (hd τ hτ.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  rw [constant_of_has_deriv_right_zero hc
    (fun τ hτ => (hd τ hτ.1).mono (Set.Ici_subset_Ici.2 hτ.1)) t ⟨ht, le_rfl⟩,
    (isMassActionTrajectory_iff.1 hφ).1]

private theorem isMassActionTrajectory_restrict [Fintype S] [Fintype ρ] {κ : ℝ → ρ → ℝ}
    {x₀ : S → ℝ} {φ : ℝ → S → ℝ} (hφ : N.IsMassActionTrajectory κ x₀ φ) :
    (reduced N).IsMassActionTrajectory (fun t => mergedRates N (κ t)) (fun s => x₀ s)
      (fun t s => φ t s) := by
  rw [isMassActionTrajectory_iff] at hφ ⊢
  refine ⟨by funext s; exact congrFun hφ.1 s, fun t ht => hasDerivWithinAt_pi.2 fun s => ?_⟩
  rw [massActionField_reduced]
  exact hasDerivWithinAt_pi.1 (hφ.2 t ht) s

private theorem isMassActionTrajectory_extend [Fintype S] [Fintype ρ] {κ : ℝ → ρ → ℝ}
    {x₀ : {s // Used N s} → ℝ} {φ : ℝ → {s // Used N s} → ℝ} (c : S → ℝ)
    (hφ : (reduced N).IsMassActionTrajectory (fun t => mergedRates N (κ t)) x₀ φ) :
    N.IsMassActionTrajectory κ (fun s => if h : Used N s then x₀ ⟨s, h⟩ else c s)
      (fun t s => if h : Used N s then φ t ⟨s, h⟩ else c s) := by
  rw [isMassActionTrajectory_iff] at hφ ⊢
  refine ⟨by funext s; by_cases h : Used N s <;> simp [h, hφ.1],
    fun t ht => hasDerivWithinAt_pi.2 fun s => ?_⟩
  by_cases h : Used N s
  · simp only [h, dite_true]
    have hres : (fun s' : {s // Used N s} =>
        (fun s => if h : Used N s then φ t ⟨s, h⟩ else c s) s') = φ t := by
      funext s'; simp [s'.2]
    rw [← massActionField_reduced (κ t) _ ⟨s, h⟩, hres]
    exact hasDerivWithinAt_pi.1 (hφ.2 t ht) ⟨s, h⟩
  · simp only [h, dite_false]
    rw [massActionField_eq_zero_of_not_used _ _ h]
    exact hasDerivWithinAt_const _ _ _

/-! ### Main results -/

/-- **Boundedness for every weakly reversible network with one linkage class, from reduced ones.**
Call a reaction network with finitely many species and reactions, reaction $r$ turning the
complex $y_r$ into the complex $y'_r$ (vectors of natural numbers indexed by the species),
*reduced* when every species has a positive coefficient in some complex, no reaction has
$y_r = y'_r$, and distinct reactions have distinct pairs $(y_r, y'_r)$. A network is weakly
reversible when for every reaction $y \to y'$ there is a directed path of reactions from $y'$ back
to $y$; its linkage classes are the connected components of the graph on its complexes (the
sources and products of its reactions) in which two distinct complexes are adjacent when one
reacts to the other. Rate functions $\kappa_r(t)$, $t \in \mathbb{R}$, are bounded when some
$\eta > 0$ has $\eta < \kappa_r(t) < 1/\eta$ for every reaction $r$ and every $t \ge 0$. With such
rates, a trajectory from $x_0$ is a map $\phi$ from $\mathbb{R}$ to the real vectors indexed by
the species with $\phi(0) = x_0$ that, at every $t \ge 0$, has derivative
$\sum_r \kappa_r(t)\, \phi(t)^{y_r}\, (y'_r - y_r)$ within $[0, \infty)$, where
$\phi(t)^{y_r} = \prod_s \phi_s(t)^{y_{r,s}}$ with natural powers. Suppose that, for every reduced
weakly reversible network with exactly one linkage class and every choice of bounded rate
functions, every trajectory from a point with positive coordinates satisfies
$\limsup_{t \to \infty} |\phi(t)| < \infty$, where $|x| = \max_s |x_s|$ and the upper limit is
taken in the extended real line. Then the same holds for every weakly reversible network $N$
with finitely many species and reactions and exactly one linkage class, reduced or not: every
trajectory $\phi$ of $N$ with bounded rate functions from a point $x_0$ with positive coordinates
satisfies $\limsup_{t \to \infty} |\phi(t)| < \infty$.

Source: the conclusion is the first statement of the ATLAS roadmap page *Bounded trajectories of
weakly reversible single-linkage-class mass action systems*; the hypothesis is the boundedness
theorem of [D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class
reaction systems* (arXiv:1104.4992v2, Theorem 3.12)][anderson2011boundedness]
(not read; unverified), whose networks satisfy the three conditions of a reduced network by its
Definition 2.1 (not read; unverified); the implication is derived here. -/
theorem limsup_norm_lt_top_of_reduced [Fintype S] [Fintype ρ]
    (hsrc : ∀ {S' : Type u} {ρ' : Type v} [Fintype S'] [Fintype ρ'] (N' : ReactionNetwork S' ρ'),
      (∀ s, ∃ r, N'.src r s ≠ 0 ∨ N'.prod r s ≠ 0) → (∀ r, N'.src r ≠ N'.prod r) →
      Function.Injective (fun r => (N'.src r, N'.prod r)) → N'.IsWeaklyReversible →
      N'.numLinkageClasses = 1 → ∀ {κ' : ℝ → ρ' → ℝ}, HasBoundedKinetics κ' →
      ∀ {x₀' : S' → ℝ}, (∀ s, 0 < x₀' s) → ∀ {φ' : ℝ → S' → ℝ},
      N'.IsMassActionTrajectory κ' x₀' φ' → limsup (fun t => ((‖φ' t‖ : ℝ) : EReal)) atTop < ⊤)
    (N : ReactionNetwork S ρ) (hwr : N.IsWeaklyReversible) (hone : N.numLinkageClasses = 1)
    {κ : ℝ → ρ → ℝ} (hκ : HasBoundedKinetics κ) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s)
    {φ : ℝ → S → ℝ} (hφ : N.IsMassActionTrajectory κ x₀ φ) :
    limsup (fun t => ((‖φ t‖ : ℝ) : EReal)) atTop < ⊤ := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ᶠ t in atTop, ∀ s, Used N s → |φ t s| ≤ B := by
    by_cases hmov : ∃ r, N.src r ≠ N.prod r
    · obtain ⟨hwr', hone'⟩ := reduced_isWeaklyReversible hwr hone hmov
      have h := hsrc (reduced N) reduced_species reduced_src_ne_prod reduced_injective hwr' hone'
        (hasBoundedKinetics_merged hκ) (fun s => hx₀ s) (isMassActionTrajectory_restrict hφ)
      obtain ⟨B, hBl, -⟩ := EReal.lt_iff_exists_real_btwn.1 h
      refine ⟨B, (eventually_lt_of_limsup_lt hBl).mono fun t ht s hs => ?_⟩
      have h1 := norm_le_pi_norm (fun s' : {s // Used N s} => φ t s')
        (⟨s, hs⟩ : {s // Used N s})
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (EReal.coe_lt_coe_iff.1 ht).le
    · exact ⟨0, Eventually.of_forall fun t s hs =>
        absurd hs fun ⟨r, hr, _⟩ => hmov ⟨r, hr⟩⟩
  refine lt_of_le_of_lt (limsup_le_of_le (h := ?_)) (EReal.coe_lt_top (max B ‖x₀‖))
  filter_upwards [hB, eventually_ge_atTop 0] with t ht ht0
  refine EReal.coe_le_coe_iff.2 ((pi_norm_le_iff_of_nonneg
    (le_max_of_le_right (norm_nonneg _))).2 fun s => ?_)
  by_cases hs : Used N s
  · rw [Real.norm_eq_abs]; exact (ht s hs).trans (le_max_left _ _)
  · rw [trajectory_eq_of_not_used hφ hs ht0]
    exact (norm_le_pi_norm x₀ s).trans (le_max_right _ _)

/-- **Permanence for every weakly reversible network with one linkage class, from reduced ones.**
Call a reaction network with finitely many species and reactions, reaction $r$ turning the
complex $y_r$ into the complex $y'_r$ (vectors of natural numbers indexed by the species),
*reduced* when every species has a positive coefficient in some complex, no reaction has
$y_r = y'_r$, and distinct reactions have distinct pairs $(y_r, y'_r)$. A network is weakly
reversible when for every reaction $y \to y'$ there is a directed path of reactions from $y'$ back
to $y$; its linkage classes are the connected components of the graph on its complexes (the
sources and products of its reactions) in which two distinct complexes are adjacent when one
reacts to the other. Rate functions $\kappa_r(t)$, $t \in \mathbb{R}$, are bounded when some
$\eta > 0$ has $\eta < \kappa_r(t) < 1/\eta$ for every reaction $r$ and every $t \ge 0$. With such
rates, a trajectory from $x_0$ is a map $\phi$ from $\mathbb{R}$ to the real vectors indexed by
the species with $\phi(0) = x_0$ that, at every $t \ge 0$, has derivative
$\sum_r \kappa_r(t)\, \phi(t)^{y_r}\, (y'_r - y_r)$ within $[0, \infty)$, where
$\phi(t)^{y_r} = \prod_s \phi_s(t)^{y_{r,s}}$ with natural powers. For $c_0$ with positive
coordinates, let $P(c_0)$ be the set of points $x$ with positive coordinates such that $x - c_0$
lies in the span of the reaction vectors $y'_r - y_r$. Suppose that the following holds for every
reduced weakly reversible network with exactly one linkage class, every choice of bounded rate
functions and every $c_0$ with positive coordinates: if some $\delta > 0$ has
$\liminf_{t \to \infty} \phi_s(t) > \delta$ for every species $s$ and every trajectory $\phi$
from a point of $P(c_0)$, then some $\varrho > 0$ has
$\varrho < \liminf_{t \to \infty} \phi_s(t) \le \limsup_{t \to \infty} \phi_s(t) < 1/\varrho$
for every species $s$ and every trajectory $\phi$ from a point of $P(c_0)$. Then the same holds
for every weakly reversible network $N$ with finitely many species and reactions and exactly one
linkage class, reduced or not, every choice of bounded rate functions and every $c_0$ with
positive coordinates. Lower and upper limits are taken in the extended real line.

Source: the conclusion is the second statement of the ATLAS roadmap page *Bounded trajectories of
weakly reversible single-linkage-class mass action systems*; the hypothesis is the permanence
corollary of [D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage
class reaction systems* (arXiv:1104.4992v2, Corollary 3.15)][anderson2011boundedness]
(not read; unverified), whose networks satisfy the three conditions of a reduced network by its
Definition 2.1 (not read; unverified); the implication is derived here. -/
theorem exists_lt_liminf_and_limsup_lt_of_reduced [Fintype S] [Fintype ρ]
    (hsrc : ∀ {S' : Type u} {ρ' : Type v} [Fintype S'] [Fintype ρ'] (N' : ReactionNetwork S' ρ'),
      (∀ s, ∃ r, N'.src r s ≠ 0 ∨ N'.prod r s ≠ 0) → (∀ r, N'.src r ≠ N'.prod r) →
      Function.Injective (fun r => (N'.src r, N'.prod r)) → N'.IsWeaklyReversible →
      N'.numLinkageClasses = 1 → ∀ {κ' : ℝ → ρ' → ℝ}, HasBoundedKinetics κ' →
      ∀ {c₀' : S' → ℝ}, (∀ s, 0 < c₀' s) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ x₀ ∈ N'.stoichiometricCompatibilityClass c₀', (∀ s, 0 < x₀ s) →
        ∀ φ, N'.IsMassActionTrajectory κ' x₀ φ → ∀ s,
          (δ : EReal) < liminf (fun t => (φ t s : EReal)) atTop) →
      ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ x₀ ∈ N'.stoichiometricCompatibilityClass c₀', (∀ s, 0 < x₀ s) →
        ∀ φ, N'.IsMassActionTrajectory κ' x₀ φ → ∀ s,
          (ϱ : EReal) < liminf (fun t => (φ t s : EReal)) atTop ∧
            liminf (fun t => (φ t s : EReal)) atTop ≤ limsup (fun t => (φ t s : EReal)) atTop ∧
            limsup (fun t => (φ t s : EReal)) atTop < ((1 / ϱ : ℝ) : EReal))
    (N : ReactionNetwork S ρ) (hwr : N.IsWeaklyReversible) (hone : N.numLinkageClasses = 1)
    {κ : ℝ → ρ → ℝ} (hκ : HasBoundedKinetics κ) {c₀ : S → ℝ} (hc₀ : ∀ s, 0 < c₀ s)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ ∈ N.stoichiometricCompatibilityClass c₀, (∀ s, 0 < x₀ s) →
      ∀ φ, N.IsMassActionTrajectory κ x₀ φ → ∀ s,
        (δ : EReal) < liminf (fun t => (φ t s : EReal)) atTop) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ x₀ ∈ N.stoichiometricCompatibilityClass c₀, (∀ s, 0 < x₀ s) →
      ∀ φ, N.IsMassActionTrajectory κ x₀ φ → ∀ s,
        (ϱ : EReal) < liminf (fun t => (φ t s : EReal)) atTop ∧
          liminf (fun t => (φ t s : EReal)) atTop ≤ limsup (fun t => (φ t s : EReal)) atTop ∧
          limsup (fun t => (φ t s : EReal)) atTop < ((1 / ϱ : ℝ) : EReal) := by
  classical
  obtain ⟨ϱ₁, hϱ₁, h₁⟩ : ∃ ϱ₁ : ℝ, 0 < ϱ₁ ∧
      ∀ x₀ ∈ N.stoichiometricCompatibilityClass c₀, (∀ s, 0 < x₀ s) →
      ∀ φ, N.IsMassActionTrajectory κ x₀ φ → ∀ s, Used N s →
        (ϱ₁ : EReal) < liminf (fun t => (φ t s : EReal)) atTop ∧
          liminf (fun t => (φ t s : EReal)) atTop ≤ limsup (fun t => (φ t s : EReal)) atTop ∧
          limsup (fun t => (φ t s : EReal)) atTop < ((1 / ϱ₁ : ℝ) : EReal) := by
    by_cases hmov : ∃ r, N.src r ≠ N.prod r
    · obtain ⟨hwr', hone'⟩ := reduced_isWeaklyReversible hwr hone hmov
      obtain ⟨δ, hδpos, hδ⟩ := hδ
      obtain ⟨ϱ, hϱ, h⟩ := hsrc (reduced N) reduced_species reduced_src_ne_prod reduced_injective
        hwr' hone' (hasBoundedKinetics_merged hκ) (c₀' := fun s => c₀ s) (fun s => hc₀ s)
        ⟨δ, hδpos, fun x₀ hx₀ hpos φ hφ s => by
          have hmem : (fun s => if h : Used N s then x₀ ⟨s, h⟩ else c₀ s) ∈
              N.stoichiometricCompatibilityClass c₀ := by
            refine ⟨fun s => ?_, ?_⟩
            · by_cases h : Used N s
              · simpa [h] using hx₀.1 ⟨s, h⟩
              · simpa [h] using (hc₀ s).le
            · convert extend_mem_stoichiometricSubspace hx₀.2 using 1
              funext s; by_cases h : Used N s <;> simp [h]
          have hp : ∀ s, 0 < (fun s => if h : Used N s then x₀ ⟨s, h⟩ else c₀ s) s := fun s => by
            by_cases h : Used N s
            · simpa [h] using hpos ⟨s, h⟩
            · simpa [h] using hc₀ s
          simpa [s.2] using hδ _ hmem hp _ (isMassActionTrajectory_extend c₀ hφ) s⟩
      refine ⟨ϱ, hϱ, fun x₀ hx₀ hpos φ hφ s hs => ?_⟩
      exact h _ ⟨fun s => hx₀.1 s, restrict_mem_stoichiometricSubspace hx₀.2⟩ (fun s => hpos s) _
        (isMassActionTrajectory_restrict hφ) ⟨s, hs⟩
    · exact ⟨1, one_pos, fun _ _ _ _ _ s hs => absurd hs fun ⟨r, hr, _⟩ => hmov ⟨r, hr⟩⟩
  set M : ℝ := ∑ s, (c₀ s + (c₀ s)⁻¹)
  have hM : ∀ s, c₀ s + (c₀ s)⁻¹ ≤ M := fun s =>
    Finset.single_le_sum (f := fun s => c₀ s + (c₀ s)⁻¹)
      (fun s _ => (add_pos (hc₀ s) (inv_pos.2 (hc₀ s))).le) (Finset.mem_univ s)
  have hM0 : 0 < M + 1 := by
    linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) =>
      (add_pos (hc₀ s) (inv_pos.2 (hc₀ s))).le]
  have hmin : 0 < min ϱ₁ (1 / (M + 1)) := lt_min hϱ₁ (by positivity)
  refine ⟨min ϱ₁ (1 / (M + 1)), hmin, fun x₀ hx₀ hpos φ hφ s => ?_⟩
  by_cases hs : Used N s
  · obtain ⟨h1, h2, h3⟩ := h₁ x₀ hx₀ hpos φ hφ s hs
    exact ⟨(EReal.coe_le_coe_iff.2 (min_le_left _ _)).trans_lt h1, h2,
      h3.trans_le (EReal.coe_le_coe_iff.2 (one_div_le_one_div_of_le hmin (min_le_left _ _)))⟩
  · have hx : x₀ s = c₀ s := by
      have h := eq_zero_of_mem_stoichiometricSubspace hx₀.2 hs
      simpa [sub_eq_zero] using h
    have hev : (fun t => (φ t s : EReal)) =ᶠ[atTop] fun _ => ((c₀ s : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [trajectory_eq_of_not_used hφ hs ht, hx]
    rw [liminf_congr hev, limsup_congr hev, liminf_const, limsup_const]
    have hcs := hc₀ s
    have hinv : (c₀ s)⁻¹ < M + 1 := by linarith [hM s]
    refine ⟨EReal.coe_lt_coe_iff.2 ?_, le_rfl, EReal.coe_lt_coe_iff.2 ?_⟩
    · calc min ϱ₁ (1 / (M + 1)) ≤ 1 / (M + 1) := min_le_right _ _
        _ < 1 / (c₀ s)⁻¹ := one_div_lt_one_div_of_lt (inv_pos.2 hcs) hinv
        _ = c₀ s := by rw [one_div, inv_inv]
    · calc c₀ s < M + 1 := by linarith [hM s, inv_pos.2 hcs]
        _ = 1 / (1 / (M + 1)) := by rw [one_div_one_div]
        _ ≤ 1 / min ϱ₁ (1 / (M + 1)) := one_div_le_one_div_of_le hmin (min_le_right _ _)

end Domains.Biology.Dynamics.WeaklyReversibleBoundedness
