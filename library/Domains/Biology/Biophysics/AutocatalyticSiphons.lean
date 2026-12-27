/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.PolynomialNetworks.RealExponent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.TFAE
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Drainable and self-replicable siphons of reaction networks

For a reaction network whose complexes are real vectors, a dilution of a reaction `y → y'` by a
nonnegative vector `w` is the reaction `y + w → y' + w`, and a reaction pathway is a finite
sequence of dilutions. A set `T` of species is self-replicable (respectively drainable) when some
pathway strictly increases (respectively decreases) every species of `T`, and critical when no
nonzero nonnegative conservation law has its support in `T`.

`isCritical_tfae` gives two equivalent forms of criticality. For a positive network,
`criticalSiphons_drainable_selfReplicable` proves that drainable and self-replicable sets are
critical, that a minimal critical siphon is drainable or self-replicable, and that for a
consistent network the three notions agree. Solutions of the mass-action system and persistence
are defined as well, for the persistence of networks without drainable siphons.

## References

* [A. Deshpande and M. Gopalkrishnan,
  *Autocatalysis in reaction networks*][deshpande2014autocatalysis]
-/

public section

open MathlibExt.Biology.Dynamics Filter

namespace Domains.Biology.Biophysics.AutocatalyticSiphons

variable {S ρ : Type*}

/-- **Positive reaction network.** A reaction network with real complexes is positive when the
reactant complex and the product complex of every reaction lie in the closed nonnegative orthant
$\mathbb{R}_{\ge 0}^S$.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Definition 2.3(2a) and Definition 2.9(1))][deshpande2014autocatalysis]. -/
def IsPositive (N : RealExponentNetwork S ρ) : Prop :=
  ∀ r s, 0 ≤ N.src r s ∧ 0 ≤ N.prod r s

/-- **Dilution of a reaction.** For a reaction network with real complexes, a reaction
$z \to z'$ between real vectors is a dilution when, for some reaction $y \to y'$ of the network
and some $w \in \mathbb{R}_{\ge 0}^S$, $z = y + w$ and $z' = y' + w$.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Definition 2.12)][deshpande2014autocatalysis]. -/
def IsDilution (N : RealExponentNetwork S ρ) (z z' : S → ℝ) : Prop :=
  ∃ r, ∃ w : S → ℝ, (∀ s, 0 ≤ w s) ∧ z = N.src r + w ∧ z' = N.prod r + w

/-- **Reaction pathway.** For a reaction network with real complexes, there is a reaction pathway
from $y$ to $y'$ when some finite sequence $y = y_0 \to y_1 \to \dots \to y_k = y'$, $k \ge 0$,
consists of dilutions of reactions of the network.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Notation 2.13)][deshpande2014autocatalysis]. -/
def IsReactionPathway (N : RealExponentNetwork S ρ) : (S → ℝ) → (S → ℝ) → Prop :=
  Relation.ReflTransGen (IsDilution N)

/-- **Siphon.** For a reaction network with real complexes, a set $T$ of species is a siphon when
every reaction whose product complex has a nonzero coefficient at some species of $T$ has a
reactant complex with a nonzero coefficient at some species of $T$.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Definition 3.1(1))][deshpande2014autocatalysis]. -/
def IsSiphon (N : RealExponentNetwork S ρ) (T : Finset S) : Prop :=
  ∀ r, (∃ i ∈ T, N.prod r i ≠ 0) → ∃ i ∈ T, N.src r i ≠ 0

/-- **Positive conservation law.** For a reaction network with real complexes and finitely many
species, a vector $w \in \mathbb{R}^S$ gives a positive conservation law $w \cdot x$ when
$w \ge 0$, $w \ne 0$ and $w$ is orthogonal to the stoichiometric subspace, the span of the
reaction vectors $y' - y$.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Definition 2.6)][deshpande2014autocatalysis]. -/
def IsPositiveConservationLaw [Fintype S] (N : RealExponentNetwork S ρ) (w : S → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧ w ≠ 0 ∧ ∀ v ∈ N.stoichiometricSubspace, ∑ s, w s * v s = 0

/-- **Critical set.** For a reaction network with real complexes and finitely many species, a set
$T$ of species is critical when no positive conservation law $w \cdot x$ has its support
$\{s \mid w_s \ne 0\}$ contained in $T$.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Definition 3.1(2))][deshpande2014autocatalysis]. -/
def IsCritical [Fintype S] (N : RealExponentNetwork S ρ) (T : Finset S) : Prop :=
  ¬ ∃ w, IsPositiveConservationLaw N w ∧ ∀ s, w s ≠ 0 → s ∈ T

/-- **Self-replicable set.** For a reaction network with real complexes, a set $T$ of species is
self-replicable when some reaction pathway from $y$ to $y'$ has $(y' - y)_i > 0$ for every
species $i \in T$.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Definition 3.1(3))][deshpande2014autocatalysis]. -/
def IsSelfReplicable (N : RealExponentNetwork S ρ) (T : Finset S) : Prop :=
  ∃ y y', IsReactionPathway N y y' ∧ ∀ i ∈ T, 0 < (y' - y) i

/-- **Drainable set.** For a reaction network with real complexes, a set $T$ of species is
drainable when some reaction pathway from $y$ to $y'$ has $(y' - y)_i < 0$ for every species
$i \in T$.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Definition 3.1(4))][deshpande2014autocatalysis]. -/
def IsDrainable (N : RealExponentNetwork S ρ) (T : Finset S) : Prop :=
  ∃ y y', IsReactionPathway N y y' ∧ ∀ i ∈ T, (y' - y) i < 0

/-- **Minimal critical siphon.** For a reaction network with real complexes and finitely many
species, a set $T$ of species is a minimal critical siphon when it is a nonempty critical siphon
and no nonempty critical siphon is a proper subset of $T$.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Notation 3.2)][deshpande2014autocatalysis]. -/
def IsMinimalCriticalSiphon [Fintype S] (N : RealExponentNetwork S ρ) (T : Finset S) : Prop :=
  T.Nonempty ∧ IsCritical N T ∧ IsSiphon N T ∧
    ∀ T' : Finset S, T'.Nonempty → IsCritical N T' → IsSiphon N T' → T' ⊆ T → T' = T

/-- **Consistent reaction network.** A reaction network with real complexes and finitely many
reactions is consistent when some strictly positive combination $\sum_r v_r (y'_r - y_r)$ of its
reaction vectors, $v_r > 0$ for every reaction $r : y_r \to y'_r$, vanishes.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Definition 2.9(4))][deshpande2014autocatalysis]. -/
def IsConsistent [Fintype ρ] (N : RealExponentNetwork S ρ) : Prop :=
  ∃ v : ρ → ℝ, (∀ r, 0 < v r) ∧ ∑ r, v r • N.reactionVector r = 0

/-- **Solution of the mass-action system.** For a reaction network with real complexes, finitely
many species and finitely many reactions, and rate constants $k$, a curve
$x : [0, \infty) \to \mathbb{R}_{\ge 0}^S$ solves the mass-action system when
$\dot x(t) = \sum_r k_r \, x(t)^{y_r} (y'_r - y_r)$ for every $t \ge 0$, with a one-sided
derivative at $t = 0$, where $x^{y} = \prod_s x_s^{y_s}$ with real powers and $0^0 = 1$, for a
reaction $r : y_r \to y'_r$.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Definition 6.1)][deshpande2014autocatalysis]. -/
def IsMassActionSolution [Fintype S] [Fintype ρ] (N : RealExponentNetwork S ρ) (k : ρ → ℝ)
    (x : ℝ → S → ℝ) : Prop :=
  ∀ t, 0 ≤ t → (∀ s, 0 ≤ x t s) ∧ HasDerivWithinAt x (N.massActionField k (x t)) (Set.Ici 0) t

/-- **Persistent reaction network.** A reaction network with real complexes, finitely many
species and finitely many reactions is persistent when, for all rate constants $k_r > 0$ and
every solution $x$ of the mass-action system with $x(0) \in \mathbb{R}_{>0}^S$, no omega-limit
point of $x$ (a limit of $x(t_n)$ along some $t_n \to \infty$) lies on the boundary of the
orthant: every omega-limit point has all coordinates positive.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Definition 6.1)][deshpande2014autocatalysis]. -/
def IsPersistent [Fintype S] [Fintype ρ] (N : RealExponentNetwork S ρ) : Prop :=
  ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∀ x : ℝ → S → ℝ, (∀ s, 0 < x 0 s) →
    IsMassActionSolution N k x → ∀ z, MapClusterPt z atTop x → ∀ s, 0 < z s

section Unfolding

variable {N : RealExponentNetwork S ρ}

/-! The following lemmas unfold the definitions above for importing modules. -/

theorem isPositive_iff : IsPositive N ↔ ∀ r s, 0 ≤ N.src r s ∧ 0 ≤ N.prod r s := Iff.rfl

theorem isDilution_iff {z z' : S → ℝ} :
    IsDilution N z z' ↔
      ∃ r, ∃ w : S → ℝ, (∀ s, 0 ≤ w s) ∧ z = N.src r + w ∧ z' = N.prod r + w := Iff.rfl

theorem isReactionPathway_iff {y y' : S → ℝ} :
    IsReactionPathway N y y' ↔ Relation.ReflTransGen (IsDilution N) y y' := Iff.rfl

theorem isSiphon_iff {T : Finset S} :
    IsSiphon N T ↔ ∀ r, (∃ i ∈ T, N.prod r i ≠ 0) → ∃ i ∈ T, N.src r i ≠ 0 := Iff.rfl

theorem isPositiveConservationLaw_iff [Fintype S] {w : S → ℝ} :
    IsPositiveConservationLaw N w ↔
      (∀ s, 0 ≤ w s) ∧ w ≠ 0 ∧ ∀ v ∈ N.stoichiometricSubspace, ∑ s, w s * v s = 0 := Iff.rfl

theorem isCritical_iff [Fintype S] {T : Finset S} :
    IsCritical N T ↔ ¬ ∃ w, IsPositiveConservationLaw N w ∧ ∀ s, w s ≠ 0 → s ∈ T := Iff.rfl

theorem isSelfReplicable_iff {T : Finset S} :
    IsSelfReplicable N T ↔ ∃ y y', IsReactionPathway N y y' ∧ ∀ i ∈ T, 0 < (y' - y) i :=
  Iff.rfl

theorem isDrainable_iff {T : Finset S} :
    IsDrainable N T ↔ ∃ y y', IsReactionPathway N y y' ∧ ∀ i ∈ T, (y' - y) i < 0 := Iff.rfl

theorem isMinimalCriticalSiphon_iff [Fintype S] {T : Finset S} :
    IsMinimalCriticalSiphon N T ↔ T.Nonempty ∧ IsCritical N T ∧ IsSiphon N T ∧
      ∀ T' : Finset S, T'.Nonempty → IsCritical N T' → IsSiphon N T' → T' ⊆ T → T' = T :=
  Iff.rfl

theorem isConsistent_iff [Fintype ρ] :
    IsConsistent N ↔ ∃ v : ρ → ℝ, (∀ r, 0 < v r) ∧ ∑ r, v r • N.reactionVector r = 0 := Iff.rfl

theorem isMassActionSolution_iff [Fintype S] [Fintype ρ] {k : ρ → ℝ} {x : ℝ → S → ℝ} :
    IsMassActionSolution N k x ↔ ∀ t, 0 ≤ t →
      (∀ s, 0 ≤ x t s) ∧ HasDerivWithinAt x (N.massActionField k (x t)) (Set.Ici 0) t :=
  Iff.rfl

theorem isPersistent_iff [Fintype S] [Fintype ρ] :
    IsPersistent N ↔ ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∀ x : ℝ → S → ℝ, (∀ s, 0 < x 0 s) →
      IsMassActionSolution N k x → ∀ z, MapClusterPt z atTop x → ∀ s, 0 < z s := Iff.rfl

end Unfolding

section Proofs

variable {N : RealExponentNetwork S ρ}

/-! ### Pathways and nonnegative combinations of reaction vectors -/

private theorem exists_nat_of_isReactionPathway [Fintype ρ] {y y' : S → ℝ}
    (h : IsReactionPathway N y y') :
    ∃ n : ρ → ℕ, y' - y = ∑ r, (n r : ℝ) • N.reactionVector r := by
  classical
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hd ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨r, w, -, rfl, rfl⟩ := hd
    refine ⟨n + Pi.single r 1, ?_⟩
    have hsum : ∑ x, (((n + Pi.single r 1 : ρ → ℕ)) x : ℝ) • N.reactionVector x =
        (∑ x, (n x : ℝ) • N.reactionVector x) + N.reactionVector r := by
      simp [Pi.add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib, Pi.single_apply]
    rw [hsum, ← hn, RealExponentNetwork.reactionVector]
    abel

private theorem isReactionPathway_nsmul (hN : IsPositive N) (r : ρ) (m : ℕ) {w : S → ℝ}
    (hw : ∀ s, 0 ≤ w s) :
    Relation.ReflTransGen (IsDilution N) ((m : ℝ) • N.src r + w) ((m : ℝ) • N.prod r + w) := by
  induction m generalizing w with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, zero_add]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    have h1 : IsDilution N (((m + 1 : ℕ) : ℝ) • N.src r + w)
        (N.prod r + ((m : ℝ) • N.src r + w)) :=
      ⟨r, (m : ℝ) • N.src r + w,
        fun s => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hN r s).1) (hw s),
        by push_cast; rw [add_smul, one_smul]; abel, rfl⟩
    have h2 := ih (w := N.prod r + w) (fun s => add_nonneg (hN r s).2 (hw s))
    refine Relation.ReflTransGen.head h1 ?_
    convert h2 using 1
    · abel
    · push_cast; rw [add_smul, one_smul]; abel

private theorem isReactionPathway_sum [Fintype ρ] (hN : IsPositive N) (n : ρ → ℕ) :
    IsReactionPathway N (∑ r, (n r : ℝ) • N.src r) (∑ r, (n r : ℝ) • N.prod r) := by
  classical
  suffices h : ∀ (u : Finset ρ) (w : S → ℝ), (∀ s, 0 ≤ w s) →
      Relation.ReflTransGen (IsDilution N) (∑ r ∈ u, (n r : ℝ) • N.src r + w)
        (∑ r ∈ u, (n r : ℝ) • N.prod r + w) by
    have := h Finset.univ 0 fun _ => le_rfl
    simp only [add_zero] at this
    exact this
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro w _
    simp only [Finset.sum_empty, zero_add]
    exact Relation.ReflTransGen.refl
  | insert a u ha ih =>
    intro w hw
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsrc : ∀ s, 0 ≤ (∑ r ∈ u, (n r : ℝ) • N.src r + w) s := fun s => by
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (hN r s).1)
        (hw s)
    have h1 := isReactionPathway_nsmul hN a (n a) hsrc
    have h2 := ih ((n a : ℝ) • N.prod a + w)
      (fun s => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hN a s).2) (hw s))
    refine Relation.ReflTransGen.trans (b := ∑ r ∈ u, (n r : ℝ) • N.src r +
      ((n a : ℝ) • N.prod a + w)) ?_ ?_
    · convert h1 using 1 <;> abel
    · convert h2 using 1; abel

private theorem exists_nat_of_exists_nonneg [Fintype ρ] (v : ρ → S → ℝ) (T : Finset S)
    {a : ρ → ℝ} (ha : ∀ r, 0 ≤ a r) (hpos : ∀ i ∈ T, 0 < ∑ r, a r * v r i) :
    ∃ n : ρ → ℕ, ∀ i ∈ T, 0 < ∑ r, (n r : ℝ) * v r i := by
  set K : S → ℝ := fun i => ∑ r, |v r i|
  have hK : ∀ i, 0 ≤ K i := fun i => Finset.sum_nonneg fun r _ => abs_nonneg _
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ i ∈ T, K i < D * ∑ r, a r * v r i := by
    refine ⟨⌈∑ i ∈ T, K i / ∑ r, a r * v r i⌉₊ + 1, fun i hi => ?_⟩
    have hle : K i / ∑ r, a r * v r i ≤ ∑ j ∈ T, K j / ∑ r, a r * v r j :=
      Finset.single_le_sum (f := fun j => K j / ∑ r, a r * v r j)
        (fun j hj => div_nonneg (hK j) (hpos j hj).le) hi
    have hlt : K i / ∑ r, a r * v r i < ((⌈∑ i ∈ T, K i / ∑ r, a r * v r i⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (∑ i ∈ T, K i / ∑ r, a r * v r i)]
    rwa [div_lt_iff₀ (hpos i hi)] at hlt
  refine ⟨fun r => ⌈(D : ℝ) * a r⌉₊, fun i hi => ?_⟩
  have key : ∀ r, (D : ℝ) * a r * v r i - |v r i| ≤ (⌈(D : ℝ) * a r⌉₊ : ℝ) * v r i := by
    intro r
    have h0 : 0 ≤ (D : ℝ) * a r := mul_nonneg (Nat.cast_nonneg _) (ha r)
    have h1 := Nat.le_ceil ((D : ℝ) * a r)
    have h2 := Nat.ceil_lt_add_one h0
    have h3 : |((⌈(D : ℝ) * a r⌉₊ : ℝ) - D * a r) * v r i| ≤ |v r i| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h4 := neg_abs_le (((⌈(D : ℝ) * a r⌉₊ : ℝ) - D * a r) * v r i)
    nlinarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => key r
  rw [Finset.sum_sub_distrib] at hsum
  have hmul : ∑ r, (D : ℝ) * a r * v r i = D * ∑ r, a r * v r i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have := hD i hi
  simp only [K] at this
  linarith

/-! ### Separation from the positive orthant on `T` -/

private theorem exists_dual_of_forall_nonpos [Fintype S] [Fintype ρ] (v : ρ → S → ℝ)
    (T : Finset S) (h : ∀ a : ρ → ℝ, (∀ r, 0 ≤ a r) → ∃ i ∈ T, ∑ r, a r * v r i ≤ 0) :
    ∃ x : S → ℝ, (∀ s, 0 ≤ x s) ∧ (∀ s, s ∉ T → x s = 0) ∧ x ≠ 0 ∧
      ∀ r, ∑ s, x s * v r s ≤ 0 := by
  classical
  set O : Set (S → ℝ) := {z | ∀ i ∈ T, 0 < z i}
  set C : Set (S → ℝ) := {c | ∃ a : ρ → ℝ, (∀ r, 0 ≤ a r) ∧ c = ∑ r, a r • v r}
  have hOconv : Convex ℝ O := by
    intro z hz z' hz' α β hα hβ hαβ i hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hα.lt_or_eq with hα' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos hα' (hz i hi)) (mul_nonneg hβ (hz' i hi).le)
    · rw [zero_add] at hαβ
      subst hαβ
      simpa using hz' i hi
  have hOopen : IsOpen O := by
    have : O = ⋂ i ∈ T, {z : S → ℝ | 0 < z i} := by ext; simp [O]
    rw [this]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)
  have hCconv : Convex ℝ C := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ α β hα hβ -
    refine ⟨fun r => α * a r + β * b r,
      fun r => add_nonneg (mul_nonneg hα (ha r)) (mul_nonneg hβ (hb r)), ?_⟩
    simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  have hdisj : Disjoint O C := by
    refine Set.disjoint_left.2 fun z hzO hzC => ?_
    obtain ⟨a, ha, rfl⟩ := hzC
    obtain ⟨i, hi, hle⟩ := h a ha
    have := hzO i hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  obtain ⟨f, u, hfO, hfC⟩ := geometric_hahn_banach_open hOconv hOopen hCconv hdisj
  set φ : S → ℝ := fun s => f fun j => if s = j then 1 else 0
  have hf : ∀ z, f z = ∑ s, z s * φ s := fun z => by
    simpa [smul_eq_mul] using LinearMap.pi_apply_eq_sum_univ (f : (S → ℝ) →ₗ[ℝ] ℝ) z
  have hu : u ≤ 0 := by simpa using hfC 0 ⟨0, fun _ => le_rfl, by simp⟩
  set e : S → ℝ := fun s => if s ∈ T then 1 else 0
  have heO : e ∈ O := fun i hi => by simp [e, hi]
  have hfe := hfO e heO
  have hφout : ∀ s, s ∉ T → φ s = 0 := by
    intro s hs
    by_contra hne
    set t := (u - f e) / φ s
    have hz : e + t • (fun j => if s = j then (1 : ℝ) else 0) ∈ O := fun i hi => by
      have : s ≠ i := fun h => hs (h ▸ hi)
      simp [e, hi, this]
    have h1 := hfO _ hz
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 : t * φ s = u - f e := by simp only [t]; field_simp
    linarith
  have hφin : ∀ i ∈ T, φ i ≤ 0 := by
    intro i hi
    by_contra hpos
    push Not at hpos
    set M := (u - f e) / φ i
    have hM : 0 < M := div_pos (by linarith) hpos
    have hz : M • (fun j => if i = j then (1 : ℝ) else 0) + e ∈ O := fun j hj => by
      by_cases hji : i = j
      · subst hji
        simp [e, hj]
        linarith
      · simp [e, hj, hji]
    have h1 := hfO _ hz
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 : M * φ i = u - f e := by simp only [M]; field_simp
    linarith
  refine ⟨fun s => -φ s, fun s => ?_, fun s hs => by simp [hφout s hs], ?_, fun r => ?_⟩
  · by_cases hs : s ∈ T
    · linarith [hφin s hs]
    · simp [hφout s hs]
  · intro h0
    have hfe0 : f e = 0 := by
      rw [hf]
      refine Finset.sum_eq_zero fun s _ => ?_
      have := congrFun h0 s
      simp only [Pi.zero_apply, neg_eq_zero] at this
      simp [this]
    linarith
  · have hge : 0 ≤ f (v r) := by
      by_contra hneg
      push Not at hneg
      have ht : 0 ≤ (u - 1) / f (v r) := div_nonneg_of_nonpos (by linarith) hneg.le
      have := hfC (((u - 1) / f (v r)) • v r) ⟨Pi.single r ((u - 1) / f (v r)), fun r' => by
        by_cases hr : r' = r
        · subst hr; simpa using ht
        · simp [hr], by simp [Pi.single_apply, ite_smul]⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
      linarith
    rw [hf] at hge
    have : ∑ s, -φ s * v r s = -∑ s, v r s * φ s := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    linarith

/-! ### Conservation laws and criticality -/

private theorem isPositiveConservationLaw_iff_forall [Fintype S] {w : S → ℝ} :
    IsPositiveConservationLaw N w ↔
      (∀ s, 0 ≤ w s) ∧ w ≠ 0 ∧ ∀ r, ∑ s, w s * N.reactionVector r s = 0 := by
  refine ⟨fun ⟨h0, hne, hv⟩ => ⟨h0, hne, fun r => hv _ (Submodule.subset_span ⟨r, rfl⟩)⟩,
    fun ⟨h0, hne, hr⟩ => ⟨h0, hne, fun v hv => ?_⟩⟩
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨r, rfl⟩ := hx; exact hr r
  | zero => simp
  | add x y _ _ hx hy => simp [mul_add, Finset.sum_add_distrib, hx, hy]
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ s, w s * (c * x s) = c * ∑ s, w s * x s by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring, hx, mul_zero]

private theorem isCritical_iff_forall [Fintype S] {T : Finset S} :
    IsCritical N T ↔ ∀ x : S → ℝ, (∀ s, 0 ≤ x s) → (∀ s, s ∉ T → x s = 0) →
      (∀ r, ∑ s, x s * N.reactionVector r s = 0) → x = 0 := by
  rw [IsCritical]
  constructor
  · intro hc x hx0 hxT hx
    by_contra hne
    exact hc ⟨x, isPositiveConservationLaw_iff_forall.2 ⟨hx0, hne, hx⟩, fun s hs => by
      by_contra hsT; exact hs (hxT s hsT)⟩
  · rintro hc ⟨w, hw, hwT⟩
    obtain ⟨hw0, hne, hwr⟩ := isPositiveConservationLaw_iff_forall.1 hw
    exact hne (hc w hw0 (fun s hs => by by_contra h; exact hs (hwT s h)) hwr)

private theorem sum_pos_of_support [Fintype S] {T : Finset S} {x d : S → ℝ}
    (hx0 : ∀ s, 0 ≤ x s) (hxT : ∀ s, s ∉ T → x s = 0) (hne : x ≠ 0)
    (hd : ∀ i ∈ T, 0 < d i) : 0 < ∑ s, x s * d s := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hjT : j ∈ T := by by_contra h; exact hj (hxT j h)
  have hterm : ∀ s ∈ Finset.univ, 0 ≤ x s * d s := fun s _ => by
    by_cases hs : s ∈ T
    · exact mul_nonneg (hx0 s) (hd s hs).le
    · simp [hxT s hs]
  exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hx0 j) (Ne.symm hj)) (hd j hjT))
    (Finset.single_le_sum hterm (Finset.mem_univ j))

private theorem isCritical_of_cone [Fintype S] [Finite ρ] {T : Finset S}
    {y y' : S → ℝ} (h : IsReactionPathway N y y') (σ : ℝ)
    (hpos : ∀ i ∈ T, 0 < σ * (y' - y) i) : IsCritical N T := by
  have := Fintype.ofFinite ρ
  obtain ⟨n, hn⟩ := exists_nat_of_isReactionPathway h
  rw [isCritical_iff_forall]
  intro x hx0 hxT hx
  by_contra hne
  have hlt := sum_pos_of_support hx0 hxT hne hpos
  have hzero : ∑ s, x s * (σ * (y' - y) s) = 0 := by
    rw [hn]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [show ∑ s, x s * (σ * ((n r : ℝ) * N.reactionVector r s)) =
      σ * (n r : ℝ) * ∑ s, x s * N.reactionVector r s by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring, hx r, mul_zero]
  linarith

private theorem isSelfReplicable_iff_exists [Fintype ρ] (hN : IsPositive N) {T : Finset S} :
    IsSelfReplicable N T ↔
      ∃ a : ρ → ℝ, (∀ r, 0 ≤ a r) ∧ ∀ i ∈ T, 0 < ∑ r, a r * N.reactionVector r i := by
  classical
  constructor
  · rintro ⟨y, y', h, hpos⟩
    obtain ⟨n, hn⟩ := exists_nat_of_isReactionPathway h
    refine ⟨fun r => n r, fun r => Nat.cast_nonneg _, fun i hi => ?_⟩
    have := hpos i hi
    rw [hn] at this
    simpa [Finset.sum_apply, smul_eq_mul] using this
  · rintro ⟨a, ha, hpos⟩
    obtain ⟨n, hn⟩ := exists_nat_of_exists_nonneg N.reactionVector T ha hpos
    refine ⟨_, _, isReactionPathway_sum hN n, fun i hi => ?_⟩
    have := hn i hi
    simpa [Finset.sum_apply, smul_eq_mul, RealExponentNetwork.reactionVector, mul_sub,
      Finset.sum_sub_distrib] using this

private theorem isDrainable_iff_exists [Fintype ρ] (hN : IsPositive N) {T : Finset S} :
    IsDrainable N T ↔
      ∃ a : ρ → ℝ, (∀ r, 0 ≤ a r) ∧ ∀ i ∈ T, ∑ r, a r * N.reactionVector r i < 0 := by
  classical
  constructor
  · rintro ⟨y, y', h, hneg⟩
    obtain ⟨n, hn⟩ := exists_nat_of_isReactionPathway h
    refine ⟨fun r => n r, fun r => Nat.cast_nonneg _, fun i hi => ?_⟩
    have := hneg i hi
    rw [hn] at this
    simpa [Finset.sum_apply, smul_eq_mul] using this
  · rintro ⟨a, ha, hneg⟩
    obtain ⟨n, hn⟩ := exists_nat_of_exists_nonneg (fun r s => -N.reactionVector r s) T ha
      fun i hi => by simpa [mul_neg, Finset.sum_neg_distrib] using hneg i hi
    refine ⟨_, _, isReactionPathway_sum hN n, fun i hi => ?_⟩
    have := hn i hi
    simp only [mul_neg, Finset.sum_neg_distrib, neg_pos] at this
    simpa [Finset.sum_apply, smul_eq_mul, RealExponentNetwork.reactionVector, mul_sub,
      Finset.sum_sub_distrib] using this

/-! ### Critical sets of consistent networks -/

private theorem exists_nonneg_of_consistent [Fintype S] [Fintype ρ] (v : ρ → S → ℝ)
    {T : Finset S} {b : ρ → ℝ} (hb : ∀ r, 0 < b r) (hbv : ∀ s, ∑ r, b r * v r s = 0)
    (hcrit : ∀ x : S → ℝ, (∀ s, 0 ≤ x s) → (∀ s, s ∉ T → x s = 0) →
      (∀ r, ∑ s, x s * v r s = 0) → x = 0) :
    ∃ a : ρ → ℝ, (∀ r, 0 ≤ a r) ∧ ∀ i ∈ T, 0 < ∑ r, a r * v r i := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx0, hxT, hne, hle⟩ := exists_dual_of_forall_nonpos v T hno
  have htot : ∑ r, b r * ∑ s, x s * v r s = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [show ∑ r, b r * (x s * v r s) = x s * ∑ r, b r * v r s by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring, hbv s, mul_zero]
  have hterms := (Finset.sum_eq_zero_iff_of_nonpos fun r _ =>
    mul_nonpos_of_nonneg_of_nonpos (hb r).le (hle r)).1 htot
  exact hne (hcrit x hx0 hxT fun r => by
    have := hterms r (Finset.mem_univ r)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hb r).ne'
    · exact h)

/-! ### Minimal critical siphons -/

private theorem pos_of_isMinimalCriticalSiphon [Fintype S] (hN : IsPositive N) {T : Finset S}
    (hT : IsMinimalCriticalSiphon N T) {z : S → ℝ} (hz0 : ∀ s, 0 ≤ z s)
    (hzT : ∀ s, s ∉ T → z s = 0) (hne : z ≠ 0) (hle : ∀ r, ∑ s, z s * N.reactionVector r s ≤ 0) :
    ∀ i ∈ T, 0 < z i := by
  classical
  obtain ⟨-, hcrit, -, hmin⟩ := hT
  set P := T.filter fun i => z i ≠ 0
  have hPT : P ⊆ T := Finset.filter_subset _ _
  have hPne : P.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    exact ⟨j, Finset.mem_filter.2 ⟨by by_contra h; exact hj (hzT j h), hj⟩⟩
  have hPcrit : IsCritical N P := by
    rintro ⟨w, hw, hwP⟩
    exact hcrit ⟨w, hw, fun s hs => hPT (hwP s hs)⟩
  have hPsiph : IsSiphon N P := by
    rintro r ⟨i, hiP, hi⟩
    by_contra hno
    push Not at hno
    obtain ⟨hiT, hzi⟩ := Finset.mem_filter.1 hiP
    have hterm : ∀ s ∈ Finset.univ, 0 ≤ z s * N.reactionVector r s := fun s _ => by
      by_cases hsP : s ∈ P
      · rw [RealExponentNetwork.reactionVector, Pi.sub_apply, hno s hsP, sub_zero]
        exact mul_nonneg (hz0 s) (hN r s).2
      · have : z s = 0 := by
          by_contra h
          by_cases hsT : s ∈ T
          · exact hsP (Finset.mem_filter.2 ⟨hsT, h⟩)
          · exact h (hzT s hsT)
        simp [this]
    have hpos : 0 < z i * N.reactionVector r i := by
      rw [RealExponentNetwork.reactionVector, Pi.sub_apply, hno i hiP, sub_zero]
      exact mul_pos (lt_of_le_of_ne (hz0 i) (Ne.symm hzi))
        (lt_of_le_of_ne (hN r i).2 (Ne.symm hi))
    have := lt_of_lt_of_le hpos (Finset.single_le_sum hterm (Finset.mem_univ i))
    linarith [hle r]
  have hPeq := hmin P hPne hPcrit hPsiph hPT
  intro i hi
  have : i ∈ P := hPeq ▸ hi
  exact lt_of_le_of_ne (hz0 i) (Ne.symm (Finset.mem_filter.1 this).2)

private theorem isDrainable_or_isSelfReplicable [Fintype S] [Finite ρ] (hN : IsPositive N)
    {T : Finset S} (hT : IsMinimalCriticalSiphon N T) :
    IsDrainable N T ∨ IsSelfReplicable N T := by
  classical
  have := Fintype.ofFinite ρ
  by_contra hnot
  push Not at hnot
  obtain ⟨hnd, hns⟩ := hnot
  rw [isSelfReplicable_iff_exists hN] at hns
  rw [isDrainable_iff_exists hN] at hnd
  push Not at hns hnd
  obtain ⟨x, hx0, hxT, hxne, hxle⟩ := exists_dual_of_forall_nonpos N.reactionVector T hns
  obtain ⟨y, hy0, hyT, hyne, hyle⟩ := exists_dual_of_forall_nonpos
    (fun r s => -N.reactionVector r s) T fun a ha => by
      obtain ⟨i, hi, h⟩ := hnd a ha
      exact ⟨i, hi, by simpa [mul_neg, Finset.sum_neg_distrib] using h⟩
  have hyge : ∀ r, 0 ≤ ∑ s, y s * N.reactionVector r s := fun r => by
    have := hyle r
    simp only [mul_neg, Finset.sum_neg_distrib, neg_nonpos] at this
    exact this
  have hxpos := pos_of_isMinimalCriticalSiphon hN hT hx0 hxT hxne hxle
  set Q := T.filter fun i => y i ≠ 0
  have hQne : Q.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hyne
    exact ⟨j, Finset.mem_filter.2 ⟨by by_contra h; exact hj (hyT j h), hj⟩⟩
  obtain ⟨k, hkQ, hkmin⟩ := Q.exists_min_image (fun i => x i / y i) hQne
  obtain ⟨hkT, hyk⟩ := Finset.mem_filter.1 hkQ
  have hykpos : 0 < y k := lt_of_le_of_ne (hy0 k) (Ne.symm hyk)
  set σ := x k / y k
  have hσpos : 0 < σ := div_pos (hxpos k hkT) hykpos
  set z : S → ℝ := x - σ • y
  have hz0 : ∀ s, 0 ≤ z s := fun s => by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
    by_cases hys : y s = 0
    · simp [hys, hx0 s]
    · have hsT : s ∈ T := by by_contra h; exact hys (hyT s h)
      have hys' : 0 < y s := lt_of_le_of_ne (hy0 s) (Ne.symm hys)
      have := hkmin s (Finset.mem_filter.2 ⟨hsT, hys⟩)
      rwa [le_div_iff₀ hys'] at this
  have hzT : ∀ s, s ∉ T → z s = 0 := fun s hs => by simp [z, hxT s hs, hyT s hs]
  have hzle : ∀ r, ∑ s, z s * N.reactionVector r s ≤ 0 := fun r => by
    have : ∑ s, z s * N.reactionVector r s =
        ∑ s, x s * N.reactionVector r s - σ * ∑ s, y s * N.reactionVector r s := by
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    rw [this]
    nlinarith [hxle r, hyge r]
  have hzk : z k = 0 := by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, σ]
    field_simp
    ring
  have hz_eq : z = 0 := by
    by_contra hzne
    have := pos_of_isMinimalCriticalSiphon hN hT hz0 hzT hzne hzle k hkT
    linarith
  have hxeq : ∀ r, ∑ s, x s * N.reactionVector r s = 0 := fun r => by
    have hxy : ∀ s, x s = σ * y s := fun s => by
      have := congrFun hz_eq s
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at this
      exact this
    have : ∑ s, x s * N.reactionVector r s = σ * ∑ s, y s * N.reactionVector r s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hxy s]; ring
    have := hyge r
    nlinarith [hxle r]
  exact hxne ((isCritical_iff_forall.1 hT.2.1) x hx0 hxT hxeq)

end Proofs

/-- **Forms of criticality.** Let $G$ be a reaction network with real complexes, finitely many
species $S$ and finitely many reactions, $H$ its stoichiometric subspace, and $T \subseteq S$ a
set of species. Write $\Gamma_T$ for the matrix whose rows are the restrictions to $T$ of the
reaction vectors $y' - y$. The following are equivalent:

1. $T$ is critical;
2. $\ker \Gamma_T \cap \mathbb{R}_{\ge 0}^T = \{0\}$;
3. some $z \in \mathbb{R}_{\ge 0}^S$ with $z_s = 0$ exactly for $s \in T$ has
   $(z + H) \cap \mathbb{R}_{>0}^S \ne \emptyset$.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Theorem 3.7, items 1, 2 and 4)][deshpande2014autocatalysis]. -/
theorem isCritical_tfae {S ρ : Type*} [Fintype S] [Finite ρ] (N : RealExponentNetwork S ρ)
    (T : Finset S) :
    [IsCritical N T,
      ∀ v : T → ℝ, (∀ i, 0 ≤ v i) → (∀ r, ∑ i : T, N.reactionVector r i * v i = 0) → v = 0,
      ∃ z : S → ℝ, (∀ s, 0 ≤ z s) ∧ (∀ s, z s = 0 ↔ s ∈ T) ∧
        ∃ h ∈ N.stoichiometricSubspace, ∀ s, 0 < z s + h s].TFAE := by
  classical
  have := Fintype.ofFinite ρ
  tfae_have 1 ↔ 2 := by
    rw [isCritical_iff_forall]
    constructor
    · intro hc v hv0 hv
      set x : S → ℝ := fun s => if h : s ∈ T then v ⟨s, h⟩ else 0
      have hxT : ∀ s, s ∉ T → x s = 0 := fun s hs => by simp [x, hs]
      have hsum : ∀ r, ∑ s, x s * N.reactionVector r s = ∑ i : T, N.reactionVector r i * v i :=
        fun r => by
          rw [← Finset.sum_subset (Finset.subset_univ T) fun s _ hs => by simp [hxT s hs],
            ← Finset.sum_coe_sort T]
          exact Finset.sum_congr rfl fun i _ => by simp [x, i.2, mul_comm]
      have h0 := hc x (fun s => by by_cases hs : s ∈ T <;> simp [x, hs, hv0]) hxT
        fun r => by rw [hsum r, hv r]
      funext i
      have := congrFun h0 i
      simpa [x, i.2] using this
    · intro hk x hx0 hxT hx
      have hv := hk (fun i => x i) (fun i => hx0 i) fun r => by
        rw [Finset.sum_coe_sort T (fun s => N.reactionVector r s * x s),
          Finset.sum_subset (Finset.subset_univ T) fun s _ hs => by simp [hxT s hs]]
        simpa [mul_comm] using hx r
      funext s
      by_cases hs : s ∈ T
      · simpa using congrFun hv ⟨s, hs⟩
      · exact hxT s hs
  tfae_have 1 ↔ 3 := by
    constructor
    · intro hc
      obtain ⟨a, ha, hpos⟩ : ∃ a : ρ ⊕ ρ → ℝ, (∀ k, 0 ≤ a k) ∧
          ∀ i ∈ T, 0 < ∑ k, a k *
            (Sum.elim N.reactionVector (fun r => -N.reactionVector r) k) i := by
        by_contra hno
        push Not at hno
        obtain ⟨x, hx0, hxT, hne, hle⟩ := exists_dual_of_forall_nonpos
          (fun k => Sum.elim N.reactionVector (fun r => -N.reactionVector r) k) T hno
        refine hne ((isCritical_iff_forall.1 hc) x hx0 hxT fun r => le_antisymm ?_ ?_)
        · simpa using hle (Sum.inl r)
        · have := hle (Sum.inr r)
          simp only [Sum.elim_inr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
            neg_nonpos] at this
          exact this
      set c : S → ℝ := ∑ k, a k • Sum.elim N.reactionVector (fun r => -N.reactionVector r) k
      have hcmem : c ∈ N.stoichiometricSubspace := by
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
        rcases k with r | r
        · exact Submodule.subset_span ⟨r, rfl⟩
        · exact Submodule.neg_mem _ (Submodule.subset_span ⟨r, rfl⟩)
      have hcT : ∀ i ∈ T, 0 < c i := fun i hi => by
        simpa [c, Finset.sum_apply, smul_eq_mul] using hpos i hi
      set ε : ℝ := 1 / (1 + ∑ s, |c s|) with hε
      have hsum0 : 0 ≤ ∑ s, |c s| := Finset.sum_nonneg fun s _ => abs_nonneg _
      have hεpos : 0 < ε := by positivity
      refine ⟨fun s => if s ∈ T then 0 else 1, fun s => by dsimp only; split_ifs <;> norm_num,
        fun s => by dsimp only; split_ifs with hs <;> simp [hs], ε • c,
        Submodule.smul_mem _ _ hcmem, fun s => ?_⟩
      by_cases hs : s ∈ T
      · simp only [hs, ↓reduceIte, Pi.smul_apply, smul_eq_mul, zero_add]
        exact mul_pos hεpos (hcT s hs)
      · simp only [hs, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        have hle : |c s| ≤ ∑ t, |c t| :=
          Finset.single_le_sum (f := fun t => |c t|) (fun t _ => abs_nonneg _)
            (Finset.mem_univ s)
        have hεc : ε * |c s| < 1 := by
          rw [hε, one_div, inv_mul_lt_iff₀ (by positivity)]
          linarith
        have := neg_abs_le (c s)
        nlinarith
    · rintro ⟨z, hz0, hzT, h, hh, hpos⟩
      rw [isCritical_iff_forall]
      intro x hx0 hxT hx
      by_contra hne
      have hlaw : IsPositiveConservationLaw N x :=
        isPositiveConservationLaw_iff_forall.2 ⟨hx0, hne, hx⟩
      have hxz : ∑ s, x s * z s = 0 := Finset.sum_eq_zero fun s _ => by
        by_cases hs : s ∈ T
        · simp [(hzT s).2 hs]
        · simp [hxT s hs]
      have hxh : ∑ s, x s * h s = 0 := hlaw.2.2 h hh
      have hlt := sum_pos_of_support (T := Finset.univ) hx0 (fun s hs => absurd
        (Finset.mem_univ s) hs) hne fun i _ => hpos i
      simp only [mul_add, Finset.sum_add_distrib, hxz, hxh, add_zero] at hlt
      exact lt_irrefl _ hlt
  tfae_finish

/-- **Minimal critical siphons are drainable or self-replicable.** Let $G$ be a positive reaction
network with finitely many species and finitely many reactions, and $T$ a set of species.

1. If $T$ is drainable or self-replicable, then $T$ is critical.
2. If $T$ is a minimal critical siphon, then $T$ is drainable or self-replicable.
3. If $G$ is consistent, then $T$ is critical if and only if it is drainable, and drainable if
   and only if it is self-replicable.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Theorem 5.3)][deshpande2014autocatalysis], which is stated there for nonempty $T$; the case
$T = \emptyset$ is derived here. -/
theorem criticalSiphons_drainable_selfReplicable {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : RealExponentNetwork S ρ) (hN : IsPositive N) (T : Finset S) :
    (IsDrainable N T ∨ IsSelfReplicable N T → IsCritical N T) ∧
    (IsMinimalCriticalSiphon N T → IsDrainable N T ∨ IsSelfReplicable N T) ∧
    (IsConsistent N →
      (IsCritical N T ↔ IsDrainable N T) ∧ (IsDrainable N T ↔ IsSelfReplicable N T)) := by
  classical
  have item1 : IsDrainable N T ∨ IsSelfReplicable N T → IsCritical N T := by
    rintro (⟨y, y', h, hneg⟩ | ⟨y, y', h, hpos⟩)
    · exact isCritical_of_cone h (-1) fun i hi => by linarith [hneg i hi]
    · exact isCritical_of_cone h 1 fun i hi => by linarith [hpos i hi]
  have hcrit_pos : IsCritical N T → IsConsistent N → IsSelfReplicable N T := by
    rintro hc ⟨b, hb, hbv⟩
    rw [isSelfReplicable_iff_exists hN]
    refine exists_nonneg_of_consistent N.reactionVector hb (fun s => ?_)
      (isCritical_iff_forall.1 hc)
    simpa [Finset.sum_apply, smul_eq_mul] using congrFun hbv s
  have hcrit_neg : IsCritical N T → IsConsistent N → IsDrainable N T := by
    rintro hc ⟨b, hb, hbv⟩
    rw [isDrainable_iff_exists hN]
    obtain ⟨a, ha, hpos⟩ := exists_nonneg_of_consistent (fun r s => -N.reactionVector r s) hb
      (fun s => by
        have := congrFun hbv s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        simp [mul_neg, Finset.sum_neg_distrib, this])
      (fun x hx0 hxT hx => (isCritical_iff_forall.1 hc) x hx0 hxT fun r => by
        have := hx r
        simpa [mul_neg, Finset.sum_neg_distrib] using this)
    exact ⟨a, ha, fun i hi => by
      have := hpos i hi
      simp only [mul_neg, Finset.sum_neg_distrib, neg_pos] at this
      exact this⟩
  exact ⟨item1, isDrainable_or_isSelfReplicable hN, fun hcons =>
    ⟨⟨fun hc => hcrit_neg hc hcons, fun hd => item1 (Or.inl hd)⟩,
      ⟨fun hd => hcrit_pos (item1 (Or.inl hd)) hcons,
        fun hs => hcrit_neg (item1 (Or.inr hs)) hcons⟩⟩⟩

end Domains.Biology.Biophysics.AutocatalyticSiphons
