/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.SiphonPrimeDecomposition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathlibExt.Analysis.ODE.Nagumo
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.Dynamics.PolynomialNetworks.MassAction

/-!
# Boundary steady states lie on siphon faces

Let `N` be a chemical reaction network on the species `S`, with mass-action kinetics
`dc/dt = N.massActionField k c` and positive rate constants `k`. A siphon is a nonempty set `Z` of
species such that every reaction producing a species of `Z` consumes a species of `Z`
(`WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted.IsSiphon`). Its face is the face
`{c ≥ 0 : c_a = 0 for a ∈ Z}` of the nonnegative orthant. This module proves that the siphons are
exactly the nonempty sets of species whose faces are forward invariant, that the zero set of
every boundary steady state is a siphon, and that for strongly connected networks in which every
species occurs, the nonnegative points whose zero sets are siphons are exactly the boundary steady
states.

It also defines the face `F_Z = {c ∈ P : c_i = 0 for i ∈ Z}` of the stoichiometric compatibility
class `P` of an initial point, for a set `Z` of species (`compatibilityFace`). For complex-balanced
systems, the existence of steady states in the relative interiors of these faces is stated in
`WantedExt.Biology.Biophysics.SiphonFacesWanted`.

## Main results

* `boundary_steady_states_on_siphon_faces`: the three statements above.
* `compatibilityFace`: the face of a stoichiometric compatibility class indexed by a set of
  species.

## Implementation notes

* A set is forward invariant when every solution of the mass-action system on a time interval
  `[0, T]`, `T > 0`, that starts in the set stays in it, as in
  `Nagumo.invariant_iff_mem_posTangentConeAt`.
* The face of a siphon is the polyhedron cut out by `-c_s ≤ 0` for every species `s` and
  `c_a ≤ 0` for the species `a` of the siphon.
* The third statement assumes that every species occurs in some complex (`AllSpeciesOccur`), which
  the source's Lemma 2.3 does not state.

## References

* A. Shiu and B. Sturmfels, *Siphons in chemical reaction networks*, arXiv:0904.4529v2 (2010),
  Section 2: the definition of siphons and Proposition 2.1, p. 4; Lemma 2.2, the invariant
  polyhedra and their faces, p. 5; Lemma 2.3, p. 6.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.SiphonFaces

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted
open MathlibExt.Analysis.ODE
open Set Filter Topology

variable {S ρ : Type*}

/-! ### Monomials -/

-- A monomial is positive where the species of its support are.
private theorem prod_pow_pos [Fintype S] {c : S → ℝ} {y : S → ℕ}
    (h : ∀ s, 0 < y s → 0 < c s) : 0 < ∏ s, c s ^ y s :=
  Finset.prod_pos fun s _ => by
    rcases Nat.eq_zero_or_pos (y s) with h0 | hp
    · simp [h0]
    · exact pow_pos (h s hp) _

-- A monomial vanishes where a species of its support does.
private theorem prod_pow_eq_zero [Fintype S] {c : S → ℝ} {y : S → ℕ} {a : S} (hy : 0 < y a)
    (hc : c a = 0) : ∏ s, c s ^ y s = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hc, zero_pow hy.ne'])

/-! ### The mass-action field on a face -/

variable [Fintype S] [Fintype ρ]

omit [Fintype ρ] in
-- At a nonnegative point where species `z` is absent, every reaction changes `z` at a
-- nonnegative rate.
private theorem term_nonneg (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {c : S → ℝ} (hc : ∀ s, 0 ≤ c s) {z : S} (hz : c z = 0) (r : ρ) :
    0 ≤ k r * (∏ s, c s ^ N.src r s) * ((N.prod r z : ℝ) - N.src r z) := by
  rcases Nat.eq_zero_or_pos (N.src r z) with h0 | hp
  · rw [h0, Nat.cast_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (hk r).le (Finset.prod_nonneg fun s _ => pow_nonneg (hc s) _))
      (Nat.cast_nonneg _)
  · rw [prod_pow_eq_zero hp hz, mul_zero, zero_mul]

-- At a nonnegative point where species `z` is absent, a reaction that produces `z` from present
-- species makes `z` grow.
private theorem massActionField_pos (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {c : S → ℝ} (hc : ∀ s, 0 ≤ c s) {z : S} (hz : c z = 0) {r : ρ} (hr : 0 < N.prod r z)
    (hsrc : ∀ s, 0 < N.src r s → 0 < c s) : 0 < N.massActionField k c z := by
  have hrz : N.src r z = 0 := by
    by_contra h
    exact (hsrc z (Nat.pos_of_ne_zero h)).ne' hz
  simp only [ReactionNetwork.massActionField]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun r' _ => term_nonneg N hk hc hz r')
    (Finset.mem_univ r))
  rw [hrz, Nat.cast_zero, sub_zero]
  exact mul_pos (mul_pos (hk r) (prod_pow_pos hsrc)) (Nat.cast_pos.2 hr)

/-! ### Forward invariance of the faces of siphons -/

omit [Fintype ρ] in
-- The face of `Z` is the polyhedron of the forms `-c_s` (every species `s`) and `c_a` (`a ∈ Z`).
private theorem mem_polyhedron_iff {Z : Finset S} {c : S → ℝ} :
    c ∈ polyhedron (Sum.elim (fun s => -ContinuousLinearMap.proj s)
        fun a : Z => ContinuousLinearMap.proj (a : S)) 0 ↔
      (∀ s, 0 ≤ c s) ∧ ∀ a ∈ Z, c a = 0 := by
  simp only [polyhedron, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, neg_apply,
    ContinuousLinearMap.proj_apply, Pi.zero_apply, neg_nonpos, Subtype.forall]
  refine and_congr_right fun hc => ⟨fun h a ha => le_antisymm (h a ha) (hc a), fun h a ha => ?_⟩
  rw [h a ha]

-- The face of a siphon is forward invariant: on each of its active constraints the mass-action
-- field points into it, so Nagumo's criterion for polyhedra applies.
private theorem mapsTo_polyhedron_of_isSiphon (N : ReactionNetwork S ρ) {k : ρ → ℝ}
    (hk : ∀ r, 0 < k r) {Z : Finset S} (hZ : IsSiphon N Z) {T : ℝ} {φ : ℝ → S → ℝ}
    (hφ : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (N.massActionField k (φ t)) (Icc 0 T) t)
    (h0 : (∀ s, 0 ≤ φ 0 s) ∧ ∀ a ∈ Z, φ 0 a = 0) :
    MapsTo φ (Icc 0 T) (polyhedron (Sum.elim (fun s => -ContinuousLinearMap.proj s)
      fun a : Z => ContinuousLinearMap.proj (a : S)) 0) := by
  refine mapsTo_polyhedron (ContDiff.locallyLipschitz ((N.massActionField_contDiff k).of_le le_top))
    (fun c hc i hi => ?_) hφ (mem_polyhedron_iff.2 h0)
  obtain ⟨hc₀, hcZ⟩ := mem_polyhedron_iff.1 hc
  rcases i with s | ⟨a, ha⟩
  · -- An absent species: every term of its time derivative is nonnegative.
    have hs : c s = 0 := by simpa using hi
    simp only [Sum.elim_inl, neg_apply, ContinuousLinearMap.proj_apply, neg_nonpos,
      ReactionNetwork.massActionField]
    exact Finset.sum_nonneg fun r _ => term_nonneg N hk hc₀ hs r
  · -- A species of the siphon: every term of its time derivative vanishes.
    simp only [Sum.elim_inr, ContinuousLinearMap.proj_apply, ReactionNetwork.massActionField]
    refine (Finset.sum_eq_zero fun r _ => ?_).le
    rcases Nat.eq_zero_or_pos (N.src r a) with h0 | hp
    · rcases Nat.eq_zero_or_pos (N.prod r a) with h0' | hp'
      · rw [h0, h0', sub_self, mul_zero]
      · obtain ⟨b, hb, hbp⟩ := hZ.2 a ha r hp'
        rw [prod_pow_eq_zero hbp (hcZ b hb), mul_zero, zero_mul]
    · rw [prod_pow_eq_zero hp (hcZ a ha), mul_zero, zero_mul]

/-! ### Siphons, faces and boundary steady states -/

/-- **Boundary steady states lie on siphon faces.** Let $N$ be a chemical reaction network on
finitely many species $S$, with finitely many reactions $r$ from the reactant complex $y_r$ to the
product complex $y'_r$, and mass-action dynamics with positive rate constants $k_r$:

$$
\frac{dc}{dt} = \sum_r k_r \, c^{y_r} (y'_r - y_r), \qquad c^{y} = \prod_{s \in S} c_s^{y_s} .
$$

A nonempty set $Z$ of species is a siphon (`IsSiphon`) when every reaction whose product complex
contains a species of $Z$ has a species of $Z$ in its reactant complex. Write
$V_{\ge 0}(Z) = \{c \in \mathbb{R}^S : c \ge 0,\ c_a = 0 \text{ for } a \in Z\}$ for the face of
the nonnegative orthant indexed by $Z$, and call $\gamma \ge 0$ a boundary steady state when some
coordinate of $\gamma$ is zero and the right-hand side vanishes at $\gamma$.

1. A nonempty set $Z$ of species is a siphon if and only if $V_{\ge 0}(Z)$ is forward invariant:
   for every $T > 0$, every solution $c$ of the mass-action system on $[0, T]$ (a map with
   $c'(t)$ equal to the right-hand side at $c(t)$ for every $t \in [0, T]$, the derivatives at $0$
   and $T$ being one-sided) with $c(0) \in V_{\ge 0}(Z)$ satisfies $c(t) \in V_{\ge 0}(Z)$ for all
   $t \in [0, T]$.
2. The zero set $\{s : \gamma_s = 0\}$ of every boundary steady state $\gamma$ is a siphon.
3. If the network is strongly connected (`IsStronglyConnected`: every complex reaches every complex
   by a directed path of reactions) and every species occurs in some complex (`AllSpeciesOccur`),
   then a point $\gamma \ge 0$ is a boundary steady state if and only if its zero set is a siphon.

The source's version: Shiu and Sturmfels state item 1 as their Proposition 2.1, with a proof by
citation, without saying how forward invariance is read, item 2 as their Lemma 2.2, and item 3 as
their Lemma 2.3 without the assumption that every species occurs in some complex.

Source: A. Shiu and B. Sturmfels, *Siphons in chemical reaction networks*, arXiv:0904.4529v2
(2010), Section 2: Proposition 2.1, p. 4; Lemma 2.2, p. 5; Lemma 2.3, p. 6. -/
theorem boundary_steady_states_on_siphon_faces (N : ReactionNetwork S ρ) {k : ρ → ℝ}
    (hk : ∀ r, 0 < k r) :
    (∀ Z : Finset S, Z.Nonempty →
      (IsSiphon N Z ↔ ∀ T, 0 < T → ∀ φ : ℝ → S → ℝ,
        (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (N.massActionField k (φ t)) (Icc 0 T) t) →
        ((∀ s, 0 ≤ φ 0 s) ∧ ∀ a ∈ Z, φ 0 a = 0) →
        ∀ t ∈ Icc 0 T, (∀ s, 0 ≤ φ t s) ∧ ∀ a ∈ Z, φ t a = 0)) ∧
    (∀ γ : S → ℝ, (∀ s, 0 ≤ γ s) → (∃ s, γ s = 0) → N.massActionField k γ = 0 →
      IsSiphon N (Finset.univ.filter fun s => γ s = 0)) ∧
    (IsStronglyConnected N → AllSpeciesOccur N → ∀ γ : S → ℝ, (∀ s, 0 ≤ γ s) →
      ((∃ s, γ s = 0) ∧ N.massActionField k γ = 0 ↔
        IsSiphon N (Finset.univ.filter fun s => γ s = 0))) := by
  -- Item 2: a reaction that produced a zero species from present ones would make it grow.
  have h2 : ∀ γ : S → ℝ, (∀ s, 0 ≤ γ s) → (∃ s, γ s = 0) → N.massActionField k γ = 0 →
      IsSiphon N (Finset.univ.filter fun s => γ s = 0) := by
    rintro γ hγ ⟨s₀, hs₀⟩ heq
    refine ⟨⟨s₀, by simpa using hs₀⟩, fun z hz r hr => ?_⟩
    have hz' : γ z = 0 := by simpa using hz
    by_contra hne
    have hsrc : ∀ s, 0 < N.src r s → 0 < γ s := fun s hs =>
      lt_of_le_of_ne (hγ s) fun h => hne ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, h.symm⟩, hs⟩
    have hpos := massActionField_pos N hk hγ hz' hr hsrc
    rw [heq, Pi.zero_apply] at hpos
    exact lt_irrefl _ hpos
  refine ⟨fun Z hZ => ⟨fun hS T _ φ hφ h0 t ht =>
    mem_polyhedron_iff.1 (mapsTo_polyhedron_of_isSiphon N hk hS hφ h0 ht), fun hinv => ?_⟩, h2, ?_⟩
  · -- Item 1, converse: at a point of the face where some reaction produces a species `z` of `Z`
    -- from species outside `Z`, the field is not tangent to the face, against Nagumo's theorem.
    classical
    refine ⟨hZ, fun z hz r hr => ?_⟩
    by_contra hne
    let c₀ : S → ℝ := fun s => if s ∈ Z then 0 else 1
    have hc₀ : ∀ s, 0 ≤ c₀ s := fun s => by
      simp only [c₀]
      split_ifs <;> norm_num
    have hc₀Z : ∀ a ∈ Z, c₀ a = 0 := fun a ha => by simp [c₀, ha]
    have hsrc : ∀ s, 0 < N.src r s → 0 < c₀ s := fun s hs => by
      simp only [c₀]
      split_ifs with h
      · exact absurd ⟨s, h, hs⟩ hne
      · norm_num
    have hpos := massActionField_pos N hk hc₀ (hc₀Z z hz) hr hsrc
    have htan := Nagumo.mem_posTangentConeAt_of_invariant
      (ContDiff.locallyLipschitz ((N.massActionField_contDiff k).of_le le_top))
      (s := {c | (∀ s, 0 ≤ c s) ∧ ∀ a ∈ Z, c a = 0}) hinv c₀ ⟨hc₀, hc₀Z⟩
    -- The coordinate `z` vanishes on the face, so it has a local maximum there at `c₀`.
    have hmax : IsLocalMaxOn (fun c : S → ℝ => c z) {c | (∀ s, 0 ≤ c s) ∧ ∀ a ∈ Z, c a = 0} c₀ :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun c hc => by
        change c z ≤ c₀ z
        rw [hc.2 z hz, hc₀Z z hz]
    exact (hmax.hasFDerivWithinAt_nonpos
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) z).hasFDerivWithinAt htan).not_gt
        hpos
  · -- Item 3: by strong connectivity, every reactant complex contains a zero species.
    intro hsc hocc γ hγ
    refine ⟨fun ⟨hex, heq⟩ => h2 γ hγ hex heq, fun hS => ⟨?_, ?_⟩⟩
    · obtain ⟨z, hz⟩ := hS.1
      exact ⟨z, by simpa using hz⟩
    · obtain ⟨z, hz⟩ := hS.1
      let p : (S → ℕ) → Prop := fun y =>
        ∃ a ∈ Finset.univ.filter (fun s => γ s = 0), 0 < y a
      have hstep : ∀ r, p (N.prod r) → p (N.src r) := fun r ⟨a, ha, hpa⟩ => hS.2 a ha r hpa
      obtain ⟨r₀, hr₀⟩ := hocc z
      have hy₀ : ∃ y₀ ∈ N.complexes, p y₀ := by
        rcases hr₀ with h | h
        · exact ⟨N.src r₀, Or.inl ⟨r₀, rfl⟩, z, hz, h⟩
        · exact ⟨N.prod r₀, Or.inr ⟨r₀, rfl⟩, z, hz, h⟩
      obtain ⟨y₀, hy₀c, hy₀p⟩ := hy₀
      have hall : ∀ r, p (N.src r) := fun r =>
        N.prop_of_reaches (hsc (N.src r) (Or.inl ⟨r, rfl⟩) y₀ hy₀c) hstep hy₀p
      funext s
      simp only [ReactionNetwork.massActionField, Pi.zero_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      obtain ⟨a, ha, hpa⟩ := hall r
      rw [prod_pow_eq_zero hpa (by simpa using ha), mul_zero, zero_mul]

/-! ### Faces of stoichiometric compatibility classes -/

omit [Fintype S] [Fintype ρ] in
/-- **The face of a stoichiometric compatibility class indexed by a set of species.** For a
reaction network on the species $S$, an initial point $c^{(0)} \in \mathbb{R}^S$ and a finite set
$Z$ of species, the face $F_Z = \{c \in \mathcal{P}_{c^{(0)}} : c_i = 0 \text{ for } i \in Z\}$ of
the stoichiometric compatibility class
$\mathcal{P}_{c^{(0)}} = (c^{(0)} + \mathcal{S}) \cap \mathbb{R}^S_{\ge 0}$, where the
stoichiometric subspace $\mathcal{S}$ is the span of the reaction vectors. The face may be empty.

Source: A. Shiu and B. Sturmfels, *Siphons in chemical reaction networks*, arXiv:0904.4529v2
(2010), Section 2, display (3) and the definition after it, p. 5, where the invariant polyhedra
$\mathcal{P}_{c^{(0)}}$ and their faces $F_W$ are defined. -/
def compatibilityFace (N : ReactionNetwork S ρ) (c₀ : S → ℝ) (Z : Finset S) : Set (S → ℝ) :=
  {c | c ∈ N.stoichiometricCompatibilityClass c₀ ∧ ∀ i ∈ Z, c i = 0}

end Domains.Biology.Biophysics.SiphonFaces
