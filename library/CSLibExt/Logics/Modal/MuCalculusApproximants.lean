/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.MuCalculus
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Approximants of the fixpoint formulas of the modal μ-calculus

For a Kripke model `M` on a type `World` of worlds, an environment `env : ℕ → World → Prop` and a
modal μ-calculus formula `φ`, write `F = muOp M env φ` for the monotone fixed-point operator
`S ↦ sat M (extendEnv env S) φ`. The approximants of `μ φ` under `env` are the ordinal-indexed
families of sets of worlds (represented as predicates `World → Prop`) `μ^{<α} φ` and `μ^α φ`
determined by simultaneous recursion on the ordinal `α`:

* `μ^{<α} φ = ⨆ β < α, μ^β φ`,
* `μ^α φ = F (μ^{<α} φ)`.

Dually, the approximants `ν^{<α} φ` and `ν^α φ` of `ν φ` under `env` are determined by:

* `ν^{<α} φ = ⨅ β < α, ν^β φ` (with the empty infimum equal to `⊤`, the set of all worlds),
* `ν^α φ = F (ν^{<α} φ)`.

In particular `μ^{<0} φ = ⊥` and `ν^{<0} φ = ⊤`.

## Main definitions

* `Cslib.Modal.MuCalculus.FixpointApproximants`: unconstrained helper record bundling four
  ordinal-indexed families `muLt`, `mu`, `nuLt`, `nu : Ordinal.{u} → World → Prop` (the return type
  of `approximants`).
* `Cslib.Modal.MuCalculus.approximants`: the approximants of `μ φ` and `ν φ` for a Kripke model
  `M` on `World : Type u`, environment `env`, and formula `φ`, indexed over the formal ordinal
  universe `Ordinal.{u}`.

## Implementation notes

The four families are defined using Mathlib's `OrdinalApprox.lfpApprox` and
`OrdinalApprox.gfpApprox` applied to `muOp M env φ` from `⊥` and `⊤`, respectively:
`muLt = OrdinalApprox.lfpApprox F ⊥`, `mu α = F (muLt α)`, `nuLt = OrdinalApprox.gfpApprox F ⊤`,
and `nu α = F (nuLt α)`. This places the indexing ordinals in the formal ordinal universe
`Ordinal.{u}` where `World : Type u`, matching Mathlib's `OrdinalApprox` API. The defining
simultaneous recursion equations and their uniqueness are proved in `approximants_muLt_eq`,
`approximants_mu_eq`, `approximants_nuLt_eq`, `approximants_nu_eq`, and `eq_approximants_of_rec`.

This module works with Kripke models (a single accessibility relation and nonempty world type) and
de Bruijn μ-calculus formulas (`CSLibExt.Logics.Modal.MuCalculus`), whereas Bradfield and Stirling
work with labelled transition systems, named variables, and explicit approximant formulas
`μ Z^α. φ`, `μ Z^{<α}. φ`, `ν Z^α. φ` and `ν Z^{<α}. φ` (§§3.3–3.4, pp. 7–9).

## References

- [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors' preprint of 15 November 2005, §3.4,
  p. 9; §§3.3–3.4, pp. 7–8)][bradfield2005modalmucalculi]; published in *Handbook of Modal Logic*,
  Studies in Logic and Practical Reasoning 3, Elsevier, 2007, Chapter 12, pp. 721–756,
  doi:10.1016/S1570-2464(07)80015-2 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Modal.MuCalculus

universe u v

/-- **Four ordinal-indexed families of sets of worlds.** For a type $W : \mathrm{Type}\ u$ of
worlds, a record of four families, each assigning to every ordinal $\alpha$ in the formal ordinal
universe $\mathrm{Ordinal}.\{u\}$ of $W$ a set of worlds (a predicate $W \to \mathrm{Prop}$). The
record imposes no relation between its families. It is the type of the approximants of the fixpoint
formulas of the modal $\mu$-calculus defined below, where for a formula $\varphi$ its four families
hold $\mu^{<\alpha}\varphi$, $\mu^{\alpha}\varphi$, $\nu^{<\alpha}\varphi$ and
$\nu^{\alpha}\varphi$; the record itself is a Lean device that the source does not have. -/
@[ext]
structure FixpointApproximants (World : Type u) : Type (u + 1) where
  /-- The first family; for the approximants defined below, $\mu^{<\alpha}\varphi$. -/
  muLt : Ordinal.{u} → World → Prop
  /-- The second family; for the approximants defined below, $\mu^{\alpha}\varphi$. -/
  mu : Ordinal.{u} → World → Prop
  /-- The third family; for the approximants defined below, $\nu^{<\alpha}\varphi$. -/
  nuLt : Ordinal.{u} → World → Prop
  /-- The fourth family; for the approximants defined below, $\nu^{\alpha}\varphi$. -/
  nu : Ordinal.{u} → World → Prop

section Approximants

variable {World : Type u} {Atom : Type v}
variable (M : KripkeModel World Atom) (env : ℕ → World → Prop) (φ : MuFormula Atom)

/-- **Approximants of the fixpoint formulas of the modal μ-calculus.** Let $M$ be a Kripke model
over a type of atoms with nonempty set of worlds $W$, let $\rho$ be an environment assigning a set
of worlds (as a predicate $W \to \mathrm{Prop}$) to each de Bruijn variable index
$n \in \mathbb{N}$, and let $\varphi$ be a modal $\mu$-calculus formula, so that $\mu\varphi$ and
$\nu\varphi$ bind variable $0$ of $\varphi$. Write $F$ for the fixed-point operator of $\varphi$
under $\rho$: it sends a predicate $S : W \to \mathrm{Prop}$ to the set
$[\![\varphi]\!]_{\rho[0 \mapsto S]}$ of worlds that satisfy $\varphi$ under the extension
$\rho[0 \mapsto S]$ (sending index $0$ to $S$ and index $n + 1$ to $\rho(n)$).

For every ordinal $\alpha$ in the formal ordinal universe $\mathrm{Ordinal}.\{u\}$ of the world
type $W : \mathrm{Type}\ u$, the approximants $\mu^{<\alpha}\varphi$ and $\mu^{\alpha}\varphi$
of $\mu\varphi$ under $\rho$ are the sets of worlds defined by simultaneous recursion on $\alpha$:

$$\mu^{< \alpha}\varphi = \bigcup_{\beta < \alpha} \mu^{\beta}\varphi, \qquad
\mu^{\alpha}\varphi = F\bigl(\mu^{< \alpha}\varphi\bigr).$$

The approximants $\nu^{<\alpha}\varphi$ and $\nu^{\alpha}\varphi$ of $\nu\varphi$ under $\rho$ are
defined dually:

$$\nu^{< \alpha}\varphi = \bigcap_{\beta < \alpha} \nu^{\beta}\varphi, \qquad
\nu^{\alpha}\varphi = F\bigl(\nu^{< \alpha}\varphi\bigr),$$

where the intersection of no sets is $W$ (the everywhere-true predicate). In particular,
$\mu^{< 0}\varphi = \emptyset$ (the everywhere-false predicate) and $\nu^{< 0}\varphi = W$.

This states the approximants for Kripke models (with a single accessibility relation and nonempty
world type $W : \mathrm{Type}\ u$), de Bruijn $\mu$-calculus formulas, and ordinals in the formal
ordinal universe $\mathrm{Ordinal}.\{u\}$ matching $W$, whereas Bradfield and Stirling work with
labelled transition systems, named variables, and explicit approximant formulas
$\mu Z^{\alpha}.\varphi$, $\mu Z^{<\alpha}.\varphi$, $\nu Z^{\alpha}.\varphi$ and
$\nu Z^{<\alpha}.\varphi$ (§§3.3–3.4, pp. 7–9).

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors' preprint of 15 November 2005,
§3.4, p. 9, the approximants; §§3.3–3.4, pp. 7–8, labelled transition systems and named
variables)][bradfield2005modalmucalculi]; published in *Handbook of Modal Logic*, Studies in Logic
and Practical Reasoning 3, Elsevier, 2007, Chapter 12, pp. 721–756,
doi:10.1016/S1570-2464(07)80015-2 (not read; unverified). -/
noncomputable def approximants : FixpointApproximants World where
  muLt := OrdinalApprox.lfpApprox (muOp M env φ) ⊥
  mu α := muOp M env φ (OrdinalApprox.lfpApprox (muOp M env φ) ⊥ α)
  nuLt := OrdinalApprox.gfpApprox (muOp M env φ) ⊤
  nu α := muOp M env φ (OrdinalApprox.gfpApprox (muOp M env φ) ⊤ α)

-- Defining simultaneous recursion equations (Bradfield and Stirling, §3.4, p. 9).

theorem approximants_muLt_eq (α : Ordinal.{u}) :
    (approximants M env φ).muLt α = ⨆ β < α, (approximants M env φ).mu β := by
  change OrdinalApprox.lfpApprox (muOp M env φ) ⊥ α =
    ⨆ β < α, muOp M env φ (OrdinalApprox.lfpApprox (muOp M env φ) ⊥ β)
  rw [OrdinalApprox.lfpApprox, bot_sup_eq]

theorem approximants_mu_eq (α : Ordinal.{u}) :
    (approximants M env φ).mu α = muOp M env φ ((approximants M env φ).muLt α) := rfl

theorem approximants_nuLt_eq (α : Ordinal.{u}) :
    (approximants M env φ).nuLt α = ⨅ β < α, (approximants M env φ).nu β := by
  change OrdinalApprox.gfpApprox (muOp M env φ) ⊤ α =
    ⨅ β < α, muOp M env φ (OrdinalApprox.gfpApprox (muOp M env φ) ⊤ β)
  rw [OrdinalApprox.gfpApprox, top_inf_eq]

theorem approximants_nu_eq (α : Ordinal.{u}) :
    (approximants M env φ).nu α = muOp M env φ ((approximants M env φ).nuLt α) := rfl

-- Pointwise membership forms of the defining equations.

theorem approximants_muLt_iff (α : Ordinal.{u}) (w : World) :
    (approximants M env φ).muLt α w ↔ ∃ β < α, (approximants M env φ).mu β w := by
  rw [approximants_muLt_eq]
  simp only [iSup_apply, iSup_Prop_eq, exists_prop]

theorem approximants_mu_iff (α : Ordinal.{u}) (w : World) :
    (approximants M env φ).mu α w ↔
      sat M (extendEnv env ((approximants M env φ).muLt α)) φ w := Iff.rfl

theorem approximants_nuLt_iff (α : Ordinal.{u}) (w : World) :
    (approximants M env φ).nuLt α w ↔ ∀ β < α, (approximants M env φ).nu β w := by
  rw [approximants_nuLt_eq]
  simp only [iInf_apply, iInf_Prop_eq]

theorem approximants_nu_iff (α : Ordinal.{u}) (w : World) :
    (approximants M env φ).nu α w ↔
      sat M (extendEnv env ((approximants M env φ).nuLt α)) φ w := Iff.rfl

-- Uniqueness of the simultaneous recursion.

theorem eq_approximants_of_rec {A : FixpointApproximants World}
    (hmuLt : ∀ α, A.muLt α = ⨆ β < α, A.mu β)
    (hmu : ∀ α, A.mu α = muOp M env φ (A.muLt α))
    (hnuLt : ∀ α, A.nuLt α = ⨅ β < α, A.nu β)
    (hnu : ∀ α, A.nu α = muOp M env φ (A.nuLt α)) :
    A = approximants M env φ := by
  have hmu_both : ∀ α, A.muLt α = (approximants M env φ).muLt α ∧
      A.mu α = (approximants M env φ).mu α := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hlt : A.muLt α = (approximants M env φ).muLt α := by
        rw [hmuLt, approximants_muLt_eq]
        refine iSup_congr fun β => iSup_congr fun hβ => (ih β hβ).2
      refine ⟨hlt, ?_⟩
      rw [hmu, approximants_mu_eq, hlt]
  have hnu_both : ∀ α, A.nuLt α = (approximants M env φ).nuLt α ∧
      A.nu α = (approximants M env φ).nu α := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hlt : A.nuLt α = (approximants M env φ).nuLt α := by
        rw [hnuLt, approximants_nuLt_eq]
        refine iInf_congr fun β => iInf_congr fun hβ => (ih β hβ).2
      refine ⟨hlt, ?_⟩
      rw [hnu, approximants_nu_eq, hlt]
  ext α w
  · exact congrFun (hmu_both α).1 w |> Eq.to_iff
  · exact congrFun (hmu_both α).2 w |> Eq.to_iff
  · exact congrFun (hnu_both α).1 w |> Eq.to_iff
  · exact congrFun (hnu_both α).2 w |> Eq.to_iff

-- Base cases at ordinal `0`.

@[simp]
theorem approximants_muLt_zero : (approximants M env φ).muLt 0 = ⊥ :=
  OrdinalApprox.lfpApprox_zero (muOp M env φ)

@[simp]
theorem approximants_nuLt_zero : (approximants M env φ).nuLt 0 = ⊤ :=
  OrdinalApprox.gfpApprox_zero (muOp M env φ)

theorem approximants_mu_zero : (approximants M env φ).mu 0 = muOp M env φ ⊥ := by
  rw [approximants_mu_eq, approximants_muLt_zero]

theorem approximants_nu_zero : (approximants M env φ).nu 0 = muOp M env φ ⊤ := by
  rw [approximants_nu_eq, approximants_nuLt_zero]

-- Successor and limit equations (relating to the standard indexing remarked in §3.4, p. 9).

@[simp]
theorem approximants_muLt_add_one (α : Ordinal.{u}) :
    (approximants M env φ).muLt (α + 1) = (approximants M env φ).mu α :=
  OrdinalApprox.lfpApprox_add_one (muOp M env φ) bot_le α

@[simp]
theorem approximants_nuLt_add_one (α : Ordinal.{u}) :
    (approximants M env φ).nuLt (α + 1) = (approximants M env φ).nu α :=
  OrdinalApprox.gfpApprox_add_one (muOp M env φ) le_top α

theorem approximants_mu_add_one (α : Ordinal.{u}) :
    (approximants M env φ).mu (α + 1) = muOp M env φ ((approximants M env φ).mu α) := by
  rw [approximants_mu_eq, approximants_muLt_add_one]

theorem approximants_nu_add_one (α : Ordinal.{u}) :
    (approximants M env φ).nu (α + 1) = muOp M env φ ((approximants M env φ).nu α) := by
  rw [approximants_nu_eq, approximants_nuLt_add_one]

theorem approximants_muLt_of_isSuccLimit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    (approximants M env φ).muLt α = ⨆ β : Set.Iio α, (approximants M env φ).muLt β :=
  OrdinalApprox.lfpApprox_of_isSuccLimit (muOp M env φ) hα

theorem approximants_nuLt_of_isSuccLimit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    (approximants M env φ).nuLt α = ⨅ β : Set.Iio α, (approximants M env φ).nuLt β :=
  OrdinalApprox.gfpApprox_of_isSuccLimit (muOp M env φ) hα

-- Finite ordinals coincide with `Function.iterate`.

theorem approximants_muLt_natCast (n : ℕ) :
    (approximants M env φ).muLt (n : Ordinal.{u}) = (muOp M env φ)^[n] ⊥ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, approximants_muLt_add_one, approximants_mu_eq, ih,
      Function.iterate_succ_apply']

theorem approximants_mu_natCast (n : ℕ) :
    (approximants M env φ).mu (n : Ordinal.{u}) = (muOp M env φ)^[n + 1] ⊥ := by
  rw [approximants_mu_eq, approximants_muLt_natCast, Function.iterate_succ_apply']

theorem approximants_nuLt_natCast (n : ℕ) :
    (approximants M env φ).nuLt (n : Ordinal.{u}) = (muOp M env φ)^[n] ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, approximants_nuLt_add_one, approximants_nu_eq, ih,
      Function.iterate_succ_apply']

theorem approximants_nu_natCast (n : ℕ) :
    (approximants M env φ).nu (n : Ordinal.{u}) = (muOp M env φ)^[n + 1] ⊤ := by
  rw [approximants_nu_eq, approximants_nuLt_natCast, Function.iterate_succ_apply']

-- Monotonicity in the ordinal.

theorem approximants_muLt_mono : Monotone (approximants M env φ).muLt :=
  OrdinalApprox.lfpApprox_mono_right (muOp M env φ)

theorem approximants_mu_mono : Monotone (approximants M env φ).mu :=
  (muOp M env φ).monotone.comp (approximants_muLt_mono M env φ)

theorem approximants_nuLt_anti : Antitone (approximants M env φ).nuLt :=
  OrdinalApprox.gfpApprox_anti_right (muOp M env φ)

theorem approximants_nu_anti : Antitone (approximants M env φ).nu :=
  (muOp M env φ).monotone.comp_antitone (approximants_nuLt_anti M env φ)

theorem approximants_muLt_le_mu (α : Ordinal.{u}) :
    (approximants M env φ).muLt α ≤ (approximants M env φ).mu α := by
  rw [← approximants_muLt_add_one]
  exact approximants_muLt_mono M env φ (Order.le_succ α)

theorem approximants_nu_le_nuLt (α : Ordinal.{u}) :
    (approximants M env φ).nu α ≤ (approximants M env φ).nuLt α := by
  rw [← approximants_nuLt_add_one]
  exact approximants_nuLt_anti M env φ (Order.le_succ α)

-- Relation to the fixpoint denotations `sat M env (.mu φ)` and `sat M env (.nu φ)`.

theorem approximants_muLt_le_sat_mu (α : Ordinal.{u}) :
    (approximants M env φ).muLt α ≤ sat M env (.mu φ) := by
  rw [sat_mu_eq_lfp]
  exact OrdinalApprox.lfpApprox_le_of_mem_fixedPoints (muOp M env φ)
    (OrderHom.isFixedPt_lfp _) bot_le α

theorem approximants_mu_le_sat_mu (α : Ordinal.{u}) :
    (approximants M env φ).mu α ≤ sat M env (.mu φ) := by
  rw [sat_mu_eq_lfp, approximants_mu_eq]
  exact (muOp M env φ).map_le_lfp (sat_mu_eq_lfp M env φ ▸ approximants_muLt_le_sat_mu M env φ α)

theorem sat_nu_le_approximants_nuLt (α : Ordinal.{u}) :
    sat M env (.nu φ) ≤ (approximants M env φ).nuLt α := by
  rw [sat_nu_eq_gfp]
  exact OrdinalApprox.le_gfpApprox_of_mem_fixedPoints (muOp M env φ)
    (OrderHom.isFixedPt_gfp _) le_top α

theorem sat_nu_le_approximants_nu (α : Ordinal.{u}) :
    sat M env (.nu φ) ≤ (approximants M env φ).nu α := by
  rw [sat_nu_eq_gfp, approximants_nu_eq]
  exact (muOp M env φ).gfp_le_map (sat_nu_eq_gfp M env φ ▸ sat_nu_le_approximants_nuLt M env φ α)

theorem sat_mu_eq_iSup_approximants_mu :
    sat M env (.mu φ) = ⨆ α : Ordinal.{u}, (approximants M env φ).mu α := by
  apply le_antisymm
  · rw [sat_mu_eq_lfp, ← OrdinalApprox.lfpApprox_ord_eq_lfp (muOp M env φ)]
    exact (approximants_muLt_le_mu M env φ _).trans
      (le_iSup (approximants M env φ).mu _)
  · exact iSup_le (approximants_mu_le_sat_mu M env φ)

theorem sat_nu_eq_iInf_approximants_nu :
    sat M env (.nu φ) = ⨅ α : Ordinal.{u}, (approximants M env φ).nu α := by
  apply le_antisymm
  · exact le_iInf (sat_nu_le_approximants_nu M env φ)
  · rw [sat_nu_eq_gfp, ← OrdinalApprox.gfpApprox_ord_eq_gfp (muOp M env φ)]
    exact (iInf_le (approximants M env φ).nu _).trans
      (approximants_nu_le_nuLt M env φ _)

-- Duality between `μ` and `ν` approximants under meta-level negation.

private theorem approximants_neg_muLt_and_mu (α : Ordinal.{u}) :
    (approximants M (fun n w => ¬ env n w) (MuFormula.neg φ)).muLt α =
        (fun w => ¬ (approximants M env φ).nuLt α w) ∧
      (approximants M (fun n w => ¬ env n w) (MuFormula.neg φ)).mu α =
        (fun w => ¬ (approximants M env φ).nu α w) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hlt : (approximants M (fun n w => ¬ env n w) (MuFormula.neg φ)).muLt α =
        (fun w => ¬ (approximants M env φ).nuLt α w) := by
      funext w
      apply propext
      rw [approximants_muLt_iff, approximants_nuLt_iff, not_forall]
      constructor
      · rintro ⟨β, hβ, hw⟩
        rw [(ih β hβ).2] at hw
        exact ⟨β, not_imp.mpr ⟨hβ, hw⟩⟩
      · rintro ⟨β, h⟩
        rw [not_imp] at h
        refine ⟨β, h.1, ?_⟩
        rw [(ih β h.1).2]
        exact h.2
    refine ⟨hlt, ?_⟩
    funext w
    apply propext
    rw [approximants_mu_iff, approximants_nu_iff, hlt, ← extendEnv_compl]
    exact sat_neg M φ (extendEnv env ((approximants M env φ).nuLt α)) w

theorem approximants_neg_muLt (α : Ordinal.{u}) :
    (approximants M (fun n w => ¬ env n w) (MuFormula.neg φ)).muLt α =
      (fun w => ¬ (approximants M env φ).nuLt α w) :=
  (approximants_neg_muLt_and_mu M env φ α).1

theorem approximants_neg_mu (α : Ordinal.{u}) :
    (approximants M (fun n w => ¬ env n w) (MuFormula.neg φ)).mu α =
      (fun w => ¬ (approximants M env φ).nu α w) :=
  (approximants_neg_muLt_and_mu M env φ α).2

theorem approximants_neg_nuLt (α : Ordinal.{u}) :
    (approximants M (fun n w => ¬ env n w) (MuFormula.neg φ)).nuLt α =
      (fun w => ¬ (approximants M env φ).muLt α w) := by
  have h := approximants_neg_muLt M (fun n w => ¬ env n w) (MuFormula.neg φ) α
  have henv : (fun n w => ¬ ¬ env n w) = env := funext fun n => compl_compl (env n)
  rw [henv, MuFormula.neg_neg] at h
  funext w
  apply propext
  rw [congrFun h w, not_not]

theorem approximants_neg_nu (α : Ordinal.{u}) :
    (approximants M (fun n w => ¬ env n w) (MuFormula.neg φ)).nu α =
      (fun w => ¬ (approximants M env φ).mu α w) := by
  have h := approximants_neg_mu M (fun n w => ¬ env n w) (MuFormula.neg φ) α
  have henv : (fun n w => ¬ ¬ env n w) = env := funext fun n => compl_compl (env n)
  rw [henv, MuFormula.neg_neg] at h
  funext w
  apply propext
  rw [congrFun h w, not_not]

end Approximants

section EnvMonotonicity

variable {World : Type u} {Atom : Type v}
variable (M : KripkeModel World Atom) (φ : MuFormula Atom)

theorem muOp_mono_env {env env' : ℕ → World → Prop} (h : ∀ n, env n ≤ env' n) :
    muOp M env φ ≤ muOp M env' φ := fun _ =>
  sat_mono_env M φ fun n => by cases n with | zero => exact le_rfl | succ n => exact h n

theorem approximants_muLt_mono_env {env env' : ℕ → World → Prop} (h : ∀ n, env n ≤ env' n)
    (α : Ordinal.{u}) :
    (approximants M env φ).muLt α ≤ (approximants M env' φ).muLt α :=
  OrdinalApprox.lfpApprox_mono_left (muOp_mono_env M φ h) ⊥ α

theorem approximants_mu_mono_env {env env' : ℕ → World → Prop} (h : ∀ n, env n ≤ env' n)
    (α : Ordinal.{u}) :
    (approximants M env φ).mu α ≤ (approximants M env' φ).mu α :=
  (muOp_mono_env M φ h _).trans
    ((muOp M env' φ).monotone (approximants_muLt_mono_env M φ h α))

theorem approximants_nuLt_mono_env {env env' : ℕ → World → Prop} (h : ∀ n, env n ≤ env' n)
    (α : Ordinal.{u}) :
    (approximants M env φ).nuLt α ≤ (approximants M env' φ).nuLt α :=
  OrdinalApprox.gfpApprox_mono_left (muOp_mono_env M φ h) ⊤ α

theorem approximants_nu_mono_env {env env' : ℕ → World → Prop} (h : ∀ n, env n ≤ env' n)
    (α : Ordinal.{u}) :
    (approximants M env φ).nu α ≤ (approximants M env' φ).nu α :=
  (muOp_mono_env M φ h _).trans
    ((muOp M env' φ).monotone (approximants_nuLt_mono_env M φ h α))

end EnvMonotonicity

end Cslib.Modal.MuCalculus
