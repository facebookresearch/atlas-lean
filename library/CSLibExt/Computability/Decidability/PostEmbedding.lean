/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Parikh
public import Mathlib.Computability.Language

/-!
# Post embedding problems with directness and codirectness constraints

The regular Post embedding problem asks, for morphisms `u` and `v` of free monoids and a regular
language `R`, whether some word `σ ∈ R` has `u(σ)` as a subword of `v(σ)`. Its variants also ask
for the embedding on the prefixes or suffixes of `σ` that lie in a second language `R'`, or on
all prefixes and all suffixes at once.

## Main definitions

* `IsPEPSolution u v R σ`: `σ ∈ R` and `u(σ) ⊑ v(σ)`.
* `IsPartialCodirSolution u v R R' σ`, `IsPartialDirSolution u v R R' σ`: partial codirectness
  and partial directness, for the suffixes or prefixes of `σ` that lie in `R'`.
* `IsDirSolution u v R σ`: directness, for all prefixes of `σ`.
* `IsCoDirSolution u v R σ`: directness and codirectness together.
* `IsPresburgerDefinable L`: the words of `L` are those whose Parikh vector lies in a semilinear
  set.
* `PEP`, `PEPPartialCodir`, `PEPPartialDir`, `PEPDir`, `PEPCoDir`: the instances that have a
  solution.

## Implementation notes

A morphism of free monoids from words over `α` to words over `β` is given by the images
`u : α → List β` of the letters, and the image of a word `σ` is `σ.flatMap u`. The subword
relation $s \sqsubseteq t$ is `List.Sublist s t`: `s` arises from `t` by erasing letters. The
problems are predicates on all morphisms and languages; the instances of each problem are those
with a regular `R` and, for the constraints with `R'`, an `R'` in the class the problem allows
(regular, deterministic context-free, or Presburger-definable), which statements about the
problems assume. Finiteness of the alphabets is likewise left to those statements.

## References

* [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems*
  (§1, §2, Definition 4, §7)][karandikar2015generalized]
-/

public section

namespace Cslib.Decidability.Post

variable {α β : Type*}

/-- **Solution of the regular Post embedding problem.** A word `σ` over `α` is a solution of the
instance `(u, v, R)`, for morphisms given by the letter images `u v : α → List β` and a language
`R` over `α`, when `σ ∈ R` and $u(\sigma) \sqsubseteq v(\sigma)$ (`List.Sublist`): the letters
of `u(σ)` occur in `v(σ)` in the same order, not necessarily consecutively.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§1, p. 1, and
§2, subwords, p. 3)][karandikar2015generalized]. -/
def IsPEPSolution (u v : α → List β) (R : Language α) (σ : List α) : Prop :=
  σ ∈ R ∧ (σ.flatMap u).Sublist (σ.flatMap v)

/-- **Partially codirect solution.** `σ` is a solution of the instance `(u, v, R, R')` with
partial codirectness when it solves `(u, v, R)` and $u(\tau) \sqsubseteq v(\tau)$ for each
suffix $\tau$ in `R'` ($\sigma = \tau_0 \tau$, the empty word and $\sigma$ included).

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (Definition 4,
p. 4)][karandikar2015generalized]. -/
def IsPartialCodirSolution (u v : α → List β) (R R' : Language α) (σ : List α) : Prop :=
  IsPEPSolution u v R σ ∧
    ∀ τ₀ τ, σ = τ₀ ++ τ → τ ∈ R' → (τ.flatMap u).Sublist (τ.flatMap v)

/-- **Partially direct solution.** `σ` is a solution of the instance `(u, v, R, R')` with
partial directness when it solves `(u, v, R)` and $u(\tau) \sqsubseteq v(\tau)$ whenever
$\tau$ is a prefix of $\sigma$ ($\sigma = \tau \tau'$, the empty word and $\sigma$ included)
that belongs to `R'`.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (Definition 4,
p. 4)][karandikar2015generalized]. -/
def IsPartialDirSolution (u v : α → List β) (R R' : Language α) (σ : List α) : Prop :=
  IsPEPSolution u v R σ ∧
    ∀ τ τ', σ = τ ++ τ' → τ ∈ R' → (τ.flatMap u).Sublist (τ.flatMap v)

/-- **Direct solution.** `σ` is a direct solution of the instance `(u, v, R)` when `σ ∈ R` and
$u(\tau) \sqsubseteq v(\tau)$ whenever $\tau$ is a prefix of $\sigma$, $\sigma$ itself
included.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§1,
p. 1)][karandikar2015generalized]. -/
def IsDirSolution (u v : α → List β) (R : Language α) (σ : List α) : Prop :=
  σ ∈ R ∧ ∀ τ τ', σ = τ ++ τ' → (τ.flatMap u).Sublist (τ.flatMap v)

/-- **Direct and codirect solution.** `σ` is a solution of the instance `(u, v, R)` with
combined directness and codirectness when `σ ∈ R` and, for every factorization
$\sigma = \tau \tau'$, both $u(\tau) \sqsubseteq v(\tau)$ and $u(\tau') \sqsubseteq v(\tau')$.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§7,
p. 11)][karandikar2015generalized]. -/
def IsCoDirSolution (u v : α → List β) (R : Language α) (σ : List α) : Prop :=
  σ ∈ R ∧ ∀ τ τ', σ = τ ++ τ' →
    (τ.flatMap u).Sublist (τ.flatMap v) ∧ (τ'.flatMap u).Sublist (τ'.flatMap v)

/-- **Presburger-definable language.** A language `L` over `α` is Presburger-definable when, for
some semilinear set `S` of vectors in $\mathbb{N}^{\alpha}$ (`Cslib.Language.IsSemilinear`), the
words of `L` are exactly the words whose Parikh vector (`Cslib.Language.parikhVector`) lies in
`S`. The ATLAS roadmap page *Post embedding problems with directness and codirectness constraints*
calls such a set equivalently Presburger-definable; for Mathlib's semilinear sets that equivalence
is `FirstOrder.Language.presburger.definable_iff_isSemilinearSet`, which the ATLAS roadmap page
*Semilinear sets are the sets definable in Presburger arithmetic* records.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§7,
p. 11)][karandikar2015generalized]. -/
def IsPresburgerDefinable [DecidableEq α] (L : Language α) : Prop :=
  ∃ S : Set (α → ℕ), Cslib.Language.IsSemilinear S ∧
    ∀ w, w ∈ L ↔ Cslib.Language.parikhVector w ∈ S

/-- **Regular Post embedding problem.** The instance `(u, v, R)` has a solution: some `σ ∈ R` has
$u(\sigma) \sqsubseteq v(\sigma)$. The definition takes any language `R`; the problem
$\mathrm{PEP}$ takes `R` regular (`Language.IsRegular`).

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§1,
p. 1)][karandikar2015generalized]. -/
def PEP (u v : α → List β) (R : Language α) : Prop :=
  ∃ σ, IsPEPSolution u v R σ

/-- **Post embedding with partial codirectness.** The instance `(u, v, R, R')` admits a partially
codirect solution. The definition takes any languages `R` and `R'`; with `R` regular
(`Language.IsRegular`), the problem is $\mathrm{PEP}^{\mathrm{partial}}_{\mathrm{codir}}$ for `R'`
regular, $\mathrm{PEP}^{\mathrm{partial[DCFL]}}_{\mathrm{codir}}$ for `R'` deterministic
context-free (`Cslib.Language.IsDeterministicContextFree`), and
$\mathrm{PEP}^{\mathrm{partial[Pres]}}_{\mathrm{codir}}$ for `R'` Presburger-definable
(`IsPresburgerDefinable`).

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (Definition 4,
p. 4, and §7, p. 11)][karandikar2015generalized]. -/
def PEPPartialCodir (u v : α → List β) (R R' : Language α) : Prop :=
  ∃ σ, IsPartialCodirSolution u v R R' σ

/-- **Post embedding with partial directness.** The instance `(u, v, R, R')` has a partially direct
solution. The definition takes any languages `R` and `R'`; the problem
$\mathrm{PEP}^{\mathrm{partial}}_{\mathrm{dir}}$ takes both regular (`Language.IsRegular`).

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (Definition 4,
p. 4)][karandikar2015generalized]. -/
def PEPPartialDir (u v : α → List β) (R R' : Language α) : Prop :=
  ∃ σ, IsPartialDirSolution u v R R' σ

/-- **Post embedding with directness.** The instance `(u, v, R)` has a direct solution. The
definition takes any language `R`; the problem $\mathrm{PEP}_{\mathrm{dir}}$ takes `R` regular
(`Language.IsRegular`).

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§1,
p. 1)][karandikar2015generalized]. -/
def PEPDir (u v : α → List β) (R : Language α) : Prop :=
  ∃ σ, IsDirSolution u v R σ

/-- **Post embedding with directness and codirectness.** The instance `(u, v, R)` has a solution
that is both direct and codirect. The definition takes any language `R`; the problem
$\mathrm{PEP}_{\mathrm{co\&dir}}$ takes `R` regular (`Language.IsRegular`).

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§7,
p. 11)][karandikar2015generalized]. -/
def PEPCoDir (u v : α → List β) (R : Language α) : Prop :=
  ∃ σ, IsCoDirSolution u v R σ

/-- **Unfolding PEP solutions.** `σ` solves `(u, v, R)` exactly when `σ ∈ R` and
$u(\sigma) \sqsubseteq v(\sigma)$.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§1,
p. 1)][karandikar2015generalized]. -/
theorem isPEPSolution_iff (u v : α → List β) (R : Language α) (σ : List α) :
    IsPEPSolution u v R σ ↔ σ ∈ R ∧ (σ.flatMap u).Sublist (σ.flatMap v) := by
  rw [IsPEPSolution]

/-- **Unfolding partially codirect solutions.** `σ` is a partially codirect solution of
`(u, v, R, R')` exactly when it solves `(u, v, R)` and every suffix of `σ` in `R'` embeds.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (Definition 4,
p. 4)][karandikar2015generalized]. -/
theorem isPartialCodirSolution_iff (u v : α → List β) (R R' : Language α) (σ : List α) :
    IsPartialCodirSolution u v R R' σ ↔ IsPEPSolution u v R σ ∧
      ∀ τ₀ τ, σ = τ₀ ++ τ → τ ∈ R' → (τ.flatMap u).Sublist (τ.flatMap v) := by
  rw [IsPartialCodirSolution]

/-- **Unfolding partially direct solutions.** `σ` is a partially direct solution of
`(u, v, R, R')` exactly when it solves `(u, v, R)` and every prefix of `σ` in `R'` embeds.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (Definition 4,
p. 4)][karandikar2015generalized]. -/
theorem isPartialDirSolution_iff (u v : α → List β) (R R' : Language α) (σ : List α) :
    IsPartialDirSolution u v R R' σ ↔ IsPEPSolution u v R σ ∧
      ∀ τ τ', σ = τ ++ τ' → τ ∈ R' → (τ.flatMap u).Sublist (τ.flatMap v) := by
  rw [IsPartialDirSolution]

/-- **Unfolding direct solutions.** `σ` is a direct solution of `(u, v, R)` exactly when `σ ∈ R`
and every prefix of `σ` embeds.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§1,
p. 1)][karandikar2015generalized]. -/
theorem isDirSolution_iff (u v : α → List β) (R : Language α) (σ : List α) :
    IsDirSolution u v R σ ↔ σ ∈ R ∧ ∀ τ τ', σ = τ ++ τ' → (τ.flatMap u).Sublist (τ.flatMap v) := by
  rw [IsDirSolution]

/-- **Unfolding direct and codirect solutions.** `σ` is a direct and codirect solution of
`(u, v, R)` exactly when `σ ∈ R` and both factors of every factorization of `σ` embed.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§7,
p. 11)][karandikar2015generalized]. -/
theorem isCoDirSolution_iff (u v : α → List β) (R : Language α) (σ : List α) :
    IsCoDirSolution u v R σ ↔ σ ∈ R ∧ ∀ τ τ', σ = τ ++ τ' →
      (τ.flatMap u).Sublist (τ.flatMap v) ∧ (τ'.flatMap u).Sublist (τ'.flatMap v) := by
  rw [IsCoDirSolution]

/-- **Unfolding Presburger-definability.** `L` is Presburger-definable exactly when it is the set
of words whose Parikh vector lies in some semilinear set.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§7,
p. 11)][karandikar2015generalized]. -/
theorem isPresburgerDefinable_iff [DecidableEq α] (L : Language α) :
    IsPresburgerDefinable L ↔ ∃ S : Set (α → ℕ), Cslib.Language.IsSemilinear S ∧
      ∀ w, w ∈ L ↔ Cslib.Language.parikhVector w ∈ S := by
  rw [IsPresburgerDefinable]

/-- **Unfolding PEP.** The instance `(u, v, R)` of $\mathrm{PEP}$ holds exactly when it has a
solution.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§1,
p. 1)][karandikar2015generalized]. -/
theorem pep_iff (u v : α → List β) (R : Language α) :
    PEP u v R ↔ ∃ σ, IsPEPSolution u v R σ := by
  rw [PEP]

/-- **Unfolding partial codirectness.** The instance `(u, v, R, R')` holds exactly when it has a
partially codirect solution.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (Definition 4,
p. 4)][karandikar2015generalized]. -/
theorem pepPartialCodir_iff (u v : α → List β) (R R' : Language α) :
    PEPPartialCodir u v R R' ↔ ∃ σ, IsPartialCodirSolution u v R R' σ := by
  rw [PEPPartialCodir]

/-- **Unfolding partial directness.** The instance `(u, v, R, R')` holds exactly when it has a
partially direct solution.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (Definition 4,
p. 4)][karandikar2015generalized]. -/
theorem pepPartialDir_iff (u v : α → List β) (R R' : Language α) :
    PEPPartialDir u v R R' ↔ ∃ σ, IsPartialDirSolution u v R R' σ := by
  rw [PEPPartialDir]

/-- **Unfolding directness.** The instance `(u, v, R)` of $\mathrm{PEP}_{\mathrm{dir}}$ holds
exactly when it has a direct solution.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§1,
p. 1)][karandikar2015generalized]. -/
theorem pepDir_iff (u v : α → List β) (R : Language α) :
    PEPDir u v R ↔ ∃ σ, IsDirSolution u v R σ := by
  rw [PEPDir]

/-- **Unfolding directness and codirectness.** The instance `(u, v, R)` of
$\mathrm{PEP}_{\mathrm{co\&dir}}$ holds exactly when it has a direct and codirect solution.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (§7,
p. 11)][karandikar2015generalized]. -/
theorem pepCoDir_iff (u v : α → List β) (R : Language α) :
    PEPCoDir u v R ↔ ∃ σ, IsCoDirSolution u v R σ := by
  rw [PEPCoDir]

/-- **Partial directness with every prefix is directness.** When `R'` contains every word,
partially direct solutions of `(u, v, R, R')` are exactly the direct solutions of `(u, v, R)`: the
problem $\mathrm{PEP}^{\mathrm{partial}}_{\mathrm{dir}}$ with $R' = \Sigma^*$ is
$\mathrm{PEP}_{\mathrm{dir}}$.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (Definition 4,
p. 4)][karandikar2015generalized]. -/
theorem isPartialDirSolution_iff_isDirSolution {u v : α → List β} {R R' : Language α}
    (hR' : ∀ τ, τ ∈ R') (σ : List α) :
    IsPartialDirSolution u v R R' σ ↔ IsDirSolution u v R σ := by
  rw [isPartialDirSolution_iff, isPEPSolution_iff, isDirSolution_iff]
  constructor
  · rintro ⟨⟨hσ, -⟩, h⟩
    exact ⟨hσ, fun τ τ' h' => h τ τ' h' (hR' τ)⟩
  · rintro ⟨hσ, h⟩
    exact ⟨⟨hσ, by simpa using h σ [] (List.append_nil σ).symm⟩, fun τ τ' h' _ => h τ τ' h'⟩

/-- **Partial directness with no prefix is the plain problem.** When `R'` contains no word,
partially direct solutions of `(u, v, R, R')` are exactly the solutions of `(u, v, R)`: the
problem $\mathrm{PEP}^{\mathrm{partial}}_{\mathrm{dir}}$ with $R' = \emptyset$ is $\mathrm{PEP}$.

Source: [P. Karandikar and Ph. Schnoebelen, *Generalized Post embedding problems* (Definition 4,
p. 4)][karandikar2015generalized]. -/
theorem isPartialDirSolution_iff_isPEPSolution {u v : α → List β} {R R' : Language α}
    (hR' : ∀ τ, τ ∉ R') (σ : List α) :
    IsPartialDirSolution u v R R' σ ↔ IsPEPSolution u v R σ := by
  rw [isPartialDirSolution_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun τ _ _ hτ => absurd hτ (hR' τ)⟩⟩

end Cslib.Decidability.Post
