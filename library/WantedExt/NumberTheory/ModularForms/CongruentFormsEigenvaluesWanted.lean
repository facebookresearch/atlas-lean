/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import MathlibExt.NumberTheory.ModularForms.HeckeTypeStable

/-! # Hecke eigenvalues of congruent modular forms at a finite place -/

open CongruenceSubgroup ModularFormClass

namespace MetaMathlibExt.CongruentForms

/-- **Hecke eigenvalues of congruent forms modulo a finite place.** Let $K \subseteq \mathbb C$
be a number field, $v$ a finite place, $O$ its valuation ring in $K$ and $\kappa$ its residue
field. Write a bar for reduction from $O$ to $\kappa$. Let $N \ge 1$ and let $f,f'$ be modular
forms on $\Gamma_1(N)$ of integer weights $k,k'$ transforming on $\Gamma_0(N)$ through the
Dirichlet characters $\varepsilon,\varepsilon'$ modulo $N$ evaluated at the lower-right entry,
respectively. Suppose their $q$-expansion coefficients $c_n,c'_n$ lie in $O$ and satisfy
$\bar c_n=\bar c'_n$ for all $n \ge 0$. Then the reduction of $f$ is nonzero if and only if
that of $f'$ is nonzero.

Let $p \nmid N$ be prime and suppose that $\varepsilon(p)p^{k-1}$ and
$\varepsilon'(p)p^{k'-1}$ lie in $O$ and have equal residues. For any $a \in \kappa$, if
$T_p f$ has coefficients in $O$ and its reduction equals $a$ times the reduction of $f$,
then the same holds for $f'$ with the same $a$. This eigenvalue condition compares all
coefficients, including the constant term, and does not require a nonzero reduction.

This special case follows from
`MetaMathlibExt.CongruentForms.congruent_forms_coeff_recurrence_transfer`
and the Hecke coefficient formula `ModularForm.qCoeff_heckeTGamma1`.

Source: ATLAS, *Congruent forms modulo λ have the same eigenvalues modulo λ*
(`af_118e1ad631f19c0bc843bab5`, statement). -/
public theorem_wanted congruent_forms_same_hecke_eigenvalue_mod_place
    (K : Subfield ℂ) [NumberField K] (v : NumberField.FinitePlace K)
    {N : ℕ} [NeZero N] {k k' : ℤ} {ε ε' : DirichletCharacter ℂ N}
    (f : ModularForm (Gamma1 N) k) (f' : ModularForm (Gamma1 N) k')
    (hf : ModularForm.HasNebentypus ε f) (hf' : ModularForm.HasNebentypus ε' f') :
    let O := (v.maximalIdeal.valuation K).integer
    let ι : O → ℂ := fun x ↦ ((x : K) : ℂ)
    let red := IsLocalRing.residue O
    ∀ c c' : ℕ → O, (∀ n, ι (c n) = qCoeff f n) → (∀ n, ι (c' n) = qCoeff f' n) →
      (∀ n, red (c n) = red (c' n)) →
      ((∃ n, red (c n) ≠ 0) ↔ ∃ n, red (c' n) ≠ 0) ∧
      ∀ (p : ℕ) (hp : p.Prime), ¬p ∣ N → ∀ e e' : O,
        ι e = ε (p : ZMod N) * (p : ℂ) ^ (k - 1) →
        ι e' = ε' (p : ZMod N) * (p : ℂ) ^ (k' - 1) → red e = red e' →
        ∀ a : IsLocalRing.ResidueField O,
          (∀ n, ∃ y : O, ι y = qCoeff (ModularForm.heckeTGamma1 hp f) n ∧ red y = a * red (c n)) →
          ∀ n, ∃ y : O, ι y = qCoeff (ModularForm.heckeTGamma1 hp f') n ∧ red y = a * red (c' n)

end MetaMathlibExt.CongruentForms
