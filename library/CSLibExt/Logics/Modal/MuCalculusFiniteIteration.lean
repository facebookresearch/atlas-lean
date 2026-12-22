/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.MuCalculus
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.Order.FixedPoints.Finset

/-!
# Finite-model fixpoint iteration for the modal μ-calculus

On a Kripke model whose type of worlds `World` is finite with cardinality `n = Nat.card World`,
the denotation of a least fixpoint formula `μ φ` equals the supremum (union) of the iterates
`F^[k] ⊥` of its monotone operator `F = muOp M env φ` for `0 ≤ k ≤ n`, and dually the denotation
of `ν φ` equals the infimum (intersection) of `F^[k] ⊤` for `0 ≤ k ≤ n`.

## References

- [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors' preprint of 15 November 2005,
  §3.2, pp. 6–7; §§3.3–3.4, pp. 7–8)][bradfield2005modalmucalculi]; published in *Handbook of Modal
  Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, Chapter 12, pp. 721–756,
  doi:10.1016/S1570-2464(07)80015-2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Modal.MuCalculus

/-- **On a Kripke model with $n$ worlds, fixpoint formulas are given by the iterates of their
operator up to $n$.** Let $M$ be a Kripke model whose set of worlds $W$ is finite with
$n = |W|$ elements, let $\rho$ be an environment assigning a set of worlds to each de Bruijn
variable index $m \in \mathbb{N}$, and let $\varphi$ be a modal $\mu$-calculus formula. Write $F$
for the fixed-point operator of $\varphi$ under $\rho$, which sends a set of worlds $S$ to the set
$[\![\varphi]\!]_{\rho[0 \mapsto S]}$ of worlds satisfying $\varphi$ under the extension
$\rho[0 \mapsto S]$ (sending index $0$ to $S$ and index $m + 1$ to $\rho(m)$), and write $F^k$ for
the $k$-fold iterate of $F$ with $F^0$ the identity. Then, viewing sets of worlds as predicates
$W \to \mathrm{Prop}$ ordered pointwise (with $\emptyset$ everywhere false and $W$ everywhere
true),

$$[\![\mu\varphi]\!]_\rho = \bigcup_{k=0}^{n} F^{k}(\emptyset), \qquad
[\![\nu\varphi]\!]_\rho = \bigcap_{k=0}^{n} F^{k}(W).$$

This states the result for Kripke models (with a single accessibility relation and nonempty world
type) and de Bruijn $\mu$-calculus formulas, whereas Bradfield and Stirling work with labelled
transition systems and named variables (§§3.3–3.4, pp. 7–8).

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors' preprint of 15 November 2005,
§3.2, pp. 6–7, finite-state iteration bound; §§3.3–3.4, pp. 7–8, labelled transition systems and
named variables)][bradfield2005modalmucalculi]; published in *Handbook of Modal Logic*, Studies in
Logic and Practical Reasoning 3, Elsevier, 2007, Chapter 12, pp. 721–756,
doi:10.1016/S1570-2464(07)80015-2 (not read; unverified). -/
theorem sat_mu_and_nu_eq_iterate {World Atom : Type*} [Finite World]
    (M : KripkeModel World Atom) (env : ℕ → World → Prop) (φ : MuFormula Atom) :
    sat M env (.mu φ) = (⨆ k ≤ Nat.card World, (muOp M env φ)^[k] ⊥) ∧
      sat M env (.nu φ) = (⨅ k ≤ Nat.card World, (muOp M env φ)^[k] ⊤) := by
  classical
  let : Fintype World := Fintype.ofFinite World
  let F : (World → Prop) →o (World → Prop) := muOp M env φ
  let f : Finset World → Finset World := fun Z => Finset.univ.filter fun w => F (fun t => t ∈ Z) w
  have hbridge : ∀ Z w, w ∈ f Z ↔ F (fun t => t ∈ Z) w := fun Z w => by simp [f]
  have hfm : Monotone f := fun Z₁ Z₂ hZ w hw => by
    rw [hbridge] at hw ⊢
    exact F.monotone (fun t ht => hZ ht) w hw
  constructor
  · have hlfp_eq : F.lfp = F^[Nat.card World] ⊥ := by
      funext w
      apply propext
      rw [Nat.card_eq_fintype_card]
      exact (Finset.mem_lfpFin_iff_lfp hfm F.monotone hbridge w).symm.trans
        (Finset.mem_finset_iterate_iff hbridge (Fintype.card World) w)
    have hiSup_eq : (⨆ k ≤ Nat.card World, F^[k] (⊥ : World → Prop)) = F^[Nat.card World] ⊥ :=
      le_antisymm
        (iSup₂_le fun _ hk => F.monotone.monotone_iterate_of_le_map bot_le hk)
        (le_iSup₂ (f := fun k _ => F^[k] (⊥ : World → Prop)) (Nat.card World) le_rfl)
    rw [sat_mu_eq_lfp, hlfp_eq, hiSup_eq]
  · have hgfp_eq : F.gfp = F^[Nat.card World] ⊤ := by
      funext w
      apply propext
      rw [Nat.card_eq_fintype_card]
      exact (Finset.mem_gfpFin_iff_gfp hfm F.monotone hbridge w).symm.trans
        (Finset.mem_finset_iterate_univ_iff hbridge (Fintype.card World) w)
    have hiInf_eq : (⨅ k ≤ Nat.card World, F^[k] (⊤ : World → Prop)) = F^[Nat.card World] ⊤ :=
      le_antisymm
        (iInf₂_le (f := fun k _ => F^[k] (⊤ : World → Prop)) (Nat.card World) le_rfl)
        (le_iInf₂ fun _ hk => F.monotone.antitone_iterate_of_map_le le_top hk)
    rw [sat_nu_eq_gfp, hgfp_eq, hiInf_eq]

end Cslib.Modal.MuCalculus
