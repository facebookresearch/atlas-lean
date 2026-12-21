/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.SystemT.StrongNormalization
public import CSLibExt.Languages.LambdaCalculus.SystemT.Denotation

/-!
# Total functions defined by System T terms

A closed normal term of type `nat` is a numeral, and a closed normal term of an arrow type is an
abstraction. Both statements need closedness: a variable of type `nat` is normal. With strong
normalization, every closed term of type `nat` reduces to a numeral, and since reduction
preserves denotations it reduces to exactly one numeral, the numeral of its denotation. Hence
every closed term `t` of type `nat ⇒ nat` defines a total function `f` on the natural numbers,
computed by normalization: `t` applied to the numeral of `n` reduces to the numeral of `f n`,
and `f` is the only function with this property.

Uniqueness here concerns numeral results only. It comes from the denotation, not from the
uniqueness of normal forms in general, which is not stated.

## Main statements

* `Tm.eq_numeral_of_normal`, `Tm.eq_lam_of_normal`: closed normal forms.
* `numeral_unique`: a closed term reduces to at most one numeral.
* `Tm.steps_numeral_denote`: a closed term of type `nat` reduces to the numeral of its
  denotation.
* `defines_total_function`: a closed term of type `nat ⇒ nat` defines a total function.

## References

* J.-Y. Girard, Y. Lafont, P. Taylor, *Proofs and Types*, Cambridge University Press, 1989,
  §7.4.1 (canonical forms) and §7.4.2 (representable functions).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.SystemT

open scoped CslibStlc
open Tm

/-- A closed normal term is not neutral: its head would be a variable (there are none), or an
application or recursor whose function or argument is, by induction, an abstraction, `zero` or
a successor, so that the term would contain a redex. -/
private theorem not_neutral_of_closed_normal {Γ : List Ty} {A : Ty} (t : Tm Γ A) (hΓ : Γ = [])
    (h : Relation.Normal Step t) : ¬ t.Neutral := by
  induction t with
  | var x => subst hΓ; cases x
  | lam _ _ => exact id
  | app f a ihf _ =>
    intro _
    have hf : ¬ f.Neutral := ihf hΓ fun ⟨f', hs⟩ => h ⟨_, .appFun hs⟩
    cases f with
    | lam b => exact h ⟨_, .beta⟩
    | var _ => exact hf trivial
    | app _ _ => exact hf trivial
    | natRec _ _ _ => exact hf trivial
  | zero => exact id
  | succ _ _ => exact id
  | natRec u v s _ _ ihs =>
    intro _
    have hs : ¬ s.Neutral := ihs hΓ fun ⟨s', hs⟩ => h ⟨_, .natRecArg hs⟩
    cases s with
    | zero => exact h ⟨_, .natRecZero⟩
    | succ _ => exact h ⟨_, .natRecSucc⟩
    | var _ => exact hs trivial
    | app _ _ => exact hs trivial
    | natRec _ _ _ => exact hs trivial

/-- **Closed normal terms of type nat are numerals.** Every closed term of type $\mathsf{nat}$
that is normal for full reduction is the numeral $\mathsf{succ}^n(\mathsf{zero})$ of some natural
number $n$ (Girard-Lafont-Taylor §7.4.1). -/
theorem Tm.eq_numeral_of_normal (t : Tm [] .nat) (h : Relation.Normal Step t) :
    ∃ n, t = numeral n := by
  match t, h with
  | .zero, _ => exact ⟨0, rfl⟩
  | .succ s, h =>
    obtain ⟨n, rfl⟩ := Tm.eq_numeral_of_normal s fun ⟨s', hs⟩ => h ⟨_, .succ hs⟩
    exact ⟨n + 1, rfl⟩
  | .var x, _ => exact nomatch x
  | .app f a, h => exact (not_neutral_of_closed_normal (.app f a) rfl h trivial).elim
  | .natRec u v s, h => exact (not_neutral_of_closed_normal (.natRec u v s) rfl h trivial).elim

/-- **Closed normal terms of arrow type are abstractions.** Every closed term of a type
$A \Rightarrow B$ that is normal for full reduction is an abstraction $\lambda b$
(Girard-Lafont-Taylor §7.4.1). -/
theorem Tm.eq_lam_of_normal {A B : Ty} (t : Tm [] (A ⇒ B)) (h : Relation.Normal Step t) :
    ∃ b, t = .lam b := by
  have hn := not_neutral_of_closed_normal t rfl h
  cases t with
  | lam b => exact ⟨b, rfl⟩
  | var _ => exact (hn trivial).elim
  | app _ _ => exact (hn trivial).elim
  | natRec _ _ _ => exact (hn trivial).elim

/-- **A closed term reduces to at most one numeral.** If a closed term $s$ of type $\mathsf{nat}$
reduces to the numeral of $m$ and to the numeral of $m'$, then $m = m'$. -/
theorem numeral_unique {s : Tm [] .nat} {m m' : ℕ} (h : Steps s (numeral m))
    (h' : Steps s (numeral m')) : m = m' := by
  have e := (Steps.denote_eq h Env.empty).symm.trans (Steps.denote_eq h' Env.empty)
  rwa [denote_numeral, denote_numeral] at e

/-- **Closed terms of type nat compute their denotation.** Every closed term $t$ of type
$\mathsf{nat}$ reduces to the numeral of its denotation in the empty environment. -/
theorem Tm.steps_numeral_denote (t : Tm [] .nat) : Steps t (numeral (t.denote Env.empty)) :=
  (Tm.sn t).normalizable.elim fun w ⟨hw, hnf⟩ => by
    obtain ⟨m, rfl⟩ := Tm.eq_numeral_of_normal w hnf
    have e := Steps.denote_eq hw Env.empty
    rw [denote_numeral] at e
    rw [e]
    exact hw

/-- **Closed terms of type nat ⇒ nat define total functions.** For every closed term $t$ of type
$\mathsf{nat} \Rightarrow \mathsf{nat}$ there is exactly one function $f : \mathbb{N} \to
\mathbb{N}$ such that, for every natural number $n$, the application of $t$ to the numeral of $n$
reduces to the numeral of $f(n)$ (Girard-Lafont-Taylor §7.4.2). -/
theorem defines_total_function (t : Tm [] (Ty.nat ⇒ Ty.nat)) :
    ∃! f : ℕ → ℕ, ∀ n, Steps (.app t (numeral n)) (numeral (f n)) := by
  refine ⟨fun n => (Tm.app t (numeral n)).denote Env.empty, fun _ => Tm.steps_numeral_denote _,
    fun _ hg => funext fun n => numeral_unique (hg n) (Tm.steps_numeral_denote _)⟩

end Cslib.Languages.LambdaCalculus.SystemT
