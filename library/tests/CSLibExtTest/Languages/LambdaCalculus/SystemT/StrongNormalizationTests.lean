/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.SystemT.TotalFunctions

/-!
# Tests for strong normalization and total functions of System T

* T1: the Ackermann term `ackT` is strongly normalizing, the function it defines at `m` is
  Mathlib's `ack m`, and it denotes `ack`.
* T2: closedness is needed for canonical forms: a variable of type `nat` is normal and is no
  numeral, so the statement fails for open terms.
* T3: closedness is needed for total functions: the open term `λx. y` of type `nat ⇒ nat`, with
  `y` free, defines no function.
* T4: a closed normal term of type `nat` other than `zero` is the numeral of a successor.
* T5: a recursor term at the arrow type `nat ⇒ nat` reduces to a normal abstraction.
* T6: `ackT` is reducible.
* T7: the function that `defines_total_function` gives for the successor abstraction is
  `n ↦ n + 1`.
* T8: a recursor on the numeral `2` with base `zero` and step `λx. λy. x` reduces to the numeral
  `0`, which pins the argument order of the recursor step.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.SystemT.StrongNormalizationTests

open scoped CslibStlc
open Tm

/-- **T1: strong normalization of the Ackermann term.** -/
example : Relation.SN Step (ackT : Tm [] (Ty.nat ⇒ Ty.nat ⇒ Ty.nat)) := Tm.sn _

/-- **T1: the function defined by the Ackermann term.** For every natural number $m$, the only
function that the closed term $\mathsf{ackT}\,\underline{m}$ computes on numerals is Mathlib's
$\mathrm{ack}\,m$. -/
example (m : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, Steps (.app (.app (ackT : Tm [] _) (numeral m)) (numeral n)) (numeral (f n))) :
    f = ack m := funext fun n => numeral_unique (hf n) (ackT_steps m n)

/-- **T1: the denotation of the Ackermann term.** The term $\mathsf{ackT}$ denotes Mathlib's
Ackermann function. -/
example : ((ackT : Tm [] (Ty.nat ⇒ Ty.nat ⇒ Ty.nat)).denote Env.empty : ℕ → ℕ → ℕ) = ack :=
  by
    funext m n
    have e := Steps.denote_eq (ackT_steps m n) Env.empty
    rw [denote_numeral] at e
    have hm := denote_numeral (Γ := []) Env.empty m
    have hn := denote_numeral (Γ := []) Env.empty n
    change Tm.denote ackT Env.empty ((numeral m : Tm [] .nat).denote Env.empty)
      ((numeral n : Tm [] .nat).denote Env.empty) = _ at e
    rw [hm, hn] at e
    exact e

/-- **T2: an open normal term of type nat that is no numeral.** In the context with one variable
of type $\mathsf{nat}$, that variable is normal and is not a numeral. -/
example : Relation.Normal Step (.var .zero : Tm [Ty.nat] .nat) ∧
    ∀ n, (.var .zero : Tm [Ty.nat] .nat) ≠ numeral n := by
  refine ⟨fun ⟨_, h⟩ => (by cases h), fun n h => ?_⟩
  cases n <;> cases h

/-- **T2: canonical forms fail for open terms.** -/
example : ¬ ∀ t : Tm [Ty.nat] .nat, Relation.Normal Step t → ∃ n, t = numeral n := by
  intro h
  obtain ⟨n, hn⟩ := h (.var .zero) fun ⟨_, h⟩ => (by cases h)
  cases n <;> cases hn

/-- **T3: total functions fail for open terms.** In the context with one variable $y$ of type
$\mathsf{nat}$, the term $\lambda x.\,y$ applied to a numeral reduces only to itself and to $y$,
so no function is computed by it on numerals. -/
example : ¬ ∃ f : ℕ → ℕ, ∀ n,
    Steps (.app (.lam (.var (.succ .zero)) : Tm [Ty.nat] (Ty.nat ⇒ Ty.nat)) (numeral n))
      (numeral (f n)) := by
  rintro ⟨f, hf⟩
  have key : ∀ n (w : Tm [Ty.nat] .nat),
      Steps (.app (.lam (.var (.succ .zero)) : Tm [Ty.nat] (Ty.nat ⇒ Ty.nat)) (numeral n)) w →
      w = .app (.lam (.var (.succ .zero))) (numeral n) ∨ w = .var .zero := by
    intro n w h
    induction h with
    | refl => exact .inl rfl
    | tail _ hs ih =>
      rcases ih with rfl | rfl
      · cases hs with
        | beta => exact .inr rfl
        | appFun hf => cases hf with | lam hb => cases hb
        | appArg ha => exact absurd ha (numeral_normal n)
      · cases hs
  rcases key 0 _ (hf 0) with h | h <;>
    (cases h' : f 0 <;> rw [h'] at h <;> cases h)

/-- **T4: closed normal terms other than zero.** A closed normal term of type $\mathsf{nat}$
other than $\mathsf{zero}$ is the numeral of a successor. -/
example (t : Tm [] .nat) (h : Relation.Normal Step t) (h0 : t ≠ .zero) :
    ∃ n, t = numeral (n + 1) := by
  obtain ⟨n, rfl⟩ := Tm.eq_numeral_of_normal t h
  cases n with
  | zero => exact absurd rfl h0
  | succ n => exact ⟨n, rfl⟩

/-- **T5: a recursor term at an arrow type.** The closed term
$\mathsf{R}\,(\lambda x.\,\mathsf{succ}\,x)\,(\lambda r.\,\lambda p.\,r)\,\underline{2}$ of type
$\mathsf{nat} \Rightarrow \mathsf{nat}$ reduces to a normal abstraction. -/
example : ∃ w, Steps (.natRec (.lam (.succ (.var .zero))) (.lam (.lam (.var (.succ .zero))))
      (numeral 2) : Tm [] (Ty.nat ⇒ Ty.nat)) w ∧ Relation.Normal Step w ∧ ∃ b, w = .lam b :=
  by
    obtain ⟨w, hw, hnf⟩ := (Tm.sn (.natRec (.lam (.succ (.var .zero)))
      (.lam (.lam (.var (.succ .zero)))) (numeral 2) : Tm [] (Ty.nat ⇒ Ty.nat))).normalizable
    exact ⟨w, hw, hnf, Tm.eq_lam_of_normal w hnf⟩

/-- **T6: the Ackermann term is reducible.** -/
example : Reducible (Ty.nat ⇒ Ty.nat ⇒ Ty.nat) (ackT : Tm [] _) := by
  have h := reducible_subst (ackT : Tm [] (Ty.nat ⇒ Ty.nat ⇒ Ty.nat)) Sub.id
    fun x => reducible_var x
  rwa [Tm.subst_id] at h

/-- The successor abstraction $\lambda x.\,\mathsf{succ}\,x$. -/
abbrev succAbs : Tm [] (Ty.nat ⇒ Ty.nat) := .lam (.succ (.var .zero))

/-- **T7: the function defined by the successor abstraction.** The function that
`defines_total_function` gives for $\lambda x.\,\mathsf{succ}\,x$ sends $n$ to $n + 1$: one
beta step takes the application to the numeral of $n + 1$, and a closed term reduces to at most
one numeral. -/
example : ∃ f : ℕ → ℕ, (∀ n, Steps (.app succAbs (numeral n)) (numeral (f n))) ∧
    ∀ n, f n = n + 1 := by
  obtain ⟨f, hf, -⟩ := defines_total_function succAbs
  exact ⟨f, hf, fun n => numeral_unique (hf n) (.single .beta)⟩

/-- The recursor $\mathsf{R}\,\mathsf{zero}\,(\lambda x.\,\lambda y.\,x)\,\underline{2}$. -/
abbrev recTwo : Tm [] .nat := .natRec .zero (.lam (.lam (.var (.succ .zero)))) (numeral 2)

/-- **T8: the recursor step takes the recursive result first.** With the step
$\mathsf{R}\,u\,v\,(\mathsf{succ}\,k) \to v\,(\mathsf{R}\,u\,v\,k)\,k$ and
$v = \lambda x.\,\lambda y.\,x$, the recursor on $\underline{2}$ with base $\mathsf{zero}$
reduces to $\underline{0}$ in seven steps. -/
theorem recTwo_steps : Steps recTwo (numeral 0) :=
  .head .natRecSucc (.head (.appFun .beta) (.head .beta (.head .natRecSucc
    (.head (.appFun .beta) (.head .beta (.single .natRecZero))))))

/-- **T8: the recursor on two does not reduce to one.** With the other argument order,
$v\,k\,(\mathsf{R}\,u\,v\,k)$, the same term would compute $\underline{1}$. -/
example : ¬ Steps recTwo (numeral 1) := fun h => absurd (numeral_unique h recTwo_steps) (by decide)

/-- **T8: the denotation agrees.** The recursor on two denotes $0$. -/
example : (show ℕ from recTwo.denote Env.empty) = 0 := rfl

end Cslib.Languages.LambdaCalculus.SystemT.StrongNormalizationTests
