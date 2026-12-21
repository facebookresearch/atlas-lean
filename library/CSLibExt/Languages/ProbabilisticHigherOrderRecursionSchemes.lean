/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Syntax
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Rat.BigOperators

/-!
# Probabilistic higher-order recursion schemes

A rule binds one parameter per arrow on the right spine of its non-terminal's type.
A head step collects the actual arguments without evaluating them. Even when both
branches produce the same term, their labels give distinct words in the termination sum.

## References

* [N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for Probabilistic
  Higher-Order Recursive Programs* (§2, Definitions 2.1–2.2 and Remark 2.2)][kobayashi2020phors].
-/

@[expose] public section

namespace Cslib.Languages.PHORS

open LambdaCalculus.Stlc
open scoped CslibStlc

/-- The unique ground type of a recursion scheme. -/
abbrev ground : Ty Unit := .base ()

/-- Type order is zero at ground type. An arrow takes the maximum of the order of its
codomain and one more than the order of its domain.

Source: [N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for
Probabilistic Higher-Order Recursive Programs* (§2, before Definition 2.1)][kobayashi2020phors]. -/
def typeOrder : Ty Unit → ℕ
  | .base _ => 0
  | .arr A B => max (typeOrder A + 1) (typeOrder B)

/-- The argument types of a curried non-terminal, in application order. -/
def parameters : Ty Unit → List (Ty Unit)
  | .base _ => []
  | .arr A B => A :: parameters B

variable {ι : Type*} {N : ι → Ty Unit} {Γ Δ : List (Ty Unit)} {A : Ty Unit}

/-- Simply typed applicative terms under non-terminal declarations `N` and parameter
context `Γ`. Variables are split into non-terminals and local de Bruijn indices. There is
no abstraction constructor; `e` and `omega` denote termination and divergence.

Source: [N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for
Probabilistic Higher-Order Recursive Programs* (§2, before Definition 2.1)][kobayashi2020phors]. -/
inductive Term (N : ι → Ty Unit) (Γ : List (Ty Unit)) : Ty Unit → Type _ where
  | e : Term N Γ ground
  | omega : Term N Γ ground
  | nt (F : ι) : Term N Γ (N F)
  | var {A : Ty Unit} : Var Γ A → Term N Γ A
  | app {A B : Ty Unit} : Term N Γ (A ⇒ B) → Term N Γ A → Term N Γ B

/-- An actual argument of the correct type for every formal parameter in `Γ`. -/
abbrev Args (N : ι → Ty Unit) (Δ Γ : List (Ty Unit)) := ∀ {A}, Var Γ A → Term N Δ A

/-- Extend the argument list on the left, so variable zero refers to the new argument. -/
def Args.cons (t : Term N Δ A) (σ : Args N Δ Γ) : Args N Δ (A :: Γ)
  | _, .zero => t
  | _, .succ x => σ x

/-- Simultaneously replace the parameters by their arguments, leaving non-terminals intact. -/
def Term.subst (σ : Args N Δ Γ) : {A : Ty Unit} → Term N Γ A → Term N Δ A
  | _, .e => .e
  | _, .omega => .omega
  | _, .nt F => .nt F
  | _, .var x => σ x
  | _, .app f t => .app (f.subst σ) (t.subst σ)

/-- A rule at type `A` binds exactly `parameters A`. Both alternatives have ground type;
the left one has rational probability `p` and the right one has probability `1 - p`.

Source: [N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for
Probabilistic Higher-Order Recursive Programs* (§2, Definition 2.1)][kobayashi2020phors]. -/
structure Rule (N : ι → Ty Unit) (A : Ty Unit) where
  p : Set.Icc (0 : ℚ) 1
  left : Term N (parameters A) ground
  right : Term N (parameters A) ground

/-- A probabilistic higher-order recursion scheme assigns a simple type and one binary
rule of that type to each member of a finite non-terminal alphabet `ι`. Its designated
start symbol must have ground type.

Source: [N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for
Probabilistic Higher-Order Recursive Programs* (§2, Definition 2.1)][kobayashi2020phors]. -/
structure Scheme (ι : Type*) [Fintype ι] where
  ty : ι → Ty Unit
  rule (F : ι) : Rule ty (ty F)
  start : ι
  start_ty : ty start = ground

/-- A label on a rule expansion, even when the selected branch has probability zero. -/
inductive Direction where
  | left
  | right
  deriving DecidableEq

/-- A head inspection distinguishes successful termination (`e`), a blocked term (`omega`
or a variable at the head), and a probabilistic fork into two successor terms. -/
inductive Head (α : Type*) where
  | halt
  | stuck
  | fork (p : Set.Icc (0 : ℚ) 1) (left right : α)

namespace Scheme

variable [Fintype ι] (G : Scheme ι)

/-- The maximum type order among all non-terminals, including unreachable ones.

Source: [N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for
Probabilistic Higher-Order Recursive Programs* (§2, Definition 2.1)][kobayashi2020phors]. -/
def order : ℕ := Finset.univ.sup fun F => typeOrder (G.ty F)

/-- The closed ground term consisting of the start symbol alone. -/
def initial : Term G.ty [] ground := G.start_ty ▸ Term.nt G.start

/-- Follow the function spine and prepend each unevaluated argument to the substitution.
Only a non-terminal at the head can trigger a rule. -/
def inspect : {A : Ty Unit} → Term G.ty Γ A → Args G.ty Γ (parameters A) →
    Head (Term G.ty Γ ground)
  | _, .e, _ => .halt
  | _, .omega, _ => .stuck
  | _, .var _, _ => .stuck
  | _, .app f t, σ => inspect f (Args.cons t σ)
  | _, .nt F, σ =>
    let r := G.rule F
    .fork r.p (r.left.subst σ) (r.right.subst σ)

/-- Head rewriting at ground type. A fork `(p, l, r)` gives precisely the two rewrites:
left with probability `p` to `l`, right with probability `1 - p` to `r`. Each target is
the corresponding rule body with all actual arguments substituted simultaneously.

Source: [N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for
Probabilistic Higher-Order Recursive Programs* (§2, Definition 2.2)][kobayashi2020phors]. -/
def headStep (t : Term G.ty Γ ground) : Head (Term G.ty Γ ground) :=
  G.inspect t (fun x => nomatch x)

/-- Product of the branch probabilities along a word from `t` if the word ends exactly
at `e`, and zero otherwise. In particular, extra choices after termination contribute zero.

Source: [N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for
Probabilistic Higher-Order Recursive Programs* (§2, Definition 2.2)][kobayashi2020phors]. -/
def wordWeight (t : Term G.ty Γ ground) : List Direction → ℚ
  | [] => match G.headStep t with
    | .halt => 1
    | _ => 0
  | d :: w => match G.headStep t with
    | .fork p l r => match d with
      | .left => p.val * wordWeight l w
      | .right => (1 - p.val) * wordWeight r w
    | _ => 0

theorem wordWeight_nonneg (t : Term G.ty Γ ground) (w : List Direction) :
    0 ≤ G.wordWeight t w := by
  induction w generalizing t with
  | nil => cases h : G.headStep t <;> simp [wordWeight, h]
  | cons d w ih =>
    cases h : G.headStep t with
    | fork p l r =>
      cases d <;> simp only [wordWeight, h]
      · exact mul_nonneg p.property.1 (ih l)
      · exact mul_nonneg (sub_nonneg.mpr p.property.2) (ih r)
    | _ => simp [wordWeight, h]

open Finset Direction

-- Enlarge a finite set of words to the empty word and both extensions of every tail.
private theorem sum_le_split (s : Finset (List Direction)) (f : List Direction → ℚ)
    (hf : 0 ≤ f) : ∑ w ∈ s, f w ≤ f [] +
      ((∑ w ∈ s.image List.tail, f (left :: w)) + ∑ w ∈ s.image List.tail, f (right :: w)) := by
  let u := s.image List.tail
  have h : s ⊆ insert [] (u.image (List.cons left) ∪ u.image (List.cons right)) := by
    intro w hw
    have ht : w.tail ∈ u := mem_image_of_mem _ hw
    cases w with
    | nil => exact mem_insert_self ..
    | cons d w => cases d <;> simp_all
  refine (sum_le_sum_of_subset_of_nonneg h (fun w _ _ => hf w)).trans ?_
  have hd : Disjoint (u.image (List.cons left)) (u.image (List.cons right)) := by
    simp [disjoint_left]
  rw [sum_insert (by simp), sum_union hd, sum_image List.cons_injective.injOn,
    sum_image List.cons_injective.injOn]

private theorem sum_le_one (n : ℕ) (t : Term G.ty Γ ground) (s : Finset (List Direction))
    (hs : ∀ w ∈ s, w.length ≤ n) : ∑ w ∈ s, G.wordWeight t w ≤ 1 := by
  induction n generalizing t s with
  | zero =>
    have h : s ⊆ {[]} := fun w hw => by simpa using hs w hw
    refine (sum_le_sum_of_subset_of_nonneg h (fun w _ _ => G.wordWeight_nonneg t w)).trans ?_
    cases he : G.headStep t <;> simp [wordWeight, he]
  | succ n ih =>
    have ht : ∀ w ∈ s.image List.tail, w.length ≤ n := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      rw [List.length_tail]
      exact Nat.sub_le_iff_le_add.mpr (hs v hv)
    refine (sum_le_split s _ (G.wordWeight_nonneg t)).trans ?_
    cases he : G.headStep t with
    | fork p l r =>
      simp only [wordWeight, he, zero_add, ← mul_sum]
      simpa using add_le_add (mul_le_mul_of_nonneg_left (ih l _ ht) p.property.1)
        (mul_le_mul_of_nonneg_left (ih r _ ht) (sub_nonneg.mpr p.property.2))
    | _ => simp [wordWeight, he]

private theorem sum_cast_le_one (t : Term G.ty Γ ground) (s : Finset (List Direction)) :
    ∑ w ∈ s, (G.wordWeight t w : ℝ) ≤ 1 := by
  exact_mod_cast G.sum_le_one (s.sup List.length) t s (fun _ hw => le_sup hw)

/-- The real series of successful word weights from any ground term converges.
Derived here by bounding finite subsums by induction on word length. -/
theorem summable_wordWeight (t : Term G.ty Γ ground) :
    Summable fun w => (G.wordWeight t w : ℝ) :=
  summable_of_sum_le (fun w => Rat.cast_nonneg.mpr (G.wordWeight_nonneg t w))
    (G.sum_cast_le_one t)

/-- Sum over all finite left/right words of the weight of terminating exactly on that
word, starting at the distinguished non-terminal.

Source: [N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for
Probabilistic Higher-Order Recursive Programs* (§2, Definition 2.2)][kobayashi2020phors]. -/
noncomputable def terminationProbability : ℝ := ∑' w, (G.wordWeight G.initial w : ℝ)

/-- The termination probability lies in the closed unit interval. Derived here from the
finite subsum bound and nonnegativity. -/
theorem terminationProbability_mem_Icc : G.terminationProbability ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg (fun w => ?_), (G.summable_wordWeight G.initial).tsum_le_of_sum_le
    (G.sum_cast_le_one G.initial)⟩
  exact_mod_cast G.wordWeight_nonneg G.initial w

/-- Almost-sure termination means that the termination probability equals one.

Source: [N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for
Probabilistic Higher-Order Recursive Programs* (§2, Remark 2.2)][kobayashi2020phors]. -/
def AlmostSurelyTerminates : Prop := G.terminationProbability = 1

end Scheme

end Cslib.Languages.PHORS
