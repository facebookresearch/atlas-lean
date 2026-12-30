/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.TuringMachine.ReversibleTuringMachineGroup
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Card

/-!
# Factorization of classical moving-head machines

The inverse image of a prescribed output tape can be built by restoring just the scanned
cell. Two different displacements leading to the same state would therefore allow two
heads to arrive at the origin with exactly the same output tape.

## References

* [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
  generators, and computability* (§4.2, Proposition 4.4)][barbieri2025reversibleturing].
-/

namespace Cslib.ReversibleTuringMachine

variable {σ Q : Type*}

/-- **One step of a classical machine.** At head position $i$, look up the scanned symbol and
state in the table. An entry $(b,r,d)$ writes $b$ at $i$, enters state $r$, and places the
head at $i+d$, with $d\in\{-1,0,1\}$; every other cell keeps its symbol.

Source: [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
generators, and computability* (§4.2)][barbieri2025reversibleturing]. -/
@[expose] public def classicalStep (f : σ × Q → σ × Q × Set.Icc (-1 : ℤ) 1)
    (c : Configuration σ Q ℤ) : Configuration σ Q ℤ :=
  let out := f (c.tape c.head, c.state)
  ⟨Function.update c.tape c.head out.1, out.2.1, c.head + out.2.2⟩

attribute [inherit_doc classicalStep] classicalStep.eq_1

private abbrev Table (σ Q : Type*) := σ × Q → σ × Q × Set.Icc (-1 : ℤ) 1

private abbrev origin : ({0} : Finset ℤ) := ⟨0, Finset.mem_singleton_self 0⟩

private theorem step_eq_singleton (f : Table σ Q) (g : LocalRule σ Q ({0} : Finset ℤ) {0})
    (h : ∀ x : σ × Q, g (fun _ ↦ x.1, x.2) =
      (fun _ ↦ (f x).1, (f x).2.1, ((f x).2.2 : ℤ))) : classicalStep f = g.step := by
  funext c
  have hr : c.read {0} = fun _ ↦ c.tape c.head := by
    funext i
    simp [Configuration.read, Finset.mem_singleton.mp i.property]
  have hout := h (c.tape c.head, c.state)
  apply Configuration.ext
  · funext i
    by_cases hi : i = c.head <;>
      simp [classicalStep, LocalRule.step, hr, hout, hi, sub_eq_zero, Function.update]
  · simp [classicalStep, LocalRule.step, hr, hout]
  · simp [classicalStep, LocalRule.step, hr, hout]

private theorem classicalStep_local (f : Table σ Q) : IsLocal (classicalStep f) := by
  let g : LocalRule σ Q ({0} : Finset ℤ) {0} := fun x ↦
    let out := f (x.1 origin, x.2)
    (fun _ ↦ out.1, out.2.1, out.2.2)
  exact ⟨_, _, g, step_eq_singleton f g fun _ ↦ rfl⟩

private theorem table_of_classical {T : Configuration σ Q ℤ → Configuration σ Q ℤ}
    (hc : IsClassical T) : ∃ f : Table σ Q, T = classicalStep f := by
  obtain ⟨g, rfl, hb⟩ := hc
  let f : Table σ Q := fun x ↦
    let input := (fun _ ↦ x.1, x.2)
    let out := g input
    (out.1 origin, out.2.1, ⟨out.2.2, hb input⟩)
  refine ⟨f, (step_eq_singleton f g ?_).symm⟩
  intro x
  refine Prod.ext ?_ rfl
  funext i
  exact congrArg (g (fun _ ↦ x.1, x.2)).1 (Subsingleton.elim i origin)

-- Restore the input symbol on a proposed output tape at the unique possible old head.
private def prior (f : Table σ Q) (x : σ × Q) (t : ℤ → σ) : Configuration σ Q ℤ :=
  let i := -((f x).2.2 : ℤ)
  ⟨Function.update t i x.1, x.2, i⟩

private theorem step_prior (f : Table σ Q) (x : σ × Q) (t : ℤ → σ)
    (ht : t (-((f x).2.2 : ℤ)) = (f x).1) :
    classicalStep f (prior f x t) = ⟨t, (f x).2.1, 0⟩ := by
  simp [prior, classicalStep, ← ht]

private theorem move_eq (f : Table σ Q) (hinj : Function.Injective (classicalStep f))
    {x y : σ × Q} (hr : (f x).2.1 = (f y).2.1) : (f x).2.2 = (f y).2.2 := by
  by_contra h
  have hpos : -((f x).2.2 : ℤ) ≠ -((f y).2.2 : ℤ) := fun he ↦ h (Subtype.ext (neg_inj.mp he))
  let t := Function.update (fun _ : ℤ ↦ (f x).1) (-((f y).2.2 : ℤ)) (f y).1
  have hx := step_prior f x t (Function.update_of_ne hpos ..)
  have hy := step_prior f y t (Function.update_self ..)
  rw [hr] at hx
  exact hpos (congrArg Configuration.head (hinj (hx.trans hy.symm)))

private theorem factor_of_injective [Finite σ] [Finite Q] [Nonempty σ] (f : Table σ Q)
    (hinj : Function.Injective (classicalStep f)) :
    ∃ (π : Equiv.Perm (σ × Q)) (v : Q → Set.Icc (-1 : ℤ) 1),
      ∀ x, f x = ((π x).1, (π x).2, v (π x).2) := by
  let p (x : σ × Q) := ((f x).1, (f x).2.1)
  have hp : Function.Injective p := by
    intro x y he
    let t := fun _ : ℤ ↦ (f x).1
    have hx := step_prior f x t rfl
    have hsymbol := congrArg (Prod.fst : σ × Q → σ) he
    have hy := step_prior f y t hsymbol
    rw [show (f x).2.1 = (f y).2.1 from congrArg Prod.snd he] at hx
    have heq := hinj (hx.trans hy.symm)
    simpa [prior] using congrArg (fun c ↦ (c.tape c.head, c.state)) heq
  let π := Equiv.ofBijective p hp.bijective_of_finite
  let pick (r : Q) := π.symm (Classical.arbitrary σ, r)
  refine ⟨π, fun r ↦ (f (pick r)).2.2, fun x ↦ Prod.ext rfl (Prod.ext rfl ?_)⟩
  apply move_eq f hinj
  exact (congrArg Prod.snd (π.apply_symm_apply (Classical.arbitrary σ, (π x).2))).symm

private def writePair (π : Equiv.Perm (σ × Q)) (c : Configuration σ Q ℤ) :
    Configuration σ Q ℤ :=
  let pair := π (c.tape c.head, c.state)
  ⟨Function.update c.tape c.head pair.1, pair.2, c.head⟩

private theorem writePair_inverse (π : Equiv.Perm (σ × Q)) (c : Configuration σ Q ℤ) :
    writePair π.symm (writePair π c) = c := by simp [writePair]

private theorem writePair_local (π : Equiv.Perm (σ × Q)) : IsLocal (writePair π) := by
  let f : Table σ Q := fun x ↦ ((π x).1, (π x).2, ⟨0, by decide⟩)
  have he : writePair π = classicalStep f := by
    funext c
    simp [writePair, classicalStep, f]
  exact he ▸ classicalStep_local f

private def shift (v : Q → ℤ) (c : Configuration σ Q ℤ) : Configuration σ Q ℤ :=
  { c with head := c.head + v c.state }

private theorem shift_local (v : Q → ℤ) : IsLocal (shift (σ := σ) v) := by
  refine ⟨∅, ∅, fun x ↦ (fun i ↦ False.elim (Finset.notMem_empty _ i.2), x.2, v x.2), ?_⟩
  funext c
  apply Configuration.ext <;> simp [shift, LocalRule.step]

variable [Finite σ] [Finite Q]

private def permMachine (π : Equiv.Perm (σ × Q)) : reversibleMachines (σ := σ) (Q := Q) (Γ := ℤ) :=
  ⟨⟨writePair π, writePair π.symm, writePair_inverse π, writePair_inverse π.symm⟩,
    writePair_local π, writePair_local π.symm⟩

private def shiftMachine (v : Q → ℤ) : reversibleMachines (σ := σ) (Q := Q) (Γ := ℤ) :=
  ⟨⟨shift v, shift (-v), fun c ↦ by simp [shift, add_assoc],
    fun c ↦ by simp [shift, add_assoc]⟩, shift_local v, shift_local (-v)⟩

private theorem realize (f : Table σ Q) (π : Equiv.Perm (σ × Q)) (v : Q → Set.Icc (-1 : ℤ) 1)
    (hf : ∀ x, f x = ((π x).1, (π x).2, v (π x).2)) :
    ∃ e ∈ elementaryMachines (σ := σ) (Q := Q) (Γ := ℤ), ⇑e.val = classicalStep f := by
  let P := permMachine π
  let S := shiftMachine (σ := σ) fun r ↦ (v r : ℤ)
  have hP : P ∈ localPermutations := fun _ ↦ rfl
  have hS : S ∈ finiteStateMachines := fun _ ↦ rfl
  refine ⟨S * P, Subgroup.mul_mem _ ((le_sup_right : finiteStateMachines ≤ elementaryMachines) hS)
    ((le_sup_left : localPermutations ≤ elementaryMachines) hP), ?_⟩
  funext c
  change shift (fun r ↦ (v r : ℤ)) (writePair π c) = classicalStep f c
  simp only [classicalStep, hf, writePair, shift]

/-- **Factorization of reversible classical Turing machines.** For finite nonempty symbol and
state sets $\Sigma,Q$, the action of a classical table $f$ is a reversible moving-head machine
if and only if there are a permutation $\pi$ of $\Sigma\times Q$ and a displacement
$v:Q\to\{-1,0,1\}$ such that, whenever $\pi(a,q)=(b,r)$, the entry is $f(a,q)=(b,r,v(r))$.
The state set may in fact be empty; its nonemptiness is part of the source convention.

Source: [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
generators, and computability* (§4.2, Proposition 4.4, pp. 30–31)][barbieri2025reversibleturing]. -/
public theorem reversible_classicalStep_iff [Nonempty σ] [_nonemptyQ : Nonempty Q]
    {f : σ × Q → σ × Q × Set.Icc (-1 : ℤ) 1} :
    (∃ e : reversibleMachines (σ := σ) (Q := Q) (Γ := ℤ), ⇑e.val = classicalStep f) ↔
      ∃ (π : Equiv.Perm (σ × Q)) (v : Q → Set.Icc (-1 : ℤ) 1),
        ∀ x, f x = ((π x).1, (π x).2, v (π x).2) := by
  constructor
  · rintro ⟨e, he⟩
    exact factor_of_injective f (he ▸ e.val.injective)
  · rintro ⟨π, v, hf⟩
    obtain ⟨e, _, he⟩ := realize f π v hf
    exact ⟨e, he⟩

/-- **Elementary membership of reversible classical machines.** Over finite nonempty symbol
and state sets of sizes $n,k$, every reversible machine on $\mathbb Z$ that acts by a classical
table belongs to $\mathrm{EL}(\mathbb Z,n,k)$: its first factor fixes the head, and its second
factor preserves the tape.

Source: [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
generators, and computability* (§4.2, Proposition 4.4, pp. 30–31)][barbieri2025reversibleturing]. -/
public theorem IsClassical.mem_elementaryMachines [Nonempty σ] [Nonempty Q]
    {e : reversibleMachines (σ := σ) (Q := Q) (Γ := ℤ)} (hc : IsClassical e.val) :
    e ∈ elementaryMachines := by
  obtain ⟨f, he⟩ := table_of_classical hc
  obtain ⟨π, v, hf⟩ := (reversible_classicalStep_iff (f := f)).mp ⟨e, he⟩
  obtain ⟨g, hg, hgf⟩ := realize f π v hf
  have hge : g = e := Subtype.ext (Equiv.ext fun c ↦ congrFun (hgf.trans he.symm) c)
  exact hge ▸ hg

end Cslib.ReversibleTuringMachine
