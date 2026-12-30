/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Execution
public import Cslib.Logics.HML.Basic

/-!
# The ω-expansion of a rooted transition model

A node records the action, copy number and target of every step from the root.
The underlying execution checks the actions and states while the copy numbers distinguish
different occurrences of the same transition.
-/

@[expose] public section

namespace Cslib.Logic.Modal.HML

variable {S A P : Type*}

namespace OmegaExpansion

/-- The endpoint of a list of steps starting at $s_0$ is its last target, or $s_0$ for
the empty list.

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors’ preprint, §8.1,
p. 24, discussion following Theorem 8.1)][bradfield2005modalmucalculi] (not read; unverified). -/
def endpoint (s₀ : S) (w : List (A × ℕ × S)) : S :=
  (s₀ :: w.map fun e => e.2.2).getLast (by simp)

/-- A node is a finite list of triples $(a,k,t)$ with action $a$, copy index
$k \in \mathbb{N}$ starting at zero and target $t$. The actions and visited states must
form an execution of the given transition system from $s_0$.

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors’ preprint, §8.1,
p. 24, discussion following Theorem 8.1)][bradfield2005modalmucalculi] (not read; unverified). -/
abbrev Node (T : LTS S A) (s₀ : S) :=
  {w : List (A × ℕ × S) // T.Execution s₀ (w.map Prod.fst) (endpoint s₀ w)
    (s₀ :: w.map fun e => e.2.2)}

/-- The root is the empty execution from $s_0$.

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors’ preprint, §8.1,
p. 24, discussion following Theorem 8.1)][bradfield2005modalmucalculi] (not read; unverified). -/
def root (T : LTS S A) (s₀ : S) : Node T s₀ := ⟨[], .refl s₀⟩

/-- The endpoint of the empty execution from $s_0$ is $s_0$.

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors’ preprint, §8.1,
p. 24, discussion following Theorem 8.1)][bradfield2005modalmucalculi] (not read; unverified). -/
theorem endpoint_root (T : LTS S A) (s₀ : S) : endpoint s₀ (root T s₀).val = s₀ := rfl

/-- Appending a triple makes its target the endpoint.

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors’ preprint, §8.1,
p. 24, discussion following Theorem 8.1)][bradfield2005modalmucalculi] (not read; unverified). -/
theorem endpoint_append (s₀ : S) (w : List (A × ℕ × S)) (a : A) (k : ℕ) (t : S) :
    endpoint s₀ (w ++ [(a, k, t)]) = t := by
  simp only [endpoint, List.map_append, List.map_cons, List.map_nil, ← List.cons_append,
    List.getLast_concat]

end OmegaExpansion

open OmegaExpansion

/-- **The ω-expansion of a rooted transition model.** Given a labelled model and a
root $s_0$, the states are finite executions from $s_0$ with an independent natural
number at each step. An $a$-transition appends one triple $(a,k,t)$ to the list.
Each proposition has the truth value it has at the endpoint in the original model.

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors’ preprint, §8.1,
p. 24, discussion following Theorem 8.1)][bradfield2005modalmucalculi] (not read; unverified). -/
def omegaExpansion (M : Model S A P) (s₀ : S) : Model (Node M.lts s₀) A P where
  lts := ⟨fun x a y => ∃ (k : ℕ) (t : S), y.val = x.val ++ [(a, k, t)]⟩
  v x := M.v (endpoint s₀ x.val)

namespace OmegaExpansion

variable (M : Model S A P) (s₀ : S)

/-- An $a$-successor of a node is exactly an extension by one triple $(a,k,t)$ with
a legal $a$-transition from the old endpoint to $t$. The new endpoint is $t$.

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors’ preprint, §8.1,
p. 24, discussion following Theorem 8.1)][bradfield2005modalmucalculi] (not read; unverified). -/
theorem tr_iff (x y : Node M.lts s₀) (a : A) :
    (omegaExpansion M s₀).lts.Tr x a y ↔
      ∃ (k : ℕ) (t : S), y.val = x.val ++ [(a, k, t)] ∧
        M.lts.Tr (endpoint s₀ x.val) a t ∧ endpoint s₀ y.val = t := by
  constructor
  · rintro ⟨k, t, h⟩
    refine ⟨k, t, h, ?_, by rw [h, endpoint_append]⟩
    have e := y.property
    simp only [h, List.map_append, List.map_cons, List.map_nil, ← List.cons_append] at e
    have step := e.trans x.val.length (by simp)
    rw [List.getElem_append_left (by simp)] at step
    simpa [endpoint, List.getLast_eq_getElem] using step
  · rintro ⟨k, t, h, _⟩
    exact ⟨k, t, h⟩

/-- Every legal transition from a node's endpoint gives a distinct successor for
each natural number $k$. Its list appends exactly the triple with copy number $k$.

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors’ preprint, §8.1,
p. 24, discussion following Theorem 8.1)][bradfield2005modalmucalculi] (not read; unverified). -/
theorem copies (x : Node M.lts s₀) (a : A) (t : S) (h : M.lts.Tr (endpoint s₀ x.val) a t) :
    ∃ f : ℕ → Node M.lts s₀, Function.Injective f ∧
      ∀ k, (f k).val = x.val ++ [(a, k, t)] ∧
        (omegaExpansion M s₀).lts.Tr x a (f k) ∧ endpoint s₀ (f k).val = t := by
  have step := x.property.comp (LTS.Execution.of_tr h)
  let f : ℕ → Node M.lts s₀ := fun k => ⟨x.val ++ [(a, k, t)], by
    simp only [endpoint_append, List.map_append, List.map_cons, List.map_nil]
    exact step⟩
  refine ⟨f, ?_, fun k => ⟨rfl, ⟨k, t, rfl⟩, endpoint_append ..⟩⟩
  intro k l he
  simpa [f] using congrArg Subtype.val he

/-- A node has an outgoing transition of a given label exactly when its endpoint has
one in the original model. -/
theorem hasOutLabel_iff (x : Node M.lts s₀) (a : A) :
    (omegaExpansion M s₀).lts.HasOutLabel x a ↔ M.lts.HasOutLabel (endpoint s₀ x.val) a := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨_, t, _, ht, _⟩ := (tr_iff M s₀ x y a).mp h
    exact ⟨t, ht⟩
  · rintro ⟨t, h⟩
    obtain ⟨f, _, hf⟩ := copies M s₀ x a t h
    exact ⟨f 0, (hf 0).2.1⟩

/-- An atom holds at a node precisely when it holds at the node's endpoint.

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors’ preprint, §8.1,
p. 24, discussion following Theorem 8.1)][bradfield2005modalmucalculi] (not read; unverified). -/
theorem valuation_iff (x : Node M.lts s₀) (p : P) :
    (omegaExpansion M s₀).v x p ↔ M.v (endpoint s₀ x.val) p := Iff.rfl

end OmegaExpansion

end Cslib.Logic.Modal.HML
