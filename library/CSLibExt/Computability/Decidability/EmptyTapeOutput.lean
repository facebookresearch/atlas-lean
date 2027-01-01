/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.REComplete
public import CSLibExt.Logics.FirstOrder.HereditaryUndecidability

/-!
# Recursive inseparability of empty-tape outputs

The diagonal argument uses a numbering that represents total computable functions and
allows computable specialization to self-input. The standard numbering of partial recursive
programs satisfies both requirements when zero represents the empty input.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability

open Cslib.Logic.SentenceFragments (RecursivelyInseparable)
open Nat.Partrec (Code)
open Encodable Denumerable

/-- The codes whose deterministic empty-tape computation `blank` halts and returns `b`.
A diverging computation belongs to none of the output sets. -/
def emptyTapeOutput (blank : ℕ →. ℕ) (b : ℕ) : Set ℕ := {e | b ∈ blank e}

/-- For the standard numbering at input zero, the union over all natural outputs is the
halting set `haltingSet`, by `Part.dom_iff_mem`. -/
theorem iUnion_emptyTapeOutput_eq_haltingSet :
    (⋃ b, emptyTapeOutput (fun e => (ofNat Code e).eval 0) b) = {e | haltingSet e} := by
  ext e
  rw [Set.mem_iUnion]
  exact Part.dom_iff_mem.symm

/-- **Recursive inseparability of empty-tape outputs.** Let `run e n` and `blank e` be the
partial outputs of deterministic machine `e` on input `n` and on the empty tape. Suppose every
total computable function has a code and one can computably specialize each code to a machine
that on the empty tape simulates it on its own index. The codes returning one and those
returning zero on the empty tape are disjoint and have no decidable separator.

Source: Grzegorz Głuch, Jerzy Marcinkowski and Piotr Ostropolski-Nalewaja, *The First Order
Truth Behind Undecidability of Regular Path Queries Determinacy*, ICDT 2019,
<https://doi.org/10.4230/LIPIcs.ICDT.2019.15>. In <https://arxiv.org/html/1808.07767v2>,
Definition 5.1 and Lemma 5.1 (not read; unverified). -/
theorem recursivelyInseparable_emptyTapeOutput (run : ℕ → ℕ →. ℕ) (blank : ℕ →. ℕ)
    (represent : ∀ f : ℕ → ℕ, Computable f → ∃ e, ∀ n, run e n = Part.some (f n))
    (specialize : ℕ → ℕ) (effective : Computable specialize)
    (simulate : ∀ e, blank (specialize e) = run e e) :
    RecursivelyInseparable (emptyTapeOutput blank 1) (emptyTapeOutput blank 0) := by
  refine ⟨Set.disjoint_left.mpr fun _ h₁ h₀ => Nat.one_ne_zero (Part.mem_unique h₁ h₀), ?_⟩
  intro C hC h₁ h₀
  obtain ⟨f, hf, heq⟩ := ComputablePred.computable_iff.mp
    (tm2Decidable_iff_computablePred.mp hC)
  have hmem (e : ℕ) : e ∈ C ↔ f e = true := iff_of_eq (congrFun heq e)
  obtain ⟨p, hp⟩ := represent _
    ((hf.comp effective).cond (Computable.const 0) (Computable.const 1))
  have h := (simulate p).trans (hp p)
  cases htest : f (specialize p)
  · simp only [htest, Bool.cond_false] at h
    have hin : specialize p ∈ C := h₁ (Part.eq_some_iff.mp h)
    exact Bool.false_ne_true (htest.symm.trans ((hmem _).mp hin))
  · simp only [htest, Bool.cond_true] at h
    exact Set.disjoint_left.mp h₀ (Part.eq_some_iff.mp h) ((hmem _).mpr htest)

/-- For the standard numbering by partial recursive codes, the sets returning one and zero
at input zero are recursively inseparable. Specialization uses `eval_comp_const`. -/
theorem recursivelyInseparable_code_eval_zero :
    RecursivelyInseparable (emptyTapeOutput (fun e => (ofNat Code e).eval 0) 1)
      (emptyTapeOutput (fun e => (ofNat Code e).eval 0) 0) := by
  refine recursivelyInseparable_emptyTapeOutput (fun e => (ofNat Code e).eval) _ ?_
    (fun e => encode (Code.comp (ofNat Code e) (Code.const e))) ?_ ?_
  · intro f hf
    obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
    exact ⟨encode c, fun n => by rw [ofNat_encode, hc]; rfl⟩
  · exact Computable.encode.comp (Code.primrec₂_comp.to_comp.comp
      (Computable.ofNat Code) Code.primrec_const.to_comp)
  · intro e
    rw [ofNat_encode, eval_comp_const]

end Cslib.Decidability
