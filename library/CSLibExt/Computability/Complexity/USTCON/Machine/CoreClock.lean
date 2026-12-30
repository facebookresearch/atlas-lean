/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Register
public import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import Mathlib.Tactic

/-! # Polynomial bounds for deterministic phases of the register compiler

A terminating deterministic segment cannot need to revisit a configuration before its first
arrival at the endpoint. Count readable configurations using the compiler's proved bound on
visited work cells. The resulting clock can be used at different program addresses and for
all values in the registers. It does not assume the full randomized program terminates.
-/

public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal Finset Polynomial

private theorem uniform_core_bound {R : ℕ} {Q : Type} [Fintype Q] (M : MultiTapeNTM R Bool Q)
    (x : List Bool) (S : ℕ) (hS : M.RunsInSpace x S) :
    (Set.range fun p : M.ComputationPath x => p.last.core).encard ≤
      ((x.length + 2) * storageBound Bool Q R (R * S) : ℕ) := by
  let eligible := {c : Storage Bool Q R | c.FitsIn (fun _ => S)}
  have hcover : (Set.range fun p : M.ComputationPath x => p.last.core) ⊆
      (Set.univ : Set (Fin (x.length + 2))) ×ˢ eligible := by
    rintro _ ⟨p, rfl⟩
    refine ⟨Set.mem_univ _, Storage.FitsIn_mono ?_ p.storage_fitsIn⟩
    intro i
    exact (Finset.single_le_sum (f := p.spaceUsedByTape) (fun j _ => Nat.zero_le _) (mem_univ i)
      : p.spaceUsedByTape i ≤ p.space).trans (hS p)
  have card := encard_fitsIn_le (Symbol := Bool) (State := Q) (w := fun _ : Fin R => S)
    (s := R * S) (by simp)
  calc
    _ ≤ ((Set.univ : Set (Fin (x.length + 2))) ×ˢ eligible).encard := Set.encard_le_encard hcover
    _ = (x.length + 2 : ℕ) * eligible.encard := by simp [Set.encard_prod]
    _ ≤ _ := by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left card zero_le

/-- **Readable configurations of a fixed register compiler.** For a fixed number of tapes
and a fixed finite label type, one polynomial in the bit length bounds the number of reachable
configuration cores on every input, uniformly over the program and its choices. A core records
the control, input head, work heads and tapes, but not the write-only output. -/
theorem exists_core_polynomial {R : ℕ} (hR : 0 < R) (L : Type) [Finite L] :
    ∃ p : Polynomial ℕ, ∀ (P : RegProg R L) (x : List Bool),
      (Set.range fun path : (compile hR P).ComputationPath x => path.last.core).encard ≤
        (p.eval x.length : ℕ) := by
  let ft : Fintype (CompState R L) := Fintype.ofFinite _
  let a := storageBoundBase Bool (CompState R L) R
  let e := storageBoundExp Bool R
  let b := e * R * (2 * R)
  let c := e * R * (3 * R)
  refine ⟨(X + 2) * C (a * 2 ^ c) * (X + 1) ^ b, fun P x => ?_⟩
  let N := x.length
  let l := Nat.log 2 (N + 1)
  let S := 2 * R * l + 3 * R
  have h₁ := uniform_core_bound (compile hR P) x S (compile_runsInSpace hR P x)
  have h₂ := storageBound_le_base_mul_pow (Symbol := Bool) (State := CompState R L) (k := R) (R*S)
  have exp_eq : e * (R * S) = c + l * b := by dsimp [S, b, c]; ring
  have pow_le : (2 ^ l) ^ b ≤ (N + 1) ^ b :=
    Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) b
  have hn : storageBound Bool (CompState R L) R (R*S) ≤ a * 2 ^ c * (N + 1) ^ b := by
    change _ ≤ a * 2 ^ (e * (R*S)) at h₂
    rw [exp_eq, pow_add, pow_mul 2 l b, ← mul_assoc] at h₂
    exact h₂.trans (Nat.mul_le_mul_left _ pow_le)
  apply h₁.trans
  simp only [eval_mul, eval_add, eval_X, eval_ofNat, eval_C, eval_pow, eval_one]
  exact_mod_cast (show (N + 2) * storageBound Bool (CompState R L) R (R*S) ≤
    (N + 2) * (a * 2 ^ c) * (N + 1)^b by rw [mul_assoc]; gcongr)

end Cslib.Complexity.USTCON.Machine
