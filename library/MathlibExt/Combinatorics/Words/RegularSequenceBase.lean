/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RegularSequence
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Regularity in a power of the base implies regularity in the base

Split a kernel exponent into a multiple of `r` and a remainder. The small-base kernel is the
union of finitely many images of the large-base kernel under linear maps. We need equality,
not just containment, to pass to finite generation without assuming the ring is Noetherian.
-/

namespace MetaMathlibExt

/-- **Passing from a power of the base to the base.**
For $k\ge 2$ and $r\ge 1$, every $k^r$-regular sequence over a commutative ring, in particular
over $\mathbb Z$, is $k$-regular. Regularity at base $k^r$ requires $k^r\ge 2$, which implies
both bounds on $k$ and $r$, and finite generation of the span of the kernel.

See also Daniel Krenn and Jeffrey Shallit, Decidability and k-regular sequences, Theoretical
Computer Science 907 (2022), 34–44; arXiv:2005.09507v3 (not read; unverified).
See also J.-P. Allouche and J. Shallit, The ring of k-regular sequences, Theoretical Computer
Science 98 (1992), 163–197 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem IsKRegularSequenceOver.of_pow {R : Type*} [CommRing R] {k r : ℕ}
    {f : ℕ → R} (hf : IsKRegularSequenceOver (k ^ r) f) : IsKRegularSequenceOver k f := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => by simpa [h] using hf.1
  have hk : 2 ≤ k := by
    by_contra! h
    exact (show 1 < k ^ r from hf.1).not_ge ((Nat.pow_le_one_iff hr.ne').mpr (by omega))
  let D (s : Σ i : Fin r, Fin (k ^ i.val)) :=
    LinearMap.funLeft R R fun n : ℕ => k ^ s.1.val * n + s.2.val
  have he : kKernel k f = ⋃ s, D s '' kKernel (k ^ r) f := by
    ext g
    constructor
    · rintro ⟨e, t, ht, rfl⟩
      let q := (k ^ r) ^ (e / r)
      have hq : 0 < q := pow_pos (pow_pos (by omega) _) _
      have he : k ^ e = q * k ^ (e % r) := by
        dsimp [q]
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      have hj : t / q < k ^ (e % r) := by
        rw [Nat.div_lt_iff_lt_mul hq, mul_comm, ← he]
        exact ht
      refine Set.mem_iUnion.mpr ⟨⟨⟨e % r, Nat.mod_lt _ hr⟩, ⟨t / q, hj⟩⟩,
        (fun n => f (q * n + t % q)), ⟨e / r, t % q, Nat.mod_lt _ hq, rfl⟩, ?_⟩
      funext n
      change f (q * (k ^ (e % r) * n + t / q) + t % q) = f (k ^ e * n + t)
      rw [Nat.mul_add, ← Nat.mul_assoc, ← he, Nat.add_assoc, Nat.div_add_mod]
    · intro hg
      obtain ⟨⟨i, j⟩, _, ⟨e, t, ht, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hg
      refine ⟨r * e + i.val, (k ^ r) ^ e * j.val + t, ?_, ?_⟩
      · rw [pow_add, pow_mul]
        exact (Nat.add_lt_add_left ht _).trans_le (by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ j.isLt)
      · funext n
        simp only [D, LinearMap.funLeft_apply, pow_add, pow_mul, Nat.mul_add, Nat.mul_assoc,
          Nat.add_assoc]
  refine ⟨hk, ?_⟩
  rw [he, Submodule.span_iUnion]
  apply Submodule.fg_iSup
  intro s
  rw [Submodule.span_image]
  exact hf.2.map (D s)

end MetaMathlibExt
