/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Data.OmegaSequence.Parity
public import Mathlib.Order.Lattice.Nat

/-!
# The min-parity condition and reversed priorities

Parity games are also stated with the *min-parity* convention: an infinite sequence of priorities
is won by the even player iff the least priority occurring infinitely often is even, rather than
the largest one (`Cslib.ωSequence.ParityEven`). The least value occurring infinitely often in a
sequence `ps` of natural numbers is the least element of upstream `infOcc ps`, so the even
min-parity condition is `∃ n, Even n ∧ IsLeast (infOcc ps) n`.

* `Cslib.ωSequence.exists_isLeast_infOcc`: if `ps k ≤ d` for every `k`, then some `n ≤ d` is the
  least value occurring infinitely often in `ps`.
* `Cslib.ωSequence.infOcc_map_const_sub`: if `ps k ≤ D` for every `k`, then the values occurring
  infinitely often in `k ↦ D - ps k` are the `D - n` for the values `n` occurring infinitely often
  in `ps`.
* `Cslib.ωSequence.exists_even_isLeast_infOcc_iff_parityEven_map_const_sub`: if `ps k ≤ d` for
  every `k` and `D ≥ d` is even, then `ps` satisfies the even min-parity condition iff
  `k ↦ D - ps k` satisfies the even max-parity condition `ParityEven`.

The subtraction `D - ps k` is truncated subtraction of natural numbers; under these hypotheses
`ps k ≤ D`, so it does not truncate.

## References

* M. Jurdziński, "Small progress measures for solving parity games", STACS 2000, LNCS 1770,
  Springer, 2000, Section 1 (the min-parity convention).
-/

@[expose] public section

namespace Cslib.ωSequence

variable {ps : ωSequence ℕ}

theorem exists_isLeast_infOcc {d : ℕ} (hb : ∀ k, ps k ≤ d) : ∃ n ≤ d, IsLeast (infOcc ps) n := by
  obtain ⟨m, hmd, hm⟩ := exists_isMaxInfOcc hb
  have hne : (infOcc ps).Nonempty := ⟨m, hm.1⟩
  exact ⟨sInf (infOcc ps), (Nat.sInf_le hm.1).trans hmd, Nat.sInf_mem hne,
    fun n hn => Nat.sInf_le hn⟩

theorem infOcc_map_const_sub {D : ℕ} (hb : ∀ k, ps k ≤ D) :
    infOcc (ps.map (D - ·)) = (D - ·) '' infOcc ps := by
  ext m
  simp only [infOcc, Set.mem_ofPred_eq, Set.mem_image, get_map]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists
    refine ⟨D - m, h.mono fun j hj => ?_, by omega⟩
    have := hb j
    omega
  · rintro ⟨n, hn, rfl⟩
    exact hn.mono fun j hj => by rw [hj]

/-- **Reversing priorities exchanges the min-parity and max-parity conditions.** Let
$d \in \mathbb{N}$, let $(p_k)_{k \in \mathbb{N}}$ be a sequence of natural numbers with $p_k \le d$
for every $k$, and let $D \ge d$ be an even natural number. The sequence satisfies the *even
min-parity condition* if there is an even $n$ that is the least value occurring infinitely often
in $(p_k)$. Then $(p_k)$ satisfies the even min-parity condition if and only if the sequence
$(D - p_k)_{k \in \mathbb{N}}$ satisfies the even max-parity condition.

Since $p_k \le d \le D$, the natural-number subtraction $D - p_k$ does not truncate.

Source: M. Jurdziński, "Small progress measures for solving parity games", STACS 2000, LNCS 1770,
Springer, 2000, Section 1 (the min-parity convention). -/
theorem exists_even_isLeast_infOcc_iff_parityEven_map_const_sub {d D : ℕ} (hb : ∀ k, ps k ≤ d)
    (hdD : d ≤ D) (hD : Even D) :
    (∃ n, Even n ∧ IsLeast (infOcc ps) n) ↔ ParityEven (ps.map (D - ·)) := by
  have hbD : ∀ k, ps k ≤ D := fun k => (hb k).trans hdD
  have hle : ∀ n ∈ infOcc ps, n ≤ D := fun n hn => by
    obtain ⟨k, hk⟩ := Filter.Frequently.exists hn
    exact hk ▸ hbD k
  have hanti : Antitone (D - · : ℕ → ℕ) := fun a b hab => Nat.sub_le_sub_left hab D
  constructor
  · rintro ⟨n, hn, hleast⟩
    refine ⟨D - n, (Nat.even_sub (hle n hleast.1)).mpr (iff_of_true hD hn), ?_⟩
    rw [isMaxInfOcc_iff_isGreatest_infOcc, infOcc_map_const_sub hbD]
    exact hanti.map_isLeast hleast
  · rintro ⟨m, hm, hmax⟩
    rw [isMaxInfOcc_iff_isGreatest_infOcc, infOcc_map_const_sub hbD] at hmax
    obtain ⟨n, hn, rfl⟩ := hmax.1
    have hnD := hle n hn
    refine ⟨n, ((Nat.even_sub hnD).mp hm).mp hD, hn, fun x hx => ?_⟩
    have hxD := hle x hx
    have hx' : D - x ≤ D - n := hmax.2 (Set.mem_image_of_mem (D - ·) hx)
    omega

end Cslib.ωSequence
