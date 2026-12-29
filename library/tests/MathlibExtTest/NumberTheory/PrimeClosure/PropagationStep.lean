/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.PropagationStep

open Finset MathlibExt.NumberTheory.PrimeClosure

example {N W K L b b' : ℕ} [NeZero N] {c d ε : ℝ}
    (H : Bounds W K c d ε) (hc : 0 < c) (hd : d = c / 1000)
    (he : ε = d ^ 4 * c ^ 2 / 50000000) (hk : 1000 ≤ K) (hn : K ≤ N)
    (hε : 2 ≤ ε ^ 2 * N) (hodd : N.Coprime 2) (hl : 10 * L ≤ 23 * N)
    (hb : Reduced W b) (hb' : Reduced W b')
    (h : ZMod N → ℝ) (m : ZMod (3 * N) → ℝ)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ c * primeWeight W b' x.val)
    (hm : ∀ t, 0 ≤ m t ∧ m t ≤ c * primeWeight W b t.val)
    (hh' : ∀ x, h x ≠ 0 → x.val ∈ third N) (hm' : ∀ t, m t ≠ 0 → t.val ∈ output N L)
    (hH : d * N ≤ ∑ x, h x)
    (hrep : let f : ZMod N → ℝ := window (inputs N) (fun n => c * primeWeight W b n)
      ∀ x y r : ZMod N, ∀ t : ZMod (3 * N), f x ≠ 0 → f y ≠ 0 → h r ≠ 0 → m t ≠ 0 →
      x.val + y.val + r.val + 1 = t.val → x = y) :
    ∑ t, m t ≤ d * N / 20 := by
  refine H.step hc hd he hk hn hε hodd hl hb hb' 0 h m hh hm hh' hm' hH
    (by simp only [Pi.zero_apply, sum_const_zero, hd]; positivity) ?_ (by simpa using hrep)
  intro x
  simp only [Pi.zero_apply, le_refl, true_and, window]
  split
  · exact mul_nonneg hc.le (primeWeight_nonneg ..)
  exact le_rfl
