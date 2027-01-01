/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.WindowGeometry
import Mathlib.Tactic

/-!
# One propagation estimate

Assume `Bounds W K c d ε`, `c > 0`, `d = c/1000`, `ε = d⁴ c²/50000000`, odd `N ≥ K ≥ 1000`,
`ε² N ≥ 2` and `10 L ≤ 23 N`. In reduced classes `b,b'` modulo `W` use nonnegative subweights
of scaled primes. Delete mass at most `d N` from the input window in class `b` and take third
inputs of mass at least `d N` in class `b'`. If every supported representation
`x + y + r + 1 = t` of an output in class `b` after deletion has `x = y`, the mass on the
output window is at most `d N/20`.
-/

open Finset

namespace MathlibExt.NumberTheory.PrimeClosure

private theorem numeric {c d ε N B M H : ℝ}
    (hc : 0 < c) (hd : d = c / 1000) (he : ε = d ^ 4 * c ^ 2 / 50000000)
    (hn : 0 < N) (hh : d * N ≤ H)
    (hp : c ^ 2 * N * B / 10 ≤ ε * N ^ 2 + 4 * c * d * N * B + 3 * ε * N ^ 2)
    (hm : (M * H) ^ 2 ≤ B * (60 * N ^ 3)) : M ≤ d * N / 20 := by
  have hd₀ : 0 < d := by rw [hd]; positivity
  have hb : B ≤ d ^ 4 * N / 50000 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < c ^ 2 * N)
    rw [he, hd] at hp
    rw [hd]
    linarith [show 0 < c ^ 6 * N ^ 2 by positivity]
  by_contra! h
  have h₁ := mul_le_mul h.le hh (by positivity) (by linarith [show 0 < d * N / 20 by positivity])
  have h₂ := (pow_le_pow_left₀ (by positivity) h₁ 2).trans
    (hm.trans (mul_le_mul_of_nonneg_right hb (by positivity)))
  linarith [show 0 < d ^ 4 * N ^ 4 by positivity]

variable {N W K L b : ℕ} [NeZero N] {c d ε : ℝ}

private theorem diagonal {g : ZMod N → ℝ} {B : Finset (ZMod N)}
    (h : ∑ z, corr g z ^ 2 ≤ 2 * (N : ℝ) ^ 3)
    (hp : ∀ x y, x + y ∈ B → g x ≠ 0 → g y ≠ 0 → x = y)
    (he : 0 < ε) (hn : 2 ≤ ε ^ 2 * N) : pairs g g B ≤ ε * (N : ℝ) ^ 2 := by
  have hs : corr g 0 ^ 2 ≤ 2 * (N : ℝ) ^ 3 :=
    (single_le_sum (f := fun z => corr g z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0)).trans h
  refine le_trans (b := corr g 0) ?_ (le_of_sq_le_sq ?_ (by positivity))
  · unfold pairs corr
    refine sum_le_sum fun x _ => ?_
    rw [sum_eq_single x]
    · rw [add_zero]
      split
      · exact le_rfl
      exact mul_self_nonneg _
    · intro y _ hy
      split_ifs with hxy
      · by_contra ha
        exact hy (hp x y hxy (mul_ne_zero_iff.mp ha).1 (mul_ne_zero_iff.mp ha).2).symm
      rfl
    · simp
  exact hs.trans (by
    linarith [mul_le_mul_of_nonneg_right hn
      (by positivity : 0 ≤ (N : ℝ) ^ 3)])

omit [NeZero N] in
private theorem bounded_window {I : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (x : ZMod N) :
    0 ≤ window I f x ∧ window I f x ≤ f x.val := by
  unfold window
  split <;> simp [hf]

/-- Under the simultaneous bounds, consider an odd `N ≥ K ≥ 1000`,
`10 L ≤ 23 N`, two reduced classes `b,b'` modulo `W` and `c > 0`.
Use `d = c/1000`, `ε = d⁴ c² / 50000000` and `ε² N ≥ 2`. Delete a
nonnegative subweight `v` of mass at most `d N` from the scaled primes
on the input window in class `b`. Let `h,m` be nonnegative subweights
of the scaled primes on the third and output windows in classes `b',b`,
modulo `N,3N` respectively, with `h` of mass at least `d N`. If every
supported representation `x + y + r + 1 = t` on standard representatives
after deletion uses equal first inputs, then `m` has mass at most `d N/20`. -/
public theorem Bounds.step (H : Bounds W K c d ε) (hc : 0 < c) (hd : d = c / 1000)
    (he : ε = d ^ 4 * c ^ 2 / 50000000) (hk : 1000 ≤ K) (hn : K ≤ N)
    (hε : 2 ≤ ε ^ 2 * N) (hodd : N.Coprime 2) (hl : 10 * L ≤ 23 * N)
    (hb : Reduced W b) {b' : ℕ} (hb' : Reduced W b')
    (v h : ZMod N → ℝ) (m : ZMod (3 * N) → ℝ)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ c * primeWeight W b' x.val)
    (hm : ∀ t, 0 ≤ m t ∧ m t ≤ c * primeWeight W b t.val)
    (hh' : ∀ x, h x ≠ 0 → x.val ∈ third N)
    (hm' : ∀ t, m t ≠ 0 → t.val ∈ output N L)
    (hH : d * N ≤ ∑ x, h x) (hv : (∑ x, v x) ≤ d * N) :
    let f : ZMod N → ℝ := window (inputs N) (fun n => c * primeWeight W b n)
    (∀ x, 0 ≤ v x ∧ v x ≤ f x) →
    (∀ x y r : ZMod N, ∀ t : ZMod (3 * N), (f - v) x ≠ 0 → (f - v) y ≠ 0 →
      h r ≠ 0 → m t ≠ 0 → x.val + y.val + r.val + 1 = t.val → x = y) →
    ∑ t, m t ≤ d * N / 20 := by
  classical
  intro f hv' hrep
  let g := f - v
  let B := univ.filter fun z : ZMod N => ∃ t r, m t ≠ 0 ∧ h r ≠ 0 ∧
    (t.val : ZMod N) - 1 - r = z
  have hn₀ : 1000 ≤ N := hk.trans hn
  have hg (x) : 0 ≤ g x ∧ g x ≤ c * primeWeight W b x.val := by
    refine ⟨sub_nonneg.mpr (hv' x).2, (sub_le_self _ (hv' x).1).trans ?_⟩
    exact (bounded_window (I := inputs N)
      (fun n => mul_nonneg hc.le (primeWeight_nonneg W b n)) x).2
  have hg' (x) (hx : g x ≠ 0) : x.val ∈ inputs N := by
    by_contra hn'
    have hf : f x = 0 := by simp [f, window, hn']
    exact hx (sub_eq_zero.mpr (le_antisymm (hf.le.trans (hv' x).1) (hv' x).2))
  have hb₁ (z) (hz : z ∈ B) :
      ∃ t ∈ output N L, ∃ r ∈ third N, (t : ZMod N) - 1 - r = z := by
    obtain ⟨t, r, ht, hr, rfl⟩ := (mem_filter.mp hz).2
    exact ⟨_, hm' t ht, _, hh' r hr, by rw [ZMod.natCast_zmod_val]⟩
  have h₁ := H.energy b hb N hn g hg (by
    intro x hx
    have := (mem_Ico.mp (hg' x hx)).1
    omega)
  have h₂ := H.energy b' hb' N hn h hh (by
    intro x hx
    have := (mem_Ico.mp (hh' x hx)).1
    omega)
  have h₃ := H.energy b hb (3 * N) (by omega) m hm (by
    intro t ht
    have := (mem_Ico.mp (hm' t ht)).1
    omega)
  have hmixed := difference_energy m h h₃ h₂ B (fun t r ht hr =>
    mem_filter.mpr ⟨mem_univ _, t, r, ht, hr, rfl⟩)
  refine numeric hc hd he (by positivity : (0 : ℝ) < N) hH ?_ hmixed
  refine (dense_pairs hc.le hn₀ hl hb₁).trans
    ((H.count b hb N hn hodd v hv' hv B).trans
      (add_le_add_left (add_le_add_left ?_ _) _))
  refine diagonal h₁ ?_ (by rw [he, hd]; positivity) hε
  intro x y hxy hx hy
  obtain ⟨t, r, ht, hr, heq⟩ := (mem_filter.mp hxy).2
  apply hrep x y r t hx hy hr ht
  exact recover_sum hl (hm' t ht) (hh' r hr) (hg' x hx) (hg' y hy)
    (by simpa only [ZMod.natCast_zmod_val] using heq)

end MathlibExt.NumberTheory.PrimeClosure
