/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Periodic.SharkovskyCrossing

/-!
# Prescribing an exact return in a folded interval

Assume a continuous map sends both endpoints of a segment to its right
endpoint and some interior point strictly to the left of the segment.
Successive first crossings select an initial point whose intermediate
iterates stay to the right of that interior point. If the map is the square
of a map taking the open segment to its right, the period doubles exactly.

## References

* B.-S. Du, [A Simple Proof of Sharkovsky's Theorem Revisited](https://arxiv.org/abs/math/0606280)
  (2006), Lemma 1 and Theorems 2–4.
-/

open Set Function
namespace MathlibExt.Dynamics.Sharkovsky

variable {I : Set ℝ} [I.OrdConnected] {f g : I → I}
variable {a b c d x y z : I} {m n : ℕ}

omit [I.OrdConnected] in
/-- Both endpoints of the folded segment have the same image, which stays fixed. -/
private lemma endpoint_iterate (hd : g d = b) (hb : g b = b) (k : ℕ) :
    g^[k + 1] d = b := by
  rw [iterate_succ_apply, hd]
  exact ((show IsFixedPt g b from hb).isPeriodicPt k).eq

/-- The leftmost preimage of the turning level has all earlier positive iterates above it. -/
private lemma pullback_level (hg : Continuous g) {t : I} (hdt : d < t) (htb : t < b)
    (hd : g d = b) (hb : g b = b) (ht : g t < d) (k : ℕ) :
    ∃ x ∈ Ioc d t, g^[k] x = t ∧
      ∀ u ∈ Ioo d x, ∀ i : ℕ, 0 < i → i ≤ k → t < g^[i] u := by
  induction k with
  | zero =>
    exact ⟨t, ⟨hdt, le_rfl⟩, rfl, fun _ _ _ hi hle => False.elim (hi.not_ge hle)⟩
  | succ k ih =>
    obtain ⟨x, hx, hx', hprior⟩ := ih
    have hhi : t < g^[k + 1] d := by rw [endpoint_iterate hd hb]; exact htb
    have hlo : g^[k + 1] x < t := by
      rw [iterate_succ_apply', hx']
      exact ht.trans hdt
    obtain ⟨y, hy, hy', hbefore⟩ := first_crossing (hg.iterate (k + 1))
      (continuous_const (y := t)) hx.1.le hhi hlo.le
    refine ⟨y, ⟨hy.1, hy.2.trans hx.2⟩, hy', ?_⟩
    intro u hu i hi hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact hbefore u ⟨hu.1.le, hu.2⟩
    · exact hprior u ⟨hu.1, hu.2.trans_le hy.2⟩ i hi (Nat.le_of_lt_succ hlt)

/-- Prescribe one visit to the left branch in a return of any given positive length. -/
public lemma branch_return (hg : Continuous g) {t : I} (hdt : d < t) (htb : t < b)
    (hd : g d = b) (hb : g b = b) (ht : g t < d) (hn : 0 < n) :
    ∃ p ∈ Ioo d t, g^[n] p = p ∧
      ∀ i : ℕ, 0 < i → i < n → t < g^[i] p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨x, hx, hx', hprior⟩ := pullback_level hg hdt htb hd hb ht k
  have hhi : d < g^[k + 1] d := by rw [endpoint_iterate hd hb]; exact hdt.trans htb
  have hlo : g^[k + 1] x < x := by
    rw [iterate_succ_apply', hx']
    exact ht.trans hx.1
  obtain ⟨p, hp, hp', _⟩ := first_crossing (hg.iterate (k + 1))
    continuous_id hx.1.le hhi hlo.le
  have hpx := lt_of_le_of_ne hp.2 (by rintro rfl; exact hlo.ne hp')
  exact ⟨p, ⟨hp.1, hpx.trans_le hx.2⟩, hp',
    fun i hi hlt => hprior p ⟨hp.1, hpx⟩ i hi (Nat.le_of_lt_succ hlt)⟩

/-- In a return under the square, the intermediate even iterates stay inside the
open segment and all odd iterates leave it. Thus no smaller positive time returns. -/
public lemma doubled_return (hf : Continuous f) {t : I} (hdt : d < t) (htb : t < b)
    (hd : f^[2] d = b) (hb : f^[2] b = b) (ht : f^[2] t < d)
    (hstrip : ∀ x ∈ Ioo d b, f^[2] x < b ∧ b < f x) (hn : 0 < n) :
    HasPeriod f (2 * n) := by
  obtain ⟨p, hp, hret, hprior⟩ := branch_return (hf.iterate 2) hdt htb hd hb ht hn
  have hstay : ∀ i : ℕ, i < n → (f^[2])^[i] p ∈ Ioo d b := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨hp.1, hp.2.trans htb⟩
    | succ i ih =>
      intro hi
      refine ⟨hdt.trans (hprior _ (Nat.succ_pos _) hi), ?_⟩
      rw [iterate_succ_apply']
      exact (hstrip _ (ih (by omega))).1
  have hper : IsPeriodicPt f (2 * n) p := by
    change f^[2 * n] p = p
    rw [iterate_mul]
    exact hret
  have hpos : 0 < 2 * n := Nat.mul_pos zero_lt_two hn
  have hdpos := hper.minimalPeriod_pos hpos
  refine ⟨p, (hper.minimalPeriod_le hpos).antisymm ?_⟩
  by_contra! hlt
  let j := minimalPeriod f p / 2
  have hj : j < n := by unfold j; omega
  have hfix : f^[minimalPeriod f p] p = p := iterate_minimalPeriod
  have hdich : minimalPeriod f p = 2 * j ∨ minimalPeriod f p = 2 * j + 1 := by
    unfold j
    omega
  rcases hdich with he | ho
  · rw [he, iterate_mul] at hfix
    have he' := hprior j (by omega) hj
    rw [hfix] at he'
    exact hp.2.not_gt he'
  · rw [ho, iterate_succ_apply', iterate_mul] at hfix
    have ho' := (hstrip _ (hstay j hj)).2
    rw [hfix] at ho'
    exact (hp.2.trans htb).not_gt ho'

end MathlibExt.Dynamics.Sharkovsky
