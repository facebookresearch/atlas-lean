/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

public section

namespace MathlibExt.GameTheory.OctalPeriodicity

open Finset

/-- **A move on one strip.** An octal rule assigns a digit from $0$ to $7$ to each number of
counters removed. In the rule with cutoff $k$, play removes $r$ counters with $1\le r\le k$
from a strip of length $n$ and leaves two lengths $a,b$ totaling the remainder. Zero lengths
are omitted. The bit for the number of nonempty remaining strips must be set in digit $r$;
bits zero, one and two thus allow taking the whole strip, shortening it, or splitting it.

Source: A. N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv v2 (21 December 2006), Lecture 2, “Octal Games,” pp. 9–10. -/
@[expose] def Legal (digit : ℕ → Fin 8) (k n a b : ℕ) : Prop :=
  ∃ r, 0 < r ∧ r ≤ k ∧ n = r + a + b ∧
    (digit r).val.testBit ((if a = 0 then 0 else 1) + (if b = 0 then 0 else 1))

instance (D : ℕ → Fin 8) (k n a b : ℕ) : Decidable (Legal D k n a b) :=
  decidable_of_iff (∃ r : Fin (k + 1), 0 < r.val ∧ n = r.val + a + b ∧
    (D r.val).val.testBit ((if a = 0 then 0 else 1) + (if b = 0 then 0 else 1))) (by
      constructor
      · rintro ⟨r,hr,he,hd⟩; exact ⟨r,hr,by omega,he,hd⟩
      · rintro ⟨r,hr,hk,he,hd⟩; exact ⟨⟨r,by omega⟩,hr,he,hd⟩)

private noncomputable def mex (s : Finset ℕ) : ℕ := Nat.find (Infinite.exists_notMem_finset s)

private noncomputable def options (digit : ℕ → Fin 8) (k n : ℕ) (f : Fin n → ℕ) : Finset ℕ := by
  classical
  exact ((univ : Finset (Fin n × Fin n)).filter fun z => Legal digit k n z.1 z.2).image
    (fun z => f z.1 ^^^ f z.2)

/-- **Normal-play strip value.** In the finite octal rule with digits `digit` and removal
cutoff $k$, the value of one strip is the least nonnegative integer missing among option
values. Removing counters leaves zero, one, or two nonempty strips as permitted by the digit;
their values are combined by bitwise exclusive-or, with zero for a missing strip. The last
player able to move wins.

Source: A. N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv v2 (21 December 2006), Lectures 1–2, Sprague–Grundy evaluation and Theorem 2.4. -/
noncomputable def stripValue (digit : ℕ → Fin 8) (k n : ℕ) : ℕ :=
  n.strongRecOn fun t rec => mex (options digit k t (fun a => rec a a.isLt))

private theorem unfold_value (digit : ℕ → Fin 8) (k n : ℕ) : stripValue digit k n =
    mex (options digit k n fun a => stripValue digit k a.val) := by
  unfold stripValue; rw [Nat.strongRecOn_eq]

private theorem mem_options (digit : ℕ → Fin 8) (k n v : ℕ) :
    v ∈ options digit k n (fun a => stripValue digit k a.val) ↔
    ∃ a b, Legal digit k n a b ∧ stripValue digit k a ^^^ stripValue digit k b = v := by
  classical
  simp only [options, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨a,b⟩, h, rfl⟩; exact ⟨a,b,h,rfl⟩
  · rintro ⟨a,b,h,hv⟩
    obtain ⟨r,hr,_,he,_⟩ := (show Legal digit k n a b from h)
    exact ⟨(⟨a,by omega⟩,⟨b,by omega⟩), h, hv⟩

/-- **Checking a finite table of strip values.** For an octal game whose digits allow
removing at most $k$ counters, consider a proposed value for each strip shorter than $N$.
At each length, check that no legal pair of smaller strips has exclusive-or equal to the
proposed value, and that every smaller nonnegative integer is obtained by such a pair. If
these finite checks succeed, every entry is the actual normal-play nim-value.

Source: A. N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv v2 (21 December 2006), Lectures 1–2 for the least-excluded recurrence; the finite
table certificate is proved here. -/
theorem value_of_table (D : ℕ → Fin 8) (k N : ℕ) (f : ℕ → ℕ)
    (check : ∀ n : Fin N,
      (∀ a b : Fin n.val, Legal D k n a b → f a ^^^ f b ≠ f n) ∧
      ∀ u : Fin (f n), ∃ a b : Fin n.val, Legal D k n a b ∧ f a ^^^ f b = u.val) :
    ∀ n < N, stripValue D k n = f n := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih => ?_
  intro hn; obtain ⟨avoid,hit⟩ := check ⟨n, hn⟩
  change ∀ a b : Fin n, Legal D k n a b → f a ^^^ f b ≠ f n at avoid
  change ∀ u : Fin (f n), ∃ a b : Fin n, Legal D k n a b ∧ f a ^^^ f b = u.val at hit
  rw [unfold_value, mex, Nat.find_eq_iff]
  constructor
  · intro h; obtain ⟨a,b,H,e⟩ := (mem_options D k n (f n)).mp h
    obtain ⟨r,hr,_,eqn,_⟩ := (show Legal D k n a b from H)
    rw [ih a (by omega) (by omega), ih b (by omega) (by omega)] at e
    exact avoid ⟨a,by omega⟩ ⟨b,by omega⟩ H e
  · intro u hu; apply not_not_intro; obtain ⟨a,b,H,e⟩ := hit ⟨u,hu⟩
    apply (mem_options D k n u).mpr; refine ⟨a,b,H,?_⟩
    rwa [ih a a.isLt (by omega), ih b b.isLt (by omega)]

private theorem shift {D : ℕ → Fin 8} {k n a b p : ℕ} (h : Legal D k n a b) (ha : 0 < a) :
    Legal D k (n + p) (a + p) b := by
  obtain ⟨r,hr,hk,he,hd⟩ := h
  exact ⟨r,hr,hk,by omega,by simpa [Nat.ne_of_gt ha, show a + p ≠ 0 by omega] using hd⟩

private theorem unshift {D : ℕ → Fin 8} {k n a b p : ℕ} (h : Legal D k (n + p) (a + p) b)
    (ha : 0 < a) : Legal D k n a b := by
  obtain ⟨r,hr,hk,he,hd⟩ := h
  exact ⟨r,hr,hk,by omega,by simpa [Nat.ne_of_gt ha, show a + p ≠ 0 by omega] using hd⟩

private theorem swap {D : ℕ → Fin 8} {k n a b : ℕ} (h : Legal D k n a b) : Legal D k n b a := by
  obtain ⟨r,hr,hk,he,hd⟩ := h
  exact ⟨r,hr,hk,by omega,by simpa only [Nat.add_comm] using hd⟩

/-- **Finite certificate for a repeating octal-game sequence.** Fix a normal-play strip game
with octal digits for removing at most $k$ counters and retaining the number of strips permitted
by the chosen digit. Its nim-value $G(n)$ is the least excluded value of the legal followers
of a strip of length $n$, with disjoint strips combined by bitwise exclusive-or. For positive
integers $s,p$, it suffices to compare $G(n + p)$ and $G(n)$ on $s\le n<2s + p+k$: agreement
on that finite interval implies agreement for every $n\ge s$. No periodicity for games
without a successful finite check is asserted.

Source: A. N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv v2 (21 December 2006), Lecture 2, Theorem 2.4 (Guy–Smith), pp. 10–11, for normal play. -/
theorem period_of_window (D : ℕ → Fin 8) (k s p : ℕ) (hs : 0 < s) (hp : 0 < p)
    (window : ∀ n, s ≤ n → n < 2 * s + p + k → stripValue D k (n + p) = stripValue D k n) :
    ∀ n, s ≤ n → stripValue D k (n + p) = stripValue D k n := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih => ?_
  intro hn; by_cases hsmall : n < 2 * s + p + k
  · exact window n hn hsmall
  rw [unfold_value D k (n + p), unfold_value D k n]
  congr 1; ext v; rw [mem_options, mem_options]
  constructor
  · rintro ⟨a,b,h,hv⟩
    obtain ⟨r,hr,hk,he,_⟩ := (show Legal D k (n + p) a b from h)
    have shorten (a b : ℕ) (ha : s + p ≤ a) (hh : Legal D k (n + p) a b)
        (hv : stripValue D k a ^^^ stripValue D k b = v) :
        ∃ a b, Legal D k n a b ∧ stripValue D k a ^^^ stripValue D k b = v := by
      obtain ⟨u,hu,_,huv,_⟩ := (show Legal D k (n + p) a b from hh)
      obtain ⟨t, ht⟩ : ∃ t, a = t + p := ⟨a - p,by omega⟩
      subst a; refine ⟨t,b,unshift hh (by omega),?_⟩
      rwa [ih t (by omega) (by omega)] at hv
    by_cases ha : s + p ≤ a
    · exact shorten a b ha h hv
    · exact shorten b a (by omega) (swap h) (by rwa [Nat.xor_comm])
  · rintro ⟨a,b,h,hv⟩; obtain ⟨r,hr,hk,he,_⟩ := (show Legal D k n a b from h)
    have extend' (a b : ℕ) (ha : s ≤ a) (hh : Legal D k n a b)
        (hv : stripValue D k a ^^^ stripValue D k b = v) :
        ∃ a b, Legal D k (n + p) a b ∧ stripValue D k a ^^^ stripValue D k b = v := by
      obtain ⟨u,hu,_,huv,_⟩ := (show Legal D k n a b from hh)
      exact ⟨a + p,b,shift hh (by omega),by rwa [ih a (by omega) ha]⟩
    by_cases ha : s ≤ a
    · exact extend' a b ha h hv
    · exact extend' b a (by omega) (swap h) (by rwa [Nat.xor_comm])

end MathlibExt.GameTheory.OctalPeriodicity
