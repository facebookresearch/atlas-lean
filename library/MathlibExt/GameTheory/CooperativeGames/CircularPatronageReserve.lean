/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Single-patron backup for an even ring of sites -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CircularPatronageReserve

/-- **Site budgets from a circular schedule of shared patron grants.** At position $i$
one site is backed by the two local grants, and its neighbor by the local first
grant and the next second grant. Positions run from zero through $n$; the successor
of $n$ is zero. A patron's quoted grant is available at either site it backs. The
ordered pair contains site budgets, not a promise to pay both copies into one pool.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares separate
and joint resources. The circular patron commitments are specified here. -/
def sites (n : ℕ) (f g : ℕ → ℝ) (i : ℕ) := (f i + g i, f i + g (if i=n then 0 else i + 1))

/-- **Two patrons certify the best single-loss reserve on a ring.** Start with positive
grant offers in each of the two alternating classes at positions zero through $n$.
Keep every site's two-patron total unchanged and permit nonnegative replacement
offers. The protection level is a fraction of the original site total that remains
if either one of its patrons is unavailable. Weight each patron by the larger of its
two sites' original totals. Choose a first-class and a second-class patron minimizing
their combined original grants divided by their combined weights over all such pairs.
That ratio is the greatest common protected fraction. Only one replacement schedule
on the ring attains it: add the same amount to all first-class offers and subtract it
from all second-class offers. Both selected patrons bind even when the minimizing
pair is not unique. There is no claim about simultaneous losses at multiple sites.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns available
joint value. The single-loss guarantee under unchanged commitments is established here. -/
theorem reserve (n : ℕ) (f g : ℕ → ℝ) (pos : ∀ i ≤ n, 0 < f i ∧ 0 < g i) :
    let a := fun i => (sites n f g i).1; let b := fun i => (sites n f g i).2
    let prev := fun i : ℕ => if i=0 then n else i - 1
    let next := fun i : ℕ => if i=n then 0 else i + 1
    let w := fun i => max (a i) (b i); let v := fun i => max (a i) (b (prev i))
    let q := fun i j => (f i + g j) / (w i + v j)
    let ok := fun (F G : ℕ → ℝ) (r : ℝ) => ∀ i≤n, sites n F G i=sites n f g i ∧
      0≤F i ∧ 0≤G i ∧ r * a i≤F i ∧ r * a i≤G i ∧ r * b i≤F i ∧ r * b i≤G (next i)
    ∀ h≤n,∀ k≤n, (∀ i≤n,∀ j≤n, q h k≤q i j) →
      let r := q h k; let t := r * w h - f h
      (∀ z : ℝ, (∃ F G, ok F G z) ↔ z≤r) ∧ ∀ F G, ok F G r ↔
        ∀ i≤n, F i=f i + t ∧ G i=g i - t := by
  intro a b prev next w v q ok h hh k hk min r t
  have nx i (hi : i≤n) : next i≤n := by dsimp [next]; split <;> omega
  have pv i (hi : i≤n) : prev i≤n := by dsimp [prev]; split <;> omega
  have np i (hi : i≤n) : next (prev i)=i := by dsimp [next, prev]; split_ifs <;> omega
  have pn i (_hi : i≤n) : prev (next i)=i := by
    by_cases e : i=n
    · simp [next, prev, e]
    · simp [next, prev, e]
  have ap i (hi : i≤n) : 0<a i := add_pos (pos i hi).1 (pos i hi).2
  have bp i (hi : i≤n) : 0<b i := add_pos (pos i hi).1 (pos _ (nx i hi)).2
  have wp i (hi : i≤n) : 0<w i := (ap i hi).trans_le (le_max_left ..)
  have vp i (hi : i≤n) : 0<v i := (ap i hi).trans_le (le_max_left ..)
  have rp : 0<r := div_pos (add_pos (pos h hh).1 (pos k hk).2) (add_pos (wp h hh) (vp k hk))
  have eq : r * (w h + v k)=f h + g k := div_mul_cancel₀ _ (add_pos (wp h hh) (vp k hk)).ne'
  have limit i hi j hj : r * (w i + v j)≤f i + g j := (le_div_iff₀ (add_pos (wp i hi) (vp j hj))).1
    (min i hi j hj)
  have shift F G z (law : ok F G z) : ∀ i≤n, F i=f i + (F 0 - f 0) ∧ G i=g i - (F 0 - f 0) := by
    intro i hi
    have inv j (hj : j≤n) : F j=f j + (F 0 - f 0) := by
      induction j with
      | zero => ring
      | succ j ih =>
        have u := congrArg Prod.snd (law j (by omega)).1
        have y := congrArg Prod.fst (law (j + 1) hj).1
        dsimp [sites] at u y; simp only [show j≠n by omega,↓reduceIte] at u
        linarith only [u, y, ih (by omega)]
    have p := congrArg Prod.fst (law i hi).1; dsimp [sites] at p
    exact ⟨inv i hi, by linarith only [p, inv i hi]⟩
  have demand F G z (law : ok F G z) (nn : 0≤z) i (hi : i≤n) : z * w i≤F i ∧ z * v i≤G i := by
    have u := (law i hi).2.2.2; have y := (law _ (pv i hi)).2.2.2.2.2.2; rw [np i hi] at y
    dsimp [w, v]; rw [mul_max_of_nonneg _ _ nn, mul_max_of_nonneg _ _ nn]
    exact ⟨max_le u.1 u.2.2.1, max_le u.2.1 y⟩
  have attain F G (s : ∀ i≤n, F i=f i + t ∧ G i=g i - t) : ok F G r := by
    intro i hi; have l : r * w i≤F i := by
      rw [(s i hi).1]; dsimp [t]; nlinarith only [limit i hi k hk, eq]
    have u j (hj : j≤n) : r * v j≤G j := by
      rw [(s j hj).2]; dsimp [t]; nlinarith only [limit h hh j hj]
    have totals : sites n F G i=sites n f g i := by
      change (F i + G i, F i + G (next i))=(_, _); rw [(s i hi).1, (s i hi).2, (s _ (nx i hi)).2]
      apply Prod.ext <;> dsimp <;> ring
    have mul {x y : ℝ} (e : x≤y) := mul_le_mul_of_nonneg_left e rp.le
    refine ⟨totals, (mul_nonneg rp.le (wp i hi).le).trans l,
      (mul_nonneg rp.le (vp i hi).le).trans (u i hi),
      (mul (le_max_left ..)).trans l, (mul (le_max_left ..)).trans (u i hi),
      (mul (le_max_right ..)).trans l, ?_⟩
    have z := (mul (le_max_right (a (next i)) (b (prev (next i))))).trans (u _ (nx i hi))
    rwa [pn i hi] at z
  constructor
  · intro z; constructor
    · rintro ⟨F, G, law⟩; by_contra no
      have gt := lt_of_not_ge no; have nn := rp.le.trans gt.le; have sh := shift F G z law
      have lo := (demand F G z law nn h hh).1; have up := (demand F G z law nn k hk).2
      have strict := mul_lt_mul_of_pos_right gt (add_pos (wp h hh) (vp k hk))
      nlinarith only [strict, eq, lo, up, (sh h hh).1, (sh k hk).2]
    · intro le; let F := fun i => f i + t; let G := fun i => g i - t
      have good := attain F G (fun _ _ => ⟨rfl, rfl⟩); refine ⟨F, G, ?_⟩
      intro i hi; have ⟨e, l, u, x, y, vv, ww⟩ := good i hi
      have m := mul_le_mul_of_nonneg_right le (ap i hi).le
      have p := mul_le_mul_of_nonneg_right le (bp i hi).le
      exact ⟨e, l, u, m.trans x, m.trans y, p.trans vv, p.trans ww⟩
  · intro F G; refine ⟨?_, attain F G⟩
    intro law i hi; have sh := shift F G r law
    have lo := (demand F G r law rp.le h hh).1; have up := (demand F G r law rp.le k hk).2
    have fixed : F 0 - f 0=t := by dsimp [t]; nlinarith only [eq, lo, up, (sh h hh).1, (sh k hk).2]
    simpa only [fixed] using sh i hi

end MathlibExt.GameTheory.CircularPatronageReserve
