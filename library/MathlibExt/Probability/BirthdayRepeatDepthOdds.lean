/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# How the first repeated label changes with depth

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §6.2, p. 180. Vadhan uses a collision between two independent draws. Here
the collision follows a prefix of distinct labels and only its length is observed.
-/

@[expose] public section
namespace MathlibExt.Probability.BirthdayRepeatDepthOdds

/-- **Unordered distinct-prefix weight at a given cardinality.**
For labelled positive masses in a list, sum the products over selections of exactly the
specified number of entries. Repeated mass values still refer to distinct slots; negative
indices and indices larger than the list length give zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §6.2, p. 180. Vadhan counts coincidences of independent draws.
These finite weights restrict the initial draws to distinct slots. -/
noncomputable def layer : List ℝ → ℤ → ℝ
  | [], j => if j = 0 then 1 else 0
  | v :: s, j => layer s j + v * layer s (j - 1)

/-- **Weight of a first repeat at a specified depth and distinguished label.**
Give two named labels positive masses $a,b$ and list the other positive masses in $s$.
After $k+1$ distinct draws, the next repeats the label of mass $a$. Its weight below
omits the common $(k+1)!$ orders of the distinct prefix. Each prefix contains $a$;
the other $k$ entries are chosen without duplicating labels. Swap $a,b$ for the rival
weight. Normalizing all label masses is unnecessary for comparing at the same depth.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §6.2, p. 180. Vadhan measures coincidences of independent draws.
This weight additionally excludes any earlier repeat and pools over the unobserved labels of the
prefix. -/
noncomputable def weight (s : List ℝ) (a b : ℝ) (k : ℕ) :=
  a^2 * (layer s k + b * layer s ((k : ℤ) - 1))

private theorem profile (s : List ℝ) (pos : ∀ v ∈ s, 0 < v) :
    let e := layer s
    (∀ i, 0 ≤ e i) ∧ (∀ i j : ℤ, i ≤ j → e (i-1)*e (j+1) ≤ e i*e j) ∧
    ∀ i : ℤ, 0 ≤ i → i ≤ s.length → e (i-1)*e (i+1) < e i*e i := by
  induction s with
  | nil =>
    refine ⟨fun i ↦ by simp only [layer]; split <;> norm_num,?_,?_⟩
    · intro i j ij; simp only [layer]; split_ifs <;> norm_num <;> omega
    · intro i lo hi; have z : i=0 := by simpa using le_antisymm hi lo
      subst i; norm_num [layer]
  | cons v s ih =>
    have pv := pos v (by simp)
    obtain ⟨non,ord,str⟩ := ih (fun t ht ↦ pos t (List.mem_cons_of_mem _ ht))
    let e := layer s
    have mix (i j : ℤ) (ij : i≤j) : e (i-2)*e (j+1)≤e i*e (j-1) := by
      have u := ord (i-1) j (by omega); rw [show i-1-1=i-2 by omega] at u
      change e (i-2)*e (j+1)≤e (i-1)*e j at u
      rcases lt_or_eq_of_le ij with l|rfl
      · have h := ord i (j-1) (by omega); simpa using u.trans (by simpa using h)
      · simpa [mul_comm] using u
    have step (i j : ℤ) (ij : i≤j) := ord (i-1) (j-1) (by omega)
    have proof (i j : ℤ) :
        layer (v::s) i*layer (v::s) j - layer (v::s) (i-1)*layer (v::s) (j+1) =
        (e i*e j-e (i-1)*e (j+1)) + v*(e i*e (j-1)-e (i-2)*e (j+1)) +
          v^2*(e (i-1)*e (j-1)-e (i-2)*e j) := by
      dsimp only [layer,e]; rw [show i-1-1=i-2 by omega,add_sub_cancel_right]; ring
    refine ⟨fun i ↦ add_nonneg (non _) (mul_nonneg pv.le (non _)),?_,?_⟩
    · intro i j ij; have u := step i j ij
      rw [show i-1-1=i-2 by omega, sub_add_cancel] at u
      change e (i-2)*e j≤e (i-1)*e (j-1) at u
      apply sub_nonneg.mp; rw [proof i j]
      exact add_nonneg (add_nonneg (sub_nonneg.mpr (ord i j ij))
        (mul_nonneg pv.le (sub_nonneg.mpr (mix i j ij)))) (mul_nonneg (sq_nonneg _)
            (sub_nonneg.mpr u))
    · intro i lo hi; have u := step i i le_rfl
      rw [show i-1-1=i-2 by omega, sub_add_cancel] at u
      change e (i-2)*e i≤e (i-1)*e (i-1) at u
      have middle := mul_nonneg pv.le (sub_nonneg.mpr (mix i i le_rfl))
      apply sub_pos.mp; rw [proof i i]
      by_cases bound : i≤s.length
      · have h := sub_pos.mpr (str i lo bound)
        linarith only [h,middle,mul_nonneg (sq_nonneg v) (sub_nonneg.mpr u)]
      · simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hi
        have h := str (i-1) (by omega) (by omega)
        rw [show i-1-1=i-2 by omega,sub_add_cancel] at h
        change e (i-2)*e i<e (i-1)*e (i-1) at h
        linarith only [sub_nonneg.mpr (ord i i le_rfl),middle,mul_pos (sq_pos_of_pos pv)
            (sub_pos.mpr h)]

/-- **Waiting longer strictly reduces the heavier label's first-repeat odds.**
Take two distinguished masses $a>b>0$ and any finite list of other positive masses.
At consecutive depths $k,k+1$ with $0≤k≤|s|$, the odds for the first repeat to be
$a$ rather than $b$ strictly decrease. The statement cross-multiplies the weights,
so any common ordering or normalization factor at a given depth cancels. Initially
the odds are $(a/b)^2$; at the final possible depth they are $a/b$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §6.2, p. 180. Vadhan discusses collisions for independent
samples. This strict likelihood comparison concerns the identity of a first repeat conditional on
its depth alone. -/
theorem depth (s : List ℝ) (a b : ℝ) (pos : ∀ v ∈ s, 0 < v) (pb : 0 < b) (ab : b < a) :
    (∀ k ≤ s.length, weight s a b (k+1) * weight s b a k <
      weight s a b k * weight s b a (k+1)) ∧
      weight s a b 0 * b^2 = weight s b a 0 * a^2 ∧
      weight s a b (s.length+1) * b = weight s b a (s.length+1) * a := by
  have outside (t : List ℝ) (j : ℤ) (h : j<0 ∨ (t.length:ℤ)<j) : layer t j=0 := by
    induction t generalizing j with
    | nil => have ne : j≠0 := by simp only [List.length_nil,Nat.cast_zero] at h; omega
             simp [layer,ne]
    | cons v t ih => simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at h
                     rw [layer,ih j (by omega),ih (j-1) (by omega)]; ring
  refine ⟨?_,?_,?_⟩
  · intro k hk
    have l := (profile s pos).2.2 (k:ℤ) (by positivity) (by exact_mod_cast hk)
    let A := layer s (k:ℤ); let B := layer s ((k:ℤ)-1); let C := layer s ((k:ℤ)+1)
    have strict : 0 < a^2*b^2*(a-b)*(A*A-B*C) :=
      mul_pos (mul_pos (mul_pos (sq_pos_of_pos (pb.trans ab)) (sq_pos_of_pos pb)) (sub_pos.mpr ab))
        (sub_pos.mpr l)
    dsimp [weight]; simp only [add_sub_cancel_right]; dsimp [A,B,C] at strict
    nlinarith only [strict]
  · simp [weight,outside s (-1) (Or.inl (by norm_num))]; ring
  · have h := outside s ((s.length:ℤ)+1) (Or.inr (by omega)); simp [weight,h]; ring

end MathlibExt.Probability.BirthdayRepeatDepthOdds
