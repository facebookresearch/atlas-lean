/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.BoundedMoment
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset

private abbrev perms (m : Multiset ℕ) := ∏ u ∈ m.toFinset, (m.count u).factorial
private abbrev internalPerms (m : Multiset ℕ) := (m.map Nat.factorial).prod
private abbrev pairs (m : Multiset ℕ) := (m.map (fun u => u.choose 2)).sum
private abbrev marks (l r : Multiset ℕ) :=
  ∏ u ∈ (l + r).toFinset, ((l + r).count u).choose (l.count u)

private theorem perms_extend (m : Multiset ℕ) (S : Finset ℕ) (h : m.toFinset ⊆ S) :
    perms m = ∏ u ∈ S, (m.count u).factorial :=
  prod_subset h fun u _ hu => by simp [Multiset.count_eq_zero_of_notMem (by simpa using hu)]

private theorem perms_add (l r : Multiset ℕ) : perms (l + r) = marks l r * perms l * perms r := by
  let S := (l + r).toFinset
  have hl : l.toFinset ⊆ S := fun _ hu => by
    simpa [S] using Or.inl (b := _ ∈ r) (Multiset.mem_toFinset.mp hu)
  have hr : r.toFinset ⊆ S := fun _ hu => by
    simpa [S] using Or.inr (a := _ ∈ l) (Multiset.mem_toFinset.mp hu)
  rw [perms_extend l S hl, perms_extend r S hr]
  change (∏ u ∈ S, ((l + r).count u).factorial) =
    (∏ u ∈ S, ((l + r).count u).choose (l.count u)) * _ * _
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun u _ => ?_
  simp only [Multiset.count_add]
  simpa using (Nat.choose_mul_factorial_mul_factorial
    (Nat.le_add_right (l.count u) (r.count u))).symm

private theorem internal_pos (m : Multiset ℕ) : 0 < internalPerms m := by
  induction m using Multiset.induction_on with
  | empty => decide
  | cons a m ih =>
    simpa only [internalPerms, Multiset.map_cons, Multiset.prod_cons] using
      (Nat.mul_pos a.factorial_pos ih)

private theorem mul_law {m : Multiset ℕ} {n : ℕ} (h : 0 ∉ m) (hfit : m.sum ≤ n) :
    profileMean n m * ((internalPerms m : ℝ) * (perms m : ℝ) *
      ((n - m.sum).factorial : ℝ) * (2 : ℝ) ^ pairs m) = n.factorial := by
  let s : Finset (Fin n) := univ
  have hs : s.card = n := by simp [s]
  have he := mean_profile_count s m h (by simpa only [hs] using hfit)
  rw [hs, Nat.cast_mul] at he
  change profileMean n m = _ at he
  apply (div_eq_iff ?_).mp he.symm |>.symm
  have hI := internal_pos m
  have hP : 0 < perms m := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  positivity

/-- **Marking unordered color classes.** Let $l,r$ be multisets of positive class sizes with
$\sum l+\sum r\le n$. Let $M(n,m)$ be the expected number of systems of disjoint independent
blocks of profile $m$ in the uniform graph on $n$ vertices, allowing unused vertices. If $l_u$
and $r_u$ denote the multiplicities of size $u$, then
$M(n,l)M(n-\sum l,r)=M(n,l+r)\prod_{u:l_u+r_u>0}\binom{l_u+r_u}{l_u}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The finite binomial factor here accounts for repeated sizes.
The marking factor counts choices among equal-sized classes. -/
public theorem profileMean_marking (n : ℕ) (l r : Multiset ℕ) (hl : 0 ∉ l) (hr : 0 ∉ r)
    (hfit : l.sum + r.sum ≤ n) : profileMean n l * profileMean (n - l.sum) r =
      (∏ u ∈ (l + r).toFinset, ((l + r).count u).choose (l.count u) : ℕ) *
        profileMean n (l + r) := by
  have hm : 0 ∉ l + r := by simp [hl, hr]
  have hL := mul_law (n := n) hl (by omega)
  have hR := mul_law (n := n - l.sum) hr (by omega)
  have hF := mul_law (n := n) hm (by simpa using hfit)
  rw [Multiset.sum_add, perms_add] at hF
  have hi : internalPerms (l + r) = internalPerms l * internalPerms r := by simp [internalPerms]
  have hp : pairs (l + r) = pairs l + pairs r := by simp [pairs]
  rw [hi, hp, pow_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hF
  rw [Nat.sub_sub] at hR
  let D := (internalPerms l : ℝ) * perms l * 2 ^ pairs l *
    ((internalPerms r : ℝ) * perms r * 2 ^ pairs r * (n - (l.sum + r.sum)).factorial)
  have hd : 0 < D := by
    have hpp (m : Multiset ℕ) : 0 < perms m := Finset.prod_pos fun _ _ => Nat.factorial_pos _
    dsimp only [D]; positivity [internal_pos l, internal_pos r, hpp l, hpp r]
  apply (mul_left_inj' hd.ne').mp
  dsimp only [D]
  linear_combination hL +
    (profileMean n l * ((internalPerms l : ℝ) * perms l * 2 ^ pairs l)) * hR - hF

end SimpleGraph.BoundedColoring
