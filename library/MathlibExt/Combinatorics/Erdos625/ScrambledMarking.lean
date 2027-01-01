/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.MultiplicitySum
public import MathlibExt.Combinatorics.Erdos625.NearComplete
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real

private abbrev pairs (l : Multiset ℕ) := (l.map (fun u => u.choose 2)).sum
private abbrev internal (l : Multiset ℕ) := (l.map Nat.factorial).prod
private abbrev sym (l : Multiset ℕ) := ∏ u ∈ l.toFinset, (l.count u).factorial
private abbrev draws (n : ℕ) (l : Multiset ℕ) := (l.map (fun u => n.descFactorial u)).prod
private noncomputable abbrev means (n : ℕ) (l : Multiset ℕ) := (l.map (setMean n)).prod
private noncomputable abbrev den (l : Multiset ℕ) : ℝ := internal l * (2 : ℝ) ^ pairs l

private theorem den_pos (l : Multiset ℕ) : 0 < den l := by
  have h : 0 < internal l := Multiset.prod_pos fun x hx => by
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx; exact Nat.factorial_pos _
  exact mul_pos (Nat.cast_pos.mpr h) (by positivity)

private theorem ordinary {n : ℕ} {l : Multiset ℕ} (h0 : 0 ∉ l) (hs : l.sum ≤ n) :
    profileMean n l * sym l * den l = n.descFactorial l.sum := by
  have h := mean_profile_count (univ : Finset (Fin n)) l h0 (by simpa using hs)
  simp only [card_univ, Fintype.card_fin, Nat.cast_mul] at h
  change profileMean n l = n.factorial /
    ((internal l : ℝ) * sym l * (n - l.sum).factorial * 2 ^ pairs l) at h
  rw [h, ← Nat.factorial_mul_descFactorial hs, Nat.cast_mul]
  have hI : 0 < (internal l : ℝ) := pos_of_mul_pos_left (den_pos l) (by positivity)
  have hJ : 0 < (sym l : ℝ) := Nat.cast_pos.mpr (prod_pos fun _ _ => Nat.factorial_pos _)
  dsimp only [den]; field_simp

private theorem mean_draws (n : ℕ) (l : Multiset ℕ) : means n l * den l = draws n l := by
  induction l using Multiset.induction_on with
  | empty => simp [means, den, internal, pairs, draws]
  | cons u l ih =>
    have hu : setMean n u * ((u.factorial : ℝ) * 2 ^ u.choose 2) = n.descFactorial u := by
      rw [setMean, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]; field_simp
    simp only [means, den, pairs, internal, draws, Multiset.map_cons, Multiset.prod_cons,
      Multiset.sum_cons, Nat.cast_mul, pow_add] at ih ⊢
    linear_combination ((u.factorial : ℝ) * 2 ^ u.choose 2 * setMean n u) * ih +
      ((l.map (fun t => n.descFactorial t)).prod : ℝ) * hu

/-- **Geometric lower bound for an ordinary partial-profile mean.** Suppose $l$ is a multiset
of positive sizes, $v=\sum l\le n$, and $0\le p$ with $pn\le n-v$. With
$\mu_u=\binom nu2^{-\binom u2}$, the ordinary mean satisfies
$M(n,l)\prod_u l_u!\ge p^v\prod_{u\in l}\mu_u$, counting sizes in the last product with
multiplicity. The loss $p^v$ accounts for sampling disjoint blocks without replacement.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.5–3.6)][heckelPanagiotou2024],
for small partial profiles of ordinary colorings.
The marking and disjointness estimates in the displayed form are derived here. -/
public theorem partial_profile_geometric_lower {n : ℕ} (l : Multiset ℕ) (h0 : 0 ∉ l)
    (hs : l.sum ≤ n) {p : ℝ} (hp : 0 ≤ p) (hpn : p * n ≤ n - (l.sum : ℝ)) :
    p ^ l.sum * (l.map (setMean n)).prod ≤
      profileMean n l * ∏ u ∈ l.toFinset, ((l.count u).factorial : ℝ) := by
  have hd : draws n l ≤ n ^ l.sum := by
    apply (Multiset.prod_map_le_prod_map _ (fun u => n ^ u)
      (fun u _ => Nat.descFactorial_le_pow n u)).trans_eq
    clear h0 hs hpn
    induction l using Multiset.induction_on with
    | empty => simp
    | cons u l ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add, ih]
  have h₁ := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hd) (pow_nonneg hp l.sum)
  rw [Nat.cast_pow, ← mul_pow] at h₁
  have hbase : p * n ≤ ((n + 1 - l.sum : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : l.sum ≤ n + 1), Nat.cast_add, Nat.cast_one]; linarith
  have h₂ := pow_le_pow_left₀ (mul_nonneg hp (Nat.cast_nonneg n)) hbase l.sum
  have h₃ : (((n + 1 - l.sum : ℕ) : ℝ)^l.sum) ≤ n.descFactorial l.sum := by
    exact_mod_cast Nat.pow_sub_le_descFactorial n l.sum
  rw [← Nat.cast_prod]
  apply le_of_mul_le_mul_right _ (den_pos l)
  rw [mul_assoc, mean_draws, ordinary h0 hs]; exact (h₁.trans h₂).trans h₃

private noncomputable abbrev rate (n : ℕ) (m : Multiset ℕ) (u : ℕ) :=
  (m.count u : ℝ) ^ 2 / setMean n u
private noncomputable abbrev cost (n : ℕ) (m l : Multiset ℕ) :=
  ∏ u ∈ m.toFinset, rate n m u ^ l.count u / ((l.count u).factorial : ℝ)

private theorem costs_nonneg (n : ℕ) (m l : Multiset ℕ) : 0 ≤ cost n m l := by
  apply prod_nonneg; intro u hu; simp only [rate, setMean]; positivity

private theorem one_mark {μ : ℝ} (hμ : 0 < μ) (k t : ℕ) :
    (k.choose t : ℝ) ^ 2 * t.factorial ≤ (((k : ℝ) ^ 2 / μ) ^ t / t.factorial) * μ ^ t := by
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.choose_le_pow_div (α := ℝ) t k) 2) (Nat.cast_nonneg _)).trans_eq
  have ht : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr t.factorial_pos
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm t 2]
  field_simp

private theorem compare_marks {n : ℕ} (l r : Multiset ℕ) (hfit : (l + r).sum ≤ n) :
    (profileMarkings l r : ℝ) ^ 2 * sym l ≤ cost n (l + r) l * means n l := by
  let m := l + r
  let T := m.toFinset
  have hsub : l.toFinset ⊆ T := fun u hu =>
    Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hu)))
  have hpos u (hu : u ∈ T) : 0 < setMean n u := by
    have hle := (Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp hu)).trans hfit
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos hle)) (by positivity)
  have hprod := Finset.prod_le_prod₀ (s := T)
    (fun u _ => by positivity : ∀ u ∈ T, 0 ≤ ((m.count u).choose (l.count u) : ℝ) ^ 2 *
      (l.count u).factorial) (fun u hu => one_mark (hpos _ hu) (m.count u) (l.count u))
  have hj : sym l = ∏ u ∈ T, (l.count u).factorial :=
    prod_subset hsub fun u _ hu => by simp [Multiset.count_eq_zero_of_notMem (by simpa using hu)]
  have he : means n l = ∏ u ∈ T, setMean n u ^ l.count u := by
    rw [means, prod_multiset_map_count]
    exact prod_subset hsub fun u _ hu => by
      simp [Multiset.count_eq_zero_of_notMem (by simpa using hu)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
    ← Nat.cast_prod, ← Nat.cast_prod, ← hj, ← he] at hprod
  exact hprod

private theorem geometric_retention {n a : ℕ} (l : Multiset ℕ) (h0 : 0 ∉ l)
    (hn : 0 < n) (hs : l.sum ≤ n) (ha : ∀ u ∈ l, u ≤ a) (hsmall : 2 * a * l.sum ≤ n) :
    means n l ≤ (2 : ℝ) ^ l.card * profileMean n l * sym l := by
  let p := 1 - (l.sum : ℝ) / n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 ≤ p := sub_nonneg.mpr ((div_le_one hn').mpr (Nat.cast_le.mpr hs))
  have hnp : p * n = n - (l.sum : ℝ) := by dsimp only [p]; field_simp
  have h := partial_profile_geometric_lower l h0 hs hp hnp.le
  rw [← Nat.cast_prod] at h
  have one (u : ℕ) (hu : u ∈ l) : 1 ≤ 2 * p ^ u := by
    have hb := one_add_mul_le_pow (a := -((l.sum : ℝ) / n)) (by dsimp only [p] at hp; linarith) u
    change 1 + (u : ℝ) * (-(l.sum / (n : ℝ))) ≤ p ^ u at hb
    have h' : (2 : ℝ) * u * l.sum ≤ n := by
      exact_mod_cast (Nat.mul_le_mul_right l.sum (Nat.mul_le_mul_left 2 (ha u hu))).trans hsmall
    have hhalf : (u : ℝ) * (l.sum / (n : ℝ)) ≤ 1/2 := by
      rw [← mul_div_assoc, div_le_iff₀ hn']; linarith only [h']
    linarith only [hb, hhalf]
  have all (s : Multiset ℕ) (ht : ∀ u ∈ s, 1 ≤ 2 * p ^ u) : 1 ≤ (2 : ℝ)^s.card * p^s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons u s ih =>
      have he := one_le_mul_of_one_le_of_one_le (ht u (Multiset.mem_cons_self ..))
        (ih (fun v hv => ht v (Multiset.mem_cons_of_mem hv)))
      simpa only [Multiset.card_cons, Multiset.sum_cons, pow_succ, pow_add, mul_assoc,
        mul_comm, mul_left_comm] using he
  have hmu : 0 ≤ means n l := Multiset.prod_nonneg fun x hx => by
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx; unfold setMean; positivity
  calc
    _ ≤ ((2 : ℝ)^l.card * p^l.sum) * means n l := le_mul_of_one_le_left hmu (all l one)
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ)^l.card)

/-- **Oriented common coefficient in the dilute range.** Split a size profile into $l+r=m$,
where the common sizes are positive and bounded by $a$, $\sum m\le n$, and $n>0$. If
$2a\sum l\le n$, the common coefficient $B(l,r)^2/(2^{|l|}M(n,l))$ is at most
$\prod_{u\in\operatorname{supp}m}(m_u^2/\mu_u)^{l_u}/l_u!$. The orientation factor pays for
sampling the common blocks without replacement; there is no extra constant per block.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.5–3.6)][heckelPanagiotou2024],
for small partial profiles of ordinary colorings.
The marking and disjointness estimates in the displayed form are derived here. -/
public theorem dilute_common_coefficient {n a : ℕ} (l r : Multiset ℕ) (hn : 0 < n)
    (hfit : (l + r).sum ≤ n) (h0 : 0 ∉ l) (ha : ∀ u ∈ l, u ≤ a) (hv : 2 * a * l.sum ≤ n) :
    (profileMarkings l r : ℝ) ^ 2 / (2 ^ l.card * profileMean n l) ≤
      ∏ u ∈ (l + r).toFinset, (((l + r).count u : ℝ)^2 / setMean n u)^l.count u /
        (l.count u).factorial := by
  have hs : l.sum ≤ n := by rw [Multiset.sum_add] at hfit; omega
  have hJ : (0 : ℝ) < sym l := Nat.cast_pos.mpr (prod_pos fun _ _ => Nat.factorial_pos _)
  have hF : 0 < profileMean n l := by
    have he := ordinary h0 hs
    have hpos : 0 < profileMean n l * sym l * den l := he ▸
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hs)
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hpos (den_pos l).le) hJ.le
  apply (div_le_iff₀ (mul_pos (by positivity) hF)).mpr
  apply le_of_mul_le_mul_right _ hJ
  apply (compare_marks l r hfit).trans
  have h := geometric_retention l h0 hn hs ha hv
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (costs_nonneg n (l + r) l)

/-- **Sum of the dilute common-profile coefficients.** Let $m$ be a positive size profile of
total mass at most $n>0$, with class sizes at most $a$. For any finite collection $L$ of distinct
subprofiles $l\le m$ with $2a\sum l\le n$, the sum of $B(l,m-l)^2/(2^{|l|}M(n,l))$ over
$l\in L$ is at most $\exp(\sum_{u\in\operatorname{supp}m}m_u^2/\mu_u)$. This sums the factors
from the common blocks, not the residual overlap weights.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.5–3.6)][heckelPanagiotou2024],
for small partial profiles of ordinary colorings.
The marking and disjointness estimates in the displayed form are derived here. -/
public theorem dilute_common_sum {n a : ℕ} (m : Multiset ℕ) (L : Finset (Multiset ℕ))
    (hn : 0 < n) (hf : m.sum ≤ n) (h0 : 0 ∉ m) (ha : ∀ u ∈ m, u ≤ a)
    (hL : ∀ l ∈ L, l ≤ m ∧ 2 * a * l.sum ≤ n) :
    (∑ l ∈ L, (profileMarkings l (m - l) : ℝ) ^ 2 / (2 ^ l.card * profileMean n l)) ≤
      exp (∑ u ∈ m.toFinset, (m.count u : ℝ) ^ 2 / setMean n u) := by
  have one (l : Multiset ℕ) (hl : l ∈ L) :
      (profileMarkings l (m - l) : ℝ) ^ 2 / (2 ^ l.card * profileMean n l) ≤ cost n m l := by
    obtain ⟨hle, hsmall⟩ := hL l hl
    have he := add_tsub_cancel_of_le hle
    have hfit : (l + (m - l)).sum ≤ n := by rw [he]; exact hf
    have h := dilute_common_coefficient l (m - l) hn hfit
      (fun hz => h0 (Multiset.mem_of_le hle hz))
      (fun u hu => ha _ (Multiset.mem_of_le hle hu)) hsmall
    rw [he] at h; exact h
  apply (sum_le_sum one).trans
  exact sum_multiplicity_weights m.toFinset L (rate n m)
    (fun u _ => by unfold rate setMean; positivity) (fun l hl u hu =>
      Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hL l hl).1 (Multiset.mem_toFinset.mp hu)))

/-- **Exponentially tilted common-block bound.** Let $m=l+r$ be a feasible profile on $n$
vertices, with positive common sizes, and let $v=\sum l$. If $e^{-d}n\le n-v$, then for any
real $q$ the product $e^{(q-d)v}B(l,r)^2$ is at most
$M(n,l)\exp(\sum_{u\in\operatorname{supp}m}(m_u^2/\mu_u)e^{qu})$. This estimate preserves
the dependence on the volume of the common subprofile.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.5–3.6)][heckelPanagiotou2024],
for small partial profiles of ordinary colorings.
The marking and disjointness estimates in the displayed form are derived here. -/
public theorem tilted_common_bound {n : ℕ} (l r : Multiset ℕ) (h0 : 0 ∉ l) (hfit : (l + r).sum ≤ n)
    (d q : ℝ) (hp : exp (-d) * n ≤ n - (l.sum : ℝ)) :
    exp ((q - d) * l.sum) * (profileMarkings l r : ℝ) ^ 2 ≤
      profileMean n l * exp (∑ u ∈ (l + r).toFinset,
        (((l + r).count u : ℝ) ^ 2 / setMean n u) * exp (q * u)) := by
  let m := l + r
  let T := m.toFinset
  let z (u : ℕ) := rate n m u * exp (q * u)
  let v := (l.sum : ℝ)
  have hsub : l.toFinset ⊆ T := fun u hu =>
    Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hu)))
  have hpo := sum_multiplicity_weights T {l} z
    (fun u _ => by dsimp [z, rate, setMean]; positivity)
    (fun h hh => (mem_singleton.mp hh : h = l) ▸ hsub)
  rw [sum_singleton] at hpo
  have he : (∏ u ∈ T, exp (q * u) ^ l.count u) = exp (q*v) := by
    have hvol := sum_multiset_map_count l id
    simp only [Multiset.map_id', id_eq, nsmul_eq_mul, Nat.cast_id] at hvol
    have hvol' : (∑ u ∈ T, l.count u * u) = l.sum := (sum_subset hsub (fun u _ hu => by
      simp [Multiset.count_eq_zero_of_notMem (by simpa using hu)])).symm.trans hvol.symm
    simp_rw [← exp_nat_mul]; rw [← exp_sum]; apply congrArg exp
    calc
      _ = ∑ u ∈ T, q * ((l.count u * u : ℕ) : ℝ) := sum_congr rfl fun u _ => by push_cast; ring
      _ = _ := by rw [← mul_sum, ← Nat.cast_sum, hvol']
  have hpoint : cost n m l * exp (q*v) ≤ exp (∑ u ∈ T, z u) := by
    rw [← he, cost, ← prod_mul_distrib]; apply le_of_eq_of_le _ hpo
    refine prod_congr rfl fun u _ => ?_; dsimp only [z]; rw [mul_pow]; ring
  have hs : l.sum ≤ n := by rw [Multiset.sum_add] at hfit; omega
  have hgeom := partial_profile_geometric_lower l h0 hs (exp_pos (-d)).le hp
  rw [← Nat.cast_prod, ← exp_nat_mul] at hgeom
  have hj : (0 : ℝ) < sym l := Nat.cast_pos.mpr (prod_pos fun _ _ => Nat.factorial_pos _)
  have hpos : 0 ≤ profileMean n l := by unfold profileMean profileMeanOn; positivity
  have h₁ := mul_le_mul_of_nonneg_left (compare_marks l r hfit) (exp_pos (-d * v)).le
  have h₂ := mul_le_mul_of_nonneg_left hgeom (costs_nonneg n m l)
  have hlow : exp (-d*v) * (profileMarkings l r : ℝ)^2 ≤ profileMean n l * cost n m l := by
    apply le_of_mul_le_mul_right _ hj
    change exp (-d*v) * (_ * _) ≤ _ at h₁
    change _ * (exp (v * -d) * _) ≤ _ at h₂
    rw [mul_comm v (-d)] at h₂
    nlinarith only [h₁, h₂]
  have h₃ := mul_le_mul_of_nonneg_left hlow (exp_pos (q*v)).le
  have h₄ := mul_le_mul_of_nonneg_left hpoint hpos
  rw [sub_mul, sub_eq_add_neg, exp_add, ← neg_mul]
  nlinarith only [h₃, h₄]

end SimpleGraph.BoundedColoring
