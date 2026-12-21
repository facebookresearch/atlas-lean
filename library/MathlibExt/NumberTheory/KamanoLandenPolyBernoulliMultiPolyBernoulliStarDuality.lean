/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.WellKnown
import MathlibExt.NumberTheory.KamanoLandenPolyBernoulli

/-!
# Duality of multi-poly-Bernoulli-star numbers

This module proves the duality of multi-poly-Bernoulli-star numbers,
`MetaMathlibExt.multiPolyBernoulliStar_duality`: for an index `k` with Hoffman dual `k∨`,
`(e^t - 1) F = Li⋆_k(1 - e^{-t})` and `(1 - e^{-t}) G = Li⋆_{k∨}(1 - e^{-t})` imply
`C_{n,⋆}^{(k)} = (-1)^n B_{n,⋆}^{(k∨)}` for all `n`.

The non-strict multiple polylogarithm `MetaMathlibExt.multiplePolylogStar` is identified with
Kamano's generalized multiple polylogarithm at classical Landen data, and the Hoffman dual
`MetaMathlibExt.hoffmanDual` corresponds to swapping its weights. The duality then follows from
the classical Landen connection formula by substituting `1 - e^{-t}` and cancelling `e^t - 1`.

## Main results

* `MetaMathlibExt.multiplePolylogStarCoeffRev`: coefficient recursion for the non-strict
  multiple polylogarithm.
* `MetaMathlibExt.multiplePolylogStar`: the non-strict multiple polylogarithm.
* `MetaMathlibExt.hoffmanDualRev`: Hoffman dual on reversed lists.
* `MetaMathlibExt.hoffmanDual`: Hoffman dual index.
* `MetaMathlibExt.multiPolyBernoulliStar_duality`: duality of multi-poly-Bernoulli-star numbers.

## References

* Ken Kamano, *A Generalization of the Landen Connection Formula and Generalized Poly-Bernoulli
  Numbers*, INTEGERS 24 (2024), Article A77, Theorem 4 (quoting Imatomi, Theorem 3.2), with
  generating functions (13) and (14).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **Coefficient recursion for the non-strict multiple polylogarithm.** For a finite list $\ell$
of natural numbers and $m \in \mathbb{N}$, the real number $c_\ell(m)$ is defined by recursion on
$\ell$: for the empty list, $c_\ell(m) = 1$ if $m = 0$ and $c_\ell(m) = 0$ otherwise; for a list
$\ell = (a, \ell')$ with first entry $a$ followed by the list $\ell'$,
$$c_{(a, \ell')}(m) = \frac{1}{m^a} \sum_{m' = 0}^{m} c_{\ell'}(m'),$$
where $0^0 = 1$ and $1/0 = 0$.

Applied to the reversed list $(k_r, \dots, k_1)$ of positive integers $k_1, \dots, k_r$ with
$r \ge 1$, it gives the coefficient of $z^m$ in
$\sum_{0 < m_1 \le \cdots \le m_r} z^{m_r} / (m_1^{k_1} \cdots m_r^{k_r})$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1,
definition of `Li⋆_k(z)`. -/
public noncomputable def multiplePolylogStarCoeffRev : List ℕ → ℕ → ℝ
  | [], m => if m = 0 then 1 else 0
  | a :: rs, m =>
      (∑ m' ∈ Finset.range (m + 1), multiplePolylogStarCoeffRev rs m') / (m : ℝ) ^ a

/-- **Non-strict multiple polylogarithm.** For an index $k = (k_1, \dots, k_r)$ of positive
integers with $r \ge 1$, the non-strict multiple polylogarithm is the formal power series
$$\mathrm{Li}^\star_k(z) = \sum_{0<m_1\le\cdots\le m_r} \frac{z^{m_r}}{m_1^{k_1} \cdots m_r^{k_r}}$$
in $\mathbb{R}[[z]]$.

The definition accepts every finite list $k$ of natural numbers: for $r \ge 1$ the coefficient
of $z^m$ is the sum of $1/(m_1^{k_1} \cdots m_r^{k_r})$ over $0 \le m_1 \le \cdots \le m_r = m$,
where $0^0 = 1$ and $1/0 = 0$ (so for an index the terms with some $m_i = 0$ vanish), and the
empty list gives the constant series $1$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1. -/
public noncomputable def multiplePolylogStar (k : List ℕ) : ℝ⟦X⟧ :=
  mk (multiplePolylogStarCoeffRev k.reverse)

/-- **Depth-one non-strict multiple polylogarithm.** For all natural numbers $a$ and $m$, the
coefficient of $z^m$ in the non-strict multiple polylogarithm $\mathrm{Li}^{\star}_{(a)}(z)$ is
$1/m^a$, with the conventions $0^0 = 1$ and $1/0 = 0$. In particular
$\mathrm{Li}^{\star}_{(a)}(z) = \sum_{m \ge 1} z^m / m^a$ for $a \ge 1$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1. -/
public theorem coeff_multiplePolylogStar_singleton (a m : ℕ) :
    coeff m (multiplePolylogStar [a]) = 1 / (m : ℝ) ^ a := by
  simp [multiplePolylogStar, multiplePolylogStarCoeffRev, Finset.sum_ite_eq']

/-- **Hoffman dual on reversed lists.** The auxiliary map $R$ on finite lists
$l = (l_1, \dots, l_m)$ of natural numbers is defined recursively by: $R(()) = ()$; $R(l) = ()$
if $l_1 = 0$; $R((1)) = (1)$; if $l_1 = 1$ and $m \ge 2$, then $R(l)$ is $R((l_2, \dots, l_m))$
with its first entry increased by $1$ (unchanged if that list is empty); and if $l_1 \ge 2$, then
$R(l) = (1, r_1, \dots, r_p)$ where $(r_1, \dots, r_p) = R((l_1 - 1, l_2, \dots, l_m))$.

Reading an index from its last entry, these are the rules $(1)^\vee = (1)$,
$(k\rightarrow)^\vee = (k^\vee)\uparrow$ and $(k\uparrow)^\vee = (k^\vee)\rightarrow$ of Hoffman's
dual index, where $k\uparrow$ increases the last entry of $k$ by $1$ and $k\rightarrow$ appends an
entry $1$: the Hoffman dual of an index $k$ is the reverse of $R$ applied to the reverse of $k$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 2,
definition of Hoffman's dual index. -/
public def hoffmanDualRev (l : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ)
    (fun _ => [])
    (fun _ ih => fun
      | [] => []
      | 0 :: _ => []
      | [1] => [1]
      | 1 :: r :: rs => ((ih (r :: rs)).modifyHead (· + 1))
      | (n + 2) :: rs => 1 :: ih ((n + 1) :: rs))
    l.sum l

/-- **Hoffman dual index.** For an index $k = (k_1, \dots, k_r)$ of positive integers write
$k\uparrow = (k_1, \dots, k_r + 1)$ and $k\rightarrow = (k_1, \dots, k_r, 1)$. The Hoffman dual
index $k^\vee$ is defined recursively by $(1)^\vee = (1)$, $(k\uparrow)^\vee = (k^\vee)\rightarrow$
and $(k\rightarrow)^\vee = (k^\vee)\uparrow$. On other finite lists of natural numbers, the empty
list is sent to the empty list and a list with an entry $0$ is sent to an unspecified junk value.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 2. -/
public def hoffmanDual (k : List ℕ) : List ℕ :=
  (hoffmanDualRev k.reverse).reverse

/-- **Small values of the Hoffman dual.** The Hoffman dual index satisfies $(1)^\vee = (1)$,
$(3)^\vee = (1, 1, 1)$ and $(1, 2)^\vee = (2, 1)$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 2. -/
public theorem hoffmanDual_small_values :
    hoffmanDual [1] = [1] ∧ hoffmanDual [3] = [1, 1, 1] ∧ hoffmanDual [1, 2] = [2, 1] := by
  decide

namespace multiPolyBernoulliStar_duality

private theorem hoffmanDualRev_nil : hoffmanDualRev [] = [] := by
  unfold hoffmanDualRev
  rfl

private theorem hoffmanDualRev_cons_zero (rs : List ℕ) :
    hoffmanDualRev (0 :: rs) = [] := by
  unfold hoffmanDualRev
  cases h : (0 :: rs).sum
  · rfl
  · rfl

private theorem hoffmanDualRev_singleton_one : hoffmanDualRev [1] = [1] := by
  unfold hoffmanDualRev
  rfl

private theorem hoffmanDualRev_cons_one (r : ℕ) (rs : List ℕ) :
    hoffmanDualRev (1 :: r :: rs) = (hoffmanDualRev (r :: rs)).modifyHead (· + 1) := by
  unfold hoffmanDualRev
  have hsum : (1 :: r :: rs).sum = (r :: rs).sum + 1 := by simp [Nat.add_comm]
  rw [hsum]

private theorem hoffmanDualRev_cons_succ (n : ℕ) (rs : List ℕ) :
    hoffmanDualRev ((n + 2) :: rs) = 1 :: hoffmanDualRev ((n + 1) :: rs) := by
  unfold hoffmanDualRev
  have hsum : ((n + 2) :: rs).sum = ((n + 1) :: rs).sum + 1 := by simp; omega
  rw [hsum]

private theorem hoffmanDualRev_pos_nonempty :
    ∀ (l : List ℕ), (∀ a ∈ l, 0 < a) → l ≠ [] →
      (∀ a ∈ hoffmanDualRev l, 0 < a) ∧ hoffmanDualRev l ≠ [] := by
  intro l
  induction l using LandenData.polylogRev.induct with
  | case1 =>
      intro _ hne
      exact absurd rfl hne
  | case2 tail =>
      intro hpos _
      exact (lt_irrefl 0 (hpos 0 List.mem_cons_self)).elim
  | case3 =>
      intro _ _
      rw [hoffmanDualRev_singleton_one]
      exact ⟨by simp, by simp⟩
  | case4 r rs ih =>
      intro hpos _
      rw [hoffmanDualRev_cons_one]
      have hpos' : ∀ a ∈ r :: rs, 0 < a :=
        fun a ha => hpos a (List.mem_cons_of_mem 1 ha)
      obtain ⟨ihpos, ihne⟩ := ih hpos' (by simp)
      obtain ⟨s, ss, hs⟩ := List.exists_cons_of_ne_nil ihne
      rw [hs] at ihpos ⊢
      have hhead : 0 < s := ihpos s List.mem_cons_self
      have htail : ∀ a ∈ ss, 0 < a :=
        fun a ha => ihpos a (List.mem_cons_of_mem s ha)
      have hmod : (s :: ss).modifyHead (· + 1) = (s + 1) :: ss := rfl
      rw [hmod]
      refine ⟨?_, by simp⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · exact htail a ha
  | case5 n rs ih =>
      intro hpos _
      have hshift : n.succ.succ = n + 2 := by omega
      rw [hshift, hoffmanDualRev_cons_succ]
      have hpos' : ∀ a ∈ (n + 1) :: rs, 0 < a := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · omega
        · exact hpos a (List.mem_cons_of_mem _ ha)
      obtain ⟨ihpos, -⟩ := ih hpos' (by simp)
      refine ⟨?_, by simp⟩
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · decide
      · exact ihpos a ha

private theorem coeffRev_nil (m : ℕ) :
    multiplePolylogStarCoeffRev [] m = (if m = 0 then 1 else 0) := rfl

private theorem coeffRev_cons (a : ℕ) (rs : List ℕ) (m : ℕ) :
    multiplePolylogStarCoeffRev (a :: rs) m =
      (∑ m' ∈ Finset.range (m + 1), multiplePolylogStarCoeffRev rs m') / (m : ℝ) ^ a :=
  rfl

private theorem star_append_one (k : List ℕ) :
    multiplePolylogStar (k ++ [1]) =
      integralDivX (multiplePolylogStar k * mk fun _ => (1 : ℝ)) := by
  have hrev : (k ++ [1]).reverse = 1 :: k.reverse := by simp
  ext t
  have hmul : coeff t (multiplePolylogStar k * mk fun _ => (1 : ℝ)) =
      ∑ m' ∈ Finset.range (t + 1), multiplePolylogStarCoeffRev k.reverse m' := by
    rw [coeff_mul]
    have h := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (multiplePolylogStar k) * coeff j (mk fun _ => (1 : ℝ))) t
    rw [Nat.succ_eq_add_one] at h
    refine h.trans (Finset.sum_congr rfl fun s _ => ?_)
    simp only [multiplePolylogStar, coeff_mk, mul_one]
  simp only [integralDivX, coeff_mk]
  rw [hmul]
  simp only [multiplePolylogStar, hrev, coeff_mk, coeffRev_cons, pow_one]

private theorem star_append_succ (k : List ℕ) (m : ℕ) :
    multiplePolylogStar (k ++ [m + 2]) =
      integralDivX (multiplePolylogStar (k ++ [m + 1])) := by
  have hrev1 : (k ++ [m + 2]).reverse = (m + 2) :: k.reverse := by simp
  have hrev2 : (k ++ [m + 1]).reverse = (m + 1) :: k.reverse := by simp
  ext t
  simp only [multiplePolylogStar, hrev1, hrev2, coeff_mk, coeffRev_cons, integralDivX]
  rw [show m + 2 = (m + 1) + 1 from by omega, pow_succ, div_mul_eq_div_div]

private theorem star_nil : multiplePolylogStar [] = 1 := by
  ext n
  simp only [multiplePolylogStar, List.reverse_nil, coeff_mk, coeffRev_nil]
  cases n with
  | zero => simp
  | succ n => simp

private abbrev classicalData : LandenData :=
  ⟨2, 1, 0, ![1, 1], ![0, -1], ![0, 1], ![1, 0]⟩

private theorem pole_zero (a : ℝ) : linearFractionalPoleSeries a 0 = 0 := by
  unfold linearFractionalPoleSeries
  by_cases ha : a = 0
  · simp [ha]
  · ext n
    cases n with
    | zero => simp [ha]
    | succ n => simp [ha]

private theorem formSeries_beta : classicalData.formSeries ![1, 0] = 1 := by
  simp [classicalData, LandenData.formSeries, Fin.sum_univ_two,
    landenFormSeries_identity]

private theorem formSeries_gamma :
    classicalData.formSeries ![1, 1] = mk fun _ => (1 : ℝ) := by
  have hP : landenFormSeries (1 : ℝ) (-1) 1 0 = linearFractionalPoleSeries 1 1 := by
    simp [landenFormSeries, pole_zero]
  have hsum : classicalData.formSeries ![1, 1] = 1 + linearFractionalPoleSeries 1 1 := by
    simp [classicalData, LandenData.formSeries, Fin.sum_univ_two,
      landenFormSeries_identity, hP]
  rw [hsum]
  ext n
  cases n with
  | zero => simp [linearFractionalPoleSeries]
  | succ n => simp [linearFractionalPoleSeries]

private theorem integralDivX_pole :
    integralDivX (linearFractionalPoleSeries 1 1) =
      integralDivX (mk fun _ => (1 : ℝ)) := by
  ext t
  cases t with
  | zero => simp [integralDivX, linearFractionalPoleSeries]
  | succ t => simp [integralDivX, linearFractionalPoleSeries]

private theorem star_eq_generalized :
    ∀ (l : List ℕ), (∀ a ∈ l, 0 < a) → l ≠ [] →
      classicalData.polylogRev ![1, 0] ![1, 1] l =
        multiplePolylogStar l.reverse := by
  intro l
  induction l using LandenData.polylogRev.induct with
  | case1 =>
      intro _ hne
      exact absurd rfl hne
  | case2 tail =>
      intro hpos _
      exact (lt_irrefl 0 (hpos 0 List.mem_cons_self)).elim
  | case3 =>
      intro _ _
      rw [LandenData.polylogRev.eq_3]
      have hz : landenFormSeries (1 : ℝ) (-1) classicalData.c₀ classicalData.d₀ =
          linearFractionalPoleSeries 1 1 := by
        simp [landenFormSeries, pole_zero]
      rw [hz, integralDivX_pole]
      have h1 : multiplePolylogStar [1] = integralDivX (mk fun _ => (1 : ℝ)) := by
        have h := star_append_one []
        rw [star_nil] at h
        simpa using h
      rw [show [1].reverse = [1] from rfl, h1]
  | case4 r rs ih =>
      intro hpos _
      rw [LandenData.polylogRev.eq_4, formSeries_gamma]
      have hpos' : ∀ a ∈ r :: rs, 0 < a :=
        fun a ha => hpos a (List.mem_cons_of_mem 1 ha)
      rw [ih hpos' (by simp)]
      have hrev : (1 :: r :: rs).reverse = (r :: rs).reverse ++ [1] := by
        rw [List.reverse_cons]
      rw [hrev, star_append_one, mul_comm]
  | case5 n rs ih =>
      intro hpos _
      rw [LandenData.polylogRev.eq_5, formSeries_beta]
      have hpos' : ∀ a ∈ (n + 1) :: rs, 0 < a := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · omega
        · exact hpos a (List.mem_cons_of_mem _ ha)
      rw [ih hpos' (by simp), one_mul]
      have hshift : n.succ.succ = n + 2 := by omega
      have hrev : ((n + 1) :: rs).reverse = rs.reverse ++ [n + 1] := by
        rw [List.reverse_cons]
      have hrev2 : (n.succ.succ :: rs).reverse = rs.reverse ++ [n + 2] := by
        rw [hshift, List.reverse_cons]
      rw [hrev, hrev2, star_append_succ]

private theorem polylogRev_hoffman_swap (D : LandenData) (β γ : Fin D.s → ℝ) :
    ∀ (l : List ℕ), (∀ a ∈ l, 0 < a) →
      D.polylogRev γ β (hoffmanDualRev l) = D.polylogRev β γ l := by
  intro l
  induction l using LandenData.polylogRev.induct with
  | case1 =>
      intro _
      rw [hoffmanDualRev_nil, LandenData.polylogRev.eq_1,
        LandenData.polylogRev.eq_1]
  | case2 tail =>
      intro hpos
      exact (lt_irrefl 0 (hpos 0 List.mem_cons_self)).elim
  | case3 =>
      intro _
      rw [hoffmanDualRev_singleton_one, LandenData.polylogRev.eq_3,
        LandenData.polylogRev.eq_3]
  | case4 r rs ih =>
      intro hpos
      rw [hoffmanDualRev_cons_one]
      have hpos' : ∀ a ∈ r :: rs, 0 < a :=
        fun a ha => hpos a (List.mem_cons_of_mem 1 ha)
      have hne' : r :: rs ≠ [] := by simp
      obtain ⟨hrpos, hrne⟩ := hoffmanDualRev_pos_nonempty (r :: rs) hpos' hne'
      obtain ⟨s, ss, hs⟩ := List.exists_cons_of_ne_nil hrne
      rw [hs] at hrpos ⊢
      have hhead : 0 < s := hrpos s List.mem_cons_self
      have hmod : (s :: ss).modifyHead (· + 1) = (s + 1) :: ss := rfl
      obtain ⟨t, hs_eq⟩ : ∃ t, s + 1 = t.succ.succ := ⟨s - 1, by omega⟩
      rw [hmod, hs_eq, LandenData.polylogRev.eq_5]
      have hts : t + 1 = s := by omega
      rw [hts, ← hs, ih hpos', LandenData.polylogRev.eq_4]
  | case5 n rs ih =>
      intro hpos
      have hshift : n.succ.succ = n + 2 := by omega
      have hR := hoffmanDualRev_cons_succ n rs
      rw [← hshift] at hR
      rw [hR]
      have hpos' : ∀ a ∈ (n + 1) :: rs, 0 < a := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · omega
        · exact hpos a (List.mem_cons_of_mem _ ha)
      have hne' : (n + 1) :: rs ≠ [] := by simp
      obtain ⟨-, hrne⟩ := hoffmanDualRev_pos_nonempty ((n + 1) :: rs) hpos' hne'
      obtain ⟨t, ts, hs⟩ := List.exists_cons_of_ne_nil hrne
      rw [hs, LandenData.polylogRev.eq_4, ← hs, ih hpos',
        LandenData.polylogRev.eq_5]

private theorem exp_mul_rescale_neg : exp ℝ * rescale (-1 : ℝ) (exp ℝ) = 1 :=
  exp_mul_exp_neg_eq_one

private theorem constantCoeff_rescale (a : ℝ) (f : ℝ⟦X⟧) :
    constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

private theorem hasSubst_one_sub : HasSubst (1 - rescale (-1 : ℝ) (exp ℝ)) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [constantCoeff_rescale, constantCoeff_exp]

private theorem hasSubst_neg_X_geom : HasSubst (-(X * mk fun _ => (1 : ℝ)) : ℝ⟦X⟧) := by
  apply HasSubst.of_constantCoeff_zero'
  simp

private theorem one_sub_rescale_mul_exp :
    (1 - rescale (-1 : ℝ) (exp ℝ)) * exp ℝ = exp ℝ - 1 := by
  have hE := exp_mul_rescale_neg
  linear_combination -hE

private theorem rescale_neg_rescale_neg_exp :
    rescale (-1 : ℝ) (rescale (-1 : ℝ) (exp ℝ)) = exp ℝ := by
  rw [rescale_rescale]
  norm_num [rescale_one]

private theorem rescale_neg_one_sub :
    rescale (-1 : ℝ) (1 - rescale (-1 : ℝ) (exp ℝ)) = -(exp ℝ - 1) := by
  rw [map_sub, map_one, rescale_neg_rescale_neg_exp]
  ring

private theorem subst_rescale_eq (r : ℝ) {z : ℝ⟦X⟧} (hz : HasSubst z) (f : ℝ⟦X⟧) :
    subst (rescale r z) f = rescale r (subst z f) := by
  rw [rescale_eq_subst, rescale_eq_subst, subst_comp_subst_apply hz (HasSubst.smul_X' r)]

private theorem one_sub_X_mul_geom : (1 - X) * (mk fun _ => (1 : ℝ)) = 1 := by
  have h1 : (mk fun _ => (1 : ℝ)) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℝ
  rw [mul_comm]
  exact h1

private theorem subst_one_sub_one :
    subst (1 - rescale (-1 : ℝ) (exp ℝ)) (1 : ℝ⟦X⟧) = 1 := by
  have h := map_one (substAlgHom (R := ℝ) hasSubst_one_sub)
  rwa [coe_substAlgHom] at h

private theorem subst_one_sub_geom :
    subst (1 - rescale (-1 : ℝ) (exp ℝ)) (mk fun _ => (1 : ℝ)) = exp ℝ := by
  have hu := hasSubst_one_sub
  have hgeom := congrArg (subst (1 - rescale (-1 : ℝ) (exp ℝ))) one_sub_X_mul_geom
  rw [subst_mul hu, subst_sub hu, subst_X hu, subst_one_sub_one] at hgeom
  have hE : rescale (-1 : ℝ) (exp ℝ) * exp ℝ = 1 := by
    rw [mul_comm]
    exact exp_mul_rescale_neg
  have h1u : 1 - (1 - rescale (-1 : ℝ) (exp ℝ)) = rescale (-1 : ℝ) (exp ℝ) := by
    ring
  rw [h1u] at hgeom
  linear_combination (exp ℝ) * hgeom -
    subst (1 - rescale (-1 : ℝ) (exp ℝ)) (mk fun _ => (1 : ℝ)) * hE

private theorem subst_one_sub_phi :
    subst (1 - rescale (-1 : ℝ) (exp ℝ)) (-(X * mk fun _ => (1 : ℝ))) =
      -(exp ℝ - 1) := by
  have hu := hasSubst_one_sub
  rw [← coe_substAlgHom hu, map_neg, map_mul, coe_substAlgHom, subst_X hu,
    subst_one_sub_geom, one_sub_rescale_mul_exp]

private theorem exp_sub_one_ne_zero : (exp ℝ - 1 : ℝ⟦X⟧) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  simp [coeff_exp] at h1

end multiPolyBernoulliStar_duality

open multiPolyBernoulliStar_duality

/-- **Duality of multi-poly-Bernoulli-star numbers.** This duality is due to Imatomi. Let $k$
be an index (a composition of a natural number $m$), let $k^\vee$ be its Hoffman dual, and let
$\mathrm{Li}^\star_k$ be the non-strict multiple polylogarithm. Let $F, G \in \mathbb{R}[[t]]$
satisfy $(e^t - 1) F = \mathrm{Li}^\star_k(1 - e^{-t})$ and
$(1 - e^{-t}) G = \mathrm{Li}^\star_{k^\vee}(1 - e^{-t})$, and write
$F = \sum_{n \ge 0} C_{n,\star}^{(k)} t^n / n!$ and
$G = \sum_{n \ge 0} B_{n,\star}^{(k^\vee)} t^n / n!$. Then
$C_{n,\star}^{(k)} = (-1)^n B_{n,\star}^{(k^\vee)}$ for every $n \ge 0$.

Since $e^t - 1$ and $1 - e^{-t}$ are non-zero-divisors in $\mathbb{R}[[t]]$, these equations
determine $F$ and $G$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Theorem 4
(quoting Imatomi, Theorem 3.2), with generating functions (13) and (14). -/
public theorem multiPolyBernoulliStar_duality {m : ℕ} (k : Composition m)
    (F G : ℝ⟦X⟧)
    (hF : (exp ℝ - 1) * F =
      subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar k.blocks))
    (hG : (1 - rescale (-1 : ℝ) (exp ℝ)) * G =
      subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar (hoffmanDual k.blocks)))
    (n : ℕ) :
    n.factorial * coeff n F = (-1 : ℝ) ^ n * (n.factorial * coeff n G)
    := by
  by_cases hk : k.blocks = []
  · rw [hk, star_nil, subst_one_sub_one] at hF
    have hcv : constantCoeff (exp ℝ - 1 : ℝ⟦X⟧) = 0 := by
      simp [constantCoeff_exp]
    have hc := congrArg constantCoeff hF
    rw [map_mul, hcv, zero_mul, map_one] at hc
    norm_num at hc
  · have hpos : ∀ a ∈ k.blocks, 0 < a := fun a ha => k.blocks_pos ha
    have hrpos : ∀ a ∈ k.blocks.reverse, 0 < a :=
      fun a ha => hpos a (List.mem_reverse.mp ha)
    have hrne : k.blocks.reverse ≠ [] := mt List.reverse_eq_nil_iff.mp hk
    obtain ⟨Rpos, Rne⟩ := hoffmanDualRev_pos_nonempty _ hrpos hrne
    have hkvee_rev : (hoffmanDual k.blocks).reverse =
        hoffmanDualRev k.blocks.reverse := by
      unfold hoffmanDual
      exact List.reverse_reverse _
    have hkvee_pos : ∀ {a}, a ∈ hoffmanDual k.blocks → 0 < a := by
      intro a ha
      have ha' : a ∈ (hoffmanDualRev k.blocks.reverse).reverse := ha
      exact Rpos a (List.mem_reverse.mp ha')
    have hkvee_ne : hoffmanDual k.blocks ≠ [] := by
      intro h
      apply Rne
      calc hoffmanDualRev k.blocks.reverse
          = (hoffmanDual k.blocks).reverse := hkvee_rev.symm
        _ = ([] : List ℕ).reverse := by rw [h]
        _ = [] := rfl
    have hkveer_pos : ∀ a ∈ (hoffmanDual k.blocks).reverse, 0 < a := by
      rw [hkvee_rev]
      exact Rpos
    have hkveer_ne : (hoffmanDual k.blocks).reverse ≠ [] := by
      rw [hkvee_rev]
      exact Rne
    have hAk : generalizedMultiplePolylog classicalData ![1, 0] ![1, 1] k.blocks =
        multiplePolylogStar k.blocks := by
      unfold generalizedMultiplePolylog
      have hA := star_eq_generalized k.blocks.reverse hrpos hrne
      rw [List.reverse_reverse] at hA
      exact hA
    have hAkvee : generalizedMultiplePolylog classicalData ![1, 0] ![1, 1]
        (hoffmanDual k.blocks) = multiplePolylogStar (hoffmanDual k.blocks) := by
      unfold generalizedMultiplePolylog
      have hA :=
        star_eq_generalized (hoffmanDual k.blocks).reverse hkveer_pos hkveer_ne
      rw [List.reverse_reverse] at hA
      exact hA
    have hLanden := generalizedMultiplePolylog_landen_connection_classical (1 : ℝ) 0 1 1
      (⟨hoffmanDual k.blocks, hkvee_pos, rfl⟩ :
        Composition (hoffmanDual k.blocks).sum)
    have hblocks : (⟨hoffmanDual k.blocks, hkvee_pos, rfl⟩ :
        Composition (hoffmanDual k.blocks).sum).blocks = hoffmanDual k.blocks := rfl
    have hw1 : (![1, 1 - 0] : Fin 2 → ℝ) = ![1, 1] := by
      funext i
      fin_cases i <;> simp
    have hw2 : (![1, 1 - 1] : Fin 2 → ℝ) = ![1, 0] := by
      funext i
      fin_cases i <;> simp
    have hAkvee_lit : generalizedMultiplePolylog
        (⟨2, 1, 0, ![1, 1], ![0, -1], ![0, 1], ![1, 0]⟩ : LandenData) ![1, 0] ![1, 1]
        (hoffmanDual k.blocks) = multiplePolylogStar (hoffmanDual k.blocks) := hAkvee
    rw [hblocks, hw1, hw2, hAkvee_lit] at hLanden
    have hBkvee : generalizedMultiplePolylog classicalData ![1, 1] ![1, 0]
        (hoffmanDual k.blocks) = multiplePolylogStar k.blocks := by
      unfold generalizedMultiplePolylog
      rw [hkvee_rev,
        polylogRev_hoffman_swap classicalData ![1, 0] ![1, 1] k.blocks.reverse hrpos]
      have hA := star_eq_generalized k.blocks.reverse hrpos hrne
      rw [List.reverse_reverse] at hA
      exact hA
    have hBkvee_lit : generalizedMultiplePolylog
        (⟨2, 1, 0, ![1, 1], ![0, -1], ![0, 1], ![1, 0]⟩ : LandenData) ![1, 1] ![1, 0]
        (hoffmanDual k.blocks) = multiplePolylogStar k.blocks := hBkvee
    rw [hBkvee_lit] at hLanden
    have hcomp : subst (-(exp ℝ - 1)) (multiplePolylogStar (hoffmanDual k.blocks)) =
        subst (1 - rescale (-1 : ℝ) (exp ℝ))
          (subst (-(X * mk fun _ => (1 : ℝ)))
            (multiplePolylogStar (hoffmanDual k.blocks))) := by
      rw [← subst_one_sub_phi, ← subst_comp_subst_apply hasSubst_neg_X_geom
        hasSubst_one_sub]
    have hneg : subst (1 - rescale (-1 : ℝ) (exp ℝ)) (-multiplePolylogStar k.blocks) =
        -subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar k.blocks) := by
      rw [← coe_substAlgHom hasSubst_one_sub, map_neg]
    have hcore : subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar k.blocks) =
        -subst (-(exp ℝ - 1)) (multiplePolylogStar (hoffmanDual k.blocks)) := by
      have h1 : subst (-(exp ℝ - 1)) (multiplePolylogStar (hoffmanDual k.blocks)) =
          -subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar k.blocks) := by
        rw [hcomp, hLanden, hneg]
      rw [h1, neg_neg]
    have hGres := congrArg (rescale (-1 : ℝ)) hG
    rw [map_mul, rescale_neg_one_sub, ← subst_rescale_eq _ hasSubst_one_sub _,
      rescale_neg_one_sub] at hGres
    have hFR : (exp ℝ - 1) * F = (exp ℝ - 1) * rescale (-1 : ℝ) G := by
      rw [hF, hcore, ← hGres]
      ring
    have hFeq : F = rescale (-1 : ℝ) G := mul_left_cancel₀ exp_sub_one_ne_zero hFR
    rw [hFeq, coeff_rescale]
    ring

end

end MetaMathlibExt
