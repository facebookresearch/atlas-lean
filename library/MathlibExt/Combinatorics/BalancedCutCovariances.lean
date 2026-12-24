/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# Edge correlations in balanced cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan samples vertex sides independently
and computes an expected unweighted cut. Here the sides have fixed equal sizes and the
second-order calculation is local.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BalancedCutCovariances
open Finset
variable {R V : Type*} [Fintype R] [Fintype V]

/-- **Balanced exchangeable sign moments.** In each finite sample a cut gives each vertex a
sign with square one and the signs sum to zero. Assume its expected product on a set depends
only on set size, as for a uniformly permuted balanced cut. Signed weights are allowed in
the algebra, while probability interpretations require nonnegative weights summing to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. The source assigns independent random
sides. The balanced moment hypothesis here is different. -/
def Balanced (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) :=
  (∀ r i, v r i * v r i = 1) ∧ (∀ r, ∑ i, v r i = 0) ∧
  ∀ S : Finset V, (∑ r, p r*(∏ i ∈ S, v r i)) = m S.card

/-- **Moment recurrence on a fixed-size bisection.** For balanced exchangeable signs on a
finite vertex set of size $N$, the expected products on $k-1$ and $k+1$ distinct vertices
satisfy $k m_{k-1}+(N-k)m_{k+1}=0$ whenever $k≤N$. This uses the absence of fluctuations in
the number on each side, not independence of any two vertex assignments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Algorithm 2.39 uses unrestricted cuts.
This balanced-slice recurrence is derived here. -/
theorem recurrence (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) (h : Balanced p v m)
    (k : ℕ) (hk : k ≤ Fintype.card V) :
    (k:ℝ)*m (k-1) + (Fintype.card V-k:ℝ)*m (k+1) = 0 := by
  classical
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hk)
  let f := fun i ↦ ∑ r, p r * ((∏ j ∈ S, v r j)*v r i)
  have all : ∑ i, f i = 0 := by
    dsimp [f]; rw [sum_comm]; simp_rw [← mul_assoc,← mul_sum,h.2.1,mul_zero]; simp
  have inside i (hi : i ∈ S) : f i = m (k-1) := by
    have E r : (∏ j ∈ S, v r j)*v r i = ∏ j ∈ S.erase i, v r j := by
      rw [← prod_erase_mul S (v r) hi,mul_assoc,h.1,mul_one]
    dsimp [f]; simp_rw [E]; rw [h.2.2,card_erase_of_mem hi,sz]
  have outside i (hi : i ∈ Sᶜ) : f i = m (k+1) := by
    have notin := mem_compl.mp hi
    have E r : (∏ j ∈ S, v r j)*v r i = ∏ j ∈ insert i S, v r j := by
      rw [prod_insert notin,mul_comm]
    dsimp [f]; simp_rw [E]; rw [h.2.2,card_insert_of_notMem notin,sz]
  have a := sum_congr rfl inside; have b := sum_congr rfl outside
  have e := sum_add_sum_compl S f; rw [all,a,b,sum_const,sum_const,card_compl,sz] at e
  simpa [nsmul_eq_mul,Nat.cast_sub hk] using e

/-- **Pair and quartet moments.** Let `Balanced p v m` hold on a vertex set of size `N ≥ 4`,
with weights `p` of total one (signed weights are allowed: this is an identity of weighted
sums). Then $m_2 = -1/(N-1)$ and $m_4 = 3/((N-1)(N-3))$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan computes one edge's crossing
probability for independent signs. These balanced moments are proved here. -/
theorem moments (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) (h : Balanced p v m)
    (hp : ∑ r, p r = 1) (hn : 4 ≤ Fintype.card V) :
    let N : ℝ := Fintype.card V
    m 2 = -1/(N-1) ∧ m 4 = 3/((N-1)*(N-3)) := by
  intro N; have zero : m 0 = 1 := by simpa [hp] using (h.2.2 ∅).symm
  have a := recurrence p v m h 1 (by omega); have b := recurrence p v m h 3 (by omega)
  norm_num [zero] at a b
  have H : (4:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  change 1 + (N-1)*m 2 = 0 at a; change 3*m 2 + (N-3)*m 4 = 0 at b
  constructor
  · apply (eq_div_iff (by linarith : N-1 ≠ 0)).mpr; linarith
  · apply (eq_div_iff (mul_ne_zero (by linarith) (by linarith))).mpr
    linear_combination (N-1)*b - 3*a

/-- **Cut-edge covariance from odd-occurrence endpoints.** Let `Balanced p v m` hold with
weights `p` of total one (signed weights are allowed). For loopless pairs `a ≠ b` and `c ≠ d`,
put `e r i j = (1 - v r i * v r j)/2` and let `z` be the `p`-weighted sum of
`v r a * v r b * v r c * v r d`. Then the `p`-weighted sum of `e r a b * e r c d`, minus
$((1-m_2)/2)^2$, equals $(z-m_2^2)/4$. When `p` is a probability law this is the covariance
of the two crossing indicators; `bisection_covariance` evaluates it for a uniform bisection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. The source uses linearity of expectation
on independent vertex choices. This second-order formula is derived here. -/
theorem covariance (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) (h : Balanced p v m)
    (hp : ∑ r, p r = 1) (a b c d : V) (ab : a ≠ b) (cd : c ≠ d) :
    let e := fun r i j ↦ (1-v r i*v r j)/2
    let z := ∑ r, p r*((v r a*v r b)*(v r c*v r d))
    (∑ r, p r*(e r a b*e r c d)) - ((1-m 2)/2)^2 = (z-(m 2)^2)/4 := by
  classical
  intro e z
  have two i j (n : i ≠ j) : ∑ r, p r*(v r i*v r j) = m 2 := by
    simpa [n] using h.2.2 {i,j}
  have ex r : p r*(e r a b*e r c d) =
      (p r - p r*(v r a*v r b) - p r*(v r c*v r d) + p r*((v r a*v r b)*(v r c*v r d)))/4 := by
    dsimp [e]; ring
  simp_rw [ex]
  rw [← sum_div,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,hp,two _ _ ab,two _ _ cd]
  dsimp [z]; ring

/-- **Classify the three possible edge overlaps.** Let `Balanced p v m` hold with weights `p`
of total one (signed weights are allowed), and let `z i j k l` be the `p`-weighted sum of
`v r i * v r j * v r k * v r l`. Then `z a b a b = 1`; `z a b a c = m 2` when `b ≠ c`; and
`z a b c d = m 4` when `a, b, c, d` are pairwise distinct.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. The source's independent-cut expectation
does not give these joint probabilities under a size constraint. They are derived here. -/
theorem overlap (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) (h : Balanced p v m)
    (hp : ∑ r, p r = 1) (a b c d : V) :
    let z := fun i j k l ↦ ∑ r, p r*((v r i*v r j)*(v r k*v r l))
    z a b a b = 1 ∧ (b ≠ c → z a b a c = m 2) ∧
      (a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → z a b c d = m 4) := by
  classical
  intro z
  have red (r : R) (u t : V) : (v r a*v r u)*(v r a*v r t) = v r u*v r t := by
    calc _ = (v r a*v r a)*(v r u*v r t) := by ring
         _ = _ := by rw [h.1,one_mul]
  refine ⟨?_,?_,?_⟩
  · dsimp [z]; simp_rw [red,h.1,mul_one]; exact hp
  · intro ne; dsimp [z]; simp_rw [red]; simpa [ne] using h.2.2 {b,c}
  · intro ab ac ad bc bd cd; dsimp [z]
    simpa [ab,ac,ad,bc,bd,cd,mul_assoc] using h.2.2 {a,b,c,d}

private theorem mean_cross (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) (h : Balanced p v m)
    (hp : ∑ r, p r = 1) {i j : V} (n : i ≠ j) :
    Probability.FiniteProbability.expectation p (fun r ↦ (1 - v r i*v r j)/2) = (1 - m 2)/2 := by
  classical
  have t : ∑ r, p r*(v r i*v r j) = m 2 := by simpa [n] using h.2.2 {i,j}
  have ex r : p r*((1 - v r i*v r j)/2) = (p r - p r*(v r i*v r j))/2 := by ring
  simp only [Probability.FiniteProbability.expectation, ex]
  rw [← sum_div, sum_sub_distrib, hp, t]

/-- **Weighted cut variance from all ordered edge pairs.** Let `Balanced p v m` hold with
weights `p` of total one (signed weights are allowed), and take a finite family of loopless
edges `a i ≠ b i` (parallel and reversed edges allowed) with real weights `w i`. Evaluate every
edge on the same sample with `e r i = (1 - v r (a i) * v r (b i))/2`. Then the `p`-weighted
second moment of `∑ i, w i * e r i`, minus the square of `(∑ i, w i) * (1 - m 2)/2`, equals the
sum over ordered pairs `(i, j)` of `w i * w j * (z i j - m 2 ^ 2)/4`, where `z i j` is the
`p`-weighted sum of the four endpoint signs of edges `i` and `j`. When `p` is a probability law,
the left side is the variance of the weighted cut.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. This second-order computation for a
weighted bisection is local. The source computes only an unrestricted first moment. -/
theorem weighted {E : Type*} [Fintype E] (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ)
    (h : Balanced p v m) (hp : ∑ r, p r = 1) (a b : E → V) (hne : ∀ i, a i ≠ b i) (w : E → ℝ) :
    let e := fun r i ↦ (1-v r (a i)*v r (b i))/2
    let mu := (1-m 2)/2
    let z := fun i j ↦ ∑ r, p r*((v r (a i)*v r (b i))*(v r (a j)*v r (b j)))
    (∑ r, p r*(∑ i, w i*e r i)^2) - ((∑ i, w i)*mu)^2 =
      ∑ i, ∑ j, (w i*w j)*((z i j-(m 2)^2)/4) := by
  intro e mu z
  have hmean i : Probability.FiniteProbability.expectation p (fun r ↦ e r i) = mu :=
    mean_cross p v m h hp (hne i)
  have hcov i j : Probability.FiniteProbability.covariance p (fun r ↦ e r i) (fun r ↦ e r j) =
      (z i j-(m 2)^2)/4 := by
    rw [Probability.FiniteProbability.covariance_eq_sub hp, hmean, hmean, ← pow_two]
    exact covariance p v m h hp _ _ _ _ (hne i) (hne j)
  have hX : Probability.FiniteProbability.expectation p (fun r ↦ ∑ i, w i*e r i) =
      (∑ i, w i)*mu := by
    rw [Probability.FiniteProbability.expectation_sum, sum_mul]
    exact sum_congr rfl fun i _ ↦ by
      rw [Probability.FiniteProbability.expectation_const_mul, hmean]
  have hvar := Probability.FiniteProbability.variance_eq_sub hp (fun r ↦ ∑ i, w i*e r i)
  rw [← Probability.FiniteProbability.covariance_self,
    Probability.FiniteProbability.covariance_sum_mul_sum, hX] at hvar
  simp_rw [hcov] at hvar
  exact hvar.symm

/-! ## The uniform bisection -/

/-- **Half-size vertex subsets.** The subsets of the finite vertex set `V` with exactly
`⌊|V|/2⌋` elements. -/
abbrev Bisection (V : Type*) [Fintype V] := {S : Finset V // S.card = Fintype.card V / 2}

/-- **Uniform law on bisections.** Each half-size subset gets weight `1 / #(Bisection V)`. -/
noncomputable def uniformBisection (_ : Bisection V) : ℝ := 1 / Fintype.card (Bisection V)

/-- **The uniform bisection law has total weight one.** -/
theorem uniformBisection_sum :
    ∑ S : Bisection V, uniformBisection S = 1 := by
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset V))
    (n := Fintype.card V / 2) (by simp; omega)
  have : Nonempty (Bisection V) := ⟨⟨S, hS⟩⟩
  simp only [uniformBisection]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self]
  exact_mod_cast Fintype.card_ne_zero

variable [DecidableEq V]

/-- **Side signs of a bisection.** The sign of vertex `i` under the half-size subset `S` is `1`
if `i ∈ S` and `-1` otherwise. -/
def bisectionSign (S : Bisection V) (i : V) : ℝ := if i ∈ S.1 then 1 else -1

/-- **Bisection sign moments.** For `k ≤ |V|`, `bisectionMoment V k` is the
`uniformBisection`-weighted sum of the product of the signs over one chosen `k`-element vertex
set; it is `0` when `k > |V|`. -/
noncomputable def bisectionMoment (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : ℝ :=
  open Classical in
  if hk : ∃ T : Finset V, T.card = k then
    ∑ S : Bisection V, uniformBisection S * ∏ i ∈ hk.choose, bisectionSign S i
  else 0

/-- **Crossing indicator.** `crosses S i j` is `1` when exactly one of `i, j` lies in `S`, and
`0` otherwise. -/
def crosses (S : Bisection V) (i j : V) : ℝ := if (i ∈ S.1 ↔ j ∈ S.1) then 0 else 1

private theorem crosses_eq (S : Bisection V) (i j : V) :
    crosses S i j = (1 - bisectionSign S i * bisectionSign S j)/2 := by
  unfold crosses bisectionSign; by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1 <;> simp [hi, hj]

private theorem sum_prod_sign_eq (T T' : Finset V) (hc : T.card = T'.card) :
    (∑ S : Bisection V, ∏ i ∈ T, bisectionSign S i) =
      ∑ S : Bisection V, ∏ i ∈ T', bisectionSign S i := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq T T' hc
  let e : Bisection V ≃ Bisection V :=
    σ.finsetCongr.subtypeEquiv fun S ↦ by simp [Equiv.finsetCongr_apply]
  rw [← e.sum_comp (fun S ↦ ∏ i ∈ T', bisectionSign S i)]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← hσ, prod_map]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [e, bisectionSign, Equiv.finsetCongr_apply]

/-- **The uniform bisection is balanced.** If `|V|` is even, the uniform law on half-size
subsets, with side signs `bisectionSign`, satisfies `Balanced` with moments
`bisectionMoment V`. -/
theorem bisection_balanced (hN : Even (Fintype.card V)) :
    Balanced (uniformBisection (V := V)) bisectionSign (bisectionMoment V) := by
  refine ⟨fun S i ↦ by unfold bisectionSign; split_ifs <;> norm_num, fun S ↦ ?_, fun T ↦ ?_⟩
  · have hs (i : V) : bisectionSign S i = 2*(if i ∈ S.1 then 1 else 0) - 1 := by
      unfold bisectionSign; split_ifs <;> norm_num
    simp_rw [hs]
    have h2 : 2 * (Fintype.card V / 2) = Fintype.card V := Nat.two_mul_div_two_of_even hN
    have h2' : (2:ℝ) * ((Fintype.card V / 2 : ℕ) : ℝ) = Fintype.card V := by exact_mod_cast h2
    have hf : (univ.filter fun i ↦ i ∈ S.1) = S.1 := by ext; simp
    rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, hf, S.2, nsmul_eq_mul,
      mul_one]
    linarith
  · have hk : ∃ T' : Finset V, T'.card = T.card := ⟨T, rfl⟩
    unfold bisectionMoment
    simp only [hk, ↓reduceDIte]
    unfold uniformBisection
    rw [← mul_sum, ← mul_sum, sum_prod_sign_eq T hk.choose hk.choose_spec.symm]

/-- **Crossing covariances of a uniform bisection.** Let `|V| = N` be even and pick a
half-size vertex subset uniformly. For loopless pairs `a ≠ b` and `c ≠ d`, the covariance of
the crossing indicators `crosses S a b` and `crosses S c d` under this law is:
`N(N-2)/(4(N-1)²)` when `{a, b} = {c, d}` (the same unordered edge, in either orientation);
`-N/(4(N-1)²)` when `{a, b}` and `{c, d}` share exactly one vertex (in any orientation); and
`N/(2(N-1)²(N-3))` when they are disjoint. -/
theorem bisection_covariance (hN : Even (Fintype.card V)) (a b c d : V) (ab : a ≠ b)
    (cd : c ≠ d) :
    let N : ℝ := Fintype.card V
    let C := Probability.FiniteProbability.covariance uniformBisection
      (fun S ↦ crosses S a b) (fun S ↦ crosses S c d)
    (({a, b} : Finset V) = {c, d} → C = N*(N-2)/(4*(N-1)^2)) ∧
      (#(({a, b} : Finset V) ∩ {c, d}) = 1 → C = -N/(4*(N-1)^2)) ∧
      (Disjoint ({a, b} : Finset V) {c, d} → C = N/(2*(N-1)^2*(N-3))) := by
  intro N C
  have h := bisection_balanced (V := V) hN
  have hp := uniformBisection_sum (V := V)
  set m := bisectionMoment V
  set v := (bisectionSign : Bisection V → V → ℝ)
  set p := (uniformBisection : Bisection V → ℝ)
  let z := ∑ r, p r*((v r a*v r b)*(v r c*v r d))
  have hC : C = (z-(m 2)^2)/4 := by
    have hfun (i j : V) : (fun S ↦ crosses S i j) = fun S ↦ (1 - v S i*v S j)/2 :=
      funext fun S ↦ crosses_eq S i j
    change Probability.FiniteProbability.covariance p _ _ = _
    rw [hfun, hfun, Probability.FiniteProbability.covariance_eq_sub hp,
      mean_cross p v m h hp ab, mean_cross p v m h hp cd, ← pow_two]
    exact covariance p v m h hp a b c d ab cd
  have h2V : 2 ≤ Fintype.card V := by
    simpa [card_pair ab] using card_le_univ ({a, b} : Finset V)
  have hN2 : (2:ℝ) ≤ N := by dsimp [N]; exact_mod_cast h2V
  have m0 : m 0 = 1 := by simpa [hp] using (h.2.2 ∅).symm
  have m2 : m 2 = -1/(N-1) := by
    have r := recurrence p v m h 1 (by omega)
    norm_num [m0] at r
    apply (eq_div_iff (by linarith : N-1 ≠ 0)).mpr
    change 1 + (N-1)*m 2 = 0 at r; linarith
  have ov := overlap p v m h hp
  have hN1 : N-1 ≠ 0 := by linarith
  refine ⟨fun he ↦ ?_, fun he ↦ ?_, fun he ↦ ?_⟩
  · have hz : z = 1 := by
      have hc : c ∈ ({a, b} : Finset V) := he ▸ by simp
      have hd : d ∈ ({a, b} : Finset V) := he ▸ by simp
      simp only [mem_insert, mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact absurd rfl cd
      · exact (ov c d c d).1
      · have := (ov c d c d).1; simp only at this ⊢; rw [← this]
        exact sum_congr rfl fun r _ ↦ by ring
      · exact absurd rfl cd
    rw [hC, hz, m2]; field_simp; ring
  · have hz : z = m 2 := by
      by_cases hac : a = c
      · subst c
        have hbd : b ≠ d := by intro hbd; rw [← hbd, inter_self, card_pair ab] at he; omega
        exact (ov a b d d).2.1 hbd
      by_cases had : a = d
      · subst d
        have hbc : b ≠ c := by
          intro hbc; rw [← hbc, pair_comm b a, inter_self, card_pair ab] at he; omega
        have := (ov a b c c).2.1 hbc; simp only at this; rw [← this]
        exact sum_congr rfl fun r _ ↦ by ring
      by_cases hbc : b = c
      · subst c
        have hda : a ≠ d := by
          intro hda; rw [← hda, pair_comm b a, inter_self, card_pair ab] at he; omega
        have := (ov b a d d).2.1 hda; simp only at this; rw [← this]
        exact sum_congr rfl fun r _ ↦ by ring
      by_cases hbd : b = d
      · subst d
        have := (ov b a c c).2.1 hac; simp only at this; rw [← this]
        exact sum_congr rfl fun r _ ↦ by ring
      exfalso
      have hdis : Disjoint ({a, b} : Finset V) {c, d} := by
        simp only [disjoint_insert_right, mem_insert, mem_singleton, not_or,
          disjoint_singleton_right]
        exact ⟨⟨Ne.symm hac, Ne.symm hbc⟩, Ne.symm had, Ne.symm hbd⟩
      rw [disjoint_iff_inter_eq_empty.mp hdis] at he; simp at he
    rw [hC, hz, m2]; field_simp; ring
  · have h4 : 4 ≤ Fintype.card V := by
      have := card_le_univ (({a, b} : Finset V) ∪ {c, d})
      rw [card_union_of_disjoint he, card_pair ab, card_pair cd] at this; exact this
    have hdist : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
        not_or] at he
      tauto
    have hz : z = m 4 := (ov a b c d).2.2 ab hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2 cd
    have mm := (moments p v m h hp h4).2
    have hN4 : (4:ℝ) ≤ N := by dsimp [N]; exact_mod_cast h4
    have hN3 : N-3 ≠ 0 := by linarith
    change m 4 = 3/((N-1)*(N-3)) at mm
    rw [hC, hz, mm, m2]; field_simp; ring

end MathlibExt.Combinatorics.BalancedCutCovariances
