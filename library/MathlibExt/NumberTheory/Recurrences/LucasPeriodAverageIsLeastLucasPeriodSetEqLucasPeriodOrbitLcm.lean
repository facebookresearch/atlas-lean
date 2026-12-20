/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Least multiples in `S(U)` and the orbit lcm

For a Lucas sequence with parameters `P` and `Q ≠ 0`, closing of the period orbit,
the orbit index `ω(n)` and the orbit lcm `L(n)` determine the least element of the
period set `S(U)` divisible by `n`. Least period-set multiples coprime to `P - Q - 1`
(or to `Q - 1` when `P - Q - 1 = 0`) lie in the average set `S'(U)` and have integral
averages.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.8.
-/

namespace MetaMathlibExt

@[expose] public section

/-- Period monotonicity: if `a ∣ b` then `π(a) ∣ π(b)`. -/
private theorem lucasUPeriod_dvd_of_dvd (params : LucasSequenceParams) (a b : ℕ)
    (h : a ∣ b) : lucasUPeriod params a ∣ lucasUPeriod params b := by
  obtain ⟨h0, h1⟩ := (lucasUPeriod_dvd_iff params b _).mp dvd_rfl
  have hab : ((a : ℕ) : ℤ) ∣ ((b : ℕ) : ℤ) := by exact_mod_cast h
  exact (lucasUPeriod_dvd_iff params a _).mpr ⟨hab.trans h0, hab.trans h1⟩

/-- Every orbit term divides any period-set multiple of `n`. -/
private theorem orbitTerm_dvd_of_mem_periodSet (params : LucasSequenceParams) (n x : ℕ)
    (hnx : n ∣ x) (hx : x ∈ lucasPeriodSet params) (i : ℕ) :
    (lucasUPeriod params)^[i] n ∣ x := by
  obtain ⟨-, -, hperiod⟩ := hx
  induction i with
  | zero =>
    simpa [Function.iterate_zero_apply] using hnx
  | succ i ih =>
    have h1 : lucasUPeriod params ((lucasUPeriod params)^[i] n) ∣
        lucasUPeriod params x :=
      lucasUPeriod_dvd_of_dvd params _ _ ih
    have h2 : (lucasUPeriod params)^[i + 1] n =
        lucasUPeriod params ((lucasUPeriod params)^[i] n) := by
      change (lucasUPeriod params)^[Nat.succ i] n = _
      rw [Function.iterate_succ_apply']
    rw [h2]
    exact h1.trans hperiod

/-- **Closing of the period orbit.** Let $U = U(P, Q)$ be the Lucas sequence with integer
parameters $P$ and $Q \ne 0$ (the paper's $U(a, b)$ with $a = P$ and $b = -Q$). For $m \ge 0$ let
$\pi_U(m)$ be the least $r > 0$ with $U_r \equiv 0$ and $U_{r+1} \equiv 1 \pmod m$ (congruence
modulo $0$ being equality), or $0$ if there is none, and let $\pi_U^i$ be its $i$-th iterate, with
$\pi_U^0(n) = n$. For natural numbers $n$ and $k$, the period orbit of $n$ closes at step $k$ when
$\pi_U^i(n)$ is coprime to $Q$ for every $0 \le i \le k$ and $\pi_U^{k+1}(n) = \pi_U^j(n)$ for
some $j \le k$.

The least such $k$ is the paper's $\omega(n)$, and "$\omega(n)$ exists" means that the period
orbit of $n$ closes at some step.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Remark 2.4. -/
def LucasPeriodOrbitCloses (params : LucasSequenceParams) (n k : ℕ) : Prop :=
  (∃ j ≤ k, (lucasUPeriod params)^[k + 1] n = (lucasUPeriod params)^[j] n) ∧
    ∀ i ≤ k, IsCoprime (((lucasUPeriod params)^[i] n : ℕ) : ℤ) params.q

/-- **The orbit index $\omega(n)$.** For a Lucas sequence $U = U(P, Q)$ and a natural number $n$,
$\omega(n)$ is the least natural number $k$ such that the period orbit of $n$ closes at step $k$,
and $\omega(n) = 0$ when there is no such $k$. Here $\pi_U(m)$ is the period of $U$ modulo $m$,
$\pi_U^i$ is its $i$-th iterate with $\pi_U^0(n) = n$, and the orbit of $n$ closes at step $k$
when $\pi_U^i(n)$ is coprime to $Q$ for all $i \le k$ and $\pi_U^{k+1}(n) = \pi_U^j(n)$ for some
$j \le k$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Remark 2.4. -/
noncomputable def lucasPeriodOrbitIndex (params : LucasSequenceParams) (n : ℕ) : ℕ :=
  sInf {k | LucasPeriodOrbitCloses params n k}

/-- **The orbit lcm $L(n)$.** For a Lucas sequence $U = U(P, Q)$ and a natural number $n$, let
$\pi_U(m)$ be the period of $U$ modulo $m$, with iterates $\pi_U^i$ and $\pi_U^0(n) = n$, and let
$\omega(n)$ be the orbit index of $n$ (the least step at which the period orbit of $n$ closes, or
$0$ if there is none). Then $L(n)$ is defined by

$$L(n) = \operatorname{lcm}\bigl(\pi_U^0(n), \pi_U^1(n), \ldots, \pi_U^{\omega(n)}(n)\bigr).$$

It is meaningful when $\omega(n)$ exists.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.8, equation
(2.14). -/
noncomputable def lucasPeriodOrbitLcm (params : LucasSequenceParams) (n : ℕ) : ℕ :=
  (Finset.range (lucasPeriodOrbitIndex params n + 1)).lcm fun i => (lucasUPeriod params)^[i] n

/-- The orbit lcm divides any period-set multiple of `n`. -/
private theorem orbitLcm_dvd_of_mem_periodSet (params : LucasSequenceParams) (n x : ℕ)
    (hnx : n ∣ x) (hx : x ∈ lucasPeriodSet params) :
    lucasPeriodOrbitLcm params n ∣ x := by
  unfold lucasPeriodOrbitLcm
  apply Finset.lcm_dvd
  intro i _
  exact orbitTerm_dvd_of_mem_periodSet params n x hnx hx i

/-- The orbit index closes when some step does. -/
private theorem orbitIndex_closes (params : LucasSequenceParams) (n : ℕ)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) :
    LucasPeriodOrbitCloses params n (lucasPeriodOrbitIndex params n) := by
  change sInf {k | LucasPeriodOrbitCloses params n k} ∈ {k | LucasPeriodOrbitCloses params n k}
  apply Nat.sInf_mem
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk⟩

/-- For `0 < n`, orbit terms up to a closing step are positive. -/
private theorem orbitTerm_pos_of_closes (params : LucasSequenceParams) (n k : ℕ)
    (hn : 0 < n) (hclose : LucasPeriodOrbitCloses params n k) :
    ∀ i, i ≤ k → 0 < (lucasUPeriod params)^[i] n := by
  intro i hi
  induction i with
  | zero =>
    simpa [Function.iterate_zero_apply] using hn
  | succ i ih =>
    have hi_le : i ≤ k := by omega
    have hpos : 0 < (lucasUPeriod params)^[i] n := ih hi_le
    have hcop : IsCoprime (((lucasUPeriod params)^[i] n : ℕ) : ℤ) params.q :=
      hclose.2 i hi_le
    obtain ⟨hπpos, -, -, -⟩ := lucasUPeriod_isPeriod_of_secondOrder params
      ((lucasUPeriod params)^[i] n) hpos hcop (lucasU params) (lucasU_add_two params)
    have h2 : (lucasUPeriod params)^[i + 1] n =
        lucasUPeriod params ((lucasUPeriod params)^[i] n) := by
      change (lucasUPeriod params)^[Nat.succ i] n = _
      rw [Function.iterate_succ_apply']
    rw [h2]
    exact hπpos

/-- For `0 < n`, the orbit lcm is positive when the orbit closes. -/
private theorem orbitLcm_pos (params : LucasSequenceParams) (n : ℕ) (hn : 0 < n)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) :
    0 < lucasPeriodOrbitLcm params n := by
  have hclose := orbitIndex_closes params n h
  have hpos := orbitTerm_pos_of_closes params n _ hn hclose
  unfold lucasPeriodOrbitLcm
  apply Nat.pos_of_ne_zero
  intro hzero
  rw [Finset.lcm_eq_zero_iff] at hzero
  obtain ⟨i, hi, hz⟩ := hzero
  rw [Finset.mem_range] at hi
  have hpi := hpos i (by omega)
  omega

/-- `n` divides the orbit lcm. -/
private theorem n_dvd_orbitLcm (params : LucasSequenceParams) (n : ℕ) :
    n ∣ lucasPeriodOrbitLcm params n := by
  unfold lucasPeriodOrbitLcm
  have h0 : (0 : ℕ) ∈ Finset.range (lucasPeriodOrbitIndex params n + 1) := by
    rw [Finset.mem_range]
    omega
  have hdvd := Finset.dvd_lcm (s := Finset.range (lucasPeriodOrbitIndex params n + 1))
    (f := fun i => (lucasUPeriod params)^[i] n) h0
  simpa [Function.iterate_zero_apply] using hdvd

/-- The orbit lcm is coprime to `Q` when the orbit closes. -/
private theorem orbitLcm_coprime (params : LucasSequenceParams) (n : ℕ)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) :
    IsCoprime ((lucasPeriodOrbitLcm params n : ℕ) : ℤ) params.q := by
  have hclose := orbitIndex_closes params n h
  have hprod : IsCoprime (((∏ i ∈ Finset.range (lucasPeriodOrbitIndex params n + 1),
      (lucasUPeriod params)^[i] n : ℕ)) : ℤ) params.q := by
    rw [Nat.cast_prod]
    apply IsCoprime.prod_left
    intro i hi
    rw [Finset.mem_range] at hi
    exact hclose.2 i (by omega)
  have hdvd : lucasPeriodOrbitLcm params n ∣
      ∏ i ∈ Finset.range (lucasPeriodOrbitIndex params n + 1),
        (lucasUPeriod params)^[i] n := by
    unfold lucasPeriodOrbitLcm
    apply Finset.lcm_dvd
    intro i hi
    exact Finset.dvd_prod_of_mem _ hi
  have hdvd_int : ((lucasPeriodOrbitLcm params n : ℕ) : ℤ) ∣
      (((∏ i ∈ Finset.range (lucasPeriodOrbitIndex params n + 1),
        (lucasUPeriod params)^[i] n : ℕ)) : ℤ) := by
    exact_mod_cast hdvd
  exact IsCoprime.of_isCoprime_of_dvd_left hprod hdvd_int

/-- Each orbit period divides the orbit lcm when the orbit closes. -/
private theorem orbitPeriod_dvd_orbitLcm (params : LucasSequenceParams) (n : ℕ)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) (i : ℕ)
    (hi : i ≤ lucasPeriodOrbitIndex params n) :
    lucasUPeriod params ((lucasUPeriod params)^[i] n) ∣ lucasPeriodOrbitLcm params n := by
  have hclose := orbitIndex_closes params n h
  have hrew : lucasUPeriod params ((lucasUPeriod params)^[i] n) =
      (lucasUPeriod params)^[i + 1] n := by
    change _ = (lucasUPeriod params)^[Nat.succ i] n
    rw [Function.iterate_succ_apply']
  rw [hrew]
  by_cases hle : i + 1 ≤ lucasPeriodOrbitIndex params n
  · unfold lucasPeriodOrbitLcm
    refine Finset.dvd_lcm ?_
    rw [Finset.mem_range]
    omega
  · have hi_eq : i = lucasPeriodOrbitIndex params n := by omega
    obtain ⟨j, hj_le, hj_eq⟩ := hclose.1
    have hi1 : i + 1 = lucasPeriodOrbitIndex params n + 1 := by omega
    rw [hi1, hj_eq]
    unfold lucasPeriodOrbitLcm
    refine Finset.dvd_lcm ?_
    rw [Finset.mem_range]
    omega

/-- When the orbit closes, for every `i ≤ lucasPeriodOrbitIndex params n` the `i`-th orbit term
divides `U(L)` and `U(L + 1) - 1`, where `L` is the orbit lcm. -/
private theorem orbitTerm_dvd_lucas_at_orbitLcm (params : LucasSequenceParams) (n : ℕ)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) (i : ℕ)
    (hi : i ≤ lucasPeriodOrbitIndex params n) :
    (((lucasUPeriod params)^[i] n : ℕ) : ℤ) ∣ lucasU params (lucasPeriodOrbitLcm params n) ∧
    (((lucasUPeriod params)^[i] n : ℕ) : ℤ) ∣
      lucasU params (lucasPeriodOrbitLcm params n + 1) - 1 := by
  exact (lucasUPeriod_dvd_iff params _ _).mp (orbitPeriod_dvd_orbitLcm params n h i hi)

/-- A `Finset.lcm` cast divides an integer when each term does. -/
private theorem finset_lcm_natCast_dvd_of_forall_dvd (s : Finset ℕ) (f : ℕ → ℕ) (z : ℤ)
    (h : ∀ i ∈ s, ((f i : ℕ) : ℤ) ∣ z) :
    ((s.lcm f : ℕ) : ℤ) ∣ z := by
  rw [Int.ofNat_dvd_left]
  apply Finset.lcm_dvd
  intro i hi
  rw [← Int.ofNat_dvd_left]
  exact h i hi

/-- The period of the orbit lcm divides it when the orbit closes. -/
private theorem orbitLcm_period_dvd (params : LucasSequenceParams) (n : ℕ)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) :
    lucasUPeriod params (lucasPeriodOrbitLcm params n) ∣ lucasPeriodOrbitLcm params n := by
  apply (lucasUPeriod_dvd_iff params _ _).mpr
  constructor
  · have hall : ∀ i ∈ Finset.range (lucasPeriodOrbitIndex params n + 1),
        (((lucasUPeriod params)^[i] n : ℕ) : ℤ) ∣
          lucasU params (lucasPeriodOrbitLcm params n) := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact (orbitTerm_dvd_lucas_at_orbitLcm params n h i (by omega)).1
    have hL := finset_lcm_natCast_dvd_of_forall_dvd
      (Finset.range (lucasPeriodOrbitIndex params n + 1))
      (fun i => (lucasUPeriod params)^[i] n)
      (lucasU params (lucasPeriodOrbitLcm params n)) hall
    simpa [lucasPeriodOrbitLcm] using hL
  · have hall : ∀ i ∈ Finset.range (lucasPeriodOrbitIndex params n + 1),
        (((lucasUPeriod params)^[i] n : ℕ) : ℤ) ∣
          lucasU params (lucasPeriodOrbitLcm params n + 1) - 1 := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact (orbitTerm_dvd_lucas_at_orbitLcm params n h i (by omega)).2
    have hL := finset_lcm_natCast_dvd_of_forall_dvd
      (Finset.range (lucasPeriodOrbitIndex params n + 1))
      (fun i => (lucasUPeriod params)^[i] n)
      (lucasU params (lucasPeriodOrbitLcm params n + 1) - 1) hall
    simpa [lucasPeriodOrbitLcm] using hL

/-- Period-set members coprime to `P - Q - 1` have integral averages. -/
private theorem averages_of_periodSet_of_coprime_sub (params : LucasSequenceParams) (c : ℕ)
    (hc : c ∈ lucasPeriodSet params) (hab : params.p - params.q - 1 ≠ 0)
    (hcop : IsCoprime (c : ℤ) (params.p - params.q - 1)) :
    lucasAllAveragesIntegral params c ∧ c ∈ lucasAverageSet params := by
  obtain ⟨hc_pos, hc_q, hc_period⟩ := hc
  have hcop_prod : IsCoprime (c : ℤ) (params.q * (params.p - params.q - 1)) :=
    hc_q.mul_right hcop
  obtain ⟨-, hsum⟩ := secondOrder_sum_dvd_of_period_dvd params hab c hc_pos hcop_prod
  have hInt : lucasAllAveragesIntegral params c := by
    intro w hw
    exact hsum c hc_period w hw
  have havg : c ∈ lucasAverageSet params := by
    refine ⟨⟨hc_pos, hc_q, hc_period⟩, ?_⟩
    exact hInt _ (lucasU_add_two params)
  exact ⟨hInt, havg⟩

/-- Period-set members with `P - Q - 1 = 0` coprime to `Q - 1` have integral averages. -/
private theorem averages_of_periodSet_of_coprime_sub_eq_zero (params : LucasSequenceParams)
    (c : ℕ) (hc : c ∈ lucasPeriodSet params) (hab : params.p - params.q - 1 = 0)
    (hcop : IsCoprime (c : ℤ) (params.q - 1)) :
    lucasAllAveragesIntegral params c ∧ c ∈ lucasAverageSet params := by
  obtain ⟨hc_pos, hc_q, hc_period⟩ := hc
  by_cases hq : params.q = 1
  · have hq1 : params.q - 1 = 0 := by omega
    rw [hq1] at hcop
    have hunit : IsUnit (c : ℤ) := isCoprime_zero_right.mp hcop
    have hnat : (c : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    have hc1 : c = 1 := by simpa using hnat
    subst hc1
    constructor
    · intro w _
      simp
    · refine ⟨⟨hc_pos, ?_, hc_period⟩, ?_⟩
      · simpa using isCoprime_one_left
      · simp
  · have hp : params.p = params.q + 1 := by omega
    have hq1 : params.q - 1 ≠ 0 := by omega
    have hsq : (params.q - 1) ^ 2 ≠ 0 := by
      rw [pow_two]
      exact mul_ne_zero hq1 hq1
    have hD : params.p ^ 2 - 4 * params.q ≠ 0 := by
      have heq : params.p ^ 2 - 4 * params.q = (params.q - 1) ^ 2 := by
        rw [hp]
        ring
      rw [heq]
      exact hsq
    have hInt : lucasAllAveragesIntegral params c := by
      intro w hw
      have hfw := (secondOrder_sum_formula params hD w hw).2 hab c
      have hU1 : (c : ℤ) ∣ lucasU params (c + 1) - 1 :=
        ((lucasUPeriod_dvd_iff params c c).mp hc_period).2
      have hRHS : (c : ℤ) ∣ (w 1 - w 0) * lucasU params (c + 1) -
          (c : ℤ) * (w 1 - params.q * w 0) + w 0 - w 1 := by
        have h1 : (c : ℤ) ∣ (w 1 - w 0) * (lucasU params (c + 1) - 1) :=
          dvd_mul_of_dvd_right hU1 _
        have h2 : (c : ℤ) ∣ (c : ℤ) * (w 1 - params.q * w 0) :=
          dvd_mul_right _ _
        have heq : (w 1 - w 0) * lucasU params (c + 1) -
            (c : ℤ) * (w 1 - params.q * w 0) + w 0 - w 1 =
            (w 1 - w 0) * (lucasU params (c + 1) - 1) -
              (c : ℤ) * (w 1 - params.q * w 0) := by
          ring
        rw [heq]
        exact dvd_sub h1 h2
      have hdiv : (c : ℤ) ∣ (params.q - 1) * ∑ i ∈ Finset.Icc 1 c, w i := by
        rw [hfw]
        exact hRHS
      exact hcop.dvd_of_dvd_mul_left hdiv
    have havg : c ∈ lucasAverageSet params := by
      refine ⟨⟨hc_pos, hc_q, hc_period⟩, ?_⟩
      exact hInt _ (lucasU_add_two params)
    exact ⟨hInt, havg⟩

/-- **Least multiples in $S(U)$ and the orbit lcm $L(n)$.** Let $P$ and $Q \ne 0$ be integers and
$U$ the Lucas sequence given by $U_0 = 0$, $U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$. Let
$\pi_U(m)$ be the period of $U$ modulo $m$ and $\pi_U^i$ its $i$-th iterate, with
$\pi_U^0(m) = m$. Let $S(U)$ be the set of positive integers $m$ coprime to $Q$ with
$\pi_U(m) \mid m$, let $S'(U)$ be the set of $m \in S(U)$ with $m \mid U_1 + \dots + U_m$, and
say that a natural number $x$ has integral averages if $x \mid w_1 + \dots + w_x$ for every
integer sequence $(w_k)_{k \ge 0}$ with $w_{k+2} = P w_{k+1} - Q w_k$ for all $k$. Let $n > 0$.
If the period orbit of $n$ closes at some step $k$, meaning that $\pi_U^i(n)$ is coprime to $Q$
for all $i \le k$ and $\pi_U^{k+1}(n) = \pi_U^j(n)$ for some $j \le k$, then the least element of
$S(U)$ divisible by $n$ is $L(n) = \operatorname{lcm}(\pi_U^0(n), \dots, \pi_U^{\omega(n)}(n))$,
where $\omega(n)$ is the least such $k$. Moreover, if $c$ is the least element of $S(U)$
divisible by $n$, and either $P - Q - 1 \ne 0$ and $\gcd(c, P - Q - 1) = 1$, or $P - Q - 1 = 0$
and $\gcd(c, Q - 1) = 1$, then $c$ is also the least element of $S'(U)$ divisible by $n$, and $c$
has integral averages.

In the paper's notation $a = P$ and $b = -Q$, so $P - Q - 1 = a + b - 1$ and $Q - 1 = -b - 1$;
the paper's hypothesis $\gcd(n, b) = 1$ is the case $i = 0$ of the closing condition.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.8
(`integers-2024-A36-thm-2-8`). -/
public theorem isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm
    (params : LucasSequenceParams) (n : ℕ) (hn : 0 < n) :
    ((∃ k, LucasPeriodOrbitCloses params n k) →
      IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} (lucasPeriodOrbitLcm params n)) ∧
    ∀ c, IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c →
      ((params.p - params.q - 1 ≠ 0 ∧ IsCoprime (c : ℤ) (params.p - params.q - 1)) ∨
          (params.p - params.q - 1 = 0 ∧ IsCoprime (c : ℤ) (params.q - 1))) →
      IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} c ∧ lucasAllAveragesIntegral params c := by
  constructor
  · intro h
    have hpos := orbitLcm_pos params n hn h
    have hcop := orbitLcm_coprime params n h
    have hper := orbitLcm_period_dvd params n h
    have hnL := n_dvd_orbitLcm params n
    refine ⟨⟨hnL, hpos, hcop, hper⟩, ?_⟩
    intro x hx
    obtain ⟨hnx, hx_mem⟩ := hx
    have ⟨hx_pos, _, _⟩ := hx_mem
    have hdvd := orbitLcm_dvd_of_mem_periodSet params n x hnx hx_mem
    exact Nat.le_of_dvd hx_pos hdvd
  · intro c hc_le hcond
    obtain ⟨⟨hnc, hc_mem⟩, hc_min⟩ := hc_le
    have hres : lucasAllAveragesIntegral params c ∧ c ∈ lucasAverageSet params := by
      rcases hcond with ⟨hab, hcop⟩ | ⟨hab, hcop⟩
      · exact averages_of_periodSet_of_coprime_sub params c hc_mem hab hcop
      · exact averages_of_periodSet_of_coprime_sub_eq_zero params c hc_mem hab hcop
    obtain ⟨hInt, havg⟩ := hres
    have hmem : c ∈ {x | n ∣ x ∧ x ∈ lucasAverageSet params} := ⟨hnc, havg⟩
    have hmin : c ∈ lowerBounds {x | n ∣ x ∧ x ∈ lucasAverageSet params} := by
      intro x hx
      obtain ⟨hnx, hx_avg⟩ := hx
      obtain ⟨hx_mem, -⟩ := hx_avg
      exact hc_min ⟨hnx, hx_mem⟩
    exact ⟨⟨hmem, hmin⟩, hInt⟩

end

end MetaMathlibExt
