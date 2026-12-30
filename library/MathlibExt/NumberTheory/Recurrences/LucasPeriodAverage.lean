/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import MathlibExt.Data.Finset.PeriodicCount
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Periods and sums of second-order recurrences

For a positive modulus coprime to $Q$, the recurrence step permutes pairs of residues.
The full Lucas period preserves every solution, and the restricted period multiplies every
solution by the same Lucas term. If the modulus is also coprime to $P-Q-1$, telescoping shows
that it divides the sum over any whole number of periods. The average set is closed under
least common multiples. For members of that set, any whole number of blocks has sum divisible
by the member, both for the Lucas sequence and for any recurrence with the same parameters.
If $P=Q+1$, $Q\neq\pm1$ and the pair is nondegenerate, the first-order recurrence
$U_{n+1}=Q U_n+1$ gives equality of the two periods at every positive modulus coprime to $Q$.
For a nondegenerate pair with $d=\gcd(P,Q)>1$, the Lucas average at a positive index $n$
is not integral if $\gcd(n,d)>1$.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, pp. 1–41,
  Theorem 1.1 and Section 2, especially Theorem 2.5 (p. 13), which uses Theorem 2.4
  (p. 12) for the closure of the period set; Theorem 3.3 (p. 33) and its first-order
  recurrence (3.1), https://math.colgate.edu/~integers/y36/y36.pdf.
* Theorem 2.13 (p. 22) from the same article gives the nonintegral-average result.
* The proof for $P=Q+1$ uses `lucasUPeriod_isPeriod_of_secondOrder` and `lucasUPeriod_dvd_iff`
  from this module.
* Theorem 2.7 (p. 15) of the same article combines the full-block divisibility in Theorem 2.5
  with divisibility obtained by summing a recurrence that repeats modulo $n$ from index $1$.
  The block-sum identity is `ModularCurve.CupPairing.OrbitSum.sum_range_mul_of_periodic`,
  in `MathlibExt.Data.Finset.PeriodicCount`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Period of a Lucas sequence modulo $m$.** For a Lucas sequence $U = U(P, Q)$ and a natural
number $m$, the least period $\pi_U(m)$ of $U$ modulo $m$ is the minimal period of the pair
$(0, 1)$ under the map $(x, y) \mapsto (y, P y - Q x)$ on pairs of residues modulo $m$, that is,
the least $r > 0$ with $U_r \equiv 0 \pmod m$ and $U_{r+1} \equiv 1 \pmod m$, and $0$ if there
is no such $r$.

For $m > 0$, $\pi_U(m) = 0$ exactly when $U$ is not purely periodic modulo $m$, that is, when
$\gcd(m, Q) > 1$. For $m = 0$ the residues are integers and the congruences are equalities; this
value has no meaning in the paper (for the Fibonacci sequence it is $0$).

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Section 1, equation
(1.11). -/
noncomputable def lucasUPeriod (params : LucasSequenceParams) (m : ℕ) : ℕ :=
  Function.minimalPeriod
    (fun x : ZMod m × ZMod m => (x.2, (params.p : ZMod m) * x.2 - (params.q : ZMod m) * x.1))
    (0, 1)

/-- **Restricted period of a Lucas sequence modulo $m$.** For a Lucas sequence $U = U(P, Q)$ and
a natural number $m$, the least restricted period $\rho_U(m)$ of $U$ modulo $m$ is the least
$s > 0$ such that $m \mid U_s$ and $U_{s+1}$ is coprime to $m$, and $0$ if there is no such $s$.

In the paper's terms, $U_{s+1} \equiv M \pmod m$ for a multiplier $M$ coprime to $m$; for
$s = \rho_U(m)$ this $U_{s+1}$ is the multiplier $M_U(m)$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Section 1, equations
(1.10) and (1.12). -/
noncomputable def lucasURestrictedPeriod (params : LucasSequenceParams) (m : ℕ) : ℕ :=
  sInf {s : ℕ | 0 < s ∧ (m : ℤ) ∣ lucasU params s ∧ IsCoprime (lucasU params (s + 1)) (m : ℤ)}

/-- **Upper bound on a restricted Lucas period.** A positive index $r$ with $m\mid U_r$
and $U_{r+1}$ coprime to $m$ is at least the restricted period modulo $m$. -/
public theorem lucasURestrictedPeriod_le_of_return (params : LucasSequenceParams) (m r : ℕ)
    (hr : 0 < r) (hzero : (m : ℤ) ∣ lucasU params r)
    (hcop : IsCoprime (lucasU params (r + 1)) (m : ℤ)) :
    lucasURestrictedPeriod params m ≤ r :=
  Nat.sInf_le ⟨hr, hzero, hcop⟩

/-- **Moduli divisible by their Lucas period.** For the Lucas sequence $U$ with integer
parameters $P$ and $Q \ne 0$ ($U_0 = 0$, $U_1 = 1$, $U_{j+2} = P U_{j+1} - Q U_j$), $S(U)$ is
the set of positive integers $n$ coprime to $Q$ such that the period $\pi_U(n)$ of $U$ modulo
$n$ divides $n$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Remark 2.2. -/
def lucasPeriodSet (params : LucasSequenceParams) : Set ℕ :=
  {n | 0 < n ∧ IsCoprime (n : ℤ) params.q ∧ lucasUPeriod params n ∣ n}

/-- **Average set of a Lucas sequence.** Let $U$ be the Lucas sequence with parameters $P$ and
$Q \ne 0$, given by $U_0 = 0$, $U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$, and let $S(U)$ be the
set of positive integers $n$ coprime to $Q$ such that the period $\pi_U(n)$ of $U$ modulo $n$
divides $n$. The average set $S'(U)$ is the set of $n \in S(U)$ with $n \mid U_1 + \dots + U_n$,
that is, those $n \in S(U)$ for which the average $(U_1 + \dots + U_n)/n$ is an integer.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Remark 2.2. -/
def lucasAverageSet (params : LucasSequenceParams) : Set ℕ :=
  {n | n ∈ lucasPeriodSet params ∧ (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i}

/-- **Integral averages of all recurrences.** For integers $P$ and $Q \ne 0$ and a natural number
$n$, the property that $n$ has integral averages means that every integer sequence
$(w_k)_{k \ge 0}$ with $w_{k+2} = P w_{k+1} - Q w_k$ for all $k$ satisfies
$n \mid w_1 + \dots + w_n$; for $n > 0$ this says that the average
$A_W(n) = (w_1 + \dots + w_n)/n$ is an integer.

In the paper's notation $a = P$ and $b = -Q$, so the recurrence reads
$w_{k+2} = a w_{k+1} + b w_k$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Section 2 (definition of
`B_W(n)` and `A_W(n)`). -/
def lucasAllAveragesIntegral (params : LucasSequenceParams) (n : ℕ) : Prop :=
  ∀ w : ℕ → ℤ, (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
    (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, w i

namespace lucasUPeriod_isPeriod_of_secondOrder

variable {R : Type*} [CommRing R]

private def step (p q : R) (x : R × R) : R × R := (x.2, p * x.2 - q * x.1)

private theorem iterate_pair {p q : R} (w : ℕ → R)
    (hw : ∀ k, w (k + 2) = p * w (k + 1) - q * w k) (r : ℕ) :
    (step p q)^[r] (w 0, w 1) = (w r, w (r + 1)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Prod.ext rfl (hw r).symm

/-- If the Lucas pair returns up to a scalar, so does every initial pair. -/
private theorem scaled_pair {p q c : R} {r : ℕ} (hr : (step p q)^[r] (0, 1) = (0, c))
    (w : ℕ → R) (hw : ∀ k, w (k + 2) = p * w (k + 1) - q * w k) :
    (w r, w (r + 1)) = (c * w 0, c * w 1) := by
  -- This linear change of initial values sends (0, 1) to the initial pair of w.
  let g (x : R × R) := (w 0 * x.2 + (w 1 - p * w 0) * x.1, w 1 * x.2 - q * w 0 * x.1)
  have comm : Function.Commute g (step p q) := by
    intro x
    apply Prod.ext <;> dsimp [g, step] <;> ring
  have h := comm.iterate_right r (0, 1)
  rw [hr, show g (0, 1) = (w 0, w 1) by simp [g], iterate_pair w hw] at h
  simpa [g, mul_comm] using h.symm

private theorem period_pos (params : LucasSequenceParams) (m : ℕ) (hm : 0 < m)
    (hmb : IsCoprime (m : ℤ) params.q) : 0 < lucasUPeriod params m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hq : IsUnit (params.q : ZMod m) := by
    simpa [ZMod.natCast_self, isCoprime_zero_left] using hmb.intCast (R := ZMod m)
  have hinj : Function.Injective (step (params.p : ZMod m) (params.q : ZMod m)) := by
    intro x y h
    have h₂ : x.2 = y.2 := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    dsimp [step] at h₁
    rw [h₂] at h₁
    exact Prod.ext (hq.mul_left_cancel (sub_right_inj.mp h₁)) h₂
  exact Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts (0, 1))

/-- **Boundary terms over whole periods.** If the period $\pi_U(n)$ of the Lucas sequence
$U(P, Q)$ modulo a natural number $n$ divides $r$, then every integer sequence $w$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$ satisfies $n \mid w_{r+1} - w_1 - Q (w_r - w_0)$. -/
private theorem secondOrder_boundary_dvd_of_period_dvd (params : LucasSequenceParams) (n r : ℕ)
    (hr : lucasUPeriod params n ∣ r) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    (n : ℤ) ∣ w (r + 1) - w 1 - params.q * (w r - w 0) := by
  let v (k : ℕ) : ZMod n := w k
  have hv (k : ℕ) : v (k + 2) = params.p * v (k + 1) - params.q * v k := by
    simp [v, hw k]
  have hperiod := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hr
  have hreturn : (v r, v (r + 1)) = (v 0, v 1) := by
    simpa using scaled_pair (c := 1) hperiod v hv
  obtain ⟨h₀, h₁⟩ := Prod.mk.inj hreturn
  simp [v] at h₀ h₁
  simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, h₀, h₁]

end lucasUPeriod_isPeriod_of_secondOrder

open lucasUPeriod_isPeriod_of_secondOrder in
/-- **Periods of second-order recurrences modulo $m$.** Let $U$ be the Lucas sequence with
integer parameters $P$ and $Q \neq 0$, let $m$ be a positive integer with $\gcd(m, Q) = 1$, and
write $\pi(m)$ and $\rho(m)$ for the period and the restricted period of $U$ modulo $m$. Then
$\pi(m) > 0$ and $\rho(m) > 0$, and every integer sequence $w$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$ satisfies $w_{n + \pi(m)} \equiv w_n \pmod m$ and
$w_{n + \rho(m)} \equiv U_{\rho(m) + 1} w_n \pmod m$ for every natural number $n$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 1.1
(`integers-2024-A36-thm-1-1`). -/
theorem lucasUPeriod_isPeriod_of_secondOrder (params : LucasSequenceParams)
    (m : ℕ) (hm : 0 < m) (hmb : IsCoprime (m : ℤ) params.q) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    0 < lucasUPeriod params m ∧ 0 < lucasURestrictedPeriod params m ∧
    (∀ n, w (n + lucasUPeriod params m) ≡ w n [ZMOD m]) ∧
    (∀ n, w (n + lucasURestrictedPeriod params m) ≡
      lucasU params (lucasURestrictedPeriod params m + 1) * w n [ZMOD m]) := by
  let π := lucasUPeriod params m
  let ρ := lucasURestrictedPeriod params m
  let u (k : ℕ) : ZMod m := lucasU params k
  let f := step (params.p : ZMod m) (params.q : ZMod m)
  have orbit (k : ℕ) : f^[k] (0, 1) = (u k, u (k + 1)) := by
    have hu (j : ℕ) : u (j + 2) = params.p * u (j + 1) - params.q * u j := by
      simp [u, lucasU_add_two]
    simpa [u, lucasU, f] using iterate_pair u hu k
  have hπ : f^[π] (0, 1) = (0, 1) := Function.iterate_minimalPeriod
  have hπpos := period_pos params m hm hmb
  obtain ⟨hu₀, hu₁⟩ := Prod.mk.inj ((orbit π).symm.trans hπ)
  -- The full period witnesses nonemptiness in the definition of the restricted period.
  have hcop : IsCoprime (lucasU params (π + 1)) (m : ℤ) := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (lucasU params (π + 1)) m).mp
      (by simpa [u] using hu₁.symm)
    simpa using IsCoprime.add_one_left_of_dvd hd
  have hmem : π ∈ {s : ℕ | 0 < s ∧ (m : ℤ) ∣ lucasU params s ∧
      IsCoprime (lucasU params (s + 1)) (m : ℤ)} :=
    ⟨hπpos, (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hu₀, hcop⟩
  obtain ⟨hρpos, hρdvd, -⟩ := Nat.sInf_mem ⟨π, hmem⟩
  have shift (r : ℕ) (c : ZMod m) (hr : f^[r] (0, 1) = (0, c)) (n : ℕ) :
      (w (n + r) : ZMod m) = c * w n := by
    let v (k : ℕ) : ZMod m := w (n + k)
    have hv (k : ℕ) : v (k + 2) = params.p * v (k + 1) - params.q * v k := by
      simp [v, ← Nat.add_assoc, hw]
    exact congrArg Prod.fst (scaled_pair hr v hv)
  refine ⟨hπpos, hρpos, fun n => ?_, fun n => ?_⟩
  · exact (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simpa using shift π 1 hπ n)
  · have hρ : f^[ρ] (0, 1) = (0, u (ρ + 1)) := by
      rw [orbit, show u ρ = 0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hρdvd]
    exact (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simpa [u] using shift ρ _ hρ n)

namespace secondOrder_sum_dvd_of_period_dvd

variable {R : Type*} [CommRing R]

private theorem mul_sum {p q : R} (w : ℕ → R)
    (hw : ∀ k, w (k + 2) = p * w (k + 1) - q * w k) (r : ℕ) :
    (p - q - 1) * ∑ i ∈ Finset.Icc 1 r, w i = w (r + 1) - w 1 - q * (w r - w 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 r), mul_add, ih, hw r]
    ring

end secondOrder_sum_dvd_of_period_dvd

/-!
## Lucas sum identities

For integer parameters $P$ and $Q \ne 0$, the two identities for the sum of the first $n$
Lucas terms hold for every $n \ge 0$. They use $P-Q-1$ when it is nonzero and $Q-1$ when
$P-Q-1=0$. The identities clear denominators, so the second also applies to the repeated
root case $(P,Q)=(2,1)$.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, pp. 1–41,
  Corollary 2.1 (i)–(ii), p. 10, and Theorem 2.2, equations (2.1)–(2.2), p. 9.
  <https://math.colgate.edu/~integers/y36/y36.pdf#page=10>
* Dan Kalman and Robert Mena, *The Fibonacci Numbers—Exposed*, Mathematics Magazine 76
  (2003), pp. 167–181, especially pp. 176–177, is the source cited there for the
  general recurrence sums. The proof below instead telescopes the recurrence directly.
-/

open secondOrder_sum_dvd_of_period_dvd in
/-- **Sum of the first $n$ terms of a Lucas sequence.** Let $U$ be the Lucas sequence
$U_0 = 0$, $U_1 = 1$, $U_{j+2} = P U_{j+1} - Q U_j$ with integer parameters $P$ and $Q \ne 0$,
and let $B(n) = U_1 + \cdots + U_n$. For every $n \ge 0$: if $P - Q - 1 \ne 0$, then
$(P - Q - 1) B(n) = U_{n+1} - 1 - Q U_n$; if $P - Q - 1 = 0$, then
$(Q - 1) B(n) = U_{n+1} - 1 - n$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.1
(`integers-2024-A36-cor-2-1`). -/
public theorem lucasU_sum_formula (params : LucasSequenceParams) (n : ℕ) :
    (params.p - params.q - 1 ≠ 0 →
      (params.p - params.q - 1) * ∑ i ∈ Finset.Icc 1 n, lucasU params i =
        lucasU params (n + 1) - 1 - params.q * lucasU params n) ∧
    (params.p - params.q - 1 = 0 →
      (params.q - 1) * ∑ i ∈ Finset.Icc 1 n, lucasU params i = lucasU params (n + 1) - 1 - n) := by
  have htel (k : ℕ) := mul_sum (lucasU params) (lucasU_add_two params) k
  simp only [lucasU_zero, lucasU_one, sub_zero] at htel
  constructor
  · intro _
    exact htel n
  · intro hab
    simp only [hab, zero_mul] at htel
    induction n with
    | zero => simp [lucasU_one]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih, Nat.cast_succ]
      linear_combination htel (n + 1)

-- The source assumes the factor is nonzero. Coprimality already suffices for cancellation.
set_option linter.unusedVariables false in
open secondOrder_sum_dvd_of_period_dvd lucasUPeriod_isPeriod_of_secondOrder in
/-- **Sums of a second-order recurrence over whole periods.** Let $P, Q$ be integers with $Q \ne 0$,
let $U = U(P, Q)$ be their Lucas sequence, write $a = P$ and $b = -Q$, and suppose
$a + b - 1 \ne 0$. Let $n > 0$ be coprime to $b(a + b - 1)$, and let $\pi_U(n)$ be the period of
$U$ modulo $n$: the least $r > 0$ with $U_r \equiv 0$ and $U_{r+1} \equiv 1 \pmod n$, or $0$ if
there is none. Then $\pi_U(n) > 0$, and for every $r \ge 0$ divisible by $\pi_U(n)$ and every
integer sequence $w$ with $w_{k+2} = a w_{k+1} + b w_k$ for all $k \ge 0$, $n$ divides
$w_1 + \dots + w_r$.

Part (ii) of the corollary is false as printed and is omitted: for $(a, b) = (-6, 7)$, so that
$a + b - 1 = 0$, the number $n = 3$ is coprime to $7 \cdot (-8)$ and $\pi_U(3) = 2$, but
$U_1 + U_2 = 1 - 6 = -5$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.2
(`integers-2024-A36-cor-2-2`). -/
theorem secondOrder_sum_dvd_of_period_dvd (params : LucasSequenceParams)
    (hab : params.p - params.q - 1 ≠ 0) (n : ℕ) (hn : 0 < n)
    (hcop : IsCoprime (n : ℤ) (params.q * (params.p - params.q - 1))) :
    0 < lucasUPeriod params n ∧
    ∀ r, lucasUPeriod params n ∣ r → ∀ w : ℕ → ℤ,
      (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 r, w i := by
  refine ⟨period_pos params n hn hcop.of_mul_right_left, ?_⟩
  intro r hr w hw
  apply hcop.of_mul_right_right.dvd_of_dvd_mul_left
  rw [mul_sum w hw]
  exact secondOrder_boundary_dvd_of_period_dvd params n r hr w hw

-- The discriminant hypothesis is retained from the source, but the identities do not need it.
set_option linter.unusedVariables false in
open secondOrder_sum_dvd_of_period_dvd lucasUPeriod_isPeriod_of_secondOrder in
/-- **Sum formula for second-order recurrences.** Let $P, Q$ be integers with $Q \ne 0$ and
$P^2 - 4Q \ne 0$, let $U = U(P, Q)$ be their Lucas sequence, write $a = P$ and $b = -Q$, and let
$w$ be an integer sequence with $w_{k+2} = a w_{k+1} + b w_k$ for all $k \ge 0$. For $n \ge 0$
let $B(n) = w_1 + \dots + w_n$, and for $n > 0$ let $\pi_U(n)$ be the period of $U$ modulo $n$:
the least $r > 0$ with $U_r \equiv 0$ and $U_{r+1} \equiv 1 \pmod n$, or $0$ if there is none.
If $a + b - 1 \ne 0$, then for every $n \ge 0$

$$(a + b - 1) B(n) = w_{n+1} - w_1 + b (w_n - w_0),$$

and for every $n > 0$ coprime to $b$ and every $r \ge 0$ divisible by $\pi_U(n)$, $n$ divides
$w_{r+1} - w_1 + b (w_r - w_0)$. If $a + b - 1 = 0$, then for every $n \ge 0$

$$(-b - 1) B(n) = (w_1 - w_0) U_{n+1} - n (w_1 + b w_0) + w_0 - w_1.$$

The congruence $K(s) \equiv 0 \pmod n$ claimed in part (ii) of the source, for the source's
quantity $K(s)$, is false as printed and is omitted: for $(a, b) = (-6, 7)$, $w = U$ and $n = 3$
one has $\gcd(3, 7) = 1$ and $\pi_U(3) = 2$, but $K(2) = 40$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.2
(`integers-2024-A36-thm-2-2`). -/
public theorem secondOrder_sum_formula (params : LucasSequenceParams)
    (hD : params.p ^ 2 - 4 * params.q ≠ 0) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    (params.p - params.q - 1 ≠ 0 →
      (∀ n, (params.p - params.q - 1) * ∑ i ∈ Finset.Icc 1 n, w i =
        w (n + 1) - w 1 - params.q * (w n - w 0)) ∧
      ∀ n r : ℕ, 0 < n → IsCoprime (n : ℤ) params.q → lucasUPeriod params n ∣ r →
        (n : ℤ) ∣ w (r + 1) - w 1 - params.q * (w r - w 0)) ∧
    (params.p - params.q - 1 = 0 →
      ∀ n : ℕ, (params.q - 1) * ∑ i ∈ Finset.Icc 1 n, w i =
        (w 1 - w 0) * lucasU params (n + 1) - n * (w 1 - params.q * w 0) + w 0 - w 1) := by
  constructor
  · intro _
    exact ⟨mul_sum w hw, fun n r _ _ hr =>
      secondOrder_boundary_dvd_of_period_dvd params n r hr w hw⟩
  · intro hab n
    have hu (k : ℕ) : lucasU params (k + 1) - params.q * lucasU params k = 1 := by
      have htel := mul_sum (lucasU params) (lucasU_add_two params) k
      simp only [hab, zero_mul, lucasU, sub_zero] at htel
      linear_combination -htel
    have hlinear (k : ℕ) : w k = (w 1 - w 0) * lucasU params k + w 0 := by
      induction k using Nat.twoStepInduction with
      | zero => simp [lucasU]
      | one => simp [lucasU]
      | more k ih₀ ih₁ =>
        rw [hw k, lucasU_add_two, ih₀, ih₁]
        linear_combination w 0 * hab
    induction n with
    | zero => simp [lucasU]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih, hlinear (n + 1)]
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination -(w 1 - w 0) * hu (n + 1)

open lucasUPeriod_isPeriod_of_secondOrder in
/-- **Return of the Lucas pair.** For a Lucas sequence with integer parameters $P,Q$ with
$Q\ne0$, a natural index $r$ is divisible by the minimal period modulo a natural number $m$
exactly when $m \mid U_r$ and $m \mid U_{r+1}-1$. For $m=0$, these are integer equalities.
The period is $0$ if the pair never returns at a positive index (for $m>0$, exactly when
$\gcd(m,Q)>1$). In that case both sides hold only for $r=0$. -/
public theorem lucasUPeriod_dvd_iff (params : LucasSequenceParams) (m r : ℕ) :
    lucasUPeriod params m ∣ r ↔
      ((m : ℤ) ∣ lucasU params r) ∧ (m : ℤ) ∣ lucasU params (r + 1) - 1 := by
  let u (k : ℕ) : ZMod m := lucasU params k
  have hu (k : ℕ) : u (k + 2) = params.p * u (k + 1) - params.q * u k := by
    simp [u, lucasU_add_two]
  have hu₀ : lucasU params 0 = 0 := rfl
  have hu₁ : lucasU params 1 = 1 := rfl
  have horbit : (step (params.p : ZMod m) (params.q : ZMod m))^[r] (0, 1) =
      (u r, u (r + 1)) := by
    simpa only [u, hu₀, hu₁, Int.cast_zero, Int.cast_one] using iterate_pair u hu r
  change Function.minimalPeriod (step (params.p : ZMod m) (params.q : ZMod m)) (0, 1) ∣ r ↔ _
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change (step (params.p : ZMod m) (params.q : ZMod m))^[r] (0, 1) = (0, 1) ↔ _
  rw [horbit, Prod.mk.injEq]
  refine and_congr (ZMod.intCast_zmod_eq_zero_iff_dvd _ m) ?_
  rw [eq_comm]
  simpa only [u, Int.cast_one] using ZMod.intCast_eq_intCast_iff_dvd_sub 1 (lucasU params (r + 1)) m

/-- **Lucas sequences with $P = Q + 1$.** Let $U$ be the Lucas sequence with integer parameters
$P$ and $Q$, where $P = Q + 1$, $Q \neq \pm 1$ and the pair $(P, Q)$ is nondegenerate, and write
$\pi(n)$ and $\rho(n)$ for the period and the restricted period of $U$ modulo $n$. Then
$P^2 - 4Q = (Q - 1)^2$; for every natural number $n$, $(Q - 1) U_n = Q^n - 1$ and
$U_{n+1} = Q U_n + 1$; $U_i \equiv 1 \pmod Q$ for every $i \ge 1$; and $\pi(n) = \rho(n)$ for
every positive integer $n$ with $\gcd(n, Q) = 1$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 3.3
(`integers-2024-A36-thm-3-3`). -/
public theorem lucasUPeriod_eq_restricted_of_p_eq_q_add_one
    (params : LucasSequenceParams) (hp : params.p = params.q + 1) (hq1 : params.q ≠ 1)
    (hq2 : params.q ≠ -1) (hnd : IsNondegenerateLucasPair params.p params.q) :
    params.p ^ 2 - 4 * params.q = (params.q - 1) ^ 2 ∧
    (∀ n, (params.q - 1) * lucasU params n = params.q ^ n - 1) ∧
    (∀ n, lucasU params (n + 1) = params.q * lucasU params n + 1) ∧
    (∀ i, 1 ≤ i → lucasU params i ≡ 1 [ZMOD params.q]) ∧
    ∀ n : ℕ, 0 < n → IsCoprime (n : ℤ) params.q →
      lucasUPeriod params n = lucasURestrictedPeriod params n := by
  -- Retain the source hypotheses even though the recurrence argument does not require them.
  have _ := And.intro hq1 (And.intro hq2 hnd)
  have hstep (k : ℕ) : lucasU params (k + 1) = params.q * lucasU params k + 1 := by
    induction k with
    | zero => simp only [lucasU_zero, lucasU_one, mul_zero, zero_add]
    | succ k ih =>
      rw [lucasU_add_two, hp]
      linear_combination ih
  refine ⟨by rw [hp]; ring, ?_, hstep, ?_, ?_⟩
  · intro k
    induction k with
    | zero => simp only [lucasU_zero, mul_zero, pow_zero, sub_self]
    | succ k ih =>
      rw [hstep, pow_succ]
      linear_combination params.q * ih
  · intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [hstep]
    exact Int.modEq_iff_dvd.mpr ⟨-lucasU params k, by ring⟩
  · intro m hm hcop
    obtain ⟨hπpos, hρpos, -, hρ⟩ :=
      lucasUPeriod_isPeriod_of_secondOrder params m hm hcop _ (lucasU_add_two params)
    have hρzero : (m : ℤ) ∣ lucasU params (lucasURestrictedPeriod params m) := by
      simpa only [Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd] using hρ 0
    have hπρ : lucasUPeriod params m ∣ lucasURestrictedPeriod params m := by
      refine (lucasUPeriod_dvd_iff params m _).mpr ⟨hρzero, ?_⟩
      rw [hstep, add_sub_cancel_right]
      exact dvd_mul_of_dvd_right hρzero _
    obtain ⟨hπzero, hπone⟩ :=
      (lucasUPeriod_dvd_iff params m (lucasUPeriod params m)).mp dvd_rfl
    exact le_antisymm (Nat.le_of_dvd hρpos hπρ)
      (lucasURestrictedPeriod_le_of_return params m _ hπpos hπzero
        (by simpa only [sub_add_cancel] using IsCoprime.add_one_left_of_dvd hπone))

/-- **Membership in the Lucas average set by return and sum.** For integer parameters $P,Q$
with $Q\ne0$, a natural number $m$ lies in the Lucas average set exactly when it is positive and
coprime to $Q$, and $m$ divides $U_m$, $U_{m+1}-1$, and $U_1+\cdots+U_m$. -/
public theorem mem_lucasAverageSet_iff_return_and_dvd_sum (params : LucasSequenceParams) (m : ℕ) :
    m ∈ lucasAverageSet params ↔
      0 < m ∧ IsCoprime (m : ℤ) params.q ∧ ((m : ℤ) ∣ lucasU params m) ∧
        ((m : ℤ) ∣ lucasU params (m + 1) - 1) ∧
        (m : ℤ) ∣ ∑ i ∈ Finset.Icc 1 m, lucasU params i := by
  constructor
  · rintro ⟨⟨hpos, hcop, hperiod⟩, hsum⟩
    obtain ⟨hzero, hone⟩ := (lucasUPeriod_dvd_iff params m m).mp hperiod
    exact ⟨hpos, hcop, hzero, hone, hsum⟩
  · rintro ⟨hpos, hcop, hzero, hone, hsum⟩
    exact ⟨⟨hpos, hcop, (lucasUPeriod_dvd_iff params m m).mpr ⟨hzero, hone⟩⟩, hsum⟩

/-- **Integral averages from two Lucas sums.** For integer parameters $P,Q$ with $Q\ne0$ and
natural $m$, every recurrence with these parameters has its first $m$ terms from index $1$
sum to a multiple of $m$ if and only if $m$ divides both the unshifted and one-term-shifted
Lucas sums. -/
public theorem lucasAllAveragesIntegral_iff_dvd_lucas_sums (params : LucasSequenceParams) (m : ℕ) :
    lucasAllAveragesIntegral params m ↔
      ((m : ℤ) ∣ ∑ i ∈ Finset.Icc 1 m, lucasU params i) ∧
        (m : ℤ) ∣ ∑ i ∈ Finset.Icc 1 m, lucasU params (i + 1) := by
  constructor
  · intro h
    refine ⟨h _ (lucasU_add_two params), h _ (fun k => ?_)⟩
    rw [show k + 2 + 1 = k + 1 + 2 by omega]
    exact lucasU_add_two params (k + 1)
  · rintro ⟨hbase, hshift⟩ w hw
    let u := lucasU params
    have hu₀ : u 0 = 0 := rfl
    have hu₁ : u 1 = 1 := rfl
    have hu₂ : u 2 = params.p := by
      have h := lucasU_add_two params 0
      change u 2 = params.p * u 1 - params.q * u 0 at h
      simpa only [hu₀, hu₁, mul_zero, mul_one, sub_zero] using h
    have hlinear (k : ℕ) : w k = w 0 * u (k + 1) + (w 1 - params.p * w 0) * u k := by
      induction k using Nat.twoStepInduction with
      | zero => simp [hu₀, hu₁]
      | one => rw [hu₂, hu₁]; ring
      | more k ih₀ ih₁ =>
        have hu j : u (j + 2) = params.p * u (j + 1) - params.q * u j := lucasU_add_two params j
        rw [hw, ih₀, ih₁, hu (k + 1), hu k]
        ring
    have heq : (∑ i ∈ Finset.Icc 1 m, w i) =
        w 0 * (∑ i ∈ Finset.Icc 1 m, u (i + 1)) + (w 1 - params.p * w 0) *
          (∑ i ∈ Finset.Icc 1 m, u i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hlinear i)
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right hshift _) (dvd_mul_of_dvd_right hbase _)

public theorem periodic_of_mem_lucasPeriodSet (params : LucasSequenceParams) {m : ℕ}
    (hm : m ∈ lucasPeriodSet params) (w : ℕ → ℤ)
    (hw : ∀ j, w (j + 2) = params.p * w (j + 1) - params.q * w j) :
    Function.Periodic (fun j => (w j : ZMod m)) m := by
  have hp : Function.Periodic (fun j => (w j : ZMod m)) (lucasUPeriod params m) := fun j =>
    (ZMod.intCast_eq_intCast_iff _ _ m).mpr
      ((lucasUPeriod_isPeriod_of_secondOrder params m hm.1 hm.2.1 w hw).2.2.1 j)
  obtain ⟨t, ht⟩ := hm.2.2
  have h := hp.nat_mul t
  rwa [Nat.cast_id, Nat.mul_comm t, ← ht] at h

/- The one-step defect of periodicity is a multiple of the modulus by a recurrence. -/
public theorem deform_exists_of_mem_lucasPeriodSet (params : LucasSequenceParams) (m : ℕ)
    (hm : m ∈ lucasPeriodSet params) (w : ℕ → ℤ)
    (hw : ∀ j, w (j + 2) = params.p * w (j + 1) - params.q * w j) :
    ∃ v : ℕ → ℤ, (∀ j, w (j + m) = w j + (m : ℤ) * v j) ∧
      (∀ j, v (j + 2) = params.p * v (j + 1) - params.q * v j) := by
  have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.1.ne'
  have shift := periodic_of_mem_lucasPeriodSet params hm w hw
  have hd (j : ℕ) : (m : ℤ) ∣ w (j + m) - w j :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp (shift j).symm
  choose v hv using hd
  have heq (j : ℕ) : w (j + m) = w j + (m : ℤ) * v j := by
    linear_combination hv j
  refine ⟨v, heq, fun j => ?_⟩
  apply mul_left_cancel₀ hm0
  have h₀ := heq j
  have h₁ := heq (j + 1)
  have h₂ := heq (j + 2)
  have hw' := hw (j + m)
  rw [Nat.add_right_comm j 2 m] at h₂
  rw [Nat.add_right_comm j 1 m] at h₁
  linear_combination hw' - hw j - h₂ + params.p * h₁ - params.q * h₀

/- The defect accumulates linearly over blocks, modulo the lifted modulus. -/
public theorem deform_congr_of_mem_lucasPeriodSet (params : LucasSequenceParams) (m k : ℕ)
    (hm : m ∈ lucasPeriodSet params) (hkm : k ∣ m) (w v : ℕ → ℤ)
    (heq : ∀ j, w (j + m) = w j + (m : ℤ) * v j)
    (hvrec : ∀ j, v (j + 2) = params.p * v (j + 1) - params.q * v j) :
    ∀ t j, w (j + m * t) ≡ w j + (m : ℤ) * t * v j [ZMOD m * k] := by
  have hdiv : (m * k : ℤ) ∣ (m : ℤ) * m :=
    mul_dvd_mul_left (m : ℤ) (Int.natCast_dvd_natCast.mpr hkm)
  have shift := periodic_of_mem_lucasPeriodSet params hm v hvrec
  have hvper (t j : ℕ) : v (j + m * t) ≡ v j [ZMOD m] := by
    rw [Nat.mul_comm m t]
    exact (ZMod.intCast_eq_intCast_iff _ _ m).mp (shift.nat_mul t j)
  intro t j
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, heq]
    have hscale := ((hvper t j).mul_left' (c := (m : ℤ))).of_dvd hdiv
    have h := ih.add hscale
    simpa only [Nat.cast_succ] using h.trans (by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨0, ?_⟩
      ring)

/- A period-set member lifts along any of its divisors. -/
public theorem lift_mem_lucasPeriodSet_of_dvd (params : LucasSequenceParams) (m k : ℕ)
    (hm : m ∈ lucasPeriodSet params) (hk : 0 < k) (hkm : k ∣ m) :
    m * k ∈ lucasPeriodSet params := by
  obtain ⟨v, heq, hvrec⟩ :=
    deform_exists_of_mem_lucasPeriodSet params m hm (lucasU params) (lucasU_add_two params)
  have hper : ∀ j, lucasU params (j + m * k) ≡ lucasU params j [ZMOD m * k] := by
    intro j
    have hz : lucasU params j + (m : ℤ) * k * v j ≡ lucasU params j [ZMOD m * k] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-v j, ?_⟩
      ring
    exact (deform_congr_of_mem_lucasPeriodSet params m k hm hkm _ v heq hvrec k j).trans hz
  refine ⟨Nat.mul_pos hm.1 hk, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact hm.2.1.mul_left (hm.2.1.of_isCoprime_of_dvd_left
      (Int.natCast_dvd_natCast.mpr hkm))
  · apply (lucasUPeriod_dvd_iff params (m * k) (m * k)).mpr
    constructor
    · simpa only [Nat.zero_add, lucasU, Nat.cast_mul] using
        Int.modEq_zero_iff_dvd.mp (hper 0)
    · simpa only [Nat.add_comm 1, lucasU, Nat.cast_mul, sub_zero] using
        dvd_sub_comm.mp (Int.modEq_iff_dvd.mp (hper 1))

/- Integral averages lift along a divisor of a period-set member. -/
public theorem lift_sum_of_mem_lucasPeriodSet_of_dvd (params : LucasSequenceParams) (m k : ℕ)
    (hm : m ∈ lucasPeriodSet params) (ha : lucasAllAveragesIntegral params m)
    (hkm : k ∣ m) (w : ℕ → ℤ)
    (hw : ∀ j, w (j + 2) = params.p * w (j + 1) - params.q * w j) :
    ((m * k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (m * k), w i := by
  have hdiv : (m * k : ℤ) ∣ (m : ℤ) * m :=
    mul_dvd_mul_left (m : ℤ) (Int.natCast_dvd_natCast.mpr hkm)
  obtain ⟨v, heq, hvrec⟩ := deform_exists_of_mem_lucasPeriodSet params m hm w hw
  have hval := deform_congr_of_mem_lucasPeriodSet params m k hm hkm w v heq hvrec
  have hblock (t : ℕ) :
      (∑ i ∈ Finset.range m, w (m * t + (i + 1))) ≡
        ∑ i ∈ Finset.range m, w (i + 1) [ZMOD m * k] := by
    have hs := Int.ModEq.sum (s := Finset.range m) (fun i _ => hval t (i + 1))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hvsum : (m : ℤ) ∣ ∑ i ∈ Finset.range m, v (i + 1) := by
      simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel, Nat.add_comm 1] using ha v hvrec
    have hc : (m * k : ℤ) ∣ (m : ℤ) * t * ∑ i ∈ Finset.range m, v (i + 1) := by
      exact hdiv.trans (by
        obtain ⟨a, ha⟩ := hvsum
        refine ⟨(t : ℤ) * a, ?_⟩
        rw [ha]
        ring)
    have hz := Int.modEq_zero_iff_dvd.mpr hc
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.add_comm] using hs.trans
      ((Int.ModEq.refl (∑ i ∈ Finset.range m, w (i + 1))).add hz)
  have hsum (t : ℕ) :
      (∑ i ∈ Finset.range (m * t), w (i + 1)) ≡
        (t : ℤ) * ∑ i ∈ Finset.range m, w (i + 1) [ZMOD m * k] := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Nat.cast_succ, add_mul, one_mul]
      exact ih.add (hblock t)
  have hs : (m : ℤ) ∣ ∑ i ∈ Finset.range m, w (i + 1) := by
    simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel, Nat.add_comm 1] using ha w hw
  have hd : (m * k : ℤ) ∣ (k : ℤ) * ∑ i ∈ Finset.range m, w (i + 1) := by
    simpa only [mul_comm (k : ℤ) (m : ℤ)] using mul_dvd_mul_left (k : ℤ) hs
  have hh := (hsum k).trans (Int.modEq_zero_iff_dvd.mpr hd)
  have hz := Int.modEq_zero_iff_dvd.mp hh
  simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, Nat.add_comm 1, Nat.cast_mul] using hz

/- Period membership and integral averages both lift along a divisor. -/
public theorem lift_full_of_mem_lucasPeriodSet_of_dvd (params : LucasSequenceParams)
    (m k : ℕ) (hm : m ∈ lucasPeriodSet params)
    (ha : lucasAllAveragesIntegral params m) (hk : 0 < k) (hkm : k ∣ m) :
    m * k ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params (m * k) :=
  ⟨lift_mem_lucasPeriodSet_of_dvd params m k hm hk hkm,
    fun w hw => lift_sum_of_mem_lucasPeriodSet_of_dvd params m k hm ha hkm w hw⟩

private theorem dvd_sum_Icc_of_periodic {m r : ℕ} (w : ℕ → ℤ) (hmr : m ∣ r)
    (hper : Function.Periodic (fun i : ℕ => (w (i + 1) : ZMod m)) m)
    (hsum : (m : ℤ) ∣ ∑ i ∈ Finset.Icc 1 m, w i) :
    (m : ℤ) ∣ ∑ i ∈ Finset.Icc 1 r, w i := by
  let v (i : ℕ) : ZMod m := w (i + 1)
  have hcast (s : ℕ) : (↑(∑ i ∈ Finset.Icc 1 s, w i) : ZMod m) =
      ∑ i ∈ Finset.range s, v i := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [v, Nat.add_comm, Int.cast_sum]
  have hzero : ∑ i ∈ Finset.range m, v i = 0 := by
    rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hsum
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast]
  obtain ⟨t, rfl⟩ := hmr
  rw [ModularCurve.CupPairing.OrbitSum.sum_range_mul_of_periodic v m hper t, hzero,
    nsmul_zero]

private theorem dvd_sum_Icc_of_mem_lucasAverageSet (params : LucasSequenceParams) {m r : ℕ}
    (hm : m ∈ lucasAverageSet params) (hmr : m ∣ r) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    (m : ℤ) ∣ ∑ i ∈ Finset.Icc 1 r, w i := by
  obtain ⟨hmem, hsum⟩ := hm
  let B (v : ℕ → ℤ) (s : ℕ) := ∑ i ∈ Finset.range s, v (i + 1)
  have hB (v : ℕ → ℤ) (s : ℕ) : B v s = ∑ i ∈ Finset.Icc 1 s, v i := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [B, Nat.add_comm]
  let u := lucasU params
  have hu₁ : u 1 = 1 := lucasU_one params
  have hbase : (m : ℤ) ∣ B u m := by rwa [hB]
  -- Shifting a full Lucas block only changes its two endpoint terms.
  have hshift : (m : ℤ) ∣ B (fun k => u (k + 1)) m := by
    have hreturn := ((lucasUPeriod_dvd_iff params m m).mp hmem.2.2).2
    have heq : B (fun k => u (k + 1)) m = B u m + (u (m + 1) - 1) := by
      have h := Finset.sum_range_succ' (fun i => u (i + 1)) m
      rw [Finset.sum_range_succ] at h
      change B u m + u (m + 1) = B (fun k => u (k + 1)) m + u 1 at h
      rw [hu₁] at h
      linear_combination -h
    rw [heq]
    exact dvd_add hbase hreturn
  have hIntegral := (lucasAllAveragesIntegral_iff_dvd_lucas_sums params m).mpr
    ⟨hsum, (hB (fun k => u (k + 1)) m) ▸ hshift⟩
  refine dvd_sum_Icc_of_periodic w hmr (fun i => ?_) (hIntegral w hw)
  simpa only [Nat.add_right_comm i m 1] using
    periodic_of_mem_lucasPeriodSet params hmem w hw (i + 1)


/-- **The average set is closed under lcm.** Let $P$ and $Q \ne 0$ be integers and $U$ the Lucas
sequence given by $U_0 = 0$, $U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$. Let $S'(U)$ be the set
of positive integers $n$ coprime to $Q$ such that the period $\pi_U(n)$ of $U$ modulo $n$ divides
$n$ and $n \mid U_1 + \dots + U_n$, and say that a natural number $x$ has integral averages if
$x \mid w_1 + \dots + w_x$ for every integer sequence $(w_k)_{k \ge 0}$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$. Let $m, n \in S'(U)$ and let $r$ be a natural number
divisible by $m$. Then $m \mid U_1 + \dots + U_r$, $\operatorname{lcm}(m, n) \in S'(U)$, each of
$m$, $n$ and $\operatorname{lcm}(m, n)$ has integral averages, and $m \mid w_1 + \dots + w_r$ for
every integer sequence $(w_k)_{k \ge 0}$ with $w_{k+2} = P w_{k+1} - Q w_k$ for all $k$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.5
(`integers-2024-A36-thm-2-5`). -/
public theorem lcm_mem_lucasAverageSet (params : LucasSequenceParams) (m n r : ℕ)
    (hm : m ∈ lucasAverageSet params) (hn : n ∈ lucasAverageSet params) (hmr : m ∣ r) :
    (m : ℤ) ∣ ∑ i ∈ Finset.Icc 1 r, lucasU params i ∧
    Nat.lcm m n ∈ lucasAverageSet params ∧
    lucasAllAveragesIntegral params m ∧ lucasAllAveragesIntegral params n ∧
    lucasAllAveragesIntegral params (Nat.lcm m n) ∧
    ∀ w : ℕ → ℤ, (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      (m : ℤ) ∣ ∑ i ∈ Finset.Icc 1 r, w i := by
  let l := Nat.lcm m n
  have hml : m ∣ l := Nat.dvd_lcm_left m n
  have hnl : n ∣ l := Nat.dvd_lcm_right m n
  have hdvd {z : ℤ} (hmz : (m : ℤ) ∣ z) (hnz : (n : ℤ) ∣ z) : (l : ℤ) ∣ z :=
    Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hmz) (Int.natCast_dvd.mp hnz))
  have hmlucas := ((lucasUPeriod_dvd_iff params m l).mp (hm.1.2.2.trans hml))
  have hnlucas := ((lucasUPeriod_dvd_iff params n l).mp (hn.1.2.2.trans hnl))
  have hcop : IsCoprime (l : ℤ) params.q := by
    have h : IsCoprime ((m : ℤ) * n) params.q := hm.1.2.1.mul_left hn.1.2.1
    exact h.of_isCoprime_of_dvd_left (by exact_mod_cast Nat.lcm_dvd_mul m n)
  have hl : l ∈ lucasAverageSet params :=
    (mem_lucasAverageSet_iff_return_and_dvd_sum params l).mpr
      ⟨Nat.lcm_pos hm.1.1 hn.1.1, hcop, hdvd hmlucas.1 hnlucas.1, hdvd hmlucas.2 hnlucas.2,
        hdvd (dvd_sum_Icc_of_mem_lucasAverageSet params hm hml _ (lucasU_add_two params))
          (dvd_sum_Icc_of_mem_lucasAverageSet params hn hnl _ (lucasU_add_two params))⟩
  exact ⟨dvd_sum_Icc_of_mem_lucasAverageSet params hm hmr _ (lucasU_add_two params), hl,
    dvd_sum_Icc_of_mem_lucasAverageSet params hm dvd_rfl,
    dvd_sum_Icc_of_mem_lucasAverageSet params hn dvd_rfl,
    dvd_sum_Icc_of_mem_lucasAverageSet params hl dvd_rfl,
    dvd_sum_Icc_of_mem_lucasAverageSet params hm hmr⟩

/-- **Nonintegral Lucas averages when $\gcd(n,P,Q)>1$.** Let $(P,Q)$ be a nondegenerate
Lucas pair with $d=\gcd(P,Q)>1$, and let $U=U(P,Q)$ be its Lucas sequence. For every
positive integer $n$ with $\gcd(n,d)>1$, we have $n \nmid U_1+\cdots+U_n$.

In the paper's notation, $a=P$ and $b=-Q$, so $d=\gcd(a,b)$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.13
(`integers-2024-A36-thm-2-13`). -/
public theorem not_dvd_lucasU_sum_of_gcd (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hd : 1 < Int.gcd params.p params.q) (n : ℕ)
    (hn0 : 0 < n) (hn : 1 < Nat.gcd n (Int.gcd params.p params.q)) :
    ¬ (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
  -- The common divisor suffices; retain nondegeneracy and the gcd hypothesis from the source.
  have _ := And.intro hnd hd
  let e := Nat.gcd n (Int.gcd params.p params.q)
  have : Fact (1 < e) := ⟨hn⟩
  have hdiv : (e : ℤ) ∣ (Int.gcd params.p params.q : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hp : (params.p : ZMod e) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (hdiv.trans (Int.gcd_dvd_left _ _))
  have hq : (params.q : ZMod e) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (hdiv.trans (Int.gcd_dvd_right _ _))
  have hsum : (↑(∑ i ∈ Finset.Icc 1 n, lucasU params i) : ZMod e) = 1 := by
    rw [Int.cast_sum, Finset.sum_eq_single 1]
    · rw [lucasU_one, Int.cast_one]
    · intro i hi hne
      have hlo := (Finset.mem_Icc.mp hi).1
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
      simp only [lucasU_add_two, Int.cast_sub, Int.cast_mul, hp, hq, zero_mul, sub_zero]
    · exact fun h => (h (Finset.mem_Icc.mpr ⟨le_rfl, hn0⟩)).elim
  intro h
  have hen : (e : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).mpr (hen.trans h)
  exact one_ne_zero (hsum.symm.trans hzero)

end

/-- **Integral averages extend to least common multiples.** Let $U$ be the Lucas sequence with
parameters $P$ and $Q \ne 0$, given by $U_0 = 0$, $U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$, and
let $S'(U)$ be the set of positive integers $n$ coprime to $Q$ such that the period $\pi_U(n)$ of
$U$ modulo $n$ divides $n$ and $n \mid U_1 + \dots + U_n$. Call an integer sequence
$(w_k)_{k \ge 0}$ a recurrence if $w_{k+2} = P w_{k+1} - Q w_k$ for all $k$, and say that a
natural number $x$ has integral averages if $x \mid w_1 + \dots + w_x$ for every recurrence $w$.
Let $n \in \mathbb{N}$ be such that every recurrence $w$ satisfies
$w_{k+n} \equiv w_k \pmod n$ for all
$k \ge 1$, and suppose $n$ has integral averages. Then $\operatorname{lcm}(m, n)$ has integral
averages for every $m \in S'(U)$.

In the paper's notation $a = P$ and $b = -Q$, and the recurrences are the sequences $W(a, b)$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.7
(`integers-2024-A36-thm-2-7`). -/
public theorem lucasAllAveragesIntegral_lcm (params : LucasSequenceParams) (m n : ℕ)
    (hper : ∀ w : ℕ → ℤ, (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      ∀ k, 1 ≤ k → w (k + n) ≡ w k [ZMOD n])
    (havg : lucasAllAveragesIntegral params n) (hm : m ∈ lucasAverageSet params) :
    lucasAllAveragesIntegral params (Nat.lcm m n) := by
  intro w hw
  let l := Nat.lcm m n
  have hmSum := (lcm_mem_lucasAverageSet params m m l hm hm (Nat.dvd_lcm_left m n)).2.2.2.2.2
    w hw
  have hnSum : (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 l, w i :=
    dvd_sum_Icc_of_periodic w (Nat.dvd_lcm_right m n)
      (fun i => (ZMod.intCast_eq_intCast_iff _ _ n).mpr
        (by simpa only [Nat.add_right_comm i n 1] using hper w hw (i + 1) (Nat.succ_pos i)))
      (havg w hw)
  exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hmSum) (Int.natCast_dvd.mp hnSum))

end MetaMathlibExt
