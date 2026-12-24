/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

private def received (msg : List Bool) : List Bool → List Bool
  | [] => []
  | visible :: rest => if visible then msg.take 1 ++ received (msg.drop 1) rest
    else received msg rest

private lemma received_eq (msg mask : List Bool) :
    received msg mask = msg.take (mask.count true) := by
  induction mask generalizing msg with
  | nil => simp [received]
  | cons b tail ih => cases b <;> cases msg <;> simp [received,ih]

open Real Finset

/-- **Feedback retransmission on an erasure channel has a binomial failure tail.**
In $n$ uses, transmit the next bit of a finite message, retaining it after an erasure and
advancing only when feedback confirms receipt. If $j$ uses were visible, the collected bits
are exactly the first $j$ message bits, or the whole message if it was shorter. For a message
of length $k$, declaring failure when a bit is missing has exact probability
$\Pr[\operatorname{Bin}(n,1-d)<k]$ for iid erasures of probability $0\le d\le1$. For every
$u\ge0$ it is at most $e^{uk}[d+(1-d)e^{-u}]^n$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024. Section 23.3.1, p. 455 (not read; unverified), describes the scheme that
retransmits each bit until it is received and gives its error probability as
$\Pr[\operatorname{Bin}(n,\delta)>n(1-R/\log 2)]$, which for $k=nR/\log 2$ message bits equals
$\Pr[\operatorname{Bin}(n,1-\delta)<k]$. The bound for $u\ge0$ is the Chernoff bound of Theorem
15.3(g), eq. (15.2), p. 293 (not read; unverified), applied to the number of unerased uses. Exercise
IV.37, p. 471, asks for a fixed-blocklength feedback code achieving capacity and for its error
exponent. This declaration does not state the error exponent.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erasure_repeat_feedback (n : ℕ) (msg : List Bool) (d : ℝ) (hd : d ∈ Set.Icc 0 1) :
    let mask := fun s : Finset (Fin n) => List.ofFn (fun i => decide (i ∈ s))
    let decode : List Bool → List Bool → List Bool := fun msg v =>
      List.rec (motive := fun _ : List Bool => List Bool → List Bool) (fun _ => [])
        (fun seen _ f m => if seen then m.take 1 ++ f (m.drop 1) else f m) v msg
    let p := fun j : ℕ => (1 - d) ^ j * d ^ (n - j)
    let fail := ∑ s : Finset (Fin n), if decode msg (mask s) = msg then 0 else p s.card
    (∀ s, decode msg (mask s) = msg.take s.card) ∧
      fail = (∑ j ∈ range (n + 1), if j < msg.length then (n.choose j : ℝ) * p j else 0) ∧
      ∀ u : ℝ, 0 ≤ u → fail ≤ exp (u * msg.length) * (d + (1 - d) * exp (-u)) ^ n := by
  classical
  intro mask decode p fail
  have same v m : decode m v=received m v := by induction v generalizing m with
    | nil => rfl
    | cons b v ih => cases b <;> simp [decode,received,← ih]
  have count (s : Finset (Fin n)) : (mask s).count true=s.card := by
    dsimp [mask]; rw [List.count_ofFn]; simp
  have take s : decode msg (mask s)=msg.take s.card := by rw [same,received_eq,count]
  have iff s : decode msg (mask s)=msg ↔ msg.length≤s.card := by rw [take,List.take_eq_self_iff]
  let tail := fun j : ℕ => if j<msg.length then p j else 0
  have eq : fail=∑ j ∈ range (n+1),(n.choose j:ℝ)*tail j := by
    have h := sum_powerset (univ : Finset (Fin n)) (fun s => tail s.card)
    simp only [powerset_univ,card_univ,Fintype.card_fin] at h
    have row s : (if decode msg (mask s)=msg then 0 else p s.card)=tail s.card := by
      by_cases lt : s.card < msg.length
      · simp [tail,lt,not_le.mpr lt,iff s]
      · simp [tail,lt,le_of_not_gt lt,iff s]
    dsimp only [fail]; simp_rw [row]; rw [h]; apply sum_congr rfl; intro j _
    rw [sum_powersetCard j univ tail]; simp [nsmul_eq_mul]
  have mgf (u : ℝ) (hu : 0 ≤ u) : fail ≤ exp (u * msg.length) * (d + (1 - d) * exp (-u)) ^ n := by
    rw [eq,add_comm d,add_pow,mul_sum]; apply sum_le_sum; intro j _
    have pp : 0≤p j := mul_nonneg (pow_nonneg (sub_nonneg.mpr hd.2) _) (pow_nonneg hd.1 _)
    have e : exp (u*msg.length)*(((1-d)*exp (-u))^j*d^(n-j)*(n.choose j:ℝ))=
        (n.choose j:ℝ)*p j*exp (u*((msg.length:ℝ)-j)) := by
      dsimp only [p]; rw [mul_pow,← exp_nat_mul]
      rw [show u*((msg.length:ℝ)-j)=u*msg.length+j*(-u) by ring,exp_add]; ring
    rw [e]; dsimp only [tail]; split <;> rename_i h
    · apply le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) pp); apply one_le_exp
      exact mul_nonneg hu (sub_nonneg.mpr (Nat.cast_le.mpr h.le))
    · simp only [mul_zero]; positivity
  refine ⟨take,?_,mgf⟩
  rw [eq]; apply sum_congr rfl; intro j _; dsimp [tail]; split <;> simp_all

end InformationTheory
