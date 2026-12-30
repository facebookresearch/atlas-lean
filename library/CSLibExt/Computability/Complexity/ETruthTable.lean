/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ETruthTable.Machine
public import CSLibExt.Computability.Complexity.Host
public import Mathlib.Tactic.Linarith

/-!
# Truth tables of functions in E at logarithmic lengths are polynomial-time

Let $f$ be a Boolean function on bitstrings decided by a multi-tape machine in time
$c_1 2^{c n} + c_2$ (the class $\mathrm{E}$). For constants $K$ and $K_0$, the map sending an input
$x$ of length $n$ to the truth table of $f$ at the length
$\ell = K (\lfloor \log_2 n \rfloor + 1) + K_0$ is polynomial-time computable
(`isPolyTime_truthTable_of_mem_E`). This is the step of the Nisan–Wigderson derandomization that
writes down the whole truth table of the hard function.

The table has $2^\ell \le 2^{K + K_0} (n + 1)^K$ entries, and each entry is computed by running the
decider for $c_1 2^{c \ell} + c_2 \le c_1 (2^\ell)^c + c_2$ steps, so the whole table takes
polynomial time. The machine is the truth-table machine of
`Cslib.Complexity.ETruthTable.Machine`, which simulates the multi-tape decider step for step on
stacks (`Cslib.Turing.MultiTapeTM.ToTM2`); the reduction host of `Cslib.Complexity.Host` turns it
into a polynomial-time computation on the canonical bitstring encodings.

## Main results

- `Cslib.Complexity.ETruthTable.isPolyTime_truthTable_of_mem_E`.

## References

- [S. Vadhan, *Pseudorandomness* (§7.4.2, Theorem 7.19)][vadhan2012pseudorandomness]
- [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§16.1,
  Theorem 16.10)][arora2007complexity]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ETruthTable

open _root_.Turing Function MetaMathlibExt MetaMathlibExt.TM2Program
  Cslib.Turing.MultiTapeTM.ToTM2 Cslib.Complexity.NisanWigderson

/-- **The truth-table machine as a host component.** Its stacks are those of the truth-table
machine for `tm`, $K$ and $K_0$, its labels the states of `tm` and the control labels, and its
program the truth-table machine. -/
noncomputable def comp {k : ℕ} {State : Type} [Finite State] (tm : MultiTapeTM k Bool State)
    (K K₀ : ℕ) : Host.Comp where
  K := SK k TE
  Γ := ΓT k
  finΓ := fun s => instFintypeSΓ _ s
  L := State ⊕ TL
  decL := Classical.decEq _
  finL := @instFintypeSum _ _ (Fintype.ofFinite State) inferInstance
  prog := prog tm K K₀
  ks := (Finset.univ : Finset (SK k TE)).toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := fun s => Finset.mem_toList.2 (Finset.mem_univ s)

private theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem two_pow_tableLen_le (K K₀ n : ℕ) :
    2 ^ tableLen K K₀ n ≤ 2 ^ (K + K₀) * (n + 1) ^ K := by
  have h1 : 2 ^ (Nat.log 2 n + 1) ≤ 2 * (n + 1) := by
    rw [pow_succ]; have := two_pow_log_le n; omega
  calc 2 ^ tableLen K K₀ n = (2 ^ (Nat.log 2 n + 1)) ^ K * 2 ^ K₀ := by
        rw [tableLen, pow_add, mul_comm K, pow_mul]
    _ ≤ (2 * (n + 1)) ^ K * 2 ^ K₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 K)
    _ = 2 ^ (K + K₀) * (n + 1) ^ K := by rw [mul_pow, pow_add]; ring

/-- **The step bound is polynomial.** For the step bound $T_m(\ell) = c_1 2^{c \ell} + c_2$ of
the simulated machine, the step bound of the truth-table machine at input length $n$ is at most
$D (n + 1)^E$ for constants $D$ and $E$ depending only on $K$, $K_0$, $c$, $c_1$, $c_2$. -/
theorem machineTime_le (K K₀ c c₁ c₂ : ℕ) :
    ∃ D E : ℕ, ∀ n, machineTime K K₀ (fun ℓ => c₁ * 2 ^ (c * ℓ) + c₂) n ≤ D * (n + 1) ^ E := by
  set A := 2 ^ (K + K₀) with hA
  set E := K * (c + 2) + 2 with hE
  refine ⟨10 + 2 * A + 5 * A ^ 2 + 3 * c₁ * A ^ (c + 1) + (3 * c₂ + 9) * A, E, fun n => ?_⟩
  set X := n + 1 with hX
  set ℓ := tableLen K K₀ n with hℓ
  set N := 2 ^ ℓ with hN
  set L := Nat.log 2 n with hL
  have hX1 : 1 ≤ X := by omega
  have hpow : ∀ a, a ≤ E → X ^ a ≤ X ^ E := fun a ha => Nat.pow_le_pow_right hX1 ha
  have hNb : N ≤ A * X ^ K := two_pow_tableLen_le K K₀ n
  have hℓN : ℓ ≤ N := (lt_two_pow' ℓ).le
  have hLX : L + 1 ≤ X := by
    have h1 : L < 2 ^ L := lt_two_pow' L
    have h2 : 2 ^ L ≤ X := two_pow_log_le n
    omega
  have hmx : max n 1 ≤ X := by omega
  have hTm : c₁ * 2 ^ (c * ℓ) + c₂ = c₁ * N ^ c + c₂ := by rw [hN, ← pow_mul, mul_comm c]
  -- the monomials
  have h1 : N * N ≤ A ^ 2 * X ^ E := by
    calc N * N ≤ (A * X ^ K) * (A * X ^ K) := Nat.mul_le_mul hNb hNb
      _ = A ^ 2 * X ^ (2 * K) := by ring
      _ ≤ A ^ 2 * X ^ E := Nat.mul_le_mul_left _ (hpow _ (by rw [hE]; nlinarith))
  have h2 : N * N ^ c ≤ A ^ (c + 1) * X ^ E := by
    calc N * N ^ c ≤ (A * X ^ K) * (A * X ^ K) ^ c := Nat.mul_le_mul hNb (Nat.pow_le_pow_left hNb c)
      _ = A ^ (c + 1) * X ^ (K * (c + 1)) := by ring
      _ ≤ A ^ (c + 1) * X ^ E := Nat.mul_le_mul_left _ (hpow _ (by rw [hE]; nlinarith))
  have h3 : N ≤ A * X ^ E := hNb.trans (Nat.mul_le_mul_left _ (hpow _ (by rw [hE]; nlinarith)))
  have h4 : X * (X + 3) ≤ 4 * X ^ E := by
    have : X * X ≤ X ^ E := by rw [← pow_two]; exact hpow 2 (by omega)
    nlinarith
  have h5 : X ≤ X ^ E := by simpa using hpow 1 (by omega)
  have h2' : c₁ * (N * N ^ c) ≤ c₁ * (A ^ (c + 1) * X ^ E) := Nat.mul_le_mul_left _ h2
  have h3' : c₂ * N ≤ c₂ * (A * X ^ E) := Nat.mul_le_mul_left _ h3
  have hm1 : max n 1 * (max n 1 + 3) ≤ X * (X + 3) := Nat.mul_le_mul hmx (by omega)
  have hm2 : N * (5 * ℓ + 3 * (c₁ * N ^ c + c₂) + 9) ≤
      5 * (N * N) + 3 * (c₁ * (N * N ^ c)) + 3 * (c₂ * N) + 9 * N := by
    calc N * (5 * ℓ + 3 * (c₁ * N ^ c + c₂) + 9) ≤ N * (5 * N + 3 * (c₁ * N ^ c + c₂) + 9) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 5 * (N * N) + 3 * (c₁ * (N * N ^ c)) + 3 * (c₂ * N) + 9 * N := by ring
  simp only [machineTime, ← hℓ, ← hN, ← hL, hTm]
  have hXE : 1 ≤ X ^ E := Nat.one_le_pow _ _ hX1
  nlinarith

/-- **Truth tables of functions in E at logarithmic lengths are polynomial-time.** Let $f$ be a
Boolean function on bitstrings in the class $\mathrm{E}$, and let $K, K_0 \in \mathbb{N}$. Then
the function sending a bitstring $x$ to the truth table of $f$ at the length
$K (\lfloor \log_2 |x| \rfloor + 1) + K_0$ is computable in polynomial time. -/
public theorem isPolyTime_truthTable_of_mem_E {f : List Bool → Bool}
    (hf : f ∈ Cslib.Complexity.Classes.E) (K K₀ : ℕ) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime
      (fun x : List Bool =>
        Cslib.Complexity.NisanWigderson.truthTable f (K * (Nat.log 2 x.length + 1) + K₀)) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c₁, c₂, k, State, hS, tm, hd, ht, -⟩ :=
    Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mp hc
  set Tm : ℕ → ℕ := fun ℓ => c₁ * 2 ^ (c * ℓ) + c₂ with hTm
  have hdec : ∀ w : List Bool, (tm.runFrom (tm.initCfg w) (Tm w.length)).Halted ∧
      (tm.runFrom (tm.initCfg w) (Tm w.length)).output = [f w] := by
    intro w
    refine ⟨Cslib.Turing.MultiTapeTM.halted_runFrom_of_runsInTime (ht w), ?_⟩
    rw [← Cslib.Turing.MultiTapeTM.computes_iff_output_of_runsInTime (ht w)]
    have h := hd w
    have hi : MultiTapeTM.indicator (Cslib.Complexity.Classes.langOf f) w = f w := by
      unfold MultiTapeTM.indicator Cslib.Complexity.Classes.langOf
      cases hfw : f w <;> simp [hfw]
    rwa [hi] at h
  obtain ⟨D, E, hDE⟩ := machineTime_le K K₀ c c₁ c₂
  refine Host.isPolyTime_reduction (c := comp tm K K₀) (cX := SK.ext TE.a) (cO := SK.ext TE.o)
    (gX := fun _ => true) (start := Sum.inr TL.lgInit) (done := Sum.inr TL.done)
    (Equiv.refl Bool) _ (Polynomial.C D * (Polynomial.X + 1) ^ E) rfl fun x => ?_
  obtain ⟨v, S', hr, hO⟩ := run_machine tm K K₀ f Tm hdec x
  refine ⟨v, S', hr.mono ?_, ?_⟩
  · simpa [Polynomial.eval_mul, Polynomial.eval_pow] using hDE x.length
  · rw [hO]
    exact (List.map_id _).symm

end Cslib.Complexity.ETruthTable
