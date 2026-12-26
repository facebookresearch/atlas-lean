/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Complexity
public import Cslib.Computability.Circuit.Composition
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Circuit hardness at polynomially padded input lengths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270. The exercise asks about E versus EXP and suggests input padding. The
circuit and length estimates here establish the stated nonuniform transfers, not a machine-model
complexity-class equivalence beyond the evaluated hypotheses.
-/

@[expose] public section
open Cslib.Circuits Filter

namespace CircuitHardnessPadding

variable {σ : Signature} {n N k : ℕ}
local notation "Word" n => Fin n → Bool
local macro "Family" : term => `((n : ℕ) → (Fin n → Bool) → Bool)

-- `Fits I f b`: some single-output circuit with at most `b` gates computes `f`. It is a proof
-- device only; the public statements use the pinned CSLib measure `ecomplexity` (see `fits_iff`).
private def Fits (I : Interpretation σ Bool) (f : (Word n) → Bool) (b : ℕ) : Prop :=
  ∃ C : Circuit σ n 1, C.size ≤ b ∧ ∀ x, C.eval I x 0 = f x

private theorem fits_iff {I : Interpretation σ Bool} {f : (Word n) → Bool} {b : ℕ} :
    Fits I f b ↔ ecomplexity I (single f) ≤ b := by
  rw [ecomplexity_le_iff]
  refine exists_congr fun C => ⟨fun ⟨hc, he⟩ => ⟨fun x => funext fun i => ?_, hc⟩,
    fun ⟨he, hc⟩ => ⟨hc, fun x => congrFun (he x) 0⟩⟩
  rw [Subsingleton.elim i 0]; exact he x

private theorem enat_eq {x y : ℕ∞} (h : ∀ b : ℕ, x ≤ b ↔ y ≤ b) : x = y := by
  apply le_antisymm
  · induction y using ENat.recTopCoe with
    | top => exact le_top
    | coe y => exact (h y).2 le_rfl
  · induction x using ENat.recTopCoe with
    | top => exact le_top
    | coe x => exact (h x).1 le_rfl

private theorem fits_mono {I : Interpretation σ Bool} {f : (Word n) → Bool} {a b : ℕ}
    (h : Fits I f a) (hab : a ≤ b) : Fits I f b := by
  obtain ⟨C, hc, he⟩ := h
  exact ⟨C, hc.trans hab, he⟩

/-- **Shared constant tail.** A nullary operation produces one Boolean constant. With `n` input
wires and `N` outputs, use the matching input at each index below `n` and fan the single gate
out to all remaining positions. This construction also works on zero inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, suggests ignoring padding. This particular shared constant gate is a
construction here, not a gate count in the exercise. -/
def tailBus (n N : ℕ) (op : σ.Op) (h : σ.Arity op = 0) : Circuit σ n N :=
  ⟨.gate .empty ⟨op, fun i => (Fin.cast h i).elim0⟩, fun j =>
    if hj : j.val < n then .input ⟨j, hj⟩ else .gate (Fin.last 0)⟩

/-- **Restriction to a fixed tail costs one gate.** Given a circuit `C` on `N` bits, feed it
`n` input bits and repeat the bit supplied by the nullary operation `op` elsewhere. This
particular composition has exactly `C.size+1` gates, whether or not that constant was needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, hints at a prefix-dependent function. The exact fixed-tail restriction
cost is proved here for shared straight-line circuits. -/
theorem fixed_tail (I : Interpretation σ Bool) (C : Circuit σ N 1) (n : ℕ)
    (op : σ.Op) (h : σ.Arity op = 0) :
    let D := C.comp (tailBus n N op h)
    D.size = C.size + 1 ∧ ∀ x, D.eval I x = C.eval I (fun j =>
      if hj : j.val < n then x ⟨j, hj⟩ else I op (fun i => (Fin.cast h i).elim0)) := by
  refine ⟨by simp [tailBus, Nat.add_comm], fun x => ?_⟩
  rw [Circuit.eval_comp]
  congr 1
  funext j
  by_cases hj : j.val < n
  · simp [tailBus, Circuit.eval, Program.trace, hj]
  · simp only [Circuit.eval, tailBus, Nat.reduceAdd, Fin.reduceLast, Program.trace, Fin.isValue,
      Function.comp_apply, hj, ↓reduceDIte, Wire.elim_gate]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Program.eval_gate_last, Line.eval]
    congr 1
    funext i
    exact (Fin.cast h i).elim0

private theorem prefix_fits (I : Interpretation σ Bool) (f : (Word n) → Bool) (hn : 0 < n)
    (h : n ≤ N) (b : ℕ) : Fits I (fun x : Word N => f (x ∘ Fin.castLE h)) b ↔ Fits I f b := by
  let sel (j : Fin N) : Fin n := if hj : j.val < n then ⟨j, hj⟩ else ⟨0, hn⟩
  have es (x : Word n) : (x ∘ sel) ∘ Fin.castLE h = x := by
    funext i; simp [Function.comp_def, sel, i.isLt]
  constructor
  · rintro ⟨C, hc, he⟩
    exact ⟨C.mapInputs sel, hc, fun x => by simp only [Circuit.eval_mapInputs, he, es]⟩
  · rintro ⟨C, hc, he⟩
    exact ⟨C.mapInputs (Fin.castLE h), hc, fun x => by simp only [Circuit.eval_mapInputs, he]⟩

/-- **Padding preserves circuit complexity.** For `0<n≤N` and a Boolean function `f` on `n`
bits, the CSLib circuit complexity `ecomplexity` (the least number of gates of a single-output
circuit over `σ` computing the function under `I`, or `⊤` if there is none) of the function
on `N` bits that applies `f` to the first `n` bits equals the circuit complexity of `f`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, suggests padding. Here both circuit maps are implemented by
size-preserving input rewiring, using positive original length for aliasing. -/
theorem fits_prefix (I : Interpretation σ Bool) (f : (Word n) → Bool) (hn : 0 < n)
    (h : n ≤ N) : ecomplexity I (single fun x : Word N => f (x ∘ Fin.castLE h)) =
      ecomplexity I (single f) :=
  enat_eq fun b => by simp only [← fits_iff]; exact prefix_fits I f hn h b

/-- **Total polynomial padding.** At every input length `N` and positive padding degree `k`,
use the first `floor(N^(1/k))` bits to evaluate the corresponding member of the family `F`.
In particular the definition does not fill the lengths between successive powers with constants.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, gives a prefix hint. The integer-root schedule across all lengths is
specified here. -/
def padded (k : ℕ) (hk : k ≠ 0) (F : Family) : Family := fun N x =>
  F (Nat.nthRoot k N) (x ∘ Fin.castLE ((Nat.le_self_pow hk _).trans (Nat.pow_nthRoot_le (.inl hk))))

private theorem root_pos (hk : k ≠ 0) (hN : 0 < N) : 0 < Nat.nthRoot k N :=
  (Nat.le_nthRoot_iff hk).2 (by simpa)

private theorem transport (I : Interpretation σ Bool) (hk : k ≠ 0) (F : Family)
    (hN : 0 < N) (b : ℕ) : Fits I (padded k hk F N) b ↔ Fits I (F (Nat.nthRoot k N)) b :=
  prefix_fits I _ (root_pos hk hN) _ b

private theorem root_large (hk : k ≠ 0) (p : ℕ → Prop) (hp : ∀ᶠ n in atTop, p n) :
    ∀ᶠ N in atTop, p (Nat.nthRoot k N) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hp
  exact eventually_atTop.2 ⟨b ^ k, fun N hN => hb _ ((Nat.le_nthRoot_iff hk).2 hN)⟩

private theorem power_large (hk : k ≠ 0) (p : ℕ → Prop) (hp : ∀ᶠ N in atTop, p N) :
    ∀ᶠ n in atTop, p (n ^ k) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hp
  exact eventually_atTop.2 ⟨b, fun n hn => hb _ (hn.trans (Nat.le_self_pow hk _))⟩

/-- **All-length superpolynomial hardness.** For each natural exponent `a`, beyond some length
(depending on `a`) the circuit complexity `ecomplexity` of the `n`-bit member of the Boolean
family `F` exceeds `n^a`, i.e. no circuit of size at most `n^a` computes it. This eventual
requirement is not just a lower bound on an infinite subsequence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks about superpolynomial complexity; compare the length-quantifier
distinction on pp. 260–261. This is the eventual version. -/
def Super (I : Interpretation σ Bool) (F : Family) : Prop :=
  ∀ a : ℕ, ∀ᶠ n : ℕ in atTop, ((n ^ a : ℕ) : ℕ∞) < ecomplexity I (single (F n))

private theorem super_def (I : Interpretation σ Bool) (F : Family) :
    Super I F ↔ ∀ a : ℕ, ∀ᶠ n : ℕ in atTop, ¬ Fits I (F n) (n ^ a) := by
  simp only [Super, fits_iff, not_le]

/-- **Superpolynomial equivalence under power padding.** For every Boolean family on a fixed
gate basis, padding by an integer degree `k≥1` preserves and reflects eventual
superpolynomial circuit hardness. Preservation (hardness of `F` gives hardness of the padding)
covers every sufficiently large padded length; reflection only needs the lengths `N = n ^ k`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks for an E/EXP equivalence. This is its nonuniform padding step,
proved without classifying machine languages. -/
theorem super_iff (I : Interpretation σ Bool) (hk : k ≠ 0) (F : Family) :
    Super I (padded k hk F) ↔ Super I F := by
  rw [super_def, super_def]
  constructor
  · intro h a
    filter_upwards [power_large hk _ (h a), eventually_ge_atTop 1] with n hn hp
    intro hf
    apply hn
    apply (transport I hk F (pow_pos hp _) _).2
    rw [Nat.nthRoot_pow hk]
    exact fits_mono hf (Nat.pow_le_pow_left (Nat.le_self_pow hk n) _)
  · intro h a
    filter_upwards [root_large hk _ (h (2 * k * a)),
      root_large hk _ (eventually_ge_atTop 2), eventually_ge_atTop 1] with N hbad ht hN
    intro hf
    apply hbad
    apply fits_mono ((transport I hk F hN _).1 hf)
    let n := Nat.nthRoot k N
    have hu : n + 1 ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul_right n (show 2 ≤ n from ht)]
    have hN' := (Nat.lt_pow_nthRoot_add_one hk N).le.trans (Nat.pow_le_pow_left hu k)
    simpa only [pow_mul] using Nat.pow_le_pow_left hN' a

private theorem root_root {a : ℕ} (ha : a ≠ 0) (hk : k ≠ 0) (N : ℕ) :
    Nat.nthRoot a (Nat.nthRoot k N) = Nat.nthRoot (a * k) N := by
  apply eq_of_forall_le_iff; intro b
  rw [Nat.le_nthRoot_iff ha, Nat.le_nthRoot_iff hk, Nat.le_nthRoot_iff (mul_ne_zero ha hk), pow_mul]

/-- **Stretched-exponential budget at every padded length.** For positive integers `a,k` and
`N>0`, let `n` be the integer `k`th root of `N`. The circuit complexity `ecomplexity` of the
padded `N`-bit function is at most $2^{\lfloor N^{1/(ak)}\rfloor}$ exactly when that of the
original `n`-bit function is at most $2^{\lfloor n^{1/a}\rfloor}$. Thus padding changes the
reciprocal power in the exponent, not the base.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks about stretched exponential bounds. The exact integer-root
transport for this family of budgets is derived here. -/
theorem stretched_transport (I : Interpretation σ Bool) (F : Family) {a : ℕ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hN : 0 < N) :
    ecomplexity I (single (padded k hk F N)) ≤ ((2 ^ Nat.nthRoot (a * k) N : ℕ) : ℕ∞) ↔
      ecomplexity I (single (F (Nat.nthRoot k N))) ≤
        ((2 ^ Nat.nthRoot a (Nat.nthRoot k N) : ℕ) : ℕ∞) := by
  rw [← fits_iff, ← fits_iff, root_root ha hk]; exact transport I hk F hN _

/-- **Stretched-exponential equivalence.** For a Boolean family `F`, say that some positive
reciprocal power `1/a` eventually gives a strict lower bound of $2^{\lfloor n^{1/a}\rfloor}$
on its circuit complexity `ecomplexity`. This property is invariant under the integer power
padding of degree `k≥1`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, poses the stretched-exponential question. Here the power in the
exponent may decrease when the input length increases. -/
theorem stretched_iff (I : Interpretation σ Bool) (F : Family) (hk : k ≠ 0) :
    (∃ a : ℕ, a ≠ 0 ∧ ∀ᶠ N in atTop,
      ((2 ^ Nat.nthRoot a N : ℕ) : ℕ∞) < ecomplexity I (single (padded k hk F N))) ↔
    ∃ a : ℕ, a ≠ 0 ∧ ∀ᶠ n in atTop,
      ((2 ^ Nat.nthRoot a n : ℕ) : ℕ∞) < ecomplexity I (single (F n)) := by
  simp only [← not_le, ← fits_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    filter_upwards [power_large hk _ h, eventually_ge_atTop 1] with n hn hp
    intro hf
    apply hn
    apply (transport I hk F (pow_pos hp _) _).2
    rw [Nat.nthRoot_pow hk]
    apply fits_mono hf
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.le_nthRoot_iff ha).2 ((Nat.pow_nthRoot_le (.inl ha)).trans (Nat.le_self_pow hk n))
  · rintro ⟨a, ha, h⟩
    refine ⟨a * k, mul_ne_zero ha hk, ?_⟩
    filter_upwards [root_large hk _ h, eventually_ge_atTop 1] with N hb hp
    exact fun hf => hb ((transport I hk F hp _).1 (by rwa [← root_root ha hk] at hf))

/-- **Why the full exponential scale is different.** For each padding degree `k≥2` and fixed
positive denominator `c`, eventually even $2^{\lfloor N^{1/k}\rfloor}$ is strictly smaller
than $2^{\lfloor N/c\rfloor}$. Thus merely transporting a linear exponent in the *original*
length does not supply a linear exponent in the *padded* length. This is not a separation of
complexity classes or a refutation of an implication by another method.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks whether the same argument works for full exponential hardness.
The strict eventual comparison of the transported scales is proved here. -/
theorem below_linear_exponent (hk : 2 ≤ k) (c : ℕ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 2 ^ Nat.nthRoot k N < 2 ^ (N / c) := by
  have hk' : k ≠ 0 := by omega
  filter_upwards [root_large hk' _ (eventually_ge_atTop (c + 1))] with N hN
  let n := Nat.nthRoot k N
  have hn : c + 1 ≤ n := hN
  apply Nat.pow_lt_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hc).2
  calc
    (n + 1) * c ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul_left (n + 1) hn]
    _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
    _ ≤ N := Nat.pow_nthRoot_le (.inl hk')

end CircuitHardnessPadding
