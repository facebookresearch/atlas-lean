/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.GoldreichLevin
import CSLibExt.Computability.Complexity.ACGateBridge
import Mathlib.Tactic

/-!
# Coin tossing with a committed parity

The sender publishes a permutation image and a mask, the receiver sends a challenge bit, and
the sender opens the preimage. The verified result is the challenge XOR the inner product of
the preimage with the mask. Failure to open is a separate outcome, not either value of the coin.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint draft, §10.4.4, p. 202, and Theorem 10.14, p. 197,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The circuit reduction uses the existing
formal Goldreich–Levin theorem; the transcript and the treatment of abort are stated here.
-/

public section

namespace Cslib.Crypto.ParityCoin

open MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin
open Cslib.Complexity.Classes
open Finset

private abbrev Word (n : ℕ) := Fin n → Bool

/-- **Verified opening of the committed-parity coin.**
After public message $(y,r)$ and challenge $b$, an opening $x$ yields $b$ XOR the parity of the
coordinatewise products of $x$ and $r$ only when the public function sends $x$ to $y$. An absent
or inconsistent opening yields no coin. In an honest transcript $y$ is the image of $x$.

Source: Arora and Barak, 8 January 2007 draft, §10.4.4, p. 202,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source's image check and XOR;
absence of an opening is explicitly represented rather than counted as a bit. -/
@[expose] def finish {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool))
    (msg : (Fin n → Bool) × (Fin n → Bool)) (b : Bool) (opening : Option (Fin n → Bool)) :
    Option Bool := opening.bind fun x ↦ if f x = msg.1 then some (b ^^ xorDot x msg.2) else none

private theorem opened {n} {f : Word n → Word n} {msg b opening t}
    (h : finish f msg b opening = some t) :
    ∃ x, f x = msg.1 ∧ (b ^^ xorDot x msg.2) = t := by
  cases opening with
  | none => simp [finish] at h
  | some x =>
    by_cases hx : f x = msg.1
    · exact ⟨x, hx, by simpa [finish, hx] using h⟩
    · simp [finish, hx] at h

/-- **An opening strategy cannot force either side of a fair challenge.**
For an injective public map, fix a first message and a desired bit. Even if the sender chooses
the opening after seeing the challenge, at most one of the two challenges yields that desired
bit. For an honest opening exactly one does. This bounds the unconditional probability of
producing the desired bit, not the probability conditioned on the sender choosing to open.

Source: Arora and Barak, 8 January 2007 draft, §10.4.4, p. 202,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Injectivity implements the source's
binding argument, with selective abort distinguished from a successful outcome. -/
theorem sender_bound {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool)) (hf : Function.Injective f)
    (msg : (Fin n → Bool) × (Fin n → Bool)) (target : Bool)
    (give : Bool → Option (Fin n → Bool)) (x r : Fin n → Bool) :
    (univ.filter (fun b ↦ finish f msg b (give b) = some target)).card ≤ 1 ∧
      (univ.filter (fun b ↦ finish f (f x, r) b (some x) = some target)).card = 1 := by
  constructor
  · apply card_le_one.mpr; intro b hb c hc
    obtain ⟨u, hu, hbu⟩ := opened (mem_filter.mp hb).2
    obtain ⟨v, hv, hcv⟩ := opened (mem_filter.mp hc).2
    obtain rfl := hf (hu.trans hv.symm)
    cases b <;> cases c <;> cases h : xorDot u msg.2 <;> simp_all
  · simp only [finish, Option.bind_some, ite_true, Option.some.injEq]
    cases xorDot x r <;> cases target <;> decide

private def normalize (target : Bool) (C : List GLGate) :=
  if target && !C.isEmpty then C ++ [(2, [C.length - 1])] else C

private theorem last_not (l : List Bool) (hl : l ≠ []) :
    some (!(l.getD (l.length - 1) false)) = l.getLast?.map (!·) := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l b _ =>
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.getLast?_concat,
      Option.map_some]
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp

private theorem normalized_eval (C : List GLGate) (a : List Bool) (t : Bool) :
    (glCircuitEval (normalize t C) a).getLast? = (glCircuitEval C a).getLast?.map (· ^^ t) := by
  cases t with
  | false => simp [normalize]
  | true =>
    by_cases hc : C = []
    · subst C; rfl
    · have len : (glCircuitEval C a).length = C.length := by simp [glCircuitEval]
      have pos : glCircuitEval C a ≠ [] := by
        intro h; rw [h] at len; exact hc (List.length_eq_zero_iff.mp len.symm)
      simp only [normalize, Bool.true_and, List.isEmpty_eq_false_iff.mpr hc, Bool.not_false,
        ite_true, Bool.xor_true]
      simp only [glCircuitEval, List.map_append, List.map_cons, List.map_nil,
        circuitEval_append_singleton, acGateOfPair, gateValue, List.getLast?_concat]
      change some (!(List.getD (glCircuitEval C a) (C.length - 1) false)) = _
      rw [← len]; exact last_not _ pos

/-- **Success probability for producing a chosen coin with a circuit reply.**
With independent uniform $n$-bit preimage and mask, give the serialized Boolean receiver circuit
the permutation image followed by the mask. If it returns a last-gate bit, use that bit as the
challenge and open honestly. Count the fraction of the $2^{2n}$ pairs for which the verified coin
has the specified target value. A receiver that sends no bit has success probability zero.

Source: Arora and Barak, 8 January 2007 draft, §10.4.4, p. 202,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This specifies the receiver's experiment
for the source's protocol, using finite circuit inputs and uniform ordered pairs. -/
noncomputable def forceProb {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool)) (C : List GLGate)
    (target : Bool) : ℚ :=
  (Set.ncard {xr : (Fin n → Bool) × (Fin n → Bool) |
    ((glCircuitEval C (List.ofFn (glPair (f xr.1) xr.2))).getLast?.bind
      fun b ↦ finish f (f xr.1, xr.2) b (some xr.1)) = some target} : ℚ) / 2 ^ (2 * n)

private theorem reduction {n : ℕ} (f : Word n → Word n) (C : List GLGate) (t : Bool) :
    forceProb f C t = predictSucc (normalize t C) f := by
  unfold forceProb predictSucc; congr 2
  congr 1; ext xr
  change (_ = _) ↔ (_ = _)
  rw [normalized_eval]
  cases h : (glCircuitEval C (List.ofFn (glPair (f xr.1) xr.2))).getLast? with
  | none => simp
  | some b => cases b <;> cases t <;> cases hx : xorDot xr.1 xr.2 <;> simp [finish, hx]

/-- **Exact finite reduction from forcing a coin to predicting the committed parity.**
For either target bit and any receiver gate list, a predictor with at most one additional gate
has success probability exactly equal to the receiver's probability of producing that target.
It reads the same public first message. This identity needs no hardness or injectivity assumption;
if the receiver has no gate, both success probabilities are zero.

Source: Arora and Barak, 8 January 2007 draft, §10.4.4, p. 202,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source connects receiver control of
the coin to parity prediction. The finite game identity and gate count are supplied here. -/
theorem receiver_predictor {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool)) (C : List GLGate)
    (target : Bool) : ∃ D : List GLGate, D.length ≤ C.length + 1 ∧
      forceProb f C target = predictSucc D f := by
  refine ⟨normalize target C, ?_, reduction f C target⟩
  unfold normalize; split <;> simp

/-- **A polynomial-size receiver has negligible bias toward a chosen coin.**
Assume a bijective family on binary words has polynomial-size forward circuits and every
polynomial-size inverter family succeeds only with negligible probability. Then for every
polynomial-size receiver and either target (even chosen separately at each width), its excess
probability above one half of obtaining that target with an honest sender is negligible. The
associated parity predictor adds at most one NOT gate; an empty reply is not a successful toss.

Source: Arora and Barak, 8 January 2007 draft, §10.4.4, p. 202, and Theorem 10.14, p. 197,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This composes the source's coin protocol
with hard-core parity security in the nonuniform gate-list model; no concrete inversion-time
exponent or fairness conditioned on completion is asserted. -/
theorem receiver_bias (f : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool))
    (bij : ∀ n, Function.Bijective (f n))
    (forward : ∃ p : Polynomial ℕ, ∀ n, ∃ C : List GLGate, C.length ≤ p.eval n ∧
      ∀ x, glCircuitOutputs C (List.ofFn x) n = List.ofFn (f n x))
    (oneway : ∀ (D : (n : ℕ) → List GLGate) (q : Polynomial ℕ),
      (∀ n, (D n).length ≤ q.eval n) → Negligible (fun n ↦ invertSucc (D n) (f n)))
    (C : (n : ℕ) → List GLGate) (p : Polynomial ℕ) (bound : ∀ n, (C n).length ≤ p.eval n)
    (target : ℕ → Bool) :
    Negligible (fun n ↦ max 0 (forceProb (f n) (C n) (target n) - 1 / 2)) := by
  simp_rw [reduction]
  apply goldreich_levin f bij forward oneway _ (p + 1)
  intro n; have h := bound n; simp only [Polynomial.eval_add, Polynomial.eval_one]
  unfold normalize; split <;> simp <;> omega

end Cslib.Crypto.ParityCoin
