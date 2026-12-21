/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.RegularQuotient
public import MathlibExt.Data.Nat.BitEncodingLaws
import Cslib.Computability.Languages.RegularLanguage

/-!
# Binary sums of regular languages

The adder reads the most significant bits first. It guesses two input bits and the carry
from the unread suffix. If the previous carry was $d$ and the new carry is $e$, a column
with input bits $a,b$ and output bit $c$ must satisfy $2d+c=a+b+e$. Starting and ending
with carry zero enforces exact addition. To remove any width restriction, prefix both input
languages with $0^*$ and take the left quotient of the output by $0^*$.
-/

public section

namespace Cslib.Language

private abbrev val := Nat.ofBitsBE

private theorem val_snoc (w : List Bool) (b : Bool) : val (w ++ [b]) = 2 * val w + b.toNat := by
  change Nat.ofBitsBE (w ++ [b]) = _
  rw [Nat.ofBitsBE_append]
  have hb : Nat.ofBitsBE [b] = b.toNat := by cases b <;> rfl
  simp [hb, Nat.mul_comm]

private abbrev adderState (S T : Type) := S × T × Fin 2

private def adder {S T : Type} (A : DFA Bool S) (B : DFA Bool T) : NFA Bool (adderState S T) where
  start := {(A.start, B.start, 0)}
  accept := {q | q.1 ∈ A.accept ∧ q.2.1 ∈ B.accept ∧ q.2.2 = 0}
  step p c := {q | ∃ a b : Bool, A.step p.1 a = q.1 ∧ B.step p.2.1 b = q.2.1 ∧
    2 * p.2.2.val + c.toNat = a.toNat + b.toNat + q.2.2.val}

private theorem split_last {w : List Bool} {n : ℕ} (h : w.length = n + 1) :
    ∃ u b, w = u ++ [b] ∧ u.length = n := by
  cases w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton u b => exact ⟨u, b, rfl, by simpa using h⟩

-- The output prefix exceeds the sum of the guessed prefixes by exactly the carry.
private theorem mem_adder_eval {S T : Type} (A : DFA Bool S) (B : DFA Bool T) (w : List Bool)
    (s : S) (t : T) (d : Fin 2) : (s, t, d) ∈ (adder A B).eval w ↔
      ∃ x y : List Bool, x.length = w.length ∧ y.length = w.length ∧
        A.eval x = s ∧ B.eval y = t ∧ val w = val x + val y + d.val := by
  induction w using List.reverseRecOn generalizing s t d with
  | nil =>
    change (s, t, d) = (A.start, B.start, 0) ↔ _
    constructor
    · rintro ⟨⟩; exact ⟨[], [], rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨x, y, hx, hy, rfl, rfl, hd⟩
      obtain rfl := List.length_eq_zero_iff.mp hx
      obtain rfl := List.length_eq_zero_iff.mp hy
      change 0 = 0 + d.val at hd
      exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by simpa using hd.symm)))
  | append_singleton w c ih =>
    rw [NFA.eval_append_singleton, NFA.mem_stepSet]
    constructor
    · rintro ⟨⟨p, q, e⟩, hp, a, b, ha, hb, hc⟩
      obtain ⟨x, y, hx, hy, rfl, rfl, hv⟩ := (ih p q e).1 hp
      refine ⟨x ++ [a], y ++ [b], by simp [hx], by simp [hy], ?_, ?_, ?_⟩
      · exact (DFA.eval_append_singleton ..).trans ha
      · exact (DFA.eval_append_singleton ..).trans hb
      · change 2 * e.val + c.toNat = a.toNat + b.toNat + d.val at hc
        simp only [val_snoc]; omega
    · rintro ⟨x, y, hx, hy, rfl, rfl, hv⟩
      obtain ⟨u, a, rfl, hu⟩ := split_last (by simpa using hx : x.length = w.length + 1)
      obtain ⟨v, b, rfl, hv'⟩ := split_last (by simpa using hy : y.length = w.length + 1)
      simp only [val_snoc] at hv
      have ha := Bool.toNat_le a
      have hb := Bool.toNat_le b
      have hc := Bool.toNat_le c
      have he : val u + val v ≤ val w ∧ val w < val u + val v + 2 := by omega
      let e : Fin 2 := ⟨val w - (val u + val v), by omega⟩
      have hval : val w = val u + val v + e.val := by dsimp [e]; omega
      refine ⟨(A.eval u, B.eval v, e), (ih ..).2 ⟨u, v, hu, hv', rfl, rfl, hval⟩,
        a, b, (A.eval_append_singleton ..).symm, (B.eval_append_singleton ..).symm, ?_⟩
      change 2 * e.val + c.toNat = a.toNat + b.toNat + d.val
      omega

private def aligned (L K : Language Bool) : Language Bool :=
  {w | ∃ x ∈ L, ∃ y ∈ K, x.length = w.length ∧ y.length = w.length ∧ val w = val x + val y}

private theorem aligned_regular {L K : Language Bool} (hL : L.IsRegular) (hK : K.IsRegular) :
    (aligned L K).IsRegular := by
  classical
  obtain ⟨S, _, A, rfl⟩ := hL
  obtain ⟨T, _, B, rfl⟩ := hK
  refine ⟨Set (adderState S T), inferInstance, (adder A B).toDFA, ?_⟩
  rw [NFA.toDFA_correct]
  ext w
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨⟨s, t, d⟩, ⟨hs, ht, rfl⟩, h⟩
    obtain ⟨x, y, hx, hy, rfl, rfl, hv⟩ := (mem_adder_eval A B w s t 0).1 h
    exact ⟨x, hs, y, ht, hx, hy, by simpa using hv⟩
  · rintro ⟨x, hx, y, hy, hlen, hlen', hv⟩
    exact ⟨(A.eval x, B.eval y, 0), ⟨hx, hy, rfl⟩,
      (mem_adder_eval ..).2 ⟨x, y, hlen, hlen', rfl, rfl, by simpa using hv⟩⟩

open scoped Computability

private abbrev zeros : Language Bool := ({[false]} : Language Bool)∗

private theorem val_prefix {z : List Bool} (hz : z ∈ zeros) (w : List Bool) :
    val (z ++ w) = val w := by
  obtain ⟨l, rfl, hl⟩ := Language.mem_kstar.1 hz
  clear hz
  induction l with
  | nil => rfl
  | cons u l ih =>
    have hu : u = [false] := hl u (by simp)
    subst u
    simpa [Nat.ofBitsBE_cons] using ih (fun v hv => hl v (by simp [hv]))

private theorem replicate_mem_zeros (n : ℕ) : List.replicate n false ∈ zeros := by
  refine Language.mem_kstar.2 ⟨List.replicate n [false], ?_, ?_⟩
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ, List.flatten_cons]
      exact congrArg (false :: ·) ih
  · intro y hy
    exact (List.eq_of_mem_replicate hy)

private theorem pad_to {L : Language Bool} {w : List Bool} (hw : w ∈ L) {n : ℕ}
    (hn : w.length ≤ n) :
    ∃ u ∈ zeros * L, u.length = n ∧ val u = val w := by
  let z := List.replicate (n - w.length) false
  have hz : z ∈ zeros := replicate_mem_zeros _
  exact ⟨z ++ w, Language.append_mem_mul hz hw, by simp [z]; omega, val_prefix hz w⟩

/-- **Regularity of binary sums.** If $L$ and $K$ are regular binary languages, then so is
$\{w \mid \exists x\in L,\ y\in K,\ \langle w\rangle_2=\langle x\rangle_2+\langle y\rangle_2\}$.
The values are natural numbers in big-endian notation. All three words may have different
lengths and arbitrary leading zeros, and the empty word represents zero.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 11, p. 21,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of all binary representations of sums from two regular binary languages; its examples
allow leading zeros and assign zero to the empty word. The exact-sum construction is proved here. -/
theorem IsRegular.binarySum {L K : Language Bool} (hL : L.IsRegular) (hK : K.IsRegular) :
    Language.IsRegular {w | ∃ x ∈ L, ∃ y ∈ K,
      Nat.ofBitsBE w = Nat.ofBitsBE x + Nat.ofBitsBE y} := by
  have hz : zeros.IsRegular := IsRegular.kstar (IsRegular.char false)
  have hr := IsRegular.leftQuotientSet
    (aligned_regular (IsRegular.mul hz hL) (IsRegular.mul hz hK)) zeros
  refine Eq.subst (motive := Language.IsRegular) ?_ hr
  ext w
  constructor
  · rintro ⟨p, hp, u, hu, v, hv, _, _, he⟩
    obtain ⟨a, ha, x, hx, rfl⟩ := Language.mem_mul.1 hu
    obtain ⟨b, hb, y, hy, rfl⟩ := Language.mem_mul.1 hv
    exact ⟨x, hx, y, hy, by simpa only [val_prefix hp, val_prefix ha, val_prefix hb] using he⟩
  · rintro ⟨x, hx, y, hy, he⟩
    let n := max w.length (max x.length y.length)
    obtain ⟨u, hu, hlen, hval⟩ := pad_to hx (n := n) (by dsimp [n]; omega)
    obtain ⟨v, hv, hlen', hval'⟩ := pad_to hy (n := n) (by dsimp [n]; omega)
    let p := List.replicate (n - w.length) false
    have hp : p ∈ zeros := replicate_mem_zeros _
    have hn : (p ++ w).length = n := by simp [p, n]
    exact ⟨p, hp, u, hu, v, hv, hlen.trans hn.symm, hlen'.trans hn.symm, by
      rw [val_prefix hp, hval, hval']; exact he⟩

end Cslib.Language
