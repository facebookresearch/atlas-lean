/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.TuringMachine.ReversibleTuringMachineGroup
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Controlled head swaps on a marked word

The two ends of a marked pair give a bit of reversible storage. At either end the machine
sees the same finite register to the right of the pair. The proof uses one extra register
cell whose initial symbol is arbitrary and whose final symbol is unchanged.

## References

* [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
  generators, and computability* (§3.4, proof of Theorem 1.1, p. 28)][barbieri2025reversibleturing]
-/

namespace Cslib.ReversibleTuringMachine

public section

private abbrev Cfg (σ : Type*) := Configuration σ Unit ℤ
private abbrev Word (σ : Type*) (k : ℕ) := Fin k → σ

private def offset : Bool → ℤ
  | false => 0
  | true => 1

private theorem offset_bounds (b : Bool) : 0 ≤ offset b ∧ offset b ≤ 1 := by
  cases b <;> decide

private def window (k : ℕ) := Finset.Icc (-1 : ℤ) (k + 2)

private def letter {σ : Type*} {k : ℕ} (v : window k → σ) (j : ℤ)
    (hlo : -1 ≤ j) (hhi : j ≤ k + 2) : σ := v ⟨j, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩

private def side {σ : Type*} [DecidableEq σ] (z o : σ) {k : ℕ} (v : window k → σ) :
    Option Bool :=
  if letter v 0 (by decide) (by omega) = o ∧ letter v 1 (by decide) (by omega) = z then
    some false
  else if letter v (-1) (by decide) (by omega) = o ∧ letter v 0 (by decide) (by omega) = z then
    some true
  else none

private def block {σ : Type*} {k : ℕ} (v : window k → σ) (b : Bool) : Word σ k := fun j ↦
  letter v (2 + (j : ℕ) - offset b) (by have hb := offset_bounds b; omega)
    (by have hb := offset_bounds b; have hj := j.isLt; omega)

private def slot (k : ℕ) (d : ℤ) : Option (Fin k) :=
  if h : 2 ≤ d ∧ d < 2 + k then some ⟨(d - 2).toNat, by omega⟩ else none

private theorem slot_at {k : ℕ} (j : Fin k) : slot k (2 + (j : ℕ)) = some j := by
  simp [slot, j.isLt]

private def put {σ : Type*} {k : ℕ} (x : ℤ → σ) (i : ℤ) (u : Word σ k) : ℤ → σ :=
  fun t ↦ ((slot k (t - i)).map u).getD (x t)

private theorem put_same {σ : Type*} {k : ℕ} (x : ℤ → σ) (i : ℤ) :
    put x i (fun j : Fin k ↦ x (i + (2 + (j : ℕ)))) = x := by
  funext t
  simp only [put, slot]
  split
  · simp only [Option.map_some, Option.getD_some]
    congr 1
    omega
  · rfl

private theorem put_put {σ : Type*} {k : ℕ} (x : ℤ → σ) (i : ℤ) (u v : Word σ k) :
    put (put x i u) i v = put x i v := by
  funext t
  simp only [put]
  cases slot k (t - i) <;> rfl

private def marked {σ : Type*} (z o : σ) (x : ℤ → σ) (i : ℤ) : Prop := x i = o ∧ x (i + 1) = z

private theorem side_spec {σ : Type*} [DecidableEq σ] {z o : σ} (hne : z ≠ o)
    {c : Cfg σ} (k : ℕ) {b : Bool} :
    side z o (c.read (window k)) = some b ↔ marked z o c.tape (c.head - offset b) := by
  cases b <;> simp [side, letter, Configuration.read, marked, offset, sub_eq_add_neg]
  grind

private theorem block_read {σ : Type*} (c : Cfg σ) (k : ℕ) (b : Bool) :
    block (c.read (window k)) b = fun j : Fin k ↦ c.tape ((c.head - offset b) + (2 + (j : ℕ))) := by
  funext j
  dsimp [block, letter, Configuration.read]
  congr 1
  omega

private abbrev Register (σ : Type*) (k : ℕ) := Bool × Word σ k

private def pose {σ : Type*} (x : ℤ → σ) (i : ℤ) (b : Bool) : Cfg σ := ⟨x, (), i + offset b⟩

private def wordAt {σ : Type*} (k : ℕ) (x : ℤ → σ) (i : ℤ) : Word σ k :=
  fun j ↦ x (i + (2 + (j : ℕ)))

private def actRule {σ : Type*} [DecidableEq σ] (z o : σ) {k : ℕ}
    (f : Register σ k → Register σ k) : LocalRule σ Unit (window k) (window k) := fun p ↦
  match side z o p.1 with
  | none => (p.1, (), 0)
  | some b =>
    let r := f (b, block p.1 b)
    (fun j ↦ ((slot k (j + offset b)).map r.2).getD (p.1 j), (), offset r.1 - offset b)

private theorem act_marked {σ : Type*} [DecidableEq σ] {z o : σ} (hne : z ≠ o) {k : ℕ}
    (f : Register σ k → Register σ k) {x : ℤ → σ} {i : ℤ} (hm : marked z o x i) (b : Bool) :
    (actRule z o f).step (pose x i b) =
      let r := f (b, wordAt k x i)
      pose (put x i r.2) i r.1 := by
  have hs := (side_spec hne (c := pose x i b) k (b := b)).2 (by simpa [pose] using hm)
  have hw : block ((pose x i b).read (window k)) b = wordAt k x i := by
    funext j
    simp [block_read, pose, wordAt]
  apply Configuration.ext
  · funext t
    simp only [LocalRule.step, actRule, hs, hw]
    simp only [pose, Configuration.read, put]
    by_cases ht : t - (i + offset b) ∈ window k
    · have h₁ : t - (i + offset b) + offset b = t - i := by omega
      simp [ht, h₁]
    · have hb := offset_bounds b
      have hout := ht
      simp only [window, Finset.mem_Icc] at hout
      have hn : ¬(2 ≤ t - i ∧ t - i < 2 + k) := by omega
      simp [ht, slot, hn]
  · rfl
  · simp only [LocalRule.step, actRule, hs, hw]
    dsimp [pose]
    omega

private def outside {σ : Type*} (z o : σ) (c : Cfg σ) : Prop :=
  ¬marked z o c.tape c.head ∧ ¬marked z o c.tape (c.head - 1)

private theorem act_outside {σ : Type*} [DecidableEq σ] {z o : σ} (hne : z ≠ o) {k : ℕ}
    (f : Register σ k → Register σ k) {c : Cfg σ} (hc : outside z o c) :
    (actRule z o f).step c = c := by
  have hs : side z o (c.read (window k)) = none := by
    cases he : side z o (c.read (window k)) with
    | none => rfl
    | some b =>
      have hm := (side_spec hne k).1 he
      cases b
      · exact (hc.1 (by simpa [offset] using hm)).elim
      · exact (hc.2 hm).elim
  apply Configuration.ext
  · funext t
    simp [LocalRule.step, actRule, hs, Configuration.read]
  · exact Subsingleton.elim _ _
  · simp [LocalRule.step, actRule, hs]

private theorem frame_cases {σ : Type*} (z o : σ) (c : Cfg σ) : outside z o c ∨
    ∃ (i : ℤ) (b : Bool), marked z o c.tape i ∧ c = pose c.tape i b := by
  by_cases h : marked z o c.tape c.head
  · exact Or.inr ⟨c.head, false, h, by simp [pose, offset]⟩
  by_cases h' : marked z o c.tape (c.head - 1)
  · exact Or.inr ⟨c.head - 1, true, h', by simp [pose, offset]⟩
  exact Or.inl ⟨h, h'⟩

private theorem marked_put {σ : Type*} {z o : σ} {k : ℕ} {x : ℤ → σ} {i : ℤ}
    (hm : marked z o x i) (u : Word σ k) : marked z o (put x i u) i := by
  simpa [marked, put, slot] using hm

private theorem wordAt_put {σ : Type*} {k : ℕ} (x : ℤ → σ) (i : ℤ) (u : Word σ k) :
    wordAt k (put x i u) i = u := by
  funext j
  simp [wordAt, put, slot_at]

private theorem act_id {σ : Type*} [DecidableEq σ] {z o : σ} (hne : z ≠ o) (k : ℕ)
    (c : Cfg σ) : (actRule z o (id : Register σ k → _)).step c = c := by
  obtain hc | ⟨i, b, hm, he⟩ := frame_cases z o c
  · exact act_outside hne _ hc
  · rw [he, act_marked hne _ hm]
    exact congrArg (fun x ↦ pose x i b) (put_same c.tape i)

private theorem act_comp {σ : Type*} [DecidableEq σ] {z o : σ} (hne : z ≠ o) {k : ℕ}
    (g f : Register σ k → Register σ k) (c : Cfg σ) :
    (actRule z o g).step ((actRule z o f).step c) = (actRule z o (g ∘ f)).step c := by
  obtain hc | ⟨i, b, hm, he⟩ := frame_cases z o c
  · simp only [act_outside hne _ hc]
  · rw [he, act_marked hne f hm]
    rw [act_marked hne g (marked_put hm _), act_marked hne _ hm]
    simp only [wordAt_put, Prod.mk.eta, put_put, Function.comp_apply]

private abbrev Machine (σ : Type*) [Finite σ] := reversibleMachines (σ := σ) (Q := Unit) (Γ := ℤ)

private def liftPerm {σ : Type*} [Finite σ] [DecidableEq σ] {z o : σ} (hne : z ≠ o) {k : ℕ}
    (e : Equiv.Perm (Register σ k)) : Machine σ := by
  let inverseLaw (p : Equiv.Perm (Register σ k)) (c : Cfg σ) :
      (actRule z o p.symm).step ((actRule z o p).step c) = c := by
    rw [act_comp hne, p.symm_comp_self, act_id hne]
  exact ⟨⟨(actRule z o e).step, (actRule z o e.symm).step, inverseLaw e, inverseLaw e.symm⟩,
    ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩

private theorem lift_mul {σ : Type*} [Finite σ] [DecidableEq σ] {z o : σ} (hne : z ≠ o) {k : ℕ}
    (e f : Equiv.Perm (Register σ k)) : liftPerm hne (e * f) = liftPerm hne e * liftPerm hne f := by
  apply Subtype.ext
  apply Equiv.ext
  exact fun c ↦ (act_comp hne e f c).symm

private theorem lift_local {σ : Type*} [Finite σ] [DecidableEq σ] {z o : σ} (hne : z ≠ o) {k : ℕ}
    (e : Equiv.Perm (Register σ k)) (h : ∀ r, (e r).1 = r.1) :
    liftPerm hne e ∈ localPermutations := by
  intro c
  change ((actRule z o e).step c).head = c.head
  obtain hc | ⟨i, b, hm, he⟩ := frame_cases z o c
  · rw [act_outside hne _ hc]
  · rw [he, act_marked hne _ hm]
    simp [pose, h]

private def translate {σ : Type*} (d : ℤ) (c : Cfg σ) : Cfg σ := { c with head := c.head + d }

private theorem local_translate {σ : Type*} (d : ℤ) : IsLocal (translate (σ := σ) d) := by
  refine ⟨∅, ∅, fun p ↦ (fun j ↦ False.elim (Finset.notMem_empty _ j.2), p.2, d), ?_⟩
  funext c
  apply Configuration.ext <;> simp [translate, LocalRule.step]

/-- **Right shift of the head.** On a one-state tape indexed by the integers, the shift sends
$(x,h)$ to $(x,h+1)$, without writing any symbols.

Source: [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
generators, and computability* (§3.4, proof of Theorem 1.1)][barbieri2025reversibleturing]. -/
def rightHeadShift (σ : Type*) [Finite σ] : reversibleMachines (σ := σ) (Q := Unit) (Γ := ℤ) :=
  ⟨⟨translate 1, translate (-1), fun c ↦ by simp [translate], fun c ↦ by simp [translate]⟩,
    local_translate 1, local_translate (-1)⟩

/-- **Action of the right shift.** For every tape $x$ and head position $h$, the right shift
satisfies $\tau(x,h)=(x,h+1)$.

Source: [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
generators, and computability* (§3.4, proof of Theorem 1.1)][barbieri2025reversibleturing]. -/
@[simp] theorem rightHeadShift_apply {σ : Type*} [Finite σ] (c : Configuration σ Unit ℤ) :
    (rightHeadShift σ).1 c = { c with head := c.head + 1 } := by rfl

private def flip {α : Type*} (p : α → Bool) : Equiv.Perm (Bool × α) where
  toFun r := (r.1 ^^ p r.2, r.2)
  invFun r := (r.1 ^^ p r.2, r.2)
  left_inv r := by simp
  right_inv r := by simp

private theorem flip_marked {σ : Type*} [DecidableEq σ] [Finite σ] {z o : σ}
    (hne : z ≠ o) {k : ℕ} (p : Word σ k → Bool) {x : ℤ → σ} {i : ℤ}
    (hm : marked z o x i) (b : Bool) :
    (liftPerm hne (flip p)).1 (pose x i b) = pose x i (b ^^ p (wordAt k x i)) := by
  change (actRule z o (flip p)).step _ = _
  rw [act_marked hne _ hm]
  exact congrArg (fun y ↦ pose y i _) (put_same x i)

/-- **Controlled position swap.** Fix distinct letters $z,o$ of a finite alphabet. For
$\ell\ge1$, mark each $i\in\mathbb Z$ with $x(i)=o$ and $x(i+j)=z$ for $1\le j\le\ell$;
there is no condition on $x(i+\ell+1)$. On the unchanged tape $x$, exchange the head positions
$i,i+1$ at each mark and fix every other head position. These pairs are disjoint since $z\ne o$.
At length zero use the identity by convention.

Source: [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
generators, and computability* (§3.4, proof of Theorem 1.1,
p. 28)][barbieri2025reversibleturing]. -/
def controlledPositionSwap {σ : Type*} [Finite σ] [DecidableEq σ] (z o : σ) (hne : z ≠ o) :
    ℕ → reversibleMachines (σ := σ) (Q := Unit) (Γ := ℤ)
  | 0 => 1
  | k + 1 => liftPerm hne (flip fun u : Word σ k ↦ decide (∀ j, u j = z))

/-- **Zero-length convention.** The extension of the positive-length family to length zero
satisfies $s_0=1$, the identity machine. The cited construction uses positive lengths; the
value at zero is a convention of this formalization.

Source: [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
generators, and computability* (§3.4, proof of Theorem 1.1,
p. 28)][barbieri2025reversibleturing]. -/
@[simp] theorem controlledPositionSwap_zero {σ : Type*} [Finite σ] [DecidableEq σ] (z o : σ)
    (hne : z ≠ o) : controlledPositionSwap z o hne 0 = 1 := by rfl

/-- **Controlled position swaps are involutions.** For every length $\ell$, applying the head
swap twice gives the original configuration: $s_\ell^2=1$.

Source: [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
generators, and computability* (§3.4, p. 28)][barbieri2025reversibleturing]. -/
theorem controlledPositionSwap_involutive {σ : Type*} [Finite σ] [DecidableEq σ] (z o : σ)
    (hne : z ≠ o) (ℓ : ℕ) : Function.Involutive (controlledPositionSwap z o hne ℓ).1 := by
  cases ℓ with
  | zero => exact fun _ ↦ rfl
  | succ k => exact (controlledPositionSwap z o hne (k + 1)).1.left_inv

/-- **Action of a controlled position swap.** For a run of $k+1$ zeros, test for a marked word
first at the head $h$ and then at $h-1$. The respective new positions are $h+1$ and $h-1$;
if neither test succeeds the position stays $h$. The tape and state never change.

Source: [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
generators, and computability* (§3.4, p. 28)][barbieri2025reversibleturing]. -/
theorem controlledPositionSwap_apply {σ : Type*} [Finite σ] [DecidableEq σ] (z o : σ)
    (hne : z ≠ o) (k : ℕ) (c : Configuration σ Unit ℤ) :
    (controlledPositionSwap z o hne (k + 1)).1 c =
      let hit := fun i ↦ (c.tape i = o ∧ c.tape (i + 1) = z) ∧
        ∀ j : Fin k, c.tape (i + (2 + (j : ℕ))) = z
      { c with head := if hit c.head then c.head + 1 else if hit (c.head - 1) then c.head - 1
        else c.head } := by
  obtain hc | ⟨i, b, hm, he⟩ := frame_cases z o c
  · have hl := hc.1
    have hr := hc.2
    rw [controlledPositionSwap]
    change (actRule z o _).step c = _
    rw [act_outside hne _ hc]
    unfold marked at hl hr
    simp only [hl, hr, false_and, ite_false]
  · rw [he, controlledPositionSwap, flip_marked hne _ hm]
    obtain ⟨ho, hz⟩ := hm
    cases b <;> by_cases ha : ∀ j : Fin k, c.tape (i + (2 + (j : ℕ))) = z <;>
      simp [pose, offset, wordAt, ho, hz, hne, Ne.symm hne, ha]

private theorem sameControl {σ : Type*} [Finite σ] [DecidableEq σ] {z o : σ}
    (hne : z ≠ o) {k m : ℕ} (p : Word σ k → Bool) (q : Word σ m → Bool)
    (h : ∀ x i, p (wordAt k x i) = q (wordAt m x i)) :
    liftPerm hne (flip p) = liftPerm hne (flip q) := by
  apply Subtype.ext
  apply Equiv.ext
  intro c
  obtain hc | ⟨i, b, hm, he⟩ := frame_cases z o c
  · change (actRule z o _).step c = (actRule z o _).step c
    rw [act_outside hne _ hc, act_outside hne _ hc]
  · rw [he, flip_marked hne p hm, flip_marked hne q hm, h]

private def prefixZero {σ : Type*} [DecidableEq σ] (z : σ) {k : ℕ} (u : Word σ (k + 1)) : Bool :=
  decide (∀ j : Fin k, u j.castSucc = z)

-- The extra cell is a borrowed register. Change it only if the prefix is zero, without
-- modifying any of the symbols on which that test depends.
private def exchange {σ : Type*} [DecidableEq σ] (z a : σ) {k : ℕ} (u : Word σ (k + 1)) :
    Word σ (k + 1) :=
  if prefixZero z u then Function.update u (Fin.last k) (Equiv.swap z a (u (Fin.last k))) else u

private theorem prefix_exchange {σ : Type*} [DecidableEq σ] (z a : σ) {k : ℕ}
    (u : Word σ (k + 1)) : prefixZero z (exchange z a u) = prefixZero z u := by
  unfold exchange
  split
  · simp [prefixZero, Fin.castSucc_ne_last]
  · rfl

private def exchangePerm {σ : Type*} [DecidableEq σ] (z a : σ) (k : ℕ) :
    Equiv.Perm (Word σ (k + 1)) := by
  have hi : Function.Involutive (exchange (k := k) z a) := by
    intro u
    rw [exchange, prefix_exchange]
    by_cases hp : prefixZero z u = true <;> simp [hp, exchange]
  exact hi.toPerm _

section Generation

private abbrev available {σ : Type*} [Finite σ] [DecidableEq σ] {z o : σ} (hne : z ≠ o)
    (H : Subgroup (Machine σ)) {k : ℕ} (p : Word σ k → Bool) : Prop := liftPerm hne (flip p) ∈ H

variable {σ : Type*} [Finite σ] [DecidableEq σ] {z o : σ} (hne : z ≠ o)

private theorem addControl (H : Subgroup (Machine σ)) {k : ℕ} {p q : Word σ k → Bool}
    (hp : available hne H p)
    (hq : available hne H q) : available hne H (fun u ↦ p u ^^ q u) := by
  have he : flip (fun u ↦ p u ^^ q u) = flip q * flip p := by
    ext r : 1
    exact Prod.ext (Bool.xor_assoc ..).symm rfl
  change liftPerm hne _ ∈ H
  rw [he, lift_mul]
  exact H.mul_mem hq hp

private theorem conjugateControl (H : Subgroup (Machine σ)) {k : ℕ} (hl : localPermutations ≤ H)
    (e : Equiv.Perm (Word σ k)) {p : Word σ k → Bool} (hp : available hne H p) :
    available hne H (fun u ↦ p (e u)) := by
  let relabel (t : Equiv.Perm (Word σ k)) := (Equiv.refl Bool).prodCongr t
  have he : flip (fun u ↦ p (e u)) = relabel e.symm * (flip p * relabel e) := by
    apply Equiv.ext
    intro r
    exact Prod.ext rfl (e.symm_apply_apply r.2).symm
  have hlift (t : Equiv.Perm (Word σ k)) := hl (lift_local hne (relabel t) fun _ ↦ rfl)
  change liftPerm hne _ ∈ H
  rw [he, lift_mul, lift_mul]
  exact H.mul_mem (hlift e.symm) (H.mul_mem hp (hlift e))

private theorem scratchControl (H : Subgroup (Machine σ)) (hl : localPermutations ≤ H)
    (hs : controlledPositionSwap z o hne 2 ∈ H)
    (k : ℕ) : available hne H (fun u : Word σ (k + 1) ↦ decide (u (Fin.last k) = z)) := by
  let first := fun u : Word σ (k + 1) ↦ decide (u 0 = z)
  have hf : available hne H first := by
    change liftPerm hne (flip first) ∈ H
    rw [sameControl hne first (fun u : Word σ 1 ↦ decide (∀ j, u j = z))]
    · exact hs
    · intro x i
      simp [first, wordAt]
  let e := (Equiv.swap (0 : Fin (k + 1)) (Fin.last k)).arrowCongr (Equiv.refl σ)
  have he (u : Word σ (k + 1)) : first (e u) = decide (u (Fin.last k) = z) := by
    simp [e, first, Equiv.arrowCongr]
  simpa only [he] using conjugateControl hne H hl e hf

-- For a successful prefix test, the factors indexed by S flip exactly on scratch symbols in S.
-- For a failed test they are identical, so only the parity of the number of factors matters.
private def mask (z : σ) (S : Finset σ) {k : ℕ} (u : Word σ (k + 1)) : Bool :=
  if prefixZero z u then decide (u (Fin.last k) ∈ S)
  else decide (¬Even S.card ∧ u (Fin.last k) = z)

omit [Finite σ] in
private theorem mask_insert (a : σ) {S : Finset σ} (ha : a ∉ S) {k : ℕ} (u : Word σ (k + 1)) :
    mask z (insert a S) u = (mask z S u ^^ decide (exchange z a u (Fin.last k) = z)) := by
  by_cases h : prefixZero z u = true
  · simp [mask, h, exchange, Equiv.swap_apply_eq_iff]
    by_cases he : u (Fin.last k) = a <;> simp_all
  · simp [mask, h, exchange, Finset.card_insert_of_notMem ha, Nat.even_add_one]
    by_cases hc : Even S.card <;> by_cases hs : u (Fin.last k) = z <;> simp_all

private theorem maskControl (H : Subgroup (Machine σ)) (hl : localPermutations ≤ H)
    (hs : controlledPositionSwap z o hne 2 ∈ H) (k : ℕ) (S : Finset σ) :
    available hne H (mask (k := k) z S) := by
  induction S using Finset.induction_on with
  | empty =>
    apply hl (lift_local hne _ ?_)
    intro r
    simp [flip, mask]
  | @insert a S ha ih =>
    have hgate := conjugateControl hne H hl (exchangePerm z a k) (scratchControl hne H hl hs k)
    have step := addControl hne H ih hgate
    convert step using 1
    exact funext (mask_insert a ha)

end Generation

/-- **One controlled position swap suffices on an even alphabet.** Let $z\ne o$ be letters of a
finite alphabet of even size. For every $\ell\ge1$, the swap on occurrences of $oz^\ell$ belongs
to the subgroup generated by all head-fixing local permutations, the unit right shift, and the
single swap on $oz^2$. The tape, including the cell after the specified zeros, is restored.

Source: [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
generators, and computability* (§3.4, proof of Theorem 1.1,
p. 28)][barbieri2025reversibleturing]. -/
theorem controlledPositionSwap_mem_closure {σ : Type*} [Fintype σ] [DecidableEq σ]
    (z o : σ) (hne : z ≠ o) (heven : Even (Fintype.card σ)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    controlledPositionSwap z o hne ℓ ∈ Subgroup.closure
      ((localPermutations (σ := σ) (Q := Unit) (Γ := ℤ)).carrier ∪
        {rightHeadShift σ, controlledPositionSwap z o hne 2}) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  let H : Subgroup (Machine σ) := Subgroup.closure
    ((localPermutations (σ := σ) (Q := Unit) (Γ := ℤ)).carrier ∪
      {rightHeadShift σ, controlledPositionSwap z o hne 2})
  have hl : localPermutations ≤ H := fun _ ha ↦ Subgroup.subset_closure (Or.inl ha)
  have hs : controlledPositionSwap z o hne 2 ∈ H := Subgroup.subset_closure (Or.inr (by simp))
  have hall := maskControl hne H hl hs k Finset.univ
  have hmask (u : Word σ (k + 1)) : mask z Finset.univ u = prefixZero z u := by
    cases hp : prefixZero z u <;> simp [mask, hp, heven]
  change liftPerm hne (flip _) ∈ H
  rw [sameControl hne _ (mask (k := k) z Finset.univ)]
  · exact hall
  · intro x i
    rw [hmask]
    rfl

end

end Cslib.ReversibleTuringMachine
