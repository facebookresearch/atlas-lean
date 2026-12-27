/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! # Complete histories under the winning bounded-subtraction policy -/

@[expose] public section
namespace MathlibExt.GameTheory.SubtractionHistoryCount

open Finset

/-- **Legal complete history with winning moves enforced.** From a pile of $n$ counters a
move removes between one and $k$ counters without overshooting; the last mover wins. From
a nonmultiple of $k+1$, the player removes the residue modulo $k+1$. From a multiple any
legal move is permitted. A complete history is a list of actual removals ending exactly at
zero. These are histories of play, not full contingent strategies.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.4 and the subtraction example,
p. 14, describe the winning classes for $k=4$. This general history predicate is defined here. -/
def History (k : ℕ) : ℕ → List ℕ → Prop
  | n, [] => n=0
  | n, a::s => 0 < a ∧ a ≤ k ∧ a ≤ n ∧ (n % (k + 1)=0 ∨ a=n % (k + 1)) ∧ History k (n - a) s

/-- **Paired move encoding.** For $m$ rounds that start at a multiple of $k+1$, a word of
$m$ choices from $0,\ldots,k-1$ specifies the entire list: choice $i$ removes $i+1$ and
the reply removes $k-i$. The pairs appear in chronological order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, p. 14, describes the losing multiples for the
four-removal game. This general encoding is defined here. -/
def pairs {k : ℕ} : (m : ℕ) → (Fin m → Fin k) → List ℕ
  | 0, _ => []
  | m + 1, f => ((f 0).val + 1)::(k - (f 0).val)::pairs m (Fin.tail f)

private theorem forced (k m r : ℕ) (hr : 0 < r) (rk : r ≤ k) (s : List ℕ) :
    History k ((k + 1) * m + r) s ↔ ∃ tail, s=r::tail ∧ History k ((k + 1) * m) tail := by
  have modval : ((k + 1) * m + r) % (k + 1)=r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  cases s with
  | nil => simp [History]; omega
  | cons a s => simp [History, modval, hr.ne']; constructor <;> grind

private theorem complete (k m : ℕ) (hk : 0 < k) (s : List ℕ) :
    History k ((k + 1) * m) s ↔ ∃ f : Fin m → Fin k, s=pairs m f := by
  induction m generalizing s with
  | zero => cases s <;> simp [History, pairs]; omega
  | succ m ih =>
    constructor
    · intro w; cases s with
      | nil => dsimp [History] at w; rw [Nat.mul_succ] at w; omega
      | cons a t =>
        obtain ⟨pos, ak, _, _, rest⟩ := w
        have eq : (k + 1) * (m + 1) - a = (k + 1) * m + (k + 1 - a) := by rw [Nat.mul_succ]; omega
        rw [eq] at rest
        obtain ⟨z, rfl, wz⟩ := (forced k m (k + 1 - a) (by omega) (by omega) t).1 rest
        obtain ⟨f, rfl⟩ := (ih z).1 wz
        let d : Fin k := ⟨a - 1, by omega⟩
        refine ⟨Fin.cons d f, ?_⟩; simp [pairs, d]; omega
    · rintro ⟨f, rfl⟩
      let a := (f 0).val + 1; let r := k - (f 0).val
      have bound := (f 0).isLt
      have rest := (ih _).2 ⟨Fin.tail f, rfl⟩
      have w := (forced k m r (by dsimp [r]; omega) (by dsimp [r]; omega)
        (r::pairs m (Fin.tail f))).2
        ⟨_, rfl, rest⟩
      have eq : (k + 1) * (m + 1) - a = (k + 1) * m + r := by dsimp [a, r]; rw [Nat.mul_succ]; omega
      change 0 < a ∧ a ≤ k ∧ a ≤ (k + 1) * (m + 1) ∧ _ ∧ _
      refine ⟨by dsimp [a]; omega, by dsimp [a]; omega, by dsimp [a]; rw [Nat.mul_succ]; omega,
        Or.inl (Nat.mul_mod_right ..), ?_⟩
      change History k ((k + 1) * (m + 1) - a) _; rw [eq]; exact w

private theorem unique {k m : ℕ} : Function.Injective (@pairs k m) := by
  induction m with
  | zero => intro f g _; exact Subsingleton.elim f g
  | succ m ih =>
    intro f g eq; simp only [pairs, List.cons.injEq] at eq
    have same : f 0=g 0 := Fin.ext (by omega)
    have tail := ih eq.2.2; rw [← Fin.cons_self_tail f,← Fin.cons_self_tail g, same, tail]

/-- **Exact number and length of complete plays.** Let $k>0$ and write the initial pile as
$(k+1)m+r$ with $0≤r≤k$. The complete histories under the winning policy form a finite set
of size $k^m$. Each is uniquely encoded by $m$ free choices, preceded by the forced move $r$
when $r>0$. Every history has length $2m$ if $r=0$ and $2m+1$ otherwise. The empty initial
pile has one history: the empty list.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.4 and the subtraction example,
p. 14, give winning classes for removals one through four. The enumeration is proved here. -/
theorem enumerate (k m r : ℕ) (hk : 0 < k) (rk : r ≤ k) :
    let code := fun f : Fin m → Fin k => if r=0 then pairs m f else r::pairs m f
    (∀ s, History k ((k + 1) * m + r) s ↔ ∃! f, s=code f) ∧
      (∃ S : Finset (List ℕ), S.card=k ^ m ∧ ∀ s, s ∈ S ↔ History k ((k + 1) * m + r) s) ∧
      ∀ s, History k ((k + 1) * m + r) s → s.length=2 * m + (if r=0 then 0 else 1) := by
  classical
  intro code
  have inj : Function.Injective code := by
    intro f g e; apply unique
    by_cases z : r=0 <;> simpa [code, z] using e
  have eq (s : List ℕ) : History k ((k + 1) * m + r) s ↔ ∃ f, s=code f := by
    by_cases z : r=0
    · simpa [code, z] using complete k m hk s
    · rw [forced k m r (by omega) rk s]; simp only [code, ite_eq_right z]; constructor
      · rintro ⟨t, rfl, wt⟩; obtain ⟨f, rfl⟩ := (complete k m hk t).1 wt; exact ⟨f, rfl⟩
      · rintro ⟨f, rfl⟩; exact ⟨_, rfl, (complete k m hk _).2 ⟨f, rfl⟩⟩
  have len (n : ℕ) (f : Fin n → Fin k) : (pairs n f).length=2 * n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [pairs, ih, Nat.mul_succ]
  refine ⟨?_,⟨univ.image code, ?_, ?_⟩, ?_⟩
  · intro s; rw [eq]
    exact ⟨fun ⟨f, h⟩ => ⟨f, h, fun g e => inj (e.symm.trans h)⟩, ExistsUnique.exists⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  · intro s; rw [eq]; simp [eq_comm]
  · intro s w; obtain ⟨f, rfl⟩ := (eq s).1 w; by_cases z : r=0 <;> simp [code, z, len]

end MathlibExt.GameTheory.SubtractionHistoryCount
