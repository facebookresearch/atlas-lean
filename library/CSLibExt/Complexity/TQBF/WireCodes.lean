/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.Tseitin
public import CSLibExt.Computability.Machines.Turing.MultiTape.Code
public import Mathlib.Data.Nat.Pairing

/-!
# Codes for wires of the configuration circuit

Injective numberings of the bits of a windowed machine configuration (`Bit`) and of the internal
wires of the step circuit (`Nm`).

* `Bit.code` numbers the bits by consecutive offsets: the states, the input-head positions, the two
  output bits and then the cells. It uses each of the `bitW N m k D` numbers once.
* `Nm.code` numbers the wires by `code3 tag f₁ f₂ f₃ = 16 ⟨f₁, ⟨f₂, f₃⟩⟩ + tag`, where `⟨·, ·⟩` is
  Mathlib's square-shell pairing `Nat.pair`. It need not be onto: unused numbers are harmless.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Machine

/-- **Three-field codes.** For a tag $t$ and fields $f_1, f_2, f_3$, the number
$16 \langle f_1, \langle f_2, f_3 \rangle \rangle + t$, where $\langle \cdot, \cdot \rangle$ is
the square-shell pairing `Nat.pair`. -/
def code3 (tag f₁ f₂ f₃ : ℕ) : ℕ := 16 * Nat.pair f₁ (Nat.pair f₂ f₃) + tag

private theorem code3_inj {t f₁ f₂ f₃ t' g₁ g₂ g₃ : ℕ} (ht : t < 16) (ht' : t' < 16)
    (h : code3 t f₁ f₂ f₃ = code3 t' g₁ g₂ g₃) : t = t' ∧ f₁ = g₁ ∧ f₂ = g₂ ∧ f₃ = g₃ := by
  unfold code3 at h
  have h1 : t = t' := by omega
  have h2 : Nat.pair f₁ (Nat.pair f₂ f₃) = Nat.pair g₁ (Nat.pair g₂ g₃) := by omega
  rw [Nat.pair_eq_pair] at h2
  obtain ⟨rfl, h3⟩ := h2
  rw [Nat.pair_eq_pair] at h3
  exact ⟨h1, rfl, h3⟩

private theorem code3_lt {t f₁ f₂ f₃ M : ℕ} (ht : t < 16) (h₁ : f₁ < M) (h₂ : f₂ < M) (h₃ : f₃ < M)
    :
    code3 t f₁ f₂ f₃ < 16 * (M ^ 2 + 1) ^ 2 := by
  unfold code3
  have hp := Nat.pair_lt_max_add_one_sq f₂ f₃
  have hm : max f₂ f₃ + 1 ≤ M := by omega
  have hp' : Nat.pair f₂ f₃ < M ^ 2 :=
    lt_of_lt_of_le hp (Nat.pow_le_pow_left hm 2)
  have hq := Nat.pair_lt_max_add_one_sq f₁ (Nat.pair f₂ f₃)
  have hm' : max f₁ (Nat.pair f₂ f₃) + 1 ≤ M ^ 2 + 1 := by
    have : f₁ ≤ M ^ 2 := le_trans h₁.le (Nat.le_self_pow (by omega) M)
    exact Nat.succ_le_succ (max_le this hp'.le)
  have hq' : Nat.pair f₁ (Nat.pair f₂ f₃) < (M ^ 2 + 1) ^ 2 :=
    lt_of_lt_of_le hq (Nat.pow_le_pow_left hm' 2)
  omega

/-- **Codes of optional bits.** $\mathrm{none} \mapsto 0$,
$\mathrm{some}(\mathrm{false}) \mapsto 1$,
$\mathrm{some}(\mathrm{true}) \mapsto 2$. -/
def ob : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private theorem ob_lt (a : Option Bool) : ob a < 3 := by cases a with
  | none => decide
  | some b => cases b <;> decide

private theorem ob_inj {a a' : Option Bool} (h : ob a = ob a') : a = a' := by
  rcases a with _ | _ | _ <;> rcases a' with _ | _ | _ <;> simp_all [ob]

private theorem toNat_inj {b b' : Bool} (h : b.toNat = b'.toNat) : b = b' := by
  cases b <;> cases b' <;> simp_all

/-! ### Bits of a windowed configuration -/

/-- **Bits of a windowed configuration.** For $N$ states, $m$ input-head positions, $k$ work
tapes and windows of $D$ cells: a state bit $q < N$, an input-head bit $p < m$, a cell bit
$(i, u, b)$ (tape $i$, window cell $u < D$, $b$ false for "nonblank" and true for "value"), and the
two output bits ("some output written", "first output bit is true"). -/
inductive Bit (N m k D : ℕ) where
  | st (q : Fin N)
  | ip (p : Fin m)
  | cell (i : Fin k) (u : Fin D) (b : Bool)
  | ow
  | ov

/-- **Codes of bits.** With $M = N + m$: $\mathrm{st}(q) \mapsto q$, $\mathrm{ip}(p) \mapsto N + p$,
$\mathrm{ow} \mapsto M$, $\mathrm{ov} \mapsto M + 1$ and
$\mathrm{cell}(i, u, b) \mapsto M + 2 + 2(iD + u) + b$, with $b$ read as $0$ or $1$. -/
def Bit.code {N m k D : ℕ} : Bit N m k D → ℕ
  | st q => q
  | ip p => N + p
  | ow => N + m
  | ov => N + m + 1
  | cell i u b => N + m + 2 + 2 * (i * D + u) + b.toNat

/-- **Number of bit positions.** $N + m + 2 + 2kD$. -/
def bitW (N m k D : ℕ) : ℕ := N + m + 2 + 2 * (k * D)

private theorem lt_mul_of_lt {i u k D : ℕ} (hi : i < k) (hu : u < D) : i * D + u < k * D := by
  have : (i + 1) * D ≤ k * D := Nat.mul_le_mul_right D hi
  rw [Nat.succ_mul] at this
  omega

private theorem mul_add_inj {i u i' u' D : ℕ} (hu : u < D) (hu' : u' < D)
    (h : i * D + u = i' * D + u') : i = i' ∧ u = u' := by
  rcases lt_trichotomy i i' with hl | rfl | hl
  · have : (i + 1) * D ≤ i' * D := Nat.mul_le_mul_right D hl
    rw [Nat.succ_mul] at this
    omega
  · exact ⟨rfl, by omega⟩
  · have : (i' + 1) * D ≤ i * D := Nat.mul_le_mul_right D hl
    rw [Nat.succ_mul] at this
    omega

theorem Bit.code_lt {N m k D : ℕ} (b : Bit N m k D) : b.code < bitW N m k D := by
  unfold bitW
  cases b with
  | st q => simp only [Bit.code]; omega
  | ip p => simp only [Bit.code]; omega
  | cell i u b =>
    simp only [Bit.code]
    have := lt_mul_of_lt i.isLt u.isLt
    cases b <;> simp <;> omega
  | ow => simp only [Bit.code]; omega
  | ov => simp only [Bit.code]; omega

theorem Bit.code_injective {N m k D : ℕ} :
    Function.Injective (Bit.code (N := N) (m := m) (k := k) (D := D)) := by
  intro a a' h
  cases a with
  | st q =>
    cases a' with
    | st q' =>
      simp only [Bit.code] at h; exact congrArg _ (Fin.ext (by omega))
    | ip p' =>
      exfalso; simp only [Bit.code] at h; have := q.isLt; have := p'.isLt; omega
    | cell i' u' b' =>
      exfalso; simp only [Bit.code] at h; have := q.isLt; omega
    | ow  =>
      exfalso; simp only [Bit.code] at h; have := q.isLt; omega
    | ov  =>
      exfalso; simp only [Bit.code] at h; have := q.isLt; omega
  | ip p =>
    cases a' with
    | st q' =>
      exfalso; simp only [Bit.code] at h; have := p.isLt; have := q'.isLt; omega
    | ip p' =>
      simp only [Bit.code] at h; exact congrArg _ (Fin.ext (by omega))
    | cell i' u' b' =>
      exfalso; simp only [Bit.code] at h; have := p.isLt; omega
    | ow  =>
      exfalso; simp only [Bit.code] at h; have := p.isLt; omega
    | ov  =>
      exfalso; simp only [Bit.code] at h; have := p.isLt; omega
  | cell i u b =>
    cases a' with
    | st q' =>
      exfalso; simp only [Bit.code] at h; have := q'.isLt; omega
    | ip p' =>
      exfalso; simp only [Bit.code] at h; have := p'.isLt; omega
    | cell i' u' b' =>
      simp only [Bit.code] at h
      have hb : b.toNat = b'.toNat := by cases b <;> cases b' <;> simp at h ⊢ <;> omega
      have ht : i * D + u = i' * D + u' := by omega
      obtain ⟨h1, h2⟩ := mul_add_inj u.isLt u'.isLt ht
      rw [Fin.ext h1, Fin.ext h2, toNat_inj hb]
    | ow  =>
      exfalso; simp only [Bit.code] at h; omega
    | ov  =>
      exfalso; simp only [Bit.code] at h; omega
  | ow  =>
    cases a' with
    | st q' =>
      exfalso; simp only [Bit.code] at h; have := q'.isLt; omega
    | ip p' =>
      exfalso; simp only [Bit.code] at h; have := p'.isLt; omega
    | cell i' u' b' =>
      exfalso; simp only [Bit.code] at h; omega
    | ow  =>
      rfl
    | ov  =>
      exfalso; simp only [Bit.code] at h; omega
  | ov  =>
    cases a' with
    | st q' =>
      exfalso; simp only [Bit.code] at h; have := q'.isLt; omega
    | ip p' =>
      exfalso; simp only [Bit.code] at h; have := p'.isLt; omega
    | cell i' u' b' =>
      exfalso; simp only [Bit.code] at h; omega
    | ow  =>
      exfalso; simp only [Bit.code] at h; omega
    | ov  =>
      rfl

/-- **Position of a bit.** The bit $b$ sits at position $\mathrm{code}(b)$ of a block of
$\mathrm{bitW}$ positions. -/
def Bit.idx {N m k D : ℕ} (b : Bit N m k D) : Fin (bitW N m k D) := ⟨b.code, b.code_lt⟩

theorem Bit.idx_injective {N m k D : ℕ} :
    Function.Injective (Bit.idx (N := N) (m := m) (k := k) (D := D)) :=
  fun _ _ h => Bit.code_injective (congrArg Fin.val h)

/-! ### Internal wires of the step circuit -/

/-- **Action signals.** Signals of a machine action: input head moves left or right, work head $i$
moves left or right, work tape $i$ writes $w$, work tape $i$ writes something, output bit $b$. -/
inductive Sig (k : ℕ) where
  | inL
  | inR
  | tL (i : Fin k)
  | tR (i : Fin k)
  | wr (i : Fin k) (w : Option Bool)
  | wrAny (i : Fin k)
  | out (b : Bool)

/-- **Fields of a signal.** $\mathrm{inL} \mapsto (0, 0, 0)$, $\mathrm{inR} \mapsto (1, 0, 0)$,
$\mathrm{tL}(i) \mapsto (2, i, 0)$, $\mathrm{tR}(i) \mapsto (3, i, 0)$,
$\mathrm{wr}(i, w) \mapsto (4, i, \mathrm{ob}(w))$, $\mathrm{wrAny}(i) \mapsto (5, i, 0)$,
$\mathrm{out}(b) \mapsto (6, b, 0)$. -/
def Sig.fields {k : ℕ} : Sig k → ℕ × ℕ × ℕ
  | inL => (0, 0, 0)
  | inR => (1, 0, 0)
  | tL i => (2, i, 0)
  | tR i => (3, i, 0)
  | wr i w => (4, i, ob w)
  | wrAny i => (5, i, 0)
  | out b => (6, b.toNat, 0)

private theorem Sig.fields_injective {k : ℕ} : Function.Injective (Sig.fields (k := k)) := by
  intro a a' h
  cases a <;> cases a' <;> simp only [Sig.fields, Prod.mk.injEq] at h <;>
    first
    | rfl
    | (exact absurd h.1 (by decide))
    | (obtain ⟨-, h1, h2⟩ := h
       first
       | (rw [Fin.val_inj] at h1; subst h1; rw [ob_inj h2])
       | (rw [Fin.val_inj] at h1; subst h1; rfl)
       | (rw [toNat_inj h1]))

private theorem Sig.fields_lt {k : ℕ} (s : Sig k) :
    s.fields.1 < k + 8 ∧ s.fields.2.1 < k + 8 ∧ s.fields.2.2 < k + 8 := by
  cases s with
  | inL => simp [Sig.fields]
  | inR => simp [Sig.fields]
  | tL i => simp [Sig.fields]; omega
  | tR i => simp [Sig.fields]; omega
  | wr i w => have := ob_lt w; simp [Sig.fields]; omega
  | wrAny i => simp [Sig.fields]; omega
  | out b => cases b <;> simp [Sig.fields]

/-- **Internal wires of the step circuit.** For $E$ table entries, $m$ input positions, $k$ work
tapes and windows of $D$ cells: the input symbol is $a$; table entry $t$ fires; an action signal;
tape $i$ keeps bit $b$ of its head cell; bit $b$ of the head cell of tape $i$ after writing;
the input head moves left/right/stays from position $p$; bit $b$ of window cell $u$ of tape $i$
after a left move/right move/no move; the output was written and starts with true; no output was
written and the action outputs true. -/
inductive Nm (E m k D : ℕ) where
  | inS (a : Option Bool)
  | sit (t : Fin E)
  | sig (s : Sig k)
  | keep (i : Fin k) (b : Bool)
  | hc (i : Fin k) (b : Bool)
  | aL (p : Fin m)
  | aR (p : Fin m)
  | aS (p : Fin m)
  | cL (i : Fin k) (u : Fin D) (b : Bool)
  | cR (i : Fin k) (u : Fin D) (b : Bool)
  | cS (i : Fin k) (u : Fin D) (b : Bool)
  | oK
  | oN

/-- **Codes of internal wires.** Each wire is sent to $\mathrm{code3}(t, f_1, f_2, f_3)$ for a tag
$t < 16$ naming its constructor and its fields: $\mathrm{inS}(a) \mapsto (0, \mathrm{ob}(a))$,
$\mathrm{sit}(t) \mapsto (1, t)$, $\mathrm{sig}(s) \mapsto (2, \text{fields of } s)$,
$\mathrm{keep}(i, b) \mapsto (3, i, b)$, $\mathrm{hc}(i, b) \mapsto (4, i, b)$,
$\mathrm{aL}(p), \mathrm{aR}(p), \mathrm{aS}(p) \mapsto (5, p), (6, p), (7, p)$,
$\mathrm{cL}, \mathrm{cR}, \mathrm{cS}(i, u, b) \mapsto (8 | 9 | 10, i, u, b)$,
$\mathrm{oK} \mapsto (11)$, $\mathrm{oN} \mapsto (12)$, missing fields being $0$. -/
def Nm.code {E m k D : ℕ} : Nm E m k D → ℕ
  | inS a => code3 0 (ob a) 0 0
  | sit t => code3 1 t 0 0
  | sig s => code3 2 s.fields.1 s.fields.2.1 s.fields.2.2
  | keep i b => code3 3 i b.toNat 0
  | hc i b => code3 4 i b.toNat 0
  | aL p => code3 5 p 0 0
  | aR p => code3 6 p 0 0
  | aS p => code3 7 p 0 0
  | cL i u b => code3 8 i u b.toNat
  | cR i u b => code3 9 i u b.toNat
  | cS i u b => code3 10 i u b.toNat
  | oK => code3 11 0 0 0
  | oN => code3 12 0 0 0

/-- **Number of internal wire codes.** $16 (M^2 + 1)^2$ with $M = E + m + k + D + 8$. -/
def nmG (E m k D : ℕ) : ℕ := 16 * ((E + m + k + D + 8) ^ 2 + 1) ^ 2

theorem Nm.code_lt {E m k D : ℕ} (a : Nm E m k D) : a.code < nmG E m k D := by
  unfold nmG
  have hb : ∀ b : Bool, b.toNat < E + m + k + D + 8 := fun b => by cases b <;> simp
  cases a with
  | inS a => have := ob_lt a; exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | sit t => exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | sig s =>
    have := Sig.fields_lt s
    exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | keep i b => have := hb b; exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | hc i b => have := hb b; exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | aL p => exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | aR p => exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | aS p => exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | cL i u b => have := hb b; exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | cR i u b => have := hb b; exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | cS i u b => have := hb b; exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | oK => exact code3_lt (by omega) (by omega) (by omega) (by omega)
  | oN => exact code3_lt (by omega) (by omega) (by omega) (by omega)

theorem Nm.code_injective {E m k D : ℕ} :
    Function.Injective (Nm.code (E := E) (m := m) (k := k) (D := D)) := by
  intro a a' h
  cases a <;> cases a' <;> simp only [Nm.code] at h <;>
    first
    | rfl
    | (exact absurd (code3_inj (by omega) (by omega) h).1 (by decide))
    | (obtain ⟨-, h1, h2, h3⟩ := code3_inj (by omega) (by omega) h
       first
       | rw [ob_inj h1]
       | (rw [Sig.fields_injective (Prod.ext h1 (Prod.ext h2 h3))])
       | (rw [Fin.val_inj] at h1; subst h1
          first
          | rfl
          | rw [toNat_inj h2]
          | (rw [Fin.val_inj] at h2; subst h2; rw [toNat_inj h3])))

end Cslib.Complexity.TQBF.Machine
