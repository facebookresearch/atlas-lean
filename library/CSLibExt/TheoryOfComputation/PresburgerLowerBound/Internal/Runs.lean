/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerLowerBound.Internal.Multiplication
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Runs of a register device in short Presburger formulas

A configuration consists of a state, a head position on a tape of numbers, and a number
register; finitely many linear rules change it. The formula `runF k R F` says that some run from
the blank tape reaches a pair (state, scanned symbol) of the list `F`. The `i`-th configuration
of a run is recorded at the `i`-th prime `p` of an interval by the residues modulo `p` of five
numbers: the states, the symbols read, the symbols written, the head positions and the register.
The tape is not recorded: the symbol read at a time is the last symbol written before at the same
position, or `0`.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerLowerBound.Internal

open Tm

/- A rule of a register device: in state `q`, reading `r`, write `z`, move the head from `h` to
the position `h'` with `h + u = h' + v`, replace the register `a * t + b` by `c * t + d + s * D`,
where `D` is the initial value of the register, and enter the state `q'`. -/
structure Rule where
  (q r q' z u v a b c d s : ℕ)

/- A configuration: state, head position, register and tape. -/
structure Cfg where
  (q h y : ℕ)
  f : ℕ → ℕ

/- The rule `ρ` leads from state `q`, scanned symbol `r`, head position `h` and register `y` to
state `q'`, head position `h'` and register `y'`, writing `z`. -/
def Rule.Applies (D : ℕ) (ρ : Rule) (q r z h y q' h' y' : ℕ) : Prop :=
  q = ρ.q ∧ r = ρ.r ∧ z = ρ.z ∧ q' = ρ.q' ∧ h + ρ.u = h' + ρ.v ∧
    ∃ t, y = ρ.a * t + ρ.b ∧ y' = ρ.c * t + ρ.d + ρ.s * D

/- One step of the device with rules `R`. -/
def Step (D : ℕ) (R : List Rule) (e e' : Cfg) : Prop :=
  ∃ ρ ∈ R, ∃ z, ρ.Applies D e.q (e.f e.h) z e.h e.y e'.q e'.h e'.y ∧
    e'.f = Function.update e.f e.h z

/- All entries of the configuration are at most `B`. -/
def Cfg.Bounded (B : ℕ) (e : Cfg) : Prop := e.q ≤ B ∧ e.h ≤ B ∧ e.y ≤ B ∧ ∀ x, e.f x ≤ B

namespace Fm

/- The rule `ρ` applies, in the variables `y'`, `h'`, `q'`, `y`, `h`, `z`, `r`, `q` and, as
variable 17, `D`. -/
def ruleF (ρ : Rule) : Fm :=
  conj [eq (var 7) (num ρ.q), eq (var 6) (num ρ.r), eq (var 5) (num ρ.z), eq (var 2) (num ρ.q'),
    eq (add (var 4) (num ρ.u)) (add (var 1) (num ρ.v)),
    ex (and (eq (var 4) (add (smul ρ.a (var 0)) (num ρ.b)))
      (eq (var 1) (add (add (smul ρ.c (var 0)) (num ρ.d)) (smul ρ.s (var 18)))))]

/- Some rule leads from the values recorded at `p` to those recorded at `p'`, in the variables
`p'`, `p`, `p₁`, `p₀`, `Y`, `H`, `Z`, `S`, `Q`, `D`. -/
def stepF (k : ℕ) (R : List Rule) : Fm :=
  ex (ex (ex (ex (ex (ex (ex (ex (conj [
    mod k (var 16) (var 9) (var 7), mod k (var 15) (var 9) (var 6),
    mod k (var 14) (var 9) (var 5), mod k (var 13) (var 9) (var 4),
    mod k (var 12) (var 9) (var 3), mod k (var 16) (var 8) (var 2),
    mod k (var 13) (var 8) (var 1), mod k (var 12) (var 8) (var 0),
    disj (R.map ruleF)]))))))))

/- The symbol read at `p` is the last one written before at the same position, or `0`, in the
variables `p`, `p₁`, `p₀`, `Y`, `H`, `Z`, `S`, `Q`, `D`. -/
def readF (k : ℕ) : Fm :=
  ex (ex (conj [mod k (var 8) (var 2) (var 1), mod k (var 6) (var 2) (var 0),
    all (imp (prime k (var 0)) (imp (le (var 5) (var 0)) (imp (lt (var 0) (var 3))
      (imp (mod k (var 7) (var 0) (var 1)) (or (mod k (var 8) (var 0) (var 2))
        (ex (conj [prime k (var 0), lt (var 1) (var 0), lt (var 0) (var 4),
          mod k (var 8) (var 0) (var 2)]))))))),
    or (eq (var 1) zero) (ex (conj [prime k (var 0), le (var 5) (var 0), lt (var 0) (var 3),
      mod k (var 7) (var 0) (var 1)]))]))

/- Some run of the device with rules `R`, started in state `0` with a blank tape and the value
of the innermost variable in the register, reaches a pair (state, scanned symbol) of `F` and is
recorded at primes up to `bd k`. The outer quantifiers bind the numbers `Q`, `S`, `Z`, `H`, `Y`,
which record the states, the symbols read, the symbols written, the head positions and the
registers, and the primes `p₀` and `p₁` of the first and the last configuration. -/
def runF (k : ℕ) (R : List Rule) (F : List (ℕ × ℕ)) : Fm :=
  ex (ex (ex (ex (ex (ex (ex (conj [
    prime k (var 1), prime k (var 0), le (var 1) (var 0),
    mod k (var 6) (var 1) zero, mod k (var 2) (var 1) (var 7),
    ex (ex (conj [mod k (var 8) (var 2) (var 1), mod k (var 7) (var 2) (var 0),
      disj (F.map fun s => and (eq (var 1) (num s.1)) (eq (var 0) (num s.2)))])),
    all (all (imp (conj [prime k (var 1), prime k (var 0), le (var 3) (var 1),
        lt (var 1) (var 0), le (var 0) (var 2),
        neg (ex (conj [prime k (var 0), lt (var 2) (var 0), lt (var 0) (var 1)]))])
      (stepF k R))),
    all (imp (conj [prime k (var 0), le (var 2) (var 0), le (var 0) (var 1)]) (readF k))])))))))

private theorem holds_ruleF (ρ : Rule) (y' h' q' y h z r q x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ D : ℕ)
    (e : List ℕ) :
    (ruleF ρ).Holds
        (y' :: h' :: q' :: y :: h :: z :: r :: q :: x₀ :: x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: x₆ ::
          x₇ :: x₈ :: D :: e) ↔ ρ.Applies D q r z h y q' h' y' := by
  simp [ruleF, Rule.Applies]

private theorem holds_stepF {k : ℕ} (R : List Rule) {p p' : ℕ} (hp : 0 < p ∧ p ≤ bd k)
    (hp' : 0 < p' ∧ p' ≤ bd k) (x₂ x₃ Y H Z S Q D : ℕ) (e : List ℕ) :
    (stepF k R).Holds (p' :: p :: x₂ :: x₃ :: Y :: H :: Z :: S :: Q :: D :: e) ↔
      ∃ ρ ∈ R, ρ.Applies D (Q % p) (S % p) (Z % p) (H % p) (Y % p) (Q % p') (H % p')
        (Y % p') := by
  simp only [stepF, holds_ex, holds_conj, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, holds_mod, val, List.getD_cons_zero, List.getD_cons_succ,
    hp, hp', true_and, and_self, holds_disj, List.mem_map, exists_exists_and_eq_and, holds_ruleF]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩

private theorem holds_readF {k p : ℕ} (hp : 0 < p ∧ p ≤ bd k) (x₁ p₀ Y H Z S Q D : ℕ)
    (e : List ℕ) :
    (readF k).Holds (p :: x₁ :: p₀ :: Y :: H :: Z :: S :: Q :: D :: e) ↔
      (∀ u, u.Prime → p₀ ≤ u → u < p → H % u = H % p → Z % u = S % p ∨
        ∃ v, v.Prime ∧ u < v ∧ v < p ∧ H % v = H % p) ∧
      (S % p = 0 ∨ ∃ v, v.Prime ∧ p₀ ≤ v ∧ v < p ∧ H % v = H % p) := by
  simp only [readF, holds_ex, holds_conj, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, holds_mod, val, List.getD_cons_zero, List.getD_cons_succ,
    hp, true_and, and_self, Holds, holds_prime, holds_le, holds_lt, holds_or]
  constructor
  · rintro ⟨_, _, rfl, rfl, h1, h2⟩
    refine ⟨fun u hu h3 h4 h5 => ?_, h2.imp id ?_⟩
    · refine (h1 u ⟨hu, h4.le.trans hp.2⟩ h3 h4 ⟨⟨hu.pos, h4.le.trans hp.2⟩, h5⟩).imp
        And.right ?_
      rintro ⟨v, hv, h6, h7, h8⟩
      exact ⟨v, hv.1, h6, h7, h8.2⟩
    · rintro ⟨v, hv, h6, h7, h8⟩
      exact ⟨v, hv.1, h6, h7, h8.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, _, rfl, rfl, fun u hu h3 h4 h5 => ?_, h2.imp id ?_⟩
    · refine (h1 u hu.1 h3 h4 h5.2).imp (fun h => ⟨h5.1, h⟩) ?_
      rintro ⟨v, hv, h6, h7, h8⟩
      exact ⟨v, ⟨hv, h7.le.trans hp.2⟩, h6, h7, ⟨hv.pos, h7.le.trans hp.2⟩, h8⟩
    · rintro ⟨v, hv, h6, h7, h8⟩
      exact ⟨v, ⟨hv, h7.le.trans hp.2⟩, h6, h7, ⟨hv.pos, h7.le.trans hp.2⟩, h8⟩

/- The sequences of states `q`, symbols read `s`, symbols written `z`, head positions `h` and
registers `y`, for the times from `a` to `b`, record a run that ends in `F`. -/
def Recorded (D : ℕ) (R : List Rule) (F : List (ℕ × ℕ)) (q s z h y : ℕ → ℕ) (a b : ℕ) : Prop :=
  q a = 0 ∧ y a = D ∧ (q b, s b) ∈ F ∧
    (∀ i, a ≤ i → i < b → ∃ ρ ∈ R,
      ρ.Applies D (q i) (s i) (z i) (h i) (y i) (q (i + 1)) (h (i + 1)) (y (i + 1))) ∧
    ∀ i, a ≤ i → i ≤ b →
      (∀ j, a ≤ j → j < i → h j = h i → z j = s i ∨ ∃ l, j < l ∧ l < i ∧ h l = h i) ∧
        (s i = 0 ∨ ∃ l, a ≤ l ∧ l < i ∧ h l = h i)

private theorem nth_lt_nth {i j : ℕ} :
    Nat.nth Nat.Prime i < Nat.nth Nat.Prime j ↔ i < j :=
  Nat.nth_lt_nth Nat.infinite_setOfPred_prime

private theorem nth_le_nth {i j : ℕ} :
    Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime j ↔ i ≤ j :=
  Nat.nth_le_nth Nat.infinite_setOfPred_prime

private theorem exists_nth_eq {p : ℕ} (hp : p.Prime) : ∃ i, Nat.nth Nat.Prime i = p :=
  ⟨_, Nat.nth_count hp⟩

theorem holds_runF (k : ℕ) (R : List Rule) (F : List (ℕ × ℕ)) (D : ℕ) (e : List ℕ) :
    (runF k R F).Holds (D :: e) ↔ ∃ Q S Z H Y a b, a ≤ b ∧ Nat.nth Nat.Prime b ≤ bd k ∧
      Recorded D R F (Q % Nat.nth Nat.Prime ·) (S % Nat.nth Nat.Prime ·)
        (Z % Nat.nth Nat.Prime ·) (H % Nat.nth Nat.Prime ·) (Y % Nat.nth Nat.Prime ·) a b := by
  simp only [runF, holds_ex, holds_conj, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, holds_mod, val, List.getD_cons_zero, List.getD_cons_succ,
    Holds, holds_prime, holds_le, holds_lt, holds_disj, List.mem_map, exists_exists_and_eq_and,
    holds_and, val_num, holds_neg]
  constructor
  · rintro ⟨Q, S, Z, H, Y, p₀, p₁, ⟨hp₀, hk₀⟩, ⟨hp₁, hk₁⟩, h01, ⟨-, hQ⟩, ⟨-, hY⟩,
      ⟨q, r, ⟨-, hq⟩, ⟨-, hr⟩, s, hs, rfl, rfl⟩, hstep, hread⟩
    obtain ⟨a, rfl⟩ := exists_nth_eq hp₀
    obtain ⟨b, rfl⟩ := exists_nth_eq hp₁
    refine ⟨Q, S, Z, H, Y, a, b, nth_le_nth.1 h01, hk₁, hQ, hY, ?_, fun i hi hib => ?_,
      fun i hi hib => ?_⟩
    · simpa only [hq, hr] using hs
    · have h1 : Nat.nth Nat.Prime (i + 1) ≤ bd k := (nth_le_nth.2 hib).trans hk₁
      have h2 : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) := nth_lt_nth.2 (Nat.lt_succ_self i)
      refine (holds_stepF R ⟨(Nat.prime_nth_prime i).pos, h2.le.trans h1⟩
        ⟨(Nat.prime_nth_prime (i + 1)).pos, h1⟩ _ _ _ _ _ _ _ _ _).1 (hstep _ _
        ⟨⟨Nat.prime_nth_prime i, h2.le.trans h1⟩, ⟨Nat.prime_nth_prime (i + 1), h1⟩,
          nth_le_nth.2 hi, h2, nth_le_nth.2 hib, ?_⟩)
      rintro ⟨u, ⟨hu, -⟩, h3, h4⟩
      obtain ⟨l, rfl⟩ := exists_nth_eq hu
      rw [nth_lt_nth] at h3 h4
      omega
    · have h1 : Nat.nth Nat.Prime i ≤ bd k := (nth_le_nth.2 hib).trans hk₁
      obtain ⟨h2, h3⟩ := (holds_readF ⟨(Nat.prime_nth_prime i).pos, h1⟩ _ _ _ _ _ _ _ _ _).1
        (hread _ ⟨⟨Nat.prime_nth_prime i, h1⟩, nth_le_nth.2 hi, nth_le_nth.2 hib⟩)
      refine ⟨fun j hj hji hh => ?_, h3.imp id ?_⟩
      · refine (h2 _ (Nat.prime_nth_prime j) (nth_le_nth.2 hj) (nth_lt_nth.2 hji) hh).imp id ?_
        rintro ⟨v, hv, h4, h5, h6⟩
        obtain ⟨l, rfl⟩ := exists_nth_eq hv
        exact ⟨l, nth_lt_nth.1 h4, nth_lt_nth.1 h5, h6⟩
      · rintro ⟨v, hv, h4, h5, h6⟩
        obtain ⟨l, rfl⟩ := exists_nth_eq hv
        exact ⟨l, nth_le_nth.1 h4, nth_lt_nth.1 h5, h6⟩
  · rintro ⟨Q, S, Z, H, Y, a, b, hab, hk, hQ, hY, hF, hstep, hread⟩
    have hk' : ∀ {i}, i ≤ b → 0 < Nat.nth Nat.Prime i ∧ Nat.nth Nat.Prime i ≤ bd k := fun {i} hi =>
      ⟨(Nat.prime_nth_prime i).pos, (nth_le_nth.2 hi).trans hk⟩
    refine ⟨Q, S, Z, H, Y, _, _, ⟨Nat.prime_nth_prime a, (hk' hab).2⟩,
      ⟨Nat.prime_nth_prime b, hk⟩, nth_le_nth.2 hab, ⟨hk' hab, hQ⟩, ⟨hk' hab, hY⟩,
      ⟨_, _, ⟨hk' le_rfl, rfl⟩, ⟨hk' le_rfl, rfl⟩, _, hF, rfl, rfl⟩, ?_, ?_⟩
    · rintro p p' ⟨⟨hp, -⟩, ⟨hp', -⟩, h1, h2, h3, h4⟩
      obtain ⟨i, rfl⟩ := exists_nth_eq hp
      obtain ⟨j, rfl⟩ := exists_nth_eq hp'
      rw [nth_le_nth] at h1 h3
      rw [nth_lt_nth] at h2
      obtain rfl : j = i + 1 := by
        by_contra h5
        exact h4 ⟨_, ⟨Nat.prime_nth_prime (i + 1), (hk' (by omega)).2⟩, nth_lt_nth.2 (by omega),
          nth_lt_nth.2 (by omega)⟩
      exact (holds_stepF R (hk' (by omega)) (hk' h3) _ _ _ _ _ _ _ _ _).2 (hstep i h1 (by omega))
    · rintro p ⟨⟨hp, -⟩, h1, h2⟩
      obtain ⟨i, rfl⟩ := exists_nth_eq hp
      rw [nth_le_nth] at h1 h2
      obtain ⟨h3, h4⟩ := hread i h1 h2
      refine (holds_readF (hk' h2) _ _ _ _ _ _ _ _ _).2 ⟨fun u hu h5 h6 h7 => ?_, h4.imp id ?_⟩
      · obtain ⟨j, rfl⟩ := exists_nth_eq hu
        refine (h3 j (nth_le_nth.1 h5) (nth_lt_nth.1 h6) h7).imp id ?_
        rintro ⟨l, h8, h9, h10⟩
        exact ⟨_, Nat.prime_nth_prime l, nth_lt_nth.2 h8, nth_lt_nth.2 h9, h10⟩
      · rintro ⟨l, h8, h9, h10⟩
        exact ⟨_, Nat.prime_nth_prime l, nth_le_nth.2 h8, nth_lt_nth.2 h9, h10⟩

end Fm

/- The tape after the first `n` of the writes `z i` at the positions `h i`, `i ≥ a`. -/
private def tape (h z : ℕ → ℕ) (a : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n + 1 => Function.update (tape h z a n) (h (a + n)) (z (a + n))

private theorem tape_eq_iff (h z : ℕ → ℕ) (a n x s : ℕ) :
    ((∀ j, a ≤ j → j < a + n → h j = x → z j = s ∨ ∃ l, j < l ∧ l < a + n ∧ h l = x) ∧
      (s = 0 ∨ ∃ l, a ≤ l ∧ l < a + n ∧ h l = x)) ↔ s = tape h z a n x := by
  induction n with
  | zero =>
    constructor
    · rintro ⟨-, h | ⟨l, h1, h2, -⟩⟩
      · exact h
      · omega
    · rintro rfl
      exact ⟨fun j h1 h2 => by omega, .inl rfl⟩
  | succ n ih =>
    by_cases hx : h (a + n) = x
    · subst hx
      simp only [tape, Function.update_self]
      constructor
      · rintro ⟨h1, -⟩
        rcases h1 (a + n) (by omega) (by omega) rfl with h2 | ⟨l, h2, h3, -⟩
        · exact h2.symm
        · omega
      · rintro rfl
        refine ⟨fun j h1 h2 h3 => ?_, .inr ⟨a + n, by omega, by omega, rfl⟩⟩
        by_cases h4 : j = a + n
        · exact .inl (by rw [h4])
        · exact .inr ⟨a + n, by omega, by omega, rfl⟩
    · have hl : ∀ {l}, l < a + (n + 1) → h l = x → l < a + n := fun {l} h1 h2 => by
        by_contra h3
        exact hx (by rw [← h2]; congr 1; omega)
      rw [tape, Function.update_of_ne (Ne.symm hx), ← ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j h3 h4 h5 => (h1 j h3 (by omega) h5).imp id ?_, h2.imp id ?_⟩
        · rintro ⟨l, h6, h7, h8⟩
          exact ⟨l, h6, hl h7 h8, h8⟩
        · rintro ⟨l, h6, h7, h8⟩
          exact ⟨l, h6, hl h7 h8, h8⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun j h3 h4 h5 => (h1 j h3 (hl h4 h5) h5).imp id ?_, h2.imp id ?_⟩
        · rintro ⟨l, h6, h7, h8⟩
          exact ⟨l, h6, by omega, h8⟩
        · rintro ⟨l, h6, h7, h8⟩
          exact ⟨l, h6, by omega, h8⟩

/- The configuration `c` moved to the right by `m` cells. -/
private def Cfg.shift (m : ℕ) (c : Cfg) : Cfg :=
  ⟨c.q, c.h + m, c.y, fun x => if x < m then 0 else c.f (x - m)⟩

private theorem Step.shift {D : ℕ} {R : List Rule} {c c' : Cfg} (m : ℕ) (h : Step D R c c') :
    Step D R (c.shift m) (c'.shift m) := by
  obtain ⟨ρ, hρ, z, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
  refine ⟨ρ, hρ, z, ⟨h1, by simpa [Cfg.shift] using h2, h3, h4, ?_, h6⟩, ?_⟩
  · simp only [Cfg.shift]
    omega
  · funext x
    simp only [Cfg.shift, h7, Function.update_apply]
    split_ifs <;> first | rfl | omega

/- If `runF k R F` holds, then some run from the blank tape ends in `F`, and its first head
position can be taken arbitrarily large. -/
theorem exists_run_of_holds_runF {k D : ℕ} {R : List Rule} {F : List (ℕ × ℕ)} {e : List ℕ}
    (hr : (Fm.runF k R F).Holds (D :: e)) (N : ℕ) :
    ∃ H c, Relation.ReflTransGen (Step D R) ⟨0, H + N, D, fun _ => 0⟩ c ∧ (c.q, c.f c.h) ∈ F := by
  obtain ⟨Q, S, Z, H, Y, a, b, hab, -, hq, hy, hF, hstep, hread⟩ := (Fm.holds_runF ..).1 hr
  generalize (Q % Nat.nth Nat.Prime ·) = q at *
  generalize (S % Nat.nth Nat.Prime ·) = s at *
  generalize (Z % Nat.nth Nat.Prime ·) = z at *
  generalize (H % Nat.nth Nat.Prime ·) = h at *
  generalize (Y % Nat.nth Nat.Prime ·) = y at *
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hs : ∀ n ≤ m, s (a + n) = tape h z a n (h (a + n)) := fun n hn =>
    (tape_eq_iff h z a n _ _).1 (hread (a + n) (by omega) (by omega))
  have key : ∀ n ≤ m, Relation.ReflTransGen (Step D R) ⟨0, h a, D, fun _ => 0⟩
      ⟨q (a + n), h (a + n), y (a + n), tape h z a n⟩ := by
    intro n
    induction n with
    | zero => intro _; simp only [Nat.add_zero, hq, hy]; exact .refl
    | succ n ih =>
      intro hn
      obtain ⟨ρ, hρ, h1⟩ := hstep (a + n) (by omega) (by omega)
      refine (ih (by omega)).tail ⟨ρ, hρ, z (a + n), ?_, rfl⟩
      simpa only [← hs n (by omega), Nat.add_assoc] using h1
  refine ⟨h a, Cfg.shift N ⟨q (a + m), h (a + m), y (a + m), tape h z a m⟩, ?_, ?_⟩
  · have := (key m le_rfl).lift (Cfg.shift N) fun _ _ => Step.shift N
    simpa [Function.onFun, Cfg.shift] using this
  · simpa [Cfg.shift, ← hs m le_rfl] using hF

/- `Run D R B n c c'`: a run of length `n` from `c` to `c'` through configurations bounded by
`B`. -/
inductive Run (D : ℕ) (R : List Rule) (B : ℕ) : ℕ → Cfg → Cfg → Prop
  | refl {c : Cfg} (h : c.Bounded B) : Run D R B 0 c c
  | head {n : ℕ} {c c' c'' : Cfg} (h : c.Bounded B) (hs : Step D R c c') (ht : Run D R B n c' c'') :
      Run D R B (n + 1) c c''

theorem Run.trans {D B m n : ℕ} {R : List Rule} {c c' c'' : Cfg} (h : Run D R B m c c')
    (h' : Run D R B n c' c'') : Run D R B (m + n) c c'' := by
  induction h with
  | refl _ => simpa using h'
  | head hb hs _ ih =>
    rw [Nat.add_right_comm]
    exact .head hb hs (ih h')

private theorem Run.exists_seq {D B n : ℕ} {R : List Rule} {c c' : Cfg} (h : Run D R B n c c') :
    ∃ e : ℕ → Cfg, e 0 = c ∧ e n = c' ∧ (∀ i < n, Step D R (e i) (e (i + 1))) ∧
      ∀ i ≤ n, (e i).Bounded B := by
  induction h with
  | @refl c hb => exact ⟨fun _ => c, rfl, rfl, fun i hi => by omega, fun _ _ => hb⟩
  | @head n c c' c'' hb hs _ ih =>
    obtain ⟨e, h0, h1, h2, h3⟩ := ih
    refine ⟨fun i => Nat.casesOn i c e, rfl, h1, fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => exact show Step D R c (e 0) by rwa [h0]
      | succ i => exact h2 i (by omega)
    · cases i with
      | zero => exact hb
      | succ i => exact h3 i (by omega)

private theorem exists_residues (g : ℕ → ℕ) (a b : ℕ)
    (hg : ∀ i, a ≤ i → i ≤ b → g i ≤ i) :
    ∃ X, ∀ i, a ≤ i → i ≤ b → X % Nat.nth Nat.Prime i = g i := by
  obtain ⟨X, hX⟩ := Nat.chineseRemainderOfFinset g (Nat.nth Nat.Prime) (Finset.Icc a b)
    (fun i _ => (Nat.prime_nth_prime i).ne_zero) (fun i _ j _ hij =>
      (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).2
        fun h => hij (Nat.nth_injective Nat.infinite_setOfPred_prime h))
  refine ⟨X, fun i h1 h2 => ?_⟩
  have h3 := Nat.add_two_le_nth_prime i
  have h4 := hg i h1 h2
  exact Nat.mod_eq_of_modEq (hX i (Finset.mem_Icc.2 ⟨h1, h2⟩)) (by omega)

/- A bounded run from the blank tape that ends in `F` makes `runF k R F` true, provided that
there are enough primes up to `bd k`. -/
theorem holds_runF_of_run {k D B H n : ℕ} {R : List Rule} {F : List (ℕ × ℕ)} {e : List ℕ}
    {c : Cfg} (hr : Run D R B n ⟨0, H, D, fun _ => 0⟩ c) (hF : (c.q, c.f c.h) ∈ F)
    (hk : Nat.nth Nat.Prime (B + n) ≤ bd k) : (Fm.runF k R F).Holds (D :: e) := by
  obtain ⟨g, h0, rfl, hstep, hB⟩ := hr.exists_seq
  have hB' : ∀ i, B ≤ i → i ≤ B + n → (g (i - B)).Bounded i := fun i h1 h2 =>
    let ⟨h3, h4, h5, h6⟩ := hB (i - B) (by omega)
    ⟨h3.trans h1, h4.trans h1, h5.trans h1, fun x => (h6 x).trans h1⟩
  let z : ℕ → ℕ := fun i => if i < B + n then (g (i + 1 - B)).f (g (i - B)).h else 0
  obtain ⟨Q, hQ⟩ := exists_residues (fun i => (g (i - B)).q) B (B + n) fun i h1 h2 =>
    (hB' i h1 h2).1
  obtain ⟨S, hS⟩ := exists_residues (fun i => (g (i - B)).f (g (i - B)).h) B (B + n)
    fun i h1 h2 => (hB' i h1 h2).2.2.2 _
  obtain ⟨Z, hZ⟩ := exists_residues z B (B + n) fun i h1 h2 => by
    simp only [z]
    split_ifs with h3
    · exact ((hB (i + 1 - B) (by omega)).2.2.2 _).trans h1
    · exact Nat.zero_le _
  obtain ⟨P, hP⟩ := exists_residues (fun i => (g (i - B)).h) B (B + n) fun i h1 h2 =>
    (hB' i h1 h2).2.1
  obtain ⟨Y, hY⟩ := exists_residues (fun i => (g (i - B)).y) B (B + n) fun i h1 h2 =>
    (hB' i h1 h2).2.2.1
  have hg : ∀ i ≤ n, Q % Nat.nth Nat.Prime (B + i) = (g i).q ∧
      S % Nat.nth Nat.Prime (B + i) = (g i).f (g i).h ∧
      P % Nat.nth Nat.Prime (B + i) = (g i).h ∧ Y % Nat.nth Nat.Prime (B + i) = (g i).y :=
    fun i hi => by
      rw [hQ, hS, hP, hY] <;> simp <;> omega
  have hz : ∀ i < n, Z % Nat.nth Nat.Prime (B + i) = (g (i + 1)).f (g i).h := fun i hi => by
    rw [hZ _ (by omega) (by omega)]
    simp only [z, ite_eq_left (Nat.add_lt_add_left hi B)]
    rw [show B + i + 1 - B = i + 1 by omega, show B + i - B = i by omega]
  have htape : ∀ i ≤ n, tape (P % Nat.nth Nat.Prime ·) (Z % Nat.nth Nat.Prime ·) B i =
      (g i).f := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; rfl
    | succ i ih =>
      intro hi
      obtain ⟨ρ, -, w, -, h1⟩ := hstep i (by omega)
      rw [tape, ih (by omega), (hg i (by omega)).2.2.1, hz i (by omega), h1,
        Function.update_self]
  refine (Fm.holds_runF ..).2 ⟨Q, S, Z, P, Y, B, B + n, by omega, hk, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hg 0 (by omega)).1.trans (by rw [h0])
  · exact (hg 0 (by omega)).2.2.2.trans (by rw [h0])
  · simpa only [hg n le_rfl] using hF
  · intro i h1 h2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨ρ, hρ, w, h3, h4⟩ := hstep j (by omega)
    refine ⟨ρ, hρ, ?_⟩
    simp only [Nat.add_assoc, hg j (by omega), hg (j + 1) (by omega), hz j (by omega)]
    rwa [h4, Function.update_self]
  · intro i h1 h2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    refine (tape_eq_iff _ _ B j _ _).2 ?_
    rw [htape j (by omega)]
    simp only [hg j (by omega)]

end Cslib.Logic.PresburgerLowerBound.Internal
