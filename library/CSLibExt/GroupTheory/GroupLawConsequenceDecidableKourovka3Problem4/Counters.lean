/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.TheoryOfComputation.CounterMachineHalting
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Positive integer codes for counter machines

Each register is the exponent of its prime. In particular the initial code on input
`n` is the `n`th power of the first prime.
-/

noncomputable section

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.Machine

/-- The prime of index `i`, starting with 2. -/
@[expose] public def p (i : ℕ) := Nat.nth Nat.Prime i

private theorem pinj : Function.Injective p :=
  (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).injective

/-- Exponents of the successive primes in `x`. -/
@[expose] public def regs (x i : ℕ) := x.factorization (p i)

/-- Multiplying a nonzero code by the prime of index `i` increments register `i`. -/
public theorem inc (i : ℕ) {x : ℕ} (hx : x ≠ 0) :
    regs (p i * x) = Function.update (regs x) i (regs x i + 1) := by
  have hp : (p i).Prime := Nat.prime_nth_prime i
  funext j
  unfold regs
  rw [Nat.factorization_mul hp.ne_zero hx, hp.factorization]
  by_cases hj : j = i
  · subst j; simp [Nat.add_comm]
  · simp [Function.update_of_ne hj, (pinj.ne hj).symm]

/-- Decrementing register `i` after multiplying a nonzero code by `p i` restores its registers. -/
public theorem dec (i : ℕ) {x : ℕ} (hx : x ≠ 0) :
    regs x = Function.update (regs (p i * x)) i (regs (p i * x) i - 1) := by
  simp [inc i hx]

/-- On nonzero codes a register vanishes exactly when its prime does not divide the code. -/
public theorem zero_test (i : ℕ) {x : ℕ} (hx : x ≠ 0) : regs x i = 0 ↔ ¬p i ∣ x := by
  have hp : (p i).Prime := Nat.prime_nth_prime i
  rw [regs, Nat.factorization_eq_zero_iff]; simp [hp, hx]

private theorem initial (n : ℕ) : regs (p 0 ^ n) = (Cslib.Decidability.counterInit [n]).regs := by
  have hp : (p 0).Prime := Nat.prime_nth_prime 0
  funext j
  unfold regs
  rw [hp.factorization_pow]
  cases j with
  | zero => simp [Cslib.Decidability.counterInit]
  | succ j => simp [(pinj.ne (Nat.succ_ne_zero j)).symm, Cslib.Decidability.counterInit, List.getD]

/-- Starting at `q` with registers encoded by `x`, the program eventually exits. -/
@[expose] public def done (P : List Cslib.Decidability.CounterInstr) (q x : ℕ) : Prop :=
  ∃ t, P.length ≤ (Cslib.Decidability.counterExecN P t ⟨q, regs x⟩).pc

/-- A step between two encoded configurations preserves and reflects eventual exit. -/
public theorem move (P : List Cslib.Decidability.CounterInstr) (q x q' x' : ℕ)
    (h : Cslib.Decidability.counterStep P ⟨q, regs x⟩ = ⟨q', regs x'⟩) :
    done P q x ↔ done P q' x' := by
  constructor
  · rintro ⟨_|t, ht⟩
    · change P.length ≤ q at ht
      have e : (⟨q, regs x⟩ : Cslib.Decidability.CounterState) = ⟨q', regs x'⟩ :=
        (Cslib.Decidability.counterStep_sticky (s := ⟨q, regs x⟩) ht).symm.trans h
      exact ⟨0, by simpa [Cslib.Decidability.counterExecN, ← e] using ht⟩
    · exact ⟨t, by simpa only [Cslib.Decidability.counterExecN, Function.iterate_succ_apply, h]
        using ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t+1, by simpa only [Cslib.Decidability.counterExecN, Function.iterate_succ_apply, h]
        using ht⟩

/-- On initial prime powers, `Cslib.Decidability.exists_not_tm2Decidable_dom_counterEval`
gives a fixed program with noncomputable eventual exit. -/
public theorem undecidable : ∃ P, ¬ComputablePred fun n : ℕ => done P 0 (p 0 ^ n) := by
  obtain ⟨P, hP⟩ := Cslib.Decidability.exists_not_tm2Decidable_dom_counterEval
  refine ⟨P, fun f => hP (Cslib.Decidability.tm2Decidable_iff_computablePred.mpr (f.of_eq ?_))⟩
  intro n
  rw [done, initial, Cslib.Decidability.counterEval_dom_iff]
  rfl

/-! ## A finite list of transitions -/

/-- At parameter `n` this transition takes `(q, a*n+r)` to `(q', a'*n+r)`. -/
public structure Rule where
  q : ℕ
  a : ℕ
  q' : ℕ
  a' : ℕ
  r : ℕ

private def branches (q i d j : ℕ) : List Rule :=
  ⟨q, p i, q+1, d, 0⟩ ::
    ((List.range (p i)).filter (0 < ·)).map fun r => ⟨q, p i, j, p i, r⟩

private def casesAt (q : ℕ) : Cslib.Decidability.CounterInstr → List Rule
  | .inc i => [⟨q, 1, q+1, p i, 0⟩]
  | .dec i => branches q i 1 (q+1)
  | .jz i j => branches q i (p i) j

/-- One transition for each increment and one per residue modulo the register
prime for each decrement or conditional jump. -/
public def rules (P : List Cslib.Decidability.CounterInstr) : List Rule :=
  (List.range P.length).flatMap fun q =>
    match P[q]? with
    | none => []
    | some I => casesAt q I

variable {P : List Cslib.Decidability.CounterInstr} {e : Rule}

private theorem mem_rules :
    e ∈ rules P ↔ ∃ q I, P[q]? = some I ∧ e ∈ casesAt q I := by
  rw [rules, List.mem_flatMap]
  constructor
  · rintro ⟨q, -, hm⟩
    cases h : P[q]? with
    | none => simp [h] at hm
    | some I => exact ⟨q, I, h, by simpa [h] using hm⟩
  · rintro ⟨q, I, h, hm⟩
    exact ⟨q, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).choose, by simpa [h]⟩

private theorem in_branches (q i d j : ℕ) :
    e ∈ branches q i d j ↔ e = ⟨q, p i, q+1, d, 0⟩ ∨
      ∃ r, 0 < r ∧ r < p i ∧ e = ⟨q, p i, j, p i, r⟩ := by
  simp [branches, and_assoc, and_comm, eq_comm]

private theorem quotient (q i d j k : ℕ) :
    ∃ e ∈ branches q i d j, ∃ n, e.q = q ∧ e.a*n+e.r = k := by
  have h : k % p i < p i := Nat.mod_lt _ (Nat.prime_nth_prime i).pos
  have hk := Nat.div_add_mod k (p i)
  by_cases hz : k % p i = 0
  · refine ⟨_, (in_branches q i d j).mpr (.inl rfl), k / p i, rfl, ?_⟩
    rw [hz] at hk
    exact hk
  · exact ⟨_, (in_branches q i d j).mpr (.inr ⟨_, Nat.pos_of_ne_zero hz, h, rfl⟩),
      k / p i, rfl, hk⟩

private theorem cover {q : ℕ} (hq : q < P.length) (k : ℕ) :
    ∃ e ∈ rules P, ∃ n, e.q = q ∧ e.a*n+e.r = k := by
  have h := List.getElem?_eq_getElem hq
  generalize P[q] = I at h
  have aux : ∃ e ∈ casesAt q I, ∃ n, e.q = q ∧ e.a*n+e.r = k := by
    cases I with
    | inc i => exact ⟨_, List.mem_singleton_self _, k, rfl, by simp⟩
    | dec i => exact quotient q i 1 (q+1) k
    | jz i j => exact quotient q i (p i) j k
  obtain ⟨e, he, hn⟩ := aux
  exact ⟨e, mem_rules.mpr ⟨_, _, h, he⟩, hn⟩

private theorem residue (i n r : ℕ) (hr : 0 < r) (hlt : r < p i) :
    regs (p i*n+r) i = 0 := by
  rw [zero_test _ (by omega), Nat.dvd_add_right (dvd_mul_right _ _)]
  exact Nat.not_dvd_of_pos_of_lt hr hlt

private def Valid (P : List Cslib.Decidability.CounterInstr) (e : Rule) : Prop :=
  e.r < e.a ∧ e.r < e.a' ∧ ∀ n, e.a*n+e.r ≠ 0 →
    Cslib.Decidability.counterStep P ⟨e.q, regs (e.a*n+e.r)⟩ =
      ⟨e.q', regs (e.a'*n+e.r)⟩

private theorem valid (he : e ∈ rules P) : Valid P e := by
  obtain ⟨q, I, h, hmem⟩ := mem_rules.mp he
  cases I with
  | inc i =>
    obtain rfl := List.mem_singleton.mp hmem
    refine ⟨Nat.one_pos, (Nat.prime_nth_prime i).pos, fun n hn => ?_⟩
    simp only [one_mul, add_zero] at hn
    simp [Cslib.Decidability.counterStep, h, inc i hn]
  | dec i =>
    rcases (in_branches ..).mp hmem with rfl | ⟨r, hr, hlt, rfl⟩
    · refine ⟨(Nat.prime_nth_prime i).pos, Nat.one_pos, fun n hn => ?_⟩
      have hn' : n ≠ 0 := by intro h0; simp [h0] at hn
      simpa [Cslib.Decidability.counterStep, h] using (dec i hn').symm
    · refine ⟨hlt, hlt, fun n _ => ?_⟩
      simp [Cslib.Decidability.counterStep, h, residue i n r hr hlt]
  | jz i j =>
    rcases (in_branches ..).mp hmem with rfl | ⟨r, hr, hlt, rfl⟩
    · refine ⟨(Nat.prime_nth_prime i).pos, (Nat.prime_nth_prime i).pos, fun n hn => ?_⟩
      have hn' : n ≠ 0 := by intro h0; simp [h0] at hn
      simp [Cslib.Decidability.counterStep, h, inc i hn']
    · refine ⟨hlt, hlt, fun n _ => ?_⟩
      simp [Cslib.Decidability.counterStep, h, residue i n r hr hlt]

private theorem code_zero (a n r : ℕ) (h : r < a) :
    a*n+r = 0 ↔ n = 0 ∧ r = 0 := by
  simp [Nat.add_eq_zero_iff, Nat.ne_of_gt (Nat.zero_le r |>.trans_lt h)]

/-- A predicate holding at every exit and preserved backwards along every rule
holds on all halting configurations with nonzero code. -/
public theorem of_done (goal : ℕ → ℕ → Prop)
    (exit : ∀ q k, P.length ≤ q → goal q k)
    (step : ∀ e ∈ rules P, ∀ n,
      goal e.q' (e.a' * n + e.r) → goal e.q (e.a * n + e.r))
    {q k : ℕ} (hk : k ≠ 0) (h : done P q k) : goal q k := by
  obtain ⟨t, ht⟩ := h
  induction t generalizing q k with
  | zero => exact exit q k ht
  | succ t ih =>
    by_cases hq : P.length ≤ q
    · exact exit q k hq
    obtain ⟨e, he, n, rfl, rfl⟩ := cover (lt_of_not_ge hq) k
    obtain ⟨ha, ha', hs⟩ := valid he
    apply step e he n
    apply ih
    · exact (code_zero _ _ _ ha').not.mpr ((code_zero _ _ _ ha).not.mp hk)
    · simpa only [Cslib.Decidability.counterExecN, Function.iterate_succ_apply,
        hs n hk] using ht

/-- The bit is one exactly for a positive code whose run never exits. -/
@[expose] public def nonhalting (P : List Cslib.Decidability.CounterInstr) (q : ℕ) (z : ℤ) :
    ZMod 2 := by
  classical
  exact if 0 < z ∧ ¬done P q z.toNat then 1 else 0

/-- A nonzero table entry has positive argument. -/
public theorem supported (P : List Cslib.Decidability.CounterInstr) (q : ℕ) (z : ℤ) :
    nonhalting P q z ≠ 0 → 0 < z := by
  intro h
  by_contra hn
  exact h (by simp [nonhalting, hn])

/-- At any program counter past the last instruction the table vanishes. -/
public theorem terminal {q : ℕ} (h : P.length ≤ q) (z : ℤ) : nonhalting P q z = 0 := by
  have hd : done P q z.toNat := ⟨0, h⟩
  simp [nonhalting, hd]

/-- Clipping jump targets to the program length preserves the table. -/
public theorem clip (P : List Cslib.Decidability.CounterInstr) (q : ℕ) (z : ℤ) :
    nonhalting P (min q P.length) z = nonhalting P q z := by
  rcases le_total q P.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, terminal h, terminal le_rfl]

private theorem negative_code (a r : ℕ) (h : r < a) {z : ℤ} (hz : z < 0) :
    (a : ℤ)*z+r ≤ 0 := by
  have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (Int.natCast_nonneg a)
  omega

/-- Each rule preserves the nonhalting bit for every integer parameter, including
zero and negative values. -/
public theorem transition (he : e ∈ rules P) (z : ℤ) :
    nonhalting P e.q (e.a*z+e.r) = nonhalting P e.q' (e.a'*z+e.r) := by
  obtain ⟨ha, ha', hs⟩ := valid he
  rcases lt_or_ge z 0 with hz | hz
  · simp [nonhalting, not_lt.mpr (negative_code _ _ ha hz),
      not_lt.mpr (negative_code _ _ ha' hz)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_add]
  have hp : e.a*n+e.r = 0 ↔ e.a'*n+e.r = 0 := by
    rw [code_zero _ _ _ ha, code_zero _ _ _ ha']
  by_cases hn : e.a*n+e.r = 0
  · simp [hn, hp.mp hn, nonhalting]
  have hn' := hp.not.mp hn
  have hs₁ : (0 : ℤ) < ↑(e.a*n+e.r) := by omega
  have hs₂ : (0 : ℤ) < ↑(e.a'*n+e.r) := by omega
  have hm := move _ _ _ _ _ (hs n hn)
  by_cases hd : done P e.q (e.a*n+e.r)
  · rw [nonhalting, nonhalting, ite_eq_right, ite_eq_right]
    · intro h; exact h.2 (by rw [Int.toNat_natCast]; exact hm.mp hd)
    · intro h; exact h.2 (by rw [Int.toNat_natCast]; exact hd)
  · rw [nonhalting, nonhalting, ite_eq_left, ite_eq_left]
    · exact ⟨hs₂, by rw [Int.toNat_natCast]; exact hm.not.mp hd⟩
    · exact ⟨hs₁, by rw [Int.toNat_natCast]; exact hd⟩

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.Machine
