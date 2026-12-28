/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Logic.Encodable.Basic

import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Finding a point on a short Weierstrass curve

`MathlibExt.Computation.EllipticCurvePointWanted.conjecture_holds` proves that one
deterministic polynomial-time algorithm finds an affine point on every nonsingular
short Weierstrass curve modulo a prime whenever such a point exists.

For primes greater than three, a conic identity reduces the construction to extracting
a square root of one of two field elements or their product. Direct formulas handle
characteristics two and three. The proof implements the arithmetic on parallel tracks
of a Turing machine and converts between those tracks and the binary codes of pairs.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-083-0028`), CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Computation.EllipticCurvePointWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-083-0028`), CC BY 4.0. -/

set_option linter.style.longLine false in
/-- `(x, y)` lies on `y^2 = x^3 + a*x + b` modulo `p`. Curve equation for [AMR-083-0028] O24 (Adleman & McCurley 1994, O24 p17/LNCS p307). -/
def O24IsCurvePoint (a b p x y : Nat) : Prop :=
  x < p ∧ y < p ∧ (y ^ 2) % p = (x ^ 3 + a * x + b) % p

set_option linter.style.longLine false in
/-- Jacobian nonsingularity: no mod-`p` curve point is singular. Side condition for [AMR-083-0028] O24 (Adleman & McCurley 1994, O24 p17/LNCS p307). -/
def O24IsNonsingular (a b p : Nat) : Prop :=
  ∀ x y : Nat, x < p → y < p → (y ^ 2) % p = (x ^ 3 + a * x + b) % p →
    ¬ ((2 * y) % p = 0 ∧ (3 * x ^ 2 + a) % p = 0)

/-- O24 (resolved, see `conjecture_holds`): one deterministic polynomial-time function, computed in
polynomial time by a bundled Mathlib Turing machine over standard bit encodings,
outputs a mod-`p` point on prime nonsingular `y^2 = x^3 + a*x + b` inputs
whenever one exists. Source [AMR-083-0028] O24 (Adleman & McCurley 1994, O24 p17/LNCS p307). -/
def conjecture : Prop :=
  ∃ alg : (ℕ × ℕ × ℕ) → (ℕ × ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ => Computability.encodeNat (Encodable.encode x))
      (fun o : ℕ × ℕ => Computability.encodeNat (Encodable.encode o)) alg) ∧
    ∀ a b p : ℕ, p.Prime → O24IsNonsingular a b p →
      ((∃ x y : ℕ, O24IsCurvePoint a b p x y) →
        O24IsCurvePoint a b p (alg (a, b, p)).1 (alg (a, b, p)).2)

end MathlibExt.Computation.EllipticCurvePointWanted

end

namespace MathlibExt.Computation.EllipticCurvePointWanted

section
variable {K : Type} [Field K] [DecidableEq K]

-- The components are the current exponent, radicand, auxiliary element and scale.
private def halve (v : ℕ × K × K × K) : ℕ × K × K × K :=
  let (e, x, y, s) := v
  if e % 2 = 1 then v else
    let z := if y ^ e = 1 then y else y ^ 2
    if x ^ (e / 2) = 1 then (e / 2, x, z, s)
    else (e / 2, x * y ^ 2, z, s * y)

private def finish (v : ℕ × K × K × K) : K :=
  let (e, x, _, s) := v
  x ^ (e / 2 + 1) / s

private def root (n e : ℕ) (x y : K) := finish (halve^[n] (e, x, y, 1))

private lemma finish_odd (n e : ℕ) (x y : K) (ho : e % 2 = 1) (hx : x ^ e = 1) :
    root n e x y ^ 2 = x := by
  have h : halve (e, x, y, (1 : K)) = (e, x, y, 1) := by simp [halve, ho]
  rw [root, Function.iterate_fixed h, finish, div_one, ← pow_mul,
    show (e / 2 + 1) * 2 = e + 1 by omega, pow_succ, hx, one_mul]

private lemma correct (n e : ℕ) (x y s : K) (he : 0 < e) (hn : e < 2 ^ n)
    (hx : x ^ e = 1) (hy : y ^ e = -1) (hs : s ≠ 0) :
    finish (halve^[n] (e, x, y, s)) ^ 2 = x / s ^ 2 := by
  induction n generalizing e x y s with
  | zero => simp at hn; omega
  | succ n ih =>
    by_cases ho : e % 2 = 1
    · have h : halve (e, x, y, s) = (e, x, y, s) := by simp [halve, ho]
      rw [Function.iterate_fixed h, finish, div_pow, ← pow_mul,
        show (e / 2 + 1) * 2 = e + 1 by omega, pow_succ, hx, one_mul]
    have h2 : e / 2 * 2 = e := by omega
    have hp : 0 < e / 2 := by omega
    rw [pow_succ] at hn
    have hl : e / 2 < 2 ^ n := by omega
    have hy' : (y ^ 2) ^ (e / 2) = -1 := by rw [← pow_mul, mul_comm, h2, hy]
    have hz : y ≠ 0 := by
      rintro rfl
      simp [zero_pow he.ne'] at hy
    rw [Function.iterate_succ_apply, halve]
    dsimp only
    by_cases h : x ^ (e / 2) = 1
    · simp only [ho, ↓reduceIte, h]
      split
      · rename_i hye
        have heq : (-1 : K) = 1 := hy.symm.trans hye
        have px : x ^ (e / 2) = 1 := h
        have py : y ^ (e / 2) = -1 := by
          have hh : (y ^ (e / 2)) ^ 2 = 1 := by rw [← pow_mul, h2, hye]
          rcases sq_eq_one_iff.mp hh with hh | hh
          · exact hh.trans heq.symm
          · exact hh
        exact ih _ _ _ _ hp hl px py hs
      · exact ih _ _ _ _ hp hl h hy' hs
    · have neg : x ^ (e / 2) = -1 :=
        (sq_eq_one_iff.mp (by rw [← pow_mul, h2, hx])).resolve_left h
      have ne : y ^ e ≠ 1 := by
        intro eq
        exact h (neg.trans (hy.symm.trans eq))
      simp only [ho, ↓reduceIte, h, ne]
      have hh : (x * y ^ 2) ^ (e / 2) = 1 := by rw [mul_pow, neg, hy', neg_mul_neg, one_mul]
      rw [ih _ _ _ _ hp hl hh hy' (mul_ne_zero hs hz), mul_pow,
        mul_div_mul_right _ _ (pow_ne_zero 2 hz)]

private lemma choose_root (n e : ℕ) (x y : K) (he : 0 < e) (hn : e < 2 ^ n)
    (hx : x ^ e = 1) (hy : y ^ e = 1) :
    root n e x y ^ 2 = x ∨ root n e y x ^ 2 = y ∨ root n e (x * y) x ^ 2 = x * y := by
  induction n generalizing e with
  | zero => simp at hn; omega
  | succ n ih =>
    by_cases ho : e % 2 = 1
    · exact Or.inl (finish_odd _ _ _ _ ho hx)
    have h2 : e / 2 * 2 = e := by omega
    have hp : 0 < e / 2 := by omega
    rw [pow_succ] at hn
    have hl : e / 2 < 2 ^ n := by omega
    have step (a b : K) (ha : a ^ (e / 2) = 1) (hb : b ^ e = 1) :
        root (n + 1) e a b = root n (e / 2) a b := by
      simp [root, Function.iterate_succ_apply, halve, ho, ha, hb]
    have done (a b : K) (ha : a ^ (e / 2) = 1) (hb : b ^ (e / 2) = -1) :
        root n (e / 2) a b ^ 2 = a := by
      simpa [root] using correct n _ a b 1 hp hl ha hb one_ne_zero
    rcases sq_eq_one_iff.mp (show (x ^ (e / 2)) ^ 2 = 1 by rw [← pow_mul, h2, hx]) with u | u <;>
      rcases sq_eq_one_iff.mp (show (y ^ (e / 2)) ^ 2 = 1 by rw [← pow_mul, h2, hy]) with v | v
    · rw [step x y u hy, step y x v hx, step (x * y) x (by rw [mul_pow, u, v, one_mul]) hx]
      exact ih _ hp hl u v
    · exact Or.inl (by rw [step x y u hy]; exact done _ _ u v)
    · exact Or.inr (Or.inl (by rw [step y x v hx]; exact done _ _ v u))
    · have uv : (x * y) ^ (e / 2) = 1 := by rw [mul_pow, u, v, neg_mul_neg, one_mul]
      exact Or.inr (Or.inr (by rw [step _ _ uv hx]; exact done _ _ uv u))
end

section
variable {K : Type} [Field K] [DecidableEq K]

private def cubic (a b x : K) := x ^ 3 + a * x + b

-- A solution of u² + g t² = d with t nonzero.
private def conic (g d r s : K) : K × K :=
  if r ^ 2 = d then
    let k : K := if 1 + g = 0 then 2 else 1
    (r * (1 - g * k ^ 2) / (1 + g * k ^ 2), 2 * r * k / (1 + g * k ^ 2))
  else (0, s / g)

private lemma conic_spec (g d r s : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hg : g ≠ 0) (hd : d ≠ 0) (h : r ^ 2 = d ∨ s ^ 2 = g * d) :
    (conic g d r s).1 ^ 2 + g * (conic g d r s).2 ^ 2 = d ∧
      (conic g d r s).2 ≠ 0 := by
  unfold conic
  split
  · rename_i hr
    let k : K := if 1 + g = 0 then 2 else 1
    have hk : k ≠ 0 := by unfold k; split <;> simp [h2]
    have hn : 1 + g * k ^ 2 ≠ 0 := by
      unfold k
      split
      · rename_i e
        intro he
        apply h3
        linear_combination 4 * e - he
      · simpa
    have hr0 : r ≠ 0 := fun e => hd (by rw [← hr, e]; simp)
    dsimp only
    change (r * (1 - g * k ^ 2) / (1 + g * k ^ 2)) ^ 2 +
      g * (2 * r * k / (1 + g * k ^ 2)) ^ 2 = d ∧
      2 * r * k / (1 + g * k ^ 2) ≠ 0
    refine ⟨?_, div_ne_zero (mul_ne_zero (mul_ne_zero h2 hr0) hk) hn⟩
    rw [← hr]
    field_simp
    ring
  · rename_i hr
    have hs := h.resolve_left hr
    have hs0 : s ≠ 0 := fun e => mul_ne_zero hg hd (by rw [← hs, e]; simp)
    dsimp only
    refine ⟨?_, div_ne_zero hs0 hg⟩
    rw [div_pow, hs]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
    field_simp

omit [DecidableEq K] in
private lemma three_values (a b z x t : K)
    (hl : x ^ 2 + x * z + z ^ 2 + a = -cubic a b z * t ^ 2)
    (ht : t ≠ 0) :
    cubic a b x * cubic a b (-z - x) =
      (cubic a b z * t ^ 3) ^ 2 * cubic a b (z + 1 / t ^ 2) := by
  let g := cubic a b z
  let l := x ^ 2 + x * z + z ^ 2 + a
  have h : cubic a b x * cubic a b (-z - x) =
      g ^ 2 - 3 * z * g * l + (3 * z ^ 2 + a) * l ^ 2 - l ^ 3 := by
    dsimp [g, l, cubic]; ring
  rw [h]
  unfold l
  rw [hl]
  unfold g cubic
  field_simp
  ring

private def selectPoint (a b z x t : K) (n e : ℕ) : K × K :=
  let y := -z - x
  let w := z + 1 / t ^ 2
  let u := cubic a b x
  let v := cubic a b y
  if u = 0 then (x, 0)
  else if v = 0 then (y, 0)
  else if root n e u v ^ 2 = u then (x, root n e u v)
  else if root n e v u ^ 2 = v then (y, root n e v u)
  else (w, root n e (u * v) u / (cubic a b z * t ^ 3))

private def pointAt (a b z : K) (n e : ℕ) : K × K :=
  let g := cubic a b z
  let d := -(3 * z ^ 2 + 4 * a)
  if g = 0 then (z, 0)
  else if root n e g d ^ 2 = g then (z, root n e g d)
  else
    let q := conic g d (root n e d g) (root n e (g * d) g)
    selectPoint a b z ((q.1 - z) / 2) (q.2 / 2) n e

private lemma pointAt_spec (a b z : K) (n e : ℕ) (he : 0 < e) (hn : e < 2 ^ n)
    (pow_one : ∀ x : K, x ≠ 0 → x ^ e = 1)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hd : -(3 * z ^ 2 + 4 * a) ≠ 0) :
    (pointAt a b z n e).2 ^ 2 = cubic a b (pointAt a b z n e).1 := by
  let g := cubic a b z
  let d := -(3 * z ^ 2 + 4 * a)
  by_cases hg : g = 0
  · simp [pointAt, ← show g = cubic a b z from rfl, hg]
  by_cases hr : root n e g d ^ 2 = g
  · simp only [pointAt, show cubic a b z = g from rfl, show -(3 * z ^ 2 + 4 * a) = d from rfl,
      hg, hr, ↓reduceIte]
  let q := conic g d (root n e d g) (root n e (g * d) g)
  obtain ⟨hq, ht⟩ : q.1 ^ 2 + g * q.2 ^ 2 = d ∧ q.2 ≠ 0 :=
    conic_spec _ _ _ _ h2 h3 hg hd
      ((choose_root n e g d he hn (pow_one g hg) (pow_one d hd)).resolve_left hr)
  let x := (q.1 - z) / 2
  let t := q.2 / 2
  have ht0 : t ≠ 0 := div_ne_zero ht h2
  have hl : x ^ 2 + x * z + z ^ 2 + a = -g * t ^ 2 := by
    unfold x t
    unfold d at hq
    field_simp
    linear_combination hq
  have eq : pointAt a b z n e = selectPoint a b z x t n e := by
    simp only [pointAt, show cubic a b z = g from rfl, show -(3 * z ^ 2 + 4 * a) = d from rfl,
      hg, hr, ↓reduceIte]
    rfl
  rw [eq]
  unfold selectPoint
  dsimp only
  split
  · rename_i hu; simp [hu]
  split
  · rename_i hv; simp [hv]
  rename_i hu hv
  split
  · assumption
  split
  · assumption
  rename_i hu' hv'
  have h := ((choose_root n e _ _ he hn (pow_one _ hu) (pow_one _ hv)).resolve_left
    hu').resolve_left hv'
  dsimp only
  rw [div_pow, h, three_values _ _ _ _ _ hl ht0,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (mul_ne_zero hg (pow_ne_zero 3 ht0)))]
end

private def solve (n a b p : ℕ) [Fact p.Prime] : ZMod p × ZMod p :=
  if p ≤ 3 then
    if p = 2 ∨ (a : ZMod p) + 1 = 0 then (0, b)
    else (-(b : ZMod p) / (a + 1), 0)
  else pointAt a b (if (a : ZMod p) = 0 then 1 else 0) n (p - 1)

private lemma solve_spec (n a b p : ℕ) [hp : Fact p.Prime] (hn : p - 1 < 2 ^ n)
    (ex : ∃ x y, O24IsCurvePoint a b p x y) :
    O24IsCurvePoint a b p (solve n a b p).1.val (solve n a b p).2.val := by
  refine ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
  rw [← ZMod.val_natCast p, ← ZMod.val_natCast p]
  apply congrArg ZMod.val
  push_cast
  simp only [ZMod.natCast_zmod_val]
  unfold solve
  split
  · rename_i h
    have hp2 := hp.out.two_le
    interval_cases p
    · simp [ZMod.pow_card]
    · have cube (x : ZMod 3) : x ^ 3 = x := ZMod.pow_card x
      split
      · rename_i ha
        have haa := ha.resolve_left (by decide)
        obtain ⟨x, y, _, _, hxy⟩ := ex
        have hyy : (y : ZMod 3) ^ 2 = b := by
          rw [← ZMod.val_natCast 3, ← ZMod.val_natCast 3,
            (ZMod.val_injective 3).eq_iff] at hxy
          push_cast at hxy
          rw [cube] at hxy
          linear_combination hxy + (x : ZMod 3) * haa
        dsimp only
        rw [← hyy]
        simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add, ← pow_mul]
        rw [show 2 * 2 = 3 + 1 from rfl, pow_succ, cube, sq]
      · rename_i ha
        have haa := not_or.mp ha |>.2
        dsimp only
        rw [cube]
        field_simp
        ring
  · rename_i h
    have nz (k : ℕ) (h1 : 0 < k) (h2 : k ≤ 3) : (k : ZMod p) ≠ 0 := by
      intro hk
      have e := congrArg ZMod.val hk
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at e
      omega
    have h2 : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by decide)
    have h3 : (3 : ZMod p) ≠ 0 := by simpa using nz 3 (by decide) (by decide)
    apply pointAt_spec _ _ _ _ _ (by omega) hn (fun _ h => ZMod.pow_card_sub_one_eq_one h) h2 h3
    split
    · rename_i ha
      simp [ha, h3]
    · rename_i ha
      have h4 : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by ring]
        exact mul_ne_zero h2 h2
      simp [h4, ha]

open Turing MetaMathlibExt

-- Polynomial-time list functions compose and support iteration bounded by the input length.
private def Fast {A B : Type} (f : List A → List B) :=
  Nonempty (TM2ComputableInPolyTime id id f)

private theorem Fast.comp {A B C : Type} {f : List A → List B} {g : List B → List C}
    (hf : Fast f) (hg : Fast g) : Fast (fun l => g (f l)) := by
  obtain ⟨p⟩ := hf
  obtain ⟨q⟩ := hg
  exact tm2ComputableInPolyTime_comp p q

private theorem Fast.loop {A : Type} {f : List A → List A} (hf : Fast f)
    (k : ℕ) (hk : ∀ l, (f l).length ≤ l.length + k) :
    Fast (fun l => f^[l.length + 1] l) := by
  obtain ⟨p⟩ := hf
  exact ⟨TM2Iteration.iterComputable p k hk⟩

section
variable {A B Q : Type}

private def stream (f : Q → A → Q × Option B) (last : Option B) (q : Q) :
    List A → List B
  | [] => last.toList
  | a :: l => (f q a).2.toList ++ stream f last (f q a).1 l

private abbrev alphabet (A B : Type) : Bool → Type
  | false => A
  | true => B

private def tapes (x : List A) (y : List B) : (i : Bool) → List (alphabet A B i)
  | false => x
  | true => y

variable [Inhabited B] (f : Q → A → Q × Option B) (last : Option B) (start : Q)

private def driver : Unit → TM2.Stmt (alphabet A B) Unit (Q × Option (Option B)) := fun _ =>
  .pop false (fun s o => match o with
    | some a => ((f s.1 a).1, some (f s.1 a).2)
    | none => (start, none))
    (.branch (fun s => s.2.isSome)
      (.branch (fun s => s.2.join.isSome)
        (.push true (fun s => s.2.join.getD default) (.goto fun _ => ()))
        (.goto fun _ => ()))
      (.branch (fun _ => last.isSome)
        (.push true (fun _ => last.getD default) .halt) .halt))

private theorem driver_run (x : List A) (y : List B) (q : Q) (v : Option (Option B)) :
    TM2Program.Run (driver f last start) (x.length + 1)
      ⟨some (), (q, v), tapes x y⟩
      ⟨none, (start, none), tapes [] ((stream f last q x).reverse ++ y)⟩ := by
  induction x generalizing y q v with
  | nil =>
    apply TM2Program.Run.single
    cases last <;> simp only [driver, TM2.stepAux, tapes, List.head?_nil,
      Option.isSome_none, Bool.cond_false, Option.isSome_some, Bool.cond_true,
      TM2.Cfg.mk.injEq, true_and]
    all_goals funext i; cases i <;> rfl
  | cons a l ih =>
    rw [List.length_cons, stream, List.reverse_append, List.append_assoc]
    refine TM2Program.Run.head ?_ (ih _ (f q a).1 (some (f q a).2))
    simp only [TM2.step, TM2.stepAux, driver, tapes, List.head?_cons,
      Option.isSome_some, Option.join_some, Bool.cond_true]
    cases (f q a).2 <;> simp only [Option.isSome_some, Option.isSome_none, Bool.cond_true,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and] <;>
      funext i <;> cases i <;> rfl

variable [Finite A] [Finite B] [Finite Q]

noncomputable section
local instance instAlphabet (X : Type) [Finite X] : Fintype X := Fintype.ofFinite X

private noncomputable abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := alphabet A B
  Λ := Unit
  main := ()
  σ := Q × Option (Option B)
  initialState := (start, none)
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := driver f last start

private theorem stream_fast : Fast (fun x => (stream f last start x).reverse) := by
  refine ⟨⟨⟨machine f last start, Equiv.refl A, Equiv.refl B⟩, Polynomial.X + 1, ?_⟩⟩
  intro x
  refine ⟨⟨x.length + 1, ?_⟩, by simp⟩
  have h := driver_run f last start x [] start none
  rw [List.append_nil] at h
  have hi : initList (machine f last start) x =
      ⟨some (), (start, none), tapes x ([] : List B)⟩ := by
    unfold initList
    congr 1
    funext i
    cases i <;> rfl
  have ho (y : List B) : haltList (machine f last start) y =
      ⟨none, (start, none), tapes ([] : List A) y⟩ := by
    unfold haltList
    congr 1
    funext i
    cases i <;> rfl
  change (flip bind (machine f last start).step)^[x.length + 1]
    (some (initList (machine f last start) (x.map id))) =
    some (haltList (machine f last start) ((stream f last start x).reverse.map id))
  rw [List.map_id, List.map_id, hi, ho]
  exact h
end
end

section
variable {A B Q : Type} [Finite A] [Finite B] [Finite Q] [Inhabited A] [Inhabited B]

private theorem reverse_fast : Fast (@List.reverse A) := by
  have e (l : List A) : stream (fun (_ : Unit) a => ((), some a)) none () l = l := by
    induction l <;> simp_all [stream]
  simpa only [e] using stream_fast (fun (_ : Unit) (a : A) => ((), some a)) none ()

omit [Inhabited A] in
private theorem forward_fast (f : Q → A → Q × Option B) (last : Option B) (q : Q) :
    Fast (stream f last q) := by
  simpa only [List.reverse_reverse] using (stream_fast f last q).comp reverse_fast

omit [Inhabited A] in
private theorem map_fast (g : A → B) : Fast (List.map g) := by
  have e (l : List A) : stream (fun (_ : Unit) a => ((), some (g a))) none () l = l.map g := by
    induction l <;> simp_all [stream]
  rw [← show stream (fun (_ : Unit) a => ((), some (g a))) none () = List.map g from funext e]
  exact forward_fast _ _ _

private def scan (f : Q → A → Q × B) (q : Q) : List A → List B
  | [] => []
  | a :: l => (f q a).2 :: scan f (f q a).1 l

omit [Inhabited A] in
private theorem scan_fast (f : Q → A → Q × B) (q : Q) : Fast (scan f q) := by
  let g (s : Q) (a : A) := ((f s a).1, some (f s a).2)
  have e (l : List A) (s : Q) : stream g none s l = scan f s l := by
    induction l generalizing s <;> simp_all [stream, g, scan]
  rw [← show stream g none q = scan f q from funext (fun l => e l q)]
  exact forward_fast _ _ _
end

section
variable {I J A B C : Type}

-- A computation can run with additional columns, which it passes through unchanged.
private def Track (w : I → List A) (u : I → List B) : Prop :=
  ∀ (J : Type) (r : J → I) (D : Type) [Finite D] [Inhabited D] (z : J → List D) (g : D → A),
    (∀ i, (z i).map g = w (r i)) →
    ∃ f : List D → List (B × D), Fast f ∧ (∀ l, (f l).length = l.length) ∧
      ∀ i, (f (z i)).map Prod.fst = u (r i) ∧ (f (z i)).map Prod.snd = z i

variable {w : I → List A} {u : I → List B} {v : I → List C}

private lemma Track.pull (h : Track w u) (r : J → I) :
    Track (fun j => w (r j)) (fun j => u (r j)) := fun L s => h L (r ∘ s)

private lemma Track.congr (h : Track w u) {u' : I → List B} (eq : ∀ i, u i = u' i) :
    Track w u' := funext eq ▸ h

private lemma Track.proj [Finite B] [Inhabited B] (g : A → B)
    (he : ∀ i, (w i).map g = u i) : Track w u := by
  intro J r D _ _ z p hz
  refine ⟨_, map_fast (fun d => (g (p d), d)), by simp, fun i => ?_⟩
  rw [← he, ← hz]
  simp [List.map_map, Function.comp_def]

private lemma Track.comp [Finite B] [Inhabited B] [Finite C] [Inhabited C]
    (h : Track w u) (k : Track u v) : Track w v := by
  intro J r D _ _ z p hz
  obtain ⟨f, hf, lf, ef⟩ := h J r D z p hz
  obtain ⟨g, hg, lg, eg⟩ := k J r (B × D) (fun i => f (z i)) Prod.fst (fun i => (ef i).1)
  refine ⟨_, (hf.comp hg).comp (map_fast (fun t => (t.1, t.2.2))), by simp [lf, lg], fun i => ?_⟩
  refine ⟨?_, ?_⟩
  · rw [List.map_map]; exact (eg i).1
  · rw [List.map_map]
    exact (List.map_map.symm.trans (congrArg (List.map Prod.snd) (eg i).2)).trans (ef i).2

private lemma Track.pair [Finite B] [Inhabited B] [Finite C] [Inhabited C]
    (h : Track w u) (k : Track w v) : Track w (fun i => (u i).zip (v i)) := by
  intro J r D _ _ z p hz
  obtain ⟨f, hf, lf, ef⟩ := h J r D z p hz
  obtain ⟨g, hg, lg, eg⟩ := k J r (B × D) (fun i => f (z i)) (p ∘ Prod.snd)
    (fun i => by rw [← List.map_map, (ef i).2, hz])
  refine ⟨_, (hf.comp hg).comp (map_fast (fun t => ((t.2.1, t.1), t.2.2))),
    by simp [lf, lg], fun i => ?_⟩
  refine ⟨List.zip_of_prod ?_ ?_, ?_⟩
  · simp only [List.map_map]
    exact (List.map_map.symm.trans (congrArg (List.map Prod.fst) (eg i).2)).trans (ef i).1
  · simp only [List.map_map]; exact (eg i).1
  · rw [List.map_map]
    exact (List.map_map.symm.trans (congrArg (List.map Prod.snd) (eg i).2)).trans (ef i).2

private lemma Track.scanBy [Finite B] [Inhabited B] {Q : Type} [Finite Q]
    (f : Q → A → Q × B) (q : Q) (rev : Bool)
    (he : ∀ i, (if rev then (scan f q (w i).reverse).reverse else scan f q (w i)) = u i) :
    Track w u := by
  intro J r D _ _ z p hz
  let g (s : Q) (d : D) := ((f s (p d)).1, (f s (p d)).2, d)
  have eq (l : List D) (s : Q) :
      (scan g s l).map Prod.fst = scan f s (l.map p) ∧ (scan g s l).map Prod.snd = l := by
    induction l generalizing s with
    | nil => exact ⟨rfl, rfl⟩
    | cons d l ih => simp [scan, g, (ih _).1, (ih _).2]
  have len (l : List D) : (scan g q l).length = l.length := by
    simpa using congrArg List.length (eq l q).2
  cases rev
  · exact ⟨_, scan_fast g q, len, fun i =>
      ⟨(eq _ _).1.trans (by rw [hz]; exact he (r i)), (eq _ _).2⟩⟩
  · refine ⟨_, (reverse_fast.comp (scan_fast g q)).comp reverse_fast, by simp [len], fun i => ?_⟩
    rw [List.map_reverse, List.map_reverse, (eq _ _).1, (eq _ _).2, List.map_reverse, hz,
      List.reverse_reverse]
    exact ⟨he (r i), rfl⟩

private lemma Track.iter [Finite A] [Inhabited A] [Finite B] [Inhabited B]
    (s : I → ℕ → List B) (len : ∀ i j, (s i j).length = (w i).length)
    (hi : Track w (fun i => s i 0))
    (hs : Track (fun v : I × ℕ => (s v.1 v.2).zip (w v.1))
      (fun v => s v.1 (v.2 + 1))) :
    Track w (fun i => s i ((w i).length + 1)) := by
  intro J r D _ _ z p hz
  obtain ⟨f, hf, lf, ef⟩ := hi J r D z p hz
  let a (i : J) (j : ℕ) := (s (r i) j).zip (z i)
  have lz (i : J) : (z i).length = (w (r i)).length := by rw [← hz, List.length_map]
  have ea (i : J) (j : ℕ) : (a i j).map Prod.fst = s (r i) j ∧ (a i j).map Prod.snd = z i :=
    ⟨List.map_fst_zip (by rw [len, lz]), List.map_snd_zip (by rw [len, lz])⟩
  obtain ⟨g, hg, lg, eg⟩ := hs (J × ℕ) (fun v => (r v.1, v.2)) (B × D)
    (fun v => a v.1 v.2) (fun t => (t.1, p t.2))
    (fun v => by dsimp only [a]; rw [← hz]; exact List.zip_map_right.symm)
  let proj := fun t : B × B × D => (t.1, t.2.2)
  let step := fun l => (g l).map proj
  have fast : Fast step := hg.comp (map_fast proj)
  have ls (l) : (step l).length = l.length := by simp [step, lg]
  have li (l) (j : ℕ) : (step^[j] l).length = l.length := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ls, ih]
  refine ⟨_, hf.comp (fast.loop 0 (by simp [ls])), fun l => (li _ _).trans (lf l), fun i => ?_⟩
  have it (j : ℕ) : step^[j] (f (z i)) = a i j := by
    induction j with
    | zero => exact List.zip_of_prod (ef i).1 (ef i).2
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      refine List.zip_of_prod ?_ ?_
      · unfold step; rw [List.map_map]; exact (eg (i, j)).1
      · unfold step; rw [List.map_map]
        exact (List.map_map.symm.trans (congrArg (List.map Prod.snd)
          (eg (i, j)).2)).trans (ea i j).2
  rw [it, lf, lz]
  exact ea _ _
end

-- Words are little-endian. Addition and multiplication may discard high bits.
-- Right shift and comparison require proofs that their operands fit.
private def bit (x : ℕ) := decide (x % 2 = 1)

private def word : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, x => bit x :: word n (x / 2)

@[simp] private lemma len_word (n x : ℕ) : (word n x).length = n := by
  induction n generalizing x <;> simp [word, *]

private lemma scan_append {A B Q : Type} (f : Q → A → Q × B) (q : Q) (l r : List A) :
    scan f q (l ++ r) = scan f q l ++ scan f (l.foldl (fun s a => (f s a).1) q) r := by
  induction l generalizing q <;> simp [scan, *]

private lemma scan_shift (n x : ℕ) (hx : x < 2 ^ n) :
    (scan (fun s a : Bool => (a, s)) false (word n x).reverse).reverse =
      word n (x / 2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ] at hx
    rw [word, List.reverse_cons, scan_append, List.reverse_append, ih _ (by omega)]
    cases n with
    | zero =>
      have : x / 2 = 0 := by norm_num at hx; omega
      simp [word, scan, bit, this]
    | succ n =>
      rw [word, List.reverse_cons, List.foldl_append, List.foldl_cons]
      rfl

section
variable {I A : Type} {w : I → List A} {x y : I → ℕ} {p : I → Prop}

private abbrev N (w : I → List A) (x : I → ℕ) :=
  Track w (fun i => word (w i).length (x i))

private abbrev Flag (w : I → List A) (p : I → Prop) [DecidablePred p] :=
  Track w (fun i => List.replicate (w i).length (decide (p i)))

private lemma constant (w : I → List A) (x : ℕ) : N w (fun _ => x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x
      apply Track.proj (fun _ => false)
      intro i
      induction w i <;> simp [word, bit, *]
    have hh := ih (x / 2) (by omega)
    refine hh.comp (Track.scanBy (fun (s a : Bool) => (a, s)) (bit x) false (fun i => ?_))
    have h (n z : ℕ) (b : Bool) : scan (fun (s a : Bool) => (a, s)) b (word n z) =
        (b :: word n z).take n := by
      induction n generalizing z b <;> simp [scan, word, *]
    simp only [Bool.false_eq_true, ↓reduceIte, h]
    have aux (n z : ℕ) : (word (n + 1) z).take n = word n z := by
      induction n generalizing z with
      | zero => rfl
      | succ n ih => rw [word, List.take_succ_cons, ih, word]
    cases (w i).length with
    | zero => rfl
    | succ n => rw [List.take_succ_cons, aux, word]

private lemma N.half (hx : N w x) (bound : ∀ i, x i < 2 ^ (w i).length) :
    N w (fun i => x i / 2) := by
  refine hx.comp (Track.scanBy (fun (s a : Bool) => (a, s)) false true (fun i => ?_))
  simp only [↓reduceIte, scan_shift _ _ (bound i)]

private lemma toNatDec (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by by_cases h : p <;> simp [h]

private def sumStep (c : Bool) (ab : Bool × Bool) :=
  let t := ab.1.toNat + ab.2.toNat + c.toNat
  (decide (2 ≤ t), bit t)

private lemma N.add (hx : N w x) (hy : N w y) : N w (fun i => x i + y i) := by
  have h (n a b : ℕ) (c : Bool) : scan sumStep c ((word n a).zip (word n b)) =
      word n (a + b + c.toNat) := by
    induction n generalizing a b c with
    | zero => rfl
    | succ n ih =>
      rw [word, word, List.zip_cons_cons, scan, ih, word]
      simp only [sumStep, bit, toNatDec]
      congr 2 <;> cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] at * <;>
          split_ifs <;> grind
  refine (hx.pair hy).comp (Track.scanBy sumStep false false (fun i => ?_))
  simp [h]

private def diffStep (c : Bool) (ab : Bool × Bool) :=
  let t := ab.1.toNat + 2 - ab.2.toNat - c.toNat
  (decide (t < 2), bit t)

private lemma N.subOfLe (hx : N w x) (hy : N w y) (le : ∀ i, y i ≤ x i) :
    N w (fun i => x i - y i) := by
  have h (n a b : ℕ) (c : Bool) (hle : b + c.toNat ≤ a) :
      scan diffStep c ((word n a).zip (word n b)) = word n (a - b - c.toNat) := by
    induction n generalizing a b c with
    | zero => rfl
    | succ n ih =>
      rw [word, word, List.zip_cons_cons, scan, ih, word]
      all_goals simp only [diffStep, bit, toNatDec]
      · congr 2 <;> cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] at * <;>
          split_ifs <;> grind
      · cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] at * <;> split_ifs <;> omega
  refine (hx.pair hy).comp (Track.scanBy diffStep false false (fun i => ?_))
  simpa using h (w i).length (x i) (y i) false (le i)
end

section
variable {I A B : Type} {w : I → List A} {x y : I → ℕ} {p : I → Prop} [DecidablePred p]

private def spread (s : Option Bool) (b : Bool) : Option Bool × Bool :=
  (some (s.getD b), s.getD b)

private lemma Track.foldBit [Finite B] [Inhabited B] {u : I → List B}
    (h : Track w u) (f : Bool → B → Bool) (b : Bool)
    (he : ∀ i, (u i).foldl f b = decide (p i)) (hl : ∀ i, (u i).length = (w i).length) :
    Flag w p := by
  let g (s : Bool) (a : B) := (f s a, f s a)
  have aux (l : List B) (a : Bool) :
      scan spread none (scan g a l).reverse = List.replicate l.length (l.foldl f a) := by
    induction l generalizing a with
    | nil => rfl
    | cons c l ih =>
      rw [scan, List.reverse_cons, scan_append, ih]
      have state (l : List B) (s : Bool) :
          ((scan g s l).reverse.foldl (fun v b => (spread v b).1) none).getD s =
            l.foldl f s := by
        induction l generalizing s with
        | nil => rfl
        | cons d l ih =>
          rw [scan, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact ih (f s d)
      rw [scan, scan, List.length_cons, List.foldl_cons, List.replicate_succ']
      exact congrArg (fun v => List.replicate l.length (l.foldl f (f a c)) ++ [v])
        (state l (f a c))
  refine h.comp ((Track.scanBy g b false (fun _ => rfl)).comp
    (Track.scanBy spread none true (fun i => ?_)))
  simp [aux, he, hl]

private def cmpStep (s : Bool) (a : Bool × Bool) : Bool :=
  if a.1 = a.2 then s else a.2

private lemma N.lt (hx : N w x) (hy : N w y)
    (bx : ∀ i, x i < 2 ^ (w i).length) (by' : ∀ i, y i < 2 ^ (w i).length) :
    Flag w (fun i => x i < y i) := by
  have aux (n a b : ℕ) (s : Bool) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
      ((word n a).zip (word n b)).foldl cmpStep s =
        decide (a < b ∨ (a = b ∧ s = true)) := by
    induction n generalizing a b s with
    | zero =>
      simp at ha hb
      subst a b
      cases s <;> rfl
    | succ n ih =>
      rw [pow_succ] at ha hb
      rw [word, word, List.zip_cons_cons, List.foldl_cons, ih _ _ _ (by omega) (by omega)]
      simp only [cmpStep, bit, decide_eq_decide]
      split <;> grind
  refine (hx.pair hy).foldBit cmpStep false (fun i => ?_) (by simp)
  simpa using aux _ _ _ false (bx i) (by' i)

private lemma Flag.iteN (h : Flag w p) (hx : N w x) (hy : N w y) :
    N w (fun i => if p i then x i else y i) := by
  refine (h.pair (hx.pair hy)).comp (Track.proj (fun t => if t.1 then t.2.1 else t.2.2)
    (fun i => ?_))
  have aux (n a b : ℕ) (s : Bool) :
      ((List.replicate n s).zip ((word n a).zip (word n b))).map
        (fun t => if t.1 then t.2.1 else t.2.2) = word n (if s then a else b) := by
    induction n generalizing a b with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, word, word, List.zip_cons_cons, List.zip_cons_cons,
        List.map_cons, ih]
      cases s <;> rfl
  simp [aux]

private lemma N.odd (hx : N w x) : Flag w (fun i => x i % 2 = 1) := by
  refine hx.comp (Track.scanBy spread none false (fun i => ?_))
  have aux (l : List Bool) (b : Bool) :
      scan spread (some b) l = List.replicate l.length b := by
    induction l <;> simp [scan, spread, List.replicate_succ, *]
  cases (w i).length <;> simp [word, scan, spread, aux, List.replicate_succ, bit]
end

section
variable {I J A B C : Type} {w : I → List A} {u : I → List B} {v : I → List C}
  {x y : I → ℕ}

private lemma Track.len (h : Track w u) [Finite A] [Inhabited A] (i : I) :
    (u i).length = (w i).length := by
  obtain ⟨f, _, l, e⟩ := h I id A w id (by simp)
  simpa [l] using (congrArg List.length (e i).1).symm

private lemma Track.left [Finite B] [Inhabited B]
    (h : Track w (fun i => (u i).zip (v i))) (len : ∀ i, (u i).length = (v i).length)
    [Finite C] [Inhabited C] : Track w u :=
  h.comp (Track.proj Prod.fst (fun i => List.map_fst_zip (len i).le))

private lemma Track.right [Finite B] [Inhabited B]
    (h : Track w (fun i => (u i).zip (v i))) (len : ∀ i, (u i).length = (v i).length)
    [Finite C] [Inhabited C] : Track w v :=
  h.comp (Track.proj Prod.snd (fun i => List.map_snd_zip (len i).ge))

private lemma N.changeInput [Finite A] [Inhabited A] [Finite B] [Inhabited B]
    (h : N w x) {z : J → List B} (r : J → I)
    (hz : Track z (fun j => w (r j))) : N z (fun j => x (r j)) :=
  (hz.comp (h.pull r)).congr (fun j => by rw [hz.len])

private lemma N.eq (h : N w x) (eq : ∀ i, x i = y i) : N w y := funext eq ▸ h

private def four (n a b c d : ℕ) :=
  (word n a).zip ((word n b).zip ((word n c).zip (word n d)))

private abbrev Four (w : I → List A) (a b c d : I → ℕ) :=
  N w a ∧ N w b ∧ N w c ∧ N w d

variable [Finite A] [Inhabited A]

omit [Finite A] [Inhabited A] in
private lemma four_iff (a b c d : I → ℕ) :
    Track w (fun i => four (w i).length (a i) (b i) (c i) (d i)) ↔ Four w a b c d := by
  unfold four
  constructor
  · intro h
    have r := h.right (by simp)
    have s := r.right (by simp)
    exact ⟨h.left (by simp), r.left (by simp), s.left (by simp), s.right (by simp)⟩
  · rintro ⟨ha, hb, hc, hd⟩
    exact ha.pair (hb.pair (hc.pair hd))

private lemma loop4 (a b c d : I → ℕ → ℕ)
    (hi : Four w (fun i => a i 0) (fun i => b i 0) (fun i => c i 0) (fun i => d i 0))
    (hs : ∀ {D : Type} [Finite D] [Inhabited D] (z : I × ℕ → List D),
      Track z (fun j => w j.1) →
      Four z (fun j => a j.1 j.2) (fun j => b j.1 j.2)
        (fun j => c j.1 j.2) (fun j => d j.1 j.2) →
      Four z (fun j => a j.1 (j.2 + 1)) (fun j => b j.1 (j.2 + 1))
        (fun j => c j.1 (j.2 + 1)) (fun j => d j.1 (j.2 + 1))) :
    Four w (fun i => a i ((w i).length + 1)) (fun i => b i ((w i).length + 1))
      (fun i => c i ((w i).length + 1)) (fun i => d i ((w i).length + 1)) := by
  let s (i : I) (j : ℕ) := four (w i).length (a i j) (b i j) (c i j) (d i j)
  have len (i j) : (s i j).length = (w i).length := by simp [s, four]
  apply (four_iff _ _ _ _).mp
  refine Track.iter s len ((four_iff _ _ _ _).mpr hi) ?_
  let z (j : I × ℕ) := (s j.1 j.2).zip (w j.1)
  have hz : Track z (fun j => w j.1) :=
    Track.proj Prod.snd (fun j => List.map_snd_zip (len _ _).ge)
  have hp : Track z (fun j => four (z j).length (a j.1 j.2) (b j.1 j.2)
      (c j.1 j.2) (d j.1 j.2)) := by
    exact Track.proj Prod.fst (fun j => by
      rw [← hz.len j]; exact List.map_fst_zip (len _ _).le)
  have h := (four_iff _ _ _ _).mpr (hs z hz ((four_iff _ _ _ _).mp hp))
  exact h.congr (fun j => by rw [← hz.len j])

private def timesStep (v : ℕ × ℕ × ℕ) :=
  (v.1 / 2, v.2.1 + v.2.1, if v.1 % 2 = 1 then v.2.2 + v.2.1 else v.2.2)

private lemma N.mul (hx : N w x) (hy : N w y) (bx : ∀ i, x i < 2 ^ (w i).length) :
    N w (fun i => x i * y i) := by
  let s (i : I) (j : ℕ) := timesStep^[j] (x i, y i, 0)
  have inv (i : I) (j : ℕ) : (s i j).1 = x i / 2 ^ j ∧
      (s i j).1 * (s i j).2.1 + (s i j).2.2 = x i * y i := by
    induction j with
    | zero => simp [s]
    | succ j ih =>
      rw [show s i (j + 1) = timesStep (s i j) from Function.iterate_succ_apply' ..]
      refine ⟨by simp [timesStep, ih.1, Nat.div_div_eq_div_mul, pow_succ], ?_⟩
      generalize s i j = v at *
      rw [← ih.2]
      simp only [timesStep]
      split
      · have e : v.1 = v.1 / 2 * 2 + 1 := by omega
        conv_rhs => rw [e]
        ring
      · have e : v.1 = v.1 / 2 * 2 := by omega
        conv_rhs => rw [e]
        ring
  have h := loop4 (w := w) (fun i j => (s i j).1) (fun i j => (s i j).2.1)
    (fun i j => (s i j).2.2) (fun _ _ => 0) ⟨hx, hy, constant w 0, constant w 0⟩ (by
      intro D _ _ z hz hh
      obtain ⟨ha, hb, hc, hd⟩ := hh
      have ha' := ha.half (fun j => by
        rw [← hz.len j, (inv _ _).1]
        exact lt_of_le_of_lt (Nat.div_le_self ..) (bx _))
      simp only [s, Function.iterate_succ_apply', timesStep]
      exact ⟨ha', hb.add hb, ha.odd.iteN (hc.add hb) hc, hd⟩)
  apply h.2.2.1.eq
  intro i
  obtain ⟨h1, h2⟩ := inv i ((w i).length + 1)
  rw [Nat.div_eq_of_lt (by rw [pow_succ]; have := bx i; omega)] at h1
  simpa [h1] using h2
end

section
variable {I A : Type} {w : I → List A} {x y : I → ℕ}

private lemma flag_iff {p q : I → Prop} [DecidablePred p] [DecidablePred q]
    (h : Flag w p) (e : ∀ i, p i ↔ q i) : Flag w q := by
  apply h.congr
  intro i
  simp only [e i]

private def bisect (t : ℕ) (v : ℕ × ℕ) :=
  let m := (v.1 + v.2) / 2
  if t < m then (v.1, m) else (m, v.2)

variable [Finite A] [Inhabited A]

-- The comparison can be made on an extended tape carrying the two endpoints.
private lemma searchNat (hx : N w x) (le : ∀ i, y i ≤ x i)
    (bx : ∀ i, 2 * x i + 1 < 2 ^ (w i).length)
    (test : ∀ {D : Type} [Finite D] [Inhabited D] (z : I × ℕ → List D),
      Track z (fun j => w j.1) → ∀ m : I × ℕ → ℕ, N z m → (∀ j, m j ≤ x j.1) →
        Flag z (fun j => y j.1 < m j)) : N w y := by
  let s (i : I) (j : ℕ) := (bisect (y i))^[j] (0, x i + 1)
  have inv (i : I) (j : ℕ) : (s i j).1 ≤ y i ∧ y i < (s i j).2 ∧
      (s i j).2 ≤ x i + 1 ∧ (s i j).2 ≤ (s i j).1 + x i / 2 ^ j + 1 := by
    induction j with
    | zero => simpa [s] using le i
    | succ j ih =>
      rw [show s i (j + 1) = bisect (y i) (s i j) from Function.iterate_succ_apply' ..,
        pow_succ, ← Nat.div_div_eq_div_mul]
      unfold bisect
      dsimp only
      split <;> omega
  have h := loop4 (w := w) (fun i j => (s i j).1) (fun i j => (s i j).2)
    (fun _ _ => 0) (fun _ _ => 0)
    ⟨constant w 0, hx.add (constant w 1), constant w 0, constant w 0⟩ (by
      intro D _ _ z hz hh
      obtain ⟨ha, hb, hc, hd⟩ := hh
      have bound (j : I × ℕ) : (s j.1 j.2).1 + (s j.1 j.2).2 ≤ 2 * x j.1 + 1 := by
        have := inv j.1 j.2
        omega
      have hm := (ha.add hb).half (fun j => by rw [← hz.len]; exact (bound j).trans_lt (bx _))
      have ht := test z hz _ hm (fun j => by have := bound j; omega)
      refine ⟨(ht.iteN ha hm).eq ?_, (ht.iteN hm hb).eq ?_, hc, hd⟩ <;>
        intro j <;> simp only [s, Function.iterate_succ_apply', bisect] <;> split <;> rfl)
  apply h.1.eq
  intro i
  have hi := inv i ((w i).length + 1)
  rw [Nat.div_eq_of_lt (by rw [pow_succ]; have := bx i; omega)] at hi
  omega

private lemma N.modulo (hx : N w x) (hy : N w y) (pos : ∀ i, 0 < y i)
    (bx : ∀ i, 2 * x i + 1 < 2 ^ (w i).length)
    (bp : ∀ i, x i * y i < 2 ^ (w i).length) :
    N w (fun i => x i % y i) := by
  have h : N w (fun i => x i / y i) := by
    apply searchNat hx (fun _ => Nat.div_le_self ..) bx
    intro D _ _ z hz m hm b
    have h₁ := hx.changeInput Prod.fst hz
    have h₂ := hm.mul (hy.changeInput Prod.fst hz)
      (fun j => by rw [← hz.len]; have := bx j.1; have := b j; omega)
    apply flag_iff (h₁.lt h₂ (fun j => by rw [← hz.len]; have := bx j.1; omega)
      (fun j => by rw [← hz.len]; exact (Nat.mul_le_mul_right _ (b j)).trans_lt (bp _)))
    intro j
    exact not_le.symm.trans ((not_congr (Nat.le_div_iff_mul_le (pos j.1))).symm.trans not_le)
  have h' := h.mul hy (fun i => (Nat.div_le_self ..).trans_lt (by have := bx i; omega))
  exact (hx.subOfLe h' (fun i => Nat.div_mul_le_self ..)).eq fun _ =>
    Nat.mod_eq_sub_div_mul.symm

private lemma N.unpair (hx : N w x) (bx : ∀ i, 2 * x i + 1 < 2 ^ (w i).length)
    (bp : ∀ i, x i * x i < 2 ^ (w i).length) :
    N w (fun i => (x i).unpair.1) ∧ N w (fun i => (x i).unpair.2) := by
  have hs : N w (fun i => (x i).sqrt) := by
    apply searchNat hx (fun _ => Nat.sqrt_le_self _) bx
    intro D _ _ z hz m hm b
    have h₁ := hx.changeInput Prod.fst hz
    have h₂ := hm.mul hm (fun j => by rw [← hz.len]; have := bx j.1; have := b j; omega)
    apply flag_iff (h₁.lt h₂ (fun j => by rw [← hz.len]; have := bx j.1; omega)
      (fun j => by rw [← hz.len]; exact (Nat.mul_le_mul (b j) (b j)).trans_lt (bp _)))
    exact fun _ => not_le.symm.trans ((not_congr Nat.le_sqrt).symm.trans not_le)
  have bs (i) : (x i).sqrt < 2 ^ (w i).length :=
    (Nat.sqrt_le_self _).trans_lt (by have := bx i; omega)
  have hr := hx.subOfLe (hs.mul hs bs) (fun _ => Nat.sqrt_le _)
  have ht := hr.lt hs (fun i => by have := bx i; omega) bs
  have hd := hr.subOfLe (ht.iteN (constant w 0) hs) (fun i => by split <;> omega)
  constructor
  · apply (ht.iteN hr hs).eq
    intro i
    simp only [Nat.unpair]
    split <;> rfl
  · apply (ht.iteN hs hd).eq
    intro i
    simp only [Nat.unpair]
    split <;> rfl

private lemma N.pairCode (hx : N w x) (hy : N w y)
    (bx : ∀ i, x i < 2 ^ (w i).length) (by' : ∀ i, y i < 2 ^ (w i).length) :
    N w (fun i => Nat.pair (x i) (y i)) :=
  (hx.lt hy bx by').iteN ((hy.mul hy by').add hx) (((hx.mul hx bx).add hx).add hy)
end

private structure Modulus where
  val : ℕ
  prime : val.Prime

private instance instPrimeVal (p : Modulus) : Fact p.val.Prime := ⟨p.prime⟩

private abbrev FieldAt (p : Modulus) := ZMod p.val

section
variable {I A : Type} {w : I → List A} {p : I → Modulus}

-- The cubic bound accommodates the trial products in modular reduction.
private structure Room (w : I → List A) (p : I → Modulus) : Prop where
  tape : N w (fun i => (p i).val)
  space : ∀ i, ((p i).val + 2) ^ 3 < 2 ^ (w i).length

private structure F (w : I → List A) (p : I → Modulus) (x : ∀ i, FieldAt (p i)) : Prop where
  room : Room w p
  tape : N w (fun i => (x i).val)

private lemma Room.bound (r : Room w p) (i : I) : (p i).val + 2 < 2 ^ (w i).length :=
  lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) _) (r.space i)

private lemma Room.zero (r : Room w p) : F w p (fun _ => 0) :=
  ⟨r, (constant w 0).eq fun _ => ZMod.val_zero.symm⟩

private lemma Room.one (r : Room w p) : F w p (fun _ => 1) := by
  refine ⟨r, (constant w 1).eq fun i => ?_⟩
  let instLocalAuto1 : Fact (1 < (p i).val) := ⟨(p i).prime.one_lt⟩
  exact (ZMod.val_one _).symm

variable {x y : ∀ i, FieldAt (p i)} {e : I → ℕ}

private lemma F.bound (h : F w p x) (i : I) : (x i).val < 2 ^ (w i).length :=
  (ZMod.val_lt _).trans (by have := h.room.bound i; omega)

private lemma F.cond {q : I → Prop} [DecidablePred q] (b : Flag w q)
    (h : F w p x) (k : F w p y) : F w p (fun i => if q i then x i else y i) :=
  ⟨h.room, (b.iteN h.tape k.tape).eq fun i => by split <;> rfl⟩

private lemma N.equal {a b : I → ℕ} (ha : N w a) (hb : N w b)
    (ba : ∀ i, a i < 2 ^ (w i).length) (bb : ∀ i, b i < 2 ^ (w i).length) :
    Flag w (fun i => a i = b i) := by
  refine (ha.pair hb).foldBit (fun s v => s && (v.1 == v.2)) true ?_ (by simp)
  have aux (n a b : ℕ) (s : Bool) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
      ((word n a).zip (word n b)).foldl (fun s v => s && (v.1 == v.2)) s =
        (s && decide (a = b)) := by
    induction n generalizing a b s with
    | zero => simp at ha hb; simp [ha, hb, word]
    | succ n ih =>
      rw [pow_succ] at ha hb
      rw [word, word, List.zip_cons_cons, List.foldl_cons, ih _ _ _ (by omega) (by omega)]
      cases s <;> simp [bit]; grind
  intro i
  simpa using aux _ _ _ true (ba i) (bb i)

private lemma F.equal (h : F w p x) (k : F w p y) : Flag w (fun i => x i = y i) :=
  flag_iff (h.tape.equal k.tape h.bound k.bound) fun _ => (ZMod.val_injective _).eq_iff

private lemma F.neg (h : F w p x) : F w p (fun i => -x i) :=
  ⟨h.room, ((h.equal h.room.zero).iteN (constant w 0)
    (h.room.tape.subOfLe h.tape (fun _ => (ZMod.val_lt _).le))).eq
    fun _ => (ZMod.neg_val _).symm⟩

variable [Finite A] [Inhabited A]

private lemma Room.change {B : Type} [Finite B] [Inhabited B]
    (r : Room w p) {z : I × ℕ → List B} (hz : Track z (fun j => w j.1)) :
    Room z (fun j => p j.1) :=
  ⟨r.tape.changeInput Prod.fst hz, fun j => by rw [← hz.len]; exact r.space _⟩

private lemma Room.cast (r : Room w p) (h : N w e)
    (b : ∀ i, e i ≤ ((p i).val + 2) ^ 2) : F w p (fun i => (e i : FieldAt (p i))) := by
  have bx (i) : 2 * e i + 1 < 2 ^ (w i).length := by
    apply lt_of_le_of_lt _ (r.space i)
    have := Nat.mul_le_mul_right (((p i).val + 2) ^ 2) (p i).prime.two_le
    nlinarith [b i]
  have bp (i) : e i * (p i).val < 2 ^ (w i).length := by
    apply lt_of_le_of_lt _ (r.space i)
    rw [pow_succ]
    exact Nat.mul_le_mul (b i) (by omega)
  exact ⟨r, (h.modulo r.tape (fun i => (p i).prime.pos) bx bp).eq
    fun _ => (ZMod.val_natCast ..).symm⟩

private lemma F.mul (h : F w p x) (k : F w p y) : F w p (fun i => x i * y i) := by
  have a := h.room.cast (h.tape.mul k.tape h.bound) (fun i => by
    rw [sq]
    exact Nat.mul_le_mul ((ZMod.val_lt (x i)).le.trans (by omega))
      ((ZMod.val_lt (y i)).le.trans (by omega)))
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using a

private lemma F.add (h : F w p x) (k : F w p y) : F w p (fun i => x i + y i) := by
  have a := h.room.cast (h.tape.add k.tape) (fun i => by
    nlinarith [ZMod.val_lt (x i), ZMod.val_lt (y i)])
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using a

private lemma F.sub (h : F w p x) (k : F w p y) : F w p (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

private lemma F.sq (h : F w p x) : F w p (fun i => x i ^ 2) := by
  simpa only [_root_.sq] using h.mul h

private lemma F.cube (h : F w p x) : F w p (fun i => x i ^ 3) := by
  simpa only [pow_succ _ 2] using h.sq.mul h

private lemma Room.two (r : Room w p) : F w p (fun _ => 2) := by
  simpa only [one_add_one_eq_two] using r.one.add r.one

private lemma Room.three (r : Room w p) : F w p (fun _ => 3) := by
  simpa only [show ∀ m : Modulus, (2 : FieldAt m) + 1 = 3 from fun _ => by norm_num]
    using r.two.add r.one

private lemma Room.four (r : Room w p) : F w p (fun _ => 4) := by
  simpa only [show ∀ m : Modulus, (2 : FieldAt m) + 2 = 4 from fun _ => by norm_num]
    using r.two.add r.two
end

section
variable {I A : Type} {w : I → List A} {p : I → Modulus} {x y : ∀ i, FieldAt (p i)}
  {e : I → ℕ}

private lemma F.eq (h : F w p x) (he : ∀ i, x i = y i) : F w p y := funext he ▸ h

private def powerStep {K : Type} [Field K] (v : ℕ × K × K) :=
  (v.1 / 2, v.2.1 ^ 2, if v.1 % 2 = 1 then v.2.1 * v.2.2 else v.2.2)

variable [Finite A] [Inhabited A]

private lemma F.pow (h : F w p x) (he : N w e) (b : ∀ i, e i < 2 ^ (w i).length) :
    F w p (fun i => x i ^ e i) := by
  let s (i : I) (j : ℕ) := powerStep^[j] (e i, x i, 1)
  have inv (i : I) (j : ℕ) : (s i j).1 = e i / 2 ^ j ∧
      (s i j).2.1 ^ (s i j).1 * (s i j).2.2 = x i ^ e i := by
    induction j with
    | zero => simp [s]
    | succ j ih =>
      rw [show s i (j + 1) = powerStep (s i j) from Function.iterate_succ_apply' ..]
      refine ⟨by simp [powerStep, ih.1, Nat.div_div_eq_div_mul, pow_succ], ?_⟩
      generalize s i j = v at *
      rw [← ih.2]
      simp only [powerStep, ← pow_mul]
      split
      · rw [← mul_assoc, ← pow_succ, show 2 * (v.1 / 2) + 1 = v.1 by omega]
      · rw [show 2 * (v.1 / 2) = v.1 by omega]
  have a := loop4 (w := w) (fun i j => (s i j).1) (fun i j => (s i j).2.1.val)
    (fun i j => (s i j).2.2.val) (fun _ _ => 0)
    ⟨he, h.tape, h.room.one.tape, constant w 0⟩ (by
      intro D _ _ z hz hh
      obtain ⟨ha, hb, hc, hd⟩ := hh
      have r := h.room.change hz
      have u : F z (fun j => p j.1) (fun j => (s j.1 j.2).2.1) := ⟨r, hb⟩
      have v : F z (fun j => p j.1) (fun j => (s j.1 j.2).2.2) := ⟨r, hc⟩
      have ha' := ha.half (fun j => by
        rw [← hz.len j, (inv _ _).1]
        exact lt_of_le_of_lt (Nat.div_le_self ..) (b _))
      simp only [s, Function.iterate_succ_apply', powerStep]
      exact ⟨ha', u.sq.tape, (F.cond ha.odd (u.mul v) v).tape, hd⟩)
  refine ⟨h.room, a.2.2.1.eq ?_⟩
  intro i
  obtain ⟨h1, h2⟩ := inv i ((w i).length + 1)
  rw [Nat.div_eq_of_lt (by rw [pow_succ]; have := b i; omega)] at h1
  rw [h1, pow_zero, one_mul] at h2
  rw [h2]

private lemma F.inv (h : F w p x) : F w p (fun i => (x i)⁻¹) := by
  have he := h.room.tape.subOfLe (constant w 2) (fun i => (p i).prime.two_le)
  have a := h.pow he (fun i => by have := h.room.bound i; omega)
  refine (F.cond (h.equal h.room.zero) h.room.zero a).eq fun i => ?_
  split
  · rename_i hi; rw [hi, inv_zero]
  · rename_i hi
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show (p i).val - 2 + 1 = (p i).val - 1 by
      have := (p i).prime.two_le; omega]
    exact ZMod.pow_card_sub_one_eq_one hi

private lemma F.div (h : F w p x) (k : F w p y) : F w p (fun i => x i / y i) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv
end

section
variable {I A : Type} {w : I → List A} {p : I → Modulus}
  {x y a b z t : ∀ i, FieldAt (p i)}

private abbrev PairF (w : I → List A) (p : I → Modulus)
    (v : ∀ i, FieldAt (p i) × FieldAt (p i)) :=
  F w p (fun i => (v i).1) ∧ F w p (fun i => (v i).2)

private lemma branch {q : I → Prop} [DecidablePred q]
    {u v : ∀ i, FieldAt (p i) × FieldAt (p i)}
    (test : Flag w q) (h : PairF w p u) (k : PairF w p v) :
    PairF w p (fun i => if q i then u i else v i) :=
  ⟨(F.cond test h.1 k.1).eq fun i => by dsimp only; split <;> rfl,
    (F.cond test h.2 k.2).eq fun i => by dsimp only; split <;> rfl⟩

private lemma coords (h : F w p x) (k : F w p y) : PairF w p (fun i => (x i, y i)) :=
  ⟨h, k⟩

variable [Finite A] [Inhabited A]

private lemma F.radical (h : F w p x) (k : F w p y) :
    F w p (fun i => root ((w i).length + 1) ((p i).val - 1) (x i) (y i)) := by
  let s (i : I) (j : ℕ) := halve^[j] ((p i).val - 1, x i, y i, 1)
  have inv (i : I) (j : ℕ) : (s i j).1 ≤ (p i).val := by
    induction j with
    | zero => simp [s]
    | succ j ih =>
      rw [show s i (j + 1) = halve (s i j) from Function.iterate_succ_apply' ..]
      generalize s i j = v at *
      obtain ⟨e, u, v, d⟩ := v
      simp only [halve]
      split_ifs <;> dsimp only <;> omega
  have he := h.room.tape.subOfLe (constant w 1) (fun i => (p i).prime.pos)
  have result := loop4 (w := w) (fun i j => (s i j).1) (fun i j => (s i j).2.1.val)
    (fun i j => (s i j).2.2.1.val) (fun i j => (s i j).2.2.2.val)
    ⟨he, h.tape, k.tape, h.room.one.tape⟩ (by
      intro D _ _ tape hz hh
      obtain ⟨ha, hb, hc, hd⟩ := hh
      have r := h.room.change hz
      have u : F tape (fun j => p j.1) (fun j => (s j.1 j.2).2.1) := ⟨r, hb⟩
      have v : F tape (fun j => p j.1) (fun j => (s j.1 j.2).2.2.1) := ⟨r, hc⟩
      have d : F tape (fun j => p j.1) (fun j => (s j.1 j.2).2.2.2) := ⟨r, hd⟩
      have bound (j : I × ℕ) : (s j.1 j.2).1 < 2 ^ (tape j).length := by
        rw [← hz.len]
        have := inv j.1 j.2
        have := h.room.bound j.1
        omega
      have half := ha.half bound
      have hu := (u.pow half (fun j => (Nat.div_le_self ..).trans_lt (bound j))).equal r.one
      have hv := (v.pow ha bound).equal r.one
      refine ⟨(ha.odd.iteN ha half).eq ?_,
        (F.cond ha.odd u (F.cond hu u (u.mul v.sq))).tape.eq ?_,
        (F.cond ha.odd v (F.cond hv v v.sq)).tape.eq ?_,
        (F.cond ha.odd d (F.cond hu d (d.mul v))).tape.eq ?_⟩
      all_goals
        intro j
        rw [show s j.1 (j.2 + 1) = halve (s j.1 j.2) from Function.iterate_succ_apply' ..]
        generalize s j.1 j.2 = q
        obtain ⟨e, m, n, l⟩ := q
        simp only [halve]
        split_ifs <;> rfl)
  let v (i : I) := s i ((w i).length + 1)
  have u : F w p (fun i => (v i).2.1) := ⟨h.room, result.2.1⟩
  have d : F w p (fun i => (v i).2.2.2) := ⟨h.room, result.2.2.2⟩
  have bound (i) : (v i).1 + 1 < 2 ^ (w i).length := by
    have hl : (v i).1 ≤ (p i).val := inv _ _
    have := h.room.bound i
    omega
  have hn := (result.1.half (fun i => Nat.lt_of_succ_lt (bound i))).add (constant w 1)
  exact (u.pow hn (fun i => (Nat.add_le_add_right (Nat.div_le_self ..) _).trans_lt
    (bound i))).div d

private lemma F.cubic (ha : F w p a) (hb : F w p b) (hx : F w p x) :
    F w p (fun i => cubic (a i) (b i) (x i)) :=
  (hx.cube.add (ha.mul hx)).add hb

private lemma conic_fast {g d r s : ∀ i, FieldAt (p i)}
    (hg : F w p g) (hd : F w p d) (hr : F w p r) (hs : F w p s) :
    PairF w p (fun i => conic (g i) (d i) (r i) (s i)) := by
  have m := hg.room
  have k := F.cond ((m.one.add hg).equal m.zero) m.two m.one
  have c := hg.mul k.sq
  have den := m.one.add c
  exact branch (hr.sq.equal hd)
    (coords ((hr.mul (m.one.sub c)).div den) (((m.two.mul hr).mul k).div den))
    (coords m.zero (hs.div hg))

private lemma select_fast (ha : F w p a) (hb : F w p b) (hz : F w p z) (hx : F w p x)
    (ht : F w p t) : PairF w p (fun i => selectPoint (a i) (b i) (z i) (x i) (t i)
      ((w i).length + 1) ((p i).val - 1)) := by
  have hy := hz.neg.sub hx
  have hw := hz.add (ha.room.one.div ht.sq)
  have hu := ha.cubic hb hx
  have hv := ha.cubic hb hy
  have r := hu.radical hv
  have s := hv.radical hu
  have d := (ha.cubic hb hz).mul ht.cube
  exact branch (hu.equal ha.room.zero) (coords hx ha.room.zero)
    (branch (hv.equal ha.room.zero) (coords hy ha.room.zero)
      (branch (r.sq.equal hu) (coords hx r)
        (branch (s.sq.equal hv) (coords hy s)
          (coords hw (((hu.mul hv).radical hu).div d)))))

private lemma point_fast (ha : F w p a) (hb : F w p b) (hz : F w p z) :
    PairF w p (fun i => pointAt (a i) (b i) (z i) ((w i).length + 1) ((p i).val - 1)) := by
  have m := ha.room
  have g := ha.cubic hb hz
  have d := ((m.three.mul hz.sq).add (m.four.mul ha)).neg
  have r := g.radical d
  have q := conic_fast g d (d.radical g) ((g.mul d).radical g)
  exact branch (g.equal m.zero) (coords hz m.zero)
    (branch (r.sq.equal g) (coords hz r)
      (select_fast ha hb hz ((q.1.sub hz).div m.two) (q.2.div m.two)))

private lemma solve_fast {a b : I → ℕ}
    (ha : F w p (fun i => a i)) (hb : F w p (fun i => b i)) :
    PairF w p (fun i => solve ((w i).length + 1) (a i) (b i) (p i).val) := by
  have r := ha.room
  have bp (i) : (p i).val < 2 ^ (w i).length := by have := r.bound i; omega
  have b4 (i) : 4 < 2 ^ (w i).length := by
    have := (p i).prime.two_le
    have := r.bound i
    omega
  have small : Flag w (fun i => (p i).val ≤ 3) :=
    flag_iff (r.tape.lt (constant w 4) bp b4) (fun _ => by omega)
  have two := r.tape.equal (constant w 2) bp (fun i => by have := b4 i; omega)
  have c := ha.add r.one
  have pair := coords r.zero hb
  have ans := branch small
    (branch two pair (branch (c.equal r.zero) pair (coords (hb.neg.div c) r.zero)))
    (point_fast ha hb (F.cond (ha.equal r.zero) r.one r.zero))
  have e (i : I) : solve ((w i).length + 1) (a i) (b i) (p i).val =
      (if (p i).val ≤ 3 then
        if (p i).val = 2 then (0, (b i : FieldAt (p i)))
        else if (a i : FieldAt (p i)) + 1 = 0 then (0, b i)
        else (-(b i : FieldAt (p i)) / (a i + 1), 0)
      else pointAt (a i) (b i) (if (a i : FieldAt (p i)) = 0 then 1 else 0)
        ((w i).length + 1) ((p i).val - 1)) := by
    unfold solve
    by_cases h : (p i).val = 2 <;> simp only [h, true_or, false_or, ↓reduceIte]
  simp only [e]
  exact ans
end

open Computability

private def readBits : List Bool → ℕ
  | [] => 0
  | b :: l => readBits l + readBits l + b.toNat

private lemma read_encode (n : ℕ) : readBits (encodeNat n) = n := by
  have pos (p : PosNum) : readBits (encodePosNum p) = (p : ℕ) := by
    induction p <;> simp [encodePosNum, readBits, *]
  have num (k : Num) : readBits (encodeNum k) = (k : ℕ) := by
    cases k with
    | zero => rfl
    | pos p => exact pos p
  exact (num n).trans (Num.to_of_nat _)

private lemma bits_bound (l : List Bool) : readBits l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b l ih => cases b <;> simp only [readBits, List.length_cons, pow_succ,
      Bool.toNat_true, Bool.toNat_false] <;> omega

private lemma word_read (l : List Bool) : word l.length (readBits l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, word, readBits, show (readBits l + readBits l + b.toNat) / 2 =
      readBits l by cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega, ih]
    cases b <;> simp [bit] <;> omega

private lemma read_word (n x : ℕ) (b : x < 2 ^ n) : readBits (word n x) = x := by
  induction n generalizing x with
  | zero => simp at b; exact b.symm
  | succ n ih =>
    rw [pow_succ] at b
    rw [word, readBits, ih _ (by omega)]
    simp only [bit, toNatDec]
    split <;> omega

-- Trim the high zeroes left by fixed-width arithmetic.
private def trim (l : List Bool) := (l.reverse.dropWhile (!·)).reverse

private lemma trim_fast : Fast trim := by
  let f (q b : Bool) := (q || b, if q || b then some b else none)
  have aux (l : List Bool) (q : Bool) :
      stream f none q l = if q then l else l.dropWhile (!·) := by
    induction l generalizing q with
    | nil => cases q <;> rfl
    | cons b l ih => cases q <;> cases b <;> rw [stream, ih] <;> simp [f]
  unfold trim
  simpa only [aux, Bool.false_eq_true, ↓reduceIte] using
    (reverse_fast.comp (stream_fast f none false))

private lemma trim_append (l : List Bool) : trim (l ++ [false]) = trim l := by
  simp [trim]

private lemma trim_encode (n : ℕ) : trim (encodeNat n) = encodeNat n := by
  have pos (p : PosNum) : ∃ l, encodePosNum p = l ++ [true] := by
    induction p with
    | one => exact ⟨[], rfl⟩
    | bit0 p ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨false :: l, by simp [encodePosNum, hl]⟩
    | bit1 p ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨true :: l, by simp [encodePosNum, hl]⟩
  unfold encodeNat
  cases (n : Num) with
  | zero => rfl
  | pos p =>
    obtain ⟨l, hl⟩ := pos p
    simp [encodeNum, hl, trim]

private lemma trim_word (n m x : ℕ) (hx : x < 2 ^ n) :
    trim (word (n + m) x) = trim (word n x) := by
  have extra (j a : ℕ) (b : a < 2 ^ j) : word (j + 1) a = word j a ++ [false] := by
    induction j generalizing a with
    | zero => simp at b; subst a; rfl
    | succ j ih =>
      rw [pow_succ] at b
      rw [word, ih _ (by omega), word]
      rfl
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, extra _ _ (hx.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))), trim_append, ih]

private lemma trim_read (l : List Bool) : trim l = encodeNat (readBits l) := by
  let r := encodeNat (readBits l)
  have e : readBits r = readBits l := read_encode _
  have h := trim_word l.length r.length (readBits l) (bits_bound l)
  rw [word_read, Nat.add_comm, ← e, trim_word _ _ _ (bits_bound r), word_read] at h
  exact h.symm.trans (trim_encode _)

private def widen (l : List Bool) := (fun s => s ++ [false])^[l.length + 1] l

private lemma widen_fast : Fast widen := by
  let f (s : Unit) (b : Bool) := (s, some b)
  have hs : stream f (some false) () = fun l => l ++ [false] := by
    funext l
    induction l <;> simp_all [stream, f]
  have h := forward_fast f (some false) ()
  rw [hs] at h
  exact h.loop 1 (by simp)

private lemma widen_spec (l : List Bool) :
    (widen l).length = 2 * l.length + 1 ∧ readBits (widen l) = readBits l := by
  have aux (l : List Bool) : readBits (l ++ [false]) = readBits l := by
    induction l <;> simp [readBits, *]
  have both (n : ℕ) : let t := (fun s => s ++ [false])^[n] l;
      t.length = l.length + n ∧ readBits t = readBits l := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      dsimp only at ih ⊢
      simp [Function.iterate_succ_apply', aux, ih, Nat.add_assoc]
  unfold widen
  rw [show 2 * l.length + 1 = l.length + (l.length + 1) by omega]
  exact both _

private abbrev Input := ℕ × ℕ × Modulus

private def code (i : Input) := Nat.pair i.1 (Nat.pair i.2.1 i.2.2.val)

-- Three applications of widen turn a length n input into a word of length 8n + 7.
private def pad (l : List Bool) := widen (widen (widen l))

private def input (i : Input) := pad (encodeNat (code i))

private lemma capacity (i : Input) : (code i + 2) ^ 3 < 2 ^ (input i).length := by
  let l := encodeNat (code i)
  have e : code i < 2 ^ l.length := by
    have := bits_bound l
    rwa [show readBits l = code i from read_encode _] at this
  have a : code i + 2 ≤ 2 ^ (l.length + 1) := by rw [pow_succ]; omega
  apply lt_of_le_of_lt (Nat.pow_le_pow_left a 3)
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  change (l.length + 1) * 3 < (widen (widen (widen l))).length
  simp only [(widen_spec _).1]
  omega

private lemma twice_fits (i : Input) (x : ℕ) (h : x ≤ code i) :
    2 * x + 1 < 2 ^ (input i).length := by
  apply lt_of_le_of_lt _ (capacity i)
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < code i + 2) (by decide : 2 ≤ 3))
  nlinarith

private lemma prod_fits (i : Input) (x y : ℕ) (hx : x ≤ code i) (hy : y ≤ code i) :
    x * y < 2 ^ (input i).length := by
  apply lt_of_le_of_lt _ (capacity i)
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < code i + 2) (by decide : 2 ≤ 3))
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma unpack :
    N input Prod.fst ∧ N input (fun i => i.2.1) ∧ N input (fun i => i.2.2.val) := by
  have orig : N input code := by
    apply Track.proj id
    intro i
    have h : readBits (input i) = code i := by
      unfold input pad
      rw [(widen_spec _).2, (widen_spec _).2, (widen_spec _).2, read_encode]
    rw [List.map_id]
    exact (word_read (input i)).symm.trans (by rw [h])
  have h := orig.unpair (fun i => twice_fits i _ le_rfl)
    (fun i => prod_fits i _ _ le_rfl le_rfl)
  simp only [code, Nat.unpair_pair] at h
  have e (i : Input) : Nat.pair i.2.1 i.2.2.val ≤ code i := Nat.right_le_pair ..
  have k := h.2.unpair (fun i => twice_fits i _ (e i))
    (fun i => prod_fits i _ _ (e i) (e i))
  simpa only [Nat.unpair_pair] using And.intro h.1 k

private def answer (i : Input) :=
  let v := solve ((input i).length + 1) i.1 i.2.1 i.2.2.val
  (v.1.val, v.2.val)

private lemma packed :
    N input (fun i => Nat.pair (answer i).1 (answer i).2) := by
  have bp (i : Input) : i.2.2.val ≤ code i :=
    (Nat.right_le_pair ..).trans (Nat.right_le_pair ..)
  have space : Room input (fun i => i.2.2) :=
    ⟨unpack.2.2, fun i => lt_of_le_of_lt
      (Nat.pow_le_pow_left (Nat.add_le_add_right (bp i) 2) _) (capacity i)⟩
  have coeff (x : Input → ℕ) (h : N input x) (le : ∀ i, x i ≤ code i) :
      F input (fun i => i.2.2) (fun i => x i) := by
    have hx := h.modulo space.tape (fun i => i.2.2.prime.pos)
      (fun i => twice_fits i _ (le i)) (fun i => prod_fits i _ _ (le i) (bp i))
    exact ⟨space, hx.eq fun _ => (ZMod.val_natCast ..).symm⟩
  have a := coeff _ unpack.1 (fun _ => Nat.left_le_pair ..)
  have b := coeff _ unpack.2.1 (fun _ => (Nat.left_le_pair ..).trans (Nat.right_le_pair ..))
  have s := solve_fast a b
  exact s.1.tape.pairCode s.2.tape s.1.bound s.2.bound

private lemma answer_fits (i : Input) :
    Nat.pair (answer i).1 (answer i).2 < 2 ^ (input i).length := by
  have hp : i.2.2.val ≤ code i := (Nat.right_le_pair ..).trans (Nat.right_le_pair ..)
  have hx : (answer i).1 < i.2.2.val := ZMod.val_lt _
  have hy : (answer i).2 < i.2.2.val := ZMod.val_lt _
  apply lt_of_le_of_lt _ (capacity i)
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < code i + 2) (by decide : 2 ≤ 3))
  unfold Nat.pair
  split <;> nlinarith

-- On arbitrary inputs, decode the computed word as a pair. The track specification
-- determines that word on every prime input, without needing a primality test.
private lemma compute :
    ∃ f : List Bool → List Bool, Fast f ∧ ∀ i,
      readBits (f (encodeNat (code i))) = Nat.pair (answer i).1 (answer i).2 := by
  obtain ⟨g, hg, _, eg⟩ := packed Input id Bool input id (by simp)
  have hp : Fast pad := (widen_fast.comp widen_fast).comp widen_fast
  refine ⟨_, (hp.comp hg).comp (map_fast Prod.fst), fun i => ?_⟩
  change readBits ((g (input i)).map Prod.fst) = _
  rw [(eg i).1]
  exact read_word _ _ (answer_fits i)

/--
Resolved true: Resolved affirmatively: Shallue and van de Woestijne (Construction of rational
points on elliptic curves over finite fields, ANTS VII, LNCS 4076 (2006) 510-524) give a
deterministic polynomial-time algorithm that computes a nontrivial rational point on an elliptic
curve over a finite field from a Weierstrass equation, by reduction to finding a point on a
genus-zero curve. Source: A. Shallue, C. E. van de Woestijne, Construction of rational points on
elliptic curves over finite fields, ANTS VII, Lecture Notes in Comput. Sci. 4076 (2006) 510-524,
https://doi.org/10.1007/11792086_36. Moved from
`OpenConjectures/Computation/EllipticCurvePoint`.
-/
public theorem conjecture_holds : conjecture := by
  obtain ⟨f, hf, eq⟩ := compute
  let alg (x : ℕ × ℕ × ℕ) := Nat.unpair (readBits (f (encodeNat (Encodable.encode x))))
  refine ⟨alg, ?_, ?_⟩
  · obtain ⟨m⟩ := hf.comp trim_fast
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    have h := m.outputsFun (encodeNat (Encodable.encode x))
    have e : trim (f (encodeNat (Encodable.encode x))) =
        encodeNat (Encodable.encode (alg x)) := by
      rw [trim_read]
      change _ = encodeNat (Nat.pair (alg x).1 (alg x).2)
      unfold alg
      rw [Nat.pair_unpair]
    simpa only [id_eq, e] using h
  · intro a b p hp _ ex
    let i : Input := (a, b, ⟨p, hp⟩)
    have e : alg (a, b, p) = answer i := by
      change Nat.unpair (readBits (f (encodeNat (code i)))) = answer i
      rw [eq, Nat.unpair_pair]
    rw [e]
    have : Fact p.Prime := ⟨hp⟩
    have bound : p ≤ code i := (Nat.right_le_pair ..).trans (Nat.right_le_pair ..)
    have h := twice_fits i p bound
    exact solve_spec _ _ _ p (by rw [pow_succ]; omega) ex

end MathlibExt.Computation.EllipticCurvePointWanted
