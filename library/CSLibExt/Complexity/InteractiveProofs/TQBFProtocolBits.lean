/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.QBFArithmetization
public import CSLibExt.Computability.Complexity.SharpPThresholdPSPACE.Internal.Machine
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Bit-level ingredients of Shamir's protocol for TQBF

Computable, list-recursive building blocks for the verifier of
`CSLibExt.Complexity.InteractiveProofs.TQBFProtocol`, with their meaning over `ZMod p`.

* Binary numbers of explicit width: the `w` low bits of `n`, least significant first, are
  `MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Internal.natToBits w n`,
  read back by `MetaMathlibExt.TM2Recursive.bitsVal`, with
  `bitsVal (natToBits w n) = n % 2 ^ w`; `readChunks` and `encodeChunks` cut a bit string into
  numbers of width `w` and back.
* `card_filter_natCast_bitsVal_le`: reading `B` uniform bits as a residue mod `p` hits each
  residue at most `2 ^ B / p + 1` times.
* `choosePrime K`: for `K > 0`, the least prime in `[K, 2 K]` by trial division (Bertrand's
  postulate makes it exist, `choosePrime_spec`); `choosePrime 0 = 2`.
* Arithmetic mod `p` on natural numbers: `subMod`, `reduceNat`, `hornerNat`, and the arithmetized
  CNF formula `cnfNat` at a point given as a list of values; for `p > 0` each agrees with its
  counterpart over `ZMod p` after the cast (`natCast_reduceNat`, `natCast_hornerNat`,
  `natCast_cnfNat`).
* `coeffPoly cs` is the polynomial with coefficient list `cs`; for `p > 0`, `coeffPoly_coeffVals`
  recovers a polynomial of degree at most `d` from the values of its first `d + 1` coefficients.

Sources: A. Shamir, "IP = PSPACE", J. ACM 39 (1992), 869-877; S. Arora and B. Barak,
Computational Complexity: A Modern Approach, Cambridge University Press, 2009, Section 8.3.
-/

@[expose] public section

open Polynomial

namespace Cslib.Complexity.TQBFProtocol

open Cslib.Complexity.QBFArithmetization Cslib.Logic.LegacyPL
open MetaMathlibExt.TM2Recursive (bitsVal)
open MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Internal
  (natToBits natToBits_length)

/-! ### Binary numbers of explicit width -/

private theorem bitsVal_nil : bitsVal [] = 0 := rfl

private theorem bitsVal_cons (b : Bool) (bs : List Bool) :
    bitsVal (b :: bs) = b.toNat + 2 * bitsVal bs := by
  cases b <;> simp [bitsVal]; omega

/-- **No bits.** In width $0$ the list of bits is empty. -/
theorem natToBits_width_zero (n : ℕ) : natToBits 0 n = [] := by simp [natToBits]

/-- **Bits by recursion on the width.** The $w + 1$ low bits of $n$, least significant first, are
its lowest bit followed by the $w$ low bits of $\lfloor n / 2 \rfloor$. -/
theorem natToBits_succ (w n : ℕ) :
    natToBits (w + 1) n = decide (n % 2 = 1) :: natToBits w (n / 2) := by
  simp [natToBits, List.ofFn_succ, Nat.testBit_zero, Nat.testBit_succ]

theorem bitsVal_natToBits : ∀ (w n : ℕ), bitsVal (natToBits w n) = n % 2 ^ w
  | 0, n => by rw [natToBits_width_zero, bitsVal_nil, pow_zero, Nat.mod_one]
  | w + 1, n => by
    rw [natToBits_succ, bitsVal_cons, bitsVal_natToBits w, pow_succ', Nat.mod_mul]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem bitsVal_lt : ∀ l : List Bool, bitsVal l < 2 ^ l.length
  | [] => by simp [bitsVal_nil]
  | b :: bs => by
    have h := bitsVal_lt bs
    have hb : b.toNat ≤ 1 := Bool.toNat_le b
    rw [bitsVal_cons, List.length_cons, pow_succ]
    omega

theorem natToBits_bitsVal : ∀ l : List Bool, natToBits l.length (bitsVal l) = l
  | [] => natToBits_width_zero _
  | b :: bs => by
    rw [List.length_cons, natToBits_succ, bitsVal_cons]
    have h1 : (b.toNat + 2 * bitsVal bs) % 2 = b.toNat := by
      rcases b with _ | _ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have h2 : (b.toNat + 2 * bitsVal bs) / 2 = bitsVal bs := by
      rcases b with _ | _ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [h1, h2, natToBits_bitsVal bs]
    cases b <;> rfl

/-- **Reading numbers of width `w`.** `readChunks w k l` reads $k$ consecutive blocks of $w$ bits
of $l$ as numbers: `readChunks w 0 l = []` and
`readChunks w (k + 1) l = bitsVal (l.take w) :: readChunks w k (l.drop w)`. -/
def readChunks (w : ℕ) : ℕ → List Bool → List ℕ
  | 0, _ => []
  | k + 1, l => bitsVal (l.take w) :: readChunks w k (l.drop w)

/-- **Writing numbers of width `w`.** `encodeChunks w [c₁, …, cₖ]` is the concatenation
`natToBits w c₁ ++ ⋯ ++ natToBits w cₖ`. -/
def encodeChunks (w : ℕ) : List ℕ → List Bool
  | [] => []
  | c :: cs => natToBits w c ++ encodeChunks w cs

@[simp]
theorem length_readChunks (w : ℕ) : ∀ (k : ℕ) (l : List Bool), (readChunks w k l).length = k
  | 0, _ => rfl
  | k + 1, l => by rw [readChunks, List.length_cons, length_readChunks w k]

theorem length_encodeChunks (w : ℕ) : ∀ cs : List ℕ, (encodeChunks w cs).length = cs.length * w
  | [] => by simp [encodeChunks]
  | c :: cs => by
    rw [encodeChunks, List.length_append, natToBits_length, length_encodeChunks w cs,
      List.length_cons]
    ring

theorem readChunks_encodeChunks (w : ℕ) : ∀ cs : List ℕ,
    readChunks w cs.length (encodeChunks w cs) = cs.map (· % 2 ^ w)
  | [] => rfl
  | c :: cs => by
    rw [List.length_cons, readChunks, encodeChunks, List.take_left' (natToBits_length w c),
      List.drop_left' (natToBits_length w c), bitsVal_natToBits, readChunks_encodeChunks w cs,
      List.map_cons]

/-! ### Sampling residues from uniform bits -/

/-- **Sampling bound.** Reading `B` bits as a number and reducing mod `p` hits each residue
`a : ZMod p` for at most `2 ^ B / p + 1` of the `2 ^ B` bit strings. -/
theorem card_filter_natCast_bitsVal_le (p B : ℕ) [NeZero p] (a : ZMod p) :
    (Finset.univ.filter fun u : Fin B → Bool =>
        ((bitsVal (List.ofFn u) : ℕ) : ZMod p) = a).card ≤ 2 ^ B / p + 1 := by
  calc _ ≤ (Finset.range (2 ^ B / p + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun u => bitsVal (List.ofFn u) / p) ?_ ?_
        · intro u _
          simp only [Finset.coe_range, Set.mem_Iio]
          have h := bitsVal_lt (List.ofFn u)
          rw [List.length_ofFn] at h
          have := Nat.div_le_div_right (c := p) h.le
          omega
        · intro u hu v hv huv
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          have huv' : bitsVal (List.ofFn u) / p = bitsVal (List.ofFn v) / p := huv
          have hmod : bitsVal (List.ofFn u) % p = bitsVal (List.ofFn v) % p :=
            (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hu.trans hv.symm)
          have heq : bitsVal (List.ofFn u) = bitsVal (List.ofFn v) :=
            calc bitsVal (List.ofFn u)
                = p * (bitsVal (List.ofFn u) / p) + bitsVal (List.ofFn u) % p :=
                  (Nat.div_add_mod _ p).symm
              _ = p * (bitsVal (List.ofFn v) / p) + bitsVal (List.ofFn v) % p := by
                  rw [huv', hmod]
              _ = bitsVal (List.ofFn v) := Nat.div_add_mod _ p
          have hu' := natToBits_bitsVal (List.ofFn u)
          have hv' := natToBits_bitsVal (List.ofFn v)
          rw [List.length_ofFn] at hu' hv'
          have hl : List.ofFn u = List.ofFn v :=
            calc List.ofFn u = natToBits B (bitsVal (List.ofFn u)) := hu'.symm
              _ = natToBits B (bitsVal (List.ofFn v)) := by rw [heq]
              _ = List.ofFn v := hv'
          exact List.ofFn_injective hl
    _ = 2 ^ B / p + 1 := Finset.card_range _

/-! ### A prime by trial division -/

/-- **Primality by trial division.** `isPrimeTD n` holds iff $n \ge 2$ and $n \bmod k \ne 0$
for every $k$ with $2 \le k < n$. -/
def isPrimeTD (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun k => decide (k < 2) || n % k != 0

theorem isPrimeTD_iff (n : ℕ) : isPrimeTD n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt]
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hdvd => ?_⟩
    rcases h m hm with h' | h'
    · interval_cases m
      · rw [Nat.zero_dvd] at hdvd
        omega
      · rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h'
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun k hk => ?_⟩
    by_cases hk2 : k < 2
    · exact Or.inl hk2
    · right
      intro hmod
      have := h k hk (Nat.dvd_of_mod_eq_zero hmod)
      omega

/-- **A prime between `K` and `2 K`.** `choosePrime K` is the first `n` in the list
`[K, K + 1, …, 2 K]` with `isPrimeTD n`, and `2` if there is none. -/
def choosePrime (K : ℕ) : ℕ := ((List.range' K (K + 1)).find? isPrimeTD).getD 2

/-- By Bertrand's postulate, for `K ≠ 0` the chosen number is a prime in `[K, 2 K]`. -/
theorem choosePrime_spec {K : ℕ} (hK : K ≠ 0) :
    (choosePrime K).Prime ∧ K ≤ choosePrime K ∧ choosePrime K ≤ 2 * K := by
  obtain ⟨q, hq, hKq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul K hK
  have hsome : ((List.range' K (K + 1)).find? isPrimeTD).isSome := by
    rw [List.find?_isSome]
    exact ⟨q, List.mem_range'_1.2 ⟨hKq.le, by omega⟩, (isPrimeTD_iff q).2 hq⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsome
  have hmem := List.mem_of_find?_eq_some hp
  have hpr := List.find?_some hp
  rw [List.mem_range'_1] at hmem
  unfold choosePrime
  rw [hp, Option.getD_some]
  exact ⟨(isPrimeTD_iff p).1 hpr, hmem.1, by omega⟩

/-! ### Arithmetic mod `p` on natural numbers -/

/-- **Subtraction mod `p`.** `subMod p a b = (a + (p - b % p)) % p`, the residue of $a - b$ mod $p$
when $p > 0$. -/
def subMod (p a b : ℕ) : ℕ := (a + (p - b % p)) % p

theorem natCast_subMod (p a b : ℕ) [NeZero p] : ((subMod p a b : ℕ) : ZMod p) = a - b := by
  have hb : b % p ≤ p := (Nat.mod_lt b (NeZero.pos p)).le
  rw [subMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hb, ZMod.natCast_self,
    ZMod.natCast_mod]
  ring

/-- **One operator step mod `p`.** Let $p > 0$. For the coordinate $c$ and values $a_1, a_0$: `all`
gives $a_1 a_0$, `ex` gives $1 - (1 - a_1)(1 - a_0)$ and `lin` gives $c a_1 + (1 - c) a_0$, each
reduced mod $p$. -/
def reduceNat (p : ℕ) : ArithOp → ℕ → ℕ → ℕ → ℕ
  | .all _, _, a₁, a₀ => a₁ * a₀ % p
  | .ex _, _, a₁, a₀ => subMod p 1 (subMod p 1 a₁ * subMod p 1 a₀)
  | .lin _, c, a₁, a₀ => (c * a₁ + subMod p 1 c * a₀) % p

theorem natCast_reduceNat (p : ℕ) [NeZero p] (o : ArithOp) (c a₁ a₀ : ℕ) :
    ((reduceNat p o c a₁ a₀ : ℕ) : ZMod p) = o.reduce (c : ZMod p) a₁ a₀ := by
  cases o <;>
    simp only [reduceNat, ArithOp.reduce, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
      natCast_subMod, Nat.cast_one]

/-- **Horner evaluation mod `p`.** For coefficients $c_0, c_1, \dots$ (constant term first),
`hornerNat p [] t = 0` and `hornerNat p (c :: cs) t = (c + t * hornerNat p cs t) % p`. -/
def hornerNat (p : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, t => (c + t * hornerNat p cs t) % p

/-- **Polynomial of a coefficient list.** For coefficients $c_0, c_1, \dots, c_k$ (constant term
first), `coeffPoly [c₀, …, cₖ]` is $\sum_i c_i X^i$: `coeffPoly [] = 0` and
`coeffPoly (c :: cs) = C c + X * coeffPoly cs`. -/
noncomputable def coeffPoly {R : Type*} [Semiring R] : List ℕ → R[X]
  | [] => 0
  | c :: cs => C (c : R) + X * coeffPoly cs

theorem natCast_hornerNat (p : ℕ) [NeZero p] (cs : List ℕ) (t : ℕ) :
    ((hornerNat p cs t : ℕ) : ZMod p) = (coeffPoly cs : (ZMod p)[X]).eval (t : ZMod p) := by
  induction cs with
  | nil => simp [hornerNat, coeffPoly]
  | cons c cs ih =>
    rw [hornerNat, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ih]
    simp [coeffPoly]

theorem coeff_coeffPoly {R : Type*} [Semiring R] :
    ∀ (cs : List ℕ) (j : ℕ), (coeffPoly cs : R[X]).coeff j = ((cs.getD j 0 : ℕ) : R)
  | [], j => by simp [coeffPoly]
  | c :: cs, 0 => by simp [coeffPoly]
  | c :: cs, j + 1 => by simp [coeffPoly, coeff_X_mul, coeff_coeffPoly cs j]

theorem natDegree_coeffPoly_le {R : Type*} [Semiring R] (cs : List ℕ) {d : ℕ}
    (h : cs.length ≤ d + 1) : (coeffPoly cs : R[X]).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_coeffPoly, List.getD_eq_default _ _ (by omega), Nat.cast_zero]

/-- **Coefficient values.** `coeffVals d g` lists the values in `ℕ` of the coefficients of $g$
at $X^0, \dots, X^d$: `(List.range (d + 1)).map fun j => (g.coeff j).val`. -/
noncomputable def coeffVals {p : ℕ} (d : ℕ) (g : (ZMod p)[X]) : List ℕ :=
  (List.range (d + 1)).map fun j => (g.coeff j).val

@[simp]
theorem length_coeffVals {p : ℕ} (d : ℕ) (g : (ZMod p)[X]) : (coeffVals d g).length = d + 1 := by
  simp [coeffVals]

theorem lt_of_mem_coeffVals {p : ℕ} [NeZero p] {d : ℕ} {g : (ZMod p)[X]} {c : ℕ}
    (hc : c ∈ coeffVals d g) : c < p := by
  simp only [coeffVals, List.mem_map, List.mem_range] at hc
  obtain ⟨j, -, rfl⟩ := hc
  exact ZMod.val_lt _

/-- For `p > 0`, a polynomial over `ZMod p` of degree at most `d` is the polynomial of its first
`d + 1` coefficient values. -/
theorem coeffPoly_coeffVals {p : ℕ} [NeZero p] (g : (ZMod p)[X]) {d : ℕ} (hg : g.natDegree ≤ d) :
    (coeffPoly (coeffVals d g) : (ZMod p)[X]) = g := by
  ext j
  rw [coeff_coeffPoly]
  by_cases hj : j < d + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [coeffVals, List.getElem_map, List.getElem_range, ZMod.natCast_zmod_val]
  · have hlen : (coeffVals d g).length ≤ j := by simp; omega
    rw [List.getD_eq_default _ _ hlen, Nat.cast_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

/-! ### The arithmetized formula mod `p` -/

/-- **Point of a value list.** `natPoint p xs` sends the variable $v$ to the residue of
`xs.getD v 0` in `ZMod p`. -/
def natPoint (p : ℕ) (xs : List ℕ) : ℕ → ZMod p := fun v => ((xs.getD v 0 : ℕ) : ZMod p)

/-- **Arithmetized literal mod `p`.** For $p > 0$, the literal $(v, \mathrm{true})$ gives
$x_v \bmod p$ and $(v, \mathrm{false})$ gives $(1 - x_v) \bmod p$, where $x_v$ = `xs.getD v 0`. -/
def litNat (p : ℕ) : ℕ × Bool → List ℕ → ℕ
  | (v, true), xs => xs.getD v 0 % p
  | (v, false), xs => subMod p 1 (xs.getD v 0)

/-- **Clause product mod `p`.** For $p > 0$, `clauseProdNat p C xs` is
$\prod_{\ell \in C} (1 - \ell(x))$ mod $p$, computed from the head: the empty clause gives `1 % p`.
-/
def clauseProdNat (p : ℕ) : CNFClause → List ℕ → ℕ
  | [], _ => 1 % p
  | l :: C, xs => subMod p 1 (litNat p l xs) * clauseProdNat p C xs % p

/-- **Arithmetized clause mod `p`.** For $p > 0$, `clauseNat p C xs` is
$1 - \prod_{\ell \in C} (1 - \ell(x))$ mod $p$. -/
def clauseNat (p : ℕ) (C : CNFClause) (xs : List ℕ) : ℕ := subMod p 1 (clauseProdNat p C xs)

/-- **Arithmetized CNF formula mod `p`.** For $p > 0$, `cnfNat p φ xs` is
$\prod_{C \in \varphi} C(x)$ mod $p$: the empty formula gives `1 % p`. -/
def cnfNat (p : ℕ) : CNF → List ℕ → ℕ
  | [], _ => 1 % p
  | C :: φ, xs => clauseNat p C xs * cnfNat p φ xs % p

variable {p : ℕ} [NeZero p]

theorem natCast_litNat (l : ℕ × Bool) (xs : List ℕ) :
    ((litNat p l xs : ℕ) : ZMod p) = litPoly l (natPoint p xs) := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [litNat, litPoly, natPoint, natCast_subMod]

theorem natCast_clauseProdNat (C : CNFClause) (xs : List ℕ) :
    ((clauseProdNat p C xs : ℕ) : ZMod p) =
      (C.map fun l => 1 - litPoly l (natPoint p xs)).prod := by
  induction C with
  | nil => simp [clauseProdNat]
  | cons l C ih =>
    rw [clauseProdNat, ZMod.natCast_mod, Nat.cast_mul, natCast_subMod, Nat.cast_one,
      natCast_litNat, ih, List.map_cons, List.prod_cons]

theorem natCast_clauseNat (C : CNFClause) (xs : List ℕ) :
    ((clauseNat p C xs : ℕ) : ZMod p) = clausePoly C (natPoint p xs) := by
  rw [clauseNat, natCast_subMod, Nat.cast_one, natCast_clauseProdNat, clausePoly]

theorem natCast_cnfNat (φ : CNF) (xs : List ℕ) :
    ((cnfNat p φ xs : ℕ) : ZMod p) = cnfPoly φ (natPoint p xs) := by
  induction φ with
  | nil => simp [cnfNat, cnfPoly]
  | cons C φ ih =>
    rw [cnfNat, ZMod.natCast_mod, Nat.cast_mul, natCast_clauseNat, ih]
    simp only [cnfPoly, List.map_cons, List.prod_cons]

omit [NeZero p] in
theorem natPoint_set (xs : List ℕ) {v : ℕ} (hv : v < xs.length) (r : ℕ) :
    natPoint p (xs.set v r) = Function.update (natPoint p xs) v (r : ZMod p) := by
  funext w
  by_cases h : w = v
  · subst h
    simp [natPoint, List.getD_eq_getElem?_getD, hv]
  · simp [natPoint, List.getD_eq_getElem?_getD, h, List.getElem?_set_ne (Ne.symm h)]

omit [NeZero p] in
theorem natPoint_replicate_zero (m : ℕ) : natPoint p (List.replicate m 0) = 0 := by
  funext v
  by_cases h : v < m <;> simp [natPoint, List.getD_eq_getElem?_getD, h]

end Cslib.Complexity.TQBFProtocol
