/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.NP.Logic

/-!
# The checks of the Fagin verifier as functions on bit lists

The `NP` verifier for an existential second-order definable class reads the input `x` once and
the unary prefix of the certificate `w` once; its table lookups walk into the rest of `w` and
restore it, so the same table bit may be read several times. This file states what it computes
as functions on bit lists that follow the machine's control flow, and proves that they decide
`faginEncodings`.

* `unaryPrefix w`: the certificate starts with the number `m` of vertices in unary, `m` ones and a
  zero, followed by the relation table.
* `readNat x m`: the first block of `x` (its self-delimiting first component) decodes to `m` under
  Mathlib's binary decoder `decodeNat`, which also accepts non-canonical strings; the result is
  the rest of `x`. It reads the payload least significant bit first, halving `m` at each bit
  (`readNat_eq_some_iff`).
* `readBits r`: the rest is the list encoding of an edge table, each bit `b` as the block
  `[true, b, false]` (`bitDecode_eq_readBits`).
* `spec`: the verifier's answer; `faginEncodings_iff_spec` shows that `x` is in `faginEncodings K`
  exactly when some certificate of polynomially bounded length makes `spec` true (longer
  certificates may also make it true).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP

open MetaMathlibExt.Complexity.KeyTheorems.Fagin MetaMathlibExt.BitstringEncoding

/-! ### The unary prefix of the certificate -/

/-- **Unary prefix.** A bit list starting with $m$ ones and then a zero has unary prefix $m$,
with the bits after that zero as the rest; a bit list with no zero has none. -/
def unaryPrefix : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: r => some (0, r)
  | true :: r => (unaryPrefix r).map fun p => (p.1 + 1, p.2)

theorem unaryPrefix_replicate (m : ℕ) (r : List Bool) :
    unaryPrefix (List.replicate m true ++ false :: r) = some (m, r) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, unaryPrefix, ih]

theorem eq_of_unaryPrefix : ∀ {w r : List Bool} {m : ℕ}, unaryPrefix w = some (m, r) →
    w = List.replicate m true ++ false :: r
  | [], _, _, h => by simp [unaryPrefix] at h
  | false :: w, r, m, h => by
      simp only [unaryPrefix, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | true :: w, r, m, h => by
      simp only [unaryPrefix, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨m', r', h', rfl, rfl⟩ := h
      rw [eq_of_unaryPrefix h']
      simp [List.replicate_succ]

/-! ### The binary number of the first block -/

-- Value of Mathlib's positive binary decoder. The natural number that Mathlib's `decodePosNum`
-- assigns to a bit list read least significant bit first: $1$ for the empty list, $2v$ for a zero
-- followed by a list of value $v$, $1$ for the single bit one, and $2v + 1$ for a one followed by a
-- nonempty list of value $v$.
def dval : List Bool → ℕ
  | [] => 1
  | false :: l => 2 * dval l
  | true :: l => if l = [] then 1 else 2 * dval l + 1

theorem cast_decodePosNum (l : List Bool) :
    ((Computability.decodePosNum l : PosNum) : ℕ) = dval l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b
      · change ((PosNum.bit0 (Computability.decodePosNum l) : PosNum) : ℕ) = 2 * dval l
        rw [PosNum.cast_bit0, ih]; ring
      · by_cases hl : l = []
        · subst hl; rfl
        · change ((ite (l = []) PosNum.one (PosNum.bit1 (Computability.decodePosNum l)) : PosNum) :
            ℕ) = ite (l = []) 1 (2 * dval l + 1)
          rw [ite_eq_right hl, ite_eq_right hl, PosNum.cast_bit1, ih]; ring

theorem decodeNat_eq (l : List Bool) :
    Computability.decodeNat l = if l = [] then 0 else dval l := by
  by_cases hl : l = []
  · subst hl; rfl
  · simp only [Computability.decodeNat, Computability.decodeNum, hl, ite_false]
    rw [← cast_decodePosNum]
    simp

/-- **Reading the binary number after a payload bit.** Having read the payload bit $b$ of the
first block, with the remaining input $x$ and the value $r$ the payload read so far must still
account for: if the next bit is the terminating zero, $b$ was the last payload bit, and $r$ must be
$1$ (if $b$ is one) or $2$ (if $b$ is zero); if the next two bits are a one and a payload bit
$b'$, then $r$ must have parity $b$ and the rest is read with $b'$ and $\lfloor r/2 \rfloor$.
Returns the input after the block, or nothing. -/
def readAfter : Bool → List Bool → ℕ → Option (List Bool)
  | b, false :: rest, r => if r = (if b then 1 else 2) then some rest else none
  | b, true :: b' :: xs, r => if r % 2 = (if b then 1 else 0) then readAfter b' xs (r / 2) else none
  | _, _, _ => none

/-- **Reading the binary number of the first block.** For an input $x$ and a number $r$: if $x$
starts with the terminating zero (an empty payload), the result is the rest of $x$ when $r = 0$ and
nothing otherwise; if $x$ starts with a one and a payload bit $b$, the rest is read by the halving
reader with $b$ and $r$; otherwise there is no result. -/
def readNat : List Bool → ℕ → Option (List Bool)
  | false :: rest, r => if r = 0 then some rest else none
  | true :: b :: xs, r => readAfter b xs r
  | _, _ => none

theorem undelimit_true_eq_some_iff (b : Bool) (xs q rest : List Bool) :
    undelimit (true :: b :: xs) = some (q, rest) ↔
      ∃ p, undelimit xs = some (p, rest) ∧ q = b :: p := by
  rw [undelimit]
  cases undelimit xs with
  | none => simp
  | some p =>
      obtain ⟨p1, p2⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨p1, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨p', ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

theorem readAfter_eq_some_iff : ∀ (b : Bool) (xs : List Bool) (r : ℕ) (rest : List Bool),
    readAfter b xs r = some rest ↔ ∃ p, undelimit xs = some (p, rest) ∧ dval (b :: p) = r
  | b, false :: rest', r, rest => by
      cases b <;> simp [readAfter, undelimit, dval, eq_comm, and_comm]
  | b, true :: b' :: xs, r, rest => by
      rw [readAfter]
      have ih := readAfter_eq_some_iff b' xs (r / 2) rest
      constructor
      · intro h
        by_cases hr : r % 2 = (if b then 1 else 0)
        swap
        · rw [ite_eq_right hr] at h; simp at h
        rw [ite_eq_left hr] at h
        obtain ⟨p, hp, hv⟩ := ih.1 h
        refine ⟨b' :: p, (undelimit_true_eq_some_iff _ _ _ _).2 ⟨p, hp, rfl⟩, ?_⟩
        cases b <;> simp [dval] at hr ⊢ <;> omega
      · rintro ⟨q, hq, hv⟩
        obtain ⟨p, hp, rfl⟩ := (undelimit_true_eq_some_iff _ _ _ _).1 hq
        have hpar : r % 2 = (if b then 1 else 0) := by
          cases b <;> simp [dval] at hv ⊢ <;> omega
        rw [ite_eq_left hpar]
        refine ih.2 ⟨p, hp, ?_⟩
        cases b <;> simp [dval] at hv <;> omega
  | b, [], r, rest => by simp [readAfter, undelimit]
  | b, [true], r, rest => by simp [readAfter, undelimit]

/-- **The first block decodes to $r$.** For bit lists $x$ and $\mathit{rest}$ and a number $r$,
reading the binary number of the first block of $x$ against $r$ returns $\mathit{rest}$ if and only
if $x$ is a self-delimiting block with payload $q$ followed by $\mathit{rest}$, and Mathlib's binary
decoding of natural numbers sends $q$ to $r$. -/
theorem readNat_eq_some_iff (x : List Bool) (r : ℕ) (rest : List Bool) :
    readNat x r = some rest ↔
      ∃ p, undelimit x = some (p, rest) ∧ Computability.decodeNat p = r := by
  match x with
  | [] => simp [readNat, undelimit]
  | false :: rest' => simp [readNat, undelimit, decodeNat_eq, eq_comm, and_comm]
  | [true] => simp [readNat, undelimit]
  | true :: b :: xs =>
      rw [readNat, readAfter_eq_some_iff]
      constructor
      · rintro ⟨p, hp, hv⟩
        exact ⟨b :: p, (undelimit_true_eq_some_iff _ _ _ _).2 ⟨p, hp, rfl⟩,
          by simp [decodeNat_eq, hv]⟩
      · rintro ⟨q, hq, hv⟩
        obtain ⟨p, hp, rfl⟩ := (undelimit_true_eq_some_iff _ _ _ _).1 hq
        exact ⟨p, hp, by simpa [decodeNat_eq] using hv⟩

/-! ### The edge table -/

/-- **Reading an edge table.** A bit list is read as the list of bits $b$ of its blocks
$[\mathrm{true}, b, \mathrm{false}]$; any other shape gives nothing. -/
def readBits : List Bool → Option (List Bool)
  | [] => some []
  | true :: b :: false :: r => (readBits r).map (b :: ·)
  | _ => none

theorem length_of_readBits : ∀ {r t : List Bool}, readBits r = some t → r.length = 3 * t.length
  | [], t, h => by
      simp only [readBits, Option.some.injEq] at h
      subst h; rfl
  | true :: b :: false :: r, t, h => by
      simp only [readBits, Option.map_eq_some_iff] at h
      obtain ⟨t', h', rfl⟩ := h
      simp [length_of_readBits h']; omega
  | false :: _, _, h => by simp [readBits] at h
  | [true], _, h => by simp [readBits] at h
  | [true, _], _, h => by simp [readBits] at h
  | true :: _ :: true :: _, _, h => by simp [readBits] at h

theorem undelimit_true_true (b c : Bool) (ys : List Bool) {q rest : List Bool}
    (h : undelimit (true :: b :: true :: c :: ys) = some (q, rest)) : 2 ≤ q.length := by
  obtain ⟨p, hp, rfl⟩ := (undelimit_true_eq_some_iff _ _ _ _).1 h
  obtain ⟨p', -, rfl⟩ := (undelimit_true_eq_some_iff _ _ _ _).1 hp
  simp

theorem mapM_bitDecode_long {q : List Bool} (hq : 2 ≤ q.length) (l : List (List Bool)) :
    (q :: l).mapM (bitDecode (α := Bool)) = none := by
  match q, hq with
  | _ :: _ :: _, _ => simp [List.mapM_cons, bitDecode]

private theorem aux_bind_eq (fuel : ℕ) :
    ∀ r : List Bool, r.length ≤ fuel →
      (undelimitBlocksAux fuel r).bind (·.mapM (bitDecode (α := Bool))) = readBits r := by
  induction fuel with
  | zero =>
      intro r hr
      rw [Nat.le_zero, List.length_eq_zero_iff] at hr
      subst hr; rfl
  | succ fuel ih =>
      intro r hr
      match r with
      | [] => rfl
      | false :: r' =>
          simp only [undelimitBlocksAux, undelimit, Option.bind_some, readBits]
          cases undelimitBlocksAux fuel r' <;> rfl
      | [true] => rfl
      | [true, b] => rfl
      | true :: b :: false :: r' =>
          simp only [undelimitBlocksAux, undelimit, Option.map_some, Option.bind_some, readBits]
          rw [← ih r' (by simp at hr; omega)]
          cases undelimitBlocksAux fuel r' with
          | none => rfl
          | some l =>
              simp only [Option.map_some, Option.bind_some, List.mapM_cons]
              cases List.mapM (bitDecode (α := Bool)) l <;> rfl
      | [true, b, true] => simp [undelimitBlocksAux, undelimit, readBits]
      | true :: b :: true :: c :: ys =>
          change _ = (none : Option (List Bool))
          simp only [undelimitBlocksAux]
          cases hu : undelimit (true :: b :: true :: c :: ys) with
          | none => rfl
          | some p =>
              obtain ⟨q, rest⟩ := p
              have hq := undelimit_true_true b c ys hu
              simp only [Option.bind_some]
              cases undelimitBlocksAux fuel rest with
              | none => rfl
              | some l => simpa using mapM_bitDecode_long hq l

/-- **Decoding an edge table.** The canonical decoder of lists of booleans agrees with
`readBits`. -/
private theorem bitDecode_eq_readBits (r : List Bool) :
    (bitDecode r : Option (List Bool)) = readBits r :=
  aux_bind_eq r.length r le_rfl

private theorem bitDecode_prod_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (s : List Bool) :
    bitDecode (α := α × β) s = (undelimit s).bind fun pr =>
      (bitDecode (α := α) pr.1).bind fun a => (bitDecode (α := β) pr.2).map fun b => (a, b) := by
  change (match undelimit s with
    | none => none
    | some (block, rest) =>
      match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rcases undelimit s with _ | ⟨block, rest⟩
  · rfl
  · simp only [Option.bind_some]
    rcases bitDecode (α := α) block with _ | a <;> rcases bitDecode (α := β) rest with _ | b <;> rfl

/-- **Decoding a graph.** A bit list $x$ decodes to the graph $(n, t)$ exactly when its first
block decodes to $n$ and the rest is an edge table $t$. -/
theorem bitDecode_pair_eq_some_iff (x : List Bool) (n : ℕ) (t : List Bool) :
    (bitDecode x : Option (ℕ × List Bool)) = some (n, t) ↔
      ∃ rest, readNat x n = some rest ∧ readBits rest = some t := by
  simp only [readNat_eq_some_iff, bitDecode_prod_eq]
  cases hu : undelimit x with
  | none => simp
  | some p =>
      obtain ⟨block, rest⟩ := p
      have hb : (bitDecode block : Option ℕ) = some (Computability.decodeNat block) := rfl
      simp only [Option.bind_some, hb, bitDecode_eq_readBits]
      constructor
      · intro h
        cases hr : readBits rest with
        | none => simp [hr] at h
        | some t' =>
            simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨rest, ⟨block, rfl, rfl⟩, hr⟩
      · rintro ⟨rest', ⟨p', hp', rfl⟩, h⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl⟩ := hp'
        simp [h]

theorem length_le_of_undelimit : ∀ {x p rest : List Bool}, undelimit x = some (p, rest) →
    rest.length + p.length < x.length
  | false :: x, p, rest, h => by
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | true :: b :: x, p, rest, h => by
      simp only [undelimit, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨p', rest', h', rfl, rfl⟩ := h
      have := length_le_of_undelimit h'
      simp; omega
  | [], _, _, h => by simp [undelimit] at h
  | [true], _, _, h => by simp [undelimit] at h

/-! ### The verifier's answer -/

open Classical in
/-- **Answer of the Fagin verifier.** For an existential second-order sentence $(k, \varphi)$,
a boolean $e$ (the answer on the empty graph), a bound $A$ on the length of the relation entries
stored in the table, an input $x$ and a certificate $w$: the verifier reads the unary prefix $m$
of $w$ (the rest $w'$ is the relation table), checks that the first block of $x$ decodes to $m$
and that the rest of $x$ is an edge table $t$ of length $m^2$, and then answers $e$ if $m = 0$, and
otherwise whether $\varphi$ holds in the graph $(m, t)$ with every variable at vertex $0$ and the
relations read off $w'$. -/
noncomputable def spec (k : ℕ) (φ : FaginFO) (e : Bool) (A : ℕ) (x w : List Bool) : Bool :=
  match unaryPrefix w with
  | none => false
  | some (m, w') =>
    match readNat x m with
    | none => false
    | some rest =>
      match readBits rest with
      | none => false
      | some t => decide (t.length = m * m) &&
          if h : 0 < m then
            decide (faginEval ((m, t) : FaginGraph) (fun _ => ⟨0, h⟩)
              (faginBase (m, t) (tableRel (m, t) A k w')) φ)
          else e

/-- **Certificate length bound.** The polynomial $X + 1 + k (A + 1) X^A$, the bound on the
certificate in the equivalence between membership and acceptance by some certificate; it bounds a
sufficient certificate, not every certificate the verifier accepts. -/
noncomputable def certPoly (k A : ℕ) : Polynomial ℕ :=
  Polynomial.X + 1 + Polynomial.C (k * (A + 1)) * Polynomial.X ^ A

/-- **The verifier decides the encodings.** Let $K$ be a class of graphs defined, on graphs $(n, t)$
with $|t| = n^2$, by the existential second-order sentence $(k, \varphi)$ for $n > 0$ and by the
boolean $e$ for $n = 0$. Then a bit string $x$ decodes, under the canonical bitstring decoding of
pairs, to a graph $(n, t) \in K$ with $|t| = n^2$ if and only if some certificate $w$, of length at
most the certificate bound for $k$ and the largest arity in $\varphi$ evaluated at $|x|$, makes the
verifier's check of $(x, w)$ true. The bound is on some certificate: longer ones may also pass the
check. -/
theorem faginEncodings_iff_spec (K : Set FaginGraph) (k : ℕ) (φ : FaginFO) (e : Bool)
    (hK : ∀ G : FaginGraph, G.2.length = G.1 * G.1 →
      (G ∈ K ↔ (if h : 0 < G.1 then faginESOSat G h k φ else e = true)))
    (x : List Bool) :
    faginEncodings K x = true ↔
      ∃ w : List Bool, w.length ≤ (certPoly k (maxArity φ)).eval x.length ∧
        spec k φ e (maxArity φ) x w = true := by
  classical
  set A := maxArity φ
  constructor
  · intro hx
    simp only [faginEncodings, decide_eq_true_eq] at hx
    obtain ⟨⟨n, t⟩, hG, hdec, hlen⟩ := hx
    obtain ⟨rest, hrn, hrb⟩ := (bitDecode_pair_eq_some_iff x n t).1 hdec
    have hmem := (hK _ hlen).1 hG
    have hxlen : rest.length < x.length := by
      obtain ⟨p, hp, -⟩ := (readNat_eq_some_iff x n rest).1 hrn
      have := length_le_of_undelimit hp
      omega
    have hrl := length_of_readBits hrb
    simp only at hlen hmem
    by_cases hn : 0 < n
    · rw [dite_eq_left hn] at hmem
      obtain ⟨w', hw'l, hw'⟩ := exists_table_of_esoSat (n, t) hn k A φ le_rfl hmem
      refine ⟨List.replicate n true ++ false :: w', ?_, ?_⟩
      · have hnx : n ≤ x.length := by
          have : n ≤ n * n := Nat.le_mul_self n
          omega
        simp only [List.length_append, List.length_replicate, List.length_cons, hw'l, certLen,
          certPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
        have := Nat.pow_le_pow_left hnx A
        have := Nat.mul_le_mul_left (k * (A + 1)) this
        omega
      · simp only [spec, unaryPrefix_replicate, hrn, hrb, hlen, decide_true, Bool.true_and,
          dite_eq_left hn, decide_eq_true_eq]
        exact hw'
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [dite_eq_right (lt_irrefl 0)] at hmem
      refine ⟨[false], ?_, ?_⟩
      · simp only [List.length_singleton, certPoly, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
        omega
      · simp [spec, unaryPrefix, hrn, hrb, hlen, hmem]
  · rintro ⟨w, -, hw⟩
    simp only [faginEncodings, decide_eq_true_eq]
    unfold spec at hw
    split at hw
    · simp at hw
    rename_i m w' hpre
    split at hw
    · simp at hw
    rename_i rest hrn
    split at hw
    · simp at hw
    rename_i t hrb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨hlen, hw⟩ := hw
    refine ⟨(m, t), ?_, (bitDecode_pair_eq_some_iff x m t).2 ⟨rest, hrn, hrb⟩, hlen⟩
    refine (hK (m, t) hlen).2 ?_
    by_cases hm : 0 < m
    · rw [dite_eq_left hm] at hw ⊢
      exact esoSat_of_table (m, t) hm k A φ w' (by simpa using hw)
    · rw [dite_eq_right hm] at hw ⊢
      exact hw

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP
