/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Semantics
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-!
# Decidability of Büchi arithmetic

This module proves `Cslib.Logic.BuchiArithmeticWanted.buchi_arithmetic_decidable`: the set of
Gödel codes of sentences of Büchi arithmetic (`0`, `S`, `+` and the relation `V₂`) that are true
in `ℕ` is computable.

The proof follows Büchi's automata method. Numbers are written in binary, least significant bit
first, and a tuple of numbers is read as a word over the alphabet of bit vectors. Every formula
then defines a relation recognized by a finite automaton, built by product, complement and
subset constructions from automata for addition with carry and for `V₂`; the number of states is
bounded by an explicit function of the Gödel code. A pumping argument turns that bound into a
bound on the least witness of an existential quantifier, in terms of the values of the other
variables. Hence the truth of a sentence agrees with an evaluation in which every quantifier
ranges over an explicit finite interval, and that evaluation is primitive recursive in the code.

Sources: J. R. Büchi, "Weak second-order arithmetic and finite automata", Zeitschrift für
mathematische Logik und Grundlagen der Mathematik 6 (1960), 66-92; J. R. Büchi, "On a decision
method in restricted second order arithmetic", Proceedings of the 1960 International Congress on
Logic, Methodology and Philosophy of Science, Stanford University Press, 1962, 1-11.
-/

@[expose] public section

namespace Cslib.Logic.BuchiArithmeticWanted

open FirstOrder FirstOrder.Language

/-- Function symbols of Büchi arithmetic: `0`, `S`, `+`. -/
inductive BuchiFunctions : ℕ → Type
  /-- The constant `0`. -/
  | zero : BuchiFunctions 0
  /-- The successor function `S`. -/
  | succ : BuchiFunctions 1
  /-- Addition. -/
  | add : BuchiFunctions 2

/-- Relation symbols of Büchi arithmetic: `V₂`, the 2-adic valuation relation. -/
inductive BuchiRelations : ℕ → Type
  /-- `V₂(x, y)`: `y` is the largest power of `2` dividing `x`. -/
  | v2 : BuchiRelations 2

/-- The first-order language of Büchi arithmetic: function symbols `0`, `S`, `+` and the
binary relation `V₂`. -/
def BuchiLanguage : FirstOrder.Language where
  Functions := BuchiFunctions
  Relations := BuchiRelations

/-- The standard structure on `ℕ`: `0`, `S`, `+` with their usual meanings, and
`V₂(x, y)` iff `y` is a power of two, `y ∣ x`, and no larger power of two divides `x`
(with `V₂(0, y)` false for all `y`). -/
instance instNat : BuchiLanguage.Structure ℕ where
  funMap f ts := match f with
    | .zero => 0
    | .succ => ts 0 + 1
    | .add => ts 0 + ts 1
  RelMap R ts := match R with
    | .v2 => ∃ k : ℕ, ts 1 = 2 ^ k ∧ ts 1 ∣ ts 0 ∧ ∀ k' : ℕ, ts 0 % 2 ^ (k' + 1) = 0 →
        k' < k

/-- Gödel numbering of Büchi function symbols, via constructor tags. -/
def codeFun {l : ℕ} : BuchiFunctions l → ℕ
  | .zero => 0
  | .succ => 1
  | .add => 2

/-- Gödel numbering of a tuple of codes, via square-shell pairing. -/
def codeTuple : ∀ {l : ℕ}, (Fin l → ℕ) → ℕ
  | 0, _ => 0
  | l + 1, xs => Nat.pair (codeTuple (Fin.init xs)) (xs (Fin.last l))

/-- Gödel numbering of Büchi terms with `n` variables in scope, via square-shell pairing. -/
def codeTerm {n : ℕ} : BuchiLanguage.Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => Nat.pair 1 i.val
  | .func f ts => Nat.pair 2 (Nat.pair (codeFun f) (codeTuple fun i => codeTerm (ts i)))

/-- Gödel numbering of Büchi relation symbols. -/
def codeRel {l : ℕ} : BuchiRelations l → ℕ
  | .v2 => 0

/-- Gödel numbering of Büchi formulas with `n` bound variables in scope, via square-shell
pairing with distinct tags per constructor. The tags make the numbering injective, and
it is primitive-recursive (built from pairing and structural recursion) and computably
decodable by unpairing. -/
def codeFormula {n : ℕ} : BuchiLanguage.BoundedFormula Empty n → ℕ
  | .falsum => 0
  | .equal t₁ t₂ => Nat.pair 1 (Nat.pair (codeTerm t₁) (codeTerm t₂))
  | .rel R ts => Nat.pair 2 (Nat.pair (codeRel R) (codeTuple fun i => codeTerm (ts i)))
  | .imp φ ψ => Nat.pair 3 (Nat.pair (codeFormula φ) (codeFormula ψ))
  | .all φ => Nat.pair 4 (codeFormula φ)

/-- Gödel numbering of Büchi sentences. -/
def codeSentence : BuchiLanguage.Sentence → ℕ := codeFormula

/-! ### Strong recursion on codes -/

/-- Course-of-values recursion: `step` sees the values below `n` through a lookup function that
returns `d` out of range. -/
private def sfix {α σ : Type} (d : σ) (step : α → (ℕ → σ) → ℕ → σ) (a : α) (n : ℕ) : σ :=
  step a (fun i => if _ : i < n then sfix d step a i else d) n
termination_by n

private theorem sfix_eq {α σ : Type} (d : σ) (step : α → (ℕ → σ) → ℕ → σ) (a : α) (n : ℕ) :
    sfix d step a n = step a (fun i => if i < n then sfix d step a i else d) n := by
  rw [sfix]
  simp only [dite_eq_ite]

private theorem lt_pair_right {a b c : ℕ} (ha : 0 < a) (h : c ≤ b) : c < Nat.pair a b :=
  lt_of_le_of_lt (h.trans (Nat.right_le_pair 0 b)) (Nat.pair_lt_pair_left b ha)

private theorem le_pair_right {a b c : ℕ} (h : c ≤ b) : c ≤ Nat.pair a b :=
  h.trans (Nat.right_le_pair a b)

private theorem le_pair_left {a b c : ℕ} (h : c ≤ a) : c ≤ Nat.pair a b :=
  h.trans (Nat.left_le_pair a b)

/-! ### State bounds -/

/-- Step of `kT`. -/
private def kTStep (_ : Unit) (look : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t.unpair.1 = 1 then 3
  else if t.unpair.1 = 2 then
    if t.unpair.2.unpair.1 = 0 then 3
    else if t.unpair.2.unpair.1 = 1 then 2 ^ (look t.unpair.2.unpair.2.unpair.2 * 3)
    else
      2 ^ 2 ^ (look t.unpair.2.unpair.2.unpair.1.unpair.2 * look t.unpair.2.unpair.2.unpair.2 * 3)
  else 1

/-- Bound on the number of states of an automaton for the graph of the term coded by `t`. -/
private def kT (t : ℕ) : ℕ := sfix 1 kTStep () t

/-- Step of `kF`. -/
private def kFStep (_ : Unit) (look : ℕ → ℕ) (c : ℕ) : ℕ :=
  if c.unpair.1 = 1 then 2 ^ 2 ^ (kT c.unpair.2.unpair.1 * kT c.unpair.2.unpair.2 * 3)
  else if c.unpair.1 = 2 then
    2 ^ 2 ^ (kT c.unpair.2.unpair.2.unpair.1.unpair.2 * kT c.unpair.2.unpair.2.unpair.2 * 3)
  else if c.unpair.1 = 3 then look c.unpair.2.unpair.1 * look c.unpair.2.unpair.2
  else if c.unpair.1 = 4 then 2 ^ look c.unpair.2
  else 1

/-- Bound on the number of states of an automaton for the formula coded by `c`. -/
private def kF (c : ℕ) : ℕ := sfix 1 kFStep () c

private theorem kT_var {n : ℕ} (i : Fin n) :
    kT (codeTerm (.var (Sum.inr i) : BuchiLanguage.Term (Empty ⊕ Fin n))) = 3 := by
  rw [kT, sfix_eq]
  simp [kTStep, codeTerm]

private theorem kT_zero {n : ℕ} (ts : Fin 0 → BuchiLanguage.Term (Empty ⊕ Fin n)) :
    kT (codeTerm (.func BuchiFunctions.zero ts)) = 3 := by
  rw [kT, sfix_eq]
  simp [kTStep, codeTerm, codeFun, codeTuple]

private theorem kT_succ {n : ℕ} (ts : Fin 1 → BuchiLanguage.Term (Empty ⊕ Fin n)) :
    kT (codeTerm (.func BuchiFunctions.succ ts)) = 2 ^ (kT (codeTerm (ts 0)) * 3) := by
  rw [kT, sfix_eq]
  have h : codeTerm (ts 0) < Nat.pair 2 (Nat.pair 1 (Nat.pair 0 (codeTerm (ts 0)))) :=
    lt_pair_right (by norm_num) (le_pair_right (le_pair_right le_rfl))
  simp [kTStep, codeTerm, codeFun, codeTuple, h, kT]

private theorem kT_add {n : ℕ} (ts : Fin 2 → BuchiLanguage.Term (Empty ⊕ Fin n)) :
    kT (codeTerm (.func BuchiFunctions.add ts)) =
      2 ^ 2 ^ (kT (codeTerm (ts 0)) * kT (codeTerm (ts 1)) * 3) := by
  rw [kT, sfix_eq]
  have h0 : codeTerm (ts 0) <
      Nat.pair 2 (Nat.pair 2 (Nat.pair (Nat.pair 0 (codeTerm (ts 0))) (codeTerm (ts 1)))) :=
    lt_pair_right (by norm_num) (le_pair_right (le_pair_left (le_pair_right le_rfl)))
  have h1 : codeTerm (ts 1) <
      Nat.pair 2 (Nat.pair 2 (Nat.pair (Nat.pair 0 (codeTerm (ts 0))) (codeTerm (ts 1)))) :=
    lt_pair_right (by norm_num) (le_pair_right (le_pair_right le_rfl))
  simp [kTStep, codeTerm, codeFun, codeTuple, Fin.init, h0, h1, kT]

/-! ### Binary words -/

/-- Value of a list of bits, least significant bit first. -/
private def bval : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bval l

/-- The tuple of numbers read off a word of bit vectors, least significant bit first. -/
private def dec {m : ℕ} (w : List (Fin m → Bool)) (i : Fin m) : ℕ := bval (w.map fun a => a i)

private theorem dec_cons {m : ℕ} (a : Fin m → Bool) (w : List (Fin m → Bool)) :
    dec (a :: w) = fun i => (a i).toNat + 2 * dec w i := rfl

private theorem bval_append (u v : List Bool) : bval (u ++ v) = bval u + 2 ^ u.length * bval v := by
  induction u with
  | nil => simp [bval]
  | cons b u ih => simp only [List.cons_append, bval, ih, List.length_cons, pow_succ]; ring

private theorem bval_lt (u : List Bool) : bval u < 2 ^ u.length := by
  induction u with
  | nil => simp [bval]
  | cons b u ih => cases b <;> simp [bval, pow_succ] <;> omega

private theorem bval_map_false {β : Type} (w : List β) : bval (w.map fun _ => false) = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.map_cons, bval, ih]; rfl

/-- The `L` low bits of `a`, least significant first. -/
private def bitsL : ℕ → ℕ → List Bool
  | _, 0 => []
  | a, L + 1 => decide (a % 2 = 1) :: bitsL (a / 2) L

private theorem decide_toNat (a : ℕ) : (decide (a % 2 = 1)).toNat = a % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

private theorem bval_bitsL (a L : ℕ) : bval (bitsL a L) = a % 2 ^ L := by
  induction L generalizing a with
  | zero => simp [bitsL, bval, Nat.mod_one]
  | succ L ih => rw [bitsL, bval, ih, decide_toNat, pow_succ', Nat.mod_mul]

private theorem length_bitsL (a L : ℕ) : (bitsL a L).length = L := by
  induction L generalizing a with
  | zero => rfl
  | succ L ih => simp [bitsL, ih]

/-- Every number is the value of a word whose first `n` bits are given by a list of length
`n`. -/
private theorem exists_bval (n a : ℕ) :
    ∃ bs z : List Bool, bs.length = n ∧ bval (bs ++ z) = a := by
  induction n generalizing a with
  | zero =>
    refine ⟨[], bitsL a a, rfl, ?_⟩
    rw [List.nil_append, bval_bitsL, Nat.mod_eq_of_lt (Nat.lt_two_pow_self)]
  | succ n ih =>
    obtain ⟨bs, z, hl, hv⟩ := ih (a / 2)
    refine ⟨decide (a % 2 = 1) :: bs, z, by simp [hl], ?_⟩
    rw [List.cons_append, bval, hv, decide_toNat]
    omega

/-- The `L`-bit encoding of a tuple of numbers. -/
private def encL {m : ℕ} : (Fin m → ℕ) → ℕ → List (Fin m → Bool)
  | _, 0 => []
  | v, L + 1 => (fun i => decide (v i % 2 = 1)) :: encL (fun i => v i / 2) L

private theorem encL_map {m : ℕ} (v : Fin m → ℕ) (L : ℕ) (i : Fin m) :
    (encL v L).map (fun a => a i) = bitsL (v i) L := by
  induction L generalizing v with
  | zero => rfl
  | succ L ih => simp [encL, bitsL, ih]

private theorem dec_encL {m : ℕ} (v : Fin m → ℕ) (L : ℕ) :
    dec (encL v L) = fun i => v i % 2 ^ L := by
  funext i
  rw [dec, encL_map, bval_bitsL]

private theorem length_encL {m : ℕ} (v : Fin m → ℕ) (L : ℕ) : (encL v L).length = L := by
  induction L generalizing v with
  | zero => rfl
  | succ L ih => simp [encL, ih]

private theorem encL_add {m : ℕ} (v : Fin m → ℕ) (L n : ℕ) :
    encL v (L + n) = encL v L ++ encL (fun i => v i / 2 ^ L) n := by
  induction L generalizing v with
  | zero => simp [encL]
  | succ L ih =>
    rw [Nat.add_right_comm, encL, ih, encL, List.cons_append]
    congr 3
    funext i
    rw [Nat.div_div_eq_div_mul, pow_succ']

private theorem dec_append {m : ℕ} (u v : List (Fin m → Bool)) :
    dec (u ++ v) = fun i => dec u i + 2 ^ u.length * dec v i := by
  funext i
  simp [dec, List.map_append, bval_append]

/-! ### Automatic relations -/

/-- `P` is recognized by a deterministic automaton with at most `k` states reading tuples of
numbers in binary, least significant bit first. -/
private def Auto (m k : ℕ) (P : (Fin m → ℕ) → Prop) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin m → Bool) σ),
    Fintype.card σ ≤ k ∧ ∀ w, M.eval w ∈ M.accept ↔ P (dec w)

private theorem Auto.congr {m k : ℕ} {P Q : (Fin m → ℕ) → Prop} (h : Auto m k P)
    (hPQ : ∀ v, P v ↔ Q v) : Auto m k Q := by
  obtain ⟨σ, _, M, hc, hM⟩ := h
  exact ⟨σ, _, M, hc, fun w => (hM w).trans (hPQ _)⟩

private theorem Auto.mono {m k k' : ℕ} {P : (Fin m → ℕ) → Prop} (h : Auto m k P) (hk : k ≤ k') :
    Auto m k' P := by
  obtain ⟨σ, _, M, hc, hM⟩ := h
  exact ⟨σ, _, M, hc.trans hk, hM⟩

private theorem Auto.not {m k : ℕ} {P : (Fin m → ℕ) → Prop} (h : Auto m k P) :
    Auto m k fun v => ¬ P v := by
  obtain ⟨σ, _, M, hc, hM⟩ := h
  exact ⟨σ, _, ⟨M.step, M.start, M.acceptᶜ⟩, hc, fun w => not_congr (hM w)⟩

/-- The product of two automata, with a given set of accepting pairs. -/
private def prodDFA {α σ τ : Type} (M : DFA α σ) (N : DFA α τ) (acc : Set (σ × τ)) :
    DFA α (σ × τ) :=
  ⟨fun p a => (M.step p.1 a, N.step p.2 a), (M.start, N.start), acc⟩

private theorem prodDFA_evalFrom {α σ τ : Type} (M : DFA α σ) (N : DFA α τ) (acc : Set (σ × τ))
    (w : List α) (p : σ × τ) :
    (prodDFA M N acc).evalFrom p w = (M.evalFrom p.1 w, N.evalFrom p.2 w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih _

private theorem Auto.imp {m k l : ℕ} {P Q : (Fin m → ℕ) → Prop} (hP : Auto m k P)
    (hQ : Auto m l Q) : Auto m (k * l) fun v => P v → Q v := by
  obtain ⟨σ, _, M, hc, hM⟩ := hP
  obtain ⟨τ, _, N, hd, hN⟩ := hQ
  refine ⟨σ × τ, inferInstance, prodDFA M N {p | p.1 ∈ M.accept → p.2 ∈ N.accept}, ?_,
    fun w => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hc hd
  · change (prodDFA M N _).evalFrom (M.start, N.start) w ∈ _ ↔ _
    rw [prodDFA_evalFrom]
    exact imp_congr (hM w) (hN w)

private theorem Auto.and {m k l : ℕ} {P Q : (Fin m → ℕ) → Prop} (hP : Auto m k P)
    (hQ : Auto m l Q) : Auto m (k * l) fun v => P v ∧ Q v :=
  (hP.imp hQ.not).not.congr fun _ => by simp only [not_imp, not_not]

private theorem Auto.comap {m m' k : ℕ} {P : (Fin m → ℕ) → Prop} (h : Auto m k P)
    (f : (Fin m' → Bool) → Fin m → Bool) (G : (Fin m' → ℕ) → Fin m → ℕ)
    (hG : ∀ w, dec (w.map f) = G (dec w)) : Auto m' k fun v => P (G v) := by
  obtain ⟨σ, _, M, hc, hM⟩ := h
  refine ⟨σ, _, M.comap f, hc, fun w => ?_⟩
  have := hM (w.map f)
  rw [hG] at this
  rw [DFA.eval_comap]
  exact this

/-- Select coordinates, or the constant `0`, from a tuple. -/
private theorem Auto.select {m n k : ℕ} {P : (Fin n → ℕ) → Prop} (h : Auto n k P)
    (s : Fin n → Option (Fin m)) : Auto m k fun v => P fun l => (s l).elim 0 v := by
  refine h.comap (fun a l => (s l).elim false a) _ fun w => ?_
  funext l
  simp only [dec, List.map_map]
  rcases hs : s l with _ | i
  · simpa [Function.comp_def, hs] using bval_map_false w
  · simp [Function.comp_def, hs, dec]

/-! ### Projection -/

/-- Extend a bit vector by a last bit. -/
private def ext {m : ℕ} (c : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool := Fin.snoc c b

private theorem map_last_zip {m : ℕ} (w : List (Fin m → Bool)) (bs : List Bool)
    (h : bs.length = w.length) : (List.zipWith ext w bs).map (fun a => a (Fin.last m)) = bs := by
  induction w generalizing bs with
  | nil => simp_all
  | cons c w ih =>
    rcases bs with _ | ⟨b, bs⟩
    · simp at h
    · simp only [List.zipWith_cons_cons, List.map_cons, ext, Fin.snoc_last]
      rw [ih bs (by simpa using h)]

private theorem map_castSucc_zip {m : ℕ} (w : List (Fin m → Bool)) (bs : List Bool)
    (h : bs.length = w.length) (j : Fin m) :
    (List.zipWith ext w bs).map (fun a => a j.castSucc) = w.map fun a => a j := by
  induction w generalizing bs with
  | nil => simp_all
  | cons c w ih =>
    rcases bs with _ | ⟨b, bs⟩
    · simp at h
    · simp only [List.zipWith_cons_cons, List.map_cons, ext, Fin.snoc_castSucc]
      rw [ih bs (by simpa using h)]

private theorem dec_zip_append {m : ℕ} (w : List (Fin m → Bool)) (bs z : List Bool)
    (h : bs.length = w.length) :
    dec (List.zipWith ext w bs ++ z.map (ext fun _ => false)) =
      Fin.snoc (dec w) (bval (bs ++ z)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [dec, List.map_append, map_last_zip w bs h, List.map_map, Fin.snoc_last]
    have : ((fun a : Fin (m + 1) → Bool => a (Fin.last m)) ∘ ext fun _ => false) = id := by
      funext b
      simp [ext]
    rw [this, List.map_id]
  · simp only [dec, List.map_append, map_castSucc_zip w bs h, List.map_map, Fin.snoc_castSucc,
      bval_append]
    have : ((fun a : Fin (m + 1) → Bool => a j.castSucc) ∘ ext fun _ => false) =
        fun _ => false := by
      funext b
      simp [ext]
    rw [this, bval_map_false]
    simp

/-- Subset construction for the projection along the last coordinate, with padding. -/
private def projDFA {m : ℕ} {σ : Type} (M : DFA (Fin (m + 1) → Bool) σ) :
    DFA (Fin m → Bool) (Set σ) where
  step S c := {q' | ∃ q ∈ S, ∃ b, q' = M.step q (ext c b)}
  start := {M.start}
  accept := {S | ∃ q ∈ S, ∃ z : List Bool, M.evalFrom q (z.map (ext fun _ => false)) ∈ M.accept}

private theorem projDFA_evalFrom {m : ℕ} {σ : Type} (M : DFA (Fin (m + 1) → Bool) σ)
    (w : List (Fin m → Bool)) (S : Set σ) :
    (projDFA M).evalFrom S w =
      {q' | ∃ q ∈ S, ∃ bs : List Bool, bs.length = w.length ∧
        q' = M.evalFrom q (List.zipWith ext w bs)} := by
  induction w generalizing S with
  | nil =>
    ext q'
    simp only [DFA.evalFrom_nil, List.length_nil, List.length_eq_zero_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨q', h, [], rfl, rfl⟩
    · rintro ⟨q, hq, bs, rfl, rfl⟩
      exact hq
  | cons c w ih =>
    rw [DFA.evalFrom_cons, ih]
    ext q'
    simp only [Set.mem_ofPred_eq, List.length_cons]
    constructor
    · rintro ⟨q, ⟨q0, hq0, b, rfl⟩, bs, hbs, rfl⟩
      exact ⟨q0, hq0, b :: bs, by simp [hbs], rfl⟩
    · rintro ⟨q0, hq0, _ | ⟨b, bs⟩, hbs, rfl⟩
      · simp at hbs
      · exact ⟨M.step q0 (ext c b), ⟨q0, hq0, b, rfl⟩, bs, by simpa using hbs, rfl⟩

private theorem Auto.exists {m k : ℕ} {P : (Fin (m + 1) → ℕ) → Prop} (h : Auto (m + 1) k P) :
    Auto m (2 ^ k) fun v => ∃ a, P (Fin.snoc v a) := by
  classical
  obtain ⟨σ, _, M, hc, hM⟩ := h
  refine ⟨Set σ, inferInstance, projDFA M, ?_, fun w => ?_⟩
  · rw [Fintype.card_set]
    exact Nat.pow_le_pow_right (by norm_num) hc
  · change (projDFA M).evalFrom {M.start} w ∈ (projDFA M).accept ↔ _
    rw [projDFA_evalFrom]
    constructor
    · rintro ⟨q', ⟨q, rfl, bs, hbs, rfl⟩, z, hz⟩
      rw [← DFA.evalFrom_of_append] at hz
      have := (hM _).1 hz
      rw [dec_zip_append w bs z hbs] at this
      exact ⟨_, this⟩
    · rintro ⟨a, ha⟩
      obtain ⟨bs, z, hbs, rfl⟩ := exists_bval w.length a
      rw [← dec_zip_append w bs z hbs, ← hM, DFA.eval, DFA.evalFrom_of_append] at ha
      exact ⟨_, ⟨M.start, rfl, bs, hbs, rfl⟩, z, ha⟩

/-! ### Small witnesses -/

private theorem short_word {α σ : Type} [Fintype σ] (M : DFA α σ) (s : σ) (x : List α) :
    ∃ y : List α, M.evalFrom s y = M.evalFrom s x ∧ y.length < Fintype.card σ := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hlt : x.length < Fintype.card σ
    · exact ⟨x, rfl, hlt⟩
    · obtain ⟨q, a, b, c, rfl, -, hb, ha, hbq, hc⟩ :=
        M.evalFrom_split (s := s) (le_of_not_gt hlt) rfl
      have hlen : (a ++ c).length < n := by
        rw [← hn]
        have : b.length ≠ 0 := by simpa using hb
        simp only [List.length_append]
        omega
      obtain ⟨y, hy, hyl⟩ := ih _ hlen (a ++ c) rfl
      refine ⟨y, ?_, hyl⟩
      rw [hy, DFA.evalFrom_of_append, ha, hc, DFA.evalFrom_of_append, DFA.evalFrom_of_append,
        ha, hbq, hc]

private theorem encL_snoc_zero {m : ℕ} (h n : ℕ) :
    encL (Fin.snoc (fun _ : Fin m => 0) h) n = (bitsL h n).map (ext fun _ => false) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [encL, bitsL, List.map_cons, ← ih]
    congr 1
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ext]
    · congr 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- If an automatic relation has a witness for its last coordinate, it has one below an
explicit bound. -/
private theorem Auto.bound {m k : ℕ} {P : (Fin (m + 1) → ℕ) → Prop} (h : Auto (m + 1) k P)
    (v : Fin m → ℕ) (L : ℕ) (hv : ∀ i, v i < 2 ^ L) (a : ℕ) (ha : P (Fin.snoc v a)) :
    ∃ a' < 2 ^ (L + k), P (Fin.snoc v a') := by
  obtain ⟨σ, _, M, hc, hM⟩ := h
  set u : Fin (m + 1) → ℕ := Fin.snoc v a with hu
  have hdec : dec (encL u (L + a)) = u := by
    rw [dec_encL]
    funext i
    refine Nat.mod_eq_of_lt ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [hu, Fin.snoc_last]
      exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simp only [hu, Fin.snoc_castSucc]
      exact (hv j).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hacc := (hM _).2 (hdec ▸ ha)
  have hhigh : (fun i => u i / 2 ^ L) = Fin.snoc (fun _ : Fin m => 0) (a / 2 ^ L) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hu]
    · simp only [hu, Fin.snoc_castSucc]
      exact Nat.div_eq_of_lt (hv j)
  rw [encL_add, hhigh, encL_snoc_zero, DFA.eval, DFA.evalFrom_of_append,
    ← DFA.evalFrom_comap] at hacc
  obtain ⟨z, hz, hzl⟩ := short_word (M.comap (ext fun _ => false))
    (M.evalFrom M.start (encL u L)) (bitsL (a / 2 ^ L) a)
  rw [← hz, DFA.evalFrom_comap, ← DFA.evalFrom_of_append] at hacc
  have hP := (hM _).1 hacc
  refine ⟨a % 2 ^ L + 2 ^ L * bval z, ?_, ?_⟩
  · have h1 := Nat.mod_lt a (Nat.two_pow_pos L)
    have h2 : bval z + 1 ≤ 2 ^ k :=
      (bval_lt z).trans_le (Nat.pow_le_pow_right (by norm_num) (hzl.le.trans hc))
    calc a % 2 ^ L + 2 ^ L * bval z < 2 ^ L * (bval z + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ 2 ^ L * 2 ^ k := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (L + k) := (pow_add 2 L k).symm
  · convert hP using 1
    rw [dec_append, dec_encL, length_encL]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, hu]
      congr 2
      simp only [dec, List.map_map]
      have : ((fun a : Fin (m + 1) → Bool => a (Fin.last m)) ∘ ext fun _ => false) = id := by
        funext b
        simp [ext]
      rw [this, List.map_id]
    · simp only [Fin.snoc_castSucc, hu, Nat.mod_eq_of_lt (hv j)]
      have : dec (z.map (ext fun _ => false)) j.castSucc = 0 := by
        simp only [dec, List.map_map]
        have : ((fun a : Fin (m + 1) → Bool => a j.castSucc) ∘ ext fun _ => false) =
            fun _ => false := by
          funext b
          simp [ext]
        rw [this, bval_map_false]
      rw [this, Nat.mul_zero, Nat.add_zero]

/-! ### Basic automata -/

/-- Binary addition with carry: accepts `(x, y, z)` with `z = x + y + c`. -/
private def carryDFA (c0 : Bool) : DFA (Fin 3 → Bool) (Option Bool) where
  step q a := q.bind fun c =>
    if (a 2).toNat = ((a 0).toNat + (a 1).toNat + c.toNat) % 2 then
      some (decide (2 ≤ (a 0).toNat + (a 1).toNat + c.toNat))
    else none
  start := some c0
  accept := {some false}

private theorem carryDFA_none (c0 : Bool) (w : List (Fin 3 → Bool)) :
    (carryDFA c0).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem carryDFA_step (c0 c : Bool) (a : Fin 3 → Bool) :
    (carryDFA c0).step (some c) a =
      if (a 2).toNat = ((a 0).toNat + (a 1).toNat + c.toNat) % 2 then
        some (decide (2 ≤ (a 0).toNat + (a 1).toNat + c.toNat))
      else none := rfl

private theorem carryDFA_evalFrom (c0 : Bool) (w : List (Fin 3 → Bool)) (c : Bool) :
    (carryDFA c0).evalFrom (some c) w = some false ↔ dec w 2 = dec w 0 + dec w 1 + c.toNat := by
  induction w generalizing c with
  | nil => cases c <;> simp [dec, bval]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, dec_cons]
    simp only
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases c <;>
      simp [carryDFA_step, h0, h1, h2, ih, carryDFA_none] <;> omega

private theorem auto_carry (c0 : Bool) :
    Auto 3 3 fun u => u 2 = u 0 + u 1 + c0.toNat :=
  ⟨Option Bool, inferInstance, carryDFA c0, by simp,
    fun w => (Set.mem_singleton_iff).trans (carryDFA_evalFrom c0 w c0)⟩

/-- `V₂(x, y)`: `y` is the largest power of two dividing `x`. -/
private def V2 (x y : ℕ) : Prop := ∃ k, y = 2 ^ k ∧ 2 ^ k ∣ x ∧ ¬ 2 ^ (k + 1) ∣ x

private theorem v2_even_even (x y : ℕ) : V2 (2 * x) (2 * y) ↔ V2 x y := by
  constructor
  · rintro ⟨_ | k, hk, h1, h2⟩
    · rw [pow_zero] at hk
      omega
    · refine ⟨k, ?_, ?_, ?_⟩
      · rw [pow_succ'] at hk
        omega
      · rw [pow_succ'] at h1
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
      · intro h
        apply h2
        rw [pow_succ' 2 (k + 1)]
        exact Nat.mul_dvd_mul_left 2 h
  · rintro ⟨k, rfl, h1, h2⟩
    refine ⟨k + 1, by rw [pow_succ'], ?_, ?_⟩
    · rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 h1
    · intro h
      apply h2
      rw [pow_succ' 2 (k + 1)] at h
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h

private theorem two_dvd_of_pow {k x : ℕ} (hk : k ≠ 0) (h : 2 ^ k ∣ x) : 2 ∣ x :=
  (dvd_pow_self 2 hk).trans h

private theorem v2_odd_odd (x y : ℕ) : V2 (1 + 2 * x) (1 + 2 * y) ↔ y = 0 := by
  constructor
  · rintro ⟨k, hk, h1, -⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [pow_zero] at hk
      omega
    · have := two_dvd_of_pow hpos.ne' h1
      omega
  · rintro rfl
    refine ⟨0, by simp, by simp, ?_⟩
    simp only [zero_add, pow_one]
    omega

private theorem v2_odd_even (x y : ℕ) : ¬ V2 (1 + 2 * x) (2 * y) := by
  rintro ⟨k, hk, h1, -⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [pow_zero] at hk
    omega
  · have := two_dvd_of_pow hpos.ne' h1
    omega

private theorem v2_even_odd (x y : ℕ) : ¬ V2 (2 * x) (1 + 2 * y) := by
  rintro ⟨k, hk, -, h2⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp at h2
  · have := two_dvd_of_pow hpos.ne' (dvd_of_eq hk.symm)
    omega

/-- The automaton for `V₂`: states `some false` (before the lowest one of `x`), `some true`
(after it) and `none` (reject). -/
private def v2DFA : DFA (Fin 2 → Bool) (Option Bool) where
  step q a := q.bind fun after =>
    if after then (if a 1 then none else some true)
    else if a 0 = a 1 then some (a 0) else none
  start := some false
  accept := {some true}

private theorem v2DFA_none (w : List (Fin 2 → Bool)) : v2DFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem v2DFA_step_after (a : Fin 2 → Bool) :
    v2DFA.step (some true) a = if a 1 then none else some true := rfl

private theorem v2DFA_step_before (a : Fin 2 → Bool) :
    v2DFA.step (some false) a = if a 0 = a 1 then some (a 0) else none := rfl

private theorem v2DFA_after (w : List (Fin 2 → Bool)) :
    v2DFA.evalFrom (some true) w = some true ↔ dec w 1 = 0 := by
  induction w with
  | nil => simp [dec, bval]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, dec_cons]
    simp only
    cases h1 : a 1 <;> simp [v2DFA_step_after, h1, ih, v2DFA_none]

private theorem v2DFA_before (w : List (Fin 2 → Bool)) :
    v2DFA.evalFrom (some false) w = some true ↔ V2 (dec w 0) (dec w 1) := by
  induction w with
  | nil =>
    constructor
    · intro h
      simp at h
    · rintro ⟨k, hk, -⟩
      exact absurd (hk.symm.trans (by simp [dec, bval])) (Nat.two_pow_pos k).ne'
  | cons a w ih =>
    rw [DFA.evalFrom_cons, dec_cons]
    simp only
    cases h0 : a 0 <;> cases h1 : a 1
    · simpa [v2DFA_step_before, h0, h1, v2_even_even] using ih
    · simpa [v2DFA_step_before, h0, h1, v2DFA_none] using v2_even_odd _ _
    · simpa [v2DFA_step_before, h0, h1, v2DFA_none] using v2_odd_even _ _
    · simp [v2DFA_step_before, h0, h1, v2DFA_after, v2_odd_odd]

private theorem auto_v2 : Auto 2 3 fun u => V2 (u 0) (u 1) :=
  ⟨Option Bool, inferInstance, v2DFA, by simp,
    fun w => (Set.mem_singleton_iff).trans (v2DFA_before w)⟩

private theorem auto_eq {m : ℕ} (i j : Fin m) : Auto m 3 fun v => v i = v j :=
  ((auto_carry false).select ![some j, none, some i]).congr fun v => by simp

private theorem auto_zero {m : ℕ} (i : Fin m) : Auto m 3 fun v => v i = 0 :=
  ((auto_carry false).select ![some i, some i, some i]).congr fun v => by simp

private theorem auto_succ {m : ℕ} (i j : Fin m) : Auto m 3 fun v => v j = v i + 1 :=
  ((auto_carry true).select ![some i, none, some j]).congr fun v => by simp

private theorem auto_add {m : ℕ} (i j l : Fin m) : Auto m 3 fun v => v l = v i + v j :=
  ((auto_carry false).select ![some i, some j, some l]).congr fun v => by simp

private theorem auto_v2' {m : ℕ} (i j : Fin m) : Auto m 3 fun v => V2 (v i) (v j) :=
  (auto_v2.select ![some i, some j]).congr fun v => by simp

/-! ### Automata for terms and formulas -/

private theorem funMap_zero (xs : Fin 0 → ℕ) :
    Structure.funMap (L := BuchiLanguage) (BuchiFunctions.zero : BuchiLanguage.Functions 0) xs =
      0 := rfl

private theorem funMap_succ (xs : Fin 1 → ℕ) :
    Structure.funMap (L := BuchiLanguage) (BuchiFunctions.succ : BuchiLanguage.Functions 1) xs =
      xs 0 + 1 := rfl

private theorem funMap_add (xs : Fin 2 → ℕ) :
    Structure.funMap (L := BuchiLanguage) (BuchiFunctions.add : BuchiLanguage.Functions 2) xs =
      xs 0 + xs 1 := rfl

private theorem relMap_v2 (xs : Fin 2 → ℕ) :
    Structure.RelMap (L := BuchiLanguage) (BuchiRelations.v2 : BuchiLanguage.Relations 2) xs ↔
      V2 (xs 0) (xs 1) := by
  change (∃ k : ℕ, xs 1 = 2 ^ k ∧ xs 1 ∣ xs 0 ∧ ∀ k' : ℕ, xs 0 % 2 ^ (k' + 1) = 0 → k' < k) ↔ _
  constructor
  · rintro ⟨k, hk, hd, hmax⟩
    refine ⟨k, hk, by rw [← hk]; exact hd, fun h => ?_⟩
    exact lt_irrefl k (hmax k (Nat.mod_eq_zero_of_dvd h))
  · rintro ⟨k, hk, hd, hnd⟩
    refine ⟨k, hk, by rw [hk]; exact hd, fun k' hk' => ?_⟩
    by_contra hlt
    exact hnd ((pow_dvd_pow 2 (by omega)).trans (Nat.dvd_of_mod_eq_zero hk'))

private theorem term_auto {n : ℕ} (t : BuchiLanguage.Term (Empty ⊕ Fin n)) (m : ℕ)
    (g : Fin n → Fin m) (o : Fin m) :
    Auto m (kT (codeTerm t)) fun v => v o = t.realize (Sum.elim default (v ∘ g)) := by
  induction t generalizing m with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rw [kT_var]
      exact (auto_eq o (g i)).congr fun v => by simp
  | func f ts ih =>
    cases f with
    | zero =>
      rw [kT_zero]
      exact (auto_zero o).congr fun v => Iff.rfl
    | succ =>
      rw [kT_succ]
      have A := ih 0 (m + 1) (Fin.castSucc ∘ g) (Fin.last m)
      have B := auto_succ (Fin.last m) o.castSucc
      refine (A.and B).exists.congr fun v => ?_
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_def, exists_eq_left]
      exact Iff.rfl
    | add =>
      rw [kT_add]
      have A := ih 0 (m + 2) (Fin.castSucc ∘ Fin.castSucc ∘ g) (Fin.last m).castSucc
      have B := ih 1 (m + 2) (Fin.castSucc ∘ Fin.castSucc ∘ g) (Fin.last (m + 1))
      have C := auto_add (Fin.last m).castSucc (Fin.last (m + 1)) o.castSucc.castSucc
      refine ((A.and B).and C).exists.exists.congr fun v => ?_
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.default_def, Nat.default_eq_zero,
        Function.comp_def, Fin.isValue, ↓existsAndEq, and_true, exists_eq_left]
      exact Iff.rfl

private theorem kF_falsum {n : ℕ} :
    kF (codeFormula (.falsum : BuchiLanguage.BoundedFormula Empty n)) = 1 := by
  rw [kF, sfix_eq]
  simp [kFStep, codeFormula]

private theorem kF_equal {n : ℕ} (t₁ t₂ : BuchiLanguage.Term (Empty ⊕ Fin n)) :
    kF (codeFormula (.equal t₁ t₂ : BuchiLanguage.BoundedFormula Empty n)) =
      2 ^ 2 ^ (kT (codeTerm t₁) * kT (codeTerm t₂) * 3) := by
  rw [kF, sfix_eq]
  simp [kFStep, codeFormula]

private theorem kF_rel {n : ℕ} (ts : Fin 2 → BuchiLanguage.Term (Empty ⊕ Fin n)) :
    kF (codeFormula (.rel (BuchiRelations.v2 : BuchiLanguage.Relations 2) ts :
      BuchiLanguage.BoundedFormula Empty n)) =
      2 ^ 2 ^ (kT (codeTerm (ts 0)) * kT (codeTerm (ts 1)) * 3) := by
  rw [kF, sfix_eq]
  simp [kFStep, codeFormula, codeRel, codeTuple, Fin.init]

private theorem kF_imp {n : ℕ} (φ ψ : BuchiLanguage.BoundedFormula Empty n) :
    kF (codeFormula (φ.imp ψ)) = kF (codeFormula φ) * kF (codeFormula ψ) := by
  rw [kF, sfix_eq]
  have h1 : codeFormula φ < Nat.pair 3 (Nat.pair (codeFormula φ) (codeFormula ψ)) :=
    lt_pair_right (by norm_num) (le_pair_left le_rfl)
  have h2 : codeFormula ψ < Nat.pair 3 (Nat.pair (codeFormula φ) (codeFormula ψ)) :=
    lt_pair_right (by norm_num) (le_pair_right le_rfl)
  simp [kFStep, codeFormula, h1, h2, kF]

private theorem kF_all {n : ℕ} (φ : BuchiLanguage.BoundedFormula Empty (n + 1)) :
    kF (codeFormula φ.all) = 2 ^ kF (codeFormula φ) := by
  rw [kF, sfix_eq]
  have h : codeFormula φ < Nat.pair 4 (codeFormula φ) := lt_pair_right (by norm_num) le_rfl
  simp [kFStep, codeFormula, h, kF]

private theorem formula_auto {m : ℕ} (φ : BuchiLanguage.BoundedFormula Empty m) :
    Auto m (kF (codeFormula φ)) fun v => φ.Realize default v := by
  induction φ with
  | falsum =>
    rw [kF_falsum]
    exact ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, by simp,
      fun w => ⟨fun h => h.elim, fun h => h.elim⟩⟩
  | @equal n t₁ t₂ =>
    rw [kF_equal]
    have A := term_auto t₁ (n + 2) (Fin.castSucc ∘ Fin.castSucc) (Fin.last n).castSucc
    have B := term_auto t₂ (n + 2) (Fin.castSucc ∘ Fin.castSucc) (Fin.last (n + 1))
    have C := auto_eq (Fin.last n).castSucc (Fin.last (n + 1))
    refine ((A.and B).and C).exists.exists.congr fun v => ?_
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.default_def, Nat.default_eq_zero,
      Function.comp_def, exists_eq_right', exists_eq_left]
    exact Iff.rfl
  | @rel n l R ts =>
    cases R
    rw [kF_rel]
    have A := term_auto (ts 0) (n + 2) (Fin.castSucc ∘ Fin.castSucc) (Fin.last n).castSucc
    have B := term_auto (ts 1) (n + 2) (Fin.castSucc ∘ Fin.castSucc) (Fin.last (n + 1))
    have C := auto_v2' (Fin.last n).castSucc (Fin.last (n + 1))
    refine ((A.and B).and C).exists.exists.congr fun v => ?_
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.default_def, Nat.default_eq_zero,
      Function.comp_def, Fin.isValue, ↓existsAndEq, and_true, exists_eq_left]
    exact (relMap_v2 fun i => (ts i).realize (Sum.elim default v)).symm
  | imp φ ψ ihφ ihψ =>
    rw [kF_imp]
    exact (ihφ.imp ihψ).congr fun v => Iff.rfl
  | all θ ih =>
    rw [kF_all]
    exact ih.not.exists.not.congr fun v => by simp

/-! ### Evaluation of codes -/

private theorem realize_zero {n : ℕ} (ts : Fin 0 → BuchiLanguage.Term (Empty ⊕ Fin n))
    (v : Empty ⊕ Fin n → ℕ) :
    (Term.func (BuchiFunctions.zero : BuchiLanguage.Functions 0) ts).realize v = 0 := rfl

private theorem realize_succ {n : ℕ} (ts : Fin 1 → BuchiLanguage.Term (Empty ⊕ Fin n))
    (v : Empty ⊕ Fin n → ℕ) :
    (Term.func (BuchiFunctions.succ : BuchiLanguage.Functions 1) ts).realize v =
      (ts 0).realize v + 1 := rfl

private theorem realize_add {n : ℕ} (ts : Fin 2 → BuchiLanguage.Term (Empty ⊕ Fin n))
    (v : Empty ⊕ Fin n → ℕ) :
    (Term.func (BuchiFunctions.add : BuchiLanguage.Functions 2) ts).realize v =
      (ts 0).realize v + (ts 1).realize v := rfl

/-- Step of `evalT`. -/
private def evalTStep (env : List ℕ) (look : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t.unpair.1 = 1 then env.getD t.unpair.2 0
  else if t.unpair.1 = 2 then
    if t.unpair.2.unpair.1 = 0 then 0
    else if t.unpair.2.unpair.1 = 1 then look t.unpair.2.unpair.2.unpair.2 + 1
    else look t.unpair.2.unpair.2.unpair.1.unpair.2 + look t.unpair.2.unpair.2.unpair.2
  else 0

/-- Value of the term coded by `t` when the variable `i` takes the value `env.getD i 0`. -/
private def evalT (env : List ℕ) (t : ℕ) : ℕ := sfix 0 evalTStep env t

private theorem evalT_unfold (env : List ℕ) (t : ℕ) :
    evalT env t = evalTStep env (fun i => if i < t then evalT env i else 0) t :=
  sfix_eq _ _ _ _

private theorem evalT_eq {n : ℕ} (env : List ℕ) (t : BuchiLanguage.Term (Empty ⊕ Fin n)) :
    evalT env (codeTerm t) = t.realize (Sum.elim default fun i : Fin n => env.getD i 0) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rw [evalT_unfold]
      simp [evalTStep, codeTerm]
  | func f ts ih =>
    cases f with
    | zero =>
      rw [evalT_unfold]
      simp [evalTStep, codeTerm, codeFun, codeTuple, realize_zero]
    | succ =>
      rw [evalT_unfold]
      have h : codeTerm (ts 0) < Nat.pair 2 (Nat.pair 1 (Nat.pair 0 (codeTerm (ts 0)))) :=
        lt_pair_right (by norm_num) (le_pair_right (le_pair_right le_rfl))
      simp [evalTStep, codeTerm, codeFun, codeTuple, h, ih 0, realize_succ]
    | add =>
      rw [evalT_unfold]
      have h0 : codeTerm (ts 0) <
          Nat.pair 2 (Nat.pair 2 (Nat.pair (Nat.pair 0 (codeTerm (ts 0))) (codeTerm (ts 1)))) :=
        lt_pair_right (by norm_num) (le_pair_right (le_pair_left (le_pair_right le_rfl)))
      have h1 : codeTerm (ts 1) <
          Nat.pair 2 (Nat.pair 2 (Nat.pair (Nat.pair 0 (codeTerm (ts 0))) (codeTerm (ts 1)))) :=
        lt_pair_right (by norm_num) (le_pair_right (le_pair_right le_rfl))
      simp [evalTStep, codeTerm, codeFun, codeTuple, Fin.init, h0, h1, ih 0, ih 1, realize_add]

/-- Decision of `V₂` by bounded search. -/
private def v2b (x y : ℕ) : Bool :=
  (List.range (y + 1)).any fun k =>
    decide (y = 2 ^ k) && decide (x % 2 ^ k = 0) && !decide (x % 2 ^ (k + 1) = 0)

private theorem v2b_iff (x y : ℕ) : v2b x y = true ↔ V2 x y := by
  simp only [v2b, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, V2, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨k, -, ⟨hk, h1⟩, h2⟩
    exact ⟨k, hk, h1, h2⟩
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨k, ?_, ⟨hk, h1⟩, h2⟩
    rw [hk]
    exact Nat.lt_succ_of_lt Nat.lt_two_pow_self

/-- Bound on the quantifier at depth `s`. -/
private def lvl (K s : ℕ) : ℕ := (fun t => 2 ^ (t + K))^[s] 0

private theorem lvl_succ (K s : ℕ) : lvl K (s + 1) = 2 ^ (lvl K s + K) :=
  Function.iterate_succ_apply' _ _ _

private theorem lvl_mono (K : ℕ) : Monotone (lvl K) := by
  refine monotone_nat_of_le_succ fun s => ?_
  rw [lvl_succ]
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Bound on the codes of lists of length `j` with entries below `V`. -/
private def ebound (V j : ℕ) : ℕ := (fun b => Nat.pair V b + 1)^[j] 1

private theorem ebound_succ (V j : ℕ) : ebound V (j + 1) = Nat.pair V (ebound V j) + 1 :=
  Function.iterate_succ_apply' _ _ _

private theorem ebound_mono (V : ℕ) : Monotone (ebound V) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rw [ebound_succ]
  exact (Nat.right_le_pair _ _).trans (Nat.le_succ _)

private theorem encode_lt_ebound (V : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < V) :
    Encodable.encode l < ebound V l.length := by
  induction l with
  | nil => simp [ebound]
  | cons a l ih =>
    rw [Encodable.encode_list_cons, List.length_cons, ebound_succ, Encodable.encode_nat]
    have ha : a < V := hl a List.mem_cons_self
    have hl' := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
    have := (Nat.pair_lt_pair_left (Encodable.encode l) ha).trans
      (Nat.pair_lt_pair_right V hl')
    omega

/-- The body of one evaluation step at formula code `c` and environment `env` with code `e`. -/
private def evalBody (K B : ℕ) (look : ℕ → Bool) (c e : ℕ) (env : List ℕ) : Bool :=
  if c.unpair.1 = 1 then decide (evalT env c.unpair.2.unpair.1 = evalT env c.unpair.2.unpair.2)
  else if c.unpair.1 = 2 then
    v2b (evalT env c.unpair.2.unpair.2.unpair.1.unpair.2) (evalT env c.unpair.2.unpair.2.unpair.2)
  else if c.unpair.1 = 3 then
    !look (c.unpair.2.unpair.1 * B + e) || look (c.unpair.2.unpair.2 * B + e)
  else if c.unpair.1 = 4 then
    (List.range (lvl K (env.length + 1))).all fun x =>
      look (c.unpair.2 * B + Encodable.encode (env ++ [x]))
  else false

/-- Step of `evalB`: the index `N` packs a formula code and an environment code. -/
private def evalBStep (p : ℕ × ℕ) (look : ℕ → Bool) (N : ℕ) : Bool :=
  evalBody p.1 p.2 look (N / p.2) (N % p.2)
    ((Encodable.decode (N % p.2) : Option (List ℕ)).getD [])

/-- `evalB (K, B) (c * B + encode env)` is the bounded computation at this packed address.
Semantic correctness for a well-formed formula requires the size, state and environment bounds
of `evalB_correct`, including space for all extended environments. -/
private def evalB (p : ℕ × ℕ) (N : ℕ) : Bool := sfix false evalBStep p N

private theorem divmod {c e B : ℕ} (h : e < B) : (c * B + e) / B = c ∧ (c * B + e) % B = e := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

private theorem evalB_unfold (K B c : ℕ) (env : List ℕ) (he : Encodable.encode env < B) :
    evalB (K, B) (c * B + Encodable.encode env) =
      evalBody K B (fun i => if i < c * B + Encodable.encode env then evalB (K, B) i else false)
        c (Encodable.encode env) env := by
  rw [evalB, sfix_eq, evalBStep]
  simp only [(divmod he).1, (divmod he).2, Encodable.encodek, Option.getD_some]
  rfl

private theorem getD_snoc {s : ℕ} (env : List ℕ) (h : env.length = s) (x : ℕ) :
    (fun i : Fin (s + 1) => (env ++ [x]).getD i 0) =
      Fin.snoc (fun i : Fin s => env.getD i 0) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last, Fin.val_last]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [h]
  · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]

private theorem kF_pos (c : ℕ) : 1 ≤ kF c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rw [kF, sfix_eq]
    unfold kFStep
    beta_reduce
    split_ifs <;> first
      | exact Nat.one_le_two_pow
      | exact le_rfl
      | (apply Nat.mul_pos <;> first | exact ih _ ‹_› | exact Nat.one_pos)

private theorem evalB_correct (K B R : ℕ)
    (hB : ∀ l : List ℕ, l.length ≤ R → (∀ x ∈ l, x < lvl K R) → Encodable.encode l < B) :
    ∀ {s : ℕ} (φ : BuchiLanguage.BoundedFormula Empty s) (env : List ℕ), env.length = s →
      (∀ x ∈ env, x < lvl K s) → s + codeFormula φ ≤ R → kF (codeFormula φ) ≤ K →
      (evalB (K, B) (codeFormula φ * B + Encodable.encode env) = true ↔
        φ.Realize default fun i => env.getD i 0) := by
  intro s φ
  induction φ with
  | falsum =>
    intro env hlen hval hR _
    have he := hB env (by omega) fun x hx => (hval x hx).trans_le (lvl_mono K (by omega))
    rw [evalB_unfold K B _ env he]
    refine iff_of_false ?_ fun h => h
    simp [evalBody, codeFormula]
  | @equal n t₁ t₂ =>
    intro env hlen hval hR _
    have he := hB env (by omega) fun x hx => (hval x hx).trans_le (lvl_mono K (by omega))
    rw [evalB_unfold K B _ env he]
    simp only [evalBody, codeFormula, Nat.unpair_pair, ↓reduceIte, decide_eq_true_eq, evalT_eq]
    exact Iff.rfl
  | @rel n l R ts =>
    intro env hlen hval hR _
    cases R
    have he := hB env (by omega) fun x hx => (hval x hx).trans_le (lvl_mono K (by omega))
    rw [evalB_unfold K B _ env he]
    simp only [evalBody, codeFormula, codeRel, codeTuple, Fin.init, Nat.unpair_pair, evalT_eq]
    simp only [OfNat.ofNat_ne_one, ↓reduceIte, v2b_iff]
    exact (relMap_v2 fun i => (ts i).realize (Sum.elim default fun i : Fin n => env.getD i 0)).symm
  | @imp n φ ψ ihφ ihψ =>
    intro env hlen hval hR hK
    have he := hB env (by omega) fun x hx => (hval x hx).trans_le (lvl_mono K (by omega))
    have hB0 : 0 < B := (Nat.zero_le _).trans_lt he
    have h1 : codeFormula φ < Nat.pair 3 (Nat.pair (codeFormula φ) (codeFormula ψ)) :=
      lt_pair_right (by norm_num) (le_pair_left le_rfl)
    have h2 : codeFormula ψ < Nat.pair 3 (Nat.pair (codeFormula φ) (codeFormula ψ)) :=
      lt_pair_right (by norm_num) (le_pair_right le_rfl)
    have l1 := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h1 hB0) (Encodable.encode env)
    have l2 := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h2 hB0) (Encodable.encode env)
    rw [kF_imp] at hK
    change n + Nat.pair 3 (Nat.pair (codeFormula φ) (codeFormula ψ)) ≤ R at hR
    have hK1 : kF (codeFormula φ) ≤ K := (Nat.le_mul_of_pos_right _ (kF_pos _)).trans hK
    have hK2 : kF (codeFormula ψ) ≤ K := (Nat.le_mul_of_pos_left _ (kF_pos _)).trans hK
    rw [evalB_unfold K B _ env he]
    simp only [evalBody, codeFormula, Nat.unpair_pair, l1, l2, ↓reduceIte]
    simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte,
      Bool.or_eq_true, Bool.not_eq_true', BoundedFormula.realize_imp]
    rw [← ihφ env hlen hval (by omega) hK1, ← ihψ env hlen hval (by omega) hK2]
    cases evalB (K, B) (codeFormula φ * B + Encodable.encode env) <;> simp
  | @all n θ ih =>
    intro env hlen hval hR hK
    have he := hB env (by omega) fun x hx => (hval x hx).trans_le (lvl_mono K (by omega))
    have h : codeFormula θ < Nat.pair 4 (codeFormula θ) := lt_pair_right (by norm_num) le_rfl
    change n + Nat.pair 4 (codeFormula θ) ≤ R at hR
    rw [kF_all] at hK
    have hK' : kF (codeFormula θ) ≤ K := (Nat.lt_two_pow_self).le.trans hK
    have hlt : ∀ x, x < lvl K (n + 1) →
        codeFormula θ * B + Encodable.encode (env ++ [x]) <
          Nat.pair 4 (codeFormula θ) * B + Encodable.encode env := by
      intro x hx
      have hx' := hB (env ++ [x]) (by simp; omega) fun y hy => by
        rcases List.mem_append.1 hy with hy | hy
        · exact (hval y hy).trans_le (lvl_mono K (by omega))
        · rw [List.mem_singleton.1 hy]
          exact hx.trans_le (lvl_mono K (by omega))
      calc codeFormula θ * B + Encodable.encode (env ++ [x])
          < codeFormula θ * B + B := by omega
        _ = (codeFormula θ + 1) * B := by ring
        _ ≤ Nat.pair 4 (codeFormula θ) * B := Nat.mul_le_mul_right _ h
        _ ≤ _ := Nat.le_add_right _ _
    have hih : ∀ x, x < lvl K (n + 1) →
        (evalB (K, B) (codeFormula θ * B + Encodable.encode (env ++ [x])) = true ↔
          θ.Realize default (Fin.snoc (fun i : Fin n => env.getD i 0) x)) := by
      intro x hx
      rw [← getD_snoc env hlen x]
      refine ih (env ++ [x]) (by simp [hlen]) (fun y hy => ?_) (by omega) hK'
      rcases List.mem_append.1 hy with hy | hy
      · exact (hval y hy).trans_le (lvl_mono K (by omega))
      · rw [List.mem_singleton.1 hy]
        exact hx
    rw [evalB_unfold K B _ env he]
    simp only [evalBody, codeFormula, Nat.unpair_pair, hlen]
    simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte,
      List.all_eq_true, List.mem_range, BoundedFormula.realize_all]
    constructor
    · intro hall a
      by_contra hna
      have hA := (formula_auto θ).not.mono hK'
      have hv : ∀ i : Fin n, env.getD i 0 < 2 ^ lvl K n := fun i => by
        have hi : (i : ℕ) < env.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact (hval _ (List.getElem_mem hi)).trans Nat.lt_two_pow_self
      obtain ⟨a', ha', hna'⟩ := hA.bound _ (lvl K n) hv a hna
      rw [← lvl_succ] at ha'
      exact hna' ((hih a' ha').1 (by simpa [hlt a' ha'] using hall a' ha'))
    · intro hall x hx
      simpa [hlt x hx] using (hih x hx).2 (hall x)

/-! ### Recognising codes of sentences -/

/-- Maximum of two optional numbers, `none` if either is missing. -/
private def omax (a b : Option ℕ) : Option ℕ := a.bind fun x => b.map fun y => max x y

private theorem omax_eq_some {a b : Option ℕ} {k : ℕ} :
    omax a b = some k ↔ ∃ x y, a = some x ∧ b = some y ∧ k = max x y := by
  rcases a with _ | x <;> rcases b with _ | y <;> simp [omax, eq_comm]

/-- Step of `needT`. -/
private def needTStep (_ : Unit) (look : ℕ → Option ℕ) (t : ℕ) : Option ℕ :=
  if t.unpair.1 = 1 then some (t.unpair.2 + 1)
  else if t.unpair.1 = 2 then
    if t.unpair.2.unpair.1 = 0 then
      if t.unpair.2.unpair.2 = 0 then some 0 else none
    else if t.unpair.2.unpair.1 = 1 then
      if t.unpair.2.unpair.2.unpair.1 = 0 then look t.unpair.2.unpair.2.unpair.2 else none
    else if t.unpair.2.unpair.1 = 2 then
      if t.unpair.2.unpair.2.unpair.1.unpair.1 = 0 then
        omax (look t.unpair.2.unpair.2.unpair.1.unpair.2) (look t.unpair.2.unpair.2.unpair.2)
      else none
    else none
  else none

/-- `needT t = some k` iff `t` codes a term whose variables are all below `k`, with `k`
least; `none` if `t` codes no term. -/
private def needT (t : ℕ) : Option ℕ := sfix none needTStep () t

/-- Step of `needF`. -/
private def needFStep (_ : Unit) (look : ℕ → Option ℕ) (c : ℕ) : Option ℕ :=
  if c = 0 then some 0
  else if c.unpair.1 = 1 then omax (needT c.unpair.2.unpair.1) (needT c.unpair.2.unpair.2)
  else if c.unpair.1 = 2 then
    if c.unpair.2.unpair.1 = 0 then
      if c.unpair.2.unpair.2.unpair.1.unpair.1 = 0 then
        omax (needT c.unpair.2.unpair.2.unpair.1.unpair.2) (needT c.unpair.2.unpair.2.unpair.2)
      else none
    else none
  else if c.unpair.1 = 3 then omax (look c.unpair.2.unpair.1) (look c.unpair.2.unpair.2)
  else if c.unpair.1 = 4 then (look c.unpair.2).map (· - 1)
  else none

/-- `needF c = some k` iff `c` codes a formula with `k` free variable slots, with `k` least. -/
private def needF (c : ℕ) : Option ℕ := sfix none needFStep () c

private theorem codeTuple_one (xs : Fin 1 → ℕ) : codeTuple xs = Nat.pair 0 (xs 0) := rfl

private theorem codeTuple_two (xs : Fin 2 → ℕ) :
    codeTuple xs = Nat.pair (Nat.pair 0 (xs 0)) (xs 1) := rfl

private theorem eq_pair_of {c a b : ℕ} (h1 : c.unpair.1 = a) (h2 : c.unpair.2 = b) :
    c = Nat.pair a b := by
  rw [← h1, ← h2, Nat.pair_unpair]

private theorem needT_term {n : ℕ} (t : BuchiLanguage.Term (Empty ⊕ Fin n)) :
    ∃ k ≤ n, needT (codeTerm t) = some k := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · refine ⟨i + 1, i.isLt, ?_⟩
      rw [needT, sfix_eq]
      simp [needTStep, codeTerm]
  | func f ts ih =>
    cases f with
    | zero =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [needT, sfix_eq]
      simp [needTStep, codeTerm, codeFun, codeTuple]
    | succ =>
      obtain ⟨k, hk, h⟩ := ih 0
      refine ⟨k, hk, ?_⟩
      rw [needT, sfix_eq]
      have hl : codeTerm (ts 0) < Nat.pair 2 (Nat.pair 1 (Nat.pair 0 (codeTerm (ts 0)))) :=
        lt_pair_right (by norm_num) (le_pair_right (le_pair_right le_rfl))
      simp only [needT] at h
      simp [needTStep, codeTerm, codeFun, codeTuple, hl, h]
    | add =>
      obtain ⟨k₀, hk₀, h₀⟩ := ih 0
      obtain ⟨k₁, hk₁, h₁⟩ := ih 1
      refine ⟨max k₀ k₁, max_le hk₀ hk₁, ?_⟩
      rw [needT, sfix_eq]
      have hl₀ : codeTerm (ts 0) <
          Nat.pair 2 (Nat.pair 2 (Nat.pair (Nat.pair 0 (codeTerm (ts 0))) (codeTerm (ts 1)))) :=
        lt_pair_right (by norm_num) (le_pair_right (le_pair_left (le_pair_right le_rfl)))
      have hl₁ : codeTerm (ts 1) <
          Nat.pair 2 (Nat.pair 2 (Nat.pair (Nat.pair 0 (codeTerm (ts 0))) (codeTerm (ts 1)))) :=
        lt_pair_right (by norm_num) (le_pair_right (le_pair_right le_rfl))
      simp only [needT] at h₀ h₁
      simp [needTStep, codeTerm, codeFun, codeTuple, Fin.init, hl₀, hl₁, h₀, h₁, omax]

private theorem look_some {f : ℕ → Option ℕ} {i c k : ℕ}
    (h : (if i < c then f i else none) = some k) : i < c ∧ f i = some k := by
  by_cases hi : i < c
  · rw [ite_eq_left hi] at h
    exact ⟨hi, h⟩
  · rw [ite_eq_right hi] at h
    exact absurd h (by simp)

private theorem term_of_needT (c : ℕ) : ∀ {n k : ℕ}, needT c = some k → k ≤ n →
    ∃ t : BuchiLanguage.Term (Empty ⊕ Fin n), codeTerm t = c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n k h hk
    rw [needT, sfix_eq] at h
    unfold needTStep at h
    beta_reduce at h
    by_cases h1 : c.unpair.1 = 1
    · rw [ite_eq_left h1, Option.some_inj] at h
      refine ⟨.var (Sum.inr ⟨c.unpair.2, by omega⟩), ?_⟩
      exact (eq_pair_of h1 rfl).symm
    rw [ite_eq_right h1] at h
    by_cases h2 : c.unpair.1 = 2
    swap
    · rw [ite_eq_right h2] at h
      exact absurd h (by simp)
    rw [ite_eq_left h2] at h
    by_cases h3 : c.unpair.2.unpair.1 = 0
    · rw [ite_eq_left h3] at h
      by_cases h4 : c.unpair.2.unpair.2 = 0
      · refine ⟨.func (BuchiFunctions.zero : BuchiLanguage.Functions 0) Fin.elim0, ?_⟩
        simp only [codeTerm, codeFun, codeTuple]
        exact (eq_pair_of h2 (eq_pair_of h3 h4)).symm
      · rw [ite_eq_right h4] at h
        exact absurd h (by simp)
    rw [ite_eq_right h3] at h
    by_cases h5 : c.unpair.2.unpair.1 = 1
    · rw [ite_eq_left h5] at h
      by_cases h6 : c.unpair.2.unpair.2.unpair.1 = 0
      · rw [ite_eq_left h6] at h
        obtain ⟨hlt, h⟩ := look_some h
        obtain ⟨t₀, ht₀⟩ := ih _ hlt h hk
        refine ⟨.func (BuchiFunctions.succ : BuchiLanguage.Functions 1) ![t₀], ?_⟩
        simp only [codeTerm, codeFun, codeTuple_one, Matrix.cons_val_fin_one, ht₀]
        exact (eq_pair_of h2 (eq_pair_of h5 (eq_pair_of h6 rfl))).symm
      · rw [ite_eq_right h6] at h
        exact absurd h (by simp)
    rw [ite_eq_right h5] at h
    by_cases h7 : c.unpair.2.unpair.1 = 2
    swap
    · rw [ite_eq_right h7] at h
      exact absurd h (by simp)
    rw [ite_eq_left h7] at h
    by_cases h8 : c.unpair.2.unpair.2.unpair.1.unpair.1 = 0
    swap
    · rw [ite_eq_right h8] at h
      exact absurd h (by simp)
    rw [ite_eq_left h8, omax_eq_some] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := h
    obtain ⟨hlx, hx⟩ := look_some hx
    obtain ⟨hly, hy⟩ := look_some hy
    obtain ⟨t₀, ht₀⟩ := ih _ hlx hx (le_of_max_le_left hk)
    obtain ⟨t₁, ht₁⟩ := ih _ hly hy (le_of_max_le_right hk)
    refine ⟨.func (BuchiFunctions.add : BuchiLanguage.Functions 2) ![t₀, t₁], ?_⟩
    simp only [codeTerm, codeFun, codeTuple_two, Matrix.cons_val_zero, Matrix.cons_val_one, ht₀,
      ht₁]
    exact (eq_pair_of h2 (eq_pair_of h7 (eq_pair_of (eq_pair_of h8 rfl) rfl))).symm

private theorem pair_ne_zero {a b : ℕ} (ha : 0 < a) : Nat.pair a b ≠ 0 :=
  (lt_pair_right ha (Nat.zero_le b)).ne'

private theorem needF_formula {n : ℕ} (φ : BuchiLanguage.BoundedFormula Empty n) :
    ∃ k ≤ n, needF (codeFormula φ) = some k := by
  induction φ with
  | falsum =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [needF, sfix_eq]
    simp [needFStep, codeFormula]
  | @equal n t₁ t₂ =>
    obtain ⟨k₁, hk₁, h₁⟩ := needT_term t₁
    obtain ⟨k₂, hk₂, h₂⟩ := needT_term t₂
    refine ⟨max k₁ k₂, max_le hk₁ hk₂, ?_⟩
    rw [needF, sfix_eq]
    simp [needFStep, codeFormula, pair_ne_zero, h₁, h₂, omax]
  | @rel n l R ts =>
    cases R
    obtain ⟨k₀, hk₀, h₀⟩ := needT_term (ts 0)
    obtain ⟨k₁, hk₁, h₁⟩ := needT_term (ts 1)
    refine ⟨max k₀ k₁, max_le hk₀ hk₁, ?_⟩
    rw [needF, sfix_eq]
    simp [needFStep, codeFormula, codeRel, codeTuple_two, pair_ne_zero, h₀, h₁, omax]
  | @imp n φ ψ ihφ ihψ =>
    obtain ⟨k₁, hk₁, h₁⟩ := ihφ
    obtain ⟨k₂, hk₂, h₂⟩ := ihψ
    refine ⟨max k₁ k₂, max_le hk₁ hk₂, ?_⟩
    have l₁ : codeFormula φ < Nat.pair 3 (Nat.pair (codeFormula φ) (codeFormula ψ)) :=
      lt_pair_right (by norm_num) (le_pair_left le_rfl)
    have l₂ : codeFormula ψ < Nat.pair 3 (Nat.pair (codeFormula φ) (codeFormula ψ)) :=
      lt_pair_right (by norm_num) (le_pair_right le_rfl)
    simp only [needF] at h₁ h₂
    rw [needF, sfix_eq]
    simp [needFStep, codeFormula, pair_ne_zero, l₁, l₂, h₁, h₂, omax]
  | @all n θ ih =>
    obtain ⟨k, hk, h⟩ := ih
    refine ⟨k - 1, by omega, ?_⟩
    have l : codeFormula θ < Nat.pair 4 (codeFormula θ) := lt_pair_right (by norm_num) le_rfl
    simp only [needF] at h
    rw [needF, sfix_eq]
    simp [needFStep, codeFormula, pair_ne_zero, l, h]

private theorem formula_of_needF (c : ℕ) : ∀ {n k : ℕ}, needF c = some k → k ≤ n →
    ∃ φ : BuchiLanguage.BoundedFormula Empty n, codeFormula φ = c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n k h hk
    rw [needF, sfix_eq] at h
    unfold needFStep at h
    beta_reduce at h
    by_cases h0 : c = 0
    · exact ⟨.falsum, h0.symm⟩
    rw [ite_eq_right h0] at h
    by_cases h1 : c.unpair.1 = 1
    · rw [ite_eq_left h1, omax_eq_some] at h
      obtain ⟨x, y, hx, hy, rfl⟩ := h
      obtain ⟨t₁, ht₁⟩ := term_of_needT _ hx (le_of_max_le_left hk)
      obtain ⟨t₂, ht₂⟩ := term_of_needT _ hy (le_of_max_le_right hk)
      refine ⟨.equal t₁ t₂, ?_⟩
      simp only [codeFormula, ht₁, ht₂]
      exact (eq_pair_of h1 (eq_pair_of rfl rfl)).symm
    rw [ite_eq_right h1] at h
    by_cases h2 : c.unpair.1 = 2
    · rw [ite_eq_left h2] at h
      by_cases h3 : c.unpair.2.unpair.1 = 0
      swap
      · rw [ite_eq_right h3] at h
        exact absurd h (by simp)
      rw [ite_eq_left h3] at h
      by_cases h4 : c.unpair.2.unpair.2.unpair.1.unpair.1 = 0
      swap
      · rw [ite_eq_right h4] at h
        exact absurd h (by simp)
      rw [ite_eq_left h4, omax_eq_some] at h
      obtain ⟨x, y, hx, hy, rfl⟩ := h
      obtain ⟨t₀, ht₀⟩ := term_of_needT _ hx (le_of_max_le_left hk)
      obtain ⟨t₁, ht₁⟩ := term_of_needT _ hy (le_of_max_le_right hk)
      refine ⟨.rel (BuchiRelations.v2 : BuchiLanguage.Relations 2) ![t₀, t₁], ?_⟩
      simp only [codeFormula, codeRel, codeTuple_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ht₀, ht₁]
      exact (eq_pair_of h2 (eq_pair_of h3 (eq_pair_of (eq_pair_of h4 rfl) rfl))).symm
    rw [ite_eq_right h2] at h
    by_cases h3 : c.unpair.1 = 3
    · rw [ite_eq_left h3, omax_eq_some] at h
      obtain ⟨x, y, hx, hy, rfl⟩ := h
      obtain ⟨hlx, hx⟩ := look_some hx
      obtain ⟨hly, hy⟩ := look_some hy
      obtain ⟨φ, hφ⟩ := ih _ hlx hx (le_of_max_le_left hk)
      obtain ⟨ψ, hψ⟩ := ih _ hly hy (le_of_max_le_right hk)
      refine ⟨φ.imp ψ, ?_⟩
      simp only [codeFormula, hφ, hψ]
      exact (eq_pair_of h3 (eq_pair_of rfl rfl)).symm
    rw [ite_eq_right h3] at h
    by_cases h4 : c.unpair.1 = 4
    swap
    · rw [ite_eq_right h4] at h
      exact absurd h (by simp)
    rw [ite_eq_left h4] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hlx, hx⟩ := look_some hx
    obtain ⟨θ, hθ⟩ := ih _ hlx hx (n := n + 1) (by omega)
    refine ⟨θ.all, ?_⟩
    simp only [codeFormula, hθ]
    exact (eq_pair_of h4 rfl).symm

/-! ### The decision procedure -/

/-- The bound on environment codes used for a sentence with code `n`. -/
private def bigB (n : ℕ) : ℕ := ebound (lvl (kF n) n) n

/-- The decision procedure: check that `n` codes a sentence, then evaluate it with bounded
quantifiers. -/
private def decideB (n : ℕ) : Bool :=
  decide (needF n = some 0) && evalB (kF n, bigB n) (n * bigB n)

private theorem decideB_iff (n : ℕ) :
    decideB n = true ↔ ∃ φ : BuchiLanguage.Sentence, codeSentence φ = n ∧ ℕ ⊨ φ := by
  have hB : ∀ l : List ℕ, l.length ≤ n → (∀ x ∈ l, x < lvl (kF n) n) →
      Encodable.encode l < bigB n :=
    fun l hl hx => (encode_lt_ebound _ l hx).trans_le (ebound_mono _ hl)
  have key : ∀ φ : BuchiLanguage.Sentence, codeFormula φ = n →
      (evalB (kF n, bigB n) (n * bigB n) = true ↔ ℕ ⊨ φ) := by
    intro φ hφ
    have h := evalB_correct (kF n) (bigB n) n hB φ [] rfl (by simp) (by omega) (by rw [hφ])
    rw [hφ, Encodable.encode_list_nil, Nat.add_zero] at h
    have hsub : ∀ (v v' : Empty → ℕ) (xs xs' : Fin 0 → ℕ),
        BoundedFormula.Realize φ v xs ↔ BoundedFormula.Realize φ v' xs' := by
      intro v v' xs xs'
      rw [Subsingleton.elim v v', Subsingleton.elim xs xs']
    rw [h]
    exact hsub _ _ _ _
  simp only [decideB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hneed, hev⟩
    obtain ⟨φ, hφ⟩ := formula_of_needF n (n := 0) hneed le_rfl
    exact ⟨φ, hφ, (key φ hφ).1 hev⟩
  · rintro ⟨φ, hφ, htrue⟩
    change codeFormula φ = n at hφ
    obtain ⟨k, hk, h⟩ := needF_formula φ
    rw [hφ, Nat.le_zero.1 hk] at h
    exact ⟨h, (key φ hφ).2 htrue⟩

/-! ### Primitive recursiveness -/

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem pr_sfix {α σ : Type} [Primcodable α] [Primcodable σ] (d : σ)
    (step : α → (ℕ → σ) → ℕ → σ)
    (h : Primrec₂ fun a (l : List σ) => step a (fun i => l.getD i d) l.length) :
    Primrec₂ (sfix d step) := by
  refine Primrec.nat_strong_rec _ (Primrec.option_some.comp₂ h) fun a n => ?_
  simp only [List.length_map, List.length_range]
  rw [sfix_eq]
  congr 2
  funext i
  by_cases hi : i < n
  · simp [hi, List.getD_eq_getElem?_getD]
  · simp [hi, List.getD_eq_getElem?_getD]

private theorem pr_u1 {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => (f a).unpair.1 :=
  Primrec.fst.comp (Primrec.unpair.comp hf)

private theorem pr_u2 {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => (f a).unpair.2 :=
  Primrec.snd.comp (Primrec.unpair.comp hf)

private theorem pr_ite {α σ : Type} [Primcodable α] [Primcodable σ] {f : α → ℕ} (hf : Primrec f)
    (k : ℕ) {g h : α → σ} (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => if f a = k then g a else h a :=
  Primrec.ite (PrimrecRel.comp Primrec.eq hf (Primrec.const k)) hg hh

private theorem kT_primrec : Primrec kT := by
  have hN : Primrec fun p : Unit × List ℕ => p.2.length := Primrec.list_length.comp Primrec.snd
  have hl : ∀ {f : Unit × List ℕ → ℕ}, Primrec f →
      Primrec fun p : Unit × List ℕ => p.2.getD (f p) 1 :=
    fun hf => (Primrec.list_getD 1).comp Primrec.snd hf
  have hs : Primrec₂ fun (a : Unit) (l : List ℕ) => kTStep a (fun i => l.getD i 1) l.length := by
    refine Primrec₂.mk ?_
    simp only [kTStep]
    refine pr_ite (pr_u1 hN) 1 (Primrec.const 3) (pr_ite (pr_u1 hN) 2 (pr_ite (pr_u1 (pr_u2 hN))
      0 (Primrec.const 3) (pr_ite (pr_u1 (pr_u2 hN)) 1 ?_ ?_)) (Primrec.const 1))
    · exact primrec_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (hl (pr_u2 (pr_u2 (pr_u2 hN)))) (Primrec.const 3))
    · exact primrec_pow.comp (Primrec.const 2) (primrec_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (hl (pr_u2 (pr_u1 (pr_u2 (pr_u2 hN)))))
          (hl (pr_u2 (pr_u2 (pr_u2 hN))))) (Primrec.const 3)))
  exact ((pr_sfix 1 kTStep hs).comp (Primrec.const ()) Primrec.id).of_eq fun _ => rfl

private theorem kF_primrec : Primrec kF := by
  have hN : Primrec fun p : Unit × List ℕ => p.2.length := Primrec.list_length.comp Primrec.snd
  have hl : ∀ {f : Unit × List ℕ → ℕ}, Primrec f →
      Primrec fun p : Unit × List ℕ => p.2.getD (f p) 1 :=
    fun hf => (Primrec.list_getD 1).comp Primrec.snd hf
  have hs : Primrec₂ fun (a : Unit) (l : List ℕ) => kFStep a (fun i => l.getD i 1) l.length := by
    refine Primrec₂.mk ?_
    simp only [kFStep]
    refine pr_ite (pr_u1 hN) 1 ?_ (pr_ite (pr_u1 hN) 2 ?_ (pr_ite (pr_u1 hN) 3 ?_
      (pr_ite (pr_u1 hN) 4 ?_ (Primrec.const 1))))
    · exact primrec_pow.comp (Primrec.const 2) (primrec_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (kT_primrec.comp (pr_u1 (pr_u2 hN)))
          (kT_primrec.comp (pr_u2 (pr_u2 hN)))) (Primrec.const 3)))
    · exact primrec_pow.comp (Primrec.const 2) (primrec_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp
          (kT_primrec.comp (pr_u2 (pr_u1 (pr_u2 (pr_u2 hN)))))
          (kT_primrec.comp (pr_u2 (pr_u2 (pr_u2 hN))))) (Primrec.const 3)))
    · exact Primrec.nat_mul.comp (hl (pr_u1 (pr_u2 hN))) (hl (pr_u2 (pr_u2 hN)))
    · exact primrec_pow.comp (Primrec.const 2) (hl (pr_u2 hN))
  exact ((pr_sfix 1 kFStep hs).comp (Primrec.const ()) Primrec.id).of_eq fun _ => rfl

private theorem evalT_primrec : Primrec₂ evalT := by
  have hN : Primrec fun p : List ℕ × List ℕ => p.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hl : ∀ {f : List ℕ × List ℕ → ℕ}, Primrec f →
      Primrec fun p : List ℕ × List ℕ => p.2.getD (f p) 0 :=
    fun hf => (Primrec.list_getD 0).comp Primrec.snd hf
  have hs : Primrec₂ fun (env : List ℕ) (l : List ℕ) =>
      evalTStep env (fun i => l.getD i 0) l.length := by
    refine Primrec₂.mk ?_
    simp only [evalTStep]
    refine pr_ite (pr_u1 hN) 1 ((Primrec.list_getD 0).comp Primrec.fst (pr_u2 hN))
      (pr_ite (pr_u1 hN) 2 (pr_ite (pr_u1 (pr_u2 hN)) 0 (Primrec.const 0)
        (pr_ite (pr_u1 (pr_u2 hN)) 1 ?_ ?_)) (Primrec.const 0))
    · exact Primrec.nat_add.comp (hl (pr_u2 (pr_u2 (pr_u2 hN)))) (Primrec.const 1)
    · exact Primrec.nat_add.comp (hl (pr_u2 (pr_u1 (pr_u2 (pr_u2 hN)))))
        (hl (pr_u2 (pr_u2 (pr_u2 hN))))
  exact (pr_sfix 0 evalTStep hs).of_eq fun _ _ => rfl

private theorem omax_primrec : Primrec₂ omax := by
  refine Primrec₂.mk ?_
  simp only [omax]
  exact Primrec.option_bind Primrec.fst (Primrec.option_map (Primrec.snd.comp Primrec.fst)
    (Primrec.nat_max.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)).to₂

private theorem needT_primrec : Primrec needT := by
  have hN : Primrec fun p : Unit × List (Option ℕ) => p.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hl : ∀ {f : Unit × List (Option ℕ) → ℕ}, Primrec f →
      Primrec fun p : Unit × List (Option ℕ) => p.2.getD (f p) none :=
    fun hf => (Primrec.list_getD none).comp Primrec.snd hf
  have hs : Primrec₂ fun (a : Unit) (l : List (Option ℕ)) =>
      needTStep a (fun i => l.getD i none) l.length := by
    refine Primrec₂.mk ?_
    simp only [needTStep]
    refine pr_ite (pr_u1 hN) 1
      (Primrec.option_some.comp (Primrec.nat_add.comp (pr_u2 hN) (Primrec.const 1)))
      (pr_ite (pr_u1 hN) 2 ?_ (Primrec.const none))
    refine pr_ite (pr_u1 (pr_u2 hN)) 0
      (pr_ite (pr_u2 (pr_u2 hN)) 0 (Primrec.const (some 0)) (Primrec.const none))
      (pr_ite (pr_u1 (pr_u2 hN)) 1 ?_ (pr_ite (pr_u1 (pr_u2 hN)) 2 ?_ (Primrec.const none)))
    · exact pr_ite (pr_u1 (pr_u2 (pr_u2 hN))) 0 (hl (pr_u2 (pr_u2 (pr_u2 hN))))
        (Primrec.const none)
    · exact pr_ite (pr_u1 (pr_u1 (pr_u2 (pr_u2 hN)))) 0
        (omax_primrec.comp (hl (pr_u2 (pr_u1 (pr_u2 (pr_u2 hN)))))
          (hl (pr_u2 (pr_u2 (pr_u2 hN))))) (Primrec.const none)
  exact ((pr_sfix none needTStep hs).comp (Primrec.const ()) Primrec.id).of_eq fun _ => rfl

private theorem needF_primrec : Primrec needF := by
  have hN : Primrec fun p : Unit × List (Option ℕ) => p.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hl : ∀ {f : Unit × List (Option ℕ) → ℕ}, Primrec f →
      Primrec fun p : Unit × List (Option ℕ) => p.2.getD (f p) none :=
    fun hf => (Primrec.list_getD none).comp Primrec.snd hf
  have hs : Primrec₂ fun (a : Unit) (l : List (Option ℕ)) =>
      needFStep a (fun i => l.getD i none) l.length := by
    refine Primrec₂.mk ?_
    simp only [needFStep]
    refine pr_ite hN 0 (Primrec.const (some 0)) (pr_ite (pr_u1 hN) 1 ?_ (pr_ite (pr_u1 hN) 2 ?_
      (pr_ite (pr_u1 hN) 3 ?_ (pr_ite (pr_u1 hN) 4 ?_ (Primrec.const none)))))
    · exact omax_primrec.comp (needT_primrec.comp (pr_u1 (pr_u2 hN)))
        (needT_primrec.comp (pr_u2 (pr_u2 hN)))
    · exact pr_ite (pr_u1 (pr_u2 hN)) 0 (pr_ite (pr_u1 (pr_u1 (pr_u2 (pr_u2 hN)))) 0
        (omax_primrec.comp (needT_primrec.comp (pr_u2 (pr_u1 (pr_u2 (pr_u2 hN)))))
          (needT_primrec.comp (pr_u2 (pr_u2 (pr_u2 hN))))) (Primrec.const none))
        (Primrec.const none)
    · exact omax_primrec.comp (hl (pr_u1 (pr_u2 hN))) (hl (pr_u2 (pr_u2 hN)))
    · exact Primrec.option_map (hl (pr_u2 hN))
        (Primrec.nat_sub.comp₂ Primrec₂.right (Primrec₂.const 1))
  exact ((pr_sfix none needFStep hs).comp (Primrec.const ()) Primrec.id).of_eq fun _ => rfl

private theorem v2b_primrec : Primrec₂ v2b := by
  refine Primrec₂.mk ?_
  simp only [v2b]
  have hpow : Primrec fun q : (ℕ × ℕ) × ℕ => 2 ^ q.2 :=
    primrec_pow.comp (Primrec.const 2) Primrec.snd
  have hpow1 : Primrec fun q : (ℕ × ℕ) × ℕ => 2 ^ (q.2 + 1) :=
    primrec_pow.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  refine Primrec.list_any (Primrec.list_range.comp
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))) ?_
  exact (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) hpow)
    (Primrec.eq.decide.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) hpow)
      (Primrec.const 0)))
    (Primrec.not.comp (Primrec.eq.decide.comp
      (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) hpow1) (Primrec.const 0)))).to₂

private theorem lvl_primrec : Primrec₂ lvl := by
  refine Primrec₂.mk ?_
  simp only [lvl]
  exact Primrec.nat_iterate Primrec.snd (Primrec.const 0)
    (primrec_pow.comp₂ (Primrec₂.const 2)
      (Primrec.nat_add.comp₂ Primrec₂.right (Primrec.fst.comp₂ Primrec₂.left)))

private theorem ebound_primrec : Primrec₂ ebound := by
  refine Primrec₂.mk ?_
  simp only [ebound]
  exact Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_add.comp₂ (Primrec₂.natPair.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
      Primrec₂.right) (Primrec₂.const 1))

private theorem evalB_primrec : Primrec₂ evalB := by
  have hK : Primrec fun x : (ℕ × ℕ) × List Bool => x.1.1 := Primrec.fst.comp Primrec.fst
  have hB : Primrec fun x : (ℕ × ℕ) × List Bool => x.1.2 := Primrec.snd.comp Primrec.fst
  have hN : Primrec fun x : (ℕ × ℕ) × List Bool => x.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hc : Primrec fun x : (ℕ × ℕ) × List Bool => x.2.length / x.1.2 :=
    Primrec.nat_div.comp hN hB
  have he : Primrec fun x : (ℕ × ℕ) × List Bool => x.2.length % x.1.2 :=
    Primrec.nat_mod.comp hN hB
  have henv : Primrec fun x : (ℕ × ℕ) × List Bool =>
      ((Encodable.decode (x.2.length % x.1.2) : Option (List ℕ))).getD [] :=
    Primrec.option_getD.comp (Primrec.decode.comp he) (Primrec.const [])
  have hl : ∀ {f : (ℕ × ℕ) × List Bool → ℕ}, Primrec f →
      Primrec fun x : (ℕ × ℕ) × List Bool => x.2.getD (f x) false :=
    fun hf => (Primrec.list_getD false).comp Primrec.snd hf
  have hs : Primrec₂ fun (p : ℕ × ℕ) (l : List Bool) =>
      evalBStep p (fun i => l.getD i false) l.length := by
    refine Primrec₂.mk ?_
    simp only [evalBStep, evalBody]
    refine pr_ite (pr_u1 hc) 1 ?_ (pr_ite (pr_u1 hc) 2 ?_ (pr_ite (pr_u1 hc) 3 ?_
      (pr_ite (pr_u1 hc) 4 ?_ (Primrec.const false))))
    · exact Primrec.eq.decide.comp (evalT_primrec.comp henv (pr_u1 (pr_u2 hc)))
        (evalT_primrec.comp henv (pr_u2 (pr_u2 hc)))
    · exact v2b_primrec.comp (evalT_primrec.comp henv (pr_u2 (pr_u1 (pr_u2 (pr_u2 hc)))))
        (evalT_primrec.comp henv (pr_u2 (pr_u2 (pr_u2 hc))))
    · exact Primrec.or.comp (Primrec.not.comp (hl (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (pr_u1 (pr_u2 hc)) hB) he)))
        (hl (Primrec.nat_add.comp (Primrec.nat_mul.comp (pr_u2 (pr_u2 hc)) hB) he))
    · refine Primrec.list_all (Primrec.list_range.comp (lvl_primrec.comp hK
        (Primrec.nat_add.comp (Primrec.list_length.comp henv) (Primrec.const 1)))) ?_
      exact ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp ((pr_u2 hc).comp Primrec.fst)
          (hB.comp Primrec.fst))
          (Primrec.encode.comp (Primrec.list_concat.comp (henv.comp Primrec.fst)
            Primrec.snd)))).to₂
  exact (pr_sfix false evalBStep hs).of_eq fun _ _ => rfl

private theorem decideB_primrec : Primrec decideB := by
  have hbig : Primrec bigB :=
    (ebound_primrec.comp (lvl_primrec.comp kF_primrec Primrec.id) Primrec.id).of_eq
      fun _ => rfl
  refine (Primrec.and.comp (Primrec.eq.decide.comp needF_primrec (Primrec.const (some 0)))
    (evalB_primrec.comp (Primrec.pair kF_primrec hbig)
      (Primrec.nat_mul.comp Primrec.id hbig))).of_eq fun n => ?_
  rfl

/-- Decidability of Büchi arithmetic: the set of Gödel codes of sentences true in the
standard model `ℕ` is computable. The statement is a `ComputablePred` over `ℕ` via the
explicit Gödel numbering `codeSentence`: a bare `∃ dec : Sentence → Bool` would not
express algorithmic decidability, since classical choice supplies a characteristic
function for every predicate. Büchi arithmetic is equivalent in expressive power to
WS1S (see `CSLibExt.TheoryOfComputation.WS1SDecidability`) under encoding a natural by the
finite set of positions of its 1 bits in WS1S, and decidability follows from Büchi's automata
construction.
Source: J. R. Büchi, "Weak second-order arithmetic and finite automata", Zeitschrift für
mathematische Logik und Grundlagen der Mathematik 6 (1960), 66-92; see also
J. R. Büchi, "On a decision method in restricted second order arithmetic", Proceedings
of the 1960 International Congress on Logic, Methodology and Philosophy of Science,
Stanford University Press, 1962, 1-11. -/
public theorem buchi_arithmetic_decidable :
    ComputablePred (fun n : ℕ => ∃ φ : BuchiLanguage.Sentence,
      codeSentence φ = n ∧ (ℕ ⊨ φ)) := by
  refine ComputablePred.computable_iff.2 ⟨decideB, decideB_primrec.to_comp, ?_⟩
  funext n
  exact propext (decideB_iff n).symm

end Cslib.Logic.BuchiArithmeticWanted
