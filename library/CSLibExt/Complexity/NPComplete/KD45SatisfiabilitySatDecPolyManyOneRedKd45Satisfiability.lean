/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KD45SatisfiabilityDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SAT reduces to KD45 SATISFIABILITY (single-agent belief)

This module proves `satDec_polyManyOneRed_kd45Satisfiability`: SAT
(`Cslib.CookLevin.satDec`) has a polynomial-time many-one reduction to KD45 SATISFIABILITY
(`kd45SatisfiabilityDec`).

The reduction first applies the SAT-to-3SAT reduction `Cslib.Complexity.Karp.reduce3`, whose
outputs are the empty bit string or encodings of CNF formulas with at most three literals per
clause. Such an encoding is read by a finite-state scan, which writes the postfix tokens of a
modal formula without modal operators: variable `x` becomes the primitive proposition `u_{4x}`,
a clause `l₁ ∨ ⋯ ∨ l_k` becomes `¬(⊤ ∧ ¬l₁ ∧ ⋯ ∧ ¬l_k)`, and the formula is the conjunction of
its clauses after `⊤ = ¬(u₀ ∧ ¬u₀)`. A second scan writes the number of propositions,
`2 ^ (L + 2)` for an input of length `L`, which bounds every variable token. Both scans are
polynomial-time (`Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan`).

A formula without modal operators is true at a world of a KD45 model exactly when the valuation
at that world satisfies it propositionally, and the one-world model with the total relation is
serial, transitive and Euclidean; so the output is KD45-satisfiable exactly when the CNF
formula is satisfiable.

This is the NP-hardness half of the NP-completeness of single-agent KD45 satisfiability; NP
membership is not proved here.

Source:
J. Y. Halpern and Y. Moses, "A guide to completeness and complexity for modal logics of
knowledge and belief", Artificial Intelligence 54 (1992), 319-379,
doi:10.1016/0004-3702(92)90049-4;
J. Y. Halpern and L. C. Rêgo, "Characterizing the NP-PSPACE gap in the satisfiability problem
for modal logic", Journal of Logic and Computation 17 (2007), 795-806,
doi:10.1093/logcom/exm029.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability

open Cslib.Modal
open MetaMathlibExt.Complexity.NPComplete.ModalLogicS5Satisfiability
  (ModalLogicS5SatisfiabilityInstance parse)

section Helpers

open MetaMathlibExt.BitstringEncoding Computability Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### The token scan -/

/-- The number of literals still to read in the current clause, the current one included. -/
private inductive Rem
  | one
  | two
  | three

/-- The number of literals left after the current one. -/
private def Rem.next : Rem → Option Rem
  | .one => none
  | .two => some .one
  | .three => some .two

/-- The number of literals a `Rem` stands for. -/
private def Rem.val : Rem → ℕ
  | .one => 1
  | .two => 2
  | .three => 3

/-- States of the token scan: the formula header, a clause header with `0` to `3` ones read,
the four positions inside a literal, and a dead state. -/
private inductive St
  | hd
  | c0
  | c1
  | c2
  | c3
  | ls (r : Rem)
  | lb (r : Rem)
  | lm (r : Rem)
  | lp (r : Rem)
  | dead

private def remOf : ℕ → Rem
  | 0 => .one
  | 1 => .two
  | _ => .three

private def litOf (r : Rem) : ℕ → St
  | 0 => .ls r
  | 1 => .lb r
  | 2 => .lm r
  | _ => .lp r

private def stOf (i : Fin 18) : St :=
  match i.val with
  | 0 => .hd
  | 1 => .c0
  | 2 => .c1
  | 3 => .c2
  | 4 => .c3
  | 5 => .dead
  | n + 6 => litOf (remOf (n % 3)) (n / 3)

private instance : Finite St :=
  Finite.of_surjective stOf fun s => by
    rcases s with _ | _ | _ | _ | _ | (_ | _ | _) | (_ | _ | _) | (_ | _ | _) | (_ | _ | _) | _
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, rfl⟩
    · exact ⟨⟨4, by decide⟩, rfl⟩
    · exact ⟨⟨6, by decide⟩, rfl⟩
    · exact ⟨⟨7, by decide⟩, rfl⟩
    · exact ⟨⟨8, by decide⟩, rfl⟩
    · exact ⟨⟨9, by decide⟩, rfl⟩
    · exact ⟨⟨10, by decide⟩, rfl⟩
    · exact ⟨⟨11, by decide⟩, rfl⟩
    · exact ⟨⟨12, by decide⟩, rfl⟩
    · exact ⟨⟨13, by decide⟩, rfl⟩
    · exact ⟨⟨14, by decide⟩, rfl⟩
    · exact ⟨⟨15, by decide⟩, rfl⟩
    · exact ⟨⟨16, by decide⟩, rfl⟩
    · exact ⟨⟨17, by decide⟩, rfl⟩
    · exact ⟨⟨5, by decide⟩, rfl⟩

/-- The raw frames of a token list. -/
private def fr (ts : List ℕ) : List Bool := (ts.map fun t => delimit (encodeNat t)).flatten

/-- The tokens of `⊤ = ¬(u₀ ∧ ¬u₀)`. -/
private def tT : List ℕ := [3, 3, 1, 0, 1]

/-- The tokens after a variable token: negate a positive literal, then conjoin. -/
private def polT (p : Bool) : List ℕ := if p then [1, 0] else [0]

private def step : St → Bool → St × List Bool
  | .hd, true => (.hd, [])
  | .hd, false => (.c0, fr tT)
  | .c0, true => (.c1, [])
  | .c0, false => (.c0, fr (tT ++ [1, 0]))
  | .c1, true => (.c2, [])
  | .c1, false => (.ls .one, fr tT)
  | .c2, true => (.c3, [])
  | .c2, false => (.ls .two, fr tT)
  | .c3, true => (.dead, [])
  | .c3, false => (.ls .three, fr tT)
  | .ls r, true => (.lb r, [true, true, true, true])
  | .ls r, false => (.lp r, [true, true, true, true, false])
  | .lb r, b => (.lm r, [true, b])
  | .lm r, true => (.lb r, [])
  | .lm r, false => (.lp r, [false])
  | .lp r, p =>
    match r.next with
    | none => (.c0, fr (polT p ++ [1, 0]))
    | some r' => (.ls r', fr (polT p))
  | .dead, _ => (.dead, [])

private def sc (q : St) : List Bool → List Bool := scan step (fun _ => []) q

private def aStep (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [true, false])

/-- The frame of the number of propositions. -/
private def outA : List Bool → List Bool :=
  scan aStep (fun _ => [true, false, true, false, true, true, false]) ()

/-- The reduction after `reduce3`. -/
private def red (y : List Bool) : List Bool := outA y ++ sc .hd y

private theorem polyRed : MetaMathlibExt.ComplexityTheory.IsPolyTime red :=
  polyAppend (polyScan _ _ _) (polyScan _ _ _)

/-! ### The scan on encodings -/

private theorem sc_cons (q : St) (b : Bool) (x : List Bool) :
    sc q (b :: x) = (step q b).2 ++ sc (step q b).1 x := rfl

private theorem fr_append (a b : List ℕ) : fr (a ++ b) = fr a ++ fr b := by
  simp [fr]

private theorem fr_cons (a : ℕ) (l : List ℕ) : fr (a :: l) = delimit (encodeNat a) ++ fr l := by
  simp [fr]

private theorem fr_nil : fr [] = [] := rfl

private theorem outA_eq (y : List Bool) :
    outA y = delimit (encodeNat (2 ^ (y.length + 2))) := by
  rw [Emit3.encodeNat_two_pow]
  induction y with
  | nil => rfl
  | cons b y ih =>
    change [true, false] ++ outA y = _
    rw [ih, List.length_cons, show y.length + 1 + 2 = y.length + 2 + 1 by omega,
      List.replicate_succ]
    rfl

private theorem sc_lm (r : Rem) (u rest : List Bool) :
    sc (.lm r) (delimit u ++ rest) =
      (u.flatMap fun c => [true, c]) ++ false :: sc (.lp r) rest := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    change [] ++ ([true, c] ++ sc (.lm r) (delimit u ++ rest)) = _
    rw [ih]
    simp

private def litT (l : ℕ × Bool) : List ℕ := (4 * l.1 + 3) :: polT l.2

private theorem encodeNat_lit (v : ℕ) : encodeNat (4 * v + 3) = true :: true :: encodeNat v := by
  rw [show 4 * v + 3 = 2 * (2 * v + 1) + 1 by ring, Emit3.encodeNat_bit1, Emit3.encodeNat_bit1]

private theorem sc_lit (r : Rem) (l : ℕ × Bool) (rest : List Bool) :
    sc (.ls r) (encodeLit l ++ rest) =
      fr [4 * l.1 + 3] ++ ((step (.lp r) l.2).2 ++ sc (step (.lp r) l.2).1 rest) := by
  obtain ⟨v, p⟩ := l
  have hf : fr [4 * v + 3] =
      [true, true, true, true] ++ ((encodeNat v).flatMap fun c => [true, c]) ++ [false] := by
    simp [fr, encodeNat_lit, Emit3.delimit_eq]
  simp only [encodeLit, encodeNatPrefix, hf, List.append_assoc]
  cases h : encodeNat v with
  | nil => rfl
  | cons c u =>
    change [true, true, true, true] ++ ([true, c] ++
      sc (.lm r) (delimit u ++ ([p] ++ rest))) = _
    rw [sc_lm]
    simp [sc_cons]

private theorem sc_lits (C : CNFClause) (r : Rem) (hC : C.length = r.val) (rest : List Bool) :
    sc (.ls r) (C.flatMap encodeLit ++ rest) = fr (C.flatMap litT ++ [1, 0]) ++ sc .c0 rest := by
  induction C generalizing r with
  | nil => cases r <;> simp [Rem.val] at hC
  | cons l C ih =>
    rw [List.flatMap_cons, List.append_assoc, sc_lit]
    cases r with
    | one =>
      have hC' : C = [] := by simpa [Rem.val] using hC
      subst hC'
      simp only [step, Rem.next, litT, fr_append, fr_cons, fr_nil, List.flatMap_nil,
        List.flatMap_cons, List.nil_append, List.append_assoc, List.append_nil]
    | two =>
      change _ ++ (fr (polT l.2) ++ sc (.ls .one) _) = _
      rw [ih .one (by simpa [Rem.val] using hC)]
      simp only [litT, fr_append, fr_cons, fr_nil, List.flatMap_cons, List.append_assoc,
        List.nil_append]
    | three =>
      change _ ++ (fr (polT l.2) ++ sc (.ls .two) _) = _
      rw [ih .two (by simpa [Rem.val] using hC)]
      simp only [litT, fr_append, fr_cons, fr_nil, List.flatMap_cons, List.append_assoc,
        List.nil_append]

private def clauseT (C : CNFClause) : List ℕ := tT ++ C.flatMap litT ++ [1, 0]

private theorem sc_head (r : Rem) (rest : List Bool) :
    sc .c0 (List.replicate r.val true ++ false :: rest) = fr tT ++ sc (.ls r) rest := by
  cases r <;> rfl

private theorem sc_clause (C : CNFClause) (hC : C.length ≤ 3) (rest : List Bool) :
    sc .c0 (encodeClause C ++ rest) = fr (clauseT C) ++ sc .c0 rest := by
  have key : ∀ r : Rem, C.length = r.val →
      sc .c0 (encodeClause C ++ rest) = fr (clauseT C) ++ sc .c0 rest := by
    intro r hr
    rw [encodeClause, List.append_assoc, List.cons_append, hr, sc_head, sc_lits C r hr,
      clauseT]
    simp only [fr_append, List.append_assoc]
  obtain h | h | h | h : C.length = 0 ∨ C.length = 1 ∨ C.length = 2 ∨ C.length = 3 := by omega
  · rw [List.length_eq_zero_iff] at h
    subst h
    rfl
  · exact key .one h
  · exact key .two h
  · exact key .three h

private theorem sc_clauses (ψ : CNF) (h : ∀ C ∈ ψ, C.length ≤ 3) :
    sc .c0 (ψ.flatMap encodeClause) = fr (ψ.flatMap clauseT) := by
  induction ψ with
  | nil => rfl
  | cons C ψ ih =>
    rw [List.flatMap_cons, sc_clause C (h C (by simp)), ih (fun D hD => h D (by simp [hD])),
      List.flatMap_cons, fr_append]

private def toks (ψ : CNF) : List ℕ := tT ++ ψ.flatMap clauseT

private theorem sc_hd (m : ℕ) (rest : List Bool) :
    sc .hd (List.replicate m true ++ false :: rest) = fr tT ++ sc .c0 rest := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, sc_cons]
    exact ih

private theorem enc_pair (N : ℕ) (ts : List ℕ) :
    bitEncode ((N, ts) : ModalLogicS5SatisfiabilityInstance) =
      delimit (encodeNat N) ++ fr ts := by
  change delimit (bitEncode N) ++ ((ts.map bitEncode).map delimit).flatten = _
  simp [fr, List.map_map, Function.comp_def]

private theorem red_encodeCNF (ψ : CNF) (h : ∀ C ∈ ψ, C.length ≤ 3) :
    red (encodeCNF ψ) = bitEncode
      ((2 ^ ((encodeCNF ψ).length + 2), toks ψ) : ModalLogicS5SatisfiabilityInstance) := by
  rw [enc_pair, red, outA_eq]
  congr 1
  conv_lhs => rw [encodeCNF]
  rw [sc_hd, ← List.append_nil (ψ.flatMap encodeClause)]
  have h0 : sc .c0 (ψ.flatMap encodeClause ++ []) = fr (ψ.flatMap clauseT) := by
    rw [List.append_nil]
    exact sc_clauses ψ h
  rw [h0, toks, fr_append]

private theorem red_nil :
    red [] = bitEncode ((2 ^ 2, []) : ModalLogicS5SatisfiabilityInstance) := by
  rw [enc_pair, red, outA_eq]
  rfl

/-! ### Parsing the tokens -/

private def fT : Formula ℕ := .neg (.and (.atom 0) (.neg (.atom 0)))

private def litF (l : ℕ × Bool) : Formula ℕ :=
  if l.2 then .neg (.atom (4 * l.1)) else .atom (4 * l.1)

private def clauseF (C : CNFClause) : Formula ℕ := C.foldl (fun N l => .and N (litF l)) fT

private def fmlF (ψ : CNF) : Formula ℕ := ψ.foldl (fun A C => .and A (.neg (clauseF C))) fT

private theorem parse_lits (C : CNFClause) (rest : List ℕ) (N : Formula ℕ)
    (st : List (Formula ℕ)) :
    parse (C.flatMap litT ++ rest) (N :: st) =
      parse rest (C.foldl (fun N l => .and N (litF l)) N :: st) := by
  induction C generalizing N with
  | nil => rfl
  | cons l C ih =>
    obtain ⟨v, p⟩ := l
    rw [List.flatMap_cons, List.append_assoc, List.foldl_cons, ← ih]
    cases p <;> rfl

private theorem parse_clauses (ψ : CNF) (rest : List ℕ) (A : Formula ℕ)
    (st : List (Formula ℕ)) :
    parse (ψ.flatMap clauseT ++ rest) (A :: st) =
      parse rest (ψ.foldl (fun A C => .and A (.neg (clauseF C))) A :: st) := by
  induction ψ generalizing A with
  | nil => rfl
  | cons C ψ ih =>
    rw [List.flatMap_cons, List.foldl_cons, ← ih, clauseT]
    simp only [List.append_assoc]
    change parse (C.flatMap litT ++ ([1, 0] ++ _)) (fT :: A :: st) = _
    rw [parse_lits]
    rfl

private theorem parse_toks (ψ : CNF) : parse (toks ψ) [] = some (fmlF ψ) := by
  rw [toks, ← List.append_nil (ψ.flatMap clauseT)]
  change parse (ψ.flatMap clauseT ++ []) [fT] = _
  rw [parse_clauses]
  rfl

/-! ### Semantics -/

private theorem sat_lits {W : Type} (M : KripkeModel W ℕ) (w : W) (C : CNFClause)
    (N : Formula ℕ) :
    M.Satisfies w (C.foldl (fun N l => .and N (litF l)) N) ↔
      M.Satisfies w N ∧ ∀ l ∈ C, M.Satisfies w (litF l) := by
  induction C generalizing N with
  | nil => simp
  | cons l C ih => simp [ih, and_assoc]

private theorem sat_fml {W : Type} (M : KripkeModel W ℕ) (w : W) (ψ : CNF) :
    M.Satisfies w (fmlF ψ) ↔ ∀ C ∈ ψ, ¬ ∀ l ∈ C, M.Satisfies w (litF l) := by
  suffices h : ∀ A : Formula ℕ,
      M.Satisfies w (ψ.foldl (fun A C => .and A (.neg (clauseF C))) A) ↔
        M.Satisfies w A ∧ ∀ C ∈ ψ, ¬ ∀ l ∈ C, M.Satisfies w (litF l) by
    rw [fmlF, h]
    simp [fT]
  induction ψ with
  | nil => simp
  | cons C ψ ih =>
    intro A
    rw [List.foldl_cons, ih, KripkeModel.satisfies_and, KripkeModel.satisfies_neg, clauseF,
      sat_lits, List.forall_mem_cons]
    have hT : M.Satisfies w fT := by simp [fT]
    simp only [hT, true_and]
    tauto

private theorem sat_litF {W : Type} (M : KripkeModel W ℕ) (w : W) (v : ℕ) (p : Bool) :
    M.Satisfies w (litF (v, p)) ↔ (M.valuation w (4 * v) ↔ p = false) := by
  cases p <;> simp [litF]

/-! ### Correctness on encodings -/

private theorem length_le_flatMap {α β : Type} {f : α → List β} {l : List α} {a : α}
    (h : a ∈ l) : (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

private theorem size_le {ψ : CNF} {C : CNFClause} {l : ℕ × Bool} (hC : C ∈ ψ) (hl : l ∈ C) :
    l.1.size ≤ (encodeCNF ψ).length := by
  have h1 := length_le_flatMap (f := encodeLit) hl
  have h2 := length_le_flatMap (f := encodeClause) hC
  simp only [encodeLit, encodeNatPrefix, encodeClause, encodeCNF, List.length_append,
    List.length_cons, length_delimit, List.length_replicate,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat, List.length_nil] at h1 h2 ⊢
  omega

private theorem mem_toks {ψ : CNF} {t : ℕ} (h : t ∈ toks ψ) :
    t ≤ 3 ∨ ∃ C ∈ ψ, ∃ l ∈ C, t = 4 * l.1 + 3 := by
  rcases List.mem_append.1 h with h | h
  · left
    simp [tT] at h
    omega
  · obtain ⟨C, hC, h⟩ := List.mem_flatMap.1 h
    simp only [clauseT, List.mem_append] at h
    rcases h with (h | h) | h
    · left
      simp [tT] at h
      omega
    · obtain ⟨l, hl, h⟩ := List.mem_flatMap.1 h
      simp only [litT, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr ⟨C, hC, l, hl, h⟩
      · left
        unfold polT at h
        split at h <;> simp at h <;> omega
    · left
      simp at h
      omega

private theorem wellFormed_toks (ψ : CNF) :
    ModalLogicS5Satisfiability.WellFormed (2 ^ ((encodeCNF ψ).length + 2), toks ψ) := by
  refine ⟨by rw [parse_toks]; rfl, fun t ht h3 => ?_⟩
  rcases mem_toks ht with h | ⟨C, hC, l, hl, rfl⟩
  · have : t - 3 = 0 := by omega
    rw [this]
    positivity
  · have h1 := Nat.lt_size_self l.1
    have h2 : 2 ^ l.1.size ≤ 2 ^ (encodeCNF ψ).length :=
      Nat.pow_le_pow_right (by norm_num) (size_le hC hl)
    rw [pow_add]
    simp only
    omega

private theorem feasible_iff (ψ : CNF) (N : ℕ) :
    KD45SatisfiabilityFeasible (N, toks ψ) ↔ Cslib.Logic.LegacyPL.CNFSat ψ := by
  constructor
  · rintro ⟨φ, hφ, W, M, w, -, -, -, hs⟩
    change parse (toks ψ) [] = some φ at hφ
    rw [parse_toks, Option.some.injEq] at hφ
    subst hφ
    rw [sat_fml] at hs
    classical
    refine ⟨fun x => decide (M.valuation w (4 * x)), fun C hC => ?_⟩
    have := hs C hC
    rw [not_forall] at this
    obtain ⟨⟨x, b⟩, hn⟩ := this
    rw [not_imp] at hn
    obtain ⟨hl, hn⟩ := hn
    refine ⟨x, b, hl, ?_⟩
    rw [sat_litF] at hn
    cases b <;> simp_all
  · rintro ⟨v, hv⟩
    refine ⟨fmlF ψ, parse_toks ψ, Unit,
      ⟨⟨()⟩, fun _ _ => True, fun _ k => v (k / 4) = true⟩, (), ⟨fun _ => ⟨(), trivial⟩⟩,
      ⟨fun _ _ _ _ _ => trivial⟩, ⟨fun _ _ => trivial⟩, ?_⟩
    rw [sat_fml]
    intro C hC hall
    obtain ⟨x, b, hxb, hvx⟩ := hv C hC
    have := (sat_litF _ _ x b).1 (hall _ hxb)
    have hx : 4 * x / 4 = x := by omega
    simp only [hx] at this
    cases b <;> simp_all

private theorem dec_enc (i : ModalLogicS5SatisfiabilityInstance) :
    kd45SatisfiabilityDec (bitEncode i) = true ↔
      ModalLogicS5Satisfiability.WellFormed i ∧ KD45SatisfiabilityFeasible i := by
  simp [kd45SatisfiabilityDec, bitDecode_bitEncode]

private theorem key (ψ : CNF) (h3 : is3 ψ = true) :
    sat3Dec (encodeCNF ψ) = kd45SatisfiabilityDec (red (encodeCNF ψ)) := by
  have hlen : ∀ C ∈ ψ, C.length ≤ 3 := by
    intro C hC
    simpa [is3] using List.all_eq_true.1 h3 C hC
  rw [red_encodeCNF ψ hlen, Bool.eq_iff_iff, dec_enc, feasible_iff]
  simp only [sat3Dec, decide_eq_true_eq]
  exact ⟨fun ⟨ψ', h, _, hs⟩ => ⟨wellFormed_toks ψ, encodeCNF_injective h ▸ hs⟩,
    fun ⟨_, hs⟩ => ⟨ψ, rfl, h3, hs⟩⟩

private theorem key_nil : sat3Dec [] = kd45SatisfiabilityDec (red []) := by
  rw [red_nil, Bool.eq_iff_iff, dec_enc]
  simp only [sat3Dec, decide_eq_true_eq]
  constructor
  · rintro ⟨ψ, h, -⟩
    exact absurd h (encodeCNF_ne_nil ψ)
  · rintro ⟨⟨h, -⟩, -⟩
    simp [parse] at h

end Helpers

/-- **SAT reduces to KD45 SATISFIABILITY (single-agent belief).** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Halpern and Moses (1992); Halpern and Rêgo (2007). -/
public theorem satDec_polyManyOneRed_kd45Satisfiability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kd45SatisfiabilityDec
    := by
  refine ⟨red ∘ Cslib.Complexity.Karp.reduce3,
    MetaMathlibExt.ComplexityTheory.IsPolyTime.comp Cslib.Complexity.Karp.isPolyTime_reduce3
      polyRed, fun x => ?_⟩
  rw [Cslib.Complexity.Karp.satDec_eq_sat3Dec_reduce3, Function.comp_apply]
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [Cslib.Complexity.Karp.reduce3, h]
    exact key_nil
  | some φ =>
    simp only [Cslib.Complexity.Karp.reduce3, h]
    exact key _ (Cslib.Complexity.Karp.is3_to3 φ)

end MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability
