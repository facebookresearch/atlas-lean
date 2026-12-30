/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.MinimumCircuitSize
public import CSLibExt.Computability.Complexity.RelativizedClasses
public import CSLibExt.Computability.Complexity.SearchProblems
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Cslib.Computability.Circuit.Shannon
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Search for truth tables of high circuit complexity

On the input $1^{2^n}$, the search problems below ask for the truth table of a Boolean function
of $n$ variables whose circuits are all large. One measures De Morgan circuits by their number of
gates, the other measures circuits with gates for a fixed oracle by their gates and wires together.

## Main definitions

* `truthTableSearch H`: search for the truth table of a function with the property `H`.
* `hardTruthTables s`: search for a truth table of De Morgan circuit complexity at least `s n`.
* `hardTruthTablesWithOracle O s`: the same for circuits with oracle gates for `O`.

## Main results

* `truthTableSearch_total`: every input has an answer.
* `truthTableSearch_replicate_iff`: the answers on $1^{2^n}$ when some function has the property.
* `exists_forall_lt_boolOracleCircuitSize`: a counting criterion for functions without small
  oracle circuits, for every oracle.
* `eventually_exists_le_complexity`, `eventually_exists_div_two_mul_le_complexity` and
  `eventually_exists_forall_le_boolOracleCircuitSize`: for the bounds $2^{\varepsilon n}$ with
  $\varepsilon < 1$, for both kinds of circuits, and $2^n / (2n)$, for De Morgan circuits, hard
  functions exist for all large $n$. So the answers to these problems on $1^{2^n}$ are then exactly
  the hard truth tables.
-/

@[expose] public section

namespace Cslib.HardTruthTables

open Cslib.Circuits Cslib.CircuitComplexityWanted Cslib.SearchProblemsWanted
open Cslib.Complexity.Classes Filter

/-- **Search for a truth table with a given property.** Let $H$ be a property of Boolean functions
of any number of variables. On the input $1^{2^n}$, when some function of $n$ variables has the
property $H$, the answers are the truth tables, of length $2^n$ and in lexicographic order
(`truthTable`), of the functions of $n$ variables with the property $H$. On every other input,
that is, when the input is not $1^{2^n}$ for any $n$ or no function of $n$ variables has the
property, the only answer is the one-bit string $1$.

Source: derived here. The answer outside the instances with a solution is a convention that makes
the relation total. -/
noncomputable def truthTableSearch (H : (n : ℕ) → ((Fin n → Bool) → Bool) → Prop) :
    SearchRel := by
  classical
  exact fun x y => decide
    ((∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
        x = List.replicate (2 ^ n) true ∧ H n f ∧ y = List.ofFn (truthTable f)) ∨
      (¬∃ (n : ℕ) (f : (Fin n → Bool) → Bool), x = List.replicate (2 ^ n) true ∧ H n f) ∧
        y = [true])

/-- **Constructing hard truth tables.** Let $s : \mathbb{N} \to \mathbb{R}$. On the input
$1^{2^n}$, output the truth table, of length $2^n$ and in lexicographic order, of a function
$f : \{0,1\}^n \to \{0,1\}$ whose circuit complexity is at least $s(n)$. Circuit complexity is the
least number of gates of a circuit computing $f$ with binary conjunctions and disjunctions,
negations and constants as gates; every gate counts, and inputs are free. On an input that is not
$1^{2^n}$ for any $n$, and on $1^{2^n}$ when no function of $n$ variables has complexity at least
$s(n)$, the only answer is the one-bit string $1$.

Source: [O. Korten, *The Hardest Explicit Construction*][korten2021hardest]
(not read; unverified), for the problem of constructing hard truth tables. The gate basis, the
order of the table and the answer on the remaining inputs are fixed here. -/
noncomputable def hardTruthTables (s : ℕ → ℝ) : SearchRel :=
  truthTableSearch fun n f => s n ≤ (complexity Boolean.interpretation (single f) : ℝ)

/-- **Constructing truth tables that are hard for oracle circuits.** Let $O$ be an oracle, a
function from bitstrings to truth values, and let $s : \mathbb{N} \to \mathbb{R}$. On the input
$1^{2^n}$, output the truth table, of length $2^n$ and in lexicographic order, of a function
$f : \{0,1\}^n \to \{0,1\}$ such that every Boolean oracle circuit computing $f$ with oracle $O$
has size at least $s(n)$. These circuits (`BoolOracleGate`) are lists of gates: input variables,
constants, negations, binary conjunctions and disjunctions, and oracle gates of any fan-in, which
apply $O$ to the string of their arguments. The size of a circuit is its number of gates plus its
number of wires. On an input that is not $1^{2^n}$ for any $n$, and on $1^{2^n}$ when there is no
such function of $n$ variables, the only answer is the one-bit string $1$.

Source: [O. Korten, *The Hardest Explicit Construction*][korten2021hardest]
(not read; unverified), for the problem relative to an oracle. The circuit model, the size measure,
the order of the table and the answer on the remaining inputs are fixed here. -/
noncomputable def hardTruthTablesWithOracle (O : List Bool → Bool) (s : ℕ → ℝ) : SearchRel :=
  truthTableSearch fun n f => ∀ C : List (BoolOracleGate n),
    (∀ x, boolOracleCircuitEval O C x = f x) → s n ≤ (boolOracleCircuitSize C : ℝ)

/-- **Truth-table search is total.** For every property $H$ of Boolean functions of any number of
variables, every input $x$ of the search problem `truthTableSearch H` has an answer.

Source: derived here. -/
theorem truthTableSearch_total (H : (n : ℕ) → ((Fin n → Bool) → Bool) → Prop) (x : List Bool) :
    ∃ y, truthTableSearch H x y = true := by
  by_cases h : ∃ (n : ℕ) (f : (Fin n → Bool) → Bool), x = List.replicate (2 ^ n) true ∧ H n f
  · obtain ⟨n, f, hx, hf⟩ := h
    refine ⟨List.ofFn (truthTable f), ?_⟩
    simp only [truthTableSearch, decide_eq_true_eq]
    exact Or.inl ⟨n, f, hx, hf, rfl⟩
  · refine ⟨[true], ?_⟩
    simp only [truthTableSearch, decide_eq_true_eq]
    exact Or.inr ⟨h, trivial⟩

/-- **Answers of truth-table search.** Let $H$ be a property of Boolean functions of any number of
variables, and suppose that some function of $n$ variables has it. Then a string $y$ is an answer
of `truthTableSearch H` on the input $1^{2^n}$ if and only if $y$ is the truth table of a function
of $n$ variables with the property $H$.

Source: derived here. -/
theorem truthTableSearch_replicate_iff {H : (n : ℕ) → ((Fin n → Bool) → Bool) → Prop} {n : ℕ}
    (h : ∃ f, H n f) (y : List Bool) :
    truthTableSearch H (List.replicate (2 ^ n) true) y = true ↔
      ∃ f, H n f ∧ y = List.ofFn (truthTable f) := by
  obtain ⟨f₀, hf₀⟩ := h
  simp only [truthTableSearch, decide_eq_true_eq]
  constructor
  · rintro (⟨m, f, hx, hf, hy⟩ | ⟨hno, -⟩)
    · obtain rfl : n = m := Nat.pow_right_injective le_rfl (by simpa using congrArg List.length hx)
      exact ⟨f, hf, hy⟩
    · exact absurd ⟨n, f₀, rfl, hf₀⟩ hno
  · rintro ⟨f, hf, hy⟩
    exact Or.inl ⟨n, f, rfl, hf, hy⟩

/-! ### Counting oracle circuits -/

-- A circuit of size at most `s` is written as a word of `s` letters: a letter is the operation
-- of a gate, with the input variable for an input gate, or a predecessor index, where the index
-- `s` stands for every index that is not smaller.
private abbrev Letter (n s : ℕ) := (Fin n ⊕ Fin 6) ⊕ Fin (s + 1)

private def gateOf {n : ℕ} : Fin n ⊕ Fin 6 → List ℕ → BoolOracleGate n
  | .inl i, _ => .var i
  | .inr 0, _ => .const false
  | .inr 1, _ => .const true
  | .inr 2, as => .notGate (as.getD 0 0)
  | .inr 3, as => .andGate (as.getD 0 0) (as.getD 1 0)
  | .inr 4, as => .orGate (as.getD 0 0) (as.getD 1 0)
  | .inr 5, as => .queryGate as

-- Reads a word from the right: the indices not yet used by a gate, and the gates.
private def parse {n s : ℕ} : List (Letter n s) → List ℕ × List (BoolOracleGate n)
  | [] => ([], [])
  | .inl op :: w => ([], gateOf op (parse w).1 :: (parse w).2)
  | .inr a :: w => (a.val :: (parse w).1, (parse w).2)

private def index (s a : ℕ) : Fin (s + 1) := ⟨min a s, by omega⟩

private def clamp {n : ℕ} (s : ℕ) : BoolOracleGate n → BoolOracleGate n
  | .var i => .var i
  | .const b => .const b
  | .notGate a => .notGate (min a s)
  | .andGate a b => .andGate (min a s) (min b s)
  | .orGate a b => .orGate (min a s) (min b s)
  | .queryGate as => .queryGate (as.map (min · s))

private def spell {n : ℕ} (s : ℕ) : BoolOracleGate n → List (Letter n s)
  | .var i => [.inl (.inl i)]
  | .const false => [.inl (.inr 0)]
  | .const true => [.inl (.inr 1)]
  | .notGate a => [.inl (.inr 2), .inr (index s a)]
  | .andGate a b => [.inl (.inr 3), .inr (index s a), .inr (index s b)]
  | .orGate a b => [.inl (.inr 4), .inr (index s a), .inr (index s b)]
  | .queryGate as => .inl (.inr 5) :: as.map fun a => .inr (index s a)

private theorem parse_indices {n s : ℕ} (as : List ℕ) (w : List (Letter n s)) :
    parse (as.map (fun a => .inr (index s a)) ++ w) =
      (as.map (min · s) ++ (parse w).1, (parse w).2) := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.map_cons, List.cons_append, parse, ih]; rfl

private theorem parse_spell {n s : ℕ} (g : BoolOracleGate n) (w : List (Letter n s))
    (hw : (parse w).1 = []) : parse (spell s g ++ w) = ([], clamp s g :: (parse w).2) := by
  cases g with
  | const b => cases b <;> simp [spell, parse, gateOf, clamp]
  | queryGate as => simp [spell, parse, gateOf, clamp, parse_indices, hw]
  | _ => simp [spell, parse, gateOf, clamp, index]

private theorem parse_flatMap_spell {n s : ℕ} (C : List (BoolOracleGate n)) :
    parse (C.flatMap (spell s)) = ([], C.map (clamp s)) := by
  induction C with
  | nil => rfl
  | cons g C ih => rw [List.flatMap_cons, parse_spell g _ (by rw [ih]), ih, List.map_cons]

private theorem length_spell {n s : ℕ} (g : BoolOracleGate n) : (spell s g).length = g.cost := by
  cases g with
  | const b => cases b <;> rfl
  | queryGate as => simp [spell, BoolOracleGate.cost]
  | _ => rfl

private theorem length_flatMap_spell {n s : ℕ} (C : List (BoolOracleGate n)) :
    (C.flatMap (spell s)).length = boolOracleCircuitSize C := by
  simp [List.length_flatMap, length_spell, boolOracleCircuitSize]

private theorem values_append {n : ℕ} (O : List Bool → Bool) (C : List (BoolOracleGate n))
    (g : BoolOracleGate n) (x : Fin n → Bool) :
    boolOracleCircuitValues O (C ++ [g]) x =
      boolOracleCircuitValues O C x ++ [g.value O x (boolOracleCircuitValues O C x)] := by
  simp [boolOracleCircuitValues]

private theorem length_values {n : ℕ} (O : List Bool → Bool) (C : List (BoolOracleGate n))
    (x : Fin n → Bool) : (boolOracleCircuitValues O C x).length = C.length := by
  induction C using List.reverseRecOn with
  | nil => rfl
  | append_singleton C g ih => simp [values_append, ih]

private theorem length_le_size {n : ℕ} (C : List (BoolOracleGate n)) :
    C.length ≤ boolOracleCircuitSize C := by
  rw [boolOracleCircuitSize, ← List.length_map (f := BoolOracleGate.cost)]
  refine List.length_le_sum_of_one_le _ fun c hc => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hc
  cases g <;> simp [BoolOracleGate.cost]

private theorem value_clamp {n s : ℕ} (O : List Bool → Bool) (g : BoolOracleGate n)
    (x : Fin n → Bool) (vs : List Bool) (hvs : vs.length ≤ s) :
    (clamp s g).value O x vs = g.value O x vs := by
  have h (a : ℕ) : vs.getD (min a s) false = vs.getD a false := by
    rcases le_total a s with ha | ha
    · rw [min_eq_left ha]
    · rw [min_eq_right ha, List.getD_eq_default _ _ hvs, List.getD_eq_default _ _ (hvs.trans ha)]
  cases g <;> simp only [clamp, BoolOracleGate.value, h, List.map_map, Function.comp_def]

private theorem values_clamp {n s : ℕ} (O : List Bool → Bool) (C : List (BoolOracleGate n))
    (x : Fin n → Bool) (hC : C.length ≤ s) :
    boolOracleCircuitValues O (C.map (clamp s)) x = boolOracleCircuitValues O C x := by
  induction C using List.reverseRecOn with
  | nil => rfl
  | append_singleton C g ih =>
    rw [List.length_append] at hC
    have hC' : C.length ≤ s := by omega
    rw [List.map_append, List.map_singleton, values_append, values_append, ih hC',
      value_clamp O g x _ (by rwa [length_values])]

private theorem exists_word {n s : ℕ} (O : List Bool → Bool) (C : List (BoolOracleGate n))
    (hC : boolOracleCircuitSize C ≤ s) :
    ∃ w : Fin s → Letter n s, ∀ x,
      boolOracleCircuitEval O (parse (List.ofFn w)).2 x = boolOracleCircuitEval O C x := by
  let l : List (Letter n s) :=
    (List.replicate (s - boolOracleCircuitSize C) 0).map (fun a => .inr (index s a)) ++
      C.flatMap (spell s)
  have hl : l.length = s := by
    simp only [l, List.length_append, List.length_map, List.length_replicate,
      length_flatMap_spell]
    omega
  refine ⟨fun i => l.get (i.cast hl.symm), fun x => ?_⟩
  have hw : List.ofFn (fun i : Fin s => l.get (i.cast hl.symm)) = l :=
    List.ext_getElem (by simp [hl]) (by simp)
  rw [hw, parse_indices, parse_flatMap_spell, boolOracleCircuitEval, boolOracleCircuitEval,
    values_clamp O C x ((length_le_size C).trans hC)]

/-- **Counting criterion for functions without small oracle circuits.** Let $O$ be an oracle, a
function from bitstrings to truth values, and let $n$ and $s$ be natural numbers with
$(n + s + 7)^s < 2^{2^n}$. Then there is a function $f : \{0,1\}^n \to \{0,1\}$ such that every
Boolean oracle circuit computing $f$ with oracle $O$ has size, its number of gates plus its number
of wires, greater than $s$.

Source: derived here, by Shannon's counting argument for circuits with oracle gates. -/
theorem exists_forall_lt_boolOracleCircuitSize (O : List Bool → Bool) {n s : ℕ}
    (h : (n + s + 7) ^ s < 2 ^ 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, ∀ C : List (BoolOracleGate n),
      (∀ x, boolOracleCircuitEval O C x = f x) → s < boolOracleCircuitSize C := by
  by_contra! hsmall
  have hsurj : Function.Surjective fun w : Fin s → Letter n s =>
      boolOracleCircuitEval O (parse (List.ofFn w)).2 := by
    intro f
    obtain ⟨C, hC, hs⟩ := hsmall f
    obtain ⟨w, hw⟩ := exists_word O C hs
    exact ⟨w, funext fun x => (hw x).trans (hC x)⟩
  have hcard := Fintype.card_le_of_surjective _ hsurj
  simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hcard
  rw [show n + 6 + (s + 1) = n + s + 7 by omega] at hcard
  omega

/-! ### Hard functions exist for all large numbers of variables -/

private theorem add_seven_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n + 7 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem eventually_succ_mul_lt {ε : ℝ} (hε : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * 2 ^ (ε * n) < 2 ^ n := by
  have hr : (1 : ℝ) < 2 ^ (1 - ε) := Real.one_lt_rpow one_lt_two (by linarith)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_ge_atTop 1] with n hn hn1
  have hpow : (0 : ℝ) < (2 ^ (1 - ε)) ^ n := by positivity
  rw [div_lt_iff₀ hpow, pow_one] at hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have heq : (2 : ℝ) ^ n = (2 ^ (1 - ε)) ^ n * 2 ^ (ε * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add two_pos]
    congr 1
    ring
  rw [heq]
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

private theorem eventually_exists_lt_complexity :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → Bool,
      (2 : ℝ) ^ n / n < complexity Boolean.interpretation (single f) := by
  obtain ⟨N, hN⟩ := Shannon.exists_hard_function Boolean.interpretation (by
    intro op
    cases op <;> simp)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨f, hf⟩ := hN n hn
  obtain ⟨c, hc, hsize⟩ :=
    exists_computes_size_eq_complexity (I := Boolean.interpretation) (f := single f)
  exact ⟨f, by simpa [hsize] using hf c hc⟩

/-- **Functions of circuit complexity at least $2^{\varepsilon n}$ exist.** Let
$\varepsilon < 1$ be a real number. For all large enough $n$ there is a function
$f : \{0,1\}^n \to \{0,1\}$ of circuit complexity at least $2^{\varepsilon n}$, counting the gates
of circuits with binary conjunctions and disjunctions, negations and constants.

Source: derived here, from CSLib's form of Shannon's lower bound. -/
theorem eventually_exists_le_complexity {ε : ℝ} (hε : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → Bool,
      (2 : ℝ) ^ (ε * n) ≤ complexity Boolean.interpretation (single f) := by
  filter_upwards [eventually_exists_lt_complexity, eventually_succ_mul_lt hε,
    eventually_ge_atTop 1] with n hf hn hn1
  obtain ⟨f, hf⟩ := hf
  refine ⟨f, le_trans ?_ hf.le⟩
  rw [le_div_iff₀ (by exact_mod_cast hn1)]
  have : (0 : ℝ) < 2 ^ (ε * n) := by positivity
  linarith

/-- **Functions of circuit complexity at least $2^n / (2n)$ exist.** For all large enough $n$ there
is a function $f : \{0,1\}^n \to \{0,1\}$ of circuit complexity at least $2^n / (2n)$, counting the
gates of circuits with binary conjunctions and disjunctions, negations and constants.

Source: derived here, from CSLib's form of Shannon's lower bound. -/
theorem eventually_exists_div_two_mul_le_complexity :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → Bool,
      (2 : ℝ) ^ n / (2 * n) ≤ complexity Boolean.interpretation (single f) := by
  filter_upwards [eventually_exists_lt_complexity, eventually_ge_atTop 1] with n hf hn1
  obtain ⟨f, hf⟩ := hf
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨f, le_trans ?_ hf.le⟩
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- **Functions without oracle circuits of size below $2^{\varepsilon n}$ exist.** Let $O$ be an
oracle, a function from bitstrings to truth values, and let $\varepsilon < 1$ be a real number.
For all large enough $n$ there is a function $f : \{0,1\}^n \to \{0,1\}$ such that every Boolean
oracle circuit computing $f$ with oracle $O$ has size, its number of gates plus its number of
wires, at least $2^{\varepsilon n}$.

Source: derived here, by Shannon's counting argument for circuits with oracle gates. -/
theorem eventually_exists_forall_le_boolOracleCircuitSize (O : List Bool → Bool) {ε : ℝ}
    (hε : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → Bool, ∀ C : List (BoolOracleGate n),
      (∀ x, boolOracleCircuitEval O C x = f x) →
        (2 : ℝ) ^ (ε * n) ≤ boolOracleCircuitSize C := by
  filter_upwards [eventually_succ_mul_lt hε, eventually_ge_atTop 4] with n hn hn4
  let s := ⌊(2 : ℝ) ^ (ε * n)⌋₊
  have hs : (s : ℝ) ≤ 2 ^ (ε * n) := Nat.floor_le (by positivity)
  have hmul : (n + 1) * s < 2 ^ n := by
    have : ((n : ℝ) + 1) * s < 2 ^ n := (mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hn
    exact_mod_cast this
  have hbase : n + s + 7 ≤ 2 ^ (n + 1) := by
    have : s ≤ (n + 1) * s := Nat.le_mul_of_pos_left s n.succ_pos
    rw [pow_succ]
    have := add_seven_le_two_pow hn4
    omega
  obtain ⟨f, hf⟩ := exists_forall_lt_boolOracleCircuitSize O (n := n) (s := s) <|
    calc (n + s + 7) ^ s ≤ (2 ^ (n + 1)) ^ s := Nat.pow_le_pow_left hbase s
      _ = 2 ^ ((n + 1) * s) := (pow_mul _ _ _).symm
      _ < 2 ^ 2 ^ n := Nat.pow_lt_pow_right one_lt_two hmul
  refine ⟨f, fun C hC => ((Nat.lt_floor_add_one _).le.trans ?_)⟩
  exact_mod_cast hf C hC

end Cslib.HardTruthTables
