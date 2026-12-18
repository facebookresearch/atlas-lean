/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.PRF
public import CSLibExt.Crypto.Framework.Advantage
public import CSLibExt.Crypto.Framework.Presampling
public import CSLibExt.Crypto.Framework.Negligible

/-!
# Several independent keys of a pseudorandom function

Let `F : K → X → Y` be a keyed function on finite types, with `K` and `Y` nonempty and decidable
equality on `X`, and let `Q` be a natural number. The `Q`-wise parallel composition `multiKey F Q`
(the multi-oracle family of Bellare, Canetti and Krawczyk, the parallel composition of Boneh and
Shoup) is the keyed function with keys `ks : Fin Q → K` and inputs `(j, x) : Fin Q × X` whose value
at `(j, x)` is `F (ks j) x`. A PRF distinguisher `D` against it, with coins in a finite nonempty
type `S`, is a distinguisher against `Q` oracles: its query `(j, x)` asks the oracle at position `j`
for its value at `x`, and its number of queries counts the queries to all the oracles. Its PRF
advantage `prfAdvantage (multiKey F Q) D` compares the oracles `F (ks 0), …, F (ks (Q - 1))`, for
`Q` independent uniform keys, with `Q` independent uniformly random functions `X → Y` (a uniformly
random function on `Fin Q × X`). This file proves the hybrid argument over the keys for
adaptive distinguishers (`OracleComp`).

* `multiKeyHybrid F D i`: in hybrid `i` the oracles at the positions `j < i` are independent
  uniformly random functions and the others are `F` under independent uniform keys. Hybrid `0` is
  the real world of the multi-key experiment (`multiKeyHybrid_zero`) and every hybrid `i ≥ Q` is
  its random world (`multiKeyHybrid_of_le`).
* `multiKeyReduction F t D i`: the PRF distinguisher against `F` that plants its oracle at position
  `i` (`multiKeyPlant`). Its coins are `Q` keys `ks`, coins `s` of `D` and a tape of `t` elements of
  `Y`. It runs `D s` and answers a query `(j, x)` with `j < i` from a table of its answers to the
  queries at positions below `i`: the `n`-th such query (counting from `0`, repeated queries
  included) that the table does not answer gets the tape entry `n`, which the table records, as
  `OracleComp.runLazy` answers, and if the tape has no entry `n` the reduction stops with output
  `0`. It answers a query `(i, x)` by querying its own oracle at `x`, and a query `(j, x)` with
  `j > i` by `F (ks j) x`. If every `D s` makes at most `t` queries along every path, its real world
  is hybrid `i` (`prfReal_multiKeyReduction`) and its random world is hybrid `i + 1`
  (`prfRand_multiKeyReduction`): the tape answers as a uniformly random function does
  (`OracleComp.map_runLazy_empty`), and the key or the function at the planted position is
  independent of the others (`uniformOfFintype_map_apply_eq_bind`).
* `prfAdvantage_multiKey_le_sum` (the hybrid argument, `advantage_le_sum`): under that query bound,
  the multi-key advantage is at most the sum over `i < Q` of the PRF advantages of the reductions
  `multiKeyReduction F t D i`, so at most `Q` times the largest of them.
* `multiKeyReductionUniform F t D m`, for `m ≥ 1`, also draws its position `i < m` uniformly; a
  position `i ≥ Q` plants the oracle nowhere. `prfAdvantage_multiKey_eq_mul` (the hybrid step,
  `advantage_hybrid_uniform`): under the same query bound and for `Q ≤ m`, the multi-key advantage
  is exactly `m` times its PRF advantage.
* `isQueryBounded_multiKeyReduction` and `isQueryBounded_multiKeyReductionUniform`: if every `D s`
  makes at most `q` queries along every path, so does every reduction `multiKeyReduction F t D i`
  and every reduction `multiKeyReductionUniform F t D m`, whatever its coins.
* `prfSecure_multiKey`: let the number of keys at `n` be `Q.eval n` for a polynomial `Q` with
  natural coefficients, let `t n` be a query budget, and let the classes of admissible
  distinguisher families be parameters, as in `CSLibExt.Crypto.Framework.Asymptotic`. If every
  admissible multi-key family `D` makes at most `t n` queries along every path and its family of
  reductions `n ↦ multiKeyReductionUniform (F n) (t n) (D n) (Q.eval n + 1)` is admissible, then PRF
  security of `F` against the admissible PRF distinguishers (`PRFSecure`) implies PRF security of
  the parallel compositions against the admissible multi-key families.
  `prfSecure_multiKey_of_queryBounded` is the instance for the families making at most `t n`
  queries along every path, with no other restriction, whose hypothesis on the reductions holds.
* `multiKey_prf_of_prf`: both statements, the first with the tape length equal to the query bound.

The hybrids put the random functions first; Bellare, Canetti and Krawczyk put the instances of `F`
first. Their Lemma 3.3 is stated for `F` with domain `{0,1}^b` and with keys and outputs in
`{0,1}^k`; here `K`, `X` and `Y` are any finite types as above. The asymptotic reduction draws its
position below `Q.eval n + 1`, so that it has coins also when `Q.eval n = 0`.

The reductions preserve the query bound; the framework does not model their running time. The
asymptotic statement takes the admissibility of the reductions as a hypothesis, which by itself says
nothing about running time.

## References

* M. Bellare, R. Canetti and H. Krawczyk, *Pseudorandom functions revisited: the cascade
  construction and its concrete security*, Proceedings of the 37th Annual Symposium on Foundations
  of Computer Science (FOCS 1996), IEEE, 1996; full version, October 2005, Section 3 (the
  multi-oracle families and Lemma 3.3) and Appendix B (the proof of Lemma 3.3).
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 4.4.2 (efficient implementation of random functions) and Exercise 4.26 (parallel
  composition of PRFs).
-/

@[expose] public section

namespace Cslib.Crypto.PRF

open Finset Cslib.Crypto.Framework Cslib.Crypto.Framework.LazySampling

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

universe u₁ u₂ u₃ u₄

section MultiKey

variable {K X Y S : Type*}

-- The `Q`-wise parallel composition of `F`: a key is a vector `ks` of `Q` keys of `F`, an input
-- is a pair `(j, x)` of a position `j < Q` and an input `x` of `F`, and the output is `F (ks j) x`.
def multiKey (F : K → X → Y) (Q : ℕ) (ks : Fin Q → K) (p : Fin Q × X) : Y :=
  F (ks p.1) p.2

variable {Q : ℕ}

-- The oracle of hybrid `i`: the positions below `i` are the functions `fs`, and the others are
-- `F` under the keys `ks`.
def multiKeyHybridOracle (F : K → X → Y) (i : ℕ) (ks : Fin Q → K) (fs : Fin Q → X → Y)
    (p : Fin Q × X) : Y :=
  if (p.1 : ℕ) < i then fs p.1 p.2 else F (ks p.1) p.2

-- The reduction's simulation of the `Q` oracles for an algorithm `c` with queries `(j, x)`. A
-- query at a position `j < i` is answered from a lazily filled table, the `n`-th such query (from
-- `0`) by the tape entry `tape n` when the table has no answer for it yet, as `OracleComp.runLazy`
-- answers; a query `(i, x)` becomes the query `x` to the reduction's own oracle; a query at a
-- position `j > i` is answered by `F (ks j) x`. If the tape runs out, the simulation stops with
-- output `false`.
def multiKeyPlant [DecidableEq X] (F : K → X → Y) (i : ℕ) (ks : Fin Q → K) {t : ℕ}
    (tape : Fin t → Y) :
    ℕ → Table (Fin Q × X) Y → OracleComp (Fin Q × X) Y Bool → OracleComp X Y Bool
  | _, _, .pure b => .pure b
  | n, T, .liftBind p k =>
    if (p.1 : ℕ) < i then
      match T p with
      | some y => multiKeyPlant F i ks tape (n + 1) T (k y)
      | none =>
        if h : n < t then
          multiKeyPlant F i ks tape (n + 1) (Function.update T p (some (tape ⟨n, h⟩)))
            (k (tape ⟨n, h⟩))
        else .pure false
    else if (p.1 : ℕ) = i then .liftBind p.2 fun y => multiKeyPlant F i ks tape n T (k y)
    else multiKeyPlant F i ks tape n T (k (F (ks p.1) p.2))

-- The reduction with its oracle planted at position `i`, a PRF distinguisher against `F`. Its
-- coins are keys `ks : Fin Q → K`, coins `s` of `D` and a tape of `t` presampled answers; it runs
-- `D s`, answering its queries as `multiKeyPlant` does, from the empty table.
def multiKeyReduction [DecidableEq X] (F : K → X → Y) (t : ℕ)
    (D : S → OracleComp (Fin Q × X) Y Bool) (i : ℕ) (τ : (Fin Q → K) × S × (Fin t → Y)) :
    OracleComp X Y Bool :=
  multiKeyPlant F i τ.1 τ.2.2 0 Table.empty (D τ.2.1)

-- The reduction that draws the position `i < m` of its oracle with its coins.
def multiKeyReductionUniform [DecidableEq X] (F : K → X → Y) (t : ℕ)
    (D : S → OracleComp (Fin Q × X) Y Bool) (m : ℕ)
    (ω : Fin m × (Fin Q → K) × S × (Fin t → Y)) : OracleComp X Y Bool :=
  multiKeyReduction F t D ω.1 ω.2

-- Hybrid `i`: draw keys `ks`, coins `s` and functions `fs` uniformly, and run `D s` against
-- `multiKeyHybridOracle F i ks fs`.
noncomputable def multiKeyHybrid [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [Fintype S] [Nonempty S] (F : K → X → Y)
    (D : S → OracleComp (Fin Q × X) Y Bool) (i : ℕ) : PMF Bool :=
  (U (Fin Q → K)).bind fun ks => (U S).bind fun s =>
    (U (Fin Q → X → Y)).map fun fs => (D s).run (multiKeyHybridOracle F i ks fs)

/-! ### Answering some queries locally -/

-- Answer the queries `p` with `h p = some y` by `y`, and pass the others on.
private def answerSome {P : Type*} {α : Type*} (h : P → Option Y) :
    OracleComp P Y α → OracleComp P Y α
  | .pure a => .pure a
  | .liftBind p k =>
    match h p with
    | some y => answerSome h (k y)
    | none => .liftBind p fun y => answerSome h (k y)

private theorem run_answerSome {P : Type*} {α : Type*} (h : P → Option Y) (W : P → Y) :
    ∀ c : OracleComp P Y α, (answerSome h c).run W = c.run fun p => (h p).getD (W p)
  | .pure _ => rfl
  | .liftBind p k => by
    cases hp : h p with
    | some y =>
      simp only [answerSome, hp, OracleComp.run, Option.getD_some]
      exact run_answerSome h W (k y)
    | none =>
      simp only [answerSome, hp, OracleComp.run, Option.getD_none]
      exact run_answerSome h W (k (W p))

private theorem isQueryBounded_answerSome {P : Type*} {α : Type*} (h : P → Option Y) :
    ∀ {q : ℕ} {c : OracleComp P Y α}, FreeM.IsQueryBounded q c →
      FreeM.IsQueryBounded q (answerSome h c)
  | _, .pure _, _ => trivial
  | 0, .liftBind _ _, hc => hc.elim
  | q + 1, .liftBind p k, hc => by
    cases hp : h p with
    | some y =>
      simp only [answerSome, hp]
      exact (isQueryBounded_answerSome h (hc y)).mono (Nat.le_succ q)
    | none =>
      simp only [answerSome, hp]
      exact fun y => isQueryBounded_answerSome h (hc y)

/-! ### The planting simulation -/

-- The answers of `multiKeyPlant` other than its lazily answered ones: none below position `i`,
-- the planted oracle `g` at position `i`, and `F (ks j)` at a position `j > i`.
def multiKeyPlantAnswer (F : K → X → Y) (i : ℕ) (g : X → Y) (ks : Fin Q → K) (p : Fin Q × X) :
    Option Y :=
  if (p.1 : ℕ) < i then none else if (p.1 : ℕ) = i then some (g p.2) else some (F (ks p.1) p.2)

-- The oracle that `multiKeyPlant` simulates when the lazily answered positions are the function
-- `W`.
def multiKeyPlantOracle (F : K → X → Y) (i : ℕ) (g : X → Y) (ks : Fin Q → K) (W : Fin Q × X → Y)
    (p : Fin Q × X) : Y :=
  if (p.1 : ℕ) < i then W p else if (p.1 : ℕ) = i then g p.2 else F (ks p.1) p.2

theorem multiKeyPlantAnswer_getD (F : K → X → Y) (i : ℕ) (g : X → Y) (ks : Fin Q → K)
    (W : Fin Q × X → Y) (p : Fin Q × X) :
    (multiKeyPlantAnswer F i g ks p).getD (W p) = multiKeyPlantOracle F i g ks W p := by
  unfold multiKeyPlantAnswer multiKeyPlantOracle
  split_ifs <;> rfl

-- Run against the oracle `g`, the simulation is the run against the lazy table of the algorithm
-- that answers the queries at positions `j ≥ i` itself.
private theorem run_multiKeyPlant [DecidableEq X] (F : K → X → Y) (i : ℕ) (ks : Fin Q → K)
    {t : ℕ} (tape : Fin t → Y) (g : X → Y) :
    ∀ (c : OracleComp (Fin Q × X) Y Bool) (n : ℕ) (T : Table (Fin Q × X) Y),
      (multiKeyPlant F i ks tape n T c).run g =
        OracleComp.runLazy tape false n T (answerSome (multiKeyPlantAnswer F i g ks) c)
  | .pure _, _, _ => rfl
  | .liftBind p k, n, T => by
    by_cases hlt : (p.1 : ℕ) < i
    · have ha : multiKeyPlantAnswer F i g ks p = none := by simp [multiKeyPlantAnswer, hlt]
      cases hT : T p with
      | some y =>
        simp only [multiKeyPlant, hlt, ↓reduceIte, hT, answerSome, ha]
        rw [OracleComp.runLazy_liftBind_of_some tape false n _ hT]
        exact run_multiKeyPlant F i ks tape g (k y) (n + 1) T
      | none =>
        by_cases hn : n < t
        · simp only [multiKeyPlant, hlt, ↓reduceIte, hT, hn, ↓reduceDIte, answerSome, ha]
          rw [OracleComp.runLazy_liftBind_of_none tape false hn _ hT]
          exact run_multiKeyPlant F i ks tape g _ (n + 1) _
        · simp only [multiKeyPlant, hlt, ↓reduceIte, hT, hn, ↓reduceDIte, answerSome, ha,
            OracleComp.runLazy, OracleComp.run]
    · by_cases heq : (p.1 : ℕ) = i
      · have ha : multiKeyPlantAnswer F i g ks p = some (g p.2) := by
          simp [multiKeyPlantAnswer, heq]
        simp only [multiKeyPlant, heq, lt_self_iff_false, ↓reduceIte, answerSome, ha,
          OracleComp.run]
        exact run_multiKeyPlant F i ks tape g (k (g p.2)) n T
      · have ha : multiKeyPlantAnswer F i g ks p = some (F (ks p.1) p.2) := by
          simp [multiKeyPlantAnswer, hlt, heq]
        simp only [multiKeyPlant, hlt, heq, ↓reduceIte, answerSome, ha]
        exact run_multiKeyPlant F i ks tape g (k (F (ks p.1) p.2)) n T

-- The simulation makes at most as many queries as the simulated algorithm.
theorem isQueryBounded_multiKeyPlant [DecidableEq X] (F : K → X → Y) (i : ℕ) (ks : Fin Q → K)
    {t : ℕ} (tape : Fin t → Y) :
    ∀ {q : ℕ} {c : OracleComp (Fin Q × X) Y Bool} (n : ℕ) (T : Table (Fin Q × X) Y),
      FreeM.IsQueryBounded q c → FreeM.IsQueryBounded q (multiKeyPlant F i ks tape n T c)
  | _, .pure _, _, _, _ => trivial
  | 0, .liftBind _ _, _, _, hc => hc.elim
  | q + 1, .liftBind p k, n, T, hc => by
    by_cases hlt : (p.1 : ℕ) < i
    · cases hT : T p with
      | some y =>
        simp only [multiKeyPlant, hlt, ↓reduceIte, hT]
        exact (isQueryBounded_multiKeyPlant F i ks tape (n + 1) T (hc y)).mono (Nat.le_succ q)
      | none =>
        by_cases hn : n < t
        · simp only [multiKeyPlant, hlt, ↓reduceIte, hT, hn, ↓reduceDIte]
          exact (isQueryBounded_multiKeyPlant F i ks tape (n + 1) _ (hc _)).mono (Nat.le_succ q)
        · simp only [multiKeyPlant, hlt, ↓reduceIte, hT, hn, ↓reduceDIte]
          trivial
    · by_cases heq : (p.1 : ℕ) = i
      · simp only [multiKeyPlant, heq, lt_self_iff_false, ↓reduceIte]
        exact fun y => isQueryBounded_multiKeyPlant F i ks tape n T (hc y)
      · simp only [multiKeyPlant, hlt, heq, ↓reduceIte]
        exact (isQueryBounded_multiKeyPlant F i ks tape n T (hc _)).mono (Nat.le_succ q)

/-! ### The oracles of the simulation and of the hybrids -/

-- With the key `ks i` at the planted position `i < Q`, the simulated oracle is hybrid `i`'s.
theorem multiKeyPlantOracle_key (F : K → X → Y) {i : ℕ} (hi : i < Q) (ks : Fin Q → K)
    (fs : Fin Q → X → Y) :
    multiKeyPlantOracle F i (F (ks ⟨i, hi⟩)) ks (Function.uncurry fs) =
      multiKeyHybridOracle F i ks fs := by
  funext p
  unfold multiKeyPlantOracle multiKeyHybridOracle
  by_cases hlt : (p.1 : ℕ) < i
  · simp only [hlt, ↓reduceIte]
    rfl
  · by_cases heq : (p.1 : ℕ) = i
    · have hp : p.1 = ⟨i, hi⟩ := Fin.ext heq
      simp only [hp, lt_self_iff_false, ↓reduceIte]
    · simp only [hlt, heq, ↓reduceIte]

-- With the function `fs i` at the planted position `i < Q`, the simulated oracle is hybrid
-- `i + 1`'s.
theorem multiKeyPlantOracle_fun (F : K → X → Y) {i : ℕ} (hi : i < Q) (ks : Fin Q → K)
    (fs : Fin Q → X → Y) :
    multiKeyPlantOracle F i (fs ⟨i, hi⟩) ks (Function.uncurry fs) =
      multiKeyHybridOracle F (i + 1) ks fs := by
  funext p
  unfold multiKeyPlantOracle multiKeyHybridOracle
  by_cases hlt : (p.1 : ℕ) < i
  · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte]
    rfl
  · by_cases heq : (p.1 : ℕ) = i
    · have hp : p.1 = ⟨i, hi⟩ := Fin.ext heq
      simp only [hp, lt_self_iff_false, Nat.lt_succ_self, ↓reduceIte]
    · have hnlt : ¬ (p.1 : ℕ) < i + 1 := by omega
      simp only [hlt, heq, hnlt, ↓reduceIte]

-- A position `i ≥ Q` plants nothing: the simulated oracle is the random one.
theorem multiKeyPlantOracle_of_le (F : K → X → Y) {i : ℕ} (hi : Q ≤ i) (g : X → Y)
    (ks : Fin Q → K) (fs : Fin Q → X → Y) :
    multiKeyPlantOracle F i g ks (Function.uncurry fs) = Function.uncurry fs := by
  funext p
  simp only [multiKeyPlantOracle, lt_of_lt_of_le p.1.2 hi, ↓reduceIte]

theorem multiKeyHybridOracle_of_le (F : K → X → Y) {i : ℕ} (hi : Q ≤ i) (ks : Fin Q → K)
    (fs : Fin Q → X → Y) : multiKeyHybridOracle F i ks fs = Function.uncurry fs := by
  funext p
  simp only [multiKeyHybridOracle, lt_of_lt_of_le p.1.2 hi, ↓reduceIte]
  rfl

theorem multiKeyHybridOracle_zero (F : K → X → Y) (ks : Fin Q → K) (fs : Fin Q → X → Y) :
    multiKeyHybridOracle F 0 ks fs = multiKey F Q ks := by
  funext p
  simp only [multiKeyHybridOracle, Nat.not_lt_zero, ↓reduceIte, multiKey]

-- The simulated oracle does not read the key at the planted position.
theorem multiKeyPlantOracle_update_key (F : K → X → Y) {i : ℕ} (hi : i < Q) (g : X → Y)
    (ks : Fin Q → K) (b : K) (W : Fin Q × X → Y) :
    multiKeyPlantOracle F i g (Function.update ks ⟨i, hi⟩ b) W =
      multiKeyPlantOracle F i g ks W := by
  funext p
  unfold multiKeyPlantOracle
  split_ifs with hlt heq
  · rfl
  · rfl
  · rw [Function.update_of_ne fun h => heq (by rw [h])]

-- Nor the random function at the planted position.
theorem multiKeyPlantOracle_update_fun (F : K → X → Y) {i : ℕ} (hi : i < Q) (g : X → Y)
    (ks : Fin Q → K) (fs : Fin Q → X → Y) (b : X → Y) :
    multiKeyPlantOracle F i g ks (Function.uncurry (Function.update fs ⟨i, hi⟩ b)) =
      multiKeyPlantOracle F i g ks (Function.uncurry fs) := by
  funext p
  unfold multiKeyPlantOracle
  split_ifs with hlt
  · change Function.update fs ⟨i, hi⟩ b p.1 p.2 = fs p.1 p.2
    rw [Function.update_of_ne fun h => (lt_irrefl i) (by rw [h] at hlt; exact hlt)]
  · rfl
  · rfl

/-! ### Each reduction runs two consecutive hybrids -/

section Hybrids

variable [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype S] [Nonempty S]

-- A function of a uniformly random function on `Fin Q × X` is the same function of `Q`
-- independent uniformly random functions on `X`.
private theorem map_uniform_uncurry {γ : Type*} (φ : (Fin Q × X → Y) → γ) :
    (U (Fin Q × X → Y)).map φ = (U (Fin Q → X → Y)).map fun fs => φ (Function.uncurry fs) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin Q) X Y).symm,
    PMF.map_comp]
  rfl

-- `uniformOfFintype_map_apply_eq_bind` for a function with values in distributions, composed
-- with sampling from them.
private theorem uniform_bind_bind_apply {α γ : Type*} [Fintype α] [Nonempty α] (j : Fin Q)
    (Ψ : α → (Fin Q → α) → PMF γ) (hΨ : ∀ a v b, Ψ a (Function.update v j b) = Ψ a v) :
    ((U α).bind fun a => (U (Fin Q → α)).bind (Ψ a)) =
      (U (Fin Q → α)).bind fun v => Ψ (v j) v := by
  have h := congrArg (fun μ => μ.bind id) (uniformOfFintype_map_apply_eq_bind j Ψ hΨ)
  simp only [PMF.bind_map, PMF.bind_bind, Function.id_comp] at h
  exact h.symm

omit [Fintype K] [Nonempty K] in
-- Over a uniform tape, the run of the simulation against `g` is the run of `c` against the
-- simulated oracle with `Q` independent uniformly random functions at the positions below `i`.
theorem map_tape_multiKeyPlant (F : K → X → Y) (i : ℕ) (ks : Fin Q → K) {t : ℕ} (g : X → Y)
    {c : OracleComp (Fin Q × X) Y Bool} (hc : FreeM.IsQueryBounded t c) :
    (U (Fin t → Y)).map (fun tape => (multiKeyPlant F i ks tape 0 Table.empty c).run g) =
      (U (Fin Q → X → Y)).map fun fs =>
        c.run (multiKeyPlantOracle F i g ks (Function.uncurry fs)) := by
  simp only [run_multiKeyPlant]
  rw [OracleComp.map_runLazy_empty false (isQueryBounded_answerSome _ hc), map_uniform_uncurry]
  simp only [run_answerSome, multiKeyPlantAnswer_getD]

-- Hybrid `0` is the real world of the multi-key experiment.
theorem multiKeyHybrid_zero (F : K → X → Y) (D : S → OracleComp (Fin Q × X) Y Bool) :
    multiKeyHybrid F D 0 = prfReal (multiKey F Q) D := by
  simp only [multiKeyHybrid, multiKeyHybridOracle_zero, prfReal, uniformOfFintype_map_prod]
  congr 1
  funext ks
  congr 1
  funext s
  exact PMF.map_const _ _

-- Every hybrid `i ≥ Q` is the random world of the multi-key experiment.
theorem multiKeyHybrid_of_le (F : K → X → Y) (D : S → OracleComp (Fin Q × X) Y Bool) {i : ℕ}
    (hi : Q ≤ i) : multiKeyHybrid F D i = prfRand D := by
  have hrand : prfRand D = (U S).bind fun s =>
      (U (Fin Q → X → Y)).map fun fs => (D s).run (Function.uncurry fs) := by
    rw [prfRand, uniformOfFintype_map_prod]
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    congr 1
    funext s
    change (U (Fin Q × X → Y)).map (fun W => (D s).run W) = _
    exact map_uniform_uncurry _
  rw [hrand]
  simp only [multiKeyHybrid, multiKeyHybridOracle_of_le F hi, PMF.bind_const]

-- The real world of the reduction with its oracle at position `i` is hybrid `i`.
theorem prfReal_multiKeyReduction (F : K → X → Y) {t : ℕ}
    {D : S → OracleComp (Fin Q × X) Y Bool} (hD : ∀ s, FreeM.IsQueryBounded t (D s)) (i : ℕ) :
    prfReal F (multiKeyReduction F t D i) = multiKeyHybrid F D i := by
  have hworld : prfReal F (multiKeyReduction F t D i) =
      (U K).bind fun k => (U (Fin Q → K)).bind fun ks => (U S).bind fun s =>
        (U (Fin Q → X → Y)).map fun fs =>
          (D s).run (multiKeyPlantOracle F i (F k) ks (Function.uncurry fs)) := by
    simp only [prfReal, uniformOfFintype_map_prod, multiKeyReduction]
    congr 1
    funext k
    congr 1
    funext ks
    congr 1
    funext s
    exact map_tape_multiKeyPlant F i ks (F k) (hD s)
  rw [hworld]
  by_cases hi : i < Q
  · rw [uniform_bind_bind_apply ⟨i, hi⟩ (fun k ks => (U S).bind fun s =>
        (U (Fin Q → X → Y)).map fun fs =>
          (D s).run (multiKeyPlantOracle F i (F k) ks (Function.uncurry fs)))
      fun k ks b => by simp only [multiKeyPlantOracle_update_key]]
    simp only [multiKeyPlantOracle_key F hi, multiKeyHybrid]
  · simp only [multiKeyPlantOracle_of_le F (not_lt.mp hi), PMF.bind_const, multiKeyHybrid,
      multiKeyHybridOracle_of_le F (not_lt.mp hi)]

-- The random world of the reduction with its oracle at position `i` is hybrid `i + 1`.
theorem prfRand_multiKeyReduction (F : K → X → Y) {t : ℕ}
    {D : S → OracleComp (Fin Q × X) Y Bool} (hD : ∀ s, FreeM.IsQueryBounded t (D s)) (i : ℕ) :
    prfRand (multiKeyReduction F t D i) = multiKeyHybrid F D (i + 1) := by
  have hworld : prfRand (multiKeyReduction F t D i) =
      (U (Fin Q → K)).bind fun ks => (U S).bind fun s => (U (X → Y)).bind fun g =>
        (U (Fin Q → X → Y)).map fun fs =>
          (D s).run (multiKeyPlantOracle F i g ks (Function.uncurry fs)) := by
    simp only [prfRand, uniformOfFintype_map_prod, multiKeyReduction]
    rw [PMF.bind_comm]
    congr 1
    funext ks
    rw [PMF.bind_comm]
    congr 1
    funext s
    congr 1
    funext g
    exact map_tape_multiKeyPlant F i ks g (hD s)
  rw [hworld, multiKeyHybrid]
  by_cases hi : i < Q
  · congr 1
    funext ks
    congr 1
    funext s
    rw [← uniformOfFintype_map_apply_eq_bind ⟨i, hi⟩
      (fun g fs => (D s).run (multiKeyPlantOracle F i g ks (Function.uncurry fs)))
      fun g fs b => by rw [multiKeyPlantOracle_update_fun]]
    simp only [multiKeyPlantOracle_fun F hi]
  · simp only [multiKeyPlantOracle_of_le F (not_lt.mp hi), PMF.bind_const,
      multiKeyHybridOracle_of_le F (Nat.le_succ_of_le (not_lt.mp hi))]

end Hybrids

/-! ### The hybrid argument -/

section Advantage

variable [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype S] [Nonempty S]

-- The multi-key advantage is the advantage between hybrid `0` and hybrid `Q`.
theorem prfAdvantage_multiKey_eq (F : K → X → Y) (D : S → OracleComp (Fin Q × X) Y Bool) :
    prfAdvantage (multiKey F Q) D = advantage (multiKeyHybrid F D 0) (multiKeyHybrid F D Q) := by
  rw [multiKeyHybrid_zero, multiKeyHybrid_of_le F D le_rfl]
  rfl

-- The PRF advantage of the reduction with its oracle at position `i` is the advantage between
-- hybrids `i` and `i + 1`.
theorem prfAdvantage_multiKeyReduction (F : K → X → Y) {t : ℕ}
    {D : S → OracleComp (Fin Q × X) Y Bool} (hD : ∀ s, FreeM.IsQueryBounded t (D s)) (i : ℕ) :
    prfAdvantage F (multiKeyReduction F t D i) =
      advantage (multiKeyHybrid F D i) (multiKeyHybrid F D (i + 1)) := by
  rw [← prfReal_multiKeyReduction F hD, ← prfRand_multiKeyReduction F hD]
  rfl

-- The hybrid argument: the multi-key advantage is at most the sum of the PRF advantages of the
-- `Q` reductions.
theorem prfAdvantage_multiKey_le_sum (F : K → X → Y) {t : ℕ}
    {D : S → OracleComp (Fin Q × X) Y Bool} (hD : ∀ s, FreeM.IsQueryBounded t (D s)) :
    prfAdvantage (multiKey F Q) D ≤ ∑ i ∈ range Q, prfAdvantage F (multiKeyReduction F t D i) := by
  rw [prfAdvantage_multiKey_eq]
  simp only [prfAdvantage_multiKeyReduction F hD]
  exact advantage_le_sum (multiKeyHybrid F D) Q

-- The real world of the reduction with a uniform position below `m` is the uniform mixture of the
-- hybrids `i < m`.
theorem prfReal_multiKeyReductionUniform (F : K → X → Y) {t : ℕ}
    {D : S → OracleComp (Fin Q × X) Y Bool} (hD : ∀ s, FreeM.IsQueryBounded t (D s)) (m : ℕ)
    [NeZero m] :
    prfReal F (multiKeyReductionUniform F t D m) =
      (U (Fin m)).bind fun i => multiKeyHybrid F D i := by
  rw [prfReal, uniformOfFintype_map_prod]
  simp only [uniformOfFintype_map_prod (α := Fin m)]
  rw [PMF.bind_comm]
  congr 1
  funext i
  rw [← prfReal_multiKeyReduction F hD]
  simp only [prfReal, uniformOfFintype_map_prod]
  rfl

-- Its random world is the uniform mixture of the hybrids `i + 1` for `i < m`.
theorem prfRand_multiKeyReductionUniform (F : K → X → Y) {t : ℕ}
    {D : S → OracleComp (Fin Q × X) Y Bool} (hD : ∀ s, FreeM.IsQueryBounded t (D s)) (m : ℕ)
    [NeZero m] :
    prfRand (multiKeyReductionUniform F t D m) =
      (U (Fin m)).bind fun i => multiKeyHybrid F D (i + 1) := by
  rw [prfRand, uniformOfFintype_map_prod]
  simp only [uniformOfFintype_map_prod (α := Fin m)]
  rw [PMF.bind_comm]
  congr 1
  funext i
  rw [← prfRand_multiKeyReduction F hD]
  simp only [prfRand, uniformOfFintype_map_prod]
  rfl

-- The hybrid step: for `m ≥ Q`, the reduction with a uniform position below `m` has exactly `1 / m`
-- of the multi-key advantage.
theorem prfAdvantage_multiKey_eq_mul (F : K → X → Y) {t : ℕ}
    {D : S → OracleComp (Fin Q × X) Y Bool} (hD : ∀ s, FreeM.IsQueryBounded t (D s)) {m : ℕ}
    [NeZero m] (hQm : Q ≤ m) :
    prfAdvantage (multiKey F Q) D = m * prfAdvantage F (multiKeyReductionUniform F t D m) := by
  have h := advantage_hybrid_uniform (multiKeyHybrid F D) (n := m)
  rw [← prfReal_multiKeyReductionUniform F hD, ← prfRand_multiKeyReductionUniform F hD,
    multiKeyHybrid_of_le F D hQm, ← multiKeyHybrid_of_le F D le_rfl,
    ← prfAdvantage_multiKey_eq] at h
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  change prfAdvantage F (multiKeyReductionUniform F t D m) = _ at h
  rw [h]
  field_simp

end Advantage

-- If every `D s` makes at most `q` queries along every path, so does the reduction at position
-- `i`, whatever its coins.
theorem isQueryBounded_multiKeyReduction [DecidableEq X] (F : K → X → Y) (t : ℕ) {q : ℕ}
    {D : S → OracleComp (Fin Q × X) Y Bool} (hD : ∀ s, FreeM.IsQueryBounded q (D s)) (i : ℕ)
    (τ : (Fin Q → K) × S × (Fin t → Y)) : FreeM.IsQueryBounded q (multiKeyReduction F t D i τ) :=
  isQueryBounded_multiKeyPlant F i τ.1 τ.2.2 0 Table.empty (hD τ.2.1)

-- So does the reduction with a uniform position below `m`, whatever its coins.
theorem isQueryBounded_multiKeyReductionUniform [DecidableEq X] (F : K → X → Y) (t : ℕ) {q : ℕ}
    {D : S → OracleComp (Fin Q × X) Y Bool} (hD : ∀ s, FreeM.IsQueryBounded q (D s)) (m : ℕ)
    (ω : Fin m × (Fin Q → K) × S × (Fin t → Y)) :
    FreeM.IsQueryBounded q (multiKeyReductionUniform F t D m ω) :=
  isQueryBounded_multiKeyReduction F t hD ω.1 ω.2

end MultiKey

/-! ### Asymptotic security -/

-- Joint pseudorandomness of `Q.eval n` keys, for admissible classes given as parameters.
theorem prfSecure_multiKey {K X Y S : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] (F : (n : ℕ) → K n → X n → Y n)
    (Q : Polynomial ℕ) (t : ℕ → ℕ)
    (AdmM : ((n : ℕ) → S n → OracleComp (Fin (Q.eval n) × X n) (Y n) Bool) → Prop)
    (AdmF : ((n : ℕ) → Fin (Q.eval n + 1) × (Fin (Q.eval n) → K n) × S n × (Fin (t n) → Y n) →
      OracleComp (X n) (Y n) Bool) → Prop)
    (hred : ∀ D, AdmM D → (∀ n s, FreeM.IsQueryBounded (t n) (D n s)) ∧
      AdmF fun n => multiKeyReductionUniform (F n) (t n) (D n) (Q.eval n + 1))
    (hsec : PRFSecure F AdmF) :
    PRFSecure (fun n => multiKey (F n) (Q.eval n)) AdmM := by
  intro D hD
  obtain ⟨hq, hadm⟩ := hred D hD
  -- The PRF advantage of the reductions is negligible and nonnegative, so it decays faster than
  -- every polynomial, also once multiplied by the number `Q n + 1` of their positions.
  have hdecay := ((hsec _ hadm).superpolynomialDecay
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)).polynomial_mul
      ((Q + 1).map (Nat.castRingHom ℝ))
  refine (NegligibleAdv.of_superpolynomialDecay hdecay).mono fun n => ?_
  have h := prfAdvantage_multiKey_eq_mul (F n) (hq n) (m := Q.eval n + 1) (Nat.le_succ _)
  simp only [Polynomial.eval_natCast_map, Polynomial.eval_add, Polynomial.eval_one, Nat.cast_id,
    Nat.coe_castRingHom, Nat.cast_add, Nat.cast_one] at h ⊢
  exact h.le

-- The instance for distinguishers making at most `t n` queries, with no other restriction: the
-- hypothesis on the reductions holds.
theorem prfSecure_multiKey_of_queryBounded {K X Y S : ℕ → Type*} [∀ n, Fintype (K n)]
    [∀ n, Nonempty (K n)] [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Fintype (Y n)]
    [∀ n, Nonempty (Y n)] [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (F : (n : ℕ) → K n → X n → Y n) (Q : Polynomial ℕ) (t : ℕ → ℕ)
    (hsec : PRFSecure (S := fun n => Fin (Q.eval n + 1) × (Fin (Q.eval n) → K n) × S n ×
      (Fin (t n) → Y n)) F fun B => ∀ n τ, FreeM.IsQueryBounded (t n) (B n τ)) :
    PRFSecure (S := S) (fun n => multiKey (F n) (Q.eval n))
      fun D => ∀ n s, FreeM.IsQueryBounded (t n) (D n s) :=
  prfSecure_multiKey F Q t (fun D => ∀ n s, FreeM.IsQueryBounded (t n) (D n s))
    (fun B => ∀ n τ, FreeM.IsQueryBounded (t n) (B n τ))
    (fun _ hD => ⟨hD, fun n => isQueryBounded_multiKeyReductionUniform (F n) (t n) (hD n) _⟩)
    hsec

/-- **Several independent keys of a pseudorandom function.**

1. Let `K`, `X`, `Y` and `S` be finite types with `K`, `Y` and `S` nonempty and decidable equality
   on `X`, let `F : K → X → Y` be a keyed function and let `Q` and `q` be natural numbers. Let `D`
   be a distinguisher against `Q` oracles `X → Y` with coins in `S`: for each `s ∈ S`, `D s` is an
   adaptive oracle algorithm with a bit as output whose queries are pairs `(j, x)` of a position
   `j < Q` and a point `x ∈ X`, answered in `Y`; let every `D s` make at most `q` queries in total
   along every path, whatever the answers (`FreeM.IsQueryBounded`). The advantage of `D` is its PRF
   advantage against the `Q`-wise parallel composition `multiKey F Q` of `F`, whose key is a vector
   `ks` of `Q` keys and whose value at `(j, x)` is `F (ks j) x`: the absolute difference between the
   probabilities that `D` outputs `1`, with uniform coins, with the oracles
   `F (ks 0), …, F (ks (Q - 1))` for `Q` independent uniform keys and with `Q` independent
   uniformly random functions `X → Y` (a uniformly random function on `Fin Q × X`).
   For a natural number `i`, the reduction `multiKeyReduction F q D i` is a PRF distinguisher
   against `F` whose coins, drawn uniformly, are `Q` keys `ks`, coins `s` of `D` and a tape of `q`
   elements of `Y`. It runs `D s` and answers a query `(j, x)` with `j < i` from a table of its
   answers to the queries at positions below `i`: the `n`-th such query (counting from `0`,
   repeated queries included) that the table does not answer gets the tape entry `n`, which the
   table records, and if the tape has no entry `n` the reduction stops with output `0`. It answers
   a query `(i, x)` by querying its own oracle at `x`, and a query `(j, x)` with `j > i` by
   `F (ks j) x`. For a natural number `m`, the reduction `multiKeyReductionUniform F q D m` has as
   coins a position `i < m` together with coins of `multiKeyReduction F q D i`, which it runs on
   them; for `m ≥ 1`, uniform coins give it a uniform position. Then:
   * the advantage of `D` is at most the sum over `i < Q` of the PRF advantages against `F` of the
     reductions `multiKeyReduction F q D i`;
   * for every `m ≥ 1` with `Q ≤ m`, the advantage of `D` is exactly `m` times the PRF advantage
     against `F` of `multiKeyReductionUniform F q D m`; for `Q ≥ 1` and `m = Q`, it is `Q` times
     the PRF advantage of that one distinguisher;
   * every reduction `multiKeyReduction F q D i` makes at most `q` queries along every path,
     whatever its coins;
   * for every `m`, the reduction `multiKeyReductionUniform F q D m` makes at most `q` queries along
     every path, whatever its coins.
2. Let `K n`, `X n`, `Y n` and `S n` be such types for every `n`, let `F n : K n → X n → Y n`, let
   `Q` be a polynomial with natural coefficients, the number `Q.eval n` of keys at `n`, and let
   `t : ℕ → ℕ` be a query budget. Take a class of admissible families of distinguishers against
   `Q.eval n` oracles `X n → Y n` with coins in `S n`, and a class of admissible families of PRF
   distinguishers against `F n` with coins in
   `Fin (Q.eval n + 1) × (Fin (Q.eval n) → K n) × S n × (Fin (t n) → Y n)`, those of the reductions
   `multiKeyReductionUniform (F n) (t n) (D n) (Q.eval n + 1)`, such that for every admissible
   family `D` every `D n s` makes at most `t n` queries along every path and the family of
   reductions `n ↦ multiKeyReductionUniform (F n) (t n) (D n) (Q.eval n + 1)` is admissible. If `F`
   is PRF-secure against the admissible PRF distinguisher families (`PRFSecure`), then the family of
   parallel compositions `n ↦ multiKey (F n) (Q.eval n)` is PRF-secure against the admissible
   families of distinguishers against `Q.eval n` oracles: `Q.eval n` independent keys of `F` are
   jointly pseudorandom.

The reductions preserve the query bound; the framework does not model their running time.

Source: M. Bellare, R. Canetti and H. Krawczyk, *Pseudorandom functions revisited: the cascade
construction and its concrete security*, FOCS 1996; full version, October 2005, Lemma 3.3 and its
proof in Appendix B.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Exercise 4.26. -/
theorem multiKey_prf_of_prf :
    (∀ {K : Type u₁} {X : Type u₂} {Y : Type u₃} {S : Type u₄} [Fintype K] [Nonempty K]
      [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype S] [Nonempty S]
      (F : K → X → Y) (Q q : ℕ) (D : S → OracleComp (Fin Q × X) Y Bool),
      (∀ s, FreeM.IsQueryBounded q (D s)) →
        prfAdvantage (multiKey F Q) D ≤
            ∑ i ∈ range Q, prfAdvantage F (multiKeyReduction F q D i) ∧
          (∀ (m : ℕ) [NeZero m], Q ≤ m →
            prfAdvantage (multiKey F Q) D = m * prfAdvantage F (multiKeyReductionUniform F q D m)) ∧
          (∀ i τ, FreeM.IsQueryBounded q (multiKeyReduction F q D i τ)) ∧
          ∀ (m : ℕ) ω, FreeM.IsQueryBounded q (multiKeyReductionUniform F q D m ω)) ∧
    ∀ {K : ℕ → Type u₁} {X : ℕ → Type u₂} {Y : ℕ → Type u₃} {S : ℕ → Type u₄}
      [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
      [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
      (F : (n : ℕ) → K n → X n → Y n) (Q : Polynomial ℕ) (t : ℕ → ℕ)
      (AdmM : ((n : ℕ) → S n → OracleComp (Fin (Q.eval n) × X n) (Y n) Bool) → Prop)
      (AdmF : ((n : ℕ) → Fin (Q.eval n + 1) × (Fin (Q.eval n) → K n) × S n × (Fin (t n) → Y n) →
        OracleComp (X n) (Y n) Bool) → Prop),
      (∀ D, AdmM D → (∀ n s, FreeM.IsQueryBounded (t n) (D n s)) ∧
        AdmF fun n => multiKeyReductionUniform (F n) (t n) (D n) (Q.eval n + 1)) →
      PRFSecure F AdmF → PRFSecure (fun n => multiKey (F n) (Q.eval n)) AdmM :=
  ⟨fun F _ _ _ hD => ⟨prfAdvantage_multiKey_le_sum F hD,
      fun _ _ hQm => prfAdvantage_multiKey_eq_mul F hD hQm,
      fun i τ => isQueryBounded_multiKeyReduction F _ hD i τ,
      fun m ω => isQueryBounded_multiKeyReductionUniform F _ hD m ω⟩,
    fun F Q t AdmM AdmF hred hsec => prfSecure_multiKey F Q t AdmM AdmF hred hsec⟩

end Cslib.Crypto.PRF
