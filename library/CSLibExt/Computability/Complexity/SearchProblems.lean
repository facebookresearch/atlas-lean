/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Search problems, FP and FNP

Search relations on bitstrings, the classes `FNP`, `FP` and `TFNP`, search reductions, and
`FNP`-hardness and completeness, with the theorem that `FP = FNP` exactly when `P = NP`.

If `FP = FNP`, a language of `NP` with verifier `R` and witness bound `p` is decided by running a
polynomial-time solver for the search problem of witnesses `w` with `|w| ≤ p(|x|)` and
`R (x, w)`, and asking whether it found one. Conversely, if `P = NP`, a search problem `R` with
balance polynomial `p` is solved by self-reduction: whether a partial solution `w` of `x` extends
to a solution is an `NP` question, hence decidable in polynomial time, and the solver extends `w`
one bit at a time, choosing a bit that keeps it extendable, until `w` is a solution. At most
`p(|x|)` extensions are needed, and the bounded iteration of a polynomial-time map that lengthens
its argument by at most a constant is polynomial-time
(`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`).

Source: N. Megiddo and C. H. Papadimitriou, "On total functions, existence theorems and
computational complexity", Theoretical Computer Science 81:317–324, 1991, §1, p. 318, which
states the equivalence without proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SearchProblemsWanted

open Cslib.Complexity

/-- **Search relations.** A search relation is a binary relation on bitstrings, seen as a
function sending each pair of bitstrings to `true` exactly when the pair belongs to the
relation: `R x y = true` means `(x, y) ∈ R`. -/
abbrev SearchRel := List Bool → List Bool → Bool

/-- **Bitstring encoding of options.** `none` is encoded as the empty bitstring and `some a` as
`false` followed by the encoding of `a`; decoding inverts this. This fixes the encoding of
solver and reduction outputs, where `none` is the distinguished answer `no`. -/
instance {α : Type*} [MetaMathlibExt.BitstringEncoding α] :
    MetaMathlibExt.BitstringEncoding (Option α) where
  encode
    | none => []
    | some a => false :: MetaMathlibExt.BitstringEncoding.bitEncode a
  decode
    | [] => some none
    | false :: rest => (MetaMathlibExt.BitstringEncoding.bitDecode rest).map some
    | true :: _ => none
  decode_encode
    | none => rfl
    | some a => by simp

/-- **Search problems.** A search relation `R` on bitstrings (`R x y = true` means `(x, y) ∈ R`)
is a search problem when it is polynomially balanced — every solution `y` of `x` satisfies
`|y| ≤ p(|x|)` for a fixed polynomial `p` — and polynomial-time decidable, as a decision problem
on pairs, with respect to the canonical bitstring encodings.

Source: N. Megiddo and C. H. Papadimitriou, "On total functions, existence theorems and
computational complexity", Theoretical Computer Science 81:317–324, 1991, §1, pp. 317–318. -/
def IsSearchProblem (R : SearchRel) : Prop :=
  (∃ p : Polynomial ℕ, ∀ x y : List Bool, R x y = true → y.length ≤ p.eval x.length) ∧
    IsPolyTime (fun q : List Bool × List Bool => R q.1 q.2)

/-- **The class FNP.** `FNP` is the class of search problems: polynomially balanced,
polynomial-time decidable relations on bitstrings.

Source: Megiddo–Papadimitriou 1991, §1, p. 318. -/
def FNP : Set SearchRel :=
  { R | IsSearchProblem R }

/-- **Search problems solvable in polynomial time.** A search relation `R` is solvable in
polynomial time when there is a polynomial-time solver that, given `x`, outputs `some y` with
`(x, y) ∈ R`, or `none` when `x` has no solution.

Source: Megiddo–Papadimitriou 1991, §1, p. 318. -/
def IsFPSolvable (R : SearchRel) : Prop :=
  ∃ solve : List Bool → Option (List Bool), IsPolyTime solve ∧ ∀ x : List Bool,
    match solve x with
    | some y => R x y = true
    | none => ∀ y : List Bool, R x y = false

/-- **The class FP.** `FP` is the subclass of `FNP` solvable in polynomial time.

Source: Megiddo–Papadimitriou 1991, §1, p. 318. -/
def FP : Set SearchRel :=
  { R | IsSearchProblem R ∧ IsFPSolvable R }

/-- **The class TFNP.** `TFNP` is the class of total search problems in `FNP`: search problems
in which every `x` has a solution.

Source: Megiddo–Papadimitriou 1991, §1, p. 318. -/
def TFNP : Set SearchRel :=
  { R | IsSearchProblem R ∧ ∀ x : List Bool, ∃ y : List Bool, R x y = true }

/-- **Search reductions.** A search reduction from `R` to `R'` is a pair of polynomial-time maps:
`A` sends instances of `R` to instances of `R'`, and `B` sends a pair `(x, y')` to a string or
to the distinguished answer `no` (`none`), such that for every `x`: (1) if `A x` has no
`R'`-solution then `x` has no `R`-solution; (2) for every `y'` with `(A x, y') ∈ R'`, if `x` has
an `R`-solution then `(x, B (x, y')) ∈ R`, and if `x` has none then `B (x, y') = no`. When `R'`
is total, condition (1) is vacuous and the `no` answers of `B` certify the unsolvable instances
of `R`.

Source: Megiddo–Papadimitriou 1991, §2, p. 322; Roughgarden, Stanford CS364A, Lecture 20, 2013. -/
def SearchRed (R R' : SearchRel) : Prop :=
  ∃ A : List Bool → List Bool, ∃ B : List Bool × List Bool → Option (List Bool),
    IsPolyTime A ∧ IsPolyTime B ∧ ∀ x : List Bool,
      ((∀ y' : List Bool, R' (A x) y' = false) → ∀ y : List Bool, R x y = false) ∧
        ∀ y' : List Bool, R' (A x) y' = true →
          (((∃ y : List Bool, R x y = true) →
            ∃ z : List Bool, B (x, y') = some z ∧ R x z = true) ∧
          ((∀ y : List Bool, R x y = false) → B (x, y') = none))

/-- **FNP-hardness.** A search relation is `FNP`-hard when every search problem has a search
reduction to it; the target need not itself belong to `FNP`. Hardness and completeness are taken
with respect to search reductions.

Source: Megiddo–Papadimitriou 1991, §2, p. 322. -/
def FNPHard (R : SearchRel) : Prop :=
  ∀ S : SearchRel, S ∈ FNP → SearchRed S R

/-- **FNP-completeness.** Membership in `FNP` together with `FNP`-hardness under search
reductions.

Source: Megiddo–Papadimitriou 1991, §2, p. 322. -/
def FNPComplete (R : SearchRel) : Prop :=
  R ∈ FNP ∧ FNPHard R

section proof

open MetaMathlibExt ComplexityTheory BitstringEncoding Function
open Cslib.Complexity.PolynomialEncoding.StreamScan MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

/-! ### Polynomial-time maps on raw bit strings -/

private theorem polyRawId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyPairOf {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

private theorem polyConcat : IsPolyTime (fun q : List Bool × List Bool => q.1 ++ q.2) := by
  apply polyEncoded (polyField true true)
  rintro ⟨x, y⟩
  change field _ _ (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
  simp [field_delimit, DenseSAT.Converter.bitEncode_list, DenseSAT.Converter.encSnd]

private theorem length_bitEncode (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  rw [DenseSAT.Converter.bitEncode_list]
  induction l with
  | nil => rfl
  | cons b l ih =>
      simp only [DenseSAT.Converter.encSnd, List.flatMap_cons, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢
      omega

/-! ### From `FP = FNP` to `P = NP` -/

private theorem scan_nonempty (s : List Bool) :
    scan (fun _ _ => (true, [])) (fun q => [q]) false s = [!s.isEmpty] := by
  have h : ∀ t : List Bool, scan (fun _ _ => (true, [])) (fun q => [q]) true t = [true] := by
    intro t
    induction t with
    | nil => rfl
    | cons b t ih => simpa [scan] using ih
  cases s with
  | nil => rfl
  | cons b s => simpa [scan] using h s

private theorem polyIsSome : IsPolyTime (fun o : Option (List Bool) => o.isSome) := by
  have hne : IsPolyTime (fun s : List Bool => !s.isEmpty) := by
    apply polyDecode
    have h : scan (fun (_ : Bool) (_ : Bool) => (true, ([] : List Bool))) (fun q => [q]) false =
        fun s => bitEncode (!s.isEmpty) := funext scan_nonempty
    exact h ▸ polyScan _ _ _
  exact polyFromRaw hne (fun o => by cases o <;> rfl)

private theorem np_subset_p_of_fp_eq_fnp (h : FP = FNP) : NP ⊆ P := by
  rintro L ⟨p, V, hV, hL⟩
  let S : SearchRel := fun x y => decide (y.length ≤ p.eval x.length) && V (x, y)
  have hS : S ∈ FNP := by
    refine ⟨⟨p, fun x y hxy => ?_⟩, ?_⟩
    · simp only [S, Bool.and_eq_true, decide_eq_true_eq] at hxy
      exact hxy.1
    · have hlen : IsPolyTime
          (fun q : List Bool × List Bool => decide (q.2.length ≤ p.eval q.1.length)) := by
        have := (polySize p).map_fst.comp polyLengthLe
        simpa [Function.comp_def] using this
      exact polyCombinePair hlen hV
  obtain ⟨-, solve, hsolve, hspec⟩ : S ∈ FP := h ▸ hS
  have hL' : L = fun x => (solve x).isSome := by
    funext x
    have hx := hspec x
    rw [Bool.eq_iff_iff, hL x]
    cases hs : solve x with
    | none =>
        simp only [hs] at hx
        simp only [Option.isSome_none, Bool.false_eq_true, iff_false, not_exists, not_and]
        intro w hw hVw
        have := hx w
        simp [S, hw, hVw] at this
    | some y =>
        simp only [hs] at hx
        simp only [S, Bool.and_eq_true, decide_eq_true_eq] at hx
        simp only [Option.isSome_some, iff_true]
        exact ⟨y, hx.1, hx.2⟩
  rw [hL']
  exact hsolve.comp polyIsSome

/-! ### From `P = NP` to `FP = FNP`: self-reduction -/

-- `R` applied to the two fields of a raw string `delimit x ++ y`.
private def onFields (R : SearchRel) (t : List Bool) : Bool :=
  R (field true false t) (field false true t)

private theorem onFields_delimit (R : SearchRel) (x y : List Bool) :
    onFields R (delimit x ++ y) = R x y := by
  simp [onFields, field_delimit]

private theorem polyOnFields {R : SearchRel}
    (hR : IsPolyTime (fun q : List Bool × List Bool => R q.1 q.2)) :
    IsPolyTime (onFields R) :=
  (polyPairOf (polyField true false) (polyField false true)).comp hR

open Classical in
-- Whether `t`, read as `delimit x ++ w`, extends to a solution `w ++ v` of `x` with `v` of length
-- at most `p` at the length of `t`.
private noncomputable def extendable (R : SearchRel) (p : Polynomial ℕ) (t : List Bool) : Bool :=
  decide (∃ v : List Bool, v.length ≤ p.eval t.length ∧ onFields R (t ++ v) = true)

private theorem extendable_mem_NP {R : SearchRel} (p : Polynomial ℕ)
    (hR : IsPolyTime (fun q : List Bool × List Bool => R q.1 q.2)) : extendable R p ∈ NP := by
  refine ⟨p, fun q => onFields R (q.1 ++ q.2), polyConcat.comp (polyOnFields hR), fun t => ?_⟩
  simp [extendable]

private theorem extendable_iff {R : SearchRel} {p : Polynomial ℕ}
    (hp : ∀ x y : List Bool, R x y = true → y.length ≤ p.eval x.length) (x w : List Bool) :
    extendable R p (delimit x ++ w) = true ↔ ∃ v, R x (w ++ v) = true := by
  simp only [extendable, decide_eq_true_eq, List.append_assoc, onFields_delimit]
  constructor
  · rintro ⟨v, -, hv⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_, hv⟩
    have h₁ := hp x _ hv
    have h₂ : x.length ≤ (delimit x ++ w).length := by
      simp only [List.length_append, length_delimit]
      omega
    have h₃ := TM2Composition.eval_mono p h₂
    simp only [List.length_append] at h₁
    omega

-- One step of the search on `t = delimit u ++ delimit x ++ w`: keep `t` if `w` solves `x`, and
-- otherwise append the bit that keeps `w` extendable, as reported by `E`.
private def searchStep (R : SearchRel) (E : List Bool → Bool) (t : List Bool) : List Bool :=
  t ++ (if onFields R (field false true t) then [] else [!E (field false true t ++ [false])])

-- The same step on the partial solution `w` of `x`.
private def solStep (R : SearchRel) (E : List Bool → Bool) (x w : List Bool) : List Bool :=
  if R x w then w else w ++ [!E (delimit x ++ (w ++ [false]))]

private theorem searchStep_frame (R : SearchRel) (E : List Bool → Bool) (u x w : List Bool) :
    searchStep R E (delimit u ++ (delimit x ++ w)) =
      delimit u ++ (delimit x ++ solStep R E x w) := by
  have hf : field false true (delimit u ++ (delimit x ++ w)) = delimit x ++ w := by
    simp [field_delimit]
  simp only [searchStep, solStep, hf, onFields_delimit, List.append_assoc]
  split <;> simp

private theorem searchStep_iterate (R : SearchRel) (E : List Bool → Bool) (u x : List Bool) :
    ∀ (k : ℕ) (w : List Bool), (searchStep R E)^[k] (delimit u ++ (delimit x ++ w)) =
      delimit u ++ (delimit x ++ (solStep R E x)^[k] w) := by
  intro k
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
      intro w
      rw [iterate_succ_apply, iterate_succ_apply, searchStep_frame, ih]

private theorem length_searchStep (R : SearchRel) (E : List Bool → Bool) (t : List Bool) :
    (searchStep R E t).length ≤ t.length + 1 := by
  unfold searchStep
  split <;> simp

private theorem polySearchStep {R : SearchRel} {E : List Bool → Bool}
    (hR : IsPolyTime (onFields R)) (hE : IsPolyTime E) : IsPolyTime (searchStep R E) := by
  let st : Option Bool → Bool → Option Bool × List Bool
    | none, b => (some b, [])
    | some r, e => (some r, if r then [] else [!e])
  have hr : IsPolyTime (fun t => [onFields R (field false true t)]) :=
    ((polyField false true).comp hR).comp isPolyTime_singleton
  have he : IsPolyTime (fun t => [E (field false true t ++ [false])]) :=
    ((polyAppend (polyField false true) (polyConst [false])).comp hE).comp isPolyTime_singleton
  have hs := (polyAppend hr he).comp (polyScan st (fun _ => []) none)
  have heq : (scan st (fun _ => []) none ∘ fun t =>
      [onFields R (field false true t)] ++ [E (field false true t ++ [false])]) =
      fun t => if onFields R (field false true t) then [] else
        [!E (field false true t ++ [false])] := by
    funext t
    change scan st (fun _ => []) none
      ([onFields R (field false true t)] ++ [E (field false true t ++ [false])]) = _
    cases onFields R (field false true t) <;> rfl
  rw [heq] at hs
  exact polyAppend polyRawId hs

private theorem solStep_spec {R : SearchRel} {p : Polynomial ℕ}
    (hp : ∀ x y : List Bool, R x y = true → y.length ≤ p.eval x.length) (x w : List Bool)
    (hw : ∃ v, R x (w ++ v) = true) :
    (∃ v, R x (solStep R (extendable R p) x w ++ v) = true) ∧
      (R x (solStep R (extendable R p) x w) = true ∨
        (solStep R (extendable R p) x w).length = w.length + 1) := by
  by_cases hR : R x w = true
  · have hs : solStep R (extendable R p) x w = w := by simp [solStep, hR]
    rw [hs]
    exact ⟨hw, Or.inl hR⟩
  · have hs : solStep R (extendable R p) x w =
        w ++ [!extendable R p (delimit x ++ (w ++ [false]))] := by simp [solStep, hR]
    rw [hs]
    refine ⟨?_, Or.inr (by simp)⟩
    obtain ⟨v, hv⟩ := hw
    cases v with
    | nil => exact absurd (by simpa using hv) hR
    | cons b v =>
        by_cases hE : extendable R p (delimit x ++ (w ++ [false])) = true
        · rw [hE]
          simpa using (extendable_iff hp x (w ++ [false])).1 hE
        · have hE' : extendable R p (delimit x ++ (w ++ [false])) = false := by simpa using hE
          rw [hE']
          cases b with
          | false =>
              exact absurd ((extendable_iff hp x (w ++ [false])).2 ⟨v, by simpa using hv⟩) hE
          | true => exact ⟨v, by simpa using hv⟩

private theorem solStep_iterate {R : SearchRel} {p : Polynomial ℕ}
    (hp : ∀ x y : List Bool, R x y = true → y.length ≤ p.eval x.length) (x : List Bool)
    (h₀ : ∃ v, R x v = true) : ∀ k : ℕ,
      (∃ v, R x ((solStep R (extendable R p) x)^[k] [] ++ v) = true) ∧
        (R x ((solStep R (extendable R p) x)^[k] []) = true ∨
          ((solStep R (extendable R p) x)^[k] []).length = k) := by
  intro k
  induction k with
  | zero => exact ⟨by simpa using h₀, Or.inr rfl⟩
  | succ k ih =>
      obtain ⟨hk, hk'⟩ := ih
      rw [iterate_succ_apply']
      obtain ⟨h₁, h₂⟩ := solStep_spec hp x _ hk
      refine ⟨h₁, ?_⟩
      rcases hk' with hk' | hk'
      · left
        simp [solStep, hk']
      · rcases h₂ with h₂ | h₂
        · exact Or.inl h₂
        · exact Or.inr (by rw [h₂, hk'])

-- The initial state: `p(|x|)` padding bits, which make the iteration long enough, then `x`.
private def initState (p : Polynomial ℕ) (x : List Bool) : List Bool :=
  delimit (List.replicate (p.eval x.length) false) ++ delimit x

-- The self-reducing solver.
private noncomputable def solver (R : SearchRel) (p : Polynomial ℕ) (x : List Bool) :
    Option (List Bool) :=
  if extendable R p (delimit x) then
    some (field false true (field false true
      ((searchStep R (extendable R p))^[(bitEncode (initState p x)).length + 1] (initState p x))))
  else none

-- Scanning `b :: l` with this step emits `false :: l` when `b` is true, and nothing otherwise:
-- the encoding of `some l` or of `none`.
private def maskStep : Option Bool → Bool → Option Bool × List Bool
  | none, c => (some c, if c then [false] else [])
  | some m, c => (some m, if m then [c] else [])

private theorem scan_mask (b : Bool) (l : List Bool) :
    scan maskStep (fun _ => []) none ([b] ++ l) = if b then false :: l else [] := by
  have keep : ∀ (m : Bool) (l : List Bool),
      scan maskStep (fun _ => []) (some m) l = if m then l else [] := by
    intro m l
    induction l with
    | nil => cases m <;> rfl
    | cons c l ih => cases m <;> simp_all [scan, maskStep]
  cases b <;> simp [scan, maskStep, keep]

private theorem polySolver {R : SearchRel} {p : Polynomial ℕ}
    (hR : IsPolyTime (onFields R)) (hE : IsPolyTime (extendable R p)) :
    IsPolyTime (solver R p) := by
  apply polyDecode
  have hinit : IsPolyTime (initState p) := polyAppend ((polySize p).comp polyDelimit) polyDelimit
  have hiter := IsPolyTime.iterate (polySearchStep hR hE) 3 (fun t => by
    rw [length_bitEncode, length_bitEncode]
    have := length_searchStep R (extendable R p) t
    omega)
  have hsol : IsPolyTime (fun x => bitEncode (field false true (field false true
      ((searchStep R (extendable R p))^[(bitEncode (initState p x)).length + 1]
        (initState p x))))) :=
    ((hinit.comp hiter).comp ((polyField false true).comp (polyField false true))).comp polyEncode
  have hb : IsPolyTime (fun x => [extendable R p (delimit x)]) :=
    (polyDelimit.comp hE).comp isPolyTime_singleton
  have hs := (polyAppend hb hsol).comp (polyScan maskStep (fun _ => []) none)
  convert hs using 1
  funext x
  simp only [Function.comp_apply, scan_mask, solver]
  split <;> rfl

private theorem solver_spec {R : SearchRel} {p : Polynomial ℕ}
    (hp : ∀ x y : List Bool, R x y = true → y.length ≤ p.eval x.length) (x : List Bool) :
    match solver R p x with
    | some y => R x y = true
    | none => ∀ y : List Bool, R x y = false := by
  unfold solver
  by_cases hE : extendable R p (delimit x) = true
  · simp only [hE, ↓reduceIte]
    have h₀ : ∃ v, R x v = true := by
      simpa using (extendable_iff hp x []).1 (by simpa using hE)
    have hstate : initState p x =
        delimit (List.replicate (p.eval x.length) false) ++ (delimit x ++ []) := by
      simp [initState]
    rw [hstate, searchStep_iterate]
    simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [← hstate]
    obtain ⟨⟨v, hv⟩, hk⟩ := solStep_iterate hp x h₀ ((bitEncode (initState p x)).length + 1)
    rcases hk with hk | hk
    · exact hk
    · exfalso
      have h₁ := hp x _ hv
      rw [List.length_append, hk, length_bitEncode] at h₁
      have h₂ : (initState p x).length = 2 * p.eval x.length + 1 + (2 * x.length + 1) := by
        simp [initState, length_delimit]
      omega
  · simp only [hE, Bool.false_eq_true, ↓reduceIte]
    intro y
    by_contra hy
    exact hE (by simpa using (extendable_iff hp x []).2 ⟨y, by simpa using hy⟩)

private theorem isFPSolvable_of_p_eq_np (h : P = NP) {R : SearchRel} (hR : R ∈ FNP) :
    IsFPSolvable R := by
  obtain ⟨⟨p, hp⟩, hRp⟩ := hR
  have hE : IsPolyTime (extendable R p) := by
    have hmem : extendable R p ∈ P := h ▸ extendable_mem_NP p hRp
    exact hmem
  exact ⟨solver R p, polySolver (polyOnFields hRp) hE, solver_spec hp⟩

end proof

/-- **FP equals FNP if and only if P equals NP.** The class `FP` of search problems solvable in
polynomial time equals the class `FNP` of all search problems exactly when the decision classes
`P` and `NP` coincide, where `P` and `NP` are the canonical classes of decision problems on
bitstrings (`MetaMathlibExt.ComplexityTheory.P` and `MetaMathlibExt.ComplexityTheory.NP`).

Source: N. Megiddo and C. H. Papadimitriou, "On total functions, existence theorems and
computational complexity", Theoretical Computer Science 81:317–324, 1991, §1. -/
theorem fp_eq_fnp_iff_p_eq_np : FP = FNP ↔ P = NP := by
  constructor
  · intro h
    exact Set.Subset.antisymm P_subset_NP (np_subset_p_of_fp_eq_fnp h)
  · intro h
    exact Set.Subset.antisymm (fun R hR => hR.1) (fun R hR => ⟨hR, isFPSolvable_of_p_eq_np h hR⟩)

end Cslib.SearchProblemsWanted
