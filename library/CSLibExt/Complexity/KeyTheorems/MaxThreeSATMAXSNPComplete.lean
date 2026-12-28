/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.KeyTheorems.MaxThreeSAT
public import CSLibExt.Logics.Propositional.CNF.Semantics
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.RangeFlatMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# MAX-3SAT is MAXSNP-complete

MAX-3SAT (maximize the number of satisfied clauses of a 3CNF formula) is MAXSNP-complete:
it is in MAXSNP (hence in APX), and every MAXSNP problem `L`-reduces to it. MAXSNP is
the class Papadimitriou and Yannakakis prove completeness for; it is the
`L`-reduction-hardness notion of that paper, not hardness for all of APX (which is a
strictly stronger claim the cited paper does not establish). An `L`-reduction from an
APX problem that is not in MAXSNP is not asserted. An optimization problem is bundled here as an
`NPOProblem`: a value function `val`, a polynomial-time feasibility predicate `feas`,
a polynomial-time objective encoding `enc` (a `(sign, numerator, denominator)` triple,
so the objective is polynomial-time computable as a rational), and a polynomial solution
length bound. `APX` and `L`-reductions quantify only over such bundled NPO problems: over
bare value functions, `APX` would range over noncomputable objectives whose exact
optimum could encode an undecidable predicate, and no polynomial-time `L`-reduction to
MAX-3SAT could exist. An `L`-reduction is the pair of polynomial-time maps `(f, g)` with
constants `α, β` of Papadimitriou-Yannakakis, preserving approximability. The instance
decodes to a unary variable-count bitstring (of length `n`, the number of variables) and
a CNF formula with clauses of at most 3 literals; malformed inputs have value `0`. The
count is unary, not binary, so an assignment of length `|x|` always has at least `n`
bits and the value depends only on its first `n` bits; a binary-encoded count could
exceed `|x|` and force variables beyond the assignment length to `false`. The
completeness here is MAXSNP-completeness (membership in MAXSNP, hence in APX, plus
`L`-reduction hardness for MAXSNP problems), not APX-completeness: hardness for
every APX problem is not asserted.

The 2-approximation algorithm for `APX` picks the better of the all-false and all-true
assignments. For the `L`-reduction from an arbitrary `MAXSNPProblem` with window width `k`,
each satisfiable constraint window is expanded into a 3CNF gadget built from its disjunctive
normal form with fresh auxiliary variables per window; unsatisfiable windows are dropped.
Every assignment to the original variables achieves either all clauses of a gadget (when
the window is satisfied) or one fewer clause (when the window is falsified), giving an
`L`-reduction with constants `α = (k + 1) * 4 ^ k` and `β = 1`.

Source: C. H. Papadimitriou and M. Yannakakis, "Optimization, approximation, and complexity
classes", Journal of Computer and System Sciences 43 (1991), 425-440 (not read; unverified)
(cited for the theorem statement; the proof in this module is derived here).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **NPO problems.** An NPO (NP optimization) problem consists of a rational-valued value
function $v$, a Boolean feasibility predicate $F$ and an objective encoding $e$, each taking an
instance $x$ and a solution $s$ (both bitstrings), together with a polynomial $b$ with
natural-number coefficients, such that the following hold. $F$ and $e$ are polynomial-time
computable. For all $x$ and $s$, $e(x, s)$ is a triple $(\sigma, p, q)$ of a Boolean $\sigma$
and natural numbers $p$ and $q$ with $q \ne 0$; if $s$ is feasible for $x$ (that is,
$F(x, s)$ is true), then $v(x, s) = -p/q$ when $\sigma$ is true and $v(x, s) = p/q$ when
$\sigma$ is false, and otherwise $v(x, s) = 0$; and $v(x, s) \ge 0$. Every feasible solution
$s$ for $x$ has $|s| \le b(|x|)$, and every instance $x$ has a feasible solution.

Feasible solutions on every instance are needed for completeness: an L-reduction to a problem
with no feasible solutions on some instance would have to map a feasible target output back to
a feasible source solution that does not exist. -/
structure NPOProblem where
  /-- The objective value of solution `s` for instance `x`. -/
  val : List Bool → List Bool → ℚ
  /-- The feasibility predicate: whether solution `s` is feasible for instance `x`.
  For `MAXSNP` problems this is canonical: every bitstring of length at most
  the bound is feasible (see `feas_canonical` on `MAXSNPProblem`). -/
  feas : List Bool → List Bool → Bool
  /-- The objective encoding: `(sign, numerator, denominator)` of the rational value. -/
  enc : List Bool × List Bool → (Bool × ℕ × ℕ)
  /-- A polynomial bound on feasible solution lengths. -/
  bound : Polynomial ℕ
  feas_poly : IsPolyTime (fun p : List Bool × List Bool => feas p.1 p.2)
  enc_poly : IsPolyTime enc
  feas_len : ∀ x s, feas x s = true → s.length ≤ bound.eval x.length
  val_eq : ∀ x s, val x s =
    if feas x s then
      (if (enc (x, s)).1 then -1 else 1) * ((enc (x, s)).2.1 : ℚ) / (enc (x, s)).2.2
    else 0
  val_nonneg : ∀ x s, 0 ≤ val x s
  den_ne : ∀ x s, (enc (x, s)).2.2 ≠ 0
  feas_nonempty : ∀ x, ∃ s, feas x s = true

/-- **Optimum of an NPO problem.** The optimum of an NPO problem $M$, with value function $v$ and
solution length bound $b$, on an instance $x$ is the maximum of $v(x, s)$ over all bitstrings $s$
with $|s| \le b(|x|)$.

Since every feasible solution has length at most $b(|x|)$, every instance has a feasible
solution, and $v$ is nonnegative and equals $0$ on infeasible solutions, this is the maximum of
$v(x, s)$ over the feasible solutions $s$ for $x$. -/
noncomputable def optVal (M : NPOProblem) (x : List Bool) : ℚ :=
  Finset.max'
    ((Finset.range (M.bound.eval x.length + 1) ×ˢ (Finset.univ :
      Finset (Fin (M.bound.eval x.length) → Bool))).image
      (fun p => M.val x ((List.ofFn p.2).take p.1)))
    (Finset.image_nonempty.mpr ((Finset.nonempty_product.mpr
      ⟨⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩, ⟨fun _ => false, Finset.mem_univ _⟩⟩)))

/-- **Membership in APX.** An NPO problem $M$ is in APX when there are a rational number
$\rho \ge 1$ and a polynomial-time computable map $A$ from bitstrings to bitstrings such that, for
every instance $x$, the solution $A(x)$ is feasible for $x$ in $M$ and its value is at least
$\mathrm{opt}_M(x) / \rho$, where $\mathrm{opt}_M(x)$ is the optimum of $M$ on $x$. -/
def APX (M : NPOProblem) : Prop :=
  ∃ (ρ : ℚ) (A : List Bool → List Bool), 1 ≤ ρ ∧ IsPolyTime A ∧
    ∀ x, M.feas x (A x) = true ∧ M.val x (A x) ≥ optVal M x / ρ

/-- **L-reductions.** Write $\mathrm{opt}_M(x)$ for the optimum of an NPO problem $M$ on an
instance $x$ and $v_M(x, s)$ for the value of a solution $s$ for $x$. An NPO problem $M_1$
L-reduces to an NPO problem $M_2$ when there are polynomial-time computable maps $f$, from
bitstrings to bitstrings, and $g$, from pairs of bitstrings to bitstrings, and rational numbers
$\alpha > 0$ and $\beta > 0$, such that for every instance $x$ the following hold. First,
$\mathrm{opt}_{M_2}(f(x)) \le \alpha \, \mathrm{opt}_{M_1}(x)$. Second, for every solution $s$
that is feasible for $f(x)$ in $M_2$, the solution $g(x, s)$ is feasible for $x$ in $M_1$ and
$\mathrm{opt}_{M_1}(x) - v_{M_1}(x, g(x, s)) \le
\beta \, (\mathrm{opt}_{M_2}(f(x)) - v_{M_2}(f(x), s))$.

This is the L-reduction of Papadimitriou and Yannakakis, with polynomial-time maps $f$ and $g$. -/
def LReduces (M₁ M₂ : NPOProblem) : Prop :=
  ∃ (f : List Bool → List Bool) (g : List Bool × List Bool → List Bool) (α β : ℚ),
    IsPolyTime f ∧ IsPolyTime g ∧ 0 < α ∧ 0 < β ∧
    (∀ x, optVal M₂ (f x) ≤ α * optVal M₁ x) ∧
    ∀ x (s₂ : List Bool), M₂.feas (f x) s₂ = true →
      M₁.feas x (g (x, s₂)) = true ∧
        optVal M₁ x - M₁.val x (g (x, s₂)) ≤
          β * (optVal M₂ (f x) - M₂.val (f x) s₂)

/-- **MAXSNP problems.** A MAXSNP problem, in the normal form of Papadimitriou and
Yannakakis, is an NPO problem $M$, with value function $v$ and solution length bound $b$,
together with natural numbers $k$ and $N$, a polynomial-time computable map $W$ sending each
instance $x$ to a list $W(x)$ of windows, each a pair $(w, j)$ of a list
$w = (w_1, \dots, w_m)$ of natural numbers (variable indices) and a natural number $j$ (a
pattern index), and a function $\mathrm{acc}$ assigning a truth value to each pair of a natural
number and a bitstring, such that the following hold. There is a polynomial $q$ with
natural-number coefficients such that $W(x)$ has at most $q(|x|)$ entries for every instance
$x$. Every window $(w, j)$ in $W(x)$ has $|w| \le k$ and $j < N$. A bitstring $s$ is a feasible
solution for $x$ exactly when $|s| \le b(|x|)$. For every feasible solution $s$ for $x$, the
value $v(x, s)$ is the number of entries $(w, j)$ of the list $W(x)$, counted with
multiplicity, for which $\mathrm{acc}(j, (s_{w_1}, \dots, s_{w_m}))$ is true, where $s_i$ is
the bit of $s$ at position $i$ (counting from $0$), read as false when $i \ge |s|$.

The windows depend only on the instance, never on the candidate solution: only the fixed
predicate $\mathrm{acc}$ inspects bits of the solution. The counting equation is required only
for feasible solutions, because padding a solution with false bits preserves the window count
while sufficiently long paddings are infeasible. -/
structure MAXSNPProblem extends NPOProblem where
  /-- The maximum number of variables any single constraint window inspects. -/
  k : ℕ
  /-- The number of pattern indices in the fixed finite pattern family. -/
  patCount : ℕ
  /-- The constraint windows of an instance: each window lists variable indices plus a pattern
  index. -/
  windows : List Bool → List (List ℕ × ℕ)
  /-- Whether pattern `j` accepts the assignment restricted to a window. -/
  accepts : ℕ → List Bool → Bool
  windows_poly : IsPolyTime windows
  windows_len : ∃ q : Polynomial ℕ, ∀ x, (windows x).length ≤ q.eval x.length
  windows_width : ∀ x, ∀ w ∈ windows x, w.1.length ≤ k ∧ w.2 < patCount
  val_count : ∀ x s, feas x s = true →
    val x s =
      ((windows x).filter (fun w =>
        accepts w.2 (w.1.map (fun v => s.getD v false)) = true)).length
  feas_canonical : ∀ x s, feas x s = (decide (s.length ≤ bound.eval x.length))

/-- **MAXSNP-completeness.** A MAXSNP problem $M$ is MAXSNP-complete when its underlying NPO
problem is in APX and, for every MAXSNP problem $M'$, the underlying NPO problem of $M'$
L-reduces to the underlying NPO problem of $M$. -/
def MAXSNPComplete (M : MAXSNPProblem) : Prop :=
  APX M.toNPOProblem ∧ ∀ M' : MAXSNPProblem, LReduces M'.toNPOProblem M.toNPOProblem

section Proof

open MetaMathlibExt BitstringEncoding Computability Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyFromRaw polyDecode polyEncode polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Polynomial-time combinators -/

-- Counting frames matching a polynomial-time predicate.
private def countStep (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if xs.isEmpty then s
  else
    let acc' := if P c (firstFrame xs) then encodeNat (decodeNat acc + 1) else acc
    delimit c ++ (delimit (afterFrame xs) ++ acc')

private theorem polyCountStep {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) :
    IsPolyTime (countStep P) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hxs := hA.comp hF
  have hacc := hA.comp hA
  have htest : IsPolyTime fun s => P (firstFrame s) (firstFrame (firstFrame (afterFrame s))) := by
    have := (polyPack hF (hxs.comp hF)).comp hP
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using this
  have hinc := polyEncodeAdd hacc (polyConst (encodeNat 1))
  exact polyIte (hxs.comp polyIsEmpty) (polyDecode polyEncode)
    (polyPack hF (polyPack (hxs.comp hA) (polyIte htest hinc hacc)))

private theorem countStep_iterate (P : Bits → Bits → Bool) (c : Bits) (k : ℕ) :
    ∀ (bs : List Bits) (n : ℕ), bs.length ≤ k →
      afterFrame (afterFrame ((countStep P)^[k]
        (delimit c ++ (delimit (bs.map delimit).flatten ++ encodeNat n)))) =
        encodeNat (n + (bs.filter (P c)).length) := by
  induction k with
  | zero => intro bs n hbs; rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]; simp
  | succ k ih =>
    intro bs n hbs
    cases bs with
    | nil => rw [Function.iterate_fixed (f := countStep P) (by simp [countStep])]; simp
    | cons b bs =>
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      rw [Function.iterate_succ_apply]
      simp only [List.map_cons, List.flatten_cons, countStep, firstFrame_delimit,
        afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte, decode_encodeNat]
      cases hpb : P c b with
      | false => simpa [List.filter_cons, hpb] using ih bs n (by simpa using hbs)
      | true =>
        simp only [↓reduceIte, List.filter_cons, hpb, List.length_cons]
        rw [ih bs (n + 1) (by simpa using hbs)]; congr 1; omega

private def countFrames (P : Bits → Bits → Bool) (c xs : Bits) : Bits :=
  let init := delimit c ++ (delimit xs ++ [])
  afterFrame (afterFrame ((countStep P)^[(bitEncode init).length + 1] init))

private theorem polyCountFrames {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c xs : Bits → Bits} (hc : IsPolyTime c) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => countFrames P (c s) (xs s) := by
  have hit := (polyCountStep hP).iterate 12 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s; have := length_frames (afterFrame s)
    have := length_afterFrame_le (firstFrame (afterFrame s))
    have := encodeNat_decodeNat_succ_length_le (afterFrame (afterFrame s))
    dsimp only [countStep]
    split
    · omega
    · simp only [List.length_append, length_delimit]; split <;> omega
  exact ((polyPack hc (polyPack hxs (polyConst []))).comp hit).comp
    (polyAfterFrame.comp polyAfterFrame)

private theorem countFrames_frames (P : Bits → Bits → Bool) (c : Bits) (bs : List Bits) :
    countFrames P c (bs.map delimit).flatten = encodeNat (bs.filter (P c)).length := by
  have h0 : ([] : Bits) = encodeNat 0 := rfl
  have hk : bs.length ≤
      (bitEncode (delimit c ++ (delimit (bs.map delimit).flatten ++ encodeNat 0))).length + 1 := by
    have := blocks_length_le (undelimitBlocks_flatten_delimit bs)
    rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega
  simpa only [countFrames, h0, Nat.zero_add] using countStep_iterate P c _ bs 0 hk

-- Finite conjunction and finite case dispatch in polynomial time.
private theorem polyListAll {ι : Type} (l : List ι) {P : ι → Bits → Bool}
    (hP : ∀ i ∈ l, IsPolyTime (P i)) : IsPolyTime (fun s => l.all fun i => P i s) := by
  induction l with
  | nil => simpa using polyHead (polyConst [true])
  | cons a l ih =>
    simpa [List.all_cons] using
      combine Bool.and (hP a (by simp)) (ih fun i hi => hP i (by simp [hi]))

private def finDispatch {ι : Type} [DecidableEq ι] (sel : Bits → ι) (branch : ι → Bits → Bits) :
    List ι → Bits → Bits
  | [], _ => []
  | c :: cs, s => if decide (sel s = c) then branch c s else finDispatch sel branch cs s

private theorem polyFinCase {ι : Type} [Finite ι] [DecidableEq ι]
    {sel : Bits → ι} {branch : ι → Bits → Bits}
    (hsel : ∀ c : ι, IsPolyTime fun s => decide (sel s = c))
    (hbr : ∀ c : ι, IsPolyTime (branch c)) : IsPolyTime fun s => branch (sel s) s := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hgo : ∀ l : List ι, IsPolyTime (finDispatch sel branch l) := fun l => by
    induction l with
    | nil => exact polyConst []
    | cons c cs ih => exact polyIte (hsel c) (hbr c) ih
  have heq : ∀ (l : List ι) (s : Bits), sel s ∈ l →
      finDispatch sel branch l s = branch (sel s) s := fun l s hmem => by
    induction l with
    | nil => simp at hmem
    | cons c cs ih =>
      simp only [finDispatch, decide_eq_true_eq]
      split
      · next he => rw [he]
      · next hne => exact ih ((List.mem_cons.mp hmem).resolve_left hne)
  convert hgo (Finset.univ : Finset ι).toList using 1
  funext s; exact (heq _ s (Finset.mem_toList.mpr (Finset.mem_univ _))).symm

/-! ### MAX-3SAT as a `MAXSNPProblem` and membership in `APX` -/

private def validMax3SAT (x : Bits) : Bool :=
  match bitDecode (α := List Bool × CNF) x with
  | some (u, φ) =>
    decide ((∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) ∧
      ∀ clause ∈ φ, clause.length ≤ 3)
  | none => false

private def max3SATCount (x a : Bits) : ℕ :=
  match bitDecode (α := List Bool × CNF) x with
  | some (u, φ) =>
    if a.length ≤ x.length ∧
        (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) ∧
        ∀ clause ∈ φ, clause.length ≤ 3 then
      (φ.filter (fun clause =>
        clause.any (fun l => (fun v => a.getD v false) l.1 = l.2))).length
    else 0
  | none => 0

private theorem polyValidMax3SAT : IsPolyTime validMax3SAT := by
  have hdec : IsPolyTime fun x : Bits => (bitDecode (α := List Bool × CNF) x).isSome :=
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_list (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool))))
      (fun x => x) (polyDecode polyEncode)
  have hlit : IsPolyTime fun s : Bits => frameLt (firstFrame (afterFrame s)) (firstFrame s) :=
    polyFrameLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame
  have hclVars : IsPolyTime fun s : Bits =>
      allF (fun u l => frameLt (firstFrame l) u) (firstFrame s) (afterFrame s) :=
    polyAllF hlit polyFirstFrame polyAfterFrame
  have hvars : IsPolyTime fun x : Bits =>
      allF (fun u c => allF (fun u l => frameLt (firstFrame l) u) u c)
        (firstFrame x) (afterFrame x) :=
    polyAllF hclVars polyFirstFrame polyAfterFrame
  have hlen3 : IsPolyTime fun x : Bits =>
      allF (fun _ c => !frameLt (encodeNat 3) c) [] (afterFrame x) :=
    polyAllF (polyNotB (polyFrameLt (polyConst (encodeNat 3)) polyAfterFrame))
      (polyConst []) polyAfterFrame
  have hall := combine Bool.and hdec (combine Bool.and hvars hlen3)
  convert hall using 2 with x
  cases hx : bitDecode (α := List Bool × CNF) x with
  | none => simp [validMax3SAT, hx]
  | some p =>
    obtain ⟨u, φ⟩ := p
    obtain ⟨hu, hφ⟩ := decode_pair_fields hx
    have hv : allF (fun u' c => allF (fun u'' l => frameLt (firstFrame l) u'') u' c)
        (firstFrame x) (afterFrame x) =
        decide (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) := by
      rw [allF_decode hφ (Q := fun clause => clause.all fun l => decide (l.1 < u.length))]
      · rw [Bool.eq_iff_iff]
        simp [List.all_eq_true]
      · intro c clause hc
        rw [allF_decode hc (Q := fun l => decide (l.1 < u.length))]
        intro l lit hl
        obtain ⟨hv', _⟩ := decode_pair_fields hl
        rw [frameLt_decode hu]
        have hdv : decodeNat (firstFrame l) = lit.1 := by
          change Option.some (decodeNat (firstFrame l)) = some lit.1 at hv'
          exact Option.some.inj hv'
        rw [hdv]
    have h3 : allF (fun _ c => !frameLt (encodeNat 3) c) [] (afterFrame x) =
        decide (∀ clause ∈ φ, clause.length ≤ 3) := by
      rw [allF_decode hφ (Q := fun clause => decide (clause.length ≤ 3))]
      · rw [Bool.eq_iff_iff]
        simp [List.all_eq_true]
      · intro c clause hc
        rw [frameLt_decode hc, decode_encodeNat]
        by_cases h : clause.length ≤ 3
        · have h' : ¬ 3 < clause.length := by omega
          simp [h, h']
        · have h' : 3 < clause.length := by omega
          simp [h, h']
    simp only [validMax3SAT, hx, Option.isSome_some, Bool.true_and, hv, h3]
    by_cases h1 : ∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length
    · by_cases h2 : ∀ clause ∈ φ, clause.length ≤ 3
      · rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true ⟨h1, h2⟩]; rfl
      · rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false (fun h => h2 h.2)]; rfl
    · rw [decide_eq_false h1, decide_eq_false (fun h => h1 h.1)]; simp

private def clauseSatRaw (ae c : Bits) : Bool :=
  anyF (fun ae' l => (frameAt (firstFrame l) ae').headD false == (afterFrame l).headD false) ae c

private theorem clauseSatRaw_decode {a c : Bits} {clause : CNFClause}
    (hc : bitDecode c = some clause) :
    clauseSatRaw (bitEncode a) c =
      clause.any (fun l => decide (a.getD l.1 false = l.2)) := by
  unfold clauseSatRaw
  rw [anyF_decode hc (Q := fun l => decide (a.getD l.1 false = l.2))]
  intro l lit hl
  obtain ⟨hv, hb⟩ := decode_pair_fields hl
  have hdv : decodeNat (firstFrame l) = lit.1 := Option.some.inj hv
  have hdb : afterFrame l = [lit.2] := bool_eq_of_decode hb
  have hat : (frameAt (firstFrame l) (bitEncode a)).headD false = a.getD lit.1 false := by
    by_cases hlt : lit.1 < a.length
    · have h1 := frameAt_decode (bitDecode_bitEncode a) (j := firstFrame l) (by rwa [hdv])
      have h2 := bool_eq_of_decode h1
      rw [h2, List.headD_cons, List.getD_eq_getElem _ _ hlt]
      simp [hdv]
    · have hbl : undelimitBlocks (bitEncode a) = some (a.map fun b => [b]) := by
        have hba : bitEncode a = ((a.map fun b => [b]).map delimit).flatten := rfl
        rw [hba, undelimitBlocks_flatten_delimit]
      simp only [frameAt, hbl, hdv]
      rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
      rfl
  rw [hat, hdb]
  cases a.getD lit.1 false <;> cases lit.2 <;> rfl

private theorem polyMax3SATCountRaw :
    IsPolyTime fun p : Bits × Bits => encodeNat (max3SATCount p.1 p.2) := by
  have hl : IsPolyTime fun s => unframeBits (firstFrame s) :=
    polyFirstFrame.comp (polyBlocks _ _ _)
  have hr : IsPolyTime fun s => unframeBits (afterFrame s) :=
    polyAfterFrame.comp (polyBlocks _ _ _)
  have hlitSat : IsPolyTime fun s : Bits =>
      (frameAt (firstFrame (afterFrame s)) (firstFrame s)).headD false ==
        (afterFrame (afterFrame s)).headD false :=
    combine (fun a b => a == b)
      (polyHead (polyFrameAt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame))
      (polyHead (polyAfterFrame.comp polyAfterFrame))
  have hclSat : IsPolyTime fun s : Bits => clauseSatRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hlitSat polyFirstFrame polyAfterFrame
  have hcnt := polyCountFrames hclSat (hr.comp polyEncode) (hl.comp polyAfterFrame)
  have hcond := combine Bool.and ((polyPair hl hr).comp polyLengthLe) (hl.comp polyValidMax3SAT)
  have hraw := polyIte hcond hcnt (polyConst [])
  apply polyFromRaw hraw
  rintro ⟨x, a⟩
  have he : bitEncode (x, a) = delimit (bitEncode x) ++ bitEncode a := rfl
  have h0 : ([] : Bits) = encodeNat 0 := rfl
  change (if decide ((unframeBits (afterFrame (bitEncode (x, a)))).length ≤
        (unframeBits (firstFrame (bitEncode (x, a)))).length) &&
      validMax3SAT (unframeBits (firstFrame (bitEncode (x, a)))) then
    countFrames clauseSatRaw (bitEncode (unframeBits (afterFrame (bitEncode (x, a)))))
      (afterFrame (unframeBits (firstFrame (bitEncode (x, a)))))
    else []) = encodeNat (max3SATCount x a)
  simp only [he, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  cases hx : bitDecode (α := List Bool × CNF) x with
  | none =>
    simp [validMax3SAT, max3SATCount, hx, h0]
  | some p =>
    obtain ⟨u, φ⟩ := p
    obtain ⟨_, hφ⟩ := decode_pair_fields hx
    by_cases hcond' : a.length ≤ x.length ∧
        (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) ∧
        ∀ clause ∈ φ, clause.length ≤ 3
    · have hvalid : validMax3SAT x = true := by
        unfold validMax3SAT
        rw [hx]
        exact decide_eq_true ⟨hcond'.2.1, hcond'.2.2⟩
      have hlen : decide (a.length ≤ x.length) = true := decide_eq_true hcond'.1
      rw [hlen, hvalid, Bool.and_self, ite_eq_left (by simp)]
      unfold max3SATCount
      rw [hx]; dsimp only
      rw [ite_eq_left hcond']
      change (undelimitBlocks (afterFrame x)).bind (List.mapM bitDecode) = some φ at hφ
      obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hφ
      have hfor := List.mapM_eq_some_iff_forall₂.mp hmap
      rw [blocks_decode_sound hbs, countFrames_frames]
      congr 1
      clear hφ hbs hmap hcond' hvalid hlen hx
      induction hfor with
      | nil => rfl
      | @cons b c bs cs hba _ ih =>
        simp only [List.filter_cons, clauseSatRaw_decode hba]
        cases (c.any fun l => decide (a.getD l.1 false = l.2))
        · simpa using ih
        · simpa using congrArg Nat.succ ih
    · have hfalse : (decide (a.length ≤ x.length) && validMax3SAT x) = false := by
        simp only [validMax3SAT, hx, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        tauto
      rw [hfalse, ite_eq_right (by simp)]
      unfold max3SATCount
      rw [hx]; dsimp only
      rw [ite_eq_right hcond', h0]

-- Bijective coding of polarity lists of length at most 3 into `0..14`.
private def patCode : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * patCode bs + if b then 2 else 1

private def patDecode : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (n % 2 = 1) :: patDecode (n / 2)

private theorem patCode_lt {bs : List Bool} (h : bs.length ≤ 3) : patCode bs < 15 := by
  have hbound : ∀ l : List Bool, patCode l + 1 < 2 ^ (l.length + 1) := by
    intro l
    induction l with
    | nil => decide
    | cons b l ih => cases b <;> simp [patCode, pow_succ] <;> omega
  have h1 := hbound bs
  have h2 : 2 ^ (bs.length + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem patDecode_patCode (bs : List Bool) : patDecode (patCode bs) = bs := by
  induction bs with
  | nil => simp [patCode, patDecode]
  | cons b bs ih =>
    cases b
    · rw [patCode, ite_eq_right (by simp), patDecode]
      have h1 : (2 * patCode bs) % 2 = 0 := by omega
      have h2 : (2 * patCode bs) / 2 = patCode bs := by omega
      simp [h1, h2, ih]
    · rw [patCode, ite_eq_left rfl, show 2 * patCode bs + 2 = (2 * patCode bs + 1) + 1 by omega,
        patDecode]
      have h1 : (2 * patCode bs + 1) % 2 = 1 := by omega
      have h2 : (2 * patCode bs + 1) / 2 = patCode bs := by omega
      simp [h1, h2, ih]

private def max3SATAccepts (j : ℕ) (bs : List Bool) : Bool :=
  (List.zipWith (fun p b => p == b) (patDecode j) bs).any id

private def clauseToWindow (c : CNFClause) : List ℕ × ℕ :=
  (c.map Prod.fst, patCode (c.map Prod.snd))

private theorem max3SATAccepts_clause (c : CNFClause) (s : Bits) :
    max3SATAccepts (clauseToWindow c).2 ((clauseToWindow c).1.map fun v => s.getD v false) =
      c.any (fun l => decide (s.getD l.1 false = l.2)) := by
  unfold max3SATAccepts clauseToWindow
  rw [patDecode_patCode]
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.any_cons, id_eq, ih]
    cases s.getD l.1 false <;> cases l.2 <;> simp

private def max3SATWindows (x : Bits) : List (List ℕ × ℕ) :=
  match bitDecode (α := List Bool × CNF) x with
  | some (u, φ) =>
    if (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) ∧
        ∀ clause ∈ φ, clause.length ≤ 3 then
      φ.map clauseToWindow
    else []
  | none => []

private def clauseWindowRaw (c : Bits) : Bits :=
  let l0 := firstFrame c
  let r1 := afterFrame c
  let l1 := firstFrame r1
  let r2 := afterFrame r1
  let l2 := firstFrame r2
  let v0 := normalizeNat (firstFrame l0)
  let b0 := (afterFrame l0).headD false
  let v1 := normalizeNat (firstFrame l1)
  let b1 := (afterFrame l1).headD false
  let v2 := normalizeNat (firstFrame l2)
  let b2 := (afterFrame l2).headD false
  if c.isEmpty then delimit (bitEncode (([] : List ℕ), (0 : ℕ)))
  else if r1.isEmpty then
    delimit (delimit (delimit v0) ++ encodeNat (patCode [b0]))
  else if r2.isEmpty then
    delimit (delimit (delimit v0 ++ delimit v1) ++ encodeNat (patCode [b0, b1]))
  else
    delimit (delimit (delimit v0 ++ (delimit v1 ++ delimit v2)) ++
      encodeNat (patCode [b0, b1, b2]))

private theorem polyClauseWindowRaw : IsPolyTime clauseWindowRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := NormalizeMachine.isPolyTime_normalizeNat
  have hr2 := hA.comp hA
  have hv0 := (hF.comp hF).comp hN
  have hb0 := polyHead (hF.comp hA)
  have hv1 := ((hA.comp hF).comp hF).comp hN
  have hb1 := polyHead ((hA.comp hF).comp hA)
  have hv2 := ((hr2.comp hF).comp hF).comp hN
  have hb2 := polyHead ((hr2.comp hF).comp hA)
  have hstep {b : Bits → Bool} {r : Bits → Bits} (hb : IsPolyTime b) (hr : IsPolyTime r) :
      IsPolyTime fun c => encodeNat (2 * decodeNat (r c) + if b c then 2 else 1) := by
    have h := polyEncodeAdd (polyEncodeAdd hr hr)
      (polyIte hb (polyConst (encodeNat 2)) (polyConst (encodeNat 1)))
    convert h using 2 with c
    cases b c <;> simp only [↓reduceIte, Bool.false_eq_true, decode_encodeNat] <;>
      congr 1 <;> omega
  have hp1 : IsPolyTime fun c => encodeNat (patCode [(afterFrame (firstFrame c)).headD false]) := by
    simpa [patCode, decode_encodeNat] using hstep hb0 (polyConst (encodeNat 0))
  have hp2 : IsPolyTime fun c => encodeNat (patCode [(afterFrame (firstFrame c)).headD false,
      (afterFrame (firstFrame (afterFrame c))).headD false]) := by
    have hr := hstep hb1 (polyConst (encodeNat 0))
    simpa [patCode, decode_encodeNat] using hstep hb0 hr
  have hp3 : IsPolyTime fun c => encodeNat (patCode [(afterFrame (firstFrame c)).headD false,
      (afterFrame (firstFrame (afterFrame c))).headD false,
      (afterFrame (firstFrame (afterFrame (afterFrame c)))).headD false]) := by
    have hr := hstep hb1 (hstep hb2 (polyConst (encodeNat 0)))
    simpa [patCode, decode_encodeNat] using hstep hb0 hr
  have h1 := (polyPack (hv0.comp polyDelimit) hp1).comp polyDelimit
  have h2 := (polyPack (polyAppend (hv0.comp polyDelimit) (hv1.comp polyDelimit)) hp2).comp
    polyDelimit
  have h3 := (polyPack (polyAppend (hv0.comp polyDelimit)
    (polyAppend (hv1.comp polyDelimit) (hv2.comp polyDelimit))) hp3).comp polyDelimit
  exact polyIte polyIsEmpty (polyConst (delimit (bitEncode (([] : List ℕ), (0 : ℕ)))))
    (polyIte (hA.comp polyIsEmpty) h1 (polyIte (hr2.comp polyIsEmpty) h2 h3))

private theorem clauseWindowRaw_decode {c : Bits} {clause : CNFClause}
    (hc : bitDecode c = some clause) (hlen : clause.length ≤ 3) :
    clauseWindowRaw c = delimit (bitEncode (clauseToWindow clause)) := by
  change (undelimitBlocks c).bind (List.mapM bitDecode) = some clause at hc
  obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hc
  have hfor := List.mapM_eq_some_iff_forall₂.mp hmap
  rw [blocks_decode_sound hbs]
  have hlit : ∀ {l : Bits} {lit : ℕ × Bool}, bitDecode l = some lit →
      normalizeNat (firstFrame l) = encodeNat lit.1 ∧ (afterFrame l).headD false = lit.2 := by
    intro l lit hl
    obtain ⟨hv, hb⟩ := decode_pair_fields hl
    have hdv : decodeNat (firstFrame l) = lit.1 := Option.some.inj hv
    have hdb : afterFrame l = [lit.2] := bool_eq_of_decode hb
    exact ⟨by rw [normalizeNat_eq_encode_decode, hdv], by rw [hdb]; rfl⟩
  have hne : ∀ p r : Bits, (delimit p ++ r).isEmpty = false := fun p _ => by
    cases p <;> simp [delimit]
  have hne0 : ∀ p : Bits, (delimit p).isEmpty = false := fun p => by cases p <;> simp [delimit]
  have hf0 : ∀ p : Bits, firstFrame (delimit p) = p := fun p => by
    simpa using firstFrame_delimit p []
  have ha0 : ∀ p : Bits, afterFrame (delimit p) = [] := fun p => by
    simpa using afterFrame_delimit p []
  cases hfor with
  | nil => rfl
  | @cons a0 b0 _ _ h0 hfor1 =>
    obtain ⟨hv0, hb0⟩ := hlit h0
    cases hfor1 with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        clauseWindowRaw, hne0, hf0, ha0, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte, hv0, hb0]
      change delimit (delimit (delimit (encodeNat b0.1)) ++ encodeNat (patCode [b0.2])) =
        delimit (delimit (delimit (encodeNat b0.1) ++ []) ++ encodeNat (patCode [b0.2])); simp
    | @cons a1 b1 _ _ h1 hfor2 =>
      obtain ⟨hv1, hb1⟩ := hlit h1
      cases hfor2 with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, clauseWindowRaw, hne, hne0, firstFrame_delimit, afterFrame_delimit,
          hf0, ha0, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte, hv0, hb0, hv1, hb1]
        change delimit (delimit (delimit (encodeNat b0.1) ++ delimit (encodeNat b1.1)) ++
            encodeNat (patCode [b0.2, b1.2])) =
          delimit (delimit (delimit (encodeNat b0.1) ++ (delimit (encodeNat b1.1) ++ [])) ++
            encodeNat (patCode [b0.2, b1.2])); simp
      | @cons a2 b2 _ _ h2 hfor3 =>
        obtain ⟨hv2, hb2⟩ := hlit h2
        cases hfor3 with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, clauseWindowRaw, hne, hne0, firstFrame_delimit, afterFrame_delimit,
            hf0, Bool.false_eq_true, ↓reduceIte, hv0, hb0, hv1, hb1, hv2, hb2]
          change delimit (delimit (delimit (encodeNat b0.1) ++
              (delimit (encodeNat b1.1) ++ delimit (encodeNat b2.1))) ++
              encodeNat (patCode [b0.2, b1.2, b2.2])) =
            delimit (delimit (delimit (encodeNat b0.1) ++
              (delimit (encodeNat b1.1) ++ (delimit (encodeNat b2.1) ++ []))) ++
              encodeNat (patCode [b0.2, b1.2, b2.2])); simp
        | cons _ _ => simp at hlen; omega

private theorem polyMax3SATWindows : IsPolyTime max3SATWindows := by
  apply polyDecode
  have hf : IsPolyTime fun s : Bits =>
      clauseWindowRaw (frameAt (encodeNat (afterFrame s).length) (firstFrame s)) :=
    (polyFrameAt (polyAfterFrame.comp polyLength) polyFirstFrame).comp polyClauseWindowRaw
  have hmarks : IsPolyTime frameMarks := polyScan marksStep (fun _ => []) false
  have hrange := polyRange (f := fun c i => clauseWindowRaw (frameAt (encodeNat i) c))
    hf polyAfterFrame (polyAfterFrame.comp hmarks)
  convert polyIte polyValidMax3SAT hrange (polyConst []) using 2 with x
  cases hx : bitDecode (α := List Bool × CNF) x with
  | none => simp [validMax3SAT, max3SATWindows, hx]; rfl
  | some p =>
    obtain ⟨u, φ⟩ := p
    obtain ⟨_, hφ⟩ := decode_pair_fields hx
    by_cases hok : (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) ∧
        ∀ clause ∈ φ, clause.length ≤ 3
    · have hval : validMax3SAT x = true := by simp only [validMax3SAT, hx, decide_eq_true hok]
      unfold max3SATWindows; rw [hx]; dsimp only
      rw [ite_eq_left hok, hval, ite_eq_left (by simp)]
      have hφ' : (undelimitBlocks (afterFrame x)).bind (List.mapM bitDecode) = some φ := hφ
      obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hφ'
      have hfor := List.mapM_eq_some_iff_forall₂.mp hmap
      have hmlen : (frameMarks (afterFrame x)).length = φ.length := by
        rw [blocks_decode_sound hbs, frameMarks_frames, List.length_replicate, hfor.length_eq]
      rw [Function.comp_apply, hmlen]
      have henc : ∀ (l : List CNFClause), bitEncode (l.map clauseToWindow) =
          (List.range l.length).flatMap fun i =>
            delimit (bitEncode (clauseToWindow (l.getD i []))) := fun l => by
        induction l with
        | nil => rfl
        | cons a l ih =>
          change delimit (bitEncode (clauseToWindow a)) ++ bitEncode (l.map clauseToWindow) = _
          rw [ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          rfl
      rw [henc φ]
      apply List.flatMap_congr; intro i hi; rw [List.mem_range] at hi
      have hdi : bitDecode (frameAt (encodeNat i) (afterFrame x)) = some φ[i] := by
        simpa using frameAt_decode hφ (j := encodeNat i) (by simpa using hi)
      rw [clauseWindowRaw_decode hdi (hok.2 _ (List.getElem_mem hi)), List.getD_eq_getElem _ _ hi]
    · have hval : validMax3SAT x = false := by simp only [validMax3SAT, hx, decide_eq_false hok]
      unfold max3SATWindows; rw [hx]; dsimp only
      rw [ite_eq_right hok, hval, ite_eq_right (by simp)]; rfl

private noncomputable def max3SATProblem : MAXSNPProblem where
  val := max3SATVal
  feas x s := decide (s.length ≤ x.length)
  enc p := (false, max3SATCount p.1 p.2, 1)
  bound := Polynomial.X
  feas_poly := polyLengthLe
  enc_poly := by
    have hcnt := polyMax3SATCountRaw
    have hraw : IsPolyTime fun s : Bits =>
        delimit [false] ++ (delimit (encodeNat (max3SATCount
          (unframeBits (firstFrame s)) (unframeBits (afterFrame s)))) ++ encodeNat 1) := by
      have hl : IsPolyTime fun s => unframeBits (firstFrame s) :=
        polyFirstFrame.comp (polyBlocks _ _ _)
      have hr : IsPolyTime fun s => unframeBits (afterFrame s) :=
        polyAfterFrame.comp (polyBlocks _ _ _)
      exact polyPack (polyConst [false])
        (polyPack ((polyPair hl hr).comp hcnt) (polyConst (encodeNat 1)))
    apply polyEncoded hraw
    rintro ⟨x, a⟩
    have he : bitEncode (x, a) = delimit (bitEncode x) ++ bitEncode a := rfl
    have he2 : bitEncode (false, max3SATCount x a, (1 : ℕ)) =
        delimit [false] ++ (delimit (encodeNat (max3SATCount x a)) ++ encodeNat 1) := by
      change delimit (bitEncode false) ++
        (delimit (bitEncode (max3SATCount x a)) ++ bitEncode (1 : ℕ)) = _
      rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat]
      rfl
    rw [he2, he]
    simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  feas_len x s h := by simpa using h
  val_eq x s := by
    by_cases h : s.length ≤ x.length
    · simp only [h, decide_true, ↓reduceIte, Bool.false_eq_true, one_mul, Nat.cast_one, div_one,
        max3SATVal, max3SATCount]
      cases bitDecode (α := List Bool × CNF) x with
      | none => simp
      | some p =>
        obtain ⟨u, φ⟩ := p
        dsimp only
        by_cases h2 : (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) ∧
            ∀ clause ∈ φ, clause.length ≤ 3
        · rw [ite_eq_left ⟨True.intro, h2.1, h2.2⟩, ite_eq_left ⟨True.intro, h2.1, h2.2⟩]
        · rw [ite_eq_right (fun hc => h2 hc.2), ite_eq_right (fun hc => h2 hc.2)]; simp
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, max3SATVal]
      cases bitDecode (α := List Bool × CNF) x with
      | none => rfl
      | some p =>
        dsimp only
        rw [ite_eq_right (fun hc => hc.1)]
  val_nonneg x s := by
    unfold max3SATVal
    cases bitDecode (α := List Bool × CNF) x with
    | none => exact le_rfl
    | some p =>
      dsimp only
      split
      · exact Nat.cast_nonneg _
      · exact le_rfl
  den_ne _ _ := Nat.one_ne_zero
  feas_nonempty x := ⟨[], by simp⟩
  k := 3
  patCount := 15
  windows := max3SATWindows
  accepts := max3SATAccepts
  windows_poly := polyMax3SATWindows
  windows_len := ⟨Polynomial.X, fun x => by
    unfold max3SATWindows
    cases hx : bitDecode (α := List Bool × CNF) x with
    | none => simp
    | some p =>
      dsimp only
      split
      · simpa using decoded_snd_list_length_le hx
      · simp⟩
  windows_width x w hw := by
    unfold max3SATWindows at hw
    cases hx : bitDecode (α := List Bool × CNF) x with
    | none => simp [hx] at hw
    | some p =>
      simp only [hx] at hw
      split at hw
      · next hok =>
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
        exact ⟨by simpa [clauseToWindow] using hok.2 c hc,
          patCode_lt (by simpa using hok.2 c hc)⟩
      · simp at hw
  val_count x s hs := by
    have hlen : s.length ≤ x.length := by simpa using hs
    unfold max3SATVal max3SATWindows
    cases hx : bitDecode (α := List Bool × CNF) x with
    | none => simp
    | some p =>
      obtain ⟨u, φ⟩ := p
      dsimp only
      by_cases hok : (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) ∧
          ∀ clause ∈ φ, clause.length ≤ 3
      · rw [ite_eq_left ⟨hlen, hok.1, hok.2⟩, ite_eq_left hok]
        congr 1
        rw [List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro c _
        simpa [Function.comp_def] using (max3SATAccepts_clause c s).symm
      · rw [ite_eq_right (fun hc => hok hc.2), ite_eq_right hok]
        simp
  feas_canonical x s := by simp

private theorem optVal_le_of_forall {M : NPOProblem} {x : Bits} {c : ℚ}
    (h : ∀ s : Bits, s.length ≤ M.bound.eval x.length → M.val x s ≤ c) :
    optVal M x ≤ c := by
  unfold optVal
  rw [Finset.max'_le_iff]
  intro y hy
  obtain ⟨⟨len, f⟩, hmem, rfl⟩ := Finset.mem_image.mp hy
  have hlen : len ≤ M.bound.eval x.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp
    (Finset.mem_product.mp hmem).1)
  exact h _ (by simp [hlen])

private theorem val_le_optVal {M : NPOProblem} {x s : Bits}
    (hs : s.length ≤ M.bound.eval x.length) :
    M.val x s ≤ optVal M x := by
  unfold optVal
  apply Finset.le_max'
  rw [Finset.mem_image]
  refine ⟨(s.length, fun i => s.getD i.val false),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs), Finset.mem_univ _⟩, ?_⟩
  congr 1
  apply List.ext_getElem
  · simp [hs]
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_ofFn]
    exact List.getD_eq_getElem s false hi2

private def max3SATApprox (x : Bits) : Bits :=
  if max3SATCount x (List.replicate x.length true) ≤ max3SATCount x [] then []
  else List.replicate x.length true

private theorem polyMax3SATApprox : IsPolyTime max3SATApprox := by
  have hallTrue : IsPolyTime fun x : Bits => List.replicate x.length true := by
    have he : scan (fun () (_ : Bool) => ((), [true])) (fun () => []) () =
        fun x => List.replicate x.length true := by
      funext x
      induction x with
      | nil => rfl
      | cons _ x ih => simp [scan, ih, List.replicate_succ]
    rw [← he]
    exact polyScan _ _ _
  have hid : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  have hF := (polyPair hid (polyConst [])).comp polyMax3SATCountRaw
  have hT := (polyPair hid hallTrue).comp polyMax3SATCountRaw
  have hlt := polyNatLt hF hT
  have h := polyIte hlt hallTrue (polyConst [])
  convert h using 2 with x
  simp only [Function.comp_apply, decode_encodeNat, max3SATApprox]
  by_cases hle : max3SATCount x (List.replicate x.length true) ≤ max3SATCount x []
  · have hnl : ¬ max3SATCount x [] < max3SATCount x (List.replicate x.length true) := by omega
    simp [hle, hnl]
  · have hl : max3SATCount x [] < max3SATCount x (List.replicate x.length true) := by omega
    simp [hle, hl]

private theorem apx_max3SATProblem : APX max3SATProblem.toNPOProblem := by
  refine ⟨2, max3SATApprox, by norm_num, polyMax3SATApprox, fun x => ⟨by
      unfold max3SATApprox; split <;> simp [max3SATProblem], ?_⟩⟩
  change optVal max3SATProblem.toNPOProblem x / 2 ≤ max3SATVal x (max3SATApprox x)
  cases hx : bitDecode (α := List Bool × CNF) x with
  | none =>
    have hopt : optVal max3SATProblem.toNPOProblem x ≤ 0 :=
      optVal_le_of_forall fun s _ => by simp [max3SATProblem, max3SATVal, hx]
    have hval : max3SATVal x (max3SATApprox x) = 0 := by simp [max3SATVal, hx]
    linarith
  | some p =>
    obtain ⟨u, φ⟩ := p
    by_cases hok : (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) ∧
        ∀ clause ∈ φ, clause.length ≤ 3
    · have huLe : u.length ≤ x.length := decoded_fst_list_length_le hx
      have hopt : optVal max3SATProblem.toNPOProblem x ≤
          ((φ.filter fun c => !c.isEmpty).length : ℚ) := by
        apply optVal_le_of_forall
        intro s hs
        simp only [max3SATProblem, max3SATVal, hx, Polynomial.eval_X] at hs ⊢
        rw [ite_eq_left ⟨hs, hok.1, hok.2⟩]
        norm_cast
        clear hx hok huLe hs
        induction φ with
        | nil => simp
        | cons c cs ih =>
          simp only [List.filter_cons]
          cases c with
          | nil => simpa using ih
          | cons l ls =>
            simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.length_cons]
            split
            · simp only [List.length_cons]; omega
            · omega
      have hvalEq (a : Bits) (ha : a.length ≤ x.length) :
          max3SATVal x a = (max3SATCount x a : ℚ) ∧
          max3SATCount x a =
            (φ.filter fun c => c.any fun l => decide (a.getD l.1 false = l.2)).length := by
        unfold max3SATVal max3SATCount
        rw [hx]; dsimp only
        rw [ite_eq_left ⟨ha, hok.1, hok.2⟩, ite_eq_left ⟨ha, hok.1, hok.2⟩]; exact ⟨rfl, rfl⟩
      have hsum : (φ.filter fun c => !c.isEmpty).length ≤
          max3SATCount x [] + max3SATCount x (List.replicate x.length true) := by
        rw [(hvalEq [] (by simp)).2, (hvalEq _ (by simp)).2]
        have hvar := hok.1
        clear hvalEq hopt hx hok
        induction φ with
        | nil => simp
        | cons c cs ih =>
          have hcs := ih (fun c' hc' => hvar c' (by simp [hc']))
          have hmono (hd : CNFClause) (p : CNFClause → Bool) :
              (cs.filter p).length ≤ ((hd :: cs).filter p).length := by
            simp only [List.filter_cons]; split_ifs <;> simp
          cases c with
          | nil =>
            simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, List.any_nil]
            exact hcs
          | cons l ls =>
            rcases l with ⟨v, b⟩
            have hlt : v < x.length :=
              (hvar ((v, b) :: ls) (by simp) (v, b) (by simp)).trans_le huLe
            have hL : ((((v, b) :: ls) :: cs).filter fun c => !c.isEmpty).length =
                (cs.filter fun c => !c.isEmpty).length + 1 := by
              simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
                List.length_cons]
            rw [hL]
            cases b with
            | false =>
              have hf : ([] : Bits).getD v false = false := rfl
              have hF1 : ((((v, false) :: ls) :: cs).filter fun c =>
                  c.any fun l => decide ([].getD l.1 false = l.2)).length =
                  (cs.filter fun c => c.any fun l =>
                    decide ([].getD l.1 false = l.2)).length + 1 := by
                simp only [List.filter_cons, List.any_cons, hf, decide_true, Bool.true_or,
                  ↓reduceIte, List.length_cons]
              have hT1 := hmono ((v, false) :: ls) (fun c =>
                c.any fun l => decide ((List.replicate x.length true).getD l.1 false = l.2))
              rw [hF1]; omega
            | true =>
              have ht : ((List.replicate x.length true).getD v false = true) := by
                rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
              have hT1 : ((((v, true) :: ls) :: cs).filter fun c =>
                  c.any fun l =>
                    decide ((List.replicate x.length true).getD l.1 false = l.2)).length =
                  (cs.filter fun c => c.any fun l =>
                    decide ((List.replicate x.length true).getD l.1 false = l.2)).length + 1 := by
                simp only [List.filter_cons, List.any_cons, ht, decide_true, Bool.true_or,
                  ↓reduceIte, List.length_cons]
              have hF1 := hmono ((v, true) :: ls)
                (fun c => c.any fun l => decide ([].getD l.1 false = l.2))
              rw [hT1]; omega
      have hmax : (max3SATCount x [] + max3SATCount x (List.replicate x.length true) : ℚ) ≤
          2 * max3SATVal x (max3SATApprox x) := by
        unfold max3SATApprox
        split
        · next hle =>
          rw [(hvalEq [] (by simp)).1]
          have : (max3SATCount x (List.replicate x.length true) : ℚ) ≤ (max3SATCount x [] : ℚ) :=
            Nat.cast_le.mpr hle
          linarith
        · next hle =>
          rw [(hvalEq _ (by simp)).1]
          have : (max3SATCount x [] : ℚ) ≤ (max3SATCount x (List.replicate x.length true) : ℚ) :=
            Nat.cast_le.mpr (by omega)
          linarith
      have hsumQ : ((φ.filter fun c => !c.isEmpty).length : ℚ) ≤
          max3SATCount x [] + max3SATCount x (List.replicate x.length true) := by
        exact_mod_cast hsum
      linarith
    · have hopt : optVal max3SATProblem.toNPOProblem x ≤ 0 :=
        optVal_le_of_forall fun s _ => by
          dsimp only [max3SATProblem]; unfold max3SATVal; rw [hx]; dsimp only
          rw [ite_eq_right (fun hc => hok hc.2)]
      have hval : max3SATVal x (max3SATApprox x) = 0 := by
        unfold max3SATVal; rw [hx]; dsimp only; rw [ite_eq_right (fun hc => hok hc.2)]
      linarith

/-! ### Splitting long clauses with an exact 1-clause gap -/

private def splitClause {α : Type} (mkAux : ℕ → α) :
    List (α × Bool) → ℕ → List (List (α × Bool))
  | [], _ => []
  | [a], _ => [[a]]
  | [a, b], _ => [[a, b]]
  | [a, b, c], _ => [[a, b, c]]
  | a :: b :: c :: d :: rest, z =>
      [a, b, (mkAux z, true)] ::
        splitClause mkAux ((mkAux z, false) :: c :: d :: rest) (z + 1)
termination_by L => L.length

private theorem splitClause_clause_len {α : Type} (mkAux : ℕ → α)
    (L : List (α × Bool)) (z : ℕ) :
    ∀ C ∈ splitClause mkAux L z, C.length ≤ 3 := by
  fun_induction splitClause mkAux L z with
  | case1 => simp
  | case2 => simp
  | case3 => simp
  | case4 => simp
  | case5 a b c d rest z ih =>
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC'
    · simp
    · exact ih C hC'

private theorem splitClause_length_le {α : Type} (mkAux : ℕ → α)
    (L : List (α × Bool)) (z : ℕ) :
    (splitClause mkAux L z).length ≤ L.length := by
  fun_induction splitClause mkAux L z with
  | case1 => simp
  | case2 => simp
  | case3 => simp
  | case4 => simp
  | case5 a b c d rest z ih =>
    simp only [List.length_cons] at ih ⊢
    omega

private theorem splitClause_length_pos {α : Type} (mkAux : ℕ → α)
    {L : List (α × Bool)} (hL : L ≠ []) (z : ℕ) :
    0 < (splitClause mkAux L z).length := by
  fun_induction splitClause mkAux L z with
  | case1 => exact absurd rfl hL
  | case2 => simp
  | case3 => simp
  | case4 => simp
  | case5 => simp

private theorem splitClause_vars {α : Type} (mkAux : ℕ → α)
    (L : List (α × Bool)) (z : ℕ) :
    ∀ C ∈ splitClause mkAux L z, ∀ l ∈ C,
      l ∈ L ∨ ∃ j, z ≤ j ∧ j + 3 < z + L.length ∧ l.1 = mkAux j := by
  fun_induction splitClause mkAux L z with
  | case1 => simp
  | case2 a =>
    intro C hC l hl
    simp only [List.mem_singleton] at hC
    rcases hC with rfl
    simp only [List.mem_singleton] at hl
    rcases hl with rfl
    exact Or.inl (by simp)
  | case3 a b =>
    intro C hC l hl
    simp only [List.mem_singleton] at hC
    subst hC
    exact Or.inl hl
  | case4 a b c =>
    intro C hC l hl
    simp only [List.mem_singleton] at hC
    subst hC
    exact Or.inl hl
  | case5 a b c d rest z ih =>
    intro C hC l hl
    rcases List.mem_cons.mp hC with rfl | hC'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr ⟨z, le_rfl, by simp, rfl⟩
    · rcases ih C hC' l hl with hl' | ⟨j, hj1, hj2, hjeq⟩
      · rcases List.mem_cons.mp hl' with rfl | hl''
        · exact Or.inr ⟨z, le_rfl, by simp, rfl⟩
        · exact Or.inl (by simp [hl''])
      · exact Or.inr ⟨j, by omega, by simp at hj2 ⊢; omega, hjeq⟩

private theorem splitClause_map {α β : Type} (φ : α → β) (mkAux : ℕ → α)
    (L : List (α × Bool)) (z : ℕ) :
    (splitClause mkAux L z).map (List.map (Prod.map φ id)) =
      splitClause (φ ∘ mkAux) (L.map (Prod.map φ id)) z := by
  fun_induction splitClause mkAux L z with
  | case1 => simp [splitClause]
  | case2 => simp [splitClause]
  | case3 => simp [splitClause]
  | case4 => simp [splitClause]
  | case5 a b c d rest z ih =>
    simp only [List.map_cons, splitClause, Prod.map_apply, id_eq] at ih ⊢
    rw [ih]
    rfl

private def satClauseFn (v : ℕ → Bool) (c : CNFClause) : Bool :=
  c.any fun l => decide (v l.1 = l.2)

private def satCountFn (φ : CNF) (v : ℕ → Bool) : ℕ :=
  (φ.filter (satClauseFn v)).length

private theorem satCountFn_append (φ ψ : CNF) (v : ℕ → Bool) :
    satCountFn (φ ++ ψ) v = satCountFn φ v + satCountFn ψ v := by
  simp [satCountFn, List.filter_append]

private theorem satCountFn_le_length (φ : CNF) (v : ℕ → Bool) :
    satCountFn φ v ≤ φ.length :=
  List.length_filter_le _ _

private theorem satCountFn_congr {φ : CNF} {v₁ v₂ : ℕ → Bool}
    (h : ∀ C ∈ φ, ∀ l ∈ C, v₁ l.1 = v₂ l.1) :
    satCountFn φ v₁ = satCountFn φ v₂ := by
  unfold satCountFn
  congr 1
  apply List.filter_congr
  intro C hC
  unfold satClauseFn
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, hsat⟩
    exact ⟨l, hl, (h C hC l hl).symm.trans hsat⟩
  · rintro ⟨l, hl, hsat⟩
    exact ⟨l, hl, (h C hC l hl).trans hsat⟩

private theorem splitClause_sat_complete (L : List (ℕ × Bool)) (z : ℕ)
    (hL : L ≠ []) (hvars : ∀ l ∈ L, l.1 < z) (v : ℕ → Bool)
    (hsat : ∃ l ∈ L, v l.1 = l.2) :
    ∃ v' : ℕ → Bool,
      (∀ i, i < z ∨ z + L.length ≤ i → v' i = v i) ∧
      satCountFn (splitClause id L z) v' = (splitClause id L z).length := by
  fun_induction splitClause id L z generalizing v with
  | case1 => exact absurd rfl hL
  | case2 a =>
    obtain ⟨l, hl, hlv⟩ := hsat
    simp only [List.mem_singleton] at hl; subst hl
    exact ⟨v, fun _ _ => rfl, by simp [satCountFn, satClauseFn, hlv]⟩
  | case3 a b =>
    obtain ⟨l, hl, hlv⟩ := hsat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    exact ⟨v, fun _ _ => rfl, by rcases hl with rfl | rfl <;> simp [satCountFn, satClauseFn, hlv]⟩
  | case4 a b c =>
    obtain ⟨l, hl, hlv⟩ := hsat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    exact ⟨v, fun _ _ => rfl, by
      rcases hl with rfl | rfl | rfl <;> simp [satCountFn, satClauseFn, hlv]⟩
  | case5 a b c d rest z ih =>
    have hvars' : ∀ l ∈ ((z, false) :: c :: d :: rest), l.1 < z + 1 := fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hl'
      · omega
      · exact Nat.lt_succ_of_lt (hvars l (by simp [hl']))
    have hlift : ∀ (bval : Bool) (v' : ℕ → Bool),
        (∀ i, i < z + 1 ∨ z + 1 + ((z, false) :: c :: d :: rest).length ≤ i →
          v' i = Function.update v z bval i) →
        ∀ i, i < z ∨ z + (a :: b :: c :: d :: rest).length ≤ i → v' i = v i := by
      intro bval v' hag i hi
      rw [hag i (by simp only [List.length_cons] at hi ⊢; omega)]
      simp [show i ≠ z by simp only [List.length_cons] at hi; omega]
    by_cases hab : v a.1 = a.2 ∨ v b.1 = b.2
    · let v₁ := Function.update v z false
      obtain ⟨v', hag, hcnt⟩ := ih (by simp) hvars' v₁ ⟨(z, false), by simp, by simp [v₁]⟩
      have hva : v' a.1 = v a.1 := hlift false v' hag a.1 (Or.inl (hvars a (by simp)))
      have hvb : v' b.1 = v b.1 := hlift false v' hag b.1 (Or.inl (hvars b (by simp)))
      have hfirst : satClauseFn v' [a, b, (z, true)] = true := by
        rcases hab with ha | hb <;> [simp [satClauseFn, hva, ha]; simp [satClauseFn, hvb, hb]]
      refine ⟨v', hlift false v' hag, ?_⟩
      simp only [satCountFn, id_eq, List.filter_cons, hfirst, ↓reduceIte,
        List.length_cons] at hcnt ⊢
      exact congrArg Nat.succ hcnt
    · push Not at hab
      obtain ⟨l, hl, hlv⟩ := hsat
      have hl' : l ∈ c :: d :: rest := by
        rcases List.mem_cons.mp hl with rfl | h1
        · exact absurd hlv hab.1
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact absurd hlv hab.2
          · exact h2
      let v₁ := Function.update v z true
      obtain ⟨v', hag, hcnt⟩ := ih (by simp) hvars' v₁
        ⟨l, by simp [hl'], by simp [v₁, Nat.ne_of_lt (hvars l hl), hlv]⟩
      have hvz : v' z = true := by rw [hag z (Or.inl (by omega))]; simp [v₁]
      have hfirst : satClauseFn v' [a, b, (z, true)] = true := by simp [satClauseFn, hvz]
      refine ⟨v', hlift true v' hag, ?_⟩
      simp only [satCountFn, id_eq, List.filter_cons, hfirst, ↓reduceIte,
        List.length_cons] at hcnt ⊢
      exact congrArg Nat.succ hcnt

private theorem splitClause_sat_sound (L : List (ℕ × Bool)) (z : ℕ)
    (hL : L ≠ []) (hvars : ∀ l ∈ L, l.1 < z) (v : ℕ → Bool)
    (hunsat : ∀ l ∈ L, v l.1 ≠ l.2) :
    ∀ v' : ℕ → Bool, (∀ i < z, v' i = v i) →
      satCountFn (splitClause id L z) v' + 1 ≤ (splitClause id L z).length := by
  fun_induction splitClause id L z generalizing v with
  | case1 => exact absurd rfl hL
  | case2 a =>
    intro v' hag
    simp [satCountFn, satClauseFn, hag a.1 (hvars a (by simp)), hunsat a (by simp)]
  | case3 a b =>
    intro v' hag
    simp [satCountFn, satClauseFn, hag a.1 (hvars a (by simp)), hag b.1 (hvars b (by simp)),
      hunsat a (by simp), hunsat b (by simp)]
  | case4 a b c =>
    intro v' hag
    simp [satCountFn, satClauseFn, hag a.1 (hvars a (by simp)), hag b.1 (hvars b (by simp)),
      hag c.1 (hvars c (by simp)), hunsat a (by simp), hunsat b (by simp), hunsat c (by simp)]
  | case5 a b c d rest z ih =>
    intro v' hag
    have ha : v' a.1 ≠ a.2 := by rw [hag a.1 (hvars a (by simp))]; exact hunsat a (by simp)
    have hb : v' b.1 ≠ b.2 := by rw [hag b.1 (hvars b (by simp))]; exact hunsat b (by simp)
    cases hvz : v' z with
    | false =>
      have hfirst : satClauseFn v' [a, b, (z, true)] = false := by
        simp [satClauseFn, ha, hb, hvz]
      have hle := satCountFn_le_length (splitClause id ((z, false) :: c :: d :: rest) (z + 1)) v'
      simp only [satCountFn, id_eq, List.filter_cons, hfirst, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] at hle ⊢
      omega
    | true =>
      have hvars' : ∀ l ∈ ((z, false) :: c :: d :: rest), l.1 < z + 1 := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl'
        · omega
        · exact Nat.lt_succ_of_lt (hvars l (by simp [hl']))
      have hunsat' : ∀ l ∈ ((z, false) :: c :: d :: rest), v' l.1 ≠ l.2 := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl'
        · simp [hvz]
        · rw [hag l.1 (hvars l (by simp [hl']))]
          exact hunsat l (by simp [hl'])
      have hrec := ih (by simp) hvars' v' hunsat' v' (fun _ _ => rfl)
      have hfirst : satClauseFn v' [a, b, (z, true)] = true := by simp [satClauseFn, hvz]
      simp only [satCountFn, id_eq, List.filter_cons, hfirst, ↓reduceIte,
        List.length_cons] at hrec ⊢
      omega

private theorem splitClause_sat_tight (L : List (ℕ × Bool)) (z : ℕ)
    (hL : L ≠ []) (hvars : ∀ l ∈ L, l.1 < z) (v : ℕ → Bool)
    (hunsat : ∀ l ∈ L, v l.1 ≠ l.2) :
    ∃ v' : ℕ → Bool,
      (∀ i, i < z ∨ z + L.length ≤ i → v' i = v i) ∧
      satCountFn (splitClause id L z) v' + 1 = (splitClause id L z).length := by
  have hshort : ∀ (L' : List (ℕ × Bool)), splitClause id L' z = [L'] →
      (∀ l ∈ L', v l.1 ≠ l.2) →
      ∃ v' : ℕ → Bool,
        (∀ i, i < z ∨ z + L'.length ≤ i → v' i = v i) ∧
        satCountFn (splitClause id L' z) v' + 1 = (splitClause id L' z).length := by
    intro L' hsplit hu
    have hsatF : satClauseFn v L' = false := by
      simp only [satClauseFn, List.any_eq_false]
      exact fun l hl h => hu l hl (of_decide_eq_true h)
    exact ⟨v, fun _ _ => rfl, by simp [hsplit, satCountFn, hsatF]⟩
  match L with
  | [] => exact absurd rfl hL
  | [a] => exact hshort [a] (by simp [splitClause]) hunsat
  | [a, b] => exact hshort [a, b] (by simp [splitClause]) hunsat
  | [a, b, c] => exact hshort [a, b, c] (by simp [splitClause]) hunsat
  | a :: b :: c :: d :: rest =>
    let v₁ := Function.update v z false
    have hvars' : ∀ l ∈ ((z, false) :: c :: d :: rest), l.1 < z + 1 := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · omega
      · exact Nat.lt_succ_of_lt (hvars l (by simp [hl']))
    obtain ⟨v', hag, hcnt⟩ := splitClause_sat_complete ((z, false) :: c :: d :: rest) (z + 1)
      (by simp) hvars' v₁ ⟨(z, false), by simp, by simp [v₁]⟩
    refine ⟨v', ?_, ?_⟩
    · intro i hi
      have hi' : i < z + 1 ∨ z + 1 + ((z, false) :: c :: d :: rest).length ≤ i := by
        simp only [List.length_cons] at hi ⊢; omega
      rw [hag i hi']
      have hne : i ≠ z := by simp only [List.length_cons] at hi; omega
      simp [v₁, hne]
    · have hva : v' a.1 ≠ a.2 := by
        have ha : a.1 < z := hvars a (by simp)
        rw [hag a.1 (Or.inl (by omega))]; simp [v₁, Nat.ne_of_lt ha, hunsat a (by simp)]
      have hvb : v' b.1 ≠ b.2 := by
        have hb : b.1 < z := hvars b (by simp)
        rw [hag b.1 (Or.inl (by omega))]; simp [v₁, Nat.ne_of_lt hb, hunsat b (by simp)]
      have hvz : v' z = false := by rw [hag z (Or.inl (by omega))]; simp [v₁]
      have hfirst : satClauseFn v' [a, b, (z, true)] = false := by
        simp [satClauseFn, hva, hvb, hvz]
      simp only [splitClause, satCountFn, id_eq, List.filter_cons, hfirst,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] at hcnt ⊢
      exact congrArg Nat.succ hcnt

/-! ### Window profiles, templates, and the MAXSNP-to-MAX-3SAT gadget -/

private def stride (k : ℕ) : ℕ := 2 * 2 ^ k

private structure Profile (k P : ℕ) where
  len : Fin (k + 1)
  pat : Fin (P + 1)
  active : Fin k → Bool
  same : Fin k → Fin k → Bool
  deriving DecidableEq

private def profileEquiv (k P : ℕ) :
    Profile k P ≃ Fin (k + 1) × Fin (P + 1) × (Fin k → Bool) × (Fin k → Fin k → Bool) where
  toFun p := (p.len, p.pat, p.active, p.same)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFiniteProfile (k P : ℕ) : Finite (Profile k P) :=
  Finite.of_equiv _ (profileEquiv k P).symm

private def profileOf (k P B : ℕ) (vs : List ℕ) (j : ℕ) : Profile k P where
  len := ⟨min vs.length k, by omega⟩
  pat := ⟨min j P, by omega⟩
  active a := decide (a.val < vs.length ∧ vs.getD a.val 0 < B)
  same a b := decide (a.val < vs.length ∧ b.val < vs.length ∧ vs.getD a.val 0 = vs.getD b.val 0)

private def actSlots {k P : ℕ} (p : Profile k P) : List (Fin k) :=
  (List.finRange k).filter fun a =>
    decide (a.val < p.len.val) && p.active a &&
      (List.finRange k).all fun b => !(decide (b.val < a.val) && p.same b a)

private theorem actSlots_length_le {k P : ℕ} (p : Profile k P) : (actSlots p).length ≤ k := by
  calc (actSlots p).length ≤ (List.finRange k).length := List.length_filter_le _ _
    _ = k := List.length_finRange

private def allBitLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBitLists n).map (false :: ·) ++ (allBitLists n).map (true :: ·)

private theorem mem_allBitLists_iff {n : ℕ} {t : List Bool} :
    t ∈ allBitLists n ↔ t.length = n := by
  induction n generalizing t with
  | zero =>
    cases t <;> simp [allBitLists]
  | succ n ih =>
    simp only [allBitLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;> simp [ih.mp hs]
    · intro hlen
      cases t with
      | nil => simp at hlen
      | cons b s =>
        have hs : s ∈ allBitLists n := ih.mpr (by simpa using hlen)
        cases b
        · exact Or.inl ⟨s, hs, rfl⟩
        · exact Or.inr ⟨s, hs, rfl⟩

private theorem length_allBitLists (n : ℕ) : (allBitLists n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allBitLists, ih, pow_succ]; omega

private def evalProfileVec {k P : ℕ} (p : Profile k P) (t : List Bool) : List Bool :=
  ((List.finRange k).take p.len.val).map fun a =>
    if p.active a then
      match (actSlots p).findIdx? (fun b => p.same b a) with
      | some idx => t.getD idx false
      | none => false
    else false

private theorem actSlots_profileOf_props {k P B : ℕ} {vs : List ℕ} {j : ℕ}
    (hlen : vs.length ≤ k) :
    let p := profileOf k P B vs j
    (∀ a ∈ actSlots p, a.val < vs.length ∧ vs.getD a.val 0 < B) ∧
    (∀ a₁ ∈ actSlots p, ∀ a₂ ∈ actSlots p,
      vs.getD a₁.val 0 = vs.getD a₂.val 0 → a₁ = a₂) ∧
    (∀ a : Fin k, a.val < vs.length → vs.getD a.val 0 < B →
      ∃ b ∈ actSlots p, p.same b a = true) := by
  intro p
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [actSlots, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, p, profileOf] at ha
    exact ha.1.2
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [actSlots, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, p, profileOf] at ha₁ ha₂
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h := ha₂.2 a₁ True.intro
      rcases h with h1 | h2
      · exact h1 hlt
      · exact h2 ⟨ha₁.1.2.1, ha₂.1.2.1, heq⟩
    · have h := ha₁.2 a₂ True.intro
      rcases h with h1 | h2
      · exact h1 hlt
      · exact h2 ⟨ha₂.1.2.1, ha₁.1.2.1, heq.symm⟩
  · intro a ha hltB
    have hex : ∃ m, m < vs.length ∧ vs.getD m 0 = vs.getD a.val 0 := ⟨a.val, ha, rfl⟩
    classical
    let m := Nat.find hex
    have hm : m < vs.length ∧ vs.getD m 0 = vs.getD a.val 0 := Nat.find_spec hex
    have hmin : ∀ m' < m, ¬ (m' < vs.length ∧ vs.getD m' 0 = vs.getD a.val 0) :=
      fun m' hm' => Nat.find_min hex hm'
    refine ⟨⟨m, lt_of_lt_of_le hm.1 hlen⟩, ?_, ?_⟩
    · simp only [actSlots, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, p, profileOf, Nat.min_eq_left hlen]
      refine ⟨⟨hm.1, hm.1, hm.2.symm ▸ hltB⟩, fun b _ => ?_⟩
      by_cases hbm : b.val < m
      · right
        rintro ⟨hb1, _, hbeq⟩
        exact hmin b.val hbm ⟨hb1, hbeq.trans hm.2⟩
      · left; exact hbm
    · simp only [p, profileOf, decide_eq_true_eq]
      exact ⟨hm.1, ha, hm.2⟩

private theorem evalProfileVec_eq {k P B : ℕ} {vs : List ℕ} {j : ℕ}
    (hlen : vs.length ≤ k) (v : ℕ → Bool) (hv : ∀ m, B ≤ m → v m = false) :
    let p := profileOf k P B vs j
    evalProfileVec p ((actSlots p).map fun a => v (vs.getD a.val 0)) = vs.map v := by
  intro p
  have hprops := actSlots_profileOf_props (k := k) (P := P) (B := B) (j := j) hlen
  have hlenp : p.len.val = vs.length := Nat.min_eq_left hlen
  apply List.ext_getElem
  · simp [evalProfileVec, hlenp, hlen]
  · intro i hi1 hi2
    have hivs : i < vs.length := by simpa using hi2
    have hik : i < k := lt_of_lt_of_le hivs hlen
    simp only [evalProfileVec, List.getElem_map, List.getElem_take, List.getElem_finRange,
      Fin.cast_mk]
    have hget : vs.getD i 0 = vs[i] := List.getD_eq_getElem vs 0 hivs
    by_cases hB : vs[i] < B
    · have hact : p.active ⟨i, hik⟩ = true := by
        simp only [p, profileOf, decide_eq_true_eq]; exact ⟨hivs, hget.symm ▸ hB⟩
      rw [hact, ite_eq_left rfl]
      obtain ⟨b, hbmem, hbsame⟩ := hprops.2.2 ⟨i, hik⟩ hivs (by rwa [hget])
      cases hfind : (actSlots p).findIdx? (fun c => p.same c ⟨i, hik⟩) with
      | none =>
        exfalso
        have hall := List.findIdx?_eq_none_iff.mp hfind
        exact Bool.false_ne_true ((hall b hbmem).symm.trans hbsame)
      | some idx =>
        dsimp only
        have hlt : idx < (actSlots p).length :=
          (List.findIdx?_eq_some_iff_getElem.mp hfind).1
        have hsat : p.same ((actSlots p)[idx]) ⟨i, hik⟩ = true :=
          (List.findIdx?_eq_some_iff_getElem.mp hfind).2.1
        have hsat' : vs.getD ((actSlots p)[idx]).val 0 = vs.getD i 0 :=
          (decide_eq_true_eq.mp hsat).2.2
        rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, hsat']
        exact congrArg v hget
    · have hact : p.active ⟨i, hik⟩ = false := by
        simp only [p, profileOf, decide_eq_false_iff_not]; rintro ⟨_, h⟩; exact hB (hget ▸ h)
      rw [hact, ite_eq_right (by simp)]
      exact (hv vs[i] (Nat.le_of_not_lt hB)).symm

private def acceptingMinterms (M' : MAXSNPProblem) (p : Profile M'.k M'.patCount) :
    List (List Bool) :=
  (allBitLists (actSlots p).length).filter fun t => M'.accepts p.pat.val (evalProfileVec p t)

private theorem acceptingMinterms_length_le (M' : MAXSNPProblem)
    (p : Profile M'.k M'.patCount) :
    (acceptingMinterms M' p).length ≤ 2 ^ M'.k := by
  calc (acceptingMinterms M' p).length
      ≤ (allBitLists (actSlots p).length).length := List.length_filter_le _ _
    _ = 2 ^ (actSlots p).length := length_allBitLists _
    _ ≤ 2 ^ M'.k := Nat.pow_le_pow_right (by omega) (actSlots_length_le p)

private def gadgetTemplate (M' : MAXSNPProblem) (p : Profile M'.k M'.patCount) :
    List (List ((Fin M'.k ⊕ ℕ) × Bool)) :=
  let S_p := acceptingMinterms M' p
  let act := actSlots p
  if S_p.isEmpty then []
  else
    let implClauses := S_p.zipIdx.flatMap fun (t, i) =>
      act.zipIdx.map fun (a, q) =>
        [(Sum.inr i, false), (Sum.inl a, t.getD q false)]
    let orLits := (List.range S_p.length).map fun i => (Sum.inr i, true)
    implClauses ++ splitClause Sum.inr orLits S_p.length

private theorem gadgetTemplate_clause_len (M' : MAXSNPProblem) (p : Profile M'.k M'.patCount) :
    ∀ C ∈ gadgetTemplate M' p, C.length ≤ 3 := by
  unfold gadgetTemplate
  dsimp only
  split
  · simp
  · intro C hC
    rcases List.mem_append.mp hC with h1 | h2
    · simp only [List.mem_flatMap, List.mem_map] at h1
      obtain ⟨_, _, _, _, rfl⟩ := h1
      simp
    · exact splitClause_clause_len _ _ _ C h2

private theorem gadgetTemplate_length_le (M' : MAXSNPProblem) (p : Profile M'.k M'.patCount) :
    (gadgetTemplate M' p).length ≤ (M'.k + 1) * 2 ^ M'.k := by
  unfold gadgetTemplate
  dsimp only
  split
  · simp
  · rw [List.length_append]
    have h1 : ((acceptingMinterms M' p).zipIdx.flatMap fun (t, i) =>
        (actSlots p).zipIdx.map fun (a, q) =>
          [(Sum.inr i, false), (Sum.inl a, t.getD q false)]).length ≤
        (acceptingMinterms M' p).length * (actSlots p).length := by
      rw [List.length_flatMap]
      have hmap : ∀ l : List (List Bool × ℕ),
          (l.map fun x => ((actSlots p).zipIdx.map fun (a, q) =>
            [(Sum.inr x.2, false), (Sum.inl a, x.1.getD q false)]).length).sum =
          l.length * (actSlots p).length := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, ih]
          simp only [List.length_map, List.length_zipIdx, List.length_cons, Nat.add_mul,
            Nat.one_mul]
          omega
      rw [hmap, List.length_zipIdx]
    have h2 := splitClause_length_le (α := Fin M'.k ⊕ ℕ) Sum.inr
      ((List.range (acceptingMinterms M' p).length).map fun i => (Sum.inr i, true))
      (acceptingMinterms M' p).length
    rw [List.length_map, List.length_range] at h2
    have hS := acceptingMinterms_length_le M' p
    have hA := actSlots_length_le p
    have hmul : (acceptingMinterms M' p).length * (actSlots p).length ≤ 2 ^ M'.k * M'.k :=
      Nat.mul_le_mul hS hA
    calc _ ≤ (acceptingMinterms M' p).length * (actSlots p).length +
          (acceptingMinterms M' p).length := Nat.add_le_add h1 h2
      _ ≤ 2 ^ M'.k * M'.k + 2 ^ M'.k := Nat.add_le_add hmul hS
      _ = (M'.k + 1) * 2 ^ M'.k := by ring

private theorem gadgetTemplate_vars (M' : MAXSNPProblem) (p : Profile M'.k M'.patCount) :
    ∀ C ∈ gadgetTemplate M' p, ∀ l ∈ C,
      (∀ a, l.1 = Sum.inl a → a ∈ actSlots p) ∧
      (∀ u, l.1 = Sum.inr u → u < stride M'.k) := by
  unfold gadgetTemplate
  dsimp only
  split
  · simp
  · have hS := acceptingMinterms_length_le M' p
    intro C hC l hl
    rcases List.mem_append.mp hC with h1 | h2
    · simp only [List.mem_flatMap, List.mem_map] at h1
      obtain ⟨⟨t, i⟩, hi, ⟨a, q⟩, ha, rfl⟩ := h1
      have hi' : i < (acceptingMinterms M' p).length := by
        have h := List.mem_zipIdx hi; omega
      have ha' : a ∈ actSlots p := by
        have h := List.mem_zipIdx ha
        have hq : q < (actSlots p).length := by omega
        have heq : a = (actSlots p)[q] := by simpa using h.2.2
        rw [heq]
        exact List.getElem_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨fun _ h => absurd h (by simp), fun u hu => by cases hu; unfold stride; omega⟩
      · exact ⟨fun a' h => by cases h; exact ha', fun _ h => absurd h (by simp)⟩
    · rcases splitClause_vars _ _ _ C h2 l hl with hl' | ⟨j, hj1, hj2, hjeq⟩
      · simp only [List.mem_map, List.mem_range] at hl'
        obtain ⟨i, hi, rfl⟩ := hl'
        exact ⟨fun _ h => absurd h (by simp), fun u hu => by cases hu; unfold stride; omega⟩
      · rw [List.length_map, List.length_range] at hj2
        refine ⟨fun a ha => ?_, fun u hu => ?_⟩
        · rw [ha] at hjeq; cases hjeq
        · rw [hu] at hjeq; cases hjeq; unfold stride; omega

private def instantiate {k : ℕ} (vs : List ℕ) (base : ℕ)
    (tpl : List (List ((Fin k ⊕ ℕ) × Bool))) : CNF :=
  tpl.map (List.map (Prod.map
    (fun s => match s with | Sum.inl a => vs.getD a.val 0 | Sum.inr u => base + u) id))

private def windowCNF (M' : MAXSNPProblem) (B base : ℕ) (w : List ℕ × ℕ) : CNF :=
  instantiate w.1 base (gadgetTemplate M' (profileOf M'.k M'.patCount B w.1 w.2))

private theorem windowCNF_props (M' : MAXSNPProblem) (B base : ℕ) (w : List ℕ × ℕ)
    (hw1 : w.1.length ≤ M'.k) :
    (∀ C ∈ windowCNF M' B base w, C.length ≤ 3) ∧
    (∀ C ∈ windowCNF M' B base w, ∀ l ∈ C, l.1 < B ∨ (base ≤ l.1 ∧ l.1 < base + stride M'.k)) ∧
    (windowCNF M' B base w).length ≤ (M'.k + 1) * 2 ^ M'.k := by
  have hprops := actSlots_profileOf_props (k := M'.k) (P := M'.patCount) (B := B) (j := w.2) hw1
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    rw [List.length_map]
    exact gadgetTemplate_clause_len M' _ C₀ hC₀
  · intro C hC l hl
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    have hv := gadgetTemplate_vars M' _ C₀ hC₀ l₀ hl₀
    rcases l₀ with ⟨a | u, b⟩
    · left
      exact (hprops.1 a (hv.1 a rfl)).2
    · right
      have hu := hv.2 u rfl
      dsimp only [Prod.map]
      omega
  · simp only [windowCNF, instantiate, List.length_map]
    exact gadgetTemplate_length_le M' _

private theorem windowCNF_sat_bounds (M' : MAXSNPProblem) (B base : ℕ) (w : List ℕ × ℕ)
    (hw1 : w.1.length ≤ M'.k) (hw2 : w.2 < M'.patCount) (hB : B ≤ base) (v : ℕ → Bool) :
    let vB : ℕ → Bool := fun m => if m < B then v m else false
    let acc := M'.accepts w.2 (w.1.map vB)
    let T := (windowCNF M' B base w).length
    (∀ v' : ℕ → Bool, (∀ m < B, v' m = v m) →
      satCountFn (windowCNF M' B base w) v' ≤ (T - 1) + if acc then 1 else 0) ∧
    (∃ v' : ℕ → Bool,
      (∀ m, m < base ∨ base + stride M'.k ≤ m → v' m = v m) ∧
      satCountFn (windowCNF M' B base w) v' = (T - 1) + if acc then 1 else 0) := by
  intro vB acc T
  set p := profileOf M'.k M'.patCount B w.1 w.2 with hpdef
  set S_p := acceptingMinterms M' p with hSdef
  set act := actSlots p with hactdef
  have hprops := actSlots_profileOf_props (k := M'.k) (P := M'.patCount) (B := B) (j := w.2) hw1
  have hpat : p.pat.val = w.2 := Nat.min_eq_left (Nat.le_of_lt hw2)
  have heval : evalProfileVec p (act.map fun a => vB (w.1.getD a.val 0)) = w.1.map vB :=
    evalProfileVec_eq hw1 vB (fun m hm => ite_eq_right (Nat.not_lt.mpr hm))
  let tv : List Bool := act.map fun a => vB (w.1.getD a.val 0)
  have htv_mem : tv ∈ allBitLists act.length := mem_allBitLists_iff.mpr (by simp [tv])
  have htv_iff : tv ∈ S_p ↔ acc = true := by
    rw [hSdef]
    unfold acceptingMinterms
    rw [List.mem_filter, ← hactdef]
    simp only [htv_mem, true_and, hpat, acc]
    dsimp only [tv]
    rw [heval]
  by_cases hSem : S_p.isEmpty = true
  · have hSnil : S_p = [] := List.isEmpty_iff.mp hSem
    have haccF : acc = false := by
      cases h : acc
      · rfl
      · exfalso
        have := htv_iff.mpr h
        rw [hSnil] at this
        simp at this
    have hnil : windowCNF M' B base w = [] := by
      simp [windowCNF, instantiate, gadgetTemplate, ← hpdef, ← hSdef, hSem]
    refine ⟨fun v' _ => by simp [hnil, T, satCountFn],
      ⟨v, fun _ _ => rfl, by simp [hnil, T, satCountFn, haccF]⟩⟩
  · have hSne : S_p ≠ [] := fun h => hSem (by simp [h])
    let implCNF : CNF := (S_p.zipIdx.flatMap fun (t, i) =>
      act.zipIdx.map fun (a, q) =>
        [(base + i, false), (w.1.getD a.val 0, t.getD q false)])
    let orLits : List (ℕ × Bool) := (List.range S_p.length).map fun i => (base + i, true)
    let splitCNF : CNF := splitClause id orLits (base + S_p.length)
    have hsplit_eq : windowCNF M' B base w = implCNF ++ splitCNF := by
      unfold windowCNF instantiate gadgetTemplate
      simp only [← hpdef, ← hSdef, ← hactdef, hSem, Bool.false_eq_true, ↓reduceIte,
        List.map_append]
      congr 1
      · simp only [implCNF, List.map_flatMap, List.map_map]
        rfl
      · rw [splitClause_map]
        simp only [List.map_map, Function.comp_def, Prod.map_apply, id_eq]
        change splitClause (fun u => base + u) orLits S_p.length = splitCNF
        have hshift : ∀ (L : List (ℕ × Bool)) (z : ℕ),
            splitClause (fun u => base + u) L z = splitClause id L (base + z) := by
          intro L z
          fun_induction splitClause (fun u => base + u) L z with
          | case1 => simp [splitClause]
          | case2 => simp [splitClause]
          | case3 => simp [splitClause]
          | case4 => simp [splitClause]
          | case5 a b c d rest z ih =>
            simp only [splitClause, id_eq]
            exact congrArg ([a, b, (base + z, true)] :: ·)
              (by simpa [Nat.add_assoc] using ih)
        exact hshift orLits S_p.length
    have hTeq : T = implCNF.length + splitCNF.length := by
      change (windowCNF M' B base w).length = _; rw [hsplit_eq, List.length_append]
    have hTpos : 0 < T := by
      have hpos : 0 < splitCNF.length :=
        splitClause_length_pos id (L := orLits) (by simp [orLits, hSne]) (base + S_p.length)
      omega
    have horVars : ∀ l ∈ orLits, l.1 < base + S_p.length := fun l hl => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl; rw [List.mem_range] at hi; omega
    have hSbound : S_p.length ≤ 2 ^ M'.k := acceptingMinterms_length_le M' p
    have hlenOr : orLits.length = S_p.length := by simp [orLits]
    have hagLift : ∀ (f : ℕ → Bool) (v' : ℕ → Bool),
        (∀ m, m < base + S_p.length ∨ base + S_p.length + orLits.length ≤ m →
          v' m = if base ≤ m ∧ m < base + S_p.length then f m else v m) →
        ∀ m, m < base ∨ base + stride M'.k ≤ m → v' m = v m := by
      intro f v' hag' m hm
      rw [hag' m (by rw [hlenOr]; unfold stride at hm; omega)]
      rw [ite_eq_right (by unfold stride at hm; omega)]
    cases hacc : acc with
    | true =>
      obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp (htv_iff.mpr hacc)
      refine ⟨fun v' _ => by
        have := satCountFn_le_length (windowCNF M' B base w) v'
        change satCountFn (windowCNF M' B base w) v' ≤ (T - 1) + 1; omega, ?_⟩
      let v₁ : ℕ → Bool := fun m =>
        if base ≤ m ∧ m < base + S_p.length then decide (m = base + i₀) else v m
      obtain ⟨v', hag', hsplitSat⟩ := splitClause_sat_complete orLits (base + S_p.length)
        (by simp [orLits, hSne]) horVars v₁
        ⟨(base + i₀, true), List.mem_map.mpr ⟨i₀, List.mem_range.mpr hi₀, rfl⟩, by simp [v₁, hi₀]⟩
      refine ⟨v', hagLift (fun m => decide (m = base + i₀)) v' hag', ?_⟩
      have himplAll : satCountFn implCNF v' = implCNF.length := by
        unfold satCountFn; rw [List.filter_eq_self.mpr]
        intro C hC
        simp only [implCNF, List.mem_flatMap, List.mem_map] at hC
        obtain ⟨⟨t, i⟩, hi, ⟨a, q⟩, ha, rfl⟩ := hC
        have hzi := List.mem_zipIdx hi
        have hiLt : i < S_p.length := by omega
        have htEq : S_p[i] = t := by simpa using hzi.2.2.symm
        have hbi : v' (base + i) = decide (i = i₀) := by
          rw [hag' (base + i) (Or.inl (by omega))]; simp [v₁, hiLt]
        by_cases hii : i = i₀
        · subst hii
          have hza := List.mem_zipIdx ha
          have ha1 : q < act.length := by omega
          have ha2 : act[q] = a := by simpa using hza.2.2.symm
          have hvaLt : w.1.getD a.val 0 < B := (hprops.1 a (ha2 ▸ List.getElem_mem ha1)).2
          have hv'a : v' (w.1.getD a.val 0) = vB (w.1.getD a.val 0) := by
            rw [hagLift (fun m => decide (m = base + i)) v' hag' _ (Or.inl (by omega))]
            dsimp only [vB]; rw [ite_eq_left hvaLt]
          have htq : t.getD q false = vB (w.1.getD a.val 0) := by
            rw [← htEq, hget₀, List.getD_eq_getElem _ _ (by simp [tv, ha1])]; simp [tv, ha2]
          simp only [satClauseFn, List.any_cons, List.any_nil, Bool.or_false, hv'a, htq,
            decide_true, Bool.or_true]
        · simp [satClauseFn, hbi, hii]
      rw [hsplit_eq, satCountFn_append, himplAll, hsplitSat]
      change implCNF.length + splitCNF.length = (T - 1) + 1; omega
    | false =>
      have htvNot : tv ∉ S_p := fun h => Bool.false_ne_true (hacc.symm.trans (htv_iff.mp h))
      refine ⟨?_, ?_⟩
      · intro v' hagB
        rw [hsplit_eq, satCountFn_append]
        by_cases hallF : ∀ i < S_p.length, v' (base + i) = false
        · have h1 := satCountFn_le_length implCNF v'
          have h2 : satCountFn splitCNF v' + 1 ≤ splitCNF.length :=
            splitClause_sat_sound orLits (base + S_p.length)
              (by simp [orLits, hSne]) horVars v'
              (fun l hl => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
                              rw [List.mem_range] at hi; simp [hallF i hi])
              v' (fun _ _ => rfl)
          change satCountFn implCNF v' + satCountFn splitCNF v' ≤ (T - 1) + 0; omega
        · push Not at hallF
          obtain ⟨i, hi, hvi⟩ := hallF
          have hviT : v' (base + i) = true := by
            cases h : v' (base + i) with
            | false => exact absurd h hvi
            | true => rfl
          have htiNe : S_p[i] ≠ tv := fun he => htvNot (he ▸ List.getElem_mem hi)
          have htiLen : S_p[i].length = act.length :=
            mem_allBitLists_iff.mp (List.mem_filter.mp (List.getElem_mem hi)).1
          have hdiff : ∃ q, ∃ _ : q < act.length, S_p[i].getD q false ≠ tv.getD q false := by
            by_contra hall; push Not at hall
            apply htiNe; apply List.ext_getElem (by simp [tv, htiLen])
            intro q hq1 hq2
            have h := hall q (by simpa [tv] using hq2)
            rwa [List.getD_eq_getElem _ _ hq1, List.getD_eq_getElem _ _ hq2] at h
          obtain ⟨q, hq, hqne⟩ := hdiff
          let a := act[q]
          have hvaLt : w.1.getD a.val 0 < B := (hprops.1 a (List.getElem_mem hq)).2
          have hv'a : v' (w.1.getD a.val 0) = tv.getD q false := by
            rw [hagB _ hvaLt]
            dsimp only [tv]
            rw [List.getD_eq_getElem (act.map fun a => vB (w.1.getD a.val 0)) false
              (by rw [List.length_map]; exact hq), List.getElem_map]
            dsimp only [a, vB]; rw [ite_eq_left hvaLt]
          let badC : CNFClause := [(base + i, false), (w.1.getD a.val 0, S_p[i].getD q false)]
          have hbadMem : badC ∈ implCNF := by
            simp only [implCNF, List.mem_flatMap, List.mem_map]
            exact ⟨(S_p[i], i), List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩,
              (a, q), List.mem_iff_getElem.mpr ⟨q, by simp [hq], by simp [a]⟩, rfl⟩
          have hbadF : satClauseFn v' badC = false := by
            simp only [badC, satClauseFn, List.any_cons, List.any_nil, Bool.or_false, hviT, hv'a]
            exact decide_eq_false (Ne.symm hqne)
          have himplLt : satCountFn implCNF v' + 1 ≤ implCNF.length := by
            have hne : implCNF.filter (satClauseFn v') ≠ implCNF := fun h =>
              Bool.false_ne_true (hbadF.symm.trans (List.filter_eq_self.mp h badC hbadMem))
            exact Nat.lt_of_le_of_ne (List.length_filter_le _ _)
              (fun heq => hne (List.Sublist.eq_of_length List.filter_sublist heq))
          have h2 := satCountFn_le_length splitCNF v'
          change satCountFn implCNF v' + satCountFn splitCNF v' ≤ (T - 1) + 0; omega
      · let v₁ : ℕ → Bool := fun m =>
          if base ≤ m ∧ m < base + S_p.length then false else v m
        obtain ⟨v', hag', hsplitSat⟩ := splitClause_sat_tight orLits (base + S_p.length)
          (by simp [orLits, hSne]) horVars v₁
          (fun l hl => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
                          rw [List.mem_range] at hi; simp [v₁, hi])
        refine ⟨v', hagLift (fun _ => false) v' hag', ?_⟩
        have himplAll : satCountFn implCNF v' = implCNF.length := by
          unfold satCountFn; rw [List.filter_eq_self.mpr]
          intro C hC
          simp only [implCNF, List.mem_flatMap, List.mem_map] at hC
          obtain ⟨⟨t, i⟩, hi, ⟨a, q⟩, _, rfl⟩ := hC
          have hzi := List.mem_zipIdx hi
          have hiLt : i < S_p.length := by omega
          have hbi : v' (base + i) = false := by
            rw [hag' (base + i) (Or.inl (by omega))]; simp [v₁, hiLt]
          simp [satClauseFn, hbi]
        have hsplitSat' : satCountFn splitCNF v' + 1 = splitCNF.length := hsplitSat
        rw [hsplit_eq, satCountFn_append, himplAll]
        change implCNF.length + satCountFn splitCNF v' = (T - 1) + 0; omega

/-! ### Assembling the L-reduction and proving the averaging bound -/

private def redCNF (M' : MAXSNPProblem) (x : Bits) : CNF :=
  (M'.windows x).zipIdx.flatMap fun (w, i) =>
    windowCNF M' (M'.bound.eval x.length) (M'.bound.eval x.length + stride M'.k * i) w

private def redVars (M' : MAXSNPProblem) (x : Bits) : ℕ :=
  M'.bound.eval x.length + stride M'.k * (M'.windows x).length

private def redF (M' : MAXSNPProblem) (x : Bits) : Bits :=
  bitEncode (List.replicate (redVars M' x) false, redCNF M' x)

private def redG (M' : MAXSNPProblem) (p : Bits × Bits) : Bits :=
  p.2.take (M'.bound.eval p.1.length)

private def redOffset (M' : MAXSNPProblem) (x : Bits) : ℕ :=
  ((M'.windows x).zipIdx.map fun (w, i) =>
    (windowCNF M' (M'.bound.eval x.length)
      (M'.bound.eval x.length + stride M'.k * i) w).length - 1).sum

private theorem redCNF_valid (M' : MAXSNPProblem) (x : Bits) :
    (∀ C ∈ redCNF M' x, ∀ l ∈ C, l.1 < redVars M' x) ∧
    (∀ C ∈ redCNF M' x, C.length ≤ 3) := by
  have hwin : ∀ C ∈ redCNF M' x, ∃ (w : List ℕ × ℕ) (i : ℕ),
      i < (M'.windows x).length ∧ w ∈ M'.windows x ∧
      C ∈ windowCNF M' (M'.bound.eval x.length) (M'.bound.eval x.length + stride M'.k * i) w := by
    intro C hC
    simp only [redCNF, List.mem_flatMap] at hC
    obtain ⟨⟨w, i⟩, hwi, hCw⟩ := hC
    have hz := List.mem_zipIdx hwi
    have hi : i < (M'.windows x).length := by omega
    have hw : w ∈ M'.windows x := by
      have heq : w = (M'.windows x)[i] := by simpa using hz.2.2
      rw [heq]; exact List.getElem_mem hi
    exact ⟨w, i, hi, hw, hCw⟩
  refine ⟨fun C hC l hl => ?_, fun C hC => ?_⟩
  · obtain ⟨w, i, hi, hw, hCw⟩ := hwin C hC
    rcases (windowCNF_props M' _ _ w (M'.windows_width x w hw).1).2.1 C hCw l hl with hlt | ⟨_, hlt⟩
    · unfold redVars; omega
    · unfold redVars
      have hmul : stride M'.k * (i + 1) ≤ stride M'.k * (M'.windows x).length :=
        Nat.mul_le_mul_left _ hi
      rw [Nat.mul_succ] at hmul; omega
  · obtain ⟨w, _, _, hw, hCw⟩ := hwin C hC
    exact (windowCNF_props M' _ _ w (M'.windows_width x w hw).1).1 C hCw

private theorem redVars_le_length_redF (M' : MAXSNPProblem) (x : Bits) :
    redVars M' x ≤ (redF M' x).length := by
  have h := decoded_fst_list_length_le (bitDecode_bitEncode
    (List.replicate (redVars M' x) false, redCNF M' x))
  simpa [redF] using h

private theorem max3SATVal_redF (M' : MAXSNPProblem) (x s₂ : Bits)
    (hs₂ : s₂.length ≤ (redF M' x).length) :
    max3SATVal (redF M' x) s₂ = (satCountFn (redCNF M' x) (fun m => s₂.getD m false) : ℚ) := by
  have hval := redCNF_valid M' x
  unfold max3SATVal redF
  rw [bitDecode_bitEncode]
  dsimp only
  rw [ite_eq_left ⟨hs₂, by simpa using hval.1, hval.2⟩]
  rfl

private theorem redCNF_sat_upper (M' : MAXSNPProblem) (x : Bits) (v : ℕ → Bool) :
    let B := M'.bound.eval x.length
    let vB : ℕ → Bool := fun m => if m < B then v m else false
    satCountFn (redCNF M' x) v ≤
      redOffset M' x +
        ((M'.windows x).filter fun w => M'.accepts w.2 (w.1.map vB)).length := by
  intro B vB
  have hgen : ∀ (ws : List (List ℕ × ℕ)) (start : ℕ),
      (∀ w ∈ ws, w.1.length ≤ M'.k ∧ w.2 < M'.patCount) →
      satCountFn
        ((ws.zipIdx start).flatMap fun (w, i) => windowCNF M' B (B + stride M'.k * i) w) v ≤
        ((ws.zipIdx start).map fun (w, i) =>
          (windowCNF M' B (B + stride M'.k * i) w).length - 1).sum +
        (ws.filter fun w => M'.accepts w.2 (w.1.map vB)).length := by
    intro ws
    induction ws with
    | nil => intro _ _; simp [satCountFn]
    | cons w ws ih =>
      intro start hws
      have hw := hws w (by simp)
      have hrest := ih (start + 1) (fun w' hw' => hws w' (by simp [hw']))
      have h1 : satCountFn (windowCNF M' B (B + stride M'.k * start) w) v ≤
          ((windowCNF M' B (B + stride M'.k * start) w).length - 1) +
            if M'.accepts w.2 (w.1.map vB) = true then 1 else 0 :=
        (windowCNF_sat_bounds M' B (B + stride M'.k * start) w hw.1 hw.2 (by omega) v).1
          v (fun _ _ => rfl)
      simp only [List.zipIdx_cons, List.flatMap_cons, satCountFn_append, List.map_cons,
        List.sum_cons, List.filter_cons]
      cases ha : M'.accepts w.2 (w.1.map vB)
      · rw [ha] at h1
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
        calc _ ≤ _ := Nat.add_le_add h1 hrest
          _ = _ := by ring
      · rw [ha] at h1
        simp only [↓reduceIte, List.length_cons] at h1 ⊢
        calc _ ≤ _ := Nat.add_le_add h1 hrest
          _ = _ := by ring
  simpa [redCNF, redOffset] using hgen (M'.windows x) 0 (M'.windows_width x)

private theorem redCNF_sat_witness (M' : MAXSNPProblem) (x : Bits) (v : ℕ → Bool) :
    let B := M'.bound.eval x.length
    let vB : ℕ → Bool := fun m => if m < B then v m else false
    ∃ v' : ℕ → Bool,
      (∀ m < B, v' m = v m) ∧
      satCountFn (redCNF M' x) v' =
        redOffset M' x +
          ((M'.windows x).filter fun w => M'.accepts w.2 (w.1.map vB)).length := by
  intro B vB
  have hgen : ∀ (ws : List (List ℕ × ℕ)) (start : ℕ),
      (∀ w ∈ ws, w.1.length ≤ M'.k ∧ w.2 < M'.patCount) →
      ∃ v' : ℕ → Bool,
        (∀ m, m < B + stride M'.k * start ∨ B + stride M'.k * (start + ws.length) ≤ m →
          v' m = v m) ∧
        satCountFn
          ((ws.zipIdx start).flatMap fun (w, i) => windowCNF M' B (B + stride M'.k * i) w) v' =
          ((ws.zipIdx start).map fun (w, i) =>
            (windowCNF M' B (B + stride M'.k * i) w).length - 1).sum +
          (ws.filter fun w => M'.accepts w.2 (w.1.map vB)).length := by
    intro ws
    induction ws with
    | nil =>
      intro start _
      exact ⟨v, fun _ _ => rfl, by simp [satCountFn]⟩
    | cons w ws ih =>
      intro start hws
      have hw := hws w (by simp)
      obtain ⟨v₁, hag₁, hcnt₁⟩ := ih (start + 1) (fun w' hw' => hws w' (by simp [hw']))
      have hv₁B : ∀ m < B, v₁ m = v m := fun m hm => hag₁ m (Or.inl (by omega))
      have hv₁B_eq : (fun m => if m < B then v₁ m else false) = vB := by
        funext m; by_cases hm : m < B <;> simp [vB, hm, hv₁B]
      obtain ⟨v₂, hag₂, hcnt₂⟩ :=
        (windowCNF_sat_bounds M' B (B + stride M'.k * start) w hw.1 hw.2 (by omega) v₁).2
      rw [hv₁B_eq] at hcnt₂
      have hrest_eq :
          satCountFn ((ws.zipIdx (start + 1)).flatMap fun (w', i) =>
            windowCNF M' B (B + stride M'.k * i) w') v₂ =
          satCountFn ((ws.zipIdx (start + 1)).flatMap fun (w', i) =>
            windowCNF M' B (B + stride M'.k * i) w') v₁ := by
        apply satCountFn_congr
        intro C hC l hl
        simp only [List.mem_flatMap] at hC
        obtain ⟨⟨w', i⟩, hwi, hCw⟩ := hC
        have hz := List.mem_zipIdx hwi
        have hi : start + 1 ≤ i := hz.1
        have hlt : i - (start + 1) < ws.length := by omega
        have hw' : w' ∈ ws := by
          have heq : w' = ws[i - (start + 1)] := by simpa using hz.2.2
          rw [heq]
          exact List.getElem_mem hlt
        have hwp := windowCNF_props M' B (B + stride M'.k * i) w' (hws w' (by simp [hw'])).1
        rcases hwp.2.1 C hCw l hl with hlt' | ⟨hge, _⟩
        · exact hag₂ l.1 (Or.inl (by omega))
        · have hmul : stride M'.k * (start + 1) ≤ stride M'.k * i := Nat.mul_le_mul_left _ hi
          rw [Nat.mul_succ] at hmul
          exact hag₂ l.1 (Or.inr (by omega))
      refine ⟨v₂, ?_, ?_⟩
      · intro m hm
        have hm2 : m < B + stride M'.k * start ∨
            B + stride M'.k * start + stride M'.k ≤ m := by
          rcases hm with h1 | h2
          · exact Or.inl h1
          · right
            have hle : start + 1 ≤ start + (w :: ws).length := by simp
            have hmul := Nat.mul_le_mul_left (stride M'.k) hle
            rw [Nat.mul_succ] at hmul
            omega
        rw [hag₂ m hm2]
        apply hag₁ m
        rcases hm with h1 | h2
        · have hmul : stride M'.k * start ≤ stride M'.k * (start + 1) :=
            Nat.mul_le_mul_left (stride M'.k) (Nat.le_add_right start 1)
          exact Or.inl (lt_of_lt_of_le h1 (Nat.add_le_add_left hmul B))
        · have hlenEq : start + 1 + ws.length = start + (w :: ws).length := by
            simp only [List.length_cons]; omega
          rw [hlenEq]
          exact Or.inr h2
      · simp only [List.zipIdx_cons, List.flatMap_cons, satCountFn_append, List.map_cons,
          List.sum_cons, List.filter_cons, hrest_eq, hcnt₁]
        cases ha : M'.accepts w.2 (w.1.map vB)
        · rw [ha] at hcnt₂; simp only [Bool.false_eq_true, ↓reduceIte] at hcnt₂ ⊢; omega
        · rw [ha] at hcnt₂; simp only [↓reduceIte, List.length_cons] at hcnt₂ ⊢; omega
  obtain ⟨v', hag, hcnt⟩ := hgen (M'.windows x) 0 (M'.windows_width x)
  exact ⟨v', fun m hm => hag m (Or.inl (by omega)), by simpa [redCNF, redOffset] using hcnt⟩

private theorem satCountFn_redCNF_le_val_take (M' : MAXSNPProblem) (x s₂ : Bits) :
    (satCountFn (redCNF M' x) (fun m => s₂.getD m false) : ℚ) ≤
      (redOffset M' x : ℚ) + M'.val x (redG M' (x, s₂)) := by
  set B := M'.bound.eval x.length
  have hgLen : (redG M' (x, s₂)).length ≤ B := by
    simp only [redG, B, List.length_take]; exact Nat.min_le_left _ _
  have hval1 := M'.val_count x (redG M' (x, s₂))
    (by rw [M'.feas_canonical]; exact decide_eq_true hgLen)
  have hget : ∀ m, (redG M' (x, s₂)).getD m false =
      if m < B then s₂.getD m false else false := by
    intro m
    by_cases hm : m < B
    · simp only [hm, ↓reduceIte, redG]
      by_cases hm2 : m < s₂.length
      · rw [List.getD_eq_getElem _ _ (by simp [hm, hm2, B]), List.getElem_take,
          List.getD_eq_getElem _ _ hm2]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    · simp only [hm, ↓reduceIte]
      rw [List.getD_eq_default _ _ (by simp only [redG, List.length_take]; omega)]
  have hup := redCNF_sat_upper M' x (fun m => s₂.getD m false)
  rw [hval1]
  have hfil : ((M'.windows x).filter fun w =>
        M'.accepts w.2 (w.1.map fun m => if m < B then s₂.getD m false else false)) =
      ((M'.windows x).filter fun w =>
        decide (M'.accepts w.2 (w.1.map fun m => (redG M' (x, s₂)).getD m false) = true)) := by
    apply List.filter_congr
    intro w _
    simp_rw [hget]
    simp
  rw [← hfil]
  exact_mod_cast hup

private theorem optVal_redF_eq (M' : MAXSNPProblem) (x : Bits) :
    optVal max3SATProblem.toNPOProblem (redF M' x) =
      (redOffset M' x : ℚ) + optVal M'.toNPOProblem x := by
  set B := M'.bound.eval x.length
  have hle : optVal max3SATProblem.toNPOProblem (redF M' x) ≤
      (redOffset M' x : ℚ) + optVal M'.toNPOProblem x := by
    apply optVal_le_of_forall
    intro s₂ hs₂
    simp only [max3SATProblem, Polynomial.eval_X] at hs₂ ⊢
    rw [max3SATVal_redF M' x s₂ hs₂]
    have hupQ := satCountFn_redCNF_le_val_take M' x s₂
    have hopt1 : M'.val x (redG M' (x, s₂)) ≤ optVal M'.toNPOProblem x :=
      val_le_optVal (by simp [redG])
    linarith
  have hge : (redOffset M' x : ℚ) + optVal M'.toNPOProblem x ≤
      optVal max3SATProblem.toNPOProblem (redF M' x) := by
    suffices optVal M'.toNPOProblem x ≤
        optVal max3SATProblem.toNPOProblem (redF M' x) - (redOffset M' x : ℚ) by linarith
    apply optVal_le_of_forall
    intro s₁ hs₁
    have hval1 := M'.val_count x s₁ (by rw [M'.feas_canonical]; exact decide_eq_true hs₁)
    obtain ⟨v', hag, hcnt⟩ := redCNF_sat_witness M' x (fun m => s₁.getD m false)
    let s₂ : Bits := List.ofFn (fun i : Fin (redVars M' x) => v' i.val)
    have hs₂len : s₂.length ≤ (redF M' x).length := by
      simpa [s₂] using redVars_le_length_redF M' x
    have hval2 : max3SATVal (redF M' x) s₂ ≤ optVal max3SATProblem.toNPOProblem (redF M' x) :=
      val_le_optVal (M := max3SATProblem.toNPOProblem) (by simpa [max3SATProblem] using hs₂len)
    rw [max3SATVal_redF M' x s₂ hs₂len] at hval2
    have hsatEq : satCountFn (redCNF M' x) (fun m => s₂.getD m false) =
        satCountFn (redCNF M' x) v' := by
      apply satCountFn_congr
      intro C hC l hl
      have hlt := (redCNF_valid M' x).1 C hC l hl
      rw [List.getD_eq_getElem _ _ (by simp [s₂, hlt])]
      simp [s₂]
    have hget : ∀ m, (if m < B then s₁.getD m false else false) = s₁.getD m false := by
      intro m
      by_cases hm : m < B
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        rw [List.getD_eq_default _ _ (by omega)]
    rw [hsatEq, hcnt] at hval2
    have hval1' : M'.val x s₁ =
        (((M'.windows x).filter fun w =>
          M'.accepts w.2 (w.1.map fun m =>
            if m < B then s₁.getD m false else false)).length : ℚ) := by
      rw [hval1]
      congr 2
      apply List.filter_congr
      intro w _
      simp_rw [hget]
      simp
    rw [hval1']
    push_cast at hval2
    linarith
  exact le_antisymm hle hge

-- Averaging lower bound: every satisfiable window is satisfied by at least a `2 ^ (-k)` fraction
-- of all length-`B` assignments.
private theorem window_sat_card_ge (M' : MAXSNPProblem) (B : ℕ) (w : List ℕ × ℕ)
    (hw1 : w.1.length ≤ M'.k) (hw2 : w.2 < M'.patCount)
    (hne : acceptingMinterms M' (profileOf M'.k M'.patCount B w.1 w.2) ≠ []) :
    2 ^ B ≤ 2 ^ M'.k *
      ((Finset.univ : Finset (Fin B → Bool)).filter fun σ =>
        M'.accepts w.2 (w.1.map fun m => (List.ofFn σ).getD m false)).card := by
  classical
  set p := profileOf M'.k M'.patCount B w.1 w.2
  set act := actSlots p
  have hprops := actSlots_profileOf_props (k := M'.k) (P := M'.patCount) (B := B) (j := w.2) hw1
  have hpat : p.pat.val = w.2 := Nat.min_eq_left (Nat.le_of_lt hw2)
  obtain ⟨t, htmem⟩ := List.exists_mem_of_ne_nil _ hne
  have htlen : t.length = act.length := mem_allBitLists_iff.mp (List.mem_filter.mp htmem).1
  have htacc : M'.accepts w.2 (evalProfileVec p t) = true := by
    simpa [hpat] using (List.mem_filter.mp htmem).2
  -- Map each active slot `q < act.length` to its distinct coordinate in `Fin B`.
  let coord : Fin act.length → Fin B := fun q =>
    ⟨w.1.getD (act[q]).val 0, (hprops.1 act[q] (List.getElem_mem q.isLt)).2⟩
  have hcoord_inj : Function.Injective coord := by
    intro q₁ q₂ hq
    have hval : w.1.getD (act[q₁]).val 0 = w.1.getD (act[q₂]).val 0 := congrArg Fin.val hq
    have haeq : act[q₁] = act[q₂] :=
      hprops.2.1 _ (List.getElem_mem q₁.isLt) _ (List.getElem_mem q₂.isLt) hval
    have hnd : act.Nodup := (List.nodup_finRange M'.k).filter _
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp haeq)
  let U : Finset (Fin B) := Finset.univ.image coord
  have hUcard : U.card = act.length := by
    rw [Finset.card_image_of_injective _ hcoord_inj, Finset.card_univ, Fintype.card_fin]
  -- Every assignment on `Uᶜ` extends uniquely to a satisfying assignment agreeing with `t` on `U`.
  let extend : ({c : Fin B // c ∉ U} → Bool) → (Fin B → Bool) := fun τ c =>
    if hc : c ∈ U then
      let q := Classical.choose (Finset.mem_image.mp hc)
      t.getD q.val false
    else τ ⟨c, hc⟩
  have hext_inj : Function.Injective extend := by
    intro τ₁ τ₂ h
    funext ⟨c, hc⟩
    have hc' := congrFun h c
    simp only [extend, hc, ↓reduceDIte] at hc'
    exact hc'
  have hext_good : ∀ τ,
      M'.accepts w.2 (w.1.map fun m => (List.ofFn (extend τ)).getD m false) = true := by
    intro τ
    let v : ℕ → Bool := fun m => (List.ofFn (extend τ)).getD m false
    have hv0 : ∀ m, B ≤ m → v m = false := fun m hm => by
      simp only [v]
      rw [List.getD_eq_default _ _ (by simp [hm])]
    have hev := evalProfileVec_eq (k := M'.k) (P := M'.patCount) (B := B) (j := w.2) hw1 v hv0
    have hteq : act.map (fun a => v (w.1.getD a.val 0)) = t := by
      apply List.ext_getElem (by simp [htlen])
      intro q hq1 hq2
      have hqa : q < act.length := by simpa using hq1
      let qf : Fin act.length := ⟨q, hqa⟩
      have hmemU : coord qf ∈ U := Finset.mem_image.mpr ⟨qf, Finset.mem_univ _, rfl⟩
      have hqchoose : Classical.choose (Finset.mem_image.mp hmemU) = qf :=
        hcoord_inj (Classical.choose_spec (Finset.mem_image.mp hmemU)).2
      simp only [List.getElem_map, v]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact (coord qf).isLt),
        List.getElem_ofFn]
      change extend τ (coord qf) = t[q]
      simp only [extend, hmemU, ↓reduceDIte, hqchoose, qf]
      exact List.getD_eq_getElem t false hq2
    dsimp only at hev
    rw [hteq] at hev
    rw [← hev]
    exact htacc
  have hsub : (Finset.univ.image extend) ⊆
      (Finset.univ : Finset (Fin B → Bool)).filter fun σ =>
        M'.accepts w.2 (w.1.map fun m => (List.ofFn σ).getD m false) := by
    intro σ hσ
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_good τ⟩
  have hcard : 2 ^ (B - act.length) ≤
      ((Finset.univ : Finset (Fin B → Bool)).filter fun σ =>
        M'.accepts w.2 (w.1.map fun m => (List.ofFn σ).getD m false)).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hext_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
      hUcard] at h1
    exact h1
  have hUleB : act.length ≤ B := by
    rw [← hUcard]
    calc U.card ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_le_univ U
      _ = B := by simp
  have hak : act.length ≤ M'.k := actSlots_length_le p
  calc 2 ^ B = 2 ^ (act.length + (B - act.length)) := by rw [Nat.add_sub_of_le hUleB]
    _ = 2 ^ act.length * 2 ^ (B - act.length) := pow_add 2 _ _
    _ ≤ 2 ^ M'.k * 2 ^ (B - act.length) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hak)
    _ ≤ 2 ^ M'.k * _ := Nat.mul_le_mul_left _ hcard

private theorem redCNF_length_le_opt (M' : MAXSNPProblem) (x : Bits) :
    ((redCNF M' x).length : ℚ) ≤ ((M'.k + 1) * 4 ^ M'.k : ℚ) * optVal M'.toNPOProblem x := by
  classical
  set B := M'.bound.eval x.length
  let ws := M'.windows x
  let isSatW (w : List ℕ × ℕ) : Bool :=
    !(acceptingMinterms M' (profileOf M'.k M'.patCount B w.1 w.2)).isEmpty
  let satWs := ws.filter isSatW
  let winSat (σ : Fin B → Bool) (w : List ℕ × ℕ) : Bool :=
    M'.accepts w.2 (w.1.map fun m => (List.ofFn σ).getD m false)
  -- Step 1: `(redCNF M' x).length ≤ satWs.length * ((M'.k + 1) * 2 ^ M'.k)`.
  have hlen1 : (redCNF M' x).length ≤ satWs.length * ((M'.k + 1) * 2 ^ M'.k) := by
    set C := (M'.k + 1) * 2 ^ M'.k
    have hgen : ∀ (l : List (List ℕ × ℕ)) (start : ℕ),
        (∀ w ∈ l, w.1.length ≤ M'.k ∧ w.2 < M'.patCount) →
        ((l.zipIdx start).flatMap fun (w, i) => windowCNF M' B (B + stride M'.k * i) w).length ≤
          (l.filter isSatW).length * C := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons w l ih =>
        intro start hl
        have hw := hl w (by simp)
        have hrest := ih (start + 1) (fun w' hw' => hl w' (by simp [hw']))
        simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.filter_cons]
        by_cases hem :
            (acceptingMinterms M' (profileOf M'.k M'.patCount B w.1 w.2)).isEmpty = true
        · have hzero : (windowCNF M' B (B + stride M'.k * start) w).length = 0 := by
            simp [windowCNF, instantiate, gadgetTemplate, hem]
          have hwf : isSatW w = false := by simp [isSatW, hem]
          simp only [hwf, Bool.false_eq_true, ↓reduceIte, hzero, Nat.zero_add]
          exact hrest
        · have hemF :
              (acceptingMinterms M' (profileOf M'.k M'.patCount B w.1 w.2)).isEmpty = false := by
            cases h : (acceptingMinterms M' (profileOf M'.k M'.patCount B w.1 w.2)).isEmpty <;>
              simp_all
          have hwp : (windowCNF M' B (B + stride M'.k * start) w).length ≤ C :=
            (windowCNF_props M' B (B + stride M'.k * start) w hw.1).2.2
          have hwt : isSatW w = true := by simp [isSatW, hemF]
          simp only [hwt, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
          calc _ ≤ C + (l.filter isSatW).length * C := Nat.add_le_add hwp hrest
            _ = _ := Nat.add_comm _ _
    exact hgen ws 0 (M'.windows_width x)
  -- Step 2: `satWs.length * 2 ^ B ≤ 2 ^ M'.k * ∑ σ, count(σ)`.
  have hsum : satWs.length * 2 ^ B ≤
      2 ^ M'.k * ∑ σ : Fin B → Bool, (ws.filter (winSat σ)).length := by
    have hswap : ∀ l : List (List ℕ × ℕ),
        (∑ σ : Fin B → Bool, (l.filter (winSat σ)).length) =
        (l.map fun w =>
          ((Finset.univ : Finset (Fin B → Bool)).filter fun σ => winSat σ w).card).sum := by
      intro l
      induction l with
      | nil => simp
      | cons w l ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
        have hsplit : ∀ σ : Fin B → Bool,
            (if winSat σ w = true then w :: l.filter (winSat σ) else l.filter (winSat σ)).length =
            (if winSat σ w = true then 1 else 0) + (l.filter (winSat σ)).length := by
          intro σ; split_ifs <;> simp [Nat.add_comm]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        congr 1
        simp [Finset.sum_boole]
    rw [hswap]
    have hgen : ∀ l : List (List ℕ × ℕ),
        (∀ w ∈ l, w.1.length ≤ M'.k ∧ w.2 < M'.patCount) →
        (l.filter isSatW).length * 2 ^ B ≤
        2 ^ M'.k * (l.map fun w =>
          ((Finset.univ : Finset (Fin B → Bool)).filter fun σ => winSat σ w).card).sum := by
      intro l
      set P2 := 2 ^ B
      set P1 := 2 ^ M'.k
      induction l with
      | nil => intro _; simp
      | cons w l ih =>
        intro hl
        have hw := hl w (by simp)
        have hrest := ih (fun w' hw' => hl w' (by simp [hw']))
        simp only [List.filter_cons, List.map_cons, List.sum_cons, Nat.mul_add]
        by_cases hem :
            (acceptingMinterms M' (profileOf M'.k M'.patCount B w.1 w.2)).isEmpty = true
        · have hwf : isSatW w = false := by simp [isSatW, hem]
          simp only [hwf, Bool.false_eq_true, ↓reduceIte]
          omega
        · have hemF :
              (acceptingMinterms M' (profileOf M'.k M'.patCount B w.1 w.2)).isEmpty = false := by
            cases h : (acceptingMinterms M' (profileOf M'.k M'.patCount B w.1 w.2)).isEmpty <;>
              simp_all
          have hne : acceptingMinterms M' (profileOf M'.k M'.patCount B w.1 w.2) ≠ [] :=
            fun h => hem (by simp [h])
          have hcard : P2 ≤ P1 *
              ((Finset.univ : Finset (Fin B → Bool)).filter fun σ => winSat σ w).card :=
            window_sat_card_ge M' B w hw.1 hw.2 hne
          have hwt : isSatW w = true := by simp [isSatW, hemF]
          simp only [hwt, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
    exact hgen ws (M'.windows_width x)
  -- Step 3: Each `count(σ) ≤ optVal M' x`, so `satWs.length ≤ 2 ^ M'.k * optVal M' x`.
  have hsumOpt : ((∑ σ : Fin B → Bool, (ws.filter (winSat σ)).length : ℕ) : ℚ) ≤
      (2 ^ B : ℚ) * optVal M'.toNPOProblem x := by
    rw [Nat.cast_sum]
    calc ∑ σ : Fin B → Bool, ((ws.filter (winSat σ)).length : ℚ)
        ≤ ∑ _σ : Fin B → Bool, optVal M'.toNPOProblem x := by
          apply Finset.sum_le_sum
          intro σ _
          have hlenσ : (List.ofFn σ).length ≤ B := by simp
          have hv := M'.val_count x (List.ofFn σ)
            (by rw [M'.feas_canonical]; exact decide_eq_true hlenσ)
          have hle := val_le_optVal (M := M'.toNPOProblem) hlenσ
          simpa [hv, ws, winSat] using hle
      _ = (2 ^ B : ℚ) * optVal M'.toNPOProblem x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
  have hsumQ : (satWs.length : ℚ) * (2 ^ B : ℚ) ≤
      (2 ^ M'.k : ℚ) * ((∑ σ : Fin B → Bool, (ws.filter (winSat σ)).length : ℕ) : ℚ) := by
    exact_mod_cast hsum
  have h2Bpos : (0 : ℚ) < (2 ^ B : ℚ) := by positivity
  have hsatLe : (satWs.length : ℚ) ≤ (2 ^ M'.k : ℚ) * optVal M'.toNPOProblem x := by
    have hmul : (satWs.length : ℚ) * (2 ^ B : ℚ) ≤
        ((2 ^ M'.k : ℚ) * optVal M'.toNPOProblem x) * (2 ^ B : ℚ) := by
      calc (satWs.length : ℚ) * (2 ^ B : ℚ)
          ≤ (2 ^ M'.k : ℚ) * _ := hsumQ
        _ ≤ (2 ^ M'.k : ℚ) * ((2 ^ B : ℚ) * optVal M'.toNPOProblem x) :=
            mul_le_mul_of_nonneg_left hsumOpt (by positivity)
        _ = ((2 ^ M'.k : ℚ) * optVal M'.toNPOProblem x) * (2 ^ B : ℚ) := by ring
    exact le_of_mul_le_mul_right hmul h2Bpos
  have hlen1Q : ((redCNF M' x).length : ℚ) ≤
      (satWs.length : ℚ) * (((M'.k + 1 : ℕ) : ℚ) * (2 ^ M'.k : ℚ)) := by
    exact_mod_cast hlen1
  have h4pow : (2 ^ M'.k : ℚ) * (2 ^ M'.k : ℚ) = (4 ^ M'.k : ℚ) := by
    rw [← mul_pow]; norm_num
  calc ((redCNF M' x).length : ℚ)
      ≤ (satWs.length : ℚ) * (((M'.k + 1 : ℕ) : ℚ) * (2 ^ M'.k : ℚ)) := hlen1Q
    _ ≤ ((2 ^ M'.k : ℚ) * optVal M'.toNPOProblem x) * (((M'.k + 1 : ℕ) : ℚ) * (2 ^ M'.k : ℚ)) :=
        mul_le_mul_of_nonneg_right hsatLe (by positivity)
    _ = ((M'.k + 1 : ℕ) : ℚ) * ((2 ^ M'.k : ℚ) * (2 ^ M'.k : ℚ)) * optVal M'.toNPOProblem x := by
        ring
    _ = ((M'.k + 1) * 4 ^ M'.k : ℚ) * optVal M'.toNPOProblem x := by
        rw [h4pow]; push_cast; ring

/-! ### Polynomial-time computability of the L-reduction -/

-- First index `d < n` satisfying `pred d`, or `n` if none.
private def firstFinAux (pred : ℕ → Bool) : (n : ℕ) → Fin (n + 1)
  | 0 => ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1 =>
    let r := firstFinAux pred n
    if h : r.val < n then ⟨r.val, by omega⟩
    else if pred n then ⟨n, by omega⟩
    else ⟨n + 1, Nat.lt_succ_self _⟩

private theorem firstFinAux_spec (pred : ℕ → Bool) (n : ℕ) (c : Fin (n + 1)) :
    firstFinAux pred n = c ↔
      (∀ d < c.val, pred d = false) ∧ (c.val < n → pred c.val = true) := by
  have hholds : ∀ m, (∀ d < (firstFinAux pred m).val, pred d = false) ∧
      ((firstFinAux pred m).val < m → pred (firstFinAux pred m).val = true) := by
    intro m
    induction m with
    | zero => simp [firstFinAux]
    | succ m ih =>
      dsimp only [firstFinAux]
      split_ifs with h1 h2
      · exact ⟨ih.1, fun _ => ih.2 h1⟩
      · have hrm : (firstFinAux pred m).val = m := by omega
        exact ⟨by simpa [hrm] using ih.1, fun _ => h2⟩
      · have hrm : (firstFinAux pred m).val = m := by omega
        have h2f : pred m = false := by cases h : pred m <;> simp_all
        refine ⟨fun d hd => ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
        · exact ih.1 d (by omega)
        · exact h2f
  constructor
  · rintro rfl; exact hholds n
  · rintro ⟨hall, hpred⟩
    obtain ⟨h1, h2⟩ := hholds n
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Bool.false_ne_true ((hall _ hlt).symm.trans (h2 (by omega)))
    · exact Bool.false_ne_true ((h1 _ hlt).symm.trans (hpred (by omega)))

private theorem polyFirstFinEq (n : ℕ) {pred : ℕ → Bits → Bool}
    (hpred : ∀ d < n, IsPolyTime (pred d)) (c : Fin (n + 1)) :
    IsPolyTime fun s => decide (firstFinAux (fun d => pred d s) n = c) := by
  have hall : IsPolyTime fun s => (List.range c.val).all fun d => !pred d s :=
    polyListAll (List.range c.val) fun d hd => by
      rw [List.mem_range] at hd
      exact polyNotB (hpred d (by omega))
  by_cases hlt : c.val < n
  · have h := combine Bool.and hall (hpred c.val hlt)
    convert h using 2 with s
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, firstFinAux_spec, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, Bool.not_eq_true', hlt, forall_true_left]
  · convert hall using 2 with s
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, firstFinAux_spec, List.all_eq_true, List.mem_range,
      Bool.not_eq_true']
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hlt⟩⟩

private theorem firstFinAux_eq_of_le (n m : ℕ) (hm : m ≤ n) :
    firstFinAux (fun d => decide (m = d)) n = ⟨m, by omega⟩ := by
  rw [firstFinAux_spec]
  refine ⟨fun d hd => ?_, fun _ => decide_eq_true rfl⟩
  dsimp only at hd
  exact decide_eq_false (by omega)

private def emitLitRaw (vs_enc base_enc : Bits) {k : ℕ} (l : (Fin k ⊕ ℕ) × Bool) : Bits :=
  let v_enc := match l.1 with
    | Sum.inl a => normalizeNat (frameAt (encodeNat a.val) vs_enc)
    | Sum.inr u => encodeNat (decodeNat base_enc + u)
  delimit v_enc ++ [l.2]

private def emitClauseRaw (vs_enc base_enc : Bits) {k : ℕ}
    (c : List ((Fin k ⊕ ℕ) × Bool)) : Bits :=
  ((c.map (emitLitRaw vs_enc base_enc)).map delimit).flatten

private def emitTemplateRaw (vs_enc base_enc : Bits) {k : ℕ}
    (tpl : List (List ((Fin k ⊕ ℕ) × Bool))) : Bits :=
  ((tpl.map (emitClauseRaw vs_enc base_enc)).map delimit).flatten

private theorem polyEmitTemplateRaw {k : ℕ} (tpl : List (List ((Fin k ⊕ ℕ) × Bool)))
    {vs_enc base_enc : Bits → Bits} (hvs : IsPolyTime vs_enc) (hbase : IsPolyTime base_enc) :
    IsPolyTime fun s => emitTemplateRaw (vs_enc s) (base_enc s) tpl := by
  have hlit : ∀ l : (Fin k ⊕ ℕ) × Bool,
      IsPolyTime fun s => emitLitRaw (vs_enc s) (base_enc s) l := by
    rintro ⟨a | u, b⟩
    · exact polyPack ((polyFrameAt (polyConst (encodeNat a.val)) hvs).comp
        NormalizeMachine.isPolyTime_normalizeNat) (polyConst [b])
    · have hadd : IsPolyTime fun s => encodeNat (decodeNat (base_enc s) + u) := by
        simpa [decode_encodeNat] using polyEncodeAdd hbase (polyConst (encodeNat u))
      exact polyPack hadd (polyConst [b])
  have hclause : ∀ c : List ((Fin k ⊕ ℕ) × Bool),
      IsPolyTime fun s => emitClauseRaw (vs_enc s) (base_enc s) c := by
    intro c
    induction c with
    | nil => exact polyConst []
    | cons l c ih =>
      exact polyAppend ((hlit l).comp polyDelimit) ih
  induction tpl with
  | nil => exact polyConst []
  | cons c tpl ih =>
    exact polyAppend ((hclause c).comp polyDelimit) ih

private theorem emitTemplateRaw_eq {k : ℕ} (vs : List ℕ) (base : ℕ)
    (tpl : List (List ((Fin k ⊕ ℕ) × Bool)))
    (hvars : ∀ C ∈ tpl, ∀ l ∈ C, ∀ a, l.1 = Sum.inl a → a.val < vs.length) :
    emitTemplateRaw (bitEncode vs) (encodeNat base) tpl =
      bitEncode (instantiate vs base tpl) := by
  have hlit : ∀ l : (Fin k ⊕ ℕ) × Bool, (∀ a, l.1 = Sum.inl a → a.val < vs.length) →
      emitLitRaw (bitEncode vs) (encodeNat base) l =
        bitEncode (Prod.map
          (fun s => match s with | Sum.inl a => vs.getD a.val 0 | Sum.inr u => base + u) id l) := by
    rintro ⟨a | u, b⟩ ha
    · have hlt : a.val < vs.length := ha a rfl
      have hdec := frameAt_decode (bitDecode_bitEncode vs) (j := encodeNat a.val)
        (by simpa using hlt)
      have hdv : decodeNat (frameAt (encodeNat a.val) (bitEncode vs)) = vs[a.val] := by
        have := Option.some.inj hdec
        simpa using this
      simp only [emitLitRaw, normalizeNat_eq_encode_decode, hdv, Prod.map_apply, id_eq,
        List.getD_eq_getElem vs 0 hlt]
      rfl
    · simp only [emitLitRaw, decode_encodeNat, Prod.map_apply, id_eq]
      rfl
  have hclause : ∀ c : List ((Fin k ⊕ ℕ) × Bool),
      (∀ l ∈ c, ∀ a, l.1 = Sum.inl a → a.val < vs.length) →
      emitClauseRaw (bitEncode vs) (encodeNat base) c =
        bitEncode (c.map (Prod.map
          (fun s => match s with | Sum.inl a => vs.getD a.val 0 | Sum.inr u => base + u) id)) := by
    intro c hc
    induction c with
    | nil => rfl
    | cons l c ih =>
      have hstep : emitClauseRaw (bitEncode vs) (encodeNat base) (l :: c) =
          delimit (emitLitRaw (bitEncode vs) (encodeNat base) l) ++
            emitClauseRaw (bitEncode vs) (encodeNat base) c := rfl
      rw [hstep, hlit l (hc l (by simp)), ih (fun l' hl' => hc l' (by simp [hl']))]
      rfl
  induction tpl with
  | nil => rfl
  | cons c tpl ih =>
    have hstep : emitTemplateRaw (bitEncode vs) (encodeNat base) (c :: tpl) =
        delimit (emitClauseRaw (bitEncode vs) (encodeNat base) c) ++
          emitTemplateRaw (bitEncode vs) (encodeNat base) tpl := rfl
    rw [hstep, hclause c (hvars c (by simp)), ih (fun c' hc' => hvars c' (by simp [hc']))]
    rfl

private def rawProfile (M' : MAXSNPProblem) (s : Bits) : Profile M'.k M'.patCount :=
  let c := firstFrame s
  let B_enc := firstFrame c
  let ws_enc := afterFrame c
  let i_enc := encodeNat (afterFrame s).length
  let w_enc := frameAt i_enc ws_enc
  let vs_enc := firstFrame w_enc
  let j_enc := afterFrame w_enc
  { len := firstFinAux (fun d => frameCountEq (encodeNat d) vs_enc) M'.k
    pat := firstFinAux (fun d => decide (decodeNat j_enc = d)) M'.patCount
    active := fun a =>
      frameLt (encodeNat a.val) vs_enc &&
        decide (decodeNat (frameAt (encodeNat a.val) vs_enc) < decodeNat B_enc)
    same := fun a b =>
      frameLt (encodeNat a.val) vs_enc && frameLt (encodeNat b.val) vs_enc &&
        decide (decodeNat (frameAt (encodeNat a.val) vs_enc) =
          decodeNat (frameAt (encodeNat b.val) vs_enc)) }

private theorem polyRawProfileEq (M' : MAXSNPProblem) (p : Profile M'.k M'.patCount) :
    IsPolyTime fun s => decide (rawProfile M' s = p) := by
  have hB : IsPolyTime fun s => firstFrame (firstFrame s) := polyFirstFrame.comp polyFirstFrame
  have hws : IsPolyTime fun s => afterFrame (firstFrame s) := polyFirstFrame.comp polyAfterFrame
  have hi : IsPolyTime fun s => encodeNat (afterFrame s).length := polyAfterFrame.comp polyLength
  have hhw : IsPolyTime fun s =>
      frameAt (encodeNat (afterFrame s).length) (afterFrame (firstFrame s)) :=
    polyFrameAt hi hws
  have hvs : IsPolyTime fun s =>
      firstFrame (frameAt (encodeNat (afterFrame s).length) (afterFrame (firstFrame s))) :=
    hhw.comp polyFirstFrame
  have hj : IsPolyTime fun s =>
      afterFrame (frameAt (encodeNat (afterFrame s).length) (afterFrame (firstFrame s))) :=
    hhw.comp polyAfterFrame
  have hlenEq : IsPolyTime fun s => decide ((rawProfile M' s).len = p.len) :=
    polyFirstFinEq M'.k (fun d _ => polyFrameCountEq (polyConst (encodeNat d)) hvs) p.len
  have hpatEq : IsPolyTime fun s => decide ((rawProfile M' s).pat = p.pat) :=
    polyFirstFinEq M'.patCount
      (fun d _ => by simpa [decode_encodeNat] using polyNatEq hj (polyConst (encodeNat d))) p.pat
  have hactAt (a : Fin M'.k) : IsPolyTime fun s => (rawProfile M' s).active a == p.active a := by
    have ha := combine Bool.and (polyFrameLt (polyConst (encodeNat a.val)) hvs)
      (polyNatLt (polyFrameAt (polyConst (encodeNat a.val)) hvs) hB)
    exact combine (fun x y => x == y) ha (polyHead (polyConst [p.active a]))
  have hactEq : IsPolyTime fun s =>
      (List.finRange M'.k).all fun a => (rawProfile M' s).active a == p.active a :=
    polyListAll (List.finRange M'.k) fun a _ => hactAt a
  have hsameAt (a b : Fin M'.k) :
      IsPolyTime fun s => (rawProfile M' s).same a b == p.same a b := by
    have hs := combine Bool.and
      (combine Bool.and (polyFrameLt (polyConst (encodeNat a.val)) hvs)
        (polyFrameLt (polyConst (encodeNat b.val)) hvs))
      (polyNatEq (polyFrameAt (polyConst (encodeNat a.val)) hvs)
        (polyFrameAt (polyConst (encodeNat b.val)) hvs))
    exact combine (fun x y => x == y) hs (polyHead (polyConst [p.same a b]))
  have hsameEq : IsPolyTime fun s =>
      (List.finRange M'.k).all fun a =>
        (List.finRange M'.k).all fun b => (rawProfile M' s).same a b == p.same a b :=
    polyListAll (List.finRange M'.k) fun a _ =>
      polyListAll (List.finRange M'.k) fun b _ => hsameAt a b
  have hall := combine Bool.and (combine Bool.and hlenEq hpatEq) (combine Bool.and hactEq hsameEq)
  convert hall using 2 with s
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, beq_iff_eq]
  cases r : rawProfile M' s
  cases p
  simp only [Profile.mk.injEq, funext_iff]
  tauto

private theorem rawProfile_eq (M' : MAXSNPProblem) (B : ℕ) (ws : List (List ℕ × ℕ)) (i : ℕ)
    (hi : i < ws.length) (hw1 : ws[i].1.length ≤ M'.k) (hw2 : ws[i].2 < M'.patCount)
    (u : Bits) (hu : u.length = i) :
    rawProfile M' (delimit (delimit (encodeNat B) ++ bitEncode ws) ++ u) =
      profileOf M'.k M'.patCount B ws[i].1 ws[i].2 := by
  have hwdec := frameAt_decode (bitDecode_bitEncode ws) (j := encodeNat i) (by simpa using hi)
  have hwenc : frameAt (encodeNat i) (bitEncode ws) = bitEncode ws[i] := by
    have hbl : undelimitBlocks (bitEncode ws) = some (ws.map bitEncode) := by
      change undelimitBlocks ((ws.map bitEncode |>.map delimit).flatten) = _
      exact undelimitBlocks_flatten_delimit _
    simp only [frameAt, hbl, decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
  have hvsenc : firstFrame (bitEncode ws[i]) = bitEncode ws[i].1 := by
    change firstFrame (delimit (bitEncode ws[i].1) ++ bitEncode ws[i].2) = _
    simp
  have hjenc : afterFrame (bitEncode ws[i]) = encodeNat ws[i].2 := by
    change afterFrame (delimit (bitEncode ws[i].1) ++ bitEncode ws[i].2) = _
    simp
  have hlen : firstFinAux (fun d => frameCountEq (encodeNat d) (bitEncode ws[i].1)) M'.k =
      ⟨min ws[i].1.length M'.k, by omega⟩ := by
    have hpred : (fun d => frameCountEq (encodeNat d) (bitEncode ws[i].1)) =
        fun d => decide (ws[i].1.length = d) := by
      funext d
      rw [frameCountEq_decode (bitDecode_bitEncode ws[i].1), decode_encodeNat]
    rw [hpred, firstFinAux_eq_of_le M'.k ws[i].1.length hw1]
    exact Fin.ext (Nat.min_eq_left hw1).symm
  have hpat : firstFinAux (fun d => decide (ws[i].2 = d)) M'.patCount =
      ⟨min ws[i].2 M'.patCount, by omega⟩ := by
    rw [firstFinAux_eq_of_le M'.patCount ws[i].2 (Nat.le_of_lt hw2)]
    exact Fin.ext (Nat.min_eq_left (Nat.le_of_lt hw2)).symm
  have hat (a : Fin M'.k) (ha : a.val < ws[i].1.length) :
      decodeNat (frameAt (encodeNat a.val) (bitEncode ws[i].1)) = ws[i].1.getD a.val 0 := by
    have hdec := frameAt_decode (bitDecode_bitEncode ws[i].1) (j := encodeNat a.val)
      (by simpa using ha)
    have hdv : decodeNat (frameAt (encodeNat a.val) (bitEncode ws[i].1)) = ws[i].1[a.val] := by
      simpa using Option.some.inj hdec
    rw [hdv, List.getD_eq_getElem _ _ ha]
  unfold rawProfile profileOf
  simp only [firstFrame_delimit, afterFrame_delimit, hu, hwenc, hvsenc, hjenc, hlen,
    decode_encodeNat, hpat]
  congr 1
  · funext a
    rw [frameLt_decode (bitDecode_bitEncode ws[i].1), decode_encodeNat]
    by_cases ha : a.val < ws[i].1.length
    · simp [ha, hat a ha]
    · simp [ha]
  · funext a b
    rw [frameLt_decode (bitDecode_bitEncode ws[i].1), frameLt_decode (bitDecode_bitEncode ws[i].1),
      decode_encodeNat, decode_encodeNat]
    by_cases ha : a.val < ws[i].1.length
    · by_cases hb : b.val < ws[i].1.length
      · simp [ha, hb, hat a ha, hat b hb]
      · simp [ha, hb]
    · simp [ha]

private theorem polyRedF (M' : MAXSNPProblem) : IsPolyTime (redF M') := by
  have hB_unary : IsPolyTime fun x : Bits => List.replicate (M'.bound.eval x.length) false :=
    polySize M'.bound
  have hws_enc : IsPolyTime fun x : Bits => bitEncode (M'.windows x) :=
    M'.windows_poly.comp polyEncode
  have hmarks : IsPolyTime frameMarks := polyScan marksStep (fun _ => []) false
  have hm_unary : IsPolyTime fun x : Bits => frameMarks (bitEncode (M'.windows x)) :=
    hws_enc.comp hmarks
  have hSm_unary : IsPolyTime fun x : Bits =>
      (frameMarks (bitEncode (M'.windows x))).flatMap fun _ =>
        List.replicate (stride M'.k) false := by
    have hscan : scan (fun () (_ : Bool) => ((), List.replicate (stride M'.k) false))
        (fun () => []) () = fun s => s.flatMap fun _ => List.replicate (stride M'.k) false := by
      funext s
      induction s with
      | nil => rfl
      | cons _ s ih => simp [scan, ih]
    exact hm_unary.comp (hscan ▸ polyScan _ _ _)
  have hu : IsPolyTime fun x : Bits => List.replicate (redVars M' x) false := by
    have h := polyAppend hB_unary hSm_unary
    convert h using 2 with x
    have hfm : frameMarks (bitEncode (M'.windows x)) =
        List.replicate (M'.windows x).length true := by
      change frameMarks (((M'.windows x).map bitEncode |>.map delimit).flatten) = _
      rw [frameMarks_frames, List.length_map]
    rw [hfm]
    have hrep : ∀ n : ℕ,
        (List.replicate n true).flatMap (fun _ => List.replicate (stride M'.k) false) =
        List.replicate (stride M'.k * n) false := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ, Nat.add_comm,
          List.replicate_add]
    rw [hrep, ← List.replicate_add]
    rfl
  -- Polynomial-time window emitter via finite dispatch over profiles.
  have hB_s : IsPolyTime fun s : Bits => firstFrame (firstFrame s) :=
    polyFirstFrame.comp polyFirstFrame
  have hws_s : IsPolyTime fun s : Bits => afterFrame (firstFrame s) :=
    polyFirstFrame.comp polyAfterFrame
  have hi_s : IsPolyTime fun s : Bits => encodeNat (afterFrame s).length :=
    polyAfterFrame.comp polyLength
  have hvs_s : IsPolyTime fun s : Bits =>
      firstFrame (frameAt (encodeNat (afterFrame s).length) (afterFrame (firstFrame s))) :=
    (polyFrameAt hi_s hws_s).comp polyFirstFrame
  have hbase_s : IsPolyTime fun s : Bits =>
      encodeNat (decodeNat (firstFrame (firstFrame s)) +
        decodeNat (encodeNat (decodeNat (encodeNat (stride M'.k)) *
          decodeNat (encodeNat (afterFrame s).length)))) :=
    polyEncodeAdd hB_s (polyEncodeMul (polyConst (encodeNat (stride M'.k))) hi_s)
  let emitWin (c : Bits) (i : ℕ) : Bits :=
    let s := delimit c ++ List.replicate i false
    let vs_enc := firstFrame (frameAt (encodeNat i) (afterFrame c))
    let base_enc := encodeNat (decodeNat (firstFrame c) + stride M'.k * i)
    emitTemplateRaw vs_enc base_enc (gadgetTemplate M' (rawProfile M' s))
  have hemitWin : IsPolyTime fun s : Bits => emitWin (firstFrame s) (afterFrame s).length := by
    have hdisp := polyFinCase (sel := rawProfile M')
      (branch := fun p s => emitTemplateRaw
        (firstFrame (frameAt (encodeNat (afterFrame s).length) (afterFrame (firstFrame s))))
        (encodeNat (decodeNat (firstFrame (firstFrame s)) +
          decodeNat (encodeNat (decodeNat (encodeNat (stride M'.k)) *
            decodeNat (encodeNat (afterFrame s).length)))))
        (gadgetTemplate M' p))
      (polyRawProfileEq M')
      (fun p => polyEmitTemplateRaw (gadgetTemplate M' p) hvs_s hbase_s)
    convert hdisp using 2 with s
    simp only [emitWin, decode_encodeNat]
    have hrp :
        rawProfile M' (delimit (firstFrame s) ++ List.replicate (afterFrame s).length false) =
        rawProfile M' s := by
      simp [rawProfile]
    rw [hrp]
  have hB_bin : IsPolyTime fun x : Bits => encodeNat (M'.bound.eval x.length) := by
    simpa [Function.comp_def] using hB_unary.comp polyLength
  have hctx : IsPolyTime fun x : Bits =>
      delimit (encodeNat (M'.bound.eval x.length)) ++ bitEncode (M'.windows x) :=
    polyPack hB_bin hws_enc
  have hcnf : IsPolyTime fun x : Bits => bitEncode (redCNF M' x) := by
    have h := polyRange (f := emitWin) hemitWin hctx hm_unary
    convert h using 2 with x
    have hfm : (frameMarks (bitEncode (M'.windows x))).length = (M'.windows x).length := by
      change (frameMarks (((M'.windows x).map bitEncode |>.map delimit).flatten)).length = _
      rw [frameMarks_frames, List.length_replicate, List.length_map]
    rw [hfm]
    have henc_flat : ∀ (l : List (List ℕ × ℕ)) (f : List ℕ × ℕ → ℕ → CNF) (start : ℕ),
        bitEncode ((l.zipIdx start).flatMap fun (w, i) => f w i) =
          (List.range l.length).flatMap fun j =>
            bitEncode (f (l.getD j ([], 0)) (start + j)) := by
      intro l f
      induction l with
      | nil => intro _; rfl
      | cons w l ih =>
        intro start
        have happ : ∀ a b : CNF, bitEncode (a ++ b) = bitEncode a ++ bitEncode b := fun a b => by
          change (((a ++ b).map bitEncode).map delimit).flatten =
            ((a.map bitEncode).map delimit).flatten ++ ((b.map bitEncode).map delimit).flatten
          simp only [List.map_append, List.flatten_append]
        rw [List.zipIdx_cons, List.flatMap_cons, happ, ih (start + 1), List.length_cons,
          List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        have h0 : (w :: l).getD 0 ([], 0) = w := rfl
        rw [h0, Nat.add_zero]
        congr 1
        apply List.flatMap_congr
        intro j _
        have hs : (w :: l).getD (j + 1) ([], 0) = l.getD j ([], 0) := rfl
        change bitEncode (f (l.getD j ([], 0)) (start + 1 + j)) =
          bitEncode (f ((w :: l).getD (j + 1) ([], 0)) (start + (j + 1)))
        rw [hs]
        congr 2
        omega
    unfold redCNF
    rw [henc_flat (M'.windows x) (fun w i =>
      windowCNF M' (M'.bound.eval x.length) (M'.bound.eval x.length + stride M'.k * i) w) 0]
    apply List.flatMap_congr
    intro i hi
    rw [List.mem_range] at hi
    have hw := M'.windows_width x (M'.windows x)[i] (List.getElem_mem hi)
    have hget : (M'.windows x).getD i ([], 0) = (M'.windows x)[i] :=
      List.getD_eq_getElem _ _ hi
    rw [hget, Nat.zero_add]
    simp only [emitWin, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
    rw [rawProfile_eq M' (M'.bound.eval x.length) (M'.windows x) i hi hw.1 hw.2
      (List.replicate i false) (by simp)]
    have hbl : undelimitBlocks (bitEncode (M'.windows x)) =
        some ((M'.windows x).map bitEncode) := by
      change undelimitBlocks (((M'.windows x).map bitEncode |>.map delimit).flatten) = _
      exact undelimitBlocks_flatten_delimit _
    have hwi : frameAt (encodeNat i) (bitEncode (M'.windows x)) = bitEncode (M'.windows x)[i] := by
      simp only [frameAt, hbl, decode_encodeNat]
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    have hvs : firstFrame (bitEncode (M'.windows x)[i]) = bitEncode (M'.windows x)[i].1 := by
      change firstFrame
        (delimit (bitEncode (M'.windows x)[i].1) ++ bitEncode (M'.windows x)[i].2) = _
      simp
    rw [hwi, hvs]
    have hprops := actSlots_profileOf_props (k := M'.k) (P := M'.patCount)
      (B := M'.bound.eval x.length) (j := (M'.windows x)[i].2) hw.1
    exact (emitTemplateRaw_eq (M'.windows x)[i].1
      (M'.bound.eval x.length + stride M'.k * i)
      (gadgetTemplate M' (profileOf M'.k M'.patCount (M'.bound.eval x.length)
        (M'.windows x)[i].1 (M'.windows x)[i].2))
      (fun C hC l hl a ha =>
        (hprops.1 a ((gadgetTemplate_vars M' _ C hC l hl).1 a ha)).1)).symm
  exact polyPack (hu.comp polyEncode) hcnf

private theorem lreduces_to_max3SAT (M' : MAXSNPProblem) :
    LReduces M'.toNPOProblem max3SATProblem.toNPOProblem := by
  refine ⟨redF M', redG M', ((M'.k + 1) * 4 ^ M'.k : ℚ), 1,
    polyRedF M', polyTakePoly M'.bound, by positivity, by norm_num, ?_, ?_⟩
  · intro x
    have hoptLe : optVal max3SATProblem.toNPOProblem (redF M' x) ≤ ((redCNF M' x).length : ℚ) := by
      apply optVal_le_of_forall
      intro s₂ hs₂
      simp only [max3SATProblem, Polynomial.eval_X] at hs₂ ⊢
      rw [max3SATVal_redF M' x s₂ hs₂]
      exact_mod_cast satCountFn_le_length (redCNF M' x) (fun m => s₂.getD m false)
    exact hoptLe.trans (redCNF_length_le_opt M' x)
  · intro x s₂ hs₂
    have hs₂len : s₂.length ≤ (redF M' x).length := by simpa [max3SATProblem] using hs₂
    have hgLen : (redG M' (x, s₂)).length ≤ M'.bound.eval x.length := by simp [redG]
    refine ⟨by rw [M'.feas_canonical]; exact decide_eq_true hgLen, ?_⟩
    rw [one_mul, optVal_redF_eq M' x]
    change optVal M'.toNPOProblem x - M'.val x (redG M' (x, s₂)) ≤
      (redOffset M' x : ℚ) + optVal M'.toNPOProblem x - max3SATVal (redF M' x) s₂
    rw [max3SATVal_redF M' x s₂ hs₂len]
    have hupQ := satCountFn_redCNF_le_val_take M' x s₂
    linarith

end Proof

/-- **MAX-3SAT is MAXSNP-complete.** There is a MAXSNP problem whose value function is the
MAX-3SAT value function and which is MAXSNP-complete: its underlying NPO problem is in APX, and
the underlying NPO problem of every MAXSNP problem L-reduces to it.

Source: C. H. Papadimitriou and M.
Yannakakis, "Optimization, approximation, and complexity classes", Journal of Computer
and System Sciences 43 (1991), 425-440. -/
public theorem max_three_sat_maxsnp_complete :
    ∃ M : MAXSNPProblem, M.val = max3SATVal ∧ MAXSNPComplete M :=
  ⟨max3SATProblem, rfl, apx_max3SATProblem, lreduces_to_max3SAT⟩

end MetaMathlibExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete
