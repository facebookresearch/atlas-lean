/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Four-clause gadget from 3-variable XOR constraints to exact 3-CNF

Source:
J. Håstad, "Some Optimal Inapproximability Results", Journal of the ACM 48(4),
2001, proof of Theorem 6.1.
-/
module

public import CSLibExt.Computability.Complexity.KeyTheorems.MaxThreeSAT
public import CSLibExt.Logics.Propositional.CNF.Semantics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF

/-!
# Four-clause gadget from 3-variable XOR constraints to exact 3-CNF

Each linear equation `x₁ ⊕ x₂ ⊕ x₃ = b` over three distinct variables is
equivalent to the conjunction of the four 3-clauses on `x₁, x₂, x₃` that exclude
exactly the four assignments violating it. An assignment satisfying the equation
satisfies all four clauses, and an assignment violating it falsifies exactly one
of them. Hence if a system of `m` such equations has optimum fraction `OPT`,
the resulting `4m`-clause exact-3-CNF formula has optimum fraction
`1 - (1 - OPT) / 4`.
-/

/-- **Three-variable XOR constraints.** A constraint records three variable
indices `x₁, x₂, x₃` and a right-hand side bit `rhs`: the equation
`x₁ ⊕ x₂ ⊕ x₃ = rhs`. -/
structure XorConstraint where
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  rhs : Bool

/-- **Satisfaction of an XOR constraint.** An assignment `v : ℕ → Bool`
satisfies a constraint `c` when `v x₁ ⊕ v x₂ ⊕ v x₃ = rhs`. -/
def xorConstraintSat (v : ℕ → Bool) (c : XorConstraint) : Prop :=
  Bool.xor (Bool.xor (v c.x1) (v c.x2)) (v c.x3) = c.rhs

/-- **The four-clause gadget.** For a constraint `x₁ ⊕ x₂ ⊕ x₃ = b`, the gadget
is the four 3-clauses, one per violating assignment, each negating that
assignment's bits:
`(x₁ ∨ x₂ ∨ x₃ᵇ) ∧ (x₁ ∨ ¬x₂ ∨ ¬x₃ᵇ) ∧ (¬x₁ ∨ x₂ ∨ ¬x₃ᵇ) ∧ (¬x₁ ∨ ¬x₂ ∨ x₃ᵇ)`,
where `x₃ᵇ` is `x₃` if `b` is true and `¬x₃` otherwise. -/
def xorGadget (c : XorConstraint) : Cslib.Logic.LegacyPL.CNF :=
  [[(c.x1, true), (c.x2, true), (c.x3, c.rhs)],
   [(c.x1, true), (c.x2, false), (c.x3, !c.rhs)],
   [(c.x1, false), (c.x2, true), (c.x3, !c.rhs)],
   [(c.x1, false), (c.x2, false), (c.x3, c.rhs)]]

/-- **The CNF of an XOR system.** The formula of a list `S` of XOR constraints
is the concatenation of the gadgets, four clauses per constraint. -/
def xorSysCNF (S : List XorConstraint) : Cslib.Logic.LegacyPL.CNF :=
  S.flatMap xorGadget

/-- **Clauses satisfied by a list assignment.** For a CNF formula `φ` and a
bitstring `a`, read `a` as the assignment giving variable `v` the value `a[v]`
if `v < |a|` and false otherwise. The satisfied count is the number of clauses
of `φ`, counted with multiplicity, that contain a literal `(v, b)` whose
variable gets the value `b`. -/
def satisfiedCount (φ : Cslib.Logic.LegacyPL.CNF) (a : List Bool) : ℕ :=
  (φ.filter (fun C => C.any (fun l => a.getD l.1 false = l.2))).length

/-- **Equations of an XOR system satisfied by a list assignment.** The count is
the number of constraints of `S`, counted with multiplicity, whose equation
holds for the bitstring assignment read with `getD` (false past the end),
mirroring `satisfiedCount` on the CNF side. -/
def xorSysSatCount (S : List XorConstraint) (a : List Bool) : ℕ :=
  (S.filter (fun c =>
    decide (Bool.xor (Bool.xor (a.getD c.x1 false) (a.getD c.x2 false))
      (a.getD c.x3 false) = c.rhs))).length

open Classical in
/-- **Optimum of an XOR system.** The optimum of a system `S` over `n`
variables is the maximum, over all assignments `σ : Fin n → Bool`, of the
number of equations of `S` satisfied by the bitstring `List.ofFn σ`. -/
noncomputable def xorSysOpt (S : List XorConstraint) (n : ℕ) : ℚ :=
  Finset.max' (Finset.univ.image
    (fun σ : Fin n → Bool => (xorSysSatCount S (List.ofFn σ) : ℚ)))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

open Classical in
/-- **Optimum of a CNF formula.** The optimum of a formula `φ` over `n`
variables is the maximum, over all assignments `σ : Fin n → Bool`, of the
number of clauses of `φ` satisfied by the bitstring `List.ofFn σ`. -/
noncomputable def cnfOptVal (φ : Cslib.Logic.LegacyPL.CNF) (n : ℕ) : ℚ :=
  Finset.max' (Finset.univ.image
    (fun σ : Fin n → Bool => (satisfiedCount φ (List.ofFn σ) : ℚ)))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- **Four-clause gadget from 3-variable XOR constraints to exact 3-CNF.**
Let `S` be a nonempty list of XOR constraints over `n` variables, each over
three distinct variable indices below `n`, and let `Φ` be the concatenation of
the gadgets (`4` clauses per constraint). Then every gadget clause has exactly
three literals over its constraint's triple; an assignment satisfies a
constraint's equation iff it satisfies all four gadget clauses; a satisfying
assignment satisfies all four while a violating one satisfies exactly three
(falsifies exactly one); every length-`n` bitstring assignment satisfies
`3 * |S|` plus its satisfied-equation clauses of `Φ`; on every MAX-3SAT instance
`x` that decodes to a pair `(u, Φ)` with `|u| = n`, the MAX-3SAT objective
`MetaMathlibExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete.max3SATVal x a`
of every assignment `a` with `|a| ≤ |x|` equals `satisfiedCount Φ a`; and the
optima satisfy
`opt(Φ) = 3 * |S| + opt(S)`, i.e. the optimum fractions satisfy
`opt(Φ) / 4m = 1 - (1 - opt(S) / m) / 4` with `m = |S|`.

Nonemptiness of `S` is the source's implicit condition, since the transfer is
stated as fractions of the numbers of equations and clauses.

Source: J. Håstad, "Some Optimal Inapproximability Results", Journal of the
ACM 48(4), 2001, proof of Theorem 6.1. -/
public theorem three_xor_to_exact_three_cnf_gadget :
    ∀ (S : List XorConstraint) (n : ℕ),
      S ≠ [] →
      (∀ c ∈ S, c.x1 ≠ c.x2 ∧ c.x1 ≠ c.x3 ∧ c.x2 ≠ c.x3) →
      (∀ c ∈ S, c.x1 < n ∧ c.x2 < n ∧ c.x3 < n) →
      (xorSysCNF S).length = 4 * S.length ∧
      (∀ c ∈ S, ∀ C ∈ xorGadget c,
        C.length = 3 ∧ ∀ l ∈ C, l.1 = c.x1 ∨ l.1 = c.x2 ∨ l.1 = c.x3) ∧
      (∀ c ∈ S, ∀ v : ℕ → Bool,
        xorConstraintSat v c ↔
          ∀ C ∈ xorGadget c, Cslib.Logic.LegacyPL.CNFClause.Satisfies v C) ∧
      (∀ c ∈ S, ∀ v : ℕ → Bool,
        (xorConstraintSat v c →
          ((xorGadget c).filter (fun C => C.any (fun l => v l.1 == l.2))).length
            = 4) ∧
        (¬ xorConstraintSat v c →
          ((xorGadget c).filter (fun C => C.any (fun l => v l.1 == l.2))).length
            = 3)) ∧
      (∀ a : List Bool, a.length = n →
        (satisfiedCount (xorSysCNF S) a : ℚ) =
          3 * (S.length : ℚ) + (xorSysSatCount S a : ℚ)) ∧
      (∀ x u a : List Bool,
        MetaMathlibExt.BitstringEncoding.bitDecode
            (α := List Bool × Cslib.Logic.LegacyPL.CNF) x = some (u, xorSysCNF S) →
          u.length = n → a.length ≤ x.length →
          MaxThreeSATMAXSNPComplete.max3SATVal x a = (satisfiedCount (xorSysCNF S) a : ℚ)) ∧
      cnfOptVal (xorSysCNF S) n = 3 * (S.length : ℚ) + xorSysOpt S n ∧
      cnfOptVal (xorSysCNF S) n / (4 * (S.length : ℚ)) =
        1 - (1 - xorSysOpt S n / (S.length : ℚ)) / 4 := by
  -- The truth table depends only on the three bits read, even if indices repeat.
  have gadget (v : ℕ → Bool) (c : XorConstraint) :
      (xorGadget c).countP (fun C => C.any (fun l => v l.1 = l.2)) =
        3 + if Bool.xor (Bool.xor (v c.x1) (v c.x2)) (v c.x3) = c.rhs then 1 else 0 := by
    cases hx : v c.x1 <;> cases hy : v c.x2 <;> cases hz : v c.x3 <;> cases hb : c.rhs <;>
      simp [xorGadget, hx, hy, hz, hb]
  have count (T : List XorConstraint) (a : List Bool) :
      satisfiedCount (xorSysCNF T) a = 3 * T.length + xorSysSatCount T a := by
    simp only [satisfiedCount, xorSysCNF, xorSysSatCount, ← List.countP_eq_length_filter]
    induction T with
    | nil => rfl
    | cons c T ih =>
      simp only [List.flatMap_cons, List.countP_append, ih, List.countP_cons, decide_eq_true_eq,
        List.length_cons, gadget (fun i => a.getD i false) c]
      omega
  intro S n hS _hdistinct hbound
  have hlen (c : XorConstraint) : (xorGadget c).length = 4 := rfl
  have shape (c : XorConstraint) : ∀ C ∈ xorGadget c,
      C.length = 3 ∧ ∀ l ∈ C, l.1 = c.x1 ∨ l.1 = c.x2 ∨ l.1 = c.x3 := by
    simp only [xorGadget, List.forall_mem_cons]
    simp
  have opt : cnfOptVal (xorSysCNF S) n = 3 * (S.length : ℚ) + xorSysOpt S n := by
    have mono : Monotone (fun t : ℚ => 3 * (S.length : ℚ) + t) := monotone_id.const_add _
    unfold cnfOptVal xorSysOpt
    rw [mono.map_finset_max']
    simp only [count, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.image_image,
      Function.comp_def]
  refine ⟨?_, fun c _ => shape c, ?_, ?_, ?_, ?_, opt, ?_⟩
  · simp [xorSysCNF, List.length_flatMap, hlen, List.map_const', Nat.mul_comm]
  · intro c _ v
    have hall := List.countP_eq_length (l := xorGadget c)
      (p := fun C => C.any (fun l => v l.1 = l.2))
    simp only [gadget, hlen, List.any_eq_true, decide_eq_true_eq] at hall
    simp only [Cslib.Logic.LegacyPL.CNFClause.satisfies_def, ← hall, xorConstraintSat]
    split <;> simp_all
  · intro c _ v
    simp only [← List.countP_eq_length_filter, Bool.beq_eq_decide_eq, gadget, xorConstraintSat]
    exact ⟨fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h]⟩
  · intro a _
    exact_mod_cast count S a
  · intro x u a hx hu ha
    have valid (C) (hC : C ∈ xorSysCNF S) : C.length ≤ 3 ∧ ∀ l ∈ C, l.1 < u.length := by
      obtain ⟨c, hc, hC⟩ := List.mem_flatMap.mp hC
      obtain ⟨hlenC, hvars⟩ := shape c C hC
      refine ⟨hlenC.le, ?_⟩
      intro l hl
      obtain ⟨h₁, h₂, h₃⟩ := hbound c hc
      rw [hu]
      rcases hvars l hl with h | h | h <;> rw [h] <;> assumption
    simp only [MaxThreeSATMAXSNPComplete.max3SATVal, hx]
    rw [ite_eq_left ⟨ha, fun C hC => (valid C hC).2, fun C hC => (valid C hC).1⟩]
    rfl
  · have hm : (S.length : ℚ) ≠ 0 := by simp [hS]
    rw [opt]
    field_simp
    ring

end MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
