/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.TQBFDefs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetization of quantified CNF formulas

Shamir's arithmetization of a quantified CNF formula over a commutative ring `R`. A point is a map
`x : ℕ → R`; a Boolean assignment `a : ℕ → Bool` gives the point `boolPoint a`, which sends `v` to
`1` or `0`.

* `cnfPoly φ` is the arithmetized CNF formula: a literal is `x v` or `1 - x v`, a clause is
  `1 - ∏ (1 - literal)`, and the formula is the product of its clauses. At Boolean points it is
  the indicator of satisfaction (`cnfPoly_boolPoint`).
* `forallOp`, `existsOp` and `linOp` act on functions `(ℕ → R) → R` in one variable; `ArithOp`
  names them and `applyOps` applies a list of them, head outermost.
* `shamirOps Q` is Shamir's operator sequence for a quantifier prefix `Q`: each quantifier is
  followed, inside it, by the linearization of every variable still free there. Evaluated on
  `cnfPoly φ` at a Boolean point it gives the indicator of `EvalQBF Q φ`
  (`applyOps_shamirOps_boolPoint`).
* `stage ops f i` is the function left after the first `i` operators are removed, so that
  `stage ops f i = ops[i].apply (stage ops f (i + 1))` (`stage_eq_apply`). When the variables of
  `Q` are distinct, the function each operator of `shamirOps Q` acts on has degree at most
  `max 2 (numLits φ)` in that operator's variable (`degreeLE_shamirOps_stage`); its univariate
  restriction is then a polynomial of that degree (`exists_restriction_shamirOps`).
* `shamirOps Q` has `m (m + 3) / 2` operators for a prefix of length `m`
  (`two_mul_length_shamirOps`, `length_shamirOps_le`).

Sources: A. Shamir, "IP = PSPACE", Journal of the ACM 39 (1992), 869-877; S. Arora and B. Barak,
Computational Complexity: A Modern Approach, Cambridge University Press, 2009, Section 8.3.
-/

@[expose] public section

namespace Cslib.Complexity.QBFArithmetization

open Cslib.Logic.LegacyPL MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

variable {R : Type*} [CommRing R]

/-! ### Boolean points and the arithmetized formula -/

/-- **Boolean point.** The point of a Boolean assignment $a : \mathbb{N} \to \{\mathrm{true},
\mathrm{false}\}$ sends $v$ to $1$ when $a(v)$ is true and to $0$ otherwise. -/
def boolPoint (a : ℕ → Bool) : ℕ → R := fun v => if a v then 1 else 0

/-- **Arithmetized literal.** The literal $(v, \mathrm{true})$ becomes $x_v$ and the literal
$(v, \mathrm{false})$ becomes $1 - x_v$. -/
def litPoly : ℕ × Bool → (ℕ → R) → R
  | (v, true), x => x v
  | (v, false), x => 1 - x v

/-- **Arithmetized clause.** A clause $C$ becomes $1 - \prod_{\ell \in C} (1 - \ell(x))$, where
$\ell(x)$ is the arithmetized literal. -/
def clausePoly (C : CNFClause) (x : ℕ → R) : R :=
  1 - (C.map fun l => 1 - litPoly l x).prod

/-- **Arithmetized CNF formula.** A CNF formula $\varphi$ becomes the product
$\prod_{C \in \varphi} C(x)$ of its arithmetized clauses. -/
def cnfPoly (φ : CNF) (x : ℕ → R) : R :=
  (φ.map fun C => clausePoly C x).prod

/-- **Number of literal occurrences.** The number of literal occurrences of a CNF formula
$\varphi$ is $\sum_{C \in \varphi} |C|$. -/
def numLits (φ : CNF) : ℕ := (φ.map List.length).sum

theorem boolPoint_apply (a : ℕ → Bool) (v : ℕ) :
    (boolPoint a : ℕ → R) v = if a v then 1 else 0 := rfl

theorem boolPoint_false : (boolPoint (fun _ => false) : ℕ → R) = fun _ => 0 := by
  funext v; simp [boolPoint]

theorem update_boolPoint_one (a : ℕ → Bool) (v : ℕ) :
    Function.update (boolPoint a : ℕ → R) v 1 = boolPoint (Function.update a v true) := by
  funext w
  by_cases h : w = v <;> simp [boolPoint, h]

theorem update_boolPoint_zero (a : ℕ → Bool) (v : ℕ) :
    Function.update (boolPoint a : ℕ → R) v 0 = boolPoint (Function.update a v false) := by
  funext w
  by_cases h : w = v <;> simp [boolPoint, h]

open Classical in
theorem litPoly_boolPoint (l : ℕ × Bool) (a : ℕ → Bool) :
    litPoly l (boolPoint a : ℕ → R) = if CNFLiteral.Satisfies a l then 1 else 0 := by
  obtain ⟨v, b⟩ := l
  cases b <;> cases h : a v <;> simp [litPoly, boolPoint, h]

open Classical in
theorem prod_one_sub_litPoly_boolPoint (C : CNFClause) (a : ℕ → Bool) :
    (C.map fun l => 1 - litPoly l (boolPoint a : ℕ → R)).prod =
      if CNFClause.Satisfies a C then 0 else 1 := by
  induction C with
  | nil => simp
  | cons l C ih =>
    rw [List.map_cons, List.prod_cons, ih, litPoly_boolPoint]
    by_cases h1 : CNFLiteral.Satisfies a l <;> by_cases h2 : CNFClause.Satisfies a C <;>
      simp_all

open Classical in
/-- At a Boolean point the arithmetized clause is the indicator of satisfaction. -/
theorem clausePoly_boolPoint (C : CNFClause) (a : ℕ → Bool) :
    clausePoly C (boolPoint a : ℕ → R) = if CNFClause.Satisfies a C then 1 else 0 := by
  rw [clausePoly, prod_one_sub_litPoly_boolPoint]
  split_ifs <;> simp

open Classical in
/-- At a Boolean point the arithmetized CNF formula is the indicator of satisfaction. -/
theorem cnfPoly_boolPoint (φ : CNF) (a : ℕ → Bool) :
    cnfPoly φ (boolPoint a : ℕ → R) = if CNF.Satisfies a φ then 1 else 0 := by
  induction φ with
  | nil => simp [cnfPoly]
  | cons C φ ih =>
    have ih' : (φ.map fun C => clausePoly C (boolPoint a : ℕ → R)).prod =
        if CNF.Satisfies a φ then 1 else 0 := ih
    rw [cnfPoly, List.map_cons, List.prod_cons, ih', clausePoly_boolPoint]
    by_cases h1 : CNFClause.Satisfies a C <;> by_cases h2 : CNF.Satisfies a φ <;> simp_all

/-! ### Operators -/

/-- **Universal operator.** $(\forall_v f)(x) = f(x[v \mapsto 1]) \cdot f(x[v \mapsto 0])$. -/
def forallOp (v : ℕ) (f : (ℕ → R) → R) : (ℕ → R) → R :=
  fun x => f (Function.update x v 1) * f (Function.update x v 0)

/-- **Existential operator.**
$(\exists_v f)(x) = 1 - (1 - f(x[v \mapsto 1])) \cdot (1 - f(x[v \mapsto 0]))$. -/
def existsOp (v : ℕ) (f : (ℕ → R) → R) : (ℕ → R) → R :=
  fun x => 1 - (1 - f (Function.update x v 1)) * (1 - f (Function.update x v 0))

/-- **Linearization operator.**
$(L_v f)(x) = x_v \cdot f(x[v \mapsto 1]) + (1 - x_v) \cdot f(x[v \mapsto 0])$. -/
def linOp (v : ℕ) (f : (ℕ → R) → R) : (ℕ → R) → R :=
  fun x => x v * f (Function.update x v 1) + (1 - x v) * f (Function.update x v 0)

/-- **Arithmetic operator.** One of $\forall_v$ (`all v`), $\exists_v$ (`ex v`) or the
linearization $L_v$ (`lin v`), each acting on the variable $v \in \mathbb{N}$. -/
inductive ArithOp where
  | all (v : ℕ)
  | ex (v : ℕ)
  | lin (v : ℕ)

namespace ArithOp

/-- **Variable of an operator.** The variable $v$ of $\forall_v$, $\exists_v$ or $L_v$. -/
def var : ArithOp → ℕ
  | .all v => v
  | .ex v => v
  | .lin v => v

/-- **Action of an operator.** `all v`, `ex v` and `lin v` act on $f$ as $\forall_v f$,
$\exists_v f$ and $L_v f$. -/
def apply : ArithOp → ((ℕ → R) → R) → (ℕ → R) → R
  | .all v, f => forallOp v f
  | .ex v, f => existsOp v f
  | .lin v, f => linOp v f

/-- **One step of an operator from two values.** For the current coordinate $c$ and the values
$a_1, a_0$ of the inner function at $x[v \mapsto 1]$ and $x[v \mapsto 0]$: `all` gives
$a_1 a_0$, `ex` gives $1 - (1 - a_1)(1 - a_0)$ and `lin` gives $c a_1 + (1 - c) a_0$. -/
def reduce : ArithOp → R → R → R → R
  | .all _, _, a₁, a₀ => a₁ * a₀
  | .ex _, _, a₁, a₀ => 1 - (1 - a₁) * (1 - a₀)
  | .lin _, c, a₁, a₀ => c * a₁ + (1 - c) * a₀

/-- **Operator of a quantifier.** The flag $e$ gives $\exists_v$ when true and $\forall_v$ when
false. -/
def ofQuantifier : Bool → ℕ → ArithOp
  | true, v => .ex v
  | false, v => .all v

@[simp]
theorem var_ofQuantifier (e : Bool) (v : ℕ) : (ofQuantifier e v).var = v := by
  cases e <;> rfl

/-- An operator's value at `x` is `reduce` of the coordinate `x o.var` and the inner function's
values at $x[v \mapsto 1]$ and $x[v \mapsto 0]$, where $v$ is `o.var`. -/
theorem apply_eq_reduce (o : ArithOp) (f : (ℕ → R) → R) (x : ℕ → R) :
    o.apply f x = o.reduce (x o.var) (f (Function.update x o.var 1))
      (f (Function.update x o.var 0)) := by
  cases o <;> rfl

/-- The verifier's check: if `p` is the restriction of `f` to the line through `x` in the
variable `o.var`, the operator's value at `x` is computed from `p.eval 1` and `p.eval 0`. -/
theorem apply_eq_reduce_eval (o : ArithOp) (f : (ℕ → R) → R) (x : ℕ → R) (p : Polynomial R)
    (hp : ∀ t, f (Function.update x o.var t) = p.eval t) :
    o.apply f x = o.reduce (x o.var) (p.eval 1) (p.eval 0) := by
  rw [apply_eq_reduce, hp, hp]

end ArithOp

/-- **Applying a list of operators.** For operators $O_1, \dots, O_k$ (head first),
`applyOps [O₁, …, Oₖ] f` is $O_1 (O_2 (\cdots (O_k f)))$; the empty list gives $f$. -/
def applyOps (ops : List ArithOp) (f : (ℕ → R) → R) : (ℕ → R) → R :=
  ops.foldr ArithOp.apply f

@[simp]
theorem applyOps_nil (f : (ℕ → R) → R) : applyOps [] f = f := rfl

@[simp]
theorem applyOps_cons (o : ArithOp) (os : List ArithOp) (f : (ℕ → R) → R) :
    applyOps (o :: os) f = o.apply (applyOps os f) := rfl

@[simp]
theorem applyOps_append (os₁ os₂ : List ArithOp) (f : (ℕ → R) → R) :
    applyOps (os₁ ++ os₂) f = applyOps os₁ (applyOps os₂ f) := by
  simp [applyOps, List.foldr_append]

/-- **Stage of an operator list.** `stage ops f i` is the function $O_{i+1}(\cdots(O_k f))$ left
after removing the first $i$ operators of `ops = [O₁, …, Oₖ]`: `applyOps (ops.drop i) f`. Stage
$0$ is the whole evaluation and stage $k$ is $f$; operator `ops[i]` acts on stage $i + 1$. -/
def stage (ops : List ArithOp) (f : (ℕ → R) → R) (i : ℕ) : (ℕ → R) → R :=
  applyOps (ops.drop i) f

theorem stage_zero (ops : List ArithOp) (f : (ℕ → R) → R) : stage ops f 0 = applyOps ops f :=
  rfl

theorem stage_length (ops : List ArithOp) (f : (ℕ → R) → R) : stage ops f ops.length = f := by
  simp [stage]

/-- Each stage is the next operator applied to the following stage. -/
theorem stage_eq_apply :
    ∀ (ops : List ArithOp) (f : (ℕ → R) → R) (i : ℕ) (hi : i < ops.length),
      stage ops f i = ops[i].apply (stage ops f (i + 1))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: os, f, i + 1, hi => stage_eq_apply os f i (Nat.lt_of_succ_lt_succ hi)

/-! ### Shamir's operator sequence -/

/-- **Linearization block.** `linBlock [w₁, …, wₖ]` is the operator list $L_{w_1}, \dots,
L_{w_k}$. -/
def linBlock (ws : List ℕ) : List ArithOp := ws.map ArithOp.lin

@[simp]
theorem linBlock_nil : linBlock [] = [] := rfl

@[simp]
theorem linBlock_cons (w : ℕ) (ws : List ℕ) :
    linBlock (w :: ws) = ArithOp.lin w :: linBlock ws := rfl

@[simp]
theorem length_linBlock (ws : List ℕ) : (linBlock ws).length = ws.length := by
  simp [linBlock]

/-- **Shamir's operator sequence after outer variables.** For the variables `outer` quantified
further out and a prefix $(e_1, v_1), \dots, (e_m, v_m)$, the sequence is
$Q_1 v_1, L_{\mathrm{outer}, v_1}, \mathrm{shamirOpsFrom}(\mathrm{outer} \mathbin{+\!+} [v_1],
[(e_2, v_2), \dots])$, where $Q_1$ is $\exists$ when $e_1$ is true and $\forall$ otherwise and
$L_{\mathrm{outer}, v_1}$ linearizes every variable of $\mathrm{outer} \mathbin{+\!+} [v_1]$; the
empty prefix gives the empty sequence. -/
def shamirOpsFrom : List ℕ → List (Bool × ℕ) → List ArithOp
  | _, [] => []
  | outer, (e, v) :: rest =>
    ArithOp.ofQuantifier e v :: (linBlock (outer ++ [v]) ++ shamirOpsFrom (outer ++ [v]) rest)

/-- **Shamir's operator sequence.** For a prefix $(e_1, v_1), \dots, (e_m, v_m)$ (head
outermost), the sequence $Q_1 v_1, L_{v_1}, Q_2 v_2, L_{v_1}, L_{v_2}, \dots, Q_m v_m, L_{v_1},
\dots, L_{v_m}$: after (inside) the $i$-th quantifier, each of $v_1, \dots, v_i$ is linearized. -/
def shamirOps (Q : List (Bool × ℕ)) : List ArithOp := shamirOpsFrom [] Q

theorem shamirOpsFrom_nil (outer : List ℕ) : shamirOpsFrom outer [] = [] := rfl

theorem shamirOpsFrom_cons (outer : List ℕ) (e : Bool) (v : ℕ) (rest : List (Bool × ℕ)) :
    shamirOpsFrom outer ((e, v) :: rest) =
      ArithOp.ofQuantifier e v :: (linBlock (outer ++ [v]) ++ shamirOpsFrom (outer ++ [v]) rest) :=
  rfl

/-! ### Values at Boolean points -/

/-- Linearization does not change a function's value at a Boolean point. -/
theorem linOp_boolPoint (v : ℕ) (f : (ℕ → R) → R) (a : ℕ → Bool) :
    linOp v f (boolPoint a) = f (boolPoint a) := by
  unfold linOp
  cases h : a v
  · have hb : (boolPoint a : ℕ → R) v = 0 := by simp [boolPoint, h]
    have hu : Function.update (boolPoint a : ℕ → R) v 0 = boolPoint a := by
      funext w
      by_cases hw : w = v
      · subst hw; simp [hb]
      · simp [hw]
    rw [hb, hu]
    ring
  · have hb : (boolPoint a : ℕ → R) v = 1 := by simp [boolPoint, h]
    have hu : Function.update (boolPoint a : ℕ → R) v 1 = boolPoint a := by
      funext w
      by_cases hw : w = v
      · subst hw; simp [hb]
      · simp [hw]
    rw [hb, hu]
    ring

theorem applyOps_linBlock_boolPoint (ws : List ℕ) (g : (ℕ → R) → R) (a : ℕ → Bool) :
    applyOps (linBlock ws) g (boolPoint a) = g (boolPoint a) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [linBlock_cons, applyOps_cons]
    exact (linOp_boolPoint w _ a).trans ih

open Classical in
/-- Shamir's sequence after any outer variables evaluates the quantified formula at Boolean
points. -/
theorem applyOps_shamirOpsFrom_boolPoint (Q : List (Bool × ℕ)) (φ : CNF) :
    ∀ (outer : List ℕ) (a : ℕ → Bool),
      applyOps (shamirOpsFrom outer Q) (cnfPoly φ) (boolPoint a : ℕ → R) =
        if EvalQBF Q φ a then 1 else 0 := by
  induction Q with
  | nil =>
    intro outer a
    rw [shamirOpsFrom_nil, applyOps_nil]
    exact cnfPoly_boolPoint φ a
  | cons q rest ih =>
    intro outer a
    obtain ⟨e, v⟩ := q
    have h1 : ∀ b : Bool, applyOps (linBlock (outer ++ [v]))
        (applyOps (shamirOpsFrom (outer ++ [v]) rest) (cnfPoly φ))
        (boolPoint (Function.update a v b) : ℕ → R) =
          if EvalQBF rest φ (Function.update a v b) then 1 else 0 := fun b => by
      rw [applyOps_linBlock_boolPoint, ih]
    rw [shamirOpsFrom_cons, applyOps_cons, applyOps_append]
    cases e
    · change forallOp v _ (boolPoint a) = _
      simp only [forallOp, update_boolPoint_one, update_boolPoint_zero, h1, EvalQBF]
      by_cases hA : EvalQBF rest φ (Function.update a v true) <;>
        by_cases hB : EvalQBF rest φ (Function.update a v false) <;> simp [hA, hB]
    · change existsOp v _ (boolPoint a) = _
      simp only [existsOp, update_boolPoint_one, update_boolPoint_zero, h1, EvalQBF]
      by_cases hA : EvalQBF rest φ (Function.update a v true) <;>
        by_cases hB : EvalQBF rest φ (Function.update a v false) <;> simp [hA, hB]

open Classical in
/-- **Correctness of Shamir's arithmetization.** At every Boolean point, Shamir's operator
sequence applied to the arithmetized formula is the indicator of the quantified formula. -/
theorem applyOps_shamirOps_boolPoint (Q : List (Bool × ℕ)) (φ : CNF) (a : ℕ → Bool) :
    applyOps (shamirOps Q) (cnfPoly φ) (boolPoint a : ℕ → R) =
      if EvalQBF Q φ a then 1 else 0 :=
  applyOps_shamirOpsFrom_boolPoint Q φ [] a

/-! ### Degree in one variable -/

/-- **Degree at most `d` in a variable.** A function $g : R^{\mathbb{N}} \to R$ has degree at
most $d$ in $v$ when for every point $x$ there is a polynomial $p \in R[t]$ with
$\deg p \le d$ and $g(x[v \mapsto t]) = p(t)$ for all $t \in R$. -/
def DegreeLE (g : (ℕ → R) → R) (v d : ℕ) : Prop :=
  ∀ x : ℕ → R, ∃ p : Polynomial R, p.natDegree ≤ d ∧
    ∀ t : R, g (Function.update x v t) = p.eval t

namespace DegreeLE

variable {f g : (ℕ → R) → R} {v w a b d : ℕ}

theorem mono (hf : DegreeLE f v a) (hab : a ≤ b) : DegreeLE f v b := fun x => by
  obtain ⟨p, hp, hpe⟩ := hf x
  exact ⟨p, hp.trans hab, hpe⟩

theorem congr (hf : DegreeLE f v d) (hfg : ∀ x, f x = g x) : DegreeLE g v d := by
  have : f = g := funext hfg
  exact this ▸ hf

theorem of_forall_update (h : ∀ x t, f (Function.update x v t) = f x) : DegreeLE f v 0 :=
  fun x => ⟨Polynomial.C (f x), (Polynomial.natDegree_C _).le, fun t => by
    rw [h, Polynomial.eval_C]⟩

theorem const (c : R) : DegreeLE (fun _ => c) v 0 := of_forall_update fun _ _ => rfl

theorem coord_self (v : ℕ) : DegreeLE (fun x : ℕ → R => x v) v 1 := fun _ =>
  ⟨Polynomial.X, Polynomial.natDegree_X_le, fun t => by simp⟩

theorem coord_of_ne {u : ℕ} (h : u ≠ v) : DegreeLE (fun x : ℕ → R => x u) v 0 :=
  of_forall_update fun x t => Function.update_of_ne h t x

theorem coord (u v : ℕ) : DegreeLE (fun x : ℕ → R => x u) v 1 := by
  by_cases h : u = v
  · subst h; exact coord_self u
  · exact (coord_of_ne h).mono (Nat.zero_le 1)

theorem add (hf : DegreeLE f v a) (hg : DegreeLE g v b) :
    DegreeLE (fun x => f x + g x) v (max a b) := fun x => by
  obtain ⟨p, hp, hpe⟩ := hf x
  obtain ⟨q, hq, hqe⟩ := hg x
  exact ⟨p + q, (Polynomial.natDegree_add_le p q).trans (max_le_max hp hq), fun t => by
    simp [hpe, hqe]⟩

theorem sub (hf : DegreeLE f v a) (hg : DegreeLE g v b) :
    DegreeLE (fun x => f x - g x) v (max a b) := fun x => by
  obtain ⟨p, hp, hpe⟩ := hf x
  obtain ⟨q, hq, hqe⟩ := hg x
  exact ⟨p - q, (Polynomial.natDegree_sub_le p q).trans (max_le_max hp hq), fun t => by
    simp [hpe, hqe]⟩

theorem mul (hf : DegreeLE f v a) (hg : DegreeLE g v b) :
    DegreeLE (fun x => f x * g x) v (a + b) := fun x => by
  obtain ⟨p, hp, hpe⟩ := hf x
  obtain ⟨q, hq, hqe⟩ := hg x
  exact ⟨p * q, (Polynomial.natDegree_mul_le).trans (add_le_add hp hq), fun t => by
    simp [hpe, hqe]⟩

theorem one_sub (hf : DegreeLE f v d) : DegreeLE (fun x => 1 - f x) v d :=
  ((const 1).sub hf).mono (max_le (Nat.zero_le d) le_rfl)

/-- Fixing the variable `v` to a constant does not raise the degree in another variable. -/
theorem comp_update (hf : DegreeLE f w d) (h : v ≠ w) (c : R) :
    DegreeLE (fun x => f (Function.update x v c)) w d := fun x => by
  obtain ⟨p, hp, hpe⟩ := hf (Function.update x v c)
  refine ⟨p, hp, fun t => ?_⟩
  change f (Function.update (Function.update x w t) v c) = p.eval t
  rw [Function.update_comm h.symm, hpe]

/-- A function of $x[v \mapsto c]$ does not depend on `x v`. -/
theorem update_self (f : (ℕ → R) → R) (v : ℕ) (c : R) :
    DegreeLE (fun x => f (Function.update x v c)) v 0 :=
  of_forall_update fun x t => by
    change f (Function.update (Function.update x v t) v c) = f (Function.update x v c)
    rw [Function.update_idem]

end DegreeLE

/-- Linearization in `v` has degree at most one in `v`. -/
theorem degreeLE_linOp_self (v : ℕ) (f : (ℕ → R) → R) : DegreeLE (linOp v f) v 1 := by
  change DegreeLE (fun x => x v * f (Function.update x v 1) + (1 - x v) * f (Function.update x v 0))
    v 1
  exact (((DegreeLE.coord_self v).mul (DegreeLE.update_self f v 1)).add
    ((DegreeLE.coord_self v).one_sub.mul (DegreeLE.update_self f v 0))).mono (by simp)

/-- Linearization in `v` does not raise the degree in another variable `w`. -/
theorem degreeLE_linOp_of_ne {v w d : ℕ} {f : (ℕ → R) → R} (hf : DegreeLE f w d) (h : v ≠ w) :
    DegreeLE (linOp v f) w d := by
  change DegreeLE (fun x => x v * f (Function.update x v 1) + (1 - x v) * f (Function.update x v 0))
    w d
  exact (((DegreeLE.coord_of_ne h).mul (hf.comp_update h 1)).add
    ((DegreeLE.coord_of_ne h).one_sub.mul (hf.comp_update h 0))).mono (by simp)

/-- The universal operator in `v` at most doubles the degree in another variable `w`. -/
theorem degreeLE_forallOp_of_ne {v w d : ℕ} {f : (ℕ → R) → R} (hf : DegreeLE f w d)
    (h : v ≠ w) : DegreeLE (forallOp v f) w (2 * d) := by
  change DegreeLE (fun x => f (Function.update x v 1) * f (Function.update x v 0)) w (2 * d)
  exact ((hf.comp_update h 1).mul (hf.comp_update h 0)).mono (by omega)

/-- The existential operator in `v` at most doubles the degree in another variable `w`. -/
theorem degreeLE_existsOp_of_ne {v w d : ℕ} {f : (ℕ → R) → R} (hf : DegreeLE f w d)
    (h : v ≠ w) : DegreeLE (existsOp v f) w (2 * d) := by
  change DegreeLE (fun x => 1 - (1 - f (Function.update x v 1)) * (1 - f (Function.update x v 0)))
    w (2 * d)
  exact (((hf.comp_update h 1).one_sub.mul (hf.comp_update h 0).one_sub).one_sub).mono
    (by omega)

/-- An operator in `v` at most doubles the degree in another variable `w`. -/
theorem ArithOp.degreeLE_apply_of_ne (o : ArithOp) {w d : ℕ} {f : (ℕ → R) → R}
    (hf : DegreeLE f w d) (h : o.var ≠ w) : DegreeLE (o.apply f) w (2 * d) := by
  cases o with
  | all v => exact degreeLE_forallOp_of_ne hf h
  | ex v => exact degreeLE_existsOp_of_ne hf h
  | lin v => exact (degreeLE_linOp_of_ne hf h).mono (by omega)

/-- The arithmetized literal has degree at most one in every variable. -/
theorem degreeLE_litPoly (l : ℕ × Bool) (w : ℕ) : DegreeLE (litPoly l : (ℕ → R) → R) w 1 := by
  obtain ⟨u, b⟩ := l
  cases b
  · exact (DegreeLE.coord u w).one_sub
  · exact DegreeLE.coord u w

theorem degreeLE_prod_one_sub_litPoly (C : CNFClause) (w : ℕ) :
    DegreeLE (fun x : ℕ → R => (C.map fun l => 1 - litPoly l x).prod) w C.length := by
  induction C with
  | nil => exact (DegreeLE.const 1).congr fun x => by simp
  | cons l C ih =>
    refine (((degreeLE_litPoly l w).one_sub.mul ih).congr fun x => ?_).mono ?_
    · simp
    · simp only [List.length_cons]; omega

/-- The arithmetized clause has degree at most its length in every variable. -/
theorem degreeLE_clausePoly (C : CNFClause) (w : ℕ) :
    DegreeLE (clausePoly C : (ℕ → R) → R) w C.length :=
  (degreeLE_prod_one_sub_litPoly C w).one_sub

/-- The arithmetized formula has degree at most `numLits φ` in every variable. -/
theorem degreeLE_cnfPoly (φ : CNF) (w : ℕ) :
    DegreeLE (cnfPoly φ : (ℕ → R) → R) w (numLits φ) := by
  induction φ with
  | nil => exact ((DegreeLE.const 1).congr fun x => by simp [cnfPoly]).mono (Nat.zero_le _)
  | cons C φ ih =>
    refine (((degreeLE_clausePoly C w).mul ih).congr fun x => ?_).mono ?_
    · simp [cnfPoly]
    · simp [numLits]

/-! ### Degree bounds along Shamir's sequence -/

/-- **Degree bound along an operator list.** `AllDegreeLE D ops f` holds when every operator of
`ops` acts on a function of degree at most $D$ in that operator's variable: for `o :: os`, the
function `applyOps os f` has degree at most $D$ in `o.var`, and the condition holds for `os`. -/
def AllDegreeLE (D : ℕ) : List ArithOp → ((ℕ → R) → R) → Prop
  | [], _ => True
  | o :: os, f => DegreeLE (applyOps os f) o.var D ∧ AllDegreeLE D os f

@[simp]
theorem allDegreeLE_nil (D : ℕ) (f : (ℕ → R) → R) : AllDegreeLE D [] f ↔ True := Iff.rfl

@[simp]
theorem allDegreeLE_cons (D : ℕ) (o : ArithOp) (os : List ArithOp) (f : (ℕ → R) → R) :
    AllDegreeLE D (o :: os) f ↔ DegreeLE (applyOps os f) o.var D ∧ AllDegreeLE D os f :=
  Iff.rfl

theorem allDegreeLE_append (D : ℕ) (os₁ os₂ : List ArithOp) (f : (ℕ → R) → R) :
    AllDegreeLE D (os₁ ++ os₂) f ↔ AllDegreeLE D os₁ (applyOps os₂ f) ∧ AllDegreeLE D os₂ f := by
  induction os₁ with
  | nil => simp
  | cons o os ih => simp only [List.cons_append, allDegreeLE_cons, applyOps_append, ih, and_assoc]

/-- The index form of `AllDegreeLE`: operator `ops[i]` acts on stage `i + 1`. -/
theorem AllDegreeLE.degreeLE_stage {D : ℕ} :
    ∀ {ops : List ArithOp} {f : (ℕ → R) → R}, AllDegreeLE D ops f →
      ∀ (i : ℕ) (hi : i < ops.length), DegreeLE (stage ops f (i + 1)) ops[i].var D
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, h, 0, _ => h.1
  | _ :: _, _, h, i + 1, hi => AllDegreeLE.degreeLE_stage h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem degreeLE_applyOps_linBlock_of_mem {ws : List ℕ} (hws : ws.Nodup) (g : (ℕ → R) → R)
    {w : ℕ} (hw : w ∈ ws) : DegreeLE (applyOps (linBlock ws) g) w 1 := by
  induction ws with
  | nil => simp at hw
  | cons u ws ih =>
    rw [List.nodup_cons] at hws
    rw [linBlock_cons, applyOps_cons]
    by_cases h : w = u
    · subst h; exact degreeLE_linOp_self w _
    · have hw' : w ∈ ws := by simpa [h] using hw
      exact degreeLE_linOp_of_ne (ih hws.2 hw') (fun hu => h hu.symm)

theorem degreeLE_applyOps_linBlock_of_not_mem {ws : List ℕ} {g : (ℕ → R) → R} {w d : ℕ}
    (hg : DegreeLE g w d) (hw : w ∉ ws) : DegreeLE (applyOps (linBlock ws) g) w d := by
  induction ws with
  | nil => exact hg
  | cons u ws ih =>
    rw [linBlock_cons, applyOps_cons]
    exact degreeLE_linOp_of_ne (ih fun h => hw (by simp [h]))
      (fun h => hw (by simp [h]))

theorem allDegreeLE_linBlock {ws : List ℕ} (hws : ws.Nodup) {g : (ℕ → R) → R} {D : ℕ}
    (hg : ∀ w ∈ ws, DegreeLE g w D) : AllDegreeLE D (linBlock ws) g := by
  induction ws with
  | nil => trivial
  | cons u ws ih =>
    rw [List.nodup_cons] at hws
    rw [linBlock_cons, allDegreeLE_cons]
    exact ⟨degreeLE_applyOps_linBlock_of_not_mem (hg u (by simp)) hws.1,
      ih hws.2 fun w hw => hg w (by simp [hw])⟩

theorem nodup_snoc_of_nodup_append_cons {outer L : List ℕ} {v : ℕ}
    (h : (outer ++ v :: L).Nodup) : (outer ++ [v]).Nodup ∧ v ∉ outer ∧
      (outer ++ [v] ++ L).Nodup := by
  have h' : (outer ++ [v] ++ L).Nodup := by simpa using h
  have h1 : (outer ++ [v]).Nodup := (List.nodup_append.mp h').1
  have h2 : (v :: (outer ++ [])).Nodup := List.perm_middle.nodup_iff.mp h1
  have h3 : v ∉ outer ++ [] := (List.nodup_cons.mp h2).1
  exact ⟨h1, by simpa using h3, h'⟩

/-- If `f` has degree at most $N$ in every variable and the variables of `outer` followed by
those of `Q` are pairwise distinct, then every variable of `outer` (quantified further out) has
degree at most $\max(2, N)$ in `applyOps (shamirOpsFrom outer Q) f`. -/
theorem degreeLE_applyOps_shamirOpsFrom_of_mem (outer : List ℕ) (Q : List (Bool × ℕ))
    (hnd : (outer ++ Q.map Prod.snd).Nodup) {f : (ℕ → R) → R} {N : ℕ}
    (hf : ∀ w, DegreeLE f w N) {w : ℕ} (hw : w ∈ outer) :
    DegreeLE (applyOps (shamirOpsFrom outer Q) f) w (max 2 N) := by
  cases Q with
  | nil => exact (hf w).mono (le_max_right 2 N)
  | cons q rest =>
    obtain ⟨e, v⟩ := q
    obtain ⟨h1, hvo, -⟩ :=
      nodup_snoc_of_nodup_append_cons (L := rest.map Prod.snd) (by simpa using hnd)
    rw [shamirOpsFrom_cons, applyOps_cons, applyOps_append]
    have hG := degreeLE_applyOps_linBlock_of_mem h1
      (applyOps (shamirOpsFrom (outer ++ [v]) rest) f) (List.mem_append_left _ hw)
    have hne : (ArithOp.ofQuantifier e v).var ≠ w := by
      rw [ArithOp.var_ofQuantifier]
      rintro rfl
      exact hvo hw
    exact ((ArithOp.ofQuantifier e v).degreeLE_apply_of_ne hG hne).mono (le_max_left 2 N)

/-- If `f` has degree at most $N$ in every variable and the variables of `outer` followed by
those of `Q` are pairwise distinct, then every operator of Shamir's sequence after `outer`,
applied to `f`, acts on a function of degree at most $\max(2, N)$ in its variable. -/
theorem allDegreeLE_shamirOpsFrom (Q : List (Bool × ℕ)) {f : (ℕ → R) → R} {N : ℕ}
    (hf : ∀ w, DegreeLE f w N) :
    ∀ (outer : List ℕ), (outer ++ Q.map Prod.snd).Nodup →
      AllDegreeLE (max 2 N) (shamirOpsFrom outer Q) f := by
  induction Q with
  | nil => intro _ _; trivial
  | cons q rest ih =>
    intro outer hnd
    obtain ⟨e, v⟩ := q
    obtain ⟨h1, -, h3⟩ :=
      nodup_snoc_of_nodup_append_cons (L := rest.map Prod.snd) (by simpa using hnd)
    rw [shamirOpsFrom_cons, allDegreeLE_cons, applyOps_append, allDegreeLE_append,
      ArithOp.var_ofQuantifier]
    refine ⟨?_, ?_, ih (outer ++ [v]) h3⟩
    · exact (degreeLE_applyOps_linBlock_of_mem h1 _ (by simp)).mono
        ((by decide : 1 ≤ 2).trans (le_max_left 2 N))
    · exact allDegreeLE_linBlock h1 fun w hw =>
        degreeLE_applyOps_shamirOpsFrom_of_mem (outer ++ [v]) rest h3 hf hw

/-- **Degree bound for Shamir's sequence.** When the variables of the prefix are distinct, every
operator of `shamirOps Q` acts on a function of degree at most `max 2 (numLits φ)` in its
variable. -/
theorem allDegreeLE_shamirOps {Q : List (Bool × ℕ)} (hQ : (Q.map Prod.snd).Nodup) (φ : CNF) :
    AllDegreeLE (max 2 (numLits φ)) (shamirOps Q) (cnfPoly φ : (ℕ → R) → R) :=
  allDegreeLE_shamirOpsFrom Q (degreeLE_cnfPoly φ) [] (by simpa using hQ)

/-- **Degree bound at each position.** When the variables of the prefix `Q` are distinct, for
every $i$ below the length of `shamirOps Q`, operator `i` acts on stage `i + 1` of the sequence
applied to `cnfPoly φ`, which has degree at most `max 2 (numLits φ)` in that operator's
variable. -/
theorem degreeLE_shamirOps_stage {Q : List (Bool × ℕ)} (hQ : (Q.map Prod.snd).Nodup) (φ : CNF)
    (i : ℕ) (hi : i < (shamirOps Q).length) :
    DegreeLE (stage (shamirOps Q) (cnfPoly φ : (ℕ → R) → R) (i + 1)) (shamirOps Q)[i].var
      (max 2 (numLits φ)) :=
  (allDegreeLE_shamirOps hQ φ).degreeLE_stage i hi

/-- **Univariate restriction.** When the variables of the prefix `Q` are distinct, for every
position `i` of `shamirOps Q` and every point `x`, the restriction of stage `i + 1` of the
sequence applied to `cnfPoly φ` to the line through `x` in operator `i`'s variable is a
polynomial of degree at most `max 2 (numLits φ)`. -/
theorem exists_restriction_shamirOps {Q : List (Bool × ℕ)} (hQ : (Q.map Prod.snd).Nodup)
    (φ : CNF) (i : ℕ) (hi : i < (shamirOps Q).length) (x : ℕ → R) :
    ∃ p : Polynomial R, p.natDegree ≤ max 2 (numLits φ) ∧
      ∀ t : R, stage (shamirOps Q) (cnfPoly φ) (i + 1)
        (Function.update x (shamirOps Q)[i].var t) = p.eval t :=
  degreeLE_shamirOps_stage hQ φ i hi x

/-! ### Number of operators -/

theorem two_mul_length_shamirOpsFrom (Q : List (Bool × ℕ)) :
    ∀ outer : List ℕ, 2 * (shamirOpsFrom outer Q).length =
      Q.length * (2 * outer.length + Q.length + 3) := by
  induction Q with
  | nil => intro _; simp [shamirOpsFrom_nil]
  | cons q rest ih =>
    intro outer
    obtain ⟨e, v⟩ := q
    have h := ih (outer ++ [v])
    rw [shamirOpsFrom_cons, List.length_cons, List.length_append, length_linBlock]
    simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
    nlinarith [h]

/-- **Length of Shamir's sequence.** For a prefix of length $m$, `shamirOps Q` has
$m(m + 3)/2$ operators: twice its length is $m(m + 3)$. -/
theorem two_mul_length_shamirOps (Q : List (Bool × ℕ)) :
    2 * (shamirOps Q).length = Q.length * (Q.length + 3) := by
  simpa [shamirOps] using two_mul_length_shamirOpsFrom Q []

/-- Shamir's sequence for a prefix of length $m$ has at most $(m + 1)^2$ operators. -/
theorem length_shamirOps_le (Q : List (Bool × ℕ)) :
    (shamirOps Q).length ≤ (Q.length + 1) ^ 2 := by
  have h := two_mul_length_shamirOps Q
  nlinarith [h]

end Cslib.Complexity.QBFArithmetization
