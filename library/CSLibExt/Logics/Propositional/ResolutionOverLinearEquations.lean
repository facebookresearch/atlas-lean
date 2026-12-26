/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Resolution
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Resolution over linear equations, R(lin)

A linear equation (`LinEq`) on the variables `x₀, …, x_{n-1}` is `a₀ x₀ + ⋯ + a_{n-1} x_{n-1} = b`
with integer coefficients and free term `b`; a disjunction of linear equations (`Disj`) is a
finite set of them, duplicates discarded, satisfied by a `0/1` assignment when some equation
holds. Sizes count coefficients in unary: the size of an equation is the sum of the absolute
values of its coefficients and free term, and the size of a disjunction is the total size of its
equations. A clause is translated literal by literal, `x_i` to `x_i = 1` and `¬x_i` to
`x_i = 0` (`translateClause`).

An R(lin) proof (`IsProof`, `IsProofOf`) from a collection `K` of disjunctions is a sequence of
disjunctions each of which is in `K`, is a Boolean axiom `(x_h = 0) ∨ (x_h = 1)`, or follows from
earlier lines by resolution (adding or subtracting an equation of one line to or from an
equation of another), weakening or simplification (removing `0 = k` for `k ≠ 0`) (`Step`). A
refutation (`IsRefutation`) is a proof of the empty disjunction, and the size of a proof is the
total size of its lines (`proofSize`).

R(lin) is sound and complete for unsatisfiable CNF formulas, translated clause by clause
(`refutable_iff_not_cnfSat`), and every clause that resolution derives from a CNF formula has an
R(lin) proof of its translation (`exists_isProofOf_of_resolutionDerivable`).

## References

* R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals of
  Pure and Applied Logic 155 (2008), doi:10.1016/j.apal.2008.04.001; read in arXiv:0708.1529v1
  (10 August 2007), Sections 3.1 and 3.2, Definition 3.1 and Proposition 1 as numbered there.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.RLin

/-- **Linear equation.** A linear equation $a_0 x_0 + \dots + a_{n-1} x_{n-1} = b$ on the
variables $x_0, \dots, x_{n-1}$, with integer coefficients $a_i$ (`coeff`) and integer free term
$b$ (`free`). The linear form may be $0$.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Section 3.1 as
numbered there. -/
@[ext]
structure LinEq (n : ℕ) where
  /-- The coefficient of each variable. -/
  coeff : Fin n → ℤ
  /-- The free term. -/
  free : ℤ

namespace LinEq

variable {n : ℕ}

instance : DecidableEq (LinEq n) := fun a b =>
  decidable_of_iff (a.coeff = b.coeff ∧ a.free = b.free) (by cases a; cases b; simp)

/-- **Satisfaction of a linear equation.** A $0/1$ assignment $\sigma$ (true read as $1$ and false
as $0$) satisfies $a_0 x_0 + \dots + a_{n-1} x_{n-1} = b$ when
$\sum_i a_i \sigma(x_i) = b$.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Section 3.1 as
numbered there. -/
def Holds (σ : Fin n → Bool) (L : LinEq n) : Prop :=
  ∑ i, L.coeff i * (if σ i then 1 else 0) = L.free

/-- **Size of a linear equation.** The size of $a_0 x_0 + \dots + a_{n-1} x_{n-1} = b$ is
$\sum_i |a_i| + |b|$: coefficients are written in unary.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Section 3.1 as
numbered there. -/
def size (L : LinEq n) : ℕ :=
  ∑ i, (L.coeff i).natAbs + L.free.natAbs

/-- **Sum of two linear equations.** $L_1 + L_2$ adds the coefficients and the free terms. -/
instance : Add (LinEq n) := ⟨fun L₁ L₂ => ⟨L₁.coeff + L₂.coeff, L₁.free + L₂.free⟩⟩

/-- **Difference of two linear equations.** $L_1 - L_2$ subtracts the coefficients and the free
terms. -/
instance : Sub (LinEq n) := ⟨fun L₁ L₂ => ⟨L₁.coeff - L₂.coeff, L₁.free - L₂.free⟩⟩

/-- **The equation $0 = k$.** The linear equation with linear form $0$ and free term $k$. -/
def zeroEq (k : ℤ) : LinEq n := ⟨0, k⟩

/-- **The equation $x_i = b$.** The linear equation with coefficient $1$ at $x_i$, $0$ elsewhere,
and free term $b$. -/
def var (i : Fin n) (b : ℤ) : LinEq n := ⟨fun j => if j = i then 1 else 0, b⟩

@[simp] theorem coeff_add (L₁ L₂ : LinEq n) : (L₁ + L₂).coeff = L₁.coeff + L₂.coeff := rfl

@[simp] theorem free_add (L₁ L₂ : LinEq n) : (L₁ + L₂).free = L₁.free + L₂.free := rfl

@[simp] theorem coeff_sub (L₁ L₂ : LinEq n) : (L₁ - L₂).coeff = L₁.coeff - L₂.coeff := rfl

@[simp] theorem free_sub (L₁ L₂ : LinEq n) : (L₁ - L₂).free = L₁.free - L₂.free := rfl

theorem Holds.add {σ : Fin n → Bool} {L₁ L₂ : LinEq n} (h₁ : L₁.Holds σ) (h₂ : L₂.Holds σ) :
    (L₁ + L₂).Holds σ := by
  unfold Holds at *
  change ∑ i, (L₁.coeff i + L₂.coeff i) * _ = L₁.free + L₂.free
  simp only [add_mul, Finset.sum_add_distrib, h₁, h₂]

theorem Holds.sub {σ : Fin n → Bool} {L₁ L₂ : LinEq n} (h₁ : L₁.Holds σ) (h₂ : L₂.Holds σ) :
    (L₁ - L₂).Holds σ := by
  unfold Holds at *
  change ∑ i, (L₁.coeff i - L₂.coeff i) * _ = L₁.free - L₂.free
  simp only [sub_mul, Finset.sum_sub_distrib, h₁, h₂]

theorem not_holds_zeroEq {σ : Fin n → Bool} {k : ℤ} (hk : k ≠ 0) :
    ¬ (zeroEq k : LinEq n).Holds σ := by
  intro h
  simp only [Holds, zeroEq, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
  exact hk h.symm

theorem holds_var_iff {σ : Fin n → Bool} {i : Fin n} {b : ℤ} :
    (var i b).Holds σ ↔ (if σ i then 1 else 0) = b := by
  simp only [Holds, var, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

end LinEq

/-- **Disjunction of linear equations.** A finite set of linear equations on the variables
$x_0, \dots, x_{n-1}$, read as their disjunction: duplicate equations are discarded, and the empty
disjunction stands for false.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Section 3.1 as
numbered there. -/
abbrev Disj (n : ℕ) := Finset (LinEq n)

namespace Disj

variable {n : ℕ}

/-- **Satisfaction of a disjunction.** A $0/1$ assignment satisfies a disjunction of linear
equations when it satisfies some equation of it; no assignment satisfies the empty disjunction.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Section 3.1 as
numbered there. -/
def Satisfied (σ : Fin n → Bool) (D : Disj n) : Prop :=
  ∃ L ∈ D, L.Holds σ

/-- **Size of a disjunction.** The total size of its linear equations.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Section 3.1 as
numbered there. -/
def size (D : Disj n) : ℕ :=
  ∑ L ∈ D, L.size

/-- **Boolean axiom.** For a variable $x_h$, the disjunction $(x_h = 0) \lor (x_h = 1)$.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Section 3.2 as
numbered there. -/
def boolAxiom (h : Fin n) : Disj n :=
  {LinEq.var h 0, LinEq.var h 1}

end Disj

/-- **Translation of a literal.** For a literal $(i, b)$ of a CNF clause with $i < n$, the
equation $x_i = 1$ when $b$ is true (the literal $x_i$) and $x_i = 0$ when $b$ is false (the
literal $\lnot x_i$); nothing for $i \ge n$. -/
def translateLiteral (n : ℕ) (l : ℕ × Bool) : Option (LinEq n) :=
  if h : l.1 < n then some (LinEq.var ⟨l.1, h⟩ (if l.2 then 1 else 0)) else none

/-- **Translation of a clause.** A clause $\bigvee_{i \in I} x_i \lor \bigvee_{j \in J} \lnot x_j$
on the variables $x_0, \dots, x_{n-1}$ is translated into the disjunction
$\bigvee_{i \in I} (x_i = 1) \lor \bigvee_{j \in J} (x_j = 0)$.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Section 3.1 as
numbered there. -/
def translateClause (n : ℕ) (C : CNFClause) : Disj n :=
  (C.filterMap (translateLiteral n)).toFinset

/-- **Translation of a CNF formula.** The collection of the translations of its clauses. -/
def translate (n : ℕ) (φ : CNF) : List (Disj n) :=
  φ.map (translateClause n)

/-- **Variables of a CNF formula below a bound.** Every literal of every clause of $\varphi$ has a
variable $x_i$ with $i < n$: $\varphi$ is a formula on the variables $x_0, \dots, x_{n-1}$. -/
def VarsBelow (φ : CNF) (n : ℕ) : Prop :=
  ∀ C ∈ φ, ∀ l ∈ C, l.1 < n

/-- **One R(lin) inference.** A disjunction $D$ follows in one step from a collection $K$ and the
earlier lines `earlier` of a proof when:
* $D$ is in $K$;
* or $D$ is a Boolean axiom $(x_h = 0) \lor (x_h = 1)$;
* or (resolution) $D = A \lor B \lor (L_1 + L_2)$ or $D = A \lor B \lor (L_1 - L_2)$ for
  disjunctions $A$, $B$ and linear equations $L_1$, $L_2$ with $A \lor L_1$ and $B \lor L_2$
  earlier lines;
* or (weakening) $D = A \lor L$ for an earlier line $A$ and any linear equation $L$;
* or (simplification) $A \lor (0 = k)$ is an earlier line for some $k \ne 0$ and $D = A$.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Definition 3.1
as numbered there. -/
inductive Step {n : ℕ} (K : List (Disj n)) (earlier : List (Disj n)) : Disj n → Prop
  /-- A disjunction of the collection `K`. -/
  | ax {D : Disj n} : D ∈ K → Step K earlier D
  /-- A Boolean axiom. -/
  | bool (h : Fin n) : Step K earlier (Disj.boolAxiom h)
  /-- Resolution by adding the two resolved equations. -/
  | resolveAdd {A B : Disj n} {L₁ L₂ : LinEq n} :
      insert L₁ A ∈ earlier → insert L₂ B ∈ earlier → Step K earlier (insert (L₁ + L₂) (A ∪ B))
  /-- Resolution by subtracting the second resolved equation from the first. -/
  | resolveSub {A B : Disj n} {L₁ L₂ : LinEq n} :
      insert L₁ A ∈ earlier → insert L₂ B ∈ earlier → Step K earlier (insert (L₁ - L₂) (A ∪ B))
  /-- Weakening by any linear equation. -/
  | weaken {A : Disj n} (L : LinEq n) : A ∈ earlier → Step K earlier (insert L A)
  /-- Simplification: removing `0 = k` for `k ≠ 0`. -/
  | simplify {A : Disj n} {k : ℤ} : k ≠ 0 → insert (LinEq.zeroEq k) A ∈ earlier → Step K earlier A

/-- **R(lin) proof sequence.** A sequence of disjunctions of linear equations each of which
follows in one step (`Step`) from the collection $K$ and the lines before it: the empty sequence,
and a proof sequence followed by one more such line.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Definition 3.1
as numbered there. -/
inductive IsProof {n : ℕ} (K : List (Disj n)) : List (Disj n) → Prop
  /-- The empty sequence. -/
  | nil : IsProof K []
  /-- A proof sequence followed by a line that follows from it in one step. -/
  | snoc {earlier : List (Disj n)} {D : Disj n} :
      IsProof K earlier → Step K earlier D → IsProof K (earlier ++ [D])

/-- **R(lin) proof.** An R(lin) proof of $D$ from a collection $K$ of disjunctions of linear
equations is a proof sequence $D_1, \dots, D_\ell$ from $K$ (`IsProof`) with $D_\ell = D$.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Definition 3.1
as numbered there. -/
def IsProofOf {n : ℕ} (K : List (Disj n)) (D : Disj n) (lines : List (Disj n)) : Prop :=
  IsProof K lines ∧ lines.getLast? = some D

/-- **R(lin) refutation.** An R(lin) refutation of a collection $K$ of disjunctions of linear
equations is an R(lin) proof of the empty disjunction from $K$.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Definition 3.1
as numbered there. -/
def IsRefutation {n : ℕ} (K : List (Disj n)) (lines : List (Disj n)) : Prop :=
  IsProofOf K ∅ lines

/-- **Size of an R(lin) proof.** The total size of its lines.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Definition 3.1
as numbered there. -/
def proofSize {n : ℕ} (lines : List (Disj n)) : ℕ :=
  (lines.map Disj.size).sum

/-- **R(lin) refutation of a CNF formula.** For a CNF formula $\varphi$ on the variables
$x_0, \dots, x_{n-1}$ (`VarsBelow`), an R(lin) refutation of the translations of its clauses.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Section 3.2 and
Proposition 1 as numbered there. -/
def IsCNFRefutation {n : ℕ} (φ : CNF) (lines : List (Disj n)) : Prop :=
  VarsBelow φ n ∧ IsRefutation (translate n φ) lines

variable {n : ℕ}

/-! ### Soundness -/

theorem Disj.satisfied_boolAxiom (σ : Fin n → Bool) (h : Fin n) :
    (Disj.boolAxiom h).Satisfied σ := by
  cases hσ : σ h
  · exact ⟨LinEq.var h 0, by simp [Disj.boolAxiom], LinEq.holds_var_iff.mpr (by simp [hσ])⟩
  · exact ⟨LinEq.var h 1, by simp [Disj.boolAxiom], LinEq.holds_var_iff.mpr (by simp [hσ])⟩

/-- **Soundness of an R(lin) inference.** If a $0/1$ assignment satisfies every disjunction of $K$
and every earlier line, it satisfies every disjunction that follows from them in one step. -/
theorem Step.satisfied {K earlier : List (Disj n)} {D : Disj n} {σ : Fin n → Bool}
    (h : Step K earlier D) (hK : ∀ E ∈ K, E.Satisfied σ) (hearlier : ∀ E ∈ earlier, E.Satisfied σ) :
    D.Satisfied σ := by
  cases h with
  | ax hD => exact hK _ hD
  | bool h => exact Disj.satisfied_boolAxiom σ h
  | resolveAdd h₁ h₂ =>
    obtain ⟨L, hL, hσL⟩ := hearlier _ h₁
    obtain ⟨M, hM, hσM⟩ := hearlier _ h₂
    rcases Finset.mem_insert.mp hL with rfl | hL
    · rcases Finset.mem_insert.mp hM with rfl | hM
      · exact ⟨_, Finset.mem_insert_self _ _, hσL.add hσM⟩
      · exact ⟨M, Finset.mem_insert_of_mem (Finset.mem_union_right _ hM), hσM⟩
    · exact ⟨L, Finset.mem_insert_of_mem (Finset.mem_union_left _ hL), hσL⟩
  | resolveSub h₁ h₂ =>
    obtain ⟨L, hL, hσL⟩ := hearlier _ h₁
    obtain ⟨M, hM, hσM⟩ := hearlier _ h₂
    rcases Finset.mem_insert.mp hL with rfl | hL
    · rcases Finset.mem_insert.mp hM with rfl | hM
      · exact ⟨_, Finset.mem_insert_self _ _, hσL.sub hσM⟩
      · exact ⟨M, Finset.mem_insert_of_mem (Finset.mem_union_right _ hM), hσM⟩
    · exact ⟨L, Finset.mem_insert_of_mem (Finset.mem_union_left _ hL), hσL⟩
  | weaken L hA =>
    obtain ⟨M, hM, hσM⟩ := hearlier _ hA
    exact ⟨M, Finset.mem_insert_of_mem hM, hσM⟩
  | simplify hk hA =>
    obtain ⟨M, hM, hσM⟩ := hearlier _ hA
    rcases Finset.mem_insert.mp hM with rfl | hM
    · exact absurd hσM (LinEq.not_holds_zeroEq hk)
    · exact ⟨M, hM, hσM⟩

/-- **Soundness of R(lin) proofs.** If a $0/1$ assignment satisfies every disjunction of $K$, it
satisfies every line of every R(lin) proof sequence from $K$.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), proof of
Proposition 1 as numbered there. -/
theorem IsProof.satisfied {K lines : List (Disj n)} {σ : Fin n → Bool} (h : IsProof K lines)
    (hK : ∀ E ∈ K, E.Satisfied σ) : ∀ E ∈ lines, E.Satisfied σ := by
  induction h with
  | nil => simp
  | snoc _ hstep ih =>
    intro E hE
    rcases List.mem_append.mp hE with hE | hE
    · exact ih E hE
    · rw [List.mem_singleton.mp hE]
      exact hstep.satisfied hK ih

theorem satisfied_translateClause {C : CNFClause} (hC : ∀ l ∈ C, l.1 < n) {σ : Fin n → Bool}
    (h : CNFClause.Satisfies (fun i => if hi : i < n then σ ⟨i, hi⟩ else false) C) :
    (translateClause n C).Satisfied σ := by
  obtain ⟨⟨i, b⟩, hl, hsat⟩ := h
  have hi : i < n := hC _ hl
  refine ⟨LinEq.var ⟨i, hi⟩ (if b then 1 else 0), ?_, LinEq.holds_var_iff.mpr ?_⟩
  · simp only [translateClause, List.mem_toFinset, List.mem_filterMap]
    exact ⟨(i, b), hl, by simp [translateLiteral, hi]⟩
  · simp only [CNFLiteral.satisfies_def, hi, dite_true] at hsat
    simp [hsat]

/-- **Soundness of R(lin) for CNF formulas.** If the translation of a CNF formula $\varphi$ has an
R(lin) refutation, then $\varphi$ is unsatisfiable.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Proposition 1
as numbered there. -/
theorem IsCNFRefutation.not_cnfSat {φ : CNF} {lines : List (Disj n)}
    (h : IsCNFRefutation φ lines) : ¬ CNFSat φ := by
  obtain ⟨hvars, hproof, hlast⟩ := h
  rintro ⟨v, hv⟩
  let σ : Fin n → Bool := fun x => v x.val
  have hK : ∀ E ∈ translate n φ, E.Satisfied σ := by
    intro E hE
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hE
    apply satisfied_translateClause (hvars C hC)
    obtain ⟨x, b, hxb, hvx⟩ := hv C hC
    have hx : x < n := hvars C hC (x, b) hxb
    refine ⟨(x, b), hxb, ?_⟩
    change (if hi : x < n then σ ⟨x, hi⟩ else false) = b
    simpa only [hx, ↓reduceDIte] using hvx
  obtain ⟨L, hL, -⟩ := hproof.satisfied hK ∅ (List.mem_of_getLast? hlast)
  simp at hL

/-! ### Completeness, by simulating resolution -/

theorem Step.mono {K earlier later : List (Disj n)} {D : Disj n} (h : Step K earlier D)
    (hsub : ∀ E ∈ earlier, E ∈ later) : Step K later D := by
  cases h with
  | ax hD => exact .ax hD
  | bool h => exact .bool h
  | resolveAdd h₁ h₂ => exact .resolveAdd (hsub _ h₁) (hsub _ h₂)
  | resolveSub h₁ h₂ => exact .resolveSub (hsub _ h₁) (hsub _ h₂)
  | weaken L hA => exact .weaken L (hsub _ hA)
  | simplify hk hA => exact .simplify hk (hsub _ hA)

theorem IsProof.append {K l₁ l₂ : List (Disj n)} (h₁ : IsProof K l₁) (h₂ : IsProof K l₂) :
    IsProof K (l₁ ++ l₂) := by
  induction h₂ with
  | nil => simpa using h₁
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact ih.snoc (hstep.mono fun E hE => List.mem_append_right _ hE)

theorem translateClause_append (C D : CNFClause) :
    translateClause n (C ++ D) = translateClause n C ∪ translateClause n D := by
  simp [translateClause, List.filterMap_append, List.toFinset_append]

theorem translateClause_eq_insert {C : CNFClause} {x : ℕ} {b : Bool} (hx : x < n)
    (hC : (x, b) ∈ C) :
    translateClause n C =
      insert (LinEq.var ⟨x, hx⟩ (if b then 1 else 0))
        (translateClause n (C.filter (· ≠ (x, b)))) := by
  ext L
  simp only [translateClause, List.mem_toFinset, List.mem_filterMap, Finset.mem_insert,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, hL⟩
    by_cases hlx : l = (x, b)
    · subst hlx
      left
      simpa [translateLiteral, hx, eq_comm] using hL
    · exact Or.inr ⟨l, ⟨hl, hlx⟩, hL⟩
  · rintro (rfl | ⟨l, ⟨hl, -⟩, hL⟩)
    · exact ⟨(x, b), hC, by simp [translateLiteral, hx]⟩
    · exact ⟨l, hl, hL⟩

theorem ResolutionDerivable.varsBelow {φ : CNF} (hvars : VarsBelow φ n) {C : CNFClause}
    (h : φ.ResolutionDerivable C) : ∀ l ∈ C, l.1 < n := by
  induction h with
  | ax hC => exact hvars _ hC
  | resolve x _ _ _ _ ihC ihD =>
    intro l hl
    rcases CNFClause.mem_resolvent.mp hl with ⟨hl, -⟩ | ⟨hl, -⟩
    · exact ihC l hl
    · exact ihD l hl

/-- **R(lin) simulates resolution.** Let $\varphi$ be a CNF formula on the variables
$x_0, \dots, x_{n-1}$ (`VarsBelow`). For every clause $C$ derivable by resolution from $\varphi$,
the translation of $C$ has an R(lin) proof from the translation of $\varphi$. Each resolution step
on a variable $x$ is simulated by subtracting $x = 0$ from $x = 1$ and simplifying $0 = 1$ away.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Claim 1 in the
proof of Proposition 1 as numbered there; the source's size bound is not stated here. -/
theorem exists_isProofOf_of_resolutionDerivable {φ : CNF} (hvars : VarsBelow φ n) {C : CNFClause}
    (h : φ.ResolutionDerivable C) :
    ∃ lines : List (Disj n), IsProofOf (translate n φ) (translateClause n C) lines := by
  induction h with
  | ax hC =>
    refine ⟨[translateClause n _], ?_, rfl⟩
    exact IsProof.nil.snoc (.ax (List.mem_map.mpr ⟨_, hC, rfl⟩))
  | @resolve C D x hCd hDd hxC hxD ihC ihD =>
    obtain ⟨lC, hlC, hlastC⟩ := ihC
    obtain ⟨lD, hlD, hlastD⟩ := ihD
    have hx : x < n := ResolutionDerivable.varsBelow hvars hCd _ hxC
    have hCeq := translateClause_eq_insert (n := n) hx hxC
    have hDeq := translateClause_eq_insert (n := n) hx hxD
    have hres : translateClause n (CNFClause.resolvent x C D) =
        translateClause n (C.filter (· ≠ (x, true))) ∪
          translateClause n (D.filter (· ≠ (x, false))) := by
      rw [CNFClause.resolvent, translateClause_append]
    generalize translateClause n (C.filter (· ≠ (x, true))) = A at hCeq hres
    generalize translateClause n (D.filter (· ≠ (x, false))) = B at hDeq hres
    have hsub : LinEq.var ⟨x, hx⟩ (if true then 1 else 0) -
        LinEq.var ⟨x, hx⟩ (if false then 1 else 0) = (LinEq.zeroEq 1 : LinEq n) :=
      LinEq.ext (funext fun j => by simp [LinEq.var, LinEq.zeroEq])
        (by simp [LinEq.var, LinEq.zeroEq])
    have hmemC : translateClause n C ∈ lC ++ lD :=
      List.mem_append_left _ (List.mem_of_getLast? hlastC)
    have hmemD : translateClause n D ∈ lC ++ lD :=
      List.mem_append_right _ (List.mem_of_getLast? hlastD)
    rw [hCeq] at hmemC
    rw [hDeq] at hmemD
    have h₁ : Step (translate n φ) (lC ++ lD) (insert (LinEq.zeroEq 1) (A ∪ B)) := by
      rw [← hsub]
      exact .resolveSub hmemC hmemD
    have h₂ : Step (translate n φ) (lC ++ lD ++ [insert (LinEq.zeroEq 1) (A ∪ B)]) (A ∪ B) :=
      .simplify one_ne_zero (List.mem_append_right _ (List.mem_singleton_self _))
    refine ⟨lC ++ lD ++ [insert (LinEq.zeroEq 1) (A ∪ B)] ++ [A ∪ B], ?_, by simp [hres]⟩
    exact ((hlC.append hlD).snoc h₁).snoc h₂

/-- **Soundness and completeness of R(lin) for CNF formulas.** A CNF formula $\varphi$ on the
variables $x_0, \dots, x_{n-1}$ (`VarsBelow`) is unsatisfiable exactly when the translation of its
clauses has an R(lin) refutation.

Source: R. Raz and I. Tzameret, *Resolution over linear equations and multilinear proofs*, Annals
of Pure and Applied Logic 155 (2008); read in arXiv:0708.1529v1 (10 August 2007), Proposition 1
as numbered there; that R(lin) proofs are checkable in polynomial time, which makes it a
Cook–Reckhow system, is not stated here. -/
theorem refutable_iff_not_cnfSat {φ : CNF} (hvars : VarsBelow φ n) :
    (∃ lines : List (Disj n), IsCNFRefutation φ lines) ↔ ¬ CNFSat φ := by
  refine ⟨fun ⟨_, h⟩ => h.not_cnfSat, fun h => ?_⟩
  obtain ⟨lines, hlines⟩ :=
    exists_isProofOf_of_resolutionDerivable hvars (CNF.resolutionDerivable_nil_of_not_cnfSat h)
  exact ⟨lines, hvars, by simpa [IsRefutation, translateClause] using hlines⟩

end Cslib.Logic.LegacyPL.RLin
