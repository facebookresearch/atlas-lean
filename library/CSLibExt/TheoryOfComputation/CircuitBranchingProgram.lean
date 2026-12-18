/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CSLibExt.Computability.Complexity.Classes
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small branching programs for bounded-fan-in circuits

Branching programs may query any input at any node, including querying an input repeatedly.
Their size is the number of query entries in their finite transition table; the two Boolean
exits are fixed labels rather than additional table entries.

This module proves `circuit_branching_program_size_bound`, the Williams–Shalunov simulation:
every nonempty well-formed fan-in-two circuit of size `s` over NOT, AND, OR and constants has an
equivalent branching program of size at most `2 ^ (k * sqrt s * (log s) ^ k)`, here with
`k = 300`.

## Proof outline

* *Straight-line programs.* A program is a list of steps over a finite state space `σ`, each a
  pure state update or a query of one input bit. Pure updates are free; a program with `q`
  queries compiles into a branching program with at most `q * |σ|` query entries.
* *Catalytic tree evaluation (Cook–Mertz).* For a binary tree whose nodes carry values in
  `ι → Bool`, three registers in `ι → 𝔽` for a prime field `𝔽` suffice: a node adds its value
  into its target register by scaling its children's registers by an interpolation point,
  recursively adding and later subtracting the children's values, and adding the
  Lagrange-weighted multilinear extension of the node function. The two non-target registers
  are restored to their initial contents for reuse. The number of queries is at most
  `(4m) ^ height` for `m = 2|ι| + 1` interpolation points.
* *Circuits as trees (Shalunov).* The gates are cut into blocks of `b = ⌊√s⌋ + 1` consecutive
  gates. A block's value is computed from a gather vector holding the values of the at most two
  outside predecessors of each of its gates and the input bit of each input gate, combined from
  the earlier blocks and from input queries by a balanced OR-tree. The tree height is
  `O(√s log s)`.
* *Counting.* This gives size `2 ^ O(√s (log s) ^ 2)` for `s ≥ 3`; circuits with at most two
  gates compute a constant or a literal, so they need at most one query entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CircuitBranchingProgramWanted

open Cslib.Complexity.Classes

/-- A finite deterministic acyclic branching program on `n` input bits, with Boolean exits.
Every edge to a query node decreases its index; inputs need not be read in any fixed order. -/
structure BranchingProgram (n : ℕ) where
  /-- Number of query entries in the full transition table. -/
  size : ℕ
  /-- Input bit queried at each entry. -/
  query : Fin size → Fin n
  /-- Successor selected by the queried bit: a Boolean exit or another query entry. -/
  next : Fin size → Bool → Bool ⊕ Fin size
  /-- Initial query entry or Boolean exit. -/
  start : Bool ⊕ Fin size
  /-- Query edges point strictly backwards in the table. -/
  acyclic : ∀ (v : Fin size) (b : Bool) (w : Fin size),
    next v b = Sum.inr w → w.val < v.val

/-- Follow at most `fuel` query edges from an entry or exit: return the label at an exit; at a
query, return false if fuel is zero, and otherwise read the selected input bit and follow its
successor with one less unit of fuel. -/
def BranchingProgram.evalFrom {n : ℕ} (P : BranchingProgram n) (assign : Fin n → Bool) :
    ℕ → Bool ⊕ Fin P.size → Bool
  | _, Sum.inl b => b
  | 0, Sum.inr _ => false
  | fuel + 1, Sum.inr v => P.evalFrom assign fuel (P.next v (assign (P.query v)))

/-- Evaluate a branching program from its initial entry on one assignment. -/
def BranchingProgram.eval {n : ℕ} (P : BranchingProgram n) (assign : Fin n → Bool) : Bool :=
  P.evalFrom assign P.size P.start

/-! ### Straight-line programs over a finite state space -/

private inductive Step (n : ℕ) (σ : Type) where
  | pure (f : σ → σ)
  | query (i : Fin n) (f : Bool → σ → σ)

private def Step.run {n : ℕ} {σ : Type} (assign : Fin n → Bool) : Step n σ → σ → σ
  | .pure f, x => f x
  | .query i f, x => f (assign i) x

private def Step.cost {n : ℕ} {σ : Type} : Step n σ → ℕ
  | .pure _ => 0
  | .query _ _ => 1

private def runSteps {n : ℕ} {σ : Type} (assign : Fin n → Bool) (L : List (Step n σ))
    (x : σ) : σ :=
  L.foldl (fun y st => st.run assign y) x

private def costSteps {n : ℕ} {σ : Type} (L : List (Step n σ)) : ℕ :=
  (L.map Step.cost).sum

private theorem runSteps_append {n : ℕ} {σ : Type} (assign : Fin n → Bool)
    (L L' : List (Step n σ)) (x : σ) :
    runSteps assign (L ++ L') x = runSteps assign L' (runSteps assign L x) := by
  simp [runSteps, List.foldl_append]

private theorem costSteps_append {n : ℕ} {σ : Type} (L L' : List (Step n σ)) :
    costSteps (L ++ L') = costSteps L + costSteps L' := by
  simp [costSteps]

private def emptyBP (n : ℕ) : BranchingProgram n where
  size := 0
  query := Fin.elim0
  next := Fin.elim0
  start := Sum.inl false
  acyclic := fun v => Fin.elim0 v

private abbrev extendBP {n : ℕ} (P : BranchingProgram n) (K : ℕ) (q : Fin K → Fin n)
    (nx : Fin K → Bool → Bool ⊕ Fin P.size) : BranchingProgram n where
  size := P.size + K
  query := Fin.addCases P.query q
  next := Fin.addCases (fun v b => Sum.map id (Fin.castAdd K) (P.next v b))
    (fun u b => Sum.map id (Fin.castAdd K) (nx u b))
  start := Sum.inl false
  acyclic := by
    intro v b w h
    induction v using Fin.addCases with
    | left v =>
      rw [Fin.addCases_left] at h
      cases hv : P.next v b with
      | inl c => rw [hv] at h; simp at h
      | inr w' =>
        rw [hv] at h
        simp only [Sum.map_inr, Sum.inr.injEq] at h
        subst h
        simpa using P.acyclic v b w' hv
    | right u =>
      rw [Fin.addCases_right] at h
      cases hv : nx u b with
      | inl c => rw [hv] at h; simp at h
      | inr w' =>
        rw [hv] at h
        simp only [Sum.map_inr, Sum.inr.injEq] at h
        subst h
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega

private theorem extendBP_evalFrom {n : ℕ} (P : BranchingProgram n) (K : ℕ) (q : Fin K → Fin n)
    (nx : Fin K → Bool → Bool ⊕ Fin P.size) (assign : Fin n → Bool) :
    ∀ (fuel : ℕ) (e : Bool ⊕ Fin P.size),
      (extendBP P K q nx).evalFrom assign fuel (Sum.map id (Fin.castAdd K) e) =
        P.evalFrom assign fuel e
  | fuel, Sum.inl b => by cases fuel <;> rfl
  | 0, Sum.inr v => rfl
  | fuel + 1, Sum.inr v => by
    change (extendBP P K q nx).evalFrom assign fuel ((extendBP P K q nx).next (Fin.castAdd K v)
      (assign ((extendBP P K q nx).query (Fin.castAdd K v)))) = _
    have h1 : (extendBP P K q nx).query (Fin.castAdd K v) = P.query v := by
      simp
    have h2 : ∀ b, (extendBP P K q nx).next (Fin.castAdd K v) b =
        Sum.map id (Fin.castAdd K) (P.next v b) := by
      intro b
      simp
    rw [h1, h2]
    exact extendBP_evalFrom P K q nx assign fuel _

private theorem evalFrom_withStart {n : ℕ} (P : BranchingProgram n) (s : Bool ⊕ Fin P.size)
    (assign : Fin n → Bool) :
    ∀ (fuel : ℕ) (e : Bool ⊕ Fin P.size),
      ({ P with start := s } : BranchingProgram n).evalFrom assign fuel e =
        P.evalFrom assign fuel e
  | _, Sum.inl b => by simp [BranchingProgram.evalFrom]
  | 0, Sum.inr v => by simp [BranchingProgram.evalFrom]
  | fuel + 1, Sum.inr v => by
    simp only [BranchingProgram.evalFrom]
    exact evalFrom_withStart P s assign fuel _

private theorem exists_entries_of_steps {n : ℕ} {σ : Type} [Fintype σ] (out : σ → Bool) :
    ∀ L : List (Step n σ), ∃ (P : BranchingProgram n) (entry : σ → Bool ⊕ Fin P.size),
      P.size ≤ costSteps L * Fintype.card σ ∧
      ∀ (assign : Fin n → Bool) (x : σ) (fuel : ℕ), P.size ≤ fuel →
        P.evalFrom assign fuel (entry x) = out (runSteps assign L x)
  | [] => ⟨emptyBP n, fun x => Sum.inl (out x), by simp [emptyBP, costSteps],
      fun _ x _ _ => by simp [BranchingProgram.evalFrom, runSteps]⟩
  | .pure f :: L => by
    obtain ⟨P, entry, hsize, heval⟩ := exists_entries_of_steps out L
    refine ⟨P, fun x => entry (f x), ?_, ?_⟩
    · simpa [costSteps, Step.cost] using hsize
    · intro assign x fuel hf
      simpa [runSteps, Step.run] using heval assign (f x) fuel hf
  | .query i f :: L => by
    obtain ⟨P, entry, hsize, heval⟩ := exists_entries_of_steps out L
    let e := Fintype.equivFin σ
    refine ⟨extendBP P (Fintype.card σ) (fun _ => i) (fun u b => entry (f b (e.symm u))),
      fun x => Sum.inr (Fin.natAdd P.size (e x)), ?_, ?_⟩
    · have : costSteps (Step.query i f :: L) = costSteps L + 1 := by
        simp [costSteps, Step.cost, Nat.add_comm]
      rw [this, Nat.add_mul, Nat.one_mul]
      change P.size + Fintype.card σ ≤ _
      omega
    · intro assign x fuel hf
      have hc : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨x⟩
      change P.size + Fintype.card σ ≤ fuel at hf
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [BranchingProgram.evalFrom, Fin.addCases_right, Equiv.symm_apply_apply]
      refine (extendBP_evalFrom P _ _ _ assign fuel _).trans ?_
      rw [heval assign _ fuel (by omega)]
      simp [runSteps, Step.run]

private theorem exists_bp_of_steps {n : ℕ} {σ : Type} [Fintype σ] (out : σ → Bool)
    (L : List (Step n σ)) (x0 : σ) :
    ∃ P : BranchingProgram n, P.size ≤ costSteps L * Fintype.card σ ∧
      ∀ assign : Fin n → Bool, P.eval assign = out (runSteps assign L x0) := by
  obtain ⟨P, entry, hsize, heval⟩ := exists_entries_of_steps out L
  refine ⟨{ P with start := entry x0 }, hsize, fun assign => ?_⟩
  unfold BranchingProgram.eval
  rw [evalFrom_withStart]
  exact heval assign x0 _ le_rfl

/-! ### Catalytic tree evaluation -/

private inductive TE (n : ℕ) (ι : Type) where
  | const (v : ι → Bool)
  | leaf (i : Fin n) (g : Bool → ι → Bool)
  | node (f : (ι → Bool) → (ι → Bool) → ι → Bool) (l r : TE n ι)

private def TE.val {n : ℕ} {ι : Type} (assign : Fin n → Bool) : TE n ι → ι → Bool
  | .const v => v
  | .leaf i g => g (assign i)
  | .node f l r => f (l.val assign) (r.val assign)

private def TE.height {n : ℕ} {ι : Type} : TE n ι → ℕ
  | .const _ => 0
  | .leaf _ _ => 0
  | .node _ l r => max l.height r.height + 1

section CookMertz

private def emb {F : Type} [Field F] {ι : Type} (v : ι → Bool) : ι → F :=
  fun c => if v c then 1 else 0

private def lit {F : Type} [Field F] (b : Bool) (y : F) : F := if b then y else 1 - y

private def chi {F : Type} [Field F] {ι : Type} [Fintype ι] (a : ι → Bool) (y : ι → F) : F :=
  ∏ c, lit (a c) (y c)

private def ext {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → (ι → Bool) → ι → Bool) (y₁ y₂ : ι → F) : ι → F :=
  fun κ => ∑ a₁ : ι → Bool, ∑ a₂ : ι → Bool,
    (if f a₁ a₂ κ then (1 : F) else 0) * (chi a₁ y₁ * chi a₂ y₂)

private theorem chi_emb {F : Type} [Field F] {ι : Type} [Fintype ι] (a x : ι → Bool) :
    chi a (emb x : ι → F) = if a = x then 1 else 0 := by
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun c _ => ?_
    cases h : a c <;> simp [lit, emb, h]
  · obtain ⟨c, hc⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    cases h1 : a c <;> cases h2 : x c <;> simp_all [lit, emb]

private theorem ext_emb {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → (ι → Bool) → ι → Bool) (x₁ x₂ : ι → Bool) :
    ext f (emb x₁) (emb x₂) = (emb (f x₁ x₂) : ι → F) := by
  funext κ
  simp only [ext, chi_emb]
  rw [Finset.sum_eq_single x₁ (fun a _ ha => by simp [ha]) (by simp),
    Finset.sum_eq_single x₂ (fun a _ ha => by simp [ha]) (by simp)]
  simp [emb]

private noncomputable def plit {F : Type} [Field F] (b : Bool) (q : Polynomial F) :
    Polynomial F :=
  if b then q else 1 - q

private noncomputable def linePoly {F : Type} [Field F] {ι : Type} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → (ι → Bool) → ι → Bool) (τ₁ τ₂ x₁ x₂ : ι → F) (κ : ι) :
    Polynomial F :=
  ∑ a₁ : ι → Bool, ∑ a₂ : ι → Bool,
    Polynomial.C (if f a₁ a₂ κ then (1 : F) else 0) *
      ((∏ c, plit (a₁ c) (Polynomial.C (τ₁ c) * Polynomial.X + Polynomial.C (x₁ c))) *
        ∏ c, plit (a₂ c) (Polynomial.C (τ₂ c) * Polynomial.X + Polynomial.C (x₂ c)))

private theorem eval_plit {F : Type} [Field F] (b : Bool) (a d z : F) :
    (plit b (Polynomial.C a * Polynomial.X + Polynomial.C d)).eval z = lit b (z * a + d) := by
  cases b <;> simp [plit, lit] <;> ring

private theorem eval_linePoly {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → (ι → Bool) → ι → Bool) (τ₁ τ₂ x₁ x₂ : ι → F)
    (κ : ι) (z : F) :
    (linePoly f τ₁ τ₂ x₁ x₂ κ).eval z = ext f (z • τ₁ + x₁) (z • τ₂ + x₂) κ := by
  simp only [linePoly, ext, chi, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, eval_plit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private theorem natDegree_plit {F : Type} [Field F] (b : Bool) (a d : F) :
    (plit b (Polynomial.C a * Polynomial.X + Polynomial.C d)).natDegree ≤ 1 := by
  cases b
  · simp only [plit, Bool.false_eq_true, ↓reduceIte]
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_one]
    exact max_le (Nat.zero_le _) Polynomial.natDegree_linear_le
  · simp only [plit, ↓reduceIte]
    exact Polynomial.natDegree_linear_le

private theorem natDegree_prod_plit {F : Type} [Field F] {ι : Type} [Fintype ι]
    (a : ι → Bool) (τ x : ι → F) :
    (∏ c, plit (a c) (Polynomial.C (τ c) * Polynomial.X + Polynomial.C (x c))).natDegree ≤
      Fintype.card ι := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ c, (plit (a c) (Polynomial.C (τ c) * Polynomial.X + Polynomial.C (x c))).natDegree
      ≤ ∑ _c : ι, 1 := Finset.sum_le_sum fun c _ => natDegree_plit _ _ _
    _ = Fintype.card ι := by simp

private theorem natDegree_linePoly {F : Type} [Field F] {ι : Type} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → (ι → Bool) → ι → Bool)
    (τ₁ τ₂ x₁ x₂ : ι → F) (κ : ι) :
    (linePoly f τ₁ τ₂ x₁ x₂ κ).natDegree ≤ 2 * Fintype.card ι := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a₁ _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a₂ _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 := natDegree_prod_plit a₁ τ₁ x₁
  have h2 := natDegree_prod_plit a₂ τ₂ x₂
  omega

private def addTo {F : Type} [Field F] {ι : Type} (t : Fin 3) (w : ι → F) (R : Fin 3 → ι → F) :
    Fin 3 → ι → F :=
  Function.update R t (R t + w)

private def scl {F : Type} [Field F] {ι : Type} (t : Fin 3) (a : F) (R : Fin 3 → ι → F) :
    Fin 3 → ι → F :=
  Function.update R t (a • R t)

private def gen {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ}
    (α coef : Fin m → F) :
    TE n ι → Fin 3 → F → List (Step n (Fin 3 → ι → F))
  | .const v, t, c => [.pure (addTo t (c • emb v))]
  | .leaf i g, t, c => [.query i (fun b R => addTo t (c • emb (g b)) R)]
  | .node f l r, t, c => (List.finRange m).flatMap fun j =>
      [.pure (fun R => scl (t + 2) (α j) (scl (t + 1) (α j) R))] ++
      gen α coef l (t + 1) 1 ++ gen α coef r (t + 2) 1 ++
      [.pure (fun R => addTo t ((c * coef j) • ext f (R (t + 1)) (R (t + 2))) R)] ++
      gen α coef r (t + 2) (-1) ++ gen α coef l (t + 1) (-1) ++
      [.pure (fun R => scl (t + 2) (α j)⁻¹ (scl (t + 1) (α j)⁻¹ R))]

private theorem runSteps_pure {n : ℕ} {σ : Type} (assign : Fin n → Bool) (f : σ → σ) (x : σ) :
    runSteps assign [.pure f] x = f x := rfl

private theorem fin3_ne (t : Fin 3) : t + 1 ≠ t ∧ t + 2 ≠ t ∧ t + 1 ≠ t + 2 := by
  fin_cases t <;> decide

private theorem addTo_addTo {F : Type} [Field F] {ι : Type} (t : Fin 3) (a b : ι → F)
    (R : Fin 3 → ι → F) :
    addTo t a (addTo t b R) = addTo t (b + a) R := by
  funext k
  by_cases hk : k = t
  · subst hk
    simp [addTo, add_assoc]
  · simp [addTo, hk]

private theorem addTo_apply_ne {F : Type} [Field F] {ι : Type} {t k : Fin 3} (h : k ≠ t)
    (a : ι → F) (R : Fin 3 → ι → F) :
    addTo t a R k = R k := by
  simp [addTo, h]

private theorem block_run {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (α coef : Fin m → F) (assign : Fin n → Bool)
    (f : (ι → Bool) → (ι → Bool) → ι → Bool) (l r : TE n ι) (t : Fin 3) (c : F) (j : Fin m)
    (hα : α j ≠ 0)
    (hl : ∀ (t : Fin 3) (c : F) (R : Fin 3 → ι → F),
      runSteps assign (gen α coef l t c) R = addTo t (c • emb (l.val assign)) R)
    (hr : ∀ (t : Fin 3) (c : F) (R : Fin 3 → ι → F),
      runSteps assign (gen α coef r t c) R = addTo t (c • emb (r.val assign)) R)
    (R : Fin 3 → ι → F) :
    runSteps assign
      ([.pure (fun R => scl (t + 2) (α j) (scl (t + 1) (α j) R))] ++
        gen α coef l (t + 1) 1 ++ gen α coef r (t + 2) 1 ++
        [.pure (fun R => addTo t ((c * coef j) • ext f (R (t + 1)) (R (t + 2))) R)] ++
        gen α coef r (t + 2) (-1) ++ gen α coef l (t + 1) (-1) ++
        [.pure (fun R => scl (t + 2) (α j)⁻¹ (scl (t + 1) (α j)⁻¹ R))]) R =
      addTo t ((c * coef j) • ext f (α j • R (t + 1) + emb (l.val assign))
        (α j • R (t + 2) + emb (r.val assign))) R := by
  obtain ⟨h1, h2, h3⟩ := fin3_ne t
  simp only [runSteps_append, runSteps_pure, hl, hr]
  funext k
  by_cases hk1 : k = t + 1
  · subst hk1
    simp [addTo, scl, h1, h2, h3, h3.symm, inv_smul_smul₀ hα]
  · by_cases hk2 : k = t + 2
    · subst hk2
      simp [addTo, scl, h1, h2, h3, h3.symm, inv_smul_smul₀ hα]
    · by_cases hk : k = t
      · subst hk
        simp [addTo, scl, h1, h2, h3, h3.symm, h1.symm, h2.symm]
      · simp [addTo, scl, hk, hk1, hk2]

private theorem blocks_run {F : Type} [Field F] {ι : Type} {n m : ℕ} (assign : Fin n → Bool)
    (t u w : Fin 3) (hu : u ≠ t)
    (hw : w ≠ t) (B : Fin m → List (Step n (Fin 3 → ι → F)))
    (W : Fin m → (ι → F) → (ι → F) → ι → F)
    (hB : ∀ j R, runSteps assign (B j) R = addTo t (W j (R u) (R w)) R) :
    ∀ (J : List (Fin m)) (R : Fin 3 → ι → F),
      runSteps assign (J.flatMap B) R = addTo t ((J.map fun j => W j (R u) (R w)).sum) R
  | [], R => by
    funext k
    simp [runSteps, addTo]
  | j :: J, R => by
    rw [List.flatMap_cons, runSteps_append, hB, blocks_run assign t u w hu hw B W hB J,
      addTo_apply_ne hu, addTo_apply_ne hw, addTo_addTo]
    simp

private theorem run_gen {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (α coef : Fin m → F) (hα : ∀ j, α j ≠ 0)
    (hlag : ∀ P : Polynomial F, P.natDegree ≤ 2 * Fintype.card ι →
      ∑ j, coef j * P.eval (α j) = P.eval 0)
    (assign : Fin n → Bool) :
    ∀ (T : TE n ι) (t : Fin 3) (c : F) (R : Fin 3 → ι → F),
      runSteps assign (gen α coef T t c) R = addTo t (c • emb (T.val assign)) R
  | .const v, t, c, R => rfl
  | .leaf i g, t, c, R => rfl
  | .node f l r, t, c, R => by
    obtain ⟨h1, h2, _⟩ := fin3_ne t
    have hl := run_gen α coef hα hlag assign l
    have hr := run_gen α coef hα hlag assign r
    simp only [gen]
    rw [blocks_run assign t (t + 1) (t + 2) h1 h2 _
      (fun j y₁ y₂ => (c * coef j) • ext f (α j • y₁ + emb (l.val assign))
        (α j • y₂ + emb (r.val assign)))
      (fun j R => block_run α coef assign f l r t c j (hα j) hl hr R)]
    congr 1
    funext κ
    rw [← Fin.sum_univ_def]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TE.val]
    have hp := hlag (linePoly f (R (t + 1)) (R (t + 2)) (emb (l.val assign))
      (emb (r.val assign)) κ) (natDegree_linePoly _ _ _ _ _ _)
    simp only [eval_linePoly, zero_smul, zero_add, ext_emb] at hp
    rw [← hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

end CookMertz

private theorem costSteps_flatMap {n : ℕ} {σ β : Type} (B : β → List (Step n σ)) :
    ∀ J : List β, costSteps (J.flatMap B) = (J.map fun j => costSteps (B j)).sum
  | [] => rfl
  | j :: J => by
    rw [List.flatMap_cons, costSteps_append, costSteps_flatMap B J]
    simp

private theorem costSteps_pure {n : ℕ} {σ : Type} (f : σ → σ) :
    costSteps [(Step.pure f : Step n σ)] = 0 := rfl

private theorem cost_gen {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (hm : 0 < m) (α coef : Fin m → F) :
    ∀ (T : TE n ι) (t : Fin 3) (c : F), costSteps (gen α coef T t c) ≤ (4 * m) ^ T.height
  | .const _, _, _ => by simp [gen, costSteps, Step.cost]
  | .leaf _ _, _, _ => by simp [gen, costSteps, Step.cost, TE.height]
  | .node f l r, t, c => by
    have hl : ∀ t c, costSteps (gen α coef l t c) ≤ (4 * m) ^ max l.height r.height :=
      fun t c => (cost_gen hm α coef l t c).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hr : ∀ t c, costSteps (gen α coef r t c) ≤ (4 * m) ^ max l.height r.height :=
      fun t c => (cost_gen hm α coef r t c).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    simp only [gen, TE.height]
    rw [costSteps_flatMap]
    refine (List.sum_le_length_nsmul _ (4 * (4 * m) ^ max l.height r.height) ?_).trans ?_
    · intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      simp only [costSteps_append, costSteps_pure]
      have := hl (t + 1) 1
      have := hl (t + 1) (-1)
      have := hr (t + 2) 1
      have := hr (t + 2) (-1)
      omega
    · rw [List.length_map, List.length_finRange, smul_eq_mul, pow_succ]
      apply le_of_eq
      ring

private theorem lagrange_coef {F : Type} [Field F] {m : ℕ} (α : Fin m → F)
    (hα : Function.Injective α) (P : Polynomial F) (hP : P.natDegree < m) :
    ∑ j, (Lagrange.basis Finset.univ α j).eval 0 * P.eval (α j) = P.eval 0 := by
  have hdeg : P.degree < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hP)
  conv_rhs => rw [Lagrange.eq_interpolate (s := Finset.univ) (v := α) hα.injOn hdeg]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-! ### Circuits as tree evaluation instances -/

private def stepC {n : ℕ} (σ : Fin n → Bool) (vs : List Bool) (g : ACGate n) : List Bool :=
  vs ++ [gateValue vs σ g]

private def varOf {n : ℕ} : ACGate n → Option (Fin n)
  | .var m => some m
  | _ => none

private theorem length_foldl_stepC {n : ℕ} (σ : Fin n → Bool) :
    ∀ (L : List (ACGate n)) (vs : List Bool),
      (L.foldl (stepC σ) vs).length = vs.length + L.length
  | [], _ => rfl
  | g :: L, vs => by
    rw [List.foldl_cons, length_foldl_stepC σ L]
    simp [stepC]
    omega

private theorem getD_foldl_stepC {n : ℕ} (σ : Fin n → Bool) :
    ∀ (L : List (ACGate n)) (vs : List Bool) (a : ℕ), a < vs.length →
      (L.foldl (stepC σ) vs).getD a false = vs.getD a false
  | [], _, _, _ => rfl
  | g :: L, vs, a, ha => by
    rw [List.foldl_cons, getD_foldl_stepC σ L _ a (by simp [stepC]; omega), stepC,
      List.getD_append _ _ _ _ ha]

private theorem gateValue_congr {n : ℕ} (vs vs' : List Bool) (σ σ' : Fin n → Bool)
    (g : ACGate n) (h : ∀ a ∈ gateInputs g, vs.getD a false = vs'.getD a false)
    (hv : ∀ m, g = .var m → σ m = σ' m) : gateValue vs σ g = gateValue vs' σ' g := by
  cases g with
  | var m => exact hv m rfl
  | const b => rfl
  | notGate a =>
    simp only [gateValue]
    rw [h a (by simp [gateInputs])]
  | andGate l =>
    simp only [gateValue]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun a ha => by rw [h a (by simpa [gateInputs] using ha)]
  | orGate l =>
    simp only [gateValue]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun a =>
      and_congr_right fun ha => by rw [h a (by simpa [gateInputs] using ha)]
  | modGate k l =>
    simp only [gateValue]
    rw [List.filter_congr fun a ha => h a (by simpa [gateInputs] using ha)]

private theorem foldl_agree {n : ℕ} (σ σ' : Fin n → Bool) :
    ∀ (L : List (ACGate n)) (vs vs' : List Bool), vs.length = vs'.length →
      (∀ (j : ℕ) (hj : j < L.length), ∀ a ∈ gateInputs L[j],
        a < vs.length + j ∧ (a < vs.length → vs.getD a false = vs'.getD a false)) →
      (∀ (j : ℕ) (hj : j < L.length) (m : Fin n), L[j] = .var m → σ m = σ' m) →
      ∀ p, vs.length ≤ p →
        (L.foldl (stepC σ) vs).getD p false = (L.foldl (stepC σ') vs').getD p false
  | [], vs, vs', hlen, _, _, p, hp => by
    rw [List.foldl_nil, List.foldl_nil, List.getD_eq_default _ _ hp,
      List.getD_eq_default _ _ (hlen ▸ hp)]
  | g :: L, vs, vs', hlen, href, hvar, p, hp => by
    have hx : gateValue vs σ g = gateValue vs' σ' g :=
      gateValue_congr vs vs' σ σ' g
        (fun a ha => (href 0 (by simp) a ha).2 (by simpa using (href 0 (by simp) a ha).1))
        (fun m hm => hvar 0 (by simp) m hm)
    simp only [List.foldl_cons]
    rcases Nat.eq_or_lt_of_le hp with rfl | hp'
    · rw [getD_foldl_stepC σ L _ _ (by simp [stepC]),
        getD_foldl_stepC σ' L _ _ (by simp [stepC]; omega)]
      simp [stepC, hlen, hx]
    · refine foldl_agree σ σ' L _ _ (by simp [stepC, hlen]) ?_ ?_ p (by simp [stepC]; omega)
      · intro j hj a ha
        have h := href (j + 1) (by simp; omega) a (by simpa using ha)
        refine ⟨by simp [stepC]; omega, fun ha' => ?_⟩
        rcases Nat.lt_or_ge a vs.length with h1 | h1
        · simp only [stepC]
          rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ (hlen ▸ h1)]
          exact h.2 h1
        · have h2 : a = vs.length := by simp [stepC] at ha'; omega
          subst h2
          simp [stepC, hlen, hx]
      · intro j hj m hm
        exact hvar (j + 1) (by simp; omega) m (by simpa using hm)

private def gateAt {n : ℕ} (C : List (ACGate n)) (p : ℕ) : ACGate n := C.getD p (.const false)

private def argOpt {n : ℕ} (C : List (ACGate n)) (p : ℕ) (e : Fin 3) : Option ℕ :=
  (gateInputs (gateAt C p))[e.val]?

private def cval {n : ℕ} (C : List (ACGate n)) (σ : Fin n → Bool) (p : ℕ) : Bool :=
  (circuitEval C σ).getD p false

private def gTruth {n : ℕ} (C : List (ACGate n)) (b : ℕ) (σ : Fin n → Bool) (i : ℕ) :
    Fin b × Fin 3 → Bool := fun c =>
  if c.2.val < 2 then
    (argOpt C (i * b + c.1) c.2).any fun a => decide (a < i * b) && cval C σ a
  else (varOf (gateAt C (i * b + c.1))).any σ

private def blkTruth {n : ℕ} (C : List (ACGate n)) (b : ℕ) (σ : Fin n → Bool) (i : ℕ) :
    Fin b × Fin 3 → Bool := fun c =>
  decide (c.2.val = 0) && cval C σ (i * b + c.1)

private def fakeVal {n : ℕ} (C : List (ACGate n)) (b i : ℕ) (G : Fin b × Fin 3 → Bool)
    (a : ℕ) : Bool :=
  (List.finRange b).any fun k =>
    (argOpt C (i * b + k) 0 == some a && G (k, 0)) ||
      (argOpt C (i * b + k) 1 == some a && G (k, 1))

private def fakeAssign {n : ℕ} (C : List (ACGate n)) (b i : ℕ) (G : Fin b × Fin 3 → Bool)
    (m : Fin n) : Bool :=
  (List.finRange b).any fun k => varOf (gateAt C (i * b + k)) == some m && G (k, 2)

private def blockFun {n : ℕ} (C : List (ACGate n)) (b i : ℕ) (G _ : Fin b × Fin 3 → Bool) :
    Fin b × Fin 3 → Bool := fun c =>
  decide (c.2.val = 0) &&
    (((C.drop (i * b)).take b).foldl (stepC (fakeAssign C b i G))
      (List.ofFn fun a : Fin (i * b) => fakeVal C b i G a)).getD (i * b + c.1) false

private def projFun {n : ℕ} (C : List (ACGate n)) (b : ℕ) (hb : 0 < b) (i j : ℕ)
    (x _ : Fin b × Fin 3 → Bool) : Fin b × Fin 3 → Bool := fun c =>
  decide (c.2.val < 2) && (argOpt C (i * b + c.1) c.2).any fun a =>
    decide (j * b ≤ a ∧ a < j * b + b ∧ a < i * b) && x (⟨(a - j * b) % b, Nat.mod_lt _ hb⟩, 0)

private def zeroT {n : ℕ} {ι : Type} : TE n ι := .const fun _ => false

private def inpLeaf {n : ℕ} (C : List (ACGate n)) (b i k : ℕ) : TE n (Fin b × Fin 3) :=
  match varOf (gateAt C (i * b + k)) with
  | some m => .leaf m fun bit c => decide (c.1.val = k) && decide (c.2.val = 2) && bit
  | none => zeroT

private def orTree {n : ℕ} {ι : Type} : ℕ → List (TE n ι) → TE n ι
  | 0, [] => zeroT
  | 0, t :: _ => t
  | d + 1, l =>
    .node (fun x y c => x c || y c) (orTree d (l.take (2 ^ d))) (orTree d (l.drop (2 ^ d)))

private def mkBlk {n : ℕ} (C : List (ACGate n)) (b : ℕ) (hb : 0 < b) (d i : ℕ)
    (rec : ℕ → TE n (Fin b × Fin 3)) : TE n (Fin b × Fin 3) :=
  .node (blockFun C b i)
    (orTree d (((List.range i).map fun j => TE.node (projFun C b hb i j) (rec j) zeroT) ++
      (List.range b).map (inpLeaf C b i))) zeroT

private def blkAux {n : ℕ} (C : List (ACGate n)) (b : ℕ) (hb : 0 < b) (d : ℕ) :
    ℕ → ℕ → TE n (Fin b × Fin 3)
  | 0, _ => zeroT
  | t + 1, i => mkBlk C b hb d i (blkAux C b hb d t)

private theorem orTree_val {n : ℕ} {ι : Type} (σ : Fin n → Bool) :
    ∀ (d : ℕ) (l : List (TE n ι)), l.length ≤ 2 ^ d →
      ∀ c, (orTree d l).val σ c = l.any fun T => T.val σ c
  | 0, [], _, c => rfl
  | 0, [t], _, c => by simp [orTree]
  | 0, _ :: _ :: _, h, _ => by simp at h
  | d + 1, l, h, c => by
    simp only [orTree, TE.val]
    rw [orTree_val σ d _ (by simp), orTree_val σ d _ (by simp [pow_succ] at h ⊢; omega),
      ← List.any_append, List.take_append_drop]

private theorem orTree_height {n : ℕ} {ι : Type} :
    ∀ (d : ℕ) (l : List (TE n ι)) (M : ℕ), (∀ T ∈ l, T.height ≤ M) →
      (orTree d l).height ≤ d + M
  | 0, [], _, _ => by simp [orTree, zeroT, TE.height]
  | 0, t :: _, M, h => by simpa [orTree] using h t (by simp)
  | d + 1, l, M, h => by
    simp only [orTree, TE.height]
    have h1 := orTree_height d (l.take (2 ^ d)) M fun T hT => h T (List.mem_of_mem_take hT)
    have h2 := orTree_height d (l.drop (2 ^ d)) M fun T hT => h T (List.mem_of_mem_drop hT)
    omega

private theorem length_circuitEval' {n : ℕ} (C : List (ACGate n)) (σ : Fin n → Bool) :
    (circuitEval C σ).length = C.length := by
  change (C.foldl (stepC σ) []).length = C.length
  simpa using length_foldl_stepC σ C []

private theorem circuitEval_split {n : ℕ} (C : List (ACGate n)) (σ : Fin n → Bool) (q : ℕ) :
    circuitEval C σ = (C.drop q).foldl (stepC σ) (circuitEval (C.take q) σ) := by
  conv_lhs => rw [← List.take_append_drop q C]
  unfold circuitEval
  rw [List.foldl_append]
  rfl

private theorem cval_take {n : ℕ} (C : List (ACGate n)) (σ : Fin n → Bool) {p q : ℕ}
    (hpq : p < q) : (circuitEval (C.take q) σ).getD p false = cval C σ p := by
  by_cases hp : p < (circuitEval (C.take q) σ).length
  · rw [cval, circuitEval_split C σ q, getD_foldl_stepC _ _ _ _ hp]
  · rw [length_circuitEval', List.length_take] at hp
    rw [cval, List.getD_eq_default _ _ (by rw [length_circuitEval', List.length_take]; omega),
      List.getD_eq_default _ _ (by rw [length_circuitEval']; omega)]

private theorem getLast_circuitEval {n : ℕ} (C : List (ACGate n)) (σ : Fin n → Bool)
    (hC : C ≠ []) : (circuitEval C σ).getLast? = some (cval C σ (C.length - 1)) := by
  have hpos : 0 < C.length := List.length_pos_iff.mpr hC
  rw [List.getLast?_eq_getElem?, length_circuitEval', cval, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_circuitEval']; omega), Option.getD_some]

private theorem fanin_mem {l : List ℕ} {a : ℕ} (hl : l.length ≤ 2) (ha : a ∈ l) :
    l[0]? = some a ∨ l[1]? = some a := by
  match l, hl, ha with
  | [x], _, ha =>
    left
    simp at ha
    simp [ha]
  | [x, y], _, ha =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp
  | _ :: _ :: _ :: _, hl, _ => simp at hl

private theorem fanin_of {n : ℕ} {C : List (ACGate n)} (h : IsFanInLeTwo C) :
    ∀ g ∈ C, (gateInputs g).length ≤ 2 := by
  intro g hg
  have := h g hg
  cases g <;> simp_all [gateInputs]

private theorem gateAt_eq {n : ℕ} (C : List (ACGate n)) {p : ℕ} (hp : p < C.length) :
    gateAt C p = C[p] := by
  unfold gateAt
  exact List.getD_eq_getElem _ _ hp

private theorem fakeVal_eq {n : ℕ} (C : List (ACGate n)) (hfan : IsFanInLeTwo C) (b : ℕ)
    (σ : Fin n → Bool) (i a : ℕ) (ha : a < i * b) (j : ℕ) (hj : j < b)
    (hjs : i * b + j < C.length) (hmem : a ∈ gateInputs (gateAt C (i * b + j))) :
    fakeVal C b i (gTruth C b σ i) a = cval C σ a := by
  rw [Bool.eq_iff_iff, fakeVal, List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : a < i * b ∧ cval C σ a = true := by simpa [gTruth, h1] using h2
      exact h3.2
    · have h3 : a < i * b ∧ cval C σ a = true := by simpa [gTruth, h1] using h2
      exact h3.2
  · intro hv
    refine ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩
    have hl : (gateInputs (gateAt C (i * b + j))).length ≤ 2 := by
      rw [gateAt_eq C hjs]
      exact fanin_of hfan _ (List.getElem_mem _)
    rcases fanin_mem hl hmem with h | h
    · have h' : argOpt C (i * b + j) 0 = some a := h
      simp [gTruth, h', ha, hv]
    · have h' : argOpt C (i * b + j) 1 = some a := h
      simp [gTruth, h', ha, hv]

private theorem fakeAssign_eq {n : ℕ} (C : List (ACGate n)) (b : ℕ) (σ : Fin n → Bool)
    (i : ℕ) (m : Fin n) (j : ℕ) (hj : j < b) (hvar : gateAt C (i * b + j) = .var m) :
    fakeAssign C b i (gTruth C b σ i) m = σ m := by
  rw [Bool.eq_iff_iff, fakeAssign, List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨h1, h2⟩ := hk
    simpa [gTruth, h1] using h2
  · intro hv
    refine ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩
    simp [gTruth, hvar, varOf, hv]

private theorem blockFun_correct {n : ℕ} (C : List (ACGate n)) (hwf : WellFormedCircuit C)
    (hfan : IsFanInLeTwo C) (b : ℕ) (σ : Fin n → Bool) (i : ℕ) (hib : i * b ≤ C.length)
    (z : Fin b × Fin 3 → Bool) :
    blockFun C b i (gTruth C b σ i) z = blkTruth C b σ i := by
  funext c
  simp only [blockFun, blkTruth]
  congr 1
  have hlen : (circuitEval (C.take (i * b)) σ).length = i * b := by
    rw [length_circuitEval', List.length_take]
    omega
  have key := foldl_agree σ (fakeAssign C b i (gTruth C b σ i)) ((C.drop (i * b)).take b)
    (circuitEval (C.take (i * b)) σ) (List.ofFn fun a : Fin (i * b) => fakeVal C b i
      (gTruth C b σ i) a) (by rw [hlen, List.length_ofFn]) ?_ ?_ (i * b + c.1)
      (by rw [hlen]; omega)
  · have hsplit : List.foldl (stepC σ) (circuitEval (C.take (i * b)) σ)
        ((C.drop (i * b)).take b) = circuitEval (C.take (i * b + b)) σ := by
      unfold circuitEval
      rw [List.take_add, List.foldl_append]
      rfl
    rw [← key, hsplit, cval_take C σ (by omega)]
  · intro j hj a ha
    simp only [List.length_take, List.length_drop] at hj
    have hjs : i * b + j < C.length := by omega
    have hget : ((C.drop (i * b)).take b)[j]'(by simp; omega) = C[i * b + j] := by
      simp [List.getElem_take, List.getElem_drop]
    rw [hget] at ha
    have hlt := hwf (i * b + j) hjs a ha
    refine ⟨by rw [hlen]; exact hlt, fun ha' => ?_⟩
    rw [hlen] at ha'
    rw [cval_take C σ ha', List.getD_eq_getElem _ _ (by simpa using ha'), List.getElem_ofFn]
    exact (fakeVal_eq C hfan b σ i a ha' j (by omega) hjs (by rw [gateAt_eq C hjs]; exact ha)).symm
  · intro j hj m hm
    simp only [List.length_take, List.length_drop] at hj
    have hjs : i * b + j < C.length := by omega
    have hget : ((C.drop (i * b)).take b)[j]'(by simp; omega) = C[i * b + j] := by
      simp [List.getElem_take, List.getElem_drop]
    rw [hget] at hm
    exact (fakeAssign_eq C b σ i m j (by omega) (by rw [gateAt_eq C hjs]; exact hm)).symm

private theorem inpLeaf_val {n : ℕ} (C : List (ACGate n)) (b : ℕ) (σ : Fin n → Bool)
    (i k : ℕ) (c : Fin b × Fin 3) :
    (inpLeaf C b i k).val σ c =
      (decide (c.1.val = k) && decide (c.2.val = 2) && (varOf (gateAt C (i * b + k))).any σ) := by
  unfold inpLeaf
  cases varOf (gateAt C (i * b + k)) <;> simp [TE.val, zeroT]

private theorem inpLeaf_height {n : ℕ} (C : List (ACGate n)) (b i k : ℕ) :
    (inpLeaf C b i k).height = 0 := by
  unfold inpLeaf
  cases varOf (gateAt C (i * b + k)) <;> rfl

private theorem gather_val {n : ℕ} (C : List (ACGate n)) (b : ℕ) (hb : 0 < b)
    (σ : Fin n → Bool) (i : ℕ) (rec : ℕ → TE n (Fin b × Fin 3))
    (hrec : ∀ j < i, (rec j).val σ = blkTruth C b σ j) (c : Fin b × Fin 3) :
    (((List.range i).map fun j => TE.node (projFun C b hb i j) (rec j) zeroT) ++
      (List.range b).map (inpLeaf C b i)).any (fun T => T.val σ c) = gTruth C b σ i c := by
  obtain ⟨k, e⟩ := c
  rw [List.any_append, Bool.eq_iff_iff, Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  simp only [List.mem_map, List.mem_range, exists_exists_and_eq_and, inpLeaf_val, TE.val]
  by_cases he : e.val < 2
  · have hne : e.val ≠ 2 := by omega
    simp only [gTruth, he, ite_true, hne, decide_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, and_false, exists_false, or_false]
    cases ha : argOpt C (i * b + k) e with
    | none => simp [projFun, ha]
    | some a =>
      simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, hval⟩
        rw [hrec j hj] at hval
        simp only [projFun, ha, Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
          blkTruth] at hval
        obtain ⟨_, ⟨⟨h1, h2, h3⟩, _, hv⟩⟩ := hval
        refine ⟨h3, ?_⟩
        rwa [Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' h1] at hv
      · rintro ⟨h3, hv⟩
        refine ⟨a / b, (Nat.div_lt_iff_lt_mul hb).mpr h3, ?_⟩
        rw [hrec _ ((Nat.div_lt_iff_lt_mul hb).mpr h3)]
        have h1 : a / b * b ≤ a := Nat.div_mul_le_self a b
        have h2 : a < a / b * b + b := Nat.lt_div_mul_add hb
        simp only [projFun, ha, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, blkTruth]
        refine ⟨he, ⟨h1, h2, h3⟩, by simp, ?_⟩
        rwa [Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' h1]
  · have he2 : e.val = 2 := by omega
    have hp : ∀ j x y, projFun C b hb i j x y (k, e) = false := by
      intro j x y
      simp [projFun, he]
    rw [show gTruth C b σ i (k, e) = (varOf (gateAt C (i * b + k))).any σ by simp [gTruth, he]]
    simp only [hp, Bool.false_eq_true, and_false, exists_false, false_or, he2,
      Bool.and_eq_true, decide_eq_true_eq, and_true]
    constructor
    · rintro ⟨k', _, rfl, hv⟩
      exact hv
    · intro hv
      exact ⟨k.val, k.isLt, rfl, hv⟩

private theorem blkAux_val {n : ℕ} (C : List (ACGate n)) (hwf : WellFormedCircuit C)
    (hfan : IsFanInLeTwo C) (b : ℕ) (hb : 0 < b) (d : ℕ) (hd : C.length + b ≤ 2 ^ d)
    (σ : Fin n → Bool) :
    ∀ (t i : ℕ), i < t → i * b ≤ C.length →
      (blkAux C b hb d t i).val σ = blkTruth C b σ i
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | t + 1, i, hi, hib => by
    simp only [blkAux, mkBlk, TE.val]
    have hG : (orTree d (((List.range i).map fun j =>
        TE.node (projFun C b hb i j) (blkAux C b hb d t j) zeroT) ++
        (List.range b).map (inpLeaf C b i))).val σ = gTruth C b σ i := by
      funext c
      have hi' : i ≤ i * b := Nat.le_mul_of_pos_right i hb
      rw [orTree_val σ d _ (by simp; omega) c]
      exact gather_val C b hb σ i _ (fun j hj => blkAux_val C hwf hfan b hb d hd σ t j
        (by omega) ((Nat.mul_le_mul_right b hj.le).trans hib)) c
    rw [hG]
    exact blockFun_correct C hwf hfan b σ i hib _

private theorem blkAux_height {n : ℕ} (C : List (ACGate n)) (b : ℕ) (hb : 0 < b) (d : ℕ) :
    ∀ (t i : ℕ), (blkAux C b hb d t i).height ≤ (i + 1) * (d + 2)
  | 0, _ => by simp [blkAux, zeroT, TE.height]
  | t + 1, i => by
    simp only [blkAux, mkBlk, TE.height]
    have h := orTree_height d (((List.range i).map fun j =>
        TE.node (projFun C b hb i j) (blkAux C b hb d t j) zeroT) ++
        (List.range b).map (inpLeaf C b i)) (i * (d + 2) + 1) (by
      intro T hT
      rcases List.mem_append.mp hT with hT | hT
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hT
        have hj' : j + 1 ≤ i := List.mem_range.mp hj
        have := blkAux_height C b hb d t j
        have : (j + 1) * (d + 2) ≤ i * (d + 2) := Nat.mul_le_mul_right _ hj'
        simp only [TE.height, zeroT]
        omega
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hT
        rw [inpLeaf_height]
        omega)
    simp only [zeroT, TE.height] at h ⊢
    rw [Nat.add_mul]
    omega

/-! ### Assembling the branching program -/

private def expo (s : ℕ) : ℕ :=
  (Nat.log 2 s + 6) * ((Nat.sqrt s + 1) * (Nat.log 2 s + 4)) +
    (Nat.log 2 s + 5) * ((Nat.sqrt s + 1) * 9)

private theorem main_bp {n : ℕ} (C : List (ACGate n)) (hwf : WellFormedCircuit C)
    (hfan : IsFanInLeTwo C) (hs : 3 ≤ C.length) :
    ∃ P : BranchingProgram n, P.size ≤ 2 ^ expo C.length ∧
      ∀ assign, (circuitEval C assign).getLast? = some (P.eval assign) := by
  set s := C.length with hsdef
  set b := Nat.sqrt s + 1 with hbdef
  have hb : 0 < b := Nat.succ_pos _
  set l2 := Nat.log 2 s with hl2
  have hX : s < 2 ^ (l2 + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  have hbs : b ≤ s := Nat.sqrt_lt_self (by omega)
  have hsq : s < b * b := Nat.lt_succ_sqrt s
  have hpow1 : 2 ^ (l2 + 1) = 2 * 2 ^ l2 := by ring
  have hpow2 : 2 ^ (l2 + 2) = 4 * 2 ^ l2 := by ring
  have hpow5 : 2 ^ (l2 + 5) = 32 * 2 ^ l2 := by ring
  have hpow6 : 2 ^ (l2 + 6) = 64 * 2 ^ l2 := by ring
  have hr : (s - 1) / b < b := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  have hd : C.length + b ≤ 2 ^ (l2 + 2) := by omega
  set m := 2 * Fintype.card (Fin b × Fin 3) + 1 with hmdef
  have hm : m = 6 * b + 1 := by simp [hmdef, Fintype.card_prod]; ring
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have : Fact p.Prime := ⟨hp⟩
  let α : Fin m → ZMod p := fun j => ((j.val + 1 : ℕ) : ZMod p)
  have hαval : ∀ j : Fin m, (α j).val = j.val + 1 := fun j =>
    ZMod.val_natCast_of_lt (by omega)
  have hαinj : Function.Injective α := fun j j' h => Fin.ext (by
    have := congrArg ZMod.val h
    rw [hαval, hαval] at this
    omega)
  have hα0 : ∀ j, α j ≠ 0 := fun j h => by
    have := hαval j
    rw [h, ZMod.val_zero] at this
    omega
  let coef : Fin m → ZMod p := fun j => (Lagrange.basis Finset.univ α j).eval 0
  have hlag : ∀ P : Polynomial (ZMod p), P.natDegree ≤ 2 * Fintype.card (Fin b × Fin 3) →
      ∑ j, coef j * P.eval (α j) = P.eval 0 := fun P hP =>
    lagrange_coef α hαinj P (by omega)
  set r := (s - 1) / b with hrdef
  set T := blkAux C b hb (l2 + 2) (r + 1) r with hTdef
  let κ0 : Fin b × Fin 3 := (⟨(s - 1) % b, Nat.mod_lt _ hb⟩, 0)
  let out : (Fin 3 → Fin b × Fin 3 → ZMod p) → Bool := fun R => decide (R 0 κ0 = 1)
  obtain ⟨P, hsize, heval⟩ := exists_bp_of_steps out (gen α coef T 0 1) 0
  refine ⟨P, ?_, fun assign => ?_⟩
  · have hcost := cost_gen (by omega : 0 < m) α coef T 0 1
    have hheight : T.height ≤ b * (l2 + 4) :=
      (blkAux_height C b hb (l2 + 2) (r + 1) r).trans (Nat.mul_le_mul (by omega) le_rfl)
    have hcard : Fintype.card (Fin 3 → Fin b × Fin 3 → ZMod p) = p ^ (b * 9) := by
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      rw [← pow_mul]
      ring_nf
    have h4m : 4 * m ≤ 2 ^ (l2 + 6) := by omega
    have hpb : p ≤ 2 ^ (l2 + 5) := by omega
    calc P.size ≤ costSteps (gen α coef T 0 1) * Fintype.card (Fin 3 → Fin b × Fin 3 → ZMod p) :=
          hsize
      _ ≤ (4 * m) ^ T.height * p ^ (b * 9) := by
          rw [hcard]
          exact Nat.mul_le_mul_right _ hcost
      _ ≤ (2 ^ (l2 + 6)) ^ (b * (l2 + 4)) * (2 ^ (l2 + 5)) ^ (b * 9) :=
          Nat.mul_le_mul ((Nat.pow_le_pow_right (by omega) hheight).trans
            (Nat.pow_le_pow_left h4m _)) (Nat.pow_le_pow_left hpb _)
      _ = 2 ^ expo s := by
          rw [← pow_mul, ← pow_mul, ← pow_add, expo]
  · have hrb : r * b ≤ s := (Nat.div_mul_le_self (s - 1) b).trans (Nat.sub_le s 1)
    have hT : T.val assign = blkTruth C b assign r :=
      blkAux_val C hwf hfan b hb (l2 + 2) hd assign (r + 1) r (by omega) hrb
    rw [heval, run_gen α coef hα0 hlag assign T 0 1 0,
      getLast_circuitEval C assign (List.ne_nil_of_length_pos (by omega))]
    have hidx : r * b + (s - 1) % b = s - 1 := Nat.div_add_mod' (s - 1) b
    simp only [out, addTo, Function.update_self, Pi.zero_apply, zero_add, one_smul, emb, hT,
      blkTruth, κ0, hidx]
    cases cval C assign (s - 1) <;> simp

private def IsLit {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  (∃ c : Bool, ∀ a, f a = c) ∨ ∃ (i : Fin n) (pos : Bool), ∀ a, f a = (a i == pos)

private def constBP (n : ℕ) (c : Bool) : BranchingProgram n where
  size := 0
  query := Fin.elim0
  next := Fin.elim0
  start := .inl c
  acyclic := fun v => Fin.elim0 v

private def varBP {n : ℕ} (i : Fin n) (pos : Bool) : BranchingProgram n where
  size := 1
  query := fun _ => i
  next := fun _ x => .inl (x == pos)
  start := .inr 0
  acyclic := fun _ _ _ h => by simp at h

private theorem lit_bp {n : ℕ} {f : (Fin n → Bool) → Bool} (h : IsLit f) :
    ∃ P : BranchingProgram n, P.size ≤ 1 ∧ ∀ a, P.eval a = f a := by
  rcases h with ⟨c, hc⟩ | ⟨i, pos, hc⟩
  · refine ⟨constBP n c, Nat.zero_le _, fun a => ?_⟩
    simp [constBP, BranchingProgram.eval, BranchingProgram.evalFrom, hc]
  · refine ⟨varBP i pos, le_rfl, fun a => ?_⟩
    simp [varBP, BranchingProgram.eval, BranchingProgram.evalFrom, hc]

private theorem lit_comp {n : ℕ} {f : (Fin n → Bool) → Bool} (h : IsLit f) (φ : Bool → Bool) :
    IsLit fun a => φ (f a) := by
  rcases h with ⟨c, hc⟩ | ⟨i, pos, hc⟩
  · exact Or.inl ⟨φ c, fun a => by simp only [hc]⟩
  · cases hT : φ true <;> cases hF : φ false
    · exact Or.inl ⟨false, fun a => by simp only [hc]; cases a i == pos <;> simp [hT, hF]⟩
    · refine Or.inr ⟨i, !pos, fun a => ?_⟩
      simp only [hc]
      cases a i <;> cases pos <;> simp [hT, hF]
    · refine Or.inr ⟨i, pos, fun a => ?_⟩
      simp only [hc]
      cases a i <;> cases pos <;> simp [hT, hF]
    · exact Or.inl ⟨true, fun a => by simp only [hc]; cases a i == pos <;> simp [hT, hF]⟩

private theorem gateValue_indep {n : ℕ} (vs : List Bool) (σ σ' : Fin n → Bool) (g : ACGate n)
    (h : ∀ i, g ≠ .var i) : gateValue vs σ g = gateValue vs σ' g := by
  cases g with
  | var i => exact absurd rfl (h i)
  | _ => rfl

private theorem lit_gate {n : ℕ} (vs : List Bool) (g : ACGate n) :
    IsLit fun a => gateValue vs a g := by
  by_cases hv : ∃ i, g = .var i
  · obtain ⟨i, rfl⟩ := hv
    exact Or.inr ⟨i, true, fun a => by simp [gateValue]⟩
  · exact Or.inl ⟨gateValue vs (fun _ => false) g, fun a =>
      gateValue_indep vs a _ g fun i h => hv ⟨i, h⟩⟩

private theorem small_bp {n : ℕ} (C : List (ACGate n)) (hs : C.length < 3) (hC : C ≠ []) :
    ∃ P : BranchingProgram n, P.size ≤ 1 ∧
      ∀ assign, (circuitEval C assign).getLast? = some (P.eval assign) := by
  match C, hs, hC with
  | [g₀], _, _ =>
    obtain ⟨P, hP, hc⟩ := lit_bp (lit_gate [] g₀)
    exact ⟨P, hP, fun a => by rw [hc]; rfl⟩
  | [g₀, g₁], _, _ =>
    have hlit : IsLit fun a => gateValue [gateValue [] a g₀] a g₁ := by
      by_cases hv : ∃ i, g₁ = .var i
      · obtain ⟨i, rfl⟩ := hv
        exact Or.inr ⟨i, true, fun a => by simp [gateValue]⟩
      · have heq : (fun a => gateValue [gateValue [] a g₀] a g₁) =
            fun a => gateValue [gateValue [] a g₀] (fun _ => false) g₁ :=
          funext fun a => gateValue_indep _ _ _ g₁ fun i h => hv ⟨i, h⟩
        rw [heq]
        exact lit_comp (lit_gate [] g₀) fun x => gateValue [x] (fun _ => false) g₁
    obtain ⟨P, hP, hc⟩ := lit_bp hlit
    exact ⟨P, hP, fun a => by rw [hc]; rfl⟩
  | _ :: _ :: _ :: _, hs, _ =>
    simp only [List.length_cons] at hs
    omega

private theorem real_bound (s : ℕ) (hs : 3 ≤ s) :
    (expo s : ℝ) ≤ 300 * Real.sqrt s * Real.log s ^ 300 := by
  have hs1 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hℓ : 1 ≤ Real.log s := by
    have he : Real.exp 1 ≤ s := Real.exp_one_lt_d9.le.trans (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log s := Real.log_le_log (Real.exp_pos 1) he
  have hl2 : (Nat.log 2 s : ℝ) ≤ 2 * Real.log s := by
    have h1 : (2 : ℝ) ^ Nat.log 2 s ≤ s := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (Nat.log 2 s : ℝ) * Real.log 2 ≤ Real.log s := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h1
    have h3 := Real.log_two_gt_d9
    nlinarith [(Nat.cast_nonneg (Nat.log 2 s) : (0 : ℝ) ≤ Nat.log 2 s)]
  have hsq : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by linarith)
  have hb : (Nat.sqrt s : ℝ) + 1 ≤ 2 * Real.sqrt s := by
    have := Real.nat_sqrt_le_real_sqrt (a := s)
    linarith
  have hpow : Real.log s ^ 2 ≤ Real.log s ^ 300 := pow_le_pow_right₀ hℓ (by norm_num)
  unfold expo
  push_cast
  have hL0 : (0 : ℝ) ≤ Nat.log 2 s := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ Nat.sqrt s + 1 := by positivity
  have e1 : ((Nat.log 2 s : ℝ) + 6) * (((Nat.sqrt s : ℝ) + 1) * ((Nat.log 2 s : ℝ) + 4)) ≤
      (8 * Real.log s) * ((2 * Real.sqrt s) * (6 * Real.log s)) :=
    mul_le_mul (by linarith) (mul_le_mul hb (by linarith) (by linarith) (by linarith))
      (by positivity) (by linarith)
  have e2 : ((Nat.log 2 s : ℝ) + 5) * (((Nat.sqrt s : ℝ) + 1) * 9) ≤
      (7 * Real.log s) * ((2 * Real.sqrt s) * 9) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have e3 : Real.sqrt s * Real.log s ≤ Real.sqrt s * Real.log s ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have e4 : Real.sqrt s * Real.log s ^ 2 ≤ Real.sqrt s * Real.log s ^ 300 :=
    mul_le_mul_of_nonneg_left hpow (by linarith)
  nlinarith [e1, e2, e3, e4]

/-- **Williams–Shalunov circuit simulation.** There is a universal integer `k ≥ 1` such that
every nonempty well-formed circuit of size `s ≥ n` on `n` inputs over NOT, AND, OR and Boolean
constants, with fan-in at most two, has a single equivalent branching program of size at most
`2 ^ (k * sqrt s * (log s) ^ k)`. Circuit size counts all listed gates, including input and
constant gates; the last gate is the designated output. The logarithm is the natural logarithm.

Program size counts all query entries, with the two fixed Boolean exits represented as labels.
No lower-size cutoff or regularized logarithm is used. `IsModFree` restricts the gate basis to
NOT, AND, OR and Boolean constants. Correctness means agreement with the last gate on every input
assignment.

Source: Ryan Williams, "Simulating Time With Square-Root Space", STOC (2025),
arXiv:2502.17779, ECCC TR25-017; Yakov Shalunov, "Improved Bounds on the Space Complexity of
Circuit Evaluation", CCC (2026), arXiv:2504.20950. -/
public theorem circuit_branching_program_size_bound :
    ∃ k : ℕ, 1 ≤ k ∧
      ∀ (n s : ℕ) (C : List (ACGate n)),
        n ≤ s → C.length = s → C ≠ [] →
        WellFormedCircuit C → IsModFree C → IsFanInLeTwo C →
        ∃ P : BranchingProgram n,
          (P.size : ℝ) ≤ Real.rpow 2 ((k : ℝ) * Real.sqrt (s : ℝ) *
            (Real.log (s : ℝ)) ^ k) ∧
          ∀ assign : Fin n → Bool,
            (circuitEval C assign).getLast? = some (P.eval assign) := by
  refine ⟨300, by norm_num, fun n s C _ hlen hne hwf _ hfan => ?_⟩
  subst hlen
  rcases Nat.lt_or_ge C.length 3 with hs | hs
  · obtain ⟨P, hP, hc⟩ := small_bp C hs hne
    refine ⟨P, ?_, hc⟩
    have hlog : 0 ≤ Real.log C.length :=
      Real.log_nonneg (by exact_mod_cast List.length_pos_iff.mpr hne)
    have hx : 0 ≤ ((300 : ℕ) : ℝ) * Real.sqrt C.length * Real.log C.length ^ 300 := by
      positivity
    calc (P.size : ℝ) ≤ 1 := by exact_mod_cast hP
      _ ≤ _ := Real.one_le_rpow (by norm_num) hx
  · obtain ⟨P, hP, hc⟩ := main_bp C hwf hfan hs
    refine ⟨P, ?_, hc⟩
    have hE := real_bound C.length hs
    calc (P.size : ℝ) ≤ (2 : ℝ) ^ expo C.length := by exact_mod_cast hP
      _ = Real.rpow 2 (expo C.length : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hE)

end Cslib.CircuitBranchingProgramWanted
