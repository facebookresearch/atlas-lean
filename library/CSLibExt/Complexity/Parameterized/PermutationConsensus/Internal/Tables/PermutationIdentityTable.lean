/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationTableCompose

@[expose] public section

/-! # Canonical identity table from a unary degree -/

namespace Cslib.Complexity.PermutationIdentityTable

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding
open PermutationOrbitMinimum (table unary)
open PermutationTableCompose (encodeRow encodeRow_cons encodeRow_length_le)

/- Preserved unary degree, clock, binary key, two work stacks, accumulator, and output. -/
inductive K | degree | clock | key | temp | value | acc | output
  deriving DecidableEq

instance : Fintype K := Fintype.ofList [.degree, .clock, .key, .temp, .value, .acc, .output]
  (by intro k; cases k <;> decide)

/- Enumerate canonical keys and emit their identity images. -/
inductive Lab | init | restore | loop | copyKey | restoreKey | emit | inc | back | clearKey
  | flush | done
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList
  [.init, .restore, .loop, .copyKey, .restoreKey, .emit, .inc, .back, .clearKey, .flush, .done]
  (by intro l; cases l <;> decide)

/- Finite Bool-stack program. The output stack is touched only by the final transfer. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .init => moveB .degree .temp some id .init .restore
  | .restore => splitB .temp .degree .clock some id id .restore .loop
  | .loop => .peek .clock (fun _ o => o.isSome) <| .branch id
      (.pop .clock (fun s _ => s) (.goto fun _ => .copyKey)) (.goto fun _ => .clearKey)
  | .copyKey => moveB .key .temp some id .copyKey .restoreKey
  | .restoreKey => splitB .temp .key .value some id id .restoreKey .emit
  | .emit => emitFrame .value .acc some id .emit .inc
  | .inc => ClosestBinarySucc.carry .key .temp .inc .back
  | .back => moveB .temp .key some id .back .loop
  | .clearKey => cleanS [K.key] .clearKey .flush
  | .flush => moveB .acc .output some id .flush .done
  | .done => .halt

/- Exact stack layout, with the accumulator in reverse order. -/
def st (degree clock key value acc out : List Bool) : K → List Bool
  | .degree => degree
  | .clock => clock
  | .key => key
  | .temp => []
  | .value => value
  | .acc => acc
  | .output => out

/- Only the degree and optional output suffix are present at the component boundary. -/
def boundary (n : ℕ) (out : List Bool) : K → List Bool := st (unary n) [] [] [] [] out

private theorem init_run (n : ℕ) (out : List Bool) (v : Bool) :
    RunLe prog (2 * n + 2) ⟨some .init, v, boundary n out⟩
      ⟨some .loop, false, st (unary n) (unary n) [] [] [] out⟩ := by
  let S := boundary n out
  have hr := ClosestValidityTools.copy_run (M := prog) (a := .degree) (b := .clock) (t := .temp)
    (first := .init) (second := .restore) (next := .loop) rfl rfl
    (by decide) (by decide) (by decide) S v rfl
  have he : update S .clock (S .degree ++ S .clock) = st (unary n) (unary n) [] [] [] out := by
    funext k
    cases k <;> simp [S, boundary, st]
  have hLen : (S .degree).length = n := List.length_replicate
  rwa [he, hLen] at hr

private theorem visit (n r a : ℕ) (acc out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (5 * a.size + 6)
      ⟨some .loop, v, st (unary n) (unary (r + 1)) (encodeNat a) [] acc out⟩
      ⟨some .loop, w, st (unary n) (unary r) (encodeNat (a + 1)) []
        ((delimit (encodeNat a)).reverse ++ acc) out⟩ := by
  let S := st (unary n) (unary r) (encodeNat a) [] acc out
  let T := st (unary n) (unary r) (encodeNat a) (encodeNat a) acc out
  let U := st (unary n) (unary r) (encodeNat a) [] ((delimit (encodeNat a)).reverse ++ acc) out
  have h₀ : Run prog 1 ⟨some .loop, v, st (unary n) (unary (r + 1)) (encodeNat a) [] acc out⟩
      ⟨some .copyKey, true, S⟩ := by
    apply Run.single
    simp only [prog, TM2.stepAux, S, st, List.replicate_succ, List.head?_cons,
      Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons]
    congr 1
    funext k
    cases k <;> rfl
  have h₁ := ClosestValidityTools.copy_run (M := prog) (a := .key) (b := .value) (t := .temp)
    (first := .copyKey) (second := .restoreKey) (next := .emit) rfl rfl
    (by decide) (by decide) (by decide) S true rfl
  have he : update S .value (S .key ++ S .value) = T := by
    funext k
    cases k <;> simp [S, T, st]
  have hLen : (S .key).length = a.size := length_encodeNat a
  rw [he, hLen] at h₁
  obtain ⟨W, h₂, hv, ha, hf⟩ := emitFrame_run (M := prog) (a := .value) (b := .acc)
    (d := some) (g := id) (self := .emit) (next := .inc) rfl (by decide) id (fun _ => rfl)
    (encodeNat a) [] false T rfl (by simp [T, st])
  have hu : W = U := by
    funext k
    cases k with
    | value => exact hv
    | acc => simpa [T, U, st] using ha
    | degree | clock | key | temp | output => exact hf _ (by decide) (by decide)
  rw [hu, length_encodeNat] at h₂
  obtain ⟨w, h₃⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := .key) (t := .temp)
    (self := .inc) (back := .back) (next := .loop) rfl rfl (by decide) U false rfl a rfl
  have hEnd : update U .key (encodeNat (a + 1)) =
      st (unary n) (unary r) (encodeNat (a + 1)) []
        ((delimit (encodeNat a)).reverse ++ acc) out := by
    funext k
    cases k <;> simp [U, st]
  rw [hEnd] at h₃
  exact ⟨w, ((((h₀.le le_rfl).trans h₁).trans (h₂.le le_rfl)).trans h₃).mono (by omega)⟩

private theorem finish (n a : ℕ) (acc out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (a.size + acc.length + 3)
      ⟨some .loop, v, st (unary n) [] (encodeNat a) [] acc out⟩
      ⟨some .done, w, boundary n (acc.reverse ++ out)⟩ := by
  let S := st (unary n) [] (encodeNat a) [] acc out
  let T := st (unary n) [] [] [] acc out
  have h₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some .clearKey, false, S⟩ := Run.single rfl
  have h₁ := ClosestValidityTools.clear_run (M := prog) (a := .key) (self := .clearKey)
    (next := .flush) rfl S false
  have he : update S .key [] = T := by
    funext k
    cases k <;> rfl
  have hLen : (S .key).length = a.size := length_encodeNat a
  rw [he, hLen] at h₁
  obtain ⟨w, h₂⟩ := ClosestValidityTools.move_run (M := prog) (a := .acc) (b := .output)
    (self := .flush) (next := .done) rfl (by decide) T false
  have hEnd : update (update T .acc []) .output ((T .acc).reverse ++ T .output) =
      boundary n (acc.reverse ++ out) := by
    funext k
    cases k <;> simp [T, boundary, st]
  rw [hEnd] at h₂
  exact ⟨w, (((h₀.le le_rfl).trans h₁).trans h₂).mono (by
    change 1 + (a.size + 1) + (acc.length + 1) ≤ _
    omega)⟩

def row (n : ℕ) : List (Fin n) := List.ofFn id

private theorem loop_run (n : ℕ) :
    ∀ (r a : ℕ) (acc out : List Bool) (v : Bool), a + r = n →
      ∃ w, RunLe prog (r * (5 * n + 6) + acc.length + (encodeRow ((row n).drop a)).length + n + 3)
        ⟨some .loop, v, st (unary n) (unary r) (encodeNat a) [] acc out⟩
        ⟨some .done, w, boundary n (acc.reverse ++ encodeRow ((row n).drop a) ++ out)⟩ := by
  intro r
  induction r with
  | zero =>
    intro a acc out v h
    have he : a = n := by omega
    subst a
    have hrow : (row n).drop n = [] := List.drop_eq_nil_of_le (by simp [row])
    obtain ⟨w, hr⟩ := finish n n acc out v
    have hs := BoundedBinaryCursor.size_le_of_le (show n ≤ n from le_rfl)
    refine ⟨w, ?_⟩
    simp only [hrow, PermutationTableCompose.encodeRow_nil, List.append_nil, Nat.zero_mul,
      Nat.zero_add, List.length_nil, Nat.add_zero]
    exact hr.mono (by omega)
  | succ r ih =>
    intro a acc out v h
    let i : Fin n := ⟨a, by omega⟩
    let front := delimit (encodeNat a)
    have hRow : (row n).drop a = i :: (row n).drop (a + 1) := by
      have hl : a < (row n).length := by simp [row]; omega
      unfold row at hl ⊢
      rw [List.drop_eq_getElem_cons hl, List.getElem_ofFn]
      rfl
    obtain ⟨w, h₁⟩ := visit n r a acc out v
    obtain ⟨u, h₂⟩ := ih (a + 1) (front.reverse ++ acc) out w (by omega)
    have he : (front.reverse ++ acc).reverse ++ encodeRow ((row n).drop (a + 1)) ++ out =
        acc.reverse ++ encodeRow ((row n).drop a) ++ out := by
      rw [hRow]
      simp [front, i, List.append_assoc]
    rw [he] at h₂
    have hs := BoundedBinaryCursor.size_le_of_le (show a ≤ n by omega)
    refine ⟨u, (h₁.trans h₂).mono ?_⟩
    simp only [hRow, encodeRow_cons, List.length_append, List.length_reverse,
      Nat.add_mul, Nat.one_mul, front, i]
    omega

/- Quadratic bound in the unary degree. -/
def time (n : ℕ) : ℕ := n * (5 * n + 6) + n * (2 * n + 1) + 3 * n + 5

/- Construct the canonical `List.ofFn` identity table from unary degree alone. The source
unary degree and output suffix are preserved; all working stacks are empty at return. -/
theorem run_append (n : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (time n) ⟨some .init, v, boundary n out⟩
      ⟨some .done, w, boundary n (table (Equiv.refl (Fin n)) ++ out)⟩ := by
  have hRow : encodeRow (row n) = table (Equiv.refl (Fin n)) := by
    simp [row, encodeRow, table, List.map_ofFn]
  have hBound := encodeRow_length_le (row n)
  rw [hRow, show (row n).length = n from List.length_ofFn] at hBound
  have h₁ := init_run n out v
  obtain ⟨w, h₂⟩ := loop_run n n 0 [] out false (Nat.zero_add _)
  simp only [List.drop_zero, hRow, List.reverse_nil, List.nil_append, List.length_nil,
    Nat.add_zero] at h₂
  exact ⟨w, (h₁.trans h₂).mono (by unfold time; omega)⟩

/- Empty-output specialization for a fresh identity table. -/
theorem run (n : ℕ) (v : Bool) :
    ∃ w, RunLe prog (time n) ⟨some .init, v, boundary n []⟩
      ⟨some .done, w, boundary n (table (Equiv.refl (Fin n)))⟩ := by
  simpa only [List.append_nil] using run_append n [] v

/- Frame-preserving embedded identity construction. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} (hm : Embeds E φ prog M)
    (n : ℕ) (out : List Bool) (v : Bool) (S : ∀ j, List (Γ j))
    (hS : Agree E (boundary n out) S) :
    ∃ w T, RunLe M (time n) ⟨some (φ .init), v, S⟩ ⟨some (φ .done), w, T⟩ ∧
      Agree E (boundary n (table (Equiv.refl (Fin n)) ++ out)) T ∧ Frame E S T := by
  obtain ⟨w, h⟩ := run_append n out v
  obtain ⟨T, hr, ha, hf⟩ := runLe_embed φ hm h hS
  exact ⟨w, T, hr, ha, hf⟩

end Cslib.Complexity.PermutationIdentityTable
