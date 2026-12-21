/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.SparsePermutationEntry
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Sparse permutation extension as a homogeneous Bool-stack machine -/

namespace Cslib.Complexity.SparsePermutationExtension

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding PermutationTableInverse
open PermutationOrbitMinimum (table unary)
open PermutationTableCompose (encodeRow encodeRow_cons encodeRow_length_le)

/- The reusable slot and label tables live inside the single-entry component. -/
inductive K | ambientDegree | clock | temp | acc | output | entry (i : SparsePermutationEntry.K)
  deriving DecidableEq, Fintype

/- Outer enumeration, framed emission, and final cleanup. -/
inductive Lab | init | restore | loop | entry (l : SparsePermutationEntry.Lab) | emit | inc
  | incBack | clearKey | flush | done | bad
  deriving DecidableEq, Fintype

/- The current binary ambient label. -/
abbrev query : K := .entry SparsePermutationEntry.query

/- The current binary image, consumed by emission. -/
abbrev value : K := .entry SparsePermutationEntry.value

def entryEmb : SEmb (fun _ : SparsePermutationEntry.K => Bool) (fun _ : K => Bool) where
  e := .entry
  inj _ _ h := K.entry.inj h
  ι _ := Equiv.refl Bool

def entryLabel : SparsePermutationEntry.Lab → Lab
  | .done => .emit
  | .bad => .bad
  | l => .entry l

/- Enumerate all ambient labels, emit their exact images, and reverse once. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .init => moveB .ambientDegree .temp some id .init .restore
  | .restore => splitB .temp .ambientDegree .clock some id id .restore .loop
  | .loop => .peek .clock (fun _ o => o.isSome) <| .branch id
      (.pop .clock (fun s _ => s) (.goto fun _ => .entry (.find .copy)))
      (.goto fun _ => .clearKey)
  | .entry l => mapS entryEmb entryLabel (SparsePermutationEntry.prog l)
  | .emit => emitFrame value .acc some id .emit .inc
  | .inc => ClosestBinarySucc.carry query .temp .inc .incBack
  | .incBack => moveB .temp query some id .incBack .loop
  | .clearKey => cleanS [query] .clearKey .flush
  | .flush => moveB .acc .output some id .flush .done
  | .done | .bad => .halt

private theorem embeds_entry : Embeds entryEmb entryLabel SparsePermutationEntry.prog prog := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | find | fuel | fuelBack | cursor | clear | lookup | miss | copyQuery | restoreQuery =>
    exact .inl rfl

/- Exact raw layout, with the framed accumulator reversed. -/
def st (a labels slots degree clock key image acc out : List Bool) : K → List Bool
  | .ambientDegree => degree
  | .clock => clock
  | .temp => []
  | .acc => acc
  | .output => out
  | .entry j => SparsePermutationEntry.st a labels slots key image [] [] j

/- Preserved input tables and unary sizes, optional output suffix, and empty scratch. -/
def boundary {k m : ℕ} (a : Equiv.Perm (Fin k)) (ι : Fin k ↪ Fin m) (out : List Bool) :
    K → List Bool :=
  st (table a) (FindPosition.injectionTable ι) (unary k) (unary m) [] [] [] [] out

private theorem update_query (a l k m r q y acc out x : List Bool) :
    update (st a l k m r q y acc out) query x = st a l k m r x y acc out := by
  funext j
  cases j with
  | ambientDegree | clock | temp | acc | output => rfl
  | entry j => cases j with
    | slots | tableA | index | temp | cursor | lookup => rfl
    | find j => cases j with
      | source | scan | position | temp => rfl
      | order j => cases j with
        | temp => rfl
        | word s | work s => cases s <;> rfl

private theorem init_run {k m : ℕ} (a : Equiv.Perm (Fin k)) (ι : Fin k ↪ Fin m) (out : List Bool)
    (v : Bool) :
    RunLe prog (2 * m + 2) ⟨some .init, v, boundary a ι out⟩
      ⟨some .loop, false,
        st (table a) (FindPosition.injectionTable ι) (unary k) (unary m)
          (unary m) [] [] [] out⟩ := by
  let S := boundary a ι out
  have h := ClosestValidityTools.copy_run (M := prog) (a := .ambientDegree) (b := .clock)
    (t := .temp) (first := .init) (second := .restore) (next := .loop)
    rfl rfl (by decide) (by decide) (by decide) S v rfl
  have he : update S .clock (S .ambientDegree ++ S .clock) =
      st (table a) (FindPosition.injectionTable ι) (unary k) (unary m) (unary m) [] [] [] out := by
    funext j
    cases j <;> simp [S, boundary, st]
  rwa [he, show (S .ambientDegree).length = m from List.length_replicate] at h

private theorem call_entry {k m : ℕ} (a : Equiv.Perm (Fin k)) (ι : Fin k ↪ Fin m) (x : Fin m)
    (r : ℕ) (acc out : List Bool) (v : Bool) :
    RunLe prog (1 + SparsePermutationEntry.time k m (table a).length
        (FindPosition.injectionTable ι).length)
      ⟨some .loop, v, st (table a) (FindPosition.injectionTable ι) (unary k) (unary m)
        (unary (r + 1)) (encodeNat x.val) [] acc out⟩
      ⟨some .emit, false, st (table a) (FindPosition.injectionTable ι) (unary k) (unary m)
        (unary r) (encodeNat x.val) (encodeNat (a.viaEmbedding ι x).val) acc out⟩ := by
  let S := st (table a) (FindPosition.injectionTable ι) (unary k) (unary m)
    (unary r) (encodeNat x.val) [] acc out
  let T := st (table a) (FindPosition.injectionTable ι) (unary k) (unary m)
    (unary r) (encodeNat x.val) (encodeNat (a.viaEmbedding ι x).val) acc out
  have h₀ : Run prog 1
      ⟨some .loop, v, st (table a) (FindPosition.injectionTable ι) (unary k) (unary m)
        (unary (r + 1)) (encodeNat x.val) [] acc out⟩
      ⟨some (.entry (.find .copy)), true, S⟩ := by
    apply Run.single
    simp only [prog, TM2.stepAux, S, st, List.replicate_succ, List.head?_cons,
      Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons]
    congr 1
    funext j
    cases j <;> rfl
  have hS : Agree entryEmb (SparsePermutationEntry.boundary a ι x []) S :=
    fun _ => (List.map_id _).symm
  have hT : Agree entryEmb
      (SparsePermutationEntry.boundary a ι x (encodeNat (a.viaEmbedding ι x).val)) T :=
    fun _ => (List.map_id _).symm
  have hf : Frame entryEmb S T := by
    intro j hj
    cases j with
    | entry j => exact False.elim (hj j rfl)
    | ambientDegree | clock | temp | acc | output => rfl
  exact (h₀.le le_rfl).trans
    (ClosestValidityTools.embed_to embeds_entry (SparsePermutationEntry.run a ι x true) hS hT hf)

private theorem emit_run (a l d m r : List Bool) (x y : ℕ) (acc out : List Bool) :
    ∃ w, RunLe prog (y.size + 1 + (2 * x.size + 2))
      ⟨some .emit, false, st a l d m r (encodeNat x) (encodeNat y) acc out⟩
      ⟨some .loop, w, st a l d m r (encodeNat (x + 1)) []
        ((delimit (encodeNat y)).reverse ++ acc) out⟩ := by
  let S := st a l d m r (encodeNat x) (encodeNat y) acc out
  let T := st a l d m r (encodeNat x) [] ((delimit (encodeNat y)).reverse ++ acc) out
  obtain ⟨U, hr, ha, hb, hf⟩ := emitFrame_run (M := prog) (a := value) (b := .acc)
    (d := some) (g := id) (self := .emit) (next := .inc) rfl (by decide) id (fun _ => rfl)
    (encodeNat y) [] false S rfl (by simp [S, st, SparsePermutationEntry.st, FindPosition.st])
  have he : U = T := by
    funext j
    cases j with
    | acc => simpa [S, T, st] using hb
    | entry j => cases j with
      | find j => cases j with
        | position => exact ha
        | source | scan | temp | order => exact hf _ (by simp) (by simp)
      | slots | tableA | index | temp | cursor | lookup => exact hf _ (by simp) (by simp)
    | ambientDegree | clock | temp | output => exact hf _ (by decide) (by decide)
  rw [he, length_encodeNat] at hr
  obtain ⟨w, hi⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := query) (t := .temp)
    (self := .inc) (back := .incBack) (next := .loop) rfl rfl (by decide) T false rfl x rfl
  dsimp only [T] at hi
  rw [update_query] at hi
  exact ⟨w, (hr.le le_rfl).trans hi⟩

private theorem finish_run (a l d m : List Bool) (x : ℕ) (acc out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (x.size + acc.length + 3)
      ⟨some .loop, v, st a l d m [] (encodeNat x) [] acc out⟩
      ⟨some .done, w, st a l d m [] [] [] [] (acc.reverse ++ out)⟩ := by
  let S := st a l d m [] (encodeNat x) [] acc out
  let T := st a l d m [] [] [] acc out
  have h₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some .clearKey, false, S⟩ := Run.single rfl
  have h₁ := ClosestValidityTools.clear_run (M := prog) (a := query) (self := .clearKey)
    (next := .flush) rfl S false
  rw [show update S query [] = T from update_query ..,
    show (S query).length = x.size from length_encodeNat x] at h₁
  obtain ⟨w, h₂⟩ := ClosestValidityTools.move_run (M := prog) (a := .acc) (b := .output)
    (self := .flush) (next := .done) rfl (by decide) T false
  have he : update (update T .acc []) .output ((T .acc).reverse ++ T .output) =
      st a l d m [] [] [] [] (acc.reverse ++ out) := by
    funext j
    cases j <;> simp [T, st]
  rw [he] at h₂
  exact ⟨w, (((h₀.le le_rfl).trans h₁).trans h₂).mono (by
    change 1 + (x.size + 1) + (acc.length + 1) ≤ _
    omega)⟩

/- One ambient visit, including finding, both possible lookups, emission, and increment. -/
def roundTime (k m aBits labelBits : ℕ) : ℕ :=
  SparsePermutationEntry.time k m aBits labelBits + 3 * m + 4

private theorem visit_run {k m : ℕ} (a : Equiv.Perm (Fin k)) (ι : Fin k ↪ Fin m) (x : Fin m)
    (r : ℕ) (acc out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (roundTime k m (table a).length (FindPosition.injectionTable ι).length)
      ⟨some .loop, v, st (table a) (FindPosition.injectionTable ι) (unary k) (unary m)
        (unary (r + 1)) (encodeNat x.val) [] acc out⟩
      ⟨some .loop, w, st (table a) (FindPosition.injectionTable ι) (unary k) (unary m)
        (unary r) (encodeNat (x.val + 1)) []
        ((delimit (encodeNat (a.viaEmbedding ι x).val)).reverse ++ acc) out⟩ := by
  have h₁ := call_entry a ι x r acc out v
  obtain ⟨w, h₂⟩ := emit_run (table a) (FindPosition.injectionTable ι) (unary k) (unary m)
    (unary r) x.val (a.viaEmbedding ι x).val acc out
  have hx := BoundedBinaryCursor.size_le_of_le x.isLt.le
  have hy := BoundedBinaryCursor.size_le_of_le (a.viaEmbedding ι x).isLt.le
  exact ⟨w, (h₁.trans h₂).mono (by unfold roundTime; omega)⟩

private theorem loop_run {k m : ℕ} (a : Equiv.Perm (Fin k)) (ι : Fin k ↪ Fin m) :
    ∀ (r x : ℕ) (acc out : List Bool) (v : Bool), x + r = m →
      ∃ w, RunLe prog
        (r * roundTime k m (table a).length (FindPosition.injectionTable ι).length +
          acc.length + (encodeRow ((List.ofFn (a.viaEmbedding ι)).drop x)).length + m + 3)
        ⟨some .loop, v, st (table a) (FindPosition.injectionTable ι) (unary k) (unary m)
          (unary r) (encodeNat x) [] acc out⟩
        ⟨some .done, w,
          boundary a ι (acc.reverse ++
            encodeRow ((List.ofFn (a.viaEmbedding ι)).drop x) ++ out)⟩ := by
  intro r
  induction r with
  | zero =>
    intro x acc out v h
    have hx : x = m := by omega
    subst x
    have hRow : (List.ofFn (a.viaEmbedding ι)).drop m = [] := List.drop_eq_nil_of_le (by simp)
    obtain ⟨w, hr⟩ := finish_run (table a) (FindPosition.injectionTable ι) (unary k)
      (unary m) m acc out v
    have hs := BoundedBinaryCursor.size_le_of_le (show m ≤ m from le_rfl)
    refine ⟨w, ?_⟩
    simp only [hRow, PermutationTableCompose.encodeRow_nil, List.append_nil, Nat.zero_mul,
      Nat.zero_add, List.length_nil, Nat.add_zero]
    exact hr.mono (by omega)
  | succ r ih =>
    intro x acc out v h
    let i : Fin m := ⟨x, by omega⟩
    let front := delimit (encodeNat (a.viaEmbedding ι i).val)
    have hRow : (List.ofFn (a.viaEmbedding ι)).drop x =
        a.viaEmbedding ι i :: (List.ofFn (a.viaEmbedding ι)).drop (x + 1) := by
      have hl : x < (List.ofFn (a.viaEmbedding ι)).length := by rw [List.length_ofFn]; omega
      rw [List.drop_eq_getElem_cons hl, List.getElem_ofFn]
    obtain ⟨w, h₁⟩ := visit_run a ι i r acc out v
    obtain ⟨u, h₂⟩ := ih (x + 1) (front.reverse ++ acc) out w (by omega)
    have hOrder : (front.reverse ++ acc).reverse ++
        encodeRow ((List.ofFn (a.viaEmbedding ι)).drop (x + 1)) ++ out =
        acc.reverse ++ encodeRow ((List.ofFn (a.viaEmbedding ι)).drop x) ++ out := by
      rw [hRow]
      simp [front, List.append_assoc]
    rw [hOrder] at h₂
    refine ⟨u, (h₁.trans h₂).mono ?_⟩
    simp only [hRow, encodeRow_cons, List.length_append, List.length_reverse,
      Nat.add_mul, Nat.one_mul, front]
    omega

/- Uniform polynomial bound, including setup and the single final output reversal. -/
def time (k m aBits labelBits : ℕ) : ℕ :=
  m * roundTime k m aBits labelBits + m * (2 * m + 1) + 3 * m + 5

/- Construct the canonical full table of the sparse extension. The original tables and
unary sizes are preserved, and the only change at the boundary is the output prefix. -/
theorem run_append {k m : ℕ} (a : Equiv.Perm (Fin k)) (ι : Fin k ↪ Fin m)
    (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (time k m (table a).length (FindPosition.injectionTable ι).length)
      ⟨some .init, v, boundary a ι out⟩
      ⟨some .done, w, boundary a ι (table (a.viaEmbedding ι) ++ out)⟩ := by
  let p := a.viaEmbedding ι
  have he : encodeRow (List.ofFn p) = table p := by
    simp [encodeRow, table, List.map_ofFn, Function.comp_def]
  have hb := encodeRow_length_le (List.ofFn p)
  rw [he, List.length_ofFn] at hb
  have h₁ := init_run a ι out v
  obtain ⟨w, h₂⟩ := loop_run a ι m 0 [] out false (Nat.zero_add _)
  change RunLe prog (m * roundTime k m (table a).length (FindPosition.injectionTable ι).length +
      ([] : List Bool).length + (encodeRow ((List.ofFn p).drop 0)).length + m + 3) _
    ⟨some .done, w, boundary a ι (([] : List Bool).reverse ++
      encodeRow ((List.ofFn p).drop 0) ++ out)⟩ at h₂
  simp only [List.drop_zero, he, List.reverse_nil, List.nil_append, List.length_nil,
    Nat.add_zero] at h₂
  refine ⟨w, (h₁.trans h₂).mono ?_⟩
  unfold time
  omega

/- Fresh-output specialization. -/
theorem run {k m : ℕ} (a : Equiv.Perm (Fin k)) (ι : Fin k ↪ Fin m) (v : Bool) :
    ∃ w, RunLe prog (time k m (table a).length (FindPosition.injectionTable ι).length)
      ⟨some .init, v, boundary a ι []⟩
      ⟨some .done, w, boundary a ι (table (a.viaEmbedding ι))⟩ := by
  simpa only [List.append_nil] using run_append a ι [] v

/- Embedded call with all unrelated stacks unchanged. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} (hm : Embeds E φ prog M)
    {k m : ℕ} (a : Equiv.Perm (Fin k)) (ι : Fin k ↪ Fin m) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j)) (hS : Agree E (boundary a ι out) S) :
    ∃ w T, RunLe M (time k m (table a).length (FindPosition.injectionTable ι).length)
      ⟨some (φ .init), v, S⟩ ⟨some (φ .done), w, T⟩ ∧
      Agree E (boundary a ι (table (a.viaEmbedding ι) ++ out)) T ∧ Frame E S T := by
  obtain ⟨w, hr⟩ := run_append a ι out v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ hm hr hS
  exact ⟨w, T, ht, ha, hf⟩

end Cslib.Complexity.SparsePermutationExtension
