/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationOrbitMinimum
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Unary move count of a canonical permutation table

A unary clock enumerates the canonical binary keys `0, …, n - 1`. Each call to the
orbit-minimum checker preserves the table, degree, and key. The host emits a unary
bit precisely for a non-minimum, increments the key, and clears it at the end.
-/

namespace Cslib.Complexity.PermutationMoveCount

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open Cslib.Complexity.PolynomialEncoding (splitB)
open PermutationOrbitMinimum (table unary)

/- Unvisited non-minima, starting at the given numeric key. -/
def failuresFrom {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => k ≤ j.val ∧ j ∉ cycleHeads p

private theorem mem_failuresFrom {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) (a : Fin n) :
    a ∈ failuresFrom p k ↔ k ≤ a.val ∧ a ∉ cycleHeads p := by
  simp [failuresFrom]

private theorem failuresFrom_end {n : ℕ} (p : Equiv.Perm (Fin n)) : failuresFrom p n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact a.isLt.not_ge ((mem_failuresFrom p n a).mp ha).1

/- Advancing past the current key removes exactly one failure iff it is not an orbit minimum. -/
theorem failuresFrom_card_succ {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (failuresFrom p i.val).card = (failuresFrom p (i.val + 1)).card +
      if i ∈ cycleHeads p then 0 else 1 := by
  by_cases hi : i ∈ cycleHeads p
  · have he : failuresFrom p i.val = failuresFrom p (i.val + 1) := by
      ext j
      simp only [mem_failuresFrom]
      constructor
      · rintro ⟨hj, hn⟩
        refine ⟨?_, hn⟩
        by_contra h
        have he : j = i := Fin.ext (by omega)
        exact hn (he ▸ hi)
      · rintro ⟨hj, hn⟩
        exact ⟨by omega, hn⟩
    simp [hi, he]
  · have he : failuresFrom p i.val = insert i (failuresFrom p (i.val + 1)) := by
      ext j
      simp only [mem_failuresFrom, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hn⟩
        by_cases h : j.val = i.val
        · exact .inl (Fin.ext h)
        · exact .inr ⟨by omega, hn⟩
      · rintro (rfl | ⟨hj, hn⟩)
        · exact ⟨le_rfl, hi⟩
        · exact ⟨by omega, hn⟩
    have hm : i ∉ failuresFrom p (i.val + 1) := by
      simp [mem_failuresFrom]
    rw [he, Finset.card_insert_of_notMem hm]
    simp [hi]

/- The failures over all keys are exactly the complement of the cycle heads. -/
theorem failuresFrom_card_zero {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (failuresFrom p 0).card = moveCount p := by
  have he : failuresFrom p 0 = Finset.univ \ cycleHeads p := by
    ext i
    simp [mem_failuresFrom]
  rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  exact executableMoveCount_eq p

/- Outer clock, binary increment scratch, unary output, and the orbit component. -/
inductive K | clock | scratch | output | orbit (k : PermutationOrbitMinimum.K)
  deriving DecidableEq, Fintype

/- Phases of the finite counting component. -/
inductive Lab | init | restore | loop | orbit (l : PermutationOrbitMinimum.Lab) | bump
  | inc | incBack | clearKey | done
  deriving DecidableEq, Fintype

/- The reusable degree supplied to the orbit checker. -/
abbrev degree : K := .orbit .degree

/- The current key is simultaneously the original key of the orbit checker. -/
abbrev key : K := .orbit PermutationOrbitMinimum.original

/- The minimum checker occupies its own workspace, preserving the outer stacks. -/
def orbitEmb : SEmb (fun _ : PermutationOrbitMinimum.K => Bool) (fun _ : K => Bool) where
  e := .orbit
  inj _ _ h := K.orbit.inj h
  ι _ := Equiv.refl Bool

/- A failed minimum check contributes one bit before advancing to the next key. -/
def orbitLabel : PermutationOrbitMinimum.Lab → Lab
  | .done true => .inc
  | .done false => .bump
  | l => .orbit l

/- The clock bounds exactly the number of calls to the orbit checker. The counter is
incremented once per key and is cleared before `.done`, a local halt label. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .init => moveB degree .scratch some id .init .restore
  | .restore => splitB .scratch degree .clock some id id .restore .loop
  | .loop => .peek .clock (fun _ o => o.isSome) <| .branch id
      (.pop .clock (fun s _ => s) (.goto fun _ => .orbit .initClock)) (.goto fun _ => .clearKey)
  | .orbit l => mapS orbitEmb orbitLabel (PermutationOrbitMinimum.prog l)
  | .bump => .push .output (fun _ => true) (.goto fun _ => .inc)
  | .inc => ClosestBinarySucc.carry key .scratch .inc .incBack
  | .incBack => moveB .scratch key some id .incBack .loop
  | .clearKey => cleanS [key] .clearKey .done
  | .done => .halt

private theorem embeds_orbit :
    Embeds orbitEmb orbitLabel PermutationOrbitMinimum.prog prog := by
  intro l
  cases l with
  | done b => exact .inr rfl
  | initClock | initClockBack | initKey | initKeyBack | loop | cmp | fuel | fuelBack | cursor
    | clearKey | lookup | finish => exact .inl rfl

/- Exact outer layout. The only live orbit stacks between visits are its three input stacks. -/
def layout (bits degree clock keyBits out : List Bool) : K → List Bool
  | .clock => clock
  | .scratch => []
  | .output => out
  | .orbit k => PermutationOrbitMinimum.layout bits degree [] [] keyBits k

/- The reusable boundary layout: canonical table, unary degree, unary output, no scratch. -/
def boundary {n : ℕ} (p : Equiv.Perm (Fin n)) (out : List Bool) : K → List Bool :=
  layout (table p) (unary n) [] [] out

private theorem update_key (bits degree clock a b out : List Bool) :
    update (layout bits degree clock a out) key b = layout bits degree clock b out := by
  funext k
  cases k with
  | clock | scratch | output => rfl
  | orbit k => cases k with
    | degree | clock | temp | lookup | cursor => rfl
    | order k => cases k with
      | word s => cases s <;> rfl
      | work s => cases s <;> rfl
      | temp => rfl

private theorem init_run (bits : List Bool) (n : ℕ) (out : List Bool) (v : Bool) :
    RunLe prog (2 * n + 2) ⟨some .init, v, layout bits (unary n) [] [] out⟩
      ⟨some .loop, false, layout bits (unary n) (unary n) [] out⟩ := by
  let S := layout bits (unary n) [] [] out
  have hr := ClosestValidityTools.copy_run (M := prog) (a := degree) (b := .clock)
    (t := .scratch) (first := .init) (second := .restore) (next := .loop)
    rfl rfl (by decide) (by decide) (by decide) S v rfl
  have hT : update S .clock (S degree ++ S .clock) = layout bits (unary n) (unary n) [] out := by
    funext k
    cases k <;> simp [S, layout, PermutationOrbitMinimum.layout]
  rw [hT] at hr
  have hLen : (S degree).length = n := List.length_replicate
  rwa [hLen] at hr

private theorem loop_step (bits : List Bool) (n r : ℕ) (w out : List Bool) (v : Bool) :
    Run prog 1 ⟨some .loop, v, layout bits (unary n) (unary (r + 1)) w out⟩
      ⟨some (.orbit .initClock), true, layout bits (unary n) (unary r) w out⟩ := by
  apply Run.single
  simp only [prog, TM2.stepAux, layout, List.replicate_succ, List.head?_cons,
    Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons]
  congr 1
  funext k
  cases k <;> rfl

private theorem bump_run (bits degree clock w out : List Bool) (v : Bool) :
    Run prog 1 ⟨some .bump, v, layout bits degree clock w out⟩
      ⟨some .inc, v, layout bits degree clock w (true :: out)⟩ := by
  apply Run.single
  simp only [prog, TM2.stepAux, layout]
  congr 1
  funext k
  cases k <;> rfl

private theorem inc_run (bits : List Bool) (n r a : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (2 * a.size + 2)
      ⟨some .inc, v, layout bits (unary n) (unary r) (encodeNat a) out⟩
      ⟨some .loop, w, layout bits (unary n) (unary r) (encodeNat (a + 1)) out⟩ := by
  let S := layout bits (unary n) (unary r) (encodeNat a) out
  obtain ⟨w, h⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := key) (t := .scratch)
    (self := .inc) (back := .incBack) (next := .loop) rfl rfl (by decide) S v rfl a rfl
  rw [show update S key (encodeNat (a + 1)) =
    layout bits (unary n) (unary r) (encodeNat (a + 1)) out from update_key ..] at h
  exact ⟨w, h⟩

private theorem finish_run (bits : List Bool) (n a : ℕ) (out : List Bool) (v : Bool) :
    RunLe prog (a.size + 2) ⟨some .loop, v, layout bits (unary n) [] (encodeNat a) out⟩
      ⟨some .done, false, layout bits (unary n) [] [] out⟩ := by
  let S := layout bits (unary n) [] (encodeNat a) out
  have h₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some .clearKey, false, S⟩ := Run.single rfl
  have hr := ClosestValidityTools.clear_run (M := prog) (a := key) (self := .clearKey)
    (next := .done) rfl S false
  rw [show update S key [] = layout bits (unary n) [] [] out from update_key ..] at hr
  have hlen : (S key).length = a.size := length_encodeNat a
  rw [hlen] at hr
  exact ((h₀.le le_rfl).trans hr).mono (by omega)

/- One outer visit, including the orbit check and binary increment. -/
def roundTime (n tableBits : ℕ) : ℕ := PermutationOrbitMinimum.time n tableBits + 2 * n + 4

/- The exact uniform polynomial bound, including degree copying and final workspace cleanup. -/
def time (n tableBits : ℕ) : ℕ := n * roundTime n tableBits + 3 * n + 4

private theorem visit_run {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) (r : ℕ)
    (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (roundTime n (table p).length)
      ⟨some .loop, v, layout (table p) (unary n) (unary (r + 1)) (encodeNat i.val) out⟩
      ⟨some .loop, w, layout (table p) (unary n) (unary r) (encodeNat (i.val + 1))
        (if i ∈ cycleHeads p then out else true :: out)⟩ := by
  let S := layout (table p) (unary n) (unary r) (encodeNat i.val) out
  have h₀ := loop_step (table p) n r (encodeNat i.val) out v
  have he : Agree orbitEmb (PermutationOrbitMinimum.input p i) S := by
    intro k
    exact (List.map_id _).symm
  have h₁ := PermutationOrbitMinimum.run_cycleHead_embedded (φ := orbitLabel) embeds_orbit
    p i true S he
  have hb := BoundedBinaryCursor.size_le_of_le i.isLt.le
  by_cases hi : i ∈ cycleHeads p
  · have hl : orbitLabel (.done (decide (i ∈ cycleHeads p))) = .inc := by simp [hi, orbitLabel]
    rw [hl] at h₁
    obtain ⟨w, h₂⟩ := inc_run (table p) n r i.val out false
    refine ⟨w, ?_⟩
    simp only [hi, ite_true]
    exact (((h₀.le le_rfl).trans h₁).trans h₂).mono (by unfold roundTime; omega)
  · have hl : orbitLabel (.done (decide (i ∈ cycleHeads p))) = .bump := by simp [hi, orbitLabel]
    rw [hl] at h₁
    have hBump := bump_run (table p) (unary n) (unary r) (encodeNat i.val) out false
    obtain ⟨w, h₂⟩ := inc_run (table p) n r i.val (true :: out) false
    refine ⟨w, ?_⟩
    simp only [hi, ite_false]
    exact ((((h₀.le le_rfl).trans h₁).trans (hBump.le le_rfl)).trans h₂).mono (by
      unfold roundTime
      omega)

private theorem loop_run {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∀ (r k : ℕ) (out : List Bool) (v : Bool), k + r = n →
      RunLe prog (r * roundTime n (table p).length + n + 2)
        ⟨some .loop, v, layout (table p) (unary n) (unary r) (encodeNat k) out⟩
        ⟨some .done, false, boundary p (unary (failuresFrom p k).card ++ out)⟩ := by
  intro r
  induction r with
  | zero =>
    intro k out v hk
    have he : k = n := by omega
    subst k
    have hr := finish_run (table p) n n out v
    have hSize := BoundedBinaryCursor.size_le_of_le (show n ≤ n from le_rfl)
    have h := hr.mono (show n.size + 2 ≤ n + 2 by omega)
    simpa [failuresFrom_end, boundary] using h
  | succ r ih =>
    intro k out v hk
    let i : Fin n := ⟨k, by omega⟩
    obtain ⟨w, h₁⟩ := visit_run p i r out v
    let tail := if i ∈ cycleHeads p then out else true :: out
    have h₂ := ih (k + 1) tail w (by omega)
    have hCount : (failuresFrom p k).card = (failuresFrom p (k + 1)).card +
        if i ∈ cycleHeads p then 0 else 1 := failuresFrom_card_succ p i
    have hOut : unary (failuresFrom p (k + 1)).card ++ tail =
        unary (failuresFrom p k).card ++ out := by
      by_cases hi : i ∈ cycleHeads p
      · simp [tail, hCount, hi]
      · simp [tail, hCount, hi, List.replicate_add, List.append_assoc]
    rw [hOut] at h₂
    exact (h₁.trans h₂).mono (by simp only [Nat.add_mul, Nat.one_mul]; omega)

/- Actual bounded computation of unary move count. A caller may provide an output suffix;
only the final `moveCount p` copies of `true` are prepended to it. -/
theorem run_append {n : ℕ} (p : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool) :
    RunLe prog (time n (table p).length) ⟨some .init, v, boundary p out⟩
      ⟨some .done, false, boundary p (unary (moveCount p) ++ out)⟩ := by
  have h₁ := init_run (table p) n out v
  have h₂ := loop_run p n 0 out false (Nat.zero_add _)
  rw [failuresFrom_card_zero] at h₂
  exact (h₁.trans h₂).mono (by unfold time; omega)

/- The standard unary output starts on an empty stack and is exactly `moveCount p` bits. -/
theorem run {n : ℕ} (p : Equiv.Perm (Fin n)) (v : Bool) :
    RunLe prog (time n (table p).length) ⟨some .init, v, boundary p []⟩
      ⟨some .done, false, boundary p (unary (moveCount p))⟩ := by
  simpa only [List.append_nil] using run_append p [] v

/- Standalone execution takes one extra step to halt after producing the canonical output. -/
theorem run_halt {n : ℕ} (p : Equiv.Perm (Fin n)) (v : Bool) :
    RunLe prog (time n (table p).length + 1) ⟨some .init, v, boundary p []⟩
      ⟨none, false, boundary p (unary (moveCount p))⟩ := by
  have hr : Run prog 1 ⟨some .done, false, boundary p (unary (moveCount p))⟩
      ⟨none, false, boundary p (unary (moveCount p))⟩ := Run.single rfl
  exact (run p v).trans (hr.le le_rfl)

/- Embedding into a larger machine preserves every caller stack outside the component.
Inside the component only the unary output changes. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} (hm : Embeds E φ prog M)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j)) (hS : Agree E (boundary p out) S) :
    ∃ T, RunLe M (time n (table p).length) ⟨some (φ .init), v, S⟩
      ⟨some (φ .done), false, T⟩ ∧
      Agree E (boundary p (unary (moveCount p) ++ out)) T ∧ Frame E S T :=
  runLe_embed φ hm (run_append p out v) hS

/- The pattern shape, eligibility and relative distance checkers all dispatch the counter's
instructions unchanged, redirecting only its halt label to their own continuation. -/
theorem embeds_redirect {J A : Type}
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → A}
    {M : A → TM2.Stmt (fun _ : J => Bool) A Bool} (host : Lab → A) (next : A)
    (hφ : φ = fun l => match l with | .done => next | l => host l)
    (hM : ∀ l, M (host l) = mapS E φ (prog l)) : Embeds E φ prog M := by
  intro l
  rw [congrFun hφ l]
  cases l with
  | done => exact .inr rfl
  | init | restore | loop | orbit | bump | inc | incBack | clearKey => exact .inl (hM _)

/- Only the three stacks redirected to host wires can be nonempty at the boundary. -/
theorem boundary_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (out : List Bool) (j : K) :
    boundary p out j = if j = .output then out else if j = .orbit (.lookup .table) then table p
      else if j = degree then unary n else [] := by
  cases j with
  | clock | scratch | output => rfl
  | orbit j => cases j with
    | degree | clock | temp | cursor => rfl
    | lookup k => cases k <;> rfl
    | order k => cases k with
      | temp => rfl
      | word s | work s => cases s <;> rfl

/- With a blank output wire and unchanged output alphabet, the host need only update that
wire. The initial agreement determines the final agreement on all the other stacks. -/
theorem run_wired {J A : Type} [instJ : DecidableEq J]
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → A}
    {M : A → TM2.Stmt (fun _ : J => Bool) A Bool} (hm : Embeds E φ prog M)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (v : Bool) (S T : J → List Bool)
    (hι : E.ι .output = Equiv.refl Bool) (hT : T = update S (E.e .output) (unary (moveCount p)))
    (hS : Agree E (boundary p []) S) :
    RunLe M (time n (table p).length) ⟨some (φ .init), v, S⟩ ⟨some (φ .done), false, T⟩ := by
  subst T
  have ht := hS.update .output (unary (moveCount p))
  have hu : update (boundary p []) .output (unary (moveCount p)) =
      boundary p (unary (moveCount p)) := by
    funext j
    cases j <;> rfl
  rw [hu, hι, Equiv.coe_refl, List.map_id] at ht
  exact ClosestValidityTools.embed_to hm (run p v) hS ht (Frame.update (E := E) S .output _)

/- Bounds used by the host checkers for cleanup and for the counter's clock. -/
theorem moveCount_le_degree {n : ℕ} (p : Equiv.Perm (Fin n)) : moveCount p ≤ n := by
  rw [← executableMoveCount_eq]
  exact Nat.sub_le _ _

theorem time_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) : time n a ≤ time n b := by
  unfold time roundTime PermutationOrbitMinimum.time PermutationOrbitMinimum.roundTime
  gcongr

end Cslib.Complexity.PermutationMoveCount
