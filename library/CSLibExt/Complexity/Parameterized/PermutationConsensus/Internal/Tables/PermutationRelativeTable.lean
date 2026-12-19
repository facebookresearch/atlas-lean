/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationSuccessorTable
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestBlockRelative
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # A one-target relative permutation table on Bool stacks -/

namespace Cslib.Complexity.PermutationRelativeTable

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding PermutationSuccessorSeed
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open PermutationOrbitMinimum (table unary)

/- Relative swap permutation on the alphabet that includes the fixed zero anchor. -/
def swapTable {n : ℕ} (p q : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (anchor p)⁻¹ * anchor q

/- Factor the parent's block-relative permutation through the same swap permutation. -/
theorem block_factor {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    relativeBlockTable p q =
      (finRotate (n + 1))⁻¹ * swapTable p q * finRotate (n + 1) * (swapTable p q)⁻¹ := by
  apply Equiv.ext
  intro x
  change ((finRotate (n + 1))⁻¹ *
    (anchor p).symm.permCongr ((anchor q).permCongr (finRotate (n + 1)))) x = _
  simp [swapTable, mul_inv_rev, Equiv.Perm.mul_apply]

/- Named shared stacks. Intermediate results are passed by embedding, not by copying. -/
inductive Wire
  | referenceRow | targetRow | output | degree | reference | target | referenceInv
  | rotation | rotationInv | relative | relativeInv | leftProduct | middleProduct
  deriving DecidableEq

instance : Fintype Wire := Fintype.ofList
  [.referenceRow, .targetRow, .output, .degree, .reference, .target, .referenceInv,
    .rotation, .rotationInv, .relative, .relativeInv, .leftProduct, .middleProduct]
  (by intro k; cases k <;> decide)

/- The three inverse calls in block mode. -/
inductive InvPhase | reference | rotation | relative
  deriving DecidableEq

instance : Fintype InvPhase := Fintype.ofList [.reference, .rotation, .relative]
  (by intro k; cases k <;> decide)

/- First form the swap-relative table, then multiply the three remaining block factors. -/
inductive CompPhase | initial | left | middle | last
  deriving DecidableEq

instance : Fintype CompPhase := Fintype.ofList [.initial, .left, .middle, .last]
  (by intro k; cases k <;> decide)

def invIn : InvPhase → Wire
  | .reference => .reference
  | .rotation => .rotation
  | .relative => .relative

def invOut : InvPhase → Wire
  | .reference => .referenceInv
  | .rotation => .rotationInv
  | .relative => .relativeInv

def compLeft : CompPhase → Wire
  | .initial => .referenceInv
  | .left => .rotationInv
  | .middle => .leftProduct
  | .last => .middleProduct

def compRight : CompPhase → Wire
  | .initial => .target
  | .left => .relative
  | .middle => .rotation
  | .last => .relativeInv

def compOut (block : Bool) : CompPhase → Wire
  | .initial => if block then .relative else .output
  | .left => .leftProduct
  | .middle => .middleProduct
  | .last => .output

/- Shared and private homogeneous Bool stacks. -/
inductive K
  | wire (i : Wire) | temp | count (k : ListCount.K) | rot (k : Rotation.K)
  | inv (i : InvPhase) (k : PermutationTableInverse.K)
  | comp (i : CompPhase) (k : PermutationTableCompose.K)
  deriving DecidableEq, Fintype

/- Program labels; `false` chooses the reference row during anchoring. -/
inductive Lab
  | anchorCopy (target : Bool) | anchorBack (target : Bool) | anchorPush (target : Bool)
  | copyCount | restoreCount | count (l : ListCount.Lab) | rot (l : Rotation.Lab)
  | inv (i : InvPhase) (l : PermutationTableInverse.Lab)
  | comp (i : CompPhase) (l : PermutationTableCompose.Lab) | clean | done | bad
  deriving DecidableEq, Fintype

def base {A : Type} (e : A → K) (h : Injective e) :
    SEmb (fun _ : A => Bool) (fun _ : K => Bool) := ⟨e, h, fun _ => Equiv.refl Bool⟩

def replaceKey {A : Type} [DecidableEq A]
    (E : SEmb (fun _ : A => Bool) (fun _ : K => Bool)) (a : A) (k : Wire)
    (fresh : ∀ j, E.e j ≠ .wire k) : SEmb (fun _ : A => Bool) (fun _ : K => Bool) where
  e j := if j = a then .wire k else E.e j
  inj x y h := by
    by_cases hx : x = a <;> by_cases hy : y = a
    · exact hx.trans hy.symm
    · have hh : K.wire k = E.e y := by simpa [hx, hy] using h
      exact (fresh y hh.symm).elim
    · have hh : E.e x = K.wire k := by simpa [hx, hy] using h
      exact (fresh x hh).elim
    · exact E.inj (by simpa [hx, hy] using h)
  ι _ := Equiv.refl Bool

theorem stillApart {A : Type} [DecidableEq A]
    {E : SEmb (fun _ : A => Bool) (fun _ : K => Bool)} {a : A} {k j : Wire}
    {h : ∀ t, E.e t ≠ .wire k} (other : ∀ t, E.e t ≠ .wire j) (hne : k ≠ j) :
    ∀ t, (replaceKey E a k h).e t ≠ .wire j := by
  intro t
  by_cases ht : t = a <;> simp [replaceKey, ht, other, hne]

def countEmb : SEmb (fun _ : ListCount.K => Bool) (fun _ : K => Bool) :=
  replaceKey (base .count (fun _ _ => K.count.inj)) .count .degree (by intro; simp [base])

def rotEmb : SEmb (fun _ : Rotation.K => Bool) (fun _ : K => Bool) :=
  let e := base K.rot (fun _ _ => K.rot.inj)
  let a := replaceKey e Rotation.degree .degree (by intro; simp [e, base])
  replaceKey a .output .rotation (stillApart (by intro; simp [e, base]) (by decide))

def invEmb (i : InvPhase) :
    SEmb (fun _ : PermutationTableInverse.K => Bool) (fun _ : K => Bool) :=
  let e := base (K.inv i) (fun _ _ h => (K.inv.inj h).2)
  let a := replaceKey e .degree .degree (by intro; simp [e, base])
  let b := replaceKey a PermutationTableInverse.source (invIn i)
    (stillApart (by intro; simp [e, base]) (by cases i <;> decide))
  replaceKey b .output (invOut i)
    (stillApart (stillApart (by intro; simp [e, base]) (by cases i <;> decide))
      (by cases i <;> decide))

def compEmb (block : Bool) (i : CompPhase) :
    SEmb (fun _ : PermutationTableCompose.K => Bool) (fun _ : K => Bool) :=
  let e := base (K.comp i) (fun _ _ h => (K.comp.inj h).2)
  let a := replaceKey e .degree .degree (by intro; simp [e, base])
  let b := replaceKey a PermutationTableCompose.left (compLeft i)
    (stillApart (by intro; simp [e, base]) (by cases i <;> decide))
  let c := replaceKey b .right (compRight i)
    (stillApart (stillApart (by intro; simp [e, base]) (by cases i <;> decide))
      (by cases i <;> decide))
  replaceKey c .output (compOut block i)
    (stillApart (stillApart (stillApart (by intro; simp [e, base])
      (by cases block <;> cases i <;> decide)) (by cases block <;> cases i <;> decide))
      (by cases block <;> cases i <;> decide))

def countLabel : ListCount.Lab → Lab
  | .good => .inv .reference .init
  | .bad => .bad
  | l => .count l

def rotLabel : Rotation.Lab → Lab
  | .done => .inv .rotation .init
  | l => .rot l

def afterInv : InvPhase → Lab
  | .reference => .comp .initial .copy
  | .rotation => .inv .relative .init
  | .relative => .comp .left .copy

def invLabel (i : InvPhase) : PermutationTableInverse.Lab → Lab
  | .done => afterInv i
  | .bad => .bad
  | l => .inv i l

def afterComp (block : Bool) : CompPhase → Lab
  | .initial => if block then .rot (.identity .init) else .clean
  | .left => .comp .middle .copy
  | .middle => .comp .last .copy
  | .last => .clean

def compLabel (block : Bool) (i : CompPhase) : PermutationTableCompose.Lab → Lab
  | .done => afterComp block i
  | .bad => .bad
  | l => .comp i l

def anchorSrc (b : Bool) : Wire := if b then .targetRow else .referenceRow
def anchorDst (b : Bool) : Wire := if b then .target else .reference
def anchorNext (b : Bool) : Lab := if b then .copyCount else .anchorCopy true

def used : List Wire := [.degree, .reference, .target, .referenceInv, .rotation,
  .rotationInv, .relative, .relativeInv, .leftProduct, .middleProduct]

/- `true` builds the block-relative table; `false` builds the anchored swap-relative table. -/
def prog (block : Bool) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .anchorCopy b => moveB (.wire (anchorSrc b)) .temp some id (.anchorCopy b) (.anchorBack b)
  | .anchorBack b => splitB .temp (.wire (anchorSrc b)) (.wire (anchorDst b)) some id id
      (.anchorBack b) (.anchorPush b)
  | .anchorPush b => .push (.wire (anchorDst b)) (fun _ => false) (.goto fun _ => anchorNext b)
  | .copyCount => moveB (.wire .reference) .temp some id .copyCount .restoreCount
  | .restoreCount => splitB .temp (.wire .reference) (.count .input) some id id
      .restoreCount (.count .loop)
  | .count l => mapS countEmb countLabel (ListCount.prog l)
  | .rot l => mapS rotEmb rotLabel (Rotation.prog l)
  | .inv i l => mapS (invEmb i) (invLabel i) (PermutationTableInverse.prog l)
  | .comp i l => mapS (compEmb block i) (compLabel block i) (PermutationTableCompose.prog l)
  | .clean => cleanS (used.map .wire) .clean .done
  | .done | .bad => .halt

private theorem embeds_count (b : Bool) : Embeds countEmb countLabel ListCount.prog (prog b) := by
  intro l
  cases l with
  | good | bad => exact .inr rfl
  | loop | block | bump | clear => exact .inl rfl

private theorem embeds_rot (b : Bool) : Embeds rotEmb rotLabel Rotation.prog (prog b) := by
  intro l
  cases l with
  | done => exact .inr rfl
  | identity | seed | reverse | restore => exact .inl rfl

private theorem embeds_inv (b : Bool) (i : InvPhase) :
    Embeds (invEmb i) (invLabel i) PermutationTableInverse.prog (prog b) := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | init | restore | loop | find | emit | inc | incBack | clearKey | flush => exact .inl rfl

private theorem embeds_comp (b : Bool) (i : CompPhase) :
    Embeds (compEmb b i) (compLabel b i) PermutationTableCompose.prog (prog b) := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | copy | restore | loop | split | fuel | fuelBack | cursor | clearKey | lookup | emit | flush =>
    exact .inl rfl

abbrev Bank := Wire → List Bool

def st (w : Bank) (buf : List Bool := []) : K → List Bool
  | .wire k => w k
  | .count k => if k = .input then buf else []
  | _ => []

private theorem st_put (w : Bank) (k : Wire) (x buf : List Bool) :
    st (update w k x) buf = update (st w buf) (.wire k) x := by
  funext j
  cases j with
  | wire r => by_cases h : r = k <;> simp [st, h, update_of_ne]
  | temp | count | rot | inv | comp => simp [st]

def rows (p q out : List Bool) : Bank
  | .referenceRow => p
  | .targetRow => q
  | .output => out
  | _ => []

/- Boundary with exactly the two positive input rows and an optional output suffix. -/
def boundary (p q out : List Bool) : K → List Bool := st (rows p q out)

private theorem anchor_one {n : ℕ} (p : Equiv.Perm (Fin n)) (w : Bank) (block b : Bool) (v : Bool)
    (hIn : w (anchorSrc b) = bitEncode (permWord p)) (hOut : w (anchorDst b) = []) :
    RunLe (prog block) (2 * (bitEncode (permWord p)).length + 3)
      ⟨some (.anchorCopy b), v, st w⟩
      ⟨some (anchorNext b), false, st (update w (anchorDst b) (table (anchor p)))⟩ := by
  rw [st_put]
  exact anchor_run (M := prog block) (a := .wire (anchorSrc b)) (b := .wire (anchorDst b))
    (t := .temp) (first := .anchorCopy b) (second := .anchorBack b) (push := .anchorPush b)
    (next := anchorNext b) rfl rfl rfl (by cases b <;> decide) (by cases b <;> decide)
    (by cases b <;> decide) p (st w) v hIn hOut rfl

private theorem count_run {m : ℕ} (p : Equiv.Perm (Fin m)) (w : Bank) (b : Bool)
    (hp : w .reference = table p) (hd : w .degree = []) :
    RunLe (prog b) (6 * (table p).length + 3) ⟨some .copyCount, false, st w⟩
      ⟨some (.inv .reference .init), false, st (update w .degree (unary m))⟩ := by
  let T := st w (table p)
  let U := st (update w .degree (unary m))
  have h₁ := ClosestValidityTools.copy_run (M := prog b) (a := .wire .reference)
    (b := .count .input) (t := .temp) (first := .copyCount) (second := .restoreCount)
    (next := .count .loop) rfl rfl (by decide) (by decide) (by decide) (st w) false rfl
  have he : update (st w) (.count .input)
      (st w [] (.wire .reference) ++ st w [] (.count .input)) = T := by
    funext k
    cases k with
    | count j => cases j <;> simp [T, st, hp]
    | wire | temp | rot | inv | comp => rfl
  rw [he, show (st w [] (.wire .reference)).length = (table p).length from congrArg List.length hp]
    at h₁
  have hDecode : bitDecode (table p) = some (List.ofFn fun i => (p i).val) := bitDecode_bitEncode _
  have h₂ := ListCount.run_some hDecode [] false
  rw [List.length_ofFn, List.append_nil] at h₂
  have hT : Agree countEmb (ListCount.st (table p) [] []) T := by
    intro k
    cases k <;> simp [countEmb, base, replaceKey, T, st, hd, ListCount.st]
  have hU : Agree countEmb (ListCount.st [] [] (unary m)) U := by
    intro k
    cases k <;> simp [countEmb, base, replaceKey, U, st, ListCount.st]
  have hf : Frame countEmb T U := by
    intro k hk
    cases k with
    | wire z =>
      by_cases hz : z = .degree
      · subst z
        exact False.elim (hk .count rfl)
      · simp [T, U, st, hz]
    | count j => cases j with
      | input => exact False.elim (hk .input rfl)
      | scratch | count => rfl
    | temp | rot | inv | comp => rfl
  exact (h₁.trans (ClosestValidityTools.embed_to (embeds_count b) h₂ hT hU hf)).mono (by omega)

private theorem rot_agree (n : ℕ) (w : Bank) (hd : w .degree = unary (n + 1)) :
    Agree rotEmb (Rotation.boundary (n + 1) (w .rotation)) (st w) := by
  intro k
  cases k with
  | output | temp => simp [rotEmb, replaceKey, base, st, Rotation.boundary, Rotation.st]
  | identity j => cases j <;> simp [rotEmb, replaceKey, base, st, hd, Rotation.boundary,
      Rotation.st, PermutationIdentityTable.boundary, PermutationIdentityTable.st]

private theorem rot_run (n : ℕ) (w : Bank) (b : Bool) (v : Bool) (hd : w .degree = unary (n + 1)) :
    ∃ u, RunLe (prog b) (Rotation.time (n + 1)) ⟨some (.rot (.identity .init)), v, st w⟩
      ⟨some (.inv .rotation .init), u,
        st (update w .rotation (table (finRotate (n + 1)) ++ w .rotation))⟩ := by
  obtain ⟨u, hr⟩ := Rotation.run_append n (w .rotation) v
  let T := update w .rotation (table (finRotate (n + 1)) ++ w .rotation)
  have hT : Agree rotEmb (Rotation.boundary (n + 1) (table (finRotate (n + 1)) ++ w .rotation))
      (st T) := by simpa [T] using rot_agree n T (by simpa [T] using hd)
  have hf : Frame rotEmb (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := rotEmb) (st w) .output _
  exact ⟨u, ClosestValidityTools.embed_to (embeds_rot b) hr (rot_agree n w hd) hT hf⟩

private theorem inv_agree {m : ℕ} (p : Equiv.Perm (Fin m)) (i : InvPhase) (w : Bank)
    (hd : w .degree = unary m) (hp : w (invIn i) = table p) :
    Agree (invEmb i) (PermutationTableInverse.boundary p (w (invOut i))) (st w) := by
  intro k
  cases k with
  | degree | clock | temp | accumulator | output =>
    simp [invEmb, replaceKey, base, st, hd, PermutationTableInverse.boundary,
      PermutationTableInverse.st]
  | find j =>
    have h (t : DensestKSubgraph.Internal.KeepOrder.K) :
        DensestKSubgraph.Internal.KeepOrder.st [] [] [] [] t = [] := by
      cases t with
      | temp => rfl
      | word s | work s => cases s <;> rfl
    cases j <;> simp [invEmb, replaceKey, base, st, hp, PermutationTableInverse.boundary,
      PermutationTableInverse.st, PermutationTableInverse.FindPosition.st, h]

private theorem inv_run {m : ℕ} (p : Equiv.Perm (Fin m)) (w : Bank) (b : Bool) (i : InvPhase)
    (v : Bool) (hd : w .degree = unary m) (hp : w (invIn i) = table p) :
    ∃ u, RunLe (prog b) (PermutationTableInverse.time m (table p).length)
      ⟨some (.inv i .init), v, st w⟩
      ⟨some (afterInv i), u, st (update w (invOut i) (table p⁻¹ ++ w (invOut i)))⟩ := by
  obtain ⟨u, hr⟩ := PermutationTableInverse.run_append p (w (invOut i)) v
  let T := update w (invOut i) (table p⁻¹ ++ w (invOut i))
  have hT : Agree (invEmb i) (PermutationTableInverse.boundary p (table p⁻¹ ++ w (invOut i)))
      (st T) := by
    have h := inv_agree p i T
      (by simp [T, update_of_ne (show Wire.degree ≠ invOut i by cases i <;> decide), hd])
      (by simp [T, update_of_ne (show invIn i ≠ invOut i by cases i <;> decide), hp])
    simpa [T] using h
  have hf : Frame (invEmb i) (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := invEmb i) (st w) .output _
  exact ⟨u, ClosestValidityTools.embed_to (embeds_inv b i) hr (inv_agree p i w hd hp) hT hf⟩

private theorem comp_agree {m : ℕ} (p q : Equiv.Perm (Fin m)) (b : Bool) (i : CompPhase) (w : Bank)
    (hd : w .degree = unary m) (hp : w (compLeft i) = table p) (hq : w (compRight i) = table q) :
    Agree (compEmb b i) (PermutationTableCompose.boundary p q (w (compOut b i))) (st w) := by
  intro k
  cases k with
  | lookup j => cases j <;> simp [compEmb, replaceKey, base, st, hp,
      PermutationTableCompose.boundary, PermutationTableCompose.st, IndexedLookup.st]
  | right | degree | scan | temp | accumulator | output | cursor =>
    simp [compEmb, replaceKey, base, st, hd, hq, PermutationTableCompose.boundary,
      PermutationTableCompose.st]

private theorem comp_run {m : ℕ} (p q : Equiv.Perm (Fin m)) (w : Bank) (b : Bool) (i : CompPhase)
    (v : Bool) (hd : w .degree = unary m) (hp : w (compLeft i) = table p)
    (hq : w (compRight i) = table q) :
    ∃ u, RunLe (prog b) (PermutationTableCompose.time m (table p).length (table q).length)
      ⟨some (.comp i .copy), v, st w⟩
      ⟨some (afterComp b i), u,
        st (update w (compOut b i) (table (p * q) ++ w (compOut b i)))⟩ := by
  obtain ⟨u, hr⟩ := PermutationTableCompose.run_append p q (w (compOut b i)) v
  let T := update w (compOut b i) (table (p * q) ++ w (compOut b i))
  have hT : Agree (compEmb b i)
      (PermutationTableCompose.boundary p q (table (p * q) ++ w (compOut b i))) (st T) := by
    have hd' : Wire.degree ≠ compOut b i := by cases b <;> cases i <;> decide
    have hp' : compLeft i ≠ compOut b i := by cases b <;> cases i <;> decide
    have hq' : compRight i ≠ compOut b i := by cases b <;> cases i <;> decide
    have h := comp_agree p q b i T
      (by simp [T, hd', hd]) (by simp [T, hp', hp]) (by simp [T, hq', hq])
    simpa [T] using h
  have hf : Frame (compEmb b i) (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := compEmb b i) (st w) .output _
  exact ⟨u, ClosestValidityTools.embed_to (embeds_comp b i) hr
    (comp_agree p q b i w hd hp hq) hT hf⟩

def bounded (w : Bank) (B : ℕ) : Prop := ∀ k ∈ used, (w k).length ≤ B

private theorem bounded_put {w : Bank} {B : ℕ} (h : bounded w B) (k : Wire) (x : List Bool)
    (hx : k ∈ used → x.length ≤ B) : bounded (update w k x) B := by
  intro j hj
  by_cases e : j = k
  · subst j
    simpa using hx hj
  · rw [update_of_ne e]
    exact h j hj

private theorem cleanup_run (w : Bank) (B : ℕ) (b v : Bool) (hw : bounded w B) :
    RunLe (prog b) (B + 1) ⟨some .clean, v, st w⟩
      ⟨some .done, false, boundary (w .referenceRow) (w .targetRow) (w .output)⟩ := by
  have h := clean_run (M := prog b) (self := .clean) (next := .done)
    rfl (by decide) B v (st w) (by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      exact hw j hj)
  have he : (fun k => if k ∈ used.map K.wire then [] else st w [] k) =
      boundary (w .referenceRow) (w .targetRow) (w .output) := by
    funext k
    cases k with
    | wire j => cases j <;> simp [used, st, boundary, rows]
    | temp | count | rot | inv | comp => simp [used, st, boundary]
  rwa [he] at h

def prepared {n : ℕ} (p q : Equiv.Perm (Fin n)) (out : List Bool) : Bank
  | .referenceRow => bitEncode (permWord p)
  | .targetRow => bitEncode (permWord q)
  | .output => out
  | .degree => unary (n + 1)
  | .reference => table (anchor p)
  | .target => table (anchor q)
  | .referenceInv => table (anchor p)⁻¹
  | _ => []

def cap (m : ℕ) : ℕ := m * (2 * m + 1)

private theorem prepared_bound {n : ℕ} (p q : Equiv.Perm (Fin n)) (out : List Bool) :
    bounded (prepared p q out) (cap (n + 1)) := by
  intro k hk
  have hp := table_length_le (anchor p)
  have hq := table_length_le (anchor q)
  have hi := table_length_le (anchor p)⁻¹
  have hn : n + 1 ≤ cap (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  cases k <;> simp_all [used, prepared, cap]

private theorem inv_mono (m x B : ℕ) (h : x ≤ B) :
    PermutationTableInverse.time m x ≤ PermutationTableInverse.time m B := by
  unfold PermutationTableInverse.time PermutationTableInverse.roundTime
    PermutationTableInverse.FindPosition.time
  gcongr

private theorem comp_mono (m x y B : ℕ) (hx : x ≤ B) (hy : y ≤ B) :
    PermutationTableCompose.time m x y ≤ PermutationTableCompose.time m B B := by
  unfold PermutationTableCompose.time PermutationTableCompose.roundTime
  gcongr

def prepTime (m lp lq : ℕ) : ℕ :=
  2 * lp + 3 + (2 * lq + 3) + (6 * cap m + 3) + PermutationTableInverse.time m (cap m)

private theorem prepare {n : ℕ} (p q : Equiv.Perm (Fin n)) (out : List Bool) (b v : Bool) :
    ∃ w, RunLe (prog b)
      (prepTime (n + 1) (bitEncode (permWord p)).length (bitEncode (permWord q)).length)
      ⟨some (.anchorCopy false), v, boundary (bitEncode (permWord p)) (bitEncode (permWord q)) out⟩
      ⟨some (.comp .initial .copy), w, st (prepared p q out)⟩ := by
  let a := anchor p
  let c := anchor q
  let m := n + 1
  let S := rows (bitEncode (permWord p)) (bitEncode (permWord q)) out
  let A := update S .reference (table a)
  let Q := update A .target (table c)
  let D := update Q .degree (unary m)
  have h₁ := anchor_one p S b false v rfl rfl
  have h₂ := anchor_one q A b true false rfl rfl
  have h₃ := count_run a Q b rfl rfl
  obtain ⟨w, h₄⟩ := inv_run a D b .reference false rfl rfl
  have he : update D .referenceInv (table a⁻¹ ++ D .referenceInv) = prepared p q out := by
    funext k
    cases k <;> simp [D, Q, A, S, rows, prepared, a, c, m]
  simp only [invOut, afterInv] at h₄
  rw [he] at h₄
  have hi := inv_mono m (table a).length (cap m) (table_length_le a)
  have ha : (table a).length ≤ cap m := table_length_le a
  refine ⟨w, (((h₁.trans h₂).trans h₃).trans h₄).mono ?_⟩
  change 2 * (bitEncode (permWord p)).length + 3 + (2 * (bitEncode (permWord q)).length + 3) +
    (6 * (table a).length + 3) + PermutationTableInverse.time m (table a).length ≤ _
  unfold prepTime
  change _ ≤ 2 * (bitEncode (permWord p)).length + 3 + (2 * (bitEncode (permWord q)).length + 3) +
    (6 * cap m + 3) + PermutationTableInverse.time m (cap m)
  omega

/- Uniform swap-mode bound. -/
def swapTime (m lp lq : ℕ) : ℕ :=
  prepTime m lp lq + PermutationTableCompose.time m (cap m) (cap m) + (cap m + 1)

/- Uniform block-mode bound (three inverses total and four compositions total). -/
def blockTime (m lp lq : ℕ) : ℕ :=
  prepTime m lp lq + Rotation.time m + 2 * PermutationTableInverse.time m (cap m) +
    4 * PermutationTableCompose.time m (cap m) (cap m) + (cap m + 1)

/- Swap-relative table from canonical positive row inputs, preserving both rows. -/
theorem run_swap {n : ℕ} (p q : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool) :
    RunLe (prog false)
      (swapTime (n + 1) (bitEncode (permWord p)).length (bitEncode (permWord q)).length)
      ⟨some (.anchorCopy false), v, boundary (bitEncode (permWord p)) (bitEncode (permWord q)) out⟩
      ⟨some .done, false, boundary (bitEncode (permWord p)) (bitEncode (permWord q))
        (table (swapTable p q) ++ out)⟩ := by
  let m := n + 1
  let B := cap m
  let A := (anchor p)⁻¹
  let C := anchor q
  let S := prepared p q out
  let T := update S .output (table (A * C) ++ out)
  obtain ⟨u, h₁⟩ := prepare p q out false v
  obtain ⟨w, h₂⟩ := comp_run A C S false .initial u rfl rfl rfl
  have hT : bounded T B := bounded_put (prepared_bound p q out) _ _ (by simp [used])
  have h₃ := cleanup_run T B false w hT
  have hc := comp_mono m (table A).length (table C).length B (table_length_le A) (table_length_le C)
  refine ((h₁.trans h₂).trans h₃).mono ?_
  change prepTime m (bitEncode (permWord p)).length (bitEncode (permWord q)).length +
    PermutationTableCompose.time m (table A).length (table C).length + (B + 1) ≤
    prepTime m (bitEncode (permWord p)).length (bitEncode (permWord q)).length +
      PermutationTableCompose.time m B B + (B + 1)
  omega

/- Actual block-relative table at the parent's specification, preserving both positive rows,
leaving all scratch empty, and prepending to the output without inspecting its suffix. -/
theorem run_block {n : ℕ} (p q : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool) :
    RunLe (prog true)
      (blockTime (n + 1) (bitEncode (permWord p)).length (bitEncode (permWord q)).length)
      ⟨some (.anchorCopy false), v, boundary (bitEncode (permWord p)) (bitEncode (permWord q)) out⟩
      ⟨some .done, false, boundary (bitEncode (permWord p)) (bitEncode (permWord q))
        (table (relativeBlockTable p q) ++ out)⟩ := by
  let m := n + 1
  let B := cap m
  let a := (anchor p)⁻¹
  let c := anchor q
  let s := swapTable p q
  let r := finRotate m
  let l := r⁻¹ * s
  let t := l * r
  let S₀ := prepared p q out
  let S₁ := update S₀ .relative (table s)
  let S₂ := update S₁ .rotation (table r)
  let S₃ := update S₂ .rotationInv (table r⁻¹)
  let S₄ := update S₃ .relativeInv (table s⁻¹)
  let S₅ := update S₄ .leftProduct (table l)
  let S₆ := update S₅ .middleProduct (table t)
  let S₇ := update S₆ .output (table (t * s⁻¹) ++ out)
  obtain ⟨v₀, h₀⟩ := prepare p q out true v
  obtain ⟨v₁, h₁⟩ := comp_run a c S₀ true .initial v₀ rfl rfl rfl
  obtain ⟨v₂, h₂⟩ := rot_run n S₁ true v₁ rfl
  obtain ⟨v₃, h₃⟩ := inv_run r S₂ true .rotation v₂ rfl rfl
  obtain ⟨v₄, h₄⟩ := inv_run s S₃ true .relative v₃ rfl rfl
  obtain ⟨v₅, h₅⟩ := comp_run r⁻¹ s S₄ true .left v₄ rfl rfl rfl
  obtain ⟨v₆, h₆⟩ := comp_run l r S₅ true .middle v₅ rfl rfl rfl
  obtain ⟨v₇, h₇⟩ := comp_run t s⁻¹ S₆ true .last v₆ rfl rfl rfl
  simp only [afterComp, compOut, ite_true, show S₀ .relative = [] from rfl, List.append_nil] at h₁
  simp only [show S₁ .rotation = [] from rfl, List.append_nil] at h₂
  simp only [afterInv, invOut, show S₂ .rotationInv = [] from rfl, List.append_nil] at h₃
  simp only [afterInv, invOut, show S₃ .relativeInv = [] from rfl, List.append_nil] at h₄
  simp only [afterComp, compOut, show S₄ .leftProduct = [] from rfl, List.append_nil] at h₅
  simp only [afterComp, compOut, show S₅ .middleProduct = [] from rfl, List.append_nil] at h₆
  have ht : bounded S₇ B := by
    apply bounded_put _ _ _ (by simp [used])
    refine bounded_put (bounded_put (bounded_put (bounded_put (bounded_put (bounded_put
      (prepared_bound p q out) _ _ (fun _ => table_length_le s))
        _ _ (fun _ => table_length_le r)) _ _ (fun _ => table_length_le r⁻¹))
        _ _ (fun _ => table_length_le s⁻¹)) _ _ (fun _ => table_length_le l))
        _ _ (fun _ => table_length_le t)
  have h₈ := cleanup_run S₇ B true v₇ ht
  have hb₁ := comp_mono m (table a).length (table c).length B
    (table_length_le a) (table_length_le c)
  have hb₃ := inv_mono m (table r).length B (table_length_le r)
  have hb₄ := inv_mono m (table s).length B (table_length_le s)
  have hb₅ := comp_mono m (table r⁻¹).length (table s).length B
    (table_length_le r⁻¹) (table_length_le s)
  have hb₆ := comp_mono m (table l).length (table r).length B
    (table_length_le l) (table_length_le r)
  have hb₇ := comp_mono m (table t).length (table s⁻¹).length B
    (table_length_le t) (table_length_le s⁻¹)
  rw [block_factor]
  have hPrefix := ((((h₀.trans h₁).trans h₂).trans h₃).trans h₄)
  have hr := ((((hPrefix.trans h₅).trans h₆).trans h₇).trans h₈)
  refine hr.mono ?_
  change prepTime m (bitEncode (permWord p)).length (bitEncode (permWord q)).length +
    PermutationTableCompose.time m (table a).length (table c).length + Rotation.time m +
    PermutationTableInverse.time m (table r).length +
    PermutationTableInverse.time m (table s).length +
    PermutationTableCompose.time m (table r⁻¹).length (table s).length +
    PermutationTableCompose.time m (table l).length (table r).length +
    PermutationTableCompose.time m (table t).length (table s⁻¹).length + (B + 1) ≤
    prepTime m (bitEncode (permWord p)).length (bitEncode (permWord q)).length + Rotation.time m +
      2 * PermutationTableInverse.time m B + 4 * PermutationTableCompose.time m B B + (B + 1)
  omega

/- The swap-relative permutation fixes the added symbol zero. -/
theorem swap_zero {n : ℕ} (p q : Equiv.Perm (Fin n)) : swapTable p q 0 = 0 := by
  have hp : anchor p 0 = 0 := anchored_zero p
  have hq : anchor q 0 = 0 := anchored_zero q
  rw [swapTable, Equiv.Perm.mul_apply, hq]
  change (anchor p).symm 0 = 0
  calc
    (anchor p).symm 0 = (anchor p).symm (anchor p 0) := congrArg _ hp.symm
    _ = 0 := (anchor p).symm_apply_apply 0

/- The chosen mode's exact output and bound. -/
theorem run {n : ℕ} (p q : Equiv.Perm (Fin n)) (b : Bool) (out : List Bool) (v : Bool) :
    let lp := (bitEncode (permWord p)).length
    let lq := (bitEncode (permWord q)).length
    RunLe (prog b) (if b then blockTime (n + 1) lp lq else swapTime (n + 1) lp lq)
      ⟨some (.anchorCopy false), v, boundary (bitEncode (permWord p)) (bitEncode (permWord q)) out⟩
      ⟨some .done, false, boundary (bitEncode (permWord p)) (bitEncode (permWord q))
        (table (if b then relativeBlockTable p q else swapTable p q) ++ out)⟩ := by
  cases b
  · exact run_swap p q out v
  · exact run_block p q out v

/- An embedded call preserves every caller stack outside the relative-table workspace. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} {b : Bool} (hm : Embeds E φ (prog b) M)
    {n : ℕ} (p q : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j))
    (hS : Agree E (boundary (bitEncode (permWord p)) (bitEncode (permWord q)) out) S) :
    let lp := (bitEncode (permWord p)).length
    let lq := (bitEncode (permWord q)).length
    ∃ T, RunLe M (if b then blockTime (n + 1) lp lq else swapTime (n + 1) lp lq)
      ⟨some (φ (.anchorCopy false)), v, S⟩ ⟨some (φ .done), false, T⟩ ∧
      Agree E (boundary (bitEncode (permWord p)) (bitEncode (permWord q))
        (table (if b then relativeBlockTable p q else swapTable p q) ++ out)) T ∧ Frame E S T :=
  runLe_embed φ hm (run p q b out v) hS

end Cslib.Complexity.PermutationRelativeTable
