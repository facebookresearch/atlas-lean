/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationRelativeTable
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationMoveCount
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Relative distance test on canonical permutation tables -/

namespace Cslib.Complexity.PermutationRelativeDistance

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open Cslib.Complexity.PolynomialEncoding
open PermutationOrbitMinimum (table unary)

/- The exact common-degree relative move count. -/
noncomputable def distance {m : ℕ} (a q : Equiv.Perm (Fin m)) : ℕ := moveCount (a⁻¹ * q)

/- The inputs and the named intermediate stacks. -/
inductive Wire | left | right | degree | radius | inverse | product | count | radiusCopy
  | cmpL | cmpR
  deriving DecidableEq

instance : Fintype Wire := Fintype.ofList
  [.left, .right, .degree, .radius, .inverse, .product, .count, .radiusCopy, .cmpL, .cmpR]
  (by intro k; cases k <;> decide)

/- Shared wires plus the private stacks of each subcomponent. -/
inductive K | wire (j : Wire) | temp | inv (j : PermutationTableInverse.K)
  | comp (j : PermutationTableCompose.K) | count (j : PermutationMoveCount.K)
  deriving DecidableEq, Fintype

/- The two verdict labels can be redirected by a larger program. -/
inductive Lab | inv (l : PermutationTableInverse.Lab) | comp (l : PermutationTableCompose.Lab)
  | count (l : PermutationMoveCount.Lab) | copyRadius | restoreRadius | compare | inspect
  | clean (accept : Bool) | done (accept : Bool) | bad
  deriving DecidableEq, Fintype

def base {A : Type} (e : A → K) (h : Injective e) :
    SEmb (fun _ : A => Bool) (fun _ : K => Bool) := ⟨e, h, fun _ => Equiv.refl Bool⟩

def rekey {A : Type} [DecidableEq A]
    (E : SEmb (fun _ : A => Bool) (fun _ : K => Bool)) (a : A) (k : Wire)
    (fresh : ∀ j, E.e j ≠ .wire k) : SEmb (fun _ : A => Bool) (fun _ : K => Bool) where
  e j := if j = a then .wire k else E.e j
  inj x y h := by
    by_cases hx : x = a <;> by_cases hy : y = a
    · exact hx.trans hy.symm
    · have e : K.wire k = E.e y := by simpa [hx, hy] using h
      exact (fresh y e.symm).elim
    · have e : E.e x = K.wire k := by simpa [hx, hy] using h
      exact (fresh x e).elim
    · exact E.inj (by simpa [hx, hy] using h)
  ι _ := Equiv.refl Bool

theorem apart {A : Type} [DecidableEq A]
    {E : SEmb (fun _ : A => Bool) (fun _ : K => Bool)} {a : A} {k j : Wire}
    {h : ∀ t, E.e t ≠ .wire k} (other : ∀ t, E.e t ≠ .wire j) (hne : k ≠ j) :
    ∀ t, (rekey E a k h).e t ≠ .wire j := by
  intro t
  by_cases ht : t = a <;> simp [rekey, ht, other, hne]

def invEmb : SEmb (fun _ : PermutationTableInverse.K => Bool) (fun _ : K => Bool) :=
  let e := base K.inv (fun _ _ => K.inv.inj)
  let a := rekey e .degree .degree (by intro; simp [e, base])
  let b := rekey a PermutationTableInverse.source .left
    (apart (by intro; simp [e, base]) (by decide))
  rekey b .output .inverse (apart (apart (by intro; simp [e, base]) (by decide)) (by decide))

def compEmb : SEmb (fun _ : PermutationTableCompose.K => Bool) (fun _ : K => Bool) :=
  let e := base K.comp (fun _ _ => K.comp.inj)
  let a := rekey e .degree .degree (by intro; simp [e, base])
  let b := rekey a PermutationTableCompose.left .inverse
    (apart (by intro; simp [e, base]) (by decide))
  let c := rekey b .right .right
    (apart (apart (by intro; simp [e, base]) (by decide)) (by decide))
  rekey c .output .product
    (apart (apart (apart (by intro; simp [e, base]) (by decide)) (by decide)) (by decide))

abbrev countInput : PermutationMoveCount.K := .orbit (.lookup .table)

def countEmb : SEmb (fun _ : PermutationMoveCount.K => Bool) (fun _ : K => Bool) :=
  let e := base K.count (fun _ _ => K.count.inj)
  let a := rekey e PermutationMoveCount.degree .degree (by intro; simp [e, base])
  let b := rekey a countInput .product (apart (by intro; simp [e, base]) (by decide))
  rekey b .output .count (apart (apart (by intro; simp [e, base]) (by decide)) (by decide))

def invLabel : PermutationTableInverse.Lab → Lab
  | .done => .comp .copy
  | .bad => .bad
  | l => .inv l

def compLabel : PermutationTableCompose.Lab → Lab
  | .done => .count .init
  | .bad => .bad
  | l => .comp l

def countLabel : PermutationMoveCount.Lab → Lab
  | .done => .copyRadius
  | l => .count l

def cleanupKeys : List Wire := [.inverse, .product, .count, .radiusCopy, .cmpL, .cmpR]

/- Invert the left table, compose with the right, count moves, and compare unary lengths. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .inv l => mapS invEmb invLabel (PermutationTableInverse.prog l)
  | .comp l => mapS compEmb compLabel (PermutationTableCompose.prog l)
  | .count l => mapS countEmb countLabel (PermutationMoveCount.prog l)
  | .copyRadius => moveB (.wire .radius) .temp some id .copyRadius .restoreRadius
  | .restoreRadius => splitB .temp (.wire .radius) (.wire .radiusCopy) some id id
      .restoreRadius .compare
  | .compare => cmpB (.wire .count) (.wire .radiusCopy) (.wire .cmpL) (.wire .cmpR)
      some some id id .compare .inspect .inspect
  | .inspect => .peek (.wire .count) (fun _ o => o.isNone) (.goto .clean)
  | .clean b => cleanS (cleanupKeys.map .wire) (.clean b) (.done b)
  | .done _ | .bad => .halt

private theorem embeds_inv : Embeds invEmb invLabel PermutationTableInverse.prog prog := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | init | restore | loop | find | emit | inc | incBack | clearKey | flush => exact .inl rfl

private theorem embeds_comp : Embeds compEmb compLabel PermutationTableCompose.prog prog := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | copy | restore | loop | split | fuel | fuelBack | cursor | clearKey | lookup | emit | flush =>
    exact .inl rfl

private theorem embeds_count : Embeds countEmb countLabel PermutationMoveCount.prog prog := by
  intro l
  cases l with
  | done => exact .inr rfl
  | init | restore | loop | orbit | bump | inc | incBack | clearKey => exact .inl rfl

abbrev Bank := Wire → List Bool

def st (w : Bank) : K → List Bool
  | .wire i => w i
  | _ => []

def input (a q degree radius : List Bool) : Bank
  | .left => a
  | .right => q
  | .degree => degree
  | .radius => radius
  | _ => []

/- The preserved source stacks: two tables, unary degree, unary radius. -/
def boundary {m : ℕ} (a q : Equiv.Perm (Fin m)) (rad : ℕ) : K → List Bool :=
  st (input (table a) (table q) (unary m) (unary rad))

private theorem st_put (w : Bank) (k : Wire) (x : List Bool) :
    st (update w k x) = update (st w) (.wire k) x := by
  funext j
  cases j with
  | wire i => by_cases h : i = k <;> simp [st, h, update_of_ne]
  | temp | inv | comp | count => simp [st]

private theorem inv_agree {m : ℕ} (a : Equiv.Perm (Fin m)) (w : Bank)
    (hd : w .degree = unary m) (ha : w .left = table a) :
    Agree invEmb (PermutationTableInverse.boundary a (w .inverse)) (st w) := by
  intro k
  cases k with
  | degree | clock | temp | accumulator | output =>
    simp [invEmb, rekey, base, st, hd, PermutationTableInverse.boundary, PermutationTableInverse.st]
  | find j =>
    have h (t : DensestKSubgraph.Internal.KeepOrder.K) :
        DensestKSubgraph.Internal.KeepOrder.st [] [] [] [] t = [] := by
      cases t with
      | temp => rfl
      | word s | work s => cases s <;> rfl
    cases j <;> simp [invEmb, rekey, base, st, ha, PermutationTableInverse.boundary,
      PermutationTableInverse.st, PermutationTableInverse.FindPosition.st, h]

private theorem inv_run {m : ℕ} (a : Equiv.Perm (Fin m)) (w : Bank) (v : Bool)
    (hd : w .degree = unary m) (ha : w .left = table a) :
    ∃ u, RunLe prog (PermutationTableInverse.time m (table a).length)
      ⟨some (.inv .init), v, st w⟩
      ⟨some (.comp .copy), u, st (update w .inverse (table a⁻¹ ++ w .inverse))⟩ := by
  obtain ⟨u, hr⟩ := PermutationTableInverse.run_append a (w .inverse) v
  let T := update w .inverse (table a⁻¹ ++ w .inverse)
  have ht : Agree invEmb (PermutationTableInverse.boundary a (table a⁻¹ ++ w .inverse)) (st T) := by
    have h := inv_agree a T (by simp [T, hd]) (by simp [T, ha])
    simpa [T] using h
  have hf : Frame invEmb (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := invEmb) (st w) .output _
  exact ⟨u, ClosestValidityTools.embed_to embeds_inv hr (inv_agree a w hd ha) ht hf⟩

private theorem comp_agree {m : ℕ} (a q : Equiv.Perm (Fin m)) (w : Bank)
    (hd : w .degree = unary m) (ha : w .inverse = table a) (hq : w .right = table q) :
    Agree compEmb (PermutationTableCompose.boundary a q (w .product)) (st w) := by
  intro j
  cases j with
  | lookup j => cases j <;> simp [compEmb, rekey, base, st, ha,
      PermutationTableCompose.boundary, PermutationTableCompose.st, IndexedLookup.st]
  | right | degree | scan | temp | accumulator | output | cursor =>
    simp [compEmb, rekey, base, st, hd, hq, PermutationTableCompose.boundary,
      PermutationTableCompose.st]

private theorem comp_run {m : ℕ} (a q : Equiv.Perm (Fin m)) (w : Bank) (v : Bool)
    (hd : w .degree = unary m) (ha : w .inverse = table a) (hq : w .right = table q) :
    ∃ u, RunLe prog (PermutationTableCompose.time m (table a).length (table q).length)
      ⟨some (.comp .copy), v, st w⟩
      ⟨some (.count .init), u, st (update w .product (table (a * q) ++ w .product))⟩ := by
  obtain ⟨u, hr⟩ := PermutationTableCompose.run_append a q (w .product) v
  let T := update w .product (table (a * q) ++ w .product)
  have ht : Agree compEmb (PermutationTableCompose.boundary a q (table (a * q) ++ w .product))
      (st T) := by
    have h := comp_agree a q T (by simp [T, hd]) (by simp [T, ha]) (by simp [T, hq])
    simpa [T] using h
  have hf : Frame compEmb (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := compEmb) (st w) .output _
  exact ⟨u, ClosestValidityTools.embed_to embeds_comp hr (comp_agree a q w hd ha hq) ht hf⟩

private theorem count_agree {m : ℕ} (p : Equiv.Perm (Fin m)) (w : Bank)
    (hd : w .degree = unary m) (hp : w .product = table p) :
    Agree countEmb (PermutationMoveCount.boundary p (w .count)) (st w) := by
  intro k
  cases k with
  | clock | scratch => rfl
  | output => exact (List.map_id _).symm
  | orbit k => cases k with
    | degree => simpa [countEmb, rekey, base, st, PermutationMoveCount.boundary,
        PermutationMoveCount.layout, PermutationOrbitMinimum.layout] using hd
    | lookup j => cases j <;> simp [countEmb, rekey, base, st, hp,
        PermutationMoveCount.boundary, PermutationMoveCount.layout,
        PermutationOrbitMinimum.layout, IndexedLookup.st]
    | clock | temp | cursor => rfl
    | order j => cases j with
      | temp => rfl
      | word s | work s => cases s <;> rfl

private theorem count_run {m : ℕ} (p : Equiv.Perm (Fin m)) (w : Bank) (v : Bool)
    (hd : w .degree = unary m) (hp : w .product = table p) :
    RunLe prog (PermutationMoveCount.time m (table p).length)
      ⟨some (.count .init), v, st w⟩
      ⟨some .copyRadius, false, st (update w .count (unary (moveCount p) ++ w .count))⟩ := by
  have hr := PermutationMoveCount.run_append p (w .count) v
  let T := update w .count (unary (moveCount p) ++ w .count)
  have ht : Agree countEmb
      (PermutationMoveCount.boundary p (unary (moveCount p) ++ w .count)) (st T) := by
    have h := count_agree p T (by simp [T, hd]) (by simp [T, hp])
    simpa [T] using h
  have hf : Frame countEmb (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := countEmb) (st w) .output _
  exact ClosestValidityTools.embed_to embeds_count hr (count_agree p w hd hp) ht hf

private theorem rad_run (w : Bank) (rad : ℕ) (h : w .radius = unary rad)
    (he : w .radiusCopy = []) :
    RunLe prog (2 * rad + 2) ⟨some .copyRadius, false, st w⟩
      ⟨some .compare, false, st (update w .radiusCopy (unary rad))⟩ := by
  have hr := ClosestValidityTools.copy_run (M := prog) (a := .wire .radius) (b := .wire .radiusCopy)
    (t := .temp) (first := .copyRadius) (second := .restoreRadius) (next := .compare)
    rfl rfl (by decide) (by decide) (by decide) (st w) false rfl
  have hLen : (st w (.wire .radius)).length = rad := by simp [st, h]
  have hOut : st w (.wire .radius) ++ st w (.wire .radiusCopy) = unary rad := by simp [st, h, he]
  rwa [hLen, hOut, ← st_put] at hr

def compared (w : Bank) (c rad : ℕ) : Bank :=
  let d := min c rad
  update (update (update (update w .count (unary (c - d))) .radiusCopy (unary (rad - d)))
    .cmpL (unary d)) .cmpR (unary d)

private theorem compare_run (w : Bank) (c rad : ℕ) (hc : w .count = unary c)
    (hr : w .radiusCopy = unary rad) (hL : w .cmpL = []) (hR : w .cmpR = []) :
    ∃ u, RunLe prog (min c rad + 2) ⟨some .compare, false, st w⟩
      ⟨some (.clean (decide (c ≤ rad))), u, st (compared w c rad)⟩ := by
  let d := min c rad
  let v := unary d
  let A := unary (c - d)
  let B := unary (rad - d)
  have ha : st w (.wire .count) = v ++ A := by
    change w .count = _
    rw [hc, ← List.replicate_add]
    congr 1
    omega
  have hb : st w (.wire .radiusCopy) = v ++ B := by
    change w .radiusCopy = _
    rw [hr, ← List.replicate_add]
    congr 1
    omega
  obtain ⟨u, U, h₁, hua, hub, huL, huR, huk⟩ := cmpB_prefix (M := prog)
    (a := .wire .count) (b := .wire .radiusCopy) (ta := .wire .cmpL) (tb := .wire .cmpR)
    (da := some) (db := some) (ea := id) (eb := id) (self := .compare)
    (eqL := .inspect) (neL := .inspect) rfl (by constructor <;> decide) v v A v B false (st w)
    ha hb rfl rfl
  let T := st (compared w c rad)
  have hu : U = T := by
    funext k
    cases k with
    | wire j => cases j with
      | count => exact hua
      | radiusCopy => exact hub
      | cmpL => simpa [T, st, compared, v, hL, List.reverse_replicate] using huL
      | cmpR => simpa [T, st, compared, v, hR, List.reverse_replicate] using huR
      | left | right | degree | radius | inverse | product =>
        exact huk _ (by decide) (by decide) (by decide) (by decide)
    | temp | inv | comp | count => exact huk _ (by simp) (by simp) (by simp) (by simp)
  rw [hu] at h₁
  have hz : c - d = 0 ∨ rad - d = 0 := by omega
  have hNo : ¬ ∃ z, (T (.wire .count)).head?.bind some = some z ∧
      (T (.wire .radiusCopy)).head?.bind some = some z := by
    rcases hz with h | h
    · change ¬ ∃ z, A.head?.bind some = some z ∧ B.head?.bind some = some z
      simp [A, h]
    · change ¬ ∃ z, A.head?.bind some = some z ∧ B.head?.bind some = some z
      simp [B, h]
  obtain ⟨z, h₂⟩ := cmpB_last (M := prog) (a := .wire .count) (b := .wire .radiusCopy)
    (ta := .wire .cmpL) (tb := .wire .cmpR) (da := some) (db := some) (ea := id) (eb := id)
    (self := .compare) (eqL := .inspect) (neL := .inspect) rfl u T hNo
  simp only [ite_self] at h₂
  have hEmpty : A.head?.isNone = decide (c ≤ rad) := by
    by_cases h : c ≤ rad
    · simp [A, d, h]
    · have hp : c - d ≠ 0 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
      simp [A, hk, h, List.replicate_succ]
  have h₃ : Run prog 1 ⟨some .inspect, z, T⟩
      ⟨some (.clean (decide (c ≤ rad))), decide (c ≤ rad), T⟩ := by
    apply Run.single
    change (⟨some (.clean A.head?.isNone), A.head?.isNone, T⟩ :
      TM2.Cfg (fun _ : K => Bool) Lab Bool) = _
    rw [hEmpty]
  have hLen : v.length = d := List.length_replicate
  rw [hLen] at h₁
  exact ⟨_, ((h₁.trans h₂).trans h₃).le (by change d + 1 + 1 ≤ d + 2; omega)⟩

private theorem cleanup_run (w : Bank) (B : ℕ) (ok v : Bool)
    (hw : ∀ k ∈ cleanupKeys, (w k).length ≤ B) :
    RunLe prog (B + 1) ⟨some (.clean ok), v, st w⟩
      ⟨some (.done ok), false, st (input (w .left) (w .right) (w .degree) (w .radius))⟩ := by
  have hr := clean_run (M := prog) (self := .clean ok) (next := .done ok)
    rfl (by decide) B v (st w) (by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      exact hw j hj)
  have he : (fun k => if k ∈ cleanupKeys.map K.wire then [] else st w k) =
      st (input (w .left) (w .right) (w .degree) (w .radius)) := by
    funext k
    cases k with
    | wire j => cases j <;> simp [cleanupKeys, st, input]
    | temp | inv | comp | count => simp [cleanupKeys, st]
  rwa [he] at hr

/- Exact polynomial upper bound in the degree, source table lengths, and unary radius. -/
def time (m leftBits rightBits rad : ℕ) : ℕ :=
  let B := m * (2 * m + 1)
  PermutationTableInverse.time m leftBits + PermutationTableCompose.time m B rightBits +
    PermutationMoveCount.time m B + 3 * rad + B + 2 * m + 5

/- Actual bounded run to the exact distance verdict. Both source tables and both unary
parameters are unchanged; all auxiliary stacks are empty again. -/
theorem run {m : ℕ} (a q : Equiv.Perm (Fin m)) (rad : ℕ) (v : Bool) :
    RunLe prog (time m (table a).length (table q).length rad)
      ⟨some (.inv .init), v, boundary a q rad⟩
      ⟨some (.done (decide (distance a q ≤ rad))), false, boundary a q rad⟩ := by
  let S := input (table a) (table q) (unary m) (unary rad)
  let I := update S .inverse (table a⁻¹)
  let p := a⁻¹ * q
  let P := update I .product (table p)
  let c := moveCount p
  let C := update P .count (unary c)
  let R := update C .radiusCopy (unary rad)
  let T := compared R c rad
  let B := m * (2 * m + 1)
  obtain ⟨u, h₁⟩ := inv_run a S v rfl rfl
  simp only [show S .inverse = [] from rfl, List.append_nil] at h₁
  obtain ⟨w, h₂⟩ := comp_run a⁻¹ q I u rfl rfl rfl
  simp only [show I .product = [] from rfl, List.append_nil] at h₂
  have h₃ := count_run p P w rfl rfl
  simp only [show P .count = [] from rfl, List.append_nil] at h₃
  have h₄ := rad_run C rad rfl rfl
  obtain ⟨z, h₅⟩ := compare_run R c rad rfl rfl rfl rfl
  have hc : c ≤ m := by
    change moveCount p ≤ m
    rw [← executableMoveCount_eq]
    exact Nat.sub_le _ _
  have hi : (table a⁻¹).length ≤ B := PermutationSuccessorSeed.table_length_le _
  have hp : (table p).length ≤ B := PermutationSuccessorSeed.table_length_le _
  have hB : ∀ j ∈ cleanupKeys, (T j).length ≤ rad + B + m := by
    intro j hj
    cases j <;> simp_all [T, compared, R, C, P, I, S, cleanupKeys, List.length_replicate] <;> omega
  have h₆ := cleanup_run T (rad + B + m) (decide (c ≤ rad)) z hB
  have hM : PermutationMoveCount.time m (table p).length ≤ PermutationMoveCount.time m B := by
    unfold PermutationMoveCount.time PermutationMoveCount.roundTime
      PermutationOrbitMinimum.time PermutationOrbitMinimum.roundTime
    gcongr
  have hC : PermutationTableCompose.time m (table a⁻¹).length (table q).length ≤
      PermutationTableCompose.time m B (table q).length := by
    unfold PermutationTableCompose.time PermutationTableCompose.roundTime
    gcongr
  have h := (((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆)
  refine h.mono ?_
  unfold time
  change _ ≤ PermutationTableInverse.time m (table a).length +
    PermutationTableCompose.time m B (table q).length + PermutationMoveCount.time m B +
      3 * rad + B + 2 * m + 5
  omega

/- The complete caller stack layout is preserved when the test is embedded. -/
theorem run_embedded {J A : Type} [DecidableEq J]
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → A}
    {M : A → TM2.Stmt (fun _ : J => Bool) A Bool} (hm : Embeds E φ prog M)
    {m : ℕ} (a q : Equiv.Perm (Fin m)) (rad : ℕ) (v : Bool)
    (S : J → List Bool) (hS : Agree E (boundary a q rad) S) :
    RunLe M (time m (table a).length (table q).length rad) ⟨some (φ (.inv .init)), v, S⟩
      ⟨some (φ (.done (decide (distance a q ≤ rad)))), false, S⟩ :=
  ClosestValidityTools.embed_to hm (run a q rad v) hS hS (fun _ _ => rfl)

end Cslib.Complexity.PermutationRelativeDistance
