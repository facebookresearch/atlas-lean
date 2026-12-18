/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.Program
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.EmitEdge
public import CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal.Scans
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy

/-!
Serialize the matching groups in order, with one group per variable and polarity.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal

/- Duplicate a unary counter onto several stacks without consuming the original. -/

open Turing Function MetaMathlibExt.TM2Program

namespace UnaryCopy

variable {K Λ : Type} [DecidableEq K] {Γ : K → Type}

/- Move the counter to empty scratch, then restore the original and fill all targets. -/
theorem run {M : Λ → TM2.Stmt Γ Λ Bool} {a t : K} {u : Γ a} {ut : Γ t}
    {ps : List (Σ k, Γ k)} {first mid next : Λ}
    (ha : a ∉ ps.keys) (ht : t ∉ ps.keys) (hat : a ≠ t) (hps : ps.NodupKeys)
    (h₁ : M first = xfer a [⟨t, ut⟩] first mid)
    (h₂ : M mid = xfer t (⟨a, u⟩ :: ps) mid next)
    (n : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hcnt : S a = cnt u n) (h_empty : S t = []) :
    Run M (n + 1 + (n + 1)) ⟨some first, v, S⟩ ⟨some next, false, addU ps n S⟩ := by
  let T := addU [⟨t, ut⟩] n (update S a [])
  have hp : a ∉ ([(⟨t, ut⟩ : Σ k, Γ k)]).keys := by simpa using hat
  have hfst : Run M (n+1) ⟨some first,v,S⟩ ⟨some mid,false,T⟩ :=
    xfer_run h₁ (single_nodupKeys ut) hp u n v S hcnt
  have hTt : T t = cnt ut n := by
    dsimp only [T]
    rw [addU_single_self, update_of_ne hat.symm, h_empty, List.append_nil]
  have hTa : T a = [] := by
    dsimp only [T]
    rw [addU_single_ne _ _ _ hat, update_self]
  have hT (k : K) (hka : k ≠ a) (hkt : k ≠ t) : T k = S k := by
    dsimp only [T]
    rw [addU_single_ne _ _ _ hkt, update_of_ne hka]
  have hd : (⟨a, u⟩ :: ps).NodupKeys := List.nodupKeys_cons.mpr ⟨ha,hps⟩
  have hs : t ∉ (⟨a,u⟩ :: ps).keys := by simpa [hat.symm] using ht
  have e : addU (⟨a,u⟩ :: ps) n (update T t []) = addU ps n S := by
    funext k
    by_cases ka : k = a
    · subst k
      rw [addU_of_not_mem ha, hcnt]
      simp only [addU, List.dlookup_cons_eq, Option.elim_some, update_of_ne hat, hTa,
        List.append_nil]
    by_cases kt : k = t
    · subst k
      rw [addU_of_not_mem hs, addU_of_not_mem ht, update_self, h_empty]
    · simp only [addU, List.dlookup_cons_ne ps ⟨a,u⟩ ka, update_of_ne kt, hT k ka kt]
  have hlast := xfer_run h₂ hd hs ut n false T hTt
  rw [e] at hlast
  exact hfst.trans hlast

end UnaryCopy

/- Canonical incidence frames from a preserved unary index. -/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)
open Cslib.Complexity.DensestKSubgraph.Internal

namespace GroupedIncidence

inductive K | index | spare | edge (k : EmitEdge.K) deriving DecidableEq
inductive Lab | copy | restore | odd | edge (l : EmitEdge.Lab) | done deriving DecidableEq

@[reducible] def Γ : K → Type
  | .index | .spare => Sym
  | .edge k => EmitEdge.Γ k

abbrev U := EmitSS.U
abbrev headK := K.edge (.local .A)
abbrev tailK := K.edge .second

def slot : SEmb EmitEdge.Γ Γ where
  e := K.edge
  inj _ _ h := K.edge.inj h
  ι _ := Equiv.refl _

def relabel : EmitEdge.Lab → Lab
  | .done => .done
  | l => .edge l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .copy => xfer .index [⟨.spare, U⟩, ⟨headK, U⟩, ⟨tailK, U⟩] .copy .restore
  | .restore => xfer .spare [⟨.index, U⟩, ⟨headK, U⟩, ⟨tailK, U⟩] .restore .odd
  | .odd => incr tailK U (.edge (.code false (.emit .hv)))
  | .edge l => mapS slot relabel (EmitEdge.prog l)
  | .done => .halt

private theorem embeds : Embeds slot relabel EmitEdge.prog prog := by
  intro l
  cases l with
  | code | frame | write => exact Or.inl rfl
  | done => exact Or.inr rfl

def st (idx spare a b : ℕ) (out : List Bool) : ∀ k : K, List (Γ k)
  | .index => cnt U idx
  | .spare => cnt U spare
  | .edge (.local .A) => cnt U a
  | .edge .second => cnt U b
  | .edge .output => out
  | .edge _ => []

private theorem copies (i : ℕ) (o : List Bool) (v : Bool) :
    Run prog (i + 1) ⟨some .copy, v, st i 0 0 0 o⟩ ⟨some .restore, false, st 0 i i i o⟩ := by
  let ps : List (Σ k, Γ k) := [⟨.spare, U⟩, ⟨headK, U⟩, ⟨tailK, U⟩]
  have hr := xfer_run (M := prog) (self := Lab.copy) (next := Lab.restore) (k := K.index)
    (ps := ps) rfl (by simp [ps, List.NodupKeys]) (by decide) U i v (st i 0 0 0 o) rfl
  have eq : addU ps i (update (st i 0 0 0 o) .index []) = st 0 i i i o := by
    funext k
    cases k with
    | index | spare => simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
    | edge k =>
      cases k with
      | «local» k => cases k <;> simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
      | second | buffer | output => simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
  rwa [eq] at hr

private theorem restores (i : ℕ) (o : List Bool) :
    Run prog (i + 1) ⟨some .restore, false, st 0 i i i o⟩
      ⟨some .odd, false, st i 0 (i+i) (i+i) o⟩ := by
  let ps : List (Σ k, Γ k) := [⟨.index, U⟩, ⟨headK, U⟩, ⟨tailK, U⟩]
  have hr := xfer_run (M := prog) (self := Lab.restore) (next := Lab.odd) (k := K.spare)
    (ps := ps) rfl (by simp [ps, List.NodupKeys]) (by decide) U i false (st 0 i i i o) rfl
  have eq : addU ps i (update (st 0 i i i o) .spare []) = st i 0 (i+i) (i+i) o := by
    funext k
    cases k with
    | index | spare => simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
    | edge k =>
      cases k with
      | «local» k => cases k <;> simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
      | second | buffer | output => simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
  rwa [eq] at hr

private theorem increments (i : ℕ) (o : List Bool) :
    Run prog 1 ⟨some .odd, false, st i 0 (i+i) (i+i) o⟩
      ⟨some (.edge (.code false (.emit .hv))), false, st i 0 (i+i) (i+i+1) o⟩ := by
  have hr := incr_run_cnt (M := prog) (self := Lab.odd) (k := tailK) (u := U)
    (next := Lab.edge (.code false (.emit .hv))) rfl false
    (S := st i 0 (i+i) (i+i) o) (n := i+i) rfl
  have eq : update (st i 0 (i+i) (i+i) o) tailK (cnt U (i+i+1)) = st i 0 (i+i) (i+i+1) o := by
    funext k; cases k with
    | index | spare => rfl
    | edge k => cases k with
      | «local» k => cases k <;> rfl
      | second | buffer | output => rfl
  rwa [eq] at hr

/- Encode the one list entry `(2*i, 2*i+1)` and preserve the input counter. -/
theorem run (i : ℕ) (o : List Bool) (v : Bool) :
    ∃ v', RunLe prog (2860*i + 1340) ⟨some .copy, v, st i 0 0 0 o⟩
      ⟨some .done, v', st i 0 0 0 (delimit (bitEncode (2*i, 2*i+1)) ++ o)⟩ := by
  let X := st i 0 (i+i) (i+i+1) o
  let S := fun k => X (.edge k)
  obtain ⟨w, R, hr, ho, ha, hs, hh, ht, hx, hO, hb, hkeep⟩ :=
    EmitEdge.run (i+i) (i+i+1) o false S rfl rfl rfl rfl rfl rfl rfl rfl
  have agree : Agree slot S X := by intro k; exact (List.map_id _).symm
  obtain ⟨Y, hY, hagree, frame⟩ := runLe_embed (φ := relabel) embeds hr agree
  have he (k : EmitEdge.K) : Y (.edge k) = R k := (hagree k).trans (List.map_id _)
  have hout : Y = st i 0 0 0 (delimit (bitEncode (2*i, 2*i+1)) ++ o) := by
    funext k
    cases k with
    | index =>
      exact frame _ (by intro a; exact K.noConfusion)
    | spare => exact frame _ (by intro a; exact K.noConfusion)
    | edge k =>
      rw [he]
      cases k with
      | «local» k =>
        cases k <;> first | exact ha | exact hh | exact ht | exact hx | exact hO |
          exact hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)
      | second => exact hs
      | buffer => exact hb
      | output => simpa only [st, two_mul] using ho
  rw [hout] at hY
  have hprefix := (copies i o v).trans ((restores i o).trans (increments i o))
  exact ⟨w, ((hprefix.le le_rfl).trans hY).mono (by omega)⟩

end GroupedIncidence

/- Convert a reversed row-selection mask into correctly oriented incidence frames. -/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)

namespace GroupedMaskedEdges

inductive K | mask | aux (k : GroupedIncidence.K) deriving DecidableEq
inductive Lab | head | dec (keep : Bool) | aux (l : GroupedIncidence.Lab) | done
  deriving DecidableEq

@[reducible] def Γ : K → Type
  | .mask => Bool
  | .aux k => GroupedIncidence.Γ k

abbrev idx := K.aux .index
abbrev U := EmitSS.U

def st (bs : List Bool) (i : ℕ) (o : List Bool) : ∀ k : K, List (Γ k)
  | .mask => bs
  | .aux k => GroupedIncidence.st i 0 0 0 o k

def emb : SEmb GroupedIncidence.Γ Γ where
  e := K.aux
  inj _ _ h := K.aux.inj h
  ι _ := Equiv.refl _

def lab : GroupedIncidence.Lab → Lab
  | .done => .head
  | l => .aux l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .head => .peek .mask (fun _ o => o.isSome) <| .branch id
      (.pop .mask (fun _ o => o.getD false) (.goto Lab.dec)) (.goto fun _ => .done)
  | .dec b => .pop idx (fun v _ => v) (.goto fun _ => if b then .aux .copy else .head)
  | .aux l => mapS emb lab (GroupedIncidence.prog l)
  | .done => .halt

private theorem embeds : Embeds emb lab GroupedIncidence.prog prog := by
  intro l
  cases l with
  | copy | restore | odd | edge => exact Or.inl rfl
  | done => exact Or.inr rfl

private theorem update_mask (w w' : List Bool) (i : ℕ) (o : List Bool) :
    update (st w i o) .mask w' = st w' i o := by
  funext k; cases k <;> rfl

private theorem update_index (w : List Bool) (i j : ℕ) (o : List Bool) :
    update (st w i o) idx (cnt U j) = st w j o := by
  funext k
  cases k with
  | mask => rfl
  | aux a => cases a with
    | index | spare => rfl
    | edge e => cases e with
      | «local» k => cases k <;> rfl
      | second | buffer | output => rfl

private theorem read_mask (b v : Bool) (w : List Bool) (i : ℕ) (o : List Bool) :
    Run prog 1 ⟨some .head, v, st (b :: w) i o⟩ ⟨some (.dec b), b, st w i o⟩ := by
  apply Run.single
  change (⟨some (.dec b), b, update (st (b :: w) i o) .mask w⟩ : TM2.Cfg Γ Lab Bool) = _
  rw [update_mask]

private theorem lower (b : Bool) (w : List Bool) (i : ℕ) (o : List Bool) :
    Run prog 1 ⟨some (.dec b), b, st w (i + 1) o⟩
       ⟨some (if b then Lab.aux .copy else Lab.head), b, st w i o⟩ := by
  apply Run.single
  change (⟨some (if b then Lab.aux .copy else Lab.head), b, update (st w (i+1) o) idx
    (cnt U i)⟩ : TM2.Cfg Γ Lab Bool) = _
  rw [update_index]

def entry (i : ℕ) : List Bool := delimit (bitEncode (2*i, 2*i+1))

def payload : List Bool → ℕ → List Bool
  | [], _ => []
  | b :: bs, n => (if b then entry n else []) ++ payload bs (n + 1)

private theorem payload_append (a b : List Bool) (n : ℕ) :
    payload (a ++ b) n = payload a n ++ payload b (n + a.length) := by
  induction a generalizing n with
  | nil => simp [payload]
  | cons x xs ih => simp [payload, ih, List.append_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem emit (mask : List Bool) (i : ℕ) (o : List Bool) :
    ∃ v', RunLe prog (2860 * i + 1340) ⟨some (.aux .copy), true, st mask i o⟩
      ⟨some .head, v', st mask i (entry i ++ o)⟩ := by
  obtain ⟨v', h⟩ := GroupedIncidence.run i o true
  have hA : Agree emb (GroupedIncidence.st i 0 0 0 o) (st mask i o) := by
    intro k; exact (List.map_id _).symm
  obtain ⟨Y, hr, ha, hf⟩ := runLe_embed (φ := lab) embeds h hA
  have hY : Y = st mask i (entry i ++ o) := by
    funext k
    cases k with
    | mask => exact hf _ (by intro a; exact K.noConfusion)
    | aux k => exact (ha k).trans (List.map_id _)
  rw [hY] at hr
  exact ⟨v', hr⟩

/- Pop the descending mask, prepend every selected frame, and restore the base counter. -/
theorem run (mask : List Bool) (base cap : ℕ) (v : Bool) (out : List Bool)
    (hcap : base + mask.length ≤ cap) :
    RunLe prog ((2860 * cap + 1342) * mask.length + 1)
      ⟨some .head, v, st mask (base + mask.length) out⟩
      ⟨some .done, false, st [] base (payload mask.reverse base ++ out)⟩ := by
  induction mask generalizing v out with
  | nil =>
    have h : Run prog 1 ⟨some .head, v, st [] base out⟩
        ⟨some .done, false, st [] base out⟩ := Run.single rfl
    simpa [payload] using h.le (show 1 ≤ 1 from le_rfl)
  | cons b bs ih =>
    let i := base + bs.length
    have hcap' : i ≤ cap := by dsimp [i]; simp at hcap; omega
    have hi : base + (b :: bs).length = i + 1 := by simp [i, Nat.add_assoc]
    have hr := (read_mask b v bs (i+1) out).trans (lower b bs i out)
    have hout : payload (b :: bs).reverse base ++ out =
        payload bs.reverse base ++ ((if b then entry i else []) ++ out) := by
      simp [List.reverse_cons, payload_append, i, payload, List.append_assoc]
    rw [hi, hout]
    cases b
    · have h := (hr.le le_rfl).trans (ih false out hcap')
      exact h.mono (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega)
    · obtain ⟨a, ha⟩ := emit bs i out
      have h := ((hr.le le_rfl).trans ha).trans (ih a (entry i ++ out) hcap')
      exact h.mono (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega)

end GroupedMaskedEdges

/- One group of a dense Boolean covering reduction, from scan to framed output. -/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)

namespace GroupedEmitGroup

open DenseLiteralColumn (slotMatches)

inductive K
  | scan (k : DenseLiteralColumn.K) | edge (k : GroupedIncidence.K)
  | marker | buffer | groups
  deriving DecidableEq

inductive Lab
  | scan (l : DenseLiteralColumn.Lab) | clearSpent | clearLeft
  | mask (l : GroupedMaskedEdges.Lab) | dropBase | moveMarker
  | edge (l : GroupedIncidence.Lab) | frame | pushGroup | done
  deriving DecidableEq

@[reducible] def Γ : K → Type
  | .scan k => DenseLiteralColumn.Γ k
  | .edge k => GroupedIncidence.Γ k
  | .marker => Sym
  | .buffer | .groups => Bool

abbrev outK := K.edge (.edge .output)
abbrev indexK := K.edge .index
abbrev U := EmitSS.U

def scanEmb : SEmb DenseLiteralColumn.Γ Γ where
  e := K.scan
  inj _ _ h := K.scan.inj h
  ι _ := Equiv.refl _

def edgeEmb : SEmb GroupedIncidence.Γ Γ where
  e := K.edge
  inj _ _ h := K.edge.inj h
  ι _ := Equiv.refl _

def maskSlot : GroupedMaskedEdges.K → K
  | .mask => .scan .output
  | .aux k => .edge k

def maskEmb : SEmb GroupedMaskedEdges.Γ Γ where
  e := maskSlot
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases k <;> exact Equiv.refl _

def scanLabel : DenseLiteralColumn.Lab → Lab
  | .done => .clearSpent
  | l => .scan l

def maskLabel : GroupedMaskedEdges.Lab → Lab
  | .done => .dropBase
  | l => .mask l

def edgeLabel : GroupedIncidence.Lab → Lab
  | .done => .frame
  | l => .edge l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .scan l => mapS scanEmb scanLabel (DenseLiteralColumn.prog l)
  | .clearSpent => xfer (.scan .spent) [] .clearSpent .clearLeft
  | .clearLeft => xfer (.scan .leftN) [] .clearLeft (.mask .head)
  | .mask l => mapS maskEmb maskLabel (GroupedMaskedEdges.prog l)
  | .dropBase => xfer indexK [] .dropBase .moveMarker
  | .moveMarker => xfer .marker [⟨indexK, U⟩] .moveMarker (.edge .copy)
  | .edge l => mapS edgeEmb edgeLabel (GroupedIncidence.prog l)
  | .frame => emitFrame outK .buffer some id .frame .pushGroup
  | .pushGroup => moveB .buffer .groups some id .pushGroup .done
  | .done => .halt

private theorem scan_embeds : Embeds scanEmb scanLabel DenseLiteralColumn.prog prog := by
  intro l; cases l with
  | first | second | slot | reset => exact Or.inl rfl
  | done => exact Or.inr rfl

private theorem mask_embeds : Embeds maskEmb maskLabel GroupedMaskedEdges.prog prog := by
  intro l; cases l with
  | head | dec | aux => exact Or.inl rfl
  | done => exact Or.inr rfl

private theorem edge_embeds : Embeds edgeEmb edgeLabel GroupedIncidence.prog prog := by
  intro l; cases l with
  | copy | restore | odd | edge => exact Or.inl rfl
  | done => exact Or.inr rfl

def st (w : List Bool) (l u : ℕ) (mask : List Bool) (idx : ℕ) (raw : List Bool)
    (marker : ℕ) (buf out : List Bool) : ∀ k : K, List (Γ k)
  | .scan k => DenseLiteralColumn.st w l u mask k
  | .edge k => GroupedIncidence.st idx 0 0 0 raw k
  | .marker => cnt U marker
  | .buffer => buf
  | .groups => out

private theorem scanRun (b v : Bool) (w : List Bool) (idx marker : ℕ) (out : List Bool) :
    ∃ l u, l + u = marker + 1 ∧ RunLe prog ((marker + 4) * w.length + 1)
      ⟨some (.scan (.first b false)), v, st w (marker + 1) 0 [] idx [] marker [] out⟩
      ⟨some .clearSpent, false,
        st [] l u (((DenseSAT.decodeCNF w).map (slotMatches marker b)).reverse)
          idx [] marker [] out⟩ := by
  have hcol := DenseLiteralColumn.column_eq marker b w []
  change DenseLiteralColumn.column b (marker + 1) w (marker + 1) false = _ at hcol
  obtain ⟨l,u,hlu,h⟩ := DenseLiteralColumn.run w b false v (marker + 1) (marker + 1) 0 [] (by simp)
  simp only [hcol, List.append_nil] at h
  let X := st w (marker + 1) 0 [] idx [] marker [] out
  let bits := ((DenseSAT.decodeCNF w).map (slotMatches marker b)).reverse
  have hA : Agree scanEmb (DenseLiteralColumn.st w (marker + 1) 0 []) X := by
    intro k; exact (List.map_id _).symm
  obtain ⟨Y, hr, ha, hf⟩ := runLe_embed (φ := scanLabel) scan_embeds h hA
  have hY : Y = st [] l u bits idx [] marker [] out := by
    funext k
    cases k with
    | scan k => exact (ha k).trans (List.map_id _)
    | edge _ | marker | buffer | groups => exact hf _ (by intro a; exact K.noConfusion)
  rw [hY] at hr
  refine ⟨l,u,hlu, ?_⟩
  have ha' : marker + 1 + 3 = marker + 4 := by omega
  simpa only [scanLabel, ha'] using hr

private theorem clear_of_col (l u idx marker : ℕ) (bits out : List Bool) :
    Run prog (u + 1 + (l + 1))
      ⟨some .clearSpent, false, st [] l u bits idx [] marker [] out⟩
      ⟨some (.mask .head), false, st [] 0 0 bits idx [] marker [] out⟩ := by
  have h₁ := xfer_run (M := prog) (self := Lab.clearSpent) (next := Lab.clearLeft)
    (k := K.scan .spent) (ps := []) rfl (by simp) (by simp) true u false
    (st [] l u bits idx [] marker [] out) rfl
  have h₂ := xfer_run (M := prog) (self := Lab.clearLeft) (next := Lab.mask .head)
    (k := K.scan .leftN) (ps := []) rfl (by simp) (by simp) true l false
    (st [] l 0 bits idx [] marker [] out) rfl
  have h₁' : addU ([] : List (Σ k, Γ k)) u
      (update (st [] l u bits idx [] marker [] out) (.scan .spent) []) =
        st [] l 0 bits idx [] marker [] out := by
    funext k
    cases k with
    | scan k => cases k <;> rfl
    | edge _ | marker | buffer | groups => rfl
  have h₂' : addU ([] : List (Σ k, Γ k)) l
      (update (st [] l 0 bits idx [] marker [] out) (.scan .leftN) []) =
        st [] 0 0 bits idx [] marker [] out := by
    funext k
    cases k with
    | scan k => cases k <;> rfl
    | edge _ | marker | buffer | groups => rfl
  rw [h₁'] at h₁; rw [h₂'] at h₂
  exact h₁.trans h₂

private theorem maskRun (base marker : ℕ) (bits out : List Bool) :
    RunLe prog ((2860 * (base + bits.length) + 1342) * bits.length + 1)
      ⟨some (.mask .head), false, st [] 0 0 bits (base + bits.length) [] marker [] out⟩
      ⟨some .dropBase, false,
        st [] 0 0 [] base (GroupedMaskedEdges.payload bits.reverse base) marker [] out⟩ := by
  have h := GroupedMaskedEdges.run bits base (base + bits.length) false [] le_rfl
  rw [List.append_nil] at h
  let X := st [] 0 0 bits (base+bits.length) [] marker [] out
  have hs : Agree maskEmb (GroupedMaskedEdges.st bits (base+bits.length) []) X := by
    intro k; cases k <;> exact (List.map_id _).symm
  obtain ⟨Y, hr, ha, hf⟩ := runLe_embed (φ := maskLabel) mask_embeds h hs
  have hY : Y = st [] 0 0 [] base (GroupedMaskedEdges.payload bits.reverse base) marker [] out := by
    funext k
    cases k with
    | edge k => exact (ha (.aux k)).trans (List.map_id _)
    | marker | buffer | groups => exact hf _ (by intro a; cases a <;> exact K.noConfusion)
    | scan k =>
      cases k with
      | output => exact (ha .mask).trans (List.map_id _)
      | inp | spent | leftN =>
        exact hf _ (by intro a; cases a with | mask => decide | aux e => exact K.noConfusion)
  rw [hY] at hr
  exact hr

private theorem markerReady (idx marker : ℕ) (raw out : List Bool) :
    Run prog (idx + 1 + (marker + 1))
      ⟨some .dropBase, false, st [] 0 0 [] idx raw marker [] out⟩
      ⟨some (.edge .copy), false, st [] 0 0 [] marker raw 0 [] out⟩ := by
  have h₁ := xfer_run (M := prog) (self := Lab.dropBase) (next := Lab.moveMarker)
    (k := indexK) (ps := []) rfl (by simp) (by simp) U idx false
    (st [] 0 0 [] idx raw marker [] out) rfl
  have eq₁ : addU ([] : List (Σ k, Γ k)) idx
      (update (st [] 0 0 [] idx raw marker [] out) indexK []) =
        st [] 0 0 [] 0 raw marker [] out := by
    funext k
    cases k with
    | edge e => cases e with
      | index | spare => rfl
      | edge e => cases e with
        | «local» k => cases k <;> rfl
        | second | buffer | output => rfl
    | scan _ | marker | buffer | groups => rfl
  rw [eq₁] at h₁
  have h₂ := xfer_run (M := prog) (self := Lab.moveMarker) (next := Lab.edge .copy)
    (k := K.marker) (ps := [⟨indexK, U⟩]) rfl (single_nodupKeys U) (by decide) U marker false
    (st [] 0 0 [] 0 raw marker [] out) rfl
  have eq₂ : addU [⟨indexK, U⟩] marker
      (update (st [] 0 0 [] 0 raw marker [] out) .marker []) =
        st [] 0 0 [] marker raw 0 [] out := by
    funext k
    cases k with
    | edge e => cases e with
      | index =>
        rw [addU_single_self]
        change cnt U marker ++ [] = cnt U marker
        rw [List.append_nil]
      | spare => rw [addU_single_ne _ _ _ (by decide : K.edge .spare ≠ indexK)]; rfl
      | edge e =>
        rw [addU_single_ne _ _ _ (fun h => GroupedIncidence.K.noConfusion (K.edge.inj h))]
        cases e with
        | «local» k => cases k <;> rfl
        | second | buffer | output => rfl
    | scan k => rw [addU_single_ne _ _ _ (fun h => K.noConfusion h)]; rfl
    | marker | buffer | groups => rw [addU_single_ne _ _ _ (by decide)]; rfl
  rw [eq₂] at h₂
  exact h₁.trans h₂

private theorem addMarker (i : ℕ) (raw out : List Bool) :
    ∃ v, RunLe prog (2860*i + 1340) ⟨some (.edge .copy), false, st [] 0 0 [] i raw 0 [] out⟩
      ⟨some .frame, v, st [] 0 0 [] i (GroupedMaskedEdges.entry i ++ raw) 0 [] out⟩ := by
  obtain ⟨v, h⟩ := GroupedIncidence.run i raw false
  have he : Agree edgeEmb (GroupedIncidence.st i 0 0 0 raw) (st [] 0 0 [] i raw 0 [] out) := by
    intro k; exact (List.map_id _).symm
  obtain ⟨Y,hY,ha,hf⟩ := runLe_embed (φ := edgeLabel) edge_embeds h he
  have hy : Y = st [] 0 0 [] i (GroupedMaskedEdges.entry i ++ raw) 0 [] out := by
    funext k
    cases k with
    | edge k => exact (ha k).trans (List.map_id _)
    | scan _ | marker | buffer | groups => exact hf _ (by intro a; exact K.noConfusion)
  rw [hy] at hY
  exact ⟨v,hY⟩

private theorem frameGroup (i : ℕ) (raw out : List Bool) (v : Bool) :
    ∃ v', Run prog (raw.length + 1 + ((delimit raw).length + 1))
      ⟨some .frame, v, st [] 0 0 [] i raw 0 [] out⟩
      ⟨some .done, v', st [] 0 0 [] i [] 0 [] (delimit raw ++ out)⟩ := by
  let X := st [] 0 0 [] i raw 0 [] out
  obtain ⟨Y,hr,ho,hb,hf⟩ := emitFrame_run (M := prog) (a := outK) (b := K.buffer)
    (self := Lab.frame) (next := Lab.pushGroup) (d := some) (g := id) rfl (by decide)
    id (fun _ => rfl) raw [] v X rfl (by simp [X,st,GroupedIncidence.st])
  have hb' : Y .buffer = (delimit raw).reverse := by
    rw [hb]; simp [X,st]
  obtain ⟨v', Z, hz, hzb, hzo, hzf⟩ := moveB_run (M := prog) (a := K.buffer) (b := K.groups)
    (self := Lab.pushGroup) (next := Lab.done) (d := some) (g := id)
    rfl (by decide) (delimit raw).reverse (delimit raw).reverse [] false Y
    (by simpa only [List.append_nil] using hb') rfl rfl
  have hZ : Z = st [] 0 0 [] i [] 0 [] (delimit raw ++ out) := by
    funext k
    by_cases a : k = K.buffer
    · subst k; exact hzb
    by_cases b : k = K.groups
    · subst k
      rw [hzo, hf _ (by decide) (by decide)]
      simp [X, st]
    rw [hzf _ a b]
    by_cases c : k = outK
    · subst k; exact ho
    rw [hf _ c a]
    cases k with
    | edge e => cases e with
      | index | spare => rfl
      | edge e => cases e with
        | «local» k => cases k <;> rfl
        | second | buffer => rfl
        | output => exact (c rfl).elim
    | groups => exact (b rfl).elim
    | scan _ | marker | buffer => rfl
  rw [hZ, List.length_reverse] at hz
  exact ⟨v', hr.trans hz⟩

private theorem length_entry_le (i : ℕ) : (GroupedMaskedEdges.entry i).length ≤ 12*i + 5 := by
  rw [GroupedMaskedEdges.entry, length_delimit,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_pair_nat_length]
  simp only
  have h₁ := EmitSS.encodeNat_length_le (2*i)
  have h₂ := EmitSS.encodeNat_length_le (2*i+1)
  simp only [MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at h₁ h₂
  omega

private theorem length_payload_le (mask : List Bool) (base cap : ℕ)
    (hcap : base + mask.length ≤ cap) :
    (GroupedMaskedEdges.payload mask base).length ≤ (12*cap+5)*mask.length := by
  induction mask generalizing base with
  | nil => simp [GroupedMaskedEdges.payload]
  | cons a mask ih =>
    have hi := ih (base+1) (by simp at hcap; omega)
    have ha : (GroupedMaskedEdges.entry base).length ≤ 12*cap+5 :=
      (length_entry_le base).trans (by omega)
    cases a <;> simp only [GroupedMaskedEdges.payload, Bool.false_eq_true, ite_false, ite_true,
      List.nil_append, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one] <;> omega

/- One complete group frame for the marker vertex and its selected clause arcs. -/
def groupFrame (base i : ℕ) (b : Bool) (w : List Bool) : List Bool :=
  delimit (GroupedMaskedEdges.entry i ++ GroupedMaskedEdges.payload
    ((DenseSAT.decodeCNF w).map (slotMatches i b)) base)

/- A frame holds at most one marker and one arc per scanned clause. -/
theorem length_groupFrame_le (base i cap : ℕ) (b : Bool) (w : List Bool)
    (hbase : base + (DenseSAT.decodeCNF w).length ≤ cap) (hi : i ≤ cap) :
    (groupFrame base i b w).length ≤ 35*(cap+1)^2 := by
  let cols := (DenseSAT.decodeCNF w).map (slotMatches i b)
  have hl : cols.length = (DenseSAT.decodeCNF w).length := List.length_map _
  have hc : cols.length ≤ cap := by omega
  have he : (GroupedMaskedEdges.entry i).length ≤ 12*cap+5 :=
    (length_entry_le i).trans (by omega)
  have hp := (length_payload_le cols base cap (by omega)).trans (Nat.mul_le_mul_left _ hc)
  change (delimit (GroupedMaskedEdges.entry i ++ GroupedMaskedEdges.payload cols base)).length ≤ _
  rw [length_delimit,List.length_append]
  nlinarith

/- Scan one literal column, serialize its disjoint arcs, and prepend one group frame. -/
theorem run (base i cap : ℕ) (b v : Bool) (w out : List Bool)
    (hbase : base + (DenseSAT.decodeCNF w).length ≤ cap) (hi : i ≤ cap)
    (hw : w.length ≤ cap) :
    ∃ f, RunLe prog (4000 * (cap + 1)^2)
      ⟨some (.scan (.first b false)),v,
        st w (i + 1) 0 [] (base + (DenseSAT.decodeCNF w).length) [] i [] out⟩
      ⟨some .done,f,st [] 0 0 [] i [] 0 [] (groupFrame base i b w ++ out)⟩ := by
  let cols := (DenseSAT.decodeCNF w).map (slotMatches i b)
  let raw := GroupedMaskedEdges.payload cols base
  let block := GroupedMaskedEdges.entry i ++ raw
  let q := base + (DenseSAT.decodeCNF w).length
  obtain ⟨l,u,hu,hs⟩ := scanRun b v w q i out
  have hc := clear_of_col l u q i cols.reverse out
  have hm := maskRun base i cols.reverse out
  have hcl : cols.reverse.length = (DenseSAT.decodeCNF w).length := by simp [cols]
  rw [hcl, List.reverse_reverse] at hm
  have hm' : RunLe prog ((2860*q+1342) * (DenseSAT.decodeCNF w).length + 1)
      ⟨some (.mask .head),false,st [] 0 0 cols.reverse q [] i [] out⟩
      ⟨some .dropBase,false,st [] 0 0 [] base raw i [] out⟩ := hm
  have hr := markerReady base i raw out
  obtain ⟨v',hi'⟩ := addMarker i raw out
  obtain ⟨f,hf⟩ := frameGroup i block out v'
  refine ⟨f, ((hs.trans (hc.le le_rfl)).trans hm' |>.trans (hr.le le_rfl) |>.trans hi'
    |>.trans (hf.le le_rfl)).mono ?_⟩
  have hb : base ≤ cap := by omega
  have hd : (DenseSAT.decodeCNF w).length ≤ cap := by omega
  have hraw : raw.length ≤ (12*cap+5)*cols.length :=
    length_payload_le cols base cap (by simpa only [cols, List.length_map] using hbase)
  have hentry : (GroupedMaskedEdges.entry i).length ≤ 12*cap+5 :=
    (length_entry_le i).trans (by omega)
  have hblock : block.length ≤ (12*cap+5)*(cap+1) := by
    dsimp only [block]
    rw [List.length_append, Nat.mul_add, Nat.mul_one]
    have hcols : cols.length ≤ cap := by simpa [cols] using hd
    exact (add_le_add hentry (hraw.trans (Nat.mul_le_mul_left _ hcols))).trans_eq (Nat.add_comm _ _)
  have hscan : (i + 4)*w.length ≤ (cap+4)*cap := Nat.mul_le_mul (by omega) hw
  have hmask : (2860*q+1342) * (DenseSAT.decodeCNF w).length ≤ (2860*cap+1342)*cap :=
    Nat.mul_le_mul (by dsimp [q]; omega) hd
  rw [length_delimit]
  nlinarith

end GroupedEmitGroup

/- The grouped-arc serializer: descending variable traversal, both signs, ascending output. -/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)

namespace GroupedFamily

inductive K | g (k : GroupedEmitGroup.K) | source | copyBuffer | idx | total | scratch
  deriving DecidableEq

inductive Lab
  | head | cp₁ (b : Bool) | cp₂ (b : Bool) | one (b : Bool)
  | cpIndex (b : Bool) | restoreIndex (b : Bool) | cpTotal (b : Bool) | restoreTotal (b : Bool)
  | g (b : Bool) (l : GroupedEmitGroup.Lab) | clear (b : Bool) | done
  deriving DecidableEq

@[reducible] def Γ : K → Type
  | .g k => GroupedEmitGroup.Γ k
  | .source | .copyBuffer => Bool
  | .idx | .total | .scratch => Sym

abbrev U := EmitSS.U
abbrev scanInput := K.g (.scan .inp)
abbrev leftN := K.g (.scan .leftN)
abbrev mark := K.g .marker
abbrev indexStack := K.g (.edge .index)

def e : SEmb GroupedEmitGroup.Γ Γ where
  e := K.g
  inj _ _ h := K.g.inj h
  ι _ := Equiv.refl _

def next (b : Bool) : Lab := if b then .cp₁ false else .head

def redirect (b : Bool) : GroupedEmitGroup.Lab → Lab
  | .done => .clear b
  | l => .g b l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .head => decr .idx .done (.cp₁ true)
  | .cp₁ b => moveB .source .copyBuffer some id (.cp₁ b) (.cp₂ b)
  | .cp₂ b => splitB .copyBuffer .source scanInput some id id (.cp₂ b) (.one b)
  | .one b => incr leftN true (.cpIndex b)
  | .cpIndex b => xfer .idx [⟨.scratch,U⟩] (.cpIndex b) (.restoreIndex b)
  | .restoreIndex b => xfer .scratch [⟨.idx,U⟩,⟨leftN,true⟩,⟨mark,U⟩] (.restoreIndex b) (.cpTotal b)
  | .cpTotal b => xfer .total [⟨.scratch,U⟩] (.cpTotal b) (.restoreTotal b)
  | .restoreTotal b => xfer .scratch [⟨.total,U⟩,⟨indexStack,U⟩] (.restoreTotal b)
      (.g b (.scan (.first b false)))
  | .g b l => mapS e (redirect b) (GroupedEmitGroup.prog l)
  | .clear b => xfer indexStack [] (.clear b) (next b)
  | .done => .halt

private theorem embeds (b : Bool) : Embeds e (redirect b) GroupedEmitGroup.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

def wrap (w : List Bool) (i q : ℕ) (g : ∀ k, List (GroupedEmitGroup.Γ k)) :
    ∀ k : K, List (Γ k)
  | .g k => g k
  | .source => w
  | .idx => cnt U i
  | .total => cnt U q
  | .copyBuffer | .scratch => []

abbrev st (w : List Bool) (i q : ℕ) (scan : List Bool) (left j marker : ℕ) (out : List Bool) :=
  wrap w i q (GroupedEmitGroup.st scan left 0 [] j [] marker [] out)

private theorem readSrc (b v : Bool) (w : List Bool) (i q : ℕ) (out : List Bool) :
    Run prog (2*w.length+2) ⟨some (.cp₁ b),v,st w i q [] 0 0 0 out⟩
      ⟨some (.one b),false,st w i q w 0 0 0 out⟩ := by
  let s := st w i q [] 0 0 0 out
  obtain ⟨T, hr, hs, hb, hi, hf⟩ := copyB_run (M := prog)
    (a := K.source) (b := scanInput) (t := K.copyBuffer)
    (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
    (first := Lab.cp₁ b) (second := Lab.cp₂ b) (next := Lab.one b)
    rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
    w [] v s (by simp [s,wrap]) rfl rfl
  have he : T = st w i q w 0 0 0 out := by
    funext k
    by_cases h : k = scanInput
    · subst k
      change T scanInput = w
      change T scanInput = List.map id w ++ s scanInput at hi
      have hnil : s scanInput = [] := rfl
      simpa only [List.map_id, hnil, List.append_nil] using hi
    cases k with
    | source => exact hs
    | copyBuffer => exact hb
    | idx | total | scratch => exact hf _ (by decide) (by decide) (by decide)
    | g k =>
      rw [hf _ K.noConfusion h K.noConfusion]
      cases k with
      | scan k => cases k <;> first | exact (h rfl).elim | rfl
      | edge _ | marker | buffer | groups => rfl
  rwa [he] at hr

private theorem putOne (b : Bool) (w : List Bool) (i q : ℕ) (out : List Bool) :
    Run prog 1 ⟨some (.one b),false,st w i q w 0 0 0 out⟩
      ⟨some (.cpIndex b),false,st w i q w 1 0 0 out⟩ := by
  have hr := incr_run (M := prog) (self := Lab.one b) (next := Lab.cpIndex b)
    (k := leftN) (u := true) rfl false (st w i q w 0 0 0 out)
  have he : update (st w i q w 0 0 0 out) leftN [true] = st w i q w 1 0 0 out := by
    funext k
    cases k with
    | source | copyBuffer | idx | total | scratch => rfl
    | g k => cases k with
      | scan k => cases k <;> rfl
      | edge _ | marker | buffer | groups => rfl
  change _ at hr
  rw [show true :: (st w i q w 0 0 0 out) leftN = [true] from rfl, he] at hr
  exact hr

private theorem copyIndex (b : Bool) (w : List Bool) (i q : ℕ) (out : List Bool) :
    Run prog (i+1+(i+1)) ⟨some (.cpIndex b),false,st w i q w 1 0 0 out⟩
      ⟨some (.cpTotal b),false,st w i q w (i+1) 0 i out⟩ := by
  let ps : List (Σ k, Γ k) := [⟨leftN,true⟩,⟨mark,U⟩]
  have hr := UnaryCopy.run (M := prog) (a := K.idx) (t := K.scratch) (u := U) (ut := U)
    (ps := ps) (first := Lab.cpIndex b) (mid := Lab.restoreIndex b) (next := Lab.cpTotal b)
    (by decide) (by decide) (by decide) (by simp [ps,List.NodupKeys]) rfl rfl
    i false (st w i q w 1 0 0 out) rfl rfl
  have eq : addU ps i (st w i q w 1 0 0 out) = st w i q w (i+1) 0 i out := by
    funext k
    cases k with
    | source | copyBuffer | idx | total | scratch => rfl
    | g k => cases k with
      | scan k =>
        cases k with
        | leftN =>
          simpa [ps, addU, List.dlookup_cons_eq, List.dlookup_cons_ne, wrap,
            GroupedEmitGroup.st, DenseLiteralColumn.st] using cnt_add true i 1
        | _ => simp [ps, addU, List.dlookup_cons_ne, wrap,
            GroupedEmitGroup.st, DenseLiteralColumn.st]
      | marker | buffer | groups | edge _ => simp [ps, addU, List.dlookup_cons_eq,
          List.dlookup_cons_ne, wrap, GroupedEmitGroup.st]
  rwa [eq] at hr

private theorem copyTotal (b : Bool) (w : List Bool) (i q : ℕ) (out : List Bool) :
    Run prog (q+1+(q+1)) ⟨some (.cpTotal b),false,st w i q w (i+1) 0 i out⟩
      ⟨some (.g b (.scan (.first b false))),false,st w i q w (i+1) q i out⟩ := by
  have hr := UnaryCopy.run (M := prog) (a := K.total) (t := K.scratch) (u := U) (ut := U)
    (ps := [⟨indexStack,U⟩]) (first := Lab.cpTotal b) (mid := Lab.restoreTotal b)
    (next := Lab.g b (.scan (.first b false))) (by decide) (by decide) (by decide)
    (single_nodupKeys U) rfl rfl q false (st w i q w (i+1) 0 i out) rfl rfl
  have eq : addU [⟨indexStack,U⟩] q (st w i q w (i+1) 0 i out) = st w i q w (i+1) q i out := by
    funext k
    by_cases h : k = indexStack
    · subst k; rw [addU_single_self]; change cnt U q ++ [] = cnt U q; rw [List.append_nil]
    rw [addU_single_ne _ _ _ h]
    cases k with
    | source | copyBuffer | idx | total | scratch => rfl
    | g k => cases k with
      | scan _ | marker | buffer | groups => rfl
      | edge k => cases k with
        | index => exact (h rfl).elim
        | spare => rfl
        | edge k => cases k with
          | «local» j => cases j <;> rfl
          | second | buffer | output => rfl
  rwa [eq] at hr

private theorem clear (b v : Bool) (w : List Bool) (i q : ℕ) (out : List Bool) :
    Run prog (i+1) ⟨some (.clear b),v,st w i q [] 0 i 0 out⟩
      ⟨some (next b),false,st w i q [] 0 0 0 out⟩ := by
  have hr := xfer_run (M := prog) (self := Lab.clear b) (next := next b)
    (k := indexStack) (ps := []) rfl (by simp) (by simp) U i v (st w i q [] 0 i 0 out) rfl
  have eq : addU ([] : List (Σ k, Γ k)) i (update (st w i q [] 0 i 0 out) indexStack []) =
      st w i q [] 0 0 0 out := by
    funext k
    cases k with
    | source | copyBuffer | idx | total | scratch => rfl
    | g k => cases k with
      | scan _ | marker | buffer | groups => rfl
      | edge k => cases k with
        | index | spare => rfl
        | edge k => cases k with
          | «local» j => cases j <;> rfl
          | second | buffer | output => rfl
  rwa [eq] at hr

private theorem runOne (b v : Bool) (w : List Bool) (base i cap : ℕ) (out : List Bool)
    (hq : base + (DenseSAT.decodeCNF w).length ≤ cap) (hi : i ≤ cap) (hw : w.length ≤ cap) :
    RunLe prog (4100*(cap+1)^2)
      ⟨some (.cp₁ b),v,st w i (base + (DenseSAT.decodeCNF w).length) [] 0 0 0 out⟩
      ⟨some (next b),false,st w i (base + (DenseSAT.decodeCNF w).length) [] 0 0 0
        (GroupedEmitGroup.groupFrame base i b w ++ out)⟩ := by
  let q := base + (DenseSAT.decodeCNF w).length
  let raw := GroupedEmitGroup.st w (i+1) 0 [] q [] i [] out
  let X := wrap w i q raw
  let res := GroupedEmitGroup.groupFrame base i b w ++ out
  obtain ⟨v', h⟩ := GroupedEmitGroup.run base i cap b false w out hq hi hw
  have hA : Agree e raw X := by intro k; exact (List.map_id _).symm
  obtain ⟨Y,hr,hg,hf⟩ := runLe_embed (φ := redirect b) (embeds b) h hA
  have eq : Y = st w i q [] 0 i 0 res := by
    funext k
    cases k with
    | g k => exact (hg k).trans (List.map_id _)
    | source | copyBuffer | idx | total | scratch => exact hf _ (by intro k; exact K.noConfusion)
  rw [eq] at hr
  have front := (readSrc b v w i q out) |>.trans (putOne b w i q out)
    |>.trans (copyIndex b w i q out) |>.trans (copyTotal b w i q out)
  have hrun := (front.le le_rfl).trans hr |>.trans ((clear b v' w i q res).le le_rfl)
  exact hrun.mono (by change q ≤ cap at hq; nlinarith)

/- The groups of the first `i` variables, false sign then true sign for each variable. -/
def groupsPrefix (base : ℕ) (w : List Bool) : ℕ → List Bool
  | 0 => []
  | i+1 => groupsPrefix base w i ++ (GroupedEmitGroup.groupFrame base i false w ++
    GroupedEmitGroup.groupFrame base i true w)

/- Emit every group for a variable index below `i`; only the loop counter is spent. -/
theorem run (v : Bool) (w : List Bool) (base i cap : ℕ) (out : List Bool)
    (hq : base + (DenseSAT.decodeCNF w).length ≤ cap) (hi : i ≤ cap) (hw : w.length ≤ cap) :
    RunLe prog (i*(8200*(cap+1)^2+1) + 1)
      ⟨some .head,v,st w i (base + (DenseSAT.decodeCNF w).length) [] 0 0 0 out⟩
      ⟨some .done,false,st w 0 (base + (DenseSAT.decodeCNF w).length) [] 0 0 0
        (groupsPrefix base w i ++ out)⟩ := by
  let q := base + (DenseSAT.decodeCNF w).length
  induction i generalizing v out with
  | zero =>
    have hr : Run prog 1 ⟨some .head,v,st w 0 q [] 0 0 0 out⟩
        ⟨some .done,false,st w 0 q [] 0 0 0 out⟩ := by
      apply Run.single
      change (⟨some Lab.done, false, update (st w 0 q [] 0 0 0 out) K.idx []⟩ :
        TM2.Cfg Γ Lab Bool) = _
      rw [← show st w 0 q [] 0 0 0 out K.idx = [] from rfl, update_eq_self]
    simpa only [Nat.zero_mul, Nat.zero_add, groupsPrefix, List.nil_append]
      using hr.le (show 1 ≤ 1 by omega)
  | succ i ih =>
    have hr : Run prog 1 ⟨some .head,v,st w (i+1) q [] 0 0 0 out⟩
        ⟨some (.cp₁ true),true,st w i q [] 0 0 0 out⟩ := by
      apply Run.single
      have he : update (st w (i+1) q [] 0 0 0 out) K.idx (cnt U i) = st w i q [] 0 0 0 out := by
        funext k; cases k <;> rfl
      change (⟨some (.cp₁ true), true, update (st w (i+1) q [] 0 0 0 out) K.idx (cnt U i)⟩ :
        TM2.Cfg Γ Lab Bool) = _
      rw [he]
    have h₁ := runOne true true w base i cap out hq (by omega) hw
    let o := GroupedEmitGroup.groupFrame base i true w ++ out
    have h₂ := runOne false false w base i cap o hq (by omega) hw
    have h₃ := ih false (GroupedEmitGroup.groupFrame base i false w ++ o) (by omega)
    have hchain := ((hr.le le_rfl).trans h₁ |>.trans h₂).trans h₃
    rw [groupsPrefix]
    simp only [List.append_assoc]
    have hbound : 1 + 4100*(cap+1)^2 + 4100*(cap+1)^2 + (i*(8200*(cap+1)^2+1)+1) ≤
        (i+1)*(8200*(cap+1)^2+1)+1 := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact hchain.mono hbound

/- Bound the serialized list, with at most two groups per variable. -/
theorem groupsPrefix_length (base : ℕ) (w : List Bool) (i cap : ℕ)
    (hq : base + (DenseSAT.decodeCNF w).length ≤ cap) (hi : i ≤ cap) :
    (groupsPrefix base w i).length ≤ i*(70*(cap+1)^2) := by
  induction i with
  | zero => simp [groupsPrefix]
  | succ i ih =>
    have h : i ≤ cap := by omega
    have h₀ := GroupedEmitGroup.length_groupFrame_le base i cap false w hq h
    have h₁ := GroupedEmitGroup.length_groupFrame_le base i cap true w hq h
    have hp := ih h
    rw [groupsPrefix,List.length_append,List.length_append,Nat.add_mul,Nat.one_mul]
    omega

end GroupedFamily

end CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal
