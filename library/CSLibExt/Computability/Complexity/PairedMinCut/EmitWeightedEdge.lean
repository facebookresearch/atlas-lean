/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PairedMinCut
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame

/-!
# A physical weighted-edge emission program

The finite program copies three unary counters into the existing natural-number encoder,
forms the two Boolean-sided endpoints and weight in the canonical tuple encoding, and frames
that weighted edge as a list element. The organization follows
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.EmitEdge`, with separate endpoint
and weight call sites. `run` proves exact output, preservation of all input counters and earlier
output, restoration of scratch, and a linear bound on the number of physical TM2 steps.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.PairedMinCut.EmitWeightedEdge

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)
open Computability (encodeNat)

/-- The three preserved input counters and a transfer scratch counter. -/
inductive CK | ia | ib | iw | tmp
  deriving DecidableEq

instance : Fintype CK where
  elems := {CK.ia, .ib, .iw, .tmp}
  complete k := by cases k <;> simp

/-- Boolean stacks for the two endpoints, the edge payload, a framing buffer and output. -/
inductive BK | py | px | pe | buf | out
  deriving DecidableEq

instance : Fintype BK where
  elems := {BK.py, .px, .pe, .buf, .out}
  complete k := by cases k <;> simp

/-- The physical input counters, encoder workspace and Boolean stacks. -/
inductive K | cnt (c : CK) | code (k : EmitSS.K) | bool (b : BK)
  deriving DecidableEq

instance : Fintype K where
  elems := Finset.univ.image K.cnt ∪ Finset.univ.image K.code ∪ Finset.univ.image K.bool
  complete k := by cases k <;> simp

/-- Counter and encoder alphabets are inherited; endpoint and framing stacks store bits. -/
@[reducible] def Γ : K → Type
  | .cnt _ => Sym
  | .code k => EmitSS.Γ k
  | .bool _ => Bool

/-- The first endpoint, second endpoint and weight encoder call sites. -/
inductive Site | a | b | w
  deriving DecidableEq

instance : Fintype Site where
  elems := {Site.a, .b, .w}
  complete s := by cases s <;> simp

/-- The output stack selected by each encoder call site. -/
def target : Site → BK
  | .a => .py
  | .b => .px
  | .w => .pe

/-- Endpoint indices are framed; the edge's final weight is an unframed payload. -/
def framed : Site → Bool
  | .a | .b => true
  | .w => false

/-- Each conversion shares its workspace while directing its output to the selected bit stack. -/
def place (s : Site) : EmitSS.K → K
  | .O => .bool (target s)
  | k => .code k

/-- A conversion's stack and alphabet embedding into the weighted-edge program. -/
def emb (s : Site) : SEmb EmitSS.Γ Γ where
  e := place s
  inj a b h := by cases s <;> cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases s <;> cases k <;> exact Equiv.refl _

/-- Copy, conversion and framing labels of the finite weighted-edge program. -/
inductive Lab
  | cpA | rsA | sY | cpB | rsB | sX | cpW | rsW
  | code (s : Site) (l : UnaryNat.Lab)
  | fY | mY | fX | mX | fE | mE | done
  deriving DecidableEq

instance : Fintype Lab where
  elems := {Lab.cpA, .rsA, .sY, .cpB, .rsB, .sX, .cpW, .rsW, .fY, .mY,
      .fX, .mX, .fE, .mE, .done} ∪
    Finset.univ.image (fun p : Site × UnaryNat.Lab => Lab.code p.1 p.2)
  complete l := by cases l <;> simp

/-- A completed conversion continues with the next endpoint or edge-framing operation. -/
def redirect (s : Site) : UnaryNat.Lab → Lab
  | .done => match s with | .a => .cpB | .b => .fY | .w => .fX
  | l => .code s l

/-- The weighted-edge program with first endpoint side true and second endpoint side `t`. -/
def prog (t : Bool) : Lab → TM2.Stmt Γ Lab Bool
  | .cpA => xfer (.cnt .ia) [⟨.code .A, EmitSS.U⟩, ⟨.cnt .tmp, EmitSS.U⟩] .cpA .rsA
  | .rsA => xfer (.cnt .tmp) [⟨.cnt .ia, EmitSS.U⟩] .rsA .sY
  | .sY => emitR (.bool .py) [true] (.code .a (.emit .hv))
  | .cpB => xfer (.cnt .ib) [⟨.code .A, EmitSS.U⟩, ⟨.cnt .tmp, EmitSS.U⟩] .cpB .rsB
  | .rsB => xfer (.cnt .tmp) [⟨.cnt .ib, EmitSS.U⟩] .rsB .sX
  | .sX => emitR (.bool .px) [t] (.code .b (.emit .hv))
  | .cpW => xfer (.cnt .iw) [⟨.code .A, EmitSS.U⟩, ⟨.cnt .tmp, EmitSS.U⟩] .cpW .rsW
  | .rsW => xfer (.cnt .tmp) [⟨.cnt .iw, EmitSS.U⟩] .rsW (.code .w (.emit .hv))
  | .code s l => mapS (emb s) (redirect s) (UnaryNat.prog (framed s) l)
  | .fY => emitFrame (.bool .py) (.bool .buf) some id .fY .mY
  | .mY => moveB (.bool .buf) (.bool .px) some id .mY .cpW
  | .fX => emitFrame (.bool .px) (.bool .buf) some id .fX .mX
  | .mX => moveB (.bool .buf) (.bool .pe) some id .mX .fE
  | .fE => emitFrame (.bool .pe) (.bool .buf) some id .fE .mE
  | .mE => moveB (.bool .buf) (.bool .out) some id .mE .done
  | .done => .halt

/-- Scratch is initially empty, while the output may hold an arbitrary earlier suffix. -/
def Clean (S : ∀ k, List (Γ k)) : Prop :=
  S (.code .A) = [] ∧ S (.code .H) = [] ∧ S (.code .T) = [] ∧ S (.code .X) = [] ∧
  S (.cnt .tmp) = [] ∧ ∀ b, b ≠ .out → S (.bool b) = []

/-- The weighted edge whose endpoint indices and weight are the three input counters. -/
abbrev edge (a b w : ℕ) (t : Bool) : WeightedEdge := (((a, true), (b, t)), w)

/-- The canonical weighted-edge payload has three levels of endpoint and tuple framing. -/
theorem bitEncode_edge (a b w : ℕ) (t : Bool) : bitEncode (edge a b w t) =
    delimit (delimit (delimit (encodeNat a) ++ [true]) ++ (delimit (encodeNat b) ++ [t])) ++
      encodeNat w := rfl

private theorem embeds (s : Site) (t : Bool) :
    Embeds (emb s) (redirect s) (UnaryNat.prog (framed s)) (prog t) := by
  intro l
  cases l with
  | emit | clean | read | back => exact Or.inl rfl
  | done => exact Or.inr rfl

private def pull (s : Site) (S : ∀ k, List (Γ k)) : ∀ k, List (EmitSS.Γ k) :=
  fun k => (S ((emb s).e k)).map ((emb s).ι k).symm

private theorem agree_pull (s : Site) (S : ∀ k, List (Γ k)) :
    Agree (emb s) (pull s S) S := by
  intro k
  simp [pull, List.map_map, Function.comp_def]

private theorem pull_code (s : Site) (S : ∀ k, List (Γ k)) (k : EmitSS.K)
    (hk : k ≠ .O) : pull s S k = S (.code k) := by
  cases s <;> cases k <;> first | contradiction | exact List.map_id _

private theorem pull_output (s : Site) (S : ∀ k, List (Γ k)) :
    pull s S .O = S (.bool (target s)) := by
  cases s <;> exact List.map_id _

private theorem agree_code {s : Site} {T : ∀ k, List (EmitSS.Γ k)} {S : ∀ k, List (Γ k)}
    (h : Agree (emb s) T S) (k : EmitSS.K) (hk : k ≠ .O) : S (.code k) = T k := by
  have hh := h k
  cases s <;> cases k <;> first | contradiction | exact hh.trans (List.map_id _)

private theorem agree_output {s : Site} {T : ∀ k, List (EmitSS.Γ k)} {S : ∀ k, List (Γ k)}
    (h : Agree (emb s) T S) : S (.bool (target s)) = T .O := by
  have hh := h .O
  cases s <;> exact hh.trans (List.map_id _)

private def payload (s : Site) (n : ℕ) : List Bool :=
  if framed s then delimit (encodeNat n) else encodeNat n

private theorem conv_source (s : Site) (n : ℕ) (out : List Bool) (v : Bool)
    (S : ∀ k, List (Γ k)) (hA : S (.code .A) = cnt EmitSS.U n)
    (hH : S (.code .H) = []) (hT : S (.code .T) = []) (hX : S (.code .X) = [])
    (hO : S (.bool (target s)) = out) :
    ∃ w U, RunLe (UnaryNat.prog (framed s)) (710 * n + 306)
      ⟨some (.emit .hv), v, pull s S⟩ ⟨some .done, w, U⟩ ∧
      U .O = payload s n ++ out ∧ U .A = [] ∧ U .H = [] ∧ U .T = [] ∧ U .X = [] ∧
      ∀ k, k ≠ .A → k ≠ .H → k ≠ .T → k ≠ .O → k ≠ .X → U k = pull s S k := by
  have ha := (pull_code s S .A (by decide)).trans hA
  have hh := (pull_code s S .H (by decide)).trans hH
  have ht := (pull_code s S .T (by decide)).trans hT
  have hx := (pull_code s S .X (by decide)).trans hX
  have ho := (pull_output s S).trans hO
  cases hs : framed s with
  | false =>
    obtain ⟨w, U, hr, uo, ua, uh, ut, ux, uf⟩ := UnaryNat.run_raw n out v (pull s S)
      ha hh ht ho hx
    refine ⟨w, U, ?_, ?_, ua, uh, ut, ux, uf⟩
    · simpa only [hs] using hr
    · simpa only [payload, hs, Bool.false_eq_true, ite_false] using uo
  | true =>
    obtain ⟨U, hr, uo, ua, uh, ut, uf⟩ := UnaryNat.run_framed n out v (pull s S) ha hh ht ho
    refine ⟨false, U, ?_, ?_, ua, uh, ut, ?_, ?_⟩
    · simpa only [hs] using hr.mono (show 708 * n + 304 ≤ 710 * n + 306 by omega)
    · simpa only [payload, hs, ite_true] using uo
    · exact (uf .X (by decide) (by decide) (by decide) (by decide)).trans hx
    · intro k hka hkh hkt hko _
      exact uf k hka hkh hkt hko

private theorem conv_run (s : Site) (t : Bool) (n : ℕ) (out : List Bool) (v : Bool)
    (S : ∀ k, List (Γ k)) (hA : S (.code .A) = cnt EmitSS.U n)
    (hH : S (.code .H) = []) (hT : S (.code .T) = []) (hX : S (.code .X) = [])
    (hO : S (.bool (target s)) = out) :
    ∃ w R, RunLe (prog t) (710 * n + 306)
      ⟨some (.code s (.emit .hv)), v, S⟩ ⟨some (redirect s .done), w, R⟩ ∧
      R (.code .A) = [] ∧ R (.bool (target s)) = payload s n ++ out ∧
      ∀ k, k ≠ .code .A → k ≠ .bool (target s) → R k = S k := by
  obtain ⟨w, U, hr, uo, ua, uh, ut, ux, uf⟩ := conv_source s n out v S hA hH hT hX hO
  obtain ⟨R, hR, hAgree, hFrame⟩ := runLe_embed (redirect s) (embeds s t) hr (agree_pull s S)
  refine ⟨w, R, hR, (agree_code hAgree .A (by decide)).trans ua,
    (agree_output hAgree).trans uo, ?_⟩
  intro k hka hko
  cases k with
  | cnt c =>
    exact hFrame _ (by intro k; cases k <;> simp [emb, place])
  | bool b =>
    apply hFrame
    intro k
    change place s k ≠ .bool b
    by_cases hk : k = .O
    · subst k
      exact Ne.symm hko
    · cases k <;> simp_all [place]
  | code k =>
    by_cases h : k = .O
    · subst k
      exact hFrame _ (by intro k; cases k <;> simp [emb, place])
    by_cases ha : k = .A
    · subst k
      exact (hka rfl).elim
    by_cases hh : k = .H
    · subst k
      exact (agree_code hAgree .H h).trans (uh.trans hH.symm)
    by_cases ht : k = .T
    · subst k
      exact (agree_code hAgree .T h).trans (ut.trans hT.symm)
    by_cases hx : k = .X
    · subst k
      exact (agree_code hAgree .X h).trans (ux.trans hX.symm)
    exact (agree_code hAgree k h).trans ((uf k ha hh ht h hx).trans (pull_code s S k h))

private theorem frame_prepend (t : Bool) (src dst : BK) (self move next : Lab)
    (h₁ : prog t self = emitFrame (.bool src) (.bool .buf) some id self move)
    (h₂ : prog t move = moveB (.bool .buf) (.bool dst) some id move next)
    (hsb : src ≠ .buf) (hdb : dst ≠ .buf) (hsd : src ≠ dst)
    (p out : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hs : S (.bool src) = p) (hb : S (.bool .buf) = []) (ho : S (.bool dst) = out) :
    ∃ w R, RunLe (prog t) (3 * p.length + 3) ⟨some self, v, S⟩ ⟨some next, w, R⟩ ∧
      R (.bool src) = [] ∧ R (.bool .buf) = [] ∧
      R (.bool dst) = delimit p ++ out ∧
      ∀ k, k ≠ .bool src → k ≠ .bool .buf → k ≠ .bool dst → R k = S k := by
  obtain ⟨S₁, hr₁, hsrc, hbuf, hf₁⟩ := emitFrame_run
    (M := prog t) (a := K.bool src) (b := K.bool .buf) (d := some) (g := id)
    (self := self) (next := move) h₁ (by simpa using hsb) id (fun _ => rfl)
    p [] v S rfl (by simpa using hs)
  have hbuf' : S₁ (.bool .buf) = (delimit p).reverse := by
    simpa [hb] using hbuf
  obtain ⟨w, R, hr₂, hbuf₂, hout, hf₂⟩ := moveB_run
    (M := prog t) (a := K.bool .buf) (b := K.bool dst) (d := some) (g := id)
    (self := move) (next := next) h₂ (by simpa using hdb.symm)
    (delimit p).reverse (delimit p).reverse [] false S₁ (by simpa using hbuf') rfl rfl
  refine ⟨w, R, ((hr₁.le le_rfl).trans (hr₂.le le_rfl)).mono ?_,
    ?_, hbuf₂, ?_, ?_⟩
  · simp only [List.length_reverse, length_delimit]
    omega
  · exact (hf₂ _ (by simpa using hsb) (by simpa using hsd)).trans hsrc
  · rw [hout, hf₁ _ (by simpa using hsd.symm) (by simpa using hdb), ho]
    simp
  · intro k hks hkb hkd
    exact (hf₂ k hkb hkd).trans (hf₁ k hks hkb)

private def endpointSite (first : Bool) : Site := if first then .a else .b
private def endpointCounter (first : Bool) : CK := if first then .ia else .ib
private def endpointStart (first : Bool) : Lab := if first then .cpA else .cpB
private def endpointRestore (first : Bool) : Lab := if first then .rsA else .rsB
private def endpointLiteral (first : Bool) : Lab := if first then .sY else .sX
private def endpointSide (first t : Bool) : Bool := if first then true else t

private theorem endpoint_run (first t : Bool) (n : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hc : S (.cnt (endpointCounter first)) = cnt EmitSS.U n)
    (ha : S (.code .A) = []) (hh : S (.code .H) = []) (ht : S (.code .T) = [])
    (hx : S (.code .X) = []) (hcopy : S (.cnt .tmp) = [])
    (ho : S (.bool (target (endpointSite first))) = []) :
    ∃ w R, RunLe (prog t) (712 * n + 309) ⟨some (endpointStart first), v, S⟩
      ⟨some (redirect (endpointSite first) .done), w, R⟩ ∧
      R (.bool (target (endpointSite first))) = delimit (encodeNat n) ++ [endpointSide first t] ∧
      ∀ k, k ≠ .bool (target (endpointSite first)) → R k = S k := by
  let s := endpointSite first
  let S₁ := update S (K.code .A) (cnt EmitSS.U n)
  let S₂ := update S₁ (K.bool (target s)) [endpointSide first t]
  have h₁ : prog t (endpointStart first) = xfer (.cnt (endpointCounter first))
      [⟨.code .A, EmitSS.U⟩, ⟨.cnt .tmp, EmitSS.U⟩] (endpointStart first)
        (endpointRestore first) := by cases first <;> rfl
  have h₂ : prog t (endpointRestore first) = xfer (.cnt .tmp)
      [⟨.cnt (endpointCounter first), EmitSS.U⟩] (endpointRestore first)
        (endpointLiteral first) := by cases first <;> rfl
  have r₁ := copy_run (M := prog t) (a := K.cnt (endpointCounter first)) (c := K.code .A)
    (t := K.cnt .tmp) (ua := EmitSS.U) (uc := EmitSS.U) (ut := EmitSS.U)
    h₁ h₂ (by cases first <;> decide) (by cases first <;> decide) (by decide) n 0 v S hc
    (by simpa using ha) hcopy
  have r₁' : Run (prog t) (2 * n + 2) ⟨some (endpointStart first), v, S⟩
      ⟨some (endpointLiteral first), false, S₁⟩ := by simpa [S₁, Flag.tag] using r₁
  have hlit : prog t (endpointLiteral first) = emitR (.bool (target s))
      [endpointSide first t] (.code s (.emit .hv)) := by cases first <;> rfl
  have r₂ := emitR_run (M := prog t) hlit false S₁
  have r₂' : Run (prog t) 1 ⟨some (endpointLiteral first), false, S₁⟩
      ⟨some (.code s (.emit .hv)), false, S₂⟩ := by
    simpa [S₂, S₁, s, ho] using r₂
  obtain ⟨w, R, r₃, ra, ro, rf⟩ := conv_run s t n [endpointSide first t] false S₂
    (by simp [S₂, S₁]) (by simp [S₂, S₁, hh]) (by simp [S₂, S₁, ht])
    (by simp [S₂, S₁, hx]) (by simp [S₂])
  refine ⟨w, R, ((r₁'.le le_rfl).trans ((r₂'.le le_rfl).trans r₃)).mono ?_, ?_, ?_⟩
  · omega
  · cases first <;> simpa [payload, s, endpointSite, framed] using ro
  · intro k hk
    by_cases hka : k = .code .A
    · subst k
      exact ra.trans ha.symm
    · rw [rf k hka hk]
      change update (update S (K.code .A) (cnt EmitSS.U n))
        (K.bool (target s)) [endpointSide first t] k = S k
      rw [Function.update_of_ne (show k ≠ K.bool (target s) from hk),
        Function.update_of_ne hka]

private theorem weight_run (t : Bool) (n : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hc : S (.cnt .iw) = cnt EmitSS.U n)
    (ha : S (.code .A) = []) (hh : S (.code .H) = []) (ht : S (.code .T) = [])
    (hx : S (.code .X) = []) (hcopy : S (.cnt .tmp) = []) (ho : S (.bool .pe) = []) :
    ∃ w R, RunLe (prog t) (712 * n + 308) ⟨some .cpW, v, S⟩ ⟨some .fX, w, R⟩ ∧
      R (.bool .pe) = encodeNat n ∧ ∀ k, k ≠ .bool .pe → R k = S k := by
  let S₁ := update S (K.code .A) (cnt EmitSS.U n)
  have r₁ := copy_run (M := prog t) (a := K.cnt .iw) (c := K.code .A) (t := K.cnt .tmp)
    (ua := EmitSS.U) (uc := EmitSS.U) (ut := EmitSS.U) (l₁ := Lab.cpW) (l₂ := Lab.rsW)
    (next := Lab.code .w (.emit .hv)) rfl rfl (by decide) (by decide) (by decide)
    n 0 v S hc (by simpa using ha) hcopy
  have r₁' : Run (prog t) (2 * n + 2) ⟨some .cpW, v, S⟩
      ⟨some (.code .w (.emit .hv)), false, S₁⟩ := by simpa [S₁, Flag.tag] using r₁
  obtain ⟨w, R, r₂, ra, ro, rf⟩ := conv_run .w t n [] false S₁
    (by simp [S₁]) (by simp [S₁, hh]) (by simp [S₁, ht]) (by simp [S₁, hx])
    (by simpa [S₁, target] using ho)
  refine ⟨w, R, ((r₁'.le le_rfl).trans r₂).mono ?_, ?_, ?_⟩
  · omega
  · simpa [payload, framed, target] using ro
  · intro k hk
    by_cases hka : k = .code .A
    · subst k
      exact ra.trans ha.symm
    · rw [rf k hka hk]
      exact Function.update_of_ne hka _ _

/-- Emit one weighted-edge list frame from three preserved physical unary counters. The
scratch specified by `Clean` is restored, the prior output suffix is preserved, and the charged
number of TM2 steps is at most `760*(a+b+w)+1100`. -/
theorem run (t : Bool) (a b w : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (ha : S (.cnt .ia) = cnt EmitSS.U a) (hb : S (.cnt .ib) = cnt EmitSS.U b)
    (hw : S (.cnt .iw) = cnt EmitSS.U w) (hc : Clean S) :
    ∃ flag, RunLe (prog t) (760 * (a + b + w) + 1100) ⟨some .cpA, v, S⟩
      ⟨some .done, flag, update S (.bool .out)
        (delimit (bitEncode (edge a b w t)) ++ S (.bool .out))⟩ := by
  obtain ⟨hA, hH, hT, hX, hTmp, hBits⟩ := hc
  obtain ⟨v₁, S₁, r₁, h₁py, f₁⟩ := endpoint_run true t a v S ha hA hH hT hX hTmp
    (hBits .py (by decide))
  obtain ⟨v₂, S₂, r₂, h₂px, f₂⟩ := endpoint_run false t b v₁ S₁
    ((f₁ _ (by decide)).trans hb) ((f₁ _ (by decide)).trans hA)
    ((f₁ _ (by decide)).trans hH) ((f₁ _ (by decide)).trans hT)
    ((f₁ _ (by decide)).trans hX) ((f₁ _ (by decide)).trans hTmp)
    ((f₁ _ (by decide)).trans (hBits .px (by decide)))
  let pA := delimit (encodeNat a) ++ [true]
  let pB := delimit (encodeNat b) ++ [t]
  let pE := delimit pA ++ pB
  let pW := delimit pE ++ encodeNat w
  have h₂py : S₂ (.bool .py) = pA := by
    rw [f₂ _ (by decide)]
    simpa [endpointSite, endpointSide, target, pA] using h₁py
  have h₂px' : S₂ (.bool .px) = pB := by
    simpa [endpointSite, endpointSide, target, pB] using h₂px
  obtain ⟨v₃, S₃, r₃, h₃py, h₃buf, h₃px, f₃⟩ := frame_prepend t .py .px .fY .mY .cpW
    rfl rfl (by decide) (by decide) (by decide) pA pB v₂ S₂ h₂py
    ((f₂ _ (by decide)).trans ((f₁ _ (by decide)).trans (hBits .buf (by decide)))) h₂px'
  have h₃keep (k : K) (hpy : k ≠ .bool .py) (hpx : k ≠ .bool .px)
      (hbuf : k ≠ .bool .buf) : S₃ k = S k := by
    exact (f₃ k hpy hbuf hpx).trans ((f₂ k hpx).trans (f₁ k hpy))
  obtain ⟨v₄, S₄, r₄, h₄pe, f₄⟩ := weight_run t w v₃ S₃
    ((h₃keep _ (by decide) (by decide) (by decide)).trans hw)
    ((h₃keep _ (by decide) (by decide) (by decide)).trans hA)
    ((h₃keep _ (by decide) (by decide) (by decide)).trans hH)
    ((h₃keep _ (by decide) (by decide) (by decide)).trans hT)
    ((h₃keep _ (by decide) (by decide) (by decide)).trans hX)
    ((h₃keep _ (by decide) (by decide) (by decide)).trans hTmp)
    ((h₃keep _ (by decide) (by decide) (by decide)).trans (hBits .pe (by decide)))
  obtain ⟨v₅, S₅, r₅, h₅px, h₅buf, h₅pe, f₅⟩ := frame_prepend t .px .pe .fX .mX .fE
    rfl rfl (by decide) (by decide) (by decide) pE (encodeNat w) v₄ S₄
    ((f₄ _ (by decide)).trans h₃px) ((f₄ _ (by decide)).trans h₃buf) h₄pe
  have h₅out : S₅ (.bool .out) = S (.bool .out) :=
    (f₅ _ (by decide) (by decide) (by decide)).trans
      ((f₄ _ (by decide)).trans (h₃keep _ (by decide) (by decide) (by decide)))
  obtain ⟨flag, R, r₆, h₆pe, h₆buf, h₆out, f₆⟩ := frame_prepend t .pe .out .fE .mE .done
    rfl rfl (by decide) (by decide) (by decide) pW (S (.bool .out)) v₅ S₅ h₅pe h₅buf h₅out
  have hKeep (k : K) (hpy : k ≠ .bool .py) (hpx : k ≠ .bool .px)
      (hpe : k ≠ .bool .pe) (hbuf : k ≠ .bool .buf) (hout : k ≠ .bool .out) : R k = S k :=
    (f₆ k hpe hbuf hout).trans ((f₅ k hpx hbuf hpe).trans
      ((f₄ k hpe).trans (h₃keep k hpy hpx hbuf)))
  have hR : R = update S (.bool .out)
      (delimit (bitEncode (edge a b w t)) ++ S (.bool .out)) := by
    funext k
    cases k with
    | cnt c => simpa using hKeep (K.cnt c) (by simp) (by simp) (by simp) (by simp) (by simp)
    | code c => simpa using hKeep (K.code c) (by simp) (by simp) (by simp) (by simp) (by simp)
    | bool c =>
      cases c with
      | out => simpa [pW, pE, pA, pB, bitEncode_edge] using h₆out
      | pe => simpa [Function.update, hBits .pe (by decide)] using h₆pe
      | buf => simpa [Function.update, hBits .buf (by decide)] using h₆buf
      | px =>
        have h := (f₆ _ (by decide) (by decide) (by decide)).trans h₅px
        simpa [Function.update, hBits .px (by decide)] using h
      | py =>
        have h := (f₆ _ (by decide) (by decide) (by decide)).trans
          ((f₅ _ (by decide) (by decide) (by decide)).trans ((f₄ _ (by decide)).trans h₃py))
        simpa [Function.update, hBits .py (by decide)] using h
  have r₁' : RunLe (prog t) (712 * a + 309) ⟨some .cpA, v, S⟩ ⟨some .cpB, v₁, S₁⟩ := by
    simpa [endpointStart, endpointSite, redirect] using r₁
  have r₂' : RunLe (prog t) (712 * b + 309) ⟨some .cpB, v₁, S₁⟩ ⟨some .fY, v₂, S₂⟩ := by
    simpa [endpointStart, endpointSite, redirect] using r₂
  have hlenA : pA.length ≤ 2 * a + 2 := by
    have h := EmitSS.encodeNat_length_le a
    simp only [pA, List.length_append, length_delimit, List.length_singleton]
    omega
  have hlenE : pE.length ≤ 4 * a + 2 * b + 7 := by
    have h := EmitSS.encodeNat_length_le b
    simp only [pE, pB, List.length_append, length_delimit, List.length_singleton]
    omega
  have hlenW : pW.length ≤ 8 * a + 4 * b + w + 15 := by
    have h := EmitSS.encodeNat_length_le w
    simp only [pW, List.length_append, length_delimit]
    omega
  refine ⟨flag, ?_⟩
  rw [← hR]
  exact (r₁'.trans (r₂'.trans (r₃.trans (r₄.trans (r₅.trans r₆))))).mono (by omega)

end CSLibExt.Complexity.NPComplete.PairedMinCut.EmitWeightedEdge
