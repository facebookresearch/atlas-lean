/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness

import Mathlib.Data.List.TakeWhile

/-!
# A shared edge-loop skeleton for unary-to-binary graph transducers

Several reductions in this library end with a multi-stack Turing machine that reads a graph in the
unary encoding `Cslib.Complexity.Karp.encodeE n es` (the vertex count in unary, then each edge as
two unary endpoints) and writes, edge by edge, the canonical binary encoding of a target instance.
The machines differ only in the gadget emitted for one edge and in the closing constants; the loop
around the gadget is the same. This module states that loop once, for any machine whose program
has the standard statements at the loop's labels (`IsLoop`):

* the stacks `K E` are the converter's workspace `EmitSS.K`, the eight stacks of
  `GraphColoring.Transducer.Own`, and one extra stack per element of `E` for gadget registers,
  which are empty between edges (`cfg`);
* the edge loop as a function on bit strings (`edgesF`, `loopOut`, `convF`), for any per-edge
  output map `step : ℕ → ℕ → ℕ → ℕ × List Bool` taking a counter and the two endpoints to the
  next counter and the edge's output bits;
* the machine runs: reading the vertex count, each edge's endpoints and the end of the input
  (`start_run`, `loop_run`, `final_run`), given one run of the gadget per edge;
* the polynomial-time bound for `convF` from a polynomial bound on those runs
  (`isPolyTime_convF`).

The construction follows the transducer of `CSLibExt.Complexity.NPComplete.GraphColoring.Hardness`,
with the gadget and the closing constants as parameters.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoring.EdgeLoop

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open GraphColoring.Transducer (dOne ones ones_split ends_dropWhile head_false length_split
  isBitBlock_ones)

/-! ### Stacks and configurations -/

/-- The transducer's own stacks, all over `Bool`: input, vertex counter, the two endpoints of the
current edge in unary, a copy buffer, the reversed output accumulator, a payload buffer, a garbage
stack, and one gadget register per element of `E`. -/
inductive Own (E : Type) | inp | cnt | uu | vv | tmp | acc | pay | gb | ex (e : E)
  deriving DecidableEq

/-- Stacks: the unary-to-binary converter's workspace and the transducer's own stacks. -/
inductive K (E : Type) | ss (k : EmitSS.K) | own (o : Own E)
  deriving DecidableEq

/-- Stack alphabets: the converter's alphabets on its workspace, `Bool` on the own stacks. -/
@[reducible] def Γ (E : Type) : K E → Type
  | .ss k => EmitSS.Γ k
  | .own _ => Bool

variable {E : Type}

noncomputable instance [DecidableEq E] [Fintype E] : Fintype (Own E) := Fintype.ofList
  ([.inp, .cnt, .uu, .vv, .tmp, .acc, .pay, .gb] ++ (Finset.univ : Finset E).toList.map .ex)
  (by intro o; cases o <;> simp)

noncomputable instance [DecidableEq E] [Fintype E] : Fintype (K E) :=
  Fintype.ofEquiv (EmitSS.K ⊕ Own E)
  { toFun := fun | .inl k => .ss k | .inr o => .own o
    invFun := fun | .ss k => .inl k | .own o => .inr o
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun x => by cases x <;> rfl }

instance instFintypeΓ : ∀ k : K E, Fintype (Γ E k)
  | .ss k => by cases k <;> infer_instance
  | .own _ => inferInstanceAs (Fintype Bool)

/-- The converter's workspace as stacks of the transducer. -/
def emb : SEmb EmitSS.Γ (Γ E) where
  e := K.ss
  inj _ _ h := K.ss.inj h
  ι _ := Equiv.refl _

/-- The configurations between primitives: input `x`, counters `c`, `u`, `v` in unary, output
`o`, accumulator `acc`, payload `pay` and garbage `g`; the copy buffer, the converter's other
stacks and every gadget register are empty. -/
def cfg (x : List Bool) (c u v : ℕ) (o acc pay g : List Bool) : ∀ k, List (Γ E k)
  | .ss .O => o
  | .ss _ => []
  | .own .inp => x
  | .own .cnt => List.replicate c true
  | .own .uu => List.replicate u true
  | .own .vv => List.replicate v true
  | .own .tmp => []
  | .own .acc => acc
  | .own .pay => pay
  | .own .gb => g
  | .own (.ex _) => []

theorem cfg_ext {S : ∀ k, List (Γ E k)} {x : List Bool} {c u v : ℕ} {o acc pay g : List Bool}
    (hss : ∀ k, k ≠ EmitSS.K.O → S (.ss k) = []) (hO : S (.ss .O) = o)
    (hi : S (.own .inp) = x) (hc : S (.own .cnt) = List.replicate c true)
    (hu : S (.own .uu) = List.replicate u true) (hv : S (.own .vv) = List.replicate v true)
    (ht : S (.own .tmp) = []) (ha : S (.own .acc) = acc) (hp : S (.own .pay) = pay)
    (hg : S (.own .gb) = g) (hx : ∀ e, S (.own (.ex e)) = []) :
    S = cfg x c u v o acc pay g := by
  funext k
  rcases k with k | o
  · by_cases hk : k = .O
    · subst hk; exact hO
    · rw [hss k hk]; cases k <;> first | rfl | exact absurd rfl hk
  · cases o with
    | ex e => exact hx e
    | _ => assumption

/-- `cfg_ext` when there are no gadget registers. -/
theorem cfg_ext_of_isEmpty [IsEmpty E] {S : ∀ k, List (Γ E k)} {x : List Bool} {c u v : ℕ}
    {o acc pay g : List Bool}
    (hss : ∀ k, k ≠ EmitSS.K.O → S (.ss k) = []) (hO : S (.ss .O) = o)
    (hi : S (.own .inp) = x) (hc : S (.own .cnt) = List.replicate c true)
    (hu : S (.own .uu) = List.replicate u true) (hv : S (.own .vv) = List.replicate v true)
    (ht : S (.own .tmp) = []) (ha : S (.own .acc) = acc) (hp : S (.own .pay) = pay)
    (hg : S (.own .gb) = g) : S = cfg x c u v o acc pay g :=
  cfg_ext hss hO hi hc hu hv ht ha hp hg fun e => isEmptyElim e

theorem cfg_ss_ne (x : List Bool) (c u v : ℕ) (o acc pay g : List Bool) (k : EmitSS.K)
    (hk : k ≠ .O) : cfg (E := E) x c u v o acc pay g (.ss k) = [] := by
  cases k <;> first | rfl | exact absurd rfl hk

theorem cfg_update_inp [DecidableEq E] (x r : List Bool) (c u v : ℕ) (o acc pay g : List Bool) :
    update (cfg (E := E) x c u v o acc pay g) (.own .inp) r = cfg r c u v o acc pay g := by
  funext k
  rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [cfg]

theorem cfg_update_O [DecidableEq E] (x : List Bool) (c u v : ℕ) (o o' acc pay g : List Bool) :
    update (cfg (E := E) x c u v o acc pay g) (.ss .O) o' = cfg x c u v o' acc pay g := by
  funext k
  rcases k with k | q
  · by_cases hk : k = .O
    · subst hk; simp [cfg]
    · rw [update_of_ne (by simpa using hk)]; cases k <;> first | rfl | exact absurd rfl hk
  · rw [update_of_ne (by simp)]; cases q <;> rfl

theorem init_eq [DecidableEq E] (x : List Bool) :
    update (β := fun k => List (Γ E k)) (fun _ => []) (K.own .inp) (x.map id) =
      cfg x 0 0 0 [] [] [] [] := by
  funext k
  rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [cfg]

/-! ### Writing a number from a unary stack -/

/-- The bits written for the number `m`: framed when `fr` holds, raw otherwise. -/
def numBits (fr : Bool) (m : ℕ) : List Bool :=
  if fr then delimit (Computability.encodeNat m) else Computability.encodeNat m

/-- **One call site of the unary-to-binary converter.** Let the program copy the unary stack
`src` (holding `n` ones) through the copy buffer onto the converter's workspace, add `ofs` units,
and run the converter `UnaryNat.prog fr` embedded through `lab`. Started at `cp1` with the copy
buffer and the converter's workspace empty, it reaches `nxt` within `720 * (n + ofs) + 400` steps
with `numBits fr (n + ofs)` prepended to the output stack and every other stack unchanged. -/
theorem site_run [DecidableEq E] {L : Type} {M : L → TM2.Stmt (Γ E) L Bool}
    {cp1 cp2 off start nxt : L} {lab : UnaryNat.Lab → L} {src : Own E} {ofs : ℕ} {fr : Bool}
    (hsrc : src ≠ .tmp)
    (h1 : M cp1 = moveB (.own src) (.own .tmp) some id cp1 cp2)
    (h2 : M cp2 = splitB (.own .tmp) (.own src) (.ss .A) some id (fun _ => EmitSS.U) cp2 off)
    (h3 : M off = emitR (.ss .A) (cnt EmitSS.U ofs) start)
    (hemb : Embeds emb lab (UnaryNat.prog fr) M) (hstart : lab (.emit .hv) = start)
    (hdone : lab .done = nxt) (n : ℕ) (S : ∀ k, List (Γ E k)) (w : Bool)
    (hS : S (.own src) = List.replicate n true) (ht : S (.own .tmp) = [])
    (hss : ∀ k, k ≠ EmitSS.K.O → S (.ss k) = []) :
    ∃ w', RunLe M (720 * (n + ofs) + 400) ⟨some cp1, w, S⟩
      ⟨some nxt, w', update S (.ss .O) (numBits fr (n + ofs) ++ S (.ss .O))⟩ := by
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := M) h1 (by simp [hsrc])
    (List.replicate n true) (List.replicate n true) [] w S (by rw [hS]; simp)
    (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := M) h2 (by simp [Ne.symm hsrc])
    (by simp) (by simp) id (fun _ => rfl) (List.replicate n true) [] w₁ S₁ rfl
    (by simpa [ht] using h1b)
  have r₃ := emitR_run (M := M) (k := K.ss .A) h3 false S₂
  set S₃ := update S₂ (K.ss .A) (cnt EmitSS.U ofs ++ S₂ (K.ss .A)) with hS₃
  have hA3 : S₃ (.ss .A) = cnt EmitSS.U (n + ofs) := by
    rw [hS₃, update_self, h2c, h1f _ (by simp) (by simp), hss .A (by decide)]
    simp only [List.map_replicate, List.reverse_replicate, List.append_nil, cnt,
      List.replicate_append_replicate]
    congr 1; omega
  have hss3 : ∀ k, k ≠ EmitSS.K.A → S₃ (.ss k) = S (.ss k) := by
    intro k hk
    rw [hS₃, update_of_ne (by simpa using hk), h2f _ (by simp) (by simp) (by simpa using hk),
      h1f _ (by simp) (by simp)]
  have hown3 : ∀ q, S₃ (.own q) = S (.own q) := by
    intro q
    rw [hS₃, update_of_ne (by simp)]
    by_cases hq : q = Own.tmp
    · subst hq; rw [h2a, ht]
    by_cases hq' : q = src
    · subst hq'; rw [h2b, h1a, hS]; simp
    · rw [h2f _ (by simpa using hq) (by simpa using hq') (by simp),
        h1f _ (by simpa using hq') (by simpa using hq)]
  let Si : ∀ k, List (EmitSS.Γ k) := fun k => S₃ (.ss k)
  have hag : Agree emb Si S₃ := fun k => by change S₃ (.ss k) = (S₃ (.ss k)).map id; simp
  have finish : ∀ (w₂ : Bool) (U : ∀ k, List (EmitSS.Γ k)) (B : ℕ),
      RunLe (UnaryNat.prog fr) B ⟨some (.emit .hv), false, Si⟩ ⟨some .done, w₂, U⟩ →
      U .O = numBits fr (n + ofs) ++ S (.ss .O) → (∀ k, k ≠ EmitSS.K.O → U k = []) →
      B ≤ 710 * (n + ofs) + 306 →
      ∃ w', RunLe M (720 * (n + ofs) + 400) ⟨some cp1, w, S⟩
        ⟨some nxt, w', update S (.ss .O) (numBits fr (n + ofs) ++ S (.ss .O))⟩ := by
    intro w₂ U B hr hUO hU hB
    obtain ⟨T, hT, hTa, hTf⟩ := runLe_embed lab hemb hr hag
    rw [hstart, hdone] at hT
    have hTss : ∀ k, T (.ss k) = U k := fun k => by
      have := hTa k; change T (.ss k) = (U k).map id at this; simpa using this
    have hTeq : T = update S (.ss .O) (numBits fr (n + ofs) ++ S (.ss .O)) := by
      funext k
      rcases k with k | q
      · by_cases hk : k = .O
        · subst hk; rw [hTss, hUO]; simp
        · rw [hTss, hU k hk, update_of_ne (by simpa using hk), hss k hk]
      · rw [hTf _ (fun k => by simp [emb]), hown3, update_of_ne (by simp)]
    subst hTeq
    refine ⟨w₂, ((((r₁.trans r₂).trans r₃).le le_rfl).trans hT).mono ?_⟩
    simp only [List.length_replicate]
    omega
  cases fr
  · obtain ⟨w₂, U, hr, hUO, hUA, hUH, hUT, hUX, hUf⟩ := UnaryNat.run_raw (n + ofs) (S (.ss .O))
      false Si hA3 ((hss3 .H (by decide)).trans (hss .H (by decide)))
      ((hss3 .T (by decide)).trans (hss .T (by decide))) (hss3 .O (by decide))
      ((hss3 .X (by decide)).trans (hss .X (by decide)))
    refine finish w₂ U _ hr (by simp [hUO, numBits]) (fun k hk => ?_) le_rfl
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    by_cases hkX : k = .X; · subst hkX; exact hUX
    rw [hUf k hkA hkH hkT hk hkX]
    exact (hss3 k hkA).trans (hss k hk)
  · obtain ⟨U, hr, hUO, hUA, hUH, hUT, hUf⟩ := UnaryNat.run_framed (n + ofs) (S (.ss .O))
      false Si hA3 ((hss3 .H (by decide)).trans (hss .H (by decide)))
      ((hss3 .T (by decide)).trans (hss .T (by decide))) (hss3 .O (by decide))
    refine finish false U _ hr (by simp [hUO, numBits]) (fun k hk => ?_) (by omega)
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    rw [hUf k hkA hkH hkT hk]
    exact (hss3 k hkA).trans (hss k hk)

/-! ### The loop's labels -/

/-- The labels of the edge loop: reading the vertex count, testing for another edge, reading its
endpoints, entering the gadget, and the four closing steps before the vertex-count emission. -/
structure Labels (L : Type) where
  /-- Reading the unary vertex count onto the counter. -/
  rdN : L
  /-- Dropping the count's terminator. -/
  popN : L
  /-- Testing whether another edge follows. -/
  top : L
  /-- Reading an edge's first endpoint. -/
  rdU : L
  /-- Dropping the first endpoint's terminator. -/
  popU : L
  /-- Reading an edge's second endpoint. -/
  rdV : L
  /-- Dropping the second endpoint's terminator. -/
  popV : L
  /-- The gadget's entry. -/
  gadget : L
  /-- Writing the closing number. -/
  f1 : L
  /-- Moving the accumulated output to the payload buffer. -/
  f2 : L
  /-- Framing the payload back onto the accumulator. -/
  f3 : L
  /-- Moving the framed output onto the output stack. -/
  f4 : L
  /-- The vertex-count emission's entry. -/
  count : L
  /-- Halting. -/
  done : L

/-- The program `M` has the edge loop's statements at the labels `ℓ`, and closes by writing the
number `kc` and framing the accumulated output. -/
structure IsLoop [DecidableEq E] {L : Type} (M : L → TM2.Stmt (Γ E) L Bool) (ℓ : Labels L)
    (kc : ℕ) : Prop where
  rdN : M ℓ.rdN = moveB (.own .inp) (.own .cnt) dOne (fun _ => true) ℓ.rdN ℓ.popN
  popN : M ℓ.popN = .pop (.own .inp) (fun _ o => o.isSome)
    (.branch id (.goto fun _ => ℓ.top) (.goto fun _ => ℓ.done))
  top : M ℓ.top = .peek (.own .inp) (fun _ o => o.isSome)
    (.branch id (.goto fun _ => ℓ.rdU) (.goto fun _ => ℓ.f1))
  rdU : M ℓ.rdU = moveB (.own .inp) (.own .uu) dOne (fun _ => true) ℓ.rdU ℓ.popU
  popU : M ℓ.popU = .pop (.own .inp) (fun _ o => o.isSome)
    (.branch id (.goto fun _ => ℓ.rdV) (.goto fun _ => ℓ.done))
  rdV : M ℓ.rdV = moveB (.own .inp) (.own .vv) dOne (fun _ => true) ℓ.rdV ℓ.popV
  popV : M ℓ.popV = .pop (.own .inp) (fun _ o => o.isSome)
    (.branch id (.goto fun _ => ℓ.gadget) (.goto fun _ => ℓ.done))
  f1 : M ℓ.f1 = emitR (.ss .O) (Computability.encodeNat kc) ℓ.f2
  f2 : M ℓ.f2 = moveB (.own .acc) (.own .pay) some id ℓ.f2 ℓ.f3
  f3 : M ℓ.f3 = emitFrame (.own .pay) (.own .acc) some id ℓ.f3 ℓ.f4
  f4 : M ℓ.f4 = moveB (.own .acc) (.ss .O) some id ℓ.f4 ℓ.count
  done : M ℓ.done = .halt

section Runs

variable [DecidableEq E] {L : Type} {M : L → TM2.Stmt (Γ E) L Bool} {ℓ : Labels L} {kc : ℕ}

theorem pop_step (self yes : L) (hp : M self = .pop (.own .inp) (fun _ o => o.isSome)
      (.branch id (.goto fun _ => yes) (.goto fun _ => ℓ.done)))
    (x : List Bool) (c u v : ℕ) (o acc pay g : List Bool) (w b : Bool) (rest : List Bool)
    (hx : x = b :: rest) :
    Run M 1 ⟨some self, w, cfg x c u v o acc pay g⟩
      ⟨some yes, true, cfg rest c u v o acc pay g⟩ := by
  apply Run.single
  subst hx
  rw [← cfg_update_inp (b :: rest) rest]
  simp only [hp, TM2.stepAux]
  rw [show cfg (E := E) (b :: rest) c u v o acc pay g (.own .inp) = b :: rest from rfl]
  simp

theorem pop_fail (self yes : L) (hp : M self = .pop (.own .inp) (fun _ o => o.isSome)
      (.branch id (.goto fun _ => yes) (.goto fun _ => ℓ.done)))
    (c u v : ℕ) (o acc pay g : List Bool) (w : Bool) :
    Run M 1 ⟨some self, w, cfg [] c u v o acc pay g⟩
      ⟨some ℓ.done, false, cfg [] c u v o acc pay g⟩ := by
  apply Run.single
  conv_rhs => rw [← cfg_update_inp [] []]
  simp only [hp, TM2.stepAux]
  rw [show cfg (E := E) [] c u v o acc pay g (.own .inp) = [] from rfl]
  simp

theorem top_step (h : IsLoop M ℓ kc) (x : List Bool) (hx : x ≠ []) (c u v : ℕ)
    (o acc pay g : List Bool) (w : Bool) :
    Run M 1 ⟨some ℓ.top, w, cfg x c u v o acc pay g⟩
      ⟨some ℓ.rdU, true, cfg x c u v o acc pay g⟩ := by
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil hx
  exact Run.single (by simp [h.top, TM2.stepAux, cfg])

theorem top_empty (h : IsLoop M ℓ kc) (c u v : ℕ) (o acc pay g : List Bool) (w : Bool) :
    Run M 1 ⟨some ℓ.top, w, cfg [] c u v o acc pay g⟩
      ⟨some ℓ.f1, false, cfg [] c u v o acc pay g⟩ :=
  Run.single (by simp [h.top, TM2.stepAux, cfg])

/-- Reading the unary vertex count. -/
theorem rdN_run (h : IsLoop M ℓ kc) (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest)
    (w : Bool) :
    ∃ w', Run M (n + 1) ⟨some ℓ.rdN, w, cfg (List.replicate n true ++ rest) 0 0 0 [] [] [] []⟩
      ⟨some ℓ.popN, w', cfg rest n 0 0 [] [] [] []⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := M) h.rdN (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) 0 0 0 [] [] [] []) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest n 0 0 [] [] [] [] := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (intro e; rw [hf _ (by simp) (by simp)]; rfl)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

/-- Reading the first endpoint of an edge. -/
theorem rdU_run (h : IsLoop M ℓ kc) (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest)
    (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w', Run M (n + 1) ⟨some ℓ.rdU, w, cfg (List.replicate n true ++ rest) c 0 0 [] acc [] g⟩
      ⟨some ℓ.popU, w', cfg rest c n 0 [] acc [] g⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := M) h.rdU (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) c 0 0 [] acc [] g) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest c n 0 [] acc [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (intro e; rw [hf _ (by simp) (by simp)]; rfl)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

/-- Reading the second endpoint of an edge. -/
theorem rdV_run (h : IsLoop M ℓ kc) (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest)
    (c u : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w', Run M (n + 1) ⟨some ℓ.rdV, w, cfg (List.replicate n true ++ rest) c u 0 [] acc [] g⟩
      ⟨some ℓ.popV, w', cfg rest c u n [] acc [] g⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := M) h.rdV (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) c u 0 [] acc [] g) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest c u n [] acc [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (intro e; rw [hf _ (by simp) (by simp)]; rfl)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

/-- Discarding the endpoints: two moves of the endpoint stacks onto the garbage stack. -/
theorem clean_run {clU clV next : L}
    (hU : M clU = moveB (.own .uu) (.own .gb) some id clU clV)
    (hV : M clV = moveB (.own .vv) (.own .gb) some id clV next)
    (x : List Bool) (c u v : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w', Run M (u + v + 2) ⟨some clU, w, cfg x c u v [] acc [] g⟩
      ⟨some next, w', cfg x c 0 0 [] acc []
        (List.replicate v true ++ (List.replicate u true ++ g))⟩ := by
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := M) hU (by simp)
    (List.replicate u true) (List.replicate u true) [] w (cfg x c u v [] acc [] g)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₁ : S₁ = cfg x c 0 v [] acc [] (List.replicate u true ++ g) := by
    apply cfg_ext
    all_goals first
      | (intro e; rw [h1f _ (by simp) (by simp)]; rfl)
      | (intro k hk; rw [h1f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h1a)
      | (simpa [cfg] using h1b)
      | (rw [h1f _ (by simp) (by simp)]; rfl)
  subst e₁
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := M) hV (by simp)
    (List.replicate v true) (List.replicate v true) [] w₁
    (cfg x c 0 v [] acc [] (List.replicate u true ++ g))
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg x c 0 0 [] acc [] (List.replicate v true ++ (List.replicate u true ++ g)) := by
    apply cfg_ext
    all_goals first
      | (intro e; rw [h2f _ (by simp) (by simp)]; rfl)
      | (intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; rfl)
  subst e₂
  exact ⟨w₂, (r₁.trans r₂).of_eq (by simp; omega)⟩

/-- Reading one edge: from `ℓ.top` with the edge's two unary endpoints on the input to the gadget's
entry label, with the endpoints on their stacks. -/
theorem read_edge (h : IsLoop M ℓ kc) (u v : ℕ) (r : List Bool) (c : ℕ) (acc g : List Bool)
    (w : Bool) :
    ∃ w', Run M (u + v + 5)
      ⟨some ℓ.top, w, cfg (List.replicate u true ++ false :: (List.replicate v true ++ false :: r))
        c 0 0 [] acc [] g⟩
      ⟨some ℓ.gadget, w', cfg r c u v [] acc [] g⟩ := by
  have r₀ := top_step h (List.replicate u true ++ false :: (List.replicate v true ++ false :: r))
    (by simp) c 0 0 [] acc [] g w
  obtain ⟨w₁, r₁⟩ := rdU_run h u (false :: (List.replicate v true ++ false :: r)) rfl c acc g true
  have r₂ := pop_step (ℓ := ℓ) ℓ.popU ℓ.rdV h.popU
    (false :: (List.replicate v true ++ false :: r)) c u 0 [] acc [] g w₁ false _ rfl
  obtain ⟨w₃, r₃⟩ := rdV_run h v (false :: r) rfl c u acc g true
  have r₄ := pop_step (ℓ := ℓ) ℓ.popV ℓ.gadget h.popV (false :: r) c u v [] acc [] g w₃ false _
    rfl
  exact ⟨true, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).of_eq (by omega)⟩

/-- The end of the input: write `kc`, frame the accumulated edge output, and hand over to the
vertex-count emission at `ℓ.count`. -/
theorem close_run (h : IsLoop M ℓ kc) (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w', RunLe M (4 * acc.length + 8)
      ⟨some ℓ.top, w, cfg [] c 0 0 [] acc [] g⟩
      ⟨some ℓ.count, w', cfg [] c 0 0 (delimit acc.reverse ++ Computability.encodeNat kc)
        [] [] g⟩ := by
  have r₀ := top_empty h c 0 0 [] acc [] g w
  have r₁ := emitR_run (M := M) (k := K.ss .O) h.f1 false (cfg [] c 0 0 [] acc [] g)
  rw [cfg_update_O] at r₁
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := M) h.f2 (by simp) acc acc [] false
    (cfg [] c 0 0 (Computability.encodeNat kc ++ []) acc [] g) (by simp [cfg])
    (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg [] c 0 0 (Computability.encodeNat kc) [] acc.reverse g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (intro e; rw [h2f _ (by simp) (by simp)]; rfl)
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; simp [cfg])
  subst e₂
  obtain ⟨S₃, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := M) h.f3 (by simp) id (fun _ => rfl)
    acc.reverse [] w₂ (cfg [] c 0 0 (Computability.encodeNat kc) [] acc.reverse g) rfl
    (by simp [cfg])
  have e₃ : S₃ = cfg [] c 0 0 (Computability.encodeNat kc) (delimit acc.reverse).reverse [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h3f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (intro e; rw [h3f _ (by simp) (by simp)]; rfl)
      | (simpa [cfg] using h3a)
      | (simpa [cfg] using h3b)
      | (rw [h3f _ (by simp) (by simp)]; simp [cfg])
  subst e₃
  obtain ⟨w₄, S₄, r₄, h4a, h4b, h4f⟩ := moveB_run (M := M) h.f4 (by simp)
    (delimit acc.reverse).reverse (delimit acc.reverse).reverse [] false
    (cfg [] c 0 0 (Computability.encodeNat kc) (delimit acc.reverse).reverse [] g)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₄ : S₄ = cfg [] c 0 0 (delimit acc.reverse ++ Computability.encodeNat kc) [] [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h4f _ (by simp) (by simpa using hk)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (intro e; rw [h4f _ (by simp) (by simp)]; rfl)
      | (simpa [cfg] using h4a)
      | (simpa [cfg] using h4b)
      | (rw [h4f _ (by simp) (by simp)]; simp [cfg])
  subst e₄
  refine ⟨w₄, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.mono ?_⟩
  simp only [List.length_reverse, length_delimit]
  omega

end Runs

/-! ### The edge loop as a function -/

section Function

variable (step : ℕ → ℕ → ℕ → ℕ × List Bool)

/-- The edge loop as a function: starting from counter `c`, each edge `(u, v)` read from the
unary input moves the counter from `c` to `(step c u v).1` and contributes `(step c u v).2`; the
result is the final counter and the concatenated contributions, or `none` when the input ends
inside an edge. -/
def edgesF (c : ℕ) (x : List Bool) : Option (ℕ × List Bool) :=
  if x = [] then some (c, []) else
  match h₁ : x.dropWhile id with
  | [] => none
  | _ :: r =>
    match h₂ : r.dropWhile id with
    | [] => none
    | _ :: t =>
      have : t.length < x.length := by
        have a := List.length_dropWhile_le id x
        have b := List.length_dropWhile_le id r
        rw [h₁] at a; rw [h₂] at b
        simp only [List.length_cons] at a b
        omega
      (edgesF (step c (ones x) (ones r)).1 t).map fun p =>
        (p.1, (step c (ones x) (ones r)).2 ++ p.2)
termination_by x.length

theorem edgesF_nil {c : ℕ} : edgesF step c [] = some (c, []) := by
  rw [edgesF]; simp

theorem edgesF_none₁ {c : ℕ} {x : List Bool} (hx : x ≠ []) (h₁ : x.dropWhile id = []) :
    edgesF step c x = none := by
  rw [edgesF]; simp only [hx, ite_false]
  split
  · rfl
  · rename_i h; rw [h₁] at h; cases h

theorem edgesF_none₂ {c : ℕ} {x r : List Bool} {b : Bool} (hx : x ≠ [])
    (h₁ : x.dropWhile id = b :: r) (h₂ : r.dropWhile id = []) : edgesF step c x = none := by
  rw [edgesF]; simp only [hx, ite_false]
  split
  · rfl
  · rename_i r' h
    rw [h₁] at h
    obtain ⟨-, rfl⟩ := List.cons.inj h
    split
    · rfl
    · rename_i h'; rw [h₂] at h'; cases h'

theorem edgesF_cons {c : ℕ} {x r t : List Bool} {b b' : Bool} (hx : x ≠ [])
    (h₁ : x.dropWhile id = b :: r) (h₂ : r.dropWhile id = b' :: t) :
    edgesF step c x = (edgesF step (step c (ones x) (ones r)).1 t).map fun p =>
      (p.1, (step c (ones x) (ones r)).2 ++ p.2) := by
  rw [edgesF]; simp only [hx, ite_false]
  split
  · rename_i h; rw [h₁] at h; cases h
  · rename_i r' h
    rw [h₁] at h
    obtain ⟨-, rfl⟩ := List.cons.inj h
    split
    · rename_i h'; rw [h₂] at h'; cases h'
    · rename_i t' h'
      rw [h₂] at h'
      obtain ⟨-, rfl⟩ := List.cons.inj h'
      rfl

/-- The edge loop on the unary encoding of an edge list: the counter is threaded through `step`. -/
def allSteps (c : ℕ) : List (ℕ × ℕ) → ℕ × List Bool
  | [] => (c, [])
  | (u, v) :: es =>
    let p := allSteps (step c u v).1 es
    (p.1, (step c u v).2 ++ p.2)

theorem edgesF_edgeBits :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), edgesF step c (edgeBits es) = some (allSteps step c es)
  | [], c => by simp [edgeBits, edgesF_nil, allSteps]
  | (u, v) :: es, c => by
    have hx : edgeBits ((u, v) :: es) =
        List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [hx, edgesF_cons step (by simp) (GraphColoring.Hardness.dropWhile_unary _ _)
      (GraphColoring.Hardness.dropWhile_unary _ _), GraphColoring.Hardness.ones_unary,
      GraphColoring.Hardness.ones_unary, edgesF_edgeBits es]
    rfl

variable (count : ℕ → List Bool) (kc : ℕ)

/-- The output of the edge loop started with counter `c` and accumulator `acc`: the count block
`count N` of the final counter `N`, the framed edge output, then `kc` in binary. -/
def loopOut (c : ℕ) (acc x : List Bool) : List Bool :=
  match edgesF step c x with
  | none => []
  | some (N, be) => count N ++ delimit (acc.reverse ++ be) ++ Computability.encodeNat kc

/-- The transducer's function on all bit strings: the leading unary block is the starting
counter, and the rest is read as an edge list. -/
def convF (x : List Bool) : List Bool :=
  match x.dropWhile id with
  | [] => []
  | _ :: r => loopOut step count kc (ones x) [] r

theorem convF_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    convF step count kc (encodeE n es) =
      count (allSteps step n es).1 ++ delimit (allSteps step n es).2 ++
        Computability.encodeNat kc := by
  rw [encodeE_eq, convF, GraphColoring.Hardness.dropWhile_unary]
  simp only [loopOut, GraphColoring.Hardness.ones_unary, edgesF_edgeBits, List.reverse_nil,
    List.nil_append]

end Function

/-! ### The machine computes `convF` -/

section Loop

variable [DecidableEq E] {L : Type} {M : L → TM2.Stmt (Γ E) L Bool} {ℓ : Labels L} {kc : ℕ}
  {step : ℕ → ℕ → ℕ → ℕ × List Bool} {count : ℕ → List Bool}

/-- **The edge loop.** Suppose the gadget, entered with the endpoints `u`, `v` on their stacks,
returns to `ℓ.top` within `gb c u v` steps after moving the counter to `(step c u v).1` and
prepending the reversed output `(step c u v).2` to the accumulator; suppose the vertex-count
emission at `ℓ.count` writes `count c` within `cb c` steps; and suppose the bound `B c L A` covers
each case (`hfail`, `hfin`, `hstep`). Then the machine started at `ℓ.top` on an input `x` halts at
`ℓ.done` within `B c x.length acc.length` steps with `loopOut` on the output stack. -/
theorem loop_run (h : IsLoop M ℓ kc) (gb : ℕ → ℕ → ℕ → ℕ) (cb : ℕ → ℕ) (B : ℕ → ℕ → ℕ → ℕ)
    (hgad : ∀ (r : List Bool) (c u v : ℕ) (acc g : List Bool) (w : Bool), ∃ w' g',
      RunLe M (gb c u v) ⟨some ℓ.gadget, w, cfg r c u v [] acc [] g⟩
        ⟨some ℓ.top, w', cfg r (step c u v).1 0 0 [] ((step c u v).2.reverse ++ acc) [] g'⟩)
    (hcount : ∀ (c : ℕ) (o g : List Bool) (w : Bool), ∃ w' T,
      RunLe M (cb c) ⟨some ℓ.count, w, cfg [] c 0 0 o [] [] g⟩ ⟨some ℓ.done, w', T⟩ ∧
        T (.ss .O) = count c ++ o)
    (hfail : ∀ c n A, n + 5 ≤ B c n A)
    (hfin : ∀ c A, 4 * A + 8 + cb c ≤ B c 0 A)
    (hstep : ∀ c u v n A, u + v + 5 + gb c u v +
      B (step c u v).1 n ((step c u v).2.length + A) ≤ B c (n + u + v + 2) A)
    (x : List Bool) (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe M (B c x.length acc.length)
      ⟨some ℓ.top, w, cfg x c 0 0 [] acc [] g⟩ ⟨some ℓ.done, w', T⟩ ∧
      T (.ss .O) = loopOut step count kc c acc x := by
  by_cases hx : x = []
  · subst hx
    obtain ⟨w₁, r₁⟩ := close_run h c acc g w
    obtain ⟨w₂, T, r₂, hT⟩ := hcount c (delimit acc.reverse ++ Computability.encodeNat kc) g w₁
    refine ⟨w₂, T, (r₁.trans r₂).mono ?_, ?_⟩
    · have := hfin c acc.length
      simp only [List.length_nil]
      omega
    · rw [hT, loopOut, edgesF_nil]
      simp [List.append_assoc]
  have hsplit := ones_split x
  have r₀ := top_step h x hx c 0 0 [] acc [] g w
  cases h₁ : x.dropWhile id with
  | nil =>
    rw [h₁, List.append_nil] at hsplit
    obtain ⟨w₁, r₁⟩ := rdU_run h (ones x) [] rfl c acc g true
    rw [List.append_nil, ← hsplit] at r₁
    have r₂ := pop_fail (ℓ := ℓ) ℓ.popU ℓ.rdV h.popU c (ones x) 0 [] acc [] g w₁
    refine ⟨false, _, ((r₀.trans r₁).trans r₂).le le_rfl |>.mono ?_, ?_⟩
    · have : ones x ≤ x.length := by rw [length_split x]; omega
      have := hfail c x.length acc.length
      omega
    · simp [loopOut, edgesF_none₁ step hx h₁, cfg]
  | cons b r =>
    have hb := head_false h₁
    subst hb
    rw [h₁] at hsplit
    have hsplit' := ones_split r
    obtain ⟨w₁, r₁⟩ := rdU_run h (ones x) (false :: r) rfl c acc g true
    rw [← hsplit] at r₁
    have r₂ := pop_step (ℓ := ℓ) ℓ.popU ℓ.rdV h.popU (false :: r) c (ones x) 0 [] acc [] g w₁
      false r rfl
    cases h₂ : r.dropWhile id with
    | nil =>
      rw [h₂, List.append_nil] at hsplit'
      obtain ⟨w₃, r₃⟩ := rdV_run h (ones r) [] rfl c (ones x) acc g true
      rw [List.append_nil, ← hsplit'] at r₃
      have r₄ := pop_fail (ℓ := ℓ) ℓ.popV ℓ.gadget h.popV c (ones x) (ones r) [] acc [] g w₃
      refine ⟨false, _, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.mono ?_, ?_⟩
      · have h1 : ones x + 1 + r.length ≤ x.length := by
          rw [length_split x, h₁, List.length_cons]; omega
        have h2 : ones r ≤ r.length := by rw [length_split r]; omega
        have := hfail c x.length acc.length
        omega
      · simp [loopOut, edgesF_none₂ step hx h₁ h₂, cfg]
    | cons b' t =>
      have hb' := head_false h₂
      subst hb'
      rw [h₂] at hsplit'
      have hx' : x = List.replicate (ones x) true ++ false ::
          (List.replicate (ones r) true ++ false :: t) := by
        have h := hsplit
        rw [hsplit'] at h
        exact h
      obtain ⟨w₁, re⟩ := read_edge h (ones x) (ones r) t c acc g w
      rw [← hx'] at re
      obtain ⟨w₂, g₂, rg⟩ := hgad t c (ones x) (ones r) acc g w₁
      have hlt : t.length + ones x + ones r + 2 = x.length := by
        rw [length_split x, h₁, List.length_cons, length_split r, h₂, List.length_cons]; omega
      obtain ⟨w₃, T, rl, hT⟩ := loop_run h gb cb B hgad hcount hfail hfin hstep t
        (step c (ones x) (ones r)).1 ((step c (ones x) (ones r)).2.reverse ++ acc) g₂ w₂
      refine ⟨w₃, T, ((re.le le_rfl).trans rg |>.trans rl).mono ?_, ?_⟩
      · have := hstep c (ones x) (ones r) t.length acc.length
        simp only [List.length_append, List.length_reverse] at rl ⊢
        rw [← hlt]
        omega
      · rw [hT]
        unfold loopOut
        rw [edgesF_cons step hx h₁ h₂]
        cases edgesF step (step c (ones x) (ones r)).1 t with
        | none => rfl
        | some be => simp [List.reverse_append, List.append_assoc]
termination_by x.length
decreasing_by omega

/-- **The whole run.** Under the hypotheses of `loop_run`, if also `B` is monotone in the input
length, the machine started at `ℓ.rdN` on any bit string `x` halts at `ℓ.done` within
`x.length + 2 + B (ones x) x.length 0` steps with `convF x` on the output stack. -/
theorem start_run (h : IsLoop M ℓ kc) (gb : ℕ → ℕ → ℕ → ℕ) (cb : ℕ → ℕ) (B : ℕ → ℕ → ℕ → ℕ)
    (hgad : ∀ (r : List Bool) (c u v : ℕ) (acc g : List Bool) (w : Bool), ∃ w' g',
      RunLe M (gb c u v) ⟨some ℓ.gadget, w, cfg r c u v [] acc [] g⟩
        ⟨some ℓ.top, w', cfg r (step c u v).1 0 0 [] ((step c u v).2.reverse ++ acc) [] g'⟩)
    (hcount : ∀ (c : ℕ) (o g : List Bool) (w : Bool), ∃ w' T,
      RunLe M (cb c) ⟨some ℓ.count, w, cfg [] c 0 0 o [] [] g⟩ ⟨some ℓ.done, w', T⟩ ∧
        T (.ss .O) = count c ++ o)
    (hfail : ∀ c n A, n + 5 ≤ B c n A)
    (hfin : ∀ c A, 4 * A + 8 + cb c ≤ B c 0 A)
    (hstep : ∀ c u v n A, u + v + 5 + gb c u v +
      B (step c u v).1 n ((step c u v).2.length + A) ≤ B c (n + u + v + 2) A)
    (hmono : ∀ c n n' A, n ≤ n' → B c n A ≤ B c n' A) (x : List Bool) :
    ∃ w' T, RunLe M (x.length + 2 + B (ones x) x.length 0)
      ⟨some ℓ.rdN, false, cfg x 0 0 0 [] [] [] []⟩ ⟨some ℓ.done, w', T⟩ ∧
      T (.ss .O) = convF step count kc x := by
  obtain ⟨w₁, r₁⟩ := rdN_run h (ones x) (x.dropWhile id) (ends_dropWhile x) false
  rw [← ones_split x] at r₁
  have hlen := length_split x
  cases hd : x.dropWhile id with
  | nil =>
    rw [hd] at r₁
    have r₂ := pop_fail (ℓ := ℓ) ℓ.popN ℓ.top h.popN (ones x) 0 0 [] [] [] [] w₁
    refine ⟨false, _, (r₁.trans r₂).le le_rfl |>.mono ?_, ?_⟩
    · rw [hd] at hlen; simp only [List.length_nil, Nat.add_zero] at hlen; omega
    · simp [convF, hd, cfg]
  | cons b r =>
    rw [hd] at r₁
    have r₂ := pop_step (ℓ := ℓ) ℓ.popN ℓ.top h.popN (b :: r) (ones x) 0 0 [] [] [] [] w₁ b r
      rfl
    obtain ⟨w₃, T, r₃, hT⟩ := loop_run h gb cb B hgad hcount hfail hfin hstep r (ones x) [] []
      true
    refine ⟨w₃, T, ((r₁.trans r₂).le le_rfl).trans r₃ |>.mono ?_, ?_⟩
    · rw [hd, List.length_cons] at hlen
      have := hmono (ones x) r.length x.length 0 (by omega)
      simp only [List.length_nil] at this ⊢
      omega
    · rw [hT]; simp [convF, hd]

/-- **The transducer runs in polynomial time.** Under the hypotheses of `start_run`, if the run's
step bound is at most the polynomial `P` in the input length, then `convF` is polynomial-time
computable. -/
theorem isPolyTime_convF [Finite E] [Finite L] (h : IsLoop M ℓ kc)
    (gb : ℕ → ℕ → ℕ → ℕ) (cb : ℕ → ℕ) (B : ℕ → ℕ → ℕ → ℕ)
    (hgad : ∀ (r : List Bool) (c u v : ℕ) (acc g : List Bool) (w : Bool), ∃ w' g',
      RunLe M (gb c u v) ⟨some ℓ.gadget, w, cfg r c u v [] acc [] g⟩
        ⟨some ℓ.top, w', cfg r (step c u v).1 0 0 [] ((step c u v).2.reverse ++ acc) [] g'⟩)
    (hcount : ∀ (c : ℕ) (o g : List Bool) (w : Bool), ∃ w' T,
      RunLe M (cb c) ⟨some ℓ.count, w, cfg [] c 0 0 o [] [] g⟩ ⟨some ℓ.done, w', T⟩ ∧
        T (.ss .O) = count c ++ o)
    (hfail : ∀ c n A, n + 5 ≤ B c n A)
    (hfin : ∀ c A, 4 * A + 8 + cb c ≤ B c 0 A)
    (hstep : ∀ c u v n A, u + v + 5 + gb c u v +
      B (step c u v).1 n ((step c u v).2.length + A) ≤ B c (n + u + v + 2) A)
    (hmono : ∀ c n n' A, n ≤ n' → B c n A ≤ B c n' A) (P : Polynomial ℕ)
    (hP : ∀ x : List Bool, x.length + 2 + B (ones x) x.length 0 ≤ P.eval x.length) :
    ComplexityTheory.IsPolyTime (convF step count kc) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have : Fintype L := Fintype.ofFinite L
  let comp : Host.Comp :=
    { K := K E, Γ := Γ E, L := L, prog := M, ks := Finset.univ.toList
      ks_nodup := Finset.nodup_toList _, mem_ks := fun k => by simp }
  apply Host.isPolyTime_reduction (c := comp) (cX := K.own .inp) (cO := K.ss .O)
    (gX := id) (start := ℓ.rdN) (done := ℓ.done) (Equiv.refl Bool) (convF step count kc) P h.done
  intro x
  obtain ⟨w, T, r, hT⟩ := start_run h gb cb B hgad hcount hfail hfin hstep hmono x
  refine ⟨w, T, ?_, ?_⟩
  · rw [init_eq]
    exact r.mono (hP x)
  · change T (.ss .O) = (convF step count kc x).map id
    simpa using hT

end Loop

end MetaMathlibExt.Complexity.NPComplete.GraphColoring.EdgeLoop
