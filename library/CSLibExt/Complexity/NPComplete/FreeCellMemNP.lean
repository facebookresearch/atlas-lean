/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FreeCellCompleteness
import CSLibExt.Complexity.NPComplete.FreeCellVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Computability.TuringMachine.Composition

/-!
# GENERALIZED FREECELL belongs to NP

The certificate is a macro plan: its states and one record per step. A record of kind `0` checks
one move against the list of successors. Other records certify transfers of runs of cards through
tables of local checks. A feasible well-formed task has a macro plan of polynomial encoding length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell

open List Internal Relation
open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

/-! ### Polynomial time -/

section Computation

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

@[local fun_prop]
private theorem reverse_comp {l : α → List β} (hl : PolyRaw l) :
    PolyRaw fun a => (l a).reverse :=
  hl.comp PolyRaw.reverse

@[local fun_prop]
private theorem tail_comp {l : α → List β} (hl : PolyRaw l) : PolyRaw fun a => (l a).tail :=
  hl.comp PolyRaw.tail

@[local fun_prop]
private theorem zip_comp {γ : Type} [BitstringEncoding γ] {l : α → List β} {m : α → List γ}
    (hl : PolyRaw l) (hm : PolyRaw m) : PolyRaw fun a => (l a).zip (m a) :=
  (hl.pair hm).comp PolyRaw.zip

@[local fun_prop]
private theorem le_comp {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a ≤ g a) :=
  PolyRaw.le hf hg

@[local fun_prop]
private theorem bne_comp {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => p a != q a :=
  PolyRaw.boolOp (· != ·) hp hq

@[local fun_prop]
private theorem matchB_comp {x : α → Card} {p : α → List Card} (hx : PolyRaw x) (hp : PolyRaw p) :
    PolyRaw fun a => matchB (x a) (p a) := by
  unfold matchB
  fun_prop

private theorem raw_pickups : PolyRaw pickups := by
  unfold pickups
  fun_prop

@[local fun_prop]
private theorem pickups_comp {s : α → State} (hs : PolyRaw s) : PolyRaw fun a => pickups (s a) :=
  hs.comp raw_pickups

private theorem raw_drops : PolyRaw fun q : ℕ × ℕ × State × Card =>
    drops q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold drops
  fun_prop

@[local fun_prop]
private theorem drops_comp {w c : α → ℕ} {t : α → State} {x : α → Card} (hw : PolyRaw w)
    (hc : PolyRaw c) (ht : PolyRaw t) (hx : PolyRaw x) :
    PolyRaw fun a => drops (w a) (c a) (t a) (x a) :=
  (hw.pair (hc.pair (ht.pair hx))).comp raw_drops

@[local fun_prop]
private theorem succs_comp {w c : α → ℕ} {s : α → State} (hw : PolyRaw w) (hc : PolyRaw c)
    (hs : PolyRaw s) : PolyRaw fun a => succs (w a) (c a) (s a) := by
  unfold succs
  fun_prop

private theorem raw_wfB : PolyRaw wfB := by
  unfold wfB
  fun_prop

@[local fun_prop]
private theorem chainB_comp {C : α → List Card} (hC : PolyRaw C) :
    PolyRaw fun a => chainB (C a) := by
  unfold chainB
  fun_prop

@[local fun_prop]
private theorem supB_comp {P : α → List Card} {x : α → Card} (hP : PolyRaw P) (hx : PolyRaw x) :
    PolyRaw fun a => supB (P a) (x a) := by
  unfold supB
  fun_prop

@[local fun_prop]
private theorem permB_comp {γ : Type} [BitstringEncoding γ] [DecidableEq γ] {l l' : α → List γ}
    (hl : PolyRaw l) (hl' : PolyRaw l') : PolyRaw fun a => permB (l a) (l' a) := by
  unfold permB
  fun_prop

@[local fun_prop]
private theorem asideP_comp {W : α → State} {lp : α → ℕ} (hW : PolyRaw W) (hlp : PolyRaw lp) :
    PolyRaw fun a => asideP (W a) (lp a) := by
  unfold asideP
  fun_prop

@[local fun_prop]
private theorem asideW_comp {W : α → State} {lp : α → ℕ} (hW : PolyRaw W) (hlp : PolyRaw lp) :
    PolyRaw fun a => asideW (W a) (lp a) := by
  unfold asideW
  fun_prop

@[local fun_prop]
private theorem baseB_comp {r : α → MNode} (hr : PolyRaw r) : PolyRaw fun a => baseB (r a) := by
  unfold baseB
  fun_prop

private theorem raw_ruleB : PolyRaw fun q : List MNode × ℕ × MNode => ruleB q.1 q.2.1 q.2.2 := by
  unfold ruleB
  fun_prop

@[local fun_prop]
private theorem ruleB_comp {ns : α → List MNode} {k : α → ℕ} {r : α → MNode} (hns : PolyRaw ns)
    (hk : PolyRaw k) (hr : PolyRaw r) : PolyRaw fun a => ruleB (ns a) (k a) (r a) :=
  (hns.pair (hk.pair hr)).comp raw_ruleB

@[local fun_prop]
private theorem nodeB_comp {ns : α → List MNode} {k : α → ℕ} (hns : PolyRaw ns) (hk : PolyRaw k) :
    PolyRaw fun a => nodeB (ns a) (k a) := by
  unfold nodeB
  fun_prop

@[local fun_prop]
private theorem nodesB_comp {ns : α → List MNode} (hns : PolyRaw ns) :
    PolyRaw fun a => nodesB (ns a) := by
  unfold nodesB
  exact PolyRaw.all_comp (p := fun a k => nodeB (ns a) k) (PolyRaw.range_length_comp hns)
    (by fun_prop)

@[local fun_prop]
private theorem transferB_comp {i : α → FreeCellInstance} {s s' : α → State} {e : α → MStep}
    (hi : PolyRaw i) (hs : PolyRaw s) (hs' : PolyRaw s') (he : PolyRaw e) :
    PolyRaw fun a => transferB (i a) (s a) (s' a) (e a) := by
  unfold transferB transferState slot
  fun_prop

@[local fun_prop]
private theorem stepB_comp {i : α → FreeCellInstance} {s s' : α → State} {e : α → MStep}
    (hi : PolyRaw i) (hs : PolyRaw s) (hs' : PolyRaw s') (he : PolyRaw e) :
    PolyRaw fun a => stepB (i a) (s a) (s' a) (e a) := by
  unfold stepB
  fun_prop

private theorem raw_macroPlanB :
    PolyRaw fun q : FreeCellInstance × MCert => macroPlanB q.1 q.2 := by
  unfold macroPlanB
  fun_prop

private theorem raw_macro_verify :
    PolyRaw fun q : FreeCellInstance × MCert => wfB q.1 && macroPlanB q.1 q.2 := by
  have h1 : PolyRaw fun q : FreeCellInstance × MCert => wfB q.1 :=
    PolyRaw.fst.comp raw_wfB
  have h2 := raw_macroPlanB
  fun_prop

end Computation

/-! ### Membership -/

private theorem canonical_task : PolyCanonical FreeCellInstance :=
  polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))))

private theorem decodable_task : FrameLoop.PolyDecodable FreeCellInstance :=
  FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
    FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))))

private theorem canonical_card : PolyCanonical Card :=
  polyCanonical_prod polyCanonical_nat polyCanonical_nat

private theorem canonical_state : PolyCanonical State :=
  polyCanonical_prod (polyCanonical_list (polyCanonical_list canonical_card))
    (polyCanonical_list canonical_card)

private theorem canonical_node : PolyCanonical MNode :=
  polyCanonical_prod (polyCanonical_prod (polyCanonical_list canonical_card)
      (polyCanonical_prod canonical_state (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat canonical_state)))))

private theorem canonical_mcert : PolyCanonical MCert :=
  polyCanonical_prod (polyCanonical_list canonical_state)
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list canonical_node) (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod (polyCanonical_list canonical_card)
          (polyCanonical_prod (polyCanonical_list canonical_card)
            (polyCanonical_list (polyCanonical_list canonical_card))))))))

private theorem decodable_card : FrameLoop.PolyDecodable Card :=
  FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat

private theorem decodable_state : FrameLoop.PolyDecodable State :=
  FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
    (FrameLoop.polyDecodable_list decodable_card)) (FrameLoop.polyDecodable_list decodable_card)

private theorem decodable_node : FrameLoop.PolyDecodable MNode :=
  FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list decodable_card) (FrameLoop.polyDecodable_prod decodable_state
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat decodable_state)))))

private theorem decodable_mcert : FrameLoop.PolyDecodable MCert :=
  FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list decodable_state)
    (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list decodable_node)
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list decodable_card)
            (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list decodable_card)
              (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list decodable_card))))))))

/-- **GENERALIZED FREECELL belongs to NP.**

Source: [M. Helmert, *Complexity results for standard benchmark domains in planning*
(Theorem 46)][helmert2003complexity]. -/
public theorem freeCell_mem_NP : freeCellDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  obtain ⟨P, hP⟩ := exists_short_macro_plan
  refine mem_NP_of_polyRaw canonical_task decodable_task canonical_mcert decodable_mcert
    (P := fun i => WellFormed i ∧ FreeCellFeasible i) (fun x => ?_) raw_macro_verify ?_ P ?_
  · unfold freeCellDec
    cases bitDecode (α := FreeCellInstance) x with
    | none => simp
    | some i => simp
  · intro i m h
    rw [Bool.and_eq_true, wfB_iff] at h
    exact ⟨h.1, macroPlanB_sound h.2⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨m, hm, hlen⟩ := hP i hw hf
    exact ⟨m, by rw [Bool.and_eq_true, wfB_iff]; exact ⟨hw, hm⟩, hlen⟩

end MetaMathlibExt.Complexity.NPComplete.FreeCell
