/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol

private def swap {X Y : Type*} : Protocol X Y → Protocol Y X
  | .output b => .output b
  | .alice a l r => .bob a (swap l) (swap r)
  | .bob a l r => .alice a (swap l) (swap r)
private lemma swap_spec {X Y : Type*} (P : Protocol X Y) :
    (swap P).depth = P.depth ∧ ∀ x y, (swap P).eval y x = P.eval x y := by
  induction P with
  | output b => simp [swap,eval,depth]
  | alice a l r hl hr | bob a l r hl hr => simp [swap,eval,depth,hl.1,hr.1,hl.2,hr.2]
private def sendB {X Y : Type*} (b) (msg : Y → Fin b → Bool)
    (next : (Fin b → Bool) → Protocol X Y) :=
  swap (aliceSends b msg (fun w => swap (next w)))
private lemma runB {X Y : Type*} (b) (msg : Y → Fin b → Bool)
    (next : (Fin b → Bool) → Protocol X Y) (x y) :
    (sendB b msg next).eval x y = (next (msg y)).eval x y := by
  rw [sendB,(swap_spec _).2,eval_aliceSends,(swap_spec _).2]
private lemma depthB {X Y : Type*} (b) (msg : Y → Fin b → Bool)
    (next : (Fin b → Bool) → Protocol X Y)
    (d) (h : ∀ w, (next w).depth ≤ d) : (sendB b msg next).depth ≤ b+d := by
  rw [sendB,(swap_spec _).1]
  exact depth_aliceSends_le _ _ _ fun w => (swap_spec _).1.trans_le (h w)

/-- **An interactive protocol for clique versus independent set.**
In a finite simple undirected graph, Alice holds a clique and Bob a set containing no adjacent
vertices. Both know the graph and must output whether their sets intersect. If there are at
most $2^t$ vertices and a vertex or the no-offer symbol can be sent in $b$ bits (that is,
$|V|+1\le2^b$), a deterministic binary protocol computes the answer in depth at most
$t(2b+1)+2$. Empty sets and the empty graph are allowed. Each halving stage uses at most
two vertex offers and one membership bit; the bound counts all bits from both parties.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
T. Roughgarden, [*Communication Complexity (for Algorithm
Designers)*](https://arxiv.org/abs/1509.06257v1), September 2015, §4.2.2, pp. 51–53, gives the
halving protocol with communication of order log squared in the number of vertices. The exact
depth bound with fixed-width messages and the degenerate cases are proved here. -/
theorem clique_independent_protocol {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t b : ℕ)
    (size : Fintype.card V ≤ 2 ^ t) (encSize : Fintype.card V + 1 ≤ 2 ^ b) :
    let X := {A : Finset V // G.IsClique (A : Set V)}
    let Y := {B : Finset V // Gᶜ.IsClique (B : Set V)}
    ∃ P : Protocol X Y, P.depth ≤ t*(2*b+1)+2 ∧
      ∀ A B, P.eval A B = decide (∃ v ∈ A.val, v ∈ B.val) := by
  classical
  intro X Y
  obtain ⟨enc⟩ : Nonempty (Option V ↪ (Fin b → Bool)) := Function.Embedding.nonempty_of_card_le
    (by simpa [Fintype.card_fun] using encSize)
  let dec := Function.invFun enc
  have inv v : dec (enc v) = v := Function.leftInverse_invFun enc.injective _
  let nb (U : Finset V) v := U.filter (G.Adj v)
  let low U v := 2*(nb U v).card ≤ U.card
  let ask (p : V → Prop) := if h : ∃ v, p v then some h.choose else none
  have someAsk (p : V → Prop) v : ask p = some v → p v := by dsimp [ask]; split <;> grind
  have noneAsk (p : V → Prop) : ask p = none → ∀ v, ¬p v := by dsimp [ask]; split <;> grind
  let L U (A : X) := ask (fun v => v ∈ U ∧ v ∈ A.val ∧ low U v)
  let H U (B : Y) := ask (fun v => v ∈ U ∧ v ∈ B.val ∧ ¬low U v)
  let has (U : Finset V) (A : X) (B : Y) := ∃ v ∈ U, v ∈ A.val ∧ v ∈ B.val
  have go (j : ℕ) (U : Finset V) (cap : U.card ≤ 2^j) : ∃ P : Protocol X Y,
      P.depth ≤ j*(2*b+1)+2 ∧ ∀ A B, P.eval A B = decide (has U A B) := by
    induction j generalizing U with
    | zero =>
      refine ⟨.alice (fun A => decide (∃ v ∈ U, v ∈ A.val)) (.output false)
        (.bob (fun B => decide (∃ v ∈ U, v ∈ B.val)) (.output false) (.output true)),
        by simp [depth],?_⟩
      intro A B; have uniq {a v : V} (ha : a ∈ U) (hv : v ∈ U) : a=v :=
        card_le_one_iff.mp (by simpa using cap) ha hv
      dsimp [eval,has]; split_ifs <;> simp_all; grind
    | succ j ih =>
      let next (D : Finset V) : Protocol X Y :=
        if h : D.card ≤ 2^j then (ih D h).choose else .output false
      have limit D : (next D).depth ≤ j*(2*b+1)+2 := by
        by_cases h : D.card ≤ 2^j
        · rw [show next D = (ih D h).choose by simp [next,h]]; exact (ih D h).choose_spec.1
        · simp [next,h,depth]
      have correct D (h : D.card ≤ 2^j) (A : X) (B : Y) : (next D).eval A B =
          decide (has D A B) := by
        simp only [next,dite_eq_left h]; exact (ih D h).choose_spec.2 A B
      let offer (a c : Option V) : Protocol X Y := match a,c with
        | some v,_ => .bob (fun B => decide (v ∈ B.val)) (next (nb U v)) (.output true)
        | none,some v => .alice (fun A => decide (v ∈ A.val)) (next (U \ nb U v)) (.output true)
        | none,none => .output false
      let P := aliceSends b (fun A => enc (L U A)) (fun x =>
        sendB b (fun B => enc (H U B)) (fun y => offer (dec x) (dec y)))
      refine ⟨P,?_,?_⟩
      · apply (depth_aliceSends_le _ _ _ (d := b+(j*(2*b+1)+2+1)) ?_).trans (by
          rw [Nat.succ_mul j]; omega)
        intro x; apply depthB; intro y; dsimp [offer]; split <;> simp [depth,limit]
      intro A B; dsimp only [P]; rw [eval_aliceSends,runB,inv,inv]
      rw [pow_succ] at cap; cases a : L U A with
      | some v =>
        obtain ⟨inU,inA,isLow⟩ := someAsk _ _ a
        have c : (nb U v).card ≤ 2^j := by dsimp [low] at isLow; omega
        dsimp only [offer,eval]; by_cases hit : v ∈ B.val
        · simp [hit,show has U A B from ⟨v,inU,inA,hit⟩]
        · have iff : has (nb U v) A B ↔ has U A B := by
            constructor
            · rintro ⟨w,hw,ha,hb⟩; exact ⟨w,(mem_filter.mp hw).1,ha,hb⟩
            · rintro ⟨w,hw,ha,hb⟩; have ne : v≠w := fun e => hit (e ▸ hb)
              exact ⟨w,mem_filter.mpr ⟨hw,A.property inA ha ne⟩,ha,hb⟩
          simp [hit,correct _ c,iff]
      | none => cases z : H U B with
        | some v =>
          obtain ⟨inU,inB,high⟩ := someAsk _ _ z
          have ct := card_sdiff_add_card_inter U (nb U v)
          rw [inter_eq_right.mpr (show nb U v ⊆ U from filter_subset ..)] at ct
          have c : (U \ nb U v).card ≤ 2^j := by dsimp only [low] at high; omega
          dsimp only [offer,eval]; by_cases hit : v ∈ A.val
          · simp [hit,show has U A B from ⟨v,inU,hit,inB⟩]
          · have iff : has (U \ nb U v) A B ↔ has U A B := by
              constructor
              · rintro ⟨w,hw,ha,hb⟩; exact ⟨w,(mem_sdiff.mp hw).1,ha,hb⟩
              · rintro ⟨w,hw,ha,hb⟩; have ne : v≠w := fun e => hit (e ▸ ha)
                have no := ((G.compl_adj _ _).mp (B.property inB hb ne)).2
                exact ⟨w,mem_sdiff.mpr ⟨hw,fun h => no (mem_filter.mp h).2⟩,ha,hb⟩
            simp [hit,correct _ c,iff]
        | none =>
          have empty : ¬has U A B := by
            rintro ⟨v,hU,hA,hB⟩; by_cases lo : low U v
            · exact noneAsk _ a v ⟨hU,hA,lo⟩
            · exact noneAsk _ z v ⟨hU,hB,lo⟩
          simp [offer,eval,empty]
  obtain ⟨P,c,h⟩ := go t univ (by simpa using size)
  exact ⟨P,c,fun A B => by simpa [has] using h A B⟩

end MathlibExt.Computability.CommunicationComplexity
