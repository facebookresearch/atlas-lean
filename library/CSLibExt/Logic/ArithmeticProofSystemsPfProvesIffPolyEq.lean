/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.ArithmeticProofSystems
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Soundness and completeness of the proof system for arithmetic formulas

For every field $\mathbb F$ and all formulas $F, G$ over $\mathbb F$, the system
$\mathbb P_f(\mathbb F)$ proves $F = G$ if and only if $\widehat F = \widehat G$.

## Main results

* `Cslib.Logic.ArithmeticProofSystems.pfProves_iff_poly_eq`: soundness and completeness of
  $\mathbb P_f(\mathbb F)$.

## Proof

*Soundness.* A map of nodes that keeps labels and incoming edges keeps the polynomial computed
at each node. Hence two presentations of the same circuit compute the same polynomial (axiom A1),
and $\widehat{F + G} = \widehat F + \widehat G$ and
$\widehat{F \cdot G} = \widehat F \cdot \widehat G$. The other axioms and the rules then hold for
polynomials, by induction along the proof.

*Completeness.* The formulas up to provable equality form a commutative semiring, by the rules
and the axioms A2–A9, and by the axioms A10 the elements of $\mathbb F$ map to it by a ring
homomorphism. Evaluating polynomials in this semiring at the classes of the variables sends
$\widehat F$ to the class of $F$ when $F$ is built from single leaves by sums and products of
disjoint copies, so for two such formulas $\widehat F = \widehat G$ gives a proof of $F = G$.
Every formula is isomorphic to one built in this way: unfold it from its output node, and note
that a map between formulas that keeps labels, incoming edges and the output node is a bijection,
because the output node has no outgoing edge and every other node has exactly one. Axiom A1 then
transfers the proof to all formulas.

## References

* Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities", *SIAM Journal
  on Computing*, 2015 (conference version STOC 2012), https://doi.org/10.1137/130917788;
  numbering as in arXiv:1112.6265v2 (Section 1.1, definitions of the systems, Proposition 1,
  Proposition 2 and Remark 3).
-/

namespace Cslib.Logic.ArithmeticProofSystems

universe u v

open Cslib.Complexity.Algebraic PreCircuit

variable {𝔽 : Type u} {V : Type v}

section Graph

/-- The node of `F` that an operand names, for an operand that may refer to the first `n` gates
of `F`. -/
private def operandNode (F : PreCircuit 𝔽 V) {n : ℕ} (hn : n ≤ F.graph.size) :
    ArithmeticOperand Empty (Fin F.leaves) n → F.Node
  | .constant e => e.elim
  | .input l => .inl l
  | .node k => .inr (k.castLE hn)

/-- The node of `F` that the operand of the gate `i` on the side `b` names. -/
private def arg (F : PreCircuit 𝔽 V) (i : Fin F.graph.size) (b : Side) : F.Node :=
  operandNode F i.isLt.le (gateOperand (F.graph.gate i) b)

private theorem refers_iff (F : PreCircuit 𝔽 V) (i : Fin F.graph.size) (b : Side) (u : F.Node) :
    F.Refers (gateOperand (F.graph.gate i) b) u ↔ arg F i b = u := by
  unfold arg
  generalize gateOperand (F.graph.gate i) b = o
  rcases o with e | l | k
  · exact e.elim
  · rcases u with l' | j <;> simp [Refers, operandNode]
  · rcases u with l' | j <;> simp [Refers, operandNode, Fin.ext_iff]

/-- The position of a node: `0` for every leaf and `i + 1` for the gate `i`. -/
private def rank (F : PreCircuit 𝔽 V) : F.Node → ℕ
  | .inl _ => 0
  | .inr i => i.val + 1

private theorem rank_arg_le (F : PreCircuit 𝔽 V) (i : Fin F.graph.size) (b : Side) :
    rank F (arg F i b) ≤ i.val := by
  unfold arg
  generalize gateOperand (F.graph.gate i) b = o
  rcases o with e | l | k
  · exact e.elim
  · exact Nat.zero_le _
  · exact k.isLt

/-- Induction from the output side: a property of a node may be proved assuming it for every gate
that reads the node. -/
private theorem node_induction (F : PreCircuit 𝔽 V) {p : F.Node → Prop}
    (h : ∀ u, (∀ i b, arg F i b = u → p (.inr i)) → p u) (u : F.Node) : p u := by
  induction hn : F.graph.size - rank F u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    refine h u fun i b hu => ih _ ?_ _ rfl
    have h1 := rank_arg_le F i b
    rw [hu] at h1
    rw [← hn]
    exact Nat.sub_lt_sub_left (h1.trans_lt i.isLt) (Nat.lt_succ_of_le h1)

/-- Induction from the leaves: a property of a node may be proved assuming it for the nodes that
it reads. -/
private theorem node_induction' (F : PreCircuit 𝔽 V) {p : F.Node → Prop}
    (hleaf : ∀ l, p (.inl l)) (hgate : ∀ i, (∀ b, p (arg F i b)) → p (.inr i)) (u : F.Node) :
    p u := by
  induction hn : rank F u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rcases u with l | i
    · exact hleaf l
    · refine hgate i fun b => ih _ ?_ _ rfl
      rw [← hn]
      exact Nat.lt_succ_of_le (rank_arg_le F i b)

/-- The conditions of a formula, in terms of `arg`: no gate subtracts, no gate reads the output
node, every other node is read, and no two edges leave the same node. -/
private theorem isFormula_iff (F : PreCircuit 𝔽 V) :
    F.IsFormula ↔ (∀ i, gateLabel (F.graph.gate i) ≠ none) ∧
      (∀ i b, arg F i b ≠ F.outputNode) ∧
      (∀ u, u ≠ F.outputNode → ∃ i b, arg F i b = u) ∧
      ∀ i b i' b', arg F i b = arg F i' b' → i = i' ∧ b = b' := by
  have hzero (u : F.Node) : F.outDegree u = 0 ↔ ∀ i b, arg F i b ≠ u := by
    simp [outDegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff, refers_iff]
  have hone (u : F.Node) : F.outDegree u = 1 ↔
      ∃ i b, ∀ i' b', arg F i' b' = u ↔ i' = i ∧ b' = b := by
    simp [outDegree, Finset.card_eq_one, Finset.ext_iff, refers_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hout : ∀ i b, arg F i b ≠ F.outputNode := (hzero _).1 ((h2 _).2 rfl)
    refine ⟨h1, hout, fun u hu => ?_, fun i b i' b' h => ?_⟩
    · obtain ⟨i, b, h⟩ := (hone u).1 (h3 u hu)
      exact ⟨i, b, (h i b).2 ⟨rfl, rfl⟩⟩
    · obtain ⟨j, c, hj⟩ := (hone _).1 (h3 _ (hout i b))
      obtain ⟨rfl, rfl⟩ := (hj i b).1 rfl
      obtain ⟨rfl, rfl⟩ := (hj i' b').1 h.symm
      exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, fun u => ⟨fun hu => ?_, ?_⟩⟩, fun u hu => ?_⟩
    · by_contra hne
      obtain ⟨i, b, h⟩ := h3 u hne
      exact (hzero u).1 hu i b h
    · rintro rfl
      exact (hzero _).2 h2
    · obtain ⟨i, b, rfl⟩ := h3 u hu
      exact (hone _).2 ⟨i, b, fun i' b' => ⟨h4 _ _ _ _, by rintro ⟨rfl, rfl⟩; rfl⟩⟩

/-- A homomorphism: a map of nodes that keeps labels and incoming edges, not necessarily
injective. -/
private def IsHom (A F : PreCircuit 𝔽 V) (h : A.Node → F.Node) : Prop :=
  (∀ l, ∃ l', h (.inl l) = .inl l' ∧ F.label l' = A.label l) ∧
    ∀ i, ∃ i', h (.inr i) = .inr i' ∧
      gateLabel (F.graph.gate i') = gateLabel (A.graph.gate i) ∧
        ∀ b, arg F i' b = h (arg A i b)

private theorem isEmbedding_iff (A F : PreCircuit 𝔽 V) (h : A.Node → F.Node) :
    A.IsEmbedding F h ↔ Function.Injective h ∧ IsHom A F h := by
  simp [IsEmbedding, IsHom, refers_iff]

/-- A homomorphism between formulas that keeps the output node is an isomorphism. -/
private theorem isomorphic_of_isHom {A F : PreCircuit 𝔽 V} (hA : A.IsFormula)
    (hF : F.IsFormula) {h : A.Node → F.Node} (hh : IsHom A F h)
    (hout : h A.outputNode = F.outputNode) : A.Isomorphic F := by
  obtain ⟨-, -, hA3, -⟩ := (isFormula_iff A).1 hA
  obtain ⟨-, hF2, hF3, hF4⟩ := (isFormula_iff F).1 hF
  -- The image of a node that is not the output is read by the image of a gate reading the node.
  have himage (a : A.Node) (ha : a ≠ A.outputNode) :
      ∃ i b i', arg A i b = a ∧ h (.inr i) = .inr i' ∧ arg F i' b = h a := by
    obtain ⟨i, b, rfl⟩ := hA3 a ha
    obtain ⟨i', hi, -, harg⟩ := hh.2 i
    exact ⟨i, b, i', rfl, hi, harg b⟩
  refine ⟨h, (isEmbedding_iff A F h).2 ⟨fun a => ?_, hh⟩, fun v => ?_, hout⟩
  · induction a using node_induction with
    | h a ih =>
      intro b hab
      by_cases ha : a = A.outputNode <;> by_cases hb : b = A.outputNode
      · rw [ha, hb]
      · obtain ⟨j, t, j', -, -, h3⟩ := himage b hb
        exact absurd (by rw [h3, ← hab, ha, hout]) (hF2 j' t)
      · obtain ⟨i, s, i', -, -, h3⟩ := himage a ha
        exact absurd (by rw [h3, hab, hb, hout]) (hF2 i' s)
      · obtain ⟨i, s, i', h1, h2, h3⟩ := himage a ha
        obtain ⟨j, t, j', h1', h2', h3'⟩ := himage b hb
        obtain ⟨rfl, rfl⟩ := hF4 _ _ _ _ (h3.trans (hab.trans h3'.symm))
        obtain rfl := Sum.inr_injective (ih i s h1 (h2.trans h2'.symm))
        exact h1.symm.trans h1'
  · induction v using node_induction with
    | h v ih =>
      by_cases hv : v = F.outputNode
      · exact ⟨A.outputNode, hout.trans hv.symm⟩
      · obtain ⟨j, t, rfl⟩ := hF3 v hv
        obtain ⟨a | i, ha⟩ := ih j t rfl
        · obtain ⟨l', hl, -⟩ := hh.1 a
          exact (Sum.inl_ne_inr (hl.symm.trans ha)).elim
        · obtain ⟨i', hi, -, harg⟩ := hh.2 i
          obtain rfl := Sum.inr_injective (hi.symm.trans ha)
          exact ⟨arg A i t, (harg t).symm⟩

private theorem isomorphic_refl (F : PreCircuit 𝔽 V) : F.Isomorphic F :=
  ⟨id, (isEmbedding_iff F F id).2 ⟨Function.injective_id, fun l => ⟨l, rfl, rfl⟩,
    fun i => ⟨i, rfl, rfl, fun _ => rfl⟩⟩, Function.surjective_id, rfl⟩

end Graph

section Combine

/-- `H` consists of a copy of `F`, a copy of `G` and an output gate labelled `k` that reads the
two output nodes; `eL` and `eR` are the two inclusions and `t` is the output gate. -/
private structure IsComb (k : GateLabel) (F G H : PreCircuit 𝔽 V) (eL : F.Node → H.Node)
    (eR : G.Node → H.Node) (t : Fin H.graph.size) : Prop where
  homL : IsHom F H eL
  homR : IsHom G H eR
  injL : Function.Injective eL
  injR : Function.Injective eR
  ne (u : F.Node) (v : G.Node) : eL u ≠ eR v
  neL (u : F.Node) : eL u ≠ .inr t
  neR (v : G.Node) : eR v ≠ .inr t
  cover (w : H.Node) : (∃ u, eL u = w) ∨ (∃ v, eR v = w) ∨ w = .inr t
  out : H.outputNode = .inr t
  label : gateLabel (H.graph.gate t) = some k
  argL : arg H t .left = eL F.outputNode
  argR : arg H t .right = eR G.outputNode

private theorem gateLabel_mapGate {E E' A A' : Type*} {n n' : ℕ} (fE : E → E') (fA : A → A')
    (fN : Fin n → Fin n') (g : ArithmeticGate E A n) :
    gateLabel (mapGate fE fA fN g) = gateLabel g := by
  cases g <;> rfl

private theorem gateOperand_mapGate {E E' A A' : Type*} {n n' : ℕ} (fE : E → E') (fA : A → A')
    (fN : Fin n → Fin n') (g : ArithmeticGate E A n) (b : Side) :
    gateOperand (mapGate fE fA fN g) b = mapOperand fE fA fN (gateOperand g b) := by
  cases g <;> cases b <;> rfl

private theorem operandNode_output (F : PreCircuit 𝔽 V) :
    operandNode F le_rfl (F.graph.output ()) = F.outputNode := by
  unfold outputNode
  generalize F.graph.output () = o
  rcases o with e | l | k
  · exact e.elim
  · rfl
  · rfl

/-- Naming the node of a renamed operand. -/
private theorem operandNode_map {F H : PreCircuit 𝔽 V} {n n' : ℕ} (hn : n ≤ F.graph.size)
    (hn' : n' ≤ H.graph.size) (fA : Fin F.leaves → Fin H.leaves) (fN : Fin n → Fin n')
    (e : F.Node → H.Node) (h1 : ∀ l, e (.inl l) = .inl (fA l))
    (h2 : ∀ k : Fin n, e (.inr (k.castLE hn)) = .inr ((fN k).castLE hn'))
    (o : ArithmeticOperand Empty (Fin F.leaves) n) :
    operandNode H hn' (mapOperand id fA fN o) = e (operandNode F hn o) := by
  rcases o with e | l | k
  · exact e.elim
  · exact (h1 l).symm
  · exact (h2 k).symm

private theorem isComb_combine (k : GateLabel) (F G : PreCircuit 𝔽 V)
    (op : ArithmeticOperand Empty (Fin (F.leaves + G.leaves)) (F.graph.size + G.graph.size) →
      ArithmeticOperand Empty (Fin (F.leaves + G.leaves)) (F.graph.size + G.graph.size) →
      ArithmeticGate Empty (Fin (F.leaves + G.leaves)) (F.graph.size + G.graph.size))
    (hk : ∀ x y, gateLabel (op x y) = some k) (hl : ∀ x y, gateOperand (op x y) .left = x)
    (hr : ∀ x y, gateOperand (op x y) .right = y) :
    ∃ eL eR t, IsComb k F G (F.combine G op) eL eR t := by
  have hgate : (F.combine G op).graph.gate (Fin.last _) =
      op (mapOperand id (Fin.castAdd G.leaves) (Fin.castAdd G.graph.size) (F.graph.output ()))
        (mapOperand id (Fin.natAdd F.leaves) (Fin.natAdd F.graph.size) (G.graph.output ())) := by
    dsimp only [combine]
    rw [Fin.lastCases_last]
  have hgateL (i : Fin F.graph.size) :
      (F.combine G op).graph.gate (Fin.castAdd G.graph.size i).castSucc =
        mapGate id (Fin.castAdd G.leaves) id (F.graph.gate i) := by
    dsimp only [combine]
    rw [Fin.lastCases_castSucc, Fin.addCases_left]
  have hgateR (j : Fin G.graph.size) :
      (F.combine G op).graph.gate (Fin.natAdd F.graph.size j).castSucc =
        mapGate id (Fin.natAdd F.leaves) (Fin.natAdd F.graph.size) (G.graph.gate j) := by
    dsimp only [combine]
    rw [Fin.lastCases_castSucc, Fin.addCases_right]
  let eL : F.Node → (F.combine G op).Node :=
    Sum.map (Fin.castAdd G.leaves) fun i => (Fin.castAdd G.graph.size i).castSucc
  let eR : G.Node → (F.combine G op).Node :=
    Sum.map (Fin.natAdd F.leaves) fun j => (Fin.natAdd F.graph.size j).castSucc
  refine ⟨eL, eR, Fin.last _, ?_⟩
  constructor
  · refine ⟨fun l => ⟨_, rfl, Fin.append_left _ _ l⟩, fun i => ⟨_, rfl, ?_, fun b => ?_⟩⟩
    · exact (congrArg gateLabel (hgateL i)).trans (gateLabel_mapGate _ _ _ _)
    · exact ((congrArg (fun g => operandNode (F.combine G op) _ (gateOperand g b))
        (hgateL i)).trans (congrArg _ (gateOperand_mapGate _ _ _ _ b))).trans
          (operandNode_map i.isLt.le _ _ id eL (fun _ => rfl) (fun _ => rfl)
            (gateOperand (F.graph.gate i) b))
  · refine ⟨fun l => ⟨_, rfl, Fin.append_right _ _ l⟩, fun i => ⟨_, rfl, ?_, fun b => ?_⟩⟩
    · exact (congrArg gateLabel (hgateR i)).trans (gateLabel_mapGate _ _ _ _)
    · exact ((congrArg (fun g => operandNode (F.combine G op) _ (gateOperand g b))
        (hgateR i)).trans (congrArg _ (gateOperand_mapGate _ _ _ _ b))).trans
          (operandNode_map i.isLt.le _ _ (Fin.natAdd F.graph.size) eR (fun _ => rfl) (fun _ => rfl)
            (gateOperand (G.graph.gate i) b))
  · exact Sum.map_injective.2 ⟨Fin.castAdd_injective _ _,
      (Fin.castSucc_injective _).comp (Fin.castAdd_injective _ _)⟩
  · exact Sum.map_injective.2 ⟨Fin.natAdd_injective _ _,
      (Fin.castSucc_injective _).comp (Fin.natAdd_injective _ _)⟩
  · rintro (l | i) (m | j) h
    · have := l.isLt
      have := congrArg Fin.val (Sum.inl_injective h)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · have := i.isLt
      have := congrArg Fin.val (Sum.inr_injective h)
      simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  · rintro (l | i) h
    · exact Sum.inl_ne_inr h
    · exact (Fin.castSucc_lt_last _).ne (Sum.inr_injective h)
  · rintro (l | i) h
    · exact Sum.inl_ne_inr h
    · exact (Fin.castSucc_lt_last _).ne (Sum.inr_injective h)
  · rintro (l | i)
    · induction l using Fin.addCases with
      | left l => exact .inl ⟨.inl l, rfl⟩
      | right l => exact .inr (.inl ⟨.inl l, rfl⟩)
    · induction i using Fin.lastCases with
      | last => exact .inr (.inr rfl)
      | cast i =>
        induction i using Fin.addCases with
        | left i => exact .inl ⟨.inr i, rfl⟩
        | right i => exact .inr (.inl ⟨.inr i, rfl⟩)
  · rfl
  · exact (congrArg gateLabel hgate).trans (hk _ _)
  · exact (((congrArg (fun g => operandNode (F.combine G op) _ (gateOperand g .left))
      hgate).trans (congrArg _ (hl _ _))).trans
        (operandNode_map le_rfl _ _ _ eL (fun _ => rfl) (fun _ => rfl) _)).trans
          (congrArg eL (operandNode_output F))
  · exact (((congrArg (fun g => operandNode (F.combine G op) _ (gateOperand g .right))
      hgate).trans (congrArg _ (hr _ _))).trans
        (operandNode_map le_rfl _ _ _ eR (fun _ => rfl) (fun _ => rfl) _)).trans
          (congrArg eR (operandNode_output G))

private theorem isComb_add (F G : PreCircuit 𝔽 V) : ∃ eL eR t, IsComb .plus F G (F + G) eL eR t :=
  isComb_combine .plus F G _ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

private theorem isComb_mul (F G : PreCircuit 𝔽 V) :
    ∃ eL eR t, IsComb .times F G (F * G) eL eR t :=
  isComb_combine .times F G _ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

variable {k : GateLabel} {F G H : PreCircuit 𝔽 V} {eL : F.Node → H.Node} {eR : G.Node → H.Node}
  {t : Fin H.graph.size}

/-- Every gate of a combination is the output gate or the image of a gate of one part. -/
private theorem IsComb.cover_gate (c : IsComb k F G H eL eR t) (i : Fin H.graph.size) :
    (∃ j, eL (.inr j) = .inr i ∧ gateLabel (H.graph.gate i) = gateLabel (F.graph.gate j) ∧
        ∀ b, arg H i b = eL (arg F j b)) ∨
      (∃ j, eR (.inr j) = .inr i ∧ gateLabel (H.graph.gate i) = gateLabel (G.graph.gate j) ∧
        ∀ b, arg H i b = eR (arg G j b)) ∨ i = t := by
  obtain ⟨l | j, h⟩ | ⟨l | j, h⟩ | h := c.cover (.inr i)
  · obtain ⟨l', hl, -⟩ := c.homL.1 l
    exact (Sum.inl_ne_inr (hl.symm.trans h)).elim
  · obtain ⟨j', hj, h1, h2⟩ := c.homL.2 j
    obtain rfl := Sum.inr_injective (hj.symm.trans h)
    exact .inl ⟨j, hj, h1, h2⟩
  · obtain ⟨l', hl, -⟩ := c.homR.1 l
    exact (Sum.inl_ne_inr (hl.symm.trans h)).elim
  · obtain ⟨j', hj, h1, h2⟩ := c.homR.2 j
    obtain rfl := Sum.inr_injective (hj.symm.trans h)
    exact .inr (.inl ⟨j, hj, h1, h2⟩)
  · exact .inr (.inr (Sum.inr_injective h))

/-- Every leaf of a combination is the image of a leaf of one part. -/
private theorem IsComb.cover_leaf (c : IsComb k F G H eL eR t) (l : Fin H.leaves) :
    (∃ m, eL (.inl m) = .inl l ∧ H.label l = F.label m) ∨
      ∃ m, eR (.inl m) = .inl l ∧ H.label l = G.label m := by
  obtain ⟨m | j, h⟩ | ⟨m | j, h⟩ | h := c.cover (.inl l)
  · obtain ⟨l', hl, h1⟩ := c.homL.1 m
    obtain rfl := Sum.inl_injective (hl.symm.trans h)
    exact .inl ⟨m, hl, h1⟩
  · obtain ⟨j', hj, -⟩ := c.homL.2 j
    exact (Sum.inr_ne_inl (hj.symm.trans h)).elim
  · obtain ⟨l', hl, h1⟩ := c.homR.1 m
    obtain rfl := Sum.inl_injective (hl.symm.trans h)
    exact .inr ⟨m, hl, h1⟩
  · obtain ⟨j', hj, -⟩ := c.homR.2 j
    exact (Sum.inr_ne_inl (hj.symm.trans h)).elim
  · exact (Sum.inl_ne_inr h).elim

/-- A combination of two formulas is a formula. -/
private theorem IsComb.isFormula (c : IsComb k F G H eL eR t) (hF : F.IsFormula)
    (hG : G.IsFormula) : H.IsFormula := by
  obtain ⟨hF1, hF2, hF3, hF4⟩ := (isFormula_iff F).1 hF
  obtain ⟨hG1, hG2, hG3, hG4⟩ := (isFormula_iff G).1 hG
  refine (isFormula_iff H).2 ⟨fun i => ?_, fun i b => ?_, fun w hw => ?_, fun i b i' b' h => ?_⟩
  · obtain ⟨j, -, h, -⟩ | ⟨j, -, h, -⟩ | rfl := c.cover_gate i
    · exact h ▸ hF1 j
    · exact h ▸ hG1 j
    · exact c.label ▸ Option.some_ne_none k
  · rw [c.out]
    obtain ⟨j, -, -, h⟩ | ⟨j, -, -, h⟩ | rfl := c.cover_gate i
    · exact h b ▸ c.neL _
    · exact h b ▸ c.neR _
    · cases b
      · exact c.argL ▸ c.neL _
      · exact c.argR ▸ c.neR _
  · rw [c.out] at hw
    obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ | rfl := c.cover w
    · by_cases hu : u = F.outputNode
      · exact ⟨t, .left, hu ▸ c.argL⟩
      · obtain ⟨j, b, rfl⟩ := hF3 u hu
        obtain ⟨j', -, -, h⟩ := c.homL.2 j
        exact ⟨j', b, h b⟩
    · by_cases hu : u = G.outputNode
      · exact ⟨t, .right, hu ▸ c.argR⟩
      · obtain ⟨j, b, rfl⟩ := hG3 u hu
        obtain ⟨j', -, -, h⟩ := c.homR.2 j
        exact ⟨j', b, h b⟩
    · exact (hw rfl).elim
  · obtain ⟨j, hj, -, ha⟩ | ⟨j, hj, -, ha⟩ | rfl := c.cover_gate i <;>
      obtain ⟨j', hj', -, ha'⟩ | ⟨j', hj', -, ha'⟩ | rfl := c.cover_gate i'
    · rw [ha, ha'] at h
      obtain ⟨rfl, rfl⟩ := hF4 _ _ _ _ (c.injL h)
      exact ⟨Sum.inr_injective (hj.symm.trans hj'), rfl⟩
    · rw [ha, ha'] at h
      exact (c.ne _ _ h).elim
    · rw [ha] at h
      cases b'
      · rw [c.argL] at h
        exact (hF2 _ _ (c.injL h)).elim
      · rw [c.argR] at h
        exact (c.ne _ _ h).elim
    · rw [ha, ha'] at h
      exact (c.ne _ _ h.symm).elim
    · rw [ha, ha'] at h
      obtain ⟨rfl, rfl⟩ := hG4 _ _ _ _ (c.injR h)
      exact ⟨Sum.inr_injective (hj.symm.trans hj'), rfl⟩
    · rw [ha] at h
      cases b'
      · rw [c.argL] at h
        exact (c.ne _ _ h.symm).elim
      · rw [c.argR] at h
        exact (hG2 _ _ (c.injR h)).elim
    · rw [ha'] at h
      cases b
      · rw [c.argL] at h
        exact (hF2 _ _ (c.injL h.symm)).elim
      · rw [c.argR] at h
        exact (c.ne _ _ h.symm).elim
    · rw [ha'] at h
      cases b
      · rw [c.argL] at h
        exact (c.ne _ _ h).elim
      · rw [c.argR] at h
        exact (hG2 _ _ (c.injR h.symm)).elim
    · refine ⟨rfl, ?_⟩
      cases b <;> cases b'
      · rfl
      · rw [c.argL, c.argR] at h
        exact (c.ne _ _ h).elim
      · rw [c.argL, c.argR] at h
        exact (c.ne _ _ h.symm).elim
      · rfl

/-- Homomorphisms from the two parts, whose output nodes go to the left and right operands of a
gate with the label of the combination, extend to one that sends the output node to that gate. -/
private theorem IsComb.exists_isHom (c : IsComb k F G H eL eR t) {K : PreCircuit 𝔽 V}
    {hL : F.Node → K.Node} {hR : G.Node → K.Node} (h1 : IsHom F K hL) (h2 : IsHom G K hR)
    (i : Fin K.graph.size) (hi : gateLabel (K.graph.gate i) = some k)
    (hl : hL F.outputNode = arg K i .left) (hr : hR G.outputNode = arg K i .right) :
    ∃ h, IsHom H K h ∧ h H.outputNode = .inr i := by
  let h : H.Node → K.Node := Function.extend eL hL (Function.extend eR hR fun _ => .inr i)
  have hL' (u : F.Node) : h (eL u) = hL u := c.injL.extend_apply _ _ _
  have hR' (v : G.Node) : h (eR v) = hR v :=
    (Function.extend_apply' _ _ _ fun ⟨u, hu⟩ => c.ne u v hu).trans (c.injR.extend_apply _ _ _)
  have ht : h (.inr t) = .inr i :=
    (Function.extend_apply' _ _ _ fun ⟨u, hu⟩ => c.neL u hu).trans
      (Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => c.neR v hv)
  refine ⟨h, ⟨fun l => ?_, fun j => ?_⟩, c.out ▸ ht⟩
  · obtain ⟨m, hm, hlab⟩ | ⟨m, hm, hlab⟩ := c.cover_leaf l
    · obtain ⟨l', h3, h4⟩ := h1.1 m
      exact ⟨l', by rw [← hm, hL', h3], h4.trans hlab.symm⟩
    · obtain ⟨l', h3, h4⟩ := h2.1 m
      exact ⟨l', by rw [← hm, hR', h3], h4.trans hlab.symm⟩
  · obtain ⟨m, hm, hlab, ha⟩ | ⟨m, hm, hlab, ha⟩ | rfl := c.cover_gate j
    · obtain ⟨i', h3, h4, h5⟩ := h1.2 m
      exact ⟨i', by rw [← hm, hL', h3], h4.trans hlab.symm, fun b => by rw [ha, hL', h5]⟩
    · obtain ⟨i', h3, h4, h5⟩ := h2.2 m
      exact ⟨i', by rw [← hm, hR', h3], h4.trans hlab.symm, fun b => by rw [ha, hR', h5]⟩
    · refine ⟨i, ht, hi.trans c.label.symm, fun b => ?_⟩
      cases b
      · rw [c.argL, hL', hl]
      · rw [c.argR, hR', hr]

end Combine

section Built

/-- The pre-circuits built from single leaves by sums and products of disjoint copies. -/
private inductive Built : PreCircuit 𝔽 V → Prop
  | leaf (z : LeafLabel 𝔽 V) : Built (leaf z)
  | add {F G : PreCircuit 𝔽 V} : Built F → Built G → Built (F + G)
  | mul {F G : PreCircuit 𝔽 V} : Built F → Built G → Built (F * G)

private theorem isFormula_leaf (z : LeafLabel 𝔽 V) : (leaf z).IsFormula :=
  (isFormula_iff _).2 ⟨fun i => i.elim0, fun i => i.elim0, fun u hu => (hu <| by
    rcases u with l | i
    · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)
    · exact i.elim0).elim, fun i => i.elim0⟩

private theorem isFormula_add {F G : PreCircuit 𝔽 V} (hF : F.IsFormula) (hG : G.IsFormula) :
    (F + G).IsFormula :=
  let ⟨_, _, _, c⟩ := isComb_add F G
  c.isFormula hF hG

private theorem isFormula_mul {F G : PreCircuit 𝔽 V} (hF : F.IsFormula) (hG : G.IsFormula) :
    (F * G).IsFormula :=
  let ⟨_, _, _, c⟩ := isComb_mul F G
  c.isFormula hF hG

private theorem Built.isFormula {F : PreCircuit 𝔽 V} (h : Built F) : F.IsFormula := by
  induction h with
  | leaf z => exact isFormula_leaf z
  | add _ _ hF hG => exact isFormula_add hF hG
  | mul _ _ hF hG => exact isFormula_mul hF hG

/-- Unfolding a pre-circuit without subtraction gates at the node `u`. -/
private theorem exists_built_isHom (F : PreCircuit 𝔽 V)
    (hF : ∀ i, gateLabel (F.graph.gate i) ≠ none) (u : F.Node) :
    ∃ A, Built A ∧ ∃ h, IsHom A F h ∧ h A.outputNode = u := by
  induction u using node_induction' with
  | hleaf l =>
    exact ⟨leaf (F.label l), .leaf _, fun _ => .inl l,
      ⟨fun _ => ⟨l, rfl, rfl⟩, fun i => i.elim0⟩, rfl⟩
  | hgate i ih =>
    obtain ⟨A, hA, hL, h1, h2⟩ := ih .left
    obtain ⟨B, hB, hR, h3, h4⟩ := ih .right
    rcases hk : gateLabel (F.graph.gate i) with _ | _ | _
    · exact (hF i hk).elim
    · obtain ⟨_, _, _, c⟩ := isComb_add A B
      exact ⟨A + B, hA.add hB, c.exists_isHom h1 h3 i hk h2 h4⟩
    · obtain ⟨_, _, _, c⟩ := isComb_mul A B
      exact ⟨A * B, hA.mul hB, c.exists_isHom h1 h3 i hk h2 h4⟩

/-- Every formula is isomorphic to one built from single leaves by sums and products. -/
private theorem exists_built_isomorphic {F : PreCircuit 𝔽 V} (hF : F.IsFormula) :
    ∃ A, Built A ∧ A.Isomorphic F := by
  obtain ⟨A, hA, h, h1, h2⟩ := exists_built_isHom F hF.1.1 F.outputNode
  exact ⟨A, hA, isomorphic_of_isHom hA.isFormula hF h1 h2⟩

end Built

section Value

open MvPolynomial

/-- The value of a gate with a given label on two arguments; no label stands for subtraction. -/
private def gateOp {R : Type*} [Add R] [Sub R] [Mul R] : Option GateLabel → R → R → R
  | some .plus, x, y => x + y
  | some .times, x, y => x * y
  | none, x, y => x - y

variable [CommRing 𝔽]

/-- The polynomial that a leaf label stands for. -/
private noncomputable def leafVal : LeafLabel 𝔽 V → MvPolynomial V 𝔽
  | .var x => X x
  | .const a => C a

/-- The polynomial computed at a node. -/
private noncomputable def nodeVal (F : PreCircuit 𝔽 V) : F.Node → MvPolynomial V 𝔽
  | .inl l => leafVal (F.label l)
  | .inr i => (F.graphOver (MvPolynomial V 𝔽)).evaluateNode (fun l => leafVal (F.label l)) i

private theorem evaluate_mapOperand (F : PreCircuit 𝔽 V) {n : ℕ} (hn : n ≤ F.graph.size)
    (o : ArithmeticOperand Empty (Fin F.leaves) n) :
    (mapOperand Empty.elim id id o).evaluate (fun l => leafVal (F.label l))
      (fun j => (F.graphOver (MvPolynomial V 𝔽)).evaluateNode (fun l => leafVal (F.label l))
        (j.castLE hn)) = nodeVal F (operandNode F hn o) := by
  rcases o with e | l | k
  · exact e.elim
  · rfl
  · rfl

private theorem nodeVal_gate (F : PreCircuit 𝔽 V) (i : Fin F.graph.size) :
    nodeVal F (.inr i) = gateOp (gateLabel (F.graph.gate i)) (nodeVal F (arg F i .left))
      (nodeVal F (arg F i .right)) := by
  have h (b : Side) := evaluate_mapOperand F i.isLt.le (gateOperand (F.graph.gate i) b)
  unfold arg
  rw [← h, ← h]
  refine (ArithmeticCircuit.evaluateNode.eq_1 (F.graphOver (MvPolynomial V 𝔽)) _ i).trans ?_
  change (mapGate Empty.elim id id (F.graph.gate i)).evaluate _ _ = _
  cases F.graph.gate i <;> rfl

private theorem poly_eq_nodeVal (F : PreCircuit 𝔽 V) : F.poly = nodeVal F F.outputNode := by
  rw [← operandNode_output, ← evaluate_mapOperand, poly, ArithmeticCircuit.evaluate]
  rfl

private theorem nodeVal_isHom {A F : PreCircuit 𝔽 V} {h : A.Node → F.Node} (hh : IsHom A F h)
    (u : A.Node) : nodeVal F (h u) = nodeVal A u := by
  induction u using node_induction' with
  | hleaf l =>
    obtain ⟨l', h1, h2⟩ := hh.1 l
    rw [h1]
    exact congrArg leafVal h2
  | hgate i ih =>
    obtain ⟨i', h1, h2, h3⟩ := hh.2 i
    rw [h1, nodeVal_gate, nodeVal_gate, h2, h3, h3, ih, ih]

private theorem poly_isomorphic {F G : PreCircuit 𝔽 V} (h : F.Isomorphic G) : F.poly = G.poly := by
  obtain ⟨f, h1, -, h2⟩ := h
  rw [poly_eq_nodeVal, poly_eq_nodeVal, ← h2, nodeVal_isHom ((isEmbedding_iff F G f).1 h1).2]

private theorem IsComb.poly {k : GateLabel} {F G H : PreCircuit 𝔽 V} {eL : F.Node → H.Node}
    {eR : G.Node → H.Node} {t : Fin H.graph.size} (c : IsComb k F G H eL eR t) :
    H.poly = gateOp (some k) F.poly G.poly := by
  rw [poly_eq_nodeVal, c.out, nodeVal_gate, c.label, c.argL, c.argR, nodeVal_isHom c.homL,
    nodeVal_isHom c.homR, ← poly_eq_nodeVal, ← poly_eq_nodeVal]

private theorem poly_add (F G : PreCircuit 𝔽 V) : (F + G).poly = F.poly + G.poly :=
  let ⟨_, _, _, c⟩ := isComb_add F G
  c.poly

private theorem poly_mul (F G : PreCircuit 𝔽 V) : (F * G).poly = F.poly * G.poly :=
  let ⟨_, _, _, c⟩ := isComb_mul F G
  c.poly

private theorem poly_leaf (z : LeafLabel 𝔽 V) : (leaf z).poly = leafVal z :=
  poly_eq_nodeVal _

private theorem poly_const (a : 𝔽) : (leaf (.const a) : PreCircuit 𝔽 V).poly = C a :=
  poly_leaf _

end Value

section Soundness

/-- The equations of the axioms A1–A10 are polynomial identities. -/
private theorem RingAxiom.poly_eq [CommRing 𝔽] {e : Equation 𝔽 V} (h : RingAxiom e) :
    e.1.poly = e.2.poly := by
  cases h with
  | a1 h => exact poly_isomorphic h
  | a2 F G => simp only [poly_add, add_comm]
  | a3 F G H => simp only [poly_add, add_assoc]
  | a4 F G => simp only [poly_mul, mul_comm]
  | a5 F G H => simp only [poly_mul, mul_assoc]
  | a6 F G H => simp only [poly_mul, poly_add, mul_add]
  | a7 F => simp only [poly_add, poly_const, map_zero, add_zero]
  | a8 F => simp only [poly_mul, poly_const, map_zero, mul_zero]
  | a9 F => simp only [poly_mul, poly_const, map_one, mul_one]
  | a10Add a b c h => simp only [poly_add, poly_const, h, map_add]
  | a10Mul a b c h => simp only [poly_mul, poly_const, h, map_mul]

/-- The rules R1–R4 lead from polynomial identities to polynomial identities. -/
private theorem RuleStep.poly_eq [CommRing 𝔽] {earlier : List (Equation 𝔽 V)}
    (hearlier : ∀ e ∈ earlier, e.1.poly = e.2.poly) {e : Equation 𝔽 V} (h : RuleStep earlier e) :
    e.1.poly = e.2.poly := by
  cases h with
  | r1 h => exact (hearlier _ h).symm
  | r2 h1 h2 => exact (hearlier _ h1).trans (hearlier _ h2)
  | r3 h1 h2 => simp only [poly_add, hearlier _ h1, hearlier _ h2]
  | r4 h1 h2 => simp only [poly_mul, hearlier _ h1, hearlier _ h2]

/-- Every line of a proof is a polynomial identity. -/
private theorem IsPfProof.poly_eq [CommRing 𝔽] {π : List (Equation 𝔽 V)} (hπ : IsPfProof π) :
    ∀ e ∈ π, e.1.poly = e.2.poly := by
  induction π using List.reverseRecOn with
  | nil => simp
  | append_singleton π e ih =>
    have hπ' : ∀ e ∈ π, e.1.poly = e.2.poly := by
      refine ih ⟨fun e' he' => hπ.1 e' (List.mem_append_left _ he'), fun earlier later e' h => ?_⟩
      exact hπ.2 earlier (later ++ [e]) e' (by simp [h])
    intro e' he'
    rcases List.mem_append.1 he' with h | h
    · exact hπ' e' h
    · obtain rfl := List.mem_singleton.1 h
      exact (hπ.2 π [] e' rfl).elim (·.poly_eq) (·.poly_eq hπ')

private theorem PfProves.poly_eq [CommRing 𝔽] {F G : PreCircuit 𝔽 V} (h : PfProves F G) :
    F.poly = G.poly :=
  let ⟨_, h1, h2⟩ := h
  h1.poly_eq (F, G) (List.mem_of_getLast? h2)

end Soundness

section Provability

private theorem RuleStep.mono {l l' : List (Equation 𝔽 V)} (hl : l ⊆ l') {e : Equation 𝔽 V}
    (h : RuleStep l e) : RuleStep l' e := by
  cases h with
  | r1 h => exact .r1 (hl h)
  | r2 h1 h2 => exact .r2 (hl h1) (hl h2)
  | r3 h1 h2 => exact .r3 (hl h1) (hl h2)
  | r4 h1 h2 => exact .r4 (hl h1) (hl h2)

variable [Semiring 𝔽]

/-- A proof followed by a proof is a proof. -/
private theorem IsPfProof.append {π π' : List (Equation 𝔽 V)} (h : IsPfProof π)
    (h' : IsPfProof π') : IsPfProof (π ++ π') := by
  refine ⟨fun e he => (List.mem_append.1 he).elim (h.1 e) (h'.1 e), fun earlier later e he => ?_⟩
  obtain ⟨l, rfl, h2⟩ | ⟨l, rfl, h2⟩ := List.append_eq_append_iff.1 he
  · exact (h'.2 l later e h2).imp_right (·.mono (List.subset_append_right _ _))
  · rcases l with _ | ⟨e', l⟩
    · exact (h'.2 [] later e h2.symm).imp_right (·.mono (List.nil_subset _))
    · obtain ⟨rfl, -⟩ := List.cons.inj h2
      exact h.2 earlier l e rfl

/-- A proof may be continued by an equation between formulas that is an axiom or follows from its
lines by a rule. -/
private theorem IsPfProof.snoc {π : List (Equation 𝔽 V)} (h : IsPfProof π) {F G : PreCircuit 𝔽 V}
    (hF : F.IsFormula) (hG : G.IsFormula) (he : RingAxiom (F, G) ∨ RuleStep π (F, G)) :
    PfProves F G := by
  refine ⟨π ++ [(F, G)], ⟨fun e he' => ?_, fun earlier later e h' => ?_⟩, by simp⟩
  · rcases List.mem_append.1 he' with h1 | h1
    · exact h.1 e h1
    · obtain rfl := List.mem_singleton.1 h1
      exact ⟨hF, hG⟩
  · obtain ⟨l, rfl, h2⟩ | ⟨l, rfl, h2⟩ := List.append_eq_append_iff.1 h'
    · rcases l with _ | ⟨e', l⟩
      · obtain ⟨rfl, -⟩ := List.cons.inj h2
        simpa using he
      · simp at h2
    · rcases l with _ | ⟨e', l⟩
      · obtain ⟨rfl, -⟩ := List.cons.inj h2
        simpa using he
      · obtain ⟨rfl, -⟩ := List.cons.inj h2
        exact h.2 earlier l e rfl

private theorem PfProves.isFormula {F G : PreCircuit 𝔽 V} (h : PfProves F G) :
    F.IsFormula ∧ G.IsFormula :=
  let ⟨_, h1, h2⟩ := h
  h1.1 (F, G) (List.mem_of_getLast? h2)

private theorem RingAxiom.pfProves {F G : PreCircuit 𝔽 V} (h : RingAxiom (F, G))
    (hF : F.IsFormula) (hG : G.IsFormula) : PfProves F G :=
  IsPfProof.snoc (π := []) ⟨by simp, by simp⟩ hF hG (.inl h)

private theorem pfProves_refl {F : PreCircuit 𝔽 V} (hF : F.IsFormula) : PfProves F F :=
  RingAxiom.pfProves (.a1 (isomorphic_refl F)) hF hF

private theorem PfProves.symm {F G : PreCircuit 𝔽 V} (h : PfProves F G) : PfProves G F :=
  let ⟨_, h1, h2⟩ := h
  h1.snoc h.isFormula.2 h.isFormula.1 (.inr (.r1 (List.mem_of_getLast? h2)))

private theorem PfProves.trans {F G H : PreCircuit 𝔽 V} (h : PfProves F G) (h' : PfProves G H) :
    PfProves F H :=
  let ⟨_, h1, h2⟩ := h
  let ⟨_, h1', h2'⟩ := h'
  (h1.append h1').snoc h.isFormula.1 h'.isFormula.2
    (.inr (.r2 (List.mem_append_left _ (List.mem_of_getLast? h2))
      (List.mem_append_right _ (List.mem_of_getLast? h2'))))

private theorem PfProves.add {F₁ G₁ F₂ G₂ : PreCircuit 𝔽 V} (h : PfProves F₁ G₁)
    (h' : PfProves F₂ G₂) : PfProves (F₁ + F₂) (G₁ + G₂) :=
  let ⟨_, h1, h2⟩ := h
  let ⟨_, h1', h2'⟩ := h'
  (h1.append h1').snoc (isFormula_add h.isFormula.1 h'.isFormula.1)
    (isFormula_add h.isFormula.2 h'.isFormula.2)
    (.inr (.r3 (List.mem_append_left _ (List.mem_of_getLast? h2))
      (List.mem_append_right _ (List.mem_of_getLast? h2'))))

private theorem PfProves.mul {F₁ G₁ F₂ G₂ : PreCircuit 𝔽 V} (h : PfProves F₁ G₁)
    (h' : PfProves F₂ G₂) : PfProves (F₁ * F₂) (G₁ * G₂) :=
  let ⟨_, h1, h2⟩ := h
  let ⟨_, h1', h2'⟩ := h'
  (h1.append h1').snoc (isFormula_mul h.isFormula.1 h'.isFormula.1)
    (isFormula_mul h.isFormula.2 h'.isFormula.2)
    (.inr (.r4 (List.mem_append_left _ (List.mem_of_getLast? h2))
      (List.mem_append_right _ (List.mem_of_getLast? h2'))))

end Provability

section Completeness

/-- Provable equality of formulas. -/
private def pfSetoid (𝔽 : Type u) [Semiring 𝔽] (V : Type v) :
    Setoid {F : PreCircuit 𝔽 V // F.IsFormula} where
  r F G := PfProves F.1 G.1
  iseqv := ⟨fun F => pfProves_refl F.2, .symm, .trans⟩

/-- Formulas up to provable equality. -/
private def FormulaClass (𝔽 : Type u) [Semiring 𝔽] (V : Type v) : Type (max u v) :=
  Quotient (pfSetoid 𝔽 V)

variable [Semiring 𝔽]

/-- The class of a formula. -/
private def cls (F : PreCircuit 𝔽 V) (hF : F.IsFormula) : FormulaClass 𝔽 V :=
  Quotient.mk (pfSetoid 𝔽 V) ⟨F, hF⟩

private theorem cls_eq_iff {F G : PreCircuit 𝔽 V} (hF : F.IsFormula) (hG : G.IsFormula) :
    cls F hF = cls G hG ↔ PfProves F G :=
  Quotient.eq (r := pfSetoid 𝔽 V)

private theorem cls_eq {F G : PreCircuit 𝔽 V} (h : RingAxiom (F, G)) (hF : F.IsFormula)
    (hG : G.IsFormula) : cls F hF = cls G hG :=
  (cls_eq_iff hF hG).2 (h.pfProves hF hG)

private theorem cls_surjective (a : FormulaClass 𝔽 V) : ∃ F hF, cls F hF = a := by
  obtain ⟨⟨F, hF⟩, rfl⟩ := Quotient.exists_rep a
  exact ⟨F, hF, rfl⟩

private instance : Add (FormulaClass 𝔽 V) where
  add := Quotient.map₂ (fun F G => ⟨F.1 + G.1, isFormula_add F.2 G.2⟩)
    fun _ _ h _ _ h' => PfProves.add h h'

private instance : Mul (FormulaClass 𝔽 V) where
  mul := Quotient.map₂ (fun F G => ⟨F.1 * G.1, isFormula_mul F.2 G.2⟩)
    fun _ _ h _ _ h' => PfProves.mul h h'

private instance : Zero (FormulaClass 𝔽 V) where
  zero := cls (leaf (.const 0)) (isFormula_leaf _)

private instance : One (FormulaClass 𝔽 V) where
  one := cls (leaf (.const 1)) (isFormula_leaf _)

private theorem cls_add {F G : PreCircuit 𝔽 V} (hF : F.IsFormula) (hG : G.IsFormula) :
    cls (F + G) (isFormula_add hF hG) = cls F hF + cls G hG := rfl

private theorem cls_mul {F G : PreCircuit 𝔽 V} (hF : F.IsFormula) (hG : G.IsFormula) :
    cls (F * G) (isFormula_mul hF hG) = cls F hF * cls G hG := rfl

private theorem class_add_comm (a b : FormulaClass 𝔽 V) : a + b = b + a := by
  obtain ⟨F, hF, rfl⟩ := cls_surjective a
  obtain ⟨G, hG, rfl⟩ := cls_surjective b
  exact cls_eq (.a2 F G) _ _

private theorem class_mul_comm (a b : FormulaClass 𝔽 V) : a * b = b * a := by
  obtain ⟨F, hF, rfl⟩ := cls_surjective a
  obtain ⟨G, hG, rfl⟩ := cls_surjective b
  exact cls_eq (.a4 F G) _ _

private theorem class_add_zero (a : FormulaClass 𝔽 V) : a + 0 = a := by
  obtain ⟨F, hF, rfl⟩ := cls_surjective a
  exact cls_eq (.a7 F) (isFormula_add hF (isFormula_leaf _)) _

private theorem class_mul_zero (a : FormulaClass 𝔽 V) : a * 0 = 0 := by
  obtain ⟨F, hF, rfl⟩ := cls_surjective a
  exact cls_eq (.a8 F) (isFormula_mul hF (isFormula_leaf _)) _

private theorem class_mul_one (a : FormulaClass 𝔽 V) : a * 1 = a := by
  obtain ⟨F, hF, rfl⟩ := cls_surjective a
  exact cls_eq (.a9 F) (isFormula_mul hF (isFormula_leaf _)) _

private theorem class_mul_add (a b c : FormulaClass 𝔽 V) : a * (b + c) = a * b + a * c := by
  obtain ⟨F, hF, rfl⟩ := cls_surjective a
  obtain ⟨G, hG, rfl⟩ := cls_surjective b
  obtain ⟨H, hH, rfl⟩ := cls_surjective c
  exact cls_eq (.a6 F G H) (isFormula_mul hF (isFormula_add hG hH))
    (isFormula_add (isFormula_mul hF hG) (isFormula_mul hF hH))

/-- The axioms A2–A9 make the formulas up to provable equality a commutative semiring. -/
private instance : CommSemiring (FormulaClass 𝔽 V) where
  add_assoc a b c := by
    obtain ⟨F, hF, rfl⟩ := cls_surjective a
    obtain ⟨G, hG, rfl⟩ := cls_surjective b
    obtain ⟨H, hH, rfl⟩ := cls_surjective c
    exact (cls_eq (.a3 F G H) (isFormula_add hF (isFormula_add hG hH)) _).symm
  zero_add a := (class_add_comm 0 a).trans (class_add_zero a)
  add_zero := class_add_zero
  nsmul := nsmulRec
  add_comm := class_add_comm
  left_distrib := class_mul_add
  right_distrib a b c := by
    rw [class_mul_comm, class_mul_add, class_mul_comm c a, class_mul_comm c b]
  zero_mul a := (class_mul_comm 0 a).trans (class_mul_zero a)
  mul_zero := class_mul_zero
  mul_assoc a b c := by
    obtain ⟨F, hF, rfl⟩ := cls_surjective a
    obtain ⟨G, hG, rfl⟩ := cls_surjective b
    obtain ⟨H, hH, rfl⟩ := cls_surjective c
    exact (cls_eq (.a5 F G H) (isFormula_mul hF (isFormula_mul hG hH)) _).symm
  one_mul a := (class_mul_comm 1 a).trans (class_mul_one a)
  mul_one := class_mul_one
  mul_comm := class_mul_comm

/-- The class of the single-node formula labelled by an element of `𝔽`; by the axioms A10 this is
a homomorphism. -/
private def constHom (𝔽 : Type u) [Semiring 𝔽] (V : Type v) : 𝔽 →+* FormulaClass 𝔽 V where
  toFun a := cls (leaf (.const a)) (isFormula_leaf _)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := cls_eq (.a10Add _ a b rfl) _ (isFormula_add (isFormula_leaf _) (isFormula_leaf _))
  map_mul' a b := cls_eq (.a10Mul _ a b rfl) _ (isFormula_mul (isFormula_leaf _) (isFormula_leaf _))

end Completeness

section Main

variable [CommRing 𝔽]

/-- The evaluation of a polynomial at the classes of the variables. -/
private noncomputable def classOf (𝔽 : Type u) [CommRing 𝔽] (V : Type v) :
    MvPolynomial V 𝔽 →+* FormulaClass 𝔽 V :=
  MvPolynomial.eval₂Hom (constHom 𝔽 V) fun x => cls (leaf (.var x)) (isFormula_leaf _)

/-- The evaluation at the classes of the variables sends the polynomial of a formula built from
leaves to the class of that formula. -/
private theorem Built.classOf_poly {F : PreCircuit 𝔽 V} (h : Built F) :
    classOf 𝔽 V F.poly = cls F h.isFormula := by
  induction h with
  | leaf z =>
    rw [poly_leaf]
    cases z with
    | var x => exact MvPolynomial.eval₂Hom_X' _ _ x
    | const a => exact MvPolynomial.eval₂Hom_C _ _ a
  | add hF hG ihF ihG => rw [poly_add, map_add, ihF, ihG, ← cls_add]
  | mul hF hG ihF ihG => rw [poly_mul, map_mul, ihF, ihG, ← cls_mul]

private theorem pfProves_of_poly_eq {F G : PreCircuit 𝔽 V} (hF : F.IsFormula) (hG : G.IsFormula)
    (h : F.poly = G.poly) : PfProves F G := by
  obtain ⟨A, hA, hAF⟩ := exists_built_isomorphic hF
  obtain ⟨B, hB, hBG⟩ := exists_built_isomorphic hG
  have hAB : PfProves A B := by
    rw [← cls_eq_iff hA.isFormula hB.isFormula, ← hA.classOf_poly, ← hB.classOf_poly,
      poly_isomorphic hAF, poly_isomorphic hBG, h]
  exact ((RingAxiom.a1 hAF).pfProves hA.isFormula hF).symm.trans
    (hAB.trans ((RingAxiom.a1 hBG).pfProves hB.isFormula hG))

end Main

/-- **Soundness and completeness of $\mathbb P_f(\mathbb F)$.** For every field $\mathbb F$, every
type $V$ of variables and all formulas $F, G$ over $\mathbb F$ with variables in $V$,
$\mathbb P_f(\mathbb F)$ proves $F = G$ if and only if $\widehat F = \widehat G$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1,
Proposition 1). -/
public theorem pfProves_iff_poly_eq {𝔽 : Type u} [Field 𝔽] {V : Type v}
    (F G : PreCircuit 𝔽 V) (hF : F.IsFormula) (hG : G.IsFormula) :
    PfProves F G ↔ F.poly = G.poly :=
  ⟨PfProves.poly_eq, pfProves_of_poly_eq hF hG⟩

end Cslib.Logic.ArithmeticProofSystems
