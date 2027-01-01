/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Combinatorics.SimpleGraph.Connectivity
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Moore–Penrose inverse of a signed tree incidence matrix

A tree signing comes from vertex signs. Multiplying the incidence rows by these signs makes
each column sum to zero. Restrict the switching vector to one side of a deleted edge: paired
endpoint contributions cancel on every remaining edge and isolate the deleted column. The
Penrose projector removes the component parallel to the switching vector. Its normalization
turns the size of the chosen side into the size of the opposite side in the final entry.
-/

open Matrix SimpleGraph Sym2 Finset

namespace SimpleGraph

/-- **Signed incidence matrices with freely chosen endpoint arrows.**

The signing uses `true` for a negative edge and `false` for a positive edge; its values on
nonedges are ignored. The column of $e=uv$ vanishes off $u,v$. The two endpoint entries are
$+1$ or $-1$, with product $-\sigma(e)$ for the numerical sign $\sigma(e)\in\{+1,-1\}$.
Thus positive edges have opposite ends, and negative edges have equal ends, which may both
be negative. An outgoing arrow contributes $+1$ and an incoming arrow $-1$.

Source: A. Alazemi, M. Anđelić and S. Mallik, *Signed graphs and inverses of their incidence
matrices*, Linear Algebra and its Applications 694 (2024), 78–100,
[DOI](https://doi.org/10.1016/j.laa.2024.04.012), read in
[arXiv:2311.02792v1, pp. 1–2](https://arxiv.org/pdf/2311.02792v1). -/
@[expose] public def IsSignedIncidence {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → Bool)
    (N : Matrix V G.edgeSet ℝ) : Prop :=
  (∀ i (e : G.edgeSet), i ∉ e.val → N i e = 0) ∧
  (∀ i (e : G.edgeSet), i ∈ e.val → N i e = 1 ∨ N i e = -1) ∧
  ∀ {u v} (h : G.Adj u v), N u ⟨s(u, v), h⟩ * N v ⟨s(u, v), h⟩ =
    -(if σ s(u, v) then -1 else 1)

namespace SignedTree

private abbrev sgn (b : Bool) : ℝ := if b then -1 else 1

/-- **Product of numerical edge signs along a walk.**

Multiply the signs along the edge list, including repetitions. The empty walk has sign one.

Source: A. Alazemi, M. Anđelić and S. Mallik, *Signed graphs and inverses of their incidence
matrices*, Linear Algebra and its Applications 694 (2024), 78–100,
[DOI](https://doi.org/10.1016/j.laa.2024.04.012), read in
[arXiv:2311.02792v1, §3, p. 5](https://arxiv.org/pdf/2311.02792v1#page=5), use the product
on a path. The extension to walks with repeated edges is defined here. -/
@[expose] public noncomputable def pathSign {V : Type*} {G : SimpleGraph V} {u v : V}
    (σ : Sym2 V → Bool) (p : G.Walk u v) : ℝ :=
  (p.edges.map fun e ↦ if σ e then (-1 : ℝ) else 1).prod

/-- **Component on a chosen side of a deleted tree edge.**

Collect the vertices reachable from the given vertex after deleting the specified edge.

Source: A. Alazemi, M. Anđelić and S. Mallik, *Signed graphs and inverses of their incidence
matrices*, Linear Algebra and its Applications 694 (2024), 78–100,
[DOI](https://doi.org/10.1016/j.laa.2024.04.012), read in
[arXiv:2311.02792v1, §3, p. 5](https://arxiv.org/pdf/2311.02792v1#page=5), define the two
endpoint components of a deleted tree edge. Here `reachableFinset` is applied after deletion. -/
public noncomputable abbrev cutSide {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : Sym2 V) (u : V) : Finset V := by
  classical
  exact (G.deleteEdges {e}).reachableFinset u

section

variable {V : Type*} {G : SimpleGraph V}

/- On a tree, every edge sign is the product of two vertex signs. -/
private theorem tree_switch (hG : G.IsTree) (σ : Sym2 V → Bool) :
    ∃ φ : V → ℝ, (∀ i, φ i * φ i = 1) ∧
      ∀ {u v}, G.Adj u v → sgn (σ s(u, v)) = φ u * φ v := by
  obtain ⟨side, hs⟩ := (SimpleGraph.exists_side_iff_forall_isCycle_even (G := G) σ).2
    (fun _ c hc => (hG.isAcyclic c hc).elim)
  refine ⟨fun i => sgn (side i), ?_, ?_⟩
  · intro i
    change sgn (side i) * sgn (side i) = 1
    cases side i <;> simp [sgn]
  · intro u v huv
    change sgn (σ s(u, v)) = sgn (side u) * sgn (side v)
    rw [hs huv]
    cases side u <;> cases side v <;> simp [sgn]

/- Along a walk, the two signs contributed at each intermediate vertex cancel. -/
private theorem path_sign_switch {σ : Sym2 V → Bool} {φ : V → ℝ}
    (hsq : ∀ i, φ i * φ i = 1)
    (hedge : ∀ {u v}, G.Adj u v → sgn (σ s(u, v)) = φ u * φ v)
    {u j : V} (p : G.Walk u j) : pathSign σ p = φ u * φ j := by
  induction p with
  | nil => exact (hsq _).symm
  | @cons u v j h q ih =>
    change sgn (σ s(u, v)) * pathSign σ q = φ u * φ j
    rw [hedge h, ih, mul_assoc, ← mul_assoc (φ v) (φ v), hsq, one_mul]

end

section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {u v w a b : V} {e : Sym2 V}

/- A cut side is the component of its base vertex after deleting the edge. -/
private lemma mem_cutSide_iff : w ∈ cutSide G e u ↔ (G.deleteEdges {e}).Reachable u w := by
  classical
  simp only [cutSide, mem_reachableFinset]

private lemma mem_cutSide_self : u ∈ cutSide G e u := mem_cutSide_iff.mpr .rfl

private lemma notMem_cutSide_of_adj (hG : G.IsTree) (h : G.Adj u v) : v ∉ cutSide G s(u, v) u := by
  rw [mem_cutSide_iff]
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic h)

/- An edge other than the deleted edge has both endpoints on the same side. -/
private lemma mem_cutSide_iff_of_adj (hx : G.Adj a b) (hne : s(a, b) ≠ e) :
    a ∈ cutSide G e u ↔ b ∈ cutSide G e u := by
  have hab : (G.deleteEdges {e}).Adj a b := deleteEdges_adj.mpr ⟨hx, hne⟩
  rw [mem_cutSide_iff, mem_cutSide_iff]
  exact ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩

/- In a connected graph, every vertex remains reachable from at least one endpoint.
Induct along a walk from `u`: an ordinary step stays on its side, and a step across the
removed edge lands at one of the two endpoints. -/
private lemma mem_cutSide_or_mem_cutSide (hG : G.Connected) (w : V) :
    w ∈ cutSide G s(u, v) u ∨ w ∈ cutSide G s(u, v) v := by
  have hw := (reachable_iff_reflTransGen u w).mp (hG u w)
  induction hw with
  | refl => exact Or.inl mem_cutSide_self
  | @tail a b _ hab ih =>
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr mem_cutSide_self
      · exact Or.inl mem_cutSide_self
    · exact ih.imp (mem_cutSide_iff_of_adj hab he).mp (mem_cutSide_iff_of_adj hab he).mp

/- Deleting a tree edge partitions the vertices into the two endpoint components. -/
private lemma cutSide_eq_compl [DecidableEq V] (hG : G.IsTree) (h : G.Adj u v) :
    cutSide G s(u, v) v = (cutSide G s(u, v) u)ᶜ := by
  ext w
  rw [Finset.mem_compl]
  constructor
  · intro hv hu
    exact notMem_cutSide_of_adj hG h <| mem_cutSide_iff.mpr <|
      (mem_cutSide_iff.mp hu).trans (mem_cutSide_iff.mp hv).symm
  · exact (mem_cutSide_or_mem_cutSide hG.connected w).resolve_left

private lemma card_cutSide_add_card_cutSide (hG : G.IsTree) (h : G.Adj u v) :
    (cutSide G s(u, v) u).card + (cutSide G s(u, v) v).card = Fintype.card V := by
  classical
  rw [cutSide_eq_compl hG h, Finset.card_add_card_compl]

end

section

variable {V : Type*} {G : SimpleGraph V} {σ : Sym2 V → Bool} {N : Matrix V G.edgeSet ℝ}

/- Only the two endpoints contribute to an edge coordinate of `x ᵥ* N`. -/
private theorem vecMul_column [Fintype V] (hN : G.IsSignedIncidence σ N) (x : V → ℝ) {a b : V}
    (h : G.Adj a b) :
    (x ᵥ* N) ⟨s(a, b), h⟩ = x a * N a ⟨s(a, b), h⟩ + x b * N b ⟨s(a, b), h⟩ := by
  classical
  let e : G.edgeSet := ⟨s(a, b), h⟩
  change ∑ i, x i * N i e = _
  calc
    _ = ∑ i ∈ ({a, b} : Finset V), x i * N i e := by
      apply (Finset.sum_subset (Finset.subset_univ _) _).symm
      intro i _ hi
      have hi' : i ∉ e.val := by simpa [e, Sym2.mem_iff] using hi
      rw [hN.1 i e hi', mul_zero]
    _ = _ := by simp [h.ne, e]

variable {φ : V → ℝ}

/- A switching function cancels the two signed endpoint contributions on every edge. -/
private theorem switch_cancel (hN : G.IsSignedIncidence σ N) (hsq : ∀ i, φ i * φ i = 1)
    (hsign : ∀ {a b}, G.Adj a b → sgn (σ s(a, b)) = φ a * φ b) {a b : V}
    (h : G.Adj a b) : φ a * N a ⟨s(a, b), h⟩ + φ b * N b ⟨s(a, b), h⟩ = 0 := by
  let e : G.edgeSet := ⟨s(a, b), h⟩
  have hprod : N a e * N b e = -(φ a * φ b) := (hN.2.2 h).trans (congrArg Neg.neg (hsign h))
  have ha : N a e * N a e = 1 := by
    rcases hN.2.1 a e (Sym2.mem_mk_left a b) with ha | ha <;> simp [ha]
  change φ a * N a e + φ b * N b e = 0
  linear_combination (N a e * φ b) * hprod - (φ b * N b e) * ha - (φ a * N a e) * hsq b

/- Restricting the switching function to one side of a cut leaves just the coordinate of
its unique crossing edge, with the sign determined by its endpoint inside the cut. -/
private theorem cut_vecMul [Fintype V] [DecidableEq V] (hN : G.IsSignedIncidence σ N)
    (hsq : ∀ i, φ i * φ i = 1)
    (hsign : ∀ {a b}, G.Adj a b → sgn (σ s(a, b)) = φ a * φ b) {u v : V}
    (h : G.Adj u v) (X : Finset V) (hu : u ∈ X) (hv : v ∉ X)
    (hcut : ∀ {a b}, G.Adj a b → s(a, b) ≠ s(u, v) → (a ∈ X ↔ b ∈ X)) :
    let e : G.edgeSet := ⟨s(u, v), h⟩
    (fun i ↦ if i ∈ X then φ i else 0) ᵥ* N = (φ u * N u e) • Pi.single e 1 := by
  intro e
  funext f
  by_cases hfe : f = e
  · subst f
    rw [vecMul_column hN _ h]
    simp [hu, hv, e]
  · rw [Pi.smul_apply, Pi.single_eq_of_ne hfe, smul_zero]
    obtain ⟨f, hf⟩ := f
    induction f using Sym2.inductionOn with
    | hf a b =>
      have hab : G.Adj a b := hf
      have hmem := hcut hab (fun heq ↦ hfe (Subtype.ext heq))
      rw [vecMul_column hN _ hab]
      by_cases ha : a ∈ X
      · simpa [ha, hmem.mp ha] using switch_cancel hN hsq hsign hab
      · simp [ha, hmem.not.mp ha]

end

section

/- On a connected signed graph with switching function `φ`, the column-space projector
of a signed incidence matrix is the identity minus the orthogonal projector onto `φ`. -/
private theorem vertex_projector {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {σ : Sym2 V → Bool} {N : Matrix V G.edgeSet ℝ}
    (hG : G.Connected) (hN : G.IsSignedIncidence σ N) (φ : V → ℝ) (hsq : ∀ i, φ i * φ i = 1)
    (hsign : ∀ {a b}, G.Adj a b → sgn (σ s(a, b)) = φ a * φ b) :
    N * N.moorePenrose = 1 - (Fintype.card V : ℝ)⁻¹ • Matrix.vecMulVec φ φ := by
  classical
  -- Each edge tests equality of the two switched coordinates.
  have edge_zero (y : V → ℝ) {a b : V} (hab : G.Adj a b) :
      (y ᵥ* N) ⟨s(a, b), hab⟩ = 0 ↔ y a * φ a = y b * φ b := by
    let e : G.edgeSet := ⟨s(a, b), hab⟩
    have hentry : (y ᵥ* N) e = y a * N a e + y b * N b e := vecMul_column hN y hab
    have haa : N a e * N a e = 1 := by
      rcases hN.2.1 a e (Sym2.mem_mk_left a b) with h | h <;> rw [h] <;> norm_num
    have hp : N a e * N b e = -(φ a * φ b) := (hN.2.2 hab).trans (congrArg Neg.neg (hsign hab))
    have hb : φ a * φ b * N a e = -N b e := by
      linear_combination N a e * hp - N b e * haa
    have hf : (y a * φ a - y b * φ b) * (φ a * N a e) = y a * N a e + y b * N b e := by
      linear_combination y a * N a e * hsq a - y b * hb
    have hnz : φ a * N a e ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul_eq_one (hsq a)) (left_ne_zero_of_mul_eq_one haa)
    change (y ᵥ* N) e = 0 ↔ _
    rw [hentry, ← hf, mul_eq_zero, or_iff_left hnz, sub_eq_zero]
  have hφ : φ ᵥ* N = 0 := by
    funext ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf a b => exact (edge_zero φ he).2 ((hsq a).trans (hsq b).symm)
  let r := Classical.choice hG.nonempty
  have kernel_row (y : V → ℝ) (hy : y ᵥ* N = 0) (i : V) :
      y i = (y r * φ r) * φ i := by
    have hconst (u v : V) : y u * φ u = y v * φ v := by
      obtain ⟨p⟩ := hG u v
      induction p with
      | nil => rfl
      | cons hab _ ih => exact ((edge_zero y hab).1 (congrFun hy _)).trans ih
    rw [← hconst i r, mul_assoc, hsq i, mul_one]
  let Q : Matrix V V ℝ := 1 - N * N.moorePenrose
  have hMP := N.isMoorePenroseInverse_moorePenrose
  have hQN : Q * N = 0 := by simp only [Q, Matrix.sub_mul, Matrix.one_mul, hMP.1, sub_self]
  have hsym : Qᵀ = Q := by simp only [Q, Matrix.transpose_sub, Matrix.transpose_one, hMP.2.2.1]
  have hfix : φ ᵥ* Q = φ := by
    simp only [Q, Matrix.vecMul_sub, Matrix.vecMul_one, ← Matrix.vecMul_vecMul, hφ,
      Matrix.zero_vecMul, sub_zero]
  have hcol (i j : V) : Q i j = (Q j r * φ r) * φ i := by
    change Qᵀ j i = _
    rw [hsym]
    exact kernel_row (Q j) (congrArg (fun M : Matrix V G.edgeSet ℝ ↦ M j) hQN) i
  have : Nonempty V := hG.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have coeff (j : V) : Q j r * φ r = (Fintype.card V : ℝ)⁻¹ * φ j := by
    have hsum : (Fintype.card V : ℝ) * (Q j r * φ r) = φ j := calc
      _ = ∑ i : V, φ i * Q i j := by
        simp_rw [hcol _ j, mul_left_comm (φ _) (Q j r * φ r), hsq, mul_one]
        simp
      _ = φ j := congrFun hfix j
    calc
      _ = (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * (Q j r * φ r)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      _ = _ := by rw [hsum]
  have hQ : Q = (Fintype.card V : ℝ)⁻¹ • Matrix.vecMulVec φ φ := by
    ext i j
    rw [hcol, coeff]
    change _ = (Fintype.card V : ℝ)⁻¹ * (φ i * φ j)
    ring
  change 1 - N * N.moorePenrose = _ at hQ
  rw [← hQ, sub_sub_cancel]

end

section

private theorem row_on_side {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (N : Matrix V E ℝ) (φ : V → ℝ) (e : E) (j : V) (X Y : Finset V) (c : ℝ)
    (hsq : ∀ i, φ i * φ i = 1) (hc : c * c = 1) (hj : j ∈ X)
    (hxy : X.card + Y.card = Fintype.card V)
    (hP : N * N.moorePenrose = 1 - (Fintype.card V : ℝ)⁻¹ • vecMulVec φ φ)
    (hX : (fun i ↦ if i ∈ X then φ i else 0) ᵥ* N = c • Pi.single e 1) :
    N.moorePenrose e j = c * φ j * (Y.card : ℝ) / Fintype.card V := by
  let a : V → ℝ := fun i ↦ if i ∈ X then φ i else 0
  have hdot : a ⬝ᵥ φ = (X.card : ℝ) := by
    simp [a, dotProduct, ite_mul, hsq]
  have hmul : c • N.moorePenrose.row e = a ᵥ* (N * N.moorePenrose) := by
    rw [← vecMul_vecMul, show a ᵥ* N = c • Pi.single e 1 from hX,
      smul_vecMul, single_one_vecMul]
  rw [hP, vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, hdot] at hmul
  have he := congrFun hmul j
  change c * N.moorePenrose e j = a j - (Fintype.card V : ℝ)⁻¹ * (X.card * φ j) at he
  rw [show a j = φ j from ite_eq_left hj] at he
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    let _ : Nonempty V := ⟨j⟩
    exact_mod_cast Fintype.card_ne_zero
  have hxy' : (X.card : ℝ) + Y.card = Fintype.card V := by exact_mod_cast hxy
  calc
    N.moorePenrose e j = c * (c * N.moorePenrose e j) := by rw [← mul_assoc, hc, one_mul]
    _ = _ := by
      rw [he, ← hxy']
      have hpos : (X.card : ℝ) + Y.card ≠ 0 := hxy' ▸ hn
      field_simp
      ring

end

private theorem entry_from_endpoint {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {σ : Sym2 V → Bool} {N : Matrix V G.edgeSet ℝ} (hT : G.IsTree)
    (hN : G.IsSignedIncidence σ N) {u v j : V} (h : G.Adj u v)
    (hj : j ∈ cutSide G s(u, v) u) (p : G.Walk u j) :
    N.moorePenrose ⟨s(u, v), h⟩ j = N u ⟨s(u, v), h⟩ * pathSign σ p *
      ((cutSide G s(u, v) v).card : ℝ) / Fintype.card V := by
  classical
  obtain ⟨φ, hsq, hs⟩ := tree_switch hT σ
  let e : G.edgeSet := ⟨s(u, v), h⟩
  have he : N u e * N u e = 1 := by
    rcases hN.2.1 u e (Sym2.mem_mk_left u v) with h | h <;> simp [h]
  have hc : (φ u * N u e) * (φ u * N u e) = 1 := by
    rw [mul_mul_mul_comm, hsq, he, one_mul]
  have hcut := cut_vecMul hN hsq (fun hab ↦ hs hab) h (cutSide G s(u, v) u) mem_cutSide_self
    (notMem_cutSide_of_adj hT h) (fun hab hne ↦ mem_cutSide_iff_of_adj hab hne)
  have hp := vertex_projector hT.connected hN φ hsq (fun hab ↦ hs hab)
  have hr := row_on_side N φ e j _ _ _ hsq hc hj (card_cutSide_add_card_cutSide hT h) hp hcut
  rw [path_sign_switch hsq (fun hab ↦ hs hab)]
  exact hr.trans (by dsimp only [e]; ring)

/-- **Every entry of a signed tree incidence pseudoinverse from the two sides of an edge cut.**

Delete an edge $e=uv$ from a finite tree. Let $X$ and $Y$ be the components of $u$ and $v$,
respectively. For $j\in X$, the $(e,j)$ entry of $N^+$ is the incidence sign $N_{ue}$ times
the product of signs on the unique path from $u$ to $j$, times $|Y|/|V|$. For $j\in Y$, use
$v$ and $|X|$ instead. In particular the numerator counts the **opposite** component. The
endpoint sign retains the choice of both negative ends on a negative edge.

Source: A. Alazemi, M. Anđelić and S. Mallik, *Signed graphs and inverses of their incidence
matrices*, Linear Algebra and its Applications 694 (2024), 78–100,
[DOI](https://doi.org/10.1016/j.laa.2024.04.012), read in
[arXiv:2311.02792v1](https://arxiv.org/pdf/2311.02792v1#page=6), §3, p. 5 and Theorem 3.2,
(3.1), p. 6. The endpoint-symmetric formulation in terms of $N_{ue}$ or $N_{ve}$, without a
vertex ordering, is proved here. -/
public theorem moorePenrose_entry {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {σ : Sym2 V → Bool} {N : Matrix V G.edgeSet ℝ} (hT : G.IsTree)
    (hN : G.IsSignedIncidence σ N) {u v : V} (h : G.Adj u v) (j : V) :
    let e : G.edgeSet := ⟨s(u, v), h⟩
    let X := cutSide G e.val u
    let Y := cutSide G e.val v
    let δ (a : V) := pathSign σ (hT.existsUnique_path a j).choose
    N.moorePenrose e j = if j ∈ X then N u e * δ u * (Y.card : ℝ) / Fintype.card V
      else N v e * δ v * (X.card : ℝ) / Fintype.card V := by
  dsimp only
  by_cases hj : j ∈ cutSide G s(u, v) u
  · rw [ite_eq_left hj]
    exact entry_from_endpoint hT hN h hj _
  · rw [ite_eq_right hj]
    have hy := (mem_cutSide_or_mem_cutSide (u := u) (v := v) hT.connected j).resolve_left hj
    have hy' : j ∈ cutSide G s(v, u) v := by rwa [Sym2.eq_swap]
    have hr := entry_from_endpoint hT hN h.symm hy' (hT.existsUnique_path v j).choose
    have he : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    rw [he, show s(v, u) = s(u, v) from Sym2.eq_swap] at hr
    exact hr

end SignedTree

end SimpleGraph
