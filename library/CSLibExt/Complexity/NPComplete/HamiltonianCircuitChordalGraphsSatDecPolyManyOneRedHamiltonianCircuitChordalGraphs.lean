/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Path
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.GroupTheory.Perm.Fin

/-!
# SAT reduces to HAMILTONIAN CIRCUIT on chordal graphs

As in `PartitionIntoHamiltonianSubgraphsUndirectedBounded`, start with `reduceHam` and
read a directed path back from a cyclic permutation. Here we close the path by making the
sink the only possible predecessor of the source, then replace each vertex by **four**
consecutive labels. The even labels form a clique and the odd labels an independent set.
This split makes the graph chordal, but the two parts have equal size, so a Hamiltonian
cycle cannot use any of the added clique edges. The two middle labels then force passage
through each block in order, up to reversal of the whole tour.

The polynomial-time map reframes the unary PATH encoding in one finite-state scan. We use
`PolyRaw` to enumerate and filter the ordered pairs of labels, so even repeated input arcs
cannot cause duplicate output edges.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open SimpleGraph

private abbrev Edges := List (ℕ × ℕ)

private def close (s t : ℕ) (es : Edges) (i j : ℕ) : Bool :=
  if decide (j = s) then decide (i = t) else decide ((i, j) ∈ es)

-- Store even-even edges in increasing order, and even-odd edges even end first.
-- Besides the clique edges, keep 4i -- 4i+1 -- 4i+2 -- 4i+3 within each block and
-- connect 4i+3 to 4j precisely for arcs i → j of the closed directed graph.
private def keep (s t : ℕ) (es : Edges) (x y : ℕ) : Bool :=
  decide (x % 2 = 0) &&
    ((decide (y % 2 = 0) && decide (x < y)) ||
     (decide (y % 2 = 1) && decide (x / 4 = y / 4) &&
       (decide (y % 4 = 1) || decide (x % 4 = 2))) ||
     (decide (y % 4 = 3) && decide (x % 4 = 0) && close s t es (y / 4) (x / 4)))

private def instanceOf (s t n : ℕ) (es : Edges) : HamiltonianCycleUndirectedInstance :=
  (4 * n, ((List.range (4 * n)) ×ˢ (List.range (4 * n))).filter fun e => keep s t es e.1 e.2)

private abbrev gadget (s t n : ℕ) (es : Edges) : SimpleGraph (Fin (4 * n)) :=
  Graph (instanceOf s t n es)

variable {s t n : ℕ} {es : Edges}

private theorem keep_iff {x y : ℕ} : keep s t es x y = true ↔ x % 2 = 0 ∧
    ((y % 2 = 0 ∧ x < y) ∨
     (y % 2 = 1 ∧ x / 4 = y / 4) ∧ (y % 4 = 1 ∨ x % 4 = 2) ∨
     (y % 4 = 3 ∧ x % 4 = 0) ∧ close s t es (y / 4) (x / 4) = true) := by
  simp only [keep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private theorem mem_edges {x y : ℕ} : (x, y) ∈ (instanceOf s t n es).2 ↔
    (x < 4 * n ∧ y < 4 * n) ∧ keep s t es x y = true := by
  simp only [instanceOf, List.mem_filter, List.mem_product, List.mem_range]

private theorem adj_iff {x y : Fin (4 * n)} : (gadget s t n es).Adj x y ↔
    keep s t es x y = true ∨ keep s t es y x = true := by
  change (edgeGraph (4 * n) (instanceOf s t n es).2).Adj x y ↔ _
  rw [edgeGraph, fromRel_adj, mem_edges, mem_edges]
  simp only [x.isLt, y.isLt, and_self, true_and, and_iff_right_iff_imp]
  rw [keep_iff, keep_iff, ne_eq, Fin.ext_iff]
  omega

private theorem split_adj {x y : Fin (4 * n)} (h : (gadget s t n es).Adj x y) :
    x.val % 2 = 0 ∨ y.val % 2 = 0 := by
  rw [adj_iff, keep_iff, keep_iff] at h
  exact h.imp And.left And.left

private theorem clique_adj {x y : Fin (4 * n)} (h : x ≠ y) (hx : x.val % 2 = 0)
    (hy : y.val % 2 = 0) : (gadget s t n es).Adj x y := by
  rw [adj_iff, keep_iff, keep_iff]
  rcases lt_or_gt_of_ne h with hxy | hyx
  · exact .inl ⟨hx, .inl ⟨hy, hxy⟩⟩
  · exact .inr ⟨hy, .inl ⟨hx, hyx⟩⟩

-- Vertices 0 and 2 of an induced cycle would both have to lie in the clique:
-- each has two nonadjacent neighbors. But they are not adjacent to one another.
private theorem chordal (s t n : ℕ) (es : Edges) (k : ℕ) (hk : 4 ≤ k) :
    ¬ (cycleGraph k).IsIndContained (gadget s t n es) := by
  rintro ⟨f⟩
  have force {a b c : Fin k} (hab : (cycleGraph k).Adj a b) (hbc : (cycleGraph k).Adj b c)
      (hne : a ≠ c) (hac : ¬ (cycleGraph k).Adj a c) : (f b).val % 2 = 0 := by
    by_contra hb
    have ha := (split_adj (f.map_adj_iff.mpr hab)).resolve_right hb
    have hc := (split_adj (f.map_adj_iff.mpr hbc)).resolve_left hb
    exact hac (f.map_adj_iff.mp (clique_adj (f.injective.ne hne) ha hc))
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let c : Fin k := ⟨2, by omega⟩
  let d : Fin k := ⟨3, by omega⟩
  let z : Fin k := ⟨k - 1, by omega⟩
  have ha : (f a).val % 2 = 0 := by
    apply force (a := z) (c := b)
    all_goals simp only [a, b, z, ne_eq, Fin.ext_iff, cycleGraph_adj']
    all_goals grind [Fin.coe_sub_iff_lt, Fin.sub_val_of_le]
  have hc : (f c).val % 2 = 0 := by
    apply force (a := b) (c := d)
    all_goals simp only [b, c, d, ne_eq, Fin.ext_iff, cycleGraph_adj']
    all_goals grind [Fin.coe_sub_iff_lt, Fin.sub_val_of_le]
  have h := f.map_adj_iff.mp (clique_adj (f.injective.ne (by simp [a, c])) ha hc)
  simp only [a, c, cycleGraph_adj'] at h
  grind [Fin.coe_sub_iff_lt, Fin.sub_val_of_le]

private theorem wellFormed (s t : ℕ) (hn : 0 < n) (es : Edges) :
    WellFormed (instanceOf s t n es) := by
  refine ⟨⟨show 0 < 4 * n by omega, (List.nodup_range.product List.nodup_range).filter _, ?_⟩,
    chordal s t n es⟩
  rintro ⟨x, y⟩ he
  obtain ⟨⟨hx, hy⟩, h⟩ := mem_edges.mp he
  rw [keep_iff] at h
  refine ⟨hx, hy, show x ≠ y by omega, fun h' => ?_⟩
  have := keep_iff.mp (mem_edges.mp h').2
  omega

/-! ### Expanding a directed path -/

private theorem closed_path {p : List ℕ} (hp : IsHamPath n es s t p)
    (i j : Fin p.length) (h : j.val = i.val + 1 ∨ (i.val + 1 = p.length ∧ j.val = 0)) :
    close s t es (p.get i) (p.get j) = true := by
  obtain ⟨hd, _, _, hs, ht, hc⟩ := hp
  have hn : p ≠ [] := by rintro rfl; simp at hs
  rw [List.head?_eq_some_head hn, List.head_eq_getElem, Option.some.injEq] at hs
  unfold close
  rcases h with h | ⟨hi, hj⟩
  · have hne : p.get j ≠ s := by
      rw [← hs, List.get_eq_getElem, ne_eq, hd.getElem_inj_iff]
      omega
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    have ha := (List.isChain_iff_getElem.mp hc i.val (by omega)).1
    simpa only [List.get_eq_getElem, h] using ha
  · rw [List.getLast?_eq_some_getLast hn, List.getLast_eq_getElem, Option.some.injEq] at ht
    have hi' : i.val = p.length - 1 := by omega
    simp only [List.get_eq_getElem, hi', hj, hs, ht, decide_true, ↓reduceIte]

private theorem internal_adj {x y : Fin (4 * n)} (h : y.val = x.val + 1)
    (hb : x.val / 4 = y.val / 4) : (gadget s t n es).Adj x y := by
  rw [adj_iff, keep_iff, keep_iff]
  by_cases hx : x.val % 2 = 0
  · exact .inl ⟨hx, .inr (.inl ⟨⟨by omega, hb⟩, by omega⟩)⟩
  · exact .inr ⟨by omega, .inr (.inl ⟨⟨by omega, hb.symm⟩, by omega⟩)⟩

private theorem bridge_adj {x y : Fin (4 * n)} (hx : x.val % 4 = 3) (hy : y.val % 4 = 0)
    (h : close s t es (x.val / 4) (y.val / 4) = true) : (gadget s t n es).Adj x y := by
  rw [adj_iff, keep_iff, keep_iff]
  exact .inr ⟨by omega, .inr (.inr ⟨⟨hx, hy⟩, h⟩)⟩

private theorem expand {p : List ℕ} (hp : IsHamPath n es s t p) (hn : 0 < n) :
    (gadget s t n es).IsHamiltonian := by
  obtain rfl := hp.2.1
  let pos (i : Fin (4 * p.length)) : Fin p.length := ⟨i.val / 4, by omega⟩
  let f (i : Fin (4 * p.length)) : Fin (4 * p.length) :=
    ⟨4 * p.get (pos i) + i.val % 4, by
      have := hp.2.2.1 _ (p.get_mem (pos i))
      omega⟩
  have inj : Function.Injective f := by
    intro i j e
    have h := congrArg Fin.val e
    dsimp only [f] at h
    have he := congrArg Fin.val (hp.1.injective_get (show p.get (pos i) = p.get (pos j) by omega))
    dsimp only [pos] at he
    exact Fin.ext (by omega)
  have step (i j : Fin (4 * p.length)) (h : (j - i).val = 1) :
      (gadget s t p.length es).Adj (f i) (f j) := by
    have hij : j.val = i.val + 1 ∨ (i.val + 1 = 4 * p.length ∧ j.val = 0) := by
      rcases lt_or_ge j i with hji | hji
      · rw [Fin.coe_sub_iff_lt.mpr hji] at h; omega
      · rw [Fin.sub_val_of_le hji] at h; omega
    by_cases hi : i.val % 4 = 3
    · apply bridge_adj (by dsimp only [f]; omega) (by dsimp only [f]; omega)
      have proj (a) : (f a).val / 4 = p.get (pos a) := by dsimp only [f]; omega
      rw [proj, proj]
      apply closed_path hp
      dsimp only [pos]
      omega
    · have he : pos i = pos j := Fin.ext (by dsimp only [pos]; omega)
      apply internal_adj <;> dsimp only [f] <;> rw [he] <;> omega
  rw [isHamiltonian_iff_cycleGraph_isContained (by simp; omega), Fintype.card_fin]
  refine ⟨⟨f, fun {i j} h => ?_⟩, inj⟩
  exact (cycleGraph_adj'.mp h).elim (fun e => (step j i e).symm) (step i j)

/-! ### Recovering the four-vertex blocks -/

private structure Tour (s t n : ℕ) (es : Edges) (σ : Equiv.Perm (Fin (4 * n))) : Prop where
  full : σ.IsCycleOn (↑(Finset.univ : Finset (Fin (4 * n))))
  adj : ∀ x, (gadget s t n es).Adj x (σ x)

variable {σ : Equiv.Perm (Fin (4 * n))}

private theorem exists_tour (hn : 0 < n) (hg : (gadget s t n es).IsHamiltonian) :
    ∃ σ, Tour s t n es σ := by
  rw [isHamiltonian_iff_cycleGraph_isContained (by simp; omega), Fintype.card_fin] at hg
  obtain ⟨f⟩ := hg
  let e : Equiv.Perm (Fin (4 * n)) := Equiv.ofBijective f.toHom f.injective.bijective_of_finite
  let σ := e * finRotate (4 * n) * e⁻¹
  have hc : σ.IsCycle := (isCycle_finRotate_of_le (by omega)).conj
  have ha (x) : (gadget s t n es).Adj x (σ x) := by
    obtain ⟨i, rfl⟩ := e.surjective x
    have he : σ (e i) = e (finRotate _ i) := by simp [σ]
    rw [he]
    apply f.toHom.map_rel
    rw [cycleGraph_adj', finRotate_apply]
    right
    have : NeZero (4 * n) := ⟨by omega⟩
    rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  refine ⟨σ, ⟨?_, ha⟩⟩
  have he : {x | σ x ≠ x} = (↑(Finset.univ : Finset (Fin (4 * n))) : Set _) := by
    ext x
    simp [(ha x).ne.symm]
  rw [← he]
  exact hc.isCycleOn

private theorem Tour.reverse (h : Tour s t n es σ) : Tour s t n es σ⁻¹ :=
  ⟨h.full.inv, fun x => by simpa using (h.adj (σ⁻¹ x)).symm⟩

private theorem Tour.no_return (h : Tour s t n es σ) (x : Fin (4 * n)) :
    (σ (σ x)).val ≠ x.val := by
  intro he
  have hne := h.full.injOn_pow_apply (Finset.mem_univ x) (x₁ := 2) (x₂ := 0)
    (by simp; omega) (by simp; omega) (by simpa [pow_two] using (Fin.ext he : σ (σ x) = x))
  omega

-- The successors of the 2n odd labels are distinct even labels. Dividing them by two
-- gives an injection, hence a surjection, of Fin (2n) into itself.
private theorem Tour.alternate (h : Tour s t n es σ) (x : Fin (4 * n)) (hx : x.val % 2 = 0) :
    (σ x).val % 2 = 1 := by
  let odd (i : Fin (2 * n)) : Fin (4 * n) := ⟨2 * i.val + 1, by omega⟩
  have even (i) : (σ (odd i)).val % 2 = 0 :=
    (split_adj (h.adj _)).resolve_left (by dsimp only [odd]; omega)
  let f (i) : Fin (2 * n) := ⟨(σ (odd i)).val / 2, by omega⟩
  have hi : Function.Injective f := by
    intro i j hij
    have he := congrArg Fin.val hij
    dsimp only [f] at he
    have ei := even i
    have ej := even j
    have := σ.injective (show σ (odd i) = σ (odd j) from Fin.ext (by omega))
    simp only [odd, Fin.ext_iff] at this
    exact Fin.ext (by omega)
  obtain ⟨i, he⟩ := Finite.surjective_of_injective hi ⟨(σ x).val / 2, by omega⟩
  have he' := congrArg Fin.val he
  dsimp only [f] at he'
  by_contra hodd
  have ei := even i
  have := σ.injective (show σ (odd i) = σ x from Fin.ext (by omega))
  simp only [odd, Fin.ext_iff] at this
  omega

-- The second label of a block has only two neighbors. Hence the tour must use the
-- first internal edge in one direction or the other.
private theorem Tour.entry (h : Tour s t n es σ) {x : Fin (4 * n)} (hx : x.val % 4 = 0) :
    (σ x).val = x.val + 1 ∨ (σ⁻¹ x).val = x.val + 1 := by
  let b : Fin (4 * n) := ⟨x.val + 1, by omega⟩
  have near {y} (ha : (gadget s t n es).Adj b y) : y.val = x.val ∨ y.val = x.val + 2 := by
    rw [adj_iff, keep_iff, keep_iff] at ha
    dsimp only [b] at ha
    omega
  have h₁ := near (h.adj b)
  have h₂ := near (h.reverse.adj b)
  have hne : (σ b).val ≠ (σ⁻¹ b).val := by
    intro he
    exact h.no_return b (by rw [show σ b = σ⁻¹ b from Fin.ext he]; simp)
  rcases show (σ⁻¹ b).val = x.val ∨ (σ b).val = x.val by omega with he | he
  · exact .inl (show (σ x).val = b.val by rw [← (Fin.ext he : σ⁻¹ b = x)]; simp)
  · exact .inr (show (σ⁻¹ x).val = b.val by rw [← (Fin.ext he : σ b = x)]; simp)

private theorem exit_adj {d y : Fin (4 * n)} (hd : d.val % 4 = 3) (hne : y.val + 1 ≠ d.val)
    (ha : (gadget s t n es).Adj d y) :
    y.val % 4 = 0 ∧ close s t es (d.val / 4) (y.val / 4) = true := by
  rw [adj_iff, keep_iff, keep_iff] at ha
  rcases ha with ⟨_, _⟩ | ⟨_, h | h | ⟨⟨_, hy⟩, h⟩⟩ <;> try omega
  exact ⟨hy, h⟩

private theorem Tour.advance (h : Tour s t n es σ) {x : Fin (4 * n)} (hx : x.val % 4 = 0)
    (hb : (σ x).val = x.val + 1) :
    let y := σ (σ (σ (σ x)))
    (y.val % 4 = 0 ∧ (σ y).val = y.val + 1) ∧ close s t es (x.val / 4) (y.val / 4) = true := by
  have hc : (σ (σ x)).val = x.val + 2 := by
    have ha := h.adj (σ x)
    have := h.no_return x
    rw [adj_iff, keep_iff, keep_iff] at ha
    omega
  have hd : (σ (σ (σ x))).val = x.val + 3 := by
    have ha := h.adj (σ (σ x))
    have ho := h.alternate (σ (σ x)) (by omega)
    have := h.no_return (σ x)
    rw [adj_iff, keep_iff, keep_iff] at ha
    omega
  have hn := h.no_return (σ (σ x))
  obtain ⟨hy, he⟩ := exit_adj (by omega) (by omega) (h.adj (σ (σ (σ x))))
  rw [show (σ (σ (σ x))).val / 4 = x.val / 4 by omega] at he
  refine ⟨⟨hy, (h.entry hy).resolve_right ?_⟩, he⟩
  simp
  omega

-- Sample every fourth vertex. The full orbit closes at step 4n, so the last sampled
-- vertex is the unique allowed predecessor of s. No earlier step can return to s.
private theorem Tour.read (h : Tour s t n es σ) {z : Fin (4 * n)} (hz : z.val = 4 * s)
    (hstart : (σ z).val = z.val + 1) : ∃ p, IsHamPath n es s t p := by
  let w (i : ℕ) := (σ ^ (4 * i)) z
  have step (i : ℕ) : w (i + 1) = σ (σ (σ (σ (w i)))) := by
    simp [w, Nat.mul_succ, pow_succ']
  have run (i : ℕ) : (w i).val % 4 = 0 ∧ (σ (w i)).val = (w i).val + 1 := by
    induction i with
    | zero => simpa [w] using And.intro (show z.val % 4 = 0 by omega) hstart
    | succ i ih => rw [step]; exact (h.advance ih.1 ih.2).1
  let v (i : ℕ) := (w i).val / 4
  have link (i : ℕ) : close s t es (v i) (v (i + 1)) = true := by
    unfold v
    rw [step]
    exact (h.advance (run i).1 (run i).2).2
  have unique {i j : ℕ} (hi : i < n) (hj : j < n) (he : v i = v j) : i = j := by
    have h₁ := (run i).1
    have h₂ := (run j).1
    unfold v at he
    have eq : w i = w j := Fin.ext (by omega)
    have := h.full.injOn_pow_apply (Finset.mem_univ z) (x₁ := 4 * i) (x₂ := 4 * j)
      (by simp; omega) (by simp; omega) eq
    omega
  have hn : 0 < n := by omega
  have first : v 0 = s := by simp [v, w, hz]
  have last : v (n - 1) = t := by
    have ret : w n = z := by simpa [w] using h.full.pow_card_apply (Finset.mem_univ z)
    have endpt : v n = s := by simp [v, ret, hz]
    simpa [close, Nat.sub_add_cancel hn, endpt] using link (n - 1)
  let p := List.ofFn fun i : Fin n => v i.val
  have hp : p ≠ [] := by simp [p]; omega
  refine ⟨p, List.nodup_ofFn.mpr (fun i j he => Fin.ext (unique i.isLt j.isLt he)),
    List.length_ofFn, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    unfold v
    omega
  · rw [List.head?_eq_some_head hp, List.head_eq_getElem]
    simp [p, first]
  · rw [List.getLast?_eq_some_getLast hp, List.getLast_eq_getElem]
    simp [p, last]
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [p, List.length_ofFn, List.getElem_ofFn] at hi ⊢
    have hne : v (i + 1) ≠ s := fun he => Nat.succ_ne_zero i (unique hi hn (he.trans first.symm))
    exact ⟨by simpa [close, hne] using link i, by unfold v; omega, by unfold v; omega⟩

private theorem contract (hs : s < n) (hg : (gadget s t n es).IsHamiltonian) :
    ∃ p, IsHamPath n es s t p := by
  obtain ⟨σ, h⟩ := exists_tour (by omega) hg
  let z : Fin (4 * n) := ⟨4 * s, by omega⟩
  rcases h.entry (x := z) (by simp [z]) with hf | hr
  · exact h.read rfl hf
  · exact h.reverse.read rfl hr

/-! ### Computing the edge list in polynomial time -/

section Computation

variable {α : Type} [enc : MetaMathlibExt.BitstringEncoding α]

-- Use a flat map with zero or one output per edge, retaining the shared context.
private theorem polyFilter {l : α → Edges} {p : α → ℕ × ℕ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun a : α × (ℕ × ℕ) => p a.1 a.2) :
    PolyRaw fun a => (l a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a e => if p a e then [e] else []) hl
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons e es ih => cases he : p a e <;> simp [he, ih]

private theorem polyMem {l : α → Edges} {x y : α → ℕ} (hl : PolyRaw l) (hx : PolyRaw x)
    (hy : PolyRaw y) : PolyRaw fun a => decide ((x a, y a) ∈ l a) := by
  have hp := polyFilter (p := fun a e => decide (e.1 = x a) && decide (e.2 = y a)) hl
    (PolyRaw.boolOp Bool.and
      (((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.fst.comp hx)).comp PolyRaw.natEq)
      (((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.fst.comp hy)).comp PolyRaw.natEq))
  refine (((PolyRaw.const 0).pair (hp.comp PolyRaw.length)).comp PolyRaw.natLt).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp [List.length_pos_iff_exists_mem, Prod.exists]

private theorem polyKeep {a b x y : α → ℕ} {l : α → Edges} (ha : PolyRaw a) (hb : PolyRaw b)
    (hl : PolyRaw l) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun u => keep (a u) (b u) (l u) (x u) (y u) := by
  have md : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) := BinaryNatArith.natMod_raw
  have dv : PolyRaw (fun p : ℕ × ℕ => p.1 / p.2) := BinaryNatArith.natDiv_raw
  have eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun u => decide (f u = g u) := (hf.pair hg).comp PolyRaw.natEq
  have x₂ := (hx.pair (PolyRaw.const 2)).comp md
  have y₂ := (hy.pair (PolyRaw.const 2)).comp md
  have x₄ := (hx.pair (PolyRaw.const 4)).comp md
  have y₄ := (hy.pair (PolyRaw.const 4)).comp md
  have i := (hy.pair (PolyRaw.const 4)).comp dv
  have j := (hx.pair (PolyRaw.const 4)).comp dv
  have hc := (eq j ha).ite (eq i hb) (polyMem hl i j)
  have clique := PolyRaw.boolOp Bool.and (eq y₂ (.const 0)) ((hx.pair hy).comp PolyRaw.natLt)
  have inside := PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (eq y₂ (.const 1)) (eq j i))
    (PolyRaw.boolOp Bool.or (eq y₄ (.const 1)) (eq x₄ (.const 2)))
  have across := PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (eq y₄ (.const 3)) (eq x₄ (.const 0))) hc
  exact PolyRaw.boolOp Bool.and (eq x₂ (.const 0))
    (PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.or clique inside) across)

end Computation

-- Each empty list has empty bit encoding, so a list of m empty lists encodes as m zeros.
private abbrev Unary := List (List Bool)
private abbrev Input := Unary × Unary × Unary × List (Unary × Unary)

private def build (p : Input) : HamiltonianCycleUndirectedInstance :=
  instanceOf p.1.length p.2.1.length p.2.2.1.length
    (p.2.2.2.map fun e => (e.1.length, e.2.length))

private theorem polyBuild : PolyRaw build := by
  have hs : PolyRaw (fun p : Input => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have ht : PolyRaw (fun p : Input => p.2.1.length) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length
  have hn : PolyRaw (fun p : Input => p.2.2.1) :=
    ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst)
  have he : PolyRaw (fun p : Input => p.2.2.2.map fun e => (e.1.length, e.2.length)) :=
    PolyRaw.listMap (f := fun _ (e : Unary × Unary) => (e.1.length, e.2.length))
      ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd)
      (PolyRaw.snd.comp ((PolyRaw.fst.comp PolyRaw.length).pair (PolyRaw.snd.comp PolyRaw.length)))
  have h₄ := (hn.append hn).append (hn.append hn)
  have size (p : Input) : ((p.2.2.1 ++ p.2.2.1) ++ (p.2.2.1 ++ p.2.2.1)).length =
      4 * p.2.2.1.length := by simp only [List.length_append]; omega
  let labels (p : Input) := List.range (4 * p.2.2.1.length)
  have hr : PolyRaw labels :=
    (h₄.comp PolyRaw.rangeLength).congr fun p => congrArg List.range (size p)
  have pairs : PolyRaw (fun p => labels p ×ˢ labels p) :=
    PolyRaw.listFlatMap (f := fun p x => (labels p).map (Prod.mk x)) hr
      (PolyRaw.listMap (f := fun p y => (p.2, y)) (PolyRaw.fst.comp hr)
        ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))
  refine ((h₄.comp PolyRaw.length).congr size).pair ?_
  apply polyFilter (p := fun p e => keep p.1.length p.2.1.length
    (p.2.2.2.map fun q => (q.1.length, q.2.length)) e.1 e.2) pairs
  exact polyKeep (PolyRaw.fst.comp hs) (PolyRaw.fst.comp ht) (PolyRaw.fst.comp he)
    (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd)

/-! ### From the unary PATH stream to the typed input -/

open StreamScan

private abbrev unary (m : ℕ) : Unary := List.replicate m []

private abbrev fields (s t n : ℕ) (es : Edges) : Input :=
  (unary s, unary t, unary n, es.map fun e => (unary e.1, unary e.2))

private theorem build_fields (s t n : ℕ) (es : Edges) :
    build (fields s t n es) = instanceOf s t n es := by
  simp [build, unary, Function.comp_def]

-- States 0, 1, 2 read the three header fields. State 3 reads the first coordinate
-- inside a framed pair, so its zeros and terminator need one extra level of framing.
-- State 4 reads the second coordinate and closes the pair.
private def frameStep (q : Fin 5) (b : Bool) : Fin 5 × List Bool :=
  if q = 3 then
    if b then (3, [true, true, true, false]) else (4, [true, false])
  else if b then (q, [true, false]) else (if q = 4 then 3 else q + 1, [false])

/-- Scan a unary PATH bit string starting in state `q`. States 0 through 2 read the source,
target and vertex count, and states 3 and 4 frame the two endpoints of each arc. -/
public def reframe (q : Fin 5) : List Bool → List Bool := scan frameStep (fun _ => []) q

/-- By `StreamScan.polyScan`, reframing a bit string from the initial PATH state takes
polynomial time. -/
public theorem isPolyTime_reframe : IsPolyTime (reframe 0) := polyScan _ _ _

private theorem reframe_field (q q' : Fin 5) (hq : q ≠ 3) (hn : (frameStep q false).1 = q')
    (m : ℕ) (r : List Bool) : reframe q (List.replicate m true ++ false :: r) =
      delimit (bitEncode (unary m)) ++ reframe q' r := by
  induction m with
  | zero =>
    change (frameStep q false).2 ++ reframe (frameStep q false).1 r = [false] ++ reframe q' r
    rw [hn]
    simp [frameStep, hq]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    have e : frameStep q true = (q, [true, false]) := by simp [frameStep, hq]
    unfold reframe at ih ⊢
    rw [scan, e]
    simp only [ih, unary, List.replicate_succ, PolyRaw.encode_cons, PolyRaw.encode_nil, delimit,
      List.cons_append, List.nil_append]

private theorem reframe_pair (u v : ℕ) (r : List Bool) :
    reframe 3 (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      delimit (bitEncode (unary u, unary v)) ++ reframe 3 r := by
  induction u with
  | zero =>
    change true :: false :: reframe 4 (List.replicate v true ++ false :: r) = _
    rw [reframe_field 4 3 (by decide) rfl]
    rfl
  | succ u ih =>
    rw [List.replicate_succ, List.cons_append]
    change true :: true :: true :: false :: reframe 3
      (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) = _
    rw [ih]
    simp only [PolyRaw.encode_pair, unary, List.replicate_succ, PolyRaw.encode_cons,
      PolyRaw.encode_nil, delimit, List.cons_append, List.nil_append]

private theorem reframe_edges (es : Edges) :
    reframe 3 (edgeBits es) = bitEncode (es.map fun e => (unary e.1, unary e.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [HamVerify.edgeBits_cons, reframe_pair, ih, List.map_cons, PolyRaw.encode_cons]

/-- Reframing `Path.encodeP s t n es` from state zero gives the bit encoding of `(s, t, n, es)`
with each natural number `m` represented by a list of `m` empty bit strings. The order and
multiplicity of the arcs are preserved, with no bounds on the endpoints. -/
public theorem reframe_path (s t n : ℕ) (es : List (ℕ × ℕ)) :
    reframe 0 (Path.encodeP s t n es) =
      let u (m : ℕ) := List.replicate m ([] : List Bool)
      bitEncode (u s, u t, u n, es.map fun e => (u e.1, u e.2)) := by
  rw [Path.encodeP, encodeE_eq, reframe_field 0 1 (by decide) rfl,
    reframe_field 1 2 (by decide) rfl, reframe_field 2 3 (by decide) rfl, reframe_edges]
  rfl

private theorem correct (hs : s < n) (t : ℕ) (es : Edges) :
    hamPathDec (Path.encodeP s t n es) =
      hamiltonianCircuitChordalGraphsDec (bitEncode (instanceOf s t n es)) := by
  have hn : 0 < n := by omega
  rw [Bool.eq_iff_iff, hamPathDec_encodeP, hamiltonianCircuitChordalGraphsDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, wellFormed s t hn es, true_and]
  exact ⟨fun ⟨p, hp⟩ => ⟨show 3 ≤ 4 * n by omega, expand hp hn⟩, fun h => contract hs h.2⟩

/-- **SAT reduces to HAMILTONIAN CIRCUIT on chordal graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Müller (1996); Bertossi
and Bonuccelli (1986). -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitChordalGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitChordalGraphsDec := by
  obtain ⟨F, hF, hbuild⟩ := polyBuild
  have hr : IsPolyTime (reframe 0) := polyScan _ _ _
  refine ⟨F ∘ reframe 0 ∘ reduceHam, (isPolyTime_reduceHam.comp hr).comp hF, fun x => ?_⟩
  have spec {s t n : ℕ} {es : Edges} (hs : s < n) : hamPathDec (Path.encodeP s t n es) =
      hamiltonianCircuitChordalGraphsDec (F (reframe 0 (Path.encodeP s t n es))) := by
    rw [reframe_path, hbuild, build_fields, correct hs]
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, Function.comp_apply, reduceHam]
  split
  · unfold toHam
    exact spec (Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)))
  · exact spec (s := 0) (t := 0) (n := 2) (es := []) (by decide)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs
