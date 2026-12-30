/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS

`Karp.reduceHam` turns a formula into a directed graph on `0, …, n - 1` that has a Hamiltonian
path from `s` to `t` exactly when the formula is satisfiable. Once `t → s` is made the only arc
into `s`, the question is whether there is a Hamiltonian circuit. This module sends a directed graph
with arc set `A` to an undirected path graph that has a Hamiltonian circuit exactly when the
directed graph has one. The construction is derived here.

The undirected graph has `2 * n + 2` labels for every vertex `i`: an entry, a link, `n` slots, and
an exit to each vertex `j`. Links and exits form a clique, entries and slots an independent set.
The link of `i` is next to the entry and to the first slot of `i`. The exit of `i` to `j` is next
to every slot of `i` and, if `i → j` is an arc, to the entry of `j`.

This is an undirected path graph. The tree has a center, a leaf for every entry, and for every `i`
a leg from the center through the slots of `i`. An entry or a slot stands for its own tree vertex;
the link of `i` for the path from its entry over the center to its first slot; the exit of `i` to
`j` for the path along the whole leg of `i` to the center and, if `i → j` is an arc, on to the
entry of `j`.

The clique and the independent set have the same size, so a Hamiltonian circuit alternates between
them. A link has only two neighbours in the independent set, so the circuit passes through it from
the entry to the first slot, or the other way round. Follow it in the direction from the entry of
`s` to the link of `s`. It can leave the labels of a vertex `i` only by the exit along an arc
`i → j`, to the entry of `j`, and then it goes on to the link of `j`. So it meets the entries in
the order of a Hamiltonian circuit of the directed graph. Conversely, such a circuit is followed by
visiting, for each vertex in turn, its entry, its link, and then its slots and exits alternately,
with the exit to the next vertex last.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT;
A. A. Bertossi and M. A. Bonuccelli, "Hamiltonian circuits in interval graph generalizations",
Information Processing Letters 23 (1986), 195-200, doi:10.1016/0020-0190(86)90135-3;
ISGCI (Information System on Graph Classes and their Inclusions), class undirected path (gc_129),
problem Hamiltonian cycle: NP-complete [Bertossi and Bonuccelli 1986].
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuit

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs (IsUndirectedPathGraph)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open SimpleGraph

private abbrev Edges := List (ℕ × ℕ)

/-! ### Labels

Vertex `i` owns the labels `lab n i p` with `p < 2 * n + 2`: its entry (`p = 0`), its link
(`p = 1`), its slots (`p = 2 * k + 2` for `k < n`) and its exits to `k` (`p = 2 * k + 3`). -/

private def size (n : ℕ) : ℕ := n * (2 * n + 2)
private def lab (n i p : ℕ) : ℕ := i * (2 * n + 2) + p
private def block (n x : ℕ) : ℕ := x / (2 * n + 2)
private def pos (n x : ℕ) : ℕ := x % (2 * n + 2)

variable {n : ℕ} {A : Edges}

private theorem pos_lt (x : ℕ) : pos n x < 2 * n + 2 := Nat.mod_lt _ (by omega)

private theorem pos_mod_two (x : ℕ) : pos n x % 2 = x % 2 :=
  Nat.mod_mod_of_dvd x ⟨n + 1, by omega⟩

private theorem block_lt {x : ℕ} : block n x < n ↔ x < size n :=
  Nat.div_lt_iff_lt_mul (by omega)

private theorem four_le_size (hn : 0 < n) : 4 ≤ size n :=
  Nat.mul_le_mul (show 1 ≤ n by omega) (show 4 ≤ 2 * n + 2 by omega)

private theorem eq_lab {i p x : ℕ} (hp : p < 2 * n + 2) :
    x = lab n i p ↔ block n x = i ∧ pos n x = p := by
  unfold lab block pos
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hp, Nat.mul_comm, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hp]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod' x _).symm

private theorem lab_spec (i : ℕ) {p : ℕ} (hp : p < 2 * n + 2) :
    block n (lab n i p) = i ∧ pos n (lab n i p) = p ∧ lab n i p % 2 = p % 2 := by
  obtain ⟨hb, hq⟩ := (eq_lab (i := i) hp).mp rfl
  exact ⟨hb, hq, by rw [← pos_mod_two (n := n), hq]⟩

private theorem lab_lt {i p : ℕ} (hi : i < n) (hp : p < 2 * n + 2) : lab n i p < size n :=
  block_lt.mp ((lab_spec i hp).1.trans_lt hi)

private theorem eq_size {x : ℕ} : x = size n ↔ block n x = n ∧ pos n x = 0 :=
  eq_lab (n := n) (i := n) (Nat.succ_pos _)

/-! ### The graph -/

-- Every edge is listed with its odd label second: an edge of the clique in increasing order, and
-- an edge between an entry or a slot `x` and a link or an exit `y` as `(x, y)`.
private def near (n : ℕ) (A : Edges) (x y : ℕ) : Bool :=
  decide (y % 2 = 1) &&
    (decide (x % 2 = 1) && decide (x < y) || decide (x % 2 = 0) &&
      (decide (block n x = block n y) &&
          (decide (pos n x = 2) || (decide (pos n x = 0) == decide (pos n y = 1))) ||
        decide (pos n x = 0) && (decide (pos n y = 2 * block n x + 3) &&
          A.any fun e => decide (e.1 = block n y) && decide (e.2 = block n x))))

private def instanceOf (n : ℕ) (A : Edges) : HamiltonianCycleUndirectedInstance :=
  (size n, (List.range (size n) ×ˢ List.range (size n)).filter fun e => near n A e.1 e.2)

private abbrev gadget (n : ℕ) (A : Edges) : SimpleGraph (Fin (size n)) := Graph (instanceOf n A)

private theorem near_iff {x y : ℕ} : near n A x y = true ↔ y % 2 = 1 ∧
    (x % 2 = 1 ∧ x < y ∨ x % 2 = 0 ∧
      (block n x = block n y ∧ (pos n x = 2 ∨ (pos n x = 0 ↔ pos n y = 1)) ∨
        pos n x = 0 ∧ pos n y = 2 * block n x + 3 ∧ (block n y, block n x) ∈ A)) := by
  simp [near]

private theorem near_odd {x y : ℕ} (h : near n A x y = true) : y % 2 = 1 := (near_iff.mp h).1

private theorem adj_iff {x y : Fin (size n)} :
    (gadget n A).Adj x y ↔ near n A x y = true ∨ near n A y x = true := by
  have hne : near n A x y = true ∨ near n A y x = true → x ≠ y := by
    rintro h rfl
    have := near_iff.mp (h.elim id id)
    omega
  simpa [Graph, edgeGraph, instanceOf] using hne

private theorem wellFormed (hn : 0 < n) :
    HamiltonianCycleUndirected.WellFormed (instanceOf n A) := by
  refine ⟨Nat.mul_pos hn (by omega), (List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨x, y⟩ he
  simp only [instanceOf, List.mem_filter, List.mem_product, List.mem_range, not_and] at he ⊢
  have h := near_iff.mp he.2
  refine ⟨he.1.1, he.1.2, fun h' => ?_, fun _ h' => ?_⟩
  · rw [h'] at h
    omega
  · have := near_iff.mp h'
    omega

/-! ### The tree and its paths

The center is `size n`. A leg starts at the first slot, `lab n i 2`, next to the center. The odd
numbers are not needed; they lie on legs of their own. -/

private def host (n : ℕ) : TreewidthDuality.ParentTree where
  Node := Fin (size n + 1)
  root := Fin.last _
  parent x := if pos n x < 4 then Fin.last _ else ⟨x.val - 2, by omega⟩
  depth x := if x.val = size n then 0 else x.val + 1
  fixed := ite_eq_left (by rw [Fin.val_last, (eq_size.mp rfl).2]; omega)
  down x hx := by
    have hx : x.val ≠ size n := fun h => hx (Fin.ext h)
    have h4 : pos n x ≤ x.val := Nat.mod_le _ _
    by_cases h : pos n x < 4
    · simp [h, hx]
    · simp only [h, hx, ite_false]
      split_ifs <;> omega

private def tree (n : ℕ) : SimpleGraph (Fin (size n + 1)) := (host n).graph

private theorem adj_parent {x y : ℕ} (hx : x < size n)
    (h : y = if pos n x < 4 then size n else x - 2) (hx' hy) :
    (tree n).Adj ⟨x, hx'⟩ ⟨y, hy⟩ := by
  have hne : (⟨x, hx'⟩ : (host n).Node) ≠ (host n).root := fun h => hx.ne (congrArg Fin.val h)
  have hp : (host n).parent ⟨x, hx'⟩ = (⟨y, hy⟩ : Fin (size n + 1)) := by
    subst h
    apply Fin.ext
    dsimp only [host]
    split_ifs <;> rfl
  exact hp ▸ (host n).adj_parent hne

private theorem exists_path {m : ℕ} {T : SimpleGraph (Fin m)} {l : List ℕ} (hl : l ≠ [])
    (hb : ∀ x ∈ l, x < m) (hd : l.Nodup)
    (hc : l.IsChain fun x y => ∀ hx hy, T.Adj ⟨x, hx⟩ ⟨y, hy⟩) :
    ∃ (a b : Fin m) (p : T.Walk a b), p.IsPath ∧
      p.support.toFinset = Finset.univ.filter fun x => x.val ∈ l := by
  lift l to List (Fin m) using hb
  rw [List.isChain_map] at hc
  refine ⟨_, _, Walk.ofSupport l (by simpa using hl) (hc.imp fun x y h => h x.isLt y.isLt), ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_ofSupport]
    exact hd.of_map _
  · ext x
    simp [Fin.val_inj]

-- The vertices, in order, of the tree path that a label stands for.
private def route (n : ℕ) (A : Edges) (y : ℕ) : List ℕ :=
  if y % 2 = 0 then [y] else
    (if pos n y = 1 then [lab n (block n y) 0]
      else if (block n y, (pos n y - 3) / 2) ∈ A then [lab n ((pos n y - 3) / 2) 0] else []) ++
    size n :: (List.range (if pos n y = 1 then 1 else n)).map fun k => lab n (block n y) (2 * k + 2)

private theorem mem_leg {i m t : ℕ} (hm : m ≤ n) :
    t ∈ (List.range m).map (fun k => lab n i (2 * k + 2)) ↔
      block n t = i ∧ pos n t % 2 = 0 ∧ 2 ≤ pos n t ∧ pos n t ≤ 2 * m := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have := lab_spec i (show 2 * k + 2 < 2 * n + 2 by omega)
    omega
  · rintro ⟨hi, h2, h, h'⟩
    exact ⟨pos n t / 2 - 1, by omega, ((eq_lab (by omega)).mpr ⟨hi, by omega⟩).symm⟩

private theorem mem_route {t y : ℕ} (hy : y < size n) : t ∈ route n A y ↔
    if y % 2 = 0 then t = y else t = size n ∨ t < size n ∧ t % 2 = 0 ∧ near n A t y = true := by
  have hi := block_lt.mpr hy
  have hq := pos_mod_two (n := n) y
  have hq' := pos_lt (n := n) y
  have hp := pos_lt (n := n) t
  unfold route
  split_ifs with h0 h1 h2
  · simp
  all_goals
    simp only [List.mem_append, List.mem_cons, mem_leg le_rfl, mem_leg (show 1 ≤ n by omega),
      near_iff, ← block_lt, ← pos_mod_two (n := n) t, List.not_mem_nil, or_false, eq_size,
      eq_lab (n := n) (p := 0) (x := t) (by omega), h1, iff_true, iff_false]
  · have : ¬1 = 2 * block n t + 3 := by omega
    simp only [this, false_and, and_false, or_false]
    omega
  · have : pos n y = 2 * block n t + 3 ∧ (block n y, block n t) ∈ A ↔
        block n t = (pos n y - 3) / 2 := ⟨fun h => by omega, fun h => ⟨by omega, h ▸ h2⟩⟩
    simp only [this]
    omega
  · have : ¬(pos n y = 2 * block n t + 3 ∧ (block n y, block n t) ∈ A) := by
      rintro ⟨h, h'⟩
      exact h2 (by rwa [h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)])
    simp only [this, and_false, or_false, false_or]
    omega

-- The path from the entry of `j` over the center to the first `m` slots of `i`.
private theorem trunk {i j m : ℕ} (hi : i < n) (hj : j < n) (hm : m ≤ n) :
    let l := lab n j 0 :: size n :: (List.range m).map fun k => lab n i (2 * k + 2)
    l.Nodup ∧ l.IsChain fun u v => ∀ hu hv, (tree n).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  have center {i p : ℕ} (hi : i < n) (hp : p < 4) (hp' : p < 2 * n + 2) (hu hv) :
      (tree n).Adj ⟨lab n i p, hu⟩ ⟨size n, hv⟩ :=
    adj_parent (lab_lt hi hp') (by rw [(lab_spec i hp').2.1, ite_eq_left hp]) _ _
  constructor
  · simp only [List.nodup_cons, List.mem_cons, mem_leg hm, lab_spec j (Nat.succ_pos _), not_or]
    refine ⟨⟨(lab_lt hj (by omega)).ne, by omega⟩, ?_, List.nodup_range.map fun a b h => ?_⟩
    · have := (eq_size (n := n)).mp rfl
      omega
    · simp only [lab] at h
      omega
  · rw [List.isChain_cons_cons, List.isChain_cons, List.isChain_map, List.isChain_range]
    refine ⟨center hj (by omega) (by omega), fun v hv hu hv' => ?_, fun k hk hu hv => ?_⟩
    · obtain rfl : v = lab n i 2 := by
        cases m <;> simp_all [List.range_succ_eq_map]
      exact (center hi (by omega) (by omega) _ _).symm
    · have hk : 2 * k.succ + 2 < 2 * n + 2 := by omega
      refine (adj_parent (lab_lt hi hk) ?_ _ _).symm
      rw [(lab_spec i hk).2.1, ite_eq_right (by omega)]
      simp only [lab]
      omega

private theorem route_path {y : ℕ} (hy : y < size n) : (route n A y).Nodup ∧
    (route n A y).IsChain fun u v => ∀ hu hv, (tree n).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hi := block_lt.mpr hy
  have hq := pos_lt (n := n) y
  unfold route
  split_ifs
  · simp
  · exact trunk hi hi (by omega)
  · exact trunk hi (by omega) le_rfl
  · exact (trunk hi hi le_rfl).imp List.Nodup.of_cons List.IsChain.of_cons

private theorem isUndirectedPathGraph : IsUndirectedPathGraph (gadget n A) := by
  refine ⟨_, tree n, (host n).isTree, fun v => Finset.univ.filter fun t => t.val ∈ route n A v,
    fun v => exists_path ?_ ?_ (route_path v.isLt).1 (route_path v.isLt).2, fun u v huv => ?_⟩
  · unfold route
    split_ifs <;> simp
  · intro t ht
    rw [mem_route v.isLt] at ht
    split_ifs at ht <;> omega
  · have hne := Fin.val_ne_of_ne huv
    simp only [adj_iff, Finset.Nonempty, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_route u.isLt, mem_route v.isLt]
    by_cases hu : u.val % 2 = 0 <;> by_cases hv : v.val % 2 = 0 <;>
      simp only [hu, hv, ite_true, ite_false]
    · exact ⟨fun h => by have := h.imp near_odd near_odd; omega, fun ⟨x, h, h'⟩ => by omega⟩
    · refine ⟨fun h => ⟨u.castSucc, rfl, .inr ⟨u.isLt, hu, h.resolve_right fun h => ?_⟩⟩, ?_⟩
      · have := near_odd h
        omega
      · rintro ⟨x, h, h' | h'⟩
        · omega
        · exact .inl (h ▸ h'.2.2)
    · refine ⟨fun h => ⟨v.castSucc, .inr ⟨v.isLt, hv, h.resolve_left fun h => ?_⟩, rfl⟩, ?_⟩
      · have := near_odd h
        omega
      · rintro ⟨x, h | h, h'⟩
        · omega
        · exact .inr (h' ▸ h.2.2)
    · refine ⟨fun _ => ⟨Fin.last _, .inl rfl, .inl rfl⟩, fun _ => ?_⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact .inl (near_iff.mpr ⟨by omega, .inl ⟨by omega, h⟩⟩)
      · exact .inr (near_iff.mpr ⟨by omega, .inl ⟨by omega, h⟩⟩)

/-! ### Reading a directed path off a Hamiltonian circuit -/

-- Half of the labels are odd and no two even ones are adjacent, so the parities alternate.
private theorem alternate {k m : ℕ} (hm : m = 2 * k) {G : SimpleGraph (Fin m)}
    (hG : ∀ x y, G.Adj x y → 1 ≤ x.val % 2 + y.val % 2) {a : Fin m} {p : G.Walk a a}
    (hp : p.IsHamiltonianCycle) {t : ℕ} (ht : t < m) :
    (p.getVert t).val % 2 + (p.getVert (t + 1)).val % 2 = 1 := by
  have hl : p.length = m := by simpa using hp.length_eq
  let f (t : ℕ) := (p.getVert t).val % 2
  have hle : ∀ t ∈ Finset.range m, 1 ≤ f t + f (t + 1) := fun t ht =>
    hG _ _ (p.adj_getVert_succ (by rwa [hl, ← Finset.mem_range]))
  have hbij : Function.Bijective fun t : Fin m => p.getVert t.val := by
    refine Finite.injective_iff_bijective.mp fun x y h => Fin.ext ?_
    exact hp.isCycle.getVert_injOn' (show x.val ≤ p.length - 1 by omega)
      (show y.val ≤ p.length - 1 by omega) h
  have hodd (k : ℕ) : ∑ x ∈ Finset.range (2 * k), x % 2 = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      omega
  have hs : ∑ t ∈ Finset.range m, f t = k := by
    rw [← Fin.sum_univ_eq_sum_range, hbij.sum_comp fun x : Fin m => x.val % 2,
      Fin.sum_univ_eq_sum_range fun x => x % 2, hm, hodd]
  have hs' : ∑ t ∈ Finset.range m, f (t + 1) = k := by
    have h₁ := Finset.sum_range_succ f m
    have h₂ := Finset.sum_range_succ' f m
    have h₃ : f m = f 0 := by simp [f, ← hl]
    omega
  refine ((Finset.sum_eq_sum_iff_of_le hle).mp ?_ t (Finset.mem_range.mpr ht)).symm
  rw [Finset.sum_add_distrib, hs, hs', Finset.sum_const, Finset.card_range, hm]
  simp [two_mul]

section Circuit

variable {s : ℕ} {a : Fin (size n)} {p : (gadget n A).Walk a a}

private theorem circuit_length (hp : p.IsHamiltonianCycle) : p.length = size n := by
  simpa using hp.length_eq

private theorem circuit_step (hp : p.IsHamiltonianCycle) {t : ℕ} (ht : t < size n) :
    (p.getVert t).val % 2 = 0 ∧ (p.getVert (t + 1)).val % 2 = 1 ∧
        near n A (p.getVert t) (p.getVert (t + 1)) = true ∨
      (p.getVert t).val % 2 = 1 ∧ (p.getVert (t + 1)).val % 2 = 0 ∧
        near n A (p.getVert (t + 1)) (p.getVert t) = true := by
  have h := alternate (k := n * (n + 1)) (by unfold size; ring)
    (fun x y h => by have := (adj_iff.mp h).imp near_odd near_odd; omega) hp ht
  rcases adj_iff.mp (p.adj_getVert_succ (circuit_length hp ▸ ht)) with h' | h' <;>
    have := near_odd h'
  · exact .inl ⟨by omega, this, h'⟩
  · exact .inr ⟨this, by omega, h'⟩

private theorem circuit_inj (hp : p.IsHamiltonianCycle) {t u : ℕ} (ht : t ≤ size n)
    (hu : u ≤ size n) (h : (p.getVert t).val = (p.getVert u).val) :
    t = u ∨ t = 0 ∧ u = size n ∨ t = size n ∧ u = 0 := by
  have hl := circuit_length hp
  by_cases h' : 1 ≤ t ∧ 1 ≤ u
  · exact .inl (hp.isCycle.getVert_injOn (show 1 ≤ t ∧ t ≤ p.length by omega)
      (show 1 ≤ u ∧ u ≤ p.length by omega) (Fin.ext h))
  · by_cases h'' : t < size n ∧ u < size n
    · exact .inl (hp.isCycle.getVert_injOn' (show t ≤ p.length - 1 by omega)
        (show u ≤ p.length - 1 by omega) (Fin.ext h))
    · omega

private theorem circuit_surj (hp : p.IsHamiltonianCycle) {x : ℕ} (hx : x < size n) :
    ∃ t < size n, (p.getVert t).val = x := by
  have hl := circuit_length hp
  obtain ⟨t, ht, ht'⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support ⟨x, hx⟩)
  rcases (hl ▸ ht').lt_or_eq with h | rfl
  · exact ⟨t, h, by rw [ht]⟩
  · refine ⟨0, by omega, ?_⟩
    rw [Walk.getVert_zero, ← p.getVert_length, hl, ht]

-- The only entry or slots next to the link of `j` are the entry and the first slot of `j`.
private theorem circuit_link (hp : p.IsHamiltonianCycle) (ha : a.val = lab n s 0) {j : ℕ}
    (hj : j < n) : ∃ t, t + 1 < size n ∧ (p.getVert (t + 1)).val = lab n j 1 ∧
      ((p.getVert t).val = lab n j 0 ∨ (p.getVert (t + 2)).val = lab n j 0) := by
  have hj1 := lab_spec (n := n) j (p := 1) (by omega)
  have hs0 := lab_spec (n := n) s (p := 0) (by omega)
  have next {x : ℕ} (h : near n A x (lab n j 1) = true) (hx : x % 2 = 0) :
      x = lab n j 0 ∨ x = lab n j 2 := by
    rw [eq_lab (by omega), eq_lab (by omega)]
    have := near_iff.mp h
    rw [hj1.1, hj1.2.1] at this
    omega
  obtain ⟨_ | t, ht, he⟩ := circuit_surj hp (lab_lt hj (show 1 < 2 * n + 2 by omega))
  · rw [Walk.getVert_zero, ha] at he
    rw [he] at hs0
    omega
  refine ⟨t, ht, he, ?_⟩
  have h₁ := circuit_step hp (t := t) (by omega)
  have h₂ := circuit_step hp ht
  rw [he] at h₁ h₂
  have h₁ := next (h₁.resolve_right (by omega)).2.2 (by omega)
  have h₂ := next (h₂.resolve_left (by omega)).2.2 (by omega)
  by_contra! hne
  have h := circuit_inj hp (t := t) (u := t + 2) (by omega) (by omega)
    ((h₁.resolve_left hne.1).trans (h₂.resolve_left hne.2).symm)
  obtain rfl : t = 0 := by omega
  have h := h₁.resolve_left hne.1
  rw [Walk.getVert_zero, ha] at h
  rw [h, (lab_spec j (by omega)).2.1] at hs0
  omega

-- What is known after `t` steps along the circuit, at a label of `i`: the vertices entered so far
-- are `i :: l`, the latest first, and the circuit went from the entry of `i` on to its link.
private structure Reading (p : (gadget n A).Walk a a) (s t i : ℕ) (l : List ℕ) : Prop where
  entered : ∃ u ≤ t, (p.getVert u).val = lab n i 0 ∧ (p.getVert (u + 1)).val = lab n i 1
  nodup : (i :: l).Nodup
  chain : (i :: l).IsChain fun i j => (j, i) ∈ A ∧ i ≠ s
  last : (i :: l).getLast? = some s
  mem j : j ∈ i :: l ↔ ∃ u ≤ t, (p.getVert u).val = lab n j 0

private theorem Reading.stay {t i : ℕ} {l : List ℕ} (h : Reading p s t i l)
    (h0 : pos n (p.getVert (t + 1)) ≠ 0) : Reading p s (t + 1) i l := by
  obtain ⟨u, hu, hu'⟩ := h.entered
  refine ⟨⟨u, by omega, hu'⟩, h.nodup, h.chain, h.last, fun j => (h.mem j).trans
    ⟨fun ⟨u, hu, h⟩ => ⟨u, by omega, h⟩, fun ⟨u, hu, h⟩ => ⟨u, ?_, h⟩⟩⟩
  by_contra hu'
  obtain rfl : u = t + 1 := by omega
  exact h0 ((eq_lab (by omega)).mp h).2

private theorem Reading.enter (hp : p.IsHamiltonianCycle) (ha : a.val = lab n s 0) {t i j : ℕ}
    {l : List ℕ} (h : Reading p s t i l) (ht : t + 1 < size n) (hj : j < n)
    (hx : (p.getVert t).val ≠ lab n j 1) (hy : (p.getVert (t + 1)).val = lab n j 0)
    (harc : (i, j) ∈ A) : Reading p s (t + 1) j (i :: l) := by
  have old {u : ℕ} (hu : u ≤ t) (h' : (p.getVert u).val = lab n j 0) : False := by
    have := circuit_inj hp (t := u) (u := t + 1) (by omega) (by omega) (h'.trans hy.symm)
    omega
  refine ⟨⟨t + 1, le_rfl, hy, ?_⟩, List.nodup_cons.mpr ⟨fun hm => ?_, h.nodup⟩,
    List.isChain_cons_cons.mpr ⟨⟨harc, ?_⟩, h.chain⟩, h.last, fun k => ?_⟩
  · obtain ⟨r, hr, hr1, h' | h'⟩ := circuit_link hp ha hj
    · have := circuit_inj hp (t := r) (u := t + 1) (by omega) (by omega) (h'.trans hy.symm)
      obtain rfl : r = t + 1 := by omega
      exact hr1
    · have := circuit_inj hp (t := r + 2) (u := t + 1) (by omega) (by omega) (h'.trans hy.symm)
      obtain rfl : t = r + 1 := by omega
      exact (hx hr1).elim
  · obtain ⟨u, hu, h'⟩ := (h.mem j).mp hm
    exact old hu h'
  · rintro rfl
    exact old (Nat.zero_le t) (by rw [Walk.getVert_zero, ha])
  · rw [List.mem_cons, h.mem]
    constructor
    · rintro (rfl | ⟨u, hu, h'⟩)
      · exact ⟨t + 1, le_rfl, hy⟩
      · exact ⟨u, by omega, h'⟩
    · rintro ⟨u, hu, h'⟩
      by_cases hu' : u = t + 1
      · subst hu'
        rw [hy, eq_lab (by omega), (lab_spec j (by omega)).1] at h'
        exact .inl h'.1.symm
      · exact .inr ⟨u, by omega, h'⟩

private theorem exists_reading (hp : p.IsHamiltonianCycle) (ha : a.val = lab n s 0)
    (h1 : (p.getVert 1).val = lab n s 1) {t : ℕ} (ht : t < size n) :
    ∃ l, Reading p s t (block n (p.getVert t)) l := by
  have h0 : (p.getVert 0).val = lab n s 0 := by rw [Walk.getVert_zero, ha]
  induction t with
  | zero =>
    have hs := (eq_lab (by omega)).mp h0
    rw [hs.1]
    refine ⟨[], ⟨0, le_rfl, h0, h1⟩, by simp, by simp, rfl, fun j => ?_⟩
    simp only [List.mem_singleton, Nat.le_zero, exists_eq_left]
    rw [eq_lab (by omega), hs.1, hs.2]
    simp [eq_comm]
  | succ t ih =>
    obtain ⟨l, h⟩ := ih (by omega)
    have hlt := block_lt.mpr (p.getVert (t + 1)).isLt
    have hy2 := pos_mod_two (n := n) (p.getVert (t + 1))
    rcases circuit_step hp (t := t) (by omega) with ⟨hx, hy, h'⟩ | ⟨hx, hy, h'⟩
    · obtain ⟨-, ⟨_, _⟩ | ⟨-, ⟨hb, -⟩ | ⟨hx0, hy3, -⟩⟩⟩ := near_iff.mp h'
      · omega
      · exact ⟨l, hb ▸ h.stay (by omega)⟩
      · -- From an entry, the circuit goes on to the link of the same vertex.
        obtain ⟨u, hu, hu0, hu1⟩ := h.entered
        have := circuit_inj hp (t := t) (u := u) (by omega) (by omega)
          (((eq_lab (by omega)).mpr ⟨rfl, hx0⟩).trans hu0.symm)
        obtain rfl : t = u := by omega
        have := ((eq_lab (by omega)).mp hu1).2
        omega
    · obtain ⟨-, ⟨_, _⟩ | ⟨-, ⟨hb, -⟩ | ⟨hy0, hx3, harc⟩⟩⟩ := near_iff.mp h'
      · omega
      · refine ⟨l, hb ▸ h.stay fun h0 => ?_⟩
        obtain ⟨u, hu, hu0, -⟩ := h.entered
        have := circuit_inj hp (t := u) (u := t + 1) (by omega) (by omega)
          (hu0.trans ((eq_lab (by omega)).mpr ⟨hb, h0⟩).symm)
        omega
      · refine ⟨_, h.enter hp ha ht hlt (fun hx => ?_) ((eq_lab (by omega)).mpr ⟨rfl, hy0⟩) harc⟩
        have := ((eq_lab (by omega)).mp hx).2
        omega

end Circuit

private theorem path_of_circuit {s : ℕ} (hs : s < n) (h : (gadget n A).IsHamiltonian) :
    ∃ i l, (i :: l).Nodup ∧ (i :: l).IsChain (fun i j => (j, i) ∈ A ∧ i ≠ s) ∧
      (i :: l).getLast? = some s ∧ (∀ j, j ∈ i :: l ↔ j < n) ∧ (i, s) ∈ A := by
  have hsize := four_le_size (n := n) (by omega)
  have : Nontrivial (Fin (size n)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let a : Fin (size n) := ⟨lab n s 0, lab_lt hs (Nat.succ_pos _)⟩
  -- One of the two directions of the circuit goes from the entry of `s` to its link.
  obtain ⟨p, hp, h1⟩ : ∃ p : (gadget n A).Walk a a, p.IsHamiltonianCycle ∧
      (p.getVert 1).val = lab n s 1 := by
    obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle a
    have hl := circuit_length hp
    obtain ⟨t, ht, h1, h | h⟩ := circuit_link hp rfl hs
    · have := circuit_inj hp (t := t) (u := 0) (by omega) (by omega)
        (by rw [h, Walk.getVert_zero])
      obtain rfl : t = 0 := by omega
      exact ⟨p, hp, h1⟩
    · have := circuit_inj hp (t := t + 2) (u := 0) (by omega) (by omega)
        (by rw [h, Walk.getVert_zero])
      exact ⟨p.reverse, Walk.isHamiltonianCycle_reverse.mpr hp, by
        rwa [Walk.getVert_reverse, show p.length - 1 = t + 1 by omega]⟩
  have hl := circuit_length hp
  obtain ⟨l, h⟩ := exists_reading hp rfl h1 (t := size n - 1) (by omega)
  refine ⟨_, l, h.nodup, h.chain, h.last, fun j => (h.mem j).trans ⟨?_, fun hj => ?_⟩, ?_⟩
  · rintro ⟨u, -, h⟩
    rw [← (lab_spec j (Nat.succ_pos _)).1, ← h]
    exact block_lt.mpr (p.getVert u).isLt
  · obtain ⟨u, hu, h⟩ := circuit_surj hp (lab_lt hj (Nat.succ_pos _))
    exact ⟨u, by omega, h⟩
  · -- The last step of the circuit goes back to the entry of `s`.
    have hstep := circuit_step hp (t := size n - 1) (by omega)
    have hend : (p.getVert (size n - 1 + 1)).val = lab n s 0 := by
      rw [show size n - 1 + 1 = p.length by omega, Walk.getVert_length]
    have hs0 := lab_spec (n := n) s (p := 0) (Nat.succ_pos _)
    rw [hend] at hstep
    obtain ⟨-, ⟨_, _⟩ | ⟨-, ⟨hb, hq⟩ | ⟨-, -, harc⟩⟩⟩ :=
      near_iff.mp (hstep.resolve_left (by omega)).2.2
    · omega
    · have := circuit_inj hp (t := size n - 1) (u := 1) (by omega) (by omega) (by
        rw [h1, eq_lab (by omega)]
        omega)
      omega
    · rwa [hs0.1] at harc

/-! ### Following a directed path by a Hamiltonian circuit -/

private theorem hamiltonian_of_seq {m : ℕ} (hm : 3 ≤ m) {G : SimpleGraph (Fin m)} (f : ℕ → Fin m)
    (hf : ∀ t < m, ∀ u < m, f t = f u → t = u) (h0 : f m = f 0)
    (ha : ∀ t < m, G.Adj (f t) (f (t + 1))) : G.IsHamiltonian := by
  have hc : ((List.range m).map f).IsChain G.Adj := by
    rw [List.isChain_map, List.isChain_range]
    exact fun t ht => ha t (by omega)
  have hne : (List.range m).map f ≠ [] := by simp; omega
  have hp : (Walk.ofSupport _ hne hc).IsHamiltonian := by
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq, Walk.isPath_def, Walk.support_ofSupport]
    refine ⟨List.nodup_range.map_on fun t ht u hu h => ?_, by simp⟩
    exact hf t (List.mem_range.mp ht) u (List.mem_range.mp hu) h
  refine hp.isHamiltonian_of_adj ?_ (by simp; omega)
  have := ha (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega, h0] at this
  simpa using this.symm

-- The order in which the labels of a vertex are visited when the next vertex is `j`: the exit to
-- `j` changes places with the last exit.
private def order (n j p : ℕ) : ℕ := Equiv.swap (2 * j + 3) (2 * n + 1) p

private theorem order_spec {j p : ℕ} (hj : j < n) (hp : p < 2 * n + 2) :
    order n j p < 2 * n + 2 ∧ (p % 2 = 0 → order n j p = p) ∧
      (p % 2 = 1 → order n j p % 2 = 1 ∧ (p = 1 ↔ order n j p = 1)) := by
  unfold order
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem near_inside {i p q : ℕ} (hp : p < 2 * n + 2) (hq : q < 2 * n + 2)
    (hp2 : p % 2 = 0) (hq2 : q % 2 = 1) (h : p = 2 ∨ (p = 0 ↔ q = 1)) :
    near n A (lab n i p) (lab n i q) = true := by
  obtain ⟨hb, hx, h2⟩ := lab_spec i hp
  obtain ⟨hb', hy, h2'⟩ := lab_spec i hq
  rw [near_iff, hb, hb', hx, hy, h2, h2']
  exact ⟨hq2, .inr ⟨hp2, .inl ⟨rfl, h⟩⟩⟩

private theorem near_exit {i j : ℕ} (hj : j < n) (h : (i, j) ∈ A) :
    near n A (lab n j 0) (lab n i (2 * j + 3)) = true := by
  obtain ⟨hb, hx, h2⟩ := lab_spec (n := n) j (p := 0) (by omega)
  obtain ⟨hb', hy, h2'⟩ := lab_spec (n := n) i (p := 2 * j + 3) (by omega)
  rw [near_iff, hb, hb', hx, hy, h2, h2']
  exact ⟨by omega, .inr ⟨rfl, .inr ⟨rfl, rfl, h⟩⟩⟩

private theorem circuit_of_cycle (hn : 0 < n) (c : ℕ → ℕ) (hc : ∀ k, c k < n)
    (hinj : ∀ k < n, ∀ l < n, c k = c l → k = l) (h0 : c n = c 0)
    (harc : ∀ k < n, (c k, c (k + 1)) ∈ A) : (gadget n A).IsHamiltonian := by
  let q (t : ℕ) := order n (c (block n t + 1)) (pos n t)
  have hq (t : ℕ) : q t < 2 * n + 2 := (order_spec (hc _) (pos_lt t)).1
  have hself (t : ℕ) : t = lab n (block n t) (pos n t) := (eq_lab (pos_lt t)).mpr ⟨rfl, rfl⟩
  refine hamiltonian_of_seq (by have := four_le_size hn; omega)
    (fun t => ⟨lab n (c (block n t)) (q t), lab_lt (hc _) (hq t)⟩) (fun t ht u hu h => ?_) ?_
    fun t ht => ?_
  · have h := (eq_lab (hq u)).mp (congrArg Fin.val h)
    dsimp only at h
    rw [(lab_spec _ (hq t)).1, (lab_spec _ (hq t)).2.1] at h
    have hb : block n t = block n u := hinj _ (block_lt.mpr ht) _ (block_lt.mpr hu) h.1
    have hp : pos n t = pos n u := by
      simpa only [q, order, hb, EmbeddingLike.apply_eq_iff_eq] using h.2
    rw [hself t, hself u, hb, hp]
  · obtain ⟨h₁, h₂⟩ := (eq_size (n := n)).mp rfl
    obtain ⟨h₃, h₄⟩ := (eq_lab (n := n) (x := 0) (i := 0) (p := 0) (by omega)).mp (by simp [lab])
    have h (k : ℕ) : order n (c k) 0 = 0 := (order_spec (hc k) (Nat.succ_pos _)).2.1 rfl
    simp only [q, h₁, h₂, h₃, h₄, h, h0]
  · rw [adj_iff]
    dsimp only
    have hp := pos_lt (n := n) t
    by_cases hlast : pos n t + 1 < 2 * n + 2
    · -- The next label belongs to the same vertex.
      obtain ⟨hb', hp'⟩ : block n (t + 1) = block n t ∧ pos n (t + 1) = pos n t + 1 := by
        refine (eq_lab hlast).mp ?_
        have := hself t
        unfold lab at *
        omega
      simp only [q, hb', hp']
      have h := order_spec (hc (block n t + 1)) hp
      have h' := order_spec (hc (block n t + 1)) hlast
      rcases Nat.mod_two_eq_zero_or_one (pos n t) with h2 | h2
      · exact .inl (near_inside h.1 h'.1 (by omega) (by omega) (by omega))
      · exact .inr (near_inside h'.1 h.1 (by omega) (by omega) (by omega))
    · -- The last label is the exit to the next vertex.
      have hp : pos n t = 2 * n + 1 := by omega
      obtain ⟨hb', hp'⟩ : block n (t + 1) = block n t + 1 ∧ pos n (t + 1) = 0 := by
        refine (eq_lab (Nat.succ_pos _)).mp ?_
        have := hself t
        unfold lab at *
        rw [Nat.succ_mul]
        omega
      simp only [q, hb', hp', hp, (order_spec (hc _) (Nat.succ_pos _)).2.1]
      rw [order, Equiv.swap_apply_right]
      exact .inr (near_exit (hc _) (harc _ (block_lt.mpr ht)))

/-! ### Closing the directed path

A Hamiltonian path from `s` to `t` becomes a circuit when `t → s` is the only arc into `s`. -/

private def close (s t : ℕ) (es : Edges) : Edges :=
  (t, s) :: es.flatMap fun e => if e.2 = s then [] else [e]

private theorem mem_close {s t i j : ℕ} {es : Edges} :
    (i, j) ∈ close s t es ↔ i = t ∧ j = s ∨ (i, j) ∈ es ∧ j ≠ s := by
  simp only [close, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, Prod.exists]
  refine or_congr_right ⟨?_, fun ⟨h, hj⟩ => ⟨i, j, h, by simp [hj]⟩⟩
  rintro ⟨a, b, h, h'⟩
  split_ifs at h' with hb
  · simp at h'
  · obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by simpa using h'
    exact ⟨h, hb⟩

private theorem hamiltonian_iff {s t : ℕ} {es : Edges} (hs : s < n) :
    (∃ p, IsHamPath n es s t p) ↔ (gadget n (close s t es)).IsHamiltonian := by
  constructor
  · rintro ⟨p, hd, hl, hb, hh, ht, hc⟩
    have hlt (k : ℕ) : k % n < p.length := by
      rw [hl]
      exact Nat.mod_lt k (by omega)
    obtain ⟨_, hfirst⟩ : ∃ h, p[0]'h = s := by
      simpa [List.head?_eq_getElem?, List.getElem?_eq_some_iff] using hh
    obtain ⟨_, hlast⟩ : ∃ h, p[p.length - 1]'h = t := by
      simpa [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] using ht
    refine circuit_of_cycle (by omega) (fun k => p[k % n]'(hlt k))
      (fun k => hb _ (List.getElem_mem _)) (fun k hk l hl h => ?_) (by simp)
      fun k hk => mem_close.mpr ?_
    · rwa [hd.getElem_inj_iff, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h
    · rcases (show k + 1 < n ∨ k + 1 = n by omega) with hk' | hk'
      · simp only [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk']
        refine .inr ⟨(List.isChain_iff_getElem.mp hc k (by omega)).1, fun h => ?_⟩
        have := hd.getElem_inj_iff.mp (h.trans hfirst.symm)
        omega
      · obtain rfl : k = p.length - 1 := by omega
        simp only [hk', Nat.mod_self, Nat.mod_eq_of_lt hk, hfirst, hlast, and_self, true_or]
  · intro h
    obtain ⟨i, l, hd, hch, hlast, hmem, harc⟩ := path_of_circuit hs h
    have hi : i = t := (mem_close.mp harc).elim And.left fun h => (h.2 rfl).elim
    refine ⟨(i :: l).reverse, List.nodup_reverse.mpr hd, ?_, fun v hv =>
      (hmem v).mp (List.mem_reverse.mp hv), by rw [List.head?_reverse, hlast],
      by rw [List.getLast?_reverse, List.head?_cons, hi], ?_⟩
    · rw [List.length_reverse, ((List.perm_ext_iff_of_nodup hd List.nodup_range).mpr
        fun j => (hmem j).trans List.mem_range.symm).length_eq, List.length_range]
    · rw [List.isChain_reverse]
      refine hch.imp_of_mem_imp fun u v hu hv h => ⟨?_, (hmem v).mp hv, (hmem u).mp hu⟩
      exact ((mem_close.mp h.1).resolve_left fun h' => h.2 h'.2).1

/-! ### Computing the graph in polynomial time -/

section Computation

variable {α : Type} [MetaMathlibExt.BitstringEncoding α]

private theorem poly_double_add {f : α → ℕ} (hf : PolyRaw f) (k : ℕ) :
    PolyRaw fun a => 2 * f a + k :=
  ((((PolyRaw.const 2).pair hf).comp BinaryNatArith.natMul_raw).pair (PolyRaw.const k)).comp
    BinaryNatArith.natAdd_raw

private theorem poly_near {m x y : α → ℕ} {l : α → Edges} (hm : PolyRaw m) (hl : PolyRaw l)
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw fun a => near (m a) (l a) (x a) (y a) := by
  have hb {z : α → ℕ} (hz : PolyRaw z) : PolyRaw fun a => block (m a) (z a) :=
    (hz.pair (poly_double_add hm 2)).comp BinaryNatArith.natDiv_raw
  have hp {z : α → ℕ} (hz : PolyRaw z) : PolyRaw fun a => pos (m a) (z a) :=
    (hz.pair (poly_double_add hm 2)).comp BinaryNatArith.natMod_raw
  have h2 {z : α → ℕ} (hz : PolyRaw z) (k : ℕ) : PolyRaw fun a => decide (z a % 2 = k) :=
    .decide_eq ((hz.pair (.const 2)).comp BinaryNatArith.natMod_raw) (.const k)
  have arc := PolyRaw.any_comp (p := fun a e => decide (e.1 = block (m a) (y a)) &&
    decide (e.2 = block (m a) (x a))) hl
    (.boolOp and (.decide_eq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp (hb hy)))
      (.decide_eq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp (hb hx))))
  exact .boolOp and (h2 hy 1) (.boolOp or
    (.boolOp and (h2 hx 1) ((hx.pair hy).comp PolyRaw.natLt))
    (.boolOp and (h2 hx 0) (.boolOp or
      (.boolOp and (.decide_eq (hb hx) (hb hy)) (.boolOp or (.decide_eq (hp hx) (.const 2))
        (.boolOp (· == ·) (.decide_eq (hp hx) (.const 0)) (.decide_eq (hp hy) (.const 1)))))
      (.boolOp and (.decide_eq (hp hx) (.const 0)) (.boolOp and
        (.decide_eq (hp hy) (poly_double_add (hb hx) 3)) arc)))))

private theorem poly_close {s t : α → ℕ} {l : α → Edges} (hs : PolyRaw s) (ht : PolyRaw t)
    (hl : PolyRaw l) : PolyRaw fun a => close (s a) (t a) (l a) :=
  (ht.pair hs).cons ((PolyRaw.listFlatMap
    (f := fun a e => if decide (e.2 = s a) then [] else [e]) hl
    (.ite (.decide_eq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp hs))
      PolyRaw.nil PolyRaw.snd.singleton)).congr fun a => by simp only [decide_eq_true_eq])

private theorem poly_instanceOf {m : α → ℕ} {l : α → Edges} (hm : PolyRaw m) (hl : PolyRaw l)
    (hr : PolyRaw fun a => List.range (size (m a))) : PolyRaw fun a => instanceOf (m a) (l a) := by
  refine ((hm.pair (poly_double_add hm 2)).comp BinaryNatArith.natMul_raw).pair ?_
  refine (PolyRaw.listFlatMap (f := fun a u => (List.range (size (m a))).flatMap fun v =>
    if near (m a) (l a) u v then [(u, v)] else []) hr
      (PolyRaw.listFlatMap (f := fun (a : α × ℕ) v =>
        if near (m a.1) (l a.1) a.2 v then [(a.2, v)] else []) (PolyRaw.fst.comp hr)
          (.ite (poly_near ((PolyRaw.fst.comp PolyRaw.fst).comp hm)
            ((PolyRaw.fst.comp PolyRaw.fst).comp hl) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)
            ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).singleton PolyRaw.nil))).congr
    fun a => ?_
  refine .trans (congrArg (List.flatMap · _) (funext fun u => ?_)) (List.filter_flatMap ..).symm
  induction List.range (size (m a)) with
  | nil => rfl
  | cons v vs ih => cases h : near (m a) (l a) u v <;> simp [h, ih]

end Computation

/-! ### From the unary encoding of the directed graph

`Path.encodeP s t n es` lists `s`, `t`, `n` and the ends of the arcs in unary, each number as so
many ones and a zero. Replacing every one by a one and a zero gives the encoding of a tuple of lists
of empty lists, on which the closure lemmas of `PolyRaw` compute the graph. -/

-- The encoding of `m` empty lists is `m` zeros.
private abbrev Unary := List (List Bool)
private def unary (m : ℕ) : Unary := List.replicate m []

private abbrev Input := Unary × Unary × Unary × List Unary

private def spread : List Bool → List Bool :=
  StreamScan.scan (fun (_ : Unit) b => ((), if b then [true, false] else [false])) (fun _ => []) ()

private theorem spread_unary (m : ℕ) (r : List Bool) :
    spread (List.replicate m true ++ false :: r) = delimit (bitEncode (unary m)) ++ spread r := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (true :: false :: ·) ih

private theorem spread_encodeP (s t m : ℕ) (es : Edges) :
    spread (Path.encodeP s t m es) = bitEncode
      ((unary s, unary t, unary m, es.flatMap fun e => [unary e.1, unary e.2]) : Input) := by
  have h : spread (edgeBits es) = bitEncode (es.flatMap fun e => [unary e.1, unary e.2]) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [HamVerify.edgeBits_cons, spread_unary, spread_unary, ih]
      rfl
  rw [Path.encodeP, encodeE_eq, spread_unary, spread_unary, spread_unary, h]
  rfl

-- Read the arcs `(u₀, v₀), (u₁, v₁), …` back from the flat list `u₀, v₀, u₁, v₁, …`.
private def pairs (l : List Unary) : Edges :=
  (l.zip l.tail).zipIdx.flatMap fun e =>
    if e.2 % 2 = 0 then [(e.1.1.length, e.1.2.length)] else []

private theorem pairs_flat (es : Edges) :
    pairs (es.flatMap fun e => [unary e.1, unary e.2]) = es := by
  suffices h : ∀ k, k % 2 = 0 → ((((es.flatMap fun e => [unary e.1, unary e.2]).zip
      (es.flatMap fun e => [unary e.1, unary e.2]).tail).zipIdx k).flatMap fun e =>
        if e.2 % 2 = 0 then [(e.1.1.length, e.1.2.length)] else []) = es from h 0 rfl
  induction es with
  | nil => simp
  | cons e es ih =>
    intro k hk
    have ih := ih (k + 1 + 1) (by omega)
    cases es with
    | nil => simp [unary, hk]
    | cons e' es =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.tail_cons,
        List.zip_cons_cons, List.zipIdx_cons] at ih ⊢
      rw [ih]
      simp [unary, hk, show (k + 1) % 2 = 1 by omega]

private theorem poly_pairs : PolyRaw pairs := by
  have tail : PolyRaw (List.tail : List Unary → List Unary) :=
    ⟨afterFrame, polyAfterFrame, fun l => by
      cases l <;> simp [PolyRaw.encode_nil, PolyRaw.encode_cons]⟩
  have arc : PolyRaw fun q : List Unary × (Unary × Unary) × ℕ =>
      (q.2.1.1.length, q.2.1.2.length) :=
    (((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.fst).comp PolyRaw.length).pair
      (((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.length)
  exact (PolyRaw.listFlatMapIdx (f := fun (_ : List Unary) (e : (Unary × Unary) × ℕ) =>
    if decide (e.2 % 2 = 0) then [(e.1.1.length, e.1.2.length)] else [])
      ((PolyRaw.id.pair tail).comp PolyRaw.zip)
      (.ite (.decide_eq (((PolyRaw.snd.comp PolyRaw.snd).pair (.const 2)).comp
        BinaryNatArith.natMod_raw) (.const 0)) arc.singleton PolyRaw.nil)).congr fun l => by
          simp only [decide_eq_true_eq, pairs]

-- The labels are the positions in a list of `size m` elements, for `m` in unary.
private theorem poly_labels : PolyRaw fun u : Unary => List.range (size u.length) := by
  refine ((PolyRaw.listFlatMap (f := fun (u : Unary) (_ : List Bool) => u ++ u ++ [[], []])
    PolyRaw.id ((PolyRaw.fst.append PolyRaw.fst).append (.const [[], []]))).comp
      PolyRaw.rangeLength).congr fun u => ?_
  simp [size, List.length_flatMap, two_mul, Nat.add_assoc]

private def build (x : Input) : HamiltonianCycleUndirectedInstance :=
  instanceOf x.2.2.1.length (close x.1.length x.2.1.length (pairs x.2.2.2))

private theorem poly_build : PolyRaw build := by
  have hu : PolyRaw fun x : Input => x.2.2.1 := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  exact poly_instanceOf (hu.comp PolyRaw.length) (poly_close (PolyRaw.fst.comp PolyRaw.length)
    ((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length)
    (((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd).comp poly_pairs)) (hu.comp poly_labels)

private theorem correct {s : ℕ} (hs : s < n) (t : ℕ) (es : Edges) :
    hamPathDec (Path.encodeP s t n es) =
      undirectedPathGraphHamiltonianCircuitDec (bitEncode (instanceOf n (close s t es))) := by
  have hn : 0 < n := by omega
  have h3 : 3 ≤ size n := by
    have := four_le_size hn
    omega
  rw [Bool.eq_iff_iff, hamPathDec_encodeP, undirectedPathGraphHamiltonianCircuitDec,
    bitDecode_bitEncode, hamiltonian_iff hs]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨wellFormed hn, isUndirectedPathGraph⟩, h3, h⟩, fun h => h.2.2⟩

/-- **SAT reduces to HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Bertossi and Bonuccelli
(1986). -/
public theorem satDec_polyManyOneRed_undirectedPathGraphHamiltonianCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec undirectedPathGraphHamiltonianCircuitDec := by
  obtain ⟨F, hF, hbuild⟩ := poly_build
  refine ⟨F ∘ spread ∘ reduceHam, (isPolyTime_reduceHam.comp (StreamScan.polyScan _ _ _)).comp hF,
    fun x => ?_⟩
  obtain ⟨s, t, n, es, hs, hx⟩ : ∃ s t n es, s < n ∧ reduceHam x = Path.encodeP s t n es := by
    unfold reduceHam
    split
    · exact ⟨_, _, _, _, Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)), rfl⟩
    · exact ⟨0, 0, 2, [], by decide, rfl⟩
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, Function.comp_apply, hx, correct hs,
    spread_encodeP, hbuild]
  simp only [build, pairs_flat]
  simp only [unary, List.length_replicate]

end MetaMathlibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuit
