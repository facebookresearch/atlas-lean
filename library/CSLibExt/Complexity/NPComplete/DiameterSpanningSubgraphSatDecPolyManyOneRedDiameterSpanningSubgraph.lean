/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DiameterSpanningSubgraphDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionHardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# SAT reduces to DIAMETER SPANNING SUBGRAPH

`satDec_polyManyOneRed_diameterSpanningSubgraph`: a polynomial-time many-one reduction from SAT
to DIAMETER SPANNING SUBGRAPH.

SAT reduces to the binary PARTITION problem (`Partition.partition_npComplete`). A PARTITION
instance `a₀, …, a_{m-1}` with total `S` becomes a chain of `m` triangles on the vertices
`0, …, 2m`. Triangle `i` has the edges
* `{2i, 2i + 1}` of weight `1` and length `0`,
* `{2i + 1, 2i + 2}` of weight `1` and length `4aᵢ`, and
* the shortcut `{2i, 2i + 2}` of weight `4aᵢ + 1` and length `0`,

with the budget `B = 2m + 2S + 1` and the diameter bound `K = 2S + 1`. A feasible, hence
connected, spanning subgraph keeps at least `2m` edges, and each shortcut costs `4aᵢ` more but
saves the distance `4aᵢ` between the ends of the chain. The budget makes the items of the shortcuts
sum to at most `S / 2`, and the diameter bound makes them sum to at least `S / 2`, so they form a
partition. Undecodable bit strings are sent to a malformed instance with zero budget.

The instance is emitted from the PARTITION-to-SUBSET-SUM map of the library with bounded loops
over unary counters.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DiameterSpanningSubgraph

section Helpers

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Partition

private abbrev Edge := ℕ × ℕ × ℕ × ℕ
private abbrev Inst := DiameterSpanningSubgraphInstance

private def block (k a : ℕ) : List Edge :=
  [(k, k + 1, 1, 0), (k + 1, k + 2, 1, 4 * a), (k, k + 2, 4 * a + 1, 0)]

private def chain (k : ℕ) : List ℕ → List Edge
  | [] => []
  | a :: l => block k a ++ chain (k + 2) l

private def graph (l : List ℕ) : Inst :=
  (2 * l.length + 1, chain 0 l, 2 * l.length + 2 * l.sum + 1, 2 * l.sum + 1)

private theorem bounds (k : ℕ) (l : List ℕ) :
    ∀ e ∈ chain k l, k ≤ e.1 ∧ e.1 < e.2.1 ∧ e.2.1 ≤ k + 2 * l.length ∧ 0 < e.2.2.1 := by
  induction l generalizing k with
  | nil => simp [chain]
  | cons a l ih =>
    intro e he
    simp only [chain, block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [List.length_cons]
    rcases he with (rfl | rfl | rfl) | h
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · have := ih (k + 2) e h
      omega

private theorem distinct (k : ℕ) (l : List ℕ) : (endpoints (chain k l)).Nodup := by
  induction l generalizing k with
  | nil => simp [endpoints, chain]
  | cons a l ih =>
    have h (x y : ℕ) (hx : x < k + 2) : (x, y) ∉ endpoints (chain (k + 2) l) := by
      intro hm
      obtain ⟨e, he, eq⟩ := List.mem_map.mp hm
      have := bounds _ _ e he
      simp only [Prod.mk.injEq] at eq
      omega
    change ((k, k + 1) :: (k + 1, k + 2) :: (k, k + 2) :: endpoints (chain (k + 2) l)).Nodup
    simp [ih, h k (k + 1) (by omega), h k (k + 2) (by omega), h (k + 1) (k + 2) (by omega)]

private theorem valid (l : List ℕ) : WellFormed (graph l) := by
  refine ⟨⟨distinct 0 l, ?_⟩, fun e he => (bounds 0 l e he).2.2.2,
    Nat.succ_pos _, Nat.succ_pos _⟩
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  have := bounds 0 l e he
  dsimp [graph]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro hm
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp hm
  have := bounds 0 l d hd
  simp only [Prod.mk.injEq] at eq
  omega

private theorem length_of_mem {i : Inst} (hi : WellFormed i) {u v : Fin i.1} {w d : ℕ}
    (he : (u.val, v.val, w, d) ∈ i.2.1) : edgeLength i s(u, v) = d := by
  let P := fun e : Edge => decide (s(u.val, v.val) = s(e.1, e.2.1))
  change ((i.2.1.find? P).map fun e => e.2.2.2).getD 0 = d
  have hs : (i.2.1.find? P).isSome := List.find?_isSome.mpr ⟨_, he, by simp [P]⟩
  obtain ⟨e, hf⟩ := Option.isSome_iff_exists.mp hs
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [P, decide_eq_true_eq, Sym2.eq_iff] at hp
  rcases hp with ⟨h, g⟩ | ⟨h, g⟩
  · have eq := List.inj_on_of_nodup_map hi.1.1 he hm (Prod.ext h g)
    rw [hf, ← eq]
    rfl
  · have hr := (hi.1.2 _ (List.mem_map_of_mem (f := fun e : Edge => (e.1, e.2.1)) he)).2.2.2
    exact (hr (List.mem_map.mpr ⟨e, hm, Prod.ext g.symm h.symm⟩)).elim

private def cost (es : List Edge) := (es.map fun e => e.2.2.1).sum

private theorem baseCost (es : List Edge) (h : ∀ e ∈ es, 0 < e.2.2.1) :
    es.length ≤ cost es := by
  induction es with
  | nil => simp [cost]
  | cons e es ih =>
    have := h e (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [cost, List.length_cons, List.map_cons, List.sum_cons] at *
    omega

private theorem extra {es : List Edge} {k a : ℕ} (hs : es.Sublist (block k a))
    (hm : (k, k + 2, 4 * a + 1, 0) ∈ es) : es.length + 4 * a ≤ cost es := by
  have hp (e : Edge) (he : e ∈ es) : 0 < e.2.2.1 := by
    have := hs.subset he
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> simp
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
  have h₁ := baseCost p (fun e he => hp e (by simp [he]))
  have h₂ := baseCost q (fun e he => hp e (by simp [he]))
  simp only [cost, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    List.length_append, List.length_cons] at *
  omega

-- A potential records the cumulative distance of the triangles without shortcuts.
private theorem potential (k : ℕ) (l : List ℕ) (es : List Edge) (hs : es.Sublist (chain k l)) :
    ∃ r : List ℕ, r.Sublist l ∧ es.length + 4 * r.sum ≤ cost es ∧
      ∃ f : ℕ → ℕ, (∀ x ≤ k, f x = 0) ∧
        (∀ x ≥ k + 2 * l.length, f x + 4 * r.sum = 4 * l.sum) ∧
        ∀ e ∈ es, f e.1 ≤ f e.2.1 ∧ f e.2.1 ≤ f e.1 + e.2.2.2 := by
  induction l generalizing k es with
  | nil =>
    rw [chain, List.sublist_nil] at hs
    subst es
    exact ⟨[], .slnil, le_rfl, fun _ => 0, by simp, by simp, by simp⟩
  | cons a l ih =>
    rw [chain] at hs
    obtain ⟨b, t, rfl, hb, ht⟩ := List.sublist_append_iff.mp hs
    obtain ⟨r, hr, hc, f, hz, he, hl⟩ := ih (k + 2) t ht
    have hcost : cost (b ++ t) = cost b + cost t := by simp [cost]
    have aux (d : ℕ) (hd : d ≤ 4 * a) (h : (k, k + 2, 4 * a + 1, 0) ∈ b → d = 0) :
        ∀ e ∈ b ++ t, let g := fun x => if x < k + 2 then 0 else d + f x
                      g e.1 ≤ g e.2.1 ∧ g e.2.1 ≤ g e.1 + e.2.2.2 := by
      intro e hm
      rcases List.mem_append.mp hm with hm | hm
      · have hh := hb.subset hm
        simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl
        · simp
        · simp [hz _ le_rfl, hd]
        · simp [hz _ le_rfl, h hm]
      · have hx := bounds _ _ _ (ht.subset hm)
        have := hl e hm
        simp only [ite_eq_right (show ¬e.1 < k + 2 by omega),
          ite_eq_right (show ¬e.2.1 < k + 2 by omega)]
        omega
    rw [List.length_append, hcost]
    by_cases hm : (k, k + 2, 4 * a + 1, 0) ∈ b
    · have := extra hb hm
      refine ⟨a :: r, hr.cons_cons a, by simp only [List.sum_cons]; omega,
        (fun x => if x < k + 2 then 0 else 0 + f x), ?_, ?_, aux 0 (by omega) (fun _ => rfl)⟩
      · intro x hx; simp [show x < k + 2 by omega]
      · intro x hx
        simp only [List.length_cons] at hx
        have := he x (by omega)
        simp only [ite_eq_right (show ¬x < k + 2 by omega), List.sum_cons]
        omega
    · have := baseCost b (fun e h => (bounds k (a::l) e
        (by rw [chain]; exact List.mem_append_left _ (hb.subset h))).2.2.2)
      refine ⟨r, hr.cons a, by omega,
        (fun x => if x < k + 2 then 0 else 4 * a + f x), ?_, ?_,
        aux (4 * a) le_rfl (fun h => (hm h).elim)⟩
      · intro x hx; simp [show x < k + 2 by omega]
      · intro x hx
        simp only [List.length_cons] at hx
        have := he x (by omega)
        simp only [ite_eq_right (show ¬x < k + 2 by omega), List.sum_cons]
        omega

private theorem adj_mem {i : Inst} {es : List Edge} {u v : Fin i.1}
    (h : (spanning i es).Adj u v) :
    (∃ w d, (u.val, v.val, w, d) ∈ es) ∨ ∃ w d, (v.val, u.val, w, d) ∈ es := by
  rcases h.2 with h | h
  · obtain ⟨⟨x, y, w, d⟩, hm, eq⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at eq
    exact Or.inl ⟨w, d, by simpa [← eq.1, ← eq.2] using hm⟩
  · obtain ⟨⟨x, y, w, d⟩, hm, eq⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at eq
    exact Or.inr ⟨w, d, by simpa [← eq.1, ← eq.2] using hm⟩

private theorem lower {i : Inst} (hi : WellFormed i) {es : List Edge} (hs : es.Sublist i.2.1)
    (f : ℕ → ℕ) (hl : ∀ e ∈ es, f e.1 ≤ f e.2.1 ∧ f e.2.1 ≤ f e.1 + e.2.2.2)
    {u v : Fin i.1} (p : (spanning i es).Walk u v) :
    f v.val ≤ f u.val + walkLength i p := by
  induction p with
  | nil => simp [walkLength]
  | @cons u v z h p ih =>
    have he : f v.val ≤ f u.val + edgeLength i s(u, v) := by
      rcases adj_mem h with ⟨w, d, hm⟩ | ⟨w, d, hm⟩
      · rw [length_of_mem hi (hs.subset hm)]
        exact (hl _ hm).2
      · exact le_trans (hl _ hm).1 (Nat.le_add_right _ _)
    simp only [walkLength, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons] at *
    omega

private theorem count {i : Inst} {es : List Edge} (hc : (spanning i es).Connected) :
    i.1 ≤ es.length + 1 := by
  classical
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  let g := fun p : ℕ × ℕ => s((⟨p.1 % i.1, Nat.mod_lt _ (by
    obtain ⟨v⟩ := hc.nonempty; exact Nat.zero_lt_of_lt v.isLt)⟩ : Fin i.1),
    (⟨p.2 % i.1, Nat.mod_lt _ (by
      obtain ⟨v⟩ := hc.nonempty; exact Nat.zero_lt_of_lt v.isLt)⟩ : Fin i.1))
  have sub : (spanning i es).edgeSet ⊆ ↑((endpoints es).map g).toFinset := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      change (spanning i es).Adj u v at he
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      rcases he.2 with hm | hm
      · exact ⟨_, hm, by simp [g, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt]⟩
      · exact ⟨_, hm, by simp [g, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt, Sym2.eq_swap]⟩
  have hb := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset] at hb
  have ht := ((endpoints es).map g).toFinset_card_le
  simp only [List.length_map, endpoints] at ht hb
  omega

private theorem recover (l : List ℕ) (h : DiameterSpanningSubgraphFeasible (graph l)) :
    PartitionFeasible l := by
  obtain ⟨es, hs, hc, hw⟩ := h
  let u : Fin (graph l).1 := ⟨0, Nat.succ_pos _⟩
  let v : Fin (graph l).1 := ⟨2 * l.length, Nat.lt_succ_self _⟩
  have : Nonempty (Fin (graph l).1) := ⟨u⟩
  have hn := count (i := graph l) (es := es)
    ⟨fun x y => ⟨(hw x y).choose⟩⟩
  obtain ⟨r, hr, hm, f, hz, he, hl⟩ := potential 0 l es hs
  obtain ⟨p, hp⟩ := hw u v
  have hd := lower (valid l) hs f hl p
  rw [hz u.val le_rfl] at hd
  have := he v.val (by simp [v])
  change cost es ≤ 2 * l.length + 2 * l.sum + 1 at hc
  change 2 * l.length + 1 ≤ _ at hn
  change _ ≤ 2 * l.sum + 1 at hp
  exact ⟨r, hr, by omega⟩


private def near (i : Inst) (es : List Edge) (x y d : ℕ) : Prop :=
  ∀ u v : Fin i.1, u.val = x → v.val = y →
    ∃ p : (spanning i es).Walk u v, walkLength i p ≤ d

private theorem stay {i : Inst} {es : List Edge} {x d : ℕ} : near i es x x d := by
  intro u v hu hv
  obtain rfl := Fin.ext (hu.trans hv.symm)
  exact ⟨.nil, by simp [walkLength]⟩

private theorem flipNear {i : Inst} {es : List Edge} {x y d : ℕ} (h : near i es x y d) :
    near i es y x d := by
  intro u v hu hv
  obtain ⟨p, hp⟩ := h v u hv hu
  exact ⟨p.reverse, by simpa [walkLength] using hp⟩

private theorem joinNear {i : Inst} {es : List Edge} {x y z a b d : ℕ}
    (hy : y < i.1) (h : near i es x y a) (g : near i es y z b) (hd : a + b ≤ d) :
    near i es x z d := by
  intro u v hu hv
  obtain ⟨p, hp⟩ := h u ⟨y, hy⟩ hu rfl
  obtain ⟨q, hq⟩ := g ⟨y, hy⟩ v rfl hv
  refine ⟨p.append q, ?_⟩
  simp only [walkLength, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at *
  omega

private theorem oneNear {i : Inst} (hi : WellFormed i) {es : List Edge}
    (hs : es.Sublist i.2.1) {x y w d : ℕ} (h : (x, y, w, d) ∈ es) : near i es x y d := by
  intro u v hu hv
  subst x y
  have hm : (u.val, v.val) ∈ endpoints es :=
    List.mem_map.mpr ⟨_, h, rfl⟩
  have ne := (hi.1.2 _ ((hs.map (fun e : Edge => (e.1, e.2.1))).subset hm)).2.2.1
  have ha : (spanning i es).Adj u v := ⟨fun e => ne (congrArg Fin.val e), Or.inl hm⟩
  exact ⟨.cons ha .nil, by simp [walkLength, length_of_mem hi (hs.subset h)]⟩

private def covers (k n d : ℕ) (b : List Edge) : Prop :=
  ∀ (i : Inst) (es : List Edge), WellFormed i → es.Sublist i.2.1 → b ⊆ es →
    k + 2*n < i.1 → ∀ x y, k ≤ x → x ≤ y → y ≤ k + 2*n → near i es x y d

private theorem extend {k n d w a j : ℕ} {b : List Edge}
    (h : covers (k + 2) n d b) (hj : j = k ∨ j = k + 1) :
    covers k (n + 1) (a + d) ((k, k + 1, 1, 0) :: (j, k + 2, w, a) :: b) := by
  intro i es hi hs hb hn x y hx hxy hy
  have h₁ := oneNear hi hs (hb (List.mem_cons_self ..))
  have h₂ := oneNear hi hs (hb (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have small (u v : ℕ) (hu : k ≤ u) (hu' : u ≤ k + 1) (hv : k ≤ v) (hv' : v ≤ k + 1) :
      near i es u v 0 := by
    rcases show u = k ∨ u = k + 1 by omega with rfl | rfl
    · rcases show v = u ∨ v = u + 1 by omega with rfl | rfl
      · exact stay
      · exact h₁
    · rcases show v = k ∨ v = k + 1 by omega with rfl | rfl
      · exact flipNear h₁
      · exact stay
  have tail := h i es hi hs (fun e he => hb (by simp [he])) (by omega)
  by_cases hxl : k + 2 ≤ x
  · intro u v hu hv
    obtain ⟨p, hp⟩ := tail x y hxl hxy (by omega) u v hu hv
    exact ⟨p, by omega⟩
  by_cases hyl : k + 2 ≤ y
  · exact joinNear (by omega) (small x j hx (by omega) (by omega) (by omega))
      (joinNear (by omega) h₂ (tail _ y le_rfl hyl (by omega)) le_rfl) (by omega)
  · intro u v hu hv
    obtain ⟨p, hp⟩ := small x y hx (by omega) (by omega) (by omega) u v hu hv
    exact ⟨p, by omega⟩

private theorem chooseEdges {l r : List ℕ} (hr : r.Sublist l) (k : ℕ) :
    ∃ b : List Edge, b.Sublist (chain k l) ∧ cost b = 2 * l.length + 4 * r.sum ∧
      ∃ d, d + 4 * r.sum = 4 * l.sum ∧ covers k l.length d b := by
  induction hr generalizing k with
  | slnil =>
    refine ⟨[], .slnil, rfl, 0, rfl, ?_⟩
    intro i es _ _ _ _ x y hx hxy hy
    simp only [List.length_nil] at hy
    obtain rfl : x = y := by omega
    exact stay
  | cons a _ ih =>
    obtain ⟨b, hb, hc, d, hd, ht⟩ := ih (k + 2)
    refine ⟨_, ((hb.cons (k, k + 2, 4 * a+1, 0)).cons_cons
      (k + 1, k + 2, 1, 4 * a)).cons_cons (k, k + 1, 1, 0), ?_, 4 * a+d, ?_, extend ht (Or.inr rfl)⟩
    · simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at hc ⊢
      omega
    · simp only [List.sum_cons]; omega
  | cons_cons a _ ih =>
    obtain ⟨b, hb, hc, d, hd, ht⟩ := ih (k + 2)
    refine ⟨_, ((hb.cons_cons (k, k + 2, 4 * a+1, 0)).cons
      (k + 1, k + 2, 1, 4 * a)).cons_cons (k, k + 1, 1, 0), ?_, 0 + d, ?_, extend ht (Or.inl rfl)⟩
    · simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at hc ⊢
      omega
    · simp only [List.sum_cons]; omega

private theorem build (l : List ℕ) (h : PartitionFeasible l) :
    DiameterSpanningSubgraphFeasible (graph l) := by
  obtain ⟨r, hr, he⟩ := h
  obtain ⟨b, hb, hc, d, hd, ht⟩ := chooseEdges hr 0
  refine ⟨b, hb, show cost b ≤ 2 * l.length + 2*l.sum + 1 by omega, ?_⟩
  have H := ht (graph l) b (valid l) hb (by exact fun _ h => h) (by simp [graph])
  intro u v
  have hu : u.val < 2 * l.length + 1 := u.isLt
  have hv : v.val < 2 * l.length + 1 := v.isLt
  have hh : near (graph l) b u.val v.val d := by
    rcases le_total u.val v.val with h | h
    · exact H _ _ (by omega) h (by omega)
    · exact flipNear (H _ _ (by omega) h (by omega))
  obtain ⟨p, hp⟩ := hh u v rfl rfl
  exact ⟨p, show walkLength (graph l) p ≤ 2 * l.sum + 1 by omega⟩


/-! ### Emitting the target instance -/

open Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    output ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [output, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

private theorem polyNumber : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private def total (x : Bits) := firstFrame (reduceFromSubsetSum (delimit [] ++ x))

private theorem polyTotal : IsPolyTime total :=
  ((polyAppend (polyConst _) polyId).comp
    HardnessMachine.isPolyTime_reduceFromSubsetSum).comp polyFirstFrame

private theorem total_spec (l : List ℕ) : total (bitEncode l) = bitEncode l.sum := by
  have hd : SSVerify.decodeSS (delimit [] ++ bitEncode l) = some (l, 0) := by
    apply SSVerify.decodeSS_eq_some.mpr
    change encodeSS l 0 = delimit [] ++ ((l.map bitEncode).map delimit).flatten
    simp [encodeSS, List.flatMap_def, List.map_map, Function.comp_def,
      BinaryNatEncoding.bitEncode_nat, show Computability.encodeNat 0 = [] from rfl]
  unfold total reduceFromSubsetSum
  rw [hd]
  change firstFrame (delimit (bitEncode l.sum) ++ bitEncode (0 :: l)) = _
  rw [firstFrame_delimit]


-- The encoding of an edge `(a, b, c, d)` from the payloads of its four numbers.
private def edgeEnc (a b c d : Bits) : Bits := delimit a ++ (delimit b ++ (delimit c ++ d))

-- Doubling a binary payload.
private def dbl (p : Bits) : Bits := if p.isEmpty then [] else false :: p

-- The payload of the doubled item with a unary index, read from the item frames.
private def weightAt (s : Bits) : Bits := frameAt (bitEncode (firstFrame s).length) (afterFrame s)

-- The vertex `2i + |c|` for the unary index `i`.
private def num (c s : Bits) : Bits := bitEncode (firstFrame s ++ firstFrame s ++ c).length

-- The three edges of the triangle of the item with a unary index.
private def itemEmit (s : Bits) : Bits :=
  delimit (edgeEnc (num [] s) (num [true] s) (bitEncode (1 : ℕ)) (bitEncode (0 : ℕ))) ++
    (delimit (edgeEnc (num [true] s) (num [true, true] s) (bitEncode (1 : ℕ)) (dbl (weightAt s))) ++
      delimit (edgeEnc (num [] s) (num [true, true] s) (true :: weightAt s) (bitEncode (0 : ℕ))))

private def oneEmit (_ : Bits) : Bits := delimit (bitEncode (1 : ℕ))

private def emitInst (y : Bits) : Bits :=
  delimit (bitEncode (frameMarks (afterFrame y) ++ frameMarks (afterFrame y) ++ [true]).length) ++
    (delimit (collect itemEmit (frameMarks (afterFrame y)).length (afterFrame y)) ++
      (delimit (true :: total (collect oneEmit (frameMarks (afterFrame y)).length (afterFrame y) ++
          delimit (firstFrame y))) ++
        (true :: firstFrame y)))

private theorem polyNum (c : Bits) : IsPolyTime (num c) :=
  (polyAppend (polyAppend polyFirstFrame polyFirstFrame) (polyConst c)).comp polyNumber

private theorem polyItemEmit : IsPolyTime itemEmit := by
  have hw : IsPolyTime weightAt := polyFrameAt (polyFirstFrame.comp polyNumber) polyAfterFrame
  have hd : IsPolyTime dbl :=
    polyIte polyIsEmpty (polyConst []) (polyAppend (polyConst [false]) polyId)
  have h1 := (polyPack (polyNum []) (polyPack (polyNum [true])
    (polyPack (polyConst (bitEncode (1 : ℕ))) (polyConst (bitEncode (0 : ℕ)))))).comp polyDelimit
  have h2 := (polyPack (polyNum [true]) (polyPack (polyNum [true, true])
    (polyPack (polyConst (bitEncode (1 : ℕ))) (hw.comp hd)))).comp polyDelimit
  have h3 := (polyPack (polyNum []) (polyPack (polyNum [true, true])
    (polyPack (polyAppend (polyConst [true]) hw) (polyConst (bitEncode (0 : ℕ)))))).comp polyDelimit
  exact polyAppend h1 (polyAppend h2 h3)

private theorem polyEmit : IsPolyTime emitInst := by
  have hmarks : IsPolyTime frameMarks := polyScan _ _ _
  have hm := polyAfterFrame.comp hmarks
  have hN : IsPolyTime fun y : Bits =>
      bitEncode (frameMarks (afterFrame y) ++ frameMarks (afterFrame y) ++ [true]).length :=
    (polyAppend (polyAppend hm hm) (polyConst _)).comp polyNumber
  have hI : IsPolyTime fun y =>
      collect itemEmit (frameMarks (afterFrame y)).length (afterFrame y) := by
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hm polyAfterFrame).comp (polyCollect polyItemEmit)
  have h1 : IsPolyTime oneEmit := polyConst _
  have hO : IsPolyTime fun y =>
      collect oneEmit (frameMarks (afterFrame y)).length (afterFrame y) := by
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hm polyAfterFrame).comp (polyCollect h1)
  have hB : IsPolyTime fun y => true :: total (collect oneEmit (frameMarks (afterFrame y)).length
      (afterFrame y) ++ delimit (firstFrame y)) :=
    polyAppend (polyConst [true]) ((polyAppend hO (polyFirstFrame.comp polyDelimit)).comp polyTotal)
  have hK : IsPolyTime fun y : Bits => true :: firstFrame y :=
    polyAppend (polyConst [true]) polyFirstFrame
  exact polyPack hN (polyPack hI (polyPack hB hK))

private theorem encode_list_eq {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap fun a => delimit (bitEncode a) := by
  change ((l.map bitEncode).map delimit).flatten = _
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]

private theorem bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

private theorem bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private theorem bitEncode_append {α : Type} [BitstringEncoding α] (l r : List α) :
    bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
  rw [encode_list_eq, encode_list_eq, encode_list_eq, List.flatMap_append]

private theorem bitEncode_edge (a b c d : ℕ) :
    bitEncode ((a, b, c, d) : Edge) =
      edgeEnc (bitEncode a) (bitEncode b) (bitEncode c) (bitEncode d) := rfl

private theorem bitEncode_inst (N : ℕ) (E : List Edge) (B K : ℕ) :
    bitEncode ((N, E, B, K) : Inst) =
      delimit (bitEncode N) ++ (delimit (bitEncode E) ++ (delimit (bitEncode B) ++ bitEncode K)) :=
  rfl

private theorem chain_eq (k : ℕ) (l : List ℕ) : bitEncode (chain k l) =
    (List.range l.length).flatMap fun i => bitEncode (block (k + 2 * i) (l.getD i 0)) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [chain, bitEncode_append, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.add_zero,
      show ∀ i, k + 2 * (i + 1) = k + 2 + 2 * i from fun i => by ring]

private theorem getD_double (as : List ℕ) (i : ℕ) :
    ((as.map (· * 2)).map encodeNat).getD i [] = encodeNat (2 * as.getD i 0) := by
  induction as generalizing i with
  | nil => simp only [List.map_nil, List.getD_nil]; rfl
  | cons a as ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero, Nat.mul_comm]
    | succ i => simp only [List.map_cons, List.getD_cons_succ, ih]

private def items (as : List ℕ) : Bits := (((as.map (· * 2)).map encodeNat).map delimit).flatten

private theorem weightAt_eq (as : List ℕ) (i : ℕ) :
    weightAt (delimit (unary i) ++ items as) = encodeNat (2 * as.getD i 0) := by
  simp only [weightAt, items, firstFrame_delimit, afterFrame_delimit, unary, List.length_replicate,
    frameAt, undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
    getD_double]

private theorem num_eq (as : List ℕ) (i : ℕ) (c : Bits) :
    num c (delimit (unary i) ++ items as) = bitEncode (2 * i + c.length) := by
  simp only [num, firstFrame_delimit, unary, List.length_append, List.length_replicate]
  congr 1
  omega

private theorem dbl_eq (a : ℕ) : dbl (encodeNat (2 * a)) = encodeNat (4 * a) := by
  by_cases ha : a = 0
  · subst ha
    rfl
  · rw [show 4 * a = 2 * (2 * a) by ring, Emit3.encodeNat_bit0 (2 * a) (by omega),
      Emit3.encodeNat_bit0 a (by omega)]
    rfl

private theorem bit1_eq (a : ℕ) : true :: encodeNat (2 * a) = encodeNat (4 * a + 1) := by
  rw [show 4 * a + 1 = 2 * (2 * a) + 1 by ring, Emit3.encodeNat_bit1]

private theorem itemEmit_eq (as : List ℕ) (i : ℕ) :
    itemEmit (delimit (unary i) ++ items as) = bitEncode (block (2 * i) (as.getD i 0)) := by
  rw [itemEmit, num_eq, num_eq, num_eq, weightAt_eq, dbl_eq, bit1_eq, block, bitEncode_cons,
    bitEncode_cons, bitEncode_cons, bitEncode_nil, List.append_nil, bitEncode_edge, bitEncode_edge,
    bitEncode_edge]
  simp only [List.length_nil, List.length_cons, BinaryNatEncoding.bitEncode_nat, Nat.add_zero,
    Nat.zero_add, Nat.reduceAdd]

private theorem collect_item (as : List ℕ) :
    collect itemEmit as.length (items as) = bitEncode (chain 0 as) := by
  rw [collect, chain_eq]
  simp only [itemEmit_eq, Nat.zero_add]

private theorem collect_one (m : ℕ) (x : Bits) :
    collect oneEmit m x = bitEncode (List.replicate m (1 : ℕ)) := by
  rw [collect, encode_list_eq]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ', List.flatMap_append]
    rfl

private theorem emit_eq (as : List ℕ) :
    emitInst (delimit (encodeNat as.sum) ++ items as) = bitEncode (graph as) := by
  have hm : frameMarks (items as) = List.replicate as.length true := by
    rw [items, frameMarks_frames, List.length_map, List.length_map]
  have hN : (List.replicate as.length true ++ List.replicate as.length true ++ [true]).length =
      2 * as.length + 1 := by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hL : bitEncode (List.replicate as.length (1 : ℕ)) ++ delimit (encodeNat as.sum) =
      bitEncode (List.replicate as.length (1 : ℕ) ++ [as.sum]) := by
    rw [bitEncode_append, bitEncode_cons, bitEncode_nil, List.append_nil,
      BinaryNatEncoding.bitEncode_nat]
  have hS : (List.replicate as.length (1 : ℕ) ++ [as.sum]).sum = as.length + as.sum := by
    simp
  have hB : true :: encodeNat (as.length + as.sum) =
      bitEncode (2 * as.length + 2 * as.sum + 1) := by
    rw [BinaryNatEncoding.bitEncode_nat, show 2 * as.length + 2 * as.sum + 1 =
      2 * (as.length + as.sum) + 1 by ring, Emit3.encodeNat_bit1]
  have hK : true :: encodeNat as.sum = bitEncode (2 * as.sum + 1) := by
    rw [BinaryNatEncoding.bitEncode_nat, Emit3.encodeNat_bit1]
  simp only [emitInst, firstFrame_delimit, afterFrame_delimit, hm, hN, List.length_replicate,
    collect_item, collect_one, hL, total_spec, hS, BinaryNatEncoding.bitEncode_nat]
  rw [hB, hK, graph, bitEncode_inst]
  simp only [BinaryNatEncoding.bitEncode_nat]

/-! ### The reduction -/

-- A zero budget: a malformed instance.
private def noInstance : Inst := (0, [], 0, 0)

private def reduce (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then emitInst (Partition.reduceToSubsetSum x)
  else bitEncode noInstance

private theorem polyReduce : IsPolyTime reduce := by
  have hd : IsPolyTime fun s : Bits => (bitDecode (α := List ℕ) s).isSome :=
    polyDecodable_list polyDecodable_nat _ polyId
  exact polyIte hd (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyEmit)
    (polyConst _)

private theorem reduce_correct (x : Bits) :
    Partition.partitionDec x = diameterSpanningSubgraphDec (reduce x) := by
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    simp only [reduce, hd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hp : Partition.partitionDec x = false := by simp [Partition.partitionDec, hd]
    rw [hp, eq_comm, Bool.eq_false_iff, ne_eq]
    simp only [diameterSpanningSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
    rintro ⟨⟨-, -, h, -⟩, -⟩
    exact Nat.lt_irrefl 0 h
  | some as =>
    have hr : Partition.reduceToSubsetSum x = delimit (encodeNat as.sum) ++ items as := by
      simp only [Partition.reduceToSubsetSum, hd, encodeSS, items]
      rw [List.map_map, ← List.flatMap_def]
      rfl
    simp only [reduce, hd, Option.isSome_some, ↓reduceIte, hr, emit_eq]
    rw [Bool.eq_iff_iff]
    simp only [Partition.partitionDec, hd, diameterSpanningSubgraphDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    exact ⟨fun h => ⟨valid as, build as h⟩, fun h => recover as h.2⟩

end Helpers

/-- **SAT reduces to DIAMETER SPANNING SUBGRAPH.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM DIAMETER SPANNING SUBGRAPH;
Plesník (1981). -/
public theorem satDec_polyManyOneRed_diameterSpanningSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec diameterSpanningSubgraphDec
    := Cslib.Complexity.PolyManyOneRed.trans
      (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
      ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.DiameterSpanningSubgraph
