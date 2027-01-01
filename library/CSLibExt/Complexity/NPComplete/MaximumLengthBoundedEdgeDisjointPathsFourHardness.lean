/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Karp.TokThen
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.QMA.EnergyTest.PolyTimeKit
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKDefs

/-!
# SAT reduces to MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS with `K = 4`

The reduction is derived here directly from arbitrary CNF formulas, without a bound on the
number of occurrences of a variable. Every vertex other than `s` and `t` is
adjacent to at most one of them, and `J` is the number of neighbours of `s`, which equals the
number of neighbours of `t`; so a family of `J` edge-disjoint paths of at most `4` edges uses
every edge at `s` and at `t` once, and each path is `s, a, (m), c, t` with at most two edges
between the neighbour `a` of `s` and the neighbour `c` of `t`.

* Literal positions `p < M` list the literal occurrences of `φ` in order; position `p` holds
  literal `(v', b)` of clause `c`.
* For each variable `v` occurring in `φ` and each position `p`: neighbours `u v p h` of `s` and
  `w v p h` of `t` (`h : Bool`). The options form one cycle of length `4 M`: slot `(p, h)` is
  reached by the left option from `u v p h` and by the right option from `u v p true`
  (`h = false`) or `u v (p + 1 mod M) false` (`h = true`). An option is a path of length 2
  through a private vertex, except for the tip below. The perfect matchings of the cycle are
  all-left (`v` true) and all-right (`v` false).
* Tip of position `p` with literal `(v, false)`: the left option of slot `(p, false)`; with
  `(v, true)`: the right option of slot `(p, true)`. The tip goes through a neighbour `r p` of
  `s` instead of a private vertex; `r p` is also joined to the clause vertex `cq c` through the
  tip's `w` (in a tiling, this route is available exactly when the literal is true), and to
  its own neighbour `z p` of `t` through a private vertex `xz p`.
* Clause `c`: neighbours `cp c` of `s` (joined to every `z p` of the clause) and `cq c` of `t`.
* An extra pair `a0 - c0` keeps `J` positive.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), p. 217, problem [ND41] MAXIMUM
LENGTH-BOUNDED DISJOINT PATHS, comment: the edge-disjoint version is "open for `K = 4`";
A. Bley and J. Neto, "Approximability of 3- and 4-hop bounded disjoint paths problems",
Integer Programming and Combinatorial Optimization (IPCO 2010), Lecture Notes in Computer
Science 6080, Springer (2010), 205-218, doi:10.1007/978-3-642-13036-6_16, Theorem 3 and its
proof (a reduction from MAX-k-SAT(3) in which a truth assignment satisfying `r` clauses
corresponds to `6|I| + r` edge-disjoint 4-bounded paths, and conversely);
C. A. Tovey, "A simplified NP-complete satisfiability problem", Discrete Applied
Mathematics 8 (1984), 85-89, doi:10.1016/0166-218X(84)90081-7 (satisfiability with each
variable occurring at most three times is NP-complete).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour

open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths
open Cslib.Logic.LegacyPL

/-- Vertex labels of the construction. -/
private inductive Vx
  | s | t | a0 | c0
  | u (v p : ℕ) (h : Bool) | w (v p : ℕ) (h : Bool)
  | xL (v p : ℕ) (h : Bool) | xR (v p : ℕ) (h : Bool)
  | r (p : ℕ) | z (p : ℕ) | xz (p : ℕ) | cp (c : ℕ) | cq (c : ℕ)

/-- Payload of a slot label. -/
private def slot (v p : ℕ) (h : Bool) : ℕ := Nat.pair v (2 * p + h.toNat)

/-- An injective numbering of the labels: a tag below `13` plus `13` times a payload. -/
private def lab : Vx → ℕ
  | .s => 0 | .t => 1 | .a0 => 2 | .c0 => 3
  | .u v p h => 4 + 13 * slot v p h
  | .w v p h => 5 + 13 * slot v p h
  | .xL v p h => 6 + 13 * slot v p h
  | .xR v p h => 7 + 13 * slot v p h
  | .r p => 8 + 13 * p
  | .z p => 9 + 13 * p
  | .xz p => 10 + 13 * p
  | .cp c => 11 + 13 * c
  | .cq c => 12 + 13 * c

/-- The literal occurrences of `φ` in order, each with the index of its clause. -/
private def occs (φ : CNF) : List (ℕ × ℕ × Bool) :=
  (List.range φ.length).flatMap fun c => (φ.getD c []).map fun l => (c, l.1, l.2)

/-- The variables occurring in `φ`, without repetition. -/
private def vars (φ : CNF) : List ℕ := ((occs φ).map fun o => o.2.1).dedup

/-- The next position on the cycle. -/
private def nxt (φ : CNF) (p : ℕ) : ℕ := (p + 1) % (occs φ).length

/-- An option through the private vertex `x`. -/
private def viaX (a x c : Vx) : List (Vx × Vx) := [(a, x), (x, c)]

/-- The tip of position `p` (clause `c`): the option from `a` to `c'` through `r p`, the clause
link from `r p` through `c'` to `cq c`, and the idle route of `r p` to `z p`. -/
private def tip (p c : ℕ) (a c' : Vx) : List (Vx × Vx) :=
  [(a, .r p), (.r p, c'), (c', .cq c), (.r p, .xz p), (.xz p, .z p)]

/-- The edges of variable `v` at position `p`. -/
private def slotEdges (φ : CNF) (v p : ℕ) : List (Vx × Vx) :=
  let o := (occs φ).getD p (0, 0, false)
  [(.s, .u v p false), (.s, .u v p true), (.w v p false, .t), (.w v p true, .t)] ++
  (if o.2.1 = v ∧ o.2.2 = false then tip p o.1 (.u v p false) (.w v p false)
    else viaX (.u v p false) (.xL v p false) (.w v p false)) ++
  viaX (.u v p true) (.xR v p false) (.w v p false) ++
  viaX (.u v p true) (.xL v p true) (.w v p true) ++
  (if o.2.1 = v ∧ o.2.2 = true then tip p o.1 (.u v (nxt φ p) false) (.w v p true)
    else viaX (.u v (nxt φ p) false) (.xR v p true) (.w v p true))

/-- All labelled edges. -/
private def edgesV (φ : CNF) : List (Vx × Vx) :=
  [(.s, .a0), (.a0, .c0), (.c0, .t)] ++
  ((vars φ).flatMap fun v => (List.range (occs φ).length).flatMap fun p => slotEdges φ v p) ++
  ((List.range (occs φ).length).flatMap fun p =>
    [(.s, .r p), (.z p, .t), (.cp ((occs φ).getD p (0, 0, false)).1, .z p)]) ++
  ((List.range φ.length).flatMap fun c => [(.s, .cp c), (.cq c, .t)])

/-- The instance: `n` above every label, the numbered edges, `s = 0`, `t = 1`, and `J` the
number of neighbours of `s`. -/
private def build (φ : CNF) : FixedBoundInstance :=
  let es := (edgesV φ).map fun e => (lab e.1, lab e.2)
  ((es.map fun e => max e.1 e.2).foldr max 0 + 1, es, 0, 1,
    1 + 2 * (vars φ).length * (occs φ).length + (occs φ).length + φ.length)

/-- A fixed malformed instance (`s = t`). -/
private def noInstance : FixedBoundInstance := (0, [], 0, 0, 1)

/-- The reduction on bit strings. -/
private def reduce (x : List Bool) : List Bool :=
  match Cslib.CookLevin.decodeCNF x with
  | some φ => MetaMathlibExt.BitstringEncoding.bitEncode (build φ)
  | none => MetaMathlibExt.BitstringEncoding.bitEncode noInstance

/-! ## Simplicity and size of the numbered graph -/

private abbrev E (φ : CNF) (a b : Vx) := (a, b) ∈ edgesV φ
private abbrev Pos (φ : CNF) := Fin (occs φ).length
private abbrev Cl (φ : CNF) := Fin φ.length
private abbrev Var (φ : CNF) := ↥(vars φ).toFinset
private abbrev Cell (φ : CNF) := Var φ × Pos φ × Bool
private abbrev Ix (φ : CNF) := Unit ⊕ Cell φ ⊕ Pos φ ⊕ Cl φ
private abbrev N (φ : CNF) := (build φ).1
private abbrev J (φ : CNF) := (build φ).2.2.2.2

private def src {φ : CNF} : Ix φ → Vx
  | .inl _ => .a0
  | .inr (.inl (v, p, h)) => .u v p h
  | .inr (.inr (.inl p)) => .r p
  | .inr (.inr (.inr c)) => .cp c

private def dst {φ : CNF} : Ix φ → Vx
  | .inl _ => .c0
  | .inr (.inl (v, p, h)) => .w v p h
  | .inr (.inr (.inl p)) => .z p
  | .inr (.inr (.inr c)) => .cq c

private theorem slot_eq {v p v' p' : ℕ} {b b' : Bool} :
    slot v p b = slot v' p' b' ↔ v = v' ∧ p = p' ∧ b = b' := by
  unfold slot
  rw [Nat.pair_eq_pair]
  cases b <;> cases b' <;> simp <;> omega

private theorem lab_inj : Function.Injective lab := by
  intro a b h
  cases a <;> cases b <;> simp only [lab] at h <;> try first | rfl | omega
  all_goals
    simp only [Nat.add_right_inj, Nat.mul_right_inj (by decide : (13 : ℕ) ≠ 0), slot_eq] at h
    simp [h]

private def owner (φ : CNF) : Vx × Vx → ℕ × ℕ × ℕ
  | (.s, .u v p _) | (.w v p _, .t) | (.w v p _, .cq _) | (.r _, .w v p _)
  | (_, .xL v p _) | (_, .xR v p _) | (.xL v p _, _) | (.xR v p _, _) => (1, v, p)
  | (.u v _ _, .r p) => (1, v, p)
  | (.r p, .xz _) | (.xz p, _) => (1, ((occs φ).getD p (0, 0, false)).2.1, p)
  | (.s, .r p) | (.z p, .t) | (.cp _, .z p) => (2, p, 0)
  | (.s, .cp c) | (.cq c, .t) => (3, c, 0)
  | _ => (0, 0, 0)

private theorem slot_block (φ : CNF) (v p : ℕ) :
    (slotEdges φ v p).Nodup ∧ ∀ e ∈ slotEdges φ v p, owner φ e = (1, v, p) := by
  unfold slotEdges
  dsimp only
  split_ifs with h h' h''
  · exact absurd (h.2.symm.trans h'.2) (by decide)
  · simpa [tip, viaX, owner] using h.1
  · simpa [tip, viaX, owner] using h''.1
  · simp [viaX, owner]

private theorem nodup_blocks {α β : Type} {l : List α} {f : α → List β} (hl : l.Nodup)
    (key : β → α) (ok : ∀ i, (f i).Nodup ∧ ∀ e ∈ f i, key e = i) : (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨fun i _ => (ok i).1, hl.imp fun {i j} hij e hi hj =>
    hij (((ok i).2 e hi).symm.trans ((ok j).2 e hj))⟩

private theorem edges_nodup (φ : CNF) : (edgesV φ).Nodup := by
  let rows := fun v => (List.range (occs φ).length).flatMap (slotEdges φ v)
  have row (v : ℕ) : (rows v).Nodup ∧ ∀ e ∈ rows v, (owner φ e).2.1 = v := by
    refine ⟨nodup_blocks List.nodup_range (fun e => (owner φ e).2.2) (fun p =>
      ⟨(slot_block φ v p).1, fun e he => by rw [(slot_block φ v p).2 e he]⟩), ?_⟩
    intro e he
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp he
    rw [(slot_block φ v p).2 e hp]
  have tag (e) (he : e ∈ (vars φ).flatMap rows) : (owner φ e).1 = 1 := by
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp he
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hv
    rw [(slot_block φ v p).2 e hp]
  let ps : ℕ → List (Vx × Vx) := fun p =>
    [(.s, .r p), (.z p, .t), (.cp ((occs φ).getD p (0, 0, false)).1, .z p)]
  let cs : ℕ → List (Vx × Vx) := fun c => [(.s, .cp c), (.cq c, .t)]
  have ptag (e) (he : e ∈ (List.range (occs φ).length).flatMap ps) : (owner φ e).1 = 2 := by
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp he
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  have ctag (e) (he : e ∈ (List.range φ.length).flatMap cs) : (owner φ e).1 = 3 := by
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp he
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  have base (e) (he : e ∈ [(Vx.s, Vx.a0), (.a0, .c0), (.c0, .t)]) : (owner φ e).1 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> rfl
  unfold edgesV
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append (by simp)
    (nodup_blocks (List.nodup_dedup _) (fun e => (owner φ e).2.1) row) ?_)
    (nodup_blocks List.nodup_range (fun e => (owner φ e).2.1) (by simp [owner])) ?_)
    (nodup_blocks List.nodup_range (fun e => (owner φ e).2.1) (by simp [owner])) ?_
  · intro e he he'
    exact absurd ((base e he).symm.trans (tag e he')) (by decide)
  · intro e he he'
    have h := ptag e he'
    rcases List.mem_append.mp he with h₁ | h₁
    · rw [base e h₁] at h; contradiction
    · rw [tag e h₁] at h; contradiction
  · intro e he he'
    have h := ctag e he'
    rw [List.mem_append, List.mem_append] at he
    rcases he with (h₁ | h₁) | h₁
    · rw [base e h₁] at h; contradiction
    · rw [tag e h₁] at h; contradiction
    · rw [ptag e h₁] at h; contradiction

private def layer : Vx → ℕ
  | .s => 0
  | .a0 | .cp _ | .u .. => 1
  | .r _ | .xL .. | .xR .. => 2
  | .w .. | .xz _ => 3
  | .c0 | .cq _ | .z _ => 4
  | .t => 5

private theorem slot_rising (φ : CNF) (v p : ℕ) :
    ∀ e ∈ slotEdges φ v p, layer e.1 < layer e.2 := by
  unfold slotEdges
  dsimp only
  split_ifs <;> simp [tip, viaX, layer]

private theorem rising {φ : CNF} {a b : Vx} (he : E φ a b) : layer a < layer b := by
  have hh : ∀ e ∈ edgesV φ, layer e.1 < layer e.2 := by
    simp only [edgesV, List.forall_mem_append, List.forall_mem_flatMap]
    exact ⟨⟨⟨by simp [layer], fun v _ p _ => slot_rising φ v p⟩,
      fun p _ => by simp [layer]⟩, fun c _ => by simp [layer]⟩
  exact hh _ he

private theorem bounds {φ : CNF} {a b : Vx} (he : E φ a b) : lab a < N φ ∧ lab b < N φ := by
  have aux : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih x h)
  have h : max (lab a) (lab b) ≤ N φ - 1 := by
    unfold N build
    simp only [Nat.add_sub_cancel]
    apply aux
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨(a, b), he, rfl⟩, rfl⟩
  have hp : 0 < N φ := Nat.zero_lt_succ _
  exact ⟨by omega, by omega⟩

private theorem card_ix (φ : CNF) : Fintype.card (Ix φ) = J φ := by
  have h : (vars φ).Nodup := List.nodup_dedup _
  have hv : Fintype.card (Var φ) = (vars φ).length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup h)
  simp only [Ix, Cell, Pos, Cl, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_bool, Fintype.card_fin, hv, J, build]
  ac_rfl

private theorem src_inj (φ : CNF) : Function.Injective (@src φ) := by
  rintro (_ | ⟨v, p, b⟩ | p | c) (_ | ⟨v', p', b'⟩ | p' | c') <;>
    simp [src, Fin.val_inj]

private theorem slot_mem {φ : CNF} (v : Var φ) (p : Pos φ) {e : Vx × Vx}
    (he : e ∈ slotEdges φ v p) : e ∈ edgesV φ := by
  exact List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_right _ <|
    List.mem_flatMap.mpr ⟨v, List.mem_toFinset.mp v.property,
      List.mem_flatMap.mpr ⟨p, List.mem_range.mpr p.isLt, he⟩⟩

private theorem src_mem {φ : CNF} (i : Ix φ) : E φ .s (src i) := by
  rcases i with _ | ⟨v, p, b⟩ | p | c
  · simp [E, edgesV, src]
  · apply slot_mem v p
    cases b <;> simp [slotEdges, src]
  · exact List.mem_append_left _ <| List.mem_append_right _ <|
      List.mem_flatMap.mpr ⟨p, List.mem_range.mpr p.isLt, by simp [src]⟩
  · exact List.mem_append_right _ <|
      List.mem_flatMap.mpr ⟨c, List.mem_range.mpr c.isLt, by simp [src]⟩

private theorem four_le (φ : CNF) : 4 ≤ N φ :=
  (bounds (φ := φ) (a := .a0) (b := .c0) (by simp [E, edgesV])).2

private theorem count_le (φ : CNF) : J φ ≤ N φ := by
  let f : Ix φ → Fin (N φ) := fun i => ⟨lab (src i), (bounds (src_mem i)).2⟩
  have hf : Function.Injective f := fun _ _ h => src_inj φ (lab_inj (congrArg Fin.val h))
  simpa only [card_ix, Fintype.card_fin] using Fintype.card_le_of_injective f hf

private theorem wellFormed_build (φ : CNF) : WellFormed (withBound (build φ) 4) := by
  have hn := four_le φ
  have hj : 0 < J φ := by rw [← card_ix]; exact Fintype.card_pos
  refine ⟨⟨?_, ?_⟩, lt_of_lt_of_le (by decide : 0 < 4) hn,
    lt_of_lt_of_le (by decide : 1 < 4) hn, Nat.zero_ne_one, hj, count_le φ, Nat.zero_lt_succ _, hn⟩
  · exact (edges_nodup φ).map (f := Prod.map lab lab) (Function.Injective.prodMap lab_inj lab_inj)
  · change ∀ e ∈ (edgesV φ).map (Prod.map lab lab), _
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp he
    have hr := rising hab
    refine ⟨(bounds hab).1, (bounds hab).2, fun h => hr.ne (congrArg layer (lab_inj h)), ?_⟩
    change (lab b, lab a) ∉ (edgesV φ).map (Prod.map lab lab)
    intro h
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := List.mem_map.mp h
    have he : (c, d) = (b, a) := Function.Injective.prodMap lab_inj lab_inj heq
    rw [he] at hcd
    exact hr.not_ge (rising hcd).le

/-! ## From an assignment to disjoint paths -/

private abbrev occ {φ : CNF} (p : Pos φ) := (occs φ).getD p.val (0, 0, false)
private abbrev G (φ : CNF) := Graph (withBound (build φ) 4)
private abbrev S (φ : CNF) : Fin (N φ) := ⟨0, lt_of_lt_of_le (by decide : 0 < 4) (four_le φ)⟩
private abbrev T (φ : CNF) : Fin (N φ) := ⟨1, lt_of_lt_of_le (by decide : 1 < 4) (four_le φ)⟩
private abbrev Path (φ : CNF) := (G φ).Path (S φ) (T φ)

private def turn {φ : CNF} (p : Pos φ) : Pos φ :=
  ⟨nxt φ p, Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩

private def step {φ : CNF} : Cell φ → Cell φ
  | (v, p, false) => (v, p, true)
  | (v, p, true) => (v, turn p, false)

private theorem occ_spec {φ : CNF} (p : Pos φ) :
    (occ p).1 < φ.length ∧ (occ p).2 ∈ φ.getD (occ p).1 [] ∧ (occ p).2.1 ∈ vars φ := by
  have hm : occ p ∈ occs φ := by
    rw [occ, List.getD_eq_getElem _ _ p.isLt]
    exact List.getElem_mem _
  refine ⟨?_, ?_, List.mem_dedup.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩)⟩
  all_goals
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp hm
    obtain ⟨l, hl, h⟩ := List.mem_map.mp he
    rw [← h]
    first | exact List.mem_range.mp hc | exact hl

private def first {φ : CNF} (σ : ℕ → Bool) (q : Cl φ → Pos φ) : Ix φ → Ix φ
  | .inl _ => .inl ()
  | .inr (.inl d) => .inr (.inl (if σ d.1 then d else step d))
  | .inr (.inr (.inl p)) => if ∃ c, q c = p then .inr (.inr (.inr ⟨(occ p).1, (occ_spec p).1⟩))
      else .inr (.inr (.inl p))
  | .inr (.inr (.inr c)) => .inr (.inr (.inl (q c)))

-- Charge each oriented edge to its start or destination neighbour. A tip edge is
-- charged to its clause route if the literal is true, and to its slot otherwise.
private def bill (σ : ℕ → Bool) : Vx × Vx → Vx ⊕ Vx
  | (.s, a) => .inl a
  | (c, .t) => .inr c
  | (.r p, .w v j b) => if σ v = b then .inl (.r p) else .inr (.w v j b)
  | (.u v p b, _) => .inl (.u v p b)
  | (.r p, _) => .inl (.r p)
  | (_, c) => .inr c

private def Paid (φ : CNF) (σ : ℕ → Bool) (a c x y : Vx) : Prop :=
  E φ x y ∧ (bill σ (x, y) = .inl a ∨ bill σ (x, y) = .inr c)

private def Ticket (φ : CNF) (σ : ℕ → Bool) (a c : Vx) : Prop :=
  Paid φ σ a c a c ∨ ∃ m, Paid φ σ a c a m ∧ Paid φ σ a c m c

private theorem select_lits {φ : CNF} (h : CNFSat φ) :
    ∃ (σ : ℕ → Bool) (q : Cl φ → Pos φ), ∀ c, (occ (q c)).1 = c.val ∧
      σ (occ (q c)).2.1 = (occ (q c)).2.2 := by
  obtain ⟨σ, hσ⟩ := h
  have has (c : Cl φ) : ∃ p : Pos φ, (occ p).1 = c.val ∧ σ (occ p).2.1 = (occ p).2.2 := by
    have hc : φ.getD c.val [] ∈ φ := by
      rw [List.getD_eq_getElem _ _ c.isLt]
      exact List.getElem_mem _
    obtain ⟨v, b, hmem, hval⟩ := hσ _ hc
    have hm : (c.val, v, b) ∈ occs φ := List.mem_flatMap.mpr ⟨c.val, List.mem_range.mpr c.isLt,
      List.mem_map.mpr ⟨(v, b), hmem, rfl⟩⟩
    obtain ⟨p, hp⟩ := List.mem_iff_get.mp hm
    refine ⟨p, ?_⟩
    have he : occ p = (c.val, v, b) := (List.getD_eq_getElem _ _ p.isLt).trans hp
    rw [he]
    exact ⟨rfl, hval⟩
  choose q hq using has
  exact ⟨σ, q, hq⟩

private theorem turn_inj {φ : CNF} : Function.Injective (@turn φ) := by
  intro p q h
  have e : nxt φ p = nxt φ q := congrArg Fin.val h
  have aux (i : Pos φ) : nxt φ i = if i.val + 1 < (occs φ).length then i.val + 1 else 0 := by
    unfold nxt
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [show i.val + 1 = (occs φ).length by omega, Nat.mod_self]
  rw [aux, aux] at e
  apply Fin.ext
  split_ifs at e <;> omega

private theorem step_inj {φ : CNF} : Function.Injective (@step φ) := by
  rintro ⟨v, p, _ | _⟩ ⟨w, q, _ | _⟩ <;> simp [step, turn_inj.eq_iff]

private theorem choose_step_inj {φ : CNF} (σ : ℕ → Bool) :
    Function.Injective (fun d : Cell φ => if σ d.1 then d else step d) := by
  intro x y he
  have same (d : Cell φ) : (if σ d.1 then d else step d).1 = d.1 := by
    rcases d with ⟨v, p, _ | _⟩ <;> split <;> rfl
  have hv := (same x).symm.trans ((congrArg Prod.fst he).trans (same y))
  dsimp only at he
  rw [hv] at he
  split at he
  · exact he
  · exact step_inj he

private theorem first_inj {φ : CNF} (σ : ℕ → Bool) (q : Cl φ → Pos φ)
    (hq : ∀ c, (occ (q c)).1 = c.val) : Function.Injective (first σ q) := by
  have hqi : Function.Injective q := fun i j e => Fin.ext <|
    (hq i).symm.trans ((congrArg (fun p => (occ p).1) e).trans (hq j))
  rintro (_ | d | p | c) (_ | d' | p' | c') he <;>
    simp only [first, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at he ⊢ <;>
    try first | exact choose_step_inj σ he | exact hqi he
  all_goals
    split_ifs at he <;> simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
      Fin.mk.injEq] at he ⊢
  · obtain ⟨i, rfl⟩ : ∃ c, q c = p := by assumption
    obtain ⟨j, rfl⟩ : ∃ c, q c = p' := by assumption
    rw [hq, hq] at he
    exact congrArg q (Fin.ext he)
  · exact he
  · exact False.elim (‹¬ ∃ i, q i = p› ⟨c', he.symm⟩)
  · exact False.elim (‹¬ ∃ i, q i = p'› ⟨c, he⟩)

private theorem tip_edges {φ : CNF} (p : Pos φ) :
    let o := occ p
    let w := Vx.w o.2.1 p o.2.2
    E φ (.r p) w ∧ E φ w (.cq o.1) ∧ E φ (.r p) (.xz p) ∧ E φ (.xz p) (.z p) := by
  let v : Var φ := ⟨(occ p).2.1, List.mem_toFinset.mpr (occ_spec p).2.2⟩
  dsimp only
  refine ⟨slot_mem v p ?_, slot_mem v p ?_, slot_mem v p ?_, slot_mem v p ?_⟩
  all_goals
    unfold slotEdges
    simp only [v, ← show (occ p) = (occs φ).getD p.val (0, 0, false) by rfl]
    cases hb : (occ p).2.2 <;> simp [tip, viaX]

private theorem ticket_slot {φ : CNF} (σ : ℕ → Bool) (v : Var φ) (p : Pos φ) (b : Bool) :
    Ticket φ σ (src (.inr (.inl (if σ v then (v, p, b) else step (v, p, b))) : Ix φ))
      (.w v p b) := by
  have route (a m w : Vx) (h₁ : (a, m) ∈ slotEdges φ v p) (h₂ : (m, w) ∈ slotEdges φ v p)
      (h₃ : bill σ (a, m) = .inl a) (h₄ : bill σ (m, w) = .inr w) : Ticket φ σ a w :=
    .inr ⟨m, ⟨slot_mem v p h₁, .inl h₃⟩, slot_mem v p h₂, .inr h₄⟩
  cases hb : σ v.val <;> cases b
  · apply route _ (.xR v p false) _ <;> first | rfl | simp [src, step, slotEdges, viaX]
  · by_cases h : (occ p).2.1 = v.val ∧ (occ p).2.2 = true
    · apply route _ (.r p) _
      all_goals try first | rfl | solve | simp [bill, hb]
      all_goals unfold slotEdges; dsimp only; rw [ite_eq_left h]; simp [src, step, turn, tip]
    · apply route _ (.xR v p true) _ <;> try rfl
      all_goals unfold slotEdges; dsimp only; rw [ite_eq_right h]; simp [src, step, turn, viaX]
  · by_cases h : (occ p).2.1 = v.val ∧ (occ p).2.2 = false
    · apply route _ (.r p) _
      all_goals try first | rfl | solve | simp [bill, hb]
      all_goals unfold slotEdges; dsimp only; rw [ite_eq_left h]; simp [src, tip]
    · apply route _ (.xL v p false) _ <;> try rfl
      all_goals unfold slotEdges; dsimp only; rw [ite_eq_right h]; simp [src, viaX]
  · apply route _ (.xL v p true) _ <;> first | rfl | simp [src, slotEdges, viaX]

private theorem tickets {φ : CNF} (σ : ℕ → Bool) (q : Cl φ → Pos φ)
    (hq : ∀ c, (occ (q c)).1 = c.val ∧ σ (occ (q c)).2.1 = (occ (q c)).2.2) (i : Ix φ) :
    Ticket φ σ (src (first σ q i)) (dst i) := by
  rcases i with _ | ⟨v, p, b⟩ | p | c
  · exact .inl ⟨by simp [E, edgesV, src, first, dst], .inr rfl⟩
  · exact ticket_slot σ v p b
  · dsimp only [first, dst]
    split
    · refine .inl ⟨?_, .inr rfl⟩
      exact List.mem_append_left _ <| List.mem_append_right _ <|
        List.mem_flatMap.mpr ⟨p, List.mem_range.mpr p.isLt, by simp [src, occ]⟩
    · exact .inr ⟨.xz p, ⟨(tip_edges p).2.2.1, .inl rfl⟩, (tip_edges p).2.2.2, .inr rfl⟩
  · obtain ⟨he, he', _⟩ := tip_edges (q c)
    rw [(hq c).1] at he'
    refine .inr ⟨_, ⟨he, .inl ?_⟩, he', .inr rfl⟩
    exact ite_eq_left (hq c).2

private theorem dst_inj (φ : CNF) : Function.Injective (@dst φ) := by
  rintro (_ | ⟨v, p, b⟩ | p | c) (_ | ⟨v', p', b'⟩ | p' | c') <;>
    simp [dst, Fin.val_inj]

private theorem dst_mem {φ : CNF} (i : Ix φ) : E φ (dst i) .t := by
  rcases i with _ | ⟨v, p, b⟩ | p | c
  · simp [E, edgesV, dst]
  · apply slot_mem v p
    cases b <;> simp [slotEdges, dst]
  · exact List.mem_append_left _ <| List.mem_append_right _ <|
      List.mem_flatMap.mpr ⟨p, List.mem_range.mpr p.isLt, by simp [dst]⟩
  · exact List.mem_append_right _ <|
      List.mem_flatMap.mpr ⟨c, List.mem_range.mpr c.isLt, by simp [dst]⟩

private theorem adj_of_E {φ : CNF} {a b : Vx} (he : E φ a b) :
    (G φ).Adj ⟨lab a, (bounds he).1⟩ ⟨lab b, (bounds he).2⟩ := by
  refine ⟨fun h => (rising he).ne (congrArg layer (lab_inj (congrArg Fin.val h))), .inl ?_⟩
  exact List.mem_map.mpr ⟨(a, b), he, rfl⟩

private abbrev edge {φ : CNF} {a b : Vx} (he : E φ a b) : Sym2 (Fin (N φ)) :=
  s(⟨lab a, (bounds he).1⟩, ⟨lab b, (bounds he).2⟩)

private theorem edge_inj {φ : CNF} {a b c d : Vx} {h : E φ a b} {k : E φ c d}
    (he : edge h = edge k) : a = c ∧ b = d := by
  rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨lab_inj (congrArg Fin.val ha), lab_inj (congrArg Fin.val hb)⟩
  · have had : a = d := lab_inj (congrArg Fin.val ha)
    have hbc : b = c := lab_inj (congrArg Fin.val hb)
    subst c d
    exact False.elim ((rising h).not_ge (rising k).le)

private theorem path_ticket {φ : CNF} {σ : ℕ → Bool} {i j : Ix φ}
    (ht : Ticket φ σ (src i) (dst j)) : ∃ p : Path φ, p.val.length ≤ 4 ∧ ∀ e ∈ p.val.edges,
      ∃ a b, ∃ h : Paid φ σ (src i) (dst j) a b, edge h.1 = e := by
  classical
  have h₀ : Paid φ σ (src i) (dst j) .s (src i) := ⟨src_mem _, .inl rfl⟩
  have h₁ : Paid φ σ (src i) (dst j) (dst j) .t := by
    refine ⟨dst_mem _, .inr ?_⟩
    rcases j with _ | ⟨v, p, b⟩ | p | c <;> rfl
  rcases ht with h | ⟨m, h, k⟩
  · let w : (G φ).Walk (S φ) (T φ) := .cons (adj_of_E h₀.1)
      (.cons (adj_of_E h.1) (.cons (adj_of_E h₁.1) .nil))
    refine ⟨w.toPath, w.length_bypass_le_length.trans (show 3 ≤ 4 by decide), fun e he => ?_⟩
    have hm : e ∈ [edge h₀.1, edge h.1, edge h₁.1] := w.edges_toPath_subset_edges he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨_, _, h₀, rfl⟩
    · exact ⟨_, _, h, rfl⟩
    · exact ⟨_, _, h₁, rfl⟩
  · let w : (G φ).Walk (S φ) (T φ) := .cons (adj_of_E h₀.1)
      (.cons (adj_of_E h.1) (.cons (adj_of_E k.1) (.cons (adj_of_E h₁.1) .nil)))
    refine ⟨w.toPath, w.length_bypass_le_length.trans (show 4 ≤ 4 from le_rfl), fun e he => ?_⟩
    have hm : e ∈ [edge h₀.1, edge h.1, edge k.1, edge h₁.1] := w.edges_toPath_subset_edges he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨_, _, h₀, rfl⟩
    · exact ⟨_, _, h, rfl⟩
    · exact ⟨_, _, k, rfl⟩
    · exact ⟨_, _, h₁, rfl⟩

private theorem of_tickets {φ : CNF} (σ : ℕ → Bool) (f : Ix φ → Ix φ) (hf : Function.Injective f)
    (ht : ∀ i, Ticket φ σ (src (f i)) (dst i)) : EdgeDisjointFeasible (withBound (build φ) 4) := by
  classical
  choose path hl hp using fun i => path_ticket (ht i)
  let g := (Fintype.equivFinOfCardEq (card_ix φ)).symm
  refine ⟨(S φ).isLt, (T φ).isLt, fun i => path (g i), ?_, fun i => hl (g i)⟩
  intro i j hij e hi hj
  obtain ⟨a, b, h, rfl⟩ := hp (g i) e hi
  obtain ⟨c, d, k, he⟩ := hp (g j) _ hj
  obtain ⟨rfl, rfl⟩ := edge_inj he
  apply hij
  apply g.injective
  have same := h.2
  rcases same with e₁ | e₁ <;> rcases k.2 with e₂ | e₂ <;> rw [e₁] at e₂
  · exact hf (src_inj φ (Sum.inl.inj e₂))
  · contradiction
  · contradiction
  · exact dst_inj φ (Sum.inr.inj e₂)

private theorem feasible_of_sat {φ : CNF} (h : CNFSat φ) :
    EdgeDisjointFeasible (withBound (build φ) 4) := by
  obtain ⟨σ, q, hq⟩ := select_lits h
  exact of_tickets σ (first σ q) (first_inj σ q fun c => (hq c).1) (tickets σ q hq)

/-! ## Recovering the assignment from a family of short paths -/

private abbrev ci {φ : CNF} (d : Cell φ) : Ix φ := .inr (.inl d)
private abbrev qi {φ : CNF} (c : Cl φ) : Ix φ := .inr (.inr (.inr c))
private abbrev U {φ : CNF} (d : Cell φ) := Vx.u d.1 d.2.1 d.2.2
private abbrev W {φ : CNF} (d : Cell φ) := Vx.w d.1 d.2.1 d.2.2
private def lit {φ : CNF} (p : Pos φ) : Cell φ :=
  (⟨(occ p).2.1, List.mem_toFinset.mpr (occ_spec p).2.2⟩, p, (occ p).2.2)
private def pick {φ : CNF} (d : Cell φ) (l : Bool) := if l then d else step d
private def joint {φ : CNF} (d : Cell φ) (l : Bool) : Vx :=
  if (occ d.2.1).2.1 = d.1.val ∧ (occ d.2.1).2.2 = d.2.2 ∧ d.2.2 ≠ l then
    .r d.2.1
  else if l then .xL d.1 d.2.1 d.2.2 else .xR d.1 d.2.1 d.2.2

-- The possible oriented edges, retaining their indices for the converse.
private inductive Wire (φ : CNF) : Vx → Vx → Prop
  | start (i : Ix φ) : Wire φ .s (src i)
  | stop (j : Ix φ) : Wire φ (dst j) .t
  | pad : Wire φ .a0 .c0
  | into (d : Cell φ) (l : Bool) : Wire φ (U (pick d l)) (joint d l)
  | out (d : Cell φ) (l : Bool) : Wire φ (joint d l) (W d)
  | query (p : Pos φ) : Wire φ (W (lit p)) (.cq (occ p).1)
  | free (p : Pos φ) : Wire φ (.r p) (.xz p)
  | idle (p : Pos φ) : Wire φ (.xz p) (.z p)
  | fill (p : Pos φ) : Wire φ (.cp (occ p).1) (.z p)

private def Near (φ : CNF) (a b : Vx) := Wire φ a b ∨ Wire φ b a
private def Uses {φ : CNF} (p : Path φ) (a b : Vx) :=
  ∃ x y : Fin (N φ), x.val = lab a ∧ y.val = lab b ∧ s(x, y) ∈ p.val.edges
private def Cross {φ : CNF} (p : Path φ) (i j : Ix φ) :=
  Near φ (src i) (dst j) ∨ ∃ m, Near φ (src i) m ∧ Near φ m (dst j) ∧
    Uses p (src i) m ∧ Uses p m (dst j)

private theorem wire_slot {φ : CNF} (v : Var φ) (p : Pos φ) :
    ∀ e ∈ slotEdges φ v p, Wire φ e.1 e.2 := by
  have route (d : Cell φ) (l : Bool) :
      ∀ e ∈ viaX (U (pick d l)) (joint d l) (W d), Wire φ e.1 e.2 := by
    simp only [viaX, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.into d l, .out d l⟩
  have special (b : Bool) (hv : (occ p).2.1 = v.val) (hb : (occ p).2.2 = b) :
      ∀ e ∈ tip p (occ p).1 (U (pick (v, p, b) (!b))) (.w v p b), Wire φ e.1 e.2 := by
    have h := Wire.into (φ := φ) (v, p, b) (!b)
    have k := Wire.out (φ := φ) (v, p, b) (!b)
    have he : joint (φ := φ) (v, p, b) (!b) = .r p := ite_eq_left ⟨hv, hb, by cases b <;> simp⟩
    rw [he] at h k
    have hq := Wire.query p
    have hd : lit p = (v, p, b) := Prod.ext (Subtype.ext hv) (Prod.ext rfl hb)
    rw [hd] at hq
    simp only [tip, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨h, k, hq, .free p, .idle p⟩
  unfold slotEdges
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨⟨⟨⟨⟨.start (ci (v, p, false)), .start (ci (v, p, true)), .stop (ci (v, p, false)),
    .stop (ci (v, p, true))⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · split
    next h => exact special false h.1 h.2
    next h =>
      have hh := route (v, p, false) true
      have eq : joint (φ := φ) (v, p, false) true = .xL v p false :=
        ite_eq_right (fun hh => h ⟨hh.1, hh.2.1⟩)
      rw [eq] at hh
      exact hh
  · have hh := route (v, p, false) false
    have eq : joint (φ := φ) (v, p, false) false = .xR v p false :=
      ite_eq_right fun h => h.2.2 rfl
    rw [eq] at hh
    exact hh
  · have hh := route (v, p, true) true
    have eq : joint (φ := φ) (v, p, true) true = .xL v p true :=
      ite_eq_right fun h => h.2.2 rfl
    rw [eq] at hh
    exact hh
  · split
    next h => exact special true h.1 h.2
    next h =>
      have hh := route (v, p, true) false
      have eq : joint (φ := φ) (v, p, true) false = .xR v p true :=
        ite_eq_right (fun hh => h ⟨hh.1, hh.2.1⟩)
      rw [eq] at hh
      exact hh

private theorem wire {φ : CNF} {a b : Vx} (h : E φ a b) : Wire φ a b := by
  have allEdges : ∀ e ∈ edgesV φ, Wire φ e.1 e.2 := by
    simp only [edgesV, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true, List.mem_range]
    refine ⟨⟨⟨⟨.start (.inl ()), .pad, .stop (.inl ())⟩, ?_⟩, ?_⟩, ?_⟩
    · exact fun v hv p hp => wire_slot (φ := φ) ⟨v, List.mem_toFinset.mpr hv⟩ ⟨p, hp⟩
    · intro p hp
      let i : Ix φ := .inr (.inr (.inl ⟨p, hp⟩))
      exact ⟨.start i, .stop i, .fill ⟨p, hp⟩⟩
    · intro c hc
      exact ⟨.start (qi ⟨c, hc⟩), .stop (qi ⟨c, hc⟩)⟩
  exact allEdges _ h

private theorem src_level {φ : CNF} (i : Ix φ) : 0 < layer (src i) ∧ layer (src i) ≤ 2 := by
  rcases i with _ | ⟨v, p, b⟩ | p | c <;> simp [src, layer]

private theorem dst_level {φ : CNF} (i : Ix φ) : 3 ≤ layer (dst i) ∧ layer (dst i) < 5 := by
  rcases i with _ | ⟨v, p, b⟩ | p | c <;> simp [dst, layer]

private theorem joint_level {φ : CNF} (d : Cell φ) (b : Bool) : layer (joint d b) = 2 := by
  unfold joint
  split_ifs <;> rfl

private theorem wire_rise {φ : CNF} {a b : Vx} (h : Wire φ a b) : layer a < layer b := by
  cases h with
  | start i => exact (src_level i).1
  | stop i => exact (dst_level i).2
  | into d l => rw [joint_level]; exact Nat.lt_succ_self _
  | out d l => rw [joint_level]; exact Nat.lt_succ_self _
  | _ => simp [layer]

private theorem near_src {φ : CNF} {x : Vx} (h : Near φ .s x) : ∃ i : Ix φ, x = src i := by
  rcases h with h | h
  · generalize ha : Vx.s = a at h
    cases h with
    | start i => exact ⟨i, rfl⟩
    | stop i => have h := (dst_level i).1; rw [← ha] at h; exact absurd h (by decide)
    | out d b => have := congrArg layer ha; rw [joint_level] at this; simp [layer] at this
    | _ => cases ha
  · exact False.elim ((Nat.not_lt_zero _) (wire_rise h))

private theorem near_dst {φ : CNF} {x : Vx} (h : Near φ x .t) : ∃ i : Ix φ, x = dst i := by
  rcases h with h | h
  · generalize ha : Vx.t = a at h
    cases h with
    | stop i => exact ⟨i, rfl⟩
    | start i => have := (src_level i).2; rw [← ha] at this; contradiction
    | into d b => have := congrArg layer ha; rw [joint_level] at this; simp [layer] at this
    | _ => cases ha
  · have := wire_rise h
    cases x <;> simp [layer] at this

private theorem read_adj {φ : CNF} {x y : Fin (N φ)} (h : (G φ).Adj x y) :
    ∃ a b, x.val = lab a ∧ y.val = lab b ∧ Near φ a b := by
  rcases h.2 with h | h
  · obtain ⟨⟨a, b⟩, he, eq⟩ := List.mem_map.mp h
    exact ⟨a, b, congrArg Prod.fst eq.symm, congrArg Prod.snd eq.symm, .inl (wire he)⟩
  · obtain ⟨⟨a, b⟩, he, eq⟩ := List.mem_map.mp h
    exact ⟨b, a, congrArg Prod.snd eq.symm, congrArg Prod.fst eq.symm, .inr (wire he)⟩

private theorem read_from {φ : CNF} {x y : Fin (N φ)} {a : Vx} (hx : x.val = lab a)
    (h : (G φ).Adj x y) : ∃ b, y.val = lab b ∧ Near φ a b := by
  obtain ⟨a', b, ha, hb, he⟩ := read_adj h
  obtain rfl := lab_inj (hx.symm.trans ha)
  exact ⟨b, hb, he⟩

private theorem read_to {φ : CNF} {x y : Fin (N φ)} {b : Vx} (hy : y.val = lab b)
    (h : (G φ).Adj x y) : ∃ a, x.val = lab a ∧ Near φ a b := by
  obtain ⟨a, b', ha, hb, he⟩ := read_adj h
  obtain rfl := lab_inj (hy.symm.trans hb)
  exact ⟨a, ha, he⟩

private theorem trace_short {φ : CNF} (p : Path φ) (hl : p.val.length ≤ 4) :
    ∃ i j : Ix φ, Uses p .s (src i) ∧ Uses p (dst j) .t ∧ Cross p i j := by
  suffices ∀ {x y : Fin (N φ)} (w : (G φ).Walk x y), x.val = lab .s → y.val = lab .t →
      w.length ≤ 4 → w.edges ⊆ p.val.edges →
      ∃ i j : Ix φ, Uses p .s (src i) ∧ Uses p (dst j) .t ∧ Cross p i j from
    this p.val rfl rfl hl (fun _ h => h)
  intro x y w hx hy hw sub
  cases w with
  | nil => exact absurd (lab_inj (hx.symm.trans hy)) (by simp)
  | @cons _ a _ h₁ w =>
    obtain ⟨a', ha, hsa⟩ := read_from hx h₁
    obtain ⟨i, rfl⟩ := near_src hsa
    have us : Uses p .s (src i) := ⟨_, _, hx, ha, sub (.head _)⟩
    cases w with
    | nil =>
      have h := (src_level i).2
      rw [lab_inj (ha.symm.trans hy)] at h
      exact absurd h (by decide)
    | @cons _ m _ h₂ w =>
      obtain ⟨b, hb, hn⟩ := read_from ha h₂
      cases w with
      | nil =>
        obtain rfl := lab_inj (hb.symm.trans hy)
        obtain ⟨j, he⟩ := near_dst hn
        have h := (src_level i).2
        rw [he] at h
        exact absurd h (not_le_of_gt (dst_level j).1)
      | @cons _ z _ h₃ w =>
        cases w with
        | nil =>
          obtain ⟨b', hb', hn'⟩ := read_to hy h₃
          obtain ⟨j, rfl⟩ := near_dst hn'
          obtain rfl := lab_inj (hb.symm.trans hb')
          exact ⟨i, j, us, ⟨_, _, hb', hy, sub (.tail _ (.tail _ (.head _)))⟩, .inl hn⟩
        | @cons _ t _ h₄ w =>
          cases w with
          | nil =>
            obtain ⟨z', hz, hz'⟩ := read_to hy h₄
            obtain ⟨j, rfl⟩ := near_dst hz'
            obtain ⟨z'', hz'', he⟩ := read_from hb h₃
            obtain rfl := lab_inj (hz''.symm.trans hz)
            exact ⟨i, j, us, ⟨_, _, hz, hy, sub (.tail _ (.tail _ (.tail _ (.head _))))⟩,
              .inr ⟨b, hn, he, ⟨_, _, ha, hb, sub (.tail _ (.head _))⟩,
                ⟨_, _, hb, hz, sub (.tail _ (.tail _ (.head _)))⟩⟩⟩
          | cons _ w => simp only [SimpleGraph.Walk.length_cons] at hw; omega

private theorem near_u {φ : CNF} {d : Cell φ} {m : Vx} (h : Near φ (U d) m) :
    m = .s ∨ ∃ e : Cell φ, ∃ l, d = pick e l ∧ m = joint e l := by
  rcases h with h | h
  · generalize he : U d = a at h
    cases h with
    | into e l =>
      have h : ci d = ci (pick e l) := src_inj φ he
      exact .inr ⟨e, l, Sum.inl.inj (Sum.inr.inj h), rfl⟩
    | stop i => have h := (dst_level i).1; rw [← he] at h; simp [layer] at h
    | out e l => have := congrArg layer he; simp [layer, ↓joint_level] at this
    | _ => cases he
  · have hl := wire_rise h
    left
    cases m <;> simp [layer] at hl ⊢

private theorem near_q {φ : CNF} {c : Cl φ} {m : Vx} (h : Near φ m (.cq c)) :
    m = .t ∨ ∃ p : Pos φ, (occ p).1 = c.val ∧ m = W (lit p) := by
  rcases h with h | h
  · generalize he : Vx.cq c = a at h
    cases h with
    | query p => exact .inr ⟨p, (Vx.cq.inj he).symm, rfl⟩
    | start i => have h := (src_level i).2; rw [← he] at h; simp [layer] at h
    | into d b => have := congrArg layer he; simp [layer, ↓joint_level] at this
    | _ => cases he
  · have hl := wire_rise h
    left
    cases m <;> simp [layer] at hl ⊢

private theorem joint_cell {φ : CNF} {d e : Cell φ} {l k : Bool} (h : joint d l = joint e k) :
    d = e := by
  obtain ⟨v, p, b⟩ := d
  obtain ⟨w, q, c⟩ := e
  unfold joint at h
  dsimp only at h
  split_ifs at h <;> simp only [Vx.r.injEq, Vx.xL.injEq, Vx.xR.injEq,
    Fin.val_inj, Subtype.val_inj] at h
  · subst q
    apply Prod.ext (Subtype.ext _)
    · exact Prod.ext rfl (by grind)
    · grind
  all_goals exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

private theorem near_joint {φ : CNF} {d : Cell φ} {l : Bool} {j : Ix φ}
    (h : Near φ (joint d l) (dst j)) : j = ci d := by
  rcases h with h | h
  · generalize he : joint d l = a at h
    generalize hj : dst j = b at h
    cases h with
    | out e k =>
      obtain rfl := joint_cell he
      exact dst_inj φ hj
    | free p => rcases j with _ | ⟨_, _, _⟩ | _ | _ <;> cases hj
    | stop i => have := (dst_level j).2; rw [hj] at this; exact absurd this (by decide)
    | _ => have := congrArg layer he; rw [joint_level] at this; simp [layer] at this
  · have := wire_rise h
    rw [joint_level] at this
    exact absurd this (not_lt_of_ge (le_trans (by decide) (dst_level j).1))

private theorem near_w {φ : CNF} {i : Ix φ} {p : Pos φ}
    (h : Near φ (src i) (W (lit p))) : src i = .r p := by
  rcases h with h | h
  · generalize he : src i = a at h
    generalize hj : W (lit p) = b at h
    cases h with
    | out d l =>
      have eq : ci (lit p) = ci d := dst_inj φ hj
      have hd := Sum.inl.inj (Sum.inr.inj eq)
      subst d
      rw [← he]
      unfold joint at he
      split_ifs at he
      · exact he
      all_goals rcases i with _ | ⟨_, _, _⟩ | _ | _ <;> cases he
    | start j => have := (src_level j).2; rw [← hj] at this; simp [layer] at this
    | into d l => have := congrArg layer hj; simp [layer, ↓joint_level] at this
    | _ => cases hj
  · have := wire_rise h
    exact absurd this (not_lt_of_ge (le_trans (src_level i).2 (by decide : 2 ≤ 3)))

private theorem cross_u {φ : CNF} {p : Path φ} {d : Cell φ} {j : Ix φ}
    (h : Cross p (ci d) j) :
    ∃ e : Cell φ, ∃ l, j = ci e ∧ d = pick e l ∧ Uses p (joint e l) (W e) := by
  have lo := (dst_level j).1
  rcases h with h | ⟨m, ha, hb, _, hu⟩
  · rcases near_u (d := d) h with he | ⟨e, l, _, he⟩
    · rw [he] at lo; exact absurd lo (by decide)
    · rw [he, joint_level] at lo; exact absurd lo (by decide)
  · rcases near_u (d := d) ha with rfl | ⟨e, l, hde, rfl⟩
    · obtain ⟨i, hi⟩ := near_src hb
      rw [hi] at lo
      exact absurd (src_level i).2 (not_le_of_gt lo)
    · have eq := near_joint hb
      subst j
      exact ⟨e, l, rfl, hde, hu⟩

private theorem cross_q {φ : CNF} {p : Path φ} {i : Ix φ} {c : Cl φ}
    (h : Cross p i (qi c)) : ∃ r : Pos φ, (occ r).1 = c.val ∧ Uses p (.r r) (W (lit r)) := by
  have hi := (src_level i).2
  rcases h with h | ⟨m, ha, hb, hu, _⟩
  · rcases near_q (c := c) h with he | ⟨r, _, he⟩
    · rw [he] at hi; exact absurd hi (by decide)
    · rw [he] at hi; simp [layer] at hi
  · rcases near_q (c := c) hb with rfl | ⟨r, hr, rfl⟩
    · obtain ⟨j, hj⟩ := near_dst ha
      rw [hj] at hi
      exact absurd hi (not_le_of_gt (dst_level j).1)
    · rw [near_w ha] at hu
      exact ⟨r, hr, hu⟩

-- An injective choice of one of the two starts at each slot is a permutation.
-- Thus consecutive slots must make the same choice, including across the wrap.
private theorem uniform {φ : CNF} (b : Cell φ → Bool)
    (hin : Function.Injective (fun d => pick d (b d))) :
    ∃ σ : ℕ → Bool, ∀ d : Cell φ, σ d.1 = b d := by
  classical
  have avoid (d : Cell φ) : d ≠ step d := by rcases d with ⟨v, p, _ | _⟩ <;> simp [step]
  have next (d : Cell φ) : b d = b (step d) := by
    cases hd : b d <;> cases he : b (step d) <;> try rfl
    · exact False.elim (avoid d (hin (by simp [pick, hd, he])))
    · obtain ⟨x, hx⟩ := (Fintype.bijective_iff_injective_and_card _).2 ⟨hin, rfl⟩ |>.2 (step d)
      change pick x (b x) = step d at hx
      unfold pick at hx
      split at hx
      next h => subst x; exact h.symm.trans he
      next h => obtain rfl := step_inj hx; contradiction
  have across (v : Var φ) (p : Pos φ) : b (v, p, false) = b (v, turn p, false) :=
    (next (v, p, false)).trans (next (v, p, true))
  have row (v : Var φ) (p : Pos φ) (k : Bool) :
      b (v, p, k) = b (v, ⟨0, Nat.zero_lt_of_lt p.isLt⟩, false) := by
    have hh : b (v, p, k) = b (v, p, false) := by
      cases k
      · rfl
      · exact (next (v, p, false)).symm
    rw [hh]
    clear hh
    obtain ⟨n, hn⟩ := p
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlt : n < (occs φ).length := by omega
      have ht : turn (φ := φ) ⟨n, hlt⟩ = ⟨n+1, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
      rw [← ht, ← across]
      exact ih hlt
  refine ⟨fun x => decide (∃ d : Cell φ, d.1.val = x ∧ b d = true), ?_⟩
  rintro ⟨v, p, k⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w, q, l⟩, hw, hh⟩
    have he : w = v := Subtype.ext hw
    subst w
    rw [row v p k, ← row v q l]
    exact hh
  · exact fun h => ⟨(v, p, k), rfl, h⟩

private theorem tiling {φ : CNF} (p : Ix φ → Path φ) (f : Ix φ ≃ Ix φ)
    (hc : ∀ i : Ix φ, Cross (p i) (f i) i) :
    ∃ σ : ℕ → Bool, ∀ d : Cell φ, Uses (p (ci d)) (joint d (σ d.1)) (W d) := by
  have aux (d : Cell φ) : ∃ e : Cell φ, ∃ l, f.symm (ci d) = ci e ∧ d = pick e l ∧
      Uses (p (f.symm (ci d))) (joint e l) (W e) := by
    have h := hc (f.symm (ci d))
    rw [Equiv.apply_symm_apply] at h
    exact cross_u h
  choose g b hg using aux
  have gi : Function.Injective g := by
    intro x y he
    have h := (hg x).1.trans ((congrArg ci he).trans (hg y).1.symm)
    exact Sum.inl.inj (Sum.inr.inj (f.symm.injective h))
  let a := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).2 ⟨gi, rfl⟩)
  have key (d : Cell φ) : a.symm d = pick d (b (a.symm d)) ∧
      Uses (p (ci d)) (joint d (b (a.symm d))) (W d) := by
    have e := (hg (a.symm d)).2
    rw [(hg _).1, show g (a.symm d) = d from a.apply_symm_apply d] at e
    exact e
  have hj : Function.Injective (fun d => pick d (b (a.symm d))) := by
    intro i j he
    exact a.symm.injective ((key i).1.trans (he.trans (key j).1.symm))
  obtain ⟨σ, hσ⟩ := uniform (fun d => b (a.symm d)) hj
  exact ⟨σ, fun d => by rw [hσ]; exact (key d).2⟩

private theorem routes {φ : CNF} (h : EdgeDisjointFeasible (withBound (build φ) 4)) :
    ∃ (p : Ix φ → Path φ) (f : Ix φ ≃ Ix φ), (∀ i : Ix φ, Cross (p i) (f i) i) ∧
      ∀ i j a b, Uses (p i) a b → Uses (p j) a b → i = j := by
  classical
  obtain ⟨hs, ht, P, hd, hl⟩ := h
  let paths : Fin (J φ) → Path φ := P
  have unique (i j : Fin (J φ)) (a b : Vx) (u : Uses (paths i) a b) (v : Uses (paths j) a b) :
      i = j := by
    obtain ⟨x, y, hx, hy, he⟩ := u
    obtain ⟨x', y', hx', hy', he'⟩ := v
    obtain rfl := Fin.ext (hx.trans hx'.symm)
    obtain rfl := Fin.ext (hy.trans hy'.symm)
    exact Classical.byContradiction fun hn => hd i j hn _ he he'
  choose s t hst using fun i => trace_short (paths i) (hl i)
  have si : Function.Injective s := by
    intro i j he
    exact unique i j .s (src (s i)) (hst i).1 (by rw [he]; exact (hst j).1)
  have ti : Function.Injective t := by
    intro i j he
    exact unique i j (dst (t i)) .t (hst i).2.1 (by rw [he]; exact (hst j).2.1)
  have card : Fintype.card (Fin (J φ)) = Fintype.card (Ix φ) := by rw [Fintype.card_fin, card_ix]
  let S' := Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card _).2 ⟨si, card⟩)
  let T' := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card _).2 ⟨ti, card⟩)
  refine ⟨fun i => paths (T'.symm i), T'.symm.trans S', fun i => ?_,
    fun i j a b u v => T'.symm.injective (unique _ _ a b u v)⟩
  have e := (hst (T'.symm i)).2.2
  rw [show t (T'.symm i) = i from T'.apply_symm_apply i] at e
  exact e

private theorem sat_of_feasible {φ : CNF} (h : EdgeDisjointFeasible (withBound (build φ) 4)) :
    CNFSat φ := by
  obtain ⟨p, f, hc, hd⟩ := routes h
  obtain ⟨σ, hσ⟩ := tiling p f hc
  refine ⟨σ, fun C hC => ?_⟩
  obtain ⟨c, rfl⟩ := List.mem_iff_get.mp hC
  obtain ⟨r, hr, hu⟩ := cross_q (hc (qi c))
  refine ⟨(occ r).2.1, (occ r).2.2, ?_, ?_⟩
  · have hm := (occ_spec r).2.1
    rw [hr, List.getD_eq_getElem _ _ c.isLt] at hm
    exact hm
  · by_contra hn
    have hv := hσ (lit r)
    have he : joint (lit r) (σ (lit r).1) = .r r := ite_eq_left ⟨rfl, rfl, Ne.symm hn⟩
    rw [he] at hv
    have := hd _ _ _ _ hu hv
    simp [qi, ci] at this

/-! ## Polynomial-time construction on canonical encodings -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp Cslib.Complexity.SatVerifier Cslib.CookLevin
open Cslib.Complexity.Classes.QMA.EnergyTest.PolyTime (reverse)
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd (raw_getD raw_natMod)

private def packCNF (x : List Bool) : List Bool :=
  match decodeCNF x with
  | some φ => true :: bitEncode φ
  | none => []

section Raw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

-- At each step the accumulator grows by at most the frame just consumed.
private theorem linearFold (f : β → α → β) (init : β)
    (hf : PolyRaw (fun x : β × α => f x.1 x.2))
    (hb : ∀ c a, (bitEncode (f c a)).length ≤
      (bitEncode c).length + (delimit (bitEncode a)).length) :
    PolyRaw (fun l : List α => l.foldl f init) := by
  have bound (c : β) (l : List α) :
      (bitEncode (l.foldl f c)).length ≤ (bitEncode c).length + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append]
      exact (ih _).trans (by have := hb c a; omega)
  have hh := PolyRaw.foldl hf Polynomial.X (by
    intro c l
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    exact (bound c l).trans (by omega))
  exact (PolyRaw.pair (PolyRaw.const init) PolyRaw.id).comp hh

private theorem rawLt {f g : α → ℕ} {x y : α → β} (hf : PolyRaw f) (hg : PolyRaw g)
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw (fun a => if f a < g a then x a else y a) :=
  (PolyRaw.ite ((hf.pair hg).comp PolyRaw.natLt) hx hy).congr fun a => by simp

private theorem rawMax {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => max (f a) (g a)) := by
  refine (rawLt hf hg hg hf).congr fun a => ?_
  split
  · exact (max_eq_right (by omega)).symm
  · exact (max_eq_left (by omega)).symm

private theorem rawFoldMax : PolyRaw (fun l : List ℕ => l.foldr max 0) := by
  have h := linearFold (fun (a b : ℕ) => max b a) 0 (rawMax PolyRaw.snd PolyRaw.fst) (by
    intro c a
    rw [length_delimit]
    rcases le_total c a with h | h
    · rw [max_eq_left h]; omega
    · rw [max_eq_right h]; omega)
  exact ((reverse PolyRaw.id).comp h).congr fun _ => List.foldl_reverse

private theorem rawPair {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => Nat.pair (f a) (g a)) :=
  rawLt hf hg ((hg.natMul hg).natAdd hf) (((hf.natMul hf).natAdd hf).natAdd hg)

end Raw

private theorem rawOccs : PolyRaw occs := by
  refine PolyRaw.listFlatMap (h := fun φ : CNF => List.range φ.length)
    (f := fun φ c => (φ.getD c []).map fun l => (c, l.1, l.2)) PolyRaw.rangeLength ?_
  have h : PolyRaw (fun p : CNF × ℕ => p.1.getD p.2 []) := raw_getD []
  exact PolyRaw.listMap (f := fun p l => (p.2, l)) h
    ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)

private theorem rawVars : PolyRaw vars :=
  (PolyRaw.listMap (f := fun (_ : CNF) (o : ℕ × ℕ × Bool) => o.2.1) rawOccs
    (PolyRaw.snd.comp PolyRaw.snd_fst)).dedup_comp

private abbrev numbered (es : List (Vx × Vx)) :=
  es.map fun e => (lab e.1, lab e.2)

section Encoding

variable {α : Type} [BitstringEncoding α]

private theorem rawAt {φ : α → CNF} {p : α → ℕ} (hφ : PolyRaw φ) (hp : PolyRaw p) :
    PolyRaw (fun a => (occs (φ a)).getD (p a) (0, 0, false)) :=
  (((hφ.comp rawOccs).pair hp).comp (raw_getD _))

private theorem rawTag (k : ℕ) {f : α → ℕ} (hf : PolyRaw f) :
    PolyRaw (fun a => k + 13 * f a) :=
  (PolyRaw.const k).natAdd ((PolyRaw.const 13).natMul hf)

private theorem rawSlot (b : Bool) {v p : α → ℕ} (hv : PolyRaw v) (hp : PolyRaw p) :
    PolyRaw (fun a => slot (v a) (p a) b) :=
  rawPair hv (((PolyRaw.const 2).natMul hp).natAdd (PolyRaw.const b.toNat))

private theorem rawCond {β : Type} [BitstringEncoding β] (b : Bool)
    {o : α → ℕ × ℕ × Bool} {v : α → ℕ} {x y : α → β} (ho : PolyRaw o) (hv : PolyRaw v)
    (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => if (o a).2.1 = v a ∧ (o a).2.2 = b then x a else y a) := by
  have hv' := ((ho.comp PolyRaw.snd_fst).pair hv).comp PolyRaw.natEq
  have hb := PolyRaw.boolOp (fun a b => decide (a = b)) (ho.comp PolyRaw.snd_snd)
    (PolyRaw.const b)
  exact (PolyRaw.ite (PolyRaw.boolOp (· && ·) hv' hb) hx hy).congr fun a => by simp

private theorem rawSlotEdges {φ : α → CNF} {v p : α → ℕ}
    (hφ : PolyRaw φ) (hv : PolyRaw v) (hp : PolyRaw p) :
    PolyRaw (fun a => numbered (slotEdges (φ a) (v a) (p a))) := by
  have ho := rawAt hφ hp
  have hn : PolyRaw (fun a => nxt (φ a) (p a)) :=
    ((hp.comp PolyRaw.succ).pair ((hφ.comp rawOccs).comp PolyRaw.length)).comp raw_natMod
  have hu := rawTag 4 (rawSlot false hv hp)
  have hu' := rawTag 4 (rawSlot true hv hp)
  have hn' := rawTag 4 (rawSlot false hv hn)
  have hw := rawTag 5 (rawSlot false hv hp)
  have hw' := rawTag 5 (rawSlot true hv hp)
  have hr := rawTag 8 hp
  have hz := rawTag 9 hp
  have hx := rawTag 10 hp
  have hq := rawTag 12 (ho.comp PolyRaw.fst)
  have h₁ := rawTag 6 (rawSlot false hv hp)
  have h₂ := rawTag 7 (rawSlot false hv hp)
  have h₃ := rawTag 6 (rawSlot true hv hp)
  have h₄ := rawTag 7 (rawSlot true hv hp)
  have ht := (hr.pair hx).cons (hx.pair hz).singleton
  have base := ((PolyRaw.const 0).pair hu).cons (((PolyRaw.const 0).pair hu').cons
    ((hw.pair (PolyRaw.const 1)).cons (hw'.pair (PolyRaw.const 1)).singleton))
  have l₀ := rawCond false ho hv
    ((hu.pair hr).cons ((hr.pair hw).cons ((hw.pair hq).cons ht)))
    ((hu.pair h₁).cons (h₁.pair hw).singleton)
  have r₀ := (hu'.pair h₂).cons (h₂.pair hw).singleton
  have l₁ := (hu'.pair h₃).cons (h₃.pair hw').singleton
  have r₁ := rawCond true ho hv
    ((hn'.pair hr).cons ((hr.pair hw').cons ((hw'.pair hq).cons ht)))
    ((hn'.pair h₄).cons (h₄.pair hw').singleton)
  refine ((((base.append l₀).append r₀).append l₁).append r₁).congr fun a => ?_
  unfold numbered slotEdges
  dsimp only
  split_ifs <;> rfl

end Encoding

private theorem rawNumbered : PolyRaw (fun φ => numbered (edgesV φ)) := by
  have hvs : PolyRaw (fun φ : CNF => (vars φ).flatMap fun v =>
      (List.range (occs φ).length).flatMap fun p => numbered (slotEdges φ v p)) := by
    refine PolyRaw.listFlatMap (f := fun φ v => (List.range (occs φ).length).flatMap
      fun p => numbered (slotEdges φ v p)) rawVars ?_
    refine PolyRaw.listFlatMap (f := fun x p => numbered (slotEdges x.1 x.2 p))
      ((PolyRaw.fst.comp rawOccs).comp PolyRaw.rangeLength) ?_
    exact rawSlotEdges (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd
  let ps := fun (φ : CNF) (p : ℕ) => numbered
    [(.s, .r p), (.z p, .t), (.cp ((occs φ).getD p (0, 0, false)).1, .z p)]
  have hps : PolyRaw (fun φ : CNF => (List.range (occs φ).length).flatMap (ps φ)) := by
    refine PolyRaw.listFlatMap (f := ps) (rawOccs.comp PolyRaw.rangeLength) ?_
    have hp : PolyRaw (fun x : CNF × ℕ => x.2) := PolyRaw.snd
    have hc := (rawAt PolyRaw.fst hp).comp PolyRaw.fst
    exact ((PolyRaw.const 0).pair (rawTag 8 hp)).cons
      (((rawTag 9 hp).pair (PolyRaw.const 1)).cons ((rawTag 11 hc).pair (rawTag 9 hp)).singleton)
  let cs := fun c => numbered [(.s, .cp c), (.cq c, .t)]
  have hcs : PolyRaw (fun φ : CNF => (List.range φ.length).flatMap cs) := by
    refine PolyRaw.listFlatMap (f := fun _ => cs) PolyRaw.rangeLength ?_
    have hc : PolyRaw (fun x : CNF × ℕ => x.2) := PolyRaw.snd
    exact ((PolyRaw.const 0).pair (rawTag 11 hc)).cons
      ((rawTag 12 hc).pair (PolyRaw.const 1)).singleton
  have h₀ : PolyRaw (fun _ : CNF => numbered [(.s, .a0), (.a0, .c0), (.c0, .t)]) :=
    PolyRaw.const _
  refine (((h₀.append hvs).append hps).append hcs).congr fun φ => ?_
  simp only [numbered, edgesV, ps, cs, List.map_append, List.map_flatMap]

private theorem rawBuild : PolyRaw build := by
  have hmax := PolyRaw.listMap (f := fun _ e => max e.1 e.2) rawNumbered
    (rawMax (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd))
  have hn := (hmax.comp rawFoldMax).comp PolyRaw.succ
  have hm := rawOccs.comp PolyRaw.length
  have hv := rawVars.comp PolyRaw.length
  have hj := ((PolyRaw.const 1).natAdd (((PolyRaw.const 2).natMul hv).natMul hm)).natAdd hm
  exact hn.pair (rawNumbered.pair ((PolyRaw.const 0).pair
    ((PolyRaw.const 1).pair (hj.natAdd PolyRaw.length))))

-- Reading the tokenizer's stack backwards lets us emit the nested list encoding in
-- one pass. A name bit belongs to the name, the literal and the clause frames;
-- a polarity closes the first two frames, and a clause marker closes the third.
namespace Recode

open Turing MetaMathlibExt.TM2Program

private def bits (xs : List Bool) := xs.flatMap fun b => [true, b]

private theorem bits_append (x y : List Bool) : bits (x ++ y) = bits x ++ bits y :=
  List.flatMap_append

private theorem bits_delimit (x : List Bool) : delimit x = bits x ++ [false] := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [bits, delimit, ih]

private def code : Sym → List Bool
  | .bit b => bits (bits [true, b])
  | .lit b => bits (bits [false, b] ++ [false])
  | .cl => [false]
  | _ => []

private theorem name_bits (l : List Bool) :
    (l.map Sym.bit).flatMap code = bits (bits (bits l)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.flatMap_cons, ih, show bits (a :: l) = [true, a] ++ bits l by rfl,
      bits_append, bits_append]
    rfl

private theorem literal_bits (a : ℕ × Bool) :
    (litToks a).flatMap code = bits (delimit (bitEncode a)) := by
  rw [litToks, List.flatMap_append, name_bits, PolyRaw.encode_prod, PolyRaw.encode_nat,
    PolyRaw.encode_bool, bits_delimit, bits_delimit, List.append_assoc, bits_append, bits_append,
    bits_append]
  simp [code, List.append_assoc, bits_append]

private theorem clause_bits (C : CNFClause) :
    (C.flatMap litToks).flatMap code = bits (bitEncode C) := by
  induction C with
  | nil => rfl
  | cons l C ih =>
    rw [List.flatMap_cons, List.flatMap_append, literal_bits, ih, PolyRaw.encode_cons, bits_append]

private theorem tokens (φ : CNF) : (toks φ).flatMap code = bitEncode φ := by
  unfold toks
  induction φ with
  | nil => rfl
  | cons C φ ih =>
    rw [List.flatMap_cons, List.flatMap_append, clauseToks, List.flatMap_append, clause_bits,
      ih, PolyRaw.encode_cons, bits_delimit]
    rfl

private abbrev Tape : Bool → Type
  | false => Sym
  | true => Bool

private instance instTape (k : Bool) : Fintype (Tape k) := by
  cases k <;> infer_instance

private abbrev Cmd := TM2.Stmt Tape Bool Bool

-- Both alphabets are finite. The false stack is the input, the true stack is the output.
private def casesOnToken : List Sym → Cmd
  | [] => .push true (fun _ => true) (.load (fun _ => false) (.goto (fun _ => true)))
  | a :: as => .peek false (fun _ t => decide (t = some a)) <| .branch id
      (.pop false (fun _ _ => false) <| pushList true (code a).reverse (.goto fun _ => false))
      (casesOnToken as)

private def prog : Bool → Cmd
  | false => casesOnToken
      [.bit false, .bit true, .lit false, .lit true, .cl, .val false, .val true, .dead]
  | true => .halt

private def state (ts : List Sym) (out : List Bool) : ∀ i, List (Tape i)
  | false => ts
  | true => out

private theorem step (a : Sym) (ts : List Sym) (v : Bool) (out : List Bool) :
    Run prog 1 ⟨some false, v, state (a :: ts) out⟩
      ⟨some false, false, state ts (code a ++ out)⟩ := by
  apply Run.single
  have h : TM2.stepAux (prog false) v (state (a :: ts) out) =
      TM2.stepAux (pushList true (code a).reverse (.goto fun _ => false) : Cmd)
        false (Function.update (state (a :: ts) out) false ts) := by
    cases a <;> (try rename_i b; cases b) <;> rfl
  rw [h, stepAux_pushList, List.reverse_reverse]
  apply congrArg (fun s => (⟨some false, false, s⟩ : TM2.Cfg Tape Bool Bool))
  funext i
  cases i <;> rfl

private theorem run (ts : List Sym) (v : Bool) (out : List Bool) :
    Run prog (ts.length + 1) ⟨some false, v, state ts out⟩
      ⟨some true, false, state [] (true :: (ts.reverse.flatMap code ++ out))⟩ := by
  induction ts generalizing out v with
  | nil =>
    apply Run.single
    apply congrArg (fun s => (⟨some true, false, s⟩ : TM2.Cfg Tape Bool Bool))
    funext i
    cases i <;> rfl
  | cons a ts ih =>
    simpa only [List.length_cons, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc, Nat.add_comm 1] using (step a ts v out).trans (ih false (code a ++ out))

private abbrev machine : Emitter where
  K := Bool
  Γ := Tape
  L := Bool
  prog := prog
  start := false
  done := true
  start_ne_done := by decide
  prog_done := rfl
  cT := false
  cO := true
  cT_ne_cO := by decide
  iT := Equiv.refl _
  eO := Equiv.refl _
  g φ := true :: bitEncode φ
  noOut := []
  B n := n + 1
  B_mono _ _ h := Nat.succ_le_succ h
  run φ v s ht ho _ := by
    have hs : s = state (toks φ).reverse [] := by
      funext i
      cases i
      · simpa [state] using ht
      · exact ho
    subst s
    have h := run (toks φ).reverse v []
    rw [List.length_reverse, List.reverse_reverse, List.append_nil, tokens] at h
    exact ⟨_, _, h.le le_rfl, by simp [state]⟩

private theorem poly : IsPolyTime packCNF := by
  have he : TokThen.out machine = packCNF := by
    funext x
    cases h : decodeCNF x <;> simp [TokThen.out, packCNF, h]
  rw [← he]
  exact TokThen.isPolyTime_out machine [false, true] (by decide) (by intro k; cases k <;> decide)
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) (by
      intro n
      change 2 * n + 3 + (n + 1) ≤ _
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega)

end Recode

private theorem isPolyTime_reduce : MetaMathlibExt.ComplexityTheory.IsPolyTime reduce := by
  obtain ⟨F, hF, hE⟩ := rawBuild
  have hp := Recode.poly.comp (polyIte polyIsEmpty (PolyRaw.const (bitEncode noInstance)).isPolyTime
    (polyTail.comp hF))
  convert hp using 1
  funext x
  unfold reduce packCNF
  cases hd : decodeCNF x <;> simp [hd, hE]

/-- The reduction preserves the decision. -/
private theorem satDec_eq (x : List Bool) :
    Cslib.CookLevin.satDec x = fixedBoundDec 4 (reduce x) := by
  classical
  unfold reduce
  cases hd : Cslib.CookLevin.decodeCNF x with
  | none =>
    have hn : x ∉ Cslib.CookLevin.SATLang := by
      rintro ⟨ψ, rfl, -⟩
      simp at hd
    simp only [Cslib.CookLevin.satDec, hn, ite_false, fixedBoundDec,
      MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
    symm
    simp [noInstance, WellFormed, withBound]
  | some φ =>
    have hx : x = Cslib.CookLevin.encodeCNF φ := (Cslib.CookLevin.decodeCNF_eq_some_iff x φ).1 hd
    have hs : x ∈ Cslib.CookLevin.SATLang ↔ CNFSat φ := by
      constructor
      · rintro ⟨ψ, hψ, hsat⟩
        have : ψ = φ := by
          have := Cslib.CookLevin.decodeCNF_encodeCNF ψ
          rw [hψ, hd] at this
          exact (Option.some.inj this).symm
        exact this ▸ hsat
      · exact fun h => ⟨φ, hx.symm, h⟩
    simp only [Cslib.CookLevin.satDec, fixedBoundDec,
      MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
    by_cases h : CNFSat φ
    · simp [hs.2 h, wellFormed_build φ, feasible_of_sat h]
    · have : x ∉ Cslib.CookLevin.SATLang := fun hm => h (hs.1 hm)
      simp only [this, ite_false]
      symm
      simpa using fun _ hf => h (sat_of_feasible hf)

/-- **SAT reduces to MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS for `K = 4`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bley and Neto (2010), Theorem 3 and its proof; Tovey
(1984); Garey and Johnson (1979), [ND41], comment (open there). -/
public theorem satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFour :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (fixedBoundDec 4) :=
  ⟨reduce, isPolyTime_reduce, satDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour
