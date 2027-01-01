/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.Nat.Pairing

/-!
# SAT reduces to DIRECTED TWO-COMMODITY INTEGRAL FLOW

This module proves `satDec_polyManyOneRed_directedTwoCommodityIntegralFlow`: SAT has a
polynomial-time many-one reduction to DIRECTED TWO-COMMODITY INTEGRAL FLOW.

By the Cook-Levin theorem for dense CNF formulas (`Cslib.Complexity.DenseSAT`), it is enough to
reduce their satisfiability. For variables `i < n` and clauses `j < m`, we build a network in which
every capacity is `1`.

* Variable `i` has a lobe from `join i` to `join (i + 1)`, with one side for each truth value `b`.
  Side `b` is a path with one gate for each clause: gate `j` is the arc from `enter i b j` to
  `leave i b j`.
* Commodity 1 requires one unit from `join 0` to `join n`. In every lobe it fills all gates of one
  side. The variable takes the value of the other side.
* Commodity 2 requires `m` units from `source` to `sink`. The arcs into `sink` come from the `m`
  vertices `clause j`, so each of them passes one unit on. That unit went through gate `j` of a side
  `b` of a lobe `i`: the arc from `leave i b j` to `clause j` exists only if clause `j` holds when
  variable `i` has the value `b`.

A gate carries at most one unit, so commodity 2 uses only sides that commodity 1 leaves free, and
the values of these sides satisfy the formula. Conversely, for a satisfying assignment, commodity 1
takes the sides of the opposite values, and commodity 2 has a free gate for each clause.

The idea of a chain of lobes is due to Even, Itai, and Shamir (1976) (not read; unverified). The
details and the proof are derived here.

For a formula of length `l` we take `n = m = l + 1`, and a clause that does not exist holds for
every value. The vertices are numbered with `Nat.pair`. Nested loops over unary indices write the
arcs. They find slot `i` of clause `j` by dropping one clause `j` times, then one slot `i` times.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness* (problem ND38)][garey1979computers] (not read; unverified)
* [S. Even, A. Itai, and A. Shamir, *On the complexity of timetable and multicommodity flow
  problems* (pp. 691-703)][even1976complexity] (not read; unverified)
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

/-! ### The network -/

private inductive Node
  | source
  | sink
  | join (i : ℕ)
  | clause (j : ℕ)
  | enter (i : ℕ) (b : Bool) (j : ℕ)
  | leave (i : ℕ) (b : Bool) (j : ℕ)
  deriving DecidableEq

open Node

-- The kind of a node and its two indices.
private def Node.key : Node → ℕ × ℕ × ℕ
  | source => (0, 0, 0)
  | sink => (1, 0, 0)
  | join i => (2, i, 0)
  | clause j => (3, 0, j)
  | enter i b j => (4 + b.toNat, i, j)
  | leave i b j => (6 + b.toNat, i, j)

private theorem Node.key_injective : Function.Injective Node.key := by
  rintro (_ | _ | i | j | ⟨i, _ | _, j⟩ | ⟨i, _ | _, j⟩)
    (_ | _ | i' | j' | ⟨i', _ | _, j'⟩ | ⟨i', _ | _, j'⟩) h <;> simp_all [Node.key]

private theorem Node.kind_lt (v : Node) : v.key.1 < 8 := by
  cases v <;> simp only [Node.key] <;> grind [Bool.toNat_lt]

-- The vertex number of a node.
private def code (v : Node) : ℕ := 8 * Nat.pair v.key.2.1 v.key.2.2 + v.key.1

private theorem code_injective : Function.Injective code := by
  intro u v h
  have := u.kind_lt
  have := v.kind_lt
  unfold code at h
  obtain ⟨hi, hj⟩ := Nat.pair_eq_pair.mp
    (show Nat.pair u.key.2.1 u.key.2.2 = Nat.pair v.key.2.1 v.key.2.2 by omega)
  exact Node.key_injective (Prod.ext (by omega) (Prod.ext hi hj))

section Network

-- `occ i j b` says that clause `j` holds when variable `i` has the value `b`.
variable (n m : ℕ) (occ : ℕ → ℕ → Bool → Bool)

private inductive Arc : Node → Node → Prop
  | first {i b} : i < n → Arc (join i) (enter i b 0)
  | last {i b} : i < n → Arc (enter i b m) (join (i + 1))
  | gate {i b j} : i < n → j < m → Arc (enter i b j) (leave i b j)
  | next {i b j} : i < n → j < m → Arc (leave i b j) (enter i b (j + 1))
  | supply {i b j} : i < n → j < m → Arc source (enter i b j)
  | use {i b j} : i < n → j < m → occ i j b → Arc (leave i b j) (clause j)
  | demand {j} : j < m → Arc (clause j) sink

-- The first and the last arc of side `b` of lobe `i`.
private def ends (i : ℕ) (b : Bool) : List (Node × Node) :=
  [(join i, enter i b 0), (enter i b m, join (i + 1))]

-- The arcs at gate `j` of side `b` of lobe `i`.
private def cell (i : ℕ) (b : Bool) (j : ℕ) : List (Node × Node) :=
  [(enter i b j, leave i b j), (leave i b j, enter i b (j + 1)), (source, enter i b j)] ++
    if occ i j b then [(leave i b j, clause j)] else []

private def network : List (Node × Node) :=
  ((List.range n).flatMap fun i => (ends m i false ++ ends m i true) ++
    (List.range m).flatMap fun j => cell occ i false j ++ cell occ i true j) ++
    (List.range m).flatMap fun j => [(clause j, sink)]

-- A bound on the vertex numbers. The numbers that are not used are isolated vertices.
private def order : ℕ := 8 * ((n + m + 1) * (n + m + 1))

private def target : DirectedTwoCommodityIntegralFlowInstance :=
  (order n m, (network n m occ).map fun a => (code a.1, code a.2, 1),
    (code (join 0), code (join n), 1), (code source, code sink, m))

variable {n m occ}

private theorem mem_ends {e : Node × Node} {i : ℕ} {b : Bool} :
    e ∈ ends m i b ↔ e = (join i, enter i b 0) ∨ e = (enter i b m, join (i + 1)) := by
  simp [ends]

private theorem mem_cell {e : Node × Node} {i j : ℕ} {b : Bool} : e ∈ cell occ i b j ↔
    e = (enter i b j, leave i b j) ∨ e = (leave i b j, enter i b (j + 1)) ∨
      e = (source, enter i b j) ∨ occ i j b ∧ e = (leave i b j, clause j) := by
  cases h : occ i j b <;> simp [cell, h]

private theorem mem_network {u v : Node} : (u, v) ∈ network n m occ ↔ Arc n m occ u v := by
  have h : (u, v) ∈ network n m occ ↔
      (∃ i < n, ∃ b, (u, v) ∈ ends m i b ∨ ∃ j < m, (u, v) ∈ cell occ i b j) ∨
        ∃ j < m, (u, v) = (clause j, sink) := by
    simp only [network, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton,
      Bool.exists_bool]
    grind
  simp only [h, mem_ends, mem_cell, Prod.mk.injEq]
  constructor
  · rintro (⟨i, hi, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨ho, rfl, rfl⟩⟩⟩ | ⟨j, hj, rfl, rfl⟩)
    exacts [.first hi, .last hi, .gate hi hj, .next hi hj, .supply hi hj, .use hi hj ho,
      .demand hj]
  · rintro (hi | hi | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj, ho⟩ | hj) <;> grind

private theorem code_lt {v : Node} (hi : v.key.2.1 ≤ n) (hj : v.key.2.2 ≤ m) :
    code v < order n m := by
  have := v.kind_lt
  have h : Nat.pair v.key.2.1 v.key.2.2 < (n + m + 1) * (n + m + 1) := by
    rw [← sq]
    exact (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left (by omega) 2)
  unfold code order
  omega

private theorem Arc.lt {u v : Node} (h : Arc n m occ u v) :
    code u < order n m ∧ code v < order n m := by
  cases h <;> constructor <;> apply code_lt <;> simp only [Node.key] <;> omega

private theorem Arc.ne {u v : Node} (h : Arc n m occ u v) : code u ≠ code v :=
  code_injective.ne (by cases h <;> nofun)

private theorem capacity_of_arc {u v : Node} (h : Arc n m occ u v) :
    capacity (target n m occ) (code u) (code v) = 1 := by
  have hs : ((target n m occ).2.1.find? fun a => a.1 = code u ∧ a.2.1 = code v).isSome := by
    rw [List.find?_isSome]
    exact ⟨_, List.mem_map_of_mem (mem_network.mpr h), by simp⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some ha)
  rw [capacity, ha]
  rfl

private theorem arc_of_capacity {x y : ℕ} (h : 0 < capacity (target n m occ) x y) :
    ∃ u v, Arc n m occ u v ∧ code u = x ∧ code v = y := by
  unfold capacity at h
  cases ha : (target n m occ).2.1.find? fun a => a.1 = x ∧ a.2.1 = y with
  | none =>
    rw [ha] at h
    exact absurd h (lt_irrefl 0)
  | some a =>
    obtain ⟨a, hm, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some ha)
    exact ⟨a.1, a.2, mem_network.mp hm, by simpa using List.find?_some ha⟩

/-! ### From flows to an assignment

We follow positive flow backwards. At `join (i + 1)` it comes from the end of a side of lobe `i`,
and it has gone through all gates of this side.
-/

-- `f` is positive on the arc from `u` to `v`.
private def Runs (f : Fin (order n m) → Fin (order n m) → ℕ) (u v : Node) : Prop :=
  ∃ x y, x.val = code u ∧ y.val = code v ∧ 0 < f x y

section Runs

variable {f : Fin (order n m) → Fin (order n m) → ℕ} {s t u v w : Node} {r : ℕ}
  (hf : CommodityFlow (target n m occ) (code s, code t, r) f)

include hf

private theorem flow_le (x y : Fin (order n m)) : f x y ≤ capacity (target n m occ) x y := by
  obtain ⟨_, _, ⟨_, h, _⟩, _⟩ := hf
  exact Nat.cast_le.mp (h x y)

private theorem Runs.arc (h : Runs f u v) : Arc n m occ u v := by
  obtain ⟨x, y, hx, hy, h⟩ := h
  obtain ⟨u', v', ha, hu, hv⟩ := arc_of_capacity (h.trans_le (flow_le hf x y))
  rwa [← code_injective (hu.trans hx), ← code_injective (hv.trans hy)]

private theorem Runs.back (h : Runs f v w) (hs : v ≠ s) (ht : v ≠ t) : ∃ u, Runs f u v := by
  obtain ⟨x, y, hx, -, h⟩ := h
  have ⟨_, _, ⟨_, _, hb⟩, _⟩ := hf
  have he : ∑ z, f z x = ∑ z, f x z := by
    exact_mod_cast (show ∑ z, (f z x : ℝ) = ∑ z, (f x z : ℝ) from
      hb x (fun e => hs (code_injective (hx.symm.trans (congrArg Fin.val e))))
        fun e => ht (code_injective (hx.symm.trans (congrArg Fin.val e))))
  have hp : 0 < ∑ z, f z x :=
    he ▸ h.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  have hz := Nat.pos_of_ne_zero hz
  obtain ⟨u, _, _, hu, _⟩ := arc_of_capacity (hz.trans_le (flow_le hf z x))
  exact ⟨u, z, x, hu.symm, hx, hz⟩

-- Capacities are one, so the requirement is at most the number of arcs into `t` that carry flow.
private theorem requirement_le {S : Finset Node} (hS : ∀ u, Runs f u t → u ∈ S) : r ≤ S.card := by
  have ⟨_, ht, _, h⟩ := hf
  have hr : r ≤ ∑ x, f x ⟨code t, ht⟩ := by
    exact_mod_cast (show (r : ℝ) ≤ ∑ x, (f x ⟨code t, ht⟩ : ℝ) from
      h.trans (sub_le_self _ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))
  have h₁ (x : Fin (order n m)) :
      f x ⟨code t, ht⟩ ≤ if x.val ∈ S.image code then 1 else 0 := by
    by_cases hx : 0 < f x ⟨code t, ht⟩
    · have := flow_le hf x ⟨code t, ht⟩
      obtain ⟨u, v, ha, hu, hv⟩ := arc_of_capacity (hx.trans_le this)
      rw [ite_eq_left (Finset.mem_image.mpr ⟨u, hS u ⟨x, _, hu.symm, rfl, hx⟩, hu⟩)]
      rwa [← hu, ← hv, capacity_of_arc ha] at this
    · omega
  refine (hr.trans (Finset.sum_le_sum fun x _ => h₁ x)).trans ?_
  rw [← Finset.card_filter]
  exact (Finset.card_le_card_of_injOn Fin.val (fun x hx => (Finset.mem_filter.mp hx).2)
    Fin.val_injective.injOn).trans Finset.card_image_le

end Runs

private theorem assignment_of_flow
    (h : DirectedTwoCommodityIntegralFlowFeasible (target n m occ)) :
    ∃ a : ℕ → Bool, ∀ j < m, ∃ i < n, occ i j (a i) := by
  obtain ⟨f, g, hc, hf, hg⟩ := h
  have dry (v : Node) : ¬ Runs f source v := fun h => by
    obtain ⟨u, hu⟩ := h.back hf nofun nofun
    cases hu.arc hf
  have trace (i : ℕ) (b : Bool) (j : ℕ) (w : Node) (h : Runs f (enter i b j) w) :
      Runs f (join i) (enter i b 0) ∧ ∀ k < j, Runs f (enter i b k) (leave i b k) := by
    induction j generalizing w with
    | zero =>
      obtain ⟨u, hu⟩ := h.back hf nofun nofun
      cases hu.arc hf with
      | first => exact ⟨hu, nofun⟩
      | supply => exact (dry _ hu).elim
    | succ j ih =>
      obtain ⟨u, hu⟩ := h.back hf nofun nofun
      cases hu.arc hf with
      | supply => exact (dry _ hu).elim
      | next =>
        obtain ⟨u, hu⟩ := hu.back hf nofun nofun
        cases hu.arc hf with
        | gate =>
          obtain ⟨h₀, h₁⟩ := ih _ hu
          exact ⟨h₀, Nat.forall_lt_succ_right.mpr ⟨h₁, hu⟩⟩
  have lobes (i : ℕ) (hi : i ≤ n) (h : ∃ u, Runs f u (join i)) :
      ∀ k < i, ∃ b, ∀ j < m, Runs f (enter k b j) (leave k b j) := by
    induction i with
    | zero => exact nofun
    | succ i ih =>
      obtain ⟨u, hu⟩ := h
      cases hu.arc hf with
      | last =>
        obtain ⟨h₀, h₁⟩ := trace _ _ _ _ hu
        refine Nat.forall_lt_succ_right.mpr ⟨fun k hk => ?_, _, h₁⟩
        exact ih (by omega) (h₀.back hf (by simp; omega) (by simp; omega)) k hk
  have arrives : ∃ u, Runs f u (join n) := by
    by_contra! hn
    simpa using requirement_le hf (S := ∅) fun u hu => (hn u hu).elim
  choose! b hb using lobes n le_rfl arrives
  refine ⟨fun i => !b i, fun j hj => ?_⟩
  have visited : Runs g (clause j) sink := by
    by_contra hn
    have := requirement_le hg (S := ((Finset.range m).erase j).image clause) fun u hu => by
      cases hu.arc hg with
      | demand hj' =>
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
          ⟨fun e => hn (e ▸ hu), Finset.mem_range.mpr hj'⟩)
    have hcard := this.trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range] at hcard
    omega
  obtain ⟨u, hu⟩ := visited.back hg nofun nofun
  cases hu.arc hg with
  | @use i c _ hi _ ho =>
    obtain ⟨u, hu⟩ := hu.back hg nofun nofun
    cases hu.arc hg with
    | gate =>
      refine ⟨i, hi, ?_⟩
      suffices c ≠ b i by rwa [Bool.eq_not_of_ne this] at ho
      rintro rfl
      obtain ⟨x, y, hx, hy, h₁⟩ := hb i hi j hj
      obtain ⟨x', y', hx', hy', h₂⟩ := hu
      obtain rfl : x = x' := Fin.ext (hx.trans hx'.symm)
      obtain rfl : y = y' := Fin.ext (hy.trans hy'.symm)
      have := hc x y
      rw [hx, hy, capacity_of_arc (.gate hi hj)] at this
      omega

/-! ### From an assignment to flows

Each of the two flows counts the arcs of a list, which is a union of paths.
-/

-- For every potential `g`, the arcs of `L` change `g` as much as `r` moves from `s` to `t` do. This
-- holds if `L` lists the arcs of `r` paths from `s` to `t`.
private def Carries (s t : Node) (r : ℕ) (L : List (Node × Node)) : Prop :=
  ∀ g : Node → ℕ, (L.map fun a => g a.2).sum + r * g s = (L.map fun a => g a.1).sum + r * g t

private theorem carries_nil (s : Node) : Carries s s 1 [] := fun _ => rfl

private theorem Carries.cons {s t u : Node} {L : List (Node × Node)} (h : Carries u t 1 L) :
    Carries s t 1 ((s, u) :: L) := fun g => by
  have := h g
  simp only [List.map_cons, List.sum_cons]
  omega

private theorem Carries.trans {s t u : Node} {L M : List (Node × Node)}
    (h : Carries s t 1 L) (h' : Carries t u 1 M) : Carries s u 1 (L ++ M) := fun g => by
  have := h g
  have := h' g
  simp only [List.map_append, List.sum_append]
  omega

private theorem carries_chain {p : ℕ → Node} {S : ℕ → List (Node × Node)}
    (h : ∀ i, Carries (p i) (p (i + 1)) 1 (S i)) (k : ℕ) :
    Carries (p 0) (p k) 1 ((List.range k).flatMap S) := by
  induction k with
  | zero => exact carries_nil _
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ih.trans (h k)

private theorem carries_family {s t : Node} {S : ℕ → List (Node × Node)}
    (h : ∀ j, Carries s t 1 (S j)) (k : ℕ) : Carries s t k ((List.range k).flatMap S) := by
  intro g
  induction k with
  | zero => simp
  | succ k ih =>
    have := h k g
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.sum_append, Nat.succ_mul]
    omega

-- The number of arcs of `L` from the vertex `x` to the vertex `y`.
private def load (L : List (Node × Node)) (x y : ℕ) : ℕ :=
  L.countP fun a => code a.1 = x ∧ code a.2 = y

private theorem sum_load {N : ℕ} {L : List (Node × Node)}
    (hL : ∀ a ∈ L, code a.1 < N ∧ code a.2 < N) (x : ℕ) :
    ∑ z : Fin N, load L z x = (L.map fun a => if code a.2 = x then 1 else 0).sum ∧
      ∑ z : Fin N, load L x z = (L.map fun a => if code a.1 = x then 1 else 0).sum := by
  induction L with
  | nil => simp [load]
  | cons a L ih =>
    obtain ⟨h₁, h₂⟩ := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    obtain ⟨ha, hb⟩ := hL a List.mem_cons_self
    have one (c : ℕ) (hc : c < N) (p : Prop) [Decidable p] :
        (∑ z : Fin N, if c = z.val ∧ p then 1 else 0) = if p then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨c, hc⟩]
      · simp
      · exact fun z _ hz => ite_eq_right fun h => hz (Fin.ext h.1.symm)
      · simp
    simp only [load, List.countP_cons, decide_eq_true_eq, List.map_cons, List.sum_cons,
      Finset.sum_add_distrib] at h₁ h₂ ⊢
    rw [h₁, h₂, one _ ha]
    simp only [and_comm (b := code a.2 = _), one _ hb, add_comm, and_self]

private theorem load_le {L : List (Node × Node)} (hd : L.Nodup)
    (hL : ∀ a ∈ L, a ∈ network n m occ) (x y : ℕ) :
    load L x y ≤ capacity (target n m occ) x y := by
  by_cases h : ∃ a ∈ L, code a.1 = x ∧ code a.2 = y
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [capacity_of_arc (mem_network.mp (hL a ha)), load,
      List.countP_congr (q := (· == a)) fun b _ => by
        simp [code_injective.eq_iff, Prod.ext_iff]]
    exact List.nodup_iff_count_le_one.mp hd a
  · rw [load, List.countP_eq_zero.mpr fun a ha => by simpa using fun hx hy => h ⟨a, ha, hx, hy⟩]
    exact Nat.zero_le _

private theorem flow_of_carries {s t : Node} {r : ℕ} {L : List (Node × Node)} (hst : s ≠ t)
    (hs : code s < order n m) (ht : code t < order n m) (h : Carries s t r L)
    (hL : ∀ a ∈ L, a ∈ network n m occ)
    (hc : ∀ x y, load L x y ≤ capacity (target n m occ) x y) :
    CommodityFlow (target n m occ) (code s, code t, r) fun x y => load L x y := by
  have hL (a) (ha : a ∈ L) := (mem_network.mp (hL a ha)).lt
  have key (x : ℕ) := h fun v => if code v = x then 1 else 0
  simp only [← (sum_load hL _).1, ← (sum_load hL _).2] at key
  refine ⟨hs, ht, ⟨fun _ _ => Nat.cast_nonneg _, fun x y => Nat.cast_le.mpr (hc x y),
    fun x hxs hxt => ?_⟩, ?_⟩
  · have := key x
    rw [ite_eq_right fun h => hxs (Fin.ext h.symm),
      ite_eq_right fun h => hxt (Fin.ext h.symm)] at this
    change ∑ z : Fin (order n m), (load L z x : ℝ) = ∑ z : Fin (order n m), (load L x z : ℝ)
    exact_mod_cast this
  · have := key (code t)
    rw [ite_eq_right (code_injective.ne hst), ite_eq_left rfl] at this
    change (r : ℝ) ≤ ∑ z : Fin (order n m), (load L z (code t) : ℝ) -
      ∑ z : Fin (order n m), (load L (code t) z : ℝ)
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : r + ∑ z : Fin (order n m), load L (code t) z ≤
      ∑ z : Fin (order n m), load L z (code t))

-- The two indices of an arc: those of its first end, or of its second end if it leaves `source`.
private def index : Node × Node → ℕ × ℕ
  | (source, v) => v.key.2
  | (u, _) => u.key.2

private theorem nodup_blocks (key : Node × Node → ℕ) {S : ℕ → List (Node × Node)}
    (hd : ∀ i, (S i).Nodup) (hk : ∀ i, ∀ a ∈ S i, key a = i) (k : ℕ) :
    ((List.range k).flatMap S).Nodup :=
  List.nodup_flatMap.mpr ⟨fun i _ => hd i, List.nodup_range.imp fun hi =>
    List.disjoint_left.mpr fun a ha ha' => hi ((hk _ a ha).symm.trans (hk _ a ha'))⟩

-- The arcs of side `b` of lobe `i`, in the order of the path.
private def side (m i : ℕ) (b : Bool) : List (Node × Node) :=
  (join i, enter i b 0) ::
    (((List.range m).flatMap fun j =>
      [(enter i b j, leave i b j), (leave i b j, enter i b (j + 1))]) ++
        [(enter i b m, join (i + 1))])

-- The path of commodity 2 through `clause j`.
private def visit (i : ℕ) (b : Bool) (j : ℕ) : List (Node × Node) :=
  [(source, enter i b j), (enter i b j, leave i b j), (leave i b j, clause j), (clause j, sink)]

private theorem mem_side {e : Node × Node} {i : ℕ} {b : Bool} : e ∈ side m i b ↔
    e = (join i, enter i b 0) ∨ (∃ j < m, e = (enter i b j, leave i b j) ∨
      e = (leave i b j, enter i b (j + 1))) ∨ e = (enter i b m, join (i + 1)) := by
  simp [side]

private theorem mem_visit {e : Node × Node} {i j : ℕ} {b : Bool} : e ∈ visit i b j ↔
    e = (source, enter i b j) ∨ e = (enter i b j, leave i b j) ∨ e = (leave i b j, clause j) ∨
      e = (clause j, sink) := by
  simp [visit]

private theorem side_nodup (i : ℕ) (b : Bool) : (side m i b).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp, List.nodup_append.mpr
    ⟨nodup_blocks (fun e => (index e).2) (by simp) (by simp [index, Node.key]) m,
      List.nodup_singleton _, ?_⟩⟩
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ ⟨j, -, rfl | rfl⟩ _ rfl <;> simp

private theorem flow_of_assignment (hn : 0 < n) {a : ℕ → Bool}
    (ha : ∀ j < m, ∃ i < n, occ i j (a i)) :
    DirectedTwoCommodityIntegralFlowFeasible (target n m occ) := by
  choose! p hp ho using ha
  let L := (List.range n).flatMap fun i => side m i (!a i)
  let M := (List.range m).flatMap fun j => visit (p j) (a (p j)) j
  have hL (e) : e ∈ L ↔ ∃ i < n, e ∈ side m i (!a i) := by simp [L]
  have hM (e) : e ∈ M ↔ ∃ j < m, e ∈ visit (p j) (a (p j)) j := by simp [M]
  have hs : ∀ e ∈ L ++ M, e ∈ network n m occ := by
    rintro ⟨u, v⟩ h
    rw [mem_network]
    simp only [List.mem_append, hL, hM, mem_side, mem_visit, Prod.mk.injEq] at h
    rcases h with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [.first hi, .gate hi hj, .next hi hj, .last hi, .supply (hp j hj) hj,
      .gate (hp j hj) hj, .use (hp j hj) hj (ho j hj), .demand hj]
  have hd : (L ++ M).Nodup := by
    refine List.nodup_append.mpr
      ⟨nodup_blocks (fun e => (index e).1) (fun i => side_nodup i _) (fun i e he => ?_) n,
        nodup_blocks (fun e => (index e).2) (by simp [visit]) (fun j e he => ?_) m, ?_⟩
    · rcases mem_side.mp he with rfl | ⟨j, _, rfl | rfl⟩ | rfl <;> rfl
    · rcases mem_visit.mp he with rfl | rfl | rfl | rfl <;> rfl
    · simp only [hL, hM, mem_side, mem_visit]
      grind
  have hc (x y : ℕ) : load L x y + load M x y ≤ capacity (target n m occ) x y := by
    simpa only [load, List.countP_append] using load_le hd hs x y
  have h₁ : Carries (join 0) (join n) 1 L :=
    carries_chain (fun i => .cons ((carries_chain (p := enter i (!a i))
      (fun j => .cons (.cons (carries_nil _))) m).trans (.cons (carries_nil _)))) n
  have h₂ : Carries source sink m M :=
    carries_family (fun j => .cons (.cons (.cons (.cons (carries_nil _))))) m
  exact ⟨fun x y => load L x y, fun x y => load M x y, fun x y => hc x y,
    flow_of_carries (by simpa using hn.ne) (code_lt (Nat.zero_le _) (Nat.zero_le _))
      (code_lt le_rfl (Nat.zero_le _)) h₁ (fun e he => hs e (List.mem_append_left _ he))
      fun x y => (Nat.le_add_right _ _).trans (hc x y),
    flow_of_carries nofun (code_lt (Nat.zero_le _) (Nat.zero_le _))
      (code_lt (Nat.zero_le _) (Nat.zero_le _)) h₂ (fun e he => hs e (List.mem_append_right _ he))
      fun x y => (Nat.le_add_left _ _).trans (hc x y)⟩

/-! ### Well-formedness -/

private theorem network_nodup : (network n m occ).Nodup := by
  have hc (i j : ℕ) : ∀ e ∈ cell occ i false j ++ cell occ i true j, index e = (i, j) := by
    intro e he
    rw [List.mem_append, mem_cell, mem_cell] at he
    rcases he with (rfl | rfl | rfl | ⟨-, rfl⟩) | (rfl | rfl | rfl | ⟨-, rfl⟩) <;> rfl
  have hi (i : ℕ) : ∀ e ∈ ends m i false ++ ends m i true, (index e).1 = i := by
    intro e he
    rw [List.mem_append, mem_ends, mem_ends] at he
    rcases he with (rfl | rfl) | (rfl | rfl) <;> rfl
  refine List.nodup_append.mpr
    ⟨nodup_blocks (fun e => (index e).1) (fun i => ?_) (fun i e he => ?_) n,
      nodup_blocks (fun e => (index e).2) (by simp) (by simp [index, Node.key]) m, ?_⟩
  · refine List.nodup_append.mpr ⟨by simp [ends], nodup_blocks (fun e => (index e).2) (fun j => ?_)
      (fun j e he => by rw [hc i j e he]) m, ?_⟩
    · cases h : occ i j false <;> cases h' : occ i j true <;> simp [cell, h, h']
    · rintro e he _ he' rfl
      obtain ⟨j, -, he'⟩ := List.mem_flatMap.mp he'
      simp only [List.mem_append, mem_ends, mem_cell] at he he'
      rcases he with (rfl | rfl) | rfl | rfl <;> simp at he'
  · rcases List.mem_append.mp he with he | he
    · exact hi i e he
    · obtain ⟨j, _, he⟩ := List.mem_flatMap.mp he
      rw [hc i j e he]
  · rintro e he _ he' rfl
    obtain ⟨j, -, he'⟩ := List.mem_flatMap.mp he'
    obtain rfl := List.mem_singleton.mp he'
    obtain ⟨i, -, he⟩ := List.mem_flatMap.mp he
    simp [mem_ends, mem_cell] at he

private theorem target_wellFormed (hm : 0 < m) : WellFormed (target n m occ) := by
  have hz {v : Node} (h : v.key.2.1 ≤ n) (h' : v.key.2.2 = 0) : code v < order n m :=
    code_lt h (h' ▸ Nat.zero_le m)
  have harcs : arcs (target n m occ) = (network n m occ).map (Prod.map code code) := by
    simp [arcs, target, Function.comp_def, Prod.map]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨hz (Nat.zero_le _) rfl, hz le_rfl rfl, one_pos⟩,
    ⟨hz (Nat.zero_le _) rfl, hz (Nat.zero_le _) rfl, hm⟩⟩
  · rw [harcs]
    exact network_nodup.map (code_injective.prodMap code_injective)
  · rw [harcs]
    intro _ ha
    obtain ⟨⟨u, v⟩, hm, rfl⟩ := List.mem_map.mp ha
    have h := mem_network.mp hm
    exact ⟨h.lt.1, h.lt.2, h.ne⟩
  · intro a ha
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp ha
    exact one_pos

end Network

/-! ### Reading a dense formula -/

open Cslib.Complexity Cslib.Complexity.DenseSAT
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Word := List Bool

-- The state is `none` after the first clause, `some none` between two slots of the first clause,
-- and `some (some b)` after the first bit `b` of a slot.
private def splitStep : Option (Option Bool) → Bool → Option (Option Bool) × Word
  | none, b => (none, [b])
  | some none, b => (some (some b), [])
  | some (some false), false => (none, [true])
  | some (some _), _ => (some none, [])

-- Drop the first clause of a dense formula. The bit `true` in front says that this clause was
-- complete; the output is empty when there is none.
private def split : Word → Word := scan splitStep (fun _ => []) (some none)

private theorem split_spec (r : Word) (cur : Clause) : (decodeAux r cur = [] ∧ split r = []) ∨
    ∃ c rest, r = c.flatMap encodeSlot ++ false :: false :: rest ∧
      decodeAux r cur = (cur.reverse ++ c) :: decodeCNF rest ∧ split r = true :: rest := by
  have copy (x : Word) : scan splitStep (fun _ => []) none x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, splitStep, ih]
  induction r, cur using decodeAux.induct with
  | case1 r cur => exact .inr ⟨[], r, rfl, by simp [decodeAux, decodeCNF], by
      simp [split, scan, splitStep, copy]⟩
  | case2 r cur ih =>
    refine ih.imp id ?_
    rintro ⟨c, rest, h, h', hs⟩
    exact ⟨none :: c, rest, by simp [h, encodeSlot], by simpa [decodeAux] using h', hs⟩
  | case3 b r cur ih =>
    refine ih.imp id ?_
    rintro ⟨c, rest, h, h', hs⟩
    exact ⟨some (!b) :: c, rest, by simp [h, encodeSlot], by simpa [decodeAux] using h', hs⟩
  | case4 r cur h₁ h₂ h₃ =>
    refine .inl ⟨decodeAux.eq_4 r cur h₁ h₂ h₃, ?_⟩
    rcases r with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> simp_all [split, scan, splitStep]

-- Drop the first clause; the result is empty when there is none.
private def next (r : Word) : Word := (split r).tail

private theorem decode_next (j : ℕ) (w : Word) :
    decodeCNF (next^[j] w) = (decodeCNF w).drop j := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← List.drop_tail]
    congr 1
    rcases split_spec w [] with ⟨h, h'⟩ | ⟨c, rest, _, h, h'⟩ <;>
      simp [next, h', decodeCNF, h, decodeAux]

-- Drop the first slot of a clause, but keep the terminator of the clause.
private def skip (r : Word) : Word :=
  if r.headD false || r.tail.headD false then r.tail.tail else r

private theorem skip_iterate (i : ℕ) (c : Clause) (rest : Word) :
    skip^[i] (c.flatMap encodeSlot ++ false :: false :: rest) =
      (c.drop i).flatMap encodeSlot ++ false :: false :: rest := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases c with
    | nil =>
      change skip^[i] (false :: false :: rest) = _
      simpa using ih []
    | cons x c =>
      rw [List.drop_succ_cons, ← ih c]
      cases x <;> rfl

-- Clause `j` contains the literal of variable `i` with polarity `b`, or there is no clause `j`.
private def occurs (w : Word) (i j : ℕ) (b : Bool) : Bool :=
  (split (next^[j] w)).isEmpty ||
    ((skip^[i] (next^[j] w)).headD false && (((skip^[i] (next^[j] w)).tail.headD false) ^^ b))

private theorem occurs_iff {w : Word} {i j : ℕ} {b : Bool} :
    occurs w i j b ↔ ∀ c, (decodeCNF w)[j]? = some c → c[i]? = some (some b) := by
  have hj : (decodeCNF w)[j]? = (decodeCNF (next^[j] w)).head? := by
    rw [decode_next, List.head?_drop]
  rw [hj, occurs]
  rcases split_spec (next^[j] w) [] with ⟨h, h'⟩ | ⟨c, rest, he, h, h'⟩
  · simp [decodeCNF, h, h']
  · rw [decodeCNF, h, h', he, skip_iterate]
    have : c[i]? = (c.drop i).head? := by rw [List.head?_drop]
    simp only [List.isEmpty_cons, Bool.false_or, List.reverse_nil, List.nil_append,
      List.head?_cons, Option.some.injEq, forall_eq', this]
    rcases c.drop i with _ | ⟨_ | b', c⟩
    · simp
    · simp [encodeSlot]
    · cases b <;> cases b' <;> simp [encodeSlot]

private theorem length_decode (r : Word) (cur : Clause) :
    (decodeAux r cur).length ≤ r.length := by
  induction r, cur using decodeAux.induct with
  | case1 _ _ ih | case2 _ _ ih | case3 _ _ _ ih => simp only [decodeAux, List.length_cons]; omega
  | case4 r cur h₁ h₂ h₃ => simp [decodeAux.eq_4 r cur h₁ h₂ h₃]

private theorem sat_iff (w : Word) : SAT w ↔
    ∃ a : ℕ → Bool, ∀ j < w.length + 1, ∃ i < w.length + 1, occurs w i j (a i) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a.getD i false, fun j _ => ?_⟩
    cases h : (decodeCNF w)[j]? with
    | none => exact ⟨0, Nat.succ_pos _, occurs_iff.mpr (by simp [h])⟩
    | some c =>
      have hc := List.mem_of_getElem? h
      obtain ⟨i, b, hi, hb⟩ := ha c hc
      have h₁ := (List.getElem?_eq_some_iff.mp hi).1
      have h₂ := length_le_of_mem_decodeAux w [] c hc
      rw [List.length_nil, Nat.zero_add] at h₂
      exact ⟨i, by omega, occurs_iff.mpr (by simp [h, hi, List.getD_eq_getElem?_getD, hb])⟩
  · rintro ⟨a, ha⟩
    refine ⟨(List.range (w.length + 1)).map a, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨i, hi, h⟩ := ha j (Nat.lt_succ_of_le (hj.le.trans (length_decode w [])))
    exact ⟨i, a i, occurs_iff.mp h _ (List.getElem?_eq_getElem hj), by simp [hi]⟩

/-! ### Writing the network -/

open BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private theorem polySelf : IsPolyTime (fun w : Word => w) := polyDecode polyEncode

private theorem polyOccurs {x : Word → Word} {i j : Word → ℕ} (hx : IsPolyTime x)
    (hi : PolyCount i) (hj : PolyCount j) (b : Bool) :
    IsPolyTime fun s => occurs (x s) (i s) (j s) b := by
  have hsplit : IsPolyTime split := polyScan _ _ _
  have hnext (r : Word) : (next r).length ≤ r.length := by
    rcases split_spec r [] with ⟨_, h⟩ | ⟨c, rest, h, _, h'⟩
    · simp [next, h]
    · rw [next, h', h]
      simp
      omega
  have hskip : IsPolyTime skip := polyIte (IsPolyTime.combine Bool.or (polyHead polySelf)
    (polyHead polyTail)) (polyTail.comp polyTail) polySelf
  have hr := polyCountIterate (hsplit.comp polyTail) hnext hj hx
  have ht := polyCountIterate hskip (fun r => by
    unfold skip
    split
    · simp only [List.length_tail]
      omega
    · exact le_rfl) hi hr
  exact IsPolyTime.combine Bool.or ((hr.comp hsplit).comp polyIsEmpty)
    (IsPolyTime.combine Bool.and (polyHead ht) (IsPolyTime.combine Bool.xor
      (polyHead (ht.comp polyTail)) (polyHead (polyConst [b]))))

-- The binary code of the records of a list of arcs, all of capacity one.
private def wires (L : List (Node × Node)) : Word :=
  L.flatMap fun a => delimit (bitEncode (code a.1, code a.2, 1))

private theorem polyCode {i j : Word → ℕ} (hi : PolyCount i) (hj : PolyCount j) (t : ℕ) :
    PolyCount fun s => 8 * Nat.pair (i s) (j s) + t := by
  have h := polyIte ((hi.add (.const 1)).le hj) ((hj.mul hj).add hi) (((hi.mul hi).add hi).add hj)
  simp only [decide_eq_true_eq, Nat.succ_le_iff, ← apply_ite (List.replicate · false)] at h
  exact PolyCount.add (.mul (.const 8) h) (.const t)

private theorem polyWire {u v : Word → Node} (hu : PolyCount fun s => code (u s))
    (hv : PolyCount fun s => code (v s)) : IsPolyTime fun s => wires [(u s, v s)] := by
  have h := (polyPack hu.binary (polyPack hv.binary (polyConst (bitEncode 1)))).comp polyDelimit
  simp only [wires, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact h

private theorem wires_append (L M : List (Node × Node)) :
    wires (L ++ M) = wires L ++ wires M := List.flatMap_append

private theorem wires_blocks (k : ℕ) (S : ℕ → List (Node × Node)) :
    wires ((List.range k).flatMap S) = (List.range k).flatMap fun i => wires (S i) :=
  List.flatMap_assoc ..

private theorem polyEnds {i m : Word → ℕ} (hi : PolyCount i) (hm : PolyCount m) (b : Bool) :
    IsPolyTime fun s => wires (ends (m s) (i s) b) := by
  have h₀ := PolyCount.const 0
  have h := polyAppend
    (polyWire (u := fun s => join (i s)) (v := fun s => enter (i s) b 0) (polyCode hi h₀ _)
      (polyCode hi h₀ _))
    (polyWire (u := fun s => enter (i s) b (m s)) (v := fun s => join (i s + 1))
      (polyCode hi hm _) (polyCode (hi.add (.const 1)) h₀ _))
  simpa only [← wires_append] using! h

private theorem polyCell {x : Word → Word} {i j : Word → ℕ} (hx : IsPolyTime x)
    (hi : PolyCount i) (hj : PolyCount j) (b : Bool) :
    IsPolyTime fun s => wires (cell (occurs (x s)) (i s) b (j s)) := by
  have h₀ := PolyCount.const 0
  have enters := polyCode hi hj (4 + b.toNat)
  have leaves := polyCode hi hj (6 + b.toNat)
  have h₁ := polyWire (u := fun s => enter (i s) b (j s)) (v := fun s => leave (i s) b (j s))
    enters leaves
  have h₂ := polyWire (u := fun s => leave (i s) b (j s)) (v := fun s => enter (i s) b (j s + 1))
    leaves (polyCode hi (hj.add (.const 1)) _)
  have h₃ := polyWire (u := fun _ => source) (v := fun s => enter (i s) b (j s))
    (polyCode h₀ h₀ _) enters
  have h₄ := polyWire (u := fun s => leave (i s) b (j s)) (v := fun s => clause (j s))
    leaves (polyCode h₀ hj _)
  have h := polyAppend h₁ (polyAppend h₂ (polyAppend h₃
    (polyIte (polyOccurs hx hi hj b) h₄ (polyConst []))))
  convert h using 2 with s
  cases ho : occurs (x s) (i s) (j s) b <;> simp [cell, wires, ho]

private theorem polyNetwork :
    IsPolyTime fun w => wires (network (w.length + 1) (w.length + 1) (occurs w)) := by
  have size {x : Word → Word} (hx : IsPolyTime x) : PolyCount fun s => (x s).length + 1 :=
    (PolyCount.length hx).add (.const 1)
  have hi := PolyCount.length polyFirstFrame
  simp only [network, wires_append, wires_blocks]
  refine polyAppend (polyFlatMapRange (size polySelf) (polyAppend (polyAppend
    (polyEnds hi (size polyAfterFrame) false) (polyEnds hi (size polyAfterFrame) true))
    (polyFlatMapRange (f := fun s j => wires (cell (occurs (afterFrame s)) (firstFrame s).length
      false j) ++ wires (cell (occurs (afterFrame s)) (firstFrame s).length true j))
      (size polyAfterFrame) ?_))) (polyFlatMapRange (size polySelf) ?_)
  · have hx := polyAfterFrame.comp polyAfterFrame
    have hi' := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
    exact polyAppend (polyCell hx hi' hi false) (polyCell hx hi' hi true)
  · exact polyWire (polyCode (.const 0) hi _) (polyCode (.const 0) (.const 0) _)

private def reduce (w : Word) : Word :=
  bitEncode (target (w.length + 1) (w.length + 1) (occurs w))

private theorem polyReduce : IsPolyTime reduce := by
  have hn : PolyCount fun w : Word => w.length + 1 :=
    (PolyCount.length polySelf).add (.const 1)
  have hs := (hn.add hn).add (.const 1)
  have h := polyPack ((PolyCount.const 8).mul (hs.mul hs)).binary (polyPack polyNetwork (polyPack
    (polyPack (polyConst (bitEncode (code (join 0)))) (polyPack (polyCode hn (.const 0) 2).binary
      (polyConst (bitEncode 1))))
    (polyPack (polyConst (bitEncode (code source))) (polyPack (polyConst (bitEncode (code sink)))
      hn.binary))))
  have he (w : Word) : wires (network (w.length + 1) (w.length + 1) (occurs w)) =
      bitEncode (target (w.length + 1) (w.length + 1) (occurs w)).2.1 := by
    rw [target, DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
    rfl
  simp only [he] at h
  exact h

private theorem reduce_correct (w : Word) :
    denseSatDec w = directedTwoCommodityIntegralFlowDec (reduce w) := by
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, directedTwoCommodityIntegralFlowDec, reduce, bitDecode_bitEncode,
    decide_eq_true_eq, target_wellFormed (Nat.succ_pos _), true_and, sat_iff]
  exact ⟨fun ⟨_, ha⟩ => flow_of_assignment (Nat.succ_pos _) ha, assignment_of_flow⟩

/-- **SAT reduces to DIRECTED TWO-COMMODITY INTEGRAL FLOW.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND38]; Even, Itai, and Shamir
(1976). -/
public theorem satDec_polyManyOneRed_directedTwoCommodityIntegralFlow :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedTwoCommodityIntegralFlowDec :=
  (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow
