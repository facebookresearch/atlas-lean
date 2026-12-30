/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith.Basic

/-!
# Immerman-Vardi arithmetic: graphs of a fixed size

A query that depends only on the number of vertices, the canonical edge table and the entries of
its arguments is definable on the graphs of any fixed size `m`: a finite disjunction over the
edge tables of length `m * m` and the argument tuples. Consequently such a query is definable as
soon as it agrees with a definable query on all large enough graphs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

/-- **Queries determined by size and edge table.** A $k$-ary query $P$ is determined by size and
edge table when for any two ordered graphs $G, G'$ with the same number of vertices and the same
canonical edge table, and any tuples $v, v'$ of their vertices with the same entries as numbers,
$P_G(v)$ implies $P_{G'}(v')$. -/
def TableInvariant {k : ℕ} (P : Query k) : Prop :=
  ∀ (G G' : OrderedGraph) (v : Fin k → Fin G.1) (v' : Fin k → Fin G'.1), G.1 = G'.1 →
    canonTable G = canonTable G' → (∀ i, (v i : ℕ) = v' i) → P G v → P G' v'

theorem tupleVal_congr {n n' d : ℕ} (w : Fin d → Fin n) (w' : Fin d → Fin n') (hn : n = n')
    (h : ∀ i, (w i : ℕ) = w' i) : tupleVal w = tupleVal w' := by
  unfold tupleVal
  exact Finset.sum_congr rfl fun i _ => by rw [h i, hn]

theorem tableInvariant_of_vals {k : ℕ} (R : ℕ → (Fin k → ℕ) → Prop) :
    TableInvariant fun G v => R G.1 fun i => (v i : ℕ) := by
  intro G G' v v' hn _ hv h
  have hv' : (fun i => (v' i : ℕ)) = fun i => (v i : ℕ) := funext fun i => (hv i).symm
  rw [hv', ← hn]
  exact h

private theorem mul_add_lt_sq {m a b : ℕ} (ha : a < m) (hb : b < m) : a * m + b < m * m := by
  nlinarith

private theorem forall_lt_sq_iff {m : ℕ} {p : ℕ → Prop} :
    (∀ j < m * m, p j) ↔ ∀ a b : Fin m, p (a * m + b) := by
  refine ⟨fun h a b => h _ (mul_add_lt_sq a.isLt b.isLt), fun h j hj => ?_⟩
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj
  have h1 : j / m < m := (Nat.div_lt_iff_lt_mul hm).2 hj
  have h2 := h ⟨j / m, h1⟩ ⟨j % m, Nat.mod_lt _ hm⟩
  simp only at h2
  rwa [Nat.div_add_mod'] at h2

private theorem canonTable_eq_iff {G : OrderedGraph} {L : List Bool} (hL : L.length = G.1 * G.1) :
    canonTable G = L ↔
      ∀ a b : Fin G.1, G.2.getD (a * G.1 + b) false = L.getD (a * G.1 + b) false := by
  rw [← forall_lt_sq_iff (p := fun j => G.2.getD j false = L.getD j false)]
  constructor
  · intro h j hj
    rw [← h]
    simp [canonTable, hj]
  · intro h
    apply List.ext_getElem (by simp [canonTable, hL])
    intro j h1 h2
    have hj : j < G.1 * G.1 := by simpa [canonTable] using h1
    have := h j hj
    simp only [canonTable, List.getElem_map, List.getElem_range]
    rw [this, List.getD_eq_getElem _ _ h2]

theorem isDef_card_eq_and {k : ℕ} {P : Query k} (hP : TableInvariant P) (m : ℕ) :
    IsDef k fun G v => G.1 = m ∧ P G v := by
  classical
  -- the finite disjunction over an edge table `T` and the entries `u` of the arguments
  let p : (Fin (m * m) → Bool) × (Fin k → Fin m) → Prop := fun ι =>
    ∃ (G' : OrderedGraph) (v' : Fin k → Fin G'.1), G'.1 = m ∧
      canonTable G' = List.ofFn ι.1 ∧ (∀ i, (v' i : ℕ) = ι.2 i) ∧ P G' v'
  have hedge : ∀ (L : List Bool) (a b : ℕ), IsDef k fun G _ =>
      ∃ x y : Fin G.1, (x : ℕ) = a ∧ (y : ℕ) = b ∧
        (ogEdge G x y ↔ L.getD (a * m + b) false = true) := by
    intro L a b
    have he := (isDef_edge (k := k + 2) 1 0).iff (isDef_const _ (L.getD (a * m + b) false = true))
    refine (((isDef_val_eq_const (1 : Fin (k + 2)) a).and
      ((isDef_val_eq_const (0 : Fin (k + 2)) b).and he)).exists.exists).congr fun G _ v => ?_
    simp only [Fin.cons_zero, Fin.cons_one]
  have hQ := isDef_fintype_or (k := k)
    (P := fun (ι : (Fin (m * m) → Bool) × (Fin k → Fin m)) G v => G.1 = m ∧
      (∀ a b : Fin m, ∃ x y : Fin G.1, (x : ℕ) = a ∧ (y : ℕ) = b ∧
        (ogEdge G x y ↔ (List.ofFn ι.1).getD (a * m + b) false = true)) ∧
      (∀ i, (v i : ℕ) = ι.2 i) ∧ p ι)
    fun ι => (isDef_card_eq_k m).and ((isDef_fintype_and fun a : Fin m =>
      isDef_fintype_and fun b : Fin m => hedge _ a b).and
        ((isDef_fintype_and fun i => isDef_val_eq_const i _).and
        (isDef_const _ _)))
  refine hQ.congr fun G _ v => ?_
  constructor
  · rintro ⟨ι, hm, he, hv, G', v', hm', hc, hv', hP'⟩
    subst hm
    refine ⟨rfl, hP G' G v' v hm' ?_ (fun i => (hv' i).trans (hv i).symm) hP'⟩
    rw [hc, eq_comm, canonTable_eq_iff (by simp)]
    intro a b
    obtain ⟨x, y, hx, hy, hxy⟩ := he a b
    obtain rfl : x = a := Fin.ext hx
    obtain rfl : y = b := Fin.ext hy
    exact Bool.eq_iff_iff.2 hxy
  · rintro ⟨hm, hPG⟩
    subst hm
    have hc : canonTable G = List.ofFn fun j : Fin (G.1 * G.1) => G.2.getD j false := by
      rw [canonTable_eq_iff (by simp)]
      intro a b
      rw [List.getD_eq_getElem (List.ofFn _) _ (by simpa using mul_add_lt_sq a.isLt b.isLt),
        List.getElem_ofFn]
    refine ⟨(fun j => G.2.getD j false, v), rfl, fun a b => ⟨a, b, rfl, rfl, ?_⟩,
      fun _ => rfl, G, v, rfl, hc, fun _ => rfl, hPG⟩
    rw [List.getD_eq_getElem (List.ofFn _) _ (by simpa using mul_add_lt_sq a.isLt b.isLt),
      List.getElem_ofFn]
    rfl

theorem isDef_of_eventually {k : ℕ} (M : ℕ) {P Q : Query k} (hP : TableInvariant P)
    (hQ : IsDef k Q) (hPQ : ∀ (G : OrderedGraph) (v : Fin k → Fin G.1), M ≤ G.1 →
      (P G v ↔ Q G v)) : IsDef k P := by
  refine (((isDef_card_ge_k M).and hQ).or
    (isDef_list_or (List.range M) fun m _ => isDef_card_eq_and hP m)).congr fun G _ v => ?_
  constructor
  · rintro (⟨h1, h2⟩ | ⟨m, -, rfl, h⟩)
    · exact (hPQ G v h1).2 h2
    · exact h
  · intro h
    by_cases hM : M ≤ G.1
    · exact Or.inl ⟨hM, (hPQ G v hM).1 h⟩
    · exact Or.inr ⟨G.1, List.mem_range.2 (by omega), rfl, h⟩

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith
