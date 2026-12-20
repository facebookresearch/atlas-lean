/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Semantics
public import MathlibExt.Logic.Resolution
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Relation

/-!
# Pebbling contradictions of directed acyclic graphs

Each vertex has a clause saying that if all its immediate predecessors are true, it is
true. The empty predecessor set gives a positive unit clause. An additional negative
unit clause for the unique sink makes the formula unsatisfiable. If a vertex clause is
removed, setting just that vertex and all its successors to false satisfies what remains.

See Jakob Nordström, *Pebble games, proof complexity, and time-space trade-offs*,
LMCS 9(3:15), 2013, Definitions 2.11 and 2.12, https://arxiv.org/abs/1307.3913v3;
and Eli Ben-Sasson, Russell Impagliazzo, and Avi Wigderson, *Near optimal separation of
tree-like and general resolution*, Combinatorica 24 (2004), 585–603.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.Pebbling

/-- A formula is a finite set of clauses, each a finite set of signed variables. -/
abbrev Formula := Finset (Finset Lit)

/-- An assignment satisfies a formula if it satisfies every clause in the formula. -/
def Satisfies (σ : ℕ → Bool) (F : Formula) : Prop := ∀ C ∈ F, clauseSat σ C

/-- Forgetting the order and multiplicity of the clauses and literals preserves CNF truth. -/
theorem satisfies_image_toFinset (σ : ℕ → Bool) (F : CNF) :
    Satisfies σ (F.toFinset.image List.toFinset) ↔ F.Satisfies σ := by
  simp only [Satisfies, Finset.forall_mem_image, List.mem_toFinset, CNF.satisfies_def,
    CNFClause.satisfies_def, clauseSat]

/-- A finite DAG with a unique sink and at most two immediate predecessors per vertex.
A topological rank certifies acyclicity; it does not affect the formula. -/
structure Dag (n : ℕ) where
  /-- The immediate predecessors of a vertex. -/
  pred : Fin n → Finset (Fin n)
  /-- A topological rank for the acyclicity certificate. -/
  rank : Fin n → ℕ
  /-- Ranks strictly increase along edges. -/
  rank_lt : ∀ {u v}, u ∈ pred v → rank u < rank v
  /-- Each vertex has at most two immediate predecessors. -/
  indegree : ∀ v, (pred v).card ≤ 2
  /-- The unique sink. -/
  sink : Fin n
  /-- The sink has no outgoing edge. -/
  sink_no_edge : ∀ v, sink ∉ pred v
  /-- Any vertex with no outgoing edge is the sink. -/
  eq_sink : ∀ v, (∀ w, v ∉ pred w) → v = sink

namespace Dag

variable {n : ℕ} (G : Dag n)

/-- Reachability by zero or more directed edges, including the vertex itself. -/
def Reaches (u v : Fin n) : Prop := Relation.ReflTransGen (fun x y => x ∈ G.pred y) u v

/-- The topological rank cannot decrease on a directed path. -/
theorem rank_le_of_reaches {u v : Fin n} (h : G.Reaches u v) : G.rank u ≤ G.rank v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (G.rank_lt hstep).le

/-- Every vertex reaches the unique sink. -/
theorem reaches_sink (v : Fin n) : G.Reaches v G.sink := by
  classical
  let m := (Finset.univ : Finset (Fin n)).sup G.rank
  have hbound (x : Fin n) : G.rank x ≤ m := Finset.le_sup (Finset.mem_univ x)
  induction v using (measure fun x => m - G.rank x).wf.induction with
  | h v ih =>
    by_cases hv : v = G.sink
    · subst v
      exact Relation.ReflTransGen.refl
    · have hasEdge : ∃ w, v ∈ G.pred w := by
        by_contra! hn
        exact hv (G.eq_sink v hn)
      obtain ⟨w, hw⟩ := hasEdge
      have hlt := G.rank_lt hw
      have hbw := hbound w
      exact Relation.ReflTransGen.head hw (ih w (by change m - G.rank w < m - G.rank v; omega))

/-- The clause for a vertex is its positive literal together with the negative literals
of all its immediate predecessors. At a source this is a positive unit clause. -/
def vertexClause (v : Fin n) : Finset Lit :=
  insert (v.val, true) ((G.pred v).image fun u => (u.val, false))

/-- The negative unit clause for the sink. -/
def sinkClause : Finset Lit := {(G.sink.val, false)}

/-- The pebbling contradiction consists of all vertex clauses and the negative sink unit. -/
def formula : Formula := insert G.sinkClause ((Finset.univ : Finset (Fin n)).image G.vertexClause)

/-- A vertex clause is true if the vertex is true or one of its predecessors is false. -/
theorem vertexClause_satisfies_iff (σ : ℕ → Bool) (v : Fin n) :
    clauseSat σ (G.vertexClause v) ↔ σ v.val = true ∨ ∃ u ∈ G.pred v, σ u.val = false := by
  constructor
  · rintro ⟨l, hl, hs⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact Or.inl hs
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
      exact Or.inr ⟨u, hu, hs⟩
  · rintro (h | ⟨u, hu, h⟩)
    · exact ⟨(v.val, true), Finset.mem_insert_self _ _, h⟩
    · exact ⟨(u.val, false), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu), h⟩

private theorem positive_mem_vertexClause_iff {x : ℕ} {v : Fin n} :
    (x, true) ∈ G.vertexClause v ↔ x = v.val := by
  simp [vertexClause, Finset.mem_image, Prod.mk.injEq]

/-- Distinct vertices give distinct clauses, since each has exactly its own positive literal. -/
theorem vertexClause_injective : Function.Injective G.vertexClause := by
  intro v w h
  apply Fin.ext
  exact G.positive_mem_vertexClause_iff.mp
    (h ▸ G.positive_mem_vertexClause_iff.mpr (rfl : v.val = v.val))

/-- There is one clause per vertex and one additional sink clause. -/
theorem card_formula : G.formula.card = n + 1 := by
  have h : G.sinkClause ∉ (Finset.univ : Finset (Fin n)).image G.vertexClause := by
    intro hm
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hm
    have hp : (v.val, true) ∈ G.vertexClause v := G.positive_mem_vertexClause_iff.mpr rfl
    rw [hv] at hp
    simp [sinkClause] at hp
  rw [formula, Finset.card_insert_of_notMem h, Finset.card_image_of_injective _
    G.vertexClause_injective, Finset.card_univ, Fintype.card_fin]

/-- The variables occurring in the pebbling formula are exactly `0, …, n-1`. -/
theorem occurs_iff_lt (x : ℕ) :
    (∃ C ∈ G.formula, ∃ b : Bool, (x, b) ∈ C) ↔ x < n := by
  constructor
  · rintro ⟨C, hC, b, hb⟩
    rcases Finset.mem_insert.mp hC with he | hV
    · subst C
      have he : x = G.sink.val := congrArg Prod.fst (Finset.mem_singleton.mp hb)
      exact he.symm ▸ G.sink.isLt
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hV
      rcases Finset.mem_insert.mp hb with he | hP
      · have he' : x = v.val := congrArg Prod.fst he
        exact he'.symm ▸ v.isLt
      · obtain ⟨u, _, he⟩ := Finset.mem_image.mp hP
        have he' : u.val = x := congrArg Prod.fst he
        exact he' ▸ u.isLt
  · intro hx
    let v : Fin n := ⟨x, hx⟩
    exact ⟨G.vertexClause v, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ v)), true, G.positive_mem_vertexClause_iff.mpr rfl⟩

/-- Every clause of the pebbling formula has at most three literals. -/
theorem card_clause_le {C : Finset Lit} (h : C ∈ G.formula) : C.card ≤ 3 := by
  rcases Finset.mem_insert.mp h with he | hm
  · subst C
    simp [sinkClause]
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hm
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (G.indegree v)) 1)

/-- An assignment satisfying all the vertex clauses must set every vertex to true. -/
theorem all_true {σ : ℕ → Bool} (h : ∀ v, clauseSat σ (G.vertexClause v)) (v : Fin n) :
    σ v.val = true := by
  induction v using (measure G.rank).wf.induction with
  | h v ih =>
    rcases (G.vertexClause_satisfies_iff σ v).mp (h v) with hv | ⟨u, hu, huf⟩
    · exact hv
    · exact (Bool.noConfusion ((ih u (G.rank_lt hu)).symm.trans huf))

/-- The vertex clauses force the sink to true, in contradiction with the negative sink unit. -/
theorem unsatisfiable (σ : ℕ → Bool) : ¬ Satisfies σ G.formula := by
  intro h
  have ht := G.all_true (fun v => h _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ v)))) G.sink
  have hf := h _ (Finset.mem_insert_self _ _)
  simp only [sinkClause, clauseSat, Finset.mem_singleton, exists_eq_left] at hf
  exact Bool.noConfusion (ht.symm.trans hf)

private theorem pred_of_reaches_ne {v w : Fin n} (h : G.Reaches v w) (hne : w ≠ v) :
    ∃ u ∈ G.pred w, G.Reaches v u := by
  cases h with
  | refl => exact (hne rfl).elim
  | tail hp he => exact ⟨_, he, hp⟩

/-- Erasing any one clause makes the pebbling formula satisfiable. For a vertex clause, the
witness sets exactly the vertices reachable from that vertex to false. For the sink clause,
the witness sets every variable to true. -/
theorem satisfiable_erase {C : Finset Lit} (hC : C ∈ G.formula) :
    ∃ σ, Satisfies σ (G.formula.erase C) := by
  classical
  rcases Finset.mem_insert.mp hC with h | h
  · subst C
    refine ⟨fun _ => true, ?_⟩
    intro D hD
    rcases Finset.mem_insert.mp (Finset.mem_erase.mp hD).2 with he | hv
    · exact ((Finset.mem_erase.mp hD).1 he).elim
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact (G.vertexClause_satisfies_iff _ w).mpr (Or.inl rfl)
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
    let σ : ℕ → Bool := fun x =>
      if ∃ w : Fin n, w.val = x ∧ G.Reaches v w then false else true
    have hc (w : Fin n) : (∃ u : Fin n, u.val = w.val ∧ G.Reaches v u) ↔ G.Reaches v w := by
      constructor
      · rintro ⟨u, hu, hr⟩
        exact Fin.ext hu ▸ hr
      · exact fun hr => ⟨w, rfl, hr⟩
    have hfalse (w : Fin n) (hw : G.Reaches v w) : σ w.val = false :=
      ite_eq_left ((hc w).mpr hw)
    have htrue (w : Fin n) (hw : ¬G.Reaches v w) : σ w.val = true :=
      ite_eq_right (fun h => hw ((hc w).mp h))
    refine ⟨σ, ?_⟩
    intro D hD
    rcases Finset.mem_insert.mp (Finset.mem_erase.mp hD).2 with he | hv
    · subst D
      exact ⟨(G.sink.val, false), Finset.mem_singleton_self _, hfalse _ (G.reaches_sink v)⟩
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      have hne : w ≠ v := fun hw => (Finset.mem_erase.mp hD).1 (congrArg G.vertexClause hw)
      apply (G.vertexClause_satisfies_iff σ w).mpr
      by_cases hw : G.Reaches v w
      · obtain ⟨u, hu, hr⟩ := G.pred_of_reaches_ne hw hne
        exact Or.inr ⟨u, hu, hfalse u hr⟩
      · exact Or.inl (htrue w hw)

end Dag

/-- A Boolean substitution block of arity `k`, with witnesses that it takes both values. -/
structure Block (k : ℕ) where
  /-- The Boolean function substituted for each variable. -/
  eval : (Fin k → Bool) → Bool
  /-- A block input on which the function is true. -/
  hasTrue : ∃ a, eval a = true
  /-- A block input on which the function is false. -/
  hasFalse : ∃ a, eval a = false

namespace Block

variable {k : ℕ} (f : Block k)

/-- A block reads the bits at the fresh indices `Nat.pair x i`. Distinct variables use
pairwise disjoint blocks by injectivity of `Nat.pair`. -/
def read (σ : ℕ → Bool) (x : ℕ) : Fin k → Bool := fun i => σ (Nat.pair x i.val)

/-- The maxterm that rules out exactly the given assignment to the bits of `x`. -/
def maxterm (x : ℕ) (a : Fin k → Bool) : Finset Lit :=
  Finset.univ.image fun i : Fin k => (Nat.pair x i.val, !(a i))

private theorem clauseSat_maxterm_iff (σ : ℕ → Bool) (x : ℕ) (a : Fin k → Bool) :
    clauseSat σ (maxterm x a) ↔ ∃ i, read σ x i ≠ a i := by
  constructor
  · rintro ⟨l, hl, hs⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨i, ?_⟩
    change σ (Nat.pair x i.val) ≠ a i
    rw [hs]
    change (!(a i)) ≠ a i
    cases a i <;> decide
  · rintro ⟨i, hi⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    change σ (Nat.pair x i.val) = !(a i)
    change σ (Nat.pair x i.val) ≠ a i at hi
    cases hσ : σ (Nat.pair x i.val) <;> cases ha : a i <;> simp_all

/-- The canonical CNF for a signed block consists of one maxterm per block assignment that
falsifies that literal. A negative literal uses the assignments on which the function is true. -/
def literal (l : Lit) : Formula :=
  (Finset.univ.filter fun a : Fin k → Bool => f.eval a ≠ l.2).image (maxterm l.1)

/-- The canonical CNF for a signed block tests exactly its intended sign. -/
theorem satisfies_literal_iff (σ : ℕ → Bool) (l : Lit) :
    Satisfies σ (f.literal l) ↔ f.eval (read σ l.1) = l.2 := by
  classical
  constructor
  · intro h
    by_contra hn
    have hm : maxterm l.1 (read σ l.1) ∈ f.literal l :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    obtain ⟨i, hi⟩ := (clauseSat_maxterm_iff σ _ _).mp (h _ hm)
    exact hi rfl
  · intro h C hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    apply (clauseSat_maxterm_iff σ _ _).mpr
    by_contra! hsame
    exact (Finset.mem_filter.mp ha).2 ((congrArg f.eval (funext hsame)).symm.trans h)

/-- One output clause takes one maxterm from the substitution for each literal of `C` and
unions them. This distributes a disjunction of the literal CNFs over their conjunctions. -/
def clause (C : Finset Lit) : Formula :=
  (Fintype.piFinset fun l : C => f.literal l.val).image
    (fun cs => Finset.univ.biUnion fun l : C => cs l)

private theorem clauseSat_selected_iff (σ : ℕ → Bool) {C : Finset Lit} (cs : C → Finset Lit) :
    clauseSat σ (Finset.univ.biUnion cs) ↔ ∃ l : C, clauseSat σ (cs l) := by
  constructor
  · rintro ⟨x, hx, hs⟩
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hx
    exact ⟨l, x, hl, hs⟩
  · rintro ⟨l, x, hx, hs⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hx⟩, hs⟩

/-- Substituting a clause preserves its truth under the assignment induced by the blocks. -/
theorem satisfies_clause_iff (σ : ℕ → Bool) (C : Finset Lit) :
    Satisfies σ (f.clause C) ↔ clauseSat (fun x => f.eval (read σ x)) C := by
  classical
  constructor
  · intro h
    by_contra hC
    let bad (l : C) := maxterm l.val.1 (read (k := k) σ l.val.1)
    have hb : bad ∈ Fintype.piFinset (fun l : C => f.literal l.val) := by
      apply Fintype.mem_piFinset.mpr
      intro l
      apply Finset.mem_image_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hl => hC ⟨l.val, l.property, hl⟩⟩
    have hm := Finset.mem_image_of_mem (fun cs => Finset.univ.biUnion cs) hb
    obtain ⟨l, hl⟩ := (clauseSat_selected_iff σ bad).mp (h _ hm)
    obtain ⟨i, hi⟩ := (clauseSat_maxterm_iff σ _ _).mp hl
    exact hi rfl
  · rintro ⟨l, hl, hs⟩ D hD
    obtain ⟨cs, hcs, rfl⟩ := Finset.mem_image.mp hD
    apply (clauseSat_selected_iff σ cs).mpr
    refine ⟨⟨l, hl⟩, ?_⟩
    exact (f.satisfies_literal_iff σ l).mpr hs _ (Fintype.mem_piFinset.mp hcs ⟨l, hl⟩)

/-- Substitute the same Boolean function into each variable using separate blocks, distribute
inside each clause, and take the union of the resulting clause families. -/
def substitute (F : Formula) : Formula := F.biUnion f.clause

/-- An assignment satisfies the substitution exactly when its block values satisfy the input. -/
theorem satisfies_substitute_iff (σ : ℕ → Bool) (F : Formula) :
    Satisfies σ (f.substitute F) ↔ Satisfies (fun x => f.eval (read σ x)) F := by
  constructor
  · intro h C hC
    exact (f.satisfies_clause_iff σ C).mp fun D hD =>
      h D (Finset.mem_biUnion.mpr ⟨C, hC, hD⟩)
  · intro h D hD
    obtain ⟨C, hC, hD⟩ := Finset.mem_biUnion.mp hD
    exact (f.satisfies_clause_iff σ C).mpr (h C hC) D hD

/-- The substituted pebbling formula is unsatisfiable. -/
theorem unsatisfiable_substituted {n : ℕ} (G : Dag n) (σ : ℕ → Bool) :
    ¬ Satisfies σ (f.substitute G.formula) :=
  fun h => G.unsatisfiable _ ((f.satisfies_substitute_iff σ G.formula).mp h)

/-- Each maxterm has at most as many literals as there are block inputs. -/
theorem card_maxterm_le (x : ℕ) (a : Fin k → Bool) : (maxterm x a).card ≤ k :=
  Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- Both signs have fewer than all `2^k` block assignments as falsifiers. -/
theorem card_literal_le (l : Lit) : (f.literal l).card ≤ 2 ^ k - 1 := by
  obtain ⟨a, ha⟩ : ∃ a, f.eval a = l.2 := by
    cases l.2 with
    | false => exact f.hasFalse
    | true => exact f.hasTrue
  have hsub : (Finset.univ.filter fun q => f.eval q ≠ l.2) ⊆ Finset.univ.erase a := by
    intro q hq
    have hn := (Finset.mem_filter.mp hq).2
    exact Finset.mem_erase.mpr ⟨fun he => hn (he.symm ▸ ha), Finset.mem_univ _⟩
  calc
    (f.literal l).card ≤ _ := Finset.card_image_le
    _ ≤ (Finset.univ.erase a).card := Finset.card_le_card hsub
    _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_pi_const, Fintype.card_bool]

/-- The number of distributed clauses is at most the product of the bounds on the
substitutions for the individual literals. -/
theorem card_clause_le (C : Finset Lit) : (f.clause C).card ≤ (2 ^ k - 1) ^ C.card := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _l : C, (2 ^ k - 1) := Finset.prod_le_prod fun l _ => f.card_literal_le l.val
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- A distributed clause contains at most `k` literals for each original signed literal. -/
theorem card_mem_clause_le {C D : Finset Lit} (hD : D ∈ f.clause C) : D.card ≤ C.card * k := by
  obtain ⟨cs, hcs, rfl⟩ := Finset.mem_image.mp hD
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _l : C, k := by
      apply Finset.sum_le_sum
      intro l _
      obtain ⟨a, _, he⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hcs l)
      rw [← he]
      exact card_maxterm_le _ _
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl) |>.trans (by
      rw [Finset.card_univ, Fintype.card_coe])

private theorem arity_ne_zero (b : Block k) : k ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha⟩ := b.hasTrue
  obtain ⟨c, hc⟩ := b.hasFalse
  have he : a = c := funext fun i => i.elim0
  exact Bool.noConfusion (ha.symm.trans ((congrArg b.eval he).trans hc))

/-- Every clause of the substituted pebbling formula has at most `3 * k` literals. -/
theorem card_mem_substituted_le {n : ℕ} (G : Dag n) {D : Finset Lit}
    (hD : D ∈ f.substitute G.formula) : D.card ≤ 3 * k := by
  obtain ⟨C, hC, hD⟩ := Finset.mem_biUnion.mp hD
  exact (f.card_mem_clause_le hD).trans (Nat.mul_le_mul_right _ (G.card_clause_le hC))

/-- A substituted pebbling formula has strictly fewer than `(n+1) * 2^(3*k)` clauses. -/
theorem card_substituted_lt {n : ℕ} (G : Dag n) :
    (f.substitute G.formula).card < (n + 1) * 2 ^ (3 * k) := by
  have hp : 1 < (2 : ℕ) ^ k := Nat.one_lt_pow f.arity_ne_zero (by decide)
  have hpos : 0 < (2 : ℕ) ^ k - 1 := by omega
  have hlt : (2 : ℕ) ^ k - 1 < 2 ^ k := by omega
  have hbound : (f.substitute G.formula).card ≤ (n + 1) * (2 ^ k - 1) ^ 3 := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _C ∈ G.formula, (2 ^ k - 1) ^ 3 := Finset.sum_le_sum fun C hC =>
        (f.card_clause_le C).trans (Nat.pow_le_pow_right hpos (G.card_clause_le hC))
      _ = _ := (Finset.sum_const_nat fun _ _ => rfl).trans (by rw [G.card_formula])
  rw [Nat.mul_comm 3 k, pow_mul]
  exact hbound.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by decide))
    (Nat.succ_pos n))

end Block

/-- Pebbling formulas and their canonical Boolean substitutions, as in Nordström,
*Pebble games, proof complexity, and time-space trade-offs*, LMCS 9(3:15) (2013),
Definitions 2.11 and 2.12, https://arxiv.org/abs/1307.3913; and Ben-Sasson,
Impagliazzo and Wigderson, *Near optimal separation of tree-like and general resolution*,
Combinatorica 24 (2004), 585–603.

`Dag n` represents a finite acyclic graph with a unique sink and in-degree at most two;
its sink supplies nonemptiness. The vertex clause at a source is a positive unit clause.
The pebbling formula is minimally unsatisfiable, has exactly `n + 1` distinct clauses
over exactly `n` variables, and has width at most three. For every nonconstant Boolean
`Block ℓ`, canonical maxterms on disjoint blocks are distributed through each clause.
Substitution preserves the intended semantics, remains unsatisfiable, and has strictly
fewer than `(n + 1) * 2 ^ (3 * ℓ)` clauses, each of width at most `3 * ℓ`.
Clauses and formulas use the finite-set representation, so counts ignore
multiplicity. -/
theorem pebblingFormula_spec {n : ℕ} (G : Dag n) :
    G.formula = insert {(G.sink.val, false)}
      ((Finset.univ : Finset (Fin n)).image fun v =>
        insert (v.val, true) ((G.pred v).image fun u => (u.val, false))) ∧
    (∀ σ : ℕ → Bool, ¬ Satisfies σ G.formula) ∧
    (∀ C ∈ G.formula, ∃ σ : ℕ → Bool, Satisfies σ (G.formula.erase C)) ∧
    G.formula.card = n + 1 ∧
    (∀ x : ℕ, (∃ C ∈ G.formula, ∃ b : Bool, (x, b) ∈ C) ↔ x < n) ∧
    (∀ C ∈ G.formula, C.card ≤ 3) ∧
    (∀ (ℓ : ℕ) (f : Block ℓ),
      Function.Injective (fun p : Fin n × Fin ℓ => Nat.pair p.1.val p.2.val) ∧
      (∀ l : Lit, f.literal l =
        (Finset.univ.filter fun a : Fin ℓ → Bool => f.eval a ≠ l.2).image
          (Block.maxterm l.1)) ∧
      (∀ C : Finset Lit, f.clause C =
        (Fintype.piFinset fun l : C => f.literal l.val).image
          (fun cs => Finset.univ.biUnion fun l : C => cs l)) ∧
      f.substitute G.formula = G.formula.biUnion f.clause ∧
      (∀ (σ : ℕ → Bool) (l : Lit),
        Satisfies σ (f.literal l) ↔ f.eval (Block.read σ l.1) = l.2) ∧
      (∀ σ : ℕ → Bool, Satisfies σ (f.substitute G.formula) ↔
        Satisfies (fun x => f.eval (Block.read σ x)) G.formula) ∧
      (∀ σ : ℕ → Bool, ¬ Satisfies σ (f.substitute G.formula)) ∧
      (f.substitute G.formula).card < (n + 1) * 2 ^ (3 * ℓ) ∧
      (∀ D ∈ f.substitute G.formula, D.card ≤ 3 * ℓ)) := by
  refine ⟨rfl, G.unsatisfiable, fun C hC => G.satisfiable_erase hC, G.card_formula,
    G.occurs_iff_lt, fun C hC => G.card_clause_le hC, fun ℓ f => ⟨?_, fun l => rfl, fun C => rfl,
    rfl, f.satisfies_literal_iff, fun σ => f.satisfies_substitute_iff σ G.formula,
    f.unsatisfiable_substituted G, f.card_substituted_lt G,
    fun D hD => f.card_mem_substituted_le G hD⟩⟩
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

end Cslib.Logic.LegacyPL.Pebbling
