/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ComputerScience.TJoinDominant
public import MathlibExt.Combinatorics.SimpleGraph.PetersenTwoFactorization.Certificates
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin

/-!
# Petersen's two-factor theorem for even-regular multigraphs

Keep all parallel edge IDs. Match vertex slots to incident edges to orient them with
equal incoming and outgoing degrees, without imposing connectivity. Each subsequent
Hall matching from tails to heads removes one incoming and one outgoing edge at each
vertex, so the process partitions the actual edge set into spanning two-factors.

`petersen` works on an arbitrary finite support of IDs; `degree_iff` and `simple_iff`
state the full-graph theorems. A routing table gives a permutation per layer and a
bijection from layer–tail slots onto the support. `complete_prescribed` keeps existing
factors, and `partitions` enumerates all ordered completions by exact removal.
-/
namespace SimpleGraph.PetersenTwoFactorization
open MathlibExt.Combinatorics.Optimization.TJoin (simpleGraphAsMultigraph)
open Finset Function
variable {V E : Type*} (M : EdgeIndexedMultigraph V E)

private lemma distinct_ends {e : E} {a b : V} (ends : M.ends e = s(a, b)) : a ≠ b := by
  rintro rfl; exact M.loopless e _ ends
private lemma ends_count [Fintype V] [DecidableEq V] (e : E) : (univ.filter (fun v :
    V => v ∈ M.ends e)).card = 2 := by
  obtain ⟨a, b, eq⟩ : ∃ a b, M.ends e = s(a, b) := ⟨_, _, (Sym2.mk_fst_out_snd_out _).symm⟩
  have h : univ.filter (fun v : V => v ∈ M.ends e) = {a, b} := by ext v; simp [eq, Sym2.mem_iff]
  exact h ▸ card_pair (distinct_ends M eq)
private lemma incidence_sum [DecidableEq V] {S : Finset E} {a b : E → V} (ends :
    ∀ e ∈ S, M.ends e = s(a e, b e)) (v : V) :
    (incident M S v).card = (fiber S a v).card + (fiber S b v).card := by
  classical
  have eq : incident M S v = fiber S a v ∪ fiber S b v := by
    ext e; simp only [incident, fiber, mem_union, mem_filter]; by_cases em : e ∈ S
    · simp [em, ends e em, Sym2.mem_iff, eq_comm]
    · simp [em]
  have dis : Disjoint (fiber S a v) (fiber S b v) := by
    apply Finset.disjoint_left.mpr
    intro e am bm
    obtain ⟨em, av⟩ := mem_filter.mp am
    exact distinct_ends M (ends e em) (av.trans (mem_filter.mp bm).2.symm)
  rw [eq, card_union_of_disjoint dis]
private lemma regular_marriage {X Y : Type*} [Fintype X] [DecidableEq Y] (S : Finset Y) (t :
    X → Finset Y) {d : ℕ} (pos : 0 < d) (inS : ∀ x, t x ⊆ S) (row : ∀ x, (t x).card =
      d) (col : ∀ y ∈ S, (univ.filter (fun x => y ∈ t x)).card = d) :
    ∃ e : X ≃ ↥S, ∀ x, (e x).val ∈ t x := by
  classical
  have union : univ.biUnion t = S := by
    ext y; constructor
    · intro m; obtain ⟨x, _, h⟩ := mem_biUnion.mp m; exact inS x h
    · intro ys
      obtain ⟨x, xm⟩ := card_pos.mp ((col y ys) ▸ pos)
      exact mem_biUnion.mpr ⟨x, mem_univ _, (mem_filter.mp xm).2⟩
  have count := sum_card_eq_sum_biUnion_card t univ
  simp only [row, sum_const, nsmul_eq_mul, card_univ, union, mem_univ, true_and] at count
  have cnt : Fintype.card X * d = S.card * d := count.trans (by rw [Finset.sum_congr rfl col]; simp)
  have hall (T : Finset X) : T.card ≤ (T.biUnion t).card := by
    have eq := sum_card_eq_sum_biUnion_card t T
    have le (y : Y) (ym : y ∈ T.biUnion t) : (univ.filter (fun i => i ∈ T ∧ y ∈ t i)).card ≤ d := by
      obtain ⟨x, _, m⟩ := mem_biUnion.mp ym
      rw [← col y (inS x m)]
      apply card_le_card; intro z zm; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp zm).2.2⟩
    have hle := Finset.sum_le_sum le
    rw [← eq] at hle
    simp only [row, sum_const, nsmul_eq_mul] at hle; exact Nat.le_of_mul_le_mul_right hle pos
  obtain ⟨f, fi, member⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let pick (x : X) : S := ⟨f x, inS x (member x)⟩
  refine ⟨Equiv.ofBijective pick ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ eq => fi (congrArg (fun q : S => q.val) eq), ?_⟩), member⟩
  simpa using Nat.eq_of_mul_eq_mul_right pos cnt

/-- **Construct a balanced orientation of an even-regular edge set.** Give each
vertex `k` tail slots. In the slot-versus-ID incidence graph, each slot and each ID
has degree `2k`, so Hall matches the slots bijectively to IDs. The opposite endpoints
then supply exactly `k` incoming IDs at each vertex. The graph need not be connected.

Source: van den Heuvel–Toft, [§1, Thms. 1.2 and 1.3, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); this slot-matching proof is derived here. -/
public theorem orient [Finite V] [DecidableEq V] (S : Finset E) (k : ℕ) (reg : ∀ v,
    (incident M S v).card = 2 * k) : ∃ a b, Balanced M S k a b := by
  classical
  let _ := Fintype.ofFinite V
  cases k with
  | zero =>
    have empty : S = ∅ := by
      apply eq_empty_of_forall_notMem; intro e em; have v := Sym2.out_fst_mem (M.ends e)
      have p := card_pos.mpr (show (incident M S (M.ends e).out.1).Nonempty from
        ⟨e, mem_filter.mpr ⟨em, v⟩⟩)
      rw [reg] at p; omega
    subst S; exact ⟨fun e => (M.ends e).out.1, fun e => (M.ends e).out.2, by simp [Balanced, fiber]⟩
  | succ k =>
    let q := k + 1; let t (x : V × Fin q) := incident M S x.1
    have col (e : E) (em : e ∈ S) : (univ.filter fun x : V × Fin q => e ∈ t x).card = 2 * q := by
      have eq : (univ.filter fun x : V × Fin q => e ∈ t x) =
        (univ.filter (fun v : V => v ∈ M.ends e)) ×ˢ (univ : Finset (Fin q)) := by
        ext ⟨v, i⟩; simp [t, incident, em]
      rw [eq, card_product, ends_count, card_univ, Fintype.card_fin]
    -- Match k slots at each vertex to all IDs. Once their tails are fixed,
    -- looplessness and the unsigned degree force the same incoming count.
    obtain ⟨p, pm⟩ := regular_marriage S t (d := 2 * q) (by dsimp [q]; omega)
      (fun x => filter_subset ..) (fun x => reg x.1) col
    let a (e : E) := if em : e ∈ S then (p.symm ⟨e, em⟩).1 else (M.ends e).out.1
    have tailIn (e : E) : a e ∈ M.ends e := by
      by_cases em : e ∈ S
      · have m := pm (p.symm ⟨e, em⟩)
        rw [p.apply_symm_apply] at m; simpa [a, em] using (mem_filter.mp m).2
      · simpa [a, em] using Sym2.out_fst_mem (M.ends e)
    let b (e : E) := Sym2.Mem.other (tailIn e)
    have ends (e : E) (_ : e ∈ S) : M.ends e = s(a e, b e) := (Sym2.other_spec (tailIn e)).symm
    refine ⟨a, b, ends, ?_⟩; intro v; let pick (i : Fin q) := (p (v, i)).val
    have eq : fiber S a v = univ.image pick := by
      ext e; constructor
      · intro m
        obtain ⟨em, av⟩ := mem_filter.mp m; let x := p.symm ⟨e, em⟩; have xv : x.1 = v := by
          simpa [a, em, x] using av
        refine mem_image.mpr ⟨x.2, mem_univ _, ?_⟩
        change (p (v, x.2)).val = e
        rw [← xv]; exact congrArg Subtype.val (p.apply_symm_apply ⟨e, em⟩)
      · intro m
        obtain ⟨i, _, rfl⟩ := mem_image.mp m
        have em := (p (v, i)).prop; exact mem_filter.mpr ⟨em, by simp [a, pick, em]⟩
    have inj : Injective pick := fun i j eq => congrArg Prod.snd (p.injective (Subtype.ext eq))
    have out : (fiber S a v).card = q := by rw [eq, card_image_of_injective _ inj]; simp
    have deg := incidence_sum M ends v; rw [reg, out] at deg; exact ⟨out, by omega⟩

private lemma fiber_mass [DecidableEq V] (S : Finset E) (f : E → V) (X : Finset V) {k : ℕ} (reg :
    ∀ v, (fiber S f v).card = k) : (S.filter (fun e => f e ∈ X)).card = X.card * k := by
  rw [← sum_card_fiberwise_eq_card_filter]; exact sum_const_nat (fun v _ => reg v)

/-- **Extract a permutation layer from balanced fiber counts.** Given two maps on the IDs
and one positive integer `k` such that every vertex is the tail of `k` IDs in `S` and the head
of `k` IDs in `S`, match each tail to a distinct head and a supporting ID. No endpoint
compatibility is assumed here: the permutation may have a fixed point unless the maps come from
an orientation of a loopless graph.

Source: van den Heuvel–Toft, [§1, Thm. 1.3, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2), regular bipartite graphs have a perfect matching. -/
public theorem matching_layer [Finite V] [DecidableEq V] {S : Finset E} {a b : E → V} {k : ℕ}
    (pos : 0 < k) (counts : ∀ v, (fiber S a v).card = k ∧ (fiber S b v).card = k) :
    ∃ σ : Equiv.Perm V, ∃ pick : V → E, ∀ x, pick x ∈ S ∧ a (pick x) = x ∧ b (pick x) = σ x := by
  classical
  let _ := Fintype.ofFinite V; let N (v : V) := (fiber S a v).image b
  -- Parallel edges count separately in the cut inequality, even though the
  -- matching relation N only asks whether a particular head is reachable.
  have hall (X : Finset V) : X.card ≤ (X.biUnion N).card := by
    have sub : S.filter (fun e => a e ∈ X) ⊆ S.filter (fun e => b e ∈ X.biUnion N) := by
      intro e em
      obtain ⟨es, xa⟩ := mem_filter.mp em
      exact mem_filter.mpr ⟨es, mem_biUnion.mpr ⟨a e, xa, mem_image.mpr ⟨e, mem_filter.mpr ⟨es,
        rfl⟩, rfl⟩⟩⟩
    have le := card_le_card sub
    rw [fiber_mass S a X (fun v => (counts v).1), fiber_mass S b _ (fun v => (counts v).2)] at le
    exact Nat.le_of_mul_le_mul_right le pos
  obtain ⟨f, inj, sel⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, rfl⟩)
  have pick (v : V) : ∃ e, e ∈ S ∧ a e = v ∧ b e = σ v := by
    obtain ⟨e, em, h⟩ := mem_image.mp (sel v)
    obtain ⟨es, av⟩ := mem_filter.mp em; exact ⟨e, es, av, h⟩
  exact ⟨σ, fun v => (pick v).choose, fun v => (pick v).choose_spec⟩
private lemma fibers_of_perm [Fintype V] [DecidableEq V] [DecidableEq E] (a b : E → V) (σ :
    Equiv.Perm V) (p : V → E) (at' : ∀ x, a (p x) = x) (to' : ∀ x, b (p x) =
      σ x) : DirectedFactor a b (univ.image p) := by
  intro v; have row : fiber (univ.image p) a v = {p v} := by
    ext e; constructor
    · intro em
      obtain ⟨m, ev⟩ := mem_filter.mp em
      obtain ⟨x, _, rfl⟩ := mem_image.mp m; rw [at'] at ev; subst x; exact mem_singleton_self _
    · intro em
      obtain rfl := mem_singleton.mp em
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), at' _⟩
  have col : fiber (univ.image p) b v = {p (σ.symm v)} := by
    ext e; constructor
    · intro em
      obtain ⟨m, ev⟩ := mem_filter.mp em
      obtain ⟨x, _, rfl⟩ := mem_image.mp m
      rw [to'] at ev; rw [← ev, σ.symm_apply_apply]; exact mem_singleton_self _
    · intro em
      obtain rfl := mem_singleton.mp em
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), (to' _).trans (σ.apply_symm_apply _)⟩
  rw [row, col, card_singleton, card_singleton]; exact ⟨rfl, rfl⟩
private lemma fiber_diff [DecidableEq V] [DecidableEq E] (a : E → V) (S T : Finset E) (v : V) :
    fiber (S \ T) a v = fiber S a v \ fiber T a v := by
  ext e; simp [fiber]; tauto
private lemma drop_fiber [DecidableEq V] [DecidableEq E] {S T : Finset E} (ts : T ⊆ S) (a :
    E → V) (v : V) : (fiber (S \ T) a v).card = (fiber S a v).card - (fiber T a v).card := by
  rw [fiber_diff]; apply card_sdiff_of_subset; exact filter_subset_filter _ ts
private lemma one_layer [Finite V] [DecidableEq V] {S : Finset E} {k : ℕ} {a b : E → V} (bal :
    Balanced M S (k + 1) a b) :
    ∃ T ⊆ S, DirectedFactor a b T ∧ TwoFactor M T := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨σ, p, sel⟩ := matching_layer (Nat.succ_pos k) bal.2; let T := univ.image p
  have sub : T ⊆ S := by intro e m; obtain ⟨x, _, rfl⟩ := mem_image.mp m; exact (sel x).1
  have df := fibers_of_perm a b σ p (fun x => (sel x).2.1) (fun x => (sel x).2.2)
  refine ⟨T, sub, df, ?_⟩
  intro v; rw [incidence_sum M (fun e em => bal.1 e (sub em)) v, (df v).1, (df v).2]
private lemma drop_balanced [DecidableEq V] [DecidableEq E] {S T : Finset E} {k : ℕ} {a b :
    E → V} (bal : Balanced M S (k + 1) a b) (sub : T ⊆ S) (df : DirectedFactor a b T) : Balanced M
      (S \ T) k a b := by
  refine ⟨fun e m => bal.1 e (mem_sdiff.mp m).1, ?_⟩
  intro v
  rw [drop_fiber sub, drop_fiber sub, (bal.2 v).1, (bal.2 v).2, (df v).1, (df v).2]
  exact ⟨rfl, rfl⟩
private lemma part_subset [DecidableEq V] [DecidableEq E] {S : Finset E} {k : ℕ} {F :
    Fin k → Finset E} (fac : Factors M S F) (i : Fin k) : F i ⊆ S := by
  intro e m; rw [← fac.1]; exact mem_biUnion.mpr ⟨i, mem_univ _, m⟩
private lemma prepend [DecidableEq V] [DecidableEq E] {S T : Finset E} (sub : T ⊆ S) (two :
    TwoFactor M T) {k : ℕ} {F : Fin k → Finset E} (fac : Factors M (S \ T) F) : Factors M S
      (Fin.cons T F) := by
  refine ⟨?_, ?_, (Fin.forall_fin_succ).mpr ⟨two, fac.2.2⟩⟩
  · ext e
    simp only [mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases m : e ∈ T
    · simp [m, sub m]
    · have eq := Finset.ext_iff.mp fac.1 e; simpa [m] using eq
  · intro i j ne; cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => exact Finset.disjoint_left.mpr (fun e m em => (mem_sdiff.mp
        (part_subset M fac j em)).2 m)
    | succ i => cases j using Fin.cases with
      | zero => exact Finset.disjoint_left.mpr (fun e em m => (mem_sdiff.mp
        (part_subset M fac i em)).2 m)
      | succ j => exact fac.2.1 (i := i) (j := j) (fun eq => ne (congrArg Fin.succ eq))

/-- **Factorization compatible with any fixed balanced orientation.** Each layer
has one incoming and one outgoing ID per vertex for that *same* orientation. Erasing
a layer reduces both degrees by one, without merging parallel IDs or reversing
an edge to fit a later layer.

Source: van den Heuvel–Toft, [§1, Thms. 1.2–1.3, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); iteration on edge IDs. -/
public theorem directed_decomposition [Finite V] [DecidableEq V] [DecidableEq E] (k : ℕ) {S :
    Finset E} {a b : E → V} (bal : Balanced M S k a b) :
    ∃ F : Fin k → Finset E, Factors M S F ∧ ∀ i, DirectedFactor a b (F i) := by
  induction k generalizing S with
  | zero =>
    have empty : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e em
      have pos := card_pos.mpr (show (fiber S a (a e)).Nonempty from ⟨e, mem_filter.mpr ⟨em, rfl⟩⟩)
      rw [(bal.2 _).1] at pos; omega
    refine ⟨Fin.elim0, ⟨?_, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩; simp [empty]
  | succ k ih =>
    obtain ⟨T, ts, df, two⟩ := one_layer M bal
    obtain ⟨F, fac, layers⟩ := ih (drop_balanced M bal ts df)
    exact ⟨Fin.cons T F, prepend M ts two fac, Fin.forall_fin_succ.mpr ⟨df, layers⟩⟩
private lemma inc_partition [DecidableEq V] [DecidableEq E] {S : Finset E} {I :
    Type*} [Fintype I] {F : I → Finset E} (cover : univ.biUnion F =
      S) (dis : Pairwise fun i j => Disjoint (F i) (F j)) (v : V) : (incident M S v).card =
        ∑ i, (incident M (F i) v).card := by
  have eq : incident M S v = univ.biUnion (fun i => incident M (F i) v) := by
    ext e; simp [incident, ← cover]
  rw [eq, card_biUnion]; intro i _ j _ ne; exact (dis ne).mono (filter_subset ..) (filter_subset ..)

/-- **Petersen's two-factorization theorem, with its converse.** A specified
finite set of loopless multigraph edge IDs is `2k`-regular on the vertex type exactly
when it partitions into `k` labeled spanning two-factors. No connectedness hypothesis
is needed, and the empty partition is handled at degree zero.

Source: J. Petersen, *Die Theorie der regulären graphs* (not read; unverified); van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); repeated deletion yields the full partition. -/
public theorem petersen [Finite V] [DecidableEq V] [DecidableEq E] (S : Finset E) (k : ℕ) :
    (∀ v, (incident M S v).card = 2 * k) ↔ ∃ F : Fin k → Finset E, Factors M S F := by
  constructor
  · intro reg
    obtain ⟨a, b, bal⟩ := orient M S k reg
    obtain ⟨F, p, _⟩ := directed_decomposition M k bal; exact ⟨F, p⟩
  · rintro ⟨F, fac⟩ v
    rw [inc_partition M fac.1 fac.2.1]
    simpa [Nat.mul_comm] using sum_const_nat (fun i (_ : i ∈ univ) => fac.2.2 i v)

/-- **Intrinsic version for the entire edge-indexed multigraph.** The input
regularity is stated with the existing multigraph degree, not degree in its simple
underlying graph, which would forget multiplicities.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2). -/
public theorem degree_iff [Finite V] [Fintype E] [DecidableEq V] [DecidableEq E] (k : ℕ) :
    (∀ v, M.degree v = 2 * k) ↔ ∃ F : Fin k → Finset E, Factors M univ F := by
  rw [← petersen]; have eq (v : V) : (incident M univ v).card = M.degree v := by
    classical simpa [incident] using M.filter_inc_card v
  simp only [eq]

private lemma unique_fiber [DecidableEq V] {T : Finset E} {f : E → V} {v : V} (h :
    (fiber T f v).card = 1) : ∃! e, e ∈ T ∧ f e = v := by
  classical
  obtain ⟨e, eq⟩ := card_eq_one.mp h
  have m : e ∈ fiber T f v := eq ▸ mem_singleton_self _
  refine ⟨e, mem_filter.mp m, ?_⟩
  intro d dm; exact mem_singleton.mp (eq ▸ (show d ∈ fiber T f v from mem_filter.mpr dm))

/-- **Recover permutation cycles without changing a prescribed orientation.**
Every balanced orientation admits a permutation table whose indexed steps have the
same tail and head as that orientation. Selecting parallel IDs happens before taking
permutation cycles, so identical endpoint pairs do not collapse different edges.

Source: van den Heuvel–Toft, [§1, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2), regular bipartite matching; the edge-bijection refinement is derived here. -/
public theorem routing_of_balanced [Finite V] [DecidableEq V] {S : Finset E} {k : ℕ} {a b :
    E → V} (bal : Balanced M S k a b) :
    ∃ D : Routing M S k, ∀ i v, a (D.edge (i, v)).val = v ∧ b (D.edge (i, v)).val = D.next i v := by
  classical
  obtain ⟨F, fac, df⟩ := directed_decomposition M k bal
  have row (i : Fin k) (v : V) := unique_fiber ((df i v).1)
  let pick (i : Fin k) (v : V) := (row i v).exists.choose
  have mem (i : Fin k) (v : V) := (row i v).exists.choose_spec
  have identify {i : Fin k} {v : V} {e : E} (p : e ∈ F i ∧ a e = v) : e = pick i v :=
    (row i v).unique p (mem i v)
  let next (i : Fin k) (v : V) := b (pick i v)
  have perm (i : Fin k) : Bijective (next i) := by
    constructor
    · intro u v eq; have col := unique_fiber ((df i (next i v)).2)
      have label : pick i u = pick i v := col.unique ⟨(mem i u).1, eq⟩ ⟨(mem i v).1, rfl⟩
      exact (mem i u).2.symm.trans ((congrArg a label).trans (mem i v).2)
    · intro y
      obtain ⟨e, ⟨em, ey⟩, _⟩ := unique_fiber ((df i y).2)
      exact ⟨a e, by change b (pick i (a e)) = y; rw [← identify ⟨em, rfl⟩]; exact ey⟩
  -- Disjoint layers recover the layer index from the ID; its tail recovers
  -- the vertex within that layer.
  let num (x : Fin k × V) : S := ⟨pick x.1 x.2, part_subset M fac _ (mem _ _).1⟩
  have labels : Bijective num := by
    constructor
    · rintro ⟨i, u⟩ ⟨j, v⟩ eq; have e : pick i u = pick j v := congrArg Subtype.val eq
      have ij : i = j := by
        by_contra no; have mj : pick i u ∈ F j := by rw [e]; exact (mem j v).1
        exact Finset.disjoint_left.mp (fac.2.1 no) (mem i u).1 mj
      subst j; have uv := (mem i u).2.symm.trans ((congrArg a e).trans (mem i v).2); subst v; rfl
    · intro e; obtain ⟨i, _, em⟩ := mem_biUnion.mp (show e.val ∈ univ.biUnion F from fac.1 ▸ e.prop)
      exact ⟨(i, a e.val), Subtype.ext (identify ⟨em, rfl⟩).symm⟩
  refine ⟨⟨fun i => Equiv.ofBijective (next i) (perm i), Equiv.ofBijective num labels, ?_⟩,
    fun i v => ⟨(mem i v).2, rfl⟩⟩
  intro i v
  change M.ends (pick i v) = s(v, b (pick i v))
  exact (bal.1 _ (num (i, v)).prop).trans (congrArg (fun x => s(x, b (pick i v))) (mem i v).2)


/-- **Decoding the table gives a genuine two-factorization.** Outgoing and
incoming IDs at a vertex are distinct because the graph is loopless. In particular
no successor permutation has a fixed point.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); the permutation-table certificate is derived here. -/
public theorem routing_spec [Fintype V] [DecidableEq V] [DecidableEq E] {S : Finset E} {k : ℕ}
    (D : Routing M S k) : Factors M S (D.layer M) ∧ ∀ i v, D.next i v ≠ v := by
  let p (i : Fin k) (v : V) := (D.edge (i, v)).val
  have inj {i j : Fin k} {v w : V} (eq : p i v = p j w) : (i, v) = (j, w) :=
    D.edge.injective (Subtype.ext eq)
  have der (i : Fin k) (v : V) : D.next i v ≠ v := (distinct_ends M (D.ends i v)).symm
  refine ⟨⟨?_, ?_, ?_⟩, der⟩
  · ext e; constructor
    · intro m
      obtain ⟨i, _, em⟩ := mem_biUnion.mp m
      obtain ⟨v, _, rfl⟩ := mem_image.mp em; exact (D.edge (i, v)).prop
    · intro es
      obtain ⟨⟨i, v⟩, eq⟩ := D.edge.surjective ⟨e, es⟩
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨v, mem_univ _, congrArg Subtype.val eq⟩⟩
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro e ei ej
    obtain ⟨v, _, rfl⟩ := mem_image.mp ei
    obtain ⟨w, _, eq⟩ := mem_image.mp ej; exact ne (congrArg Prod.fst (inj eq.symm))
  · intro i v; have ids : incident M (D.layer M i) v = {p i v, p i ((D.next i).symm v)} := by
      ext e; constructor
      · intro m
        obtain ⟨el, ev⟩ := mem_filter.mp m
        obtain ⟨w, _, rfl⟩ := mem_image.mp el
        rw [D.ends, Sym2.mem_iff] at ev; rcases ev with rfl | eq
        · exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_singleton.mpr (congrArg (p i) (by rw [eq]; simp)))
      · intro m; rcases mem_insert.mp m with rfl | m
        · refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
          change v ∈ M.ends (D.edge (i, v)).val
          rw [D.ends]; exact Sym2.mem_mk_left ..
        · obtain rfl := mem_singleton.mp m
          refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
          have ends : M.ends (p i ((D.next i).symm v)) = s((D.next i).symm v, v) := by
            simpa [p] using D.ends i ((D.next i).symm v)
          rw [ends]; exact Sym2.mem_mk_right ..
    rw [ids]
    apply card_pair
    intro eq
    have vv := congrArg Prod.snd (inj eq)
    exact der i v ((congrArg (D.next i) vv).trans ((D.next i).apply_symm_apply v))

/-- **A prescribed partial factorization always extends on the unused IDs.**
Keep every supplied layer unchanged. If the whole support has degree `2(j+k)` and
the fixed layers already partition a sub-support into `j` two-factors, the exact
complement has a decomposition into `k` further spanning two-factors. No assumption
on how the fixed factors were oriented is required.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); repeated deletion applied after the prescribed layers. -/
public theorem complete_prescribed [Finite V] [DecidableEq V] [DecidableEq E] {S U : Finset E}
    {j k : ℕ} {F : Fin j → Finset E} (sub : U ⊆ S) (old : Factors M U F) (reg : ∀ v,
      (incident M S v).card = 2 * (j + k)) : ∃ H : Fin k → Finset E, Factors M (S \ U) H := by
  apply (petersen M _ k).mp; intro v; have used := (petersen M U j).mpr ⟨F, old⟩ v
  have eq : incident M (S \ U) v = incident M S v \ incident M U v := by
    ext e; simp [incident]; tauto
  rw [eq, card_sdiff_of_subset (show incident M U v ⊆ incident M S v from
    filter_subset_filter _ sub), reg, used]
  omega

/-- **Equivalent permutation certificates for regularity.** Existence of the
table alone is necessary and sufficient for the exact even degree: every slot is
used, the table covers all IDs, and every layer acts bijectively on vertices.

Source: van den Heuvel–Toft, [§1, Thms. 1.2–1.3, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); permutation formulation derived here. -/
public theorem routing_iff [Finite V] [DecidableEq V] (S : Finset E) (k : ℕ) : Nonempty
    (Routing M S k) ↔ ∀ v, (incident M S v).card = 2 * k := by
  classical
  let _ := Fintype.ofFinite V; constructor
  · rintro ⟨D⟩; exact (petersen M S k).mpr ⟨_, (routing_spec M D).1⟩
  · intro reg
    obtain ⟨a, b, bal⟩ := orient M S k reg; obtain ⟨D, _⟩ := routing_of_balanced M bal; exact ⟨D⟩


/-- **Layer degree agrees with the restricted graph's degree.** In particular,
the two-factor predicate is the usual degree-two condition on a spanning subgraph.

Source: van den Heuvel–Toft, [§1, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); finite incidence count. -/
public theorem restrict_degree [DecidableEq V] (T : Finset E) (v : V) :
    (restrict M T).degree v = (incident M T v).card := by
  classical
  rw [← (restrict M T).filter_inc_card v]
  let ids := (univ : Finset ↥T).filter (fun e => (restrict M T).Inc v e)
  have eq : ids.image Subtype.val = incident M T v := by
    ext e; constructor
    · intro m
      obtain ⟨q, qm, rfl⟩ := mem_image.mp m; exact mem_filter.mpr ⟨q.prop, (mem_filter.mp qm).2⟩
    · intro m
      obtain ⟨em, ev⟩ := mem_filter.mp m
      exact mem_image.mpr ⟨⟨e, em⟩, mem_filter.mpr ⟨mem_univ _, ev⟩, rfl⟩
  rw [← eq, card_image_of_injective _ Subtype.val_injective]


/-- **Exactness of the layer candidates.** Every accepted layer and only such
a layer is both a subset of the support and a spanning two-factor.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); checker specification derived here. -/
public theorem mem_candidates [Fintype V] [DecidableEq V] {S T : Finset E} :
    T ∈ candidates M S ↔ T ⊆ S ∧ TwoFactor M T := by
  simp only [candidates, mem_filter, mem_powerset, TwoFactor]

private lemma remove_first [DecidableEq V] [DecidableEq E] {k : ℕ} {F : Fin (k + 1) → Finset E}
    {S : Finset E} (fac : Factors M S F) : Factors M (S \ F 0) (fun i => F i.succ) := by
  refine ⟨?_, fun i j ne => fac.2.1 (Fin.succ_injective _ |>.ne ne), fun i => fac.2.2 i.succ⟩
  ext e; constructor
  · intro m
    obtain ⟨i, _, em⟩ := mem_biUnion.mp m
    exact mem_sdiff.mpr ⟨part_subset M fac i.succ em, fun first => Finset.disjoint_left.mp
      (fac.2.1 (Fin.succ_ne_zero i)) em first⟩
  · intro m; obtain ⟨es, out⟩ := mem_sdiff.mp m; obtain ⟨j, _, em⟩ := mem_biUnion.mp (fac.1 ▸ es)
    cases j using Fin.cases with
    | zero => exact (out em).elim
    | succ i => exact mem_biUnion.mpr ⟨i, mem_univ _, em⟩

/-- **Completeness as well as soundness of the enumeration.** Membership agrees
with exact partition and spanning-degree conditions. Thus a failed search on an
irregular support cannot be mistaken for failure of the existence theorem.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); certificate enumeration specification derived here. -/
public theorem mem_partitions [Fintype V] [DecidableEq V] [DecidableEq E] {k : ℕ} {S :
    Finset E} {F : Fin k → Finset E} : F ∈ partitions M k S ↔ Factors M S F := by
  induction k generalizing S with
  | zero =>
    have id : F = Fin.elim0 := funext (fun i => i.elim0)
    by_cases h : S = ∅
    · subst S; simp [partitions, id, Factors, Pairwise]
    · simp [partitions, h, Factors, Ne.symm h]
  | succ k ih =>
    rw [partitions, mem_biUnion]; constructor
    · rintro ⟨T, tm, m⟩
      obtain ⟨tail, hm, rfl⟩ := mem_image.mp m; obtain ⟨ts, two⟩ := (mem_candidates M).mp tm
      exact prepend M ts two (ih.mp hm)
    · intro fac; refine ⟨F 0, (mem_candidates M).mpr ⟨part_subset M fac 0, fac.2.2 0⟩, ?_⟩
      exact mem_image.mpr ⟨fun i => F i.succ, ih.mpr (remove_first M fac), funext
        (fun i => Fin.cases rfl (fun _ => rfl) i)⟩

/-- **The enumeration accepts exactly the regular supports.** This is a finite
check on the actual edge labels, not just an equality for an orientation matrix.
No polynomial running time is claimed for exhaustive subset enumeration.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); exact finite decision derived here. -/
public theorem partitions_nonempty [Fintype V] [DecidableEq V] [DecidableEq E] (S : Finset E)
    (k : ℕ) : (partitions M k S).Nonempty ↔ ∀ v, (incident M S v).card = 2 * k := by
  rw [petersen]
  exact ⟨fun ⟨F, m⟩ => ⟨F, (mem_partitions M).mp m⟩, fun ⟨F, h⟩ => ⟨F, (mem_partitions M).mpr h⟩⟩

/-- **Removal recurrence for the number of ordered factorizations.** Distinct
first layers have disjoint sets of completions and prepending a fixed layer is
injective. This counts labeled factors and labeled edge IDs, without an extra
multiplicity for the two orientations of each undirected cycle.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); counting by the first deleted layer is derived here. -/
public theorem count_succ [Fintype V] [DecidableEq V] [DecidableEq E] (S : Finset E) (k : ℕ) :
    (partitions M (k + 1) S).card = ∑ T ∈ candidates M S, (partitions M k (S \ T)).card := by
  rw [partitions, card_biUnion]
  · apply sum_congr rfl; intro T _; apply card_image_of_injective
    intro p q eq; exact funext (fun i => congrFun eq i.succ)
  · intro A _ B _ ne
    apply Finset.disjoint_left.mpr
    intro F am bm; obtain ⟨p, _, pa⟩ := mem_image.mp am; obtain ⟨q, _, qb⟩ := mem_image.mp bm
    exact ne (congrFun (pa.trans qb.symm) 0)

/-- **Orient any supplied factorization without changing its layers.** Each
spanning two-factor can be routed as a permutation on the original vertices, and
the resulting layer tables assemble to a single edge bijection. Thus the stronger
table representation does not lose any valid undirected factor partition.

Source: van den Heuvel–Toft, [§1, pp. 1–2](https://arxiv.org/pdf/2510.11486v2#page=2); layerwise orientation and edge-ID assembly derived here. -/
public theorem routing_of_factors [Fintype V] [DecidableEq V] [DecidableEq E] {k : ℕ} {S :
    Finset E} {F : Fin k → Finset E} (fac : Factors M S F) :
    ∃ D : Routing M S k, D.layer M = F := by
  classical
  have each (i : Fin k) : Nonempty (Routing M (F i) 1) :=
    (routing_iff M (F i) 1).mpr (fun v => fac.2.2 i v)
  let P (i : Fin k) := Classical.choice (each i)
  let slot (x : Fin k × V) : S := ⟨((P x.1).edge (0, x.2)).val, part_subset M fac _ ((P x.1).edge
    (0, x.2)).prop⟩
  have bij : Bijective slot := by
    constructor
    · rintro ⟨i, v⟩ ⟨j, w⟩ eq; have labels := congrArg (fun e : S => e.val) eq
      change ((P i).edge (0, v)).val = ((P j).edge (0, w)).val at labels
      have ij : i = j := by
        by_contra ne; have m : ((P i).edge (0, v)).val ∈ F j := labels ▸ ((P j).edge (0, w)).prop
        exact Finset.disjoint_left.mp (fac.2.1 ne) ((P i).edge (0, v)).prop m
      subst j
      have vw := congrArg Prod.snd ((P i).edge.injective (Subtype.ext labels))
      exact Prod.ext rfl vw
    · intro e; have es : e.val ∈ univ.biUnion F := by rw [fac.1]; exact e.prop
      obtain ⟨i, _, em⟩ := mem_biUnion.mp es
      obtain ⟨⟨j, v⟩, eq⟩ := (P i).edge.surjective ⟨e.val, em⟩
      have zero : j = 0 := Fin.ext (by omega)
      subst j; exact ⟨(i, v), Subtype.ext (congrArg (fun q : F i => q.val) eq)⟩
  let D : Routing M S k := ⟨fun i => (P i).next 0, Equiv.ofBijective slot bij, fun i v =>
    (P i).ends 0 v⟩
  refine ⟨D, funext ?_⟩; intro i; ext e; constructor
  · intro em; obtain ⟨v, _, rfl⟩ := mem_image.mp em; exact ((P i).edge (0, v)).prop
  · intro em
    obtain ⟨⟨j, v⟩, eq⟩ := (P i).edge.surjective ⟨e, em⟩
    have zero : j = 0 := Fin.ext (by omega); subst j
    exact mem_image.mpr ⟨v, mem_univ _, congrArg Subtype.val eq⟩

/-- **Size of each spanning two-factor.** On a finite vertex type a two-regular
loopless edge set has exactly one edge ID per vertex in total, even in disconnected
multigraphs with parallel edges.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); count the slots of a single permutation layer. -/
public theorem factor_card [Fintype V] [DecidableEq V] {T : Finset E} (two : TwoFactor M T) :
    T.card = Fintype.card V := by
  obtain ⟨D⟩ := (routing_iff M T 1).mpr (fun v => two v)
  simpa using (Fintype.card_congr D.edge).symm

/-- **No dead ends after removing any candidate from a regular support.** With
positive remaining degree, every candidate first layer admits at least one full
completion on the precise complement of its IDs.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2); residual regularity derived here. -/
public theorem every_choice_completes [Fintype V] [DecidableEq V] [DecidableEq E] {S T :
    Finset E} {k : ℕ} (reg : ∀ v, (incident M S v).card =
      2 * (k + 1)) (tm : T ∈ candidates M S) : (partitions M k (S \ T)).Nonempty := by
  obtain ⟨sub, two⟩ := (mem_candidates M).mp tm
  have one : Factors M T (fun _ : Fin 1 => T) := ⟨by simp, fun i j ne => (ne
    (Subsingleton.elim i j)).elim, fun _ => two⟩
  obtain ⟨F, fac⟩ := complete_prescribed M sub one (show ∀ v, (incident M S v).card =
    2 * (1 + k) by simpa [Nat.add_comm] using reg)
  exact ⟨F, (mem_partitions M).mpr fac⟩


/-- **Petersen's theorem on ordinary simple graphs.** Regularity uses Mathlib's
vertex degree. The partition is of the actual edge set and not just an abstract
union of two-regular graphs on potentially different labels.

Source: van den Heuvel–Toft, [§1, Thm. 1.2, p. 2](https://arxiv.org/pdf/2510.11486v2#page=2). -/
public theorem simple_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : (∀ v, G.degree v = 2 * k) ↔ ∃ F : Fin k →
      Finset G.edgeSet, Factors (simpleGraphAsMultigraph G) univ F := by
  rw [← petersen]
  have eq (v : V) : (incident (simpleGraphAsMultigraph G) univ v).card = G.degree v := by
    classical
    let L := incident (simpleGraphAsMultigraph G) univ v
    have ids : L.image Subtype.val = G.incidenceFinset v := by
      ext e; constructor
      · intro m
        obtain ⟨p, pm, rfl⟩ := mem_image.mp m
        exact mem_incidenceFinset.mpr ((G.edge_mem_incidenceSet_iff (e :=
          p)).mpr (mem_filter.mp pm).2)
      · intro m
        have inc := mem_incidenceFinset.mp m; let p : G.edgeSet := ⟨e, G.incidenceSet_subset v inc⟩
        exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, (G.edge_mem_incidenceSet_iff (e :=
          p)).mp inc⟩, rfl⟩
    have sz := congrArg Finset.card ids
    rw [card_image_of_injective _ Subtype.val_injective, G.card_incidenceFinset_eq_degree] at sz
    exact sz
  simp only [eq]

end SimpleGraph.PetersenTwoFactorization
