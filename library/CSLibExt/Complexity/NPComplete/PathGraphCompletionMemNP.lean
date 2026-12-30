/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathGraphCompletionDefs
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import MathlibExt.Combinatorics.SimpleGraph.WalkPath
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Sort

/-!
# Path graph completion belongs to NP

Root the host tree and mark the highest node of each path, its apex. Two paths intersect
exactly when one contains the other's apex. We therefore record only marked nodes on the
root paths to the two endpoints, numbered in order of increasing depth. Checking that chains
agree below each shared label lets us reconstruct a tree by taking the largest smaller label
as parent. The part of each chain at or above its apex *number* gives one arm of the path.

Only input edge endpoints need rows: omitted vertices get disjoint singleton paths. This
keeps the certificate short even for a binary vertex count and an arbitrarily large host.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion

open _root_.SimpleGraph
open MetaMathlibExt BitstringEncoding
open IntervalGraphCompletionLineGraphs (Pair listed fill_bound support fills)
open Cslib.Complexity.PolynomialEncoding FrameLoop

public abbrev Fork := ℕ × List ℕ × List ℕ
public abbrev Row := ℕ × Fork
private abbrev Cert := List Pair × List Row

private def Good (p : Fork) : Prop :=
  p.1 ∈ p.2.1 ∧ p.1 ∈ p.2.2 ∧ ∀ z ∈ p.2.1, z ∈ p.2.2 → z ≤ p.1

@[expose] public def Before (A B : List ℕ) : Prop :=
  ∀ z ∈ A, z ∈ B → ∀ x ∈ A, x < z → x ∈ B

private def Agree (p q : Fork) : Prop :=
  Before p.2.1 q.2.1 ∧ Before p.2.1 q.2.2 ∧ Before p.2.2 q.2.1 ∧ Before p.2.2 q.2.2

private def Hit (p : Fork) (z : ℕ) : Prop := p.1 ≤ z ∧ (z ∈ p.2.1 ∨ z ∈ p.2.2)

private def Meet (p q : Fork) : Prop := Hit p q.1 ∨ Hit q p.1

private def Checks (E F : List Pair) (L : List Row) : Prop :=
  (∀ e ∈ E, (∃ x ∈ L, x.1 = e.1) ∧ ∃ y ∈ L, y.1 = e.2) ∧
  ∀ x ∈ L, Good x.2 ∧ ∀ y ∈ L, Agree x.2 y.2 ∧ (x.1 ≠ y.1 →
    (listed E x.1 y.1 → Meet x.2 y.2) ∧ (Meet x.2 y.2 → listed E x.1 y.1 ∨ listed F x.1 y.1))

private theorem apex {p : Fork} (h : Good p) : Hit p p.1 := ⟨le_rfl, .inl h.1⟩

private theorem lower {p q : Fork} (h : Agree p q) (hp : Good p) {z : ℕ}
    (a : Hit p z) (b : Hit q z) (le : q.1 ≤ p.1) : Hit q p.1 := by
  rcases a.1.eq_or_lt with eq | lt
  · rwa [eq]
  refine ⟨le, ?_⟩
  rcases a.2 with u | u <;> rcases b.2 with v | v
  · exact .inl (h.1 _ u v _ hp.1 lt)
  · exact .inr (h.2.1 _ u v _ hp.1 lt)
  · exact .inl (h.2.2.1 _ u v _ hp.2.1 lt)
  · exact .inr (h.2.2.2 _ u v _ hp.2.1 lt)

/-! ### Recovering a tree from compatible chains -/

@[expose] public def ChainOf (L : List Row) (A : List ℕ) : Prop :=
  ∃ x ∈ L, A = x.2.2.1 ∨ A = x.2.2.2

public theorem host (L : List Row) (N : ℕ)
    (agree : ∀ A B, ChainOf L A → ChainOf L B → Before A B) :
    ∃ T : SimpleGraph (Fin (N + 1)), T.IsTree ∧
      ∀ A, ChainOf L A → ∀ a z : Fin (N + 1), a.val ∈ A → z.val ∈ A → a.val ≤ z.val →
        ∃ p : T.Walk z a, p.IsPath ∧ ∀ i, i ∈ p.support ↔
          i.val ∈ A ∧ a.val ≤ i.val ∧ i.val ≤ z.val := by
  classical
  let pred (x y : ℕ) := ∃ B, ChainOf L B ∧ x ∈ B ∧ y ∈ B
  let par (x : Fin (N + 1)) : Fin (N + 1) :=
    ⟨Nat.findGreatest (pred x) (x.val - 1), lt_of_le_of_lt (Nat.findGreatest_le _)
      (lt_of_le_of_lt (Nat.sub_le _ _) x.isLt)⟩
  have step (x : Fin (N + 1)) (hx : x ≠ 0) : (par x).val < x.val := by
    have e : x.val ≠ 0 := fun h => hx (Fin.ext h)
    exact lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
  let R : TreewidthDuality.ParentTree := ⟨Fin (N + 1), 0, par, Fin.val, rfl, step⟩
  refine ⟨R.graph, R.isTree, ?_⟩
  intro A hA a z ha hz haz
  induction z using WellFounded.induction (measure (fun x : Fin (N + 1) => x.val)).wf with
  | h z ih =>
    rcases haz.eq_or_lt with e | lt
    · obtain rfl := Fin.ext e
      refine ⟨.nil, .nil, fun i => ?_⟩
      simp only [Walk.support_nil, List.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨ha, le_rfl, le_rfl⟩, fun h => Fin.ext (le_antisymm h.2.2 h.2.1)⟩
    have ne : z ≠ 0 := by intro h; simp [h] at lt
    have down := step z ne
    have prev (y : ℕ) (hy : y ∈ A) (hl : y < z.val) : y ≤ (par z).val :=
      Nat.le_findGreatest (by omega) ⟨A, hA, hz, hy⟩
    have hp : pred z (par z) := Nat.findGreatest_spec (m := a.val) (by omega) ⟨A, hA, hz, ha⟩
    obtain ⟨B, hB, hb, hb'⟩ := hp
    obtain ⟨p, path, mem⟩ := ih (par z) down (agree B A hB hA _ hb hz _ hb' down) (prev _ ha lt)
    have adj : R.graph.Adj z (par z) := R.adj_parent (t := z) ne
    refine ⟨p.cons adj, path.cons (fun h => down.not_ge ((mem z).mp h).2.2), fun i => ?_⟩
    rw [Walk.support_cons, List.mem_cons, mem]
    constructor
    · rintro (rfl | ⟨hi, h, h'⟩)
      · exact ⟨hz, lt.le, le_rfl⟩
      · exact ⟨hi, h, h'.trans down.le⟩
    · rintro ⟨hi, h, h'⟩
      exact h'.eq_or_lt.imp Fin.ext fun hlt => ⟨hi, h, prev _ hi hlt⟩

private def Realized {m : ℕ} (T : SimpleGraph (Fin m)) (P : Finset (Fin m)) : Prop :=
  ∃ (a b : Fin m) (p : T.Walk a b), p.IsPath ∧ p.support.toFinset = P

open Classical in
private theorem realize {L : List Row} (n : ℕ)
    (ok : ∀ x ∈ L, Good x.2) (agree : ∀ x ∈ L, ∀ y ∈ L, Agree x.2 y.2) :
    ∃ (b : ℕ) (T : SimpleGraph (Fin (b + n + 1))), T.IsTree ∧
      ∀ x ∈ L, (∀ z, Hit x.2 z → z < b) ∧
        Realized T (Finset.univ.filter fun i => Hit x.2 i.val) := by
  classical
  let U := (L.flatMap fun x => x.2.2.1 ++ x.2.2.2).toFinset
  let b := U.sup id + 1
  have bound (A) (h : ChainOf L A) (z) (hz : z ∈ A) : z < b := by
    obtain ⟨x, hx, h | h⟩ := h
    all_goals
      subst A
      apply Nat.lt_succ_of_le (Finset.le_sup (f := id) (b := z) ?_)
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨x, hx, by simp [hz]⟩)
  obtain ⟨T, tree, arm⟩ := host L (b + n) (by
    rintro _ _ ⟨x, hx, rfl | rfl⟩ ⟨y, hy, rfl | rfl⟩
    · exact (agree x hx y hy).1
    · exact (agree x hx y hy).2.1
    · exact (agree x hx y hy).2.2.1
    · exact (agree x hx y hy).2.2.2)
  refine ⟨b, T, tree, ?_⟩
  intro x hx
  obtain ⟨hl, hr, hm⟩ := ok x hx
  have l : ChainOf L x.2.2.1 := ⟨x, hx, .inl rfl⟩
  have r : ChainOf L x.2.2.2 := ⟨x, hx, .inr rfl⟩
  have small := bound _ l _ hl
  let a : Fin (b + n + 1) := ⟨x.2.1, by omega⟩
  have side (A) (hA : ChainOf L A) (ha : a.val ∈ A) :
      ∃ z, ∃ p : T.Walk z a, p.IsPath ∧ ∀ i, i ∈ p.support ↔ i.val ∈ A ∧ a.val ≤ i.val := by
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image A.toFinset id ⟨_, List.mem_toFinset.mpr ha⟩
    have top (i) (hi : i ∈ A) : i ≤ k := hmax _ (List.mem_toFinset.mpr hi)
    have hkb := bound _ hA _ (List.mem_toFinset.mp hk)
    obtain ⟨p, hp, mem⟩ := arm A hA a ⟨k, by omega⟩ ha (List.mem_toFinset.mp hk) (top _ ha)
    exact ⟨_, p, hp, fun i => (mem i).trans ⟨fun h => ⟨h.1, h.2.1⟩,
      fun h => ⟨h.1, h.2, top _ h.1⟩⟩⟩
  obtain ⟨u, p, hp, mp⟩ := side _ l hl
  obtain ⟨v, q, hq, mq⟩ := side _ r hr
  refine ⟨fun z hz => hz.2.elim (bound _ l z) (bound _ r z), u, v, p.append q.reverse,
    Walk.isPath_append_of_isPath hp hq.reverse ?_, ?_⟩
  · intro i hi hj
    rw [Walk.support_reverse, List.mem_reverse, mq] at hj
    exact Fin.ext (le_antisymm (hm _ ((mp i).mp hi).1 hj.1) hj.2)
  · apply Finset.ext
    intro i
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    simp only [List.mem_toFinset, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse, mp, mq, Hit, a]
    tauto

private theorem sound {n K : ℕ} {E F : List Pair} {L : List Row}
    (hc : Checks E F L) (hk : F.length ≤ K) : PathGraphCompletionFeasible (n, E, K) := by
  classical
  obtain ⟨cov, rows⟩ := hc
  obtain ⟨b, T, ht, paths⟩ := realize n (fun x hx => (rows x hx).1)
    (fun x hx y hy => ((rows x hx).2 y hy).1)
  let fresh (v : Fin n) : Fin (b + n + 1) := ⟨b + v.val, by omega⟩
  let Has (v : Fin n) := ∃ x ∈ L, x.1 = v.val
  have pick (v : Fin n) : ∃ P : Finset (Fin (b + n + 1)), Realized T P ∧
      ((¬ Has v ∧ P = {fresh v}) ∨ ∃ x ∈ L, x.1 = v.val ∧ ∀ i, i ∈ P ↔ Hit x.2 i.val) := by
    by_cases hv : Has v
    · obtain ⟨x, hx, eq⟩ := hv
      exact ⟨_, (paths x hx).2, .inr ⟨x, hx, eq, by simp⟩⟩
    · exact ⟨{fresh v}, ⟨fresh v, fresh v, .nil, .nil, by simp⟩, .inl ⟨hv, rfl⟩⟩
  choose P hp sel using pick
  let H : SimpleGraph (Fin n) := {
    Adj := fun u v => u ≠ v ∧ (P u ∩ P v).Nonempty
    symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩ }
  let G := Cslib.Complexity.Karp.edgeGraph n E
  have adj (u v : Fin n) (ne : u ≠ v) : G.Adj u v ↔ listed E u v :=
    (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right ne)
  have high {u : Fin n} {i} (hi : i ∈ P u) (big : b ≤ i.val) : i.val = b + u.val := by
    rcases sel u with ⟨-, e⟩ | ⟨x, hx, -, mem⟩
    · rw [e, Finset.mem_singleton] at hi
      rw [hi]
    · exact (big.not_gt ((paths x hx).1 _ ((mem i).mp hi))).elim
  refine ⟨H, ?_, le_trans (fill_bound (G := G) (H := H) ?_) hk,
    _, T, ht, P, hp, fun u v ne => and_iff_right ne⟩
  · intro u v h
    have he := (adj u v h.ne).mp h
    have cover : Has u ∧ Has v := by
      rcases he with e | e
      · exact cov _ e
      · exact (cov _ e).symm
    rcases sel u with ⟨nh, -⟩ | ⟨x, hx, ex, mx⟩
    · exact (nh cover.1).elim
    rcases sel v with ⟨nh, -⟩ | ⟨y, hy, ey, my⟩
    · exact (nh cover.2).elim
    have tests := ((rows x hx).2 y hy).2
    rw [ex, ey] at tests
    have meet := (tests (Fin.val_injective.ne h.ne)).1 he
    obtain ⟨z, hu, hv⟩ : ∃ z, Hit x.2 z ∧ Hit y.2 z :=
      meet.elim (fun h => ⟨_, h, apex (rows y hy).1⟩) (fun h => ⟨_, apex (rows x hx).1, h⟩)
    have bound := (paths x hx).1 _ hu
    let i : Fin (b + n + 1) := ⟨z, by omega⟩
    exact ⟨h.ne, i, Finset.mem_inter.mpr ⟨(mx i).mpr hu, (my i).mpr hv⟩⟩
  · rintro u v ⟨ne, i, hi⟩ hg
    obtain ⟨hu, hv⟩ := Finset.mem_inter.mp hi
    have small : i.val < b := by
      by_contra! big
      exact ne (Fin.ext (Nat.add_left_cancel ((high hu big).symm.trans (high hv big))))
    rcases sel u with ⟨-, e⟩ | ⟨x, hx, ex, mx⟩
    · rw [e, Finset.mem_singleton] at hu
      exact (small.not_ge (hu ▸ Nat.le_add_right b u.val)).elim
    rcases sel v with ⟨-, e⟩ | ⟨y, hy, ey, my⟩
    · rw [e, Finset.mem_singleton] at hv
      exact (small.not_ge (hv ▸ Nat.le_add_right b v.val)).elim
    have a := (mx i).mp hu
    have c := (my i).mp hv
    have meet : Meet x.2 y.2 := (le_total x.2.1 y.2.1).imp
      (lower ((rows y hy).2 x hx).1 (rows y hy).1 c a)
      (lower ((rows x hx).2 y hy).1 (rows x hx).1 a c)
    have tests := ((rows x hx).2 y hy).2
    rw [ex, ey] at tests
    exact ((tests (Fin.val_injective.ne ne)).2 meet).resolve_left (mt (adj u v ne).mpr hg)

/-! ### Compressing paths in an arbitrary tree -/

section Tree

variable {m : ℕ} {T : SimpleGraph (Fin m)} {r o u : Fin m}

@[expose] public def RootPath (T : SimpleGraph (Fin m)) (r : Fin m) (A : Finset (Fin m)) : Prop :=
  ∃ u, ∃ p : T.Walk r u, p.IsPath ∧ p.support.toFinset = A

public theorem depth (tree : T.IsTree) {p : T.Walk r u} (hp : p.IsPath) :
    T.dist r u = p.length := by
  obtain ⟨q, hq, eq⟩ := tree.connected.exists_path_of_dist r u
  rw [(tree.existsUnique_path r u).unique hp hq, eq]

public theorem split_depth (tree : T.IsTree) {p : T.Walk r o} {q : T.Walk o u}
    (path : (p.append q).IsPath) (z : Fin m) :
    (z ∈ p.support → z = o ∨ T.dist r z < T.dist r o) ∧
    (z ∈ q.support → z = o ∨ T.dist r o < T.dist r z) := by
  have hp := path.of_append_left
  constructor
  · intro hz
    refine or_iff_not_imp_left.mpr fun ne => ?_
    have pos := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne ne :
      ¬ (p.dropUntil z hz).Nil)
    have eq := congrArg Walk.length (p.take_spec hz)
    rw [Walk.length_append] at eq
    rw [depth tree hp, depth tree (hp.takeUntil hz)]
    omega
  · intro hz
    refine or_iff_not_imp_left.mpr fun ne => ?_
    have pos := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (Ne.symm ne) :
      ¬ (q.takeUntil z hz).Nil)
    have h : (p.append (q.takeUntil z hz)).IsPath := by
      apply Walk.IsPath.of_append_left (q := q.dropUntil z hz)
      rwa [← Walk.append_assoc, q.take_spec]
    rw [depth tree hp, depth tree h, Walk.length_append]
    omega

public theorem shared (tree : T.IsTree) {A B : Finset (Fin m)}
    (ha : RootPath T r A) (hb : RootPath T r B) {x z : Fin m}
    (xa : x ∈ A) (za : z ∈ A) (zb : z ∈ B) (le : T.dist r x ≤ T.dist r z) : x ∈ B := by
  obtain ⟨a, p, hp, rfl⟩ := ha
  obtain ⟨b, q, hq, rfl⟩ := hb
  simp only [List.mem_toFinset] at xa za zb ⊢
  have same := (tree.existsUnique_path r z).unique (hp.takeUntil za) (hq.takeUntil zb)
  apply q.support_takeUntil_subset_support zb
  rw [← same]
  have path : ((p.takeUntil z za).append (p.dropUntil z za)).IsPath := by rwa [p.take_spec]
  have mem : x ∈ ((p.takeUntil z za).append (p.dropUntil z za)).support := by rwa [p.take_spec]
  rcases (Walk.mem_support_append_iff ..).mp mem with yes | after
  · exact yes
  have eq := ((split_depth tree path x).2 after).resolve_right
    le.not_gt
  exact eq.symm ▸ Walk.end_mem_support _

private theorem branches (tree : T.IsTree) (r : Fin m) {P : Finset (Fin m)} (h : Realized T P) :
    ∃ (o : Fin m) (A B : Finset (Fin m)), RootPath T r A ∧ RootPath T r B ∧ o ∈ A ∧ o ∈ B ∧
      (∀ z ∈ A, z ∈ B → z = o ∨ T.dist r z < T.dist r o) ∧
      ∀ z, z ∈ P ↔ T.dist r o ≤ T.dist r z ∧ (z ∈ A ∨ z ∈ B) := by
  obtain ⟨a, b, p, hp, rfl⟩ := h
  obtain ⟨q, hq⟩ := tree.connected.exists_isPath r a
  obtain ⟨o, hm, ho, first⟩ := q.exists_mem_support_forall_mem_support_imp_eq p.support.toFinset
    ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support, q.end_mem_support⟩⟩
  have mem := List.mem_toFinset.mp hm
  let g := q.takeUntil o ho
  let l := p.takeUntil o mem
  let d := p.dropUntil o mem
  have hg : g.IsPath := hq.takeUntil ho
  have hl : l.IsPath := hp.takeUntil mem
  have hd : d.IsPath := hp.dropUntil mem
  have left : (g.append l.reverse).IsPath := Walk.isPath_append_of_isPath hg hl.reverse (by
    intro z hz h
    rw [Walk.support_reverse, List.mem_reverse] at h
    exact first z (List.mem_toFinset.mpr (p.support_takeUntil_subset_support mem h)) hz)
  have right : (g.append d).IsPath := Walk.isPath_append_of_isPath hg hd (by
    intro z hz h
    exact first z (List.mem_toFinset.mpr (p.support_dropUntil_subset_support mem h)) hz)
  refine ⟨o, _, _, ⟨a, _, left, rfl⟩, ⟨b, _, right, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact List.mem_toFinset.mpr (Walk.support_subset_support_append_left _ _ g.end_mem_support)
  · exact List.mem_toFinset.mpr (Walk.support_subset_support_append_left _ _ g.end_mem_support)
  · intro z hz hz'
    simp only [List.mem_toFinset, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hz hz'
    have pre := (split_depth tree right z).1
    rcases hz with h | h
    · exact pre h
    rcases hz' with h' | h'
    · exact pre h'
    have lp : (l.append d).IsPath := by simpa only [l, d, p.take_spec] using hp
    have dis := ((Walk.isPath_append l d).mp lp).2.2
    rw [← d.cons_tail_support] at h'
    exact .inl ((List.mem_cons.mp h').resolve_right (dis h))
  · intro z
    have eq : z ∈ p.support ↔ z ∈ l.support ∨ z ∈ d.support := by
      rw [← Walk.mem_support_append_iff, show l.append d = p from p.take_spec mem]
    simp only [List.mem_toFinset, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse, eq]
    constructor
    · intro hz
      refine ⟨?_, by tauto⟩
      have e : z = o ∨ T.dist r o < T.dist r z := hz.elim
        (fun h => (split_depth tree left z).2 (by simpa using h))
        (split_depth tree right z).2
      exact e.elim (fun h => h ▸ le_rfl) LT.lt.le
    · rintro ⟨le, hz⟩
      have pre (h : z ∈ g.support) : z ∈ l.support := by
        rw [((split_depth tree right z).1 h).resolve_right le.not_gt]
        exact l.end_mem_support
      tauto

-- Only the order on the finite set of marked points matters. Break ties by vertex index.
public theorem number (D : Finset (Fin m)) (d : Fin m → ℕ) :
    ∃ f : Fin m → ℕ, (∀ z ∈ D, f z < D.card) ∧ Set.InjOn f D ∧
      ∀ x ∈ D, ∀ y ∈ D, f x ≤ f y → d x ≤ d y := by
  let key (z : Fin m) := d z * m + z.val
  have strict (x y) (h : d x < d y) : key x < key y := by
    have hmul := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at hmul
    unfold key
    omega
  let U := D.image key
  let σ := (U.orderIsoOfFin rfl).symm
  let f (z : Fin m) := if h : key z ∈ U then (σ ⟨_, h⟩).val else 0
  have mem (x) (hx : x ∈ D) : key x ∈ U := Finset.mem_image_of_mem key hx
  have cmp (x) (hx : x ∈ D) (y) (hy : y ∈ D) (le : f x ≤ f y) : key x ≤ key y := by
    simpa only [f, dite_eq_left (mem _ hx), dite_eq_left (mem _ hy), ← Fin.le_def,
      σ.le_iff_le, Subtype.mk_le_mk] using le
  have mono (x) (hx : x ∈ D) (y) (hy : y ∈ D) (le : f x ≤ f y) : d x ≤ d y :=
    le_of_not_gt fun h => (strict _ _ h).not_ge (cmp _ hx _ hy le)
  refine ⟨f, fun z hz => ?_, ?_, mono⟩
  · rw [show f z = (σ ⟨_, mem z hz⟩).val from dite_eq_left (mem _ hz)]
    exact (Fin.isLt _).trans_le Finset.card_image_le
  · intro x hx y hy eq
    have e := le_antisymm (cmp _ hx _ hy eq.le) (cmp _ hy _ hx eq.ge)
    have de := le_antisymm (mono _ hx _ hy eq.le) (mono _ hy _ hx eq.ge)
    unfold key at e
    rw [de] at e
    exact Fin.ext (Nat.add_left_cancel e)

end Tree

private def Short (k : ℕ) (p : Fork) : Prop :=
  p.1 < k ∧ (p.2.1.length ≤ k ∧ ∀ z ∈ p.2.1, z < k) ∧
    (p.2.2.length ≤ k ∧ ∀ z ∈ p.2.2, z < k)

private theorem compress {n : ℕ} {H : SimpleGraph (Fin n)}
    (h : DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph H) (S : Finset (Fin n)) :
    ∃ f : Fin n → Fork, ∀ v ∈ S, Good (f v) ∧ Short S.card (f v) ∧ ∀ w ∈ S,
      Agree (f v) (f w) ∧ (v ≠ w → (H.Adj v w ↔ Meet (f v) (f w))) := by
  classical
  obtain ⟨m, T, tree, P, paths, edges⟩ := h
  obtain ⟨r⟩ := tree.connected.nonempty
  choose o A B ha hb oa ob both mem using fun v => branches tree r (P := P v) (paths v)
  let D := S.image o
  have ho (v) (hv : v ∈ S) : o v ∈ D := Finset.mem_image_of_mem o hv
  obtain ⟨g, bound, inj, mono⟩ := number D (T.dist r)
  have small (z) (hz : z ∈ D) := (bound _ hz).trans_le (Finset.card_image_le (s := S) (f := o))
  let label (U : Finset (Fin m)) := (D.filter (· ∈ U)).toList.map g
  have size (U) : (label U).length ≤ S.card ∧ ∀ z ∈ label U, z < S.card := by
    constructor
    · simp only [label, List.length_map, Finset.length_toList]
      exact (Finset.card_filter_le ..).trans Finset.card_image_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact small x (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1
  have atLabel {x} (hx : x ∈ D) (U) : g x ∈ label U ↔ x ∈ U := by
    simp only [label, List.mem_map, Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun ⟨y, ⟨hy, hu⟩, e⟩ => inj hy hx e ▸ hu, fun h => ⟨_, ⟨hx, h⟩, rfl⟩⟩
  have pre {U V} (hu : RootPath T r U) (hv : RootPath T r V) : Before (label U) (label V) := by
    intro z hz hz' x hx lt
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨di, ui⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
    obtain ⟨dj, uj⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hj)
    exact (atLabel dj _).mpr (shared tree hu hv uj ui ((atLabel di _).mp hz')
      (mono _ dj _ di lt.le))
  let f (v) : Fork := (g (o v), label (A v), label (B v))
  have hits (v) (hv : v ∈ S) (w) (hw : w ∈ S) : Hit (f v) (f w).1 → o w ∈ P v := by
    rintro ⟨le, h⟩
    exact (mem v _).mpr ⟨mono _ (ho _ hv) _ (ho _ hw) le,
      h.imp (atLabel (ho _ hw) _).mp (atLabel (ho _ hw) _).mp⟩
  have inside (v) : o v ∈ P v := (mem v _).mpr ⟨le_rfl, .inl (oa v)⟩
  have meets (v) (w) (hw : w ∈ S) (z) (vz : z ∈ P v) (wz : z ∈ P w)
      (le : (f v).1 ≤ (f w).1) : Hit (f v) (f w).1 := by
    have h := (mem w z).mp wz
    have below {U} (hu : RootPath T r U) (hz : z ∈ U) : g (o w) ∈ label U := by
      apply (atLabel (ho _ hw) _).mpr
      exact h.2.elim (fun h' => shared tree (ha w) hu (oa w) h' hz h.1)
        (fun h' => shared tree (hb w) hu (ob w) h' hz h.1)
    exact ⟨le, ((mem v z).mp vz).2.imp (below (ha v)) (below (hb v))⟩
  refine ⟨f, fun v hv => ⟨⟨(atLabel (ho _ hv) _).mpr (oa v), (atLabel (ho _ hv) _).mpr (ob v),
    ?_⟩, ⟨small _ (ho _ hv), size _, size _⟩, fun w hw => ⟨⟨pre (ha v) (ha w), pre (ha v) (hb w),
      pre (hb v) (ha w), pre (hb v) (hb w)⟩, fun ne => ?_⟩⟩⟩
  · intro z hz h'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨di, ai⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
    rcases both v i ai ((atLabel di _).mp h') with e | lt
    · rw [e]
    · exact le_of_not_gt fun gt => lt.not_ge (mono _ (ho _ hv) _ di gt.le)
  · rw [edges v w ne]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨vz, wz⟩ := Finset.mem_inter.mp hz
      exact (le_total (f v).1 (f w).1).imp (meets v w hw z vz wz) (meets w v hv z wz vz)
    · rintro (hit | hit)
      · exact ⟨o w, Finset.mem_inter.mpr ⟨hits v hv w hw hit, inside w⟩⟩
      · exact ⟨o v, Finset.mem_inter.mpr ⟨inside v, hits w hw v hv hit⟩⟩

/-! ### Polynomial-time tests on decoded fields -/

private def Accept (i : PathGraphCompletionInstance) (c : Cert) : Prop :=
  WellFormed i ∧ c.1.length ≤ i.2.2 ∧ Checks i.2.1 c.1 c.2

set_option synthInstance.maxSize 512 in
private instance instDecidableAccept (i : PathGraphCompletionInstance) (c : Cert) :
    Decidable (Accept i c) := by
  unfold Accept WellFormed Checks Good Agree Before Meet Hit listed
  infer_instance

attribute [local fun_prop] PolyRaw.le

private theorem polyAccept : PolyRaw (fun q : PathGraphCompletionInstance × Cert =>
    decide (Accept q.1 q.2)) := by
  classical
  have imp (p q : Prop) [dp : Decidable p] [dq : Decidable q] [di : Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  unfold Accept WellFormed Checks Good Agree Before Meet Hit listed
  simp only [Bool.decide_and, List.decide_forall_mem, List.decide_exists_mem, imp,
    Bool.decide_or, ne_eq, ← List.dedup_eq_self]
  fun_prop

/-! ### Certificate length and completeness -/

-- The witness constructed in `complete` has `k` rows and at most `k * k` fill edges.
-- The framed edge list contributes at least two bits per edge, so `k ≤ m`.
private theorem short {n K : ℕ} {E F : List Pair} {L : List Row} {k : ℕ}
    (hf : F.length ≤ k * k) (fs : ∀ e ∈ F, e.1 < n ∧ e.2 < n)
    (hk : k ≤ 2 * E.length) (hl : L.length = k) (ls : ∀ r ∈ L, r.1 < n ∧ Short k r.2) :
    (bitEncode (F, L)).length ≤ 24 * ((bitEncode (n, E, K)).length + 1) ^ 3 := by
  let m := (bitEncode (n, E, K)).length
  obtain ⟨hn, hkm⟩ : n.size ≤ m ∧ k ≤ m := by
    have := PolyRaw.length_le_encode_list E
    simp only [m, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have fb := (PolyRaw.length_encode_list_le F (3 * m + 1) (by
    intro e he
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h1 := (Nat.size_le_size (fs e he).1.le).trans hn
    have h2 := (Nat.size_le_size (fs e he).2.le).trans hn
    omega)).trans (Nat.mul_le_mul_right _ (hf.trans (Nat.mul_le_mul hkm hkm)))
  have lb := (PolyRaw.length_encode_list_le L (6 * m ^ 2 + 7 * m + 3) (by
    intro r hr
    obtain ⟨hv, ha, ⟨bl, l⟩, br, r'⟩ := ls r hr
    have len (A : List ℕ) (b : A.length ≤ k) (h : ∀ z ∈ A, z < k) :=
      bounded_nat_list_encode_length_le A m (b.trans hkm) (fun z hz => (h z hz).trans_le hkm)
    have vl := (Nat.size_le_size hv.le).trans hn
    have al := Nat.size_le.mpr ((ha.trans_le hkm).trans Nat.lt_two_pow_self)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    nlinarith only [vl, al, len _ bl l, len _ br r'])).trans
    (Nat.mul_le_mul_right _ (hl.le.trans hkm))
  rw [PolyRaw.length_encode_prod]
  nlinarith only [fb, lb, Nat.zero_le m, Nat.zero_le (m ^ 2)]

private theorem complete {n K : ℕ} {E : List Pair}
    (hw : WellFormed (n, E, K)) (hf : PathGraphCompletionFeasible (n, E, K)) :
    ∃ c : Cert, Accept (n, E, K) c ∧
      (bitEncode c).length ≤ 24 * ((bitEncode (n, E, K)).length + 1) ^ 3 := by
  obtain ⟨H, sub, budget, paths⟩ := hf
  let G := Graph (n, E, K)
  obtain ⟨S, small, ends⟩ := support (n := n) (E := E) hw
  obtain ⟨F, paid, len, fs, charge⟩ := fills S G H
  obtain ⟨f, good⟩ := compress paths S
  let row (v : Fin n) : Row := (v.val, f v)
  let L := S.toList.map row
  refine ⟨(F, L), ⟨hw, paid.trans budget, ?_, ?_⟩, short len fs small ?_ ?_⟩
  · intro e he
    obtain ⟨⟨u, hu, eu⟩, v, hv, ev⟩ := ends e he
    have mem (w) (hw : w ∈ S) : row w ∈ L := List.mem_map_of_mem (Finset.mem_toList.mpr hw)
    exact ⟨⟨_, mem _ hu, eu.symm⟩, _, mem _ hv, ev.symm⟩
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    have us := Finset.mem_toList.mp hu
    refine ⟨(good u us).1, ?_⟩
    intro b hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have vs := Finset.mem_toList.mp hv
    obtain ⟨agree, inter⟩ := (good u us).2.2 v vs
    refine ⟨agree, fun ne => ?_⟩
    have uv : u ≠ v := fun eq => ne (congrArg Fin.val eq)
    have orig : G.Adj u v ↔ listed E u v := (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right uv)
    refine ⟨fun h => (inter uv).mp (sub (orig.mpr h)), fun h => ?_⟩
    exact (Classical.em (G.Adj u v)).imp orig.mp (charge _ us _ vs ((inter uv).mpr h))
  · simp [L]
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact ⟨v.isLt, (good v (Finset.mem_toList.mp hv)).2.1⟩

/-- **PATH GRAPH COMPLETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem pathGraphCompletion_mem_NP :
    pathGraphCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  have cr := polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cl cl))
  have dr := polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dl dl))
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod cp cn))
    (polyDecodable_prod dn (polyDecodable_prod dp dn))
    (polyCanonical_prod cp (polyCanonical_list cr)) (polyDecodable_prod dp (polyDecodable_list dr))
    (P := fun i => WellFormed i ∧ PathGraphCompletionFeasible i) (fun x => ?_) polyAccept
    ?_ (Polynomial.C 24 * (Polynomial.X + 1) ^ 3) ?_
  · unfold pathGraphCompletionDec
    cases bitDecode (α := PathGraphCompletionInstance) x <;> simp
  · intro i c h
    have ok := of_decide_eq_true h
    exact ⟨ok.1, sound ok.2.2 ok.2.1⟩
  · rintro ⟨n, E, K⟩ ⟨hw, hf⟩
    obtain ⟨c, ok, len⟩ := complete hw hf
    exact ⟨c, decide_eq_true ok, by simpa using len⟩

end MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion
