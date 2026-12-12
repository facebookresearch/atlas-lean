/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.DistanceHereditary
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic

/-!
# Distance-hereditary graphs and pruning sequences

Work on an active finite set, so successive deletions never introduce a tower of subtype
carriers. `pruning_iff` uses connected induced subgraphs and ordinary graph distance.
`two_hop_iff` reduces metric heredity to a common-neighbor test. `recognize_spec` verifies
a greedy procedure, and `check_spec` validates a supplied order without recomputing it.
-/
namespace SimpleGraph.DistancePruning
open Finset Function
variable {V : Type*} (G : SimpleGraph V)

/-- **Distance heredity.** Each connected induced subgraph preserves the distance between
every pair of its vertices. The natural-valued distance is used only on reachable pairs.

Source: Hugo Jacob, [*A note on distance-hereditary graphs whose complement is also distance-hereditary*, p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), for the metric definition and the Bandelt–Mulder characterization. -/
public abbrev Hereditary (G : SimpleGraph V) : Prop :=
  MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary.IsDistanceHereditary G

private inductive Chain (G : SimpleGraph V) (S : Finset V) : V → V → ℕ → Prop where
  | nil {x} (mem : x ∈ S) : Chain G S x x 0
  | cons {x y z n} (mem : x ∈ S) (edge : G.Adj x y) (tail : Chain G S y z n) : Chain G S x z (n + 1)
private lemma start {S x y n} (p : Chain G S x y n) : x ∈ S := by
  classical
  cases p <;> assumption
private lemma finish {S x y n} (p : Chain G S x y n) : y ∈ S := by
  classical
  induction p <;> assumption
private lemma liftChain {S T : Finset V} {x y n} (sub : S ⊆ T) (p : Chain G S x y n) :
    Chain G T x y n := by
  classical
  induction p with | nil m => exact .nil (sub m) | cons m e _ ih => exact .cons (sub m) e ih
private lemma cat {S x y z n m} (a : Chain G S x y n) (b : Chain G S y z m) :
    Chain G S x z (m + n) := by
  classical
  induction a with | nil => simpa using b | cons h e _ ih => exact .cons h e (ih b)
private lemma rev {S x y n} (p : Chain G S x y n) : Chain G S y x n := by
  classical
  induction p with
  | nil m => exact .nil m
  | cons m e q ih => simpa [Nat.add_comm] using cat G ih (.cons (start G q) e.symm (.nil m))
/-- **Twin vertices on an active set.** The two distinct vertices have identical neighbors
outside the pair. Their mutual edge may be present (true twins) or absent (false twins).

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), definition of twins. -/
@[expose] public def Twins (S : Finset V) (a b : V) : Prop := a ≠ b ∧
  ∀ w ∈ S, w ≠ a → w ≠ b → (G.Adj a w ↔ G.Adj b w)
/-- **Pendant vertex on an active set.** The vertex `x` is adjacent to `t`, and every active
neighbor of `x` equals `t`. `Step` checks membership of the two vertices.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), definition of a pendant vertex. -/
@[expose] public def Leaf (S : Finset V) (x t : V) := G.Adj x t ∧ ∀ z ∈ S, G.Adj x z → z = t
private def Free (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
  G.Adj a b → G.Adj b c → G.Adj c d → a ≠ c → b ≠ d → a ≠ d →
    ¬G.Adj a c → ¬G.Adj a d → ¬G.Adj b d → False
private def Local (S : Finset V) := ∀ A ⊆ S, ∀ {x y z : V} {n : ℕ}, Chain G A x y n →
  x ≠ y → ¬G.Adj x y → z ∈ S → G.Adj x z → G.Adj z y → ∃ w ∈ A, G.Adj x w ∧ G.Adj w y
private def Metric (S : Finset V) := ∀ A ⊆ S, ∀ {x y : V} {m n : ℕ}, Chain G A x y m →
  Chain G S x y n → ∃ k ≤ n, Chain G A x y k
private def Conn (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ∃ n, Chain G S x y n

private lemma local_of_metric {S : Finset V} (h : Metric G S) : Local G S := by
  classical
  intro A sub x y z n path ne na zm xz zy
  have p : Chain G S x y 2 :=
    .cons (sub (start G path)) xz (.cons zm zy (.nil (sub (finish G path))))
  obtain ⟨k, le, q⟩ := h A sub path p; cases q with
  | nil => exact (ne rfl).elim
  | cons _ e q => cases q with
    | nil => exact (na e).elim
    | cons m f tail => cases tail with
      | nil => exact ⟨_, m, e, f⟩
      | cons => omega

-- Remove a single temporarily admitted vertex from a walk. A traversal through it can
-- be replaced by at most two steps in the original set, by the local common-neighbor test.
private lemma strip [DecidableEq V] {S A : Finset V} (h : Local G S) (sub : A ⊆ S) (conn : Conn G A)
    {v : V} (vm : v ∈ S) {x y n} (p : Chain G (insert v A) x y n) (xm : x ∈ A) (ym : y ∈ A) :
    ∃ k ≤ n, Chain G A x y k := by
  cases p with
  | nil => exact ⟨0, le_rfl, .nil xm⟩
  | @cons x u y n _ e tail =>
    by_cases um : u ∈ A
    · obtain ⟨k, le, q⟩ := strip h sub conn vm tail um ym; exact ⟨k + 1, by omega, .cons xm e q⟩
    · obtain rfl : u = v := (mem_insert.mp (start G tail)).resolve_right um
      cases tail with
      | nil => contradiction
      | @cons _ w _ n _ f tail =>
        have wm : w ∈ A := (mem_insert.mp (start G tail)).resolve_left f.ne.symm
        obtain ⟨k, le, q⟩ := strip h sub conn vm tail wm ym
        by_cases eq : x = w
        · subst w; exact ⟨k, by omega, q⟩
        by_cases adj : G.Adj x w
        · exact ⟨k + 1, by omega, .cons xm adj q⟩
        obtain ⟨_, reach⟩ := conn x xm w wm
        obtain ⟨c, cm, xc, cw⟩ := h A sub reach eq adj vm e f
        exact ⟨k + 2, by omega, .cons xm xc (.cons cm cw q)⟩
termination_by n

private lemma add_conn [DecidableEq V] {A : Finset V} (conn : Conn G A) {x z}
    (xA : x ∈ A) (e : G.Adj x z) :
    Conn G (insert z A) := by
  let B := insert z A
  have toX (y : V) (ym : y ∈ B) : ∃ n, Chain G B y x n := by
    rcases mem_insert.mp ym with rfl | yA
    · exact ⟨1, .cons (mem_insert_self ..) e.symm (.nil (mem_insert_of_mem xA))⟩
    · obtain ⟨n, p⟩ := conn y yA x xA; exact ⟨n, liftChain G (subset_insert ..) p⟩
  intro a am b bm; obtain ⟨_, p⟩ := toX a am; obtain ⟨_, q⟩ := toX b bm
  exact ⟨_, cat G p (rev G q)⟩

private lemma short_conn {S : Finset V} (h : Local G S) {x y n} (p : Chain G S x y n)
    (A : Finset V) (sub : A ⊆ S) (c : Conn G A) (xm : x ∈ A) (ym : y ∈ A) :
    ∃ k ≤ n, Chain G A x y k := by
  classical
  induction p generalizing A with
  | nil => exact ⟨0, le_rfl, .nil xm⟩
  | @cons x z y n m e tail ih =>
    have zs := start G tail
    obtain ⟨k, le, q⟩ := ih (insert z A) (insert_subset zs sub) (add_conn G c xm e)
      (mem_insert_self ..) (mem_insert_of_mem ym)
    obtain ⟨l, le', ans⟩ := strip G h sub c zs (.cons (mem_insert_of_mem xm) e q) xm ym
    exact ⟨l, by omega, ans⟩

private lemma component_conn (A : Finset V) {x : V} (xm : x ∈ A) :
    ∃ C ⊆ A, x ∈ C ∧ Conn G C ∧ ∀ y n, Chain G A x y n → y ∈ C := by
  classical
  let C := A.filter (fun y => ∃ n, Chain G A x y n)
  have inc {y n} (p : Chain G A x y n) : y ∈ C := mem_filter.mpr ⟨finish G p, _, p⟩
  have go {u v n} (p : Chain G A u v n) (uC : u ∈ C) : Chain G C u v n := by
    induction p with
    | nil => exact .nil uC
    | cons m e tail ih =>
      obtain ⟨_, q⟩ := (mem_filter.mp uC).2
      exact .cons uC e (ih (inc (cat G q (.cons m e (.nil (start G tail))))))
  refine ⟨C, filter_subset .., inc (.nil xm), ?_, fun _ _ p => inc p⟩
  intro u um v vm; obtain ⟨_, a⟩ := (mem_filter.mp um).2; obtain ⟨_, b⟩ := (mem_filter.mp vm).2
  exact ⟨_, cat G (rev G (go a (inc (.nil xm)))) (go b (inc (.nil xm)))⟩

private lemma metric_of_local {S : Finset V} (h : Local G S) : Metric G S := by
  classical
  intro A sub x y m n path amb
  obtain ⟨C, cA, xm, conn, reach⟩ := component_conn G A (start G path)
  obtain ⟨k, le, q⟩ := short_conn G h amb C (cA.trans sub) conn xm (reach _ _ path)
  exact ⟨k, le, liftChain G cA q⟩

-- Adjacent nonneighbors of b have the same profile on its neighbors, or four vertices
-- induce a path. Equal profiles give a proper module on which to apply induction.
private lemma free_twins (S : Finset V) (hs : 2 ≤ S.card) (free : Free G S) :
    ∃ a ∈ S, ∃ b ∈ S, Twins G S a b := by
  classical
  by_cases hp : ∃ b ∈ S, ∃ a ∈ S, ∃ c ∈ S,
      a ≠ b ∧ c ≠ b ∧ ¬G.Adj b a ∧ ¬G.Adj b c ∧ G.Adj a c
  · obtain ⟨b, hb, a, ha, c, hc, hab, hcb, hba, hbc, hac⟩ := hp
    have transfer {x y t : V} (hx : x ∈ S) (hy : y ∈ S) (ht : t ∈ S)
        (hxb : x ≠ b) (hyb : y ≠ b) (hbx : ¬G.Adj b x) (hby : ¬G.Adj b y)
        (hxy : G.Adj x y) (hbt : G.Adj b t) (hxt : G.Adj x t) : G.Adj y t := by
      by_contra hyt
      exact free b hb t ht x hx y hy hbt hxt.symm hxy hxb.symm
        (fun e => hby (e ▸ hbt)) hyb.symm hbx hby (fun h => hyt h.symm)
    have agree {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxb : x ≠ b) (hyb : y ≠ b)
        (hbx : ¬G.Adj b x) (hby : ¬G.Adj b y) (hxy : G.Adj x y)
        (t : V) (ht : t ∈ S) (hbt : G.Adj b t) : G.Adj x t ↔ G.Adj y t :=
      ⟨transfer hx hy ht hxb hyb hbx hby hxy hbt, transfer hy hx ht hyb hxb hby hbx hxy.symm hbt⟩
    let T := S.filter fun x => x ≠ b ∧ ¬G.Adj b x ∧
      ∀ t ∈ S, G.Adj b t → (G.Adj x t ↔ G.Adj a t)
    have memT (x : V) : x ∈ T ↔ x ∈ S ∧ x ≠ b ∧ ¬G.Adj b x ∧
        ∀ t ∈ S, G.Adj b t → (G.Adj x t ↔ G.Adj a t) := mem_filter
    have haT : a ∈ T := (memT a).2 ⟨ha, hab, hba, fun _ _ _ => Iff.rfl⟩
    have hcT : c ∈ T := (memT c).2 ⟨hc, hcb, hbc, agree hc ha hcb hab hbc hba hac.symm⟩
    have hbT : b ∉ T := fun h => ((memT b).1 h).2.1 rfl
    have hTU : T ⊆ S := filter_subset ..
    have dec : T.card < S.card := card_lt_card (show T ⊂ S from ⟨hTU, fun h => hbT (h hb)⟩)
    have large : 1 < T.card := one_lt_card.mpr ⟨a, haT, c, hcT, hac.ne⟩
    have fT : Free G T := fun i hi j hj k hk l hl =>
      free i (hTU hi) j (hTU hj) k (hTU hk) l (hTU hl)
    obtain ⟨u, hu, v, hv, huv, htw⟩ := free_twins T large fT
    refine ⟨u, hTU hu, v, hTU hv, huv, ?_⟩; intro w hw hwu hwv
    by_cases hwT : w ∈ T
    · exact htw w hwT hwu hwv
    by_cases hwb : w = b
    · subst w; exact iff_of_false (fun h => ((memT u).1 hu).2.2.1 h.symm)
        (fun h => ((memT v).1 hv).2.2.1 h.symm)
    by_cases hbw : G.Adj b w
    · exact (((memT u).1 hu).2.2.2 w hw hbw).trans (((memT v).1 hv).2.2.2 w hw hbw).symm
    have noEdge {x : V} (hx : x ∈ T) : ¬G.Adj x w := by
      intro hxw; obtain ⟨hxS, hxb, hbx, prof⟩ := (memT x).1 hx
      apply hwT; refine (memT w).2 ⟨hw, hwb, hbw, ?_⟩; intro t ht hbt
      exact (agree hw hxS hwb hxb hbw hbx hxw.symm t ht hbt).trans (prof t ht hbt)
    exact iff_of_false (noEdge hu) (noEdge hv)
  · by_cases hm : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hnab⟩ := hm
      refine ⟨a, ha, b, hb, hab, ?_⟩; intro w hw hwa hwb; constructor
      · intro haw; by_contra hbw
        exact hp ⟨b, hb, a, ha, w, hw, hab, hwb, fun h => hnab h.symm, hbw, haw⟩
      · intro hbw; by_contra haw; exact hp ⟨a, ha, b, hb, w, hw, hab.symm, hwa, hnab, haw, hbw⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hs
      have edge {i j : V} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) : G.Adj i j := by
        by_contra hij; exact hm ⟨i, hi, j, hj, hne, hij⟩
      exact ⟨a, ha, b, hb, hab, fun w hw hwa hwb =>
        iff_of_true (edge ha hw hwa.symm) (edge hb hw hwb.symm)⟩
termination_by S.card

private lemma module_twins {A S : Finset V} (sub : A ⊆ S) (big : 2 ≤ A.card)
    (modu : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ S, z ∉ A → (G.Adj x z ↔ G.Adj y z))
    (nbr : ∃ u ∈ S, u ∉ A ∧ ∀ x ∈ A, G.Adj x u) (h : Local G S) :
    ∃ x ∈ S, ∃ y ∈ S, Twins G S x y := by
  classical
  obtain ⟨u, us, _, all⟩ := nbr
  have free : Free G A := by
    intro a am b bm c cm d dm ab bc cd ac bd ad nac nad nbd
    let F : Finset V := {a, b, c, d}
    have p : Chain G F a d 3 := .cons (by simp [F]) ab (.cons (by simp [F]) bc
      (.cons (by simp [F]) cd (.nil (by simp [F]))))
    have inc : F ⊆ S := by
      intro w m; simp only [F, mem_insert, mem_singleton] at m
      rcases m with rfl | rfl | rfl | rfl <;> apply sub <;> assumption
    obtain ⟨w, wm, aw, wd⟩ := h F inc p ad nad us (all _ am) (all _ dm).symm
    simp only [F, mem_insert, mem_singleton] at wm
    rcases wm with rfl | rfl | rfl | rfl
    · exact aw.ne rfl
    · exact nbd wd
    · exact nac aw
    · exact wd.ne rfl
  obtain ⟨x, xm, y, ym, ne, tw⟩ := free_twins G A big free
  refine ⟨x, sub xm, y, sub ym, ne, ?_⟩; intro w ws wx wy
  by_cases wa : w ∈ A
  · exact tw w wa wx wy
  · exact modu x xm y ym w ws wa

private noncomputable def level (S : Finset V) (r x : V) := sInf {n | Chain G S x r n}
private lemma level_le {S r x n} (p : Chain G S x r n) : level G S r x ≤ n := Nat.sInf_le p
private lemma at_level {S r x} (c : Conn G S) (rm : r ∈ S) (xm : x ∈ S) :
    Chain G S x r (level G S r x) := Nat.sInf_mem (s := {n | Chain G S x r n}) (c x xm r rm)
private lemma near_level {S r} (c : Conn G S) (rm : r ∈ S) {x y} (xm : x ∈ S) (ym : y ∈ S)
    (e : G.Adj x y) : level G S r x ≤ level G S r y + 1 :=
  level_le G (.cons xm e (at_level G c rm ym))
private lemma down {S r} (c : Conn G S) (rm : r ∈ S) {x} (xm : x ∈ S) (ne : x ≠ r) :
    ∃ y ∈ S, G.Adj x y ∧ level G S r y + 1 = level G S r x := by
  classical
  generalize eq : level G S r x = k
  have p := at_level G c rm xm; rw [eq] at p
  cases p with
  | nil => contradiction
  | cons _ e tail =>
    have le := level_le G tail; have ge := near_level G c rm xm (start G tail) e
    exact ⟨_, start G tail, e, by omega⟩

private lemma low_walk {S r} (c : Conn G S) (rm : r ∈ S) (x) (xm : x ∈ S)
    (A : Finset V) (allow : ∀ t ∈ S, level G S r t < level G S r x → t ∈ A) (xa : x ∈ A) :
    ∃ n, Chain G A x r n := by
  classical
  by_cases eq : x = r
  · subst x; exact ⟨0, .nil xa⟩
  obtain ⟨y, ym, e, ly⟩ := down G c rm xm eq
  obtain ⟨n, p⟩ := low_walk c rm y ym A (fun t tm lt => allow t tm (by omega))
    (allow y ym (by omega))
  exact ⟨_, .cons xa e p⟩
termination_by level G S r x

-- Keep all levels except the preceding one, where only u is allowed. A shortest path
-- from y to the root still exists inside this set and must take its first step to u.
private lemma lower_one {S r} (c : Conn G S) (rm : r ∈ S) (metric : Metric G S) (k : ℕ)
    {x y u n} (p : Chain G (S.filter (fun a => k ≤ level G S r a)) x y n)
    (_dx : level G S r x = k) (dy : level G S r y = k) (us : u ∈ S)
    (du : level G S r u + 1 = k) (xu : G.Adj x u) : G.Adj y u := by
  classical
  let d := level G S r
  let A := S.filter (fun v => d v ≠ d u ∨ v = u)
  have um : u ∈ A := mem_filter.mpr ⟨us, Or.inr rfl⟩
  have high : S.filter (fun a => k ≤ level G S r a) ⊆ A := by
    intro v vm; obtain ⟨m, l⟩ := mem_filter.mp vm
    refine mem_filter.mpr ⟨m, Or.inl ?_⟩; change level G S r v ≠ level G S r u; omega
  obtain ⟨l, q⟩ := low_walk G c rm u us A (fun t tm lt => mem_filter.mpr ⟨tm, Or.inl lt.ne⟩) um
  have yr := cat G (rev G (liftChain G high p)) (.cons (high (start G p)) xu q)
  have ys := (mem_filter.mp (finish G p)).1
  obtain ⟨m, le, best⟩ := metric A (filter_subset ..) yr (at_level G c rm ys)
  have min' := level_le G (liftChain G (filter_subset ..) best)
  cases best with
  | nil => omega
  | cons _ edge tail =>
    have wm := start G tail; obtain ⟨ws, good⟩ := mem_filter.mp wm
    have l := level_le G (liftChain G (filter_subset ..) tail)
    have z := near_level G c rm ys ws edge
    rcases good with out | eq
    · dsimp [d] at out; omega
    · exact eq ▸ edge

private lemma lower_neighbors {S r} (c : Conn G S) (rm : r ∈ S) (metric : Metric G S) (k : ℕ)
    {x y u n} (p : Chain G (S.filter (fun a => k ≤ level G S r a)) x y n)
    (dx : level G S r x = k) (dy : level G S r y = k) (us : u ∈ S)
    (du : level G S r u + 1 = k) : G.Adj x u ↔ G.Adj y u :=
  ⟨lower_one G c rm metric k p dx dy us du, lower_one G c rm metric k (rev G p) dy dx us du⟩

private lemma in_walk {S : Finset V} {x y n} (p : Chain G S x y n) {A : Set V}
    (sub : ∀ v ∈ S, v ∈ A) : ∃ q : (G.induce A).Walk ⟨x, sub _ (start G p)⟩ ⟨y, sub _ (finish G p)⟩,
      q.length = n := by
  classical
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z n m e tail ih =>
    obtain ⟨q, eq⟩ := ih
    have ed : (G.induce A).Adj ⟨x, sub _ m⟩ ⟨y, sub _ (start G tail)⟩ := e
    exact ⟨q.cons ed, by simp [eq]⟩
private lemma of_walk {W : Type*} {H : SimpleGraph W} (f : H →g G) (S : Finset V)
    (all : ∀ x, f x ∈ S) {x y} (p : H.Walk x y) : Chain G S (f x) (f y) p.length := by
  classical
  induction p with
  | nil => exact .nil (all _)
  | cons _ _ ih => exact .cons (all _) (f.map_adj ‹_›) ih
private lemma actual_walk {S x y n} (p : Chain G S x y n) : ∃ q : G.Walk x y, q.length = n := by
  classical
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons m e tail ih => obtain ⟨q, eq⟩ := ih; exact ⟨q.cons e, by simp [eq]⟩
private lemma connected_of_chains {A : Finset V} (ne : A.Nonempty) (conn : Conn G A) :
    (G.induce (A : Set V)).Connected := by
  classical
  let _ : Nonempty (↥(A : Set V)) := ⟨⟨ne.choose, ne.choose_spec⟩⟩
  constructor; intro x y; obtain ⟨n, p⟩ := conn _ x.prop _ y.prop
  obtain ⟨q, _⟩ := in_walk G p (A := (A : Set V)) (fun _ m => m); exact ⟨q⟩

private lemma metric_univ [Fintype V] : Metric G univ ↔ Hereditary G := by
  classical
  constructor
  · intro h S conn x y; let A := S.toFinset
    have convert (z : S) : z.val ∈ A := Set.mem_toFinset.mpr z.prop
    obtain ⟨p, _⟩ := conn.exists_walk_length_eq_dist x y
    obtain ⟨q, leq⟩ := (p.map (Embedding.induce S).toHom).reachable.exists_walk_length_eq_dist
    have path := of_walk G (Embedding.induce S).toHom A convert p
    have amb := of_walk G Hom.id univ (fun _ => mem_univ _) q
    obtain ⟨k, le, w⟩ := h A (subset_univ _) path amb
    have inc (v : V) (m : v ∈ A) : v ∈ S := Set.mem_toFinset.mp m
    obtain ⟨t, len⟩ := in_walk G w inc
    apply le_antisymm
    · exact ((G.induce S).dist_le t).trans (len.trans_le (le.trans_eq leq))
    · exact (Embedding.induce S).toHom.dist_le (conn x y)
  · intro dh A _ x y m n inside amb
    obtain ⟨C, sub, xm, conn, reach⟩ := component_conn G A (start G inside)
    have ym := reach _ _ inside; have c := connected_of_chains G ⟨x, xm⟩ conn
    let X : (C : Set V) := ⟨x, xm⟩; let Y : (C : Set V) := ⟨y, ym⟩
    have size := dh (C : Set V) c X Y
    obtain ⟨q, len⟩ := c.exists_walk_length_eq_dist X Y; obtain ⟨p, w⟩ := actual_walk G amb
    refine ⟨q.length, ?_, of_walk G (Embedding.induce (C : Set V)).toHom A (fun z => sub z.prop) q⟩
    rw [len, size]; exact w ▸ G.dist_le p

variable [DecidableEq V]

private def foldV (a t v : V) := if v = a then t else v
omit [DecidableEq V] in
private lemma ends {A : Finset V} {x y n} (p : Chain G A x y n) (ne : x ≠ y) :
    ∃ u ∈ A, G.Adj x u := by
  classical
  cases p with
  | nil => contradiction
  | cons m e q => exact ⟨_, start G q, e⟩
omit [DecidableEq V] in
private lemma foldChain {A B : Finset V} {f : V → V}
    (step : ∀ {u v}, u ∈ A → v ∈ A → G.Adj u v → f u ∈ B ∧ (f u = f v ∨ G.Adj (f u) (f v)))
    {x y n} (p : Chain G A x y n) (endB : f y ∈ B) : ∃ m, Chain G B (f x) (f y) m := by
  classical
  induction p with
  | nil => exact ⟨0, .nil endB⟩
  | cons m e q ih =>
    obtain ⟨l, r⟩ := ih endB; obtain ⟨mi, h | h⟩ := step m (start G q) e
    · rw [h]; exact ⟨l, r⟩
    · exact ⟨_, .cons mi h r⟩
private lemma foldOut {S : Finset V} {a t v : V} (mt : t ∈ S.erase a) (hv : v ∈ S) :
    foldV a t v ∈ S.erase a := by by_cases e : v = a <;> simp_all [foldV]
private lemma foldAdj {S : Finset V} {a t u v : V} (tw : Twins G S a t) (hu : u ∈ S) (hv : v ∈ S)
    (ne : foldV a t u ≠ foldV a t v) : G.Adj u v ↔ G.Adj (foldV a t u) (foldV a t v) := by
  by_cases eu : u = a
  · subst u; have ev : v ≠ a := by rintro rfl; exact ne rfl
    have vt : v ≠ t := by intro h; exact ne (by simp [foldV, h, tw.1.symm])
    simpa [foldV, ev] using tw.2 v hv ev vt
  · by_cases ev : v = a
    · subst v; have ut : u ≠ t := by intro h; exact ne (by simp [foldV, h, tw.1.symm])
      have h := tw.2 u hu eu ut
      simpa [foldV, eu] using (show G.Adj u a ↔ G.Adj u t from
        ⟨fun e => (h.mp e.symm).symm, fun e => (h.mpr e.symm).symm⟩)
    · simp [foldV, eu, ev]
private lemma foldThird {a t x y u : V} (xy : x ≠ y) (ux : u ≠ x) (uy : u ≠ y)
    (e : foldV a t x = foldV a t y) : foldV a t u ≠ foldV a t x := by
  intro k; by_cases hx : x = a <;> by_cases hy : y = a <;> by_cases hu : u = a <;> simp_all [foldV]
-- Identify twins, skipping collapsed edges. Between distinct fibers the fold both
-- preserves and reflects adjacency, so witnesses in the image lift back to the subset.
private lemma twin_local {S : Finset V} {a t : V} (mt : t ∈ S.erase a) (tw : Twins G S a t)
    (old : Local G (S.erase a)) : Local G S := by
  intro A sub x y z n p xy non mz hxz hzy
  let f := foldV a t
  have mx := start G p; have my := finish G p; have sx := sub mx; have sy := sub my
  have adj {u v : V} (mu : u ∈ S) (mv : v ∈ S) (ne : f u ≠ f v) := foldAdj G tw mu mv ne
  by_cases eq : f x = f y
  · obtain ⟨u, mu, hxu⟩ := ends G p xy
    have uy : u ≠ y := fun h => non (h ▸ hxu)
    have ux : f u ≠ f x := foldThird xy hxu.ne.symm uy eq
    have ey : f u ≠ f y := fun h => ux (h.trans eq.symm)
    have hu : G.Adj (f u) (f x) := (adj (sub mu) sx ux).mp hxu.symm
    rw [eq] at hu; exact ⟨u, mu, hxu, (adj (sub mu) sy ey).mpr hu⟩
  · have non' : ¬G.Adj (f x) (f y) := fun h => non ((adj sx sy eq).mpr h)
    have xz : f x ≠ f z := by
      intro e; have zy : f z ≠ f y := fun k => eq (e.trans k)
      apply non'; rw [e]; exact (adj mz sy zy).mp hzy
    have zy : f z ≠ f y := by intro e; apply non'; rw [← e]; exact (adj sx mz xz).mp hxz
    let B := A.image f
    have im {u : V} (h : u ∈ A) : f u ∈ B := mem_image.mpr ⟨_, h, rfl⟩
    have bsub : B ⊆ S.erase a := by
      intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv; exact foldOut mt (sub hi)
    obtain ⟨m, q⟩ := foldChain G (B := B) (f := f) (fun {u v} mu mv e =>
      ⟨im mu, by
        by_cases k : f u = f v
        · exact Or.inl k
        · exact Or.inr ((adj (sub mu) (sub mv) k).mp e)⟩) p (im my)
    obtain ⟨w, wm, ex, ey⟩ := old B bsub q eq non' (foldOut mt mz)
      ((adj sx mz xz).mp hxz) ((adj mz sy zy).mp hzy)
    obtain ⟨v, vm, rfl⟩ := mem_image.mp wm
    exact ⟨v, vm, (adj sx (sub vm) ex.ne).mpr ex, (adj (sub vm) sy ey.ne).mpr ey⟩

private lemma leaf_local {S : Finset V} {a t : V} (mt : t ∈ S.erase a) (leaf : Leaf G S a t)
    (old : Local G (S.erase a)) : Local G S := by
  intro A sub x y z n p xy non mz hxz hzy
  have mx := start G p; have my := finish G p
  by_cases xa : x = a
  · subst x; obtain ⟨u, mu, hu⟩ := ends G p xy
    exact ⟨z, by simpa only [leaf.2 u (sub mu) hu, leaf.2 z mz hxz] using mu, hxz, hzy⟩
  by_cases ya : y = a
  · subst y; obtain ⟨u, mu, hu⟩ := ends G (rev G p) xy.symm
    exact ⟨z, by simpa only [leaf.2 u (sub mu) hu, leaf.2 z mz hzy.symm] using mu, hxz, hzy⟩
  have za : z ≠ a :=
    by rintro rfl; exact xy ((leaf.2 x (sub mx) hxz.symm).trans (leaf.2 y (sub my) hzy).symm)
  let f := foldV a t; have ta := (mem_erase.mp mt).1
  have step {u v : V} (mu : u ∈ A) (mv : v ∈ A) (e : G.Adj u v) :
      f u ∈ A.erase a ∧ (f u = f v ∨ G.Adj (f u) (f v)) := by
    by_cases ua : u = a
    · subst u; obtain rfl := leaf.2 v (sub mv) e; simp [f, foldV, e.ne.symm, mv]
    · refine ⟨by simp [f, foldV, ua, mu], ?_⟩; by_cases va : v = a
      · subst v; exact Or.inl (by simpa [f, foldV, ua] using leaf.2 u (sub mu) e.symm)
      · exact Or.inr (by simpa [f, foldV, ua, va] using e)
  obtain ⟨m, q⟩ := foldChain G (f := f) step p (by simp [f, foldV, ya, my])
  have q' : Chain G (A.erase a) x y m := by simpa [f, foldV, xa, ya] using q
  obtain ⟨w, wm, e, d⟩ := old _ (erase_subset_erase a sub) q' xy non
    (mem_erase.mpr ⟨za, mz⟩) hxz hzy
  exact ⟨w, (mem_erase.mp wm).2, e, d⟩

section Layers
variable {G}
private abbrev HasReduction (G : SimpleGraph V) (S : Finset V) :=
  (∃ x ∈ S, ∃ t ∈ S, Leaf G S x t) ∨ ∃ x ∈ S, ∃ t ∈ S, Twins G S x t
private noncomputable def neighborsIn (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V := by
  classical exact S.filter (G.Adj x)
omit [DecidableEq V] in
private theorem mem_neighborsIn {S : Finset V} {x a : V} :
    a ∈ neighborsIn G S x ↔ a ∈ S ∧ G.Adj x a := by
  classical simp [neighborsIn]
omit [DecidableEq V] in
private theorem no_detour {S : Finset V} (hl : Local G S) {x y p : V}
    (hne : x ≠ y) (hxy : ¬G.Adj x y) (hp : p ∈ S) (hxp : G.Adj x p) (hpy : G.Adj p y)
    (walk : ∀ A : Finset V, (∀ t ∈ S, (¬G.Adj x t ∨ ¬G.Adj t y) → t ∈ A) →
      ∃ n, Chain G A x y n) : False := by
  classical
  let A := S.filter fun t => ¬(G.Adj x t ∧ G.Adj t y)
  obtain ⟨n, path⟩ := walk A
    (by intro t ht h; exact mem_filter.mpr ⟨ht, fun a => h.elim (· a.1) (· a.2)⟩)
  obtain ⟨t, ht, hxt, hty⟩ := hl A (filter_subset ..) path hne hxy hp hxp hpy
  exact (mem_filter.mp ht).2 ⟨hxt, hty⟩
omit [DecidableEq V] in
private theorem exists_outside {P Q : Finset V} (hc : P.card ≤ Q.card)
    {b : V} (hb : b ∈ P) (hb' : b ∉ Q) :
    ∃ c ∈ Q, c ∉ P := by
  classical
  by_contra! H; have e : Q = P := eq_of_subset_of_card_le H hc; exact hb' (e.symm ▸ hb)

omit [DecidableEq V] in
-- If the last level is independent, take a vertex with fewest parents. Its parent
-- set is a module: mixing two parents from outside it would give a detour with no
-- internal common neighbor. A singleton parent set instead gives a leaf.
private theorem independent_last_level {S : Finset V} {d : V → ℕ} {k : ℕ} {r x : V}
    (hl : Local G S) (hx : x ∈ S) (dx : d x = k + 1) (mx : ∀ v ∈ S, d v ≤ k + 1)
    (zero : ∀ v ∈ S, d v = 0 → v = r)
    (edge : ∀ {v w}, v ∈ S → w ∈ S → G.Adj v w → d v ≤ d w + 1)
    (lower : ∀ v ∈ S, 0 < d v → ∃ u ∈ S, G.Adj v u ∧ d u + 1 = d v)
    (propag : ∀ {j v w u n}, Chain G (S.filter (fun a => j ≤ d a)) v w n →
      d v = j → d w = j → u ∈ S → d u + 1 = j → (G.Adj v u ↔ G.Adj w u))
    (indep : ∀ v ∈ S, d v = k + 1 → ∀ w ∈ S, d w = k + 1 → ¬G.Adj v w)
    (mn : ∀ y ∈ S, d y = k + 1 → (neighborsIn G S x).card ≤ (neighborsIn G S y).card) :
    HasReduction G S := by
  classical
  let P := neighborsIn G S x
  have pm (v : V) : v ∈ P ↔ v ∈ S ∧ G.Adj x v := mem_neighborsIn
  have parentD {y v : V} (hy : y ∈ S) (dy : d y = k + 1) (hv : v ∈ S)
      (e : G.Adj y v) : d v = k := by
    have := edge hy hv e; have := mx v hv; have h₃ : d v ≠ k + 1 := fun h => indep y hy dy v hv h e
    omega
  have pd {v : V} (hv : v ∈ P) : d v = k := parentD hx dx ((pm v).1 hv).1 ((pm v).1 hv).2
  obtain ⟨t, ht, hxt, _⟩ := lower x hx (by omega); have htp := (pm t).2 ⟨ht, hxt⟩
  by_cases single : ∀ z ∈ P, z = t
  · exact Or.inl ⟨x, hx, t, ht, hxt, fun z hz e => single z ((pm z).2 ⟨hz, e⟩)⟩
  push Not at single; obtain ⟨s, hs, hst⟩ := single; have dt := pd htp; have ds := pd hs
  have hk : 0 < k := by
    by_contra! h; exact hst ((zero s ((pm s).1 hs).1 (by omega)).trans (zero t ht (by omega)).symm)
  obtain ⟨u, hu, htu, du'⟩ := lower t ht (by omega); have du : d u + 1 = k := du'.trans dt
  have hxu : ¬G.Adj x u := by intro e; have := edge hx hu e; omega
  let U := S.filter fun v => k ≤ d v
  have up {v : V} (hv : v ∈ P) : v ∈ U := mem_filter.mpr ⟨((pm v).1 hv).1, (pd hv).ge⟩
  have ux : x ∈ U := mem_filter.mpr ⟨hx, by omega⟩
  have vt {v : V} (hv : v ∈ P) : Chain G U v t 2 :=
    .cons (up hv) ((pm v).1 hv).2.symm (.cons ux hxt (.nil (up htp)))
  have same {v z : V} {n : ℕ} (path : Chain G U v t n) (dv : d v = k)
      (zs : z ∈ S) (dz : d z + 1 = k) : G.Adj v z ↔ G.Adj t z := propag path dv dt zs dz
  have vu {v : V} (hv : v ∈ P) : G.Adj v u := (same (vt hv) (pd hv) hu du).2 htu
  have uniform : ∀ a ∈ P, ∀ b ∈ P, ∀ z ∈ S, z ∉ P → G.Adj a z → G.Adj b z := by
    intro a ha b hb z hz hzP haz; obtain ⟨haS, hxa⟩ := (pm a).1 ha; obtain ⟨hbS, hxb⟩ := (pm b).1 hb
    have hda := pd ha; have hzx : ¬G.Adj x z := fun e => hzP ((pm z).2 ⟨hz, e⟩)
    by_cases low : d z + 1 = k
    · exact (same (vt hb) (pd hb) hz low).2 ((same (vt ha) hda hz low).1 haz)
    by_cases mid : d z = k
    · by_contra hbz
      have zU : z ∈ U := mem_filter.mpr ⟨hz, mid.ge⟩
      have zt : Chain G U z t 3 := .cons zU haz.symm (vt ha)
      have zu := (same zt mid hu du).2 htu; have ne : x ≠ z := by rintro rfl; omega
      apply no_detour hl ne hzx haS hxa haz; intro A ins
      refine ⟨3, .cons (ins x hx (Or.inl (by simp))) hxb ?_⟩
      exact .cons (ins b hbS (Or.inr hbz)) (vu hb) <|
        .cons (ins u hu (Or.inl hxu)) zu.symm (.nil (ins z hz (Or.inr (by simp))))
    have dz : d z = k + 1 := by have := edge haS hz haz; have := mx z hz; omega
    by_contra hbz
    have hbQ : b ∉ neighborsIn G S z := fun e => hbz (mem_neighborsIn.mp e).2.symm
    obtain ⟨c, hc, hcP⟩ := exists_outside (P := P) (mn z hz dz) hb hbQ
    obtain ⟨hcS, hzc⟩ := mem_neighborsIn.mp hc; have dc := parentD hz dz hcS hzc
    have cU : c ∈ U := mem_filter.mpr ⟨hcS, dc.ge⟩; have zU : z ∈ U := mem_filter.mpr ⟨hz, by omega⟩
    have ct : Chain G U c t 4 := .cons cU hzc.symm (.cons zU haz.symm (vt ha))
    have cu := (same ct dc hu du).2 htu
    have xnc : ¬G.Adj x c := fun e => hcP ((pm c).2 ⟨hcS, e⟩)
    have unz : ¬G.Adj u z := by intro e; have := edge hz hu e.symm; omega
    have ne : x ≠ z := by rintro rfl; exact hbz hxb.symm
    apply no_detour hl ne hzx haS hxa haz; intro A ins
    refine ⟨4, .cons (ins x hx (Or.inl (by simp))) hxb ?_⟩
    exact .cons (ins b hbS (Or.inr hbz)) (vu hb) <| .cons (ins u hu (Or.inr unz)) cu.symm <|
      .cons (ins c hcS (Or.inl xnc)) hzc.symm (.nil (ins z hz (Or.inr (by simp))))
  right; apply module_twins G (A := P) (S := S)
  · exact fun a ha => ((pm a).1 ha).1
  · exact one_lt_card.mpr ⟨s, hs, t, htp, hst⟩
  · intro a ha b hb z hz hzP; exact ⟨uniform a ha b hb z hz hzP, uniform b hb a ha z hz hzP⟩
  · exact ⟨x, hx, fun h => ((pm x).1 h).2.ne rfl, fun a ha => ((pm a).1 ha).2.symm⟩
  · exact hl

omit [DecidableEq V] in
-- Otherwise a nonsingleton component of the last level is itself a module with a
-- common lower neighbor. In either case such a module is P4-free and contains twins.
private theorem prune_pair {S : Finset V} (hcard : 2 ≤ S.card) (hl : Local G S) (conn : Conn G S) :
    HasReduction G S := by
  classical
  obtain ⟨r, hr, b, hb, hab⟩ := one_lt_card.mp hcard
  let d := level G S r
  have zero (v : V) (m : v ∈ S) (eq : d v = 0) : v = r := by
    have p : Chain G S v r (d v) := at_level G conn hr m; rw [eq] at p; cases p; rfl
  have edge {v w} (vm : v ∈ S) (wm : w ∈ S) (e : G.Adj v w) : d v ≤ d w + 1 :=
    near_level G conn hr vm wm e
  have lower (v : V) (vm : v ∈ S) (hi : 0 < d v) : ∃ u ∈ S, G.Adj v u ∧ d u + 1 = d v := by
    apply down G conn hr vm; intro eq; subst v
    have z : d r ≤ 0 := level_le G (.nil hr); omega
  have prop {j v w u n} (p : Chain G (S.filter (fun a => j ≤ d a)) v w n) (dv : d v = j)
      (dw : d w = j) (hu : u ∈ S) (du : d u + 1 = j) :=
    lower_neighbors G conn hr (metric_of_local G hl) j p dv dw hu du
  obtain ⟨x, hx, hmx⟩ := exists_max_image S d ⟨r, hr⟩
  have pos : 0 < d x := by
    by_contra! h; have h₁ := hmx r hr; have h₂ := hmx b hb
    exact hab ((zero r hr (by omega)).trans (zero b hb (by omega)).symm)
  let k := d x - 1; have dx : d x = k + 1 := by dsimp [k]; omega
  have mx (v : V) (hv : v ∈ S) : d v ≤ k + 1 := (hmx v hv).trans dx.le
  let T := S.filter fun v => k + 1 ≤ d v
  have ts {v : V} (h : v ∈ T) : v ∈ S := (mem_filter.mp h).1
  have td {v : V} (h : v ∈ T) : d v = k + 1 := le_antisymm (mx v (ts h)) (mem_filter.mp h).2
  have top {v : V} (h : v ∈ S) (e : d v = k + 1) : v ∈ T := mem_filter.mpr ⟨h, e.ge⟩
  by_cases E : ∃ p ∈ T, ∃ q ∈ T, G.Adj p q
  · obtain ⟨p, hp, q, hq, epq⟩ := E
    let C := T.filter fun v => ∃ n, Chain G T v p n
    have cm (v : V) : v ∈ C ↔ v ∈ T ∧ ∃ n, Chain G T v p n := mem_filter
    have cp : p ∈ C := (cm p).2 ⟨hp, 0, .nil hp⟩
    have cq : q ∈ C := (cm q).2 ⟨hq, 1, .cons hq epq.symm (.nil hp)⟩
    have closed {v z : V} (hv : v ∈ C) (hz : z ∈ T) (e : G.Adj v z) : z ∈ C := by
      obtain ⟨n, path⟩ := ((cm v).1 hv).2; exact (cm z).2 ⟨hz, n + 1, .cons hz e.symm path⟩
    have dp := td hp; obtain ⟨u, hu, hpu, du⟩ := lower p (ts hp) (by omega)
    have eqp {v z : V} (hv : v ∈ C) (zs : z ∈ S) (dz : d z + 1 = k + 1) :
        G.Adj v z ↔ G.Adj p z := by
      obtain ⟨hvT, n, path⟩ := (cm v).1 hv; exact prop path (td hvT) dp zs dz
    have uniform : ∀ v ∈ C, ∀ w ∈ C, ∀ z ∈ S, z ∉ C → G.Adj v z → G.Adj w z := by
      intro v hv w hw z hz hn evz; have vT := ((cm v).1 hv).1
      have h₁ := edge (ts vT) hz evz; have h₂ := td vT; have h₃ := mx z hz
      have h₄ : d z ≠ k + 1 := fun e => hn (closed hv (top hz e) evz)
      have dz : d z + 1 = k + 1 := by omega
      exact (eqp hw hz dz).2 ((eqp hv hz dz).1 evz)
    right; apply module_twins G (A := C) (S := S)
    · exact fun v hv => ts ((cm v).1 hv).1
    · exact one_lt_card.mpr ⟨p, cp, q, cq, epq.ne⟩
    · intro v hv w hw z hz hn; exact ⟨uniform v hv w hw z hz hn, uniform w hw v hv z hz hn⟩
    · refine ⟨u, hu, ?_, fun v hv => (eqp hv hu (du.trans dp)).2 hpu⟩
      intro h; have := td ((cm u).1 h).1; omega
    · exact hl
  · obtain ⟨m, hm, hmn⟩ := exists_min_image T (fun v => (neighborsIn G S v).card) ⟨x, top hx dx⟩
    apply independent_last_level (r := r) hl (ts hm) (td hm) mx zero edge lower (fun p => prop p)
    · exact fun v hv dv w hw dw e => E ⟨v, top hv dv, w, top hw dw, e⟩
    · exact fun y hy dy => hmn y (top hy dy)
end Layers

/-- **Legal pruning step in an active graph.** The vertex `a` may be removed with surviving
witness `t` if it is pendant at `t`, or if the pair are twins. False twins must have a
common neighbor; this prevents generating two isolated vertices from the singleton when
reading a construction backward. In a connected graph that proviso is automatic.

Source: Bandelt and Mulder, *Distance-hereditary graphs* (1986; not read; unverified). Hugo Jacob, [*A note on distance-hereditary graphs whose complement is also distance-hereditary*, p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), for the metric and elimination characterizations. -/
@[expose] public def Step (S : Finset V) (a t : V) : Prop := a ∈ S ∧ t ∈ S.erase a ∧
  (Leaf G S a t ∨ Twins G S a t) ∧ (G.Adj a t ∨ ∃ w ∈ S.erase a, G.Adj a w ∧ G.Adj w t)

private lemma erase_conn {S : Finset V} {a t : V} (legal : Step G S a t) (c : Conn G S) :
    Conn G (S.erase a) := by
  obtain ⟨_, mt, kind, _⟩ := legal; let f := foldV a t
  intro x xm y ym; obtain ⟨_, p⟩ := c x (mem_erase.mp xm).2 y (mem_erase.mp ym).2
  have fold {u v : V} (us : u ∈ S) (vs : v ∈ S) (e : G.Adj u v) :
      f u ∈ S.erase a ∧ (f u = f v ∨ G.Adj (f u) (f v)) := by
    refine ⟨foldOut mt us, ?_⟩; by_cases eq : f u = f v; · exact Or.inl eq
    right; rcases kind with leaf | tw
    · by_cases ua : u = a
      · subst u; have vt := leaf.2 v vs e
        exact (eq (by simp [f, foldV, vt, (mem_erase.mp mt).1])).elim
      by_cases va : v = a
      · subst v; have ut := leaf.2 u us e.symm
        exact (eq (by simp [f, foldV, ut, (mem_erase.mp mt).1])).elim
      simpa [f, foldV, ua, va] using e
    · exact (foldAdj G tw us vs eq).mp e
  obtain ⟨m, q⟩ := foldChain G (f := f) fold p (foldOut mt (mem_erase.mp ym).2)
  exact ⟨m, by simpa [f, foldV, (mem_erase.mp xm).1, (mem_erase.mp ym).1] using q⟩

private lemma restore_conn {S : Finset V} {a t : V} (legal : Step G S a t)
    (c : Conn G (S.erase a)) :
    Conn G S := by
  obtain ⟨ma, mt, _, link⟩ := legal
  have go (v : V) (vm : v ∈ S) : ∃ n, Chain G S v t n := by
    by_cases eq : v = a
    · subst v; rcases link with e | ⟨w, wm, aw, wt⟩
      · exact ⟨1, .cons ma e (.nil (mem_erase.mp mt).2)⟩
      · exact ⟨2, .cons ma aw (.cons (mem_erase.mp wm).2 wt (.nil (mem_erase.mp mt).2))⟩
    · obtain ⟨n, p⟩ := c _ (mem_erase.mpr ⟨eq, vm⟩) _ mt; exact ⟨n, liftChain G (erase_subset ..) p⟩
  intro x xm y ym; obtain ⟨_, p⟩ := go x xm; obtain ⟨_, q⟩ := go y ym; exact ⟨_, cat G p (rev G q)⟩

private lemma next_step {S : Finset V} (c : Conn G S) (h : Local G S) (big : 2 ≤ S.card) :
    ∃ a t, Step G S a t := by
  rcases prune_pair big h c with ⟨a, ma, t, mt, leaf⟩ | ⟨a, ma, t, mt, tw⟩
  · exact ⟨a, t, ma, mem_erase.mpr ⟨leaf.1.ne.symm, mt⟩, Or.inl leaf, Or.inl leaf.1⟩
  · refine ⟨a, t, ma, mem_erase.mpr ⟨tw.1.symm, mt⟩, Or.inr tw, ?_⟩
    by_cases e : G.Adj a t; · exact Or.inl e
    obtain ⟨_, p⟩ := c a ma t mt; obtain ⟨w, wm, aw⟩ := ends G p tw.1
    have wt : w ≠ t := fun eq => e (eq ▸ aw)
    exact Or.inr ⟨w, mem_erase.mpr ⟨aw.ne.symm, wm⟩, aw, ((tw.2 w wm aw.ne.symm wt).mp aw).symm⟩

/-- **Pruning sequence certificate.** Each pair names the vertex to delete and its pendant
or twin witness in the current induced graph. An empty sequence accepts exactly a singleton,
not an empty graph. Witnesses are checked again after every deletion.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), crediting the Bandelt–Mulder elimination characterization. -/
@[expose] public def Certificate (G : SimpleGraph V) (S : Finset V) : List (V × V) → Prop
  | [] => S.card = 1
  | (a, t) :: l => Step G S a t ∧ Certificate G (S.erase a) l

private lemma restore_local {S : Finset V} {a t : V} (legal : Step G S a t)
    (h : Local G (S.erase a)) :
    Local G S :=
      legal.2.2.1.elim (fun e => leaf_local G legal.2.1 e h) (fun e => twin_local G legal.2.1 e h)
omit [DecidableEq V] in
private lemma restrict_local {S T : Finset V} (sub : T ⊆ S) (h : Local G S) : Local G T :=
  fun A inc _ _ _ _ p ne na zm => h A (inc.trans sub) p ne na (sub zm)
omit [DecidableEq V] in
private lemma singleton_local (a : V) : Local G {a} := by
  classical
  intro A sub x y z n p ne; have xeq := mem_singleton.mp (sub (start G p))
  have yeq := mem_singleton.mp (sub (finish G p))
  exact (ne (xeq.trans yeq.symm)).elim
private lemma sound {S : Finset V} {l : List (V × V)} (cert : Certificate G S l) :
    S.Nonempty ∧ Conn G S ∧ Local G S := by
  induction l generalizing S with
  | nil =>
    obtain ⟨a, rfl⟩ := card_eq_one.mp cert; refine ⟨singleton_nonempty _, ?_, singleton_local G a⟩
    intro x xm y ym; obtain rfl := mem_singleton.mp xm; obtain rfl := mem_singleton.mp ym
    exact ⟨0, .nil (mem_singleton_self _)⟩
  | cons p l ih =>
    rcases p with ⟨a, t⟩; obtain ⟨legal, rest⟩ := cert; obtain ⟨_, c, h⟩ := ih rest
    exact ⟨⟨a, legal.1⟩, restore_conn G legal c, restore_local G legal h⟩
private lemma complete (S : Finset V) (ne : S.Nonempty) (c : Conn G S) (h : Local G S) :
    ∃ l, Certificate G S l := by
  by_cases eq : S.card = 1; · exact ⟨[], eq⟩
  have pos := card_pos.mpr ne; obtain ⟨a, t, legal⟩ := next_step G c h (by omega)
  have dec := card_erase_lt_of_mem legal.1
  obtain ⟨l, cert⟩ := complete (S.erase a) ⟨t, legal.2.1⟩ (erase_conn G legal c)
    (restrict_local G (erase_subset ..) h)
  exact ⟨(a, t) :: l, legal, cert⟩
termination_by S.card

/-- **Bandelt–Mulder pruning characterization.** A finite simple graph is connected and
distance-hereditary exactly when it can be reduced to a single vertex by legal leaf and twin
deletions. False twins must have a surviving common neighbor. All distances are Mathlib
distances, and every step refers to the surviving induced graph.

Source: Bandelt and Mulder, *Distance-hereditary graphs* (1986; not read; unverified). Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), for the characterization. -/
public theorem pruning_iff [Fintype V] :
    (∃ l, Certificate G univ l) ↔ G.Connected ∧ Hereditary G := by
  constructor
  · rintro ⟨l, cert⟩; obtain ⟨ne, c, loc⟩ := sound G cert; let _ : Nonempty V := ⟨ne.choose⟩
    refine ⟨⟨?_⟩, (metric_univ G).mp (metric_of_local G loc)⟩; intro x y
    obtain ⟨n, p⟩ := c x (mem_univ _) y (mem_univ _); obtain ⟨q, _⟩ := actual_walk G p; exact ⟨q⟩
  · rintro ⟨c, h⟩; let _ := c.nonempty
    apply complete G univ univ_nonempty _ (local_of_metric G ((metric_univ G).mpr h))
    intro x _ y _
    exact ⟨(c x y).some.length, of_walk G Hom.id univ (fun _ => mem_univ _) (c x y).some⟩

section FiniteCheck
variable [DecidableRel G.Adj]

/-- **Checking one deletion.** Verify current membership, the local pendant or twin
condition, and attachment to the remaining graph. A proposed witness that was deleted
earlier cannot justify another step.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), for pendant and twin elimination; the certificate verifier is derived here. -/
@[expose] public def checkStep (S : Finset V) (a t : V) : Bool := decide
  (a ∈ S ∧ t ∈ S.erase a ∧ ((G.Adj a t ∧ ∀ z ∈ S, G.Adj a z → z = t) ∨
    (a ≠ t ∧ ∀ w ∈ S, w ≠ a → w ≠ t → (G.Adj a w ↔ G.Adj t w))) ∧
    (G.Adj a t ∨ ∃ w ∈ S.erase a, G.Adj a w ∧ G.Adj w t))

/-- **Correctness of the local deletion test.** Acceptance is precisely the mathematical
pruning relation in the current graph, including both types of twins.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1); this finite formulation is derived here. -/
public theorem checkStep_spec (S : Finset V) (a t : V) :
    checkStep G S a t = true ↔ Step G S a t := by
  simp only [checkStep, decide_eq_true_eq, Step, Leaf, Twins]

/-- **Verification of a pruning sequence.** Read each deletion against the remaining
vertex set. A sequence ending too early, continuing past the singleton, or deleting the same
vertex twice is rejected.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), for the elimination characterization; this verifier is derived here. -/
@[expose] public def check (S : Finset V) : List (V × V) → Bool
  | [] => decide (S.card = 1)
  | (a, t) :: l => checkStep G S a t && check (S.erase a) l

/-- **Correctness of the full certificate verifier.** The Boolean verifier accepts
exactly the sequences certifying legal deletions down to one vertex.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1); correctness follows by induction on the submitted sequence. -/
public theorem check_spec (S : Finset V) (l : List (V × V)) :
    check G S l = true ↔ Certificate G S l := by
  induction l generalizing S with
  | nil => simp [check, Certificate]
  | cons p l ih =>
    rcases p with ⟨a, t⟩
    simp only [check, Certificate, Bool.and_eq_true, checkStep_spec, ih]

omit [DecidableRel G.Adj] in
/-- **Length of a valid pruning sequence.** Exactly one current vertex disappears per
step and one remains at the end. In particular a singleton needs no deletion.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), for the elimination sequence. -/
public theorem cert_length {S : Finset V} {l : List (V × V)} (cert : Certificate G S l) :
    l.length + 1 = S.card := by
  induction l generalizing S with
  | nil => exact cert.symm
  | cons p l ih =>
    rcases p with ⟨a, t⟩; obtain ⟨step, rest⟩ := cert; have := ih rest
    have := card_erase_add_one step.1; simp only [List.length_cons]; omega

omit [DecidableRel G.Adj] in
/-- **Any legal pruning choice is safe.** A valid sequence exists before a legal deletion
if and only if one exists after it. Thus finding a certificate does not require exploring
alternative deletion orders.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), for the elimination characterization; the tie-choice independence follows from the metric proof. -/
public theorem safe_step {S : Finset V} {a t : V} (legal : Step G S a t) :
    (∃ l, Certificate G S l) ↔ ∃ l, Certificate G (S.erase a) l := by
  constructor
  · rintro ⟨l, cert⟩; obtain ⟨_, c, h⟩ := sound G cert
    exact complete G _ ⟨t, legal.2.1⟩ (erase_conn G legal c) (restrict_local G (erase_subset ..) h)
  · rintro ⟨l, h⟩; exact ⟨(a, t) :: l, legal, h⟩

end FiniteCheck

section Greedy
variable {W : Type*} [LinearOrder W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- **Lexicographic order on deletion pairs.** The order used to break ties between legal
pruning steps in `recognize`. -/
@[expose, instance_reducible] public def pairOrder : LinearOrder (W × W) :=
  LinearOrder.lift' (toLex : W × W → Lex (W × W)) toLex.injective

attribute [local instance] pairOrder

/-- **Legal pruning steps.** The pairs `(a, t)` of active vertices for which deleting `a`
with witness `t` passes `checkStep`. -/
@[expose] public def candidates (S : Finset W) : Finset (W × W) :=
  (S.product S).filter fun p => checkStep H S p.1 p.2
private lemma picked {S : Finset W} {p : W × W} (m : p ∈ candidates H S) : Step H S p.1 p.2 :=
  (checkStep_spec ..).mp (mem_filter.mp m).2

/-- **Greedy pruning certificate generator.** Return the deletion pairs, or `none` if no
sequence exists. A linear vertex order is used only to break ties between legal steps.
This exhaustive local search has no asserted linear-time bound.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), for pruning by pendant vertices and twins; the finite recognizer is derived here. -/
@[expose] public def recognize (S : Finset W) : Option (List (W × W)) :=
  if S.card = 1 then some [] else
    if h : (candidates H S).Nonempty then
      let p := (candidates H S).min' h
      (recognize (S.erase p.1)).map (List.cons p)
    else none
termination_by S.card
decreasing_by exact card_erase_lt_of_mem (picked H ((candidates H S).min'_mem h)).1

private lemma recognize_exact (S : Finset W) :
    (∀ l, recognize H S = some l → Certificate H S l) ∧
      ((∃ l, Certificate H S l) → ∃ l, recognize H S = some l) := by
  rw [recognize]; split
  · rename_i eq; exact ⟨fun l h => (Option.some.inj h) ▸ eq, fun _ => ⟨[], rfl⟩⟩
  split
  · rename_i ne; let p := (candidates H S).min' ne
    have step := picked H ((candidates H S).min'_mem ne)
    have dec : (S.erase p.1).card < S.card := card_erase_lt_of_mem step.1
    obtain ⟨verify, produce⟩ := recognize_exact (S.erase p.1)
    constructor
    · intro l e; obtain ⟨l', h, eq⟩ := Option.map_eq_some_iff.mp e
      obtain rfl := eq; exact And.intro step (verify _ h)
    · intro yes; obtain ⟨l, e⟩ := produce ((safe_step H step).mp yes)
      exact ⟨p :: l, by change (recognize H (S.erase p.1)).map _ = _; rw [e]; rfl⟩
  · rename_i no; refine ⟨fun _ impossible => by contradiction, ?_⟩; rintro ⟨l, cert⟩
    cases l with
    | nil => contradiction
    | cons p l =>
      rcases p with ⟨a, t⟩; have step := cert.1; exact (no ⟨(a, t), mem_filter.mpr
        ⟨mem_product.mpr ⟨step.1, (mem_erase.mp step.2.1).2⟩, (checkStep_spec ..).mpr step⟩⟩).elim
termination_by S.card

/-- **Soundness of the generated certificate.** Any returned list passes the independent
step-by-step verifier.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1); correctness follows from legal step selection. -/
public theorem recognize_sound {S : Finset W} {l : List (W × W)} (h : recognize H S = some l) :
    check H S l = true := (check_spec ..).mpr ((recognize_exact H S).1 l h)

/-- **Complete recognition by greedy pruning.** On the full vertex set, the procedure
returns a certificate exactly for connected distance-hereditary graphs. The empty graph
on no vertices is rejected, and a singleton is accepted.

Source: Bandelt and Mulder, *Distance-hereditary graphs* (1986; not read; unverified). Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1); this algorithmic equivalence is derived here. -/
public theorem recognize_spec [Fintype W] :
    (∃ l, recognize H univ = some l) ↔ H.Connected ∧ Hereditary H := by
  rw [← pruning_iff]
  exact ⟨fun ⟨l, e⟩ => ⟨l, (recognize_exact H univ).1 _ e⟩, (recognize_exact H univ).2⟩

end Greedy

omit [DecidableEq V] in
/-- **Distance heredity from preservation of two-step connections.** In a finite graph it
suffices to check pairs of distinct nonadjacent vertices with an ambient common neighbor.
Every connected induced subgraph containing the pair must contain a common neighbor of its
own. No assumption that the ambient graph is connected is necessary for this equivalence.

Source: Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1), for distance preservation; this local witness characterization is derived here. -/
public theorem two_hop_iff [Finite V] : Hereditary G ↔
    ∀ S : Set V, (G.induce S).Connected → ∀ x y : S, x ≠ y → ¬G.Adj x y →
      (∃ z : V, G.Adj x z ∧ G.Adj z y) → ∃ w : S, G.Adj x w ∧ G.Adj w y := by
  classical
  let _ := Fintype.ofFinite V
  rw [← metric_univ]; constructor
  · intro h S c x y ne na common; obtain ⟨z, xz, zy⟩ := common
    let A := S.toFinset
    have p := of_walk G (Embedding.induce S).toHom A
      (fun v => Set.mem_toFinset.mpr v.prop) (c x y).some
    obtain ⟨w, wm, xw, wy⟩ := local_of_metric G h A (subset_univ _) p
      (fun eq => ne (Subtype.ext eq)) na (mem_univ z) xz zy
    exact ⟨⟨w, Set.mem_toFinset.mp wm⟩, xw, wy⟩
  · intro check; apply metric_of_local; intro A _ x y z n p ne na _ xz zy
    obtain ⟨C, sub, xm, conn, reach⟩ := component_conn G A (start G p)
    obtain ⟨w, xw, wy⟩ := check (C : Set V) (connected_of_chains G ⟨x, xm⟩ conn)
      ⟨x, xm⟩ ⟨y, reach _ _ p⟩
      (fun eq => ne (congrArg Subtype.val eq)) na ⟨z, xz, zy⟩
    exact ⟨w, sub w.prop, xw, wy⟩

/-- **A pendant vertex or twin pair always exists.** A finite nontrivial connected
distance-hereditary graph admits a first reduction. The surviving witness is also part of
the conclusion, so the reduction can be checked before the rest of a sequence is known.

Source: Bandelt and Mulder, *Distance-hereditary graphs* (1986; not read; unverified), as cited in Jacob, [p. 1](https://arxiv.org/pdf/2504.12857v2#page=1). -/
public theorem first_step [Fintype V] (conn : G.Connected) (dh : Hereditary G)
    (big : 2 ≤ Fintype.card V) : ∃ a t, Step G univ a t := by
  obtain ⟨l, cert⟩ := (pruning_iff G).mpr ⟨conn, dh⟩; cases l with
  | nil => have eq : (univ : Finset V).card = 1 := cert; rw [card_univ] at eq; omega
  | cons p l => rcases p with ⟨a, t⟩; exact ⟨a, t, cert.1⟩

end SimpleGraph.DistancePruning
