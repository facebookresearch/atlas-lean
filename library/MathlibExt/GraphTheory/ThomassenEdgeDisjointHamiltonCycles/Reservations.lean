/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCycles.Dominators
public import MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCycles.Repair
import Mathlib.Tactic.Linarith

/-!
# Simultaneous reservations for the connectors

A connector has a prescribed starting vertex, a sequence of locked arcs and an ending
vertex. We route all gaps of all connectors at once. A locked arc `x → y` for `v`
can later be expanded to `x → v → y` if the arm containing `v` was cut short.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TournamentPaths

open MathlibExt.GraphTheory.TournamentStrongConnectivityShared
open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open Finset List

variable {V ι : Type*} {n k r d H f : ℕ} {T : Fin n → Fin n → Prop}

private def plain (s t : V) (L : List (V × V)) :=
  s :: (L.flatMap (fun e => [e.1, e.2]) ++ [t])

private def gaps (s t : V) : List (V × V) → List (V × V)
  | [] => [(s, t)]
  | (x, y) :: L => (s, x) :: gaps y t L

private theorem sinks {s t : V} {L : List (V × V)} (h : (plain s t L).Nodup) :
    ((gaps s t L).map Prod.snd).Nodup ∧ ∀ e ∈ gaps s t L, e.2 ∈ plain s t L := by
  induction L generalizing s with
  | nil => simp [gaps, plain]
  | cons e L ih =>
    obtain ⟨x, y⟩ := e
    change (s :: x :: plain y t L).Nodup at h
    obtain ⟨hn, hm⟩ := ih h.of_cons.of_cons
    rw [gaps, List.map_cons, nodup_cons]
    refine ⟨⟨?_, hn⟩, ?_⟩
    · intro hx
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hx
      change e.2 = x at heq
      exact h.of_cons.notMem (heq ▸ hm _ he)
    · intro e he
      rcases mem_cons.mp he with rfl | he
      · exact mem_cons_of_mem _ mem_cons_self
      · exact mem_cons_of_mem _ (mem_cons_of_mem _ (hm _ he))

private theorem thread {R : V → V → Prop} (s t : V) (L : List (V × V))
    (q : V × V → List V) (h : ∀ e ∈ gaps s t L, (e.1 :: (q e ++ [e.2])).IsChain R)
    (he : ∀ e ∈ L, R e.1 e.2) :
    ∃ l : List V, l.head? = some s ∧ l.getLast? = some t ∧ l.IsChain R ∧
      l.Perm (plain s t L ++ (gaps s t L).flatMap q) ∧ ∀ e ∈ L, [e.1, e.2] <:+: l := by
  induction L generalizing s with
  | nil =>
    refine ⟨s :: (q (s, t) ++ [t]), rfl, ?_, h (s, t) (by simp [gaps]), ?_, by simp⟩
    · rw [getLast?_cons_of_ne_nil (by simp), getLast?_concat]
    · simp [plain, gaps]
  | cons e L ih =>
    obtain ⟨x, y⟩ := e
    rw [gaps] at h ⊢
    obtain ⟨l, hh, ht, hc, hp, hm⟩ := ih y (fun e h' => h _ (mem_cons_of_mem _ h'))
      (fun e h' => he _ (mem_cons_of_mem _ h'))
    obtain ⟨w, rfl⟩ := head?_eq_some_iff.mp hh
    let u := q (s, x)
    have h₁ : ((s :: u) ++ [x]).IsChain R := h _ mem_cons_self
    have h₂ : (x :: y :: w).IsChain R := isChain_cons_cons.mpr ⟨he _ mem_cons_self, hc⟩
    refine ⟨(s :: u) ++ x :: y :: w, rfl, ?_, ?_, ?_, ?_⟩
    · rw [getLast?_append_of_ne_nil _ (cons_ne_nil _ _), getLast?_cons_of_ne_nil (cons_ne_nil _ _)]
      exact ht
    · exact h₁.left_of_append.append h₂ (isChain_append.mp h₁).2.2
    · let g := (gaps y t L).flatMap q
      have e₁ := (hp.cons x).append_left u
      have e₂ := (perm_append_comm (l₁ := u) (l₂ := x :: plain y t L)).append_right g
      rw [List.append_assoc, List.cons_append] at e₂
      have e₃ := (e₁.trans e₂).cons s
      simpa [plain, g, u, List.append_assoc] using e₃
    · intro e h'
      apply IsInfix.trans _ infix_append_right
      rcases mem_cons.mp h' with rfl | h'
      · exact ⟨[], w, rfl⟩
      · exact (hm _ h').trans (suffix_cons _ _).isInfix

private theorem connectors [Finite ι] (ht : IsTournament T)
    (hc : IsStronglyKConnectedOn T univ f) (hf : 10000 * (H + 1) ^ 2 ≤ f)
    (U : Finset (Fin n)) (hu : U.card ≤ 8 * H)
    (s t : ι → Fin n) (L : ι → List (Fin n × Fin n))
    (hn : ∀ i, (plain (s i) (t i) (L i)).Nodup)
    (hd : Pairwise fun i j => (plain (s i) (t i) (L i)).Disjoint (plain (s j) (t j) (L j)))
    (hs : ∀ i, ∀ x ∈ plain (s i) (t i) (L i), x ∈ U) (he : ∀ i, ∀ e ∈ L i, T e.1 e.2) :
    ∃ p : ι → List (Fin n), (∀ i, (p i).head? = some (s i) ∧ (p i).getLast? = some (t i) ∧
      (p i).IsChain T ∧ (p i).Nodup ∧ (∀ e ∈ L i, [e.1, e.2] <:+: p i) ∧
      ∀ x ∈ p i, x ∈ U → x ∈ plain (s i) (t i) (L i)) ∧
      Pairwise fun i j => (p i).Disjoint (p j) := by
  classical
  let _ := Fintype.ofFinite ι
  let G (i) := gaps (s i) (t i) (L i)
  let D := univ.biUnion fun i => (G i).toFinset
  have hm (i) {e} (h : e ∈ G i) : e ∈ D :=
    mem_biUnion.mpr ⟨i, mem_univ _, mem_toFinset.mpr h⟩
  have mem {e} (h : e ∈ D) : ∃ i, e ∈ G i := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact ⟨i, mem_toFinset.mp hi⟩
  have inj : Set.InjOn Prod.snd (↑D : Set (Fin n × Fin n)) := by
    intro a ha b hb heq
    obtain ⟨i, hi⟩ := mem ha
    obtain ⟨j, hj⟩ := mem hb
    have eq : i = j := by
      by_contra e
      exact hd e ((sinks (hn i)).2 _ hi) (heq.symm ▸ (sinks (hn j)).2 _ hj)
    subst j
    exact inj_on_of_nodup_map (sinks (hn i)).1 hi hj heq
  have hU {e} (h : e ∈ D) : e.2 ∈ U := by
    obtain ⟨i, hi⟩ := mem h
    exact hs _ _ ((sinks (hn i)).2 _ hi)
  have count : Fintype.card ↥D ≤ 8 * H := by
    rw [Fintype.card_coe]
    exact (card_le_card_of_injOn Prod.snd (fun _ h => hU h) inj).trans hu
  obtain ⟨p, hp, hp'⟩ := linkage ht hc (M := 8 * H) (by nlinarith) hu count
    (fun i : ↥D => i.val.1) (fun i => i.val.2)
    (fun i j h => Subtype.ext (inj i.property j.property h)) (fun i => hU i.property)
  let q (e) := if h : e ∈ D then p ⟨e, h⟩ else []
  have eq (e) (h : e ∈ D) : q e = p ⟨e, h⟩ := dite_eq_left h
  have nq (i) (e) (h : e ∈ G i) : (q e).Nodup := by
    rw [eq _ (hm _ h)]
    exact (hp _).1
  have dq {i j a b} (ha : a ∈ G i) (hb : b ∈ G j) (ne : a ≠ b) :
      (q a).Disjoint (q b) := by
    rw [eq _ (hm _ ha), eq _ (hm _ hb)]
    exact hp' (fun h => ne (congrArg Subtype.val h))
  have cq (i) (e) (h : e ∈ G i) : (e.1 :: (q e ++ [e.2])).IsChain T := by
    rw [eq _ (hm _ h)]
    exact (hp ⟨e, hm i h⟩).2.1
  have avoid (i) (x) (hx : x ∈ (G i).flatMap q) : x ∉ U := by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    rw [eq _ (hm _ he)] at hx
    exact (hp _).2.2 x hx
  choose l hh hl hT perm keep using fun i => thread (s i) (t i) (L i) q (cq i) (he i)
  refine ⟨l, fun i => ⟨hh i, hl i, hT i, ?_, keep i, ?_⟩, ?_⟩
  · apply (perm i).nodup_iff.mpr
    have hg : (G i).Nodup := Nodup.of_map _ (sinks (hn i)).1
    exact (hn i).append (nodup_flatMap.mpr ⟨nq i,
      hg.pairwise_of_forall_ne fun _ h₁ _ h₂ => dq h₁ h₂⟩)
      (fun x hx hx' => avoid i x hx' (hs i x hx))
  · exact fun x hx hu => (mem_append.mp ((perm i).mem_iff.mp hx)).resolve_right
      (fun he => avoid _ x he hu)
  · intro i j hij x hx hx'
    rcases mem_append.mp ((perm i).mem_iff.mp hx) with h | h <;>
      rcases mem_append.mp ((perm j).mem_iff.mp hx') with h' | h'
    · exact hd hij h h'
    · exact avoid j x h' (hs i x h)
    · exact avoid i x h (hs j x h')
    · obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp h
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp h'
      have hne : a ≠ b := by
        rintro rfl
        exact hd hij ((sinks (hn i)).2 _ ha) ((sinks (hn j)).2 _ hb)
      exact dq (i := i) (j := j) ha hb hne hxa hxb

namespace Fans

variable (A : Fans T k r d H)

/-- All vertices of the arms of round `j`, except the terminals. -/
def bodies (j : Fin k) : Finset (Fin n) :=
  univ.biUnion fun i => (A.arm j i).body.toFinset

/-- The set of vertices in any arm, terminals included. -/
def allArms : Finset (Fin n) :=
  (univ : Finset (Fin k × Bool × Fin r)).biUnion fun i => (A.arm i.1 i.2).full.toFinset

/-- Membership in the union of the bodies in one round. -/
theorem mem_bodies {j : Fin k} {v : Fin n} : v ∈ A.bodies j ↔ ∃ i, v ∈ (A.arm j i).body := by
  simp only [bodies, mem_biUnion, mem_univ, true_and, mem_toFinset]

/-- Every occurrence in a body belongs to the full list of that arm. -/
theorem body_full {j : Fin k} {i : Bool × Fin r} {v : Fin n} (hv : v ∈ (A.arm j i).body) :
    v ∈ (A.arm j i).full := mem_append_left _ hv

/-- The terminal belongs to its arm. -/
theorem tip_full (j : Fin k) (i : Bool × Fin r) : (A.arm j i).tip ∈ (A.arm j i).full := by
  simp [Arm.full]

/-- Each arm is contained in the union over the rounds. -/
theorem mem_all {j : Fin k} {i : Bool × Fin r} {v : Fin n} (hv : v ∈ (A.arm j i).full) :
    v ∈ A.allArms := mem_biUnion.mpr ⟨(j, i), mem_univ _, mem_toFinset.mpr hv⟩

/-- A terminal determines its round and arm. -/
theorem tip_eq {j j' : Fin k} {i i' : Bool × Fin r}
    (he : (A.arm j i).tip = (A.arm j' i').tip) : j = j' ∧ i = i' := by
  have h := A.unique j i j' i' _ (A.tip_full j i) (he.symm ▸ A.tip_full j' i')
  exact ⟨h.2.resolve_right (A.tip j i), h.1⟩

/-- No terminal occurs in a body in any round. -/
theorem tip_not_body (j : Fin k) (i : Bool × Fin r) (j' : Fin k) :
    (A.arm j i).tip ∉ A.bodies j' := by
  intro h
  obtain ⟨i', hi⟩ := A.mem_bodies.mp h
  obtain ⟨rfl, he⟩ := A.unique j i j' i' _ (A.tip_full j i) (A.body_full hi)
  obtain rfl := he.resolve_right (A.tip j i)
  have hs : ((A.arm j i).body ++ [(A.arm j i).tip]).Nodup := A.simple j i
  exact hs.disjoint hi (by simp)

/-- The seed set is contained in the bodies of each round. -/
theorem seed_body (j : Fin k) : A.seeds ⊆ A.bodies j := by
  intro x hx
  obtain ⟨i, he⟩ := (A.seed j x).mp hx
  have hm := List.mem_of_mem_head? (show x ∈ (A.arm j i).full.head? from he)
  rcases mem_append.mp hm with h | h
  · exact A.mem_bodies.mpr ⟨i, h⟩
  · exact (A.tip j i (List.mem_singleton.mp h ▸ hx)).elim

/-- The union of all arms contains at most the number of lists times their length bound. -/
theorem all_card : A.allArms.card ≤ k * (2 * r) * (d + 1) := by
  refine (card_biUnion_le_card_mul _ _ (d + 1) fun i _ =>
    (toFinset_card_le _).trans (A.length i.1 i.2)).trans ?_
  simp

/-- One round has at most `2 * r * (d + 1)` vertices in its arm bodies. -/
theorem bodies_card (j : Fin k) : (A.bodies j).card ≤ 2 * r * (d + 1) := by
  refine (card_biUnion_le_card_mul _ _ (d + 1) fun i _ =>
    (toFinset_card_le _).trans (le_trans ?_ (A.length j i))).trans ?_
  · simp [Arm.full]
  · simp

end Fans

/-- A family of disjoint connectors in all rounds. Each arm body vertex `v` of round `j`
has a separate locked consecutive pair `x j v, y j v` in one of its connectors. The
two arcs through `v` are available as alternatives. The `2 * r` common filler vertices lie
outside the arms and connectors and are not exceptional in either direction. -/
structure Reservations {T : Fin n → Fin n → Prop} (A : Fans T k r d H) where
  /-- The common filler set. -/
  fill : Finset (Fin n)
  /-- A path from each entry to the corresponding exit. -/
  path : Fin k → Fin r → List (Fin n)
  /-- Left vertex of the locked pair for a vertex in a body. -/
  x : Fin k → Fin n → Fin n
  /-- Right vertex of the locked pair for a vertex in a body. -/
  y : Fin k → Fin n → Fin n
  size : fill.card = 2 * r
  fresh : ∀ v ∈ fill, v ∉ A.allArms ∧ ∀ b, v ∉ A.bad b
  head : ∀ j i, (path j i).head? = some (A.arm j (false, i)).tip
  last : ∀ j i, (path j i).getLast? = some (A.arm j (true, i)).tip
  chain : ∀ j i, (path j i).IsChain T
  simple : ∀ j i, (path j i).Nodup
  unique : ∀ j i j' i' v, v ∈ path j i → v ∈ path j' i' → j = j' ∧ i = i'
  avoid : ∀ j i v, v ∈ path j i → v ∉ fill ∧ ∀ j', v ∉ A.bodies j'
  pair : ∀ j v, v ∈ A.bodies j → ∃ i, [x j v, y j v] <:+: path j i
  arcs : ∀ j v, v ∈ A.bodies j → T (x j v) v ∧ T v (y j v)
  distinct : ∀ j v, v ∈ A.bodies j → ∀ w, w ∈ A.bodies j → v ≠ w →
    [x j v, y j v].Disjoint [x j w, y j w]

private theorem triangle (ht : IsTournament T) (hc : IsStronglyKConnectedOn T univ f)
    (v : Fin n) (F : Finset (Fin n)) (hv : v ∈ F) (hF : F.card < f) :
    ∃ x y, x ∉ F ∧ y ∉ F ∧ T x v ∧ T v y ∧ T x y := by
  classical
  let S := univ.filter fun x => T x v ∧ x ∉ F
  obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card
    (hF.trans_le (degree_ge (reverse_connected hc) (mem_univ v)))
  obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card
    (hF.trans_le (degree_ge hc (mem_univ v)))
  have h₁ : a ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp ha).2, ha'⟩
  have h₂ : b ∉ S := fun h => (ht.2 v b (fun e => hb' (e ▸ hv))).mp (Finset.mem_filter.mp hb).2
    (Finset.mem_filter.mp h).2.1
  have path := hc.2 F (subset_univ _) hF a (mem_sdiff.mpr ⟨mem_univ _, ha'⟩) b
    (mem_sdiff.mpr ⟨mem_univ _, hb'⟩)
  obtain ⟨x, hx, y, hy, hys, e⟩ := crossing path h₁ h₂
  have hyn := (mem_sdiff.mp hy).2
  have hyv : T v y := (ht.2 v y (fun e => hyn (e ▸ hv))).mpr
    (fun h => hys (Finset.mem_filter.mpr ⟨mem_univ _, h, hyn⟩))
  exact ⟨x, y, (Finset.mem_filter.mp hx).2.2, hyn, (Finset.mem_filter.mp hx).2.1, hyv, e⟩

private theorem fillers (A : Fans T k r d H) (hn : 10000 * (H + 1) ^ 2 < n)
    (h₁ : 2 * r ≤ H) (h₂ : k * (2 * r) * (d + 1) ≤ H) :
    ∃ F : Finset (Fin n), F.card = 2 * r ∧ ∀ v ∈ F, v ∉ A.allArms ∧ ∀ b, v ∉ A.bad b := by
  let B := A.allArms ∪ (A.bad false ∪ A.bad true)
  have h : 2 * r ≤ (univ \ B).card := by
    have hu := A.all_card.trans h₂
    have hn' : 4 * H < n := by nlinarith
    have hB := card_union_le A.allArms (A.bad false ∪ A.bad true)
    have h' := card_union_le (A.bad false) (A.bad true)
    have h₃ := A.few false
    have h₄ := A.few true
    rw [card_sdiff_of_subset (subset_univ _), card_fin]
    dsimp [B]
    omega
  obtain ⟨F, hf, hc⟩ := exists_subset_card_eq h
  refine ⟨F, hc, fun v hv => ?_⟩
  have he := (mem_sdiff.mp (hf hv)).2
  simp only [B, Finset.mem_union, not_or] at he
  refine ⟨he.1, ?_⟩
  intro b
  cases b
  · exact he.2.1
  · exact he.2.2

private theorem locks (A : Fans T k r d H) (ht : IsTournament T)
    (hc : IsStronglyKConnectedOn T univ f) (hf : 10000 * (H + 1) ^ 2 ≤ f)
    (h₂ : k * (2 * r) * (d + 1) ≤ H) (F : Finset (Fin n)) (hF : F.card ≤ H) :
    ∃ (U : Finset (Fin n)) (x y : Fin k → Fin n → Fin n), U.card ≤ 8 * H ∧ F ⊆ U ∧
      A.allArms ⊆ U ∧ (∀ j v, v ∈ A.bodies j → T (x j v) v ∧ T v (y j v) ∧ T (x j v) (y j v) ∧
        ∀ w ∈ [x j v, y j v], w ∈ U ∧ w ∉ F ∧ w ∉ A.allArms) ∧
      ∀ j v, v ∈ A.bodies j → ∀ j' w, w ∈ A.bodies j' → (j, v) ≠ (j', w) →
        [x j v, y j v].Disjoint [x j' w, y j' w] := by
  classical
  let I := univ.biUnion fun j => (A.bodies j).image (Prod.mk j)
  have mem (j v) : (j, v) ∈ I ↔ v ∈ A.bodies j := by simp [I]
  have size : Fintype.card ↥I * 2 ≤ 2 * H := by
    have h : I.card ≤ k * (2 * r * (d + 1)) := by
      refine (card_biUnion_le_card_mul _ _ (2 * r * (d + 1))
        fun j _ => card_image_le.trans (A.bodies_card j)).trans ?_
      simp
    rw [Fintype.card_coe]
    rw [Nat.mul_assoc k] at h₂
    omega
  let P (i : ↥I) (l : List (Fin n)) := ∃ x y, l = [x, y] ∧ T x i.val.2 ∧ T i.val.2 y ∧
    T x y ∧ ∀ w ∈ l, w ∉ F ∧ w ∉ A.allArms
  have step (i : ↥I) (S : Finset (Fin n)) (hs : S.card ≤ Fintype.card ↥I * 2) :
      ∃ l, P i l ∧ l.length ≤ 2 ∧ ∀ v ∈ l, v ∉ S := by
    have hv : i.val.2 ∈ A.allArms := by
      obtain ⟨b, h⟩ := A.mem_bodies.mp ((mem _ _).mp i.property)
      exact A.mem_all (A.body_full h)
    have hsize : (S ∪ (F ∪ A.allArms)).card < f := by
      have hu := A.all_card.trans h₂
      have := card_union_le F A.allArms
      exact (card_union_le _ _).trans_lt (by nlinarith)
    obtain ⟨x, y, hx, hy, e, e', h⟩ := triangle ht hc _ _ (mem_union_right S
      (mem_union_right F hv)) hsize
    simp only [Finset.mem_union, not_or] at hx hy
    exact ⟨[x, y], ⟨x, y, rfl, e, e', h, by simp [hx, hy]⟩, by simp, by simp [hx, hy]⟩
  obtain ⟨l, hl, hd⟩ := pack 2 P step
  choose a b hab using fun i => (hl i).1
  let x j v := if h : (j, v) ∈ I then a ⟨(j, v), h⟩ else v
  let y j v := if h : (j, v) ∈ I then b ⟨(j, v), h⟩ else v
  let D := univ.biUnion fun i => (l i).toFinset
  have hD : D.card ≤ 2 * H := (card_biUnion_le_card_mul univ _ 2 fun i _ =>
    (toFinset_card_le _).trans (hl i).2).trans (by simpa using size)
  refine ⟨F ∪ A.allArms ∪ D, x, y, ?_, ?_, ?_, ?_, ?_⟩
  · have := card_union_le F A.allArms
    have := A.all_card.trans h₂
    exact (card_union_le _ _).trans (by omega)
  · exact fun v h => mem_union_left _ (mem_union_left _ h)
  · exact fun v h => mem_union_left _ (mem_union_right _ h)
  · intro j v hv
    have hi := (mem j v).mpr hv
    let i : ↥I := ⟨(j, v), hi⟩
    obtain ⟨he, e, e', h, hg⟩ := hab i
    simp only [x, y, dite_eq_left hi]
    refine ⟨e, e', h, ?_⟩
    intro w hw
    have hw' : w ∈ l i := by rw [he]; exact hw
    exact ⟨mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_toFinset.mpr hw'⟩), hg _ hw'⟩
  · intro j v hv j' w hw hne
    have hi := (mem j v).mpr hv
    have hi' := (mem j' w).mpr hw
    have he := hd (i := ⟨(j, v), hi⟩) (j := ⟨(j', w), hi'⟩) (fun h => hne (congrArg Subtype.val h))
    dsimp only at he
    rw [(hab _).1, (hab _).1] at he
    simpa only [x, y, dite_eq_left hi, dite_eq_left hi'] using he

private theorem templates (A : Fans T k r d H) (ht : IsTournament T) (hr : 0 < r)
    (F U : Finset (Fin n)) (hF : ∀ v ∈ F, v ∉ A.allArms) (hU : A.allArms ⊆ U)
    (x y : Fin k → Fin n → Fin n)
    (he : ∀ j v, v ∈ A.bodies j → T (x j v) v ∧ T v (y j v) ∧ T (x j v) (y j v) ∧
      ∀ w ∈ [x j v, y j v], w ∈ U ∧ w ∉ F ∧ w ∉ A.allArms)
    (hd : ∀ j v, v ∈ A.bodies j → ∀ j' w, w ∈ A.bodies j' → (j, v) ≠ (j', w) →
      [x j v, y j v].Disjoint [x j' w, y j' w]) :
    ∃ L : Fin k × Fin r → List (Fin n × Fin n),
      let P := fun i => plain (A.arm i.1 (false, i.2)).tip (A.arm i.1 (true, i.2)).tip (L i)
      (∀ i, (P i).Nodup) ∧ (Pairwise fun i j => (P i).Disjoint (P j)) ∧
      (∀ i, ∀ w ∈ P i, w ∈ U ∧ w ∉ F ∧ ∀ j, w ∉ A.bodies j) ∧
      (∀ i, ∀ e ∈ L i, T e.1 e.2) ∧ ∀ j v, v ∈ A.bodies j → ∃ i, (x j v, y j v) ∈ L (j, i) := by
  let u : Fin r := ⟨0, hr⟩
  let B (i : Fin k × Fin r) := if i.2 = u then A.bodies i.1 else ∅
  let L (i : Fin k × Fin r) := (B i).toList.map fun v => (x i.1 v, y i.1 v)
  let Q (i : Fin k × Fin r) := (B i).toList.flatMap fun v => [x i.1 v, y i.1 v]
  let a (i : Fin k × Fin r) b := (A.arm i.1 (b, i.2)).tip
  let P (i) := plain (a i false) (a i true) (L i)
  have eq (i) : P i = a i false :: (Q i ++ [a i true]) := by
    simp only [P, plain, L, flatMap_map, Q]
  have hb {i v} (hv : v ∈ (B i).toList) : i.2 = u ∧ v ∈ A.bodies i.1 := by
    by_cases hi : i.2 = u
    · exact ⟨hi, by simpa [B, hi] using hv⟩
    · simp [B, hi] at hv
  have hm {i w} (hw : w ∈ Q i) :
      ∃ v, i.2 = u ∧ v ∈ A.bodies i.1 ∧ w ∈ [x i.1 v, y i.1 v] := by
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp hw
    exact ⟨v, (hb hv).1, (hb hv).2, h⟩
  have hq {i w} (hw : w ∈ Q i) : w ∈ U ∧ w ∉ F ∧ w ∉ A.allArms := by
    obtain ⟨v, _, hv, h⟩ := hm hw
    exact (he _ _ hv).2.2.2 w h
  have ha (i b) : a i b ∈ A.allArms := A.mem_all (A.tip_full _ _)
  have ha' {i j b c} (h : a i b = a j c) : i = j ∧ b = c := by
    obtain ⟨e, e'⟩ := A.tip_eq h
    exact ⟨Prod.ext e (Prod.mk.inj e').2, (Prod.mk.inj e').1⟩
  have split {i w} (hw : w ∈ P i) : (∃ b, w = a i b) ∨ w ∈ Q i := by
    rw [eq] at hw
    rcases mem_cons.mp hw with e | h
    · exact Or.inl ⟨false, e⟩
    rcases mem_append.mp h with h | h
    · exact Or.inr h
    · exact Or.inl ⟨true, List.mem_singleton.mp h⟩
  refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hn : (Q i).Nodup := by
      apply nodup_flatMap.mpr
      constructor
      · intro v hv
        have h : x i.1 v ≠ y i.1 v := fun e => ht.1 _ (e ▸ (he _ _ (hb hv).2).2.2.1)
        simp [h]
      · exact (B i).nodup_toList.pairwise_of_forall_ne fun _ hv _ hw hne =>
          hd _ _ (hb hv).2 _ _ (hb hw).2 fun e => hne (Prod.mk.inj e).2
    change (P i).Nodup
    rw [eq, nodup_cons, nodup_append']
    refine ⟨?_, hn, nodup_singleton _, ?_⟩
    · intro h
      rcases mem_append.mp h with h | h
      · exact (hq h).2.2 (ha i false)
      · exact Bool.false_ne_true (ha' (List.mem_singleton.mp h)).2
    · intro w hw ht
      exact (hq hw).2.2 ((List.mem_singleton.mp ht).symm ▸ ha i true)
  · intro i j hij w hi hj
    rcases split (i := i) hi with ⟨b, rfl⟩ | hi <;>
      rcases split (i := j) hj with ⟨c, h⟩ | hj
    · exact hij (ha' h).1
    · exact (hq hj).2.2 (ha i b)
    · exact (hq hi).2.2 (h.symm ▸ ha j c)
    · obtain ⟨v, ei, hv, e⟩ := hm hi
      obtain ⟨v', ej, hv', e'⟩ := hm hj
      exact hd _ _ hv _ _ hv' (fun h => hij (Prod.ext (Prod.mk.inj h).1 (ei.trans ej.symm))) e e'
  · intro i w hw
    rcases split (i := i) hw with ⟨b, rfl⟩ | hw
    · exact ⟨hU (ha i b), fun h => hF _ h (ha i b), A.tip_not_body _ _⟩
    refine ⟨(hq hw).1, (hq hw).2.1, ?_⟩
    intro j h
    obtain ⟨z, hz⟩ := A.mem_bodies.mp h
    exact (hq hw).2.2 (A.mem_all (A.body_full hz))
  · intro i e h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact (he _ _ (hb hv).2).2.2.1
  · intro j v hv
    exact ⟨u, List.mem_map.mpr ⟨v, by simp [B, hv], rfl⟩⟩

/-- For `r > 0`, `k * (2 * r) * (d + 1) ≤ H` and `2 * r ≤ H`,
a strongly `f`-connected tournament with `f ≥ 10000 * (H + 1) ^ 2` has simultaneous
reservations for the given arms. -/
theorem reserve (A : Fans T k r d H) (ht : IsTournament T)
    (hc : IsStronglyKConnectedOn T univ f) (hf : 10000 * (H + 1) ^ 2 ≤ f)
    (hr : 0 < r) (h₁ : 2 * r ≤ H) (h₂ : k * (2 * r) * (d + 1) ≤ H) :
    Nonempty (Reservations A) := by
  obtain ⟨F, hs, hgood⟩ := fillers A (hf.trans_lt (by simpa using hc.1)) h₁ h₂
  obtain ⟨U, x, y, hu, hF, hU, he, hd⟩ := locks A ht hc hf h₂ F (hs.le.trans h₁)
  obtain ⟨L, hn, hdis, hw, hT, hm⟩ := templates A ht hr F U (fun v h => (hgood v h).1) hU x y he hd
  obtain ⟨p, hp, hp'⟩ := connectors ht hc hf U hu
    (fun i : Fin k × Fin r => (A.arm i.1 (false, i.2)).tip)
    (fun i => (A.arm i.1 (true, i.2)).tip) L hn hdis (fun i w h => (hw i w h).1) hT
  refine ⟨⟨F, fun j i => p (j, i), x, y, hs, hgood, fun j i => (hp (j, i)).1,
    fun j i => (hp (j, i)).2.1, fun j i => (hp (j, i)).2.2.1,
    fun j i => (hp (j, i)).2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j i j' i' v h h'
    exact Prod.mk.inj (show (j, i) = (j', i') by by_contra ne; exact hp' ne h h')
  · intro j i v h
    have aux (hv : v ∈ U) := (hw (j, i) v ((hp (j, i)).2.2.2.2.2 v h hv)).2
    refine ⟨fun h => (aux (hF h)).1 h, ?_⟩
    intro j' h'
    obtain ⟨i', hm⟩ := A.mem_bodies.mp h'
    exact (aux (hU (A.mem_all (A.body_full hm)))).2 j' h'
  · intro j v h
    obtain ⟨i, hi⟩ := hm j v h
    exact ⟨i, (hp (j, i)).2.2.2.2.1 _ hi⟩
  · exact fun j v h => ⟨(he j v h).1, (he j v h).2.1⟩
  · exact fun j v hv w hw ne => hd j v hv j w hw fun e => ne (Prod.mk.inj e).2

end MathlibExt.GraphTheory.TournamentPaths
