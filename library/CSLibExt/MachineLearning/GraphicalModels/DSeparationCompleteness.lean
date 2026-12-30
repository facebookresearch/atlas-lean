/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.GlobalMarkov
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Defs

/-!
# Completeness of d-separation

The global Markov property (`BayesNet.condIndep_of_dSeparated` in
`CSLibExt/MachineLearning/GraphicalModels/GlobalMarkov.lean`) says that d-separation in the
graph of a Bayesian network implies conditional independence under its joint law. The converse
direction, completeness, says that d-separation is the strongest such graphical test: every
triple that is not d-separated is conditionally dependent under some network on the same graph.

## Main results

* `BayesNet.exists_not_condIndep_of_not_dSeparated`: **completeness of d-separation**. If
  pairwise disjoint sets `X`, `Y`, `Z` of nodes are not d-separated in the graph of a Bayesian
  network with a finite state space of at least two values, then some network with the same
  parent sets and the same state space makes `X` and `Y` conditionally dependent given `Z`.

## Proof

Take an active path from `x ∈ X` to `y ∈ Y`. Each of its colliders has a descendant in `Z`, and
its *route* is a directed path from it into `Z`, built with one fixed choice of next
node for every node, so that two routes that meet go on together. Among the active paths from
`x` to `y`, one with the least sum, over its colliders, of the lengths of their routes is
*clean*: no route meets the path again after leaving it, since replacing the part of the path
between a collider and the first node where its route comes back by that route gives an active
path with a smaller sum.

On a clean path `π` the edges of `π` and of the routes are the *active* edges. The witness
network has the parent sets of the given one: a node with an active parent takes the value `a₁`
exactly when an odd number of its active parents do, and `a₀` otherwise, where `a₀ ≠ a₁`; every
other node is a fair coin on `{a₀, a₁}`. In a configuration of positive probability with all of
`Z` at `a₀`, an even number of the colliders of `π` are at `a₁`, since the parity constraints carry
this count along the routes into `Z`; and along `π` the constraints make the values at `x` and at
`y` differ exactly when that number is odd. So every such configuration takes the same value at
`x` and at `y`, while the configuration with every node at `a₀` and the one with the non-colliders
of `π` at `a₁` and every other node at `a₀` both have positive probability. With `x` at `a₀` and
`y` at `a₁` this breaks the product formula of `CondIndep` for `x`, `y` and `Z`, and decomposition
carries the dependence to `X` and `Y`.

## References

* J. Pearl, *Causal diagrams for empirical research*, Biometrika 82(4) (1995), 669–710, §2.1.
* D. Geiger, T. Verma and J. Pearl, *Identifying independence in Bayesian networks*, Networks
  20(5) (1990), 507–534.
* C. Meek, *Strong completeness and faithfulness in Bayesian networks*, Proc. 11th Conference on
  Uncertainty in Artificial Intelligence (1995); arXiv:1302.4973, §2.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

open Finset Convexity MetaMathlibExt.FiniteWeight

namespace BayesNet

section Witness

variable {α : Type*} {n : ℕ} (b : BayesNet α n)

private lemma edge_asymm {i j : Fin n} (h : b.Edge i j) : ¬b.Edge j i := fun h' =>
  lt_asymm h.1 h'.1

/-! ### Routes into the conditioning set along directed paths -/

/-- Some descendant of `v` is in `Z` (every node is its own descendant). -/
private def Desc (Z : Finset (Fin n)) (v : Fin n) : Prop := ∃ z ∈ Z, b.IsDescendant v z

open Classical in
/-- The next node on the route from `v` into `Z`: a fixed choice of a child of `v` with a
descendant in `Z`, or `v` itself if there is none. -/
private noncomputable def next (Z : Finset (Fin n)) (v : Fin n) : Fin n :=
  if h : ∃ w, b.Edge v w ∧ b.Desc Z w then h.choose else v

open Classical in
/-- The length of the route from `v` into `Z`: the number of its steps up to its first node in `Z`,
or `0` if it never enters `Z`. -/
private noncomputable def dist (Z : Finset (Fin n)) (v : Fin n) : ℕ :=
  if h : ∃ m, (b.next Z)^[m] v ∈ Z then Nat.find h else 0

variable {b} {Z : Finset (Fin n)}

private lemma next_spec {v : Fin n} (h : b.Desc Z v) (hv : v ∉ Z) :
    b.Edge v (b.next Z v) ∧ b.Desc Z (b.next Z v) := by
  have hw : ∃ w, b.Edge v w ∧ b.Desc Z w := by
    obtain ⟨z, hz, hvz⟩ := h
    rcases Relation.ReflTransGen.cases_head hvz with rfl | ⟨w, hvw, hwz⟩
    exacts [absurd hz hv, ⟨w, hvw, z, hz, hwz⟩]
  rw [next, dite_eq_left hw]
  exact hw.choose_spec

private lemma iter_dist {v : Fin n} (h : b.Desc Z v) : (b.next Z)^[b.dist Z v] v ∈ Z := by
  have hex : ∃ m, (b.next Z)^[m] v ∈ Z := by
    induction v using WellFoundedGT.induction with
    | ind v ih =>
      by_cases hv : v ∈ Z
      · exact ⟨0, hv⟩
      · obtain ⟨m, hm⟩ := ih _ (next_spec h hv).1.1 (next_spec h hv).2
        exact ⟨m + 1, hm⟩
  rw [dist, dite_eq_left hex]
  exact Nat.find_spec hex

private lemma iter_notMem {c : Fin n} {m : ℕ} (hm : m < b.dist Z c) : (b.next Z)^[m] c ∉ Z := by
  unfold dist at hm
  split_ifs at hm with h
  · exact Nat.find_min h hm
  · omega

private lemma dist_iter_lt {c : Fin n} (hc : b.Desc Z c) {m : ℕ} (hm : m < b.dist Z c) :
    b.dist Z ((b.next Z)^[m + 1] c) < b.dist Z c := by
  have h : (b.next Z)^[b.dist Z c - (m + 1)] ((b.next Z)^[m + 1] c) ∈ Z := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]
    exact iter_dist hc
  have : b.dist Z ((b.next Z)^[m + 1] c) ≤ b.dist Z c - (m + 1) := by
    rw [dist, dite_eq_left ⟨_, h⟩]
    exact Nat.find_min' _ h
  omega

private lemma iter_desc {c : Fin n} (hc : b.Desc Z c) {m : ℕ} (hm : m ≤ b.dist Z c) :
    b.Desc Z ((b.next Z)^[m] c) := by
  induction m with
  | zero => exact hc
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (next_spec (ih (by omega)) (iter_notMem hm)).2

private lemma iter_edge {c : Fin n} (hc : b.Desc Z c) {m : ℕ} (hm : m < b.dist Z c) :
    b.Edge ((b.next Z)^[m] c) ((b.next Z)^[m + 1] c) := by
  rw [Function.iterate_succ_apply']
  exact (next_spec (iter_desc hc hm.le) (iter_notMem hm)).1

private lemma dist_pos {c : Fin n} (hc : b.Desc Z c) (hcZ : c ∉ Z) : 0 < b.dist Z c :=
  Nat.pos_of_ne_zero fun h => hcZ (by simpa [h] using iter_dist hc)

/-- Let `c` have a descendant in `Z`, and let the route from `c` into `Z` have more than `m` steps,
its nodes after `1, …, m` steps being outside a list `S`. Then a directed path leads from `c` to the
node of the route after `m + 1` steps, with the nodes in between outside `Z` and `S`. -/
private lemma exists_route {c : Fin n} (hc : b.Desc Z c) (S : List (Fin n)) (m : ℕ)
    (hm : m < b.dist Z c) (hS : ∀ j < m, (b.next Z)^[j + 1] c ∉ S) :
    ∃ R : List (Fin n), List.IsChain b.Edge (c :: R ++ [(b.next Z)^[m + 1] c]) ∧
      ∀ r ∈ R, r ∉ Z ∧ r ∉ S := by
  induction m with
  | zero => exact ⟨[], by simpa using iter_edge hc hm, by simp⟩
  | succ m ih =>
    obtain ⟨R, hR, hRS⟩ := ih (by omega) fun j hj => hS j (by omega)
    refine ⟨R ++ [(b.next Z)^[m + 1] c], ?_, ?_⟩
    · have := (List.isChain_split (l₁ := c :: R) (l₂ := [(b.next Z)^[m + 1 + 1] c])).2
        ⟨hR, by simpa using iter_edge hc hm⟩
      simpa using this
    · simp only [List.mem_append, List.mem_singleton]
      rintro r (hr | rfl)
      exacts [hRS r hr, ⟨iter_notMem (by omega), hS m (by omega)⟩]

/-! ### The cost of a path -/

variable (b Z)

open Classical in
/-- The cost of a node `m` between two optional neighbours: `0` if a neighbour is missing;
otherwise infinite if `Z` blocks there, the length of the route from `m` into `Z` if `m` is a
collider which is not blocked, and `0` at any other node. -/
private noncomputable def nodeCost : Option (Fin n) → Fin n → Option (Fin n) → WithTop ℕ
  | some u, m, some w => if b.BlockedAt (Z : Set (Fin n)) u m w then ⊤ else
      if b.Edge u m ∧ b.Edge w m then b.dist Z m else 0
  | _, _, _ => 0

/-- The sum of the costs of the inner nodes of a list, each between its neighbours in the list. -/
private noncomputable def cost : List (Fin n) → WithTop ℕ
  | u :: m :: l => b.nodeCost Z (some u) m l.head? + cost (m :: l)
  | _ => 0

variable {b Z}

private lemma nodeCost_comm (o₁ : Option (Fin n)) (m : Fin n) (o₂ : Option (Fin n)) :
    b.nodeCost Z o₁ m o₂ = b.nodeCost Z o₂ m o₁ := by
  rcases o₁ with _ | u <;> rcases o₂ with _ | w <;> try rfl
  classical exact if_congr b.blockedAt_comm rfl (if_congr and_comm rfl rfl)

private lemma nodeCost_eq_zero {o : Option (Fin n)} {m w : Fin n} (hw : b.Edge m w)
    (hm : m ∉ Z) : b.nodeCost Z o m (some w) = 0 := by
  cases o <;> simp [nodeCost, BlockedAt, b.edge_asymm hw, hm]

private lemma cost_append (m : Fin n) (l₂ l₁ : List (Fin n)) : b.cost Z (l₁ ++ m :: l₂) =
    b.cost Z (l₁ ++ [m]) + b.nodeCost Z l₁.getLast? m l₂.head? + b.cost Z (m :: l₂) := by
  induction l₁ with
  | nil => simp [cost, nodeCost]
  | cons a L ih =>
    cases L with
    | nil => simp [cost, nodeCost]
    | cons c L' =>
      have e : (L' ++ m :: l₂).head? = (L' ++ [m]).head? := by cases L' <;> rfl
      simp only [List.cons_append, cost, e, List.getLast?_cons_cons] at ih ⊢
      rw [ih]
      simp only [add_assoc]

private lemma cost_reverse (l : List (Fin n)) : b.cost Z l.reverse = b.cost Z l := by
  induction l with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => rfl
    | cons c L' =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        cost_append, ← List.reverse_cons, ih, List.getLast?_reverse, nodeCost_comm]
      simp [cost, nodeCost, add_comm]

private lemma pathBlocked_of_cost_eq_top : ∀ p : List (Fin n), b.cost Z p = ⊤ →
    b.PathBlocked (Z : Set (Fin n)) p
  | [] | [_] | [_, _] => by simp [cost, nodeCost]
  | u :: m :: w :: l => fun h => by
    rw [cost, WithTop.add_eq_top] at h
    rcases h with h | h
    · refine ⟨0, by simp, ?_⟩
      by_contra hb
      simp only [List.head?_cons, nodeCost] at h
      split_ifs at h <;> simp_all
    · obtain ⟨i, hi, hb⟩ := pathBlocked_of_cost_eq_top _ h
      exact ⟨i + 1, by simpa using hi, by simpa using hb⟩

private lemma not_pathBlocked_of_cost_ne_top {p : List (Fin n)} (h : b.cost Z p ≠ ⊤) :
    ¬b.PathBlocked (Z : Set (Fin n)) p := by
  rintro ⟨i, hi, hb⟩
  have e : p = p.take (i + 1) ++ p[i + 1] :: p.drop (i + 2) := by simp
  rw [e, cost_append] at h
  simp [List.getLast?_take, List.head?_drop, nodeCost, hb, show i < p.length by omega, hi] at h

private lemma cost_route (e : Fin n) : ∀ (l : List (Fin n)) (a : Fin n),
    List.IsChain b.Edge (a :: l ++ [e]) → (∀ r ∈ l, r ∉ Z) → b.cost Z (a :: l ++ [e]) = 0
  | [], _, _, _ => by simp [cost, nodeCost]
  | r :: l, a, h, hZ => by
    simp only [List.cons_append, List.isChain_cons_cons] at h
    have ih := cost_route e l r h.2 fun q hq => hZ q (by simp [hq])
    obtain ⟨w, hw, hrw⟩ : ∃ w, (l ++ [e]).head? = some w ∧ b.Edge r w := by
      cases l <;> simp_all
    simp only [List.cons_append] at ih ⊢
    rw [cost, ih, hw, nodeCost_eq_zero hrw (hZ r (by simp)), add_zero]

/-- **The shortening step.** On a path from `x` to `y` of finite cost, let `c ∉ Z` be a collider,
and let a directed path lead from `c` to a later node `d` of the path, with the nodes in between
outside `Z` and off the path. If `d` has a descendant in `Z` and a shorter route into `Z` than `c`,
then replacing the part of the path between `c` and `d` by the directed path gives a path from `x`
to `y` of smaller cost. -/
private lemma surgery {x y u c w d : Fin n} {s B C R : List (Fin n)}
    (hp : b.IsPath x y (s ++ u :: c :: (B ++ d :: C)))
    (ha : b.cost Z (s ++ u :: c :: (B ++ d :: C)) ≠ ⊤) (hw : (B ++ d :: C).head? = some w)
    (huc : b.Edge u c) (hwc : b.Edge w c) (hcZ : c ∉ Z)
    (hR : List.IsChain b.Edge (c :: R ++ [d]))
    (hRZ : ∀ r ∈ R, r ∉ Z ∧ r ∉ s ++ u :: c :: (B ++ d :: C)) (hd : b.Desc Z d)
    (hdist : b.dist Z d < b.dist Z c) :
    b.IsPath x y (s ++ u :: c :: (R ++ d :: C)) ∧
      b.cost Z (s ++ u :: c :: (R ++ d :: C)) < b.cost Z (s ++ u :: c :: (B ++ d :: C)) := by
  have e : ∀ M : List (Fin n), s ++ u :: c :: (M ++ d :: C) = (s ++ [u]) ++ c :: (M ++ d :: C) :=
    fun M => by simp
  have e' : ∀ M : List (Fin n), c :: (M ++ d :: C) = (c :: M) ++ d :: C := fun M => rfl
  have hperm : ∀ M : List (Fin n), (s ++ u :: c :: (M ++ d :: C)).Perm
      (M ++ (s ++ u :: c :: d :: C)) := fun M => by
    simp only [List.perm_iff_count, List.count_append, List.count_cons]
    omega
  have hcost : ∀ M : List (Fin n), b.cost Z (s ++ u :: c :: (M ++ d :: C)) =
      b.cost Z (s ++ [u] ++ [c]) + b.nodeCost Z (some u) c (M ++ d :: C).head? +
        (b.cost Z (c :: M ++ [d]) + b.nodeCost Z (c :: M).getLast? d C.head? +
          b.cost Z (d :: C)) := fun M => by
    rw [e, cost_append c, e', cost_append d C, List.getLast?_concat]
  obtain ⟨hnd, hch, hhd, hlast⟩ := hp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have hRnd : (c :: R ++ [d]).Nodup :=
      (List.isChain_iff_pairwise.1 (hR.imp fun _ _ h => (h.1 : _ < _))).imp fun h => ne_of_lt h
    refine (hperm R).nodup_iff.2 (List.nodup_append.2 ⟨hRnd.of_cons.of_append_left,
      ((hperm B).nodup_iff.1 hnd).of_append_right, ?_⟩)
    rintro r hr _ hr' rfl
    exact (hRZ r hr).2 ((hperm B).mem_iff.2 (List.mem_append_right B hr'))
  · rw [e, List.isChain_split, e', List.isChain_split (c := d)] at hch ⊢
    exact ⟨hch.1, hR.imp fun _ _ => Or.inl, hch.2.2⟩
  · cases s <;> simpa using hhd
  · rw [e, e', ← List.append_assoc, List.getLast?_append_cons] at hlast ⊢
    exact hlast
  · obtain ⟨r, hr, hcr⟩ : ∃ r, (R ++ d :: C).head? = some r ∧ b.Edge c r := by
      cases R with
      | nil => exact ⟨d, rfl, by simpa using hR⟩
      | cons r R => exact ⟨r, rfl, (List.isChain_cons_cons.1 hR).1⟩
    obtain ⟨p, hp, hpd⟩ : ∃ p, (c :: R).getLast? = some p ∧ b.Edge p d :=
      ⟨_, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil c R),
        (List.isChain_append.1 hR).2.2 _ (List.getLast?_eq_getLast_of_ne_nil _) d rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p', (c :: B).getLast? = some p' :=
      ⟨_, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil c B)⟩
    rw [hcost B, hw, hp'] at ha ⊢
    rw [hcost R, hr, hp, nodeCost_eq_zero hcr hcZ, cost_route d R c hR fun r hr => (hRZ r hr).1]
    simp only [ne_eq, WithTop.add_eq_top, not_or] at ha
    have hc : b.nodeCost Z (some u) c (some w) = b.dist Z c := by
      have := ha.1.2
      simp only [nodeCost, huc, hwc, and_self, ite_true] at this ⊢
      exact ite_eq_right fun h => this (ite_eq_left h)
    have hd' : b.nodeCost Z (some p) d C.head? ≤ b.dist Z d := by
      have := ha.2.1.2
      cases C with
      | nil => simp [nodeCost]
      | cons q C =>
        obtain ⟨z, hz, hdz⟩ := hd
        have hb : ¬b.BlockedAt (Z : Set (Fin n)) p d q := by
          simp only [List.head?_cons, nodeCost] at this
          split_ifs at this with h1 h2
          · simp at this
          · exact fun h => h.elim (fun h => h.2.2 z hdz hz) fun h => h.1 ⟨hpd, h2.2⟩
          · exact fun h => h.elim (fun h => h.2.2 z hdz hz) fun h => h1 (Or.inr ⟨h2, h.2⟩)
        simp only [List.head?_cons, nodeCost, hb, ite_false]
        split_ifs <;> simp
    rw [hc]
    generalize b.nodeCost Z (some p) d C.head? = t at hd'
    generalize b.nodeCost Z (some p') d C.head? = t' at ha
    generalize b.cost Z (s ++ [u] ++ [c]) = A at ha
    generalize b.cost Z (c :: B ++ [d]) = A' at ha
    generalize b.cost Z (d :: C) = D at ha
    lift t to ℕ using fun h => by simp [h] at hd'
    lift t' to ℕ using ha.2.1.2
    lift A to ℕ using ha.1.1
    lift A' to ℕ using ha.2.1.1
    lift D to ℕ using ha.2.2
    have hd' : t ≤ b.dist Z d := WithTop.coe_le_coe.1 hd'
    refine WithTop.coe_lt_coe.2 (?_ : A + 0 + (0 + t + D) < A + b.dist Z c + (A' + t' + D))
    omega

/-- `c` is a collider of the list `π`: its two neighbours in `π` are parents of `c`. -/
private def IsCollOn (b : BayesNet α n) (π : List (Fin n)) (c : Fin n) : Prop :=
  ∃ s u w t, π = s ++ u :: c :: w :: t ∧ b.Edge u c ∧ b.Edge w c

/-- **A clean active path.** If some path from `x` to `y` is not blocked by `Z`, then there is one
of finite cost each of whose colliders has a descendant in `Z` and a route into `Z` which never
returns to the path: a path of least cost is one, since shortening it along a route which returns
would give a path of smaller cost. -/
private lemma exists_clean {x y : Fin n} {π₀ : List (Fin n)} (hp₀ : b.IsPath x y π₀)
    (ha₀ : ¬b.PathBlocked (Z : Set (Fin n)) π₀) :
    ∃ π, b.IsPath x y π ∧ b.cost Z π ≠ ⊤ ∧ ∀ c, b.IsCollOn π c → b.Desc Z c ∧
      ∀ m < b.dist Z c, (b.next Z)^[m + 1] c ∉ π := by
  classical
  obtain ⟨π, ⟨hp, ha⟩, hmin⟩ := (InvImage.wf (b.cost Z) wellFounded_lt).has_min
    {π | b.IsPath x y π ∧ b.cost Z π ≠ ⊤} ⟨π₀, hp₀, fun h => ha₀ (pathBlocked_of_cost_eq_top _ h)⟩
  refine ⟨π, hp, ha, fun c hc => ?_⟩
  obtain ⟨s, u, w, t, rfl, huc, hwc⟩ := hc
  have hcD : b.Desc Z c := by
    by_contra h
    exact not_pathBlocked_of_cost_ne_top ha ⟨s.length, by simp, Or.inl ⟨by simpa using huc,
      by simpa using hwc, fun d hd hdZ => h ⟨d, hdZ, by simpa using hd⟩⟩⟩
  refine ⟨hcD, fun m hm hmem => ?_⟩
  have hex : ∃ m, m < b.dist Z c ∧ (b.next Z)^[m + 1] c ∈ s ++ u :: c :: w :: t := ⟨m, hm, hmem⟩
  obtain ⟨h1, h2⟩ : Nat.find hex < b.dist Z c ∧ (b.next Z)^[Nat.find hex + 1] c ∈ _ :=
    Nat.find_spec hex
  obtain ⟨R, hR, hRZ⟩ := exists_route hcD (s ++ u :: c :: w :: t) (Nat.find hex) h1
    fun j hj hj' => Nat.find_min hex hj ⟨hj.trans h1, hj'⟩
  have hdist := dist_iter_lt hcD h1
  have hdD := iter_desc hcD (Nat.succ_le_of_lt h1)
  have hcZ : c ∉ Z := iter_notMem (b := b) (m := 0) (by omega)
  generalize (b.next Z)^[Nat.find hex + 1] c = d at hR hdD hdist h2
  have hdc : d ≠ c := by rintro rfl; omega
  have hmem : d ∈ u :: s.reverse ∨ d ∈ w :: t := by simp at h2 ⊢; tauto
  rcases hmem with h | h
  · -- the route returns before `c`: shorten the reversed path
    obtain ⟨B, C, hBC⟩ := List.mem_iff_append.1 h
    have hrev : (s ++ u :: c :: w :: t).reverse = t.reverse ++ w :: c :: (B ++ d :: C) := by
      rw [← hBC]; simp
    have hp' := b.isPath_reverse hp
    simp only [← List.mem_reverse (as := s ++ _)] at hRZ
    rw [← cost_reverse] at ha
    rw [hrev] at hp' hRZ ha
    obtain ⟨hp'', hc⟩ := surgery hp' ha (by rw [← hBC]; rfl) hwc huc hcZ hR hRZ hdD hdist
    refine hmin _ ⟨b.isPath_reverse hp'', ?_⟩ (?_ : b.cost Z _ < b.cost Z _)
    · rw [cost_reverse]
      exact (hc.trans_le le_top).ne
    · rwa [cost_reverse, ← cost_reverse (s ++ _), hrev]
  · obtain ⟨B, C, hBC⟩ := List.mem_iff_append.1 h
    rw [hBC] at hp ha hRZ hmin
    obtain ⟨hp', hc⟩ := surgery hp ha (by rw [← hBC]; rfl) huc hwc hcZ hR hRZ hdD hdist
    exact hmin _ ⟨hp', (hc.trans_le le_top).ne⟩ hc

/-! ### The nodes of a clean path and of its routes -/

/-- The `j`-th node of the walk `p 0, …, p L` is a collider: an inner node whose two neighbours on
the walk are its parents. -/
private def Coll (b : BayesNet α n) (p : ℕ → Fin n) (L j : ℕ) : Prop :=
  0 < j ∧ j < L ∧ b.Edge (p (j - 1)) (p j) ∧ b.Edge (p (j + 1)) (p j)

/-- The nodes `p 0, …, p L` form a clean active path from `x` to `y`: they are distinct, consecutive
ones are adjacent, every inner node in `Z` is a collider, and every collider has a descendant in `Z`
and a route into `Z` which never returns to the path. -/
private structure CleanPath (b : BayesNet α n) (Z : Finset (Fin n)) (x y : Fin n) (p : ℕ → Fin n)
    (L : ℕ) : Prop where
  zero : p 0 = x
  last : p L = y
  inj : ∀ i ≤ L, ∀ j ≤ L, p i = p j → i = j
  adj : ∀ i < L, b.Adj (p i) (p (i + 1))
  coll : ∀ j, 0 < j → j < L → p j ∈ Z → b.Coll p L j
  desc : ∀ j, b.Coll p L j → b.Desc Z (p j)
  clean : ∀ j, b.Coll p L j → ∀ m < b.dist Z (p j), ∀ i ≤ L, (b.next Z)^[m + 1] (p j) ≠ p i

private lemma exists_cleanPath {x y : Fin n} {π₀ : List (Fin n)} (hp₀ : b.IsPath x y π₀)
    (ha₀ : ¬b.PathBlocked (Z : Set (Fin n)) π₀) : ∃ p L, b.CleanPath Z x y p L := by
  obtain ⟨π, ⟨hnd, hch, hhd, hlast⟩, ha, hcl⟩ := exists_clean hp₀ ha₀
  have hne : π ≠ [] := by rintro rfl; simp at hhd
  have hlen := List.length_pos_iff.2 hne
  have hget : ∀ i (h : i < π.length), π.getD i x = π[i] := fun i h => by simp [h]
  have hcoll : ∀ j, b.Coll (π.getD · x) (π.length - 1) j → b.IsCollOn π (π.getD j x) := by
    rintro j ⟨h0, h1, h2, h3⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h2 h3 ⊢
    rw [hget _ (by omega), hget _ (by omega)] at h2 h3
    rw [hget _ (by omega)]
    exact ⟨π.take j, _, _, π.drop (j + 3), by simp, h2, h3⟩
  refine ⟨(π.getD · x), π.length - 1, ⟨?_, ?_, ?_, ?_, ?_, fun j hj => (hcl _ (hcoll j hj)).1, ?_⟩⟩
  · cases π <;> simp_all
  · rw [hget _ (by omega), ← List.getLast_eq_getElem hne]
    simpa [List.getLast?_eq_getLast_of_ne_nil hne] using hlast
  · intro i hi j hj h
    rw [hget _ (by omega), hget _ (by omega)] at h
    exact (hnd.getElem_inj_iff).1 h
  · intro i hi
    rw [hget _ (by omega), hget _ (by omega)]
    exact List.isChain_iff_getElem.1 hch i (by omega)
  · intro j h0 h1 hjZ
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    by_contra hc
    refine not_pathBlocked_of_cost_ne_top ha ⟨j, by omega, Or.inr ⟨fun h => hc ⟨h0, h1, ?_⟩, ?_⟩⟩
    · simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rwa [hget j (by omega), hget (j + 1) (by omega), hget (j + 1 + 1) (by omega)]
    · rwa [hget _ (by omega)] at hjZ
  · intro j hj m hm i hi h
    refine (hcl _ (hcoll j hj)).2 m hm (h ▸ ?_)
    rw [hget _ (by omega)]
    exact List.getElem_mem _

open Classical in
/-- The nodes of the routes from the colliders of the walk `p 0, …, p L` into `Z`, before they reach
`Z`. -/
private noncomputable def routeSet (b : BayesNet α n) (Z : Finset (Fin n)) (p : ℕ → Fin n)
    (L : ℕ) : Finset (Fin n) :=
  {v | ∃ j, b.Coll p L j ∧ ∃ m < b.dist Z (p j), (b.next Z)^[m] (p j) = v}

/-- The active edges of the witness network: the edges between consecutive nodes of the walk
`p 0, …, p L` and the steps of the routes from its colliders into `Z`. -/
private def AEdge (b : BayesNet α n) (Z : Finset (Fin n)) (p : ℕ → Fin n) (L : ℕ)
    (u w : Fin n) : Prop :=
  (∃ i < L, (u = p i ∧ w = p (i + 1) ∨ u = p (i + 1) ∧ w = p i) ∧ b.Edge u w) ∨
    (u ∈ b.routeSet Z p L ∧ w = b.next Z u)

variable {x y : Fin n} {p : ℕ → Fin n} {L : ℕ}

private lemma routeSet_spec (h : b.CleanPath Z x y p L) {v : Fin n} (hv : v ∈ b.routeSet Z p L) :
    b.Edge v (b.next Z v) ∧ (b.next Z v ∈ b.routeSet Z p L ∨ b.next Z v ∈ Z) ∧
      ∀ i ≤ L, b.next Z v ≠ p i := by
  simp only [routeSet, Finset.mem_filter_univ] at hv ⊢
  obtain ⟨j, hj, m, hm, rfl⟩ := hv
  have hD := h.desc j hj
  rw [← Function.iterate_succ_apply' (b.next Z)]
  refine ⟨iter_edge hD hm, ?_, h.clean j hj m hm⟩
  rcases (Nat.succ_le_of_lt hm).lt_or_eq with hm' | hm'
  · exact Or.inl ⟨j, hj, m + 1, hm', rfl⟩
  · exact Or.inr (hm' ▸ iter_dist hD)

/-- On a clean path, the `j`-th node (`j ≤ L`) is in the route set exactly when it is a collider
outside `Z`. -/
private lemma mem_routeSet_iff (h : b.CleanPath Z x y p L) {j : ℕ} (hj : j ≤ L) :
    p j ∈ b.routeSet Z p L ↔ b.Coll p L j ∧ p j ∉ Z := by
  simp only [routeSet, Finset.mem_filter_univ]
  constructor
  · rintro ⟨i, hi, _ | m, hm, he⟩
    · obtain rfl := h.inj i hi.2.1.le j hj he
      exact ⟨hi, iter_notMem (b := b) (m := 0) hm⟩
    · exact absurd he (h.clean i hi m (by omega) j hj)
  · exact fun ⟨hc, hZ⟩ => ⟨j, hc, 0, dist_pos (h.desc j hc) hZ, rfl⟩

private lemma exists_pred {v : Fin n} (hv : v ∈ b.routeSet Z p L) (hvp : ∀ i ≤ L, v ≠ p i) :
    ∃ w ∈ b.routeSet Z p L, b.next Z w = v := by
  simp only [routeSet, Finset.mem_filter_univ] at hv ⊢
  obtain ⟨j, hj, _ | m, hm, rfl⟩ := hv
  · exact absurd rfl (hvp j hj.2.1.le)
  · exact ⟨_, ⟨j, hj, m, by omega, rfl⟩, (Function.iterate_succ_apply' ..).symm⟩

private lemma edge_of_aEdge (h : b.CleanPath Z x y p L) {u w : Fin n}
    (he : b.AEdge Z p L u w) : b.Edge u w := by
  rcases he with ⟨_, _, _, he⟩ | ⟨hu, rfl⟩
  exacts [he, (routeSet_spec h hu).1]

/-- If `w` is off the walk `p 0, …, p L`, then the active edges into `w` are exactly the steps of
the routes to `w`. -/
private lemma aEdge_off {u w : Fin n} (hw : ∀ i ≤ L, w ≠ p i) :
    b.AEdge Z p L u w ↔ u ∈ b.routeSet Z p L ∧ w = b.next Z u := by
  refine ⟨fun he => he.resolve_left ?_, Or.inr⟩
  rintro ⟨i, hi, ⟨-, hw'⟩ | ⟨-, hw'⟩, -⟩
  exacts [hw _ hi hw', hw _ hi.le hw']

/-- On a clean path, the active edges into the `j`-th node (`j ≤ L`) are exactly the edges into it
from its neighbours on the path. -/
private lemma aEdge_on (h : b.CleanPath Z x y p L) {j : ℕ} (hj : j ≤ L) (u : Fin n) :
    b.AEdge Z p L u (p j) ↔ (u = p (j - 1) ∧ 0 < j ∧ b.Edge (p (j - 1)) (p j)) ∨
      (u = p (j + 1) ∧ j < L ∧ b.Edge (p (j + 1)) (p j)) := by
  constructor
  · rintro (⟨i, hi, ⟨rfl, he⟩ | ⟨rfl, he⟩, hE⟩ | ⟨hu, he⟩)
    · obtain rfl := h.inj _ hj _ hi he
      exact Or.inl ⟨rfl, by omega, hE⟩
    · obtain rfl := h.inj _ hj _ hi.le he
      exact Or.inr ⟨rfl, hi, hE⟩
    · exact absurd he.symm ((routeSet_spec h hu).2.2 j hj)
  · rintro (⟨rfl, h0, he⟩ | ⟨rfl, h0, he⟩)
    · exact Or.inl ⟨j - 1, by omega, Or.inl ⟨rfl, by rw [Nat.sub_add_cancel h0]⟩, he⟩
    · exact Or.inl ⟨j, h0, Or.inr ⟨rfl, rfl⟩, he⟩

open Classical in
/-- On a clean path, the sum of `f` over the active parents of the `j`-th node (`j ≤ L`) is its sum
over the neighbours of that node on the path which are its parents. -/
private lemma sum_aEdge (h : b.CleanPath Z x y p L) (f : Fin n → ZMod 2) {j : ℕ} (hj : j ≤ L) :
    ∑ u with b.AEdge Z p L u (p j), f u =
      (if 0 < j ∧ b.Edge (p (j - 1)) (p j) then f (p (j - 1)) else 0) +
        if j < L ∧ b.Edge (p (j + 1)) (p j) then f (p (j + 1)) else 0 := by
  have hne : 0 < j ∧ b.Edge (p (j - 1)) (p j) → j < L ∧ b.Edge (p (j + 1)) (p j) →
      p (j - 1) ≠ p (j + 1) := fun h0 h1 he => by
    have := h.inj _ (by omega) _ h1.1 he
    omega
  simp only [aEdge_on h hj]
  by_cases hA : 0 < j ∧ b.Edge (p (j - 1)) (p j) <;>
    by_cases hB : j < L ∧ b.Edge (p (j + 1)) (p j) <;>
    simp only [hA, hB, and_true, and_false, and_self, ite_true, ite_false] <;>
    simp [Finset.filter_or, Finset.filter_eq', hne, hA, hB]

/-! ### Parity -/

open Classical in
/-- **The parity identity.** On a clean path from `x` to `y` with at least one edge, let every node
with an active parent carry the sum (in `ZMod 2`) of the values at its active parents, and let the
values on `Z` be `0`. Then the values at `x` and at `y` are equal: along the path they differ by the
sum of the values at the colliders, and that sum is `0`, since the routes carry it into `Z`. -/
private lemma eq_of_parity (h : b.CleanPath Z x y p L) (hL : 0 < L) (a : Fin n → ZMod 2)
    (hZ : ∀ v ∈ Z, a v = 0)
    (ha : ∀ w, (∃ u, b.AEdge Z p L u w) → a w = ∑ u with b.AEdge Z p L u w, a u) :
    a x = a y := by
  have two : ∀ t : ZMod 2, t + t = 0 := by decide
  have hS : ∑ v ∈ b.routeSet Z p L with ∃ j ≤ L, v = p j, a v = 0 := by
    have h1 : ∑ w ∈ (b.routeSet Z p L).image (b.next Z), a w = ∑ v ∈ b.routeSet Z p L, a v :=
      Finset.sum_image' a fun v hv => by
        rw [ha _ ⟨v, Or.inr ⟨hv, rfl⟩⟩]
        simp only [aEdge_off (routeSet_spec h hv).2.2]
        exact Finset.sum_congr (by ext u; simp [eq_comm]) fun _ _ => rfl
    have h2 : ∑ v ∈ b.routeSet Z p L with ¬∃ j ≤ L, v = p j, a v =
        ∑ w ∈ (b.routeSet Z p L).image (b.next Z), a w := by
      refine Finset.sum_subset (fun v hv => ?_) fun v hv hv' => ?_
      · obtain ⟨hv, hvp⟩ := Finset.mem_filter.1 hv
        obtain ⟨w, hw, rfl⟩ := exists_pred hv fun i hi he => hvp ⟨i, hi, he⟩
        exact Finset.mem_image_of_mem _ hw
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨-, hw1 | hw1, hw2⟩ := routeSet_spec h hw
        · exact absurd (Finset.mem_filter.2 ⟨hw1, fun ⟨i, hi, he⟩ => hw2 i hi he⟩) hv'
        · exact hZ _ hw1
    rw [← h2, ← Finset.sum_filter_add_sum_filter_not (b.routeSet Z p L)
      (fun v => ∃ j ≤ L, v = p j)] at h1
    simpa using h1
  have hc : ∑ i ∈ range L, (if b.Coll p L i then a (p i) else 0) = 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_image (f := a) (g := p) fun i hi j hj he =>
      h.inj i (by simp at hi; omega) j (by simp at hj; omega) he]
    refine (Finset.sum_subset (fun v hv => ?_) fun v hv hv' => ?_).symm.trans hS
    · obtain ⟨hv, j, hj, rfl⟩ := Finset.mem_filter.1 hv
      have hj' := ((mem_routeSet_iff h hj).1 hv).1
      exact Finset.mem_image_of_mem _ (by simp [hj', hj'.2.1])
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
      have hjL := (Finset.mem_range.1 hj).le
      by_contra hne
      exact hv' (Finset.mem_filter.2 ⟨(mem_routeSet_iff h hjL).2 ⟨hj', fun hz => hne (hZ _ hz)⟩,
        j, hjL, rfl⟩)
  -- the value at the upper end of the `j`-th edge of the path
  set e : ℕ → ZMod 2 := fun j => if b.Edge (p j) (p (j + 1)) then a (p j) else a (p (j + 1))
  have hcon : ∀ j ≤ L, (0 < j ∧ b.Edge (p (j - 1)) (p j)) ∨ (j < L ∧ b.Edge (p (j + 1)) (p j)) →
      a (p j) = _ := fun j hj hE => (ha _ (by
    rcases hE with hE | hE
    exacts [⟨_, (aEdge_on h hj _).2 (Or.inl ⟨rfl, hE⟩)⟩,
      ⟨_, (aEdge_on h hj _).2 (Or.inr ⟨rfl, hE⟩)⟩])).trans (sum_aEdge h a hj)
  have hstep : ∀ j, j + 1 < L →
      e j + e (j + 1) = if b.Coll p L (j + 1) then a (p (j + 1)) else 0 := fun j hj => by
    have := hcon (j + 1) (by omega)
    rcases h.adj j (by omega) with h1 | h1 <;> rcases h.adj (j + 1) hj with h2 | h2 <;>
      simp [h1, h2, b.edge_asymm h1, b.edge_asymm h2, hj] at this <;>
      simp [e, Coll, h1, h2, b.edge_asymm h1, b.edge_asymm h2, hj, two, this]
  have hsum : ∀ j < L, a x + e j = ∑ i ∈ range (j + 1), if b.Coll p L i then a (p i) else 0 := by
    intro j hj
    induction j with
    | zero =>
      have := hcon 0 (by omega)
      rw [← h.zero]
      rcases h.adj 0 hj with h1 | h1 <;> simp [h1, b.edge_asymm h1, hj] at this <;>
        simp [e, Coll, h1, b.edge_asymm h1, two, this]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), ← hstep j hj]
      exact (by decide : ∀ s t r : ZMod 2, s + r = s + t + (t + r)) _ _ _
  have hend : a y = e (L - 1) := by
    have := hcon L le_rfl
    rw [← h.last]
    have h2 := h.adj (L - 1) (by omega)
    simp only [e, Nat.sub_add_cancel hL] at h2 ⊢
    rcases h2 with h1 | h1 <;> simp [h1, b.edge_asymm h1, hL] at this <;>
      simp [h1, b.edge_asymm h1, this]
  have := hsum (L - 1) (by omega)
  rw [Nat.sub_add_cancel hL, hc, ← hend] at this
  exact (by decide : ∀ s t : ZMod 2, s + t = 0 → s = t) _ _ this

open Classical in
/-- For a clean path, the value `1` at the non-colliders of the path and `0` elsewhere satisfies
every parity constraint: at a node with an active parent it is the sum (in `ZMod 2`) of the values
at the active parents. -/
private lemma parity_nonColl (h : b.CleanPath Z x y p L) (w : Fin n)
    (hw : ∃ u, b.AEdge Z p L u w) :
    (if ∃ j ≤ L, w = p j ∧ ¬b.Coll p L j then (1 : ZMod 2) else 0) =
      ∑ u with b.AEdge Z p L u w, if ∃ j ≤ L, u = p j ∧ ¬b.Coll p L j then 1 else 0 := by
  have hval : ∀ j ≤ L, (∃ i ≤ L, p j = p i ∧ ¬b.Coll p L i) ↔ ¬b.Coll p L j := fun j hj =>
    ⟨fun ⟨i, hi, he, hc⟩ => h.inj j hj i hi he ▸ hc, fun hc => ⟨j, hj, rfl, hc⟩⟩
  by_cases hwp : ∃ j ≤ L, w = p j
  · obtain ⟨j, hj, rfl⟩ := hwp
    obtain ⟨u, hu⟩ := hw
    rw [aEdge_on h hj] at hu
    rw [sum_aEdge h _ hj, if_congr (hval j hj) rfl rfl]
    have h1 : 0 < j ∧ b.Edge (p (j - 1)) (p j) → ¬b.Coll p L (j - 1) := fun hE hc =>
      b.edge_asymm hE.2 (Nat.sub_add_cancel hE.1 ▸ hc.2.2.2)
    have h2 : j < L ∧ b.Edge (p (j + 1)) (p j) → ¬b.Coll p L (j + 1) := fun hE hc =>
      b.edge_asymm hE.2 hc.2.2.1
    have hc : b.Coll p L j ↔ (0 < j ∧ b.Edge (p (j - 1)) (p j)) ∧
        j < L ∧ b.Edge (p (j + 1)) (p j) := by unfold Coll; tauto
    rw [hc]
    by_cases hA : 0 < j ∧ b.Edge (p (j - 1)) (p j) <;>
      by_cases hB : j < L ∧ b.Edge (p (j + 1)) (p j) <;>
      simp only [hA, hB, and_true, and_false, and_self, ite_true, ite_false, or_self] at hu ⊢
    · simp [hval (j - 1) (by omega), hval (j + 1) hB.1, h1 hA, h2 hB,
        (by decide : (1 + 1 : ZMod 2) = 0)]
    · simp [hval (j - 1) (by omega), h1 hA]
    · simp [hval (j + 1) hB.1, h2 hB]
  · rw [ite_eq_right fun ⟨j, hj, he, _⟩ => hwp ⟨j, hj, he⟩]
    refine (Finset.sum_eq_zero fun u hu => ite_eq_right ?_).symm
    rintro ⟨j, hj, rfl, hc⟩
    have := (aEdge_off fun i hi he => hwp ⟨i, hi, he⟩).1 (Finset.mem_filter.1 hu).2
    exact hc ((mem_routeSet_iff h hj).1 this.1).1

/-! ### The witness network -/

open Classical in
/-- The value of `ZMod 2` read off a state: `1` at `a₁` and `0` elsewhere. -/
private noncomputable def ind (a₁ v : α) : ZMod 2 := if v = a₁ then 1 else 0

/-- The elements `0` and `1` of `ZMod 2` as the states `a₀` and `a₁`. -/
private def enc (a₀ a₁ : α) (t : ZMod 2) : α := if t = 0 then a₀ else a₁

private lemma ind_enc {a₀ a₁ : α} (h : a₀ ≠ a₁) (t : ZMod 2) : ind a₁ (enc a₀ a₁ t) = t := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl | rfl <;>
    simp [enc, ind, h, (by decide : (1 : ZMod 2) ≠ 0)]

open Classical in
/-- **The witness network** on the graph of `b`, for `a₀ ≠ a₁`: a node with an active parent takes
the value `a₁` if an odd number of its active parents do, and `a₀` otherwise; every other node is a
fair coin on `{a₀, a₁}`. (An active parent without an edge to the node, which a clean path excludes,
counts as `a₀`.) -/
private noncomputable def witness (b : BayesNet α n) (Z : Finset (Fin n)) (p : ℕ → Fin n) (L : ℕ)
    (a₀ a₁ : α) : BayesNet α n where
  pa := b.pa
  cpt k z := if ∃ u, b.AEdge Z p L u k then
      StdSimplex.single (enc a₀ a₁ (∑ u with b.AEdge Z p L u k,
        ind a₁ (if h : b.Edge u k then z ⟨⟨u, h.1⟩, h.2⟩ else a₀)))
    else StdSimplex.duple a₀ a₁ (s := 1 / 2) (t := 1 / 2) (div_nonneg zero_le_one zero_le_two)
      (div_nonneg zero_le_one zero_le_two) (add_halves 1)

open Classical in
/-- For a clean path and `a₀ ≠ a₁`, a configuration has nonzero probability under the witness
network exactly when every node with an active parent satisfies its parity constraint and every
other node is at `a₀` or `a₁`. -/
private lemma witness_joint_ne_zero_iff [Nonempty α] (h : b.CleanPath Z x y p L) {a₀ a₁ : α}
    (hne : a₀ ≠ a₁) {ω : Fin n → α} : (b.witness Z p L a₀ a₁).joint ω ≠ 0 ↔
      ∀ k, if ∃ u, b.AEdge Z p L u k then
        ω k = enc a₀ a₁ (∑ u with b.AEdge Z p L u k, ind a₁ (ω u)) else ω k = a₀ ∨ ω k = a₁ := by
  rw [joint_eq_prod, Finset.prod_ne_zero_iff]
  simp only [mem_univ, true_imp_iff]
  refine forall_congr' fun k => ?_
  by_cases hk : ∃ u, b.AEdge Z p L u k
  · have hs : ∑ u with b.AEdge Z p L u k, ind a₁ (if h : b.Edge u k then
        ω (Fin.castLE k.2.le ⟨u, h.1⟩) else a₀) = ∑ u with b.AEdge Z p L u k, ind a₁ (ω u) :=
      Finset.sum_congr rfl fun u hu => by
        rw [dite_eq_left (edge_of_aEdge h (Finset.mem_filter.1 hu).2)]
        rfl
    simp only [witness, hk, ite_true, StdSimplex.weights_single, Finsupp.single_apply, hs]
    simp [eq_comm]
  · simp only [witness, hk, ite_false, StdSimplex.weights_duple, Finsupp.add_apply,
      Finsupp.single_apply, eq_comm (b := ω k)]
    by_cases h0 : ω k = a₀ <;> by_cases h1 : ω k = a₁ <;> simp [h0, h1, hne, hne.symm]

end Witness

variable {n : ℕ}

/-! ### Completeness -/

/-- **Completeness of d-separation** (Geiger, Verma and Pearl 1990; Pearl 1995, §2.1: the
conditional independencies implied by the factorization over a DAG are exactly the
d-separations; Meek 1995, Theorem 1 and footnote 1, for a fixed discrete state space): if
pairwise disjoint sets `X, Y, Z` of nodes are not d-separated in the graph of `b`, then some
Bayesian network on the same graph and the same finite state space, with at least two states,
makes `X` and `Y` conditionally dependent given `Z`. -/
theorem exists_not_condIndep_of_not_dSeparated {α : Type*} [Fintype α] [Nontrivial α]
    (b : BayesNet α n) (X Y Z : Finset (Fin n)) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (h : ¬b.DSeparated ↑X ↑Y ↑Z) :
    ∃ b' : BayesNet α n, b'.pa = b.pa ∧ ¬CondIndep b'.joint ↑X ↑Y ↑Z := by
  classical
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne α
  simp only [DSeparated, not_forall, exists_prop] at h
  obtain ⟨x, hx, y, hy, π₀, hπ₀, hb⟩ := h
  rw [Finset.mem_coe] at hx hy
  obtain ⟨p, L, h⟩ := exists_cleanPath hπ₀ hb
  have hxy : x ≠ y := fun e => Finset.disjoint_left.1 hXY hx (e ▸ hy)
  have hxZ : x ∉ Z := Finset.disjoint_left.1 hXZ hx
  have hyZ : y ∉ Z := Finset.disjoint_left.1 hYZ hy
  have hL : 0 < L := Nat.pos_of_ne_zero fun e => hxy (by rw [← h.zero, ← h.last, e])
  refine ⟨b.witness Z p L a₀ a₁, rfl, fun hci => ?_⟩
  -- reduce to the single nodes `x` and `y`
  have h1 : CondIndep (b.witness Z p L a₀ a₁).joint ↑({x} : Finset (Fin n)) ↑Y ↑Z :=
    condIndep_mono_left hci (Finset.singleton_subset_iff.2 hx) hXY
  have h2 : CondIndep (b.witness Z p L a₀ a₁).joint ↑({y} : Finset (Fin n))
      ↑({x} : Finset (Fin n)) ↑Z :=
    condIndep_mono_left (condIndep_symm h1) (Finset.singleton_subset_iff.2 hy)
      (Finset.disjoint_singleton_right.2 fun hxY => Finset.disjoint_left.1 hXY hx hxY)
  set x' : Fin n → α := fun v => if v = y then a₁ else a₀ with hx'
  have h3 := condIndep_symm h2 x'
  have hpos : ∀ (U : Set (Fin n)) (ω : Fin n → α), (∀ v ∈ U, ω v = x' v) →
      (b.witness Z p L a₀ a₁).joint ω ≠ 0 → 0 < marginal (b.witness Z p L a₀ a₁).joint U x' := by
    intro U ω hω hPω
    have hnn := (b.witness Z p L a₀ a₁).toChain.joint_nonneg n
    unfold marginal
    exact ((hnn ω).lt_of_ne' hPω).trans_le
      (Finset.single_le_sum (fun ω' _ => hnn ω') (by simpa using hω))
  have hx'Z : ∀ v ∈ Z, x' v = a₀ := fun v hv => ite_eq_right fun e : v = y => hyZ (e ▸ hv)
  -- under a law of the witness, `Z` at `a₀` forces equal values at `x` and `y`
  have hzero : marginal (b.witness Z p L a₀ a₁).joint
      (↑({x} : Finset (Fin n)) ∪ ↑({y} : Finset (Fin n)) ∪ ↑Z) x' = 0 := by
    unfold marginal
    refine Finset.sum_eq_zero fun ω hω => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_singleton,
      Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe] at hω
    by_contra hPω
    rw [← ne_eq, witness_joint_ne_zero_iff h hne] at hPω
    have := eq_of_parity h hL (fun u => ind a₁ (ω u))
      (fun v hv => by simp [hω v (Or.inr hv), hx'Z v hv, ind, hne]) fun w hw => by
        have := hPω w
        rw [ite_eq_left hw] at this
        rw [this, ind_enc hne]
    simp only [ind, hω x (Or.inl (Or.inl rfl)), hω y (Or.inl (Or.inr rfl)), hx', hxy, hne,
      ite_true, ite_false] at this
    exact absurd this (by decide)
  -- a configuration with values `0`, `1` which satisfies every parity constraint
  have hcfg : ∀ a : Fin n → ZMod 2, (∀ w, (∃ u, b.AEdge Z p L u w) →
      a w = ∑ u with b.AEdge Z p L u w, a u) →
      (b.witness Z p L a₀ a₁).joint (fun v => enc a₀ a₁ (a v)) ≠ 0 := fun a ha => by
    rw [witness_joint_ne_zero_iff h hne]
    intro k
    split_ifs with hk
    · simp only [ind_enc hne, ← ha k hk]
    · unfold enc
      split_ifs <;> simp
  have hP0 := hcfg (fun _ => 0) fun _ _ => by simp
  have hm1 := hpos ↑Z _ (fun v hv => by simp [enc, hx'Z v hv]) hP0
  have hm2 := hpos (↑({x} : Finset (Fin n)) ∪ ↑Z) _ (fun v hv => by
    rcases hv with hv | hv
    · obtain rfl : v = x := by simpa using hv
      simp [enc, hx', hxy]
    · simp [enc, hx'Z v hv]) hP0
  have hm3 := hpos (↑({y} : Finset (Fin n)) ∪ ↑Z) _ (fun v hv => by
    rcases hv with hv | hv
    · obtain rfl : v = y := by simpa using hv
      simp only [hx', ite_true]
      rw [ite_eq_left ⟨L, le_rfl, h.last.symm, fun hc => lt_irrefl _ hc.2.1⟩]
      simp [enc, (by decide : (1 : ZMod 2) ≠ 0)]
    · rw [hx'Z v hv, ite_eq_right]
      · simp [enc]
      rintro ⟨j, hj, rfl, hc⟩
      exact hc (h.coll j (Nat.pos_of_ne_zero fun e => hxZ (by rwa [← h.zero, ← e]))
        (hj.lt_of_ne fun e => hyZ (by rwa [← h.last, ← e])) hv)) (hcfg _ (parity_nonColl h))
  rw [hzero, zero_mul] at h3
  exact (mul_pos hm2 hm3).ne' h3.symm

end BayesNet

end Cslib.MachineLearning.GraphicalModels
