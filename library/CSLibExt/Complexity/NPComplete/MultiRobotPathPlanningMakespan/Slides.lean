/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Transport
public import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespanDefs

/-!
# Serializing trains of robots

A dependency is a move into a site just vacated by another robot. Assign ranks decreasing
along the dependencies. A parallel step can then be performed as a sequence of slides.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

variable {r n : ℕ} {s t : Fin r → Fin n}

/-- Every old occupant of a moving robot's destination must move at a smaller rank. -/
def Ranked (s t : Fin r → Fin n) (a : Fin r → ℕ) : Prop :=
  ∀ i, s i ≠ t i → ∀ j, s j = t i → s j ≠ t j ∧ a j < a i

/-- If `Ranked s t a` holds, every robot `i` with `s i ≠ t i` is allowed to move. -/
theorem Ranked.allowed {a : Fin r → ℕ} (h : Ranked s t a) (i : Fin r) (hi : s i ≠ t i) :
    Allowed s t i := by
  by_cases hx : ∃ j, s j = t i
  · obtain ⟨j, hj⟩ := hx
    obtain ⟨hm, hd⟩ := h i hi j hj
    exact .train i j hi (by rintro rfl; omega) hj hm (h.allowed j hm)
  · exact .free i hi (fun j _ he => hx ⟨j, he⟩)
termination_by a i

open Finset SimpleGraph Equiv
open Function (Injective)

private theorem sink (hs : Injective s) (h : ∀ i, s i ≠ t i → Allowed s t i)
    (A : Finset (Fin r)) (ne : A.Nonempty) :
    ∃ i ∈ A, s i ≠ t i → ∀ j ∈ A, s j ≠ t i := by
  obtain ⟨i, hi⟩ := ne
  by_cases eq : s i = t i
  · exact ⟨i, hi, fun m => (m eq).elim⟩
  have ok := h i eq
  clear eq
  induction ok with
  | free i m free =>
    exact ⟨i, hi, fun _ j _ => if e : j = i then by rw [e]; exact m else free j e⟩
  | train i j _ _ e _ _ ih =>
    by_cases hj : j ∈ A
    · exact ih hj
    exact ⟨i, hi, fun _ k hk eq => hj (hs (eq.trans e.symm) ▸ hk)⟩

/-- If `s` is injective and every robot changing position from `s` to `t` is allowed to move,
there is a rank assignment `a` with every rank below the robot count and `Ranked s t a`. -/
theorem ranks_exist (hs : Function.Injective s) (h : ∀ i, s i ≠ t i → Allowed s t i) :
    ∃ a : Fin r → ℕ, (∀ i, a i < r) ∧ Ranked s t a := by
  have mover (i) (m : s i ≠ t i) (j) (e : s j = t i) : s j ≠ t j := by
    cases h i m with
    | free _ _ free => exact (free j (by rintro rfl; contradiction) e).elim
    | train _ k _ _ ek mk _ => rwa [hs (e.trans ek.symm)]
  have aux (A : Finset (Fin r)) : ∃ a : Fin r → ℕ, (∀ i ∈ A, a i < A.card) ∧
      ∀ i ∈ A, s i ≠ t i → ∀ j ∈ A, s j = t i → a j < a i := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      rcases A.eq_empty_or_nonempty with rfl | ne
      · exact ⟨fun _ => 0, by simp⟩
      obtain ⟨k, hk, free⟩ := sink hs h A ne
      obtain ⟨a, le, dep⟩ := ih _ (erase_ssubset hk)
      have sz := card_erase_add_one hk
      refine ⟨fun i => if i = k then 0 else a i + 1, ?_, ?_⟩
      · intro i hi
        dsimp only
        split_ifs with e
        · omega
        have := le i (mem_erase.mpr ⟨e, hi⟩)
        omega
      intro i hi m j hj eq
      have ne : i ≠ k := by rintro rfl; exact free m j hj eq
      dsimp only
      rw [ite_eq_right ne]
      split_ifs with e
      · omega
      exact Nat.succ_lt_succ (dep i (mem_erase.mpr ⟨ne, hi⟩) m j (mem_erase.mpr ⟨e, hj⟩) eq)
  obtain ⟨a, le, dep⟩ := aux univ
  exact ⟨a, by simpa using le, fun i m j e =>
    ⟨mover i m j e, dep i (mem_univ _) m j (mem_univ _) e⟩⟩

/-- All original vertex labels needed to describe a plan, with repetitions allowed. -/
def sites (i : MultiRobotPathPlanningMakespanInstance) : List ℕ :=
  (i.2.1 ++ i.2.2.1).flatMap fun e => [e.1, e.2]

/-- On every finite connected graph with `n` vertices, every equivalence of occupied sets
realizable by slides can be realized in at most `10 ^ 9 * (n + 1) ^ 10` slides. -/
def ComponentBound : Prop := ∀ {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V},
  G.Connected → ∀ {B C : Finset V} {e : B ≃ C} {n}, Slides G B C e n →
    Within G B C e (10 ^ 9 * (Fintype.card V + 1) ^ 10)

/-- There exist a duration `z` bounded by both the deadline and
`10 ^ 9 * ((sites i).length + 1) ^ 10` and a schedule from the prescribed starts at time zero
to the goals at time `z`. At every time through `z` the robot positions are distinct and
belong to `sites i`. At each step before `z` each robot stays or makes an allowed move
along an edge. -/
def ShortPlan (i : MultiRobotPathPlanningMakespanInstance) : Prop :=
  ∃ z ≤ i.2.2.2, z ≤ 10 ^ 9 * ((sites i).length + 1) ^ 10 ∧
    ∃ S : ℕ → Fin (numRobots i) → Fin i.1,
    (∀ r, (S 0 r : ℕ) = start i r) ∧ (∀ r, (S z r : ℕ) = goal i r) ∧
    (∀ k ≤ z, Function.Injective (S k)) ∧ (∀ k ≤ z, ∀ r, (S k r : ℕ) ∈ sites i) ∧
    ∀ k < z, ∀ r,
      (S (k + 1) r = S k r ∨ (Graph i).Adj (S k r) (S (k + 1) r)) ∧
      (S k r ≠ S (k + 1) r → Allowed (S k) (S (k + 1)) r)

namespace Serial

variable {R V : Type} [Fintype R] [DecidableEq V] {G : SimpleGraph V}
  {u v w : R → V}

private def slot (u : R → V) (i : R) : ↥(univ.image u) :=
  ⟨u i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩

private def Travel (G : SimpleGraph V) (u v : R → V) : Prop :=
  ∃ e : ↥(univ.image u) ≃ ↥(univ.image v), ∃ n, Slides G _ _ e n ∧ ∀ i, e (slot u i) = slot v i

private theorem Travel.refl (G : SimpleGraph V) (u : R → V) : Travel G u u :=
  ⟨_, _, .nil _, fun _ => rfl⟩

private theorem Travel.trans (h : Travel G u v) (k : Travel G v w) : Travel G u w := by
  obtain ⟨e, n, he, me⟩ := h
  obtain ⟨d, m, hd, md⟩ := k
  exact ⟨_, _, he.append hd, fun i => by rw [trans_apply, me, md]⟩

private theorem travel_swap {x y} (adj : G.Adj x y) (src : x ∈ univ.image u)
    (dst : y ∉ univ.image u) : Travel G u (swap x y ∘ u) := by
  have ok (z : V) : z ∈ univ.image u ↔ swap x y z ∈ univ.image (swap x y ∘ u) := by simp
  exact ⟨(swap x y).subtypeEquiv ok, 1, .slide _ adj src dst (fun _ => rfl), fun _ => rfl⟩

-- Take a mover of minimum rank. Its target is vacant, and vacating its source only
-- removes dependencies of the remaining movers.
private theorem serialize (hu : Injective u) (hv : Injective v) (a : R → ℕ)
    (step : ∀ i, u i ≠ v i → G.Adj (u i) (v i))
    (dep : ∀ i, u i ≠ v i → ∀ j, u j = v i → a j < a i) : Travel G u v := by
  classical
  let pending (s : R → V) := univ.filter fun i => s i ≠ v i
  induction u using WellFounded.induction (measure (fun s => (pending s).card)).wf with
  | h u ih =>
    rcases (pending u).eq_empty_or_nonempty with empty | ne
    · have eq : u = v := by
        ext i
        by_contra ni
        have : i ∈ pending u := by simp [pending, ni]
        simp [empty] at this
      rw [eq]; exact .refl _ _
    obtain ⟨i, hi, low⟩ := exists_min_image _ a ne
    have m : u i ≠ v i := (mem_filter.mp hi).2
    have free (j) : u j ≠ v i := by
      intro eq
      have nj : u j ≠ v j := fun e => m (by rw [hv (eq.symm.trans e), e])
      exact (dep i m j eq).not_ge (low j (mem_filter.mpr ⟨mem_univ _, nj⟩))
    let u' := swap (u i) (v i) ∘ u
    have mov : u' i = v i := swap_apply_left _ _
    have stay (j) (ne : j ≠ i) : u' j = u j :=
      swap_apply_of_ne_of_ne (fun e => ne (hu e)) (free j)
    have left := travel_swap (u := u) (step i m) (mem_image.mpr ⟨_, mem_univ i, rfl⟩)
      (by simpa using free)
    have rest (j) (mj : u' j ≠ v j) : j ≠ i ∧ u j ≠ v j := by
      have ji : j ≠ i := by rintro rfl; contradiction
      exact ⟨ji, (stay j ji) ▸ mj⟩
    apply left.trans
    refine ih u' ?_ ((swap _ _).injective.comp hu) ?_ ?_
    · apply card_lt_card
      refine (ssubset_iff_of_subset ?_).mpr ⟨i, hi, by simp [pending, mov]⟩
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (rest j (mem_filter.mp hj).2).2⟩
    · intro j mj
      rw [stay j (rest j mj).1]
      exact step j (rest j mj).2
    · intro j mj k eq
      have ki : k ≠ i := by
        rintro rfl
        exact (rest j mj).1 (hv (eq.symm.trans mov))
      exact dep j (rest j mj).2 k ((stay k ki).symm.trans eq)

-- This stronger condition on a single serial step is symmetric. A mover's destination
-- was vacant before the step, and its source is vacant afterwards.
private def Free (G : SimpleGraph V) (u v : R → V) : Prop :=
  ∀ i, u i ≠ v i → G.Adj (u i) (v i) ∧ ∀ j, u j ≠ v i ∧ v j ≠ u i

private def Play (G : SimpleGraph V) (u v : R → V) (n : ℕ) : Prop :=
  ∃ S : ℕ → R → V, S 0 = u ∧ (∀ k ≥ n, S k = v) ∧ (∀ k, Injective (S k)) ∧
    ∀ k, Free G (S k) (S (k + 1))

omit [Fintype R] [DecidableEq V] in
private theorem Play.append {n m} (h : Play G u v n) (l : Play G v w m) : Play G u w (n + m) := by
  obtain ⟨P, po, pn, pi, ps⟩ := h
  obtain ⟨Q, qo, qm, qi, qs⟩ := l
  let S k := if k < n then P k else Q (k - n)
  have first (k) (hk : k ≤ n) : S k = P k := by
    rcases hk.eq_or_lt with rfl | hk
    · simp [S, qo, pn]
    exact ite_eq_left hk
  have last (k) (hk : n ≤ k) : S k = Q (k - n) := ite_eq_right (not_lt.mpr hk)
  refine ⟨S, (first _ (Nat.zero_le _)).trans po, fun k hk => ?_, fun k => ?_, fun k => ?_⟩
  · exact (last k (by omega)).trans (qm _ (by omega))
  · unfold S; split
    · exact pi _
    · exact qi _
  · by_cases hk : k < n
    · rw [first _ hk.le, first _ hk]; exact ps _
    · rw [last _ (by omega), last _ (by omega), show k + 1 - n = k - n + 1 by omega]
      exact qs _

omit [Fintype R] [DecidableEq V] in
private theorem Play.reverse {n} (h : Play G u v n) : Play G v u n := by
  obtain ⟨S, h₀, hn, inj, step⟩ := h
  refine ⟨fun k => S (n - k), by simpa using hn n le_rfl,
    fun k hk => by simpa [Nat.sub_eq_zero_of_le hk], fun _ => inj _, fun k => ?_⟩
  dsimp only
  by_cases hk : k < n
  · rw [show n - k = n - (k + 1) + 1 by omega]
    intro i m
    obtain ⟨a, b⟩ := step (n - (k + 1)) i m.symm
    exact ⟨a.symm, fun j => (b j).symm⟩
  · rw [show n - k = 0 by omega, show n - (k + 1) = 0 by omega]
    exact fun _ h => (h rfl).elim

omit [Fintype R] in
private theorem play {B C : Finset V} {e : B ≃ C} {n} (h : Slides G B C e n)
    (a : R → B) (ha : Injective a) :
    Play G (fun i => (a i : V)) (fun i => (e (a i) : V)) n := by
  induction h with
  | nil => exact ⟨fun _ i => a i, rfl, fun _ _ => rfl,
      fun _ => Subtype.val_injective.comp ha, fun _ _ m => (m rfl).elim⟩
  | @slide B C e x y adj _ dst mv =>
    let S (k : ℕ) (i : R) := if k = 0 then (a i : V) else (e (a i) : V)
    have src (j : R) : (a j : V) ≠ y := ne_of_mem_of_not_mem (a j).property dst
    have vac (j : R) : (e (a j) : V) ≠ x := by
      rw [mv, ne_eq, swap_apply_eq_iff, swap_apply_left]; exact src _
    refine ⟨S, by simp [S], fun k hk => by simp [S, show k ≠ 0 by omega], fun k => ?_,
      fun k i m => ?_⟩
    · by_cases hk : k = 0
      · simp only [S, ite_eq_left hk]; exact Subtype.val_injective.comp ha
      simp only [S, ite_eq_right hk]; exact Subtype.val_injective.comp (e.injective.comp ha)
    · have hk : k = 0 := by by_contra h; simp [S, h] at m
      subst k
      have eq : (a i : V) = x := by
        by_contra h
        simp [S, mv, swap_apply_of_ne_of_ne h (src i)] at m
      have ey : (e (a i) : V) = y := by rw [mv, eq, swap_apply_left]
      change G.Adj (a i) (e (a i)) ∧ ∀ j, (a j : V) ≠ e (a i) ∧ (e (a j) : V) ≠ a i
      rw [ey, eq]
      exact ⟨adj, fun j => ⟨src j, vac j⟩⟩
  | append _ _ ih₁ ih₂ => exact (ih₁ a ha).append (ih₂ _ (Equiv.injective _ |>.comp ha))
  | @reverse B C e _ _ ih => simpa [Function.comp_def] using
      (ih (e.symm ∘ a) (e.symm.injective.comp ha)).reverse

private theorem Travel.short [Fintype V] (hd : ComponentBound) (conn : G.Connected)
    (hu : Injective u) (h : Travel G u v) {M} (le : 10 ^ 9 * (Fintype.card V + 1) ^ 10 ≤ M) :
    Play G u v M := by
  obtain ⟨e, n, he, mv⟩ := h
  obtain ⟨m, hm, h'⟩ := hd conn he
  have inj : Injective (slot u) := fun _ _ eq => hu (congrArg Subtype.val eq)
  obtain ⟨P, hs, ht, hi, hf⟩ := play h' _ inj
  exact ⟨P, hs, fun k hk => (ht _ (hm.trans (le.trans hk))).trans (funext fun i =>
    congrArg Subtype.val (mv i)), hi, hf⟩

-- Components can play simultaneously: two robots whose old and new sites coincide
-- necessarily belong to the same component.
omit [Fintype R] [DecidableEq V] in
private theorem combine {M} (c : R → G.ConnectedComponent)
    (hu : ∀ i, u i ∈ c i) (hv : ∀ i, v i ∈ c i)
    (pieces : ∀ C : G.ConnectedComponent,
      Play C.toSimpleGraph (fun i : {j // c j = C} =>
        ⟨u i, Eq.mp (congrArg (fun D => u i ∈ D.supp) i.property) (hu i)⟩)
        (fun i => ⟨v i, Eq.mp (congrArg (fun D => v i ∈ D.supp) i.property) (hv i)⟩) M) :
    Play G u v M := by
  unfold Play at pieces
  choose P hp using pieces
  let S (k : ℕ) (i : R) := (P (c i) k ⟨i, rfl⟩ : V)
  have lift (k i) {C} (e : c i = C) : S k i = (P C k ⟨i, e⟩ : V) := by subst C; rfl
  have same {i j k l} (h : S k i = S l j) : c i = c j := by
    have a : S k i ∈ (c i).supp := (P (c i) k ⟨i, rfl⟩).property
    have b : S l j ∈ (c j).supp := (P (c j) l ⟨j, rfl⟩).property
    exact ConnectedComponent.eq_of_common_vertex (h ▸ a) b
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · funext i; unfold S; rw [(hp (c i)).1]
  · intro k hk; funext i; unfold S; rw [(hp (c i)).2.1 k hk]
  · intro k i j h
    have e := same h
    rw [lift _ _ e] at h
    exact congrArg Subtype.val ((hp (c j)).2.2.1 k (Subtype.ext h))
  · intro k i m
    obtain ⟨adj, vac⟩ := (hp (c i)).2.2.2 k ⟨i, rfl⟩ (fun e => m (congrArg Subtype.val e))
    refine ⟨adj, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have e := same h
      exact (vac ⟨j, e⟩).1 (Subtype.ext ((lift _ _ e).symm.trans h))
    · have e := same h
      exact (vac ⟨j, e⟩).2 (Subtype.ext ((lift _ _ e).symm.trans h))

variable {i : MultiRobotPathPlanningMakespanInstance}

private theorem supported {x y} (reach : (Graph i).Reachable x y) (h : y.val ∈ sites i) :
    x.val ∈ sites i := by
  obtain ⟨w⟩ := reach
  cases w with
  | nil => exact h
  | cons adj _ =>
    rcases ((fromRel_adj _ _ _).mp adj).2 with h | h
    · exact List.mem_flatMap.mpr ⟨_, List.mem_append_left _ h, by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, List.mem_append_left _ h, by simp⟩

private theorem start_site (r : Fin (numRobots i)) : start i r ∈ sites i :=
  List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (List.get_mem i.2.2.1 r), by simp [start]⟩

end Serial

open Serial in
/-- Assuming `ComponentBound`, every feasible instance `i` admits a `ShortPlan`: there is a
schedule using only `sites i` whose duration is bounded by both the original deadline and
`10 ^ 9 * ((sites i).length + 1) ^ 10`. -/
theorem shortPlan_of_feasible (hd : ComponentBound) {i : MultiRobotPathPlanningMakespanInstance}
    (h : MultiRobotPathPlanningMakespanFeasible i) : ShortPlan i := by
  classical
  obtain ⟨z, hz, S, hs, ht, inj, step⟩ := h
  let M := 10 ^ 9 * ((sites i).length + 1) ^ 10
  let G := Graph i
  let c (j : Fin (numRobots i)) := G.connectedComponentMk (S 0 j)
  have classOf (k) (hk : k ≤ z) (j) : G.connectedComponentMk (S k j) = c j := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases (step k hk j).1 with e | e
      · rw [e, ih (by omega)]
      · exact (ConnectedComponent.sound e.symm.reachable).trans (ih (by omega))
  have inside (j) {x} (h : G.connectedComponentMk x = c j) : x.val ∈ sites i := by
    apply supported (y := S 0 j) (ConnectedComponent.eq.mp h)
    rw [hs]; exact start_site j
  by_cases small : z ≤ M
  · exact ⟨z, hz, small, S, hs, ht, inj, fun k hk j => inside j (classOf k hk j), step⟩
  have playAll : Play G (S 0) (S z) M := by
    refine combine c (fun j => ConnectedComponent.connectedComponentMk_mem)
      (fun j => ((c j).mem_supp_iff _).mpr (classOf z le_rfl j)) ?_
    intro C
    let R := {j // c j = C}
    let P (k : ℕ) (j : R) : C := ⟨S (min k z) j, (C.mem_supp_iff _).mpr
      ((classOf _ (min_le_right k z) _).trans j.property)⟩
    have eval (k) (hk : k ≤ z) (j : R) : (P k j : Fin i.1) = S k j := by
      simp [P, min_eq_left hk]
    have pi (k) (hk : k ≤ z) : Injective (P k) := by
      intro a b eq
      exact Subtype.ext (inj k hk (by rw [← eval k hk a, ← eval k hk b, eq]))
    have beginAt : P 0 = fun j : R => (⟨S 0 j, (C.mem_supp_iff _).mpr j.property⟩ : C) := by
      funext j; exact Subtype.ext (eval _ (Nat.zero_le _) j)
    have endAt : P z = fun j : R => (⟨S z j, (C.mem_supp_iff _).mpr
        ((classOf z le_rfl _).trans j.property)⟩ : C) := by
      funext j; exact Subtype.ext (eval _ le_rfl j)
    change Play C.toSimpleGraph (fun j : R => ⟨S 0 j, _⟩) (fun j : R => ⟨S z j, _⟩) M
    rw [← beginAt, ← endAt]
    rcases isEmpty_or_nonempty R with hR | hR
    · exact ⟨fun _ => P 0, rfl, fun _ _ => funext fun i => isEmptyElim i,
        fun _ => pi _ (Nat.zero_le _), fun _ i => isEmptyElim i⟩
    obtain ⟨j⟩ := hR
    have bound : Fintype.card C ≤ (sites i).length := by
      let embed (x : C) : ↥(sites i).toFinset := ⟨x.val.val, List.mem_toFinset.mpr
        (inside j (((C.mem_supp_iff x).mp x.property).trans j.property.symm))⟩
      have inj' : Injective embed := fun x y h => Subtype.ext (Fin.ext (congrArg Subtype.val h))
      have le := Fintype.card_le_of_injective _ inj'
      rw [Fintype.card_coe] at le
      exact le.trans (List.toFinset_card_le _)
    have trip (k) (hk : k ≤ z) : Travel C.toSimpleGraph (P 0) (P k) := by
      induction k with
      | zero => exact .refl _ _
      | succ k ih =>
        obtain ⟨a, _, dep⟩ := ranks_exist (inj k (by omega)) (fun j => (step k hk j).2)
        apply (ih (by omega)).trans
        have moves (j : R) (m : P k j ≠ P (k + 1) j) : S k j ≠ S (k + 1) j := by
          intro eq
          exact m (Subtype.ext (by rw [eval _ (by omega), eval _ hk, eq]))
        refine serialize (pi _ (by omega)) (pi _ hk) (fun j => a j) ?_ ?_
        · intro j m
          change G.Adj (P k j) (P (k + 1) j)
          rw [eval _ (by omega), eval _ hk]
          exact (step k hk j).1.resolve_left (moves j m).symm
        · intro j m l e
          have eq : S k l = S (k + 1) j := by rw [← eval _ (by omega) l, ← eval _ hk j, e]
          exact (dep _ (moves j m) _ eq).2
    exact (trip z le_rfl).short hd C.connected_toSimpleGraph (pi _ (Nat.zero_le _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right bound 1) 10))
  obtain ⟨P, po, pm, pinj, ps⟩ := playAll
  refine ⟨M, by omega, le_rfl, P, by rwa [po], by rwa [pm M le_rfl], fun k _ => pinj k,
    ?_, ?_⟩
  · intro k hk j
    clear hk
    apply inside j
    induction k with
    | zero => rw [po]
    | succ k ih =>
      by_cases m : P k j = P (k + 1) j
      · rwa [← m]
      exact (ConnectedComponent.sound (ps k j m).1.symm.reachable).trans ih
  · intro k _ j
    by_cases m : P k j = P (k + 1) j
    · exact ⟨Or.inl m.symm, fun n => (n m).elim⟩
    exact ⟨Or.inr (ps k j m).1, fun _ => .free j m (fun l _ => ((ps k j m).2 l).1)⟩

end MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
