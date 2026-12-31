/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphMotionPlanningDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# GRAPH MOTION PLANNING belongs to NP

`MetaMathlibExt.Complexity.NPComplete.GraphMotionPlanning.graphMotionPlanning_mem_NP` proves
membership in NP. Forgetting the identity of the robot gives short routes between occupied sets
of the same size. Lifting those routes while tracking the robot bounds the length of a shortest
feasible plan. The verifier is a Boolean test on the decoded instance and certificate. It checks
the configurations of a plan and, to see that the graph is connected, natural-number labels for
which every vertex other than the start has a neighbor with a smaller label.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphMotionPlanning

section Helpers

open SimpleGraph

variable {V : Type} [DecidableEq V]

private theorem undo_slide {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    insert u ((insert v (S.erase u)).erase v) = S := by
  have hv' : v ∉ S.erase u := fun h => hv (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert hv', Finset.insert_erase hu]

private theorem erase_insert_comm {S : Finset V} {u v : V} (h : u ≠ v) :
    (insert v S).erase u = insert v (S.erase u) := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_insert]
  grind only

/-- The configuration graph with all tokens indistinguishable. -/
private def slides (G : SimpleGraph V) : SimpleGraph (Finset V) where
  Adj S T := ∃ u v, G.Adj u v ∧ u ∈ S ∧ v ∉ S ∧ T = insert v (S.erase u)
  symm := ⟨by
    rintro S T ⟨u, v, huv, hu, hv, rfl⟩
    exact ⟨v, u, huv.symm, Finset.mem_insert_self _ _, by simp [huv.ne],
      (undo_slide hu hv).symm⟩⟩
  loopless := ⟨by
    rintro S ⟨u, v, _, _, hv, he⟩
    exact hv (he ▸ Finset.mem_insert_self _ _)⟩

private theorem slide_card {G : SimpleGraph V} {S T : Finset V}
    (h : (slides G).Adj S T) : S.card = T.card := by
  obtain ⟨u, v, _, hu, hv, rfl⟩ := h
  rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_of_mem_erase h))]
  exact (Finset.card_erase_add_one hu).symm

private theorem walk_card {G : SimpleGraph V} {S T : Finset V} (p : (slides G).Walk S T) :
    S.card = T.card := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (slide_card h).trans ih

/-- Transfer occupancy between the endpoints of a walk, using each edge at most once
and preserving occupancy at all other vertices. -/
private theorem transfer {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (S : Finset V) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ q : (slides G).Walk S (insert v (S.erase u)), q.length ≤ p.length := by
  induction p generalizing S with
  | nil => exact (hv hu).elim
  | @cons u w v huw p ih =>
    by_cases hwv : w = v
    · subst w
      have e : (slides G).Adj S (insert v (S.erase u)) := ⟨u, v, huw, hu, hv, rfl⟩
      exact ⟨Walk.cons e .nil, by change 1 ≤ p.length + 1; omega⟩
    by_cases hw : w ∈ S
    · obtain ⟨q, hq⟩ := ih S hw hv
      have he : insert w ((insert v (S.erase w)).erase u) = insert v (S.erase u) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        have huv : u ≠ v := fun h => hv (h ▸ hu)
        by_cases hzw : z = w
        · subst z
          exact iff_of_true (Or.inl rfl) (Or.inr ⟨huw.ne.symm, hw⟩)
        by_cases hzv : z = v
        · subst z
          exact iff_of_true (Or.inr ⟨huv.symm, Or.inl rfl⟩) (Or.inl rfl)
        simp [hzw, hzv]
      have hstep : (slides G).Adj (insert v (S.erase w)) (insert v (S.erase u)) :=
        ⟨u, w, huw, by simp [hu, huw.ne], by simp [hwv], he.symm⟩
      exact ⟨q.append (.cons hstep .nil), by simpa using Nat.succ_le_succ hq⟩
    · have hstep : (slides G).Adj S (insert w (S.erase u)) := ⟨u, w, huw, hu, hw, rfl⟩
      have hv' : v ∉ insert w (S.erase u) := by simp [Ne.symm hwv, hv]
      have hex := ih _ (Finset.mem_insert_self _ _) hv'
      rw [Finset.erase_insert (fun h => hw (Finset.mem_of_mem_erase h))] at hex
      obtain ⟨q, hq⟩ := hex
      exact ⟨.cons hstep q, by simpa using Nat.succ_le_succ hq⟩

private theorem slides_short [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (S T : Finset V) (hc : S.card = T.card) :
    ∃ p : (slides G).Walk S T, p.length ≤ (S \ T).card * Fintype.card V := by
  generalize hm : (S \ T).card = m
  induction m generalizing S with
  | zero =>
    have hs : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
    obtain rfl := Finset.eq_of_subset_of_card_le hs hc.ge
    exact ⟨.nil, Nat.zero_le _⟩
  | succ m ih =>
    have hs : ¬ S ⊆ T := by
      intro h
      simp [Finset.sdiff_eq_empty_iff_subset.mpr h] at hm
    obtain ⟨u, hu, hut⟩ := Finset.not_subset.mp hs
    have ht : ¬ T ⊆ S := fun h => hs (Finset.eq_of_subset_of_card_le h hc.le ▸ Finset.Subset.rfl)
    obtain ⟨v, hvt, hv⟩ := Finset.not_subset.mp ht
    obtain ⟨p, hp, _⟩ := (hG.preconnected u v).exists_path_of_dist
    obtain ⟨q, hq⟩ := transfer p S hu hv
    have he : (insert v (S.erase u) \ T) = (S \ T).erase u := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      grind only
    have hm' : (insert v (S.erase u) \ T).card = m := by
      have hmem : u ∈ S \ T := Finset.mem_sdiff.mpr ⟨hu, hut⟩
      rw [he, Finset.card_erase_of_mem hmem, hm]
      simp
    obtain ⟨r, hr⟩ := ih _ ((walk_card q).symm.trans hc) hm'
    refine ⟨q.append r, ?_⟩
    rw [Walk.length_append, Nat.succ_mul]
    have hh := hq.trans hp.length_lt.le
    omega

/-- A configuration records the full occupied set and singles out its robot. -/
private abbrev Marked (V : Type) := Σ S : Finset V, {r // r ∈ S}

private theorem slide_back {S : Finset V} {u v r : V} (hr : r ∈ S) (hv : v ∉ S) :
    (if (if r = u then v else r) = v then u else if r = u then v else r) = r := by
  by_cases h : r = u
  · simp [h]
  · have hrv : r ≠ v := fun he => hv (he ▸ hr)
    simp [h, hrv]

/-- The configuration graph with one distinguished token. -/
private def markedSlides (G : SimpleGraph V) : SimpleGraph (Marked V) where
  Adj a b := ∃ u v, G.Adj u v ∧ u ∈ a.1 ∧ v ∉ a.1 ∧
    b.1 = insert v (a.1.erase u) ∧ b.2.val = if a.2.val = u then v else a.2.val
  symm := ⟨by
    rintro ⟨S, r, hr⟩ ⟨T, s, hs⟩ ⟨u, v, huv, hu, hv, rfl, he⟩
    refine ⟨v, u, huv.symm, Finset.mem_insert_self _ _, by simp [huv.ne],
      (undo_slide hu hv).symm, ?_⟩
    change s = (if r = u then v else r) at he
    change r = (if s = v then u else s)
    rw [he, slide_back hr hv]⟩
  loopless := ⟨by
    rintro a ⟨u, v, huv, hu, hv, he, _⟩
    exact (slides G).irrefl ⟨u, v, huv, hu, hv, he⟩⟩

private def forgetMark (G : SimpleGraph V) : markedSlides G →g slides G where
  toFun a := a.1
  map_rel' := by
    rintro a b ⟨u, v, h, hu, hv, he, _⟩
    exact ⟨u, v, h, hu, hv, he⟩

/-- Every unmarked walk can be followed with the robot tracked at each move. -/
private theorem lift_walk {G : SimpleGraph V} {S T : Finset V} (p : (slides G).Walk S T)
    (r : {r // r ∈ S}) :
    ∃ s : {s // s ∈ T}, ∃ q : (markedSlides G).Walk ⟨S, r⟩ ⟨T, s⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨r, .nil, rfl⟩
  | @cons S U T h p ih =>
    obtain ⟨u, v, huv, hu, hv, he⟩ := h
    let s : {s // s ∈ U} := ⟨if r.val = u then v else r.val, by
      rw [he]
      split
      · exact Finset.mem_insert_self _ _
      · rename_i hne
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, r.property⟩)⟩
    obtain ⟨t, q, hq⟩ := ih s
    have ha : (markedSlides G).Adj ⟨S, r⟩ ⟨U, s⟩ := ⟨u, v, huv, hu, hv, he, rfl⟩
    exact ⟨t, .cons ha q, by change q.length + 1 = p.length + 1; rw [hq]⟩

/-- A component with a finite set of nearby representatives has polynomially bounded
diameter in the size of that set and the maximum distance to a representative. -/
private theorem short_walk_of_representatives {A B : Type} [Fintype B]
    {G : SimpleGraph A} {a b : A} (p : G.Walk a b) (f : B → A) (D : ℕ)
    (h : ∀ x, G.Reachable a x → ∃ j, ∃ q : G.Walk x (f j), q.length ≤ D) :
    ∃ q : G.Walk a b, q.length ≤ 2 * D + Fintype.card B * (2 * D + 1) := by
  classical
  let A' := {x // G.Reachable a x}
  let rep : A' → B := fun x => (h x.1 x.2).choose
  let route (x : A') : G.Walk x.1 (f (rep x)) := (h x.1 x.2).choose_spec.choose
  have hroute (x : A') : (route x).length ≤ D := (h x.1 x.2).choose_spec.choose_spec
  let H : SimpleGraph B :=
    { Adj := fun i j => i ≠ j ∧ ∃ q : G.Walk (f i) (f j), q.length ≤ 2 * D + 1
      symm := ⟨by
        rintro i j ⟨hne, q, hq⟩
        exact ⟨Ne.symm hne, q.reverse, by simpa using hq⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hedge (x y : A') (e : G.Adj x.1 y.1) : H.Reachable (rep x) (rep y) := by
    by_cases he : rep x = rep y
    · rw [he]
    · apply SimpleGraph.Adj.reachable
      refine ⟨he, (route x).reverse.append (.cons e (route y)), ?_⟩
      simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons]
      have hx := hroute x
      have hy := hroute y
      omega
  have hreach {x y : A} (q : G.Walk x y) (hx : G.Reachable a x) :
      H.Reachable (rep ⟨x, hx⟩) (rep ⟨y, hx.trans ⟨q⟩⟩) := by
    induction q with
    | nil => rfl
    | @cons x z y e q ih =>
      exact (hedge ⟨x, hx⟩ ⟨z, hx.trans e.reachable⟩ e).trans (ih (hx.trans e.reachable))
  have hmap {i j : B} (q : H.Walk i j) :
      ∃ r : G.Walk (f i) (f j), r.length ≤ q.length * (2 * D + 1) := by
    induction q with
    | nil => exact ⟨.nil, by simp⟩
    | cons e _ ih =>
      obtain ⟨_, r, hr⟩ := e
      obtain ⟨s, hs⟩ := ih
      exact ⟨r.append s, by
        simpa only [Walk.length_append, Walk.length_cons, Nat.add_mul, Nat.one_mul]
          using (Nat.add_le_add hr hs).trans_eq (Nat.add_comm _ _)⟩
  obtain ⟨q, hq, _⟩ := (hreach p (by rfl)).exists_path_of_dist
  obtain ⟨r, hr⟩ := hmap q
  have hbound := hr.trans (Nat.mul_le_mul_right (2 * D + 1) hq.length_lt.le)
  refine ⟨(route ⟨a, by rfl⟩).append (r.append (route ⟨b, ⟨p⟩⟩).reverse), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  have ha := hroute ⟨a, by rfl⟩
  have hb := hroute ⟨b, ⟨p⟩⟩
  omega

private theorem marked_short [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {a b : Marked V} (p : (markedSlides G).Walk a b) :
    ∃ q : (markedSlides G).Walk a b,
      q.length ≤ 2 * Fintype.card V ^ 2 + Fintype.card V * (2 * Fintype.card V ^ 2 + 1) := by
  classical
  let D := Fintype.card V ^ 2
  obtain ⟨q, hq⟩ := short_walk_of_representatives p (fun r : V => if h : r ∈ a.1 then ⟨a.1, r, h⟩
    else a) D (by
      intro x hx
      obtain ⟨path⟩ := hx
      have hc := (walk_card (path.map (forgetMark G))).symm
      obtain ⟨s, hs⟩ := slides_short hG x.1 a.1 hc
      obtain ⟨r, t, ht⟩ := lift_walk s x.2
      refine ⟨r.val, ?_⟩
      rw [dite_eq_left r.property]
      refine ⟨t, ht.le.trans (hs.trans ?_)⟩
      exact (Nat.mul_le_mul_right _ (Finset.card_le_univ _)).trans_eq (pow_two _).symm)
  exact ⟨q, hq⟩

/-- The polynomial bound on the number of slides, expressed in the number of vertices. -/
private def slideBound {R : Type} [Semiring R] (n : R) : R :=
  2 * n ^ 2 + n * (2 * n ^ 2 + 1)

private def mark {n : ℕ} (r : Fin n) (O : Finset (Fin n)) : Marked (Fin n) :=
  ⟨insert r O, r, Finset.mem_insert_self _ _⟩

private theorem step_preserves_free {n : ℕ} {G : SimpleGraph (Fin n)}
    {r r' : Fin n} {O O' : Finset (Fin n)} (h : Step G r O r' O') (hf : r ∉ O) :
    r' ∉ O' := by
  rcases h with ⟨_, hv, rfl⟩ | ⟨rfl, u, _, v, _, _, hvr, rfl⟩
  · exact hv
  · simp [Ne.symm hvr, hf]

private theorem marked_of_step {n : ℕ} {G : SimpleGraph (Fin n)}
    {r r' : Fin n} {O O' : Finset (Fin n)} (h : Step G r O r' O') (hf : r ∉ O) :
    (markedSlides G).Adj (mark r O) (mark r' O') := by
  rcases h with ⟨h, hv, ho⟩ | ⟨hr, u, hu, v, huv, hv, hvr, ho⟩
  · subst O'
    refine ⟨r, r', h, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · change r' ∉ insert r O
      simp [Ne.symm h.ne, hv]
    · change insert r' O = insert r' ((insert r O).erase r)
      rw [Finset.erase_insert hf]
    · change r' = (if r = r then r' else r)
      simp
  · subst r'
    subst O'
    have hru : r ≠ u := fun e => hf (e ▸ hu)
    refine ⟨u, v, huv, Finset.mem_insert_of_mem hu, ?_, ?_, ?_⟩
    · change v ∉ insert r O
      simp [hv, hvr]
    · change insert r (insert v (O.erase u)) = insert v ((insert r O).erase u)
      rw [erase_insert_comm (Ne.symm hru), Finset.insert_comm]
    · change r = (if r = u then v else r)
      simp [hru]

private theorem step_of_marked {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Marked (Fin n)}
    (h : (markedSlides G).Adj a b) :
    Step G a.2.val (a.1.erase a.2.val) b.2.val (b.1.erase b.2.val) := by
  obtain ⟨u, v, huv, hu, hv, he, hr⟩ := h
  rcases a with ⟨S, r, hmem⟩
  rcases b with ⟨T, s, _⟩
  change u ∈ S at hu
  change v ∉ S at hv
  change T = insert v (S.erase u) at he
  change s = (if r = u then v else r) at hr
  change Step G r (S.erase r) s (T.erase s)
  by_cases ha : r = u
  · subst r
    simp only [ite_true, eq_self] at hr
    subst s
    refine Or.inl ⟨huv, fun hh => hv (Finset.mem_of_mem_erase hh), ?_⟩
    rw [he, Finset.erase_insert (fun hh => hv (Finset.mem_of_mem_erase hh))]
  · rw [ite_eq_right ha] at hr
    subst s
    have hvr : v ≠ r := fun e => hv (e ▸ hmem)
    refine Or.inr ⟨rfl, u, Finset.mem_erase.mpr ⟨Ne.symm ha, hu⟩, v, huv,
      fun hh => hv (Finset.mem_of_mem_erase hh), hvr, ?_⟩
    rw [he, erase_insert_comm (Ne.symm hvr)]
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase]
    tauto

private theorem walk_of_moves {n : ℕ} {G : SimpleGraph (Fin n)}
    (R : ℕ → Fin n) (O : ℕ → Finset (Fin n)) (hfree : R 0 ∉ O 0) (t : ℕ)
    (hstep : ∀ k < t, Step G (R k) (O k) (R (k + 1)) (O (k + 1))) :
    ∃ p : (markedSlides G).Walk (mark (R 0) (O 0)) (mark (R t) (O t)),
      p.length = t ∧ R t ∉ O t := by
  induction t with
  | zero => exact ⟨.nil, rfl, hfree⟩
  | succ t ih =>
    obtain ⟨p, hp, hf⟩ := ih (fun k hk => hstep k (by omega))
    have h := hstep t (by omega)
    exact ⟨p.append (.cons (marked_of_step h hf) .nil), by simp [hp], step_preserves_free h hf⟩

private theorem short_feasible {i : GraphMotionPlanningInstance} (hw : WellFormed i)
    (h : GraphMotionPlanningFeasible i) :
    ∃ τ ≤ i.2.2.2.2.2, τ ≤ slideBound i.1 ∧
      ∃ R : ℕ → Fin i.1, ∃ O : ℕ → Finset (Fin i.1),
        (R 0 : ℕ) = i.2.2.1 ∧
        O 0 = Finset.univ.filter (fun v : Fin i.1 => (v : ℕ) ∈ i.2.2.2.2.1) ∧
        (R τ : ℕ) = i.2.2.2.1 ∧ ∀ k < τ, Step (Graph i) (R k) (O k) (R (k + 1)) (O (k + 1)) := by
  obtain ⟨t, ht, R, O, hR, hO, hgoal, hstep⟩ := h
  by_cases hshort : t ≤ slideBound i.1
  · exact ⟨t, ht, hshort, R, O, hR, hO, hgoal, hstep⟩
  have hf : R 0 ∉ O 0 := by
    simp [hO, hR, hw.2.2.2.2.2.2.1]
  obtain ⟨p, _, _⟩ := walk_of_moves R O hf t hstep
  obtain ⟨q, hq⟩ := marked_short hw.2.1 p
  have hb : q.length ≤ slideBound i.1 := by simpa only [Fintype.card_fin, slideBound] using hq
  refine ⟨q.length, by omega, hb, fun k => (q.getVert k).2.val,
    fun k => (q.getVert k).1.erase (q.getVert k).2.val, ?_, ?_, ?_, ?_⟩
  · change ((q.getVert 0).2.val : ℕ) = _
    rw [Walk.getVert_zero]
    exact hR
  · change (q.getVert 0).1.erase (q.getVert 0).2.val = _
    rw [Walk.getVert_zero]
    exact (Finset.erase_insert hf).trans hO
  · change ((q.getVert q.length).2.val : ℕ) = _
    rw [Walk.getVert_length]
    exact hgoal
  · intro k hk
    exact step_of_marked (q.adj_getVert_succ hk)

end Helpers

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

/-- Test whether the edge list of `i` contains `(u, v)` or `(v, u)`. -/
private def adjacent (i : GraphMotionPlanningInstance) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ i.2.1) || decide ((v, u) ∈ i.2.1)

/-- The clauses of `WellFormed i` other than connectedness, as a Boolean test. -/
private def listsOK (i : GraphMotionPlanningInstance) : Bool :=
  decide (i.2.1.dedup = i.2.1) &&
    i.2.1.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ i.2.1)) &&
    decide (i.2.2.1 < i.1) && decide (i.2.2.2.1 < i.1) &&
    decide (i.2.2.2.2.1.dedup = i.2.2.2.2.1) && i.2.2.2.2.1.all (fun w => decide (w < i.1)) &&
    !decide (i.2.2.1 ∈ i.2.2.2.2.1) && decide (0 < i.2.2.2.2.2)

private theorem wellFormed_iff (i : GraphMotionPlanningInstance) :
    WellFormed i ↔ listsOK i = true ∧ (Graph i).Connected := by
  simp only [WellFormed, listsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, ne_eq, and_assoc]
  tauto

private theorem graph_adj_iff {i : GraphMotionPlanningInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ (u : ℕ) ≠ v ∧ adjacent i u v = true := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, adjacent, Fin.ext_iff]

private theorem adjacent_iff {i : GraphMotionPlanningInstance} (hi : listsOK i = true) {u v : ℕ} :
    adjacent i u v = true ↔ ∃ (hu : u < i.1) (hv : v < i.1), (Graph i).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp only [listsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hi
  have he := hi.1.1.1.1.1.1.2
  refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => (graph_adj_iff.mp h).2⟩
  have hb : u < i.1 ∧ v < i.1 ∧ u ≠ v := by
    simp only [adjacent, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨(he _ h).1.1.1, (he _ h).1.1.2, (he _ h).1.2⟩
    · exact ⟨(he _ h).1.1.2, (he _ h).1.1.1, Ne.symm (he _ h).1.2⟩
  exact ⟨hb.1, hb.2.1, graph_adj_iff.mpr ⟨hb.2.2, h⟩⟩

/-- Test that `d` has one entry for each vertex of `i` and that every vertex other than the start
has a neighbor with a smaller entry. -/
private def distancesOK (i : GraphMotionPlanningInstance) (d : List ℕ) : Bool :=
  decide (d.length = i.1) && (List.range d.length).all fun j => decide (j = i.2.2.1) ||
    (List.range d.length).any fun k => adjacent i j k && decide (d.getD k 0 < d.getD j 0)

private theorem connected_of_distancesOK {i : GraphMotionPlanningInstance} {d : List ℕ}
    (hi : listsOK i = true) (hs : i.2.2.1 < i.1) (h : distancesOK i d = true) :
    (Graph i).Connected := by
  simp only [distancesOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range, adjacent_iff hi] at h
  obtain ⟨hd, h⟩ := h
  have reach (v : Fin i.1) : (Graph i).Reachable v ⟨i.2.2.1, hs⟩ := by
    induction hv : d.getD v 0 using Nat.strong_induction_on generalizing v with
    | ind m ih =>
      rcases h v (v.isLt.trans_eq hd.symm) with he | ⟨w, _, ⟨_, hw, ha⟩, hlt⟩
      · rw [show v = ⟨i.2.2.1, hs⟩ from Fin.ext he]
      · exact ha.reachable.trans (ih _ (hv ▸ hlt) ⟨w, hw⟩ rfl)
  have : Nonempty (Fin i.1) := ⟨⟨_, hs⟩⟩
  exact .mk fun v w => (reach v).trans (reach w).symm

private theorem exists_distancesOK {i : GraphMotionPlanningInstance} (h : (Graph i).Connected)
    (hs : i.2.2.1 < i.1) :
    ∃ d : List ℕ, d.length = i.1 ∧ (∀ k ∈ d, k ≤ i.1) ∧ distancesOK i d = true := by
  let s : Fin i.1 := ⟨i.2.2.1, hs⟩
  have hget (v : Fin i.1) :
      (List.ofFn fun v => (Graph i).dist v s).getD v 0 = (Graph i).dist v s := by
    simp
  refine ⟨List.ofFn fun v => (Graph i).dist v s, List.length_ofFn, ?_, ?_⟩
  · intro k hk
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hk
    obtain ⟨p, hp, he⟩ := (h.preconnected v s).exists_path_of_dist
    simpa only [he, Fintype.card_fin] using hp.length_lt.le
  · simp only [distancesOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true, List.mem_range, List.length_ofFn, true_and]
    intro j hj
    obtain ⟨v, rfl⟩ : ∃ v : Fin i.1, (v : ℕ) = j := ⟨⟨j, hj⟩, rfl⟩
    refine or_iff_not_imp_left.mpr fun hne => ?_
    obtain ⟨p, _, hp⟩ := (h.preconnected v s).exists_path_of_dist
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ w _ e p =>
      refine ⟨w, w.isLt, (graph_adj_iff.mp e).2, ?_⟩
      rw [hget w, hget v, ← hp, SimpleGraph.Walk.length_cons]
      exact Nat.lt_succ_of_le ((Graph i).dist_le p)

/-- The vertices of `Fin n` listed in `l`. -/
private def obstacles (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => (v : ℕ) ∈ l

private theorem mem_obstacles {n : ℕ} {l : List ℕ} {v : Fin n} :
    v ∈ obstacles n l ↔ (v : ℕ) ∈ l := by
  simp [obstacles]

/-- Test that `l` and `m` have the same entries and that these are all less than `n`. -/
private def sameSet (n : ℕ) (l m : List ℕ) : Bool :=
  (l ++ m).all fun w => decide (w < n) && decide (w ∈ l) && decide (w ∈ m)

private theorem sameSet_iff {n : ℕ} {l m : List ℕ} : sameSet n l m = true ↔
    (∀ w ∈ l, w < n) ∧ (∀ w ∈ m, w < n) ∧ obstacles n l = obstacles n m := by
  simp only [sameSet, List.all_eq_true, List.mem_append, Bool.and_eq_true, decide_eq_true_eq,
    Finset.ext_iff, mem_obstacles, Fin.forall_iff]
  grind only

/-- Test one move from `a` to `b`, where a configuration is the robot's vertex and a list of the
obstacle vertices. Either the robot moves between `adjacent` vertices to one not listed in `a` and
the set of obstacles stays the same, or the robot stays and one obstacle moves to an `adjacent`
vertex that is neither listed in `a` nor the robot's. The obstacles listed in `b`, and those in `a`
that did not move, must be less than `i.1`. -/
private def stepOK (i : GraphMotionPlanningInstance) (a b : ℕ × List ℕ) : Bool :=
  (adjacent i a.1 b.1 && !decide (b.1 ∈ a.2) && sameSet i.1 b.2 a.2) ||
    (decide (b.1 = a.1) && a.2.any fun u => b.2.any fun v => adjacent i u v &&
      !decide (v ∈ a.2) && !decide (v = a.1) &&
      sameSet i.1 b.2 (v :: a.2.filter fun w => !decide (w = u)))

private theorem obstacles_move {n : ℕ} (l : List ℕ) (u v : Fin n) :
    obstacles n (v :: l.filter fun w => !decide (w = u)) =
      insert v ((obstacles n l).erase u) := by
  ext w
  simp [mem_obstacles, Fin.ext_iff, and_comm]

private theorem stepOK_iff {i : GraphMotionPlanningInstance} (hi : listsOK i = true)
    {a b : ℕ × List ℕ} (ha : a.1 < i.1) : stepOK i a b = true ↔
      (∀ w ∈ a.2, w < i.1) ∧ (∀ w ∈ b.2, w < i.1) ∧ ∃ hb : b.1 < i.1,
        Step (Graph i) ⟨a.1, ha⟩ (obstacles i.1 a.2) ⟨b.1, hb⟩ (obstacles i.1 b.2) := by
  simp only [stepOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, adjacent_iff hi, sameSet_iff]
  constructor
  · rintro (⟨⟨⟨_, hb, h⟩, hf⟩, hvb, hva, he⟩ | ⟨hr, u, hu, v, _, ⟨⟨⟨hu', hv', h⟩, hf⟩, hne⟩, hvb,
      hva, he⟩)
    · exact ⟨hva, hvb, hb, .inl ⟨h, mt mem_obstacles.mp hf, he⟩⟩
    · refine ⟨fun w hw => ?_, hvb, hr ▸ ha, .inr ⟨Fin.ext hr, ⟨u, hu'⟩, mem_obstacles.mpr hu,
        ⟨v, hv'⟩, h, mt mem_obstacles.mp hf, fun e => hne (congrArg Fin.val e),
        he.trans (obstacles_move a.2 ⟨u, hu'⟩ ⟨v, hv'⟩)⟩⟩
      by_cases hwu : w = u
      · exact hwu ▸ hu'
      · exact hva w (by simp [hw, hwu])
  · rintro ⟨hva, hvb, hb, ⟨h, hf, he⟩ | ⟨hr, u, hu, v, h, hf, hne, he⟩⟩
    · exact .inl ⟨⟨⟨ha, hb, h⟩, mt (mem_obstacles (v := ⟨b.1, hb⟩)).mpr hf⟩, hvb, hva, he⟩
    · refine .inr ⟨congrArg Fin.val hr, u, mem_obstacles.mp hu, v, mem_obstacles.mp ?_,
        ⟨⟨⟨u.isLt, v.isLt, h⟩, mt mem_obstacles.mpr hf⟩, fun e => hne (Fin.ext e)⟩, hvb, ?_,
        he.trans (obstacles_move a.2 u v).symm⟩
      · exact he ▸ Finset.mem_insert_self _ _
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact v.isLt
        · exact hva w (List.mem_of_mem_filter hw)

/-- For `j ≤ l.length`, the `j`-th configuration of the plan that starts with the robot and the
obstacles where `i` puts them and continues with the configurations `l`. -/
private def state (i : GraphMotionPlanningInstance) (l : List (ℕ × List ℕ)) (j : ℕ) : ℕ × List ℕ :=
  ((i.2.2.1, i.2.2.2.2.1) :: l).getD j (0, [])

/-- Test that the plan `state i l` has at most as many moves as `i` allows, that each of its moves
passes `stepOK`, and that it ends with the robot at the goal. -/
private def planOK (i : GraphMotionPlanningInstance) (l : List (ℕ × List ℕ)) : Bool :=
  decide (l.length < i.2.2.2.2.2 + 1) && decide ((state i l l.length).1 = i.2.2.2.1) &&
    (List.range l.length).all fun j => stepOK i (state i l j) (state i l (j + 1))

private theorem feasible_of_planOK {i : GraphMotionPlanningInstance} {l : List (ℕ × List ℕ)}
    (hi : listsOK i = true) (hs : i.2.2.1 < i.1) (h : planOK i l = true) :
    GraphMotionPlanningFeasible i := by
  simp only [planOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hK, hg⟩, h⟩ := h
  have hr (j : ℕ) (hj : j ≤ l.length) : (state i l j).1 < i.1 := by
    induction j with
    | zero => exact hs
    | succ j ih => exact ((stepOK_iff hi (ih (by omega))).mp (h j hj)).2.2.1
  let R (j : ℕ) : Fin i.1 := if hj : j ≤ l.length then ⟨_, hr j hj⟩ else ⟨_, hs⟩
  have hR {j : ℕ} (hj : j ≤ l.length) : R j = ⟨_, hr j hj⟩ := dite_eq_left hj
  refine ⟨l.length, Nat.le_of_lt_succ hK, R, fun j => obstacles i.1 (state i l j).2,
    congrArg Fin.val (hR (Nat.zero_le _)), rfl, (congrArg Fin.val (hR le_rfl)).trans hg, ?_⟩
  intro j hj
  rw [hR hj.le, hR hj]
  exact ((stepOK_iff hi (hr j hj.le)).mp (h j hj)).2.2.2

private theorem obstacles_toList {n : ℕ} (O : Finset (Fin n)) :
    obstacles n (O.toList.map Fin.val) = O := by
  ext v
  simp [mem_obstacles, Fin.val_inj]

/-- The configurations after the first of the plan `R`, `O` with `t` moves. -/
private noncomputable def plan {n : ℕ} (t : ℕ) (R : ℕ → Fin n) (O : ℕ → Finset (Fin n)) :
    List (ℕ × List ℕ) :=
  (List.range t).map fun j => ((R (j + 1) : ℕ), (O (j + 1)).toList.map Fin.val)

private theorem planOK_plan {i : GraphMotionPlanningInstance} (hi : listsOK i = true)
    (hW : ∀ w ∈ i.2.2.2.2.1, w < i.1) {t : ℕ} {R : ℕ → Fin i.1} {O : ℕ → Finset (Fin i.1)}
    (hK : t ≤ i.2.2.2.2.2) (hs : (R 0 : ℕ) = i.2.2.1) (hO : O 0 = obstacles i.1 i.2.2.2.2.1)
    (hg : (R t : ℕ) = i.2.2.2.1)
    (hstep : ∀ j < t, Step (Graph i) (R j) (O j) (R (j + 1)) (O (j + 1))) :
    planOK i (plan t R O) = true := by
  have hl : (plan t R O).length = t := by simp [plan]
  have hst (j : ℕ) (hj : j ≤ t) : (state i (plan t R O) j).1 = R j ∧
      (∀ w ∈ (state i (plan t R O) j).2, w < i.1) ∧
        obstacles i.1 (state i (plan t R O) j).2 = O j := by
    cases j with
    | zero => exact ⟨hs.symm, hW, hO.symm⟩
    | succ j =>
      have he : state i (plan t R O) (j + 1) =
          ((R (j + 1) : ℕ), (O (j + 1)).toList.map Fin.val) := by
        simp [state, plan, Nat.lt_of_succ_le hj]
      rw [he]
      exact ⟨rfl, by simp, obstacles_toList _⟩
  simp only [planOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, hl]
  refine ⟨⟨Nat.lt_succ_of_le hK, (hst t le_rfl).1.trans hg⟩, fun j hj => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hst j hj.le
  obtain ⟨h₄, h₅, h₆⟩ := hst (j + 1) hj
  refine (stepOK_iff hi (h₁ ▸ (R j).isLt)).mpr ⟨h₂, h₅, h₄ ▸ (R (j + 1)).isLt, ?_⟩
  simpa only [h₁, h₃, h₄, h₆] using hstep j hj

/-- The verifier's test on an instance and a certificate, which consists of one label for each
vertex (see `distancesOK`) and the configurations of a plan after the first (see `planOK`). -/
private def check (z : GraphMotionPlanningInstance × List ℕ × List (ℕ × List ℕ)) : Bool :=
  listsOK z.1 && distancesOK z.1 z.2.1 && planOK z.1 z.2.2

private theorem polyRaw_check : PolyRaw check := by
  unfold check listsOK distancesOK planOK stepOK sameSet state adjacent
  fun_prop

private theorem check_sound (i : GraphMotionPlanningInstance)
    (c : List ℕ × List (ℕ × List ℕ)) (h : check (i, c) = true) :
    WellFormed i ∧ GraphMotionPlanningFeasible i := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨hi, hd⟩, hp⟩ := h
  have hs : i.2.2.1 < i.1 := by
    simp only [listsOK, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.1.1.1.1.1.2
  exact ⟨(wellFormed_iff i).mpr ⟨hi, connected_of_distancesOK hi hs hd⟩,
    feasible_of_planOK hi hs hp⟩

private theorem vertex_count_bound {i : GraphMotionPlanningInstance} (h : (Graph i).Connected) :
    i.1 ≤ i.2.1.length + 1 := by
  have hc := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin] at hc
  refine hc.trans (Nat.add_le_add_right ?_ 1)
  have hsub : Sym2.map Fin.val '' (Graph i).edgeSet ⊆
      ((i.2.1.map fun e => s(e.1, e.2)).toFinset : Set (Sym2 ℕ)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e with
    | _ u v =>
      have ha := (graph_adj_iff.mp he).2
      simp only [adjacent, Bool.or_eq_true, decide_eq_true_eq] at ha
      simp only [Sym2.map_mk, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
      exact ha.elim (fun ha => ⟨_, ha, rfl⟩) fun ha => ⟨_, ha, Sym2.eq_swap⟩
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective),
    Set.ncard_coe_finset] at hcard
  simpa using hcard.trans (List.toFinset_card_le _)

private theorem length_encode_nat_le {k N : ℕ} (h : k ≤ N) : (bitEncode k).length ≤ N := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans h

private theorem length_encode_nats_le {l : List ℕ} {N : ℕ} (hl : l.length ≤ N)
    (h : ∀ k ∈ l, k ≤ N) : (bitEncode l).length ≤ N * (2 * N + 1) :=
  (PolyRaw.length_encode_list_le l N fun k hk => length_encode_nat_le (h k hk)).trans
    (Nat.mul_le_mul_right _ hl)

/-- A polynomial in `N`. For a well-formed feasible instance with at most `N` vertices, it bounds
the encoded length of the certificate that `check_complete` builds. -/
private def certificateSize {R : Type} [Semiring R] (N : R) : R :=
  2 * (N * (2 * N + 1)) + 1 + slideBound N * (2 * (2 * N + 1 + N * (2 * N + 1)) + 1)

private theorem check_complete (i : GraphMotionPlanningInstance)
    (h : WellFormed i ∧ GraphMotionPlanningFeasible i) :
    ∃ c : List ℕ × List (ℕ × List ℕ), check (i, c) = true ∧
      (bitEncode c).length ≤ (certificateSize (Polynomial.X + 1)).eval (bitEncode i).length := by
  obtain ⟨hw, hf⟩ := h
  obtain ⟨t, hK, ht, R, O, hR, hO, hg, hstep⟩ := short_feasible hw hf
  have hi := ((wellFormed_iff i).mp hw).1
  obtain ⟨d, hdl, hdB, hd⟩ := exists_distancesOK hw.2.1 hw.2.2.1
  refine ⟨(d, plan t R O), ?_, ?_⟩
  · simp only [check, hi, hd, Bool.and_self, Bool.true_and]
    exact planOK_plan hi hw.2.2.2.2.2.1 hK hR hO hg hstep
  have hn : i.1 ≤ (bitEncode i).length + 1 := (vertex_count_bound hw.2.1).trans <|
    Nat.add_le_add_right ((PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))) 1
  have he : (certificateSize (Polynomial.X + 1)).eval (bitEncode i).length =
      certificateSize ((bitEncode i).length + 1) := by
    simp [certificateSize, slideBound]
  rw [he]
  generalize (bitEncode i).length + 1 = N at hn
  have hrow : ∀ a ∈ plan t R O, (bitEncode a).length ≤ 2 * N + 1 + N * (2 * N + 1) := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    rw [PolyRaw.length_encode_prod]
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (length_encode_nat_le ((R _).isLt.le.trans hn))) 1) (length_encode_nats_le ?_ ?_)
    · simpa using (Finset.card_le_univ (O (j + 1))).trans (by simpa using hn)
    · intro w hw
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
      exact v.isLt.le.trans hn
  have hp := (PolyRaw.length_encode_list_le _ _ hrow).trans (Nat.mul_le_mul_right _
    (show (plan t R O).length ≤ slideBound N by
      simpa [plan] using ht.trans (by unfold slideBound; gcongr)))
  rw [PolyRaw.length_encode_prod]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (length_encode_nats_le (hdl.trans_le hn) fun k hk => (hdB k hk).trans hn)) 1) hp

/-- **GRAPH MOTION PLANNING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphMotionPlanning_mem_NP :
    graphMotionPlanningDec ∈ Cslib.Complexity.NP := by
  have cN := polyCanonical_nat
  have dN := polyDecodable_nat
  have cL := polyCanonical_list cN
  have dL := polyDecodable_list dN
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cN (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cN cN))
      (polyCanonical_prod cN (polyCanonical_prod cN (polyCanonical_prod cL cN)))))
    (polyDecodable_prod dN (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dN dN))
      (polyDecodable_prod dN (polyDecodable_prod dN (polyDecodable_prod dL dN)))))
    (polyCanonical_prod cL (polyCanonical_list (polyCanonical_prod cN cL)))
    (polyDecodable_prod dL (polyDecodable_list (polyDecodable_prod dN dL)))
    (fun x => ?_) polyRaw_check check_sound _ check_complete
  unfold graphMotionPlanningDec
  split <;> simp_all

end MetaMathlibExt.Complexity.NPComplete.GraphMotionPlanning
