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
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.GetD
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# GRAPH MOTION PLANNING belongs to NP

`MetaMathlibExt.Complexity.NPComplete.GraphMotionPlanning.graphMotionPlanning_mem_NP` proves
membership in NP. Forgetting the identity of the robot gives short routes between occupied sets
of the same size. Lifting those routes while tracking the robot bounds the length of a shortest
feasible plan. The verifier checks a trace of configurations and a rooted spanning tree using
polynomial-time operations on the canonical bitstring encoding.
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
private abbrev Marked (V : Type) [DecidableEq V] := Σ S : Finset V, {r // r ∈ S}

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

open BitstringEncoding ComplexityTheory
open Computability (decodeNat)
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

/-- A polynomial-time computation of a field from a successfully decoded input. -/
private structure Field (A B : Type) [BitstringEncoding A] [BitstringEncoding B] where
  value : A → B
  bits : Bits → Bits
  poly : IsPolyTime bits
  sound : ∀ {x a}, bitDecode x = some a → bitDecode (bits x) = some (value a)

/-- A Boolean check and its specification on successfully decoded inputs. -/
private structure Check (A : Type) [BitstringEncoding A] where
  holds : A → Prop
  bits : Bits → Bool
  poly : IsPolyTime bits
  sound : ∀ {x a}, bitDecode x = some a → (bits x = true ↔ holds a)

private theorem poly_id_bits : IsPolyTime (id : Bits → Bits) := by
  let step (_ : Unit) (b : Bool) := ((), [b])
  convert polyScan step (fun _ => []) () using 1
  funext x
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change b :: xs = b :: scan step (fun _ => []) () xs
    exact congrArg (b :: ·) ih

private def Field.input (A : Type) [BitstringEncoding A] : Field A A :=
  ⟨id, id, poly_id_bits, fun h => h⟩

private def Field.const {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (b : B) :
    Field A B :=
  ⟨fun _ => b, fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode _⟩

private def Field.left {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] (f : Field A (B × C)) : Field A B :=
  ⟨fun a => (f.value a).1, firstFrame ∘ f.bits, f.poly.comp polyFirstFrame,
    fun h => (decode_pair_fields (f.sound h)).1⟩

private def Field.right {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] (f : Field A (B × C)) : Field A C :=
  ⟨fun a => (f.value a).2, afterFrame ∘ f.bits, f.poly.comp polyAfterFrame,
    fun h => (decode_pair_fields (f.sound h)).2⟩

private theorem decode_nat_eq {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n := Option.some.inj h

private def Field.atIndex {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    [Inhabited B] (f : Field A (List B)) (j : Field A ℕ) : Field A B where
  value a := (f.value a).getD (j.value a) default
  bits x := if frameLt (j.bits x) (f.bits x) then frameAt (j.bits x) (f.bits x)
    else bitEncode (default : B)
  poly := polyIte (polyFrameLt j.poly f.poly) (polyFrameAt j.poly f.poly) (polyConst _)
  sound := by
    intro x a h
    have hf := f.sound h
    have hj := decode_nat_eq (j.sound h)
    by_cases hl : j.value a < (f.value a).length
    · have hi : decodeNat (j.bits x) < (f.value a).length := hj ▸ hl
      simpa [frameLt_decode hf, hj, hl, List.getD_eq_getElem] using frameAt_decode hf hi
    · simp [frameLt_decode hf, hj, hl]

private def Check.both {A : Type} [BitstringEncoding A] (p q : Check A) : Check A :=
  ⟨fun a => p.holds a ∧ q.holds a, fun x => p.bits x && q.bits x,
    p.poly.combine Bool.and q.poly, fun h => by simp [p.sound h, q.sound h]⟩

private def Check.either {A : Type} [BitstringEncoding A] (p q : Check A) : Check A :=
  ⟨fun a => p.holds a ∨ q.holds a, fun x => p.bits x || q.bits x,
    p.poly.combine Bool.or q.poly, fun h => by simp [p.sound h, q.sound h]⟩

private def Check.negate {A : Type} [BitstringEncoding A] (p : Check A) : Check A :=
  ⟨fun a => ¬ p.holds a, fun x => !p.bits x, polyNotB p.poly, fun h => by simp [← p.sound h]⟩

private def Check.implies {A : Type} [BitstringEncoding A] (p q : Check A) : Check A where
  holds a := p.holds a → q.holds a
  bits := (p.negate.either q).bits
  poly := (p.negate.either q).poly
  sound h := by
    classical
    refine ((p.negate.either q).sound h).trans ?_
    change (¬ p.holds _ ∨ q.holds _) ↔ (p.holds _ → q.holds _)
    tauto

private def Check.eqNat {A : Type} [BitstringEncoding A] (f g : Field A ℕ) : Check A :=
  ⟨fun a => f.value a = g.value a,
    fun x => decide (decodeNat (f.bits x) = decodeNat (g.bits x)),
    polyNatEq f.poly g.poly,
    fun h => by simp [decode_nat_eq (f.sound h), decode_nat_eq (g.sound h)]⟩

private def Check.ltNat {A : Type} [BitstringEncoding A] (f g : Field A ℕ) : Check A :=
  ⟨fun a => f.value a < g.value a,
    fun x => decide (decodeNat (f.bits x) < decodeNat (g.bits x)),
    polyNatLt f.poly g.poly,
    fun h => by simp [decode_nat_eq (f.sound h), decode_nat_eq (g.sound h)]⟩

private def Check.ltLength {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    (j : Field A ℕ) (f : Field A (List B)) : Check A :=
  ⟨fun a => j.value a < (f.value a).length, fun x => frameLt (j.bits x) (f.bits x),
    polyFrameLt j.poly f.poly,
    fun h => by simp [frameLt_decode (f.sound h), decode_nat_eq (j.sound h)]⟩

private def Check.eqLength {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    (j : Field A ℕ) (f : Field A (List B)) : Check A :=
  ⟨fun a => (f.value a).length = j.value a, fun x => frameCountEq (j.bits x) (f.bits x),
    polyFrameCountEq j.poly f.poly,
    fun h => by simp [frameCountEq_decode (f.sound h), decode_nat_eq (j.sound h)]⟩

private theorem decode_pack {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {x y : Bits} {a : A} {b : B} (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode (α := A) p, bitDecode (α := B) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [hx, hy]

private def Check.every {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    (f : Field A (List B)) (p : Check (A × B)) : Check A where
  holds a := ∀ b ∈ f.value a, p.holds (a, b)
  bits x := allF (fun y z => p.bits (delimit y ++ z)) x (f.bits x)
  poly := polyAllF (by simpa [Function.comp_def] using
    (polyPack polyFirstFrame polyAfterFrame).comp p.poly) (Field.input A).poly f.poly
  sound := by
    intro x a h
    classical
    rw [allF_decode (Q := fun b => decide (p.holds (a, b))) (f.sound h)]
    · simp
    · intro z b hb
      exact Bool.eq_iff_iff.mpr ((p.sound (decode_pack h hb)).trans decide_eq_true_iff.symm)

private def Check.someIn {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    (f : Field A (List B)) (p : Check (A × B)) : Check A where
  holds a := ∃ b ∈ f.value a, p.holds (a, b)
  bits x := anyF (fun y z => p.bits (delimit y ++ z)) x (f.bits x)
  poly := polyAnyF (by simpa [Function.comp_def] using
    (polyPack polyFirstFrame polyAfterFrame).comp p.poly) (Field.input A).poly f.poly
  sound := by
    intro x a h
    classical
    rw [anyF_decode (Q := fun b => decide (p.holds (a, b))) (f.sound h)]
    · simp
    · intro z b hb
      exact Bool.eq_iff_iff.mpr ((p.sound (decode_pack h hb)).trans decide_eq_true_iff.symm)

private def Field.thenField {A B C : Type}
    [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
    (f : Field A B) (g : Field B C) : Field A C :=
  ⟨g.value ∘ f.value, g.bits ∘ f.bits, f.poly.comp g.poly, fun h => g.sound (f.sound h)⟩

private def Field.inContext {A B C : Type}
    [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
    (f : Field A B) : Field (A × C) B :=
  ((Field.input (A × C)).left).thenField f

private def Check.iffCheck {A : Type} [BitstringEncoding A] (p q : Check A) : Check A :=
  (p.implies q).both (q.implies p)

private theorem raw_list_parts {A : Type} [BitstringEncoding A]
    {x : Bits} {as : List A} (h : bitDecode x = some as) :
    ∃ bs : List Bits, x = (bs.map delimit).flatten ∧ bs.mapM bitDecode = some as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, hm⟩

private theorem decode_raw_list {A : Type} [BitstringEncoding A]
    (bs : List Bits) :
    bitDecode (α := List A) ((bs.map delimit).flatten) = bs.mapM bitDecode := by
  change (undelimitBlocks ((bs.map delimit).flatten)).bind _ = _
  rw [undelimitBlocks_flatten_delimit]
  rfl

private theorem decode_tail {A : Type} [BitstringEncoding A]
    {x : Bits} {as : List A} (h : bitDecode x = some as) :
    bitDecode (afterFrame x) = some as.tail := by
  obtain ⟨bs, rfl, hb⟩ := raw_list_parts h
  cases bs with
  | nil =>
    simp at hb
    subst as
    rfl
  | cons b bs =>
    have hs := List.mapM_eq_some_iff_forall₂.mp hb
    cases hs with
    | cons _ hs =>
      simpa only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons,
        decode_raw_list] using List.mapM_eq_some_iff_forall₂.mpr hs

private theorem decode_snoc {A : Type} [BitstringEncoding A]
    {x y : Bits} {as : List A} {b : A} (hx : bitDecode x = some as)
    (hy : bitDecode y = some b) :
    bitDecode (x ++ delimit y) = some (as ++ [b]) := by
  obtain ⟨bs, rfl, hb⟩ := raw_list_parts hx
  have e : (bs.map delimit).flatten ++ delimit y = ((bs ++ [y]).map delimit).flatten := by
    simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [e, decode_raw_list, List.mapM_append]
  simp [hb, hy]

private def Field.tailList {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    (f : Field A (List B)) : Field A (List B) :=
  ⟨List.tail ∘ f.value, afterFrame ∘ f.bits, f.poly.comp polyAfterFrame,
    fun h => decode_tail (f.sound h)⟩

private theorem adjacent_zip_iff (xs : List ℕ) (n : ℕ) (h : xs ≠ []) :
    (∀ p ∈ xs.zip (xs.tail ++ [n]), p.1 < p.2) ↔ (xs ++ [n]).IsChain (· < ·) := by
  induction xs with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.isChain_cons]
    | cons y ys =>
      rw [List.tail_cons, List.cons_append, List.zip_cons_cons]
      simp only [List.mem_cons, forall_eq_or_imp]
      have h' := ih (by simp)
      simp only [List.tail_cons] at h'
      rw [h']
      simp [List.isChain_cons]

/-- Check that the supplied index list is a nonempty increasing enumeration of exactly the natural
numbers below its bound. -/
private def indexCheck {A : Type} [BitstringEncoding A]
    (xs : Field A (List ℕ)) (n : Field A ℕ) : Check A where
  holds a := (xs.value a).length = n.value a ∧ xs.value a ≠ [] ∧
    ((xs.value a) ++ [n.value a]).IsChain (· < ·)
  bits x := frameCountEq (n.bits x) (xs.bits x) && frameLt [] (xs.bits x) &&
    all2 (fun _ l r => decide (decodeNat l < decodeNat r)) [] (xs.bits x)
      (afterFrame (xs.bits x) ++ delimit (n.bits x))
  poly := ((polyFrameCountEq n.poly xs.poly).combine Bool.and
    (polyFrameLt (polyConst []) xs.poly)).combine Bool.and
      (polyAll2 (polyNatLt (polyAfterFrame.comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame)) (polyConst []) xs.poly
          (polyAppend (xs.poly.comp polyAfterFrame) (n.poly.comp polyDelimit)))
  sound := by
    intro x a h
    have hx := xs.sound h
    have hn := n.sound h
    rw [Bool.and_eq_true, Bool.and_eq_true, frameCountEq_decode hx, decode_nat_eq hn,
      frameLt_decode hx,
      all2_decode hx (decode_snoc (decode_tail hx) hn)
        (Q := fun l r => decide (l < r))
        (fun _ _ _ _ hl hr => by rw [decode_nat_eq hl, decode_nat_eq hr])]
    simp only [decide_eq_true_eq, List.all_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hlen, hpos⟩, _, hz⟩
      have he : xs.value a ≠ [] := by
        intro he
        rw [he] at hpos
        exact (by decide : ¬ 0 < 0) hpos
      exact ⟨hlen, he, (adjacent_zip_iff _ _ he).mp hz⟩
    · rintro ⟨hlen, hnil, hc⟩
      refine ⟨⟨hlen, ?_⟩, ?_, (adjacent_zip_iff _ _ hnil).mpr hc⟩
      · change 0 < (xs.value a).length
        cases e : xs.value a with
        | nil => exact (hnil e).elim
        | cons b bs => exact Nat.succ_pos _
      · cases e : xs.value a <;> simp_all

private theorem indices_coverage {l : List ℕ} {n : ℕ} (hlen : l.length = n)
    (hc : (l ++ [n]).IsChain (· < ·)) : ∀ j < n, j ∈ l := by
  classical
  have hp : (l ++ [n]).Pairwise (· < ·) := hc.pairwise
  rw [List.pairwise_append] at hp
  have hn : l.Nodup := hp.1.imp (fun h => Nat.ne_of_lt h)
  have hsub : l.toFinset ⊆ Finset.range n := by
    intro j hj
    exact Finset.mem_range.mpr (hp.2.2 _ (List.mem_toFinset.mp hj) _ (by simp))
  have he : l.toFinset = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub (by simp [List.toFinset_card_of_nodup hn, hlen])
  intro j hj
  exact List.mem_toFinset.mp (he ▸ Finset.mem_range.mpr hj)

private def memberNat {A : Type} [BitstringEncoding A]
    (v : Field A ℕ) (xs : Field A (List ℕ)) : Check A :=
  Check.someIn xs (Check.eqNat v.inContext (Field.input (A × ℕ)).right)

private theorem memberNat_spec {A : Type} [BitstringEncoding A]
    (v : Field A ℕ) (xs : Field A (List ℕ)) (a : A) :
    (memberNat v xs).holds a ↔ v.value a ∈ xs.value a := by
  change (∃ b ∈ xs.value a, v.value a = b) ↔ _
  simp

private def edgeCheck {A : Type} [BitstringEncoding A] (u v : Field A ℕ)
    (es : Field A (List (ℕ × ℕ))) : Check A :=
  let e := (Field.input (A × (ℕ × ℕ))).right
  let forward := (Check.eqNat u.inContext e.left).both (Check.eqNat v.inContext e.right)
  let reverse := (Check.eqNat v.inContext e.left).both (Check.eqNat u.inContext e.right)
  (Check.eqNat u v).negate.both (Check.someIn es (forward.either reverse))

private theorem edgeCheck_spec {A : Type} [BitstringEncoding A] (u v : Field A ℕ)
    (es : Field A (List (ℕ × ℕ))) (a : A) :
    (edgeCheck u v es).holds a ↔ u.value a ≠ v.value a ∧
      ((u.value a, v.value a) ∈ es.value a ∨ (v.value a, u.value a) ∈ es.value a) := by
  change (u.value a ≠ v.value a ∧ ∃ e ∈ es.value a,
    (u.value a = e.1 ∧ v.value a = e.2) ∨ (v.value a = e.1 ∧ u.value a = e.2)) ↔ _
  constructor
  · rintro ⟨hne, ⟨⟨j, k⟩, hj, he⟩⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, Or.inl hj⟩
    · exact ⟨hne, Or.inr hj⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, _, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, _, h, Or.inr ⟨rfl, rfl⟩⟩

private def Check.below {A : Type} [BitstringEncoding A]
    (ix : Field A (List ℕ)) (n : Field A ℕ) (p : Check (A × ℕ)) : Check A :=
  Check.every ix ((Check.ltNat (Field.input (A × ℕ)).right n.inContext).implies p)

private def Check.positions {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    (ix : Field A (List ℕ)) (xs : Field A (List B)) (p : Check (A × ℕ)) : Check A :=
  Check.every ix ((Check.ltLength (Field.input (A × ℕ)).right xs.inContext).implies p)

private def distinctEntries {A B : Type} [BitstringEncoding A] [BitstringEncoding B] [Inhabited B]
    (ix : Field A (List ℕ)) (xs : Field A (List B))
    (eq : Field ((A × ℕ) × ℕ) B → Field ((A × ℕ) × ℕ) B → Check ((A × ℕ) × ℕ)) :
    Check A :=
  let j := (Field.input (A × ℕ)).right
  let k := (Field.input ((A × ℕ) × ℕ)).right
  let l := xs.inContext.inContext
  Check.positions ix xs
    (Check.positions ix.inContext xs.inContext
      ((eq (l.atIndex j.inContext) (l.atIndex k)).implies (Check.eqNat j.inContext k)))

private def eqEdge {A : Type} [BitstringEncoding A]
    (u v : Field A (ℕ × ℕ)) : Check A :=
  (Check.eqNat u.left v.left).both (Check.eqNat u.right v.right)

private def orderedEdgeMem {A : Type} [BitstringEncoding A] (u v : Field A ℕ)
    (es : Field A (List (ℕ × ℕ))) : Check A :=
  let e := (Field.input (A × (ℕ × ℕ))).right
  Check.someIn es ((Check.eqNat u.inContext e.left).both (Check.eqNat v.inContext e.right))

private theorem orderedEdgeMem_spec {A : Type} [BitstringEncoding A]
    (u v : Field A ℕ) (es : Field A (List (ℕ × ℕ))) (a : A) :
    (orderedEdgeMem u v es).holds a ↔ (u.value a, v.value a) ∈ es.value a := by
  change (∃ e ∈ es.value a, u.value a = e.1 ∧ v.value a = e.2) ↔ _
  constructor
  · rintro ⟨⟨j, k⟩, hj, rfl, rfl⟩
    exact hj
  · exact fun h => ⟨_, h, rfl, rfl⟩

private def wellFormedCheck {A : Type} [BitstringEncoding A]
    (i : Field A GraphMotionPlanningInstance) (ix : Field A (List ℕ)) : Check A :=
  let n := i.left
  let es := i.right.left
  let s := i.right.right.left
  let t := i.right.right.right.left
  let W := i.right.right.right.right.left
  let K := i.right.right.right.right.right
  let ew := (Field.input (A × (ℕ × ℕ))).right
  let w := (Field.input (A × ℕ)).right
  let edgeOK := (Check.ltNat ew.left n.inContext).both
    ((Check.ltNat ew.right n.inContext).both
      ((Check.eqNat ew.left ew.right).negate.both
        (orderedEdgeMem ew.right ew.left es.inContext).negate))
  let verticesOK := (Check.ltNat s n).both ((Check.ltNat t n).both
    ((distinctEntries ix W Check.eqNat).both ((Check.every W (Check.ltNat w n.inContext)).both
      ((memberNat s W).negate.both (Check.ltNat (Field.const 0) K)))))
  (distinctEntries ix es eqEdge).both ((Check.every es edgeOK).both verticesOK)

private theorem nodup_iff_getD {A : Type} [Inhabited A] (xs : List A) :
    xs.Nodup ↔ ∀ j < xs.length, ∀ k < xs.length, xs.getD j default = xs.getD k default → j = k := by
  constructor
  · exact fun h _ hj _ hk he => (h.getD_inj hj hk).mp he
  · intro h
    rw [List.nodup_iff_injective_get]
    intro j k he
    apply Fin.ext
    exact h j j.isLt k k.isLt (by simpa [List.getD_eq_getElem, j.isLt, k.isLt] using he)

private theorem wellFormedCheck_spec {A : Type} [BitstringEncoding A]
    (i : Field A GraphMotionPlanningInstance) (ix : Field A (List ℕ)) (a : A)
    (he : ∀ j < (i.value a).2.1.length, j ∈ ix.value a)
    (hw : ∀ j < (i.value a).2.2.2.2.1.length, j ∈ ix.value a) :
    (wellFormedCheck i ix).holds a ∧ (Graph (i.value a)).Connected ↔ WellFormed (i.value a) := by
  let I := i.value a
  let es := I.2.1
  let ws := I.2.2.2.2.1
  let l := ix.value a
  have hd {B : Type} [Inhabited B] (xs : List B) (h : ∀ j < xs.length, j ∈ l) :
      (∀ j ∈ l, j < xs.length → ∀ k ∈ l, k < xs.length →
        xs.getD j default = xs.getD k default → j = k) ↔ xs.Nodup := by
    rw [nodup_iff_getD]
    exact ⟨fun h' j hj k hk => h' j (h j hj) hj k (h k hk) hk,
      fun h' j _ hj k _ hk => h' j hj k hk⟩
  simp only [wellFormedCheck, distinctEntries, eqEdge, Check.positions, Check.every,
    Check.both, Check.implies, Check.ltLength, Check.ltNat, Check.eqNat, Check.negate,
    orderedEdgeMem_spec, memberNat_spec, Field.input, Field.left, Field.right,
    Field.inContext, Field.thenField, Field.atIndex, Field.const, Function.comp_apply,
    id_eq, ← Prod.ext_iff]
  rw [hd es he, hd ws hw]
  unfold WellFormed
  tauto

private def treeCheck {A : Type} [BitstringEncoding A]
    (i : Field A GraphMotionPlanningInstance) (ix : Field A (List ℕ))
    (tree : Field A (List (ℕ × ℕ))) : Check A :=
  let j := (Field.input (A × ℕ)).right
  let par := (tree.inContext.atIndex j).left
  let rank := (tree.inContext.atIndex j).right
  Check.below ix i.left
    ((Check.eqNat j i.right.right.left.inContext).negate.implies
      ((Check.ltNat par i.left.inContext).both
        ((edgeCheck j par i.right.left.inContext).both
          (Check.ltNat (tree.inContext.atIndex par).right rank))))

private theorem graph_adj_iff {i : GraphMotionPlanningInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ (u : ℕ) ≠ v ∧
      ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff]

private theorem treeCheck_sound {A : Type} [BitstringEncoding A]
    {i : Field A GraphMotionPlanningInstance} {ix : Field A (List ℕ)}
    {tree : Field A (List (ℕ × ℕ))} {a : A} (hs : (i.value a).2.2.1 < (i.value a).1)
    (hix : ∀ j < (i.value a).1, j ∈ ix.value a)
    (h : (treeCheck i ix tree).holds a) : (Graph (i.value a)).Connected := by
  let I := i.value a
  let s : Fin I.1 := ⟨I.2.2.1, hs⟩
  let par (v : ℕ) := (tree.value a).getD v (0, 0)
  have ht (v : Fin I.1) (hv : v ≠ s) :
      ∃ w : Fin I.1, (Graph I).Adj v w ∧ (par w).2 < (par v).2 := by
    have hh := h v (hix v v.isLt) v.isLt (fun he => hv (Fin.ext he))
    obtain ⟨hp, ha, hr⟩ := hh
    exact ⟨⟨(par v).1, hp⟩, graph_adj_iff.mpr ((edgeCheck_spec _ _ _ _).mp ha), hr⟩
  have reach (v : Fin I.1) : (Graph I).Reachable v s := by
    induction hv : (par v).2 using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      by_cases he : v = s
      · subst v
        rfl
      · obtain ⟨w, hw, hlt⟩ := ht v he
        exact hw.reachable.trans (ih _ (hv ▸ hlt) _ rfl)
  have : Nonempty (Fin I.1) := ⟨s⟩
  exact SimpleGraph.Connected.mk (fun v w => (reach v).trans (reach w).symm)

private theorem treeCheck_complete {A : Type} [BitstringEncoding A]
    {i : Field A GraphMotionPlanningInstance} {ix : Field A (List ℕ)}
    {tree : Field A (List (ℕ × ℕ))} {a : A}
    (h : (Graph (i.value a)).Connected) (hs : (i.value a).2.2.1 < (i.value a).1) :
    ∃ rows : List (ℕ × ℕ), rows.length = (i.value a).1 ∧
      (∀ e ∈ rows, e.1 < (i.value a).1 ∧ e.2 ≤ (i.value a).1) ∧
      (∀ a', i.value a' = i.value a → tree.value a' = rows →
        (treeCheck i ix tree).holds a') := by
  classical
  let I := i.value a
  let G := Graph I
  let s : Fin I.1 := ⟨I.2.2.1, hs⟩
  have hpar (v : Fin I.1) : ∃ w : Fin I.1,
      v ≠ s → G.Adj v w ∧ G.dist w s < G.dist v s := by
    by_cases hv : v = s
    · exact ⟨v, fun he => (he hv).elim⟩
    obtain ⟨p, _, hp⟩ := (h.preconnected v s).exists_path_of_dist
    cases p with
    | nil => exact (hv rfl).elim
    | cons e p =>
      refine ⟨_, fun _ => ⟨e, ?_⟩⟩
      exact (G.dist_le p).trans_lt (by rw [← hp, Walk.length_cons]; omega)
  let par (v : Fin I.1) := (hpar v).choose
  let rows := List.ofFn (fun v : Fin I.1 => ((par v : ℕ), G.dist v s))
  have hrow (j : ℕ) (hj : j < I.1) :
      rows.getD j default = ((par ⟨j, hj⟩ : ℕ), G.dist ⟨j, hj⟩ s) := by
    rw [List.getD_eq_getElem _ _ (by simpa [rows] using hj)]
    exact List.getElem_ofFn _
  refine ⟨rows, by simp [rows, I], ?_, ?_⟩
  · intro e he
    have he' : e ∈ List.ofFn (fun v : Fin I.1 => ((par v : ℕ), G.dist v s)) := he
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp he'
    obtain ⟨p, hp, he⟩ := (h.preconnected v s).exists_path_of_dist
    exact ⟨(par v).isLt, by rw [← he]; simpa only [Fintype.card_fin] using hp.length_lt.le⟩
  · intro a' ha ht j _ hj hne
    change j < (i.value a').1 at hj
    change j ≠ (i.value a').2.2.1 at hne
    rw [ha] at hj hne
    let v : Fin I.1 := ⟨j, hj⟩
    obtain ⟨he, hr⟩ := (hpar v).choose_spec (fun hv => hne (congrArg Fin.val hv))
    have hrows : (tree.value a').getD j default = ((par v : ℕ), G.dist v s) :=
      ht ▸ hrow j hj
    refine ⟨?_, (edgeCheck_spec _ _ _ _).mpr ?_, ?_⟩
    · change ((tree.value a').getD j default).1 < (i.value a').1
      rw [hrows, ha]
      exact (par v).isLt
    · change j ≠ ((tree.value a').getD j default).1 ∧
        ((j, ((tree.value a').getD j default).1) ∈ (i.value a').2.1 ∨
          (((tree.value a').getD j default).1, j) ∈ (i.value a').2.1)
      rw [hrows, ha]
      exact graph_adj_iff.mp he
    · change ((tree.value a').getD ((tree.value a').getD j default).1 default).2 <
        ((tree.value a').getD j default).2
      rw [hrows, ht, hrow _ (par v).isLt]
      exact hr

private abbrev State := ℕ × List ℕ
private abbrev ConfigRecord := ℕ × List Bool × State
private abbrev Certificate := ℕ × List ℕ × List (ℕ × ℕ) × ℕ × List ConfigRecord

private def stateEqCheck {A : Type} [BitstringEncoding A] (ix : Field A (List ℕ))
    (n : Field A ℕ) (os ps : Field A (List ℕ)) : Check A :=
  let v := (Field.input (A × ℕ)).right
  Check.below ix n ((memberNat v os.inContext).iffCheck (memberNat v ps.inContext))

private theorem stateEqCheck_spec {A : Type} [BitstringEncoding A] (ix : Field A (List ℕ))
    (n : Field A ℕ) (os ps : Field A (List ℕ)) (a : A)
    (hi : ∀ v < n.value a, v ∈ ix.value a) :
    (stateEqCheck ix n os ps).holds a ↔
      ∀ v < n.value a, v ∈ os.value a ↔ v ∈ ps.value a := by
  change (∀ v ∈ ix.value a, v < n.value a →
      ((memberNat _ _).holds (a, v) → (memberNat _ _).holds (a, v)) ∧
      ((memberNat _ _).holds (a, v) → (memberNat _ _).holds (a, v))) ↔ _
  simp only [memberNat_spec, Field.inContext, Field.thenField, Field.input, Field.left, Field.right,
    Function.comp_apply, id_eq, ← iff_def]
  exact ⟨fun h v hv => h v (hi v hv) hv, fun h v _ hv => h v hv⟩

private def afterObstacleCheck {A : Type} [BitstringEncoding A] (ix : Field A (List ℕ))
    (n : Field A ℕ) (src dst : Field A State) (u v : Field A ℕ) : Check A :=
  let z := (Field.input (A × ℕ)).right
  Check.below ix n ((memberNat z dst.right.inContext).iffCheck
    ((Check.eqNat z v.inContext).either
      ((Check.eqNat z u.inContext).negate.both (memberNat z src.right.inContext))))

private theorem afterObstacleCheck_spec {A : Type} [BitstringEncoding A]
    (ix : Field A (List ℕ)) (n : Field A ℕ) (src dst : Field A State)
    (u v : Field A ℕ) (a : A) (hi : ∀ z < n.value a, z ∈ ix.value a) :
    (afterObstacleCheck ix n src dst u v).holds a ↔
      ∀ z < n.value a, z ∈ (dst.value a).2 ↔
        z = v.value a ∨ z ≠ u.value a ∧ z ∈ (src.value a).2 := by
  simp only [afterObstacleCheck, Check.below, Check.every, Check.implies, Check.ltNat,
    Check.iffCheck, Check.both, Check.either, Check.negate, Check.eqNat,
    memberNat_spec, Field.inContext, Field.thenField, Field.input, Field.left, Field.right,
    Function.comp_apply, id_eq, ← iff_def]
  exact ⟨fun h z hz => h z (hi z hz) hz, fun h z _ hz => h z hz⟩

private def slideCheck {A : Type} [BitstringEncoding A]
    (i : Field A GraphMotionPlanningInstance) (ix : Field A (List ℕ))
    (src dst : Field A State) : Check A :=
  let e := i.right.left
  let n := i.left
  let r := src.left
  let s := dst.left
  let os := src.right
  let ps := dst.right
  let u := (Field.input (A × ℕ)).right
  let v := (Field.input ((A × ℕ) × ℕ)).right
  ((edgeCheck r s e).both ((memberNat s os).negate.both (stateEqCheck ix n os ps))).either
    ((Check.eqNat s r).both (Check.someIn os (Check.someIn ps.inContext
      ((edgeCheck u.inContext v e.inContext.inContext).both
        ((memberNat v os.inContext.inContext).negate.both
          ((Check.eqNat v r.inContext.inContext).negate.both
            (afterObstacleCheck ix.inContext.inContext n.inContext.inContext
              src.inContext.inContext dst.inContext.inContext u.inContext v)))))))

private def obstacles {i : GraphMotionPlanningInstance} (os : List ℕ) : Finset (Fin i.1) :=
  Finset.univ.filter fun v => (v : ℕ) ∈ os

private theorem slideCheck_spec {A : Type} [BitstringEncoding A]
    (i : Field A GraphMotionPlanningInstance) (ix : Field A (List ℕ))
    (src dst : Field A State) (a : A)
    (hi : ∀ z < (i.value a).1, z ∈ ix.value a)
    (hr : (src.value a).1 < (i.value a).1) (hs : (dst.value a).1 < (i.value a).1)
    (ho : ∀ w ∈ (src.value a).2, w < (i.value a).1)
    (hp : ∀ w ∈ (dst.value a).2, w < (i.value a).1) :
    (slideCheck i ix src dst).holds a ↔
      Step (Graph (i.value a)) ⟨(src.value a).1, hr⟩ (obstacles (src.value a).2)
        ⟨(dst.value a).1, hs⟩ (obstacles (dst.value a).2) := by
  let I := i.value a
  let r : Fin I.1 := ⟨(src.value a).1, hr⟩
  let s : Fin I.1 := ⟨(dst.value a).1, hs⟩
  let os := (src.value a).2
  let ps := (dst.value a).2
  have hm (z : Fin I.1) (l : List ℕ) : z ∈ obstacles (i := I) l ↔ (z : ℕ) ∈ l := by
    simp [obstacles]
  have hsame := stateEqCheck_spec ix i.left src.right dst.right a hi
  have hafter (u v : ℕ) :=
    afterObstacleCheck_spec ix.inContext.inContext i.left.inContext.inContext
      src.inContext.inContext dst.inContext.inContext (Field.input (A × ℕ)).right.inContext
      (Field.input ((A × ℕ) × ℕ)).right ((a, u), v) (fun z hz => hi z hz)
  simp only [slideCheck, Check.either, Check.both, Check.negate, Check.someIn, Check.eqNat,
    edgeCheck_spec, memberNat_spec, hsame, hafter]
  change ((r.val ≠ s.val ∧ ((r.val, s.val) ∈ I.2.1 ∨ (s.val, r.val) ∈ I.2.1)) ∧
    s.val ∉ os ∧ (∀ z < I.1, z ∈ os ↔ z ∈ ps)) ∨
    (s.val = r.val ∧ ∃ u ∈ os, ∃ v ∈ ps,
      (u ≠ v ∧ ((u, v) ∈ I.2.1 ∨ (v, u) ∈ I.2.1)) ∧ v ∉ os ∧ v ≠ r.val ∧
      ∀ z < I.1, z ∈ ps ↔ z = v ∨ z ≠ u ∧ z ∈ os) ↔
    Step (Graph I) r (obstacles os) s (obstacles ps)
  constructor
  · rintro (⟨he, hfree, heq⟩ | ⟨heq, u, hu, v, hv, he, hfree, hneq, hset⟩)
    · exact Or.inl ⟨graph_adj_iff.mpr he, fun h => hfree ((hm s os).mp h),
        Finset.ext fun z => (hm z ps).trans ((heq z z.isLt).symm.trans (hm z os).symm)⟩
    · let U : Fin I.1 := ⟨u, ho u hu⟩
      let V' : Fin I.1 := ⟨v, hp v hv⟩
      refine Or.inr ⟨Fin.ext heq, U, (hm U os).mpr hu, V', graph_adj_iff.mpr he,
        fun h => hfree ((hm V' os).mp h), fun e => hneq (congrArg Fin.val e), ?_⟩
      ext z
      rw [Finset.mem_insert, Finset.mem_erase, hm, hm, hset z z.isLt]
      have hV : (z : ℕ) = v ↔ z = V' := (Fin.ext_iff (a := z) (b := V')).symm
      have hU : (z : ℕ) = u ↔ z = U := (Fin.ext_iff (a := z) (b := U)).symm
      exact or_congr hV (and_congr (not_congr hU) Iff.rfl)
  · rintro (⟨he, hfree, heq⟩ | ⟨heq, u, hu, v, he, hfree, hneq, hset⟩)
    · refine Or.inl ⟨graph_adj_iff.mp he, fun h => hfree ((hm s os).mpr h), ?_⟩
      intro z hz
      have hmem := Finset.ext_iff.mp heq (⟨z, hz⟩ : Fin I.1)
      simpa only [hm] using hmem.symm
    · refine Or.inr ⟨congrArg Fin.val heq, u, (hm u os).mp hu, v, ?_,
        graph_adj_iff.mp he, fun h => hfree ((hm v os).mpr h), fun e => hneq (Fin.ext e), ?_⟩
      · apply (hm v ps).mp
        rw [hset]
        exact Finset.mem_insert_self _ _
      · intro z hz
        have hmem := Finset.ext_iff.mp hset (⟨z, hz⟩ : Fin I.1)
        rw [Finset.mem_insert, Finset.mem_erase, hm, hm] at hmem
        exact hmem.trans (or_congr Fin.ext_iff (and_congr (not_congr Fin.ext_iff) Iff.rfl))

private def vertexStateCheck {A : Type} [BitstringEncoding A]
    (n : Field A ℕ) (st : Field A State) : Check A :=
  (Check.ltNat st.left n).both
    (Check.every st.right (Check.ltNat (Field.input (A × ℕ)).right n.inContext))

private def traceCheck {A : Type} [BitstringEncoding A]
    (i : Field A GraphMotionPlanningInstance) (ix : Field A (List ℕ))
    (τ : Field A ℕ) (tr : Field A (List ConfigRecord)) : Check A :=
  let zero : Field A ℕ := Field.const 0
  let start := (tr.atIndex zero).right.right
  let goal := (tr.atIndex τ).right.right
  let j := (Field.input (A × ℕ)).right
  let cur := tr.inContext.atIndex j
  let prev := tr.inContext.atIndex cur.left
  let transition := ((Check.eqNat j (Field.const 0)).negate).implies
    ((Check.eqLength j cur.right.left).both
      ((Check.eqLength cur.left cur.right.left.tailList).both
        (slideCheck i.inContext ix.inContext prev.right.right cur.right.right)))
  let rows := Check.positions ix tr ((vertexStateCheck i.left.inContext cur.right.right).both
    transition)
  ((Check.ltNat i.right.right.right.right.right τ).negate).both
    ((Check.eqLength τ tr.tailList).both ((Check.ltLength zero tr).both
      ((Check.eqNat start.left i.right.right.left).both
        ((stateEqCheck ix i.left start.right i.right.right.right.right.left).both
          ((Check.eqNat goal.left i.right.right.right.left).both rows)))))

private theorem traceCheck_sound {A : Type} [BitstringEncoding A]
    {i : Field A GraphMotionPlanningInstance} {ix : Field A (List ℕ)}
    {τ : Field A ℕ} {tr : Field A (List ConfigRecord)} {a : A}
    (hn : ∀ j < (i.value a).1, j ∈ ix.value a)
    (hc : ∀ j < (tr.value a).length, j ∈ ix.value a)
    (h : (traceCheck i ix τ tr).holds a) : GraphMotionPlanningFeasible (i.value a) := by
  let I := i.value a
  let t := τ.value a
  let l := tr.value a
  let state (j : ℕ) := (l.getD j default).2.2
  obtain ⟨htK, hlen, hne, hstart, hobs, hgoal, hrows⟩ := h
  have hlen' : l.length = t + 1 := by
    change 0 < l.length at hne
    change l.tail.length = t at hlen
    rw [List.length_tail] at hlen
    omega
  have hvalid (j : ℕ) (hj : j < l.length) :
      (state j).1 < I.1 ∧ ∀ w ∈ (state j).2, w < I.1 :=
    (hrows j (hc j hj) hj).1
  let R (j : ℕ) : Fin I.1 := if hj : j < l.length then ⟨(state j).1, (hvalid j hj).1⟩
    else ⟨(state 0).1, (hvalid 0 (by omega)).1⟩
  let O (j : ℕ) : Finset (Fin I.1) := obstacles (state j).2
  have hR {j : ℕ} (hj : j < l.length) : R j = ⟨(state j).1, (hvalid j hj).1⟩ :=
    dite_eq_left hj
  change ¬ I.2.2.2.2.2 < t at htK
  refine ⟨t, Nat.le_of_not_gt htK, R, O, ?_, ?_, ?_, ?_⟩
  · rw [hR (by omega)]
    exact hstart
  · ext z
    have hh := (stateEqCheck_spec _ _ _ _ _ hn).mp hobs z z.isLt
    change (z : ℕ) ∈ (state 0).2 ↔ (z : ℕ) ∈ I.2.2.2.2.1 at hh
    simpa only [O, obstacles, Finset.mem_filter, Finset.mem_univ, true_and] using hh
  · rw [hR (by omega)]
    exact hgoal
  · intro j hj
    change j < t at hj
    have hj' : j + 1 < l.length := by omega
    let entry := l.getD (j + 1) default
    have hj0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
    obtain ⟨hcur, hprev, hslide⟩ := (hrows (j + 1) (hc _ hj') hj').2 hj0
    change entry.2.1.length = j + 1 at hcur
    change entry.2.1.tail.length = entry.1 at hprev
    rw [List.length_tail, hcur] at hprev
    have hindex : entry.1 = j := by omega
    have hp : entry.1 < l.length := by omega
    have hh := (slideCheck_spec _ _ _ _ (a, j + 1) (fun z hz => hn z hz)
      (hvalid entry.1 hp).1 (hvalid (j + 1) hj').1
      (hvalid entry.1 hp).2 (hvalid (j + 1) hj').2).mp hslide
    change Step (Graph I) ⟨(state entry.1).1, (hvalid entry.1 hp).1⟩ (O entry.1)
      ⟨(state (j + 1)).1, (hvalid (j + 1) hj').1⟩ (O (j + 1)) at hh
    rw [← hR hp, ← hR hj', hindex] at hh
    exact hh

private noncomputable def makeTrace {n : ℕ} (t : ℕ) (R : ℕ → Fin n) (O : ℕ → Finset (Fin n)) :
    List ConfigRecord :=
  List.ofFn fun j : Fin (t + 1) =>
    ((j : ℕ) - 1, List.replicate (j : ℕ) false, (R j : ℕ), (O j).toList.map Fin.val)

private theorem get_makeTrace {n t : ℕ} (R : ℕ → Fin n) (O : ℕ → Finset (Fin n))
    {j : ℕ} (hj : j ≤ t) :
    (makeTrace t R O).getD j default =
      (j - 1, List.replicate j false, (R j : ℕ), (O j).toList.map Fin.val) := by
  have h : j < (makeTrace t R O).length := by simp [makeTrace]; omega
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_ofFn _

private theorem obstacles_toList {i : GraphMotionPlanningInstance} (O : Finset (Fin i.1)) :
    obstacles (i := i) (O.toList.map Fin.val) = O := by
  ext v
  simp only [obstacles, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
    Finset.mem_toList]
  exact ⟨fun ⟨w, hw, he⟩ => Fin.ext he ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩

private theorem traceCheck_complete {A : Type} [BitstringEncoding A]
    {i : Field A GraphMotionPlanningInstance} {ix : Field A (List ℕ)}
    {τ : Field A ℕ} {tr : Field A (List ConfigRecord)} {a : A}
    (hi : ∀ j < (i.value a).1, j ∈ ix.value a)
    (R : ℕ → Fin (i.value a).1) (O : ℕ → Finset (Fin (i.value a).1))
    (htr : tr.value a = makeTrace (τ.value a) R O)
    (hk : τ.value a ≤ (i.value a).2.2.2.2.2)
    (hs : (R 0 : ℕ) = (i.value a).2.2.1)
    (ho : O 0 = obstacles (i.value a).2.2.2.2.1)
    (hg : (R (τ.value a) : ℕ) = (i.value a).2.2.2.1)
    (hstep : ∀ j < τ.value a, Step (Graph (i.value a)) (R j) (O j) (R (j + 1)) (O (j + 1))) :
    (traceCheck i ix τ tr).holds a := by
  let I := i.value a
  let t := τ.value a
  let l := tr.value a
  have hl : l.length = t + 1 := by simp [l, t, htr, makeTrace]
  have hget (j : ℕ) (hj : j ≤ t) : l.getD j default =
      (j - 1, List.replicate j false, (R j : ℕ), (O j).toList.map Fin.val) :=
    by change (tr.value a).getD j default = _; rw [htr]; exact get_makeTrace R O hj
  have hvalid (j : ℕ) (hj : j ≤ t) : (l.getD j default).2.2.1 < I.1 ∧
      ∀ w ∈ (l.getD j default).2.2.2, w < I.1 := by
    rw [hget j hj]
    refine ⟨(R j).isLt, ?_⟩
    intro w hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact v.isLt
  refine ⟨Nat.not_lt_of_ge hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change l.tail.length = t
    simp [hl]
  · change 0 < l.length
    omega
  · change (l.getD 0 default).2.2.1 = I.2.2.1
    rwa [hget 0 (Nat.zero_le _)]
  · apply (stateEqCheck_spec _ _ _ _ _ hi).mpr
    intro v hv
    change v ∈ (l.getD 0 default).2.2.2 ↔ v ∈ I.2.2.2.2.1
    rw [hget 0 (Nat.zero_le _)]
    let z : Fin I.1 := ⟨v, hv⟩
    have he := Finset.ext_iff.mp ((obstacles_toList (i := I) (O 0)).trans ho) z
    simpa only [obstacles, Finset.mem_filter, Finset.mem_univ, true_and] using he
  · change (l.getD t default).2.2.1 = I.2.2.2.1
    rwa [hget t le_rfl]
  · intro j _ hj
    have hjt : j ≤ t := by change j < l.length at hj; omega
    refine ⟨hvalid j hjt, fun hne => ?_⟩
    let entry := l.getD j default
    have hjpos : 0 < j := Nat.pos_of_ne_zero hne
    have hp : entry.1 = j - 1 := by change (l.getD j default).1 = _; rw [hget j hjt]
    have hc : entry.2.1 = List.replicate j false := by
      change (l.getD j default).2.1 = _
      rw [hget j hjt]
    refine ⟨?_, ?_, ?_⟩
    · change entry.2.1.length = j
      simp [hc]
    · change entry.2.1.tail.length = entry.1
      simp [hc, hp]
    · have hpt : entry.1 ≤ t := by omega
      let cur := tr.inContext.atIndex (Field.input (A × ℕ)).right
      let prev := tr.inContext.atIndex cur.left
      apply (slideCheck_spec i.inContext ix.inContext prev.right.right cur.right.right (a, j)
        (fun v hv => hi v hv) (hvalid entry.1 hpt).1 (hvalid j hjt).1
        (hvalid entry.1 hpt).2 (hvalid j hjt).2).mpr
      have e : entry.1 + 1 = j := by omega
      have hs' := hstep entry.1 (by omega)
      rw [e] at hs'
      change Step (Graph I) ⟨(l.getD entry.1 default).2.2.1, (hvalid entry.1 hpt).1⟩
        (obstacles (l.getD entry.1 default).2.2.2)
        ⟨(l.getD j default).2.2.1, (hvalid j hjt).1⟩ (obstacles (l.getD j default).2.2.2)
      have hrobot (k : ℕ) (hk : k ≤ t) :
          (⟨(l.getD k default).2.2.1, (hvalid k hk).1⟩ : Fin I.1) = R k :=
        Fin.ext (congrArg (fun row : ConfigRecord => row.2.2.1) (hget k hk))
      have hobstacles (k : ℕ) (hk : k ≤ t) :
          obstacles (i := I) (l.getD k default).2.2.2 = O k := by
        rw [hget k hk]
        exact obstacles_toList (O k)
      rw [hrobot entry.1 hpt, hrobot j hjt, hobstacles entry.1 hpt, hobstacles j hjt]
      exact hs'

private abbrev VerifierInput := GraphMotionPlanningInstance × Certificate

private def instanceField : Field VerifierInput GraphMotionPlanningInstance :=
  (Field.input VerifierInput).left

private def certificateField : Field VerifierInput Certificate :=
  (Field.input VerifierInput).right

private def certificateCheck : Check VerifierInput :=
  let i := instanceField
  let cert := certificateField
  let L := cert.left
  let ix := cert.right.left
  let tree := cert.right.right.left
  let τ := cert.right.right.right.left
  let tr := cert.right.right.right.right
  (indexCheck ix L).both
    ((Check.ltNat L i.left).negate.both
      ((Check.ltLength L i.right.left).negate.both
        ((Check.ltLength L i.right.right.right.right.left).negate.both
          ((Check.ltLength L tr).negate.both
            ((wellFormedCheck i ix).both ((treeCheck i ix tree).both (traceCheck i ix τ tr)))))))

private theorem certificateCheck_sound {i : GraphMotionPlanningInstance} {c : Certificate}
    (h : certificateCheck.holds (i, c)) : WellFormed i ∧ GraphMotionPlanningFeasible i := by
  obtain ⟨⟨hl, _, hchain⟩, hn, he, hw, hc, hwell, htree, htrace⟩ := h
  have hi := indices_coverage hl hchain
  have hnv : ∀ j < i.1, j ∈ c.2.1 :=
    fun j hj => hi j (hj.trans_le (Nat.le_of_not_gt hn))
  have hev : ∀ j < i.2.1.length, j ∈ c.2.1 :=
    fun j hj => hi j (hj.trans_le (Nat.le_of_not_gt he))
  have hwv : ∀ j < i.2.2.2.2.1.length, j ∈ c.2.1 :=
    fun j hj => hi j (hj.trans_le (Nat.le_of_not_gt hw))
  have hcv : ∀ j < c.2.2.2.2.length, j ∈ c.2.1 :=
    fun j hj => hi j (hj.trans_le (Nat.le_of_not_gt hc))
  have hs := hwell.2.2.1
  have hg := treeCheck_sound (ix := certificateField.right.left) hs hnv htree
  exact ⟨(wellFormedCheck_spec _ _ _ hev hwv).mp ⟨hwell, hg⟩,
    traceCheck_sound (ix := certificateField.right.left) hnv hcv htrace⟩

private theorem polyDecodable_instance : PolyDecodable GraphMotionPlanningInstance :=
  polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))))

private theorem polyDecodable_certificate : PolyDecodable Certificate :=
  polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        (polyDecodable_prod polyDecodable_nat
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat
            (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
              (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))))))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := GraphMotionPlanningInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && certificateCheck.bits (delimit q.1 ++ q.2)

private theorem verify_poly : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  let x := unframeBits ∘ firstFrame
  let w := unframeBits ∘ afterFrame
  have hx : IsPolyTime x := polyFirstFrame.comp hu
  have hw : IsPolyTime w := polyAfterFrame.comp hu
  have hp := ((polyDecodable_instance _ hx).combine Bool.and
    (polyDecodable_certificate _ hw)).combine Bool.and
      ((polyPack hx hw).comp certificateCheck.poly)
  refine polyEncoded (hp.comp isPolyTime_singleton) (fun q => ?_)
  rcases q with ⟨a, b⟩
  change [_] = [verify (a, b)]
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  rw [he]
  simp [verify, x, w, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

private theorem verify_sound {x w : Bits} (h : verify (x, w) = true) :
    graphMotionPlanningDec x = true := by
  unfold verify at h
  cases hx : bitDecode (α := GraphMotionPlanningInstance) x with
  | none => simp [hx] at h
  | some i =>
    cases hw : bitDecode (α := Certificate) w with
    | none => simp [hw] at h
    | some c =>
      have hb : certificateCheck.bits (delimit x ++ w) = true := by simpa [hx, hw] using h
      have hs := certificateCheck_sound ((certificateCheck.sound (decode_pack hx hw)).mp hb)
      simp [graphMotionPlanningDec, hx, hs]

private theorem verify_complete {x : Bits} {i : GraphMotionPlanningInstance} {c : Certificate}
    (hx : bitDecode x = some i) (h : certificateCheck.holds (i, c)) :
    verify (x, bitEncode c) = true := by
  have hb := (certificateCheck.sound (decode_pack hx (bitDecode_bitEncode c))).mpr h
  simp [verify, hx, hb]

private theorem vertex_count_bound {i : GraphMotionPlanningInstance} (h : (Graph i).Connected) :
    i.1 ≤ 2 * i.2.1.length + 1 := by
  let ends := i.2.1.flatMap fun e => [e.1, e.2]
  have hends : ends.length = 2 * i.2.1.length := by
    change (i.2.1.flatMap fun e => [e.1, e.2]).length = _
    induction i.2.1 with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      omega
  have hsub : Finset.range i.1 ⊆ insert 0 ends.toFinset := by
    intro j hj
    by_cases hj0 : j = 0
    · exact Finset.mem_insert.mpr (Or.inl hj0)
    have hjn := Finset.mem_range.mp hj
    let u : Fin i.1 := ⟨j, hjn⟩
    let z : Fin i.1 := ⟨0, by omega⟩
    have hne : u ≠ z := fun he => hj0 (congrArg Fin.val he)
    have firstEdge {u v : Fin i.1} (p : (Graph i).Walk u v) (hne : u ≠ v) :
        ∃ w, (Graph i).Adj u w := by
      cases p with
      | nil => exact (hne rfl).elim
      | cons he _ => exact ⟨_, he⟩
    obtain ⟨p⟩ := h.preconnected u z
    obtain ⟨w, he⟩ := firstEdge p hne
    apply Finset.mem_insert_of_mem
    apply List.mem_toFinset.mpr
    rcases (graph_adj_iff.mp he).2 with h₁ | h₂
    · exact List.mem_flatMap.mpr ⟨_, h₁, by simp [u]⟩
    · exact List.mem_flatMap.mpr ⟨_, h₂, by simp [u]⟩
  calc
    i.1 = (Finset.range i.1).card := (Finset.card_range _).symm
    _ ≤ (insert 0 ends.toFinset).card := Finset.card_le_card hsub
    _ ≤ 2 * i.2.1.length + 1 := by
      have hl := (Finset.card_insert_le 0 ends.toFinset).trans
        (Nat.add_le_add_right (List.toFinset_card_le ends) 1)
      exact hl.trans_eq (congrArg (· + 1) hends)

private theorem list_lengths_of_decode {x : Bits} {i : GraphMotionPlanningInstance}
    (h : bitDecode x = some i) : i.2.1.length ≤ x.length ∧ i.2.2.2.2.1.length ≤ x.length := by
  obtain ⟨n, es, s, t, ws, k⟩ := i
  have h₁ := (decode_pair_fields h).2
  have h₂ := (decode_pair_fields h₁).2
  have h₃ := (decode_pair_fields h₂).2
  have h₄ := (decode_pair_fields h₃).2
  have hl y : (afterFrame y).length ≤ y.length := length_afterFrame_le y
  exact ⟨(decoded_fst_list_length_le h₁).trans (hl _),
    (decoded_fst_list_length_le h₄).trans ((hl _).trans ((hl _).trans ((hl _).trans (hl _))))⟩

private def indexLimit {R : Type} [Semiring R] (m : R) : R :=
  let n := 2 * m + 1
  n + slideBound n + 1 + m + m

private def pairSize {R : Type} [Semiring R] (a b : R) : R := 2 * a + b + 1

private def listSize {R : Type} [Semiring R] (n a : R) : R := n * (2 * a + 1)

private def certificateSize {R : Type} [Semiring R] (m : R) : R :=
  let st := pairSize m (listSize m m)
  let row := pairSize m (pairSize (listSize m 1) st)
  pairSize m (pairSize (listSize m m) (pairSize (listSize m (pairSize m m))
    (pairSize m (listSize m row))))

private theorem encode_nat_le (n : ℕ) : (bitEncode n).length ≤ n := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem encode_pair_le {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {a : A} {b : B} {m n : ℕ} (ha : (bitEncode a).length ≤ m) (hb : (bitEncode b).length ≤ n) :
    (bitEncode (a, b)).length ≤ pairSize m n := by
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
  rw [List.length_append, length_delimit, pairSize]
  omega

private theorem encode_list_le {A : Type} [BitstringEncoding A]
    {xs : List A} {n m : ℕ} (hl : xs.length ≤ n)
    (hx : ∀ a ∈ xs, (bitEncode a).length ≤ m) : (bitEncode xs).length ≤ listSize n m := by
  refine (Nat.mul_le_mul_right (2 * m + 1) hl).trans' ?_
  change (bitEncode xs).length ≤ xs.length * (2 * m + 1)
  clear hl
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := hx a (by simp)
    have hs := ih (fun b hb => hx b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ (xs.length + 1) * (2 * m + 1)
    rw [List.length_append, length_delimit, Nat.add_mul, Nat.one_mul]
    omega

private theorem trace_size {n t M : ℕ} (R : ℕ → Fin n) (O : ℕ → Finset (Fin n))
    (hn : n ≤ M) (ht : t + 1 ≤ M) :
    (bitEncode (makeTrace t R O)).length ≤
      listSize M (pairSize M (pairSize (listSize M 1) (pairSize M (listSize M M)))) := by
  apply encode_list_le (by simpa [makeTrace] using ht)
  intro row hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  have hj : (j : ℕ) ≤ M := j.isLt.le.trans ht
  apply encode_pair_le ((encode_nat_le _).trans (by omega))
  apply encode_pair_le
  · apply encode_list_le (by simpa using hj)
    intro b _
    exact le_rfl
  · apply encode_pair_le ((encode_nat_le _).trans ((R j).isLt.le.trans hn))
    apply encode_list_le
    · have hcard := (Finset.card_le_univ (O j)).trans (by simpa using hn)
      simpa using hcard
    · intro w hw
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
      exact (encode_nat_le _).trans (v.isLt.le.trans hn)

private theorem slideBound_mono {n m : ℕ} (h : n ≤ m) : slideBound n ≤ slideBound m := by
  unfold slideBound
  gcongr

private theorem bounded_certificate {x : Bits} {i : GraphMotionPlanningInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : GraphMotionPlanningFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ certificateSize (indexLimit x.length) ∧
      certificateCheck.holds (i, c) := by
  obtain ⟨t, ht, ht', R, O, hR, hO, hgoal, hstep⟩ := short_feasible hw hf
  have hn : i.1 ≤ 2 * x.length + 1 :=
    (vertex_count_bound hw.2.1).trans (by have := (list_lengths_of_decode hx).1; omega)
  have htm := ht'.trans (slideBound_mono hn)
  have hs := hw.2.2.1
  let M := indexLimit x.length
  let T := makeTrace t R O
  have hM : i.1 ≤ M ∧ t + 1 ≤ M ∧ x.length ≤ M := by
    dsimp [M, indexLimit]
    omega
  obtain ⟨tree, htreeLen, htreeB, htree⟩ := treeCheck_complete (i := instanceField)
    (ix := certificateField.right.left) (tree := certificateField.right.right.left)
    (a := (i, (M, [], [], t, T))) hw.2.1 hs
  let c : Certificate := (M, List.range M, tree, t, T)
  refine ⟨c, ?_, ?_⟩
  · change (bitEncode (M, List.range M, tree, t, T)).length ≤ certificateSize M
    apply encode_pair_le (encode_nat_le M)
    apply encode_pair_le
    · apply encode_list_le (by simp)
      intro j hj
      exact (encode_nat_le _).trans (List.mem_range.mp hj).le
    · apply encode_pair_le
      · apply encode_list_le (htreeLen.trans_le hM.1)
        intro e he
        obtain ⟨ha, hb⟩ := htreeB e he
        exact encode_pair_le ((encode_nat_le _).trans (ha.le.trans hM.1))
          ((encode_nat_le _).trans (hb.trans hM.1))
      · exact encode_pair_le ((encode_nat_le _).trans (Nat.le_of_succ_le hM.2.1))
          (trace_size R O hM.1 hM.2.1)
  · have hix {j : ℕ} (hj : j < i.1) : j ∈ List.range M :=
      List.mem_range.mpr (hj.trans_le hM.1)
    have hes (j : ℕ) (hj : j < i.2.1.length) : j ∈ List.range M :=
      List.mem_range.mpr (hj.trans_le ((list_lengths_of_decode hx).1.trans hM.2.2))
    have hws (j : ℕ) (hj : j < i.2.2.2.2.1.length) : j ∈ List.range M :=
      List.mem_range.mpr (hj.trans_le ((list_lengths_of_decode hx).2.trans hM.2.2))
    refine ⟨⟨List.length_range, ?_, ?_⟩, Nat.not_lt_of_ge hM.1, ?_, ?_, ?_,
      (wellFormedCheck_spec _ _ _ hes hws).mpr hw |>.1, htree (i, c) rfl rfl, ?_⟩
    · have h0 : 0 ∈ List.range M := hix (Nat.zero_lt_of_lt hs)
      intro he
      change List.range M = [] at he
      rw [he] at h0
      exact List.not_mem_nil h0
    · change (List.range M ++ [M]).IsChain (· < ·)
      rw [← List.range_succ, List.isChain_iff_getElem]
      intro j hj
      simp
    · exact Nat.not_lt_of_ge ((list_lengths_of_decode hx).1.trans hM.2.2)
    · exact Nat.not_lt_of_ge ((list_lengths_of_decode hx).2.trans hM.2.2)
    · change ¬ M < T.length
      exact Nat.not_lt_of_ge (by simpa [T, makeTrace] using hM.2.1)
    · exact traceCheck_complete (fun _ hj => hix hj) R O rfl ht hR hO hgoal hstep

private theorem certificate_polynomial_eval (m : ℕ) :
    (certificateSize (indexLimit Polynomial.X) : Polynomial ℕ).eval m =
      certificateSize (indexLimit m) := by
  simp [certificateSize, pairSize, listSize, indexLimit, slideBound]

end Helpers

/-- **GRAPH MOTION PLANNING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphMotionPlanning_mem_NP :
    graphMotionPlanningDec ∈ Cslib.Complexity.NP := by
  refine ⟨certificateSize (indexLimit Polynomial.X), verify, verify_poly, fun x => ?_⟩
  constructor
  · intro h
    cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphMotionPlanningInstance) x with
    | none => simp [graphMotionPlanningDec, hx] at h
    | some i =>
      have hi : WellFormed i ∧ GraphMotionPlanningFeasible i := by
        simpa [graphMotionPlanningDec, hx] using h
      obtain ⟨c, hc, hv⟩ := bounded_certificate hx hi.1 hi.2
      exact ⟨MetaMathlibExt.BitstringEncoding.bitEncode c,
        (certificate_polynomial_eval x.length).symm ▸ hc, verify_complete hx hv⟩
  · rintro ⟨w, _, hw⟩
    exact verify_sound hw

end MetaMathlibExt.Complexity.NPComplete.GraphMotionPlanning
