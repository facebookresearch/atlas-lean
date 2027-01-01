/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.BoundaryWords

/-! # Grouping a six-piece boundary into three colored arcs -/

namespace PlanarQueueNumber

open SimpleGraph

private theorem refine_once {V : Type*} {ok : List V → Prop}
    (split : ∀ a b l, ok (a::b::l) → ok [a] ∧ ok (b::l)) (P : List (List V))
    (good : ∀ p ∈ P, p ≠ [] ∧ ok p) (more : P.length < P.flatten.length) :
    ∃ R : List (List V), R.flatten = P.flatten ∧ R.length = P.length+1 ∧ ∀ p ∈ R, p ≠ [] ∧ ok p :=
      by
  induction P with
  | nil => simp at more
  | cons p ps ih =>
    obtain ⟨hn,hp⟩ := good p List.mem_cons_self
    have tailgood (w) (hw : w ∈ ps) := good w (List.mem_cons_of_mem _ hw)
    match p with
    | [] => exact (hn rfl).elim
    | [a] =>
      have hlen : ps.length < ps.flatten.length := by simpa [List.flatten_cons] using more
      obtain ⟨R,hf,hl,ho⟩ := ih tailgood hlen
      refine ⟨[a]::R,by simp [hf],by simp [hl],?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨hn,hp⟩
      · exact ho _ h
    | a::b::l =>
      obtain ⟨h₁,h₂⟩ := split a b l hp
      refine ⟨[a]::(b::l)::ps,by simp,by simp,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨by simp,h₁⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨by simp,h₂⟩
      · exact tailgood _ hz

private theorem at_least_three {V : Type*} {ok : List V → Prop}
    (split : ∀ a b l, ok (a::b::l) → ok [a] ∧ ok (b::l)) {w : List V}
    (hp : Packed ok 6 w) (hthree : 3 ≤ w.length) :
    ∃ P : List (List V), P.flatten = w ∧ 3 ≤ P.length ∧ P.length ≤ 6 ∧ ∀ p ∈ P, p ≠ [] ∧ ok p := by
  suffices aux : ∀ n (P : List (List V)), 3-P.length = n → P.flatten = w → P.length ≤ 6 →
      (∀ p ∈ P, p ≠ [] ∧ ok p) → ∃ R : List (List V), R.flatten = w ∧ 3 ≤ R.length ∧ R.length ≤ 6 ∧
        ∀ p ∈ R, p ≠ [] ∧ ok p by
    obtain ⟨P,he,hl,ho⟩ := hp; exact aux _ P rfl he hl ho
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P he hw hl ho
    by_cases enough : 3 ≤ P.length
    · exact ⟨P,hw,enough,hl,ho⟩
    obtain ⟨R,hr,hrlen,hoks⟩ := refine_once split P ho (by rw [hw]; omega)
    exact ih _ (show 3-R.length < n by omega) R rfl (hr.trans hw) (by omega) hoks

/-- **Grouping six pieces into three arcs.** A cyclic boundary word of length at least three and
at most six allowed pieces can be split into three nonempty consecutive arcs with at most two
pieces each, even when the original packing has only one or two pieces. A permitted piece of
length at least two must allow splitting off its head. -/
public theorem three_arcs_of_six {V : Type*} {ok : List V → Prop}
    (split : ∀ a b l, ok (a::b::l) → ok [a] ∧ ok (b::l)) {w : List V}
    (hp : Packed ok 6 w) (hthree : 3 ≤ w.length) :
    ∃ R : Fin 3 → List V, w = R 0 ++ R 1 ++ R 2 ∧ ∀ i, R i ≠ [] ∧ Packed ok 2 (R i) := by
  obtain ⟨P,hp,hlo,hhi,ho⟩ := at_least_three split hp hthree
  let n := min 2 (P.length-2)
  let m := min 2 (P.length-n-1)
  let parts : Fin 3 → List (List V) := ![P.take n,(P.drop n).take m,(P.drop n).drop m]
  have length (i : Fin 3) : 0 < (parts i).length ∧ (parts i).length ≤ 2 := by
    fin_cases i <;> simp [parts,n,m] <;> omega
  have sub (i : Fin 3) : parts i ⊆ P := by
    fin_cases i
    · exact (List.take_prefix ..).subset
    · exact fun _ h => (List.drop_suffix n P).subset ((List.take_prefix m _).subset h)
    · exact fun _ h => (List.drop_suffix n P).subset ((List.drop_suffix m _).subset h)
  refine ⟨fun i => (parts i).flatten,?_,fun i => ⟨?_,?_⟩⟩
  · rw [← hp,← List.flatten_append,← List.flatten_append]
    congr 1
    change P = P.take n ++ (P.drop n).take m ++ (P.drop n).drop m
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · apply List.flatten_ne_nil_iff.mpr
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil (parts i) (List.ne_nil_of_length_pos (length i).1)
    exact ⟨a,ha,(ho a (sub i ha)).1⟩
  · exact ⟨parts i,rfl,(length i).2,fun a ha => ho a (sub i ha)⟩

-- In a tripod child, the cyclic boundary word, without its repeated endpoint, consists of the
-- first open leg, the parent arc, and the reversed second open leg, all without overlap at
-- contacts.
public theorem child_boundary_word {V : Type*} {G : SimpleGraph V} {s t : Fin 3 → V}
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (Q : ∀ i, G.Walk (t i) (s i))
    (h : ∀ i : Fin 3, G.Adj (t i) (t (i+1))) (i : Fin 3) :
    (Geometry.Faces.childWalk P Q h i).support.dropLast =
      (Q i).support.dropLast ++ ((P i).support ++ (Q (i+1)).support.dropLast.reverse) := by
  rw [Geometry.Faces.childWalk,Walk.append_concat,Walk.append_concat,Walk.support_concat]
  simp only [List.dropLast_append_cons,List.dropLast_singleton,List.append_nil]
  rw [Walk.support_append_eq_support_dropLast_append,Walk.support_append,Walk.support_reverse,
    List.tail_reverse]

/-- **Six pieces on a child boundary.** The child boundary uses at most six vertical pieces when
the parent arc between its two contacts is a suffix of a two-piece arc followed by a prefix of the
next two-piece arc. -/
public theorem child_six_pieces {V : Type*} {G : SimpleGraph V} {s t : Fin 3 → V} {r : V}
    (T : BFSParents G r)
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (Q : ∀ i, G.Walk (t i) (s i))
    (h : ∀ i : Fin 3, G.Adj (t i) (t (i+1))) (i : Fin 3) (hQ : ∀ j, T.Up (Q j))
    (A B : List V) (ha : Packed (VerticalWord T) 2 A) (hb : Packed (VerticalWord T) 2 B)
    (x y : ℕ) (he : (P i).support = A.drop x ++ B.take y) :
    Packed (VerticalWord T) 6 (Geometry.Faces.childWalk P Q h i).support.dropLast := by
  have leg (j : Fin 3) : VerticalWord T (Q j).support.dropLast := Or.inr ⟨_,_,Q j,hQ j,
    Or.inl (List.dropLast_prefix _).isInfix⟩
  rw [child_boundary_word,he]
  exact (Packed.one (leg i)).append (((ha.drop (fun _ n h => h.infix (List.drop_suffix n _).isInfix)
    x).append
    (hb.take (fun _ n h => h.infix (List.take_prefix n _).isInfix) y)).append (Packed.one
      (leg _).reverse))

end PlanarQueueNumber
