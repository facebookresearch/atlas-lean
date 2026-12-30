/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Lock
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Tour
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range

/-!
# Disabling one terminal

Replace vertex 1 of the outer fragment by a second copy. Its vertices are numbered
34 to 66. Its two links to the rest of the first copy are 34–2 and 42–6. The only
possible terminal pair for a spanning path is 33 and 66.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

namespace Fragment

/-- Adjacency in the composite fragment on the labels 2 through 66. -/
@[expose] public def DoubleStep (u v : ℕ) : Prop :=
  (u ≤ 33 ∧ v ≤ 33 ∧ Step u v) ∨ (34 ≤ u ∧ 34 ≤ v ∧ Step (u - 33) (v - 33)) ∨
  (u = 2 ∧ v = 34) ∨ (u = 6 ∧ v = 42) ∨ (u = 34 ∧ v = 2) ∨ (u = 42 ∧ v = 6)

private theorem middle {l : List ℕ} {s : ℕ} (hd : l.Nodup) (hc : l.IsChain DoubleStep)
    (hs : l.head? = some s) (hs' : s ≤ 33) (he : l.getLast? = some 9)
    (hv : ∃ v ∈ l, 34 ≤ v) :
    ∃ p q r b c d, l = p ++ (q ++ r) ∧ (∀ x ∈ p, x ≤ 33) ∧ (∀ x ∈ q, 34 ≤ x) ∧
      q.head? = some b ∧ q.getLast? = some c ∧ r.head? = some d ∧ d ≤ 33 ∧
      ((b = 34 ∧ c = 42) ∨ (b = 42 ∧ c = 34)) := by
  obtain ⟨v, hv, hv'⟩ := hv
  obtain ⟨p, w, a, b, rfl, hp, hw, hp', hb, hab⟩ :=
    first_cross (· ≤ 33) hs hs' hc ⟨v, hv, by omega⟩
  have ma : a ∈ p := List.mem_of_mem_getLast? hp
  have ha := hp' a ma
  rw [List.getLast?_append_of_ne_nil p (by rintro rfl; simp at hw)] at he
  obtain ⟨q, r, c, d, rfl, hq, hr, hq', hdn, hcd⟩ :=
    first_cross (34 ≤ ·) hw (by omega) hc.right_of_append
      ⟨9, List.mem_of_mem_getLast? he, by decide⟩
  have mc : c ∈ q := List.mem_of_mem_getLast? hq
  have hc' := hq' c mc
  have had := (List.nodup_append.mp hd).2.2 _ ma d
    (List.mem_append_right _ (List.mem_of_mem_head? hr))
  refine ⟨p, q, r, b, c, d, rfl, hp', hq', ?_, hq, hr, by omega, ?_⟩
  · rwa [List.head?_append_of_ne_nil q (by rintro rfl; simp at hq)] at hw
  · unfold DoubleStep at hab hcd
    omega

-- Once an excursion uses both inner terminals, another excursion would repeat one.
private theorem outer_only {l : List ℕ} {s : ℕ} (hd : l.Nodup) (hc : l.IsChain DoubleStep)
    (hs : l.head? = some s) (hs' : s ≤ 33) (he : l.getLast? = some 9)
    (h : 34 ∉ l ∨ 42 ∉ l) : ∀ v ∈ l, v ≤ 33 := by
  intro v hv
  by_contra hn
  obtain ⟨p, q, r, b, c, d, rfl, -, -, hb, hc, -, -, hbc⟩ :=
    middle hd hc hs hs' he ⟨v, hv, by omega⟩
  have mb : b ∈ q := List.mem_of_mem_head? hb
  have mc : c ∈ q := List.mem_of_mem_getLast? hc
  rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mb, mc] at h

private theorem no_outer {l : List ℕ} (hd : l.Nodup) (hc : l.IsChain DoubleStep)
    (hm : ∀ v, v ∈ l ↔ 2 ≤ v ∧ v ≤ 66) (hs : l.head? = some 33)
    (he : l.getLast? = some 9) : False := by
  obtain ⟨p, q, r, b, c, d, rfl, hp, hq, hb, hc', hr, hd', hbc⟩ :=
    middle hd hc hs (by decide) he ⟨34, (hm 34).mpr (by decide), by decide⟩
  rw [List.getLast?_append_of_ne_nil p (by simp [show r ≠ [] by rintro rfl; simp at hr]),
    List.getLast?_append_of_ne_nil q (by rintro rfl; simp at hr)] at he
  obtain ⟨hnd, hrn, hdis⟩ := List.nodup_append.mp (List.nodup_append.mp hd).2.1
  have hh : b ∉ r := fun h => hdis _ (List.mem_of_mem_head? hb) _ h rfl
  have hr' := outer_only hrn hc.right_of_append.right_of_append hr hd' he
    (by rcases hbc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> first | exact .inl hh | exact .inr hh)
  have mq (v) : v ∈ q ↔ 34 ≤ v ∧ v ≤ 66 := by
    constructor
    · intro h
      exact ⟨hq v h, ((hm _).mp (by simp [h])).2⟩
    · rintro ⟨h, h'⟩
      have hv := (hm v).mpr ⟨by omega, h'⟩
      simp only [List.mem_append] at hv
      have hnp : v ∉ p := fun h₁ => by have := hp _ h₁; omega
      have hnr : v ∉ r := fun h₂ => by have := hr' _ h₂; omega
      exact (hv.resolve_left hnp).resolve_right hnr
  let l := q.map (· - 33)
  have hn : l.Nodup := by
    apply (List.nodup_map_iff_inj_on hnd).mpr
    intro i hi j hj e
    have := hq i hi
    have := hq j hj
    omega
  have hl : l.IsChain Step := by
    unfold l
    rw [List.isChain_map]
    apply hc.right_of_append.left_of_append.imp_of_mem_imp
    intro i j hi hj hij
    have := hq i hi
    have := hq j hj
    unfold DoubleStep at hij
    exact (hij.resolve_left (by omega) |>.resolve_right (by omega)).2.2
  have ml (v) : v ∈ l ↔ 1 ≤ v ∧ v ≤ 33 := by
    simp only [l, List.mem_map, mq]
    exact ⟨by rintro ⟨x, hx, rfl⟩; omega, fun h => ⟨v + 33, by omega, by omega⟩⟩
  rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_path hn hl ml (by simp [l, hb]) (by simp [l, hc'])
  · refine no_path (l := l.reverse) (List.nodup_reverse.mpr hn) ?_ (by simpa using ml)
      (by simp [l, hc']) (by simp [l, hb])
    rw [List.isChain_reverse]
    exact hl.imp fun _ _ h => ⟨h.2, h.1⟩

private theorem no_inner {l : List ℕ} (hd : l.Nodup) (hc : l.IsChain DoubleStep)
    (hm : ∀ v, v ∈ l ↔ 2 ≤ v ∧ v ≤ 66) (hs : l.head? = some 66)
    (he : l.getLast? = some 9) : False := by
  obtain ⟨p, q, a, b, rfl, hp, hq, hp', hb, hab⟩ :=
    first_cross (34 ≤ ·) hs (by decide) hc ⟨9, List.mem_of_mem_getLast? he, by decide⟩
  have ma : a ∈ p := List.mem_of_mem_getLast? hp
  have ha := hp' a ma
  have cross : (a = 34 ∧ b = 2) ∨ (a = 42 ∧ b = 6) := by
    unfold DoubleStep at hab
    omega
  rw [List.getLast?_append_of_ne_nil p (by rintro rfl; simp at hq)] at he
  have hh : a ∉ q := fun h => (List.nodup_append.mp hd).2.2 _ ma _ h rfl
  have hnd := (List.nodup_append.mp hd).2.1
  have hq' := outer_only hnd hc.right_of_append hq (by omega) he
    (by rcases cross with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> first | exact .inl hh | exact .inr hh)
  have mq (v) : v ∈ q ↔ 2 ≤ v ∧ v ≤ 33 := by
    constructor
    · intro h
      exact ⟨((hm _).mp (List.mem_append_right p h)).1, hq' v h⟩
    · rintro ⟨h, h'⟩
      exact (List.mem_append.mp ((hm v).mpr ⟨h, by omega⟩)).resolve_left
        fun hp => by have := hp' _ hp; omega
  have hstep : q.IsChain Step := by
    apply hc.right_of_append.imp_of_mem_imp
    intro i j hi hj hij
    have := hq' i hi
    have := hq' j hj
    unfold DoubleStep at hij
    exact (hij.resolve_right (by omega)).2.2
  apply no_path (l := 1 :: q) (by simp [mq, hnd]) _ _ rfl _
  · obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.mp hq
    apply List.isChain_cons_cons.mpr
    refine ⟨?_, hstep⟩
    rcases cross with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Step, neighbors, List.getD]
  · intro v
    rw [List.mem_cons, mq]
    omega
  · obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.mp hq
    exact (List.getLast?_cons_cons).trans he

local instance instDecDoubleStep : DecidableRel DoubleStep := fun u v => by
  unfold DoubleStep Step
  infer_instance

/-- In the two-copy fragment there is a spanning path from terminal 33 or 66 to a
terminal in `{9, 66}` distinct from the start exactly when it ends at 66. -/
public theorem terminal_pair {s t : ℕ} (hs : s = 33 ∨ s = 66) (ht : t = 9 ∨ t = 66)
    (hne : s ≠ t) : (∃ l : List ℕ, l.Nodup ∧ l.IsChain DoubleStep ∧
      (∀ v, v ∈ l ↔ 2 ≤ v ∧ v ≤ 66) ∧ l.head? = some s ∧ l.getLast? = some t) ↔ t = 66 := by
  constructor
  · rintro ⟨l, hd, hc, hm, ha, hb⟩
    rcases ht with rfl | rfl
    · rcases hs with rfl | rfl
      · exact (no_outer hd hc hm ha hb).elim
      · exact (no_inner hd hc hm ha hb).elim
    · rfl
  · rintro rfl
    obtain rfl := hs.resolve_right hne
    refine ⟨(List.range' 2 32).reverse ++ List.range' 34 33, by decide +kernel,
      by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
    intro v
    simp only [List.mem_append, List.mem_reverse, List.mem_range', Nat.one_mul]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega
    · intro h
      by_cases hv : v ≤ 33
      · exact .inl ⟨v - 2, by omega, by omega⟩
      · exact .inr ⟨v - 34, by omega, by omega⟩

variable {V : Type*} {G H : SimpleGraph V} {S : V → Prop} {f : V → ℕ}

private theorem forced_terminals {q : List V} {a b : V} (hd : q.Nodup)
    (hc : q.IsChain G.Adj) (hm : ∀ x, x ∈ q ↔ S x) (ha : q.head? = some a)
    (hb : q.getLast? = some b) (hne : f a ≠ f b)
    (pa : f a = 33 ∨ f a = 66 ∨ f a = 9) (pb : f b = 33 ∨ f b = 66 ∨ f b = 9)
    (inj : ∀ ⦃x y⦄, S x → S y → f x = f y → x = y)
    (labels : ∀ i, (∃ x, S x ∧ f x = i) ↔ 2 ≤ i ∧ i ≤ 66)
    (edges : ∀ ⦃x y⦄, S x → S y → G.Adj x y → DoubleStep (f x) (f y)) :
    f a ≠ 9 ∧ f b ≠ 9 := by
  have hd' := hd.map_on (f := f) (fun _ hx _ hy => inj ((hm _).mp hx) ((hm _).mp hy))
  have hc' : (q.map f).IsChain DoubleStep := by
    rw [List.isChain_map]
    exact hc.imp_of_mem_imp fun x y hx hy => edges ((hm x).mp hx) ((hm y).mp hy)
  have hm' (i) : i ∈ q.map f ↔ 2 ≤ i ∧ i ≤ 66 := by
    simp only [List.mem_map, hm, labels]
  have ha' : (q.map f).head? = some (f a) := by rw [List.head?_map, ha]; rfl
  have hb' : (q.map f).getLast? = some (f b) := by rw [List.getLast?_map, hb]; rfl
  constructor
  · intro h
    have hc'' : (q.map f).reverse.IsChain DoubleStep := by
      rw [List.isChain_reverse]
      apply hc'.imp
      intro u v huv
      rcases huv with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩ | h | h | h | h
      · exact .inl ⟨hv, hu, h.2, h.1⟩
      · exact .inr (.inl ⟨hv, hu, h.2, h.1⟩)
      all_goals exact .inr (.inr (by omega))
    have e := (terminal_pair (s := f b) (t := f a) (by omega) (.inl h) hne.symm).mp
      ⟨_, List.nodup_reverse.mpr hd', hc'', by simpa using hm', by simpa using hb',
        by simpa using ha'⟩
    omega
  · intro h
    have e := (terminal_pair (s := f a) (t := f b) (by omega) (.inl h) hne).mp
      ⟨_, hd', hc', hm', ha', hb'⟩
    omega

/-- Suppose a vertex set is labeled bijectively from 2 through 66 and its internal edges
follow the two-copy fragment. Suppose only labels 33, 66 and 9 have outside neighbors,
at most one each, and some outside vertex has no neighbor in the set. If a Hamiltonian graph
has a finite, nontrivial vertex type with decidable equality, then any graph on the same vertices
retaining all its edges except possibly the boundary edge at 9 is Hamiltonian. -/
public theorem remove_dormant [Fintype V] [DecidableEq V] [Nontrivial V] (hG : G.IsHamiltonian)
    (inj : ∀ ⦃x y⦄, S x → S y → f x = f y → x = y)
    (labels : ∀ i, (∃ x, S x ∧ f x = i) ↔ 2 ≤ i ∧ i ≤ 66)
    (edges : ∀ ⦃x y⦄, S x → S y → G.Adj x y → DoubleStep (f x) (f y))
    (ports : ∀ ⦃x a⦄, Crossing G.Adj S x a → f a = 33 ∨ f a = 66 ∨ f a = 9)
    (unique : ∀ ⦃x y a⦄, Crossing G.Adj S x a → Crossing G.Adj S y a → x = y)
    (root : V) (out : ¬ S root) (far : ∀ ⦃x⦄, G.Adj root x → ¬ S x)
    (keep : ∀ ⦃x y⦄, G.Adj x y → (¬ S x → S y → f y ≠ 9) → (¬ S y → S x → f x ≠ 9) →
      H.Adj x y) : H.IsHamiltonian := by
  obtain ⟨w, hw⟩ := hG.exists_isHamiltonianCycle root
  have ht := hw.isHamiltonian_tail
  have hhead : w.tail.support.head? = some w.snd := by
    rw [List.head?_eq_some_head w.tail.support_ne_nil, w.tail.head_support]
  have hlast : w.tail.support.getLast? = some root := by
    rw [List.getLast?_eq_some_getLast w.tail.support_ne_nil, w.tail.getLast_support]
  have hroot := w.adj_snd hw.isCycle.not_nil
  have outside {u v} (hu : ¬ S u) (hv : ¬ S v) (h : G.Adj u v) : H.Adj u v :=
    keep h (fun _ h => (hv h).elim) (fun _ h => (hu h).elim)
  have hchain : w.tail.support.IsChain H.Adj := by
    have hc := w.tail.isChain_adj_support
    have hd := ht.isPath.support_nodup
    have hm := ht.mem_support
    obtain ⟨z, hz, -⟩ := (labels 2).mpr (by decide)
    have hu ⦃x a y b⦄ (h : Crossing G.Adj S x a) (h' : Crossing G.Adj S y b)
        (e : f a = f b) : x = y ∧ a = b := by
      obtain rfl := inj h.2.1 h'.2.1 e
      exact ⟨unique h h', rfl⟩
    obtain ⟨p, q, r, x, a, b, y, eq, hp, hq, hr, hx, ha, hb, hy, hxa, hyb, hne⟩ :=
      single_visit (fun _ _ h => h.symm) hd hc hhead hlast (far hroot) out
        ⟨z, hm z, hz⟩ f ports hu
    rw [eq] at hd hc hm ⊢
    have mq (u) : u ∈ q ↔ S u := by
      refine ⟨hq u, fun h => ?_⟩
      have m := hm u
      simp only [List.mem_append] at m
      exact (m.resolve_left (fun h' => hp _ h' h)).resolve_right (fun h' => hr _ h' h)
    have cq := hc.right_of_append.left_of_append
    obtain ⟨fa, fb⟩ := forced_terminals (List.nodup_append.mp
      (List.nodup_append.mp hd).2.1).1 cq mq ha hb hne (ports hxa) (ports hyb) inj labels edges
    have enter := keep hxa.2.2 (fun _ _ => fa) (fun h => (h hxa.2.1).elim)
    have leave := (keep hyb.2.2 (fun _ _ => fb) (fun h => (h hyb.2.1).elim)).symm
    have cp := hc.left_of_append.imp_of_mem_imp fun _ _ hu hv => outside (hp _ hu) (hp _ hv)
    have cr := hc.right_of_append.right_of_append.imp_of_mem_imp
      fun _ _ hu hv => outside (hr _ hu) (hr _ hv)
    have cq' : q.IsChain H.Adj := cq.imp_of_mem_imp fun _ _ hu hv h =>
      keep h (fun h' => (h' (hq _ hu)).elim) (fun h' => (h' (hq _ hv)).elim)
    refine cp.append (cq'.append cr ?_) ?_
    · simp [hb, hy, leave]
    · rw [List.head?_append_of_ne_nil q (by rintro rfl; simp at ha)]
      simp [hx, ha, enter]
  refine SimpleGraph.IsHamiltonian.of_cyclic_list H (root :: w.tail.support) (by simp) ?_ ?_
    ht.isPath.support_nodup ht.mem_support ?_
  · apply Option.some.inj
    rw [← List.head?_eq_some_head, ← List.getLast?_eq_some_getLast]
    rw [show root :: w.tail.support = [root] ++ w.tail.support from rfl,
      List.getLast?_append_of_ne_nil _ w.tail.support_ne_nil, hlast]
    rfl
  · rw [List.isChain_cons, hhead]
    exact ⟨by simpa using outside out (far hroot) hroot, hchain⟩
  · simpa [ht.length_support, hw.length_eq] using hw.isCycle.three_le_length

end Fragment

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
