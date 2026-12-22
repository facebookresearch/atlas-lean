/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OrientedRadiusDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-!
# SAT reduces to ORIENTED RADIUS

We use the loopless graphs produced by the SAT to 3-COLOR reduction. The directions of
spokes at a forced centre encode sets of available colours. A vertex not joined to the centre
must see both directions among its neighbours' spokes. This implements two kinds of tests:
each vertex gets a nonempty set, and adjacent vertices get disjoint sets. Padding with unused
vertices and redundant tests lets us emit a fixed number of rows per input bit.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OrientedRadius

open OrientedDiameter Cslib.Complexity.Karp BitstringEncoding

private abbrev Edges := List (ℕ × ℕ)

-- A row lists all the smaller neighbours of its index. Vertices 1 and 2 form a triangle
-- with 0 and have no other neighbours. Vertices 3 and 4 provide the reference directions.
private def row (b : ℕ) (r : ℕ → List ℕ) (v : ℕ) : List ℕ :=
  if v = 0 then [] else if v = 1 then [0] else if v = 2 then [0, 1] else
  if v = 3 then [0] else if v = 4 then [0, 3] else if v < b then [0, 3, 4] else r v

private def star (v : ℕ) (l : List ℕ) : Edges := l.map (·, v)

private abbrev net (b n : ℕ) (r : ℕ → List ℕ) : OrientedDiameterInstance :=
  (n, (List.range n).flatMap fun v => star v (row b r v), 2)

private structure Valid (b n : ℕ) (r : ℕ → List ℕ) : Prop where
  base : 5 ≤ b
  size : b < n
  simple : ∀ v, b ≤ v → v < n → (r v).Nodup
  bounds : ∀ v, b ≤ v → v < n → ∀ u ∈ r v, 3 ≤ u ∧ u < b

private def Mixed (f : ℕ → Prop) (l : List ℕ) : Prop :=
  (∃ u ∈ l, f u) ∧ ∃ u ∈ l, ¬f u

variable {b n : ℕ} {r : ℕ → List ℕ}

private theorem row_good (h : Valid b n r) {v : ℕ} (hv : v < n) :
    (row b r v).Nodup ∧ ∀ u ∈ row b r v, u < v := by
  have := h.base
  by_cases hvb : v < b
  · unfold row
    split_ifs <;> simp <;> omega
  · rw [row, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hvb]
    exact ⟨h.simple v (by omega) hv, fun u hu =>
      lt_of_lt_of_le (h.bounds v (by omega) hv u hu).2 (by omega)⟩

private theorem mem_net {u v : ℕ} :
    (u, v) ∈ (net b n r).2.1 ↔ v < n ∧ u ∈ row b r v := by
  simp [star]

private theorem wellFormed_net (h : Valid b n r) : WellFormed (net b n r) := by
  have := h.base
  have := h.size
  refine ⟨⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩, Nat.zero_lt_succ 1, show 2 ≤ n by omega⟩
  · intro v hv
    exact (row_good h (List.mem_range.mp hv)).1.map (fun _ _ e => (Prod.mk.inj e).1)
  · apply List.pairwise_lt_range.imp
    intro i j hij e hi hj
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, _, he⟩ := List.mem_map.mp hj
    exact hij.ne (Prod.mk.inj he).2.symm
  · rintro ⟨u, v⟩ he
    obtain ⟨hv, hu⟩ := mem_net.mp he
    have lt := (row_good h hv).2 u hu
    exact ⟨lt.trans hv, hv, lt.ne, fun hh => lt.asymm ((row_good h (mem_net.mp hh).1).2 v
      (mem_net.mp hh).2)⟩

private theorem adj_net (h : Valid b n r) (u v : Fin n) :
    (Graph (net b n r)).Adj u v ↔ u.val ∈ row b r v ∨ v.val ∈ row b r u := by
  change (u ≠ v ∧ ((u.val, v.val) ∈ (net b n r).2.1 ∨ (v.val, u.val) ∈ (net b n r).2.1)) ↔ _
  rw [mem_net, mem_net, and_iff_right v.isLt, and_iff_right u.isLt]
  refine and_iff_right_of_imp ?_
  rintro he rfl
  exact lt_irrefl _ ((row_good h u.isLt).2 _ (or_self_iff.mp he))

private theorem two {D : Digraph (Fin n)} {u v : Fin n} :
    ReachWithin D 2 u v ↔ u = v ∨ D.Adj u v ∨ ∃ w, D.Adj u w ∧ D.Adj w v := by
  constructor
  · rintro ⟨p, rfl, rfl, hp⟩
    have a : p 0 = p 1 ∨ D.Adj (p 0) (p 1) := hp 0
    have d : p 1 = p 2 ∨ D.Adj (p 1) (p 2) := hp 1
    change p 0 = p 2 ∨ D.Adj (p 0) (p 2) ∨ _
    rcases a with a | a <;> rcases d with d | d
    · exact .inl (a.trans d)
    · exact .inr (.inl (a.symm ▸ d))
    · exact .inr (.inl (d ▸ a))
    · exact .inr (.inr ⟨_, a, d⟩)
  · have path (w : Fin n) (a : u = w ∨ D.Adj u w) (d : w = v ∨ D.Adj w v) :
        ReachWithin D 2 u v := by
      refine ⟨![u, w, v], rfl, rfl, fun t => ?_⟩
      fin_cases t
      · exact a
      · exact d
    rintro (rfl | e | ⟨w, a, d⟩)
    · exact path _ (.inl rfl) (.inl rfl)
    · exact path _ (.inl rfl) (.inr e)
    · exact path _ (.inr a) (.inr d)

private theorem radius_mixed (h : Valid b n r) (hr : OrientedRadiusFeasible (net b n r)) :
    ∃ f, ∀ v, b ≤ v → v < n → Mixed f (r v) := by
  classical
  have hb := h.base
  have hn := h.size
  obtain ⟨D, hd, c, hc⟩ := hr
  have asymm (u v : Fin n) (e : D.Adj u v) : ¬D.Adj v u := by
    rcases hd.2 u v (hd.1 _ _ e) with a | a
    · exact a.2
    · exact (a.2 e).elim
  -- The triangle at 1,2 meets the rest only through 0. Two paths of length at most
  -- two crossing this cut in opposite directions would reverse the same edge.
  have cut (u v : Fin n) (hu : u.val = 1 ∨ u.val = 2) (hv : 3 ≤ v.val) :
      ¬(ReachWithin D 2 u v ∧ ReachWithin D 2 v u) := by
    have sep (a w : Fin n) (ha : a.val = 1 ∨ a.val = 2) (hw : 3 ≤ w.val) :
        ¬(Graph (net b n r)).Adj a w := by
      rw [adj_net h]
      have bound : ∀ i ∈ row b r w, i = 0 ∨ 3 ≤ i := by
        unfold row
        split_ifs <;> try omega
        all_goals try simp
        exact fun i hi => Or.inr (h.bounds w (by omega) w.isLt i hi).1
      rintro (e | e)
      · specialize bound _ e; omega
      · unfold row at e
        split_ifs at e <;> first | omega | (simp at e; omega)
    have mid (w : Fin n) (e : (Graph (net b n r)).Adj u w)
        (d : (Graph (net b n r)).Adj w v) : w.val = 0 := by
      by_contra h0
      by_cases hw : 3 ≤ w.val
      · exact sep u w hu hw e
      · exact sep w v (by omega) hv d
    rw [two, two]
    rintro ⟨(he | he | ⟨w, a, d⟩), ht⟩
    · subst v; omega
    · exact sep u v hu hv (hd.1 _ _ he)
    rcases ht with he | he | ⟨z, g, k⟩
    · subst v; omega
    · exact sep u v hu hv (hd.1 _ _ he).symm
    have hw := mid w (hd.1 _ _ a) (hd.1 _ _ d)
    have hz := mid z (hd.1 _ _ k).symm (hd.1 _ _ g).symm
    have : z = w := Fin.ext (hz.trans hw.symm)
    exact asymm u w a (this ▸ k)
  have hc0 : c.val = 0 := by
    by_contra e
    by_cases hs : 3 ≤ c.val
    · exact cut ⟨1, by omega⟩ c (.inl rfl) hs (hc _).symm
    · exact cut c ⟨3, by omega⟩ (by omega) le_rfl (hc _)
  have notAdj (v : Fin n) (hv : b ≤ v.val) (w : Fin n) (e : (Graph (net b n r)).Adj w v) :
      w.val ∈ r v := by
    rcases (adj_net h w v).mp e with hw | hw
    · simpa [row, show v.val ≠ 0 by omega, show v.val ≠ 1 by omega, show v.val ≠ 2 by omega,
        show v.val ≠ 3 by omega, show v.val ≠ 4 by omega, not_lt.mpr hv] using hw
    · have l := (row_good h w.isLt).2 _ hw
      have ew : row b r w = r w := by unfold row; split_ifs <;> first | rfl | omega
      rw [ew] at hw
      have := (h.bounds w (by omega) w.isLt _ hw).2
      omega
  refine ⟨fun i => ∃ w : Fin n, w.val = i ∧ D.Adj c w, fun i hi hi' => ?_⟩
  let v : Fin n := ⟨i, hi'⟩
  have ne : c ≠ v := by intro eq; have := congrArg Fin.val eq; change c.val = i at this; omega
  have no : ¬(Graph (net b n r)).Adj c v := by
    intro e
    have := (h.bounds i hi hi' _ (notAdj v hi c e)).1
    omega
  obtain ⟨a, d⟩ := hc v
  obtain ⟨u, cu, uv⟩ := ((two.mp a).resolve_left ne).resolve_left (fun e => no (hd.1 _ _ e))
  obtain ⟨w, vw, wc⟩ := ((two.mp d).resolve_left ne.symm).resolve_left
    (fun e => no (hd.1 _ _ e).symm)
  refine ⟨⟨u, notAdj v hi u (hd.1 _ _ uv), u, rfl, cu⟩,
    ⟨w, notAdj v hi w (hd.1 _ _ vw).symm, ?_⟩⟩
  rintro ⟨z, hz, cz⟩
  exact asymm w c wc (Fin.ext hz ▸ cz)

private theorem mixed_radius (h : Valid b n r) (f : ℕ → Prop)
    (h1 : f 1) (h2 : ¬f 2) (h3 : f 3) (h4 : ¬f 4)
    (hm : ∀ i, b ≤ i → i < n → Mixed f (r i)) : OrientedRadiusFeasible (net b n r) := by
  classical
  have hb := h.base
  have hn := h.size
  let fw (u v : Fin n) := if u.val = 0 then f v else f u
  let D : Digraph (Fin n) := ⟨fun u v => (u.val ∈ row b r v ∧ fw u v) ∨
    (v.val ∈ row b r u ∧ ¬fw v u)⟩
  have oriented (u v : Fin n) (e : u.val ∈ row b r v) :
      (D.Adj u v ∧ ¬D.Adj v u) ∨ (D.Adj v u ∧ ¬D.Adj u v) := by
    have ne : v.val ∉ row b r u := fun g =>
      ((row_good h v.isLt).2 _ e).asymm ((row_good h u.isLt).2 _ g)
    simp only [D, e, ne, true_and, false_and, false_or, or_false]
    tauto
  let o : Fin n := ⟨0, by omega⟩
  refine ⟨D, ⟨fun u v e => (adj_net h u v).mpr (e.imp And.left And.left), ?_⟩, o, ?_⟩
  · intro u v e
    rcases (adj_net h u v).mp e with a | a
    · exact oriented _ _ a
    · exact (oriented _ _ a).symm
  have spoke (u : Fin n) (hu : 0 < u.val) (ul : u.val < b) : 0 ∈ row b r u := by
    unfold row
    split_ifs <;> first | omega | simp
  have outward (u : Fin n) (hu : 0 < u.val) (ul : u.val < b) (p : f u) : D.Adj o u :=
    .inl ⟨spoke u hu ul, p⟩
  have inward (u : Fin n) (hu : 0 < u.val) (ul : u.val < b) (p : ¬f u) : D.Adj u o :=
    .inr ⟨spoke u hu ul, p⟩
  intro v
  rw [two, two]
  by_cases hv : v.val < b
  · by_cases z : v.val = 0
    · exact ⟨.inl (Fin.ext z.symm), .inl (Fin.ext z)⟩
    by_cases p : f v
    · refine ⟨.inr (.inl (outward v (by omega) hv p)), .inr (.inr ?_)⟩
      by_cases e : v.val = 1
      · refine ⟨(⟨2, by omega⟩ : Fin n), ?_,
          inward _ (Nat.zero_lt_succ _) (by change 2 < b; omega) h2⟩
        exact .inl ⟨by simp [row, e], by simp [fw, e, h1]⟩
      have ne2 : v.val ≠ 2 := fun e => h2 (e ▸ p)
      have ne4 : v.val ≠ 4 := fun e => h4 (e ▸ p)
      by_cases e3 : v.val = 3
      · refine ⟨(⟨4, by omega⟩ : Fin n), ?_,
          inward _ (Nat.zero_lt_succ _) (by change 4 < b; omega) h4⟩
        exact .inl ⟨by simp [row, e3], by simp [fw, e3, h3]⟩
      exact ⟨⟨4, by omega⟩, .inr ⟨by simp [row, z, e, ne2, e3, ne4, hv], by simp [fw, h4]⟩,
        inward _ (Nat.zero_lt_succ _) (by change 4 < b; omega) h4⟩
    · refine ⟨.inr (.inr ?_), .inr (.inl (inward v (by omega) hv p))⟩
      have ne1 : v.val ≠ 1 := fun e => p (e.symm ▸ h1)
      have ne3 : v.val ≠ 3 := fun e => p (e.symm ▸ h3)
      by_cases e : v.val = 2
      · exact ⟨⟨1, by omega⟩, outward _ (Nat.zero_lt_succ _) (by change 1 < b; omega) h1,
          .inl ⟨by simp [row, e], by simp [fw, h1]⟩⟩
      exact ⟨⟨3, by omega⟩, outward _ (Nat.zero_lt_succ _) (by change 3 < b; omega) h3,
        .inl ⟨by simp [row, z, ne1, e, ne3, hv]; split <;> simp, by simp [fw, h3]⟩⟩
  · have eq : row b r v = r v := by unfold row; split_ifs <;> first | rfl | omega
    obtain ⟨⟨u, hu, fu⟩, w, hw, fw'⟩ := hm v (by omega) v.isLt
    obtain ⟨u₀, ub⟩ := h.bounds v (by omega) v.isLt u hu
    obtain ⟨w₀, wb⟩ := h.bounds v (by omega) v.isLt w hw
    exact ⟨.inr (.inr ⟨⟨u, by omega⟩, outward _ (by change 0 < u; omega) ub fu,
      .inl ⟨eq.symm ▸ hu, by simpa [fw, show u ≠ 0 by omega]⟩⟩),
      .inr (.inr ⟨⟨w, by omega⟩, .inr ⟨eq.symm ▸ hw, by simpa [fw, show w ≠ 0 by omega]⟩,
        inward _ (by change 0 < w; omega) wb fw'⟩)⟩

-- A colour is available when its spoke agrees with spoke 3. Test b forces 3 and 4
-- to differ. Then one test per vertex requires a colour, and three per edge exclude
-- common colours. The input length N bounds both the vertex count and the edge count.
private def lit (i k : ℕ) := 5 + 3 * i + k
private def base (N : ℕ) := 5 + 3 * N
private def start (N : ℕ) := base N + 1 + N
private def count (N : ℕ) := start N + 3 * N
private def choices (i : ℕ) := [4, lit i 0, lit i 1, lit i 2]
private def exclude (es : Edges) (i k : ℕ) :=
  if hi : i < es.length then [3, lit es[i].1 k, lit es[i].2 k] else [3, 4]

private def tests (N : ℕ) (es : Edges) (v : ℕ) :=
  if v = base N then [3, 4] else if v < start N then choices (v - (base N + 1))
  else exclude es ((v - start N) / 3) ((v - start N) % 3)

private abbrev target (N : ℕ) (es : Edges) := net (base N) (count N) (tests N es)

private def Good (N : ℕ) (es : Edges) :=
  es.length ≤ N ∧ ∀ e ∈ es, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2

variable {N : ℕ} {es : Edges}

private theorem valid_tests (h : Good N es) : Valid (base N) (count N) (tests N es) := by
  have aux (v : ℕ) (hv : base N ≤ v) (hl : v < count N) :
      (tests N es v).Nodup ∧ ∀ u ∈ tests N es v, 3 ≤ u ∧ u < base N := by
    have small : 4 < base N := by unfold base; omega
    by_cases e : v = base N
    · simp [tests, e, small, show 3 < base N by omega]
    by_cases a : v < start N
    · simp only [tests, ite_eq_right e, ite_eq_left a]
      unfold start base at a
      simp [choices, lit, base]; omega
    simp only [tests, ite_eq_right e, ite_eq_right a]
    let i := (v - start N) / 3
    by_cases hi : i < es.length
    · obtain ⟨h₁, h₂, h₃⟩ := h.2 _ (List.getElem_mem hi)
      change (exclude es i _).Nodup ∧ ∀ u ∈ exclude es i _, _
      simp [exclude, hi, lit, base]; omega
    · change (exclude es i _).Nodup ∧ ∀ u ∈ exclude es i _, _
      simp [exclude, hi, small, show 3 < base N by omega]
  exact ⟨by unfold base; omega, by unfold count start; omega,
    fun v a d => (aux v a d).1, fun v a d => (aux v a d).2⟩

private theorem mixed_tests (hN : es.length ≤ N) (f : ℕ → Prop) :
    (∀ v, base N ≤ v → v < count N → Mixed f (tests N es v)) ↔
    Mixed f [3, 4] ∧ (∀ i, i < N → Mixed f (choices i)) ∧
    ∀ e ∈ es, ∀ k : Fin 3, Mixed f [3, lit e.1 k, lit e.2 k] := by
  constructor
  · intro h
    refine ⟨by simpa [tests] using h (base N) le_rfl (by unfold count start; omega), ?_, ?_⟩
    · intro i hi
      have a := h (base N + 1 + i) (by omega) (by unfold count start; omega)
      simpa [tests, show base N + 1 + i ≠ base N by omega,
        show base N + 1 + i < start N by unfold start; omega] using a
    · intro e he k
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have a := h (start N + (3 * i + k.val)) (by unfold start; omega) (by unfold count; omega)
      have h₁ : (3 * i + k.val) / 3 = i := by omega
      have h₂ : (3 * i + k.val) % 3 = k.val := by omega
      simpa [tests, show start N + (3 * i + k.val) ≠ base N by unfold start; omega,
        exclude, h₁, h₂, hi] using a
  · rintro ⟨h, a, d⟩ v hv hl
    unfold tests
    split
    · exact h
    split
    · exact a _ (by unfold start at *; omega)
    unfold exclude
    split
    · rename_i hi
      exact d _ (List.getElem_mem hi) ⟨_, Nat.mod_lt _ (by decide)⟩
    · exact h

private theorem feasible_iff (h : Good N es) :
    OrientedRadiusFeasible (target N es) ↔ ∃ c, ColProper c es := by
  classical
  constructor
  · intro hr
    obtain ⟨f, hf⟩ := radius_mixed (valid_tests h) hr
    obtain ⟨hm, hp, hn⟩ := (mixed_tests h.1 f).mp hf
    have pick (i : ℕ) : ∃ k : Fin 3, i < N → (f (lit i k) ↔ f 3) := by
      by_cases hi : i < N
      · have a := hp i hi
        simp [Mixed, choices] at a hm
        by_cases p : f (lit i 0) ↔ f 3
        · exact ⟨0, fun _ => p⟩
        by_cases q : f (lit i 1) ↔ f 3
        · exact ⟨1, fun _ => q⟩
        exact ⟨2, fun _ => by change f (lit i 2) ↔ f 3; tauto⟩
      · exact ⟨0, fun e => (hi e).elim⟩
    choose c hc using pick
    refine ⟨c, fun e he eq => ?_⟩
    have a := hn e he (c e.1)
    have u := hc e.1 (h.2 _ he).1
    have v := hc e.2 (h.2 _ he).2.1
    rw [eq] at a u
    simp [Mixed, u, v] at a
  · rintro ⟨c, hc⟩
    let f (v : ℕ) := v = 1 ∨ v = 3 ∨ 5 ≤ v ∧ (c ((v - 5) / 3)).val = (v - 5) % 3
    have lit_eq (i : ℕ) (k : Fin 3) : f (lit i k) ↔ c i = k := by
      have d : (lit i k - 5) / 3 = i := by unfold lit; omega
      have m : (lit i k - 5) % 3 = k.val := by unfold lit; omega
      simp only [f, d, m, Fin.ext_iff]
      unfold lit
      omega
    have p : f 3 := .inr (.inl rfl)
    have q : ¬f 4 := by simp [f]
    apply mixed_radius (valid_tests h) f (.inl rfl) (by simp [f]) p q
    apply (mixed_tests h.1 f).mpr
    refine ⟨⟨⟨3, by simp, p⟩, 4, by simp, q⟩, ?_, ?_⟩
    · intro i _
      refine ⟨⟨lit i (c i), ?_, (lit_eq i _).mpr rfl⟩, 4, by simp [choices], q⟩
      generalize c i = k
      fin_cases k <;> simp [choices]
    · intro e he k
      refine ⟨⟨3, by simp, p⟩, ?_⟩
      by_cases a : c e.1 = k
      · exact ⟨lit e.2 k, by simp, fun g => hc _ he (a.trans ((lit_eq _ _).mp g).symm)⟩
      · exact ⟨lit e.1 k, by simp, fun g => a ((lit_eq _ _).mp g)⟩

/-! ## Emitting one block per input bit

The bounded-iteration theorem needs constant growth even on malformed states. Reserve a
polynomial-length buffer and truncate each new frame to the previous buffer length. The
length bound on the block function shows that no useful bit is lost on actual runs.
-/

open ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private abbrev Bits := List Bool

private theorem polySelf : IsPolyTime (fun x : Bits => x) := by
  have h := polyDelimit.comp polyFirstFrame
  convert h using 2 with x
  simpa using (firstFrame_delimit x []).symm

private theorem polyTake {a d : Bits → Bits} (ha : IsPolyTime a) (hd : IsPolyTime d) :
    IsPolyTime fun x => (d x).take (a x).length := by
  have h := (polyPair (ha.comp (polySize Polynomial.X)) hd).comp ZipXor.isPolyTime_zipWith_xor
  have aux (k : ℕ) (y : Bits) : List.zipWith xor (List.replicate k false) y = y.take k := by
    induction k generalizing y with
    | zero => simp
    | succ k ih => cases y <;> simp [List.replicate_succ, ih]
  simpa only [Function.comp_def, Polynomial.eval_X, aux] using h

private def tick (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let x := firstFrame s
  let k := firstFrame (afterFrame s)
  let buf := afterFrame (afterFrame s)
  if k.isEmpty then s else
    delimit x ++ (delimit k.tail ++
      (delimit (f x k.tail.length ++ firstFrame buf) ++ buf).take buf.length)

private theorem polyTick {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) : IsPolyTime (tick f) := by
  have hk := polyAfterFrame.comp polyFirstFrame
  have ht := hk.comp polyTail
  have hb := polyAfterFrame.comp polyAfterFrame
  have hout : IsPolyTime fun s => f (firstFrame s) (firstFrame (afterFrame s)).tail.length := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame ht).comp hf
  exact polyIte (hk.comp polyIsEmpty) polySelf (polyPack polyFirstFrame (polyPack ht
    (polyTake hb (polyPack (polyAppend hout (hb.comp polyFirstFrame)) hb))))

private theorem tick_bound (f : Bits → ℕ → Bits) (s : Bits) :
    (bitEncode (tick f s)).length ≤ (bitEncode s).length + 6 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := length_frames s
  have := length_frames (afterFrame s)
  unfold tick
  dsimp only
  split
  · omega
  · simp only [List.length_append, length_delimit, List.length_tail, List.length_take]
    omega

private def state (x : Bits) (k : ℕ) (buf : Bits) : Bits :=
  delimit x ++ (delimit (List.replicate k false) ++ buf)

private def readOut (s : Bits) := firstFrame (afterFrame (afterFrame s))

private theorem tick_run (f : Bits → ℕ → Bits) (x : Bits) (k t : ℕ) (a pad : Bits)
    (ht : k ≤ t) (hs : (delimit ((List.range k).flatMap (f x) ++ a)).length ≤
      (delimit a ++ pad).length) :
    readOut ((tick f)^[t] (state x k (delimit a ++ pad))) = (List.range k).flatMap (f x) ++ a := by
  induction k generalizing t a pad with
  | zero =>
    have fix : tick f (state x 0 (delimit a ++ pad)) = state x 0 (delimit a ++ pad) := by
      simp [tick, state]
    rw [Function.iterate_fixed fix]
    simp [readOut, state]
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      let buf := delimit a ++ pad
      let out := delimit (f x k ++ a)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc] at hs ⊢
      have le : out.length ≤ buf.length := by
        change _ ≤ buf.length at hs
        simp only [out, length_delimit, List.length_append] at hs ⊢
        omega
      let rest := buf.take (buf.length - out.length)
      have len : (out ++ rest).length = buf.length := by
        simp only [rest, List.length_append, List.length_take]; omega
      have step : tick f (state x (k + 1) buf) = state x k (out ++ rest) := by
        have read : firstFrame buf = a := firstFrame_delimit _ _
        simp only [tick, state, firstFrame_delimit, afterFrame_delimit, List.replicate_succ,
          List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons, List.length_replicate,
          read, List.take_append, List.take_of_length_le le, rest, out]
      rw [Function.iterate_succ_apply, step]
      exact ih t (f x k ++ a) rest (by omega) (by
        rw [show delimit (f x k ++ a) = out from rfl, len]
        exact hs)

private theorem polyTable {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime fun x : Bits => (List.range x.length).flatMap (f x) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let p := 2 * Polynomial.X * q.comp (3 * Polynomial.X + 1)
  let init (x : Bits) := state x x.length (delimit [] ++ List.replicate (p.eval x.length) false)
  have hc : IsPolyTime (fun x : Bits => List.replicate x.length false) := by
    simpa only [Polynomial.eval_X] using polySize Polynomial.X
  have hi : IsPolyTime init := polyPack polySelf (polyPack hc
    (polyAppend (polyConst (delimit [])) (polySize p)))
  have hr : IsPolyTime readOut := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have poly := (hi.comp ((polyTick hf).iterate 6 (tick_bound f))).comp hr
  convert poly using 2 with x
  symm
  change readOut ((tick f)^[(bitEncode (init x)).length + 1] (init x)) = _
  have bound (k : ℕ) (hk : k ≤ x.length) :
      ((List.range k).flatMap (f x)).length ≤ k * q.eval (3 * x.length + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hq (delimit x ++ List.replicate k false)
      simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate,
        List.length_append, length_delimit] at h
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (h.trans (TM2Composition.eval_mono q (by omega)))
  have run := tick_run f x x.length ((bitEncode (init x)).length + 1) []
    (List.replicate (p.eval x.length) false) (by
      simp only [init, state, length_bitEncode_bits, List.length_append, length_delimit]; omega)
    (by
      have := bound x.length le_rfl
      simp only [p, List.append_nil, length_delimit, List.length_append, List.length_nil,
        List.length_replicate, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Nat.mul_assoc]
      omega)
  simpa only [List.append_nil] using run

/-! ## From unary graph codes to framed edge records -/

-- Skip the unary header. In each edge, the first endpoint is framed twice and the
-- second once. Hence random access to the edge, then to either endpoint, uses FrameLoop.
private def readStep : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [])
  | none, false => (some true, [])
  | some true, true => (some true, [true, true, true, true])
  | some true, false => (some false, [true, false])
  | some false, true => (some false, [true, true])
  | some false, false => (some true, [false])

private def records := scan readStep (fun _ => [])

private def payload (e : ℕ × ℕ) :=
  delimit (List.replicate e.1 true) ++ List.replicate e.2 true

private def parse (x : Bits) : Edges :=
  ((undelimitBlocks (records none x)).getD []).map fun p =>
    ((firstFrame p).length, (afterFrame p).length)

private theorem parse_encode (n : ℕ) (es : Edges) : parse (encodeE n es) = es := by
  have skip (u : ℕ) (s : Bits) : records none (List.replicate u true ++ false :: s) =
      records (some true) s := by
    induction u with
    | zero => rfl
    | succ u ih => rw [List.replicate_succ]; exact ih
  have second (v : ℕ) (s : Bits) : records (some false) (List.replicate v true ++ false :: s) =
      delimit (List.replicate v true) ++ records (some true) s := by
    induction v with
    | zero => rfl
    | succ v ih => rw [List.replicate_succ]; exact congrArg (true :: true :: ·) ih
  have pair (u v : ℕ) (s : Bits) : records (some true) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: s)) =
        delimit (payload (u, v)) ++ records (some true) s := by
    induction u with
    | zero => exact congrArg (true :: false :: ·) (second v s)
    | succ u ih =>
      simp only [payload, List.replicate_succ] at *
      exact congrArg (true :: true :: true :: true :: ·) ih
  have frames : records (some true) (edgeBits es) = ((es.map payload).map delimit).flatten := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [show edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) by simp [edgeBits], pair, ih]
      rfl
  rw [parse, encodeE_eq, skip, frames, undelimitBlocks_flatten_delimit]
  simp [List.map_map, Function.comp_def, payload]

-- A natural-valued function with a polynomial-time unary representation. The actual
-- contents of the representing word do not matter, only its length.
private def Unary (f : Bits → ℕ) : Prop := ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x, (g x).length = f x

private theorem unaryConst (k : ℕ) : Unary (fun _ => k) :=
  ⟨_, polyConst (List.replicate k false), fun _ => by simp⟩

private theorem unarySize {g : Bits → Bits} (hg : IsPolyTime g) : Unary (fun x => (g x).length) :=
  ⟨_, hg, fun _ => rfl⟩

private theorem Unary.add {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary (fun x => f x + g x) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨d, hd, ed⟩ := hg
  exact ⟨_, polyAppend ha hd, fun x => by simp [ea, ed]⟩

private theorem Unary.triple {f : Bits → ℕ} (hf : Unary f) : Unary (fun x => 3 * f x) := by
  convert (hf.add hf).add hf using 2 with x
  omega

private theorem Unary.code {f : Bits → ℕ} (hf : Unary f) :
    IsPolyTime (fun x => bitEncode (f x)) := by
  obtain ⟨g, hg, e⟩ := hf
  have h := (hg.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  change IsPolyTime fun x => encodeNat (f x)
  convert h using 2 with x
  simpa [e] using (firstFrame_delimit (encodeNat (f x)) []).symm

private theorem unaryLit {f : Bits → ℕ} (hf : Unary f) (k : ℕ) : Unary (fun x => lit (f x) k) :=
  ((unaryConst 5).add hf.triple).add (unaryConst k)

private theorem unaryBase {f : Bits → ℕ} (hf : Unary f) : Unary (fun x => base (f x)) :=
  (unaryConst 5).add hf.triple

private theorem unaryStart {f : Bits → ℕ} (hf : Unary f) : Unary (fun x => start (f x)) :=
  ((unaryBase hf).add (unaryConst 1)).add hf

private def PolyRow (v : Bits → ℕ) (l : Bits → List ℕ) :=
  IsPolyTime fun s => bitEncode (star (v s) (l s))

private theorem rowNil (v : Bits → ℕ) : PolyRow v (fun _ => []) := polyConst []

private theorem rowCons {v u : Bits → ℕ} {l : Bits → List ℕ} (hv : Unary v) (hu : Unary u)
    (hl : PolyRow v l) : PolyRow v (fun s => u s :: l s) :=
  polyPack (polyPack hu.code hv.code) hl

private theorem polyExclude {x : Bits → Bits} {i v : Bits → ℕ} (hx : IsPolyTime x)
    (hi : Unary i) (hv : Unary v) (k : ℕ) : PolyRow v (fun s => exclude (parse (x s)) (i s) k) := by
  have hj : IsPolyTime fun s => encodeNat (i s) := hi.code
  have hr := hx.comp (polyScan readStep (fun _ => []) none)
  have hp := polyFrameAt hj hr
  have hu := unaryLit (unarySize (hp.comp polyFirstFrame)) k
  have hw := unaryLit (unarySize (hp.comp polyAfterFrame)) k
  have hit := rowCons hv (unaryConst 3) (rowCons hv hu (rowCons hv hw (rowNil v)))
  have miss := rowCons hv (unaryConst 3) (rowCons hv (unaryConst 4) (rowNil v))
  have poly := polyIte (polyFrameLt hj hr) hit miss
  unfold PolyRow
  convert poly using 2 with s
  simp only [Function.comp_apply, parse, records, frameLt, frameAt, decode_encodeNat]
  cases he : undelimitBlocks (scan readStep (fun _ => []) none (x s)) with
  | none => simp [exclude]
  | some bs =>
    by_cases h : i s < bs.length
    · simp [exclude, h]
    · simp [exclude, h]

/-! ## Assembling the encoded instance -/

private def three (g : ℕ → Bits) := g 0 ++ g 1 ++ g 2

private theorem group_three (m : ℕ) (g : ℕ → Bits) :
    (List.range (3 * m)).flatMap g =
      (List.range m).flatMap fun i => three fun k => g (3 * i + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih, List.range_succ (n := m),
      List.flatMap_append, List.flatMap_singleton]
    simp [show List.range 3 = [0, 1, 2] by decide, three, List.append_assoc]

private theorem polyThree {g : Bits → ℕ → Bits} (hg : ∀ k, IsPolyTime fun s => g s k) :
    IsPolyTime fun s => three (g s) := polyAppend (polyAppend (hg 0) (hg 1)) (hg 2)

private def fixed : Bits := bitEncode ([(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)] : Edges)

private def spokes (i : ℕ) := three fun k => bitEncode (star (lit i k) [0, 3, 4])

private def positive (N i : ℕ) := bitEncode (star (base N + 1 + i) (choices i))

private def negative (N : ℕ) (es : Edges) (i : ℕ) :=
  three fun k => bitEncode (star (start N + (3 * i + k)) (exclude es i k))

private theorem encode_edges (N : ℕ) (es : Edges) :
    bitEncode (target N es).2.1 = fixed ++ (List.range N).flatMap spokes ++
      bitEncode (star (base N) [3, 4]) ++ (List.range N).flatMap (positive N) ++
        (List.range N).flatMap (negative N es) := by
  let emit (v : ℕ) := bitEncode (star v (row (base N) (tests N es) v))
  have flatten (vs : List ℕ) :
      bitEncode (vs.flatMap fun v => star v (row (base N) (tests N es) v)) = vs.flatMap emit := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, ← ih]
      change (List.map delimit (List.map bitEncode (_ ++ _))).flatten = _
      rw [List.map_append, List.map_append, List.flatten_append]
      rfl
  have large (v : ℕ) (hv : base N ≤ v) : row (base N) (tests N es) v = tests N es v := by
    unfold base at hv
    unfold row base
    split_ifs <;> first | rfl | omega
  have init : (List.range 5).flatMap emit = fixed := by rfl
  have sp : (List.range (3 * N)).flatMap (fun i => emit (5 + i)) =
      (List.range N).flatMap spokes := by
    rw [group_three]
    apply List.flatMap_congr
    intro i hi
    have := List.mem_range.mp hi
    have aux (k : ℕ) (hk : k < 3) : emit (5 + (3 * i + k)) =
        bitEncode (star (lit i k) [0, 3, 4]) := by
      have eq : row (base N) (tests N es) (5 + (3 * i + k)) = [0, 3, 4] := by
        unfold row base
        split_ifs <;> first | rfl | omega
      simp only [emit, eq, lit, Nat.add_assoc]
    simp only [spokes, three, aux 0 (by decide), aux 1 (by decide), aux 2 (by decide)]
  have ref : emit (base N) = bitEncode (star (base N) [3, 4]) := by
    simp [emit, large _ le_rfl, tests]
  have pos : (List.range N).flatMap (fun i => emit (base N + 1 + i)) =
      (List.range N).flatMap (positive N) := by
    apply List.flatMap_congr
    intro i hi
    have := List.mem_range.mp hi
    simp [emit, large _ (show base N ≤ base N + 1 + i by omega), tests, positive,
      show base N + 1 + i ≠ base N by omega,
      show base N + 1 + i < start N by unfold start; omega]
  have neg : (List.range (3 * N)).flatMap (fun j => emit (start N + j)) =
      (List.range N).flatMap (negative N es) := by
    rw [group_three]
    apply List.flatMap_congr
    intro i _
    have aux (k : ℕ) (hk : k < 3) : emit (start N + (3 * i + k)) =
        bitEncode (star (start N + (3 * i + k)) (exclude es i k)) := by
      have h : base N < start N + (3 * i + k) := by unfold start; omega
      simp [emit, large _ h.le, tests, h.ne', show (3 * i + k) / 3 = i by omega,
        show (3 * i + k) % 3 = k by omega]
    simp only [negative, three, aux 0 (by decide), aux 1 (by decide), aux 2 (by decide)]
  rw [flatten, show count N = start N + 3 * N from rfl, List.range_add,
    List.flatMap_append, List.flatMap_map, neg, show start N = base N + 1 + N from rfl,
    List.range_add, List.flatMap_append, List.flatMap_map, pos, List.range_succ,
    List.flatMap_append, List.flatMap_singleton, ref, show base N = 5 + 3 * N from rfl,
    List.range_add, List.flatMap_append, List.flatMap_map, init, sp]

private def convertGraph (x : Bits) := bitEncode (target x.length (parse x))

private theorem polyConvert : IsPolyTime convertGraph := by
  have hi := unarySize polyAfterFrame
  have hn := unarySize polyFirstFrame
  have hs : IsPolyTime (fun x : Bits => (List.range x.length).flatMap spokes) := by
    apply polyTable (f := fun _ => spokes)
    unfold spokes
    apply polyThree
    intro k
    have hv := unaryLit hi k
    exact rowCons hv (unaryConst 0) (rowCons hv (unaryConst 3)
      (rowCons hv (unaryConst 4) (rowNil _)))
  have hp : IsPolyTime (fun x : Bits => (List.range x.length).flatMap (positive x.length)) := by
    apply polyTable (f := fun x => positive x.length)
    have hv := ((unaryBase hn).add (unaryConst 1)).add hi
    exact rowCons hv (unaryConst 4) (rowCons hv (unaryLit hi 0) (rowCons hv (unaryLit hi 1)
      (rowCons hv (unaryLit hi 2) (rowNil _))))
  have he : IsPolyTime (fun x : Bits =>
      (List.range x.length).flatMap (negative x.length (parse x))) := by
    apply polyTable (f := fun x => negative x.length (parse x))
    unfold negative
    apply polyThree
    intro k
    exact polyExclude polyFirstFrame hi ((unaryStart hn).add (hi.triple.add (unaryConst k))) k
  have hb := unaryBase (unarySize polySelf)
  have hr := rowCons hb (unaryConst 3) (rowCons hb (unaryConst 4) (rowNil _))
  have hl : IsPolyTime (fun x : Bits => bitEncode (target x.length (parse x)).2.1) := by
    convert polyAppend (polyAppend (polyAppend (polyAppend (polyConst fixed) hs) hr) hp) he
      using 2 with x
    exact encode_edges x.length (parse x)
  have hc := (unaryStart (unarySize polySelf)).add (unarySize polySelf).triple
  exact polyPack hc.code (polyPack hl (polyConst (bitEncode (2 : ℕ))))

private theorem correct (x : Bits) : Cslib.CookLevin.satDec x =
    orientedRadiusDec (convertGraph (reduceCol x)) := by
  obtain ⟨n, es, he, h⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, he, convertGraph, parse_encode]
  have bound : es.length ≤ (edgeBits es).length := by
    clear he h
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  have good : Good (encodeE n es).length es := by
    rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    refine ⟨by omega, fun e hm => ?_⟩
    obtain ⟨u, v, w⟩ := h e hm
    exact ⟨by omega, by omega, w⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, colorable_iff_exists_colProper h]
  have endpoints : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(h e he).1, (h e he).2.1⟩
  rw [and_iff_right endpoints]
  simp only [orientedRadiusDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (wellFormed_net (valid_tests good)), feasible_iff good]

/-- **SAT reduces to ORIENTED RADIUS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT64], comment; Chvátal and
Thomassen (1978). -/
public theorem satDec_polyManyOneRed_orientedRadius :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec orientedRadiusDec :=
  ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, correct⟩

end MetaMathlibExt.Complexity.NPComplete.OrientedRadius
