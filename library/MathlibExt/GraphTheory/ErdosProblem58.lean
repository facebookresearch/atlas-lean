/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/58.lean` (google-deepmind/formal-conjectures, commit
b82b08faa9006484021c12005ab41287fb2ffb69):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 58
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Circumference
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import MathlibExt.Combinatorics.Graph.MengerVertex
import Mathlib.Data.List.FinRange
import Mathlib.Order.Interval.Finset.Fin

open SimpleGraph

namespace MathlibExt.GraphTheory.ErdosProblem58Wanted

/-! Source record `FC-ErdosProblem58`, ported from FormalConjectures
`ErdosProblems/58.lean` (`theorem erdos_58`) and checked against
erdosproblems.com/58. `oddCycleLengths` is MathlibExt's (ported from FC's
`FormalConjecturesForMathlib`); `chromaticNumber` is Mathlib's. The statement
is given as stated. Status: resolved true (Bollobás–Erdős conjecture, proved
by Gyárfás [Gy92]). -/

/-- Few odd cycle lengths bound the chromatic number, tightly at cliques. -/
@[expose] public def conjecture : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V) (k : ℕ),
    G.oddCycleLengths.Finite →
    G.oddCycleLengths.ncard ≤ k →
      G.chromaticNumber ≤ (2 * k + 2 : ℕ∞) ∧
      (G.chromaticNumber = (2 * k + 2 : ℕ∞) ↔
        (completeGraph (Fin (2 * k + 2))).IsContained G)

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

private lemma oddLengths_subset (f : H.Copy G) : H.oddCycleLengths ⊆ G.oddCycleLengths := by
  rintro m ⟨⟨v, p, hp, rfl⟩, hodd⟩
  exact ⟨⟨f v, p.map f.toHom, hp.map f.injective, by simp⟩, hodd⟩

private lemma colorable_of_finite {n : ℕ} (hfin : G.oddCycleLengths.Finite)
    (hcard : G.oddCycleLengths.ncard ≤ k)
    (h : ∀ (s : G.Subgraph), s.verts.Finite → s.coe.oddCycleLengths.Finite →
      s.coe.oddCycleLengths.ncard ≤ k → s.coe.Colorable n) : G.Colorable n := by
  apply nonempty_hom_of_forall_finite_subgraph_hom
  intro s hs
  have hsub := oddLengths_subset s.coeCopy
  exact (h s hs (hfin.subset hsub) ((Set.ncard_le_ncard hsub hfin).trans hcard)).some

private abbrev Paint (k : ℕ) := Fin 2 × Fin (k + 1)

-- A back edge joining the same parity of levels closes an odd cycle. Its length
-- determines which ancestor supplied the edge.
private lemma fresh {x r : V} (p : G.Walk x r) (hp : p.IsPath)
    (hfin : G.oddCycleLengths.Finite) (hcard : G.oddCycleLengths.ncard ≤ k)
    (c : V → Paint k) (hpar : ∀ i, 0 < i → i ≤ p.length →
      (c (p.getVert i)).1.val = (p.length - i) % 2) :
    ∃ a : Paint k, a.1.val = p.length % 2 ∧
      ∀ y ∈ p.support, G.Adj x y → a ≠ c y := by
  classical
  let used := hfin.toFinset.image fun m ↦ (c (p.getVert (m - 1))).2
  have hlt : used.card < (Finset.univ : Finset (Fin (k + 1))).card := by
    have hle : used.card ≤ G.oddCycleLengths.ncard := by
      simpa [Set.ncard_eq_toFinset_card _ hfin] using
        (Finset.card_image_le (s := hfin.toFinset) (f := fun m ↦ (c (p.getVert (m - 1))).2))
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨(⟨_, Nat.mod_lt p.length (by decide : 0 < 2)⟩, b), rfl, ?_⟩
  intro y hy hadj heq
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have hpos : 0 < i := Nat.pos_of_ne_zero fun h ↦ hadj.ne (by simp [h])
  have hsame : p.length % 2 = (p.length - i) % 2 :=
    (congrArg (fun a : Paint k ↦ a.1.val) heq).trans (hpar i hpos hi)
  let q := (p.take i).concat hadj.symm
  have hlen : q.length = i + 1 := by simp [q, Walk.take_length, hi]
  have hcyc : q.IsCycle := by
    refine Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_, by omega⟩
    simpa [q, Walk.dropLast_concat] using hp.take i
  apply hb
  refine Finset.mem_image.mpr ⟨i + 1, hfin.mem_toFinset.mpr ?_, ?_⟩
  · exact ⟨⟨x, q, hcyc, hlen⟩, Nat.odd_iff.mpr (by omega)⟩
  · exact (congrArg Prod.snd heq).symm

private lemma finite_bound [Finite V] (hfin : G.oddCycleLengths.Finite)
    (hcard : G.oddCycleLengths.ncard ≤ k) : G.Colorable (2 * k + 2) := by
  classical
  let _ := Fintype.ofFinite V
  -- The uncoloured set only sees coloured vertices on the search stack.
  let Proper (s : Finset V) (c : V → Paint k) :=
    ∀ x ∉ s, ∀ y ∉ s, G.Adj x y → c x ≠ c y
  let Covers (s : Finset V) (l : List V) := ∀ x ∈ s, ∀ y ∉ s, G.Adj x y → y ∈ l
  let Stack (s : Finset V) (c : V → Paint k) :=
    ∃ (x r : V) (p : G.Walk x r), p.IsPath ∧ Covers s p.support ∧
      (∀ y ∈ p.support, y ∉ s) ∧
      ∀ i ≤ p.length, (c (p.getVert i)).1.val = (p.length - i) % 2
  have go (s : Finset V) (c : V → Paint k) (hc : Proper s c)
      (hs : Covers s [] ∨ Stack s c) : G.Colorable (2 * k + 2) := by
    induction s using Finset.strongInductionOn generalizing c with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · have h := (Coloring.mk (G := G) c fun {x y} hxy ↦
          hc x (by simp) y (by simp) hxy).colorable
        simpa [Paint, Nat.mul_add] using h
      have push {x r : V} (p : G.Walk x r) (hx : x ∈ s) (hp : p.IsPath)
          (hcov : Covers s p.support) (hout : ∀ y ∈ p.support, y ≠ x → y ∉ s)
          (hpar : ∀ i, 0 < i → i ≤ p.length →
            (c (p.getVert i)).1.val = (p.length - i) % 2) : G.Colorable (2 * k + 2) := by
        obtain ⟨a, ha, hvalid⟩ := fresh p hp hfin hcard c hpar
        apply ih (s.erase x) (Finset.erase_ssubset hx) (Function.update c x a)
        · intro y hy z hz hyz
          simp only [Finset.mem_erase, not_and] at hy hz
          by_cases h : y = x
          · subst y
            rw [Function.update_self, Function.update_of_ne hyz.ne']
            exact hvalid z (hcov x hx z (hz hyz.ne') hyz) hyz
          by_cases h' : z = x
          · subst z
            rw [Function.update_self, Function.update_of_ne h]
            exact (hvalid y (hcov x hx y (hy h) hyz.symm) hyz.symm).symm
          rw [Function.update_of_ne h, Function.update_of_ne h']
          exact hc y (hy h) z (hz h') hyz
        · refine Or.inr ⟨x, r, p, hp, ?_, ?_, ?_⟩
          · intro y hy z hz hyz
            by_cases h : z = x
            · subst z; exact p.start_mem_support
            exact hcov y (Finset.mem_of_mem_erase hy) z
              (fun hzs ↦ hz (Finset.mem_erase.mpr ⟨h, hzs⟩)) hyz
          · intro y hy hmem
            exact hout y hy (Finset.mem_erase.mp hmem).1 (Finset.mem_erase.mp hmem).2
          · intro i hi
            by_cases h : i = 0
            · simpa [h] using ha
            have hne : p.getVert i ≠ x := fun he ↦ h (hp.getVert_injOn hi (by simp)
              (he.trans p.getVert_zero.symm))
            rw [Function.update_of_ne hne]
            exact hpar i (Nat.pos_of_ne_zero h) hi
      have restart (h : Covers s []) : G.Colorable (2 * k + 2) := by
        refine push (.nil : G.Walk v v) hv .nil ?_ ?_ ?_
        · exact fun x hx y hy hxy ↦ False.elim (List.not_mem_nil (h x hx y hy hxy))
        · simp
        · intro i hi hle
          simp only [Walk.length_nil] at hle
          omega
      have next {x r : V} (p : G.Walk x r) (hp : p.IsPath)
          (hcov : Covers s p.support) (hout : ∀ y ∈ p.support, y ∉ s)
          (hpar : ∀ i ≤ p.length, (c (p.getVert i)).1.val = (p.length - i) % 2)
          (h : ∃ y ∈ s, G.Adj y x) : G.Colorable (2 * k + 2) := by
        obtain ⟨y, hy, hyx⟩ := h
        refine push (.cons hyx p) hy (hp.cons (fun h ↦ hout y h hy)) ?_ ?_ ?_
        · exact fun u hu z hz huz ↦ List.mem_cons_of_mem _ (hcov u hu z hz huz)
        · intro z hz hne
          exact hout z ((List.mem_cons.mp hz).resolve_left hne)
        · intro i hi hle
          cases i with
          | zero => omega
          | succ j => simpa using hpar j (by simpa using hle)
      rcases hs with h | ⟨x, r, p, hp, hcov, hout, hpar⟩
      · exact restart h
      induction p with
      | @nil x =>
        by_cases h : ∃ y ∈ s, G.Adj y x
        · exact next _ hp hcov hout hpar h
        · apply restart
          intro u hu z hz huz
          have hz' : z = x := by simpa using hcov u hu z hz huz
          exact False.elim (h ⟨u, hu, hz' ▸ huz⟩)
      | @cons x w r hxw p prev =>
        by_cases h : ∃ y ∈ s, G.Adj y x
        · exact next _ hp hcov hout hpar h
        · apply prev (by simpa using hp.tail)
          · intro u hu z hz huz
            exact (List.mem_cons.mp (hcov u hu z hz huz)).resolve_left
              (fun he ↦ h ⟨u, hu, he ▸ huz⟩)
          · exact fun z hz ↦ hout z (List.mem_cons_of_mem _ hz)
          · intro i hi
            simpa using hpar (i + 1) (by simpa using hi)
  exact go Finset.univ (fun _ ↦ (0, 0)) (by simp [Proper]) (.inl (by simp [Covers]))

private def Minimal (G : SimpleGraph V) (n : ℕ) : Prop :=
  ¬G.Colorable n ∧ ∀ x : V, ∃ c : V → Fin n,
    ∀ u v, u ≠ x → v ≠ x → G.Adj u v → c u ≠ c v

-- The two sides of a separation can be coloured independently, matching the
-- colours at the cut vertex by a permutation.
private lemma minimal_no_cut {n : ℕ} (hm : Minimal G n) (x : V) :
    (G.induce ({x} : Set V)ᶜ).Preconnected := by
  classical
  let J := G.induce ({x} : Set V)ᶜ
  intro a b
  by_contra hab
  obtain ⟨c, hc⟩ := hm.2 b
  obtain ⟨d, hd⟩ := hm.2 a
  let e := Equiv.swap (d x) (c x)
  let S (u : V) := ∃ h : u ∈ ({x} : Set V)ᶜ, J.Reachable a ⟨u, h⟩
  have ha : S a := ⟨a.property, .rfl⟩
  have hb : ¬S b := fun ⟨_, h⟩ ↦ hab h
  have step {u v} (hu : S u) (hv : ¬S v) (h : G.Adj u v) : v = x := by
    by_contra hne
    obtain ⟨hu', hreach⟩ := hu
    exact hv ⟨hne, hreach.trans (Adj.reachable (G := J) (v := ⟨v, hne⟩) h)⟩
  let f (u : V) := if S u then c u else e (d u)
  have mixed {u v} (hu : S u) (hv : ¬S v) (h : G.Adj u v) : f u ≠ f v := by
    have he := step hu hv h
    subst v
    have hx : x ≠ b.val := Ne.symm b.property
    simpa [f, hu, hv, e] using hc u x (fun he ↦ hb (he ▸ hu)) hx h
  refine hm.1 ⟨Coloring.mk f ?_⟩
  intro u v h
  by_cases hu : S u <;> by_cases hv : S v
  · simpa [f, hu, hv] using hc u v (fun he ↦ hb (he ▸ hu)) (fun he ↦ hb (he ▸ hv)) h
  · exact mixed hu hv h
  · exact (mixed hv hu h.symm).symm
  · simpa [f, hu, hv] using hd u v (fun he ↦ hu (he.symm ▸ ha)) (fun he ↦ hv (he.symm ▸ ha)) h

-- Paths indexed from the current vertex back towards the root. Values of f
-- after the n-th vertex are irrelevant.
private structure Line (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop where
  inj : ∀ {i j : ℕ}, i < n → j < n → f i = f j → i = j
  step : ∀ i, i + 1 < n → G.Adj (f i) (f (i + 1))

private structure Ring (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop extends Line G n f where
  close : G.Adj (f (n - 1)) (f 0)

variable {n a d : ℕ} {f g : ℕ → V}

private lemma Line.segment (h : Line G n f) {s m : ℕ} (hle : s + m ≤ n) :
    Line G m (fun i ↦ f (s + i)) := by
  constructor
  · intro i j hi hj he
    exact Nat.add_left_cancel (h.inj (i := s + i) (j := s + j) (by omega) (by omega) he)
  · intro i hi
    exact h.step (s + i) (by omega)

private lemma Line.near (h : Line G n f) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hor : i + 1 = j ∨ j + 1 = i) : G.Adj (f i) (f j) := by
  rcases hor with rfl | rfl
  · exact h.step _ hj
  · exact (h.step _ hi).symm

private lemma Ring.odd (h : Ring G n f) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    n ∈ G.oddCycleLengths := by
  let l := List.ofFn (fun i : Fin n ↦ f i)
  have hl : l.length = n := List.length_ofFn
  have hne : l ≠ [] := by intro he; simp [he] at hl; omega
  have hnd : l.Nodup := List.nodup_ofFn_ofInjective
    (fun i j he ↦ Fin.ext (h.inj i.isLt j.isLt he))
  have hc : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [l, List.getElem_ofFn]
    exact h.step i (by omega)
  let p := Walk.ofSupport l hne hc
  have hp : p.IsPath := Walk.IsPath.mk' (by simpa [p] using hnd)
  have he : G.Adj (l.getLast hne) (l.head hne) := by
    simp only [List.getLast_eq_getElem, List.head_eq_getElem, l, List.getElem_ofFn,
      List.length_ofFn]
    exact h.close
  let q := p.concat he
  have hlen : q.length = n := by simp [q, p, Walk.length_ofSupport, hl]; omega
  refine ⟨⟨_, q, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_, by omega⟩,
    hlen⟩, Nat.odd_iff.mpr ho⟩
  simpa [q, Walk.dropLast_concat] using hp

private lemma Line.between (h : Line G n f) {i j : ℕ} (hi : 0 < i) (hij : i < j)
    (hj : j < n) (h₁ : G.Adj (f 0) (f i)) (h₂ : G.Adj (f 0) (f j))
    (ho : (j - i) % 2 = 1) : j - i + 2 ∈ G.oddCycleLengths := by
  let t (r : ℕ) := if r = 0 then 0 else i + r - 1
  have ht (r) (hr : r < j - i + 2) : t r < n := by unfold t; split <;> omega
  have hr : Ring G (j - i + 2) (fun r ↦ f (t r)) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro r s h₁ h₂ he
      have := h.inj (ht r h₁) (ht s h₂) he
      unfold t at this
      split_ifs at this <;> omega
    · intro r hr
      by_cases hz : r = 0
      · simpa [t, hz] using h₁
      apply h.near (ht r (by omega)) (ht (r + 1) hr)
      simp only [t, ite_eq_right hz, ite_eq_right (Nat.succ_ne_zero r)]
      omega
    · have : t (j - i + 2 - 1) = j := by unfold t; split <;> omega
      rw [this]
      exact h₂.symm
  exact hr.odd (by omega) (by omega)

-- The possible positive even back-edge spans.
private structure Spans (G : SimpleGraph V) (k a d : ℕ) (E : Finset ℕ) : Prop where
  mem : ∀ i, i ∈ E ↔ i + 1 ∈ G.oddCycleLengths
  size : E.card = k
  lo : a ∈ E
  hi : d ∈ E
  bounds : ∀ i ∈ E, 2 ≤ a ∧ a ≤ i ∧ i ≤ d ∧ i % 2 = 0

variable {E : Finset ℕ}

private lemma Spans.back (s : Spans G k a d E) (h : Line G n f) {i : ℕ}
    (hi : i < n) (he : i % 2 = 0) (ha : G.Adj (f 0) (f i)) : i ∈ E := by
  have hne : i ≠ 0 := fun he ↦ ha.ne (by rw [he])
  have hr : Ring G (i + 1) f := ⟨⟨fun hu hv ↦ h.inj (hu.trans_le hi) (hv.trans_le hi),
    fun j hj ↦ h.step j (hj.trans_le hi)⟩, ha.symm⟩
  exact (s.mem i).mpr (hr.odd (by omega) (by omega))

private lemma Spans.other (s : Spans G k a d E) (h : Line G n f) (ha : a < n)
    (hea : G.Adj (f 0) (f a)) {i : ℕ} (hi : i < n) (ho : i % 2 = 1)
    (he : G.Adj (f 0) (f i)) : i = 1 ∨ ∃ e ∈ E, i = a + e - 1 := by
  obtain ⟨hlo, _, _, heven⟩ := s.bounds a s.lo
  by_cases hi' : i = 1
  · exact .inl hi'
  by_cases hia : i < a
  · have hmem : a - i + 1 ∈ E := (s.mem _).mpr
      (h.between (by omega) hia ha he hea (by omega))
    have := s.bounds _ hmem
    omega
  exact .inr ⟨i - a + 1, (s.mem _).mpr
    (h.between (by omega) (by omega) hi hea he (by omega)), by omega⟩

private lemma Spans.no_long (s : Spans G k a d E) (h : Ring G (d + 3) f) : False := by
  have hd := s.bounds d s.hi
  have hmem : d + 2 ∈ E := (s.mem _).mpr (h.odd (by omega) (by omega))
  have := s.bounds _ hmem
  omega

-- Three chords of maximum even span meeting a single interval give a cycle
-- two longer, by replacing two sections by the intermediate chords.
private lemma Spans.three (s : Spans G k a d E) (h : Line G n f) {i j : ℕ}
    (hi : 0 < i) (hij : i < j) (hj : j ≤ d) (hn : j + d < n)
    (hx : G.Adj (f 0) (f d)) (hy : G.Adj (f i) (f (i + d)))
    (hz : G.Adj (f j) (f (j + d))) : False := by
  let t (r : ℕ) := if r ≤ i then r else if r ≤ j + 1 then r - 1 + d else r - 2
  have ht (r) (hr : r < d + 3) : t r < n := by unfold t; split_ifs <;> omega
  apply s.no_long (f := fun r ↦ f (t r))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro r u hr hu he
    have := h.inj (ht r hr) (ht u hu) he
    unfold t at this
    split_ifs at this <;> omega
  · intro r hr
    by_cases hri : r = i
    · subst r
      simpa [t, hij.le] using hy
    by_cases hrj : r = j + 1
    · subst r
      have hleft : t (j + 1) = j + d := by unfold t; split_ifs <;> omega
      have hright : t (j + 1 + 1) = j := by unfold t; split_ifs <;> omega
      rw [hleft, hright]
      exact hz.symm
    apply h.near (ht r (by omega)) (ht _ hr)
    unfold t
    split_ifs <;> omega
  · have he : t (d + 3 - 1) = d := by unfold t; split_ifs <;> omega
    rw [he, show t 0 = 0 by simp [t]]
    exact hx.symm

private def Hit (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (i : ℕ) : Prop :=
  i < n ∧ G.Adj (f 0) (f i)

private def Full (G : SimpleGraph V) (a : ℕ) (E : Finset ℕ) (n : ℕ) (f : ℕ → V) : Prop :=
  ∀ e ∈ E, Hit G n f e ∧ Hit G n f (a + e - 1)

private lemma Spans.full_all (s : Spans G k 2 d E) (h : Line G n f)
    (hu : Full G 2 E n f) (i : ℕ) (hi : 0 < i) (hle : i ≤ d + 1) : G.Adj (f 0) (f i) := by
  have hthree : Hit G n f 3 := (hu 2 s.lo).2
  have all (e : ℕ) (he : e ∈ E) : ∀ j : ℕ, 0 < j → j ≤ e + 1 → G.Adj (f 0) (f j) := by
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      intro j hj hje
      obtain ⟨h₁, h₂⟩ := hu e he
      have heb := s.bounds _ he
      by_cases hj1 : j = 1
      · subst j; exact h.step 0 (by have := h₁.1; omega)
      by_cases hje' : j < e
      · have he' : e - 2 ∈ E := by
          have hmem := h.between (i := 3) (j := e) (by omega) (by omega)
            h₁.1 hthree.2 h₁.2 (by omega)
          rw [s.mem, show e - 2 + 1 = e - 3 + 2 by omega]
          exact hmem
        exact ih (e - 2) (by omega) he' j hj (by omega)
      rcases show j = e ∨ j = 2 + e - 1 by omega with rfl | rfl
      · exact h₁.2
      · exact h₂.2
  exact all d s.hi i hi hle

private lemma Ring.rotate (h : Ring G n f) (u : ℕ) (hu : u < n) :
    Ring G n (fun i ↦ f (if i + u < n then i + u else i + u - n)) := by
  let t (i : ℕ) := if i + u < n then i + u else i + u - n
  have ht (i) (hi : i < n) : t i < n := by unfold t; split <;> omega
  have next {i j : ℕ} (hi : i < n) (hj : j < n) (hv : i + 1 = j ∨ i + 1 = n ∧ j = 0) :
      G.Adj (f (t i)) (f (t j)) := by
    by_cases ha : t i + 1 = t j
    · exact h.near (ht _ hi) (ht _ hj) (.inl ha)
    have hb : t i = n - 1 ∧ t j = 0 := by unfold t at *; split_ifs at * <;> omega
    rw [hb.1, hb.2]
    exact h.close
  refine ⟨⟨?_, fun i hi ↦ next (by omega) hi (.inl rfl)⟩, next (by omega) (by omega)
    (.inr ⟨by omega, rfl⟩)⟩
  intro i j hi hj he
  have eq := h.inj (ht _ hi) (ht _ hj) he
  unfold t at eq
  split_ifs at eq <;> omega

private lemma Spans.good_rotation (s : Spans G k a d E)
    (hfree : ¬(completeGraph (Fin (2 * k + 2))).IsContained G)
    (h : Ring G (a + d) f) (hfull : Full G a E (a + d) f) :
    ∃ g, Ring G (a + d) g ∧ ¬Full G a E (a + d) g ∧
      ∃ r, Ring G (d + 1) r ∧ ∀ j ≤ d, ∃ i < a + d, r j = g i := by
  have ha := s.bounds a s.lo
  have hd := s.bounds d s.hi
  let t (u i : ℕ) := if i + u < a + d then i + u else i + u - (a + d)
  let g (u i : ℕ) := f (t u i)
  have hr (u) (hu : u < a + d) : Ring G (a + d) (g u) := h.rotate u hu
  by_contra hn
  have hall (u) (hu : u < a + d) : Full G a E (a + d) (g u) := by
    by_contra hno
    apply hn
    refine ⟨g u, hr u hu, hno, f, ⟨?_, (hfull _ s.hi).1.2.symm⟩, ?_⟩
    · exact ⟨fun hi hj ↦ h.inj (hi.trans_le (by omega)) (hj.trans_le (by omega)),
        fun i hi ↦ h.step i (by omega)⟩
    · intro j hj
      let i := if j < u then j + (a + d) - u else j - u
      have he : t u i = j := by unfold t i; split_ifs <;> omega
      exact ⟨i, by unfold i; split <;> omega, by simp [g, he]⟩
  by_cases htwo : a = 2
  · subst a
    have hbound : 2 * k + 2 ≤ 2 + d := by
      have sub : E ⊆ (Finset.range (d / 2)).image (fun i ↦ 2 * (i + 1)) := by
        intro i hi
        have hi' := s.bounds i hi
        exact Finset.mem_image.mpr ⟨i / 2 - 1, Finset.mem_range.mpr (by omega), by omega⟩
      have hc := (Finset.card_le_card sub).trans Finset.card_image_le
      rw [s.size, Finset.card_range] at hc
      omega
    have hcl {i j} (hi : i < 2 + d) (hj : j < 2 + d) (hne : i ≠ j) : G.Adj (f i) (f j) := by
      let l := if i < j then j - i else 2 + d + j - i
      have he : t i l = j := by unfold t l; split_ifs <;> omega
      have he' : t i 0 = i := by simp [t, hi]
      have H := s.full_all (hr i hi).toLine (hall i hi) l
        (by unfold l; split <;> omega) (by unfold l; split <;> omega)
      simpa only [g, he, he'] using H
    apply hfree
    refine ⟨⟨⟨fun i ↦ f i.val, ?_⟩, ?_⟩⟩
    · intro i j hij
      exact hcl (i.isLt.trans_le hbound) (j.isLt.trans_le hbound) (mt Fin.ext hij)
    · intro i j he
      exact Fin.ext (h.inj (i.isLt.trans_le hbound) (j.isLt.trans_le hbound) he)
  · have hedge (i : ℕ) (hi : i ≤ 2) : G.Adj (f i) (f (i + d)) := by
      have hl : i < a + d := by omega
      have ht : t i d = i + d := by unfold t; split <;> omega
      have ht' : t i 0 = i := by simp [t, hl]
      simpa only [g, ht, ht'] using (hall i hl d s.hi).1.2
    exact s.three h.toLine (i := 1) (j := 2) (by omega) (by omega) (by omega) (by omega)
      (by simpa using hedge 0 (by omega)) (hedge 1 (by omega)) (hedge 2 le_rfl)

private def Meets (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ x y : ℕ → V, Ring G (d + 1) x → Ring G (d + 1) y →
    ∃ i ≤ d, ∃ j ≤ d, x i = y j

private def Chord (G : SimpleGraph V) (d n : ℕ) (f : ℕ → V) (i : ℕ) : Prop :=
  i + d < n ∧ G.Adj (f i) (f (i + d))

private lemma Line.ring (h : Line G n f) {i : ℕ} (hi : Chord G d n f i) :
    Ring G (d + 1) (fun j ↦ f (i + j)) := by
  refine ⟨h.segment (by have := hi.1; omega), ?_⟩
  simpa using hi.2.symm

private lemma Spans.single (s : Spans G k a d E) (hm : Meets G d) (h : Line G (n + 1) f)
    (hz : Hit G (n + 1) f d) {i j : ℕ} (hi : Chord G d n (fun r ↦ f (r + 1)) i)
    (hj : Chord G d n (fun r ↦ f (r + 1)) j) : i = j := by
  have hz' : Chord G d (n + 1) f 0 := by simpa [Chord, Hit] using hz
  have shift {l} (hl : Chord G d n (fun r ↦ f (r + 1)) l) : Chord G d (n + 1) f (l + 1) := by
    simpa [Chord, Nat.add_right_comm l 1 d] using hl
  have lim {l} (hl : Chord G d (n + 1) f (l + 1)) : l + 1 ≤ d := by
    obtain ⟨u, hu, v, hv, he⟩ := hm _ _ (h.ring hz') (h.ring hl)
    have := h.inj (i := 0 + u) (j := l + 1 + v) (by have := hz'.1; omega)
      (by have := hl.1; omega) he
    omega
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact False.elim (s.three h (Nat.succ_pos i) (Nat.succ_lt_succ hlt) (lim (shift hj))
      (shift hj).1 hz.2 (shift hi).2 (shift hj).2)
  · exact he
  · exact False.elim (s.three h (Nat.succ_pos j) (Nat.succ_lt_succ hgt) (lim (shift hi))
      (shift hi).1 hz.2 (shift hj).2 (shift hi).2)

-- A seed ring is already coloured before searching off it. If a path meets it,
-- the part from the first meeting to the root is a suffix of the seed.
private def Follows (m : ℕ) (g : ℕ → V) (n : ℕ) (f : ℕ → V) : Prop :=
  ∀ i < n, ∀ j < m, f i = g j → n - i = m - j ∧ ∀ l, i ≤ l → l < n → f l = g (j + l - i)

private lemma Spans.outside (s : Spans G k a d E) (hm : Meets G d)
    (hr : Ring G (a + d) g) (hgood : ¬Full G a E (a + d) g)
    (hsub : ∃ r, Ring G (d + 1) r ∧ ∀ j ≤ d, ∃ i < a + d, r j = g i)
    (h : Line G n f) (hf : Follows (a + d) g n f) : ¬Full G a E n f := by
  intro hu
  have ha := s.bounds a s.lo
  have hd := s.bounds d s.hi
  obtain ⟨⟨hdn, had⟩, hmn, ham⟩ := hu _ s.hi
  have hx : ∀ j < a + d, f 0 ≠ g j := by
    intro j hj he
    obtain ⟨hlen, heq⟩ := hf 0 (by omega) j hj he
    have hj' : j = 0 := by omega
    subst j
    have eq (i) (hi : i < n) : f i = g i := by simpa using heq i (by omega) hi
    have hit (i) (h : Hit G n f i) : Hit G (a + d) g i :=
      ⟨by have := h.1; omega, by rw [← eq i h.1, ← he]; exact h.2⟩
    exact hgood fun i hi ↦ ⟨hit i (hu i hi).1, hit _ (hu i hi).2⟩
  obtain ⟨r, hr', sub⟩ := hsub
  have hc : Chord G d n f 0 := by simpa [Chord] using And.intro hdn had
  obtain ⟨i, hi, j, hj, he⟩ := hm _ _ (h.ring hc) hr'
  obtain ⟨l, hl, hl'⟩ := sub j hj
  obtain ⟨hlen, heq⟩ := hf i (by omega) l hl (by simpa using he.trans hl')
  let u := l + d - i
  have hu' : u + (a - 1) < a + d := by unfold u; omega
  have hedge : G.Adj (f 0) (g u) := by rw [← heq d hi hdn]; exact had
  have hedge' : G.Adj (f 0) (g (u + (a - 1))) := by
    rw [show u + (a - 1) = l + (a + d - 1) - i by unfold u; omega,
      ← heq _ (by omega) hmn]
    exact ham
  let t (q : ℕ) := if q + (u + (a - 1)) < a + d then q + (u + (a - 1))
    else q + (u + (a - 1)) - (a + d)
  have hrot : Ring G (a + d) (fun q ↦ g (t q)) := hr.rotate _ hu'
  have ht (q) (hq : q ≤ d + 1) : t q < a + d := by unfold t; split <;> omega
  let z (q : ℕ) := if q = 0 then f 0 else g (t (q - 1))
  apply s.no_long (f := z)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q w hq hw he
    unfold z at he
    split_ifs at he
    · omega
    · exact False.elim (hx _ (ht _ (by omega)) he)
    · exact False.elim (hx _ (ht _ (by omega)) he.symm)
    · have := hrot.inj (i := q - 1) (j := w - 1) (by omega) (by omega) he
      omega
  · intro q hq
    cases q with
    | zero => simpa [z, t, hu'] using hedge'
    | succ q => exact hrot.step q (by omega)
  · have he : t (d + 1) = u := by unfold t; split <;> omega
    change G.Adj (g (t (d + 1))) (f 0)
    rw [he]
    exact hedge.symm

private abbrev Ink (k : ℕ) := Fin (2 * k + 1)

private def FreeAt (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (c : V → Ink k) (b : Ink k) :=
  ∀ i, Hit G n f i → b ≠ c (f i)

private lemma Spans.missing (s : Spans G k a d E) (h : Line G n f) (hu : ¬Full G a E n f)
    (he : ∀ i ∈ E, Hit G n f i) (c : V → Ink k) : ∃ b, FreeAt G n f c b := by
  classical
  have hob : ∃ i ∈ E, ¬Hit G n f (a + i - 1) := by
    by_contra! hhit
    exact hu fun i hi ↦ ⟨he _ hi, hhit _ hi⟩
  obtain ⟨i, hi, hmiss⟩ := hob
  let cols := insert (c (f 1)) ((E.image fun t ↦ c (f t)) ∪
    ((E.erase i).image fun t ↦ c (f (a + t - 1))))
  have hlt : cols.card < (Finset.univ : Finset (Ink k)).card := by
    have h1 : (E.image fun t ↦ c (f t)).card ≤ k := Finset.card_image_le.trans s.size.le
    have h2 : ((E.erase i).image fun t ↦ c (f (a + t - 1))).card < k :=
      Finset.card_image_le.trans_lt ((Finset.card_lt_card (Finset.erase_ssubset hi)).trans_le
        s.size.le)
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (Nat.succ_lt_succ
      ((Finset.card_union_le _ _).trans_lt (by omega)))
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨b, fun j hj heq ↦ hb ?_⟩
  rw [heq, Finset.mem_insert, Finset.mem_union]
  by_cases heven : j % 2 = 0
  · exact .inr (.inl (Finset.mem_image_of_mem _ (s.back h hj.1 heven hj.2)))
  obtain ⟨ha, hea⟩ := he _ s.lo
  rcases s.other h ha hea hj.1 (by omega) hj.2 with rfl | ⟨t, ht, rfl⟩
  · exact .inl rfl
  · have hne : t ≠ i := by rintro rfl; exact hmiss hj
    exact .inr (.inr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, ht⟩)))

private lemma Spans.blocked (s : Spans G k a d E) (h : Line G n f) (c : V → Ink k)
    (A : Finset (Ink k)) (hA : A.card = k)
    (hodd : ∀ i < n, i % 2 = 1 → c (f i) ∉ A)
    (hb : ¬∃ b ∈ A, FreeAt G n f c b) :
    (∀ i ∈ E, Hit G n f i) ∧ ∀ i ∈ E, c (f i) ∈ A := by
  classical
  let U := E.filter (Hit G n f)
  have hsub : A ⊆ U.image (fun i ↦ c (f i)) := by
    intro b hmem
    have hnot : ¬FreeAt G n f c b := fun h ↦ hb ⟨b, hmem, h⟩
    unfold FreeAt at hnot
    push Not at hnot
    obtain ⟨i, hi, rfl⟩ := hnot
    have he : i % 2 = 0 := by by_contra ho; exact hodd i hi.1 (by omega) hmem
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨s.back h hi.1 he hi.2, hi⟩)
  have hsize := (Finset.card_le_card hsub).trans Finset.card_image_le
  have heq : U = E := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by rw [s.size, ← hA]; exact hsize)
  have hAeq := Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le.trans
    (by rw [heq, s.size, hA]))
  constructor
  · exact fun i hi ↦ (Finset.mem_filter.mp (show i ∈ U from heq.symm ▸ hi)).2
  · intro i hi
    rw [hAeq, heq]
    exact Finset.mem_image_of_mem _ hi

-- The common ink z may appear on either parity. Each parity using it has
-- to pay for that use by a distinct maximum-span chord.
private def Budget (G : SimpleGraph V) (d n : ℕ) (f : ℕ → V) (c : V → Ink k) :=
  ∃ (A B : Finset (Ink k)) (z : Ink k), A.card = k ∧ B.card = k ∧ Disjoint A B ∧
    z ∉ A ∧ z ∉ B ∧
    (∀ i < n, i % 2 = 0 → c (f i) ∈ A ∨ c (f i) = z) ∧
    (∀ i < n, i % 2 = 1 → c (f i) ∈ B ∨ c (f i) = z) ∧
    (∀ i < n, c (f i) = z → ∃ j, Chord G d n f j) ∧
    (∀ i < n, ∀ j < n, c (f i) = z → c (f j) = z → i % 2 ≠ j % 2 →
      ∃ u v, Chord G d n f u ∧ Chord G d n f v ∧ u ≠ v)

private lemma budget_zero (G : SimpleGraph V) (d : ℕ) (f : ℕ → V) (c : V → Ink k) :
    Budget G d 0 f c := by
  let A := (Finset.univ : Finset (Ink k)).filter (fun i ↦ i.val < k)
  let B := (Finset.univ : Finset (Ink k)).filter (fun i ↦ k ≤ i.val ∧ i.val < 2 * k)
  have hA : A.card = k := by
    rw [show A = Finset.Iio (⟨k, by omega⟩ : Ink k) by ext; simp [A, Fin.lt_def]]
    simp
  have hB : B.card = k := by
    rw [show B = Finset.Ico (⟨k, by omega⟩ : Ink k) (⟨2 * k, by omega⟩ : Ink k) by
      ext; simp [B, Fin.lt_def, Fin.le_def]]
    simp; omega
  refine ⟨A, B, ⟨2 * k, by omega⟩, hA, hB, Finset.disjoint_left.mpr ?_, ?_, ?_,
    by simp, by simp, by simp, by simp⟩
  · intro x hx hy
    simp [A, B] at hx hy
    omega
  · simp [A]; omega
  · simp [B]

private lemma Spans.choose [DecidableEq V] (s : Spans G k a d E) (hm : Meets G d)
    (h : Line G (n + 1) f) (hgood : ¬Full G a E (n + 1) f) (c : V → Ink k)
    (ht : Budget G d n (fun i ↦ f (i + 1)) c) :
    ∃ b, FreeAt G (n + 1) f c b ∧ Budget G d (n + 1) f (Function.update c (f 0) b) := by
  classical
  obtain ⟨B, A, z, hB, hA, hd, hzB, hzA, hodd, heven, hone, htwo⟩ := ht
  have upd (b : Ink k) (i : ℕ) (hi : i < n) :
      Function.update c (f 0) b (f (i + 1)) = c (f (i + 1)) :=
    Function.update_of_ne (fun he ↦ Nat.succ_ne_zero i (h.inj (by omega) (by omega) he)) _ _
  have shift {i : ℕ} (hi : Chord G d n (fun r ↦ f (r + 1)) i) :
      Chord G d (n + 1) f (i + 1) := by
    simpa [Chord, Nat.add_right_comm i 1 d] using hi
  have out (i) (hi : i < n + 1) (ho : i % 2 = 1) : c (f i) ∉ A := by
    cases i with
    | zero => omega
    | succ i =>
      rcases hodd i (by omega) (by omega) with hin | he
      · exact Finset.disjoint_left.mp hd hin
      · exact he ▸ hzA
  by_cases hbase : ∃ b ∈ A, FreeAt G (n + 1) f c b
  · obtain ⟨b, hb, hf⟩ := hbase
    refine ⟨b, hf, A, B, z, hA, hB, hd.symm, hzA, hzB, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i) hi ho
      · exact .inl (by simpa using hb)
      · rw [upd b i (by omega)]
        exact heven i (by omega) (by omega)
    · rintro (_ | i) hi ho
      · omega
      · rw [upd b i (by omega)]
        exact hodd i (by omega) (by omega)
    · rintro (_ | i) hi he
      · rw [Function.update_self] at he; exact False.elim (hzA (he ▸ hb))
      · rw [upd b i (by omega)] at he
        obtain ⟨j, hj⟩ := hone i (by omega) he
        exact ⟨_, shift hj⟩
    · rintro (_ | i) hi (_ | j) hj he he' hne
      · omega
      · rw [Function.update_self] at he; exact False.elim (hzA (he ▸ hb))
      · rw [Function.update_self] at he'; exact False.elim (hzA (he' ▸ hb))
      · rw [upd b i (by omega)] at he
        rw [upd b j (by omega)] at he'
        obtain ⟨u, v, hu, hv, huv⟩ := htwo i (by omega) j (by omega) he he' (by omega)
        exact ⟨_, _, shift hu, shift hv, by omega⟩
  obtain ⟨hall, home⟩ := s.blocked h c A hA out hbase
  have hzero : Chord G d (n + 1) f 0 := by simpa [Chord, Hit] using hall d s.hi
  have hin (i) (hi : Hit G (n + 1) f i) (he : i % 2 = 0) : c (f i) ∈ A :=
    home _ (s.back h hi.1 he hi.2)
  by_cases hz : FreeAt G (n + 1) f c z
  · refine ⟨z, hz, A, B, z, hA, hB, hd.symm, hzA, hzB, ?_, ?_, fun _ _ _ ↦ ⟨0, hzero⟩, ?_⟩
    · rintro (_ | i) hi ho
      · exact .inr (by simp)
      · rw [upd z i (by omega)]
        exact heven i (by omega) (by omega)
    · rintro (_ | i) hi ho
      · omega
      · rw [upd z i (by omega)]
        exact hodd i (by omega) (by omega)
    · have old (i) (hi : i < n + 1) (hpos : 0 < i)
          (he : Function.update c (f 0) z (f i) = z) :
          ∃ u v, Chord G d (n + 1) f u ∧ Chord G d (n + 1) f v ∧ u ≠ v := by
        cases i with
        | zero => omega
        | succ j =>
          rw [upd z j (by omega)] at he
          obtain ⟨l, hl⟩ := hone j (by omega) he
          exact ⟨_, _, hzero, shift hl, by omega⟩
      intro i hi j hj hi' hj' hne
      by_cases hpos : 0 < i
      · exact old i hi hpos hi'
      · exact old j hj (by omega) hj'
  unfold FreeAt at hz
  push Not at hz
  obtain ⟨l, hl, hel⟩ := hz
  have hlo : l % 2 = 1 := by
    by_contra hnot
    exact hzA (hel.symm ▸ hin l hl (by omega))
  obtain _ | l := l
  · omega
  have hln : l < n := by have := hl.1; omega
  obtain ⟨j, hj⟩ := hone l hln hel.symm
  have hown (i) (hi : i < n) (ho : i % 2 = 1) : c (f (i + 1)) ∈ A := by
    refine (heven i hi ho).resolve_right fun he ↦ ?_
    obtain ⟨u, v, hu, hv, hne⟩ := htwo i hi l hln he hel.symm (by omega)
    exact hne (s.single hm h (hall d s.hi) hu hv)
  obtain ⟨b, hb⟩ := s.missing h hgood hall c
  have hbA : b ∉ A := fun hmem ↦ hbase ⟨_, hmem, hb⟩
  have hbz : b ≠ z := fun he ↦ hb _ hl (he.trans hel)
  have hbB : b ∈ B := by
    have heq : insert z (A ∪ B) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hzA, hzB]), Finset.card_union_of_disjoint hd.symm,
        hA, hB, Fintype.card_fin]
      omega
    have : b ∈ insert z (A ∪ B) := by simp [heq]
    simpa [hbz, hbA] using this
  let B' := insert z (B.erase b)
  refine ⟨b, hb, A, B', b, hA, ?_, ?_, hbA, by simp [B', hbz], ?_, ?_,
    fun _ _ _ ↦ ⟨0, hzero⟩, fun _ _ _ _ _ _ _ ↦ ⟨_, _, hzero, shift hj, by omega⟩⟩
  · rw [show B' = _ from rfl, Finset.card_insert_of_notMem (by simp [hzB]),
      Finset.card_erase_of_mem hbB]
    have := Finset.card_pos.mpr (show B.Nonempty from ⟨b, hbB⟩)
    omega
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    rcases Finset.mem_insert.mp hx' with rfl | hmem
    · exact hzA hx
    · exact Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase hmem) hx
  · rintro (_ | i) hi ho
    · exact .inr (by simp)
    · rw [upd b i (by omega)]
      exact .inl (hown i (by omega) (by omega))
  · rintro (_ | i) hi ho
    · omega
    · rw [upd b i (by omega)]
      by_cases he : c (f (i + 1)) = b
      · exact .inr he
      · exact .inl (Finset.mem_insert.mpr ((hodd i (by omega) (by omega)).symm.imp_right
          (fun hm ↦ Finset.mem_erase.mpr ⟨he, hm⟩)))

private lemma Budget.congr {c c' : V → Ink k} (h : Budget G d n f c)
    (he : ∀ i < n, c (f i) = c' (f i)) : Budget G d n f c' := by
  obtain ⟨A, B, z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  exact ⟨A, B, z, h₁, h₂, h₃, h₄, h₅, fun i hi ↦ he i hi ▸ h₆ i hi,
    fun i hi ↦ he i hi ▸ h₇ i hi, fun i hi ↦ he i hi ▸ h₈ i hi,
    fun i hi j hj a b ↦ h₉ i hi j hj ((he i hi).trans a) ((he j hj).trans b)⟩

private def Safe (G : SimpleGraph V) (d n : ℕ) (f : ℕ → V) (c : V → Ink k) : Prop :=
  ∀ r ≤ n, Budget G d (n - r) (fun i ↦ f (i + r)) c

private def Paints (G : SimpleGraph V) (U : Finset V) (c : V → Ink k) : Prop :=
  ∀ x ∉ U, ∀ y ∉ U, G.Adj x y → c x ≠ c y

private def Boundary (G : SimpleGraph V) (U : Finset V) (n : ℕ) (f : ℕ → V) : Prop :=
  (∀ i < n, f i ∉ U) ∧ ∀ x ∈ U, ∀ y ∉ U, G.Adj x y → ∃ i < n, y = f i

private lemma Spans.push [DecidableEq V] (s : Spans G k a d E) (hm : Meets G d)
    (h : Line G (n + 1) f) (hgood : ¬Full G a E (n + 1) f) {U : Finset V}
    {c : V → Ink k} (hc : Paints G U c) (hx : f 0 ∈ U)
    (hb : Boundary G U n (fun i ↦ f (i + 1)))
    (hs : Safe G d n (fun i ↦ f (i + 1)) c) :
    Boundary G (U.erase (f 0)) (n + 1) f ∧
      ∃ c' : V → Ink k, Paints G (U.erase (f 0)) c' ∧ Safe G d (n + 1) f c' := by
  obtain ⟨b, hfree, hbudget⟩ := s.choose hm h hgood c (hs 0 (by omega))
  have free {y} (hy : y ∉ U) (he : G.Adj (f 0) y) : b ≠ c y := by
    obtain ⟨i, hi, rfl⟩ := hb.2 _ hx _ hy he
    exact hfree _ ⟨by omega, he⟩
  refine ⟨⟨?_, ?_⟩, Function.update c (f 0) b, ?_, ?_⟩
  · rintro (_ | i) hi
    · simp
    · exact fun he ↦ hb.1 i (by omega) (Finset.mem_of_mem_erase he)
  · intro x hx' y hy he
    by_cases hey : y = f 0
    · exact ⟨0, by omega, hey⟩
    obtain ⟨i, hi, hi'⟩ := hb.2 x (Finset.mem_of_mem_erase hx') y
      (fun hu ↦ hy (Finset.mem_erase.mpr ⟨hey, hu⟩)) he
    exact ⟨i + 1, by omega, hi'⟩
  · intro x hx' y hy he
    simp only [Finset.mem_erase, not_and] at hx' hy
    by_cases h₁ : x = f 0
    · subst x
      simpa [Function.update_of_ne he.ne'] using free (hy he.ne') he
    by_cases h₂ : y = f 0
    · subst y
      simpa [Function.update_of_ne h₁] using (free (hx' h₁) he.symm).symm
    simpa [Function.update_of_ne h₁, Function.update_of_ne h₂] using hc _ (hx' h₁) _ (hy h₂) he
  · rintro (_ | r) hr
    · exact hbudget
    · rw [Nat.add_sub_add_right]
      apply (hs r (by omega)).congr
      intro i hi
      have hne : f (i + r + 1) ≠ f 0 := fun he ↦ hb.1 _ (by omega) (he.symm ▸ hx)
      exact (Function.update_of_ne hne _ _).symm

private def pushVertex (x : V) (f : ℕ → V) : ℕ → V
  | 0 => x
  | i + 1 => f i

private lemma Line.prepend {x : V} (h : Line G n f) (hx : ∀ i < n, x ≠ f i)
    (ha : 0 < n → G.Adj x (f 0)) : Line G (n + 1) (pushVertex x f) := by
  constructor
  · rintro (_ | i) (_ | j) hi hj he
    · rfl
    · exact False.elim (hx j (by omega) he)
    · exact False.elim (hx i (by omega) he.symm)
    · exact congrArg Nat.succ (h.inj (by omega) (by omega) he)
  · rintro (_ | i) hi
    · exact ha (by omega)
    · exact h.step i (by omega)

private lemma Spans.search [Finite V] (s : Spans G k a d E) (hm : Meets G d)
    {m : ℕ} (g : ℕ → V) (hok : ∀ l v, Line G l v → Follows m g l v → ¬Full G a E l v)
    (U : Finset V) (c : V → Ink k) (hc : Paints G U c) (hseed : ∀ i < m, g i ∉ U)
    (n : ℕ) (f : ℕ → V) (h : Line G n f) (hf : Follows m g n f)
    (hb : Boundary G U n f) (hs : Safe G d n f c) : G.Colorable (2 * k + 1) := by
  classical
  induction U using Finset.strongInductionOn generalizing c n f with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨Coloring.mk c fun {_ _} he ↦ hc _ (by simp) _ (by simp) he⟩
    have extend {l : ℕ} {q : ℕ → V} (hq : Line G l q) (hqf : Follows m g l q)
        (hqb : Boundary G U l q) (hqs : Safe G d l q c)
        (x : V) (hx : x ∈ U) (he : 0 < l → G.Adj x (q 0)) : G.Colorable (2 * k + 1) := by
      let z := pushVertex x q
      have hz := hq.prepend (x := x) (fun i hi he ↦ hqb.1 i hi (he ▸ hx)) he
      have hzf : Follows m g (l + 1) z := by
        rintro (_ | i) hi j hj heq
        · exact False.elim (hseed _ hj (heq ▸ (show z 0 ∈ U from hx)))
        · obtain ⟨he', hrest⟩ := hqf i (by omega) j hj heq
          refine ⟨by omega, ?_⟩
          rintro (_ | u) hu hu'
          · omega
          · have hsub : j + (u + 1) - (i + 1) = j + u - i := by omega
            rw [hsub]
            exact hrest u (by omega) (by omega)
      obtain ⟨hb', c', hc', hs'⟩ := s.push hm hz (hok _ z hz hzf) hc hx hqb hqs
      exact ih _ (Finset.erase_ssubset hx) c' hc'
        (fun i hi he ↦ hseed i hi (Finset.mem_of_mem_erase he)) _ _ hz hzf hb' hs'
    induction n generalizing f with
    | zero => exact extend h hf hb hs v hv (by omega)
    | succ n prev =>
      by_cases ha : ∃ x ∈ U, G.Adj x (f 0)
      · obtain ⟨x, hx, he⟩ := ha
        exact extend h hf hb hs x hx (fun _ ↦ he)
      apply prev (fun i ↦ f (i + 1))
      · exact ⟨fun hi hj he ↦ Nat.succ.inj (h.inj (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) he),
          fun i hi ↦ h.step (i + 1) (by omega)⟩
      · intro i hi j hj he
        obtain ⟨he', hrest⟩ := hf (i + 1) (by omega) j hj he
        refine ⟨by omega, fun u hu hu' ↦ ?_⟩
        simpa only [← Nat.add_assoc, Nat.add_sub_add_right] using
          hrest (u + 1) (by omega) (by omega)
      · refine ⟨fun i hi ↦ hb.1 _ (by omega), ?_⟩
        intro x hx y hy he
        obtain ⟨_ | i, hi, rfl⟩ := hb.2 _ hx _ hy he
        · exact False.elim (ha ⟨x, hx, he⟩)
        · exact ⟨i, by omega, rfl⟩
      · intro r hr
        simpa only [Nat.add_sub_add_right, Nat.add_assoc] using hs (r + 1) (by omega)

private lemma Spans.seed [Finite V] (s : Spans G k a d E) (hm : Meets G d)
    {m : ℕ} (g : ℕ → V) (h : Line G m g)
    (hok : ∀ l v, Line G l v → Follows m g l v → ¬Full G a E l v) :
    G.Colorable (2 * k + 1) := by
  classical
  let _ := Fintype.ofFinite V
  let q (l i : ℕ) := g (i + (m - l))
  have hq (l) (hl : l ≤ m) : Line G l (q l) := by
    unfold q
    simpa only [Nat.add_comm (m - l)] using h.segment (s := m - l) (m := l) (by omega)
  have follows (l) (hl : l ≤ m) : Follows m g l (q l) := by
    intro i hi j hj he
    have h' := h.inj (i := i + (m - l)) (by omega) hj he
    refine ⟨by omega, fun r hr hr' ↦ ?_⟩
    unfold q
    congr 1
    omega
  have start (l : ℕ) (hl : l ≤ m) : ∃ (U : Finset V) (c : V → Ink k),
      Paints G U c ∧ Boundary G U l (q l) ∧ Safe G d l (q l) c ∧
      ∀ i < m - l, g i ∈ U := by
    induction l with
    | zero =>
      refine ⟨Finset.univ, fun _ ↦ 0, by simp [Paints], by simp [Boundary], ?_, by simp⟩
      intro i hi
      simp only [Nat.zero_sub]
      exact budget_zero ..
    | succ l ih =>
      obtain ⟨U, c, hc, hb, hs, hu⟩ := ih (by omega)
      have he : (fun i ↦ q (l + 1) (i + 1)) = q l := by
        funext i; unfold q; congr 1; omega
      have hx : q (l + 1) 0 ∈ U := hu _ (by omega)
      obtain ⟨hb', c', hc', hs'⟩ := s.push hm (hq _ hl) (hok _ _ (hq _ hl) (follows _ hl))
        hc hx (by rw [he]; exact hb) (by rw [he]; exact hs)
      refine ⟨_, c', hc', hb', hs', fun i hi ↦ Finset.mem_erase.mpr ⟨?_, hu i (by omega)⟩⟩
      intro heq
      have := h.inj (i := i) (j := 0 + (m - (l + 1))) (by omega) (by omega) heq
      omega
  obtain ⟨U, c, hc, hb, hs, _⟩ := start m le_rfl
  exact s.search hm g hok U c hc (fun i hi ↦ by simpa [q] using hb.1 i hi)
    m _ (hq _ le_rfl) (follows _ le_rfl) hb hs

private lemma Spans.strict [Finite V] [Nonempty V] (s : Spans G k a d E) (hm : Meets G d)
    (hfree : ¬(completeGraph (Fin (2 * k + 2))).IsContained G) : G.Colorable (2 * k + 1) := by
  by_cases hex : ∃ n f, Line G n f ∧ Full G a E n f
  · obtain ⟨n, f, h, hu⟩ := hex
    obtain ⟨hn, had⟩ := (hu d s.hi).2
    have ha := s.bounds a s.lo
    have hr : Ring G (a + d) f :=
      ⟨⟨fun hi hj ↦ h.inj (hi.trans_le (by omega)) (hj.trans_le (by omega)),
        fun i hi ↦ h.step i (by omega)⟩, had.symm⟩
    have hfull : Full G a E (a + d) f := by
      intro i hi
      have := s.bounds i hi
      exact ⟨⟨by omega, (hu i hi).1.2⟩, by omega, (hu i hi).2.2⟩
    obtain ⟨g, hg, hg', hsub⟩ := s.good_rotation hfree hr hfull
    exact s.seed hm g hg.toLine (fun _ _ h hf ↦ s.outside hm hg hg' hsub h hf)
  · obtain ⟨x⟩ := ‹Nonempty V›
    exact s.seed hm (m := 0) (fun _ ↦ x) ⟨by simp, by simp⟩
      (fun n f h _ hu ↦ hex ⟨n, f, h, hu⟩)

private lemma exists_spans (hk : 0 < k) (hfin : G.oddCycleLengths.Finite)
    (hcard : G.oddCycleLengths.ncard = k) : ∃ a d E, Spans G k a d E := by
  classical
  have bound (j) (hj : j ∈ hfin.toFinset) : 3 ≤ j ∧ j % 2 = 1 := by
    obtain ⟨⟨_, _, hp, rfl⟩, ho⟩ := hfin.mem_toFinset.mp hj
    exact ⟨(Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2, Nat.odd_iff.mp ho⟩
  let E := hfin.toFinset.image (fun i ↦ i - 1)
  have size : E.card = k := by
    rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    have := bound i hi
    have := bound j hj
    change i - 1 = j - 1 at he
    omega
  have hmem (i) : i ∈ E ↔ i + 1 ∈ G.oddCycleLengths := by
    rw [← hfin.mem_toFinset]
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rwa [Nat.sub_add_cancel (show 1 ≤ j by have := bound j hj; omega)]
    · exact fun hi ↦ Finset.mem_image.mpr ⟨_, hi, rfl⟩
  have hne : E.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨E.min' hne, E.max' hne, E, hmem, size, E.min'_mem hne, E.max'_mem hne, ?_⟩
  intro i hi
  have h1 := bound _ (hfin.mem_toFinset.mpr ((hmem _).mp (E.min'_mem hne)))
  have h2 := bound _ (hfin.mem_toFinset.mpr ((hmem _).mp hi))
  exact ⟨by omega, E.min'_le _ hi, E.le_max' _ hi, by omega⟩

private def joined (G : SimpleGraph V) (A B : Set V) : SimpleGraph (Bool ⊕ V) where
  Adj
    | .inr x, .inr y => G.Adj x y
    | .inl b, .inr x | .inr x, .inl b => if b then x ∈ B else x ∈ A
    | .inl _, .inl _ => False
  symm := by constructor; rintro (_ | x) (_ | y) he <;> first | exact he | exact he.symm
  loopless := by
    constructor
    rintro (_ | x)
    · exact id
    · exact G.loopless.irrefl x

private structure Link (G : SimpleGraph V) (A B : Set V) (x y : V) (l : List V) : Prop where
  left : x ∈ A
  right : y ∈ B
  chain : (x :: (l ++ [y])).IsChain G.Adj
  nd : l.Nodup
  off : ∀ z ∈ l, z ∉ A ∧ z ∉ B

private lemma extract_link {A B : Set V} (hd : Disjoint A B)
    (p : (joined G A B).Walk (.inl false) (.inl true)) (hp : p.support.Nodup) :
    ∃ x y l, Link G A B x y l ∧ ∀ v ∈ x :: (l ++ [y]), Sum.inr v ∈ p.support := by
  let T := joined G A B
  have walk (w : List (Bool ⊕ V)) (x : V) (hx : x ∉ B)
      (hc : (Sum.inr x :: w).IsChain T.Adj) (hw : Sum.inl true ∈ w)
      (hleft : Sum.inl false ∉ w) (hn : (Sum.inr x :: w).Nodup) :
      ∃ u y l, (u = x ∨ u ∈ A) ∧ y ∈ B ∧ (u :: (l ++ [y])).IsChain G.Adj ∧ l.Nodup ∧
        (∀ z ∈ l, z ∉ A ∧ z ∉ B) ∧ (∀ z ∈ l, Sum.inr z ∈ w) ∧
        ∀ v ∈ u :: (l ++ [y]), Sum.inr v ∈ Sum.inr x :: w := by
    induction w generalizing x with
    | nil => simp at hw
    | cons z w ih =>
      obtain ⟨he, hc'⟩ := List.isChain_cons_cons.mp hc
      cases z with
      | inl b =>
        cases b with
        | false => exact False.elim (hleft List.mem_cons_self)
        | true => exact False.elim (hx he)
      | inr z =>
        have hstep : G.Adj x z := he
        by_cases hz : z ∈ B
        · exact ⟨x, z, [], .inl rfl, hz, by simpa using hstep, by simp, by simp, by simp,
            by simp⟩
        obtain ⟨u, y, l, hu, hy, hch, hnd, hoff, hint, hsub⟩ := ih z hz hc'
          (by simpa using hw) (fun h ↦ hleft (List.mem_cons_of_mem _ h)) hn.of_cons
        by_cases hua : u ∈ A
        · exact ⟨u, y, l, .inr hua, hy, hch, hnd, hoff,
            fun v hv ↦ List.mem_cons_of_mem _ (hint _ hv),
            fun v hv ↦ List.mem_cons_of_mem _ (hsub _ hv)⟩
        have huz := hu.resolve_right hua
        subst u
        have hnot : z ∉ l := fun h ↦ (List.nodup_cons.mp hn.of_cons).1 (hint _ h)
        refine ⟨x, y, z :: l, .inl rfl, hy, List.isChain_cons_cons.mpr ⟨hstep, hch⟩,
          List.nodup_cons.mpr ⟨hnot, hnd⟩, ?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact ⟨hua, hz⟩
          · exact hoff _ hv
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hint _ hv)
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub _ hv)
  have hc := p.isChain_adj_support
  have hhead := p.start_mem_support
  have hend := p.end_mem_support
  have hfirst : p.support.head? = some (.inl false) := by
    rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  generalize p.support = w at *
  rcases w with _ | ⟨v, _ | ⟨z, w⟩⟩
  · simp at hend
  · simp at hfirst; subst v; simp at hend
  · simp only [List.head?_cons, Option.some.injEq] at hfirst
    subst v
    obtain ⟨hstart, hch⟩ := List.isChain_cons_cons.mp hc
    cases z with
    | inl b => exact False.elim hstart
    | inr x =>
      have hx : x ∈ A := hstart
      obtain ⟨u, y, l, hu, hy, hchain, hnd, hoff, _, hsub⟩ := walk w x (Set.disjoint_left.mp hd hx)
        hch (by simpa using hend) (fun he ↦ (List.nodup_cons.mp hp).1
          (List.mem_cons_of_mem _ he)) hp.of_cons
      exact ⟨u, y, l, ⟨hu.elim (fun e ↦ e.symm ▸ hx) id, hy, hchain, hnd, hoff⟩,
        fun v hv ↦ List.mem_cons_of_mem _ (hsub v hv)⟩

private lemma two_links [Finite V] {A B : Set V} (hd : Disjoint A B)
    (ha : ∀ z, ∃ x ∈ A, x ≠ z) (hb : ∀ z, ∃ y ∈ B, y ≠ z)
    (hcut : ∀ x : V, (G.induce ({x} : Set V)ᶜ).Preconnected) (v : V) :
    ∃ x x' y y' p q, Link G A B x y p ∧ Link G A B x' y' q ∧
      x ≠ x' ∧ y ≠ y' ∧ p.Disjoint q := by
  classical
  let _ := Fintype.ofFinite V
  let T := joined G A B
  obtain ⟨m, ⟨C, hC, hc₁, hc₂, hhit, _⟩, P, hn, hp, _⟩ :=
    MetaMathlibExt.menger_vertex T (.inl false) (.inl true) (by simp) (by exact id)
  have htwo : 2 ≤ m := by
    by_contra! hlt
    obtain ⟨w, hw⟩ := Finset.card_le_one_iff_subset_singleton.mp
      (show C.card ≤ 1 by omega)
    let z := Sum.elim (fun _ ↦ v) id w
    obtain ⟨x, hx, hxz⟩ := ha z
    obtain ⟨y, hy, hyz⟩ := hb z
    let S : Set V := ({z} : Set V)ᶜ
    let e : G.induce S →g T := ⟨fun u ↦ .inr u.val, fun h ↦ h⟩
    obtain ⟨p⟩ := hcut z ⟨x, hxz⟩ ⟨y, hyz⟩
    have left : T.Adj (.inl false) (.inr x) := hx
    have right : T.Adj (.inr y) (.inl true) := hy
    obtain ⟨u, hu, hc⟩ := hhit (((p.map e).cons left).concat right)
    rw [Walk.support_concat, Walk.support_cons, Walk.support_map] at hu
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hu
    rcases hu with (rfl | ⟨r, _, rfl⟩) | rfl
    · exact hc₁ hc
    · have he := Finset.mem_singleton.mp (hw hc)
      exact r.property (show r.val = z by unfold z; rw [← he]; rfl)
    · exact hc₂ hc
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  obtain ⟨x, y, p, h₁, hs⟩ := extract_link hd (P i) (hn i)
  obtain ⟨x', y', q, h₂, ht⟩ := extract_link hd (P j) (hn j)
  have dis (u) (hu : u ∈ x :: (p ++ [y])) (hv : u ∈ x' :: (q ++ [y'])) : False := by
    have := hp i j (by simp [i, j]) _ (hs _ hu) (ht _ hv)
    simp at this
  refine ⟨_, _, _, _, _, _, h₁, h₂, ?_, ?_, ?_⟩
  · intro he; exact dis x (by simp) (by simp [he])
  · intro he; exact dis y (by simp) (by simp [he])
  · exact fun {u} hu hv ↦ dis u (by simp [hu]) (by simp [hv])

private def OnLine (n : ℕ) (f : ℕ → V) : Set V := {x | ∃ i < n, x = f i}

private structure Arc (G : SimpleGraph V) (A : Set V) (x y : V) (l : List V) : Prop where
  chain : (x :: (l ++ [y])).IsChain G.Adj
  nd : (x :: (l ++ [y])).Nodup
  sub : ∀ z ∈ x :: (l ++ [y]), z ∈ A

private lemma reverse_chain {x y : V} {l : List V} (hc : (x :: (l ++ [y])).IsChain G.Adj) :
    (y :: (l.reverse ++ [x])).IsChain G.Adj := by
  have h : (x :: (l ++ [y])).reverse.IsChain G.Adj := List.isChain_reverse.mpr
    (hc.imp (fun {_ _} h ↦ h.symm))
  simpa using h

private lemma Arc.rev {x y : V} {A : Set V} {l : List V} (h : Arc G A x y l) :
    Arc G A y x l.reverse := by
  refine ⟨reverse_chain h.chain, by simpa using List.nodup_reverse.mpr h.nd, fun z hz ↦ h.sub z ?_⟩
  simpa [or_comm, or_left_comm, or_assoc] using hz

private lemma Ring.arc (h : Ring G n f) {i j r : ℕ} (hi : i < n) (hr : r + 1 < n)
    (hj : (if r + 1 + i < n then r + 1 + i else r + 1 + i - n) = j) :
    ∃ l, Arc G (OnLine n f) (f i) (f j) l ∧ l.length = r := by
  let t (u : ℕ) := if u + i < n then u + i else u + i - n
  let g (u : ℕ) := f (t u)
  have hg : Ring G n g := h.rotate i hi
  let l := List.ofFn (fun u : Fin (r + 2) ↦ g u)
  have hnd : l.Nodup := List.nodup_ofFn_ofInjective (fun u v he ↦
    Fin.ext (hg.inj (u.isLt.trans_le hr) (v.isLt.trans_le hr) he))
  have hc : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro u hu
    simp only [l, List.length_ofFn] at hu
    simp only [l, List.getElem_ofFn]
    exact hg.step u (by omega)
  have hsub (z) (hz : z ∈ l) : z ∈ OnLine n f := by
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨t u, by unfold t; split <;> omega, rfl⟩
  let b := List.ofFn (fun u : Fin r ↦ g (u.val + 1))
  have heq : l = f i :: (b ++ [f j]) := by
    have hg₀ : g 0 = f i := by simp [g, t, hi]
    have hg₁ : g (r + 1) = f j := congrArg f hj
    unfold l
    rw [List.ofFn_succ, List.ofFn_succ', List.concat_eq_append]
    rw [← hg₀, ← hg₁]
    rfl
  rw [heq] at hnd hc hsub
  exact ⟨b, ⟨hc, hnd, hsub⟩, List.length_ofFn⟩

private lemma Ring.arcs (h : Ring G n f) {x y : V} (hx : x ∈ OnLine n f)
    (hy : y ∈ OnLine n f) (hne : x ≠ y) :
    ∃ l r, Arc G (OnLine n f) x y l ∧ Arc G (OnLine n f) x y r ∧ l.length + r.length + 2 = n := by
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  have hij : i ≠ j := mt (congrArg f) hne
  let p := if i < j then j - i - 1 else n + j - i - 1
  let q := n - p - 2
  have hsum : p + q + 2 = n := by unfold q p; split <;> omega
  obtain ⟨l, hl, hlen⟩ := h.arc (i := i) (j := j) (r := p) hi (by omega)
    (by unfold p; split_ifs <;> omega)
  obtain ⟨r, hr, hrlen⟩ := h.arc (i := j) (j := i) (r := q) hj (by omega)
    (by unfold q p; split_ifs <;> omega)
  exact ⟨l, r.reverse, hl, hr.rev, by rw [List.length_reverse, hlen, hrlen]; omega⟩

-- Join one arc of each cycle by the two disjoint linking paths.
private lemma splice {A B : Set V} {x x' y y' : V} {p q l r : List V}
    (hd : Disjoint A B) (hp : Link G A B x y p) (hq : Link G A B x' y' q)
    (hpq : p.Disjoint q) (hl : Arc G A x x' l) (hr : Arc G B y' y r) :
    l.length + r.length + p.length + q.length + 4 ∈ G.cycleLengths := by
  let u := x :: (l ++ [x'])
  let v := y' :: (r ++ [y])
  let t := u ++ q ++ v ++ p.reverse
  have huq : u.Disjoint q := fun {_} hu h ↦ (hq.off _ h).1 (hl.sub _ hu)
  have huv : u.Disjoint v := fun {_} hu hv ↦ Set.disjoint_left.mp hd (hl.sub _ hu) (hr.sub _ hv)
  have hqv : q.Disjoint v := fun {_} h hv ↦ (hq.off _ h).2 (hr.sub _ hv)
  have hnd : t.Nodup := by
    refine ((hl.nd.append hq.nd huq).append hr.nd ?_).append (List.nodup_reverse.mpr hp.nd) ?_
    · intro z hz hv
      exact (List.mem_append.mp hz).elim (fun he ↦ huv he hv) (fun he ↦ hqv he hv)
    · intro z hz hz'
      have hz'' := List.mem_reverse.mp hz'
      rcases List.mem_append.mp hz with hz | hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact (hp.off _ hz'').1 (hl.sub _ hz)
        · exact hpq hz'' hz
      · exact (hp.off _ hz'').2 (hr.sub _ hz)
  have hc : (t ++ [x]).IsChain G.Adj := by
    simp only [t, u, v, List.cons_append, List.append_assoc]
    exact List.isChain_cons_split.mpr ⟨hl.chain, List.isChain_cons_split.mpr
      ⟨hq.chain, List.isChain_cons_split.mpr ⟨hr.chain, reverse_chain hp.chain⟩⟩⟩
  have hn : t ≠ [] := by simp [t, u]
  have hlen : t.length = l.length + r.length + p.length + q.length + 4 := by
    simp [t, u, v]; omega
  have he : G.Adj (t.getLast hn) (t.head hn) := by
    have he' := hc.rel_getLast_head_of_append hn (by simp)
    have heq : t.head hn = x := by simp [t, u]
    rw [heq]; exact he'
  let w := Walk.ofSupport t hn hc.left_of_append
  have hw : w.IsPath := Walk.IsPath.mk' (by simpa [w] using hnd)
  let c := w.concat he
  have hlen' : c.length = t.length := by simp [c, w, Walk.length_ofSupport]; omega
  exact ⟨_, c, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    ⟨by simpa [c, Walk.dropLast_concat] using hw, by omega⟩, hlen'.trans hlen⟩

private lemma Spans.meets [Finite V] (s : Spans G k a d E)
    (hcut : ∀ x : V, (G.induce ({x} : Set V)ᶜ).Preconnected) : Meets G d := by
  intro f g hf hg
  by_contra hdis
  have hd : Disjoint (OnLine (d + 1) f) (OnLine (d + 1) g) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨i, hi, rfl⟩ ⟨j, hj, he⟩
    exact hdis ⟨i, by omega, j, by omega, he⟩
  have hd' := s.bounds d s.hi
  have two {r : ℕ → V} (h : Ring G (d + 1) r) (z : V) :
      ∃ x ∈ OnLine (d + 1) r, x ≠ z := by
    by_cases hz : r 0 = z
    · exact ⟨r 1, ⟨1, by omega, rfl⟩, fun he ↦ (h.step 0 (by omega)).ne (hz.trans he.symm)⟩
    · exact ⟨r 0, ⟨0, by omega, rfl⟩, hz⟩
  obtain ⟨x, x', y, y', p, q, hp, hq, hx, hy, hpq⟩ :=
    two_links hd (two hf) (two hg) hcut (f 0)
  obtain ⟨l, l', hl, hl', hlens⟩ := hf.arcs hp.left hq.left hx
  obtain ⟨r, r', hr, hr', hrens⟩ := hg.arcs hq.right hp.right hy.symm
  have short {m : ℕ} (hc : m ∈ G.cycleLengths) (ho : m % 2 = 1) : m ≤ d + 1 := by
    have hm : m - 1 ∈ E := by
      rw [s.mem, Nat.sub_add_cancel (show 1 ≤ m by omega)]
      exact ⟨hc, Nat.odd_iff.mpr ho⟩
    have := s.bounds _ hm
    omega
  by_cases hodd : (l.length + r.length + p.length + q.length + 4) % 2 = 1
  · have h₁ := short (splice hd hp hq hpq hl hr) hodd
    have h₂ := short (splice hd hp hq hpq hl' hr') (by omega)
    omega
  · have h₁ := short (splice hd hp hq hpq hl hr') (by omega)
    have h₂ := short (splice hd hp hq hpq hl' hr) (by omega)
    omega

private lemma finite_strict_aux {n : ℕ} [Fintype V] (hn : Fintype.card V ≤ n)
    (hk : 0 < k) (hfin : G.oddCycleLengths.Finite) (hcard : G.oddCycleLengths.ncard ≤ k)
    (hfree : ¬(completeGraph (Fin (2 * k + 2))).IsContained G) :
    G.Colorable (2 * k + 1) := by
  classical
  induction n generalizing V with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    exact Colorable.of_isEmpty _
  | succ n ih =>
    by_contra hbad
    have hm : Minimal G (2 * k + 1) := by
      refine ⟨hbad, fun x ↦ ?_⟩
      let s : Set V := ({x} : Set V)ᶜ
      have hlt : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt (x := x)
        (by simp [s])
      have hsub := oddLengths_subset (Copy.induce G s)
      obtain ⟨c⟩ := ih (G := G.induce s) (by omega) (hfin.subset hsub)
        ((Set.ncard_le_ncard hsub hfin).trans hcard) (fun h ↦ hfree (h.trans ⟨Copy.induce G s⟩))
      refine ⟨fun y ↦ if h : y ∈ s then c ⟨y, h⟩ else 0, ?_⟩
      intro u v hu hv huv
      simp only [dite_eq_left (show u ∈ s from hu), dite_eq_left (show v ∈ s from hv)]
      exact c.valid huv
    have heq : G.oddCycleLengths.ncard = k := by
      by_contra hne
      exact hbad ((finite_bound hfin le_rfl).mono (by omega))
    obtain ⟨a, d, E, s⟩ := exists_spans hk hfin heq
    have : Nonempty V := not_isEmpty_iff.mp fun h ↦ hbad (Colorable.of_isEmpty _)
    exact hbad (s.strict (s.meets (minimal_no_cut hm)) hfree)

private lemma finite_strict [Finite V] (hk : 0 < k) (hfin : G.oddCycleLengths.Finite)
    (hcard : G.oddCycleLengths.ncard ≤ k)
    (hfree : ¬(completeGraph (Fin (2 * k + 2))).IsContained G) :
    G.Colorable (2 * k + 1) := by
  let _ := Fintype.ofFinite V
  exact finite_strict_aux le_rfl hk hfin hcard hfree

private lemma strict_of_free (hfin : G.oddCycleLengths.Finite)
    (hcard : G.oddCycleLengths.ncard ≤ k)
    (hfree : ¬(completeGraph (Fin (2 * k + 2))).IsContained G) :
    G.Colorable (2 * k + 1) := by
  by_cases hk : 0 < k
  · refine colorable_of_finite hfin hcard ?_
    intro s hs hf hc
    let _ := hs.fintype
    exact finite_strict hk hf hc fun h ↦ hfree (h.trans s.coe_isContained)
  · obtain rfl : k = 0 := by omega
    exact colorable_one_iff.mpr (cliqueFree_two.mp (cliqueFree_iff_free_top_fin.mpr hfree))

/--
Resolved true: Holds. Gyarfas (1992) proved chi <= 2k+2 for graphs with at most k odd cycle
lengths, with equality iff G contains K_{2k+2}. The equality case follows from his 2-connected
result applied to a (2k+2)-critical subgraph. The Lean statement is over arbitrary (possibly
infinite) vertex types; it follows by de Bruijn-Erdos compactness, because finite subgraphs
inherit a subset of the odd cycle lengths. The ncard <= k form is fine: with fewer lengths both
sides of the iff are false, since K_{2k+2} has k odd cycle lengths. Identical to upstream, which
links a Lean proof. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: Erdos Problems #58, https://www.erdosproblems.com/58; A.
Gyarfas, Graphs with k odd cycle lengths, Discrete Math. 103 (1992) 41-48,
https://www.erdosproblems.com/latex/58; formal-conjectures erdos_58.
Moved from `OpenConjectures/GraphTheory/ErdosProblem58`.
-/
public theorem conjecture_holds : conjecture := by
  intro V G k hfin hcard
  have hle : G.chromaticNumber ≤ ((2 * k + 2 : ℕ) : ℕ∞) := by
    apply Colorable.chromaticNumber_le
    refine colorable_of_finite hfin hcard ?_
    intro s hs hf hc
    let _ := hs.fintype
    exact finite_bound hf hc
  have hcast : ((2 * k + 2 : ℕ) : ℕ∞) = 2 * (k : ℕ∞) + 2 := by simp
  rw [← hcast]
  refine ⟨hle, fun he ↦ ?_, fun ⟨f⟩ ↦ le_antisymm hle ?_⟩
  · by_contra hfree
    have h := (strict_of_free hfin hcard hfree).chromaticNumber_le
    rw [he] at h
    exact (show ¬ 2 * k + 2 ≤ 2 * k + 1 by omega) (by exact_mod_cast h)
  · simpa [completeGraph] using chromaticNumber_mono_of_hom f.toHom

end MathlibExt.GraphTheory.ErdosProblem58Wanted
