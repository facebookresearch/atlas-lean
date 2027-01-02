/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetChordalBipartiteDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# DOMINATING SET on chordal bipartite graphs belongs to NP

The verifier checks a two-coloring and a cut for every two-edge path. Each cut separates
the ends of the path after deleting the middle vertex, its other neighbors, and the
common neighbors of the ends. A shortest path surviving those deletions would close
an induced cycle of length at least six.

The domination certificate lists the vertices omitted from the dominating set.
An omitted vertex must be an edge endpoint. The certificate that `complete` builds lists
only edge endpoints, so its encoding has polynomial length even when the binary vertex
count represents many isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalBipartite

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

private def allowed {V : Type*} (G : SimpleGraph V) (x y z v : V) : Prop :=
  v = x ∨ v = z ∨ v ≠ y ∧ ¬ G.Adj y v ∧ ¬ (G.Adj x v ∧ G.Adj z v)

private def remaining {V : Type*} (G : SimpleGraph V) (x y z : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ allowed G x y z u ∧ allowed G x y z v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem cycle_adj_ordered {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i.val ≤ j.val) :
    (cycleGraph n).Adj i j ↔ i.val + 1 = j.val ∨ i.val = 0 ∧ j.val + 1 = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', Fin.ext_iff, Fin.ext_iff,
    Fin.val_add_eq_ite, Fin.val_add_eq_ite]
  have hOne : ((1 : Fin (m + 2))).val = 1 := rfl
  rw [hOne]
  have hi := i.isLt
  have hj := j.isLt
  split <;> split <;> omega

private theorem shortest_gap {V : Type*} {H : SimpleGraph V} {x z : V}
    {p : H.Walk x z} (hp : p.length = H.dist x z) {i j : ℕ} (hi : i ≤ j)
    (hj : j ≤ p.length) (q : H.Walk (p.getVert i) (p.getVert j)) :
    j ≤ i + q.length := by
  have h := H.dist_le (((p.take i).append q).append (p.drop j))
  rw [← hp, Walk.length_append, Walk.length_append, Walk.take_length, Walk.drop_length,
    min_eq_left (hi.trans hj)] at h
  omega

private theorem long_remaining_walk {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z)
    (p : (remaining G x y z).Walk x z) : 4 ≤ p.length := by
  have same : c x = c z := by
    have h₁ := c.valid hxy
    have h₂ := c.valid hyz
    simp only [ne_eq, Fin.ext_iff] at h₁ h₂ ⊢
    have hx := (c x).isLt
    have hy := (c y).isLt
    have hz := (c z).isLt
    omega
  by_contra h
  have casesLen : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 ∨ p.length = 3 := by omega
  rcases casesLen with h₀ | h₁ | h₂ | h₃
  · exact hxz (p.getVert_zero.symm.trans (p.getVert_of_length_le (by omega)))
  · have e := p.adj_getVert_succ (i := 0) (by omega)
    rw [p.getVert_zero, show 0 + 1 = p.length by omega] at e
    exact c.valid e.1 (same.trans (congrArg c p.getVert_length).symm)
  · have e := p.adj_getVert_succ (i := 0) (by omega)
    have f := p.adj_getVert_succ (i := 1) (by omega)
    rw [p.getVert_zero] at e
    rw [show 1 + 1 = p.length by omega, p.getVert_length] at f
    rcases e.2.2 with he | he | he
    · exact e.1.ne he.symm
    · exact f.1.ne he
    · exact he.2.2 ⟨e.1, f.1.symm⟩
  · have e := p.adj_getVert_succ (i := 0) (by omega)
    have f := p.adj_getVert_succ (i := 1) (by omega)
    have g := p.adj_getVert_succ (i := 2) (by omega)
    rw [p.getVert_zero] at e
    rw [show 2 + 1 = p.length by omega, p.getVert_length] at g
    simp only [Nat.reduceAdd] at e f g
    have h₁ := c.valid e.1
    have h₂ := c.valid f.1
    have h₃ := c.valid g.1
    simp only [ne_eq, Fin.ext_iff] at h₁ h₂ h₃ same
    have h₄ := (c (p.getVert 1)).isLt
    have h₅ := (c (p.getVert 2)).isLt
    have hx := (c x).isLt
    have hz := (c z).isLt
    omega

private theorem reachable_gives_cycle {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z)
    (h : (remaining G x y z).Reachable x z) :
    ∃ n, 6 ≤ n ∧ (cycleGraph n).IsIndContained G := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hl := long_remaining_walk c hxy hyz hxz p
  have usable (j : ℕ) (hj : j ≤ p.length) : allowed G x y z (p.getVert j) := by
    by_cases he : j = p.length
    · rw [he, p.getVert_length]
      exact Or.inr (Or.inl rfl)
    · exact (p.adj_getVert_succ (show j < p.length by omega)).2.1
  have unique (i j : ℕ) (hi : i ≤ j) (hj : j ≤ p.length)
      (he : p.getVert i = p.getVert j) : i = j := by
    have hgap := shortest_gap hp hi hj (Walk.nil.copy rfl he)
    simp at hgap
    omega
  let f (i : Fin (p.length + 2)) := if i.val ≤ p.length then p.getVert i.val else y
  have ordered (i j : Fin (p.length + 2)) (hij : i.val ≤ j.val) :
      ((cycleGraph (p.length + 2)).Adj i j ↔ G.Adj (f i) (f j)) ∧
      (f i = f j → i = j) := by
    have hi := i.isLt
    have hj := j.isLt
    rw [cycle_adj_ordered (by omega) hij]
    by_cases hjp : j.val ≤ p.length
    · have hip := hij.trans hjp
      simp only [f, hip, hjp, ↓reduceIte]
      constructor
      · constructor
        · rintro (hs | hs)
          · simpa only [hs] using (p.adj_getVert_succ (show i.val < p.length by omega)).1
          · omega
        · intro he
          have hs := shortest_gap hp hij hjp
            (Adj.toWalk ⟨he, usable i.val hip, usable j.val hjp⟩)
          change j.val ≤ i.val + 1 at hs
          have hne : i.val ≠ j.val := fun e => he.ne (congrArg p.getVert e)
          exact Or.inl (by omega)
      · intro he
        exact Fin.ext (unique _ _ hij hjp he)
    · have hjlast : j.val = p.length + 1 := by omega
      by_cases hip : i.val ≤ p.length
      · simp only [f, hip, hjp, ↓reduceIte]
        constructor
        · constructor
          · rintro (hs | hs)
            · have hil : i.val = p.length := by omega
              simpa [hil] using hyz.symm
            · simpa [hs.1] using hxy
          · intro he
            rcases usable i.val hip with hx | hz | hv
            · have heq := unique 0 i.val (Nat.zero_le _) hip (by simpa using hx.symm)
              exact Or.inr ⟨heq.symm, by omega⟩
            · have heq := unique i.val p.length hip le_rfl (by simpa using hz)
              exact Or.inl (by omega)
            · exact False.elim (hv.2.1 he.symm)
        · intro he
          rcases usable i.val hip with hx | hz | hv
          · exact (hxy.ne (hx.symm.trans he)).elim
          · exact (hyz.ne (he.symm.trans hz)).elim
          · exact (hv.1 he).elim
      · have hie : i = j := Fin.ext (by omega)
        subst j
        simp only [f, hip, ↓reduceIte, SimpleGraph.irrefl, iff_false, imp_self, and_true]
        omega
  refine ⟨p.length + 2, by omega, ⟨⟨⟨f, ?_⟩, ?_⟩⟩⟩
  · intro i j h
    rcases le_total i.val j.val with hij | hij
    · exact (ordered i j hij).2 h
    · exact ((ordered j i hij).2 h.symm).symm
  · intro i j
    rcases le_total i.val j.val with hij | hij
    · exact (ordered i j hij).1.symm
    · exact (G.adj_comm _ _).trans ((ordered j i hij).1.symm.trans
        ((cycleGraph _).adj_comm _ _))

private theorem no_cycle_iff_separated {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    (∀ n, 6 ≤ n → ¬ (cycleGraph n).IsIndContained G) ↔
      ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → ¬ (remaining G x y z).Reachable x z := by
  refine ⟨?_, ?_⟩
  · intro hn x y z hxy hyz hxz h
    obtain ⟨k, hk, hf⟩ := reachable_gives_cycle c hxy hyz hxz h
    exact hn k hk hf
  · intro h n hn ⟨f⟩
    let v (j : ℕ) (hj : j < n) := f (⟨j, hj⟩ : Fin n)
    let x := v 0 (by omega)
    let y := v (n - 1) (by omega)
    let z := v (n - 2) (by omega)
    have adj {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≤ b) :
        G.Adj (v a ha) (v b hb) ↔ a + 1 = b ∨ a = 0 ∧ b + 1 = n :=
      f.map_rel_iff.trans (cycle_adj_ordered (by omega) hab)
    have hxy : G.Adj x y := (adj _ _ (Nat.zero_le _)).2 (Or.inr ⟨rfl, by omega⟩)
    have hyz : G.Adj y z := ((adj _ _ (by omega)).2 (Or.inl (by omega))).symm
    have hxz : x ≠ z := fun he => by
      have he' := congrArg Fin.val (f.injective he)
      change 0 = n - 2 at he'
      omega
    have permitted (j : ℕ) (hj : j ≤ n - 2) : allowed G x y z (v j (by omega)) := by
      by_cases hzero : j = 0
      · exact Or.inl (by subst j; rfl)
      by_cases hlast : j = n - 2
      · exact Or.inr (Or.inl (by subst j; rfl))
      refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · intro he
        have he' := congrArg Fin.val (f.injective he)
        change j = n - 1 at he'
        omega
      · intro he
        have := (adj _ _ (by omega)).1 he.symm
        omega
      · rintro ⟨hx, hz⟩
        have := (adj _ _ (Nat.zero_le _)).1 hx
        have := (adj _ _ hj).1 hz.symm
        omega
    have path (j : ℕ) (hj : j ≤ n - 2) : (remaining G x y z).Reachable x (v j (by omega)) := by
      induction j with
      | zero => exact Reachable.rfl
      | succ j ih =>
        have e : G.Adj (v j (by omega)) (v (j + 1) (by omega)) :=
          (adj _ _ (by omega)).2 (Or.inl rfl)
        exact (ih (by omega)).trans
          (Adj.reachable ⟨e, permitted j (by omega), permitted (j + 1) hj⟩)
    exact h x y z hxy hyz hxz (path (n - 2) le_rfl)

/-! ### The verifier -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open FrameLoop (polyDecodable_nat polyDecodable_prod polyDecodable_list)

private abbrev Edge := ℕ × ℕ

/-- One color class of a two-coloring, the vertices omitted from the dominating set, and a list
of vertex lists, the sides of the cuts. -/
private abbrev Certificate := List ℕ × List ℕ × List (List ℕ)

private def endpoints (es : List Edge) : List ℕ :=
  es.flatMap fun e => [e.1, e.2]

private def joined (es : List Edge) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ es) || decide ((v, u) ∈ es)

/-- The test of `allowed` on an edge list. -/
private def allowedNum (es : List Edge) (x y z v : ℕ) : Bool :=
  decide (v = x) || decide (v = z) ||
    !decide (v = y) && !joined es y v && !(joined es x v && joined es z v)

/-- Whether `side` contains `x` but not `z`, and contains both or neither of the ends of every edge
between two allowed vertices. -/
private def cutOK (es : List Edge) (x y z : ℕ) (side : List ℕ) : Bool :=
  decide (x ∈ side) && !decide (z ∈ side) && es.all fun e =>
    !(allowedNum es x y z e.1 && allowedNum es x y z e.2) ||
      decide (decide (e.1 ∈ side) = decide (e.2 ∈ side))

/-- The check of a certificate against an instance `(n, es, K)`. The list `es` has no repeated
entry, and each of its edges joins two distinct vertices below `n` of different colors and is not
listed in reverse. The bound `K` is positive, and `n` is at most `K` plus the number of distinct
omitted vertices. Every omitted vertex is joined to an edge endpoint that is not omitted. For every
two-edge path with distinct ends, one of the listed vertex lists is the side of a cut. -/
private def verify (p : DominatingSetInstance × Certificate) : Bool :=
  decide (p.1.2.1.dedup = p.1.2.1) &&
    (p.1.2.1.all fun e => decide (e.1 < p.1.1) && decide (e.2 < p.1.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ p.1.2.1) && !decide (decide (e.1 ∈ p.2.1) = decide (e.2 ∈ p.2.1))) &&
    decide (0 < p.1.2.2) && !decide (p.1.2.2 + p.2.2.1.dedup.length < p.1.1) &&
    (p.2.2.1.all fun v => (endpoints p.1.2.1).any fun u =>
      !decide (u ∈ p.2.2.1) && joined p.1.2.1 u v) &&
    (endpoints p.1.2.1).all fun x => (endpoints p.1.2.1).all fun y =>
      (endpoints p.1.2.1).all fun z =>
        !(joined p.1.2.1 x y && joined p.1.2.1 y z && !decide (x = z)) ||
          p.2.2.2.any (cutOK p.1.2.1 x y z)

private theorem polyVerify : PolyRaw verify := by
  unfold verify cutOK allowedNum joined endpoints
  fun_prop

private theorem verify_iff {i : DominatingSetInstance} {c : Certificate} :
    verify (i, c) = true ↔ DominatingSet.WellFormed i ∧
      (∀ e ∈ i.2.1, ¬ (e.1 ∈ c.1 ↔ e.2 ∈ c.1)) ∧ 0 < i.2.2 ∧
      i.1 ≤ i.2.2 + c.2.1.dedup.length ∧
      (∀ v ∈ c.2.1, ∃ u ∈ endpoints i.2.1, u ∉ c.2.1 ∧ joined i.2.1 u v = true) ∧
      ∀ x ∈ endpoints i.2.1, ∀ y ∈ endpoints i.2.1, ∀ z ∈ endpoints i.2.1,
        joined i.2.1 x y = true → joined i.2.1 y z = true → x ≠ z →
          ∃ side ∈ c.2.2, cutOK i.2.1 x y z side = true := by
  simp [verify, DominatingSet.WellFormed, List.dedup_eq_self, and_assoc, or_iff_not_imp_left,
    forall_and]

/-! ### Edge lists and graphs -/

private theorem mem_endpoints {es : List Edge} {e : Edge} (he : e ∈ es) :
    e.1 ∈ endpoints es ∧ e.2 ∈ endpoints es :=
  ⟨List.mem_flatMap.2 ⟨e, he, by simp⟩, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩

private theorem joined_endpoints {es : List Edge} {u v : ℕ} (h : joined es u v = true) :
    u ∈ endpoints es ∧ v ∈ endpoints es := by
  simp only [joined, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.elim mem_endpoints fun h => (mem_endpoints h).symm

private theorem lt_of_endpoint {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i) {v : ℕ}
    (hv : v ∈ endpoints i.2.1) : v < i.1 := by
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.1 hv
  have := hw.2 e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  omega

private theorem joined_iff {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {u v : Fin i.1} : joined i.2.1 u v = true ↔ (Graph i).Adj u v := by
  simp only [joined, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  rintro rfl
  exact h.elim (fun h => (hw.2 _ h).2.2.1 rfl) fun h => (hw.2 _ h).2.2.1 rfl

private theorem adj_of_mem {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {u v : Fin i.1} (h : (u.val, v.val) ∈ i.2.1) : (Graph i).Adj u v :=
  (joined_iff hw).1 (by simp [joined, h])

private theorem allowedNum_iff {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {x y z v : Fin i.1} : allowedNum i.2.1 x y z v = true ↔ allowed (Graph i) x y z v := by
  simp [allowedNum, allowed, ← joined_iff hw, Fin.ext_iff, or_assoc, and_assoc, imp_iff_not_or]

private theorem cutOK_iff {es : List Edge} {x y z : ℕ} {side : List ℕ} :
    cutOK es x y z side = true ↔ (x ∈ side ∧ z ∉ side) ∧ ∀ e ∈ es,
      allowedNum es x y z e.1 = true → allowedNum es x y z e.2 = true →
        (e.1 ∈ side ↔ e.2 ∈ side) := by
  simp [cutOK, or_iff_not_imp_left]

/-! ### Soundness -/

private theorem not_reachable_of_cut {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {x y z : Fin i.1} {side : List ℕ} (hc : cutOK i.2.1 x y z side = true) :
    ¬ (remaining (Graph i) x y z).Reachable x z := by
  obtain ⟨hxz, hc⟩ := cutOK_iff.1 hc
  have invariant {u v : Fin i.1} (p : (remaining (Graph i) x y z).Walk u v) :
      u.val ∈ side ↔ v.val ∈ side := by
    induction p with
    | nil => rfl
    | cons e _ ih =>
      have hu := (allowedNum_iff hw).2 e.2.1
      have hv := (allowedNum_iff hw).2 e.2.2
      exact (e.1.2.elim (fun h => hc _ h hu hv) fun h => (hc _ h hv hu).symm).trans ih
  rintro ⟨p⟩
  exact hxz.2 ((invariant p).1 hxz.1)

/-- If all entries of a list `D` are below `n`, then the number of `v < n` in `D` is the number of
distinct entries of `D`. -/
private theorem card_filter_mem {n : ℕ} {D : List ℕ} (hD : ∀ v ∈ D, v < n) :
    (Finset.univ.filter fun v : Fin n => v.val ∈ D).card = D.dedup.length := by
  rw [← List.card_toFinset, ← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext v
  simpa [Fin.exists_iff] using hD v

private theorem sound {i : DominatingSetInstance} {c : Certificate} (h : verify (i, c) = true) :
    WellFormed i ∧ DominatingSetFeasible i := by
  obtain ⟨hw, hcol, hK, hn, hD, hcut⟩ := verify_iff.1 h
  let color : (Graph i).Coloring (Fin 2) := Coloring.mk (fun v => if v.val ∈ c.1 then 0 else 1)
    fun {u v} huv => by
      have := huv.2.elim (hcol _) fun h he => hcol _ h he.symm
      by_cases hu : u.val ∈ c.1 <;> by_cases hv : v.val ∈ c.1 <;> simp_all
  refine ⟨⟨hw, ⟨color⟩, (no_cycle_iff_separated color).2 fun x y z hxy hyz hxz => ?_, hK⟩, ?_⟩
  · have hxy := (joined_iff hw).2 hxy
    have hyz := (joined_iff hw).2 hyz
    obtain ⟨side, -, hs⟩ := hcut _ (joined_endpoints hxy).1 _ (joined_endpoints hxy).2 _
      (joined_endpoints hyz).2 hxy hyz (Fin.val_ne_of_ne hxz)
    exact not_reachable_of_cut hw hs
  · have hcard := card_filter_mem (n := i.1) (D := c.2.1) fun v hv => by
      obtain ⟨u, -, -, h⟩ := hD v hv
      exact lt_of_endpoint hw (joined_endpoints h).2
    have hsum := Finset.card_add_card_compl (Finset.univ.filter fun v : Fin i.1 => v.val ∈ c.2.1)
    rw [Fintype.card_fin] at hsum
    refine ⟨(Finset.univ.filter fun v : Fin i.1 => v.val ∈ c.2.1)ᶜ, by omega,
      fun v => (em (v.val ∈ c.2.1)).symm.imp (by simp) fun hv => ?_⟩
    obtain ⟨u, hu, hu', h⟩ := hD _ hv
    exact ⟨⟨u, lt_of_endpoint hw hu⟩, by simpa, (joined_iff hw).1 h⟩

/-! ### Completeness -/

private theorem exists_cut {i : DominatingSetInstance} (hw : WellFormed i) (x y z : ℕ) :
    ∃ side : List ℕ, side.Sublist (endpoints i.2.1) ∧ (joined i.2.1 x y = true →
      joined i.2.1 y z = true → x ≠ z → cutOK i.2.1 x y z side = true) := by
  classical
  by_cases h : joined i.2.1 x y = true ∧ joined i.2.1 y z = true ∧ x ≠ z
  swap
  · exact ⟨[], List.nil_sublist _, fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ h⟩
  obtain ⟨hxy, hyz, hxz⟩ := h
  have hlt {v : ℕ} (hv : v ∈ endpoints i.2.1) := lt_of_endpoint hw.1 hv
  have hx := (joined_endpoints hxy).1
  have hz := (joined_endpoints hyz).2
  lift x to Fin i.1 using hlt hx
  lift y to Fin i.1 using hlt (joined_endpoints hxy).2
  lift z to Fin i.1 using hlt hz
  obtain ⟨⟨c⟩, hch, -⟩ := hw.2
  have hn := (no_cycle_iff_separated c).1 hch x y z ((joined_iff hw.1).1 hxy)
    ((joined_iff hw.1).1 hyz) (fun h => hxz (congrArg _ h))
  let H := remaining (Graph i) x y z
  have hside {v : Fin i.1} (hv : v.val ∈ endpoints i.2.1) :
      v.val ∈ (endpoints i.2.1).filter (fun v => ∃ h : v < i.1, H.Reachable x ⟨v, h⟩) ↔
        H.Reachable x v := by simp [hv]
  refine ⟨_, List.filter_sublist, fun _ _ _ => cutOK_iff.2
    ⟨⟨(hside hx).2 .rfl, fun h => hn ((hside hz).1 h)⟩, fun ⟨u, v⟩ he hu hv => ?_⟩⟩
  lift u to Fin i.1 using (hw.1.2 _ he).1
  lift v to Fin i.1 using (hw.1.2 _ he).2.1
  have adj : H.Adj u v :=
    ⟨adj_of_mem hw.1 he, (allowedNum_iff hw.1).1 hu, (allowedNum_iff hw.1).1 hv⟩
  exact (hside (mem_endpoints he).1).trans (.trans ⟨fun h => h.trans adj.reachable,
    fun h => h.trans adj.symm.reachable⟩ (hside (mem_endpoints he).2).symm)

private theorem length_encode_endpoints_le (es : List Edge) :
    (bitEncode (endpoints es)).length ≤ (bitEncode es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [endpoints, List.flatMap_cons, List.cons_append, List.nil_append,
      length_bitEncode_cons, length_bitEncode_prod] at ih ⊢
    omega

/-- A well-formed feasible instance of encoded length `N` has an accepted certificate of encoded
length at most `2 N ^ 4 + N ^ 3 + 4 N + 2`. -/
private theorem complete {i : DominatingSetInstance} (hw : WellFormed i)
    (hf : DominatingSetFeasible i) : ∃ c : Certificate, verify (i, c) = true ∧
      (bitEncode c).length ≤ 2 * (bitEncode i).length ^ 4 + (bitEncode i).length ^ 3 +
        4 * (bitEncode i).length + 2 := by
  classical
  obtain ⟨S, hS, hdom⟩ := hf
  have hlt {v : ℕ} (hv : v ∈ endpoints i.2.1) := lt_of_endpoint hw.1 hv
  obtain ⟨color⟩ := hw.2.1
  choose side hsub hside using exists_cut hw
  let E := endpoints i.2.1
  let A := E.filter fun v => ∃ h : v < i.1, color ⟨v, h⟩ = 0
  let D := E.filter fun v => ∃ h : v < i.1, ⟨v, h⟩ ∉ S
  let cuts := (E ×ˢ E ×ˢ E).map fun t => side t.1 t.2.1 t.2.2
  have hmemD (v : Fin i.1) : v.val ∈ D ↔ v ∉ S := by
    simp only [D, List.mem_filter, decide_eq_true_eq, Fin.eta, v.isLt, exists_true_left,
      and_iff_right_iff_imp]
    intro hv
    obtain ⟨u, -, h⟩ := (hdom v).resolve_left hv
    exact (joined_endpoints ((joined_iff hw.1).2 h)).2
  refine ⟨(A, D, cuts), verify_iff.2 ⟨hw.1, fun ⟨u, v⟩ he => ?_, hw.2.2.2, ?_, fun v hv => ?_,
    fun x hx y hy z hz hxy hyz hxz => ⟨side x y z, List.mem_map.2 ⟨(x, y, z), ?_, rfl⟩,
      hside x y z hxy hyz hxz⟩⟩, ?_⟩
  · lift u to Fin i.1 using (hw.1.2 _ he).1
    lift v to Fin i.1 using (hw.1.2 _ he).2.1
    have hne := color.valid (adj_of_mem hw.1 he)
    simp only [A, E, List.mem_filter, mem_endpoints he, decide_eq_true_eq, Fin.eta, Fin.is_lt,
      exists_true_left, true_and]
    omega
  · rw [← card_filter_mem fun v hv => hlt (List.mem_of_mem_filter hv)]
    have hsum := S.card_add_card_compl
    rw [Fintype.card_fin] at hsum
    have : (Finset.univ.filter fun v : Fin i.1 => v.val ∈ D) = Sᶜ := by ext v; simp [hmemD]
    rw [this]
    omega
  · lift v to Fin i.1 using hlt (List.mem_of_mem_filter hv)
    obtain ⟨u, hu, h⟩ := (hdom v).resolve_left ((hmemD v).1 hv)
    have h := (joined_iff hw.1).2 h
    exact ⟨u, (joined_endpoints h).1, fun h => (hmemD u).1 h hu, h⟩
  · simp [E, hx, hy, hz]
  · have hN : (bitEncode E).length ≤ (bitEncode i).length := by
      have : (bitEncode E).length ≤ _ := length_encode_endpoints_le i.2.1
      simp only [length_bitEncode_prod i, length_bitEncode_prod i.2]
      omega
    generalize (bitEncode i).length = N at hN ⊢
    have hA : (bitEncode A).length ≤ _ := length_bitEncode_sublist List.filter_sublist
    have hD : (bitEncode D).length ≤ _ := length_bitEncode_sublist List.filter_sublist
    have hE := (length_le_length_bitEncode E).trans hN
    have hC : (bitEncode cuts).length ≤ N * (N * N) * (2 * N + 1) := by
      refine (length_bitEncode_list_le (m := N) fun s hs => ?_).trans
        (Nat.mul_le_mul_right _ ?_)
      · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
        exact (length_bitEncode_sublist (hsub _ _ _)).trans hN
      · simp only [cuts, List.length_map, List.length_product]
        gcongr
    rw [length_bitEncode_prod, length_bitEncode_prod]
    dsimp only
    ring_nf at hC ⊢
    omega

/-- **DOMINATING SET on chordal bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingSetChordalBipartite_mem_NP :
    dominatingSetChordalBipartiteDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DominatingSetFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_list (polyCanonical_list cn))))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_list (polyDecodable_list dn))))
    (fun x => ?_) polyVerify (fun _ _ => sound) (2 * .X ^ 4 + .X ^ 3 + 4 * .X + 2) fun i h => ?_
  · unfold dominatingSetChordalBipartiteDec
    cases bitDecode (α := DominatingSetInstance) x <;> simp
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalBipartite
