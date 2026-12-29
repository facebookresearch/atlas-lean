/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-16931-008`), CC BY 4.0.
# Regular graphs with regular connected neighbourhoods (Friedgut)

E. Friedgut, Regular graphs with regular connected neighborhoods, Oberwolfach Rep. 16 (2019),
Report 19/2019 "Combinatorics, Probability and Computing", DOI 10.4171/OWR/2019/19.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Regular graphs with connected links

There are arbitrarily large finite graphs with a fixed five-term regularity tuple and connected
links for all cliques of size at most five. The construction uses twelve colors and products of
even cycles. Permuting the colors shows that a clique's number of extensions depends only on its
size. Each side of a cycle has six colors, so a clique of size at most five leaves a color on
each side available for paths in its link.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.RegularGraphsConnectedLinksWanted

/-- The link of a finite vertex set `S`: its common neighbourhood `{w | ∀ s ∈ S, s ~ w}`. -/
def link {V : Type*} (G : SimpleGraph V) (S : Finset V) : Set V :=
  {w | ∀ s ∈ S, G.Adj s w}

/-- The graph induced by `G` on `W` is `(d₁, …, d_r)`-regular: every `v ∈ W` has exactly `d₁`
neighbours in `W`, and `N(v) ∩ W` induces a `(d₂, …, d_r)`-regular graph. Neighbours are counted
with `Set.ncard`, which is `0` for an infinite set, so a vertex with infinitely many neighbours in
`W` counts as having `0`. -/
def IsTupleRegularOn {V : Type*} (G : SimpleGraph V) : Set V → List ℕ → Prop
  | _, [] => True
  | W, d :: ds => ∀ v ∈ W, (G.neighborSet v ∩ W).ncard = d ∧
      IsTupleRegularOn G (G.neighborSet v ∩ W) ds

/-- `G` has connected links of all orders up to `5`: `G` itself (the link of the empty
clique) and the graphs induced on the links of every vertex, edge, triangle, `K₄` and `K₅`
are connected. -/
def HasConnectedLinks {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.card ≤ 5 → G.IsClique (S : Set V) → (G.induce (link G S)).Connected

/-- Friedgut's question: for some `(a, b, c, d, e)` there are `(a, b, c, d, e)`-regular
graphs with connected links of all orders and arbitrarily many vertices. -/
def conjecture : Prop :=
  ∃ a b c d e : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
    IsTupleRegularOn G Set.univ [a, b, c, d, e] ∧ HasConnectedLinks G

private abbrev Color := Bool × Fin 6
private abbrev Axis := Equiv.Perm Color
private abbrev side (i : Axis) (c : Color) := (i c).1
private abbrev Site (m : ℕ) := ZMod (m + 2)
private abbrev Edge (m : ℕ) := Site m × Bool
private abbrev Chamber (m : ℕ) := Axis → Edge m
private abbrev Vertex (m : ℕ) := Color × (Axis → Site m)

private def pos {m : ℕ} (e : Edge m) (b : Bool) : Site m :=
  if b && e.2 then e.1 + 1 else e.1

-- The other edge through the same site on side b.
private def turn {m : ℕ} (b : Bool) (e : Edge m) : Edge m :=
  if b then (if e.2 then e.1 + 1 else e.1 - 1, !e.2) else (e.1, !e.2)

private lemma pos_turn {m : ℕ} (b : Bool) (e : Edge m) :
    pos (turn b e) b = pos e b := by
  obtain ⟨x, t⟩ := e
  cases b <;> cases t <;> simp [turn, pos]

private lemma pos_turn_ne {m : ℕ} (b : Bool) (e : Edge m) :
    pos (turn (!b) e) b ≠ pos e b := by
  have : Fact (1 < m + 2) := ⟨by omega⟩
  obtain ⟨x, t⟩ := e
  cases b <;> cases t <;> simp [turn, pos]

private lemma edge_cases {m : ℕ} {e f : Edge m} (b : Bool) (h : pos f b = pos e b) :
    f = e ∨ f = turn b e := by
  obtain ⟨x, t⟩ := e
  obtain ⟨y, u⟩ := f
  cases b <;> cases t <;> cases u <;> simp_all [pos, turn, eq_sub_iff_add_eq]

private def point {m : ℕ} (p : Chamber m) (c : Color) : Vertex m :=
  (c, fun i ↦ pos (p i) (side i c))

private def graph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj x y := x.1 ≠ y.1 ∧ ∃ p : Chamber m, point p x.1 = x ∧ point p y.1 = y
  symm := ⟨by
    rintro x y ⟨h, p, hx, hy⟩
    exact ⟨h.symm, p, hy, hx⟩⟩
  loopless := ⟨fun x h ↦ h.1 rfl⟩

private lemma point_adj {m : ℕ} (p : Chamber m) {c d : Color} (h : c ≠ d) :
    (graph m).Adj (point p c) (point p d) := ⟨h, p, rfl, rfl⟩

private lemma pos_of_point {m : ℕ} {p : Chamber m} {v : Vertex m}
    (h : point p v.1 = v) (i : Axis) : pos (p i) (side i v.1) = v.2 i :=
  congrArg (fun w : Vertex m ↦ w.2 i) h

private def Fits {m : ℕ} (p : Chamber m) (S : Finset (Vertex m)) :=
  ∀ v ∈ S, point p v.1 = v

private lemma same_other {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma extend_chamber {m : ℕ} {p : Chamber m} {S : Finset (Vertex m)}
    (hp : Fits p S) {x : Vertex m} (hx : x ∈ link (graph m) S) :
    ∃ q : Chamber m, Fits q (insert x S) := by
  classical
  have coord (i : Axis) : ∃ e : Edge m, pos e (side i x.1) = x.2 i ∧
      ∀ v ∈ S, pos e (side i v.1) = v.2 i := by
    by_cases ht : ∃ v ∈ S, side i v.1 = side i x.1
    · obtain ⟨v, hv, he⟩ := ht
      obtain ⟨_, q, hqv, hqx⟩ := hx v hv
      refine ⟨p i, ?_, fun w hw ↦ pos_of_point (hp w hw) i⟩
      calc
        _ = pos (p i) (side i v.1) := by rw [he]
        _ = v.2 i := pos_of_point (hp v hv) i
        _ = pos (q i) (side i v.1) := (pos_of_point hqv i).symm
        _ = x.2 i := by rw [he]; exact pos_of_point hqx i
    · by_cases hs : S.Nonempty
      · obtain ⟨u, hu⟩ := hs
        obtain ⟨_, q, hqu, hqx⟩ := hx u hu
        refine ⟨q i, pos_of_point hqx i, fun v hv ↦ ?_⟩
        have eqs : side i v.1 = side i u.1 := by
          have h₁ := fun h ↦ ht ⟨v, hv, h⟩
          have h₂ := fun h ↦ ht ⟨u, hu, h⟩
          exact same_other h₁ h₂
        rw [eqs, pos_of_point hqu i, ← pos_of_point (hp u hu) i, ← eqs]
        exact pos_of_point (hp v hv) i
      · refine ⟨(x.2 i, false), by simp [pos], fun v hv ↦ (hs ⟨v, hv⟩).elim⟩
  choose q hq hS using coord
  refine ⟨q, fun v hv ↦ ?_⟩
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact Prod.ext rfl (funext hq)
  · exact Prod.ext rfl (funext fun i ↦ hS i v hv)

private lemma clique_chamber {m : ℕ} {S : Finset (Vertex m)}
    (hS : (graph m).IsClique (S : Set (Vertex m))) : ∃ p : Chamber m, Fits p S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ (0, false), by simp [Fits]⟩
  | @insert x S hnot ih =>
    have sub := Finset.subset_insert x S
    obtain ⟨p, hp⟩ := ih (fun _ ha _ hb h ↦ hS (sub ha) (sub hb) h)
    apply extend_chamber hp
    exact fun v hv ↦ hS (sub hv) (Finset.mem_insert_self _ _) (fun e ↦ hnot (e ▸ hv))

private abbrev colors {m : ℕ} (S : Finset (Vertex m)) := S.image Prod.fst

private lemma color_free {m : ℕ} {S : Finset (Vertex m)} {x : Vertex m}
    (hx : x ∈ link (graph m) S) : x.1 ∉ colors S := by
  rintro h
  obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h
  exact (hx v hv).1 he

private lemma point_mem {m : ℕ} {S : Finset (Vertex m)} {p : Chamber m}
    (hp : Fits p S) {c : Color} (hc : c ∉ colors S) : point p c ∈ link (graph m) S := by
  intro v hv
  have h : v.1 ≠ c := fun e ↦ hc (Finset.mem_image.mpr ⟨v, hv, e⟩)
  exact ⟨h, p, hp v hv, rfl⟩

private abbrev Free {m : ℕ} (S : Finset (Vertex m)) := {c : Color // c ∉ colors S}
private abbrev Chart {m : ℕ} (S : Finset (Vertex m)) := {p : Chamber m // Fits p S}

private def entry {m : ℕ} {S : Finset (Vertex m)} (p : Chart S) (c : Free S) :
    ↥(link (graph m) S) := ⟨point p.val c.val, point_mem p.property c.property⟩

private def Joined {m : ℕ} {S : Finset (Vertex m)} (p q : Chart S) : Prop :=
  ∀ c d : Free S, ((graph m).induce (link (graph m) S)).Reachable (entry p c) (entry q d)

private lemma joined_refl {m : ℕ} {S : Finset (Vertex m)} (p : Chart S) : Joined p p := by
  intro c d
  by_cases he : c = d
  · subst d
    exact .rfl
  · apply SimpleGraph.Adj.reachable
    exact point_adj p.val (fun h ↦ he (Subtype.ext h))

private lemma joined_trans {m : ℕ} {S : Finset (Vertex m)} {p q r : Chart S}
    (hp : Joined p q) (hq : Joined q r) : Joined p r :=
  fun c d ↦ (hp c c).trans (hq c d)

private lemma joined_overlap {m : ℕ} {S : Finset (Vertex m)} {p q : Chart S} (c : Free S)
    (he : point p.val c.val = point q.val c.val) : Joined p q := by
  have h : entry p c = entry q c := Subtype.ext he
  intro a b
  exact (joined_refl p a c).trans (h ▸ joined_refl q c b)

private lemma spare {m : ℕ} {S : Finset (Vertex m)} (hS : S.card ≤ 5) (i : Axis) (b : Bool) :
    ∃ c : Free S, side i c = b := by
  classical
  let f (k : Fin 6) : Color := i.symm (b, k)
  have inj : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd (i.symm.injective h)
  have small : (colors S).card ≤ 5 := (Finset.card_image_le (s := S) (f := Prod.fst)).trans hS
  by_contra! hn
  have sub : Finset.univ.image f ⊆ colors S := by
    intro c hc
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    by_contra h
    exact hn ⟨f k, h⟩ (by simp [side, f])
  have hh := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at hh
  simp at hh
  omega

private lemma edge_induction {m : ℕ} (P : Edge m → Prop) (e : Edge m) (he : P e)
    (step : ∀ u v b, pos u b = pos v b → P u → P v) (f : Edge m) : P f := by
  have start : P (e.1, false) := step e _ false rfl he
  have allNat (k : ℕ) : P (e.1 + k, false) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      apply step (e.1 + k, true) _ true
      · simp [pos, add_assoc]
      · exact step (e.1 + k, false) _ false rfl ih
  have cast := ZMod.natCast_zmod_val (f.1 - e.1)
  have h := allNat (f.1 - e.1).val
  rw [cast, add_comm, sub_add_cancel] at h
  exact step (f.1, false) f false rfl h

private lemma replace_axis {m : ℕ} {S : Finset (Vertex m)} (hs : S.card ≤ 5)
    (p q : Chart S) (i : Axis) (hag : ∀ j, j ≠ i → p.val j = q.val j) : Joined p q := by
  classical
  have overlap (r t : Chart S) (h : ∀ j, j ≠ i → r.val j = t.val j) (b : Bool)
      (hb : pos (r.val i) b = pos (t.val i) b) : Joined r t := by
    obtain ⟨c, hc⟩ := spare hs i b
    apply joined_overlap c
    refine Prod.ext rfl ?_
    funext j
    change pos (r.val j) (side j c.val) = pos (t.val j) (side j c.val)
    by_cases hj : j = i
    · subst j
      simpa only [hc] using hb
    · rw [h j hj]
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx⟩ := hS
    exact overlap p q hag (side i x.1)
      ((pos_of_point (p.property x hx) i).trans (pos_of_point (q.property x hx) i).symm)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hS
    let chart (e : Edge m) : Chart S :=
      ⟨Function.update p.val i e, by simp [Fits, hempty]⟩
    have h₁ : chart (p.val i) = p := Subtype.ext (Function.update_eq_self _ _)
    have h₂ : chart (q.val i) = q := by
      apply Subtype.ext
      funext j
      by_cases hj : j = i <;> simp [chart, hj, hag]
    rw [← h₂]
    apply edge_induction (fun e ↦ Joined p (chart e)) (p.val i)
    · rw [h₁]
      exact joined_refl p
    · intro u v b hb hu
      apply joined_trans hu
      apply overlap (chart u) (chart v) (by intro j hj; simp [chart, hj]) b
      simpa [chart] using hb

private lemma all_joined {m : ℕ} {S : Finset (Vertex m)} (hs : S.card ≤ 5) (p q : Chart S) :
    Joined p q := by
  classical
  let mix (A : Finset Axis) : Chart S := ⟨fun i ↦ if i ∈ A then q.val i else p.val i, by
    intro v hv
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i ∈ A
    · simpa [point, hi] using pos_of_point (q.property v hv) i
    · simpa [point, hi] using pos_of_point (p.property v hv) i⟩
  have walk (A : Finset Axis) : Joined p (mix A) := by
    induction A using Finset.induction_on with
    | empty =>
      have he : mix ∅ = p := Subtype.ext (by funext i; simp [mix])
      rw [he]
      exact joined_refl p
    | @insert i A _ ih =>
      apply joined_trans ih (replace_axis hs _ _ i ?_)
      intro j hj
      simp [mix, hj]
  have he : mix Finset.univ = q := Subtype.ext (by funext i; simp [mix])
  simpa only [he] using walk Finset.univ

private lemma connected_links (m : ℕ) : HasConnectedLinks (graph m) := by
  classical
  intro S hs hc
  obtain ⟨p, hp⟩ := clique_chamber hc
  have rep (x : ↥(link (graph m) S)) : ∃ q : Chart S, ∃ c : Free S, entry q c = x := by
    obtain ⟨q, hq⟩ := extend_chamber hp x.property
    exact ⟨⟨q, fun v hv ↦ hq v (Finset.mem_insert_of_mem hv)⟩, ⟨_, color_free x.property⟩,
      Subtype.ext (hq _ (Finset.mem_insert_self _ _))⟩
  obtain ⟨c, _⟩ := spare hs 1 false
  exact { preconnected := fun x y ↦ by
            obtain ⟨q, a, rfl⟩ := rep x
            obtain ⟨r, b, rfl⟩ := rep y
            exact all_joined hs q r a b
          nonempty := ⟨entry ⟨p, hp⟩ c⟩ }

-- Relative to a chamber through a nonempty clique, a new color has a binary choice
-- precisely in coordinates where every member of the clique is on the opposite side.
private abbrev Choices (T : Finset Color) :=
  {u : Color × (Axis → Bool) // u.1 ∉ T ∧
    ∀ d ∈ T, ∀ i : Axis, side i d = side i u.1 → u.2 i = false}

private def adjusted {m : ℕ} {T : Finset Color} (p : Chamber m) (u : Choices T) : Chamber m :=
  fun i ↦ if u.val.2 i then turn (!(side i u.val.1)) (p i) else p i

private lemma adjusted_fits {m : ℕ} {S : Finset (Vertex m)} {p : Chamber m} (hp : Fits p S)
    (u : Choices (colors S)) : Fits (adjusted p u) S := by
  intro v hv
  refine Eq.trans ?_ (hp v hv)
  refine Prod.ext rfl ?_
  funext i
  change pos (adjusted p u i) (side i v.1) = pos (p i) (side i v.1)
  by_cases he : side i v.1 = side i u.val.1
  · simp [adjusted, u.property.2 _ (Finset.mem_image_of_mem _ hv) i he]
  · have h : side i v.1 = !(side i u.val.1) := by
      exact same_other he (Bool.not_ne_self _)
    rw [h]
    cases ht : u.val.2 i <;> simp [adjusted, ht, pos_turn]

private def decode {m : ℕ} {S : Finset (Vertex m)} (p : Chart S) (u : Choices (colors S)) :
    ↥(link (graph m) S) :=
  ⟨point (adjusted p.val u) u.val.1, point_mem (adjusted_fits p.property u) u.property.1⟩

private lemma decode_injective {m : ℕ} {S : Finset (Vertex m)} (p : Chart S) :
    Function.Injective (decode p) := by
  rintro ⟨⟨c, f⟩, hf⟩ ⟨⟨d, g⟩, hg⟩ h
  have e : c = d := congrArg (fun v : ↥(link (graph m) S) ↦ v.val.1) h
  subst d
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext i
  have hh := congrArg (fun v : ↥(link (graph m) S) ↦ v.val.2 i) h
  change pos (if f i then turn (!(side i c)) (p.val i) else p.val i) (side i c) =
    pos (if g i then turn (!(side i c)) (p.val i) else p.val i) (side i c) at hh
  cases h₁ : f i <;> cases h₂ : g i <;> simp [h₁, h₂, pos_turn_ne,
    (pos_turn_ne (side i c) (p.val i)).symm] at hh ⊢

private lemma decode_surjective {m : ℕ} {S : Finset (Vertex m)} (p : Chart S) (hs : S.Nonempty) :
    Function.Surjective (decode p) := by
  classical
  intro x
  obtain ⟨q, hq⟩ := extend_chamber p.property x.property
  let c := x.val.1
  have hx : point q c = x.val := hq _ (Finset.mem_insert_self _ _)
  have agree (v) (hv : v ∈ S) (i : Axis) :
      pos (q i) (side i v.1) = pos (p.val i) (side i v.1) :=
    (pos_of_point (hq _ (Finset.mem_insert_of_mem hv)) i).trans
      (pos_of_point (p.property _ hv) i).symm
  let f (i : Axis) := decide (pos (q i) (side i c) ≠ pos (p.val i) (side i c))
  let u : Choices (colors S) := ⟨(c, f), color_free x.property, by
    intro d hd i he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
    simpa [f, ← he] using agree v hv i⟩
  refine ⟨u, Subtype.ext (Eq.trans ?_ hx)⟩
  refine Prod.ext rfl ?_
  funext i
  change pos (adjusted p.val u i) (side i c) = pos (q i) (side i c)
  by_cases he : pos (q i) (side i c) = pos (p.val i) (side i c)
  · simp [adjusted, u, f, he]
  · obtain ⟨v, hv⟩ := hs
    have ha := agree v hv i
    have hne : side i v.1 ≠ side i c := fun eq ↦ he (eq ▸ ha)
    have hb : side i v.1 = !(side i c) := same_other hne (Bool.not_ne_self _)
    rw [hb] at ha
    rcases edge_cases _ ha with h | h
    · exact (he (h ▸ rfl)).elim
    · simpa [adjusted, u, f, he] using congrArg (fun e ↦ pos e (side i c)) h.symm

private lemma perm_colors (T U : Finset Color) (h : T.card = U.card) :
    ∃ ρ : Axis, ∀ c, c ∈ T ↔ ρ c ∈ U := by
  classical
  let a : ↥T ≃ ↥U := Fintype.equivOfCardEq (by simpa using h)
  let b : {c : Color // c ∉ T} ≃ {c : Color // c ∉ U} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, h])
  let e := ((Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumCongr a b)).trans
    (Equiv.sumCompl (· ∈ U))
  refine ⟨e, fun c ↦ ?_⟩
  by_cases hc : c ∈ T
  · simp [e, Equiv.sumCompl, hc]
  · simpa [e, Equiv.sumCompl, hc] using (b ⟨c, hc⟩).property

private def relabel {T U : Finset Color} (ρ : Axis) (h : ∀ c, c ∈ T ↔ ρ c ∈ U)
    (u : Choices T) : Choices U := by
  refine ⟨(ρ u.val.1, fun i ↦ u.val.2 (ρ.trans i)), fun hc ↦ u.property.1 ((h _).mpr hc), ?_⟩
  intro d hd i he
  obtain ⟨c, rfl⟩ := ρ.surjective d
  exact u.property.2 c ((h _).mpr hd) (ρ.trans i) he

private lemma choices_card {T U : Finset Color} (h : T.card = U.card) :
    Nat.card (Choices T) = Nat.card (Choices U) := by
  obtain ⟨ρ, he⟩ := perm_colors T U h
  have hs (c : Color) : c ∈ U ↔ ρ.symm c ∈ T := by simpa using (he (ρ.symm c)).symm
  apply Nat.card_congr
  exact
    { toFun := relabel ρ he
      invFun := relabel ρ.symm hs
      left_inv := fun u ↦ by
        apply Subtype.ext
        apply Prod.ext
        · exact ρ.symm_apply_apply _
        · funext i
          change u.val.2 (ρ.trans (ρ.symm.trans i)) = u.val.2 i
          simp [← Equiv.trans_assoc]
      right_inv := fun u ↦ by
        apply Subtype.ext
        apply Prod.ext
        · exact ρ.apply_symm_apply _
        · funext i
          change u.val.2 (ρ.symm.trans (ρ.trans i)) = u.val.2 i
          simp [← Equiv.trans_assoc] }

private noncomputable def degreeAt (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ T : Finset Color, T.card = k then Nat.card (Choices h.choose) else 0

private lemma link_card {m : ℕ} {S : Finset (Vertex m)} {p : Chamber m} (hp : Fits p S)
    (hs : S.Nonempty) : (link (graph m) S).ncard = degreeAt (colors S).card := by
  classical
  let q : Chart S := ⟨p, hp⟩
  have h : ∃ T : Finset Color, T.card = (colors S).card := ⟨_, rfl⟩
  rw [degreeAt, dite_eq_left h, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective (decode q)
    ⟨decode_injective q, decode_surjective q hs⟩)).symm.trans (choices_card h.choose_spec.symm)

private noncomputable def degrees (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | l + 1 => degreeAt (k + 1) :: degrees (k + 1) l

private lemma regular_link {m : ℕ} (l : ℕ) {S : Finset (Vertex m)} {p : Chamber m}
    (hp : Fits p S) : IsTupleRegularOn (graph m) (link (graph m) S)
      (degrees (colors S).card l) := by
  classical
  induction l generalizing S p with
  | zero => trivial
  | succ l ih =>
    intro x hx
    obtain ⟨q, hq⟩ := extend_chamber hp hx
    have hcolor := color_free hx
    have hcard : (colors (insert x S)).card = (colors S).card + 1 := by
      change (Finset.image Prod.fst (insert x S)).card = _
      rw [Finset.image_insert, Finset.card_insert_of_notMem hcolor]
    have he : (graph m).neighborSet x ∩ link (graph m) S = link (graph m) (insert x S) := by
      ext y
      simp [link, SimpleGraph.neighborSet]
    rw [he, ← hcard]
    exact ⟨link_card hq (Finset.insert_nonempty _ _), ih hq⟩

private lemma regular_comap {α β : Type*} (e : α ≃ β) (G : SimpleGraph β)
    (W : Set β) (ds : List ℕ) (h : IsTupleRegularOn G W ds) :
    IsTupleRegularOn (G.comap e) (e ⁻¹' W) ds := by
  induction ds generalizing W with
  | nil => trivial
  | cons d ds ih =>
    intro x hx
    obtain ⟨h₁, h₂⟩ := h (e x) hx
    refine ⟨?_, ih _ h₂⟩
    rw [← h₁, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl)

private lemma links_comap {α β : Type*} (e : α ≃ β) (G : SimpleGraph β)
    (h : HasConnectedLinks G) : HasConnectedLinks (G.comap e) := by
  classical
  intro S hS hc
  let T := S.map e.toEmbedding
  have hT : G.IsClique (T : Set β) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hc ha hb (fun he ↦ hxy (congrArg e he))
  have he (x : α) : x ∈ link (G.comap e) S ↔ e x ∈ link G T := by
    constructor
    · intro hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
      exact hx a ha
    · intro hx a ha
      exact hx _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
  let iso : (G.comap e).induce (link (G.comap e) S) ≃g G.induce (link G T) :=
    { toEquiv := e.subtypeEquiv he
      map_rel_iff' := Iff.rfl }
  exact iso.connected_iff.mpr (h T (by simpa [T] using hS) hT)

/--
Resolved true: Resolved affirmatively by Friedgut and Iluz (Hyper-regular graphs and high
dimensional expanders, Israel J. Math. 256 (2023) 233-267, arXiv:2010.03829, Theorem 1.1 with
Definitions 1.7 and 1.13): for every n there are infinite families of (d0, ..., d_{n-1})-regular
graphs whose clique complexes are λ-expanders with λ < 1. With n = 7 the graph and the links of
all cliques of size at most 5 are connected, which answers Friedgut's question (Oberwolfach
Report 19/2019, p. 1132). Source: E. Friedgut, Y. Iluz, Hyper-regular graphs and high
dimensional expanders, Israel J. Math. 256 (2023) 233-267, arXiv:2010.03829,
https://doi.org/10.1007/s11856-023-2511-y. Moved from
`OpenConjectures/GraphTheory/RegularGraphsConnectedLinks`.
-/
public theorem conjecture_holds : conjecture
    := by
  classical
  refine ⟨degreeAt 1, degreeAt 2, degreeAt 3, degreeAt 4, degreeAt 5, fun N ↦ ?_⟩
  let e := (Fintype.equivFin (Vertex N)).symm
  have large := Fintype.card_le_of_injective
    (fun z : Site N ↦ ((false, 0), fun _ ↦ z) : Site N → Vertex N)
    (fun x y h ↦ congrArg (fun v : Vertex N ↦ v.2 1) h)
  rw [ZMod.card] at large
  refine ⟨_, (Nat.le_add_right N 2).trans large, (graph N).comap e, ?_,
    links_comap e _ (connected_links N)⟩
  have hp : Fits (fun _ ↦ (0, false) : Chamber N) ∅ := by simp [Fits]
  have h := regular_link 5 hp
  have hr : IsTupleRegularOn (graph N) Set.univ (degrees 0 5) := by
    simpa [colors, link] using h
  exact regular_comap e _ Set.univ _ hr

end MathlibExt.GraphTheory.RegularGraphsConnectedLinksWanted
