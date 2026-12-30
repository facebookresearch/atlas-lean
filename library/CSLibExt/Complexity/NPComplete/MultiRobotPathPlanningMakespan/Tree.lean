/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Transport
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Loops of robots on trees

Cut at a leaf. The crossings are connected by slides away from the leaf and by transfers
between two of its parent's branches. A transfer changes the transport by one local swap.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

open Equiv Equiv.Perm SimpleGraph Finset

namespace Painting

variable {V : Type} [DecidableEq V] [Fintype V] {G T : SimpleGraph V}

/-- A site is vacant or holds a token colored by the name of a site. -/
abbrev Board (V : Type) := V → Option V

/-- Sites holding tokens, without regard to color. -/
def occ (f : Board V) : Finset V := univ.filter fun x => f x ≠ none

omit [DecidableEq V] in
/-- A site on a finite board is occupied exactly when it holds a token. -/
@[simp] theorem mem_occ {f : Board V} {x} : x ∈ occ f ↔ f x ≠ none := by simp [occ]

/-- Move the contents of two sites past one another. -/
def shift (f : Board V) (x y : V) : Board V := f ∘ swap x y

omit [Fintype V] in
/-- After exchanging `x` and `y`, site `z` holds the previous contents of `swap x y z`. -/
@[simp] theorem shift_apply (f : Board V) (x y z : V) : shift f x y z = f (swap x y z) := rfl

omit [Fintype V] in
/-- Exchanging the contents of the same two sites twice restores the board. -/
@[simp] theorem shift_twice (f : Board V) (x y : V) : shift (shift f x y) x y = f := by
  funext z; simp

omit [Fintype V] in
/-- Exchanging two sites gives the same board in either order of the sites. -/
theorem shift_comm (f : Board V) (x y : V) : shift f x y = shift f y x := by
  unfold shift; rw [swap_comm]

private theorem occ_shift (f : Board V) (x y : V) :
    occ (shift f x y) = (occ f).map (swap x y).toEmbedding := by
  ext z; simp [mem_map_equiv]

/-- Closure under slides out of an occupied site along edges of `G`. -/
def Stable (G : SimpleGraph V) (U : Set (Board V)) : Prop :=
  ∀ ⦃f⦄, f ∈ U → ∀ ⦃x y⦄, G.Adj x y → f x ≠ none → f y = none → shift f x y ∈ U

/-- At a center and one neighboring site holding tokens, two other vacant neighbors allow the
six slides exchanging the tokens. Such tokens must have the same color. -/
def Fork (G : SimpleGraph V) (U : Set (Board V)) : Prop :=
  ∀ ⦃f⦄, f ∈ U → ∀ ⦃p a b l⦄, G.Adj p a → G.Adj p b → G.Adj p l → b ≠ l →
    f p ≠ none → f a ≠ none → f b = none → f l = none → f p = f a

variable {U W S : Set (Board V)} {f g : Board V} {a b p l : V}

omit [Fintype V] in
/-- In a set of boards closed under slides, exchanging adjacent sites of a member keeps it
in the set if at least one site is vacant. -/
theorem Stable.slide (h : Stable G U) (hf : f ∈ U) (adj : G.Adj a b)
    (h₀ : f a = none ∨ f b = none) : shift f a b ∈ U := by
  by_cases ha : f a = none
  · by_cases hb : f b = none
    · have e : shift f a b = f := by
        funext i; simp only [shift_apply, swap_apply_def]; split_ifs <;> grind
      rwa [e]
    rw [shift_comm]; exact h hf adj.symm hb ha
  exact h hf adj ha (h₀.resolve_left ha)

-- On *uncolored* occupancies the closure under swapping two sites is transitive. Apply
-- this on the remaining sites of the tree, allowing a shortcut through the parent.
private def Link (P : Finset V → Prop) (a b : V) : Prop :=
  ∀ ⦃B⦄, P B → P (B.map (swap a b).toEmbedding)

omit [Fintype V] in
private theorem Link.refl (P : Finset V → Prop) (a : V) : Link P a a := by
  intro B h
  have e : B.map (swap a a).toEmbedding = B := by ext; simp
  rwa [e]

omit [Fintype V] in
private theorem Link.trans {P : Finset V → Prop} {c : V} (h : Link P a b) (k : Link P b c) :
    Link P a c := by
  by_cases ab : a = b
  · subst b; exact k
  by_cases ac : a = c
  · subst c; exact .refl P a
  intro B hb
  have eq : ((B.map (swap b c).toEmbedding).map (swap a b).toEmbedding).map
      (swap b c).toEmbedding = B.map (swap a c).toEmbedding := by
    ext i
    simp only [mem_map_equiv, Equiv.symm_swap]
    rw [swap_comm a c, ← swap_mul_swap_mul_swap ab ac]; rfl
  rw [← eq]
  exact k (h (k hb))

omit [Fintype V] in
private theorem Link.bypass {P : Finset V → Prop}
    (adj : ∀ a b, T.Adj a b → a ≠ p → b ≠ p → Link P a b)
    (via : ∀ a b, T.Adj p a → T.Adj p b → Link P a b)
    (reach : T.Reachable a b) (ha : a ≠ p) (hb : b ≠ p) : Link P a b := by
  obtain ⟨w⟩ := reach
  suffices (a ≠ p → Link P a b) ∧ (a = p → ∀ c, T.Adj p c → Link P c b) from this.1 ha
  clear ha
  induction w with
  | nil => exact ⟨fun _ => .refl _ _, fun e => (hb e).elim⟩
  | @cons x y z h w ih =>
    obtain ⟨i, j⟩ := ih hb
    constructor
    · intro hx
      by_cases hy : y = p
      · exact j hy x (hy ▸ h.symm)
      exact (adj x y h hx hy).trans (i hy)
    · rintro rfl c hc
      exact (via c y hc h).trans (i h.ne.symm)

omit [Fintype V] in
private theorem all_masks {P : Finset V → Prop} {B C : Finset V}
    (h : P B) (hc : B.card = C.card) (X : V → Prop)
    (out : ∀ i, ¬X i → (i ∈ B ↔ i ∈ C))
    (step : ∀ x y, X x → X y → Link P x y) : P C := by
  induction B using WellFounded.induction (measure (fun b : Finset V => (b \ C).card)).wf with
  | h B ih =>
    by_cases e : B = C
    · rwa [← e]
    obtain ⟨x, hx, nx⟩ := Finset.not_subset.mp (fun s => e (eq_of_subset_of_card_le s hc.ge))
    obtain ⟨y, hy, ny⟩ := Finset.not_subset.mp (fun s => e (eq_of_subset_of_card_le s hc.le).symm)
    have xx : X x := by_contra fun n => nx ((out x n).mp hx)
    have xy : X y := by_contra fun n => ny ((out y n).mpr hy)
    let D := B.map (swap x y).toEmbedding
    have eq : D \ C = (B \ C).erase x := by
      ext i; simp only [D, mem_map_equiv, Equiv.symm_swap, mem_erase, mem_sdiff, swap_apply_def]
      split_ifs <;> grind
    refine ih D ?_ (step x y xx xy h) (by simpa [D] using hc) ?_
    · change (D \ C).card < (B \ C).card
      rw [eq]; exact card_lt_card (erase_ssubset (mem_sdiff.mpr ⟨hx, nx⟩))
    · intro i hi
      simpa only [D, mem_map_equiv, Equiv.symm_swap, swap_apply_of_ne_of_ne
        (show i ≠ x by grind) (show i ≠ y by grind)] using out i hi

-- Removing the parent from the smaller tree turns its neighbors into a clique of possible
-- transfers. If the parent is occupied, the fork condition says the two tokens agree.
omit [Fintype V] in
private theorem transfer (le : T ≤ G) (fork : Fork G S) (sub : U ⊆ S) (st : Stable T U)
    (pl : G.Adj p l) (pa : T.Adj p a) (pb : T.Adj p b) (bl : b ≠ l)
    (hf : f ∈ U) (vac : f p = none ∨ f l = none) (ha : f a ≠ none) (hb : f b = none) :
    shift f a b ∈ U := by
  have ap := pa.ne.symm
  have bp := pb.ne.symm
  have ab : a ≠ b := by grind
  by_cases hp : f p = none
  · have h := st hf pa.symm ha hp
    have k := st h pb (by simpa using ha) (by simp [swap_apply_of_ne_of_ne ab.symm bp, hb])
    have e : shift (shift f a p) p b = shift f a b := by
      funext i
      by_cases h₁ : i = a
      · simp [h₁, swap_apply_of_ne_of_ne ap ab, hp, hb]
      by_cases h₂ : i = b
      · simp [h₂]
      by_cases h₃ : i = p
      · simp [h₃, swap_apply_of_ne_of_ne ab.symm bp, swap_apply_of_ne_of_ne pa.ne pb.ne, hp, hb]
      simp [swap_apply_of_ne_of_ne h₃ h₂, swap_apply_of_ne_of_ne h₁ h₃,
        swap_apply_of_ne_of_ne h₁ h₂]
    rwa [← e]
  · have same := fork (sub hf) (le pa) (le pb) pl bl hp ha hb (vac.resolve_left hp)
    have h := st hf pb hp hb
    have k := st h pa.symm (by simpa [swap_apply_of_ne_of_ne ap ab] using ha) (by simp [hb])
    have e : shift (shift f p b) a p = shift f a b := by
      funext i
      by_cases h₁ : i = a
      · simp [h₁]
      by_cases h₂ : i = b
      · simp [h₂, swap_apply_of_ne_of_ne ab.symm bp, same]
      by_cases h₃ : i = p
      · simp [h₃, swap_apply_of_ne_of_ne ap ab, swap_apply_of_ne_of_ne pa.ne pb.ne, same]
      simp [swap_apply_of_ne_of_ne h₁ h₃, swap_apply_of_ne_of_ne h₃ h₂,
        swap_apply_of_ne_of_ne h₁ h₂]
    rwa [← e]

private def Paired (U W : Set (Board V)) (p l : V) (B : Finset V) : Prop :=
  ∃ f ∈ U, occ f = B ∧ shift f p l ∈ W ∧ (f p = none ∨ f l = none)

private theorem paired_link (ap : a ≠ p) (al : a ≠ l) (bp : b ≠ p) (bl : b ≠ l)
    (mv : ∀ Z ∈ ({U, W} : Set (Set (Board V))), ∀ g ∈ Z, g p = none ∨ g l = none →
      (g a ≠ none → g b = none → shift g a b ∈ Z) ∧
      (g b ≠ none → g a = none → shift g a b ∈ Z)) : Link (Paired U W p l) a b := by
  rintro _ ⟨f, hf, rfl, hw, vac⟩
  by_cases eq : f a = none ↔ f b = none
  · have e : (occ f).map (swap a b).toEmbedding = occ f := by
      ext i; simp only [mem_map_equiv, symm_swap, mem_occ, swap_apply_def]; split_ifs <;> grind
    rw [e]; exact ⟨f, hf, rfl, hw, vac⟩
  have u := mv U (by simp) f hf vac
  have w := mv W (by simp) _ hw (by simpa using vac.symm)
  simp only [shift_apply, swap_apply_of_ne_of_ne ap al, swap_apply_of_ne_of_ne bp bl] at w
  have e : shift (shift f a b) p l = shift (shift f p l) a b := by
    funext i
    by_cases h₁ : i = a ∨ i = b ∨ i = p ∨ i = l
    · rcases h₁ with rfl | rfl | rfl | rfl <;>
        simp [swap_apply_of_ne_of_ne ap al, swap_apply_of_ne_of_ne bp bl,
          swap_apply_of_ne_of_ne ap.symm bp.symm, swap_apply_of_ne_of_ne al.symm bl.symm]
    simp only [shift_apply, swap_apply_def]; split_ifs <;> grind
  refine ⟨shift f a b, by tauto, occ_shift _ _ _, by rw [e]; tauto, ?_⟩
  simpa [swap_apply_of_ne_of_ne ap.symm bp.symm, swap_apply_of_ne_of_ne al.symm bl.symm] using vac

private structure Sheet (T : SimpleGraph V) (X : Finset V) (U : Set (Board V)) : Prop where
  stable : Stable T U
  unique : Set.InjOn occ U
  size : ∀ ⦃f⦄, f ∈ U → ∀ ⦃g⦄, g ∈ U → (occ f).card = (occ g).card
  outside : ∀ ⦃f⦄, f ∈ U → ∀ ⦃g⦄, g ∈ U → ∀ i ∉ X, f i = g i

private def Cross (f : Board V) (p l : V) : Prop := ¬(f p = none ↔ f l = none)

variable {X : Finset V}

private theorem cross_all (le : T ≤ G) (fork : Fork G S) (pl : G.Adj p l)
    (verts : ∀ ⦃x y⦄, T.Adj x y → x ∈ X) (conn : ∀ x ∈ X, ∀ y ∈ X, T.Reachable x y)
    (nl : l ∉ X) (u : Sheet T X U) (w : Sheet T X W) (us : U ⊆ S) (ws : W ⊆ S)
    (hf : f ∈ U) (cf : Cross f p l) (hw : shift f p l ∈ W) (hg : g ∈ U) (cg : Cross g p l) :
    shift g p l ∈ W := by
  have side {Z : Set (Board V)} (hz : Z ∈ ({U, W} : Set (Set (Board V)))) :
      Stable T Z ∧ Z ⊆ S := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨u.stable, us⟩
    · exact ⟨w.stable, ws⟩
  have away {x y} (h : T.Adj x y) : x ≠ l := ne_of_mem_of_not_mem (verts h) nl
  have link : ∀ x y, x ∈ X ∧ x ≠ p → y ∈ X ∧ y ≠ p → Link (Paired U W p l) x y := by
    rintro x y ⟨xx, xp⟩ ⟨yy, yp⟩
    refine Link.bypass (T := T) (p := p) ?_ ?_ (conn x xx y yy) xp yp
    · intro a b ab ap bp
      apply paired_link ap (away ab) bp (away ab.symm)
      exact fun _ hz _ hk _ => ⟨fun ha hb => (side hz).1 hk ab ha hb,
        fun _ ha => (side hz).1.slide hk ab (Or.inl ha)⟩
    · intro a b pa pb
      apply paired_link pa.ne.symm (away pa.symm) pb.ne.symm (away pb.symm)
      intro Z hz k hk vac
      obtain ⟨st, sub⟩ := side hz
      exact ⟨transfer le fork sub st pl pa pb (away pb.symm) hk vac, fun hb ha => by
        rw [shift_comm]; exact transfer le fork sub st pl pb pa (away pa.symm) hk vac hb ha⟩
  have seed : Paired U W p l (occ f) := ⟨f, hf, rfl, hw, by unfold Cross at cf; tauto⟩
  have out : ∀ i, ¬(i ∈ X ∧ i ≠ p) → (i ∈ occ f ↔ i ∈ occ g) := by
    intro i hi
    by_cases ip : i = p
    · subst i
      have := u.outside hf hg l nl
      simp only [mem_occ]; unfold Cross at cf cg; grind
    rw [mem_occ, mem_occ, u.outside hf hg i (fun h => hi ⟨h, ip⟩)]
  obtain ⟨k, hk, eq, mw, _⟩ := all_masks seed (u.size hf hg) _ out link
  exact u.unique hk hg eq ▸ mw

private theorem extend (le : T ≤ G) (st : Stable G S) (fork : Fork G S) (pl : G.Adj p l)
    (verts : ∀ ⦃x y⦄, T.Adj x y → x ∈ X) (conn : ∀ x ∈ X, ∀ y ∈ X, T.Reachable x y)
    (px : p ∈ X) (nl : l ∉ X)
    (old : ∀ f ∈ S, ∃ U ⊆ S, f ∈ U ∧ Sheet T X U) (f : Board V) (hf : f ∈ S) :
    ∃ U ⊆ S, f ∈ U ∧ Sheet (T ⊔ edge p l) (insert l X) U := by
  have stable {Z : Set (Board V)} (h : Stable T Z)
      (k : ∀ g ∈ Z, Cross g p l → shift g p l ∈ Z) : Stable (T ⊔ edge p l) Z := by
    intro g hg x y adj hx hy
    rcases (sup_adj _ _ _ _).mp adj with a | a
    · exact h hg a hx hy
    rcases ((edge_adj ..).mp a).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact k g hg (by unfold Cross; tauto)
    · rw [shift_comm]; exact k g hg (by unfold Cross; tauto)
  obtain ⟨U, us, fu, u⟩ := old f hf
  by_cases hit : ∃ g ∈ U, Cross g p l
  · obtain ⟨g, gu, cg⟩ := hit
    have gs := st.slide (us gu) pl (by unfold Cross at cg; tauto)
    obtain ⟨W, ws, gw, w⟩ := old _ gs
    have opp : Cross (shift g p l) p l := by simpa [Cross, iff_comm] using cg
    have diff {a b} (ha : a ∈ U) (hb : b ∈ W) (eq : occ a = occ b) : False := by
      have e : l ∈ occ a ↔ l ∈ occ b := by rw [eq]
      rw [mem_occ, mem_occ, u.outside ha gu l nl, w.outside hb gw l nl,
        shift_apply, swap_apply_right] at e
      unfold Cross at cg; tauto
    refine ⟨U ∪ W, Set.union_subset us ws, Or.inl fu, stable ?_ ?_, ?_, ?_, ?_⟩
    · rintro a (ha | ha) x y adj hx hy
      · exact Or.inl (u.stable ha adj hx hy)
      · exact Or.inr (w.stable ha adj hx hy)
    · rintro a (ha | ha) ca
      · exact Or.inr (cross_all le fork pl verts conn nl u w us ws gu cg gw ha ca)
      · exact Or.inl (cross_all le fork pl verts conn nl w u ws us gw opp (by simpa) ha ca)
    · rintro a (ha | ha) b (hb | hb) e
      · exact u.unique ha hb e
      · exact (diff ha hb e).elim
      · exact (diff hb ha e.symm).elim
      · exact w.unique ha hb e
    · have sz : ∀ a ∈ U ∪ W, (occ a).card = (occ g).card := by
        rintro a (ha | ha)
        · exact u.size ha gu
        · simpa [occ_shift] using w.size ha gw
      exact fun a ha b hb => (sz a ha).trans (sz b hb).symm
    · intro a ha b hb i hi
      simp only [mem_insert, not_or] at hi
      have fix : ∀ z ∈ U ∪ W, z i = g i := by
        rintro z (hz | hz)
        · exact u.outside hz gu i hi.2
        · simpa [swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem px hi.2).symm hi.1] using
            w.outside hz gw i hi.2
      exact (fix a ha).trans (fix b hb).symm
  · exact ⟨U, us, fu, stable u.stable (fun g h c => (hit ⟨g, h, c⟩).elim), u.unique,
      u.size, fun _ a _ b i hi => u.outside a b i (fun h => hi (mem_insert_of_mem h))⟩

-- Start with a single vertex and extend by a boundary edge until the tree spans the graph.
/-- If all fork exchanges preserve colors on a slide-closed set, there is a connected spanning
subgraph on which the coloring reached from `f` is determined by its occupied set. -/
private theorem tree_sheet (hG : G.Connected) (st : Stable G S) (fork : Fork G S) (hf : f ∈ S) :
    ∃ T ≤ G, T.Connected ∧ ∃ U ⊆ S, f ∈ U ∧ Stable T U ∧ Set.InjOn occ U := by
  classical
  let P (X : Finset V) : Prop := X.Nonempty ∧ ∃ T ≤ G,
    (∀ ⦃x y⦄, T.Adj x y → x ∈ X) ∧ (∀ x ∈ X, ∀ y ∈ X, T.Reachable x y) ∧
    (∀ g ∈ S, ∃ U ⊆ S, g ∈ U ∧ Sheet T X U)
  obtain ⟨v⟩ := hG.nonempty
  have start : P {v} := by
    refine ⟨singleton_nonempty _, ⊥, bot_le, fun x y h => (show False from h).elim, ?_, ?_⟩
    · simp
    · intro g hg
      exact ⟨{g}, Set.singleton_subset_iff.mpr hg, rfl, fun _ _ _ _ h => (show False from h).elim,
        Set.injOn_singleton _ _, by simp, by simp⟩
  obtain ⟨X, hx, max⟩ := (univ.filter P).exists_max_image card
    ⟨{v}, mem_filter.mpr ⟨mem_univ _, start⟩⟩
  obtain ⟨⟨x, xx⟩, T, le, verts, conn, old⟩ := (mem_filter.mp hx).2
  have all : ∀ y, y ∈ X := by
    intro y
    by_contra hy
    obtain ⟨path⟩ := hG x y
    obtain ⟨d, _, hp, hl⟩ := path.exists_boundary_dart X xx hy
    let p := d.fst
    let l := d.snd
    change p ∈ X at hp
    change l ∉ X at hl
    have pl : G.Adj p l := d.adj
    let H := T ⊔ edge p l
    have bridge : H.Adj p l := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, pl.ne⟩)
    have link : ∀ z ∈ insert l X, H.Reachable z p := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact bridge.symm.reachable
      exact (conn z hz p hp).mono le_sup_left
    have h : P (insert l X) := by
      refine ⟨insert_nonempty _ _, H, sup_le le ((edge_le_iff G).mpr (Or.inr pl)), ?_,
        fun a ha b hb => (link a ha).trans (link b hb).symm,
        extend le st fork pl verts conn hp hl old⟩
      intro a b ab
      rcases (sup_adj _ _ _ _).mp ab with h | h
      · exact mem_insert_of_mem (verts h)
      rcases ((edge_adj ..).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hp]
    have lt := max _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [card_insert_of_notMem hl] at lt
    omega
  obtain ⟨U, us, fu, hu⟩ := old f hf
  have : Nonempty V := hG.nonempty
  exact ⟨T, le, ⟨fun a b => conn _ (all a) _ (all b)⟩, U, us, fu, hu.stable, hu.unique⟩

variable {B C D : Finset V}

/-- The two boards show the transport `e`, with the colors carried along. -/
structure Shows (f g : Board V) (e : B ≃ C) : Prop where
  start : occ f = B
  finish : occ g = C
  carries : ∀ i : B, g (e i) = f i

variable {e : B ≃ C} {d : C ≃ D} {k : Board V}

omit [DecidableEq V] in
/-- If a transport carries the colors of `f` to `g`, its inverse carries those of `g` to `f`. -/
theorem Shows.reverse (h : Shows f g e) : Shows g f e.symm :=
  ⟨h.finish, h.start, fun i => by simpa using (h.carries (e.symm i)).symm⟩

omit [DecidableEq V] in
/-- If `e` carries the colors of `f` to `g` and `d` those of `g` to `k`, their composition
carries the colors of `f` to `k`. -/
theorem Shows.append (h : Shows f g e) (t : Shows g k d) : Shows f k (e.trans d) :=
  ⟨h.start, t.finish, fun i => (t.carries (e i)).trans (h.carries i)⟩

omit [DecidableEq V] in
private theorem Shows.unique (h : Shows f g e) (t : Shows f k e) : g = k := by
  classical
  funext x
  by_cases hx : x ∈ C
  · obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    simpa [hi] using (h.carries i).trans (t.carries i).symm
  have ng : x ∉ occ g := by rwa [h.finish]
  have nk : x ∉ occ k := by rwa [t.finish]
  simp only [mem_occ, not_not] at ng nk
  rw [ng, nk]

omit [DecidableEq V] in
/-- On a finite set of sites, if `occ f = B` and `e : B ≃ C`, there exists a board `g` with
`occ g = C` whose color at each `e i` is the color of `f` at `i`. -/
theorem show_transport (f : Board V) (e : B ≃ C) (h : occ f = B) : ∃ g, Shows f g e := by
  classical
  let g := fun x => if hx : x ∈ C then f (e.symm ⟨x, hx⟩) else none
  refine ⟨g, h, ?_, fun i => by simp [g]⟩
  ext x
  by_cases hx : x ∈ C
  · have he : (e.symm ⟨x, hx⟩ : V) ∈ occ f := by rw [h]; exact Subtype.property _
    simpa [g, hx] using he
  simp [g, hx]

/-- In a finite graph, suppose `occ f = B` and `a` and `b` are adjacent, with `a` occupied
and `b` vacant in `f`. There exists an equivalence `B ≃ occ (shift f a b)` realized in one
slide, carrying the colors of `f` to `shift f a b` and acting on `B` by `swap a b`. -/
theorem shift_slide (hf : occ f = B) (adj : G.Adj a b) (ha : f a ≠ none) (hb : f b = none) :
    ∃ e : B ≃ occ (shift f a b), Slides G _ _ e 1 ∧ Shows f (shift f a b) e ∧
      ∀ i : B, (e i : V) = swap a b i := by
  subst B
  have ok (x : V) : x ∈ occ f ↔ swap a b x ∈ occ (shift f a b) := by simp
  let e := (swap a b).subtypeEquiv ok
  exact ⟨e, .slide _ adj (by simpa) (by simp [hb]) (fun _ => rfl),
    ⟨rfl, rfl, fun i => by change f (swap a b (swap a b i)) = _; simp⟩, fun _ => rfl⟩

private theorem Shows.slide_eq (h : Shows f g e) (mv : ∀ i : B, (e i : V) = swap a b i) :
    g = shift f a b := by
  have hh : occ (shift f a b) = C := by
    ext x
    rw [occ_shift, h.start, mem_map_equiv, symm_swap]
    constructor
    · intro hx
      have eq := mv ⟨_, hx⟩
      simp only [swap_apply_self] at eq
      exact eq ▸ (e ⟨_, hx⟩).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      have eq : x = swap a b i := by simpa [hi] using mv i
      rw [eq, swap_apply_self]; exact i.property
  exact h.unique ⟨h.start, hh, fun i => by simp [mv]⟩

/-- Membership in a set closed under slides is invariant along every transport. -/
theorem Stable.along (st : Stable G U) {n} (he : Slides G B C e n) (h : Shows f g e) :
    f ∈ U ↔ g ∈ U := by
  induction he generalizing f g with
  | nil => rw [h.unique ⟨h.start, h.start, fun _ => rfl⟩]
  | @slide B C e x y adj src dst mv =>
    rw [h.slide_eq mv]
    rw [← h.start, mem_occ] at src dst
    have hy := not_not.mp dst
    exact ⟨fun hf => st hf adj src hy, fun hg => by
      simpa using st.slide hg adj (Or.inl (by simp [hy]))⟩
  | @append B C D e d _ _ _ _ ih₁ ih₂ =>
    obtain ⟨k, hk⟩ := show_transport f e h.start
    apply (ih₁ hk).trans
    exact ih₂ ⟨hk.finish, h.finish, fun i => by
      simpa using (h.carries (e.symm i)).trans (hk.carries (e.symm i)).symm⟩
  | reverse _ ih => exact (ih h.reverse).symm

-- The two possible orders of borrowing the vacant neighbors lead to the same occupancy.
omit [Fintype V] in
private theorem three (pa : G.Adj p a) (pb : G.Adj p b) (pl : G.Adj p l) (bl : b ≠ l)
    (hp : p ∈ B) (ha : a ∈ B) (nb : b ∉ B) (nl : l ∉ B) :
    ∃ e : B ≃ ↥(insert l (insert b ((B.erase p).erase a))), Slides G _ _ e 3 ∧
      ∀ i : B, (e i : V) = if (i : V) = p then b else if (i : V) = a then l else i := by
  have ap := pa.ne.symm
  have ab := ne_of_mem_of_not_mem ha nb
  have al := ne_of_mem_of_not_mem ha nl
  obtain ⟨u, hu, mu⟩ := slide_into pb hp nb
  obtain ⟨v, hv, mv⟩ := slide_into (B := insert b (B.erase p)) pa.symm
    (by simp [ap, ha]) (by simp [pb.ne])
  obtain ⟨w, hw, mw⟩ := slide_into (B := insert p ((insert b (B.erase p)).erase a)) pl
    (mem_insert_self _ _) (by simp [pl.ne.symm, bl.symm, nl])
  have eq : insert l (insert b ((B.erase p).erase a)) =
      insert l ((insert p ((insert b (B.erase p)).erase a)).erase p) := by
    ext; simp only [mem_insert, mem_erase]; have := pb.ne; grind
  rw [eq]
  refine ⟨_, (hu.append hv).append hw, fun i => ?_⟩
  have ib := ne_of_mem_of_not_mem i.property nb
  have il := ne_of_mem_of_not_mem i.property nl
  simp only [trans_apply, mw, mv, mu]
  by_cases ip : (i : V) = p
  · simp [ip, swap_apply_of_ne_of_ne ab.symm pb.ne.symm,
      swap_apply_of_ne_of_ne pb.ne.symm bl]
  by_cases ia : (i : V) = a
  · simp [ia, ap, swap_apply_of_ne_of_ne ap ab]
  simp [ip, ia, swap_apply_of_ne_of_ne ip ib, swap_apply_of_ne_of_ne ia ip,
    swap_apply_of_ne_of_ne ip il]

omit [Fintype V] in
private theorem six (pa : G.Adj p a) (pb : G.Adj p b) (pl : G.Adj p l) (bl : b ≠ l)
    (hp : p ∈ B) (ha : a ∈ B) (nb : b ∉ B) (nl : l ∉ B) :
    Within G B B (swap (⟨p, hp⟩ : B) ⟨a, ha⟩) 6 := by
  obtain ⟨u, hu, mu⟩ := three pa pb pl bl hp ha nb nl
  have alt := three pa pl pb bl.symm hp ha nl nb
  rw [insert_comm b l] at alt
  obtain ⟨v, hv, mv⟩ := alt
  have eq : u.trans v.symm = swap (⟨p, hp⟩ : B) ⟨a, ha⟩ := by
    apply Equiv.ext
    intro i
    apply v.injective
    rw [trans_apply, apply_symm_apply]
    apply Subtype.ext
    rw [mu, mv, swap_apply_def]
    have := pa.ne
    simp only [Subtype.ext_iff]
    split_ifs <;> simp_all
  rw [← eq]
  exact ⟨6, le_rfl, hu.append hv.reverse⟩

-- Color each token by a representative of its orbit under transported exchanges. By
-- `mem_closure_isSwap`, it suffices to show that every loop preserves this coloring.
open MulAction in
/-- If a loop at `B` in a finite connected graph is not generated by exchanges, there is a
slide-closed family `S` of colorings of `B.card` tokens satisfying `Fork`. Some subfamily is
closed under slides on a connected spanning subgraph but not under all slides on `G`. -/
theorem obstruction (hG : G.Connected) {q : Perm B} {n} (loop : Slides G B B q n)
    (bad : q ∉ Subgroup.closure (Exchanges G B)) :
    ∃ S : Set (Board V), Stable G S ∧ Fork G S ∧ (∀ f ∈ S, (occ f).card = B.card) ∧
      ∃ T ≤ G, T.Connected ∧ ∃ U ⊆ S, Stable T U ∧ ¬Stable G U := by
  classical
  let H := Subgroup.closure (Exchanges G B)
  let R := orbitRel H B
  let color (i : B) : V := (Quotient.out (Quotient.mk R i) : B)
  have same (i j : B) : color i = color j ↔ i ∈ orbit H j := by
    change _ ↔ R i j
    constructor
    · intro h
      have e : (Quotient.mk R i).out = (Quotient.mk R j).out := Subtype.ext h
      exact Quotient.exact (by rw [← Quotient.out_eq (Quotient.mk R i), e, Quotient.out_eq])
    · exact fun h => congrArg (fun t : Quotient R => (t.out : V)) (Quotient.sound h)
  let f : Board V := fun i => if hi : i ∈ B then some (color ⟨i, hi⟩) else none
  have fB : occ f = B := by ext i; by_cases hi : i ∈ B <;> simp [f, hi]
  have fc (i : B) : f i = some (color i) := by simp [f]
  let S : Set (Board V) := {g | ∃ C : Finset V, ∃ e : B ≃ C, ∃ m, Slides G B C e m ∧ Shows f g e}
  have fs : f ∈ S := ⟨B, _, 0, .nil _, fB, fB, fun _ => rfl⟩
  have st : Stable G S := by
    rintro g ⟨C, e, m, he, h⟩ x y adj hx hy
    obtain ⟨d, hd, t, _⟩ := shift_slide h.finish adj hx hy
    exact ⟨_, _, _, he.append hd, h.append t⟩
  have fork : Fork G S := by
    rintro g ⟨C, e, m, he, h⟩ p a b l pa pb pl bl hp ha nb nl
    have cp : p ∈ C := by rwa [← h.finish, mem_occ]
    have ca : a ∈ C := by rwa [← h.finish, mem_occ]
    have cb : b ∉ C := by simp [← h.finish, nb]
    have cl : l ∉ C := by simp [← h.finish, nl]
    let i := e.symm ⟨p, cp⟩
    let j := e.symm ⟨a, ca⟩
    have ne : i ≠ j := fun z => pa.ne (congrArg Subtype.val (e.symm.injective z))
    have ex : swap i j ∈ Exchanges G B := by
      refine ⟨⟨i, j, ne, rfl⟩, C, e, ⟨m, he⟩, ?_⟩
      rw [← trans_assoc, symm_trans_swap_trans]
      simpa [i, j] using six pa pb pl bl cp ca cb cl
    have mem : i ∈ orbit H j := mem_orbit_iff.mpr
      ⟨⟨swap i j, Subgroup.subset_closure ex⟩, swap_apply_right i j⟩
    have eq : f i = f j := by rw [fc, fc, (same i j).mpr mem]
    simpa [i, j] using (h.carries i).trans (eq.trans (h.carries j).symm)
  have sz : ∀ g ∈ S, (occ g).card = B.card := by
    rintro g ⟨C, e, m, _, h⟩
    rw [h.finish, card_eq_of_equiv e.symm]
  obtain ⟨T, le, conn, U, us, fu, stab, uniq⟩ := tree_sheet hG st fork fs
  refine ⟨S, st, fork, sz, T, le, conn, U, us, stab, fun good => bad ?_⟩
  obtain ⟨g, h⟩ := show_transport f q fB
  have eq := uniq ((good.along loop h).mp fu) fu (h.finish.trans fB.symm)
  subst g
  refine (mem_closure_isSwap (S := Exchanges G B) (fun _ h => h.1)).mpr
    ⟨Set.toFinite _, fun i => ?_⟩
  exact (same _ _).mp (Option.some.inj (by rw [← fc, ← fc, h.carries]))

end Painting

end MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
