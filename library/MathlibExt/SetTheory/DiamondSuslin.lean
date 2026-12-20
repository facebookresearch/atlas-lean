/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.InfinitaryCombinatorics.Diamond
public import MathlibExt.SetTheory.Tree.Suslin

import MathlibExt.SetTheory.Tree.BranchingAntichain

/-!
# Diamond implies the existence of a Suslin tree

In `MetaMathlibExt.diamond_aleph_one_implies_exists_suslin_tree` we build countable levels
by extending branches through guessed dense sets.
-/

@[expose] public section

namespace MetaMathlibExt

open Cardinal

section Helpers

open Ordinal Set

universe u

private abbrev Height := (ℵ₁ : Cardinal.{u}).ord.ToType

private structure Vertex where
  ht : Height.{u}
  num : ℕ

private theorem vertex_ext {x y : Vertex} (h : x.ht = y.ht) (e : x.num = y.num) : x = y := by
  cases x
  cases y
  congr

private theorem count_below (a : Height.{u}) : Countable (Iio a) := by
  have hm : #(Iio a) < (ℵ₁ : Cardinal.{u}) :=
    (Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType _)
  exact mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hm)

private theorem count_vertices (a : Height) : Countable {x : Vertex // x.ht < a} := by
  let := count_below a
  let f : {x : Vertex // x.ht < a} → Iio a × ℕ := fun x => (⟨x.val.ht, x.property⟩, x.val.num)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    (vertex_ext (congrArg (fun p => p.1.val) h) (congrArg Prod.snd h))
  exact hi.countable

-- A row lists the paths of all vertices at one height.
private abbrev Row := ℕ → Height.{u} → ℕ
private abbrev Table := Height.{u} → Row.{u}

private noncomputable def path (P : Table) (x : Vertex) (j : Height) : ℕ :=
  if j = x.ht then x.num else P x.ht x.num j

@[instance_reducible]
private noncomputable def treeOrder (P : Table) : PartialOrder Vertex where
  le x y := x.ht ≤ y.ht ∧ ∀ j ≤ x.ht, path P x j = path P y j
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, fun j hj =>
    (h.2 j hj).trans (g.2 j (hj.trans h.1))⟩
  le_antisymm x y h g := by
    have e := le_antisymm h.1 g.1
    exact vertex_ext e (by simpa [path, e] using h.2 x.ht le_rfl)

private def Under (P : Table) (x y : Vertex) : Prop :=
  let _ := treeOrder P
  x ≤ y

private theorem under_trans {P : Table} {x y z : Vertex} (h : Under P x y)
    (g : Under P y z) : Under P x z :=
  ⟨h.1.trans g.1, fun j hj => (h.2 j hj).trans (g.2 j (hj.trans h.1))⟩

private def Fits (P : Table) (x : Vertex) (f : Height → ℕ) : Prop :=
  ∀ j ≤ x.ht, path P x j = f j

private def Coherent (P : Table) (i : Height) (f : Height → ℕ) : Prop :=
  ∀ j < i, Fits P ⟨j, f j⟩ f

private def DenseBelow (P : Table) (i : Height) (D : Set Vertex) : Prop :=
  ∀ x : Vertex, x.ht < i → ∃ y ∈ D, y.ht < i ∧ Under P x y

private def Good (P : Table) (i : Height) (D : Set Vertex) (r : Row) : Prop :=
  (∀ n, Coherent P i (r n)) ∧
  (∀ x : Vertex, x.ht < i → ∃ m n, m ≠ n ∧ Fits P x (r m) ∧ Fits P x (r n)) ∧
  (Nonempty {x : Vertex // x.ht < i} → DenseBelow P i D → ∀ n, ∃ y ∈ D, y.ht < i ∧ Fits P y (r n))

private theorem fits_under {P : Table} {x y : Vertex} (h : x.ht < y.ht)
    (hf : Fits P x (P y.ht y.num)) : Under P x y := by
  refine ⟨h.le, fun j hj => ?_⟩
  rw [hf j hj]
  simp [path, (hj.trans_lt h).ne]

-- Enumerate the lower heights and extend the current vertex to reach each in turn.
private theorem branch {P : Table} {i : Height} {D : Height → Set Vertex}
    (ih : ∀ j < i, Good P j (D j) (P j)) (x : Vertex) (hx : x.ht < i) :
    ∃ f, Coherent P i f ∧ Fits P x f := by
  classical
  let B := {y : Vertex // y.ht < i}
  let := count_below i
  let : Nonempty (Iio i) := ⟨⟨x.ht, hx⟩⟩
  obtain ⟨a, ha⟩ := exists_surjective_nat (Iio i)
  have step (n : ℕ) (y : B) : ∃ z : B, Under P y.val z.val ∧ (a n).val ≤ z.val.ht := by
    by_cases h : y.val.ht < (a n).val
    · obtain ⟨m, _, _, hm, _⟩ := (ih _ (a n).property).2.1 y.val h
      exact ⟨⟨⟨(a n).val, m⟩, (a n).property⟩, fits_under h hm, le_rfl⟩
    · exact ⟨y, ⟨le_rfl, fun _ _ => rfl⟩, le_of_not_gt h⟩
  choose next hn using step
  let s : ℕ → B := Nat.rec ⟨x, hx⟩ next
  have mono {m n : ℕ} (h : m ≤ n) : Under P (s m).val (s n).val := by
    induction h with
    | refl => exact ⟨le_rfl, fun _ _ => rfl⟩
    | @step n _ ih' => exact under_trans ih' (hn n (s n)).1
  have cover (j : Height) (hj : j < i) : ∃ n, j ≤ (s n).val.ht := by
    obtain ⟨n, he⟩ := ha ⟨j, hj⟩
    exact ⟨n + 1, (congrArg Subtype.val he).ge.trans (hn n (s n)).2⟩
  let f (j : Height) := if h : j < i then path P (s (cover j h).choose).val j else 0
  have agree (n : ℕ) : Fits P (s n).val f := by
    intro j hj
    have h := hj.trans_lt (s n).property
    dsimp [f]
    rw [dite_eq_left h]
    rcases le_total n (cover j h).choose with le | le
    · exact (mono le).2 j hj
    · exact ((mono le).2 j (cover j h).choose_spec).symm
  refine ⟨f, ?_, agree 0⟩
  intro j hj k hk
  obtain ⟨n, hn'⟩ := cover j hj
  rw [← agree n j hn', ← agree n k (hk.trans hn')]
  rcases hn'.eq_or_lt with e | e
  · have he : (⟨j, path P (s n).val j⟩ : Vertex) = (s n).val :=
      vertex_ext e (by simp [path, e])
    rw [he]
  · have hc := (ih _ (s n).property).1 (s n).val.num j e k hk
    have hp (l : Height) (hl : l < (s n).val.ht) :
        path P (s n).val l = P (s n).val.ht (s n).val.num l := by simp [path, hl.ne]
    rw [hp j e, hp k (hk.trans_lt e)]
    exact hc

private theorem good_exists {P : Table} {i : Height} {D : Height → Set Vertex}
    (ih : ∀ j < i, Good P j (D j) (P j)) : ∃ r, Good P i (D i) r := by
  classical
  let B := {x : Vertex // x.ht < i}
  by_cases h : Nonempty B
  · let := count_vertices i
    obtain ⟨a, ha⟩ := exists_surjective_nat B
    have pick (x : B) : ∃ f, Coherent P i f ∧ Fits P x.val f ∧
        (DenseBelow P i (D i) → ∃ y ∈ D i, y.ht < i ∧ Fits P y f) := by
      by_cases hd : DenseBelow P i (D i)
      · obtain ⟨y, hy, hlt, hxy⟩ := hd x.val x.property
        obtain ⟨f, hf, fy⟩ := branch ih y hlt
        exact ⟨f, hf, fun j hj => (hxy.2 j hj).trans (fy j (hj.trans hxy.1)),
          fun _ => ⟨y, hy, hlt, fy⟩⟩
      · obtain ⟨f, hf, fx⟩ := branch ih x.val x.property
        exact ⟨f, hf, fx, fun e => (hd e).elim⟩
    choose f hf using pick
    refine ⟨fun n => f (a (n / 2)), fun n => (hf _).1, ?_, fun _ hd n => (hf _).2.2 hd⟩
    intro x hx
    obtain ⟨m, hm⟩ := ha ⟨x, hx⟩
    refine ⟨2 * m, 2 * m + 1, by omega, ?_, ?_⟩
    · simp only [show 2 * m / 2 = m by omega, hm]
      exact (hf ⟨x, hx⟩).2.1
    · simp only [show (2 * m + 1) / 2 = m by omega, hm]
      exact (hf ⟨x, hx⟩).2.1
  · exact ⟨fun _ _ => 0, fun _ j hj => (h ⟨⟨⟨j, 0⟩, hj⟩⟩).elim,
      fun x hx => (h ⟨⟨x, hx⟩⟩).elim, fun e => (h e).elim⟩

-- The specification at a stage only refers to rows strictly below it.
private theorem good_of_agree {P Q : Table} {i : Height} {D : Set Vertex} {r : Row}
    (e : ∀ j < i, P j = Q j) (h : Good P i D r) : Good Q i D r := by
  have eq (x : Vertex) (hx : x.ht < i) (k : Height) : path P x k = path Q x k := by
    simp only [path, e _ hx]
  have fits (x : Vertex) (hx : x.ht < i) {f} (hf : Fits P x f) : Fits Q x f :=
    fun j hj => (eq x hx j).symm.trans (hf j hj)
  refine ⟨fun n j hj => fits _ hj (h.1 n j hj), ?_, ?_⟩
  · intro x hx
    obtain ⟨m, n, hmn, hm, hn⟩ := h.2.1 x hx
    exact ⟨m, n, hmn, fits x hx hm, fits x hx hn⟩
  · intro ne hd n
    have hd' : DenseBelow P i D := by
      intro x hx
      obtain ⟨y, hy, hyi, he⟩ := hd x hx
      exact ⟨y, hy, hyi, he.1, fun j hj =>
        (eq x hx j).trans ((he.2 j hj).trans (eq y hyi j).symm)⟩
    obtain ⟨y, hy, hyi, hf⟩ := h.2.2 ne hd' n
    exact ⟨y, hy, hyi, fits y hyi hf⟩

private theorem build (D : Height → Set Vertex) : ∃ P : Table, ∀ i, Good P i (D i) (P i) := by
  classical
  let cut (i : Height) (q : ∀ j, j < i → Row) : Table :=
    fun j => if h : j < i then q j h else fun _ _ => 0
  let step (i : Height) (q : ∀ j, j < i → Row) : Row :=
    Classical.epsilon (Good (cut i q) i (D i))
  let P : Table := wellFounded_lt.fix step
  refine ⟨P, fun i => ?_⟩
  refine wellFounded_lt.induction (C := fun j => Good P j (D j) (P j)) i ?_
  intro i ih
  let Q := cut i (fun j _ => P j)
  have e (j) (hj : j < i) : Q j = P j := by simp [Q, cut, hj]
  have prev (j) (hj : j < i) : Good Q j (D j) (Q j) := by
    rw [e j hj]
    exact good_of_agree (fun k hk => (e k (hk.trans hj)).symm) (ih j hj)
  have he : P i = step i (fun j _ => P j) := wellFounded_lt.fix_eq step i
  rw [he]
  exact good_of_agree e (Classical.epsilon_spec (good_exists prev))

-- Code vertices by single countable ordinals. A diagonal club makes both a chosen
-- extension and its code available below the guessing height.
private theorem guesses (h : Diamond (ℵ₁ : Cardinal.{u})) :
    ∃ D : Height.{u} → Set Vertex, ∀ A : Set Vertex, ∀ g : Vertex → Vertex,
      ∃ i : Height, Nonempty {x : Vertex // x.ht < i} ∧ D i ⊆ A ∧
        ∀ x : Vertex, x.ht < i → g x ∈ A → g x ∈ D i ∧ (g x).ht < i := by
  let W := Iio (ℵ₁ : Cardinal.{u}).ord
  have hc : Order.cof W = ℵ₁ := by
    rw [show Order.cof W = _ from Ordinal.cof_Iio _, ← Ordinal.lift_cof,
      isRegular_aleph_one.cof_ord, Cardinal.lift_aleph, Ordinal.lift_one]
  let _ : IsRegularCardinalOrder W := ⟨by
    rw [hc, show typeLT W = _ from Ordinal.type_lt_Iio _, Cardinal.lift_ord,
      Cardinal.lift_aleph, Ordinal.lift_one]⟩
  let z : W := ⟨0, Cardinal.ord_pos.mpr (aleph_pos _)⟩
  let _ : Nonempty W := ⟨z⟩
  let _ : NoMaxOrder W := (noTopOrder_iff_noMaxOrder W).mp
    (Order.one_lt_cof_iff.mp (by rw [hc]; exact one_lt_aleph0.trans aleph0_lt_aleph_one))
  have hco : Order.cof W ≠ ℵ₀ := hc ▸ aleph0_lt_aleph_one.ne'
  have hcard : #(Height.{u} × ℕ) ≤ #Height.{u} := by
    simp only [mk_prod, mk_nat, lift_aleph0, Cardinal.lift_id'.{0, u}, mk_ord_toType,
      mul_aleph0_eq aleph0_lt_aleph_one.le, le_refl]
  obtain ⟨c⟩ := hcard
  let e : W ≃o Height := Ordinal.ToType.mk
  let code (x : Vertex) : W := e.symm (c (x.ht, x.num))
  have inj : Function.Injective code := by
    intro x y he
    have he' := c.injective (e.symm.injective he)
    exact vertex_ext (congrArg Prod.fst he') (congrArg Prod.snd he')
  obtain ⟨S, _, hs⟩ := h
  refine ⟨fun i => {x | (code x).val ∈ S (e.symm i)}, fun A g => ?_⟩
  let F (a : W) (n : ℕ) := g ⟨e a, n⟩
  let t (a : W) := ⋂ n : ℕ, Ioi (max (code (F a n)) (e.symm (F a n).ht))
  have ht : IsClub {b : W | ∀ a < b, b ∈ t a} :=
    IsClub.diag hco fun _ => IsClub.iInter_of_countable hco fun _ => isClub_Ioi _
  obtain ⟨b, hb, ht', hz⟩ := hs (code '' A) (ht.inter_Ioi z)
  have guess : Subtype.val '' (code '' A) ∩ Iio b.val = S b := hb
  refine ⟨e b, ⟨⟨⟨e z, 0⟩, e.strictMono hz⟩⟩, ?_, ?_⟩
  · intro x hx
    change (code x).val ∈ S (e.symm (e b)) at hx
    rw [e.symm_apply_apply, ← guess] at hx
    obtain ⟨⟨_, ⟨y, hy, rfl⟩, he⟩, _⟩ := hx
    exact inj (Subtype.ext he) ▸ hy
  · intro x hx hg
    have hlt := mem_iInter.mp (ht' (e.symm x.ht) (e.symm_apply_lt.mpr hx)) x.num
    change max (code (F _ _)) (e.symm (F _ _).ht) < b at hlt
    simp only [F, e.apply_symm_apply, max_lt_iff] at hlt
    refine ⟨?_, e.symm_apply_lt.mp hlt.2⟩
    change (code (g x)).val ∈ S (e.symm (e b))
    rw [e.symm_apply_apply, ← guess]
    exact ⟨⟨_, ⟨_, hg, rfl⟩, rfl⟩, hlt.1⟩

private theorem ancestor {P : Table} {D : Height → Set Vertex}
    (hp : ∀ i, Good P i (D i) (P i)) (x : Vertex) (j : Height) (hj : j ≤ x.ht) :
    ∃ y : Vertex, y.ht = j ∧ Under P y x := by
  rcases hj.eq_or_lt with rfl | h
  · exact ⟨x, rfl, le_rfl, fun _ _ => rfl⟩
  · exact ⟨⟨j, P x.ht x.num j⟩, rfl, fits_under h ((hp _).1 _ j h)⟩

private theorem strict_height (P : Table) :
    letI := treeOrder P
    StrictMono Vertex.ht := by
  let _ := treeOrder P
  intro x y h
  exact lt_of_le_of_ne h.le.1 fun e =>
    h.not_ge ⟨e.ge, fun j hj => (h.le.2 j (hj.trans e.ge)).symm⟩

private theorem tree_at {P : Table.{u}} {D : Height → Set Vertex}
    (hp : ∀ i, Good P i (D i) (P i)) :
    letI := treeOrder P
    ∀ [WellFoundedLT Vertex.{u}], IsTreeAt ℵ₁ Vertex.{u} := by
  let _ := treeOrder P
  intro wf
  have rank (x : Vertex) : WellFounded.rank LT.lt x = WellFounded.rank LT.lt x.ht := by
    refine (wellFounded_lt (α := Vertex.{u})).induction
      (C := fun y => WellFounded.rank LT.lt y = WellFounded.rank LT.lt y.ht) x ?_
    intro y ih
    rw [WellFounded.rank_eq LT.lt y, WellFounded.rank_eq LT.lt y.ht]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro a
      rw [ih a.val a.property]
      exact Ordinal.le_iSup _ (⟨a.val.ht, strict_height P a.property⟩ : Iio y.ht)
    · apply Ordinal.iSup_le
      intro a
      obtain ⟨z, hz, hzy⟩ := ancestor hp y a.val (le_of_lt a.property)
      have h : z < y := lt_of_le_not_ge hzy fun e =>
        (show z.ht < y.ht from hz.trans_lt a.property).not_ge e.1
      rw [← hz, ← ih z h]
      exact Ordinal.le_iSup _ (⟨z, h⟩ : Iio y)
  have hr (x : Vertex) : WellFounded.rank LT.lt x = typein LT.lt x.ht := by
    rw [rank, WellFounded.rank_eq_typein]
  refine ⟨?_, fun x => ⟨_, typein_lt_self x.ht, hr x⟩, ?_⟩
  · intro x y hy z hz _
    have yx : y ≤ x := le_of_lt hy
    have zx : z ≤ x := le_of_lt hz
    rcases le_total y.ht z.ht with l | l
    · exact Or.inl ⟨l, fun j hj => (yx.2 j hj).trans (zx.2 j (hj.trans l)).symm⟩
    · exact Or.inr ⟨l, fun j hj => (zx.2 j hj).trans (yx.2 j (hj.trans l)).symm⟩
  · intro o ho
    obtain ⟨i, hi⟩ := typein_surj (α := Height.{u}) LT.lt (ho.trans_eq (type_toType _).symm)
    refine ⟨⟨⟨i, 0⟩, (hr _).trans hi⟩, lt_aleph_one_iff.mpr (mk_le_aleph0_iff.mpr ?_)⟩
    have inj : Function.Injective (fun x : level Vertex.{u} o => x.val.num) := by
      intro x y e
      have ht (z : level Vertex.{u} o) : typein LT.lt z.val.ht = o :=
        (hr z.val).symm.trans z.property
      exact Subtype.ext (vertex_ext (typein_injective LT.lt ((ht x).trans (ht y).symm)) e)
    exact inj.countable

private theorem splitting {P : Table.{u}} {D : Height → Set Vertex}
    (hp : ∀ i, Good P i (D i) (P i)) :
    letI := treeOrder P
    ∀ a : Vertex.{u}, ∃ x y : Vertex, a < x ∧ a < y ∧ ¬ x ≤ y ∧ ¬ y ≤ x := by
  let _ := treeOrder P
  let _ : NoMaxOrder Height.{u} := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  intro a
  obtain ⟨i, hi⟩ := exists_gt a.ht
  obtain ⟨m, n, hmn, hm, hn⟩ := (hp i).2.1 a hi
  have above (k) (hk : Fits P a (P i k)) : a < (⟨i, k⟩ : Vertex) :=
    lt_of_le_not_ge (fits_under hi hk) fun h => hi.not_ge h.1
  have eq {m n : ℕ} (h : (⟨i, m⟩ : Vertex) ≤ ⟨i, n⟩) : m = n := by
    simpa [path] using h.2 i le_rfl
  exact ⟨_, _, above m hm, above n hn, fun h => hmn (eq h), fun h => hmn (eq h).symm⟩

end Helpers

/-- If diamond holds at `ℵ₁`, there exists a Suslin tree: a tree of height `ω₁` with countable
levels and no uncountable chain or antichain.

Source: J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 23, Theorem 23.16 (p. 422),
<https://euclid.colorado.edu/~monkd/full.pdf>. -/
public theorem diamond_aleph_one_implies_exists_suslin_tree.{u}
    (h : Diamond (ℵ₁ : Cardinal.{u})) :
    ∃ (α : Type u) (po : PartialOrder α) (wf : @WellFoundedLT α po.toLT),
      @IsSuslinTree α po wf
    := by
  classical
  obtain ⟨D, hd⟩ := guesses h
  obtain ⟨P, hp⟩ := build D
  let _ := treeOrder P
  let wf : WellFoundedLT Vertex.{u} :=
    Subrelation.wf (fun {_ _} h => strict_height P h) (InvImage.wf Vertex.ht wellFounded_lt)
  refine ⟨Vertex, treeOrder P, wf,
    (tree_at hp).isSuslinTreeAt_of_splits isRegular_aleph_one (splitting hp) ?_⟩
  intro A ha
  -- Adjoin the vertices with no extension in A to get a dense set.
  let E : Set Vertex := {y | y ∈ A ∨ ∀ z ∈ A, ¬ y ≤ z}
  have dense (x : Vertex) : ∃ y ∈ E, x ≤ y := by
    by_cases h : ∃ y ∈ A, x ≤ y
    · obtain ⟨y, hy, he⟩ := h
      exact ⟨y, Or.inl hy, he⟩
    · exact ⟨x, Or.inr fun z hz he => h ⟨z, hz, he⟩, le_rfl⟩
  choose g hg using dense
  obtain ⟨i, ne, sub, closed⟩ := hd E g
  have hb : DenseBelow P i (D i) := by
    intro x hx
    obtain ⟨hm, hl⟩ := closed x hx (hg x).1
    exact ⟨g x, hm, hl, (hg x).2⟩
  have small (x : A) : x.val.ht < i := by
    by_contra! hi
    obtain ⟨⟨j, n⟩, hj, he⟩ := ancestor hp x.val i hi
    change j = i at hj
    subst j
    obtain ⟨y, hy, hlt, hf⟩ := (hp i).2.2 ne hb n
    have hyx : y ≤ x.val := under_trans (fits_under hlt hf) he
    rcases sub hy with hm | hm
    · exact ha hm x.property (fun e => hlt.not_ge (e.symm ▸ hi)) hyx
    · exact hm x.val x.property hyx
  let := count_vertices i
  have inj : Function.Injective (fun x : A => (⟨x.val, small x⟩ : {y : Vertex // y.ht < i})) :=
    fun _ _ e => Subtype.ext (congrArg (fun t : {y : Vertex // y.ht < i} => t.val) e)
  exact lt_aleph_one_iff.mpr (mk_le_aleph0_iff.mpr inj.countable)

end MetaMathlibExt

end
