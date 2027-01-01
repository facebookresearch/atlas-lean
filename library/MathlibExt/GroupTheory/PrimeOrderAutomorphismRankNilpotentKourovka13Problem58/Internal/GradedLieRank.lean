/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58.Internal.GradedFamily
public import MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58.Internal.Corank
import Mathlib.Algebra.Field.ZMod

/-!
# Cyclically graded Lie rings with a degree zero component of small rank

Let `p` be prime. In a finite Lie ring whose additive group has prime power order, let `X` be a
closed family graded modulo `p`, nilpotent of class at most `c`, whose degree zero component has
rank at most `r`. Then `X` contains a closed subfamily of corank bounded in terms of `p`, `r` and
`c`, nilpotent of class bounded in terms of `p` alone (`GradedLie.large_nilpotent`).
-/

namespace MathlibExt.GroupTheory.PrimeOrderAutomorphism.Internal

open MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58Wanted
  (RankLE)

open Subgroup

namespace GradedLie

open AddSubgroup

variable {L : Type} [LieRing L] {p r c d : ℕ} {X Y T Z : Space p L} [NeZero p]

section Size

/-! ### Ranks of additive subgroups -/

open RankTools

/-- The additive subgroup `A` has rank at most `n`. -/
@[expose] public def Thin {M : Type} [AddCommGroup M] (A : AddSubgroup M) (n : ℕ) : Prop :=
  RankLE A.toSubgroup n

/-- `A` is contained in the sum of `B` and a subgroup of rank at most `n`. -/
@[expose] public def Cod {M : Type} [AddCommGroup M] (A B : AddSubgroup M) (n : ℕ) : Prop :=
  ∃ C : AddSubgroup M, Thin C n ∧ A ≤ B ⊔ C

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A B C D : AddSubgroup M} {q m n k : ℕ}

private lemma thin_bot (M : Type) [AddCommGroup M] (n : ℕ) : Thin (⊥ : AddSubgroup M) n :=
  rank_bot (Multiplicative M) n

/-- A subgroup of an additive subgroup of rank at most `n` has rank at most `n`. -/
public lemma Thin.mono (h : Thin B n) (hle : A ≤ B) : Thin A n :=
  rank_mono (show A.toSubgroup ≤ B.toSubgroup from hle) h

private lemma Thin.grow (h : Thin A n) (hn : n ≤ m) : Thin A m := rank_weak h hn

private lemma Thin.join [Finite M] (h : Thin A n) (k : Thin B m) : Thin (A ⊔ B) (n + m) := by
  unfold Thin
  rw [map_sup AddSubgroup.toSubgroup]
  exact rank_join h k (commutator_eq_bot_iff_le_centralizer.mpr fun _ _ _ _ => mul_comm _ _)

private lemma Thin.image (h : Thin A n) (f : M →+ N) : Thin (A.map f) n := by
  let e := AddMonoidHom.toMultiplicative f
  have he : (A.map f).toSubgroup = A.toSubgroup.map e := by
    ext x
    exact Iff.rfl
  unfold Thin
  rw [he]
  exact rankLE_surj _ (e.subgroupMap_surjective A.toSubgroup) h

private lemma Cod.mono (h : Cod A B n) (ha : C ≤ A) (hb : B ≤ D) : Cod C D n := by
  obtain ⟨U, hu, h⟩ := h
  exact ⟨_, hu, ha.trans (h.trans (sup_le_sup hb le_rfl))⟩

private lemma Cod.grow (h : Cod A B n) (hle : n ≤ m) : Cod A B m := by
  obtain ⟨U, hu, h⟩ := h
  exact ⟨_, hu.grow hle, h⟩

private lemma Cod.of_le (h : A ≤ B) (n : ℕ) : Cod A B n :=
  ⟨⊥, thin_bot _ _, h.trans le_sup_left⟩

private lemma Cod.trans [Finite M] (h : Cod A B n) (k : Cod B C m) : Cod A C (n + m) := by
  obtain ⟨U, hu, h⟩ := h
  obtain ⟨V, hv, k⟩ := k
  refine ⟨_, hu.join hv, h.trans ?_⟩
  exact sup_le (k.trans (sup_le_sup le_rfl le_sup_right)) (le_sup_left.trans le_sup_right)

private lemma Thin.cod (h : Thin A n) (B : AddSubgroup M) : Cod A B n := ⟨_, h, le_sup_right⟩

private lemma thin_finSup [Finite M] {ι : Type} (F : ι → AddSubgroup M) (s : Finset ι)
    (h : ∀ i ∈ s, Thin (F i) n) : Thin (s.sup F) (s.card * n) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact thin_bot _ _
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_comm, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    exact (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).join (h i (by simp))

/-- In a finite abelian group, the sum of a finite family of additive subgroups of rank at most `n`
has rank at most the number of summands times `n`. -/
public lemma thin_sup [Finite M] {ι : Type} [Fintype ι] (F : ι → AddSubgroup M)
    (h : ∀ i, Thin (F i) n) : Thin (⨆ i, F i) (Fintype.card ι * n) := by
  simpa [Finset.sup_eq_iSup] using thin_finSup F Finset.univ (fun i _ => h i)

variable [Fact q.Prime] [Finite M]

private lemma thin_closure (hM : IsPGroup q (Multiplicative M)) (s : Finset M) :
    Thin (AddSubgroup.closure (s : Set M)) s.card := by
  classical
  unfold Thin
  rw [AddSubgroup.toSubgroup_closure]
  let t := s.image Multiplicative.ofAdd
  have he : Multiplicative.toAdd ⁻¹' (s : Set M) = (t : Set (Multiplicative M)) := by
    ext x
    constructor
    · exact fun hx => Finset.mem_image.mpr ⟨x.toAdd, hx, rfl⟩
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact ha
  rw [he]
  exact SamePrime.small_rank (hM.to_subgroup _) ((Subgroup.rank_closure_finset_le_card t).trans
    Finset.card_image_le) (fun _ _ => mul_comm _ _)

private lemma select (hM : IsPGroup q (Multiplicative M)) {S : Set M}
    (h : Thin (AddSubgroup.closure S) n) :
    ∃ s : Finset M, s.card ≤ n ∧ (s : Set M) ⊆ S ∧
      AddSubgroup.closure (s : Set M) = AddSubgroup.closure S := by
  classical
  unfold Thin at h
  rw [AddSubgroup.toSubgroup_closure] at h
  obtain ⟨t, ht, hsub, hgen⟩ := select_generators hM _ _ rfl
    (index_of_rank (hM.to_subgroup _) h)
  refine ⟨t.image Multiplicative.toAdd, Finset.card_image_le.trans ht, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hsub ha
  apply AddSubgroup.toSubgroup.injective
  rw [AddSubgroup.toSubgroup_closure, AddSubgroup.toSubgroup_closure]
  have he : Multiplicative.toAdd ⁻¹' (↑(t.image Multiplicative.toAdd) : Set M) =
      (t : Set (Multiplicative M)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
      exact Multiplicative.toAdd.injective hxy ▸ hy
    · intro hx; exact Finset.mem_image_of_mem _ hx
  rwa [he]

private lemma Thin.generators (hM : IsPGroup q (Multiplicative M)) (h : Thin A n) :
    ∃ s : Finset M, s.card ≤ n ∧ (s : Set M) ⊆ A ∧ AddSubgroup.closure (s : Set M) = A := by
  have h0 : Thin (AddSubgroup.closure (A : Set M)) n := by simpa using h
  simpa using select hM h0

/-- For a finite abelian `q`-group, `Cod (A.map f) B n` gives a subgroup `C ≤ A` of rank at most
`n` with `A ≤ B.comap f ⊔ C`. -/
private lemma preimage_cod (hM : IsPGroup q (Multiplicative M)) (A : AddSubgroup M)
    (B : AddSubgroup N) (f : M →+ N) (h : Cod (A.map f) B n) :
    ∃ C : AddSubgroup M, C ≤ A ∧ Thin C n ∧ A ≤ B.comap f ⊔ C := by
  classical
  obtain ⟨V, hv, hle⟩ := h
  let e := QuotientGroup.mk' B.toSubgroup
  let g := e.comp (AddMonoidHom.toMultiplicative f)
  let X := A.toSubgroup
  have him : X.map g ≤ V.toSubgroup.map e := by
    unfold X g
    rw [← Subgroup.map_map, Subgroup.map_le_iff_le_comap, Subgroup.comap_map_eq,
      QuotientGroup.ker_mk', sup_comm, ← map_sup AddSubgroup.toSubgroup]
    exact hle
  have hr : RankLE (X.map g) n := rank_mono him (rankLE_surj _
    (e.subgroupMap_surjective V.toSubgroup) hv)
  have hrg := (Group.rank_congr (Subgroup.topEquiv (G := X.map g)).symm).le.trans
    (rankLE_iff.mp hr ⊤)
  obtain ⟨t₀, ht₀, hg₀⟩ := Group.rank_spec (X.map g)
  let t := t₀.image (X.map g).subtype
  have ht : t.card ≤ n := Finset.card_image_le.trans (ht₀.le.trans hrg)
  have hg : Subgroup.closure (t : Set (Multiplicative N ⧸ B.toSubgroup)) = X.map g := by
    unfold t
    rw [Finset.coe_image, ← MonoidHom.map_closure, hg₀, Subgroup.map_top, Subgroup.range_subtype]
  have hsub : ∀ y : t, y.val ∈ X.map g := fun y => hg ▸ Subgroup.subset_closure y.property
  choose z hz hgz using fun y : t => Subgroup.mem_map.mp (hsub y)
  let s := Finset.univ.image (fun y : t => (z y).toAdd)
  let C := AddSubgroup.closure (s : Set M)
  have hc : C ≤ A := by
    apply (AddSubgroup.closure_le _).mpr
    intro a ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha
    exact hz y
  have hm : X.map g ≤ C.toSubgroup.map g := by
    rw [← hg, Subgroup.closure_le]
    intro y hy
    refine ⟨z ⟨y, hy⟩, ?_, hgz _⟩
    change (z ⟨y, hy⟩).toAdd ∈ C
    exact AddSubgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hk : (B.comap f).toSubgroup = g.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff (N := B.toSubgroup) (Multiplicative.ofAdd (f x.toAdd))).symm
  refine ⟨C, hc, (thin_closure hM s).grow (Finset.card_image_le.trans (by simpa using ht)), ?_⟩
  rw [Subgroup.map_le_iff_le_comap, Subgroup.comap_map_eq, ← hk, sup_comm,
    ← map_sup AddSubgroup.toSubgroup] at hm
  exact hm

private lemma Cod.supplement (hM : IsPGroup q (Multiplicative M)) (h : Cod A B n) :
    ∃ U : AddSubgroup M, U ≤ A ∧ Thin U n ∧ A ≤ (A ⊓ B) ⊔ U := by
  obtain ⟨U, hu, hb, hh⟩ := preimage_cod hM A B (AddMonoidHom.id M) (by simpa using h)
  refine ⟨_, hu, hb, ?_⟩
  intro x hx
  obtain ⟨a, ha, b, hb', hab⟩ := AddSubgroup.mem_sup.mp (hh hx)
  have hax : a ∈ A := by rw [eq_sub_of_add_eq hab]; exact A.sub_mem hx (hu hb')
  exact AddSubgroup.mem_sup.mpr ⟨a, ⟨hax, ha⟩, b, hb', hab⟩

private lemma Cod.inf (hM : IsPGroup q (Multiplicative M)) (h : Cod A B m) (k : Cod A C n) :
    Cod A (B ⊓ C) (m + n) := by
  obtain ⟨U, _, hu, hh⟩ := h.supplement hM
  obtain ⟨V, _, hv, hv'⟩ := (k.mono (show A ⊓ B ≤ A from inf_le_left) le_rfl).supplement hM
  apply (show Cod A (A ⊓ B) m from ⟨_, hu, hh⟩).trans
  exact ⟨_, hv, hv'.trans (sup_le_sup (inf_le_inf inf_le_right le_rfl) le_rfl)⟩

private lemma cod_finInf (hM : IsPGroup q (Multiplicative M)) {ι : Type} (F : ι → AddSubgroup M)
    (s : Finset ι) (h : ∀ i ∈ s, Cod A (F i) n) : Cod A (s.inf F) (s.card * n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Cod.of_le (by simp) _
  | @insert i s hi ih =>
    rw [Finset.inf_insert, inf_comm, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    exact Cod.inf hM (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) (h i (by simp))

private lemma cod_inf (hM : IsPGroup q (Multiplicative M)) {ι : Type} [Fintype ι]
    (F : ι → AddSubgroup M) (h : ∀ i, Cod A (F i) n) : Cod A (⨅ i, F i) (Fintype.card ι * n) := by
  simpa [Finset.inf_eq_iInf] using cod_finInf hM F Finset.univ (fun i _ => h i)

end Size

variable {n m q : ℕ} [Fact q.Prime] [Finite L]

/-- Bracketing with a fixed element. -/
private def act (x : L) : L →+ L where
  toFun y := ⁅x, y⁆
  map_zero' := lie_zero x
  map_add' _ _ := lie_add _ _ _

omit [Finite L] in
private lemma b_image_le {A B : AddSubgroup L} {x : L} (hx : x ∈ A) :
    B.map (act x) ≤ bracket A B := by
  rintro _ ⟨y, hy, rfl⟩
  exact bracket_mem hx hy

omit [Finite L] in
private lemma b_span {A B : AddSubgroup L} (s : Finset L)
    (h : AddSubgroup.closure (s : Set L) = A) :
    bracket A B = s.sup (fun x => B.map (act x)) := by
  classical
  apply le_antisymm
  · rw [bracket_comm, bracket_le_iff, ← h, AddSubgroup.closure_le]
    intro x hx y hy
    have h1 : B.map (act x) ≤ s.sup (fun x => B.map (act x)) :=
      Finset.le_sup (f := fun x => B.map (act x)) hx
    have h2 := (s.sup (fun x => B.map (act x))).neg_mem (h1 (AddSubgroup.mem_map_of_mem (act x) hy))
    rw [show act x y = ⁅x, y⁆ from rfl, lie_skew] at h2
    exact h2
  · apply Finset.sup_le
    intro x hx
    exact b_image_le (h.le (AddSubgroup.subset_closure hx))

private lemma central_cod (hL : IsPGroup q (Multiplicative L)) {A B C T : AddSubgroup L}
    (ha : Thin A n) (ht : Cod T C m) (h : bracket A B ≤ T) :
    Cod B (rightCentral A C) (n * m) := by
  classical
  obtain ⟨s, hs, hsub, he⟩ := ha.generators hL
  let K (x : L) := C.comap (act x)
  have hK (x : L) (hx : x ∈ s) : Cod B (K x) m := by
    obtain ⟨U, _, hu, hh⟩ := preimage_cod hL B C (act x) (ht.mono
      ((b_image_le (B := B) (hsub hx)).trans h) le_rfl)
    exact ⟨_, hu, hh⟩
  have hh : s.inf K ≤ rightCentral A C := by
    rw [← bracket_le_iff, b_span s he]
    apply Finset.sup_le
    intro x hx
    apply AddSubgroup.map_le_iff_le_comap.mpr
    exact Finset.inf_le (f := K) hx
  exact ((cod_finInf hL K s hK).mono le_rfl hh).grow (Nat.mul_le_mul_right _ hs)

/-- Every component has rank at most `d`. -/
private def Few (X : Space p L) (d : ℕ) : Prop := ∀ i, Thin (X i) d

/-- Each `X i` lies in the sum of `Y i` and an additive subgroup of rank at most `d`. -/
@[expose] public def Close (X Y : Space p L) (d : ℕ) : Prop := ∀ i, Cod (X i) (Y i) d

omit [NeZero p] in
private lemma Close.trans {n m : ℕ} (h : Close X Y n) (k : Close Y Z m) : Close X Z (n + m) :=
  fun i => (h i).trans (k i)

omit [NeZero p] [Finite L] in
private lemma Close.mono {n : ℕ} (h : Close X Y n) (ht : T ≤ X) (hz : Y ≤ Z) : Close T Z n :=
  fun i => (h i).mono (ht i) (hz i)

omit [NeZero p] in
private lemma Close.inf (hL : IsPGroup q (Multiplicative L)) (h : Close X Y n) (k : Close X Z m) :
    Close X (Y ⊓ Z) (n + m) := fun i => Cod.inf hL (h i) (k i)

omit [NeZero p] in
private lemma Few.join (h : Few X n) (k : Few Y m) : Few (X ⊔ Y) (n + m) :=
  fun i => (h i).join (k i)

omit [NeZero p] in
private lemma Close.supplement (hL : IsPGroup q (Multiplicative L)) (h : Close X Y n) :
    ∃ F : Space p L, F ≤ X ∧ Few F n ∧ X ≤ Y ⊔ F := by
  choose F hf hsize hle using fun i => Cod.supplement hL (h i)
  exact ⟨F, hf, hsize, fun i => (hle i).trans (sup_le_sup inf_le_right le_rfl)⟩

private lemma center_cod (hL : IsPGroup q (Multiplicative L)) (hf : Few X n) (ht : Close T Z m)
    (h : prod X Y ≤ T) : Close Y (centerOn X Z) (p * (n * m)) := by
  intro j
  have hh := cod_inf hL (fun i => rightCentral (X i) (Z (i + j)))
    (fun i => central_cod hL (hf i) (ht (i + j)) (prod_le.mp h i j))
  rwa [ZMod.card] at hh

/-- The iterated bracket of `Y` with `n` entries `X`. -/
@[expose] public def action (Y X : Space p L) : ℕ → Space p L
  | 0 => Y
  | n + 1 => prod (action Y X n) X

section

omit [NeZero p] [Finite L]

private lemma act_add (Y X : Space p L) (n m : ℕ) :
    action Y X (n + m) = action (action Y X n) X m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, action, action, ih]

private lemma act_mono (h : Y ≤ T) (k : X ≤ Z) (n : ℕ) : action Y X n ≤ action T Z n := by
  induction n with
  | zero => exact h
  | succ n ih => exact prod_mono ih k

private lemma act_anti (h : prod Y X ≤ Y) : Antitone (action Y X) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact prod_mono ih le_rfl

private lemma stable_gen (h : prod T X ≤ T) : prod T (gen X) ≤ T := by
  have hc : prod (centerOn T T) (centerOn T T) ≤ centerOn T T := by
    have ht : prod T (centerOn T T) ≤ T := prod_le_iff.mpr le_rfl
    apply prod_le_iff.mp
    exact (jacobi _ _ _).trans (sup_le ((prod_mono ht le_rfl).trans ht)
      ((prod_mono le_rfl ht).trans ((prod_comm _ _).le.trans ht)))
  exact prod_le_iff.mpr (gen_le hc (prod_le_iff.mp h))

/-- The family obtained by deleting degree zero from `X` and then, at each of `n` stages, retaining
the elements whose brackets with `F` lie in the preceding family. -/
private def fine (X F : Space p L) : ℕ → Space p L
  | 0 => fun i => if i = 0 then ⊥ else X i
  | n + 1 => fine X F n ⊓ centerOn F (fine X F n)

private lemma fine_le (X F : Space p L) (n : ℕ) : fine X F n ≤ X := by
  induction n with
  | zero => intro i; simp only [fine]; split <;> simp
  | succ n ih => exact inf_le_left.trans ih

private lemma fine_zero (X F : Space p L) (n : ℕ) : fine X F n 0 = ⊥ := by
  induction n with
  | zero => simp [fine]
  | succ n ih => simp [fine, ih]

private lemma fine_anti (X : Space p L) (h : Y ≤ Z) (n : ℕ) : fine X Z n ≤ fine X Y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hh : prod Z (fine X Z (n + 1)) ≤ fine X Z n := prod_le_iff.mpr inf_le_right
    exact le_inf (inf_le_left.trans ih) (prod_le_iff.mp ((prod_mono h le_rfl).trans (hh.trans ih)))

end

omit [NeZero p] [Finite L] in
private lemma fine_stable (hx : prod X X ≤ X) (hf : Y ≤ X) (hn : action X X n = ⊥) :
    prod (fine X Y n) (gen Y) ≤ fine X Y n := by
  have aux (k t : ℕ) (h : n ≤ t + k) :
      prod (fine X Y k ⊓ action X X t) Y ≤ fine X Y k := by
    induction k generalizing t with
    | zero =>
      have ht : action X X t ≤ ⊥ := (act_anti hx h).trans hn.le
      have hh : prod (fine X Y 0 ⊓ action X X t) Y ≤ action X X t :=
        (prod_mono inf_le_right hf).trans (act_anti hx (Nat.le_succ t))
      exact hh.trans (ht.trans bot_le)
    | succ k ih =>
      let B := fine X Y (k + 1) ⊓ action X X t
      have hb : prod B Y ≤ fine X Y k := by
        rw [prod_comm, prod_le_iff]
        exact inf_le_left.trans inf_le_right
      have hl : prod B Y ≤ action X X (t + 1) := prod_mono inf_le_right hf
      apply le_inf hb
      rw [← prod_le_iff, prod_comm]
      exact (prod_mono (le_inf hb hl) le_rfl).trans (ih (t + 1) (by omega))
  apply stable_gen
  have hh := aux n 0 (by omega)
  rwa [action, inf_eq_left.mpr (fine_le X Y n)] at hh

/-- The corank bound for `fine` after `n` stages in `fine_close`. -/
private def shrinkCost (p r b : ℕ) : ℕ → ℕ
  | 0 => r
  | n + 1 => shrinkCost p r b n + p * (b * shrinkCost p r b n)

private lemma fine_close (hL : IsPGroup q (Multiplicative L)) (hx : prod X X ≤ X)
    (h0 : Thin (X 0) r) (hf : Y ≤ X) (hsize : Few Y m) (n : ℕ) :
    Close X (fine X Y n) (shrinkCost p r m n) := by
  induction n with
  | zero =>
    intro i; simp only [fine, shrinkCost]
    split
    · subst i; exact h0.cod _
    · exact Cod.of_le le_rfl _
  | succ n ih => exact Close.inf hL ih (center_cod hL hsize ih ((prod_mono hf le_rfl).trans hx))

private lemma pair_reps (hL : IsPGroup q (Multiplicative L)) {A B : AddSubgroup L}
    (ht : Thin (bracket A B) r) :
    ∃ U V : AddSubgroup L, U ≤ A ∧ V ≤ B ∧ Thin U r ∧ Thin V r ∧ bracket A B ≤ bracket U V := by
  classical
  obtain ⟨s, hs, hsub, hgen⟩ := select hL (show Thin (AddSubgroup.closure
    {z | ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ = z}) r from ht)
  choose a ha b hb he using fun i : s =>
    (show ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ = i.val from hsub i.property)
  let U := AddSubgroup.closure (Set.range a)
  let V := AddSubgroup.closure (Set.range b)
  have hthin (f : s → L) : Thin (AddSubgroup.closure (Set.range f)) r := by
    have hh := (thin_closure hL (Finset.univ.image f)).grow
      (Finset.card_image_le.trans (by simpa using hs : (Finset.univ : Finset s).card ≤ r))
    simpa using hh
  refine ⟨U, V, (AddSubgroup.closure_le _).mpr ?_, (AddSubgroup.closure_le _).mpr ?_,
    hthin a, hthin b, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact ha i
  · rintro _ ⟨i, rfl⟩; exact hb i
  · change AddSubgroup.closure _ ≤ _
    rw [← hgen, AddSubgroup.closure_le]
    intro z hz
    rw [← show ⁅a ⟨z, hz⟩, b ⟨z, hz⟩⁆ = z from he ⟨z, hz⟩]
    exact bracket_mem (AddSubgroup.subset_closure ⟨_, rfl⟩) (AddSubgroup.subset_closure ⟨_, rfl⟩)

/-- The componentwise rank bound for the representatives up to stage `j` in `Layers`. -/
private def layerCost (p r c : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => layerCost p r c j + shrinkCost p r (layerCost p r c j) c + (r + r)

/-- Representatives of rank bounded at each stage, with the properties needed for `Levels`. -/
private structure Layers (X : Space p L) (c r : ℕ) where
  F : ℕ → Space p L
  le : ∀ j, F j ≤ X
  few : ∀ j, Few (F j) (layerCost p r c j)
  mono : Monotone F
  supplement : ∀ j, X ≤ fine X (F j) c ⊔ F (j + 1)
  pairs : ∀ j i, let V := fine X (F j) c
    bracket (V i) (V (-i)) ≤ bracket (V i ⊓ F (j + 1) i) (V (-i) ⊓ F (j + 1) (-i))

/-- For `p ≠ 0`, a closed family in a finite Lie ring of prime power order whose degree zero
component has rank at most `r` admits `Layers X c r` for every `c`. -/
private lemma build_layers (hL : IsPGroup q (Multiplicative L)) (hx : prod X X ≤ X)
    (h0 : Thin (X 0) r) (c : ℕ) : Nonempty (Layers X c r) := by
  classical
  let B (j : ℕ) := {F : Space p L // F ≤ X ∧ Few F (layerCost p r c j)}
  have aux (j : ℕ) (f : B j) : ∃ g : B (j + 1), f.val ≤ g.val ∧
      X ≤ fine X f.val c ⊔ g.val ∧ ∀ i, let V := fine X f.val c
        bracket (V i) (V (-i)) ≤ bracket (V i ⊓ g.val i) (V (-i) ⊓ g.val (-i)) := by
    let V := fine X f.val c
    have hv : V ≤ X := fine_le _ _ _
    obtain ⟨D, hd, hsize, hcod⟩ :=
      Close.supplement hL (fine_close hL hx h0 f.property.1 f.property.2 c)
    have hb (i : ZMod p) : Thin (bracket (V i) (V (-i))) r := by
      have hh := prod_le.mp ((prod_mono hv hv).trans hx) i (-i)
      rw [add_neg_cancel] at hh
      exact h0.mono hh
    choose U T hu ht h1 h2 h3 using fun i => pair_reps hL (hb i)
    let J : Space p L := fun i => U i ⊔ T (-i)
    have hj : J ≤ X := by
      intro i
      apply sup_le ((hu i).trans (hv i))
      simpa using (ht (-i)).trans (hv (- -i))
    have hf : Few J (r + r) := fun i => (h1 i).join (h2 (-i))
    let g : B (j + 1) := ⟨f.val ⊔ D ⊔ J, sup_le (sup_le f.property.1 hd) hj,
      (f.property.2.join hsize).join hf⟩
    refine ⟨g, le_sup_left.trans le_sup_left,
      hcod.trans (sup_le_sup le_rfl (le_sup_right.trans le_sup_left)), ?_⟩
    intro i
    have hJ : J ≤ g.val := le_sup_right
    have hti : T i ≤ J (-i) := by simp [J]
    exact (h3 i).trans (bracket_mono (le_inf (hu i) (le_sup_left.trans (hJ i)))
      (le_inf (ht i) (hti.trans (hJ (-i)))))
  choose step hstep using aux
  let b : B 0 := ⟨⊥, bot_le, fun _ => thin_bot _ _⟩
  let a (j : ℕ) : B j := Nat.rec (motive := B) b step j
  exact ⟨⟨fun j => (a j).val, fun j => (a j).property.1, fun j => (a j).property.2,
    monotone_nat_of_le_succ (fun j => (hstep j (a j)).1), fun j => (hstep j (a j)).2.1,
    fun j => (hstep j (a j)).2.2⟩⟩

/-- The number of stages used. -/
private def lastLevel (p : ℕ) := Levels.countBound p + 1 + Levels.countBound p

/-- The corank bound for the closed subfamily in `large_soluble`. -/
private def solCost (p r c : ℕ) := shrinkCost p r (layerCost p r c (lastLevel p)) c

/-- The derived length bound for the closed subfamily in `large_soluble`. -/
private def solLen (p : ℕ) := krekninBound p (Levels.countBound p)

/-- For prime `p`, let `X` be a closed family of class at most `c` in a finite Lie ring of prime
power order, with degree zero of rank at most `r`. It contains a closed subfamily `P` with
`Close X P (solCost p r c)` and derived length at most `solLen p`. For every `i`, bracketing `P i`
with `P 0` a total of `Levels.countBound p` times gives zero. -/
private theorem large_soluble [Fact p.Prime] (hL : IsPGroup q (Multiplicative L))
    (hx : prod X X ≤ X) (h0 : Thin (X 0) r) (hn : action X X c = ⊥) :
    ∃ P : Space p L, prod P P ≤ P ∧ P ≤ X ∧ Close X P (solCost p r c) ∧
      derived P (solLen p) = ⊥ ∧ ∀ i, push P i (Levels.countBound p) = ⊥ := by
  obtain ⟨B⟩ := build_layers hL hx h0 c
  let Y := fun j => fine X (B.F j) c
  let E := fun j => gen (B.F j)
  have hg : Monotone E := fun _ _ h => gen_mono (B.mono h)
  have hy (j : ℕ) : prod (Y j) (E j) ≤ Y j := fine_stable hx (B.le j) hn
  let D : Levels p L := {
    E := E
    Q := fun j => Y j ⊓ E (j + 1)
    grow := hg
    closed := fun i => closed_gen _
    next := fun i => inf_le_right
    act := fun i => le_inf ((prod_mono inf_le_left le_rfl).trans (hy i))
      ((prod_mono inf_le_right (hg (Nat.le_succ i))).trans (closed_gen _))
    nozero := fun i => by simp only [Pi.inf_apply, Y, fine_zero, bot_inf_eq] }
  let N := lastLevel p
  let P := gen (Y N)
  have hle : P ≤ X := gen_le hx (fine_le _ _ _)
  have hrep (j : ℕ) (hj : j < N) (a : ZMod p) :
      bracket (X a) (Y N (-a)) ≤ bracket (D.Q j a) (D.Q j (-a)) := by
    have hcomm := prod_le.mp (hy N) (-a) a
    rw [neg_add_cancel, show Y N 0 = ⊥ from fine_zero _ _ _] at hcomm
    have hl : bracket (B.F (j + 1) a) (Y N (-a)) ≤ ⊥ := by
      rw [bracket_comm]
      exact (bracket_mono le_rfl (((B.mono hj).trans (le_gen _)) a)).trans hcomm
    apply (bracket_mono (B.supplement j a) le_rfl).trans
    rw [Pi.sup_apply, bracket_comm, bracket_sup, bracket_comm _ (B.F _ _)]
    refine sup_le ?_ (hl.trans bot_le)
    rw [bracket_comm]
    have h1 : Y N ≤ Y j := fine_anti X (B.mono hj.le) _
    have h2 : Y j ⊓ B.F (j + 1) ≤ D.Q j := inf_le_inf le_rfl (le_gen _)
    exact ((bracket_mono le_rfl (h1 (-a))).trans (B.pairs j a)).trans
      (bracket_mono (h2 a) (h2 (-a)))
  have hZ (j : ℕ) (hj : j < N) : P 0 ≤ ⨆ a, bracket (D.Q j a) (D.Q j (-a)) :=
    Levels.represent_zero _ _ _ hx (fine_le _ _ _) (fine_zero _ _ _) (hrep _ hj)
  have hzero (i : ZMod p) : push P i (Levels.countBound p) = ⊥ := by
    let t := Levels.countBound p
    have hs : X ≤ Y t ⊔ D.E (t + 1) := (B.supplement t).trans (sup_le_sup le_rfl (le_gen _))
    exact D.push_eq_bot P i (Y t) (hy t) (fine_zero _ _ _) ((hle i).trans (hs i)) hZ
  have hcost := fine_close hL hx h0 (B.le N) (B.few N) c
  exact ⟨P, closed_gen _, hle, hcost.mono le_rfl (le_gen _),
    kreknin (gradedBracket_iff.mpr (closed_gen _)) hzero, hzero⟩

section Commuting

/-! ### Commuting actions on graded sections -/

omit [Finite L] in
private lemma Cod.acted {A B C : AddSubgroup L} {x : L} (ha : Cod A B n) (h : B.map (act x) ≤ C) :
    Cod (C ⊔ A.map (act x)) C n := by
  obtain ⟨S, hs, he⟩ := ha
  have hh := AddSubgroup.map_mono (f := act x) he
  rw [AddSubgroup.map_sup] at hh
  exact ⟨_, hs.image _, sup_le le_sup_left (hh.trans (sup_le_sup h le_rfl))⟩

section

omit [NeZero p] [Finite L]

private lemma prod_sup (A B C : Space p L) : prod A (B ⊔ C) = prod A B ⊔ prod A C := by
  refine le_antisymm (prod_le_iff.mpr (sup_le (prod_le_iff.mp le_sup_left)
    (prod_le_iff.mp le_sup_right))) ?_
  exact sup_le (prod_mono le_rfl le_sup_left) (prod_mono le_rfl le_sup_right)

private lemma stay (h1 : prod X Y ≤ Y) (h2 : prod X T ≤ T) : prod X (prod Y T) ≤ prod Y T :=
  (jacobi _ _ _).trans (sup_le (prod_mono h1 le_rfl) (prod_mono le_rfl h2))

end

/-- Y acts on the section T/B by commuting maps. -/
private structure Flat (Y T B : Space p L) : Prop where
  sub : B ≤ T
  top : prod Y T ≤ T
  bot : prod Y B ≤ B
  commute : prod (prod Y Y) T ≤ B

variable {B V J : Space p L}

/-- The sum of `B` and the image of `V` under the bracket with `x`. -/
private def imageStep (B V : Space p L) (a : ZMod p) (x : L) : Space p L :=
  fun i => B i ⊔ (V (i - a)).map (act x)

omit [NeZero p] [Finite L] in
private lemma act_one (ht : prod Y T ≤ V) {a : ZMod p} {x : L} (hx : x ∈ Y a) (i : ZMod p) :
    (T (i - a)).map (act x) ≤ V i := by
  have hh := prod_le.mp ht a (i - a)
  rw [add_sub_cancel] at hh
  exact (b_image_le hx).trans hh

omit [NeZero p] [Finite L] in
private lemma Flat.step (h : Flat Y T B) {a : ZMod p} {x : L} (hx : x ∈ Y a) :
    Flat Y (imageStep B T a x) B ∧ imageStep B T a x ≤ T := by
  have hle : imageStep B T a x ≤ T := fun i => sup_le (h.sub i) (act_one h.top hx i)
  refine ⟨⟨fun i => le_sup_left, ?_, h.bot, (prod_mono le_rfl hle).trans h.commute⟩, hle⟩
  apply prod_le.mpr
  intro i j
  rw [imageStep, bracket_sup]
  refine sup_le ((prod_le.mp h.bot i j).trans le_sup_left) ?_
  apply bracket_le.mpr
  rintro u hu _ ⟨v, hv, rfl⟩
  change ⁅u, ⁅x, v⁆⁆ ∈ B (i + j) ⊔ (T (i + j - a)).map (act x)
  rw [leibniz_lie]
  apply AddSubgroup.add_mem
  · have ht := prod_point.mp h.commute (i + a) (j - a) _
      (prod_point.mp (le_refl (prod Y Y)) i a u hu x hx) v hv
    rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero] at ht
    exact (show B (i + j) ≤ B (i + j) ⊔ (T (i + j - a)).map (act x) from le_sup_left) ht
  · apply (show (T (i + j - a)).map (act x) ≤ B (i + j) ⊔ (T (i + j - a)).map (act x) from
      le_sup_right)
    rw [add_sub_assoc]
    exact ⟨_, prod_point.mp h.top _ _ _ hu _ hv, rfl⟩

/-- Families reached from `T` in `n` applications of `imageStep` using elements `x ∈ Y a`. -/
private inductive Reach (Y T B : Space p L) : ℕ → Space p L → Prop
  | base : Reach Y T B 0 T
  | next {n : ℕ} {V : Space p L} {a : ZMod p} {x : L} (h : Reach Y T B n V)
      (hx : x ∈ Y a) : Reach Y T B (n + 1) (imageStep B V a x)

omit [NeZero p] [Finite L] in
private lemma Reach.flat (h : Flat Y T B) (hr : Reach Y T B n V) : Flat Y V B ∧ V ≤ T := by
  induction hr with
  | base => exact ⟨h, le_rfl⟩
  | next h' hx ih =>
    have hh := ih.1.step hx
    exact ⟨hh.1, hh.2.trans ih.2⟩

omit [NeZero p] [Finite L] in
private lemma reach_cover (h : ∀ V, Reach Y T B n V → V ≤ J) : action T Y n ≤ J := by
  induction n generalizing J with
  | zero => exact h _ .base
  | succ n ih =>
    rw [action, prod_comm, prod_le_iff]
    apply ih
    intro V hv
    apply prod_le_iff.mp
    apply prod_point.mpr
    intro i j a ha b hb
    have hh := h _ (.next hv ha) (i + j)
    apply hh
    unfold imageStep
    rw [add_comm i j, add_sub_cancel_right]
    exact (show (V j).map (act a) ≤ B (j + i) ⊔ (V j).map (act a) from le_sup_right)
      ⟨b, hb, rfl⟩

/-- Properties that pass to smaller subgroups, hold on `B` in each degree and pass along
`imageStep` for `x ∈ Y a`. -/
private structure Rule (Y B : Space p L) (P : ZMod p → AddSubgroup L → Prop) : Prop where
  mono : ∀ {i U V}, U ≤ V → P i V → P i U
  base : ∀ i, P i (B i)
  step : ∀ {a : ZMod p} {x : L}, x ∈ Y a → ∀ i W, P (i - a) W → P i (B i ⊔ W.map (act x))

/-- For `p ≠ 0`, the finite set of degrees `i` for which `P i (V i)` holds. -/
private noncomputable def goodColors (V : Space p L) (P : ZMod p → AddSubgroup L → Prop) :
    Finset (ZMod p) := by
  classical exact Finset.univ.filter (fun i => P i (V i))

omit [Finite L] in
private lemma mem_good {P : ZMod p → AddSubgroup L → Prop} {i : ZMod p} :
    i ∈ goodColors V P ↔ P i (V i) := by classical simp [goodColors]

variable [hp : Fact p.Prime]

private lemma expand_color (S : Finset (ZMod p)) (h0 : (0 : ZMod p) ∈ S) (h : S ≠ Finset.univ)
    (a : ZMod p) (ha : a ≠ 0) : ∃ i ∈ S, i + a ∉ S := by
  by_contra! hh
  have ht (n : ℕ) : (n : ZMod p) * a ∈ S := by
    induction n with
    | zero => simpa using h0
    | succ n ih => simpa [add_mul] using hh _ ih
  apply h
  refine Finset.eq_univ_of_forall fun i => ?_
  simpa [ha] using ht (i / a).val

omit [Finite L] in
/-- For prime `p`, assume `Flat Y T B`, `T ≤ X`, `Y ≤ X` and `push X i m = ⊥` for all `i`. If
`Rule Y B P` and `P 0 (T 0)` hold, then `P i (V i)` holds for every `i` whenever `Reach Y T B n V`
and `m * p ≤ n`. -/
private lemma propagation {P : ZMod p → AddSubgroup L → Prop} (h : Flat Y T B) (hT : T ≤ X)
    (hY : Y ≤ X) (hz : ∀ i, push X i m = ⊥) (hr : Reach Y T B n V)
    (rule : Rule Y B P) (h0 : P 0 (T 0)) (hlen : m * p ≤ n) : ∀ i, P i (V i) := by
  classical
  have aux {t : ℕ} {U : Space p L} (hu : Reach Y T B t U) (hne : goodColors U P ≠ Finset.univ) :
      ∃ j < m, t < m * (goodColors U P).card + j ∧ ∀ i, U i ≤ B i ⊔ push X i j := by
    have bound {D : Space p L} {j : ℕ} (hd : ∀ i, D i ≤ B i ⊔ push X i j)
        (hne : goodColors D P ≠ Finset.univ) : j < m := by
      by_contra! hh
      apply hne
      apply Finset.eq_univ_of_forall
      intro i
      apply mem_good.mpr
      apply rule.mono _ (rule.base i)
      have hbi := hd i
      have hbot := hz i
      have hzi : push X i j = ⊥ := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
        clear hd hh hbi
        induction k with
        | zero => exact hbot
        | succ k ih => rw [Nat.add_succ, push, ih, bracket_bot]
      rwa [hzi, sup_bot_eq] at hbi
    induction hu with
    | base =>
      have hd : ∀ i, T i ≤ B i ⊔ push X i 0 := fun i => (hT i).trans le_sup_right
      have hh := bound hd hne
      have hpos := Finset.card_pos.mpr (show (goodColors T P).Nonempty from ⟨0, mem_good.mpr h0⟩)
      exact ⟨0, hh, by simpa using Nat.mul_pos hh hpos, hd⟩
    | @next t Z a x hh hx ih =>
      let D := imageStep B Z a x
      have hZ := hh.flat h
      have hd := hZ.1.step hx
      have hsub : goodColors Z P ⊆ goodColors D P := fun i hi =>
        mem_good.mpr (rule.mono (hd.2 i) (mem_good.mp hi))
      have hsmall : goodColors Z P ≠ Finset.univ := by
        intro he
        exact hne (Finset.eq_univ_of_forall fun i => hsub (by simp [he]))
      obtain ⟨j, hj, ht, hj'⟩ := ih hsmall
      by_cases ha : a = 0
      · subst a
        have hh' : ∀ i, D i ≤ B i ⊔ push X i (j + 1) := by
          intro i
          unfold D imageStep
          rw [sub_zero, push]
          apply sup_le le_sup_left
          have hu := AddSubgroup.map_mono (f := act x) (hj' i)
          rw [AddSubgroup.map_sup] at hu
          apply hu.trans
          refine sup_le_sup ?_ (b_image_le (hY 0 hx))
          simpa only [sub_zero] using act_one h.bot hx i
        refine ⟨j + 1, bound hh' hne, ?_, hh'⟩
        have hmul := Nat.mul_le_mul_left m (Finset.card_le_card hsub)
        change t + 1 < m * (goodColors D P).card + (j + 1)
        omega
      · have hzero : 0 ∈ goodColors Z P := mem_good.mpr (rule.mono (hZ.2 0) h0)
        obtain ⟨i, hi, hia⟩ := expand_color _ hzero hsmall a ha
        have hhit : i + a ∈ goodColors D P := by
          apply mem_good.mpr
          apply rule.step hx
          rw [add_sub_cancel_right]
          exact mem_good.mp hi
        have hlt := Finset.card_lt_card (show goodColors Z P ⊂ goodColors D P from
          ⟨hsub, fun e => hia (e hhit)⟩)
        have hmul := Nat.mul_le_mul_left m hlt
        rw [Nat.mul_succ] at hmul
        refine ⟨0, Nat.zero_lt_of_lt hj, ?_,
          fun i => ((hd.2.trans hZ.2).trans hT i).trans le_sup_right⟩
        change t + 1 < m * (goodColors D P).card + 0
        omega
  by_cases he : goodColors V P = Finset.univ
  · exact fun i => mem_good.mp (by simp [he])
  obtain ⟨j, hj, ht, _⟩ := aux hr he
  have hc := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr he)
  rw [Finset.card_univ, ZMod.card] at hc
  have hh := Nat.mul_le_mul_left m hc
  rw [Nat.mul_succ] at hh
  omega

/-- The number of steps for a commuting action on a graded section. -/
private def length (p m : ℕ) := m * p + m * p

omit [NeZero p] [Finite L] hp in
private lemma action_stable (h : prod X T ≤ T) (hy : prod X Y ≤ Y) (n : ℕ) :
    prod X (action T Y n) ≤ action T Y n := by
  induction n with
  | zero => exact h
  | succ n ih => exact stay ih hy

/-- For prime `p` in a finite Lie ring of prime power order, suppose `Flat Y T B`, `T ≤ X`,
`Y ≤ X`, `push X i m = ⊥` for every `i`, and `X 0` has rank at most `r`. Each component of
`action T Y (length p m)` lies in the sum of the corresponding component of `B` and a subgroup of
rank at most `r * r`. -/
private lemma commuting_bound (hL : IsPGroup q (Multiplicative L)) (h : Flat Y T B)
    (ht : T ≤ X) (hy : Y ≤ X) (hz : ∀ i, push X i m = ⊥) (hs : Thin (X 0) r) :
    Close (action T Y (length p m)) B (r * r) := by
  classical
  let k := m * p
  have rule : Rule Y B (fun i U => Cod U (B i) r) := by
    constructor
    · intro i U V hle hc; exact hc.mono hle le_rfl
    · intro i; exact Cod.of_le le_rfl _
    · intro a x hx i W hh; exact Cod.acted hh (act_one h.bot hx i)
  have cost (V : Space p L) (hv : Reach Y T B k V) : Close V B r :=
    propagation h ht hy hz hv rule ((hs.mono (ht 0)).cod _) le_rfl
  let S := {x | ∃ V, Reach Y T B k V ∧ x ∈ V 0}
  have hsub : AddSubgroup.closure S ≤ X 0 := by
    apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨V, hv, hx⟩
    exact ht 0 ((hv.flat h).2 0 hx)
  obtain ⟨s, hcard, hmem, hgen⟩ := select hL (hs.mono hsub)
  have aux (t : Finset L) (hh : (t : Set L) ⊆ S) : ∃ J : Space p L,
      B ≤ J ∧ prod Y J ≤ J ∧ Close J B (t.card * r) ∧ (t : Set L) ⊆ J 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨B, le_rfl, h.bot, fun i => Cod.of_le le_rfl _, by simp⟩
    | @insert a t ha ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at hh
      obtain ⟨J, hj, hc, hsize, ht⟩ := ih hh.2
      obtain ⟨V, hv, ha'⟩ := hh.1
      refine ⟨J ⊔ V, hj.trans le_sup_left, ?_, ?_, ?_⟩
      · rw [prod_sup]; exact sup_le_sup hc (hv.flat h).1.top
      · intro i
        obtain ⟨U, hu, h1⟩ := hsize i
        obtain ⟨W, hw, h2⟩ := cost V hv i
        rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
        exact ⟨_, hu.join hw, sup_le (h1.trans (sup_le_sup le_rfl le_sup_left))
          (h2.trans (sup_le_sup le_rfl le_sup_right))⟩
      · rw [Finset.coe_insert, Pi.sup_apply]
        exact Set.insert_subset ((show V 0 ≤ J 0 ⊔ V 0 from le_sup_right) ha')
          (fun x h => (show J 0 ≤ J 0 ⊔ V 0 from le_sup_left) (ht h))
  obtain ⟨J, hj, hact, hsize, hj0⟩ := aux s hmem
  have hSJ : AddSubgroup.closure S ≤ J 0 := hgen ▸ (AddSubgroup.closure_le _).mpr hj0
  have h0 : action T Y k 0 ≤ J 0 := by
    let R : Space p L := fun i => if i = 0 then J 0 else ⊤
    have hr : action T Y k ≤ R := by
      refine reach_cover (B := B) fun V hv i => ?_
      unfold R
      split
      · subst i
        exact fun x h => hSJ (AddSubgroup.subset_closure ⟨V, hv, h⟩)
      · exact le_top
    simpa [R] using hr 0
  let U := B ⊔ action T Y k
  have hd : action T Y k ≤ T := act_anti ((prod_comm _ _).le.trans h.top) (Nat.zero_le _)
  have hu : Flat Y U B := by
    refine ⟨le_sup_left, ?_, h.bot, (prod_mono le_rfl (sup_le h.sub hd)).trans h.commute⟩
    unfold U
    rw [prod_sup, prod_comm Y (action _ _ _)]
    exact sup_le_sup h.bot (act_anti ((prod_comm _ _).le.trans h.top) (Nat.le_succ k))
  have hru : Rule Y B (fun i V => V ≤ J i) := by
    constructor
    · intro i W V hw hv; exact hw.trans hv
    · exact hj
    · intro a x hx i W hw
      exact sup_le (hj i) ((AddSubgroup.map_mono hw).trans (act_one hact hx i))
  have hcover : action U Y k ≤ J := by
    apply reach_cover (B := B)
    intro V hv
    exact propagation (P := fun i W => W ≤ J i) (V := V) hu ((sup_le h.sub hd).trans ht) hy hz
      hv hru (sup_le (hj 0) h0) le_rfl
  rw [length, act_add]
  intro i
  exact ((hsize i).mono (((act_mono (show action T Y k ≤ U from le_sup_right) le_rfl k).trans
    hcover) i) le_rfl).grow (Nat.mul_le_mul_right _ hcard)

/-- Ideals in a fixed ambient graded family. -/
private structure Ideal (X T : Space p L) : Prop where
  le : T ≤ X
  stay : prod X T ≤ T

omit [NeZero p] [Finite L] hp in
private lemma Ideal.closed (h : Ideal X T) : prod T T ≤ T := (prod_mono h.le le_rfl).trans h.stay

omit [NeZero p] [Finite L] hp in
private lemma Ideal.join (ht : Ideal X T) (hy : Ideal X Y) : Ideal X (T ⊔ Y) := by
  refine ⟨sup_le ht.le hy.le, ?_⟩
  rw [prod_sup]; exact sup_le_sup ht.stay hy.stay

omit [NeZero p] [Finite L] hp in
private lemma Ideal.inf (ht : Ideal X T) (hy : Ideal X Y) : Ideal X (T ⊓ Y) :=
  ⟨inf_le_left.trans ht.le, le_inf ((prod_mono le_rfl inf_le_left).trans ht.stay)
    ((prod_mono le_rfl inf_le_right).trans hy.stay)⟩

omit [NeZero p] [Finite L] hp in
private lemma Ideal.br (hx : prod X X ≤ X) (ht : Ideal X T) (hy : Ideal X Y) : Ideal X (prod T Y) :=
  ⟨(prod_mono ht.le hy.le).trans hx, GradedLie.stay ht.stay hy.stay⟩

omit [NeZero p] [Finite L] hp in
private lemma Ideal.layer (hx : prod X X ≤ X) (ht : Ideal X T) (hy : Ideal X Y) (n : ℕ) :
    Ideal X (action T Y n) :=
  ⟨(act_mono ht.le hy.le _).trans (act_anti hx (Nat.zero_le _)), action_stable ht.stay hy.stay n⟩

omit hp in
/-- For `p ≠ 0` in a finite Lie ring of prime power order, if `T`, `B` and `Y` are ideals of `X`
and `Close T B n`, there is an ideal `J ≤ Y` with `Close Y J (p * (n * n))` and `prod T J ≤ B`. -/
private lemma ideal_cut (hL : IsPGroup q (Multiplicative L))
    (ht : Ideal X T) (hb : Ideal X B) (hy : Ideal X Y) (hr : Close T B n) :
    ∃ J, Ideal X J ∧ J ≤ Y ∧ Close Y J (p * (n * n)) ∧ prod T J ≤ B := by
  obtain ⟨F, hf, hsize, hcov⟩ := hr.supplement hL
  let J := Y ⊓ centerOn T B
  have hj : J ≤ Y := inf_le_left
  have hjx := hj.trans hy.le
  have h1 : prod T J ≤ B := prod_le_iff.mpr inf_le_right
  have h2 : prod X J ≤ J := by
    apply le_inf ((prod_mono le_rfl hj).trans hy.stay)
    apply prod_le_iff.mp
    have hl : prod T X ≤ T := (prod_comm _ _).le.trans ht.stay
    exact (jacobi T X J).trans (sup_le ((prod_mono hl le_rfl).trans h1)
      ((prod_mono le_rfl h1).trans hb.stay))
  refine ⟨J, ⟨hjx, h2⟩, hj, ?_, h1⟩
  have hsmall := center_cod hL hsize hr (show prod F Y ≤ T from
    (prod_mono hf hy.le).trans ((prod_comm _ _).le.trans ht.stay))
  have hl : Y ⊓ centerOn F B ≤ J := by
    apply le_inf inf_le_left
    apply prod_le_iff.mp
    apply (prod_mono hcov le_rfl).trans
    rw [prod_comm, prod_sup]
    exact sup_le ((prod_mono (inf_le_left.trans hy.le) le_rfl).trans hb.stay)
      ((prod_comm _ _).le.trans (prod_le_iff.mpr inf_le_right))
  intro i
  obtain ⟨V, _, hv, hv'⟩ := Cod.supplement hL (hsmall i)
  exact ⟨V, hv, hv'.trans (sup_le_sup (hl i) le_rfl)⟩

/-- A corank bound for a commuting action on a graded section. -/
private def costFlat (p r : ℕ) := p * ((r * r) * (r * r))

/-- A corank bound for an action of class at most two on a graded section. -/
private def costTwo (p m r : ℕ) := length p m * costFlat p r + costFlat p r

/-- The number of steps for an action of class at most two on a graded section. -/
private def lenTwo (p m : ℕ) := length p m * (length p m + 1) + 1

omit [NeZero p] [Finite L] hp in
private lemma close_after_join (h : Close T B n) : Close (B ⊔ T) B n := by
  intro i
  obtain ⟨C, hc, hl⟩ := h i
  exact ⟨C, hc, sup_le le_sup_left hl⟩

omit [NeZero p] hp in
private lemma across (hL : IsPGroup q (Multiplicative L)) (hy : Ideal X Y)
    (t : ℕ) (U : ℕ → Space p L) (len cost : ℕ)
    (step : ∀ i, ∃ J, Ideal X J ∧ J ≤ Y ∧ Close Y J cost ∧ action (U i) J len ≤ U (i + 1)) :
    ∃ J, Ideal X J ∧ J ≤ Y ∧ Close Y J (t * cost) ∧ action (U 0) J (t * len) ≤ U t := by
  induction t with
  | zero =>
    refine ⟨Y, hy, le_rfl, fun _ => Cod.of_le le_rfl _, ?_⟩
    rw [zero_mul]; exact le_rfl
  | succ t ih =>
    obtain ⟨J, hj, hle, hc, ha⟩ := ih
    obtain ⟨Z, hz, hzle, hcz, ht⟩ := step t
    rw [Nat.succ_mul, Nat.succ_mul]
    refine ⟨J ⊓ Z, hj.inf hz, inf_le_left.trans hle, Close.inf hL hc hcz, ?_⟩
    rw [act_add]
    exact (act_mono ((act_mono le_rfl inf_le_left _).trans ha) inf_le_right _).trans ht

private lemma flat_cut (hL : IsPGroup q (Multiplicative L)) (hx : prod X X ≤ X) (ht : Ideal X T)
    (hb : Ideal X B) (hy : Ideal X Y) (hf : Flat Y T B)
    (hz : ∀ i, push X i m = ⊥) (hs : Thin (X 0) r) :
    ∃ J, Ideal X J ∧ J ≤ Y ∧ Close Y J (costFlat p r) ∧ action T J (length p m + 1) ≤ B := by
  have hsmall := commuting_bound hL hf ht.le hy.le hz hs
  obtain ⟨J, hj, hle, hc, ha⟩ := ideal_cut hL (Ideal.layer hx ht hy _) hb hy hsmall
  exact ⟨J, hj, hle, hc, (prod_mono (act_mono le_rfl hle _) le_rfl).trans ha⟩

/-- For prime `p` in a finite Lie ring of prime power order, let `X` be closed with `X 0` of rank
at most `r` and `push X i m = ⊥` for all `i`. If ideals `B ≤ T` and `Y` of `X` satisfy
`prod (prod (prod Y Y) Y) T ≤ B`, some ideal `J ≤ Y` satisfies `Close Y J (costTwo p m r)` and
`action T J (lenTwo p m) ≤ B`. -/
private lemma two_cut (hL : IsPGroup q (Multiplicative L)) (hx : prod X X ≤ X) (ht : Ideal X T)
    (hb : Ideal X B) (hy : Ideal X Y) (hbt : B ≤ T)
    (hf : prod (prod (prod Y Y) Y) T ≤ B)
    (hz : ∀ i, push X i m = ⊥) (hs : Thin (X 0) r) :
    ∃ J, Ideal X J ∧ J ≤ Y ∧ Close Y J (costTwo p m r) ∧ action T J (lenTwo p m) ≤ B := by
  let D := prod Y Y
  have hd : Ideal X D := Ideal.br hx hy hy
  have hf' : Flat D T B := ⟨hbt, (prod_mono hd.le le_rfl).trans ht.stay,
    (prod_mono hd.le le_rfl).trans hb.stay,
    (prod_mono (prod_mono le_rfl hy.closed) le_rfl).trans hf⟩
  let U := fun n => B ⊔ action T D n
  have hu (n : ℕ) : Ideal X (U n) := hb.join (Ideal.layer hx ht hd n)
  have step (n : ℕ) : ∃ J, Ideal X J ∧ J ≤ Y ∧ Close Y J (costFlat p r) ∧
      action (U n) J (length p m + 1) ≤ U (n + 1) := by
    have hs1 : U (n + 1) ≤ U n := sup_le_sup le_rfl
      (act_anti ((prod_comm _ _).le.trans hf'.top) (Nat.le_succ n))
    have hc : prod D (U n) ≤ U (n + 1) := by
      unfold U
      rw [prod_sup, prod_comm D (action _ _ _)]
      exact sup_le_sup hf'.bot le_rfl
    have hflat : Flat Y (U n) (U (n + 1)) := ⟨hs1, (prod_mono hy.le le_rfl).trans (hu n).stay,
      (prod_mono hy.le le_rfl).trans (hu (n + 1)).stay, hc⟩
    exact flat_cut hL hx (hu _) (hu _) hy hflat hz hs
  let k := length p m
  obtain ⟨J, hj, hjle, hcj, haj⟩ := across hL hy k U _ _ step
  have hsmall : Close (U k) B (r * r) := close_after_join
    (commuting_bound hL hf' ht.le hd.le hz hs)
  obtain ⟨Z, hzz, hl, hc, ha⟩ := ideal_cut hL (hu k) hb hy hsmall
  refine ⟨J ⊓ Z, hj.inf hzz, inf_le_left.trans hjle, Close.inf hL hcj hc, ?_⟩
  have hl0 : T ≤ U 0 := le_sup_right
  rw [lenTwo, action]
  exact (prod_mono ((act_mono hl0 inf_le_left _).trans haj) inf_le_right).trans ha

/-- The nilpotency class bound as a function of the derived length for fixed `p` and `m`. -/
private def nclass (p m : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => 2 + nclass p m s * lenTwo p m

/-- The relative corank bound in `nil_of_soluble` as a function of the derived length. -/
private def ncost (p m r : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => p * (ncost p m r s * ncost p m r s) + nclass p m s * costTwo p m r

omit [NeZero p] [Finite L] hp in
private lemma derived_shift (T : Space p L) (n : ℕ) : derived (prod T T) n = derived T (n + 1) := by
  rw [add_comm, derived_add]; rfl

/-- For prime `p` in a finite Lie ring of prime power order, let `X` be closed with `X 0` of rank
at most `r` and `push X i m = ⊥` for all `i`. An ideal of `X` of derived length at most `n`
contains an ideal of `X` of class at most `nclass p m n` and relative corank at most
`ncost p m r n`. -/
private lemma nil_of_soluble (hL : IsPGroup q (Multiplicative L)) (hx : prod X X ≤ X)
    (hz : ∀ i, push X i m = ⊥) (hs : Thin (X 0) r)
    (ht : Ideal X T) (n : ℕ) (hn : derived T n = ⊥) :
    ∃ J, Ideal X J ∧ J ≤ T ∧ Close T J (ncost p m r n) ∧ action J J (nclass p m n) = ⊥ := by
  induction n generalizing T with
  | zero =>
    refine ⟨T, ht, le_rfl, fun _ => Cod.of_le le_rfl _, ?_⟩
    exact hn
  | succ n ih =>
    let D := prod T T
    have hd : Ideal X D := Ideal.br hx ht ht
    have hh : derived D n = ⊥ := (derived_shift T n).trans hn
    obtain ⟨U, hu, hle, hcost, hcl⟩ := ih hd hh
    obtain ⟨Y, hy, hyT, hcy, hdy⟩ := ideal_cut hL hd hu ht hcost
    have h3 : prod (prod Y Y) Y ≤ U := (prod_mono (prod_mono hyT hyT) le_rfl).trans hdy
    let V := action U U
    have hv (i : ℕ) : Ideal X (V i) := Ideal.layer hx hu hu i
    have step (i : ℕ) : ∃ J, Ideal X J ∧ J ≤ Y ∧ Close Y J (costTwo p m r) ∧
        action (V i) J (lenTwo p m) ≤ V (i + 1) := by
      have hvi : V (i + 1) ≤ V i := act_anti hu.closed (Nat.le_succ i)
      apply two_cut hL hx (hv i) (hv (i + 1)) hy hvi _ hz hs
      exact (prod_mono h3 le_rfl).trans (prod_comm U (V i)).le
    obtain ⟨J, hj, hjy, hcj, hact⟩ := across hL hy (nclass p m n) V _ _ step
    refine ⟨J, hj, hjy.trans hyT, hcy.trans hcj, ?_⟩
    have hle' : action J J 2 ≤ V 0 := (prod_mono (prod_mono hjy hjy) hjy).trans h3
    rw [nclass, act_add]
    exact bot_unique ((act_mono hle' le_rfl _).trans (hact.trans hcl.le))

/-- The class bound in `large_nilpotent`; it depends on `p` alone. -/
public def classBound (p : ℕ) := nclass p (Levels.countBound p) (solLen p)

/-- The corank bound in `large_nilpotent`. -/
public def entireCost (p r c : ℕ) := solCost p r c + ncost p (Levels.countBound p) r (solLen p)

/-- For prime `p`, let `X` be a closed family graded modulo `p` in a finite Lie ring of prime power
order. If `X` has class at most `c` and its degree zero component has rank at most `r`, then `X`
contains a closed subfamily of corank at most `entireCost p r c` and class at most
`classBound p`. -/
public theorem large_nilpotent (hL : IsPGroup q (Multiplicative L))
    (hx : SetLike.GradedBracket X X)
    (h0 : Thin (X 0) r) (hn : action X X c = ⊥) :
    ∃ J : Space p L, SetLike.GradedBracket J J ∧ J ≤ X ∧ Close X J (entireCost p r c) ∧
      action J J (classBound p) = ⊥ := by
  obtain ⟨P, hp', hle, hcost, hd, hz⟩ := large_soluble hL (gradedBracket_iff.mp hx) h0 hn
  obtain ⟨J, hj, hjp, hc, hcl⟩ := nil_of_soluble hL hp' hz (h0.mono (hle 0)) ⟨le_rfl, hp'⟩ _ hd
  exact ⟨_, gradedBracket_iff.mpr hj.closed, hjp.trans hle, hcost.trans hc, hcl⟩

end Commuting

/-- The bound `entireCost p 0 c` is zero for all `p` and `c`. -/
public lemma zero_cost (p c : ℕ) : entireCost p 0 c = 0 := by
  have h1 (b n : ℕ) : shrinkCost p 0 b n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [shrinkCost, ih]
  have h2 (m n : ℕ) : ncost p m 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [ncost, ih, costTwo, costFlat]
  simp [entireCost, solCost, h1, h2]

end GradedLie

end MathlibExt.GroupTheory.PrimeOrderAutomorphism.Internal
