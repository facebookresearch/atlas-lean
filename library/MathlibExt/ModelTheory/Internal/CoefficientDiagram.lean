/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.PaletteTraces
import Mathlib.Data.Set.Finite.Lattice

/-! # Compressing finite diagrams over the coefficient group of a free product -/

@[expose] public section

namespace Palette.Internal.Diagram
open Monoid Merz
variable {r m : ℕ} {I J : Type}

/-- The coefficient factor and the factor on the indeterminates. -/
abbrev Part (r m : ℕ) := fun i : Bool => F (if i then m else r)

/-- Words with coefficients in `F r` and `m` indeterminates. -/
abbrev Formal (r m : ℕ) := CoprodI (Part r m)

/-- The inclusion of coefficients in the free product. -/
def base (r m : ℕ) : F r →* Formal r m := CoprodI.of (M := Part r m) (i := false)

/-- The inclusion of words on the indeterminates. -/
def vars (r m : ℕ) : F m →* Formal r m := CoprodI.of (M := Part r m) (i := true)

/-- A single indeterminate. -/
def sym (r : ℕ) (i : Fin m) : Formal r m := vars r m (FreeGroup.of i)

/-- Simultaneous substitution for the indeterminates. -/
def specialize (y : Fin m → F r) : Formal r m →* F r :=
  CoprodI.lift (fun i => match i with
    | false => MonoidHom.id (F r)
    | true => FreeGroup.lift y)

/-- Specialization fixes every coefficient. -/
@[simp] lemma specialize_base (y : Fin m → F r) (x : F r) : specialize y (base r m x) = x := by
  rw [specialize,base,CoprodI.lift_of]; rfl

/-- Specialization gives the designated image of each indeterminate. -/
@[simp] lemma specialize_sym (y : Fin m → F r) (i : Fin m) : specialize y (sym r i) = y i := by
  rw [specialize,sym,vars,CoprodI.lift_of]; exact FreeGroup.lift_apply_of

/-- A coefficient substitution respects inversion and preserves nonidentity. -/
def Good (f : F r → F r) : Prop :=
  (∀ x, f x⁻¹ = (f x)⁻¹) ∧ (∀ x, x = 1 ↔ f x = 1)

/-- Apply `f` in the factor of the coefficients and nothing in the other factor. -/
def onPart (m : ℕ) (f : F r → F r) : ∀ i : Bool, Part r m i → Part r m i
  | false => f
  | true => id

/-- Relabel just the coefficient blocks of a reduced free-product word. -/
noncomputable def changeBase (f : F r → F r) (x : Formal r m) : Formal r m :=
  pr (fun i a => CoprodI.of (onPart m f i a)) (syl x)

private lemma blocks {f : F r → F r} (hf : Good f) (x : Formal r m) :
    syl (changeBase f x) = (syl x).map (fun p => ⟨p.1,onPart m f p.1 p.2⟩) := by
  apply syl_eq
  · constructor
    · intro z hz
      obtain ⟨⟨i,a⟩,hp,rfl⟩ := List.mem_map.mp hz
      have hn := (syl_val _).1 _ hp
      cases i
      · exact mt (hf.2 a).mpr hn
      · exact hn
    · rw [List.isChain_map]; exact (syl_val _).2
  · simp [changeBase,pr,Function.comp_def]

/-- Nonempty words remain nonempty when relabelled by a good map. -/
lemma changeBase_ne {f : F r → F r} (hf : Good f) {x : Formal r m} (hx : x ≠ 1) :
    changeBase f x ≠ 1 := by
  intro e
  have he := blocks hf x
  rw [e, syl_one,
    eq_comm, List.map_eq_nil_iff] at he
  apply hx
  rw [← pr_syl x,he]; rfl

/-- A change acts on the coefficient factor by the specified map. -/
private lemma changeBase_base {f : F r → F r} (hf : Good f) (a : F r) :
    changeBase f (base r m a) = base r m (f a) := by
  by_cases ha : a = 1
  · subst a
    rw [map_one, (hf.2 1).mp rfl,map_one,changeBase,
      syl_one]
    rfl
  have he : syl (base r m a) = [⟨false,a⟩] := by
    apply syl_eq ⟨by simpa using ha, List.isChain_singleton _⟩
    simp [pr,base]
  rw [changeBase, he]; simp [pr,onPart,base]

/-- The factor on the indeterminates is unchanged. -/
private lemma changeBase_sym (f : F r → F r) (i : Fin m) : changeBase f (sym r i) = sym r i := by
  have he : syl (sym r i) = [⟨true,FreeGroup.of i⟩] := by
    apply syl_eq ⟨by simp, List.isChain_singleton _⟩
    simp [pr,sym,vars]
  rw [changeBase,he]; simp [pr,onPart,sym,vars]

private lemma single_join (x y : Formal r m) :
    ∃ a b : F r, ∀ f : F r → F r, Good f → f (a*b) = f a*f b →
      changeBase f (x*y) = changeBase f x * changeBase f y := by
  have inv : ∀ (f : F r → F r), Good f → ∀ (i : Bool) (a : Part r m i),
      (CoprodI.of (onPart m f i a⁻¹) : Formal r m) = (CoprodI.of (onPart m f i a))⁻¹ := by
    intro f hf i a
    rw [← map_inv]
    cases i
    · exact congrArg _ (hf.1 a)
    · rfl
  obtain ⟨i,a,b,h⟩ := syl_mul x y
  cases i
  · refine ⟨a,b,fun f hf he => h _ (fun i v => CoprodI.of (onPart m f i v)) (inv f hf) ?_⟩
    exact (congrArg (base r m) he).trans (map_mul _ _ _)
  · exact ⟨1,1,fun f hf _ => h _ (fun i v => CoprodI.of (onPart m f i v)) (inv f hf)
      (map_mul (vars r m) a b)⟩

private abbrev Aux (J : Type) := J × J × Fin 3

private lemma joins (v : J → Formal r m) :
    ∃ a : Aux J → F r, ∀ f : F r → F r, Good f →
      (∀ i j k, a i * a j = a k → f (a i * a j) = f (a i) * f (a j)) →
      ∀ i j, changeBase f (v i * v j) = changeBase f (v i) * changeBase f (v j) := by
  choose a b h using fun i j => single_join (v i) (v j)
  let c : Aux J → F r := fun (i,j,t) => ![a i j,b i j,a i j * b i j] t
  exact ⟨c,fun f hf he i j => h i j f hf (he (i,j,0) (i,j,1) (i,j,2) rfl)⟩

private abbrev Tbl (I : Type) := (I → Prop) × (I → I → Prop) ×
  (I → I → Prop) × (I → I → I → Prop)

private def table (a : I → F r) : Tbl I :=
  (fun i => a i = 1, fun i j => a i = a j, fun i j => a i = (a j)⁻¹,
    fun i j k => a i * a j = a k)

private lemma align_table {a b : I → F r} (ht : table a = table b) :
    ∃ f : F r → F r, Good f ∧ (∀ i, f (a i) = b i) ∧
      (∀ i j k, a i * a j = a k → f (a i * a j) = f (a i) * f (a j)) := by
  simp only [table, Prod.mk.injEq] at ht
  have hz : ∀ i, a i = 1 ↔ b i = 1 := fun i => iff_of_eq (congrFun ht.1 i)
  obtain ⟨f,hf,hab,hx⟩ := exists_relabel
    (fun i j => (iff_of_eq (congrFun (congrFun ht.2.1 i) j)).mp)
    (fun i j => (iff_of_eq (congrFun (congrFun ht.2.2.1 i) j)).mp)
  refine ⟨f,⟨hf,fun x => ?_⟩,hab,fun i j k h => ?_⟩
  · by_cases h : ∃ i, x = a i ∨ x = (a i)⁻¹
    · obtain ⟨i,rfl | rfl⟩ := h
      · rw [hab]; exact hz i
      · rw [hf,hab,inv_eq_one,inv_eq_one]; exact hz i
    · rw [hx x fun i => ⟨fun e => h ⟨i,Or.inl e⟩,fun e => h ⟨i,Or.inr e⟩⟩]
  · rw [h,hab,hab,hab]
    exact ((iff_of_eq (congrFun (congrFun (congrFun ht.2.2.2 i) j) k)).mp h).symm

private def profile (J : Type) (a : I → F r) :=
  Set.range (fun b : Aux J → F r => table (Sum.elim a b))

private lemma regularize [Nonempty (Fin r)] (f : F r → F r) (hf : Good f)
    (b : Aux J → F r) (u : I → C) [Fintype I] [Fintype J]
    (ha : ∀ i j k, b i * b j = b k → f (b i * b j) = f (b i) * f (b j)) :
    ∃ g : F r → F r, Good g ∧ (∀ x, Covers u (f x) → g x = f x) ∧
      (∀ i j k, b i * b j = b k → g (b i * b j) = g (b i) * g (b j)) ∧
      ∀ x, size (g x) ≤ 2 * (Fintype.card I + 3 * Fintype.card (Aux J × Aux J)) + 3 := by
  classical
  let W := Aux J × Aux J
  let s := fun i : W => (f (b i.1),f (b i.2))
  obtain ⟨a,h⟩ := products (M := Fintype.card W) (Finset.univ.toList.map s) (by simp)
  obtain ⟨d,z,hd,hfix,hz⟩ := compress (Sum.elim u a)
  have he : ∀ i, d (a i) = a i := fun i => hfix (.inr i)
  specialize h d hd.1 (by intro i j k hk; rw [hk,he,he,he,hk])
  refine ⟨sub d ∘ f,⟨?_,?_⟩,fun _ hx => sub_fixes hx (fun i => hfix (.inl i)),?_,?_⟩
  · intro x
    simp only [Function.comp_apply,hf.1]
    have e : ∀ l : Word r, pr (fun i a => FreeGroup.of i ^ (ex (d a)).toAdd) (rev l) =
        (pr (fun i a => FreeGroup.of i ^ (ex (d a)).toAdd) l)⁻¹ := by
      intro l
      induction l with
      | nil => simp [rev,pr]
      | cons p t ih =>
        rw [show rev (p :: t) = rev t ++ [flip p] by simp [rev],pr_append,ih]
        simp [pr,flip,hd.1]
    unfold sub; rw [show syl (freeGroupEquivCoprodI (f x)⁻¹) = _ from word_inv (f x), e]; rfl
  · intro x
    rw [hf.2 x]
    exact ⟨fun eq => by rw [Function.comp_apply,eq,sub_one], not_imp_not.mp (sub_ne d hd)⟩
  · intro i j k heq
    simp only [Function.comp_apply, ha i j k heq]
    exact h (s (i,j)) (List.mem_map.mpr ⟨(i,j),by simp,rfl⟩)
  · intro x
    have h' := size_sub hd hz (f x)
    simp only [W,Fintype.card_sum, Fintype.card_fin, More, Fintype.card_prod] at h' ⊢
    change size (sub d (f x)) ≤ _
    omega

private def data (p : J → F r) (v : J → Formal r m) :=
  (fun i => v i ≠ 1, fun i j => v i = v j, fun i j k => v i * v j = v k,
    fun i => v i = base r m (p i), fun i j => v i = sym r j)

/-- A partial multiplication table with prescribed coefficients and indeterminates. -/
def Extends (p : J → F r) (v w : J → Formal r m) : Prop :=
  (∀ i, v i ≠ 1 → w i ≠ 1) ∧ (∀ i j, v i = v j → w i = w j) ∧
  (∀ i j k, v i * v j = v k → w i * w j = w k) ∧
  (∀ i, v i = base r m (p i) → w i = base r m (p i)) ∧
  (∀ i j, v i = sym r j → w i = sym r j)

/-- For `r ≥ 1`, every table of formal words whose prescribed coefficients are covered by a palette
is extended, in the sense of `Extends`, by one of finitely many tables after relabelling the
coefficients of the latter by elements of bounded width. -/
theorem finite_diagrams [Nonempty (Fin r)] (m : ℕ) (J I : Type) [Finite J] [Finite I] :
    ∃ (B : ℕ) (D : Set (J → Formal r m)), D.Finite ∧ ∀ (u : I → C) (p : J → F r),
      (∀ i, Covers u (p i)) → ∀ v : J → Formal r m, ∃ w ∈ D, ∃ f : F r → F r,
        Good f ∧ (∀ a, size (f a) ≤ B) ∧ Extends p v (changeBase f ∘ w) := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  let key := fun t : (J → F r) × (J → Formal r m) => (profile J t.1, data t.1 t.2)
  choose pick hpick using fun t : Set.range key => t.property
  refine ⟨2 * (Fintype.card I + 3 * Fintype.card (Aux J × Aux J)) + 3,
    Set.range (fun t => (pick t).2), Set.finite_range _, fun u p hp v => ?_⟩
  let t : Set.range key := ⟨key (p,v), Set.mem_range_self _⟩
  let w := (pick t).2
  let q := (pick t).1
  have hd : profile J q = profile J p ∧ data q w = data p v := Prod.mk.inj (hpick t)
  obtain ⟨a,ha⟩ := joins w
  obtain ⟨b,hb⟩ : ∃ b : Aux J → F r, table (Sum.elim p b) = table (Sum.elim q a) :=
    hd.1.subset (Set.mem_range_self (f := fun a => table (Sum.elim q a)) a)
  obtain ⟨f,hf,he,hprod⟩ := align_table hb.symm
  have he' : ∀ i, f (q i) = p i := fun i => he (.inl i)
  obtain ⟨g,hg,hp',hm,hsize⟩ := regularize f hf a u
    (fun i j k => hprod (.inr i) (.inr j) (.inr k))
  have hgp : ∀ i, g (q i) = p i := fun i =>
    (hp' (q i) (by rw [he']; exact hp i)).trans (he' i)
  have hd' := hd.2.symm
  simp only [data, Prod.mk.injEq] at hd'
  refine ⟨w, ⟨t,rfl⟩,g,hg,hsize,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact changeBase_ne hg ((iff_of_eq (congrFun hd'.1 i)).mp hi)
  · intro i j hij
    exact congrArg (changeBase g) ((iff_of_eq (congrFun (congrFun hd'.2.1 i) j)).mp hij)
  · intro i j k hijk
    have e := (iff_of_eq (congrFun (congrFun (congrFun hd'.2.2.1 i) j) k)).mp hijk
    simp only [Function.comp_apply, ← ha g hg hm i j,e]
  · intro i hi
    have e := (iff_of_eq (congrFun hd'.2.2.2.1 i)).mp hi
    rw [Function.comp_apply,e,changeBase_base hg,hgp]
  · intro i j hij
    have e := (iff_of_eq (congrFun (congrFun hd'.2.2.2.2 i) j)).mp hij
    rw [Function.comp_apply,e,changeBase_sym]

end Palette.Internal.Diagram
