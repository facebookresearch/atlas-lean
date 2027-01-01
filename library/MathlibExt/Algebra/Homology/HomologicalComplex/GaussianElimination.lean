/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Gaussian elimination in cochain complexes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Category
open HomologicalComplex

namespace CochainComplex

variable {V : Type*} [Category* V] [Preadditive V]

private lemma step (n : ℤ) : (ComplexShape.up ℤ).Rel n (n + 1) := rfl

private def singleBack (K : CochainComplex V ℤ) (n : ℤ) (s : K.X (n + 1) ⟶ K.X n)
    (i j : ℤ) : K.X i ⟶ K.X j :=
  if hi : i = n + 1 then
    if hj : j = n then eqToHom (congrArg K.X hi) ≫ s ≫ eqToHom (congrArg K.X hj.symm) else 0
  else 0

private def pivotHomotopy (K : CochainComplex V ℤ) (n : ℤ) (s : K.X (n + 1) ⟶ K.X n) :
    Homotopy (Homotopy.nullHomotopicMap (singleBack K n s)) 0 :=
  Homotopy.nullHomotopy _ (by
    intro i j hij
    by_cases hi : i = n + 1 <;> by_cases hj : j = n
    · subst i j
      exact (hij (step n)).elim
    all_goals simp [singleBack, hi, hj])

private lemma pivotMap_f (K : CochainComplex V ℤ) (n : ℤ) (s : K.X (n + 1) ⟶ K.X n) (i : ℤ) :
    (Homotopy.nullHomotopicMap (singleBack K n s)).f i =
      if h : i = n then eqToHom (congrArg K.X h) ≫ K.d n (n + 1) ≫ s ≫
        eqToHom (congrArg K.X h.symm)
      else if h : i = n + 1 then eqToHom (congrArg K.X h) ≫ s ≫ K.d n (n + 1) ≫
        eqToHom (congrArg K.X h.symm)
      else 0 := by
  have hprev : (ComplexShape.up ℤ).Rel (i - 1) i := by change i - 1 + 1 = i; omega
  rw [Homotopy.nullHomotopicMap_f hprev (step i)]
  by_cases h₀ : i = n
  · subst i
    simp [singleBack, show n ≠ n + 1 by omega]
  · by_cases h₁ : i = n + 1
    · subst i
      simp [singleBack, show n + 1 ≠ n by omega, assoc]
    · simp [singleBack, h₀, h₁]

private noncomputable def doubleContraction [HasZeroObject V] {B D : V} (φ : B ≅ D) (n : ℤ) :
    Homotopy (𝟙 (double φ.hom (step n))) 0 := by
  have hn : n ≠ n + 1 := by omega
  let T := double φ.hom (step n)
  let s : T.X (n + 1) ⟶ T.X n :=
    (doubleXIso₁ φ.hom (step n) hn).hom ≫ φ.inv ≫ (doubleXIso₀ φ.hom (step n)).inv
  have h : 𝟙 T = Homotopy.nullHomotopicMap (singleBack T n s) := by
    apply HomologicalComplex.hom_ext
    intro i
    rw [id_f, pivotMap_f]
    by_cases h₀ : i = n
    · subst i
      simp [s, T, double_d _ _ hn]
    · by_cases h₁ : i = n + 1
      · subst i
        simp [s, T, hn.symm, double_d _ _ hn]
      · simp only [h₀, h₁, dite_false]
        exact (isZero_double_X _ _ _ h₀ h₁).eq_of_src _ _
  exact (Homotopy.ofEq h).trans (pivotHomotopy T n s)

section Split

variable {K T : CochainComplex V ℤ} {X : ℤ → V}

private lemma conjugateTotal {A B M : V} [HasBinaryBiproduct A B] (u : M ≅ A ⊞ B) :
    ((u.hom ≫ biprod.fst) ≫ (biprod.inl ≫ u.inv)) +
      ((u.hom ≫ biprod.snd) ≫ (biprod.inr ≫ u.inv)) = 𝟙 M := by
  have ht : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (A ⊞ B) := biprod.total
  simpa only [assoc, comp_add, add_comp, id_comp, u.hom_inv_id] using
    congrArg (fun f => u.hom ≫ f ≫ u.inv) ht

variable [HasBinaryBiproducts V] (e : ∀ i, K.X i ≅ X i ⊞ T.X i)

private noncomputable abbrev leftIn (i : ℤ) : X i ⟶ K.X i := biprod.inl ≫ (e i).inv
private noncomputable abbrev leftOut (i : ℤ) : K.X i ⟶ X i := (e i).hom ≫ biprod.fst
private noncomputable abbrev rightIn (i : ℤ) : T.X i ⟶ K.X i := biprod.inr ≫ (e i).inv
private noncomputable abbrev rightOut (i : ℤ) : K.X i ⟶ T.X i := (e i).hom ≫ biprod.snd

variable {e} {Q : K ⟶ K}

private lemma leftTotal (hq : ∀ i, Q.f i = rightOut e i ≫ rightIn e i) (i : ℤ) :
    leftOut e i ≫ leftIn e i = (𝟙 K - Q).f i := by
  have ht := conjugateTotal (e i)
  change leftOut e i ≫ leftIn e i + rightOut e i ≫ rightIn e i = _ at ht
  rw [← hq i] at ht
  simpa using eq_sub_of_add_eq ht

private lemma leftComm (hq : ∀ i, Q.f i = rightOut e i ≫ rightIn e i) (i j : ℤ) :
    (leftOut e i ≫ leftIn e i) ≫ K.d i j = K.d i j ≫ (leftOut e j ≫ leftIn e j) := by
  rw [leftTotal hq i, leftTotal hq j]
  exact (𝟙 K - Q).comm i j

private noncomputable def complement (h : ∀ i, Q.f i = rightOut e i ≫ rightIn e i) :
    CochainComplex V ℤ where
  X := X
  d i j := leftIn e i ≫ K.d i j ≫ leftOut e j
  shape i j hij := by simp [K.shape i j hij]
  d_comp_d' i j k _ _ := by
    have H := leftComm h j k
    calc
      _ = leftIn e i ≫ K.d i j ≫ ((leftOut e j ≫ leftIn e j) ≫ K.d j k) ≫ leftOut e k := by
        simp only [assoc]
      _ = 0 := by
        rw [H]
        simp only [assoc, d_comp_d_assoc, zero_comp, comp_zero]

private noncomputable def complementIn (hq : ∀ i, Q.f i = rightOut e i ≫ rightIn e i) :
    complement (e := e) hq ⟶ K where
  f := leftIn e
  comm' i j _ := by
    change leftIn e i ≫ K.d i j = (leftIn e i ≫ K.d i j ≫ leftOut e j) ≫ leftIn e j
    calc
      _ = leftIn e i ≫ ((leftOut e i ≫ leftIn e i) ≫ K.d i j) := by simp [assoc]
      _ = _ := by rw [leftComm hq i j]; simp only [assoc]

private noncomputable def complementOut (hq : ∀ i, Q.f i = rightOut e i ≫ rightIn e i) :
    K ⟶ complement (e := e) hq where
  f := leftOut e
  comm' i j _ := by
    change leftOut e i ≫ (leftIn e i ≫ K.d i j ≫ leftOut e j) = K.d i j ≫ leftOut e j
    calc
      _ = ((leftOut e i ≫ leftIn e i) ≫ K.d i j) ≫ leftOut e j := by simp only [assoc]
      _ = _ := by rw [leftComm hq i j]; simp [leftIn, leftOut, assoc]

private lemma rightComm (h : ∀ i, Q.f i = rightOut e i ≫ rightIn e i) (i j : ℤ) :
    (rightOut e i ≫ rightIn e i) ≫ K.d i j = K.d i j ≫ (rightOut e j ≫ rightIn e j) := by
  rw [← h i, ← h j]
  exact Q.comm i j

private noncomputable def pivotIn (h : ∀ i, Q.f i = rightOut e i ≫ rightIn e i)
    (w : ∀ i j, rightIn e i ≫ K.d i j ≫ rightOut e j = T.d i j) : T ⟶ K where
  f := rightIn e
  comm' i j _ := by
    rw [← w i j]
    calc
      _ = rightIn e i ≫ ((rightOut e i ≫ rightIn e i) ≫ K.d i j) := by simp [assoc]
      _ = _ := by rw [rightComm h i j]; simp only [assoc]

private noncomputable def pivotOut (h : ∀ i, Q.f i = rightOut e i ≫ rightIn e i)
    (w : ∀ i j, rightIn e i ≫ K.d i j ≫ rightOut e j = T.d i j) : K ⟶ T where
  f := rightOut e
  comm' i j _ := by
    rw [← w i j]
    calc
      _ = ((rightOut e i ≫ rightIn e i) ≫ K.d i j) ≫ rightOut e j := by simp only [assoc]
      _ = _ := by rw [rightComm h i j]; simp [rightIn, rightOut, assoc]

private noncomputable def complementIso (hq : ∀ i, Q.f i = rightOut e i ≫ rightIn e i)
    (hd : ∀ i j, rightIn e i ≫ K.d i j ≫ rightOut e j = T.d i j) :
    K ≅ complement (e := e) hq ⊞ T where
  hom := biprod.lift (complementOut hq) (pivotOut hq hd)
  inv := biprod.desc (complementIn hq) (pivotIn hq hd)
  hom_inv_id := by
    rw [biprod.lift_desc]
    apply HomologicalComplex.hom_ext
    intro i
    change leftOut e i ≫ leftIn e i + rightOut e i ≫ rightIn e i = 𝟙 (K.X i)
    exact conjugateTotal (e i)
  inv_hom_id := by
    have h₁ : complementIn hq ≫ complementOut hq = 𝟙 _ := by
      apply HomologicalComplex.hom_ext
      intro i
      change leftIn e i ≫ leftOut e i = 𝟙 (X i)
      simp [leftIn, leftOut, assoc]
    have h₂ : complementIn hq ≫ pivotOut hq hd = 0 := by
      apply HomologicalComplex.hom_ext
      intro i
      change leftIn e i ≫ rightOut e i = (0 : X i ⟶ T.X i)
      simp [leftIn, rightOut, assoc]
    have h₃ : pivotIn hq hd ≫ complementOut hq = 0 := by
      apply HomologicalComplex.hom_ext
      intro i
      change rightIn e i ≫ leftOut e i = (0 : T.X i ⟶ X i)
      simp [rightIn, leftOut, assoc]
    have h₄ : pivotIn hq hd ≫ pivotOut hq hd = 𝟙 _ := by
      apply HomologicalComplex.hom_ext
      intro i
      change rightIn e i ≫ rightOut e i = 𝟙 (T.X i)
      simp [rightIn, rightOut, assoc]
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [h₁, h₂, h₃, h₄]

private lemma strongRetract {L K T : CochainComplex V ℤ} (u : K ≅ L ⊞ T)
    (h : Homotopy (𝟙 T) 0) :
    ∃ v : HomotopyEquiv K L, v.hom = u.hom ≫ biprod.fst ∧ v.inv = biprod.inl ≫ u.inv ∧
      v.inv ≫ v.hom = 𝟙 L ∧
      (∀ i j, v.inv.f i ≫ v.homotopyHomInvId.hom i j = 0) ∧
      (∀ i j, v.homotopyHomInvId.hom i j ≫ v.hom.f j = 0) := by
  let p : K ⟶ L := u.hom ≫ biprod.fst
  let t : L ⟶ K := biprod.inl ≫ u.inv
  let a : T ⟶ K := biprod.inr ≫ u.inv
  let b : K ⟶ T := u.hom ≫ biprod.snd
  have ht : t ≫ p = 𝟙 L := by simp [t, p]
  have hb : p ≫ t + b ≫ a = 𝟙 K := conjugateTotal u
  let k := (h.compLeft b).compRight a
  let hc : Homotopy (p ≫ t) (𝟙 K) :=
    { hom := fun i j => -k.hom i j
      zero := fun i j hij => by rw [k.zero i j hij, neg_zero]
      comm := fun i => by
        have hδ : dNext i k.hom + prevD i k.hom = (b ≫ a).f i := by
          simpa only [comp_id, comp_zero, zero_comp, zero_f, add_zero] using (k.comm i).symm
        have ht' := congrArg (fun (f : K ⟶ K) => f.f i) hb
        rw [show (fun a b => -k.hom a b) = -k.hom from rfl, map_neg, map_neg, ← neg_add,
          hδ, ← ht', add_f_apply]
        abel }
  refine ⟨⟨p, t, hc, Homotopy.ofEq ht⟩, rfl, rfl, ht, ?_, ?_⟩
  · intro i j
    have ht' : t ≫ b = 0 := by simp [t, b]
    have hz := congrArg (fun (f : L ⟶ T) => f.f i) ht'
    simp only [comp_f, zero_f] at hz
    simp [hc, k, ← assoc, hz]
  · intro i j
    have ht' : a ≫ p = 0 := by simp [a, p]
    have hz := congrArg (fun (f : T ⟶ L) => f.f j) ht'
    simp only [comp_f, zero_f] at hz
    simp [hc, k, assoc, hz]

end Split

/-- **Gaussian elimination.** Let `K` be an integer-indexed cochain complex in a preadditive
category with a zero object and binary biproducts. Suppose its differential from degree `n` to
`n + 1` has blocks `φ.hom`, `γ`, `δ`, `ε` in the coordinates `e₀`, `e₁`, with the first block an
isomorphism. There is a cochain complex `L` with the complementary objects `C` and `E` in those
degrees, the projected incoming differential, the Schur complement `ε - δ ≫ φ.inv ≫ γ`, and the
restricted outgoing differential. The other objects and differentials are unchanged up to the
specified identifications. The two-term complex `B ⟶ D` with differential `φ.hom` is contractible
and splits off as a direct summand of `K`. The projection and inclusion of `L` are a homotopy
equivalence with strict retraction and homotopy annihilated by the inclusion and projection.

Source: [D. Bar-Natan, *Fast Khovanov homology computations* (Lemma 4.2)][barnatan2007fastkhovanov]
(not read; unverified). -/
theorem gaussianElimination [HasZeroObject V] [HasBinaryBiproducts V]
    (K : CochainComplex V ℤ) (n : ℤ) {B C D E : V}
    (e₀ : K.X n ≅ B ⊞ C) (e₁ : K.X (n + 1) ≅ D ⊞ E)
    (φ : B ≅ D) (δ : C ⟶ D) (γ : B ⟶ E) (ε : C ⟶ E)
    (hmatrix : e₀.inv ≫ K.d n (n + 1) ≫ e₁.hom = Biprod.ofComponents φ.hom γ δ ε) :
    let T := double φ.hom (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)
    ∃ (L : CochainComplex V ℤ) (eC : L.X n ≅ C) (eE : L.X (n + 1) ≅ E)
      (eOutside : ∀ i, i ≠ n → i ≠ n + 1 → (L.X i ≅ K.X i)),
      (∀ (i j : ℤ) (hi : i ≠ n) (hi' : i ≠ n + 1) (hj : j ≠ n) (hj' : j ≠ n + 1),
        L.d i j ≫ (eOutside j hj hj').hom = (eOutside i hi hi').hom ≫ K.d i j) ∧
      (eOutside (n - 1) (by omega) (by omega)).inv ≫ L.d (n - 1) n ≫ eC.hom =
        K.d (n - 1) n ≫ e₀.hom ≫ biprod.snd ∧
      eC.inv ≫ L.d n (n + 1) ≫ eE.hom = ε - δ ≫ φ.inv ≫ γ ∧
      eE.inv ≫ L.d (n + 1) (n + 1 + 1) ≫ (eOutside (n + 1 + 1) (by omega) (by omega)).hom =
        biprod.inr ≫ e₁.inv ≫ K.d (n + 1) (n + 1 + 1) ∧
      Nonempty (Homotopy (𝟙 T) 0) ∧
      ∃ (u : K ≅ L ⊞ T) (v : HomotopyEquiv K L),
        v.hom = u.hom ≫ biprod.fst ∧ v.inv = biprod.inl ≫ u.inv ∧ v.inv ≫ v.hom = 𝟙 L ∧
        (∀ i j, v.inv.f i ≫ v.homotopyHomInvId.hom i j = 0) ∧
        (∀ i j, v.homotopyHomInvId.hom i j ≫ v.hom.f j = 0) := by
  intro T
  have hn : n ≠ n + 1 := by omega
  let A₀ := Biprod.unipotentLower (-(δ ≫ φ.inv))
  let A₁ := Biprod.unipotentUpper (-(φ.inv ≫ γ))
  let a₀ := e₀ ≪≫ A₀.symm
  let a₁ := e₁ ≪≫ A₁
  let τ := ε - δ ≫ φ.inv ≫ γ
  have hdiag : a₀.inv ≫ K.d n (n + 1) ≫ a₁.hom = biprod.map φ.hom τ := by
    change (A₀.hom ≫ e₀.inv) ≫ K.d n (n + 1) ≫ (e₁.hom ≫ A₁.hom) = _
    calc
      _ = A₀.hom ≫ (e₀.inv ≫ K.d n (n + 1) ≫ e₁.hom) ≫ A₁.hom := by simp only [assoc]
      _ = _ := by
        rw [hmatrix]
        have hInv : inv φ.hom = φ.inv := (IsIso.eq_inv_of_hom_inv_id φ.hom_inv_id).symm
        simpa only [Biprod.gaussian', A₀, A₁, τ, neg_comp, hInv] using
          (Biprod.gaussian' φ.hom γ δ ε).2.2.2
  have hmiddle : K.d n (n + 1) = a₀.hom ≫ biprod.map φ.hom τ ≫ a₁.inv := by
    rw [← hdiag]
    simp
  let X (i : ℤ) : V := if i = n then C else if i = n + 1 then E else K.X i
  let x₀ : X n ≅ C := eqToIso (by simp [X])
  let x₁ : X (n + 1) ≅ E := eqToIso (by simp [X, hn.symm])
  let xOut (i : ℤ) (hi : i ≠ n) (hi' : i ≠ n + 1) : X i ≅ K.X i :=
    eqToIso (by simp [X, hi, hi'])
  let t₀ : T.X n ≅ B := doubleXIso₀ φ.hom (step n)
  let t₁ : T.X (n + 1) ≅ D := doubleXIso₁ φ.hom (step n) hn
  let g₀ : K.X n ≅ X n ⊞ T.X n := a₀ ≪≫ biprod.braiding _ _ ≪≫ biprod.mapIso x₀.symm t₀.symm
  let g₁ : K.X (n + 1) ≅ X (n + 1) ⊞ T.X (n + 1) :=
    a₁ ≪≫ biprod.braiding _ _ ≪≫ biprod.mapIso x₁.symm t₁.symm
  let g (i : ℤ) : K.X i ≅ X i ⊞ T.X i :=
    if h₀ : i = n then by subst i; exact g₀
    else if h₁ : i = n + 1 then by subst i; exact g₁
    else (xOut i h₀ h₁).symm ≪≫ isoBiprodZero (isZero_double_X _ _ _ h₀ h₁)
  have hg₀ : g n = g₀ := by simp [g]
  have hg₁ : g (n + 1) = g₁ := by simp [g, hn.symm]
  have hin (i : ℤ) (hi : i ≠ n) (hi' : i ≠ n + 1) : leftIn g i = (xOut i hi hi').hom := by
    simp [leftIn, g, hi, hi']
  have hout (i : ℤ) (hi : i ≠ n) (hi' : i ≠ n + 1) : leftOut g i = (xOut i hi hi').inv := by
    simp [leftOut, g, hi, hi']
  have swapRight (M N : V) : (biprod.inr : M ⟶ N ⊞ M) ≫ (biprod.braiding M N).inv =
      biprod.inl := by
    rw [← biprod.braiding'_eq_braiding]
    simp
  have swapLeft (M N : V) : (biprod.inl : N ⟶ N ⊞ M) ≫ (biprod.braiding M N).inv =
      biprod.inr := by
    rw [← biprod.braiding'_eq_braiding]
    simp
  have swap₀ := reassoc_of% swapRight B C
  have swap₁ := reassoc_of% swapRight D E
  have swap₂ := reassoc_of% swapLeft B C
  have swap₃ := reassoc_of% swapLeft D E
  let s : K.X (n + 1) ⟶ K.X n := a₁.hom ≫ biprod.fst ≫ φ.inv ≫ biprod.inl ≫ a₀.inv
  let Q := Homotopy.nullHomotopicMap (singleBack K n s)
  have hq (i : ℤ) : Q.f i = rightOut g i ≫ rightIn g i := by
    change (Homotopy.nullHomotopicMap _).f i = _
    rw [pivotMap_f]
    by_cases h₀ : i = n
    · subst i
      simp [rightOut, rightIn, hg₀, g₀, hmiddle, s, assoc, swap₀, -biprod.braiding_inv]
    · by_cases h₁ : i = n + 1
      · subst i
        simp [rightOut, rightIn, hg₁, g₁, hn.symm, hmiddle, s, assoc, swap₁,
          -biprod.braiding_inv]
      · simp only [h₀, h₁, dite_false]
        rw [(isZero_double_X φ.hom (step n) i h₀ h₁).eq_of_tgt (rightOut g i) 0, zero_comp]
  have hd (i j : ℤ) : rightIn g i ≫ K.d i j ≫ rightOut g j = T.d i j := by
    by_cases hij : (ComplexShape.up ℤ).Rel i j
    · change i + 1 = j at hij
      subst j
      by_cases hi : i = n
      · subst i
        simp [rightIn, rightOut, hg₀, hg₁, T, g₀, g₁, hmiddle, double_d _ _ hn, assoc, swap₀,
          -biprod.braiding_inv, t₀, t₁]
      · by_cases hi' : i = n + 1
        · exact (isZero_double_X φ.hom (step n) (i + 1) (by omega) (by omega)).eq_of_tgt _ _
        · exact (isZero_double_X φ.hom (step n) i hi hi').eq_of_src _ _
    · simp [K.shape i j hij, T.shape i j hij]
  let U := complementIso hq hd
  let hT : Homotopy (𝟙 T) 0 := doubleContraction φ n
  refine ⟨complement hq, x₀, x₁, xOut, ?_, ?_, ?_, ?_, ⟨hT⟩, U, strongRetract U hT⟩
  · intro i j hi hi' hj hj'
    change (leftIn g i ≫ K.d i j ≫ leftOut g j) ≫ (xOut j hj hj').hom = _
    rw [hin i hi hi', hout j hj hj']
    simp [assoc]; rfl
  · change (xOut (n - 1) (by omega) (by omega)).inv ≫
      (leftIn g (n - 1) ≫ K.d (n - 1) n ≫ leftOut g n) ≫ x₀.hom = _
    rw [hin (n - 1) (by omega) (by omega)]
    simp [leftOut, hg₀, g₀, a₀, A₀, assoc]
  · change x₀.inv ≫ (leftIn g n ≫ K.d n (n + 1) ≫ leftOut g (n + 1)) ≫ x₁.hom = _
    simp [leftIn, leftOut, hg₀, hg₁, g₀, g₁, hmiddle, τ, assoc, swap₂, -biprod.braiding_inv]
  · change x₁.inv ≫ (leftIn g (n + 1) ≫ K.d (n + 1) (n + 1 + 1) ≫ leftOut g (n + 1 + 1)) ≫
      (xOut (n + 1 + 1) (by omega) (by omega)).hom = _
    rw [hout (n + 1 + 1) (by omega) (by omega)]
    simp [leftIn, hg₁, g₁, a₁, A₁, assoc, swap₃, -biprod.braiding_inv, Biprod.ofComponents]

end CochainComplex
