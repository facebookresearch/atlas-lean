/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.CochainTwoColumnBand
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Tactic

/-!
# The two-column map to the native mapping cocone

The first projection of the two-column band is a cochain map. The signed
second projection is a degree-minus-one cochain whose differential is the
negative composite with the original map `f`. These two original projections
therefore define the native map to `mappingCone f` shifted by minus one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L : CochainComplex C ℤ} (f : K ⟶ L)

private def twoColumnStepTransport (n m : ℤ) (h : m = n) :
    K.X n ⊞ L.X (n - 1) ⟶ K.X (n + 1) ⊞ L.X m :=
  (congrArg (fun j : ℤ => K.X n ⊞ L.X (n - 1) ⟶ K.X (n + 1) ⊞ L.X j) h).mpr
    (twoColumnStep f n (n - 1))

private theorem twoColumnBand_d_succ (n : ℤ) :
    (twoColumnBand f).d n (n + 1) =
      twoColumnStepTransport f n (n + 1 - 1) (add_sub_cancel_right n 1) := by
  let family : ℤ → C := fun j => K.X j ⊞ L.X (j - 1)
  let step (j : ℤ) : family j ⟶ family (j + 1) :=
    twoColumnStepTransport f j (j + 1 - 1) (add_sub_cancel_right j 1)
  unfold twoColumnBand
  exact CochainComplex.of_d family step n

/-- The original first projection of the two-column band is a cochain map. -/
def twoColumnFst : twoColumnBand f ⟶ K where
  f n := biprod.fst
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    have fstTransport (m : ℤ) (hm : m = i) :
        twoColumnStepTransport f i m hm ≫ biprod.fst = biprod.fst ≫ K.d i (i + 1) := by
      subst m
      exact twoColumnStep_fst f i (i - 1)
    change (biprod.fst : (twoColumnBand f).X i ⟶ K.X i) ≫ K.d i (i + 1) =
      (twoColumnBand f).d i (i + 1) ≫ biprod.fst
    rw [twoColumnBand_d_succ f i]
    exact (fstTransport (i + 1 - 1) (add_sub_cancel_right i 1)).symm

/-- The original second projection, with the integer-degree sign. -/
def twoColumnSignedSnd : Cochain (twoColumnBand f) L (-1) :=
  Cochain.mk (fun n m h => by
    have hm : m = n - 1 := by omega
    subst m
    exact (n.negOnePow : ℤ) • biprod.snd)

private theorem twoColumnSignedSnd_v_transport (n m : ℤ) (h : n - 1 = m) :
    (twoColumnSignedSnd f).v n m (by omega) =
      (congrArg (fun j : ℤ => K.X n ⊞ L.X (n - 1) ⟶ L.X j) h).mp
        ((n.negOnePow : ℤ) • biprod.snd) := by
  subst m
  rfl

/-- The signed second projection has the native mapping-cocone lifting differential. -/
theorem δ_twoColumnSignedSnd :
    δ (-1) 0 (twoColumnSignedSnd f) = -Cochain.ofHom (twoColumnFst f ≫ f) := by
  apply Cochain.ext
  intro n m h
  have hm : n = m := (add_zero n).symm.trans h
  cases hm
  have hleft : (twoColumnSignedSnd f).v n (n - 1) (by omega) =
      (n.negOnePow : ℤ) • (biprod.snd : K.X n ⊞ L.X (n - 1) ⟶ L.X (n - 1)) :=
    twoColumnSignedSnd_v_transport f n (n - 1) rfl
  have rightTransport (j : ℤ) (hj : j = n) :
      twoColumnStepTransport f n j hj ≫
        (congrArg (fun k : ℤ => K.X (n + 1) ⊞ L.X j ⟶ L.X k) hj).mp
          (((n + 1).negOnePow : ℤ) • biprod.snd) =
      ((n + 1).negOnePow : ℤ) •
        (biprod.fst ≫ ((n.negOnePow : ℤ) • f.f n) + biprod.snd ≫ L.d (n - 1) n) := by
    subst j
    exact (Preadditive.comp_zsmul (twoColumnStep f n (n - 1))
      (biprod.snd : K.X (n + 1) ⊞ L.X n ⟶ L.X n) ((n + 1).negOnePow : ℤ)).trans
      (congrArg (fun g : K.X n ⊞ L.X (n - 1) ⟶ L.X n =>
        ((n + 1).negOnePow : ℤ) • g) (twoColumnStep_snd f n (n - 1)))
  have hright : (twoColumnBand f).d n (n + 1) ≫
      (twoColumnSignedSnd f).v (n + 1) n (by omega) =
      ((n + 1).negOnePow : ℤ) •
        (biprod.fst ≫ ((n.negOnePow : ℤ) • f.f n) + biprod.snd ≫ L.d (n - 1) n) := by
    rw [twoColumnBand_d_succ f n,
      twoColumnSignedSnd_v_transport f (n + 1) n (add_sub_cancel_right n 1)]
    exact rightTransport (n + 1 - 1) (add_sub_cancel_right n 1)
  rw [δ_v (-1) 0 (by omega) (twoColumnSignedSnd f) n n (add_zero n)
    (n - 1) (n + 1) rfl rfl, Cochain.neg_v, Cochain.ofHom_v, HomologicalComplex.comp_f]
  simp only [Int.negOnePow_zero, one_smul]
  rw [hleft, hright]
  let left : K.X n ⊞ L.X (n - 1) ⟶ K.X n := biprod.fst
  let right : K.X n ⊞ L.X (n - 1) ⟶ L.X (n - 1) := biprod.snd
  let s : ℤ := n.negOnePow
  let t : ℤ := (n + 1).negOnePow
  change (s • right) ≫ L.d (n - 1) n +
    t • (left ≫ (s • f.f n) + right ≫ L.d (n - 1) n) = -(left ≫ f.f n)
  have hneg : t = -s := twoColumnStep_sign_succ n
  have hmul : t * s = -1 := by
    rw [hneg, neg_mul]
    exact congrArg Neg.neg (Int.units_coe_mul_self n.negOnePow)
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_add, smul_smul, hmul, neg_one_zsmul]
  rw [hneg, neg_zsmul]
  abel

/-- The actual two-column projections define a map to the native mapping cocone. -/
def twoColumnToMappingCocone : twoColumnBand f ⟶ mappingCocone f :=
  mappingCocone.lift f (twoColumnFst f) (twoColumnSignedSnd f) (by
    rw [δ_twoColumnSignedSnd]
    exact neg_add_cancel _)

/-- The native mapping-cocone first projection recovers the original band projection. -/
@[reassoc (attr := simp)]
theorem twoColumnToMappingCocone_fst :
    twoColumnToMappingCocone f ≫ mappingCocone.fst f = twoColumnFst f := by
  exact mappingCocone.lift_fst f (twoColumnFst f) (twoColumnSignedSnd f) _

/-- The native mapping-cocone second projection recovers the signed band projection. -/
theorem twoColumnToMappingCocone_snd (n m : ℤ) (h : n + (-1) = m) :
    (twoColumnToMappingCocone f).f n ≫ (mappingCocone.snd f).v n m h =
      (twoColumnSignedSnd f).v n m h := by
  exact mappingCocone.lift_f_snd_v f (twoColumnFst f) (twoColumnSignedSnd f) _ n m h

/-- The native mapping-cocone projections detect equality in each degree. -/
theorem mappingCoconeTerm_hom_ext (n : ℤ) {X : C}
    {u v : X ⟶ (mappingCocone f).X n}
    (hf : u ≫ (mappingCocone.fst f).f n = v ≫ (mappingCocone.fst f).f n)
    (hs : u ≫ (mappingCocone.snd f).v n (n - 1) (by omega) =
      v ≫ (mappingCocone.snd f).v n (n - 1) (by omega)) : u = v := by
  let T := (mappingCocone f).X n
  let p : T ⟶ K.X n := (mappingCocone.fst f).f n
  let q : T ⟶ L.X (n - 1) := (mappingCocone.snd f).v n (n - 1) (by omega)
  let l : K.X n ⟶ T := (mappingCocone.inl f).v n n (add_zero n)
  let r : L.X (n - 1) ⟶ T := (mappingCocone.inr f).1.v (n - 1) n (by omega)
  have ht : p ≫ l + q ≫ r = 𝟙 T := mappingCocone.id_X f n (n - 1) (by omega)
  have decompose (w : X ⟶ T) : w = (w ≫ p) ≫ l + (w ≫ q) ≫ r := by
    calc
      w = w ≫ 𝟙 T := (Category.comp_id w).symm
      _ = w ≫ (p ≫ l + q ≫ r) := congrArg (fun z : T ⟶ T => w ≫ z) ht.symm
      _ = w ≫ p ≫ l + w ≫ q ≫ r := Preadditive.comp_add X T T w (p ≫ l) (q ≫ r)
      _ = (w ≫ p) ≫ l + (w ≫ q) ≫ r := by
        rw [Category.assoc w p l, Category.assoc w q r]
  exact (decompose u).trans
    ((congrArg (fun g : X ⟶ K.X n => g ≫ l + (u ≫ q) ≫ r) hf).trans
      ((congrArg (fun g : X ⟶ L.X (n - 1) => (v ≫ p) ≫ l + g ≫ r) hs).trans
        (decompose v).symm))

/-- The two actual band projections give an explicit inverse in every cone degree. -/
def twoColumnMappingCoconeXIso (n : ℤ) :
    (twoColumnBand f).X n ≅ (mappingCocone f).X n := by
  let B := K.X n ⊞ L.X (n - 1)
  let T := (mappingCocone f).X n
  let a : B ⟶ T := (twoColumnToMappingCocone f).f n
  let p : T ⟶ K.X n := (mappingCocone.fst f).f n
  let q : T ⟶ L.X (n - 1) := (mappingCocone.snd f).v n (n - 1) (by omega)
  let s : ℤ := n.negOnePow
  let left : B ⟶ K.X n := biprod.fst
  let right : B ⟶ L.X (n - 1) := biprod.snd
  let b : T ⟶ B := biprod.lift p (s • q)
  have hp : a ≫ p = left := by
    have h := congrArg (fun k : twoColumnBand f ⟶ K => k.f n) (twoColumnToMappingCocone_fst f)
    change a ≫ p = left at h
    exact h
  have signedRight : (twoColumnSignedSnd f).v n (n - 1) (by omega) = s • right := by
    rfl
  have hq : a ≫ q = s • right :=
    (twoColumnToMappingCocone_snd f n (n - 1) (by omega)).trans signedRight
  have bp : b ≫ left = p := biprod.lift_fst p (s • q)
  have bq : b ≫ right = s • q := biprod.lift_snd p (s • q)
  have hsign : s * s = 1 := Int.units_coe_mul_self n.negOnePow
  have signTwice {U V : C} (g : U ⟶ V) : s • (s • g) = g := by
    rw [smul_smul, hsign, one_smul]
  have aq : a ≫ (s • q) = right :=
    (Preadditive.comp_zsmul a q s).trans
      ((congrArg (fun g : B ⟶ L.X (n - 1) => s • g) hq).trans (signTwice right))
  have br : b ≫ (s • right) = q :=
    (Preadditive.comp_zsmul b right s).trans
      ((congrArg (fun g : T ⟶ L.X (n - 1) => s • g) bq).trans (signTwice q))
  refine ⟨a, b, ?_, ?_⟩
  · change a ≫ b = 𝟙 B
    apply biprod.hom_ext
    · change (a ≫ b) ≫ left = 𝟙 B ≫ left
      exact (Category.assoc a b left).trans
        ((congrArg (fun g : T ⟶ K.X n => a ≫ g) bp).trans (hp.trans (Category.id_comp left).symm))
    · change (a ≫ b) ≫ right = 𝟙 B ≫ right
      exact (Category.assoc a b right).trans
        ((congrArg (fun g : T ⟶ L.X (n - 1) => a ≫ g) bq).trans
          (aq.trans (Category.id_comp right).symm))
  · apply mappingCoconeTerm_hom_ext f n
    · change (b ≫ a) ≫ p = 𝟙 T ≫ p
      exact (Category.assoc b a p).trans
        ((congrArg (fun g : B ⟶ K.X n => b ≫ g) hp).trans (bp.trans (Category.id_comp p).symm))
    · change (b ≫ a) ≫ q = 𝟙 T ≫ q
      exact (Category.assoc b a q).trans
        ((congrArg (fun g : B ⟶ L.X (n - 1) => b ≫ g) hq).trans
          (br.trans (Category.id_comp q).symm))

/-- The explicit two-column cochain matrix is the native cone shifted by minus one. -/
def twoColumnMappingCoconeIso : twoColumnBand f ≅ mappingCocone f :=
  HomologicalComplex.Hom.isoOfComponents (twoColumnMappingCoconeXIso f)
    (fun i j hij => (twoColumnToMappingCocone f).comm' i j hij)

/-- The cone comparison has the original native lifting map as its forward morphism. -/
theorem twoColumnMappingCoconeIso_hom :
    (twoColumnMappingCoconeIso f).hom = twoColumnToMappingCocone f := rfl

end CochainComplex
