/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberIntegerHomologyNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero multiplication map on integer-chain cofiber homology

The arrow is multiplication by three on an integer complex concentrated in
chain degree zero. Multiplication by two on both sides forms a square. Its
cofiber map acts by two on homology. A preformed target cycle and a reader into
integers modulo three prove that the class and its image are nonzero. A second
class is formed directly in the integer-indexed cofiber before comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.IntegerCofiberMultiplication

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev T : C := ModuleCat.of ℤ (ZMod 3)
private def twice : Z ⟶ Z := (2 : ℤ) • 𝟙 Z
private def threeTimes : Z ⟶ Z := (3 : ℤ) • 𝟙 Z
private def residue : Z ⟶ T :=
  ModuleCat.ofHom ((Int.castAddHom (ZMod 3)).toIntLinearMap)
private abbrev S : ChainComplex C ℕ := (ChainComplex.single₀ C).obj Z
private def f : S ⟶ S := (ChainComplex.single₀ C).map threeTimes
private def vertical : S ⟶ S := (ChainComplex.single₀ C).map twice
private abbrev φ := Arrow.mk f
private abbrev K : ChainComplex C ℕ := homotopyCofiber f

private abbrev hNat : ∀ j : ℕ, ∃ i, (ComplexShape.down ℕ).Rel i j :=
  fun j => ⟨j + 1, rfl⟩

private abbrev hInt : ∀ j : ℤ, ∃ i, (ComplexShape.down ℤ).Rel i j :=
  fun j => ⟨j + 1, rfl⟩

private abbrev e : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ) :=
  ComplexShape.embeddingDownNatToInt

private def square : φ ⟶ φ :=
  Arrow.homMk' vertical vertical (by
    have h : twice ≫ threeTimes = threeTimes ≫ twice := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro n
      change (3 : ℤ) • ((2 : ℤ) • (n : ℤ)) = (2 : ℤ) • ((3 : ℤ) • (n : ℤ))
      simp only [smul_smul, mul_comm]
    let F := ChainComplex.single₀ C
    change F.map twice ≫ F.map threeTimes = F.map threeTimes ≫ F.map twice
    exact (F.map_comp twice threeTimes).symm.trans
      ((congrArg (fun t : Z ⟶ Z => F.map t) h).trans (F.map_comp threeTimes twice)))

private def M : K ⟶ K := (homotopyCofiberFunctor hNat).map square
private def rawTarget₀ : Z ⟶ K.X 0 := homotopyCofiber.inrX f 0
private def rawReader₀ : K.X 0 ⟶ T := homotopyCofiber.sndX f 0 ≫ residue
private abbrev sc₀ : ShortComplex C := K.sc 0

private lemma no_degree_below_zero :
    ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by simp

private lemma degree_zero_differential_zero : K.d 0 0 = 0 :=
  K.shape 0 0 (by simp)

private lemma residue_three_zero : threeTimes ≫ residue = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  change (((3 : ℤ) • (n : ℤ) : ℤ) : ZMod 3) = 0
  have hs : (3 : ℤ) • (n : ℤ) = 3 * (n : ℤ) := zsmul_eq_mul (n : ℤ) 3
  have hc : ((3 * (n : ℤ) : ℤ) : ZMod 3) = ((3 : ℤ) : ZMod 3) * ((n : ℤ) : ZMod 3) :=
    Int.cast_mul 3 (n : ℤ)
  have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
  exact (congrArg (fun t : ℤ => (t : ZMod 3)) hs).trans
    (hc.trans ((congrArg (fun t : ZMod 3 => t * ((n : ℤ) : ZMod 3)) h3).trans (zero_mul _)))

private lemma endpoint_differential_zero : S.d 1 0 = 0 := by
  have h : IsZero (S.X 1) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z 1 (by omega)
  exact h.eq_of_src _ _

private lemma differential_reader_zero : K.d 1 0 ≫ rawReader₀ = 0 := by
  let h10 : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let a := homotopyCofiber.fstX f 1 0 h10
  let b := homotopyCofiber.sndX f 1
  let q := homotopyCofiber.sndX f 0
  have h : K.d 1 0 ≫ q = a ≫ f.f 0 + b ≫ S.d 1 0 :=
    homotopyCofiber.d_sndX f 1 0 h10
  have hf : f.f 0 = threeTimes := ChainComplex.single₀_map_f_zero threeTimes
  have hres : f.f 0 ≫ residue = 0 :=
    (congrArg (fun t : Z ⟶ Z => t ≫ residue) hf).trans residue_three_zero
  have ha : (a ≫ f.f 0) ≫ residue = 0 :=
    (Category.assoc a (f.f 0) residue).trans
      ((congrArg (fun t : S.X 0 ⟶ T => a ≫ t) hres).trans
        (show a ≫ (0 : S.X 0 ⟶ T) = 0 from comp_zero))
  have hd : b ≫ S.d 1 0 = 0 :=
    (congrArg (fun t : S.X 1 ⟶ S.X 0 => b ≫ t) endpoint_differential_zero).trans
      (show b ≫ (0 : S.X 1 ⟶ S.X 0) = 0 from comp_zero)
  have hb : (b ≫ S.d 1 0) ≫ residue = 0 :=
    (congrArg (fun t : K.X 1 ⟶ S.X 0 => t ≫ residue) hd).trans
      (show (0 : K.X 1 ⟶ S.X 0) ≫ residue = 0 from zero_comp)
  change K.d 1 0 ≫ q ≫ residue = 0
  calc
    _ = (K.d 1 0 ≫ q) ≫ residue := (Category.assoc _ _ _).symm
    _ = (a ≫ f.f 0 + b ≫ S.d 1 0) ≫ residue :=
      congrArg (fun t : K.X 1 ⟶ S.X 0 => t ≫ residue) h
    _ = (a ≫ f.f 0) ≫ residue + (b ≫ S.d 1 0) ≫ residue :=
      Preadditive.add_comp (K.X 1) (S.X 0) T (a ≫ f.f 0) (b ≫ S.d 1 0) residue
    _ = 0 + 0 := congrArg₂ (fun x y : K.X 1 ⟶ T => x + y) ha hb
    _ = 0 := zero_add _

private lemma rawTarget_cycle : rawTarget₀ ≫ K.d 0 0 = 0 :=
  (congrArg (fun t : K.X 0 ⟶ K.X 0 => rawTarget₀ ≫ t)
      degree_zero_differential_zero).trans
    (show rawTarget₀ ≫ (0 : K.X 0 ⟶ K.X 0) = 0 from comp_zero)

private lemma next_nat_zero : (ComplexShape.down ℕ).next 0 = 0 :=
  (ComplexShape.down ℕ).next_eq_self 0 no_degree_below_zero

private def rawCycles : Z ⟶ K.cycles 0 :=
  K.liftCycles rawTarget₀ 0 next_nat_zero rawTarget_cycle

private lemma rawCycles_i : rawCycles ≫ K.iCycles 0 = rawTarget₀ :=
  K.liftCycles_i rawTarget₀ 0 next_nat_zero rawTarget_cycle

private def rawClass : Z ⟶ K.homology 0 := rawCycles ≫ K.homologyπ 0

private lemma homologyReader_valid : sc₀.toCycles ≫ (sc₀.iCycles ≫ rawReader₀) = 0 := by
  rw [← Category.assoc, sc₀.toCycles_i]
  change K.d ((ComplexShape.down ℕ).prev 0) 0 ≫ rawReader₀ = 0
  have h : ∀ i : ℕ, i = 1 → K.d i 0 ≫ rawReader₀ = 0 := by
    intro i hi
    subst i
    exact differential_reader_zero
  exact h _ ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))

private def homologyReader : K.homology 0 ⟶ T :=
  sc₀.descHomology (sc₀.iCycles ≫ rawReader₀) homologyReader_valid

private lemma rawClass_reader : rawClass ≫ homologyReader = residue := by
  have hπ : K.homologyπ 0 ≫ homologyReader = K.iCycles 0 ≫ rawReader₀ :=
    sc₀.π_descHomology (sc₀.iCycles ≫ rawReader₀) homologyReader_valid
  calc
    rawClass ≫ homologyReader = rawCycles ≫ (K.homologyπ 0 ≫ homologyReader) :=
      Category.assoc rawCycles (K.homologyπ 0) homologyReader
    _ = rawCycles ≫ (K.iCycles 0 ≫ rawReader₀) :=
      congrArg (fun t : K.cycles 0 ⟶ T => rawCycles ≫ t) hπ
    _ = (rawCycles ≫ K.iCycles 0) ≫ rawReader₀ := (Category.assoc _ _ _).symm
    _ = rawTarget₀ ≫ rawReader₀ := congrArg (fun t : Z ⟶ K.X 0 => t ≫ rawReader₀) rawCycles_i
    _ = residue := by
      change homotopyCofiber.inrX f 0 ≫ homotopyCofiber.sndX f 0 ≫ residue = residue
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun t : Z ⟶ Z => t ≫ residue) (homotopyCofiber.inrX_sndX f 0)).trans
          (Category.id_comp residue))

private lemma rawTarget_map : rawTarget₀ ≫ M.f 0 = twice ≫ rawTarget₀ := by
  have h := homotopyCofiber.inrX_mapArrowHom hNat square 0
  change rawTarget₀ ≫ M.f 0 = twice ≫ rawTarget₀ at h
  exact h

private lemma rawCycles_map : rawCycles ≫ cyclesMap M 0 = twice ≫ rawCycles := by
  apply (cancel_mono (K.iCycles 0)).1
  calc
    (rawCycles ≫ cyclesMap M 0) ≫ K.iCycles 0 =
        rawCycles ≫ (cyclesMap M 0 ≫ K.iCycles 0) := Category.assoc _ _ _
    _ = rawCycles ≫ (K.iCycles 0 ≫ M.f 0) :=
      congrArg (fun t : K.cycles 0 ⟶ K.X 0 => rawCycles ≫ t) (HomologicalComplex.cyclesMap_i M 0)
    _ = (rawCycles ≫ K.iCycles 0) ≫ M.f 0 := (Category.assoc _ _ _).symm
    _ = rawTarget₀ ≫ M.f 0 := congrArg (fun t : Z ⟶ K.X 0 => t ≫ M.f 0) rawCycles_i
    _ = twice ≫ rawTarget₀ := rawTarget_map
    _ = twice ≫ (rawCycles ≫ K.iCycles 0) :=
      congrArg (fun t : Z ⟶ K.X 0 => twice ≫ t) rawCycles_i.symm
    _ = (twice ≫ rawCycles) ≫ K.iCycles 0 := (Category.assoc _ _ _).symm

private lemma rawClass_map : rawClass ≫ homologyMap M 0 = twice ≫ rawClass := by
  calc
    rawClass ≫ homologyMap M 0 =
        (rawCycles ≫ cyclesMap M 0) ≫ K.homologyπ 0 := by
      simp only [rawClass, Category.assoc, HomologicalComplex.homologyπ_naturality]
    _ = twice ≫ rawClass := by
      rw [rawCycles_map]
      simp only [rawClass, Category.assoc]

private lemma rawClass_epi : Epi rawClass := by
  letI : IsIso rawTarget₀ :=
    ⟨⟨homotopyCofiber.sndX f 0, homotopyCofiber.inrX_sndX f 0,
      homotopyCofiber.sndX_inrX f 0 no_degree_below_zero⟩⟩
  letI : IsIso (K.iCycles 0) :=
    K.isIso_iCycles 0 0 next_nat_zero degree_zero_differential_zero
  have heq : rawCycles = rawTarget₀ ≫ inv (K.iCycles 0) := by
    apply (cancel_mono (K.iCycles 0)).1
    have h : (rawTarget₀ ≫ inv (K.iCycles 0)) ≫ K.iCycles 0 = rawTarget₀ :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun t : K.X 0 ⟶ K.X 0 => rawTarget₀ ≫ t)
          (IsIso.inv_hom_id (K.iCycles 0))).trans (Category.comp_id rawTarget₀))
    exact rawCycles_i.trans h.symm
  letI : IsIso rawCycles :=
    heq.symm ▸ (inferInstance : IsIso (rawTarget₀ ≫ inv (K.iCycles 0)))
  dsimp only [rawClass]
  infer_instance

private lemma homologyMap_twice : homologyMap M 0 = (2 : ℤ) • 𝟙 (K.homology 0) := by
  letI := rawClass_epi
  apply (cancel_epi rawClass).1
  rw [rawClass_map]
  simp only [twice, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

private abbrev SI : ChainComplex C ℤ := S.extend e
private abbrev fI : SI ⟶ SI := extendMap f e
private abbrev KI : ChainComplex C ℤ := homotopyCofiber fI
private def squareI : Arrow.mk fI ⟶ Arrow.mk fI := (e.extendFunctor C).mapArrow.map square
private def MI : KI ⟶ KI := (homotopyCofiberFunctor hInt).map squareI
private def sourceInteger₀ : Z ⟶ SI.X 0 := (S.extendXIso e (i := 0) rfl).inv

private lemma source_integer_differential_zero : SI.d 0 (-1) = 0 := by
  have h : IsZero (SI.X (-1)) := S.isZero_extend_X e (-1) (by
    intro n
    change (n : ℤ) ≠ -1
    omega)
  exact h.eq_of_tgt _ _

private lemma sourceInteger_cycle : sourceInteger₀ ≫ SI.d 0 (-1) = 0 :=
  (congrArg (fun t : SI.X 0 ⟶ SI.X (-1) => sourceInteger₀ ≫ t)
    source_integer_differential_zero).trans
    (show sourceInteger₀ ≫ (0 : SI.X 0 ⟶ SI.X (-1)) = 0 from comp_zero)

private lemma next_int_zero : (ComplexShape.down ℤ).next 0 = -1 :=
  (ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel 0 (-1) from rfl)

private def sourceIntegerCycles : Z ⟶ SI.cycles 0 :=
  SI.liftCycles sourceInteger₀ (-1) next_int_zero sourceInteger_cycle

private def rawIntegerCycles : Z ⟶ KI.cycles 0 :=
  sourceIntegerCycles ≫ cyclesMap (homotopyCofiber.inr fI) 0

private def rawIntegerClass : Z ⟶ KI.homology 0 :=
  rawIntegerCycles ≫ KI.homologyπ 0

private lemma rawIntegerCycles_i :
    rawIntegerCycles ≫ KI.iCycles 0 = sourceInteger₀ ≫ homotopyCofiber.inrX fI 0 := by
  let u : SI ⟶ KI := homotopyCofiber.inr fI
  have hc : sourceIntegerCycles ≫ SI.iCycles 0 = sourceInteger₀ :=
    SI.liftCycles_i sourceInteger₀ (-1) next_int_zero sourceInteger_cycle
  change (sourceIntegerCycles ≫ cyclesMap u 0) ≫ KI.iCycles 0 = sourceInteger₀ ≫ u.f 0
  calc
    _ = sourceIntegerCycles ≫ (cyclesMap u 0 ≫ KI.iCycles 0) := Category.assoc _ _ _
    _ = sourceIntegerCycles ≫ (SI.iCycles 0 ≫ u.f 0) :=
      congrArg (fun t : SI.cycles 0 ⟶ KI.X 0 => sourceIntegerCycles ≫ t)
        (HomologicalComplex.cyclesMap_i u 0)
    _ = (sourceIntegerCycles ≫ SI.iCycles 0) ≫ u.f 0 := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun t : Z ⟶ SI.X 0 => t ≫ u.f 0) hc

private abbrev θ := homotopyCofiber.extendIso f e
private abbrev χ := (homotopyCofiber.integerHomologyComparison C 0).app φ

private lemma rawIntegerTarget_compare :
    sourceInteger₀ ≫ homotopyCofiber.inrX fI 0 ≫ θ.hom.f 0 ≫
        (K.extendXIso e (i := 0) rfl).hom = rawTarget₀ := by
  let p := S.extendXIso e (i := 0) (i' := 0) rfl
  let q := K.extendXIso e (i := 0) (i' := 0) rfl
  let a := homotopyCofiber.inrX fI 0
  let b := θ.hom.f (0 : ℤ)
  have h : a ≫ b = (extendMap (homotopyCofiber.inr f) e).f 0 :=
    congrArg (fun t : SI ⟶ K.extend e => t.f (0 : ℤ))
      (homotopyCofiber.inr_extendIso_hom (φ := f) (e := e))
  have hx : (extendMap (homotopyCofiber.inr f) e).f 0 = p.hom ≫ rawTarget₀ ≫ q.inv :=
    HomologicalComplex.extendMap_f (homotopyCofiber.inr f) e (i := 0) (i' := 0) rfl
  change p.inv ≫ a ≫ b ≫ q.hom = rawTarget₀
  have h₁ : p.inv ≫ a ≫ b ≫ q.hom = p.inv ≫ (a ≫ b) ≫ q.hom :=
    congrArg (fun t : SI.X (0 : ℤ) ⟶ K.X (0 : ℕ) => p.inv ≫ t)
      (Category.assoc a b q.hom).symm
  have h₂ : p.inv ≫ (a ≫ b) ≫ q.hom = p.inv ≫ (p.hom ≫ rawTarget₀ ≫ q.inv) ≫ q.hom :=
    congrArg (fun t : SI.X 0 ⟶ (K.extend e).X 0 => p.inv ≫ t ≫ q.hom) (h.trans hx)
  let t : S.X 0 ⟶ K.X 0 := (rawTarget₀ ≫ q.inv) ≫ q.hom
  have h₃ : p.inv ≫ (p.hom ≫ rawTarget₀ ≫ q.inv) ≫ q.hom = p.inv ≫ p.hom ≫ t :=
    congrArg (fun u : SI.X (0 : ℤ) ⟶ K.X (0 : ℕ) => p.inv ≫ u)
      (Category.assoc p.hom (rawTarget₀ ≫ q.inv) q.hom)
  have hs : p.inv ≫ p.hom ≫ t = t :=
    (Category.assoc p.inv p.hom t).symm.trans
      ((congrArg (fun u : S.X 0 ⟶ S.X 0 => u ≫ t) p.inv_hom_id).trans (Category.id_comp t))
  have ht : t = rawTarget₀ :=
    (Category.assoc rawTarget₀ q.inv q.hom).trans
      ((congrArg (fun u : K.X 0 ⟶ K.X 0 => rawTarget₀ ≫ u) q.inv_hom_id).trans
        (Category.comp_id rawTarget₀))
  exact h₁.trans (h₂.trans (h₃.trans (hs.trans ht)))

private lemma rawIntegerCycles_compare :
    rawIntegerCycles ≫ cyclesMap θ.hom 0 ≫ (K.extendCyclesIso e rfl).hom = rawCycles := by
  let v := cyclesMap θ.hom (0 : ℤ)
  let x := (K.extendCyclesIso e (j := 0) (j' := 0) rfl).hom
  let q := (K.extendXIso e (i := 0) (i' := 0) rfl).hom
  let k := K.iCycles 0
  let k' := (K.extend e).iCycles (0 : ℤ)
  have hx : x ≫ k = k' ≫ q := HomologicalComplex.extendCyclesIso_hom_iCycles K e rfl
  have hv : v ≫ k' ≫ q = KI.iCycles 0 ≫ θ.hom.f 0 ≫ q :=
    HomologicalComplex.cyclesMap_i_assoc θ.hom (0 : ℤ) q
  apply (cancel_mono k).1
  change (rawIntegerCycles ≫ v ≫ x) ≫ k = rawCycles ≫ k
  calc
    _ = rawIntegerCycles ≫ (v ≫ x ≫ k) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun t : KI.cycles 0 ⟶ K.X 0 => rawIntegerCycles ≫ t) (Category.assoc v x k))
    _ = rawIntegerCycles ≫ (v ≫ k' ≫ q) :=
      congrArg (fun t : (K.extend e).cycles 0 ⟶ K.X 0 => rawIntegerCycles ≫ v ≫ t) hx
    _ = rawIntegerCycles ≫ (KI.iCycles 0 ≫ θ.hom.f 0 ≫ q) :=
      congrArg (fun t : KI.cycles 0 ⟶ K.X 0 => rawIntegerCycles ≫ t) hv
    _ = (rawIntegerCycles ≫ KI.iCycles 0) ≫ θ.hom.f 0 ≫ q := (Category.assoc _ _ _).symm
    _ = (sourceInteger₀ ≫ homotopyCofiber.inrX fI 0) ≫ θ.hom.f 0 ≫ q :=
      congrArg (fun t : Z ⟶ KI.X 0 => t ≫ θ.hom.f 0 ≫ q) rawIntegerCycles_i
    _ = sourceInteger₀ ≫ homotopyCofiber.inrX fI 0 ≫ θ.hom.f 0 ≫ q := Category.assoc _ _ _
    _ = rawTarget₀ := rawIntegerTarget_compare
    _ = rawCycles ≫ k := rawCycles_i.symm

private lemma rawIntegerClass_compare : rawIntegerClass ≫ χ.hom = rawClass := by
  let x := (K.extendCyclesIso e (j := 0) (j' := 0) rfl).hom
  let y := (K.extendHomologyIso e (j := 0) (j' := 0) rfl).hom
  let v := cyclesMap θ.hom (0 : ℤ)
  let q := K.homologyπ 0
  let q' := (K.extend e).homologyπ (0 : ℤ)
  have hχ : χ.hom = homologyMap θ.hom 0 ≫ y :=
    homotopyCofiber.integerHomologyComparison_hom_app C 0 φ
  have hy : q' ≫ y = x ≫ q := HomologicalComplex.homologyπ_extendHomologyIso_hom K e rfl
  have hπ : KI.homologyπ 0 ≫ homologyMap θ.hom 0 ≫ y = v ≫ q' ≫ y :=
    HomologicalComplex.homologyπ_naturality_assoc θ.hom (0 : ℤ) y
  let c : KI.homology 0 ⟶ K.homology 0 := χ.hom
  let p := KI.homologyπ (0 : ℤ)
  have h₁ : rawIntegerClass ≫ c = rawIntegerCycles ≫ (p ≫ c) :=
    Category.assoc rawIntegerCycles p c
  have h₂ : rawIntegerCycles ≫ (p ≫ c) = rawIntegerCycles ≫ (p ≫ homologyMap θ.hom 0 ≫ y) :=
    congrArg (fun t : KI.homology 0 ⟶ K.homology 0 => rawIntegerCycles ≫ (p ≫ t)) hχ
  have h₃ : rawIntegerCycles ≫ (p ≫ homologyMap θ.hom 0 ≫ y) = rawIntegerCycles ≫ (v ≫ q' ≫ y) :=
    congrArg (fun t : KI.cycles 0 ⟶ K.homology 0 => rawIntegerCycles ≫ t) hπ
  have h₄ : rawIntegerCycles ≫ (v ≫ q' ≫ y) = rawIntegerCycles ≫ (v ≫ x ≫ q) :=
    congrArg (fun t : (K.extend e).cycles 0 ⟶ K.homology 0 => rawIntegerCycles ≫ (v ≫ t)) hy
  have h₅ : (rawIntegerCycles ≫ v ≫ x) ≫ q = rawIntegerCycles ≫ (v ≫ x ≫ q) :=
    (Category.assoc rawIntegerCycles (v ≫ x) q).trans
      (congrArg (fun t : KI.cycles 0 ⟶ K.homology 0 => rawIntegerCycles ≫ t)
        (Category.assoc v x q))
  have h₆ : (rawIntegerCycles ≫ v ≫ x) ≫ q = rawClass :=
    congrArg (fun t : Z ⟶ K.cycles 0 => t ≫ q) rawIntegerCycles_compare
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.symm.trans h₆))))

private lemma integer_map_naturality : homologyMap MI 0 ≫ χ.hom = χ.hom ≫ homologyMap M 0 := by
  have h := homotopyCofiber.integerHomologyComparison_naturality C 0 square
  change homologyMap MI 0 ≫ χ.hom = χ.hom ≫ homologyMap M 0 at h
  exact h

private lemma integer_homologyMap_twice :
    homologyMap MI 0 = (2 : ℤ) • 𝟙 (KI.homology 0) := by
  let c : KI.homology 0 ⟶ K.homology 0 := χ.hom
  letI : Mono c := (inferInstance : Mono χ.hom)
  apply (cancel_mono c).1
  have hr : c ≫ ((2 : ℤ) • 𝟙 (K.homology 0)) = (2 : ℤ) • c :=
    (Preadditive.comp_zsmul c (𝟙 _) 2).trans
      (congrArg (fun t : KI.homology 0 ⟶ K.homology 0 => (2 : ℤ) • t) (Category.comp_id c))
  have hl : ((2 : ℤ) • 𝟙 (KI.homology 0)) ≫ c = (2 : ℤ) • c :=
    (Preadditive.zsmul_comp (𝟙 _) c 2).trans
      (congrArg (fun t : KI.homology 0 ⟶ K.homology 0 => (2 : ℤ) • t) (Category.id_comp c))
  have h₂ := congrArg (fun t : K.homology 0 ⟶ K.homology 0 => c ≫ t) homologyMap_twice
  exact integer_map_naturality.trans (h₂.trans (hr.trans hl.symm))

private lemma rawClass_map_reader : rawClass ≫ homologyMap M 0 ≫ homologyReader = twice ≫ residue := by
  rw [← Category.assoc, rawClass_map, Category.assoc, rawClass_reader]

private lemma rawIntegerClass_map_reader :
    rawIntegerClass ≫ homologyMap MI 0 ≫ χ.hom ≫ homologyReader = twice ≫ residue := by
  have h : homologyMap MI 0 ≫ χ.hom ≫ homologyReader =
      χ.hom ≫ homologyMap M 0 ≫ homologyReader :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t : KI.homology 0 ⟶ K.homology 0 => t ≫ homologyReader)
        integer_map_naturality).trans (Category.assoc _ _ _))
  calc
    _ = rawIntegerClass ≫ χ.hom ≫ homologyMap M 0 ≫ homologyReader :=
      congrArg (fun t : KI.homology 0 ⟶ T => rawIntegerClass ≫ t) h
    _ = (rawIntegerClass ≫ χ.hom) ≫ homologyMap M 0 ≫ homologyReader :=
      (Category.assoc _ _ _).symm
    _ = rawClass ≫ homologyMap M 0 ≫ homologyReader :=
      congrArg (fun t : Z ⟶ K.homology 0 => t ≫ homologyMap M 0 ≫ homologyReader)
        rawIntegerClass_compare
    _ = _ := rawClass_map_reader

private lemma nonzero_of_read {X : C} (f : Z ⟶ X) (reader : X ⟶ T) {z : ZMod 3}
    (hz : z ≠ 0) (hRead : (f ≫ reader).hom (1 : ℤ) = z) : f.hom (1 : ℤ) ≠ 0 := by
  intro h
  have hZero : reader.hom (f.hom (1 : ℤ)) = 0 :=
    (congrArg (fun x : X => reader.hom x) h).trans (map_zero reader.hom)
  change reader.hom (f.hom (1 : ℤ)) = z at hRead
  exact hz (hRead.symm.trans hZero)

example : (f.f 0).hom (1 : ℤ) = (3 : ℤ) := by
  have h : f.f 0 = threeTimes := ChainComplex.single₀_map_f_zero threeTimes
  exact (congrArg (fun t : Z ⟶ Z => t.hom (1 : ℤ)) h).trans (by rfl)

example : (square.right.f 0).hom (1 : ℤ) = (2 : ℤ) := by
  have h : square.right.f 0 = twice := ChainComplex.single₀_map_f_zero twice
  exact (congrArg (fun t : Z ⟶ Z => t.hom (1 : ℤ)) h).trans (by rfl)

example : (homotopyCofiber.inlX f 0 1 (by simp) ≫ K.d 1 0 ≫
    homotopyCofiber.sndX f 0).hom (1 : ℤ) = (3 : ℤ) := by
  let h10 : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let p : Z ⟶ K.X 1 := homotopyCofiber.inlX f 0 1 h10
  let q := homotopyCofiber.sndX f 0
  have h : p ≫ K.d 1 0 = f.f 0 ≫ rawTarget₀ :=
    homotopyCofiber.inlX_d' f 1 0 h10 no_degree_below_zero
  have h₁ : p ≫ K.d 1 0 ≫ q = (p ≫ K.d 1 0) ≫ q :=
    (Category.assoc p (K.d 1 0) q).symm
  have h₂ : (p ≫ K.d 1 0) ≫ q = (f.f 0 ≫ rawTarget₀) ≫ q :=
    congrArg (fun t : Z ⟶ K.X 0 => t ≫ q) h
  have h₃ : (f.f 0 ≫ rawTarget₀) ≫ q = f.f 0 ≫ (rawTarget₀ ≫ q) :=
    Category.assoc (f.f 0) rawTarget₀ q
  have h₄ : f.f 0 ≫ (rawTarget₀ ≫ q) = f.f 0 :=
    (congrArg (fun t : Z ⟶ Z => f.f 0 ≫ t) (homotopyCofiber.inrX_sndX f 0)).trans
      (Category.comp_id (f.f 0))
  have hf : f.f 0 = threeTimes := ChainComplex.single₀_map_f_zero threeTimes
  have hval : p ≫ K.d 1 0 ≫ q = threeTimes :=
    h₁.trans (h₂.trans (h₃.trans (h₄.trans hf)))
  exact (congrArg (fun t : Z ⟶ Z => t.hom (1 : ℤ)) hval).trans (by rfl)

example : homologyReader.hom (rawClass.hom 1) = (1 : ZMod 3) :=
  congrArg (fun a => a.hom 1) rawClass_reader

example : rawClass.hom 1 ≠ 0 :=
  nonzero_of_read rawClass homologyReader (by decide : (1 : ZMod 3) ≠ 0)
    (congrArg (fun t : Z ⟶ T => t.hom (1 : ℤ)) rawClass_reader)

example : homologyMap M 0 = (2 : ℤ) • 𝟙 (K.homology 0) := homologyMap_twice

example : (rawClass ≫ homologyMap M 0 ≫ homologyReader).hom 1 = (2 : ZMod 3) :=
  congrArg (fun a => a.hom 1) rawClass_map_reader

example : (rawClass ≫ homologyMap M 0).hom 1 ≠ 0 := by
  have hRead : (rawClass ≫ homologyMap M 0) ≫ homologyReader = twice ≫ residue :=
    (Category.assoc _ _ _).trans rawClass_map_reader
  exact nonzero_of_read (rawClass ≫ homologyMap M 0) homologyReader (by decide : (2 : ZMod 3) ≠ 0)
    (congrArg (fun t : Z ⟶ T => t.hom (1 : ℤ)) hRead)

example : rawIntegerClass ≫ χ.hom = rawClass := rawIntegerClass_compare

example : homologyMap MI 0 = (2 : ℤ) • 𝟙 (KI.homology 0) := integer_homologyMap_twice

example : (rawIntegerClass ≫ homologyMap MI 0 ≫ χ.hom ≫ homologyReader).hom 1 =
    (2 : ZMod 3) := congrArg (fun a => a.hom 1) rawIntegerClass_map_reader

example : (rawIntegerClass ≫ homologyMap MI 0).hom 1 ≠ 0 := by
  let read : KI.homology 0 ⟶ T := χ.hom ≫ homologyReader
  have hRead : (rawIntegerClass ≫ homologyMap MI 0) ≫ read = twice ≫ residue :=
    (Category.assoc _ _ _).trans rawIntegerClass_map_reader
  exact nonzero_of_read (rawIntegerClass ≫ homologyMap MI 0) read (by decide : (2 : ZMod 3) ≠ 0)
    (congrArg (fun t : Z ⟶ T => t.hom (1 : ℤ)) hRead)

example :
    homologyMap ((homotopyCofiberFunctor hNat).map (square ≫ square)) 0 =
      (4 : ℤ) • 𝟙 (K.homology 0) := by
  rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
  change homologyMap M 0 ≫ homologyMap M 0 = _
  rw [homologyMap_twice, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  simp only [Category.id_comp, smul_smul]
  norm_num

end MathlibExtTest.IntegerCofiberMultiplication
