/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Pi
import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexHomology
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Tactic

/-! # The simplex with its vertices identified

Only degree zero is collapsed. The three sides of the triangular parachute are
three different loops; their alternating sum, not the individual loops, bounds.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Function
open scoped Simplicial

namespace VertexParachute

private def rel (n : ℕ) (d : SemiSimplexCategory) : Setoid (d ⟶ ⦋n⦌ₛ) where
  r a b := d.len = 0 ∨ a = b
  iseqv := ⟨fun _ ↦ Or.inr rfl, fun h ↦ h.imp id Eq.symm, fun h h' ↦ by aesop⟩

private lemma pre {d e : SemiSimplexCategory} (f : e ⟶ d) {n : ℕ} {a b : d ⟶ ⦋n⦌ₛ}
    (h : (rel n d).r a b) : (rel n e).r (f ≫ a) (f ≫ b) := by
  obtain h | rfl := h
  · have le := SimplexCategory.len_le_of_mono (SemiSimplexCategory.toSimplexCategory.map f)
    exact Or.inl (Nat.eq_zero_of_le_zero (le.trans_eq h))
  · exact Or.inr rfl

/- The degreewise quotient has functorial face maps because injections into a vertex
   can only come from another vertex. -/
def simplex (n : ℕ) : SemiSimplicialObject (Type 0) where
  obj d := Quotient (rel n d.unop)
  map f := ↾(Quotient.map (fun a ↦ f.unop ≫ a) (fun _ _ ↦ pre f.unop))
  map_id d := by
    ext q; induction q using Quotient.ind with
    | _ a => exact congrArg Quotient.mk'' (Category.id_comp a)
  map_comp f g := by
    ext q; induction q using Quotient.ind with
    | _ a => exact congrArg Quotient.mk'' (Category.assoc ..)

def project (n : ℕ) : yoneda.obj ⦋n⦌ₛ ⟶ simplex n where
  app _ := ↾(Quotient.mk _)

theorem project_onto (n : ℕ) (d : SemiSimplexCategoryᵒᵖ) : Surjective ((project n).app d) :=
  Quotient.mk_surjective

/-- **The simplex quotient identifies vertices and nothing in positive degree.**
Two ordered faces of the same dimension have the same image exactly when they are
identical or their dimension is zero. In particular the three sides of the triangle
remain distinct even though each starts and ends at the same vertex.

Source: The triangular quotient is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131. The general simplex quotient is derived here. -/
theorem project_eq_iff {n : ℕ} {d : SemiSimplexCategoryᵒᵖ} (a b : d.unop ⟶ ⦋n⦌ₛ) :
    (project n).app d a = (project n).app d b ↔ d.unop.len = 0 ∨ a = b := Quotient.eq

/-- **Maps out of the simplex with its vertices identified.** A semisimplicial map
from the ordered simplex factors uniquely through the quotient exactly when all
its vertices have the same image. There are no further restrictions on the map.

Source: Derived here from the construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131. -/
theorem desc_iff (n : ℕ) {Y : SemiSimplicialObject (Type 0)} (p : yoneda.obj ⦋n⦌ₛ ⟶ Y) :
    (∃! q : simplex n ⟶ Y, project n ≫ q = p) ↔
      ∀ (a b : ⦋0⦌ₛ ⟶ ⦋n⦌ₛ), p.app (op ⦋0⦌ₛ) a = p.app (op ⦋0⦌ₛ) b := by
  constructor
  · rintro ⟨q, rfl, _⟩ a b; exact congrArg (q.app _) ((project_eq_iff a b).mpr (Or.inl rfl))
  · intro hp
    have respect (d : SemiSimplexCategoryᵒᵖ) {a b : d.unop ⟶ ⦋n⦌ₛ} (h : (rel n d.unop).r a b) :
        p.app d a = p.app d b := by
      obtain h | rfl := h
      · obtain e : d = op ⦋0⦌ₛ := congrArg op (SemiSimplexCategory.ext h); subst d; exact hp _ _
      · rfl
    let q : simplex n ⟶ Y := {
      app d := ↾(Quotient.lift (p.app d) (fun _ _ ↦ respect d))
      naturality := by
        intro d e f; apply ConcreteCategory.hom_ext; intro x
        induction x using Quotient.ind with
        | _ a =>
          change p.app e (f.unop ≫ a) = Y.map f (p.app d a)
          have eq := p.naturality f
          exact congrArg (fun m : (yoneda.obj ⦋n⦌ₛ).obj d ⟶ Y.obj e ↦ m a) eq }
    refine ⟨q, ?_, ?_⟩
    · ext d a; rfl
    · intro l hl; ext d x; obtain ⟨a, rfl⟩ := project_onto n d x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl d) a

variable {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C] (R : C)

abbrev chains (n : ℕ) : ChainComplex C ℕ :=
  (semiSimplicialAlternatingFaceMapComplex C).obj (simplex n ⋙ sigmaConst.obj R)

private abbrev F (n k : ℕ) := ⦋k⦌ₛ ⟶ ⦋n⦌ₛ

def face {n k : ℕ} (a : ⦋k⦌ₛ ⟶ ⦋n⦌ₛ) : R ⟶ (chains R n).X k :=
  Sigma.ι (fun _ : (simplex n) _⦋k⦌ₛ ↦ R) ((project n).app _ a)

private lemma extFaces {n k : ℕ} {T : C} {f g : (chains R n).X k ⟶ T}
    (h : ∀ a : F n k, face R a ≫ f = face R a ≫ g) : f = g := by
  apply Sigma.hom_ext; intro x; obtain ⟨a, rfl⟩ := project_onto n _ x; exact h a

private lemma boundary {n k : ℕ} (a : F n (k + 1)) : face R a ≫ (chains R n).d (k + 1) k =
    ∑ j : Fin (k + 2), (-1 : ℤ) ^ j.val • face R (SemiSimplexCategory.δ j ≫ a) := by
  rw [semiSimplicialAlternatingFaceMapComplex_obj_d]
  simp only [SemiSimplicialAlternatingFaceMapComplex.objD, Preadditive.comp_sum,
    Preadditive.comp_zsmul]
  apply Finset.sum_congr rfl; intro j _; congr 1
  change Sigma.ι _ _ ≫ Sigma.map' (f := fun _ : (simplex n) _⦋k⦌ₛ ↦ R) _ _ = _
  rw [Sigma.ι_comp_map']; exact Category.id_comp _

private lemma vertex_eq {n : ℕ} (a b : F n 0) : face R a = face R b :=
  congrArg (Sigma.ι (fun _ : (simplex n) _⦋0⦌ₛ ↦ R)) ((project_eq_iff a b).mpr (Or.inl rfl))

theorem edge_boundary (n : ℕ) : (chains R n).d 1 0 = 0 := by
  apply extFaces R; intro a; rw [boundary, Fin.sum_univ_two]
  simp [vertex_eq R (SemiSimplexCategory.δ 0 ≫ a) (SemiSimplexCategory.δ 1 ≫ a)]

private def linearize {n k : ℕ} (hk : 0 < k) {T : C} (f : F n k → (R ⟶ T)) :
    (chains R n).X k ⟶ T := Sigma.desc (Quotient.lift f (fun _ _ h ↦
      congrArg f (h.resolve_left (Nat.ne_of_gt hk))))

@[reassoc] private lemma face_linearize {n k : ℕ} (hk : 0 < k) {T : C} (f : F n k → (R ⟶ T))
    (a : F n k) : face R a ≫ linearize R hk f = f a := Sigma.ι_comp_desc ..

private abbrev N (n : ℕ) := (Δ[n] : SSet.{0}).normalizedChainComplex R
private abbrev nd {n k : ℕ} : F n k ≃ (Δ[n] : SSet.{0}).nonDegenerate k :=
  SemiSimplexCategory.homEquiv.trans SSet.stdSimplex.nonDegenerateEquiv.symm
private abbrev native {n k : ℕ} (a : F n k) :=
  (Δ[n] : SSet.{0}).ιNormalizedChainComplex (R := R) (nd a).val

private def back (n k : ℕ) : (N R n).X k ⟶ (chains R n).X k :=
  ((Δ[n] : SSet.{0}).isColimitCofanNormalizedChainComplex R k).desc
    (Cofan.mk _ fun a ↦ face R (nd.symm a))

private lemma back_face {n k : ℕ} (a : F n k) : native R a ≫ back R n k = face R a := by
  have h := ((Δ[n] : SSet.{0}).isColimitCofanNormalizedChainComplex R k).fac
    (Cofan.mk _ fun a ↦ face R (nd.symm a)) ⟨nd a⟩
  change native R a ≫ back R n k = face R (nd.symm (nd a)) at h
  simpa only [Equiv.symm_apply_apply] using h

private def positiveIso (n k : ℕ) (h : 0 < k) : (chains R n).X k ≅ (N R n).X k where
  hom := linearize R h (native R)
  inv := back R n k
  hom_inv_id := by
    apply extFaces R; intro a; rw [face_linearize_assoc, back_face, Category.comp_id]
  inv_hom_id := by
    apply SSet.normalizedChainComplex_hom_ext; intro x hx
    obtain ⟨a, eq⟩ := (nd (n := n) (k := k)).surjective ⟨x, hx⟩
    have e : (nd a).val = x := congrArg Subtype.val eq
    rw [← e]; change native R a ≫ back R n k ≫ _ = _
    rw [← Category.assoc, back_face, face_linearize, Category.comp_id]

private lemma commute {n k : ℕ} (hk : 0 < k) :
    (positiveIso R n (k + 1) (by omega)).hom ≫ (N R n).d (k + 1) k =
      (chains R n).d (k + 1) k ≫ (positiveIso R n k hk).hom := by
  apply extFaces R; intro a
  change face R a ≫ linearize R (Nat.succ_pos k) (native R) ≫ _ =
    face R a ≫ _ ≫ linearize R hk (native R)
  rw [face_linearize_assoc, ← Category.assoc, boundary, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, face_linearize]
  exact SSet.ιNormalizedChainComplex_d (X := (Δ[n] : SSet.{0})) (R := R) (nd a).val

/-- **No higher homology survives identifying only the vertices of a simplex.**
For an ordered $n$-simplex with all its vertices identified, every homology group in
degree at least two vanishes. Its positive-dimensional cells are unchanged and all
the adjacent groups relevant to exactness in these degrees are the ordinary normalized
simplex chains.

Source: Derived here from the triangle problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131; the alternating boundary is on pp. 104–105.
The general dimension and abelian coefficient object are derived here. -/
theorem higher (n k : ℕ) : IsZero ((chains R n).homology (k + 2)) := by
  let L := chains R n
  let M := N R n
  have exactM : M.ExactAt (k + 2) := by
    change ((Δ[n] : SSet.{0}).normalizedChainComplex R).ExactAt (k + 2)
    rw [← exactAt_iff_of_quasiIsoAt ((Δ[n] : SSet.{0}).toNormalizedChainComplex R)]
    exact ((Δ[n] : SSet.{0}).chainComplex R).exactAt_iff_isZero_homology _ |>.mpr
      (SSet.stdSimplex.isZero_homology_succ R n (k + 1))
  let e : L.sc' (k + 3) (k + 2) (k + 1) ≅ M.sc' (k + 3) (k + 2) (k + 1) :=
    ShortComplex.isoMk (positiveIso R n _ (by omega)) (positiveIso R n _ (by omega))
      (positiveIso R n _ (by omega)) (commute R (by omega)) (commute R (by omega))
  exact HomologicalComplex.ExactAt.isZero_homology <|
    (L.exactAt_iff' (k + 3) (k + 2) (k + 1) (by simp) (by simp)).mpr <|
    (ShortComplex.exact_iff_of_iso e).mpr
      ((M.exactAt_iff' (k + 3) (k + 2) (k + 1) (by simp) (by simp)).mp exactM)

variable {n : ℕ}

def edge {a b : Fin (n + 1)} (h : a < b) : ⦋1⦌ₛ ⟶ ⦋n⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono ![a, b]
    (Fin.strictMono_iff_lt_succ.mpr (fun j ↦ by fin_cases j; exact h)))

theorem edge_vertices {a b : Fin (n + 1)} (h : a < b) :
    SemiSimplexCategory.homEquiv (edge h) 0 = a ∧ SemiSimplexCategory.homEquiv (edge h) 1 = b :=
  ⟨rfl, rfl⟩

private def tri {a b c : Fin (n + 1)} (h : a < b) (h' : b < c) : F n 2 :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono ![a, b, c]
    (Fin.strictMono_iff_lt_succ.mpr (fun j ↦ by fin_cases j <;> assumption)))

private lemma edge_eta (s : F n 1) : edge ((SemiSimplexCategory.homEquiv s).strictMono
    (show (0 : Fin 2) < 1 by decide)) = s := by
  apply SemiSimplexCategory.hom_ext; ext j; fin_cases j <;> rfl

private lemma tri_boundary {a b c : Fin (n + 1)} (h : a < b) (h' : b < c) :
    face R (tri h h') ≫ (chains R n).d 2 1 = face R (edge h') - face R (edge (h.trans h')) +
      face R (edge h) := by
  have f0 : SemiSimplexCategory.δ 0 ≫ tri h h' = edge h' := by
    apply SemiSimplexCategory.hom_ext; ext j; fin_cases j <;> rfl
  have f1 : SemiSimplexCategory.δ 1 ≫ tri h h' = edge (h.trans h') := by
    apply SemiSimplexCategory.hom_ext; ext j; fin_cases j <;> rfl
  have f2 : SemiSimplexCategory.δ 2 ≫ tri h h' = edge h := by
    apply SemiSimplexCategory.hom_ext; ext j; fin_cases j <;> rfl
  rw [boundary, Fin.sum_univ_three, f0, f1, f2]; simp [sub_eq_add_neg]

private def zeroVertex (n : ℕ) : F n 0 :=
  SemiSimplexCategory.homEquiv.symm (Fin.castLEOrderEmb (show 1 ≤ n + 1 by omega))

private instance uniqueVertex (n : ℕ) : Unique ((simplex n) _⦋0⦌ₛ) :=
  ⟨⟨(project n).app _ (zeroVertex n)⟩, fun c ↦ by
    obtain ⟨a, rfl⟩ := project_onto n _ c; exact (project_eq_iff ..).mpr (Or.inl rfl)⟩

/-- **The common vertex generates zeroth homology of the vertex quotient.**
All vertices become one, and both ends of every edge map to it. For the quotient
of any nonempty ordered simplex, degree-zero homology identifies with the coefficient
object $R$.

Source: Derived here for the triangle computation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131. -/
def zeroCoordinate (n : ℕ) : (chains R n).homology 0 ≅ R := by
  exact (chains R n).isoHomologyι₀ ≪≫
    ((chains R n).pOpcyclesIso 1 0 (by simp) (edge_boundary R n)).symm ≪≫
    coproductUniqueIso (fun _ : (simplex n) _⦋0⦌ₛ ↦ R)

theorem zeroCoordinate_inv (n : ℕ) (a : ⦋0⦌ₛ ⟶ ⦋n⦌ₛ) : (zeroCoordinate R n).inv =
    face R a ≫ (chains R n).pOpcycles 0 ≫ (chains R n).isoHomologyι₀.inv := by
  dsimp only [zeroCoordinate, Iso.trans_inv, Iso.symm_inv, HomologicalComplex.pOpcyclesIso_hom]
  rw [coproductUniqueIso_inv, Category.assoc]
  exact congrArg (fun k ↦ Sigma.ι (fun _ : (simplex n) _⦋0⦌ₛ ↦ R) k ≫
    (chains R n).pOpcycles 0 ≫ (chains R n).isoHomologyι₀.inv)
    ((project_eq_iff (zeroVertex n) a).mpr (Or.inl rfl))

private abbrev V (n : ℕ) := ∐ fun _ : Fin n ↦ R

/- Zero at vertex zero; a separate coproduct inclusion at each of the remaining vertices. -/
@[expose] def mark : Fin (n + 1) → (R ⟶ ∐ fun _ : Fin n ↦ R) :=
  Fin.cases 0 (fun j ↦ Sigma.ι (fun _ : Fin n ↦ R) j)

private abbrev start (s : F n 1) := SemiSimplexCategory.homEquiv s 0
private abbrev stop (s : F n 1) := SemiSimplexCategory.homEquiv s 1
private def diff (n : ℕ) : (chains R n).X 1 ⟶ V R n :=
  linearize R (by decide : 0 < 1) (fun s ↦ mark R (stop s) - mark R (start s))

private lemma diff_kills (n : ℕ) : (chains R n).d 2 1 ≫ diff R n = 0 := by
  apply extFaces R; intro s
  rw [← Category.assoc, boundary, Fin.sum_univ_three]; simp only [Preadditive.add_comp,
    Preadditive.zsmul_comp, diff, face_linearize, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_smul, neg_smul, Preadditive.neg_comp, comp_zero]
  let m (i : Fin 3) := mark R (SemiSimplexCategory.homEquiv s i)
  change (m 2 - m 1) + -(m 2 - m 0) + ((-1 : ℤ) ^ 2) • (m 1 - m 0) = 0
  norm_num

private abbrev oc (n : ℕ) := (chains R n).opcycles 1
private def loopOC {a b : Fin (n + 1)} (h : a < b) : R ⟶ oc R n :=
  face R (edge h) ≫ (chains R n).pOpcycles 1
private def star : Fin (n + 1) → (R ⟶ oc R n) :=
  Fin.cases 0 (fun j ↦ loopOC R (Fin.succ_pos j))

private lemma triangle_relation {a b c : Fin (n + 1)} (h : a < b) (h' : b < c) :
    loopOC R h' - loopOC R (h.trans h') + loopOC R h = 0 := by
  have eq := congrArg (· ≫ (chains R n).pOpcycles 1) (tri_boundary R h h')
  simpa only [Category.assoc, HomologicalComplex.d_pOpcycles, comp_zero,
    Preadditive.add_comp, Preadditive.sub_comp, loopOC] using eq.symm

private lemma difference {a b : Fin (n + 1)} (h : a < b) : loopOC R h = star R b - star R a := by
  cases a using Fin.cases with
  | zero => cases b using Fin.cases with
            | zero => exact (lt_irrefl _ h).elim
            | succ b => change _ = _ - 0; rw [sub_zero]; rfl
  | succ a =>
    cases b using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) h).elim
    | succ b =>
      have e := triangle_relation R (Fin.succ_pos a) h
      change loopOC R h = loopOC R (Fin.succ_pos b) - loopOC R (Fin.succ_pos a)
      abel_nf at e ⊢; grind

private def readOC (n : ℕ) : oc R n ⟶ V R n :=
  (chains R n).descOpcycles (diff R n) 2 (by simp) (diff_kills R n)
private def writeOC (n : ℕ) : V R n ⟶ oc R n :=
  Sigma.desc (fun i ↦ loopOC R (Fin.succ_pos i))

private lemma mark_write (a : Fin (n + 1)) : mark R a ≫ writeOC R n = star R a := by
  cases a using Fin.cases with
  | zero => exact zero_comp
  | succ a => exact Sigma.ι_comp_desc ..

private lemma read_edge {a b : Fin (n + 1)} (h : a < b) :
    loopOC R h ≫ readOC R n = mark R b - mark R a := by
  rw [loopOC, Category.assoc, readOC, HomologicalComplex.p_descOpcycles, diff, face_linearize]; rfl

private def ocIso (n : ℕ) : oc R n ≅ V R n where
  hom := readOC R n
  inv := writeOC R n
  hom_inv_id := by
    rw [← cancel_epi ((chains R n).pOpcycles 1)]; apply extFaces R; intro s
    rw [← edge_eta s]
    simp only [Category.comp_id, ← Category.assoc]
    change (loopOC R _ ≫ readOC R n) ≫ writeOC R n = loopOC R _
    rw [read_edge, Preadditive.sub_comp, mark_write, mark_write, difference]
  inv_hom_id := by
    apply Sigma.hom_ext; intro j; rw [← Category.assoc, writeOC, Sigma.ι_comp_desc, read_edge]
    change mark R j.succ - 0 = _; rw [sub_zero, Category.comp_id]; rfl

private abbrev hIso (n : ℕ) := (chains R n).isoHomologyι 1 0 (by simp) (edge_boundary R n)

/-- **The loops from the first vertex form coordinates for first homology.**
After identifying the vertices of an ordered $n$-simplex, its first homology is
a direct sum of $n$ copies of the coefficient object, one for each vertex other
than the first. Integrally these are $n$ independent infinite cyclic summands.

Source: The triangular case is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131. The general dimension and coefficients are derived here. -/
def firstCoordinate (n : ℕ) : (chains R n).homology 1 ≅ ∐ fun _ : Fin n ↦ R := hIso R n ≪≫ ocIso R n

/- The actual class of the oriented loop in the vertex quotient. -/
def edgeClass {a b : Fin (n + 1)} (h : a < b) : R ⟶ (chains R n).homology 1 :=
  loopOC R h ≫ (hIso R n).inv

/-- **Endpoint differences read the homology class of each oriented edge.**
Write $e_0=0$ and let $e_1,\ldots,e_n$ be the coordinates indexed by the other
vertices. The loop from vertex $a$ to vertex $b>a$ represents $e_b-e_a$, although
both endpoints now map to the same vertex.

Source: Derived here from the alternating boundary on pp. 104–105 for the triangle
problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131. -/
theorem edge_read {a b : Fin (n + 1)} (h : a < b) : edgeClass R h ≫ (firstCoordinate R n).hom =
    mark R b - mark R a := by
  change (_ ≫ (hIso R n).inv) ≫ (hIso R n).hom ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]; exact read_edge R h

/-- **The edge coordinate is computed on the actual cycle class.** Each oriented
edge in the vertex quotient is a loop. Its class is the cycle represented by that
one edge, not just an abstract choice of basis in an isomorphic group.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131, using the description of a cycle class on p. 106. -/
theorem edge_cycle {a b : Fin (n + 1)} (h : a < b) :
    (chains R n).liftCycles (face R (edge h)) 0 (by simp) (by rw [edge_boundary, comp_zero]) ≫
      (chains R n).homologyπ 1 = edgeClass R h := by
  apply (cancel_mono (hIso R n).hom).mp
  change (_ ≫ (chains R n).homologyπ 1) ≫ (chains R n).homologyι 1 = (_ ≫ (hIso R n).inv) ≫ _
  rw [Category.assoc, HomologicalComplex.homology_π_ι, ← Category.assoc,
    HomologicalComplex.liftCycles_i, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl

private abbrev vertices (n : ℕ) := ∐ fun _ : Fin (n + 1) ↦ R

def augmentation (n : ℕ) : (∐ fun _ : Fin (n + 1) ↦ R) ⟶ R := Sigma.desc fun _ ↦ 𝟙 R

private abbrev atom (i : Fin (n + 1)) := Sigma.ι (fun _ : Fin (n + 1) ↦ R) i
private def put (n : ℕ) : V R n ⟶ vertices R n := Sigma.desc fun i ↦ atom R i.succ - atom R 0
private def forgetFirst (n : ℕ) : vertices R n ⟶ V R n := Sigma.desc (mark R)

private lemma mark_put (i : Fin (n + 1)) : mark R i ≫ put R n = atom R i - atom R 0 := by
  cases i using Fin.cases with
  | zero => change 0 ≫ _ = _; rw [zero_comp, sub_self]
  | succ _ => exact Sigma.ι_comp_desc ..

private lemma put_zero (n : ℕ) : put R n ≫ augmentation R n = 0 := by
  apply Sigma.hom_ext; intro j; rw [← Category.assoc, put, Sigma.ι_comp_desc, Preadditive.sub_comp]
  simp [augmentation]

private lemma forget_put (n : ℕ) :
    forgetFirst R n ≫ put R n = 𝟙 _ - augmentation R n ≫ atom R 0 := by
  apply Sigma.hom_ext; intro j
  rw [← Category.assoc, forgetFirst, Sigma.ι_comp_desc, mark_put, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, augmentation, Sigma.ι_comp_desc, Category.id_comp]

private def kernelIso (n : ℕ) : V R n ≅ kernel (augmentation R n) where
  hom := kernel.lift _ (put R n) (put_zero R n)
  inv := kernel.ι _ ≫ forgetFirst R n
  hom_inv_id := by
    rw [← Category.assoc, kernel.lift_ι]; apply Sigma.hom_ext; intro j
    rw [← Category.assoc, put, Sigma.ι_comp_desc, Preadditive.sub_comp, forgetFirst,
      Sigma.ι_comp_desc, Sigma.ι_comp_desc, Category.comp_id]; exact sub_zero _
  inv_hom_id := by
    apply (cancel_mono (kernel.ι (augmentation R n))).mp
    rw [Category.assoc, kernel.lift_ι, Category.id_comp, Category.assoc, forget_put,
      Preadditive.comp_sub, Category.comp_id, ← Category.assoc, kernel.condition, zero_comp,
      sub_zero]

/-- **First homology is the kernel of the vertex-sum map.**
For the vertex quotient of an ordered simplex the degree-one homology identifies
with the kernel of the sum from one copy of $R$ per original vertex to $R$. No
vertex is discarded from this description.

Source: Derived here for the triangle posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131, and the augmentation on p. 110. -/
def chargeIso (n : ℕ) : (chains R n).homology 1 ≅ kernel (augmentation R n) :=
  firstCoordinate R n ≪≫ kernelIso R n

theorem edge_charge {a b : Fin (n + 1)} (h : a < b) :
    edgeClass R h ≫ (chargeIso R n).hom ≫ kernel.ι _ =
      Sigma.ι (fun _ : Fin (n + 1) ↦ R) b - Sigma.ι (fun _ : Fin (n + 1) ↦ R) a := by
  change _ ≫ ((firstCoordinate R n).hom ≫ kernel.lift _ _ _) ≫ _ = _
  rw [Category.assoc, kernel.lift_ι, ← Category.assoc, edge_read, Preadditive.sub_comp,
    mark_put, mark_put]; abel

def map {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : simplex m ⟶ simplex n where
  app _ := ↾(Quotient.map (· ≫ f) (fun _ _ h ↦ h.imp id (congrArg (· ≫ f))))
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext; intro x; induction x using Quotient.ind with
    | _ a => exact congrArg Quotient.mk'' (Category.assoc ..)

def chainMap {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : chains R m ⟶ chains R n :=
  (semiSimplicialAlternatingFaceMapComplex C).map (Functor.whiskerRight (map f) (sigmaConst.obj R))

private lemma face_map {m n k : ℕ} (s : F m k) (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    face R s ≫ (chainMap R f).f k = face R (s ≫ f) := by
  change Sigma.ι _ _ ≫ Sigma.map' (f := fun _ : (simplex n) _⦋k⦌ₛ ↦ R) _ _ = _
  rw [Sigma.ι_comp_map']; exact Category.id_comp _

/-- **Relabeling a simplex sends an edge loop to the relabeled edge loop.**
An increasing injection of ordered vertex sets induces a map on the vertex quotients.
In first homology it sends the oriented class from $a$ to $b$ to the oriented class
from $f(a)$ to $f(b)$, even if the first vertex is not preserved.

Source: Derived here from the face identifications posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131. -/
theorem edge_map {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) {a b : Fin (m + 1)} (h : a < b) :
    edgeClass R h ≫ HomologicalComplex.homologyMap (chainMap R f) 1 =
      edgeClass R ((SemiSimplexCategory.homEquiv f).strictMono h) := by
  have eq : edge h ≫ f = edge ((SemiSimplexCategory.homEquiv f).strictMono h) := by
    apply SemiSimplexCategory.hom_ext; rw [SemiSimplexCategory.homEquiv_comp]
    apply RelEmbedding.ext; intro j; fin_cases j <;> simp [edge]
  apply (cancel_mono (hIso R n).hom).mp
  change (_ ≫ HomologicalComplex.homologyMap _ 1) ≫ (chains R n).homologyι 1 =
    (_ ≫ (hIso R n).inv) ≫ (hIso R n).hom
  rw [Category.assoc, HomologicalComplex.homologyι_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  change (_ ≫ (hIso R m).inv) ≫ (hIso R m).hom ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, loopOC, Category.assoc,
    HomologicalComplex.p_opcyclesMap, ← Category.assoc, face_map, eq]; rfl

theorem coordinate_inv (j : Fin n) : Sigma.ι (fun _ : Fin n ↦ R) j ≫ (firstCoordinate R n).inv =
    edgeClass R (Fin.succ_pos j) := by
  change _ ≫ writeOC R n ≫ _ = _
  rw [← Category.assoc, writeOC, Sigma.ι_comp_desc]; rfl

/-- **Reading loop classes from arbitrary vertex labels.** Label each original vertex
by a homomorphism from $R$ to an object $T$. There is a unique homomorphism from first
homology to $T$ taking the oriented edge from $a$ to $b$ to the label at $b$ minus the
label at $a$. Adding the same homomorphism to every label changes no edge value.

Source: Derived here from the triangle computation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131. -/
theorem vertex_labels {T : C} (u : Fin (n + 1) → (R ⟶ T)) :
    ∃! p : (chains R n).homology 1 ⟶ T, ∀ {a b : Fin (n + 1)} (h : a < b),
      edgeClass R h ≫ p = u b - u a := by
  let v : V R n ⟶ T := Sigma.desc fun j ↦ u j.succ - u 0
  have eval (a : Fin (n + 1)) : mark R a ≫ v = u a - u 0 := by
    cases a using Fin.cases with
    | zero => change 0 ≫ v = _; simp
    | succ j => exact Sigma.ι_comp_desc ..
  refine ⟨(firstCoordinate R n).hom ≫ v, ?_, ?_⟩
  · intro a b h; rw [← Category.assoc, edge_read, Preadditive.sub_comp, eval, eval]; abel
  · intro p hp; apply (cancel_epi (firstCoordinate R n).inv).mp
    rw [Iso.inv_hom_id_assoc]; apply Sigma.hom_ext; intro j
    rw [← Category.assoc, coordinate_inv, hp]
    exact (Sigma.ι_comp_desc (f := fun _ : Fin n ↦ R) (fun j ↦ u j.succ - u 0) j).symm

section Integers

private abbrev Z := ModuleCat.of ℤ ℤ
private def freeIso (n : ℕ) : V Z n ≅ ModuleCat.of ℤ (Fin n →₀ ℤ) :=
  IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct (fun _ : Fin n ↦ Z))
    (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (Fin n))
private lemma free_on (j : Fin n) : (freeIso n).hom (Sigma.ι (fun _ : Fin n ↦ Z) j 1) =
    Finsupp.single j 1 := by
  let l := coproductIsCoproduct (fun _ : Fin n ↦ Z)
  let r := ModuleCat.finsuppCoconeIsColimit ℤ ℤ (Fin n)
  exact DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (l.comp_coconePointUniqueUpToIso_hom r ⟨j⟩)) (1 : ℤ)

def integral (n : ℕ) : ↑((chains (ModuleCat.of ℤ ℤ) n).homology 1) ≃ₗ[ℤ] (Fin n → ℤ) :=
  ((firstCoordinate Z n ≪≫ freeIso n).toLinearEquiv).trans (Finsupp.linearEquivFunOnFinite ..)

private lemma mark_int (a : Fin (n + 1)) :
    (freeIso n).hom (mark Z a 1) = Fin.cases 0 (fun j ↦ Finsupp.single j 1) a := by
  cases a using Fin.cases with
  | zero => change (freeIso n).hom 0 = 0; exact map_zero _
  | succ j => exact free_on _

theorem integral_edge {a b : Fin (n + 1)} (h : a < b) :
    integral n (edgeClass (ModuleCat.of ℤ ℤ) h 1) =
      (Fin.cases (motive := fun _ ↦ Fin n → ℤ) 0 (fun j ↦ Pi.single j (1 : ℤ)) b) -
        (Fin.cases (motive := fun _ ↦ Fin n → ℤ) 0 (fun j ↦ Pi.single j 1) a) := by
  let E := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)
  have e := ConcreteCategory.congr_hom (edge_read Z h) (1 : ℤ)
  change (firstCoordinate Z n).hom (edgeClass Z h 1) = mark Z b 1 - mark Z a 1 at e
  change E ((freeIso n).hom ((firstCoordinate Z n).hom (edgeClass Z h 1))) = _
  rw [e, map_sub, mark_int, mark_int, map_sub]
  have ev (i : Fin (n + 1)) : E (Fin.cases 0 (fun j ↦ Finsupp.single j 1) i) =
      Fin.cases (motive := fun _ ↦ Fin n → ℤ) 0 (fun j ↦ Pi.single j 1) i := by
    cases i using Fin.cases with
    | zero => exact map_zero _
    | succ j => exact Finsupp.linearEquivFunOnFinite_single ..
  rw [ev, ev]

/-- **Integral homology of the triangular parachute.** Identifying the three vertices
of an ordered triangle gives $H_0=\mathbb Z$, $H_1=\mathbb Z^2$, and zero homology
in every degree at least two. For the basis of oriented loops $01$ and $02$, the three
edges $01$, $02$, and $12$ have coordinates $(1,0)$, $(0,1)$, and $(-1,1)$.

Source: The homology computation is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 4, p. 131. The marked coordinates are derived here from the
alternating boundary convention on pp. 104–105. -/
theorem triangle :
    let K := chains (ModuleCat.of ℤ ℤ) 2
    Nonempty (K.homology 0 ≅ ModuleCat.of ℤ ℤ) ∧ (∀ k : ℕ, IsZero (K.homology (k + 2))) ∧
      ∃ e : (K.homology 1 : Type) ≃ₗ[ℤ] ℤ × ℤ,
        e (edgeClass (ModuleCat.of ℤ ℤ) (by decide : (0 : Fin 3) < 1) 1) = (1, 0) ∧
        e (edgeClass (ModuleCat.of ℤ ℤ) (by decide : (0 : Fin 3) < 2) 1) = (0, 1) ∧
        e (edgeClass (ModuleCat.of ℤ ℤ) (by decide : (1 : Fin 3) < 2) 1) = (-1, 1) := by
  intro K
  refine ⟨⟨zeroCoordinate Z 2⟩, higher Z 2, (integral 2).trans (LinearEquiv.finTwoArrow ℤ ℤ), ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [integral_edge (by decide : (0 : Fin 3) < 1), integral_edge (by decide : (0 : Fin 3) < 2),
    integral_edge (by decide : (1 : Fin 3) < 2)]
  decide

end Integers
end VertexParachute
