/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.SuccPred.Fin
public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

/-! # Homology of the ordered triangle doubling construction

There are no degeneracies. Two short sides of every triangle agree; only its long
side changes the triangle index. This gives powers of two, not a zero differential.
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite Function
open scoped Simplicial
namespace DyadicTriangles

@[expose] def Cells (n : ℕ) : ℕ → Type
  | 0 => Unit
  | 1 | 2 => Fin (n + 1)
  | _ + 3 => Empty

abbrev previous {n : ℕ} (j : Fin (n + 1)) : Fin (n + 1) := Order.pred j

@[expose] def pull (n : ℕ) : {k l : ℕ} → (Fin (k + 1) ↪o Fin (l + 1)) → Cells n l → Cells n k
  | 0, _, _ => fun _ ↦ ()
  | 1, 1, _ | 2, 2, _ => id
  | 1, 2, f => fun j ↦ if f 0 = 0 ∧ f 1 = 2 then previous j else j
  | k + 1, 0, f | k + 2, 1, f | k + 3, 2, f => False.elim (by
    have h := Fintype.card_le_of_injective _ f.injective; simp at h)
  | _ + 1, _ + 3, _ => Empty.elim

private lemma pull_id (n k : ℕ) (x : Cells n k) : pull n (.refl _) x = x := by
  rcases k with _ | _ | _ | k <;> first | rfl | exact x.elim

private lemma pull_comp (n : ℕ) {k l m : ℕ} (f : Fin (k + 1) ↪o Fin (l + 1))
    (g : Fin (l + 1) ↪o Fin (m + 1)) (x : Cells n m) :
    pull n (f.trans g) x = pull n f (pull n g x) := by
  have self {q : ℕ} (e : Fin q ↪o Fin q) : e = .refl _ := by
    apply OrderEmbedding.eq_of_range_eq; simpa using (Set.range_eq_univ.mpr
      ((Finite.injective_iff_surjective).mp e.injective))
  rcases eq_or_ne k l with rfl | hkl
  · rw [self f, pull_id]; rfl
  rcases eq_or_ne l m with rfl | hlm
  · rw [self g, pull_id]; rfl
  have le₁ := Fintype.card_le_of_injective _ f.injective
  have le₂ := Fintype.card_le_of_injective _ g.injective
  simp only [Fintype.card_fin] at le₁ le₂
  rcases m with _ | _ | _ | m
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 1 := by omega
    rfl
  · exact x.elim

/-- **A chain of ordered triangles with successive long-edge identifications.**
Stage $n$ has one vertex, edges $e_0,\ldots,e_n$ and triangles $T_0,\ldots,T_n$, with
no higher cells. The two short edges of $T_j$ are $e_j$ and its long edge is $e_{j-1}$,
using $e_0$ for the long edge at $j=0$. All edges retain their order.

Source: The construction and homology problem are posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 6, p. 131. -/
@[expose] def stage (n : ℕ) : SemiSimplicialObject (Type 0) where
  obj d := Cells n d.unop.len
  map f := ↾(pull n (SemiSimplexCategory.homEquiv f.unop))
  map_id _ := by ext x; exact pull_id ..
  map_comp f g := by
    apply ConcreteCategory.ext_apply; intro x
    change pull n (SemiSimplexCategory.homEquiv (g.unop ≫ f.unop)) x = _
    rw [SemiSimplexCategory.homEquiv_comp]; exact pull_comp ..

@[expose] def grow (n : ℕ) : (k : ℕ) → Cells n k → Cells (n + 1) k
  | 0 => id
  | 1 | 2 => Fin.castSucc
  | _ + 3 => Empty.elim

private lemma grow_pull (n : ℕ) {k l : ℕ} (f : Fin (k + 1) ↪o Fin (l + 1)) (x : Cells n l) :
    grow n k (pull n f x) = pull (n + 1) f (grow n l x) := by
  have le := Fintype.card_le_of_injective _ f.injective; simp only [Fintype.card_fin] at le
  rcases l with _ | _ | _ | l <;> rcases k with _ | _ | _ | k <;>
    try first | rfl | exact x.elim | (exfalso; omega)
  change (if f 0 = 0 ∧ f 1 = 2 then previous x else x).castSucc =
    (if f 0 = 0 ∧ f 1 = 2 then previous x.castSucc else x.castSucc)
  by_cases h : f 0 = 0 ∧ f 1 = 2
  · change Fin (n + 1) at x
    cases x using Fin.cases <;> simp [h.1, h.2, previous]
  · simp [h]

@[expose] def inclusion (n : ℕ) : stage n ⟶ stage (n + 1) where
  app d := ↾(grow n d.unop.len)
  naturality := by intro d e f; apply ConcreteCategory.ext_apply; intro x
                   exact grow_pull n (SemiSimplexCategory.homEquiv f.unop) x

variable {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C] (R : C)

abbrev chains (n : ℕ) : ChainComplex C ℕ :=
  (semiSimplicialAlternatingFaceMapComplex C).obj (stage n ⋙ sigmaConst.obj R)

def chainIncl (n : ℕ) : chains R n ⟶ chains R (n + 1) :=
  (semiSimplicialAlternatingFaceMapComplex C).map (Functor.whiskerRight (inclusion n) _)

/- Coproduct inclusions retaining the marked orientations. -/
def edge {n : ℕ} (i : Fin (n + 1)) : R ⟶ (chains R n).X 1 := Sigma.ι (fun _ : Fin (n + 1) ↦ R) i
def triangle {n : ℕ} (i : Fin (n + 1)) : R ⟶ (chains R n).X 2 := Sigma.ι (fun _ : Fin (n + 1) ↦ R) i

private lemma face_d {n k : ℕ} (x : Cells n (k + 1)) :
    Sigma.ι (fun _ : Cells n (k + 1) ↦ R) x ≫ (chains R n).d (k + 1) k =
      ∑ j : Fin (k + 2), (-1 : ℤ) ^ j.val • Sigma.ι (fun _ : Cells n k ↦ R) ((stage n).δ j x) := by
  rw [semiSimplicialAlternatingFaceMapComplex_obj_d]
  unfold SemiSimplicialAlternatingFaceMapComplex.objD
  erw [Preadditive.comp_sum]
  apply Finset.sum_congr rfl; intro j _; erw [Preadditive.comp_zsmul]; congr 1
  change Sigma.ι _ _ ≫ Sigma.map' _ _ = _; erw [Sigma.ι_comp_map']; exact Category.id_comp _

@[simp] theorem edge_d (n : ℕ) : (chains R n).d 1 0 = 0 := by
  apply Sigma.hom_ext; intro i; rw [comp_zero]; erw [face_d R (n := n) (k := 0) i]
  rw [Fin.sum_univ_two]; change (1 : ℤ) • Sigma.ι (fun _ : Unit ↦ R) () +
    (-1 : ℤ) • Sigma.ι (fun _ : Unit ↦ R) () = 0; simp

private lemma tri_d {n : ℕ} (i : Fin (n + 1)) :
    triangle R i ≫ (chains R n).d 2 1 = 2 • edge R i - edge R (previous i) := by
  erw [face_d R (k := 1) (n := n) i]; rw [Fin.sum_univ_three]
  change (1 : ℤ) • edge R i + (-1 : ℤ) • edge R (previous i) + (1 : ℤ) • edge R i = _
  simp only [one_smul, neg_smul]; abel

@[simp] theorem initial_d (n : ℕ) :
    triangle R (0 : Fin (n + 1)) ≫ (chains R n).d 2 1 = edge R 0 := by
  rw [tri_d]; change 2 • edge R (0 : Fin (n + 1)) - edge R 0 = _; abel

/-- **The simplicial boundary doubles each new edge and subtracts the preceding edge.**
At stage $n$, the first triangle has boundary $e_0$ and each later triangle $T_{j+1}$
has boundary $2e_{j+1}-e_j$. These are the actual differentials of the alternating-face
complex, with both copies of the short edge counted.

Source: Derived in solving the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 6, p. 131, using the boundary formula on pp. 104–105. -/
@[reassoc] theorem step_d {n : ℕ} (i : Fin n) : triangle R i.succ ≫ (chains R n).d 2 1 =
    2 • edge R i.succ - edge R i.castSucc := tri_d R i.succ

private lemma dead (n k : ℕ) : IsZero ((chains R n).X (k + 3)) := by
  rw [IsZero.iff_id_eq_zero]; apply Sigma.hom_ext; exact fun (x : Empty) ↦ x.elim

/-- **Only the common vertex contributes in degree zero of the triangle chain.**
The two ends of every edge agree, so the vertex gives an isomorphism from the
coefficient object onto zeroth homology at every stage.

Source: Derived for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 6, p. 131. -/
def zero (n : ℕ) : (chains R n).homology 0 ≅ R :=
  (chains R n).isoHomologyι 0 0 (by simp) ((chains R n).shape _ _ (by simp)) ≪≫
    ((chains R n).pOpcyclesIso 1 0 (by simp) (edge_d R n)).symm ≪≫
      coproductUniqueIso (fun _ : Unit ↦ R)

theorem higher (n k : ℕ) : IsZero ((chains R n).homology (k + 3)) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (dead R n k)

variable {n : ℕ}
private abbrev d := (chains R n).d 2 1
private abbrev lastEdge := edge R (Fin.last n)
private abbrev powMap (n : ℕ) := (2 ^ n : ℕ) • 𝟙 R

private def readEdges (n : ℕ) : (chains R n).X 1 ⟶ R :=
  Sigma.desc fun i : Fin (n + 1) ↦ (2 ^ (n - i.val) : ℕ) • 𝟙 R
def readFirst (n : ℕ) : (chains R n).X 2 ⟶ R :=
  Sigma.desc fun i : Fin (n + 1) ↦ if i = 0 then 𝟙 R else 0

private lemma edge_read (i : Fin (n + 1)) :
    edge R i ≫ readEdges R n = (2 ^ (n - i.val) : ℕ) • 𝟙 R :=
  Sigma.ι_comp_desc ..
private lemma tri_read (i : Fin (n + 1)) :
    triangle R i ≫ readFirst R n = if i = 0 then 𝟙 R else 0 :=
  Sigma.ι_comp_desc ..

-- A filling for the difference between an edge and its weighted final-edge representative.
private def fill {n : ℕ} (i : Fin (n + 1)) : R ⟶ (chains R n).X 2 :=
  Fin.reverseInduction 0 (fun j h ↦ 2 • h - triangle R j.succ) i
private lemma fill_last (n : ℕ) : fill R (Fin.last n) = 0 := by simp [fill]
private lemma fill_prev (i : Fin n) :
    fill R i.castSucc = 2 • fill R i.succ - triangle R i.succ := by
  simp [fill, Fin.reverseInduction_castSucc]
-- The edge fillings define the contracting part of the boundary matrix.
private def homot (n : ℕ) : (chains R n).X 1 ⟶ (chains R n).X 2 := Sigma.desc (fill R)
private lemma edge_homot (i : Fin (n + 1)) : edge R i ≫ homot R n = fill R i := Sigma.ι_comp_desc ..
def topChain (n : ℕ) : R ⟶ (chains R n).X 2 := triangle R 0 - fill R 0

private lemma weight (i : Fin n) : (2 : ℕ) ^ (n - i.castSucc.val) = 2 * 2 ^ (n - i.succ.val) := by
  rw [show n - i.castSucc.val = (n - i.succ.val) + 1 by simp; omega, pow_succ']

private lemma fill_d (i : Fin (n + 1)) :
    fill R i ≫ d R = edge R i - (2 ^ (n - i.val) : ℕ) • lastEdge R := by
  induction i using Fin.reverseInduction with
  | last => simp [fill_last, lastEdge]
  | cast i ih =>
    rw [fill_prev, Preadditive.sub_comp, Preadditive.nsmul_comp, ih, step_d, weight, mul_smul]
    abel

private lemma fill_first (i : Fin (n + 1)) : fill R i ≫ readFirst R n = 0 := by
  induction i using Fin.reverseInduction with
  | last => simp [fill_last]
  | cast i ih => rw [fill_prev, Preadditive.sub_comp, Preadditive.nsmul_comp, ih, tri_read]; simp

theorem top_first (n : ℕ) : topChain R n ≫ readFirst R n = 𝟙 R := by
  rw [topChain, Preadditive.sub_comp, fill_first, tri_read]; simp
private lemma last_read (n : ℕ) : lastEdge R (n := n) ≫ readEdges R n = 𝟙 R := by
  rw [lastEdge, edge_read]; simp
/-- **A marked chain of triangles fills a power of two times the final edge.**
At stage $n$, start with the first triangle and add successive triangles with the
coefficients needed to cancel the preceding edge. The resulting two-chain has first
triangle coefficient one and boundary $2^n e_n$. A coefficient killed by $2^n$ thus
produces an actual two-cycle, not just a class in an abstract torsion group.

Source: Derived from the face identifications in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.1, Exercise 6, p. 131. -/
theorem top_d (n : ℕ) :
    topChain R n ≫ (chains R n).d 2 1 = ((2 ^ n : ℕ) • 𝟙 R) ≫ edge R (Fin.last n) := by
  rw [topChain, Preadditive.sub_comp, initial_d, fill_d, Preadditive.nsmul_comp,
    Category.id_comp]; simp
private lemma d_read (n : ℕ) : d R (n := n) ≫ readEdges R n = readFirst R n ≫ powMap R n := by
  apply Sigma.hom_ext; intro (i : Fin (n + 1))
  change triangle R i ≫ _ = triangle R i ≫ _
  rw [← Category.assoc, ← Category.assoc, tri_read]
  cases i using Fin.cases with
  | zero => erw [initial_d, edge_read]; simp
  | succ i =>
    rw [step_d, Preadditive.sub_comp, Preadditive.nsmul_comp, edge_read, edge_read,
      weight, mul_smul]; simp

private lemma homot_d (n : ℕ) : homot R n ≫ d R = 𝟙 _ - readEdges R n ≫ lastEdge R := by
  apply Sigma.hom_ext; intro (i : Fin (n + 1)); change edge R i ≫ _ = edge R i ≫ _
  rw [← Category.assoc, edge_homot, fill_d, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, edge_read, Preadditive.nsmul_comp, Category.id_comp]
private lemma d_homot (n : ℕ) : d R ≫ homot R n = 𝟙 _ - readFirst R n ≫ topChain R n := by
  apply Sigma.hom_ext; intro (i : Fin (n + 1)); change triangle R i ≫ _ = triangle R i ≫ _
  rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, tri_read]
  cases i using Fin.cases with
  | zero => rw [initial_d, edge_homot]; simp [topChain]
  | succ i => rw [step_d, Preadditive.sub_comp, Preadditive.nsmul_comp, edge_homot,
        edge_homot, fill_prev]; simp

private def ocIso (n : ℕ) : (chains R n).opcycles 1 ≅ cokernel (powMap R n) := by
  let K := chains R n
  let p := K.pOpcycles 1
  let q := cokernel.π (powMap R n)
  let f : K.opcycles 1 ⟶ cokernel (powMap R n) := K.descOpcycles (readEdges R n ≫ q) 2 (by simp) (by
    rw [← Category.assoc, d_read, Category.assoc, cokernel.condition, comp_zero])
  let g := cokernel.desc (powMap R n) (lastEdge R ≫ p) (by
    rw [← Category.assoc, ← top_d, Category.assoc, HomologicalComplex.d_pOpcycles, comp_zero])
  have pf : p ≫ f = readEdges R n ≫ q := K.p_descOpcycles ..
  have qg : q ≫ g = lastEdge R ≫ p := cokernel.π_desc ..
  have h : p - (readEdges R n ≫ lastEdge R) ≫ p = 0 := by
    have eq := congrArg (fun t ↦ t ≫ p) (homot_d R n)
    have hz : d R (n := n) ≫ p = 0 := K.d_pOpcycles 2 1
    simpa only [Preadditive.sub_comp, Category.id_comp, Category.assoc, hz, comp_zero] using eq.symm
  refine ⟨f, g, (cancel_epi p).mp ?_, (cancel_epi q).mp ?_⟩
  · rw [← Category.assoc, pf, Category.assoc, qg, ← Category.assoc, Category.comp_id]
    exact (sub_eq_zero.mp h).symm
  · rw [← Category.assoc, qg, Category.assoc, pf, ← Category.assoc, last_read,
    Category.id_comp, Category.comp_id]

-- The two homotopy identities split off all but one triangle and one edge.
private def cyIso (n : ℕ) : (chains R n).cycles 2 ≅ kernel (powMap R n) := by
  let K := chains R n
  let i := K.iCycles 2
  let j := kernel.ι (powMap R n)
  let f := kernel.lift (powMap R n) (i ≫ readFirst R n) (by
    rw [Category.assoc, ← d_read, ← Category.assoc, HomologicalComplex.iCycles_d, zero_comp])
  let g : kernel (powMap R n) ⟶ K.cycles 2 := K.liftCycles (j ≫ topChain R n) 1 (by simp) (by
    rw [Category.assoc, top_d, ← Category.assoc, kernel.condition, zero_comp])
  have fj : f ≫ j = i ≫ readFirst R n := kernel.lift_ι ..
  have gi : g ≫ i = j ≫ topChain R n := K.liftCycles_i ..
  have h : i - i ≫ readFirst R n ≫ topChain R n = 0 := by
    have eq := congrArg (fun t ↦ i ≫ t) (d_homot R n)
    have hz : i ≫ d R (n := n) = 0 := K.iCycles_d 2 1
    have eid : i ≫ 𝟙 ((chains R n).X 2) = i := Category.comp_id _
    simpa only [Preadditive.comp_sub, eid, ← Category.assoc, hz, zero_comp] using eq.symm
  refine ⟨f, g, (cancel_mono i).mp ?_, (cancel_mono j).mp ?_⟩
  · rw [Category.assoc, gi, ← Category.assoc, fj, Category.assoc, Category.id_comp]
    exact (sub_eq_zero.mp h).symm
  · rw [Category.assoc, fj, ← Category.assoc, gi, Category.assoc, top_first,
    Category.comp_id, Category.id_comp]

/-- **The final edge presents first homology modulo a power of two.**
With coefficient object $R$ in an abelian category with the required coproducts,
$H_1$ is the cokernel of $2^n$ times the identity of $R$. The final edge is the
quotient generator. For an abelian group $G$ the result is $G/2^nG$.

Source: The integral computation is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 6, p. 131. The coefficient-object calculation is derived here. -/
def first (n : ℕ) : (chains R n).homology 1 ≅ cokernel ((2 ^ n : ℕ) • 𝟙 R) :=
  (chains R n).isoHomologyι 1 0 (by simp) (edge_d R n) ≪≫ ocIso R n

private lemma noThree (n : ℕ) : (chains R n).d 3 2 = 0 := (dead R n 0).eq_of_src _ _

/-- **The coefficient on the first triangle identifies second homology with dyadic torsion.**
In stage $n$, $H_2$ is the kernel of multiplication by $2^n$ on the coefficient object.
There are no three-dimensional boundaries, and the first triangle coefficient determines
the whole cycle. Thus integral $H_2$ vanishes, but it need not vanish with torsion
coefficients. At stage zero the kernel is zero for every coefficient object.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 6, p. 131; the exercise asks for simplicial homology, not
this general coefficient description. -/
def second (n : ℕ) : (chains R n).homology 2 ≅ kernel ((2 ^ n : ℕ) • 𝟙 R) :=
  ((chains R n).isoHomologyπ 3 2 (by simp) (noThree R n)).symm ≪≫ cyIso R n

def edgeClass {n : ℕ} (i : Fin (n + 1)) : R ⟶ (chains R n).homology 1 :=
  edge R i ≫ (chains R n).pOpcycles 1 ≫ ((chains R n).isoHomologyι 1 0 (by simp) (edge_d R n)).inv

private lemma oc_read (n : ℕ) : (chains R n).pOpcycles 1 ≫ (ocIso R n).hom =
    readEdges R n ≫ cokernel.π (powMap R n) := by
  exact (chains R n).p_descOpcycles _ 2 (by simp) (by
    rw [← Category.assoc, d_read, Category.assoc, cokernel.condition, comp_zero])
private lemma cy_first (n : ℕ) : (cyIso R n).hom ≫ kernel.ι (powMap R n) =
    (chains R n).iCycles 2 ≫ readFirst R n := kernel.lift_ι ..

/-- **The edge in position $j$ has class $2^{n-j}$ times the final edge.**
Under the first-homology isomorphism in stage $n$, the oriented edge $e_j$ sends a
coefficient to $2^{n-j}$ times its residue modulo $2^n$. In particular the first edge
has zero class and the final edge realizes the quotient map, with its specified sign.

Source: Derived here from the edge identifications in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.1, Exercise 6, p. 131. -/
theorem edge_class_read (i : Fin (n + 1)) : edgeClass R i ≫ (first R n).hom =
    (2 ^ (n - i.val) : ℕ) • cokernel.π ((2 ^ n : ℕ) • 𝟙 R) := by
  simp only [edgeClass, first, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc, oc_read]
  rw [← Category.assoc, edge_read, Preadditive.nsmul_comp, Category.id_comp]

theorem top_class_read {T : C} (g : T ⟶ R) (h : g ≫ ((2 ^ n : ℕ) • 𝟙 R) = 0) :
    (chains R n).liftCycles (g ≫ topChain R n) 1 (by simp)
        (by rw [Category.assoc, top_d, ← Category.assoc, h, zero_comp]) ≫
      (chains R n).homologyπ 2 ≫ (second R n).hom ≫ kernel.ι ((2 ^ n : ℕ) • 𝟙 R) = g := by
  simp only [second, Iso.trans_hom, Iso.symm_hom, Category.assoc, cy_first,
    HomologicalComplex.isoHomologyπ_hom_inv_id_assoc, HomologicalComplex.liftCycles_i_assoc]
  rw [top_first, Category.comp_id]

instance instEpiLastEdge (n : ℕ) : Epi (edgeClass R (Fin.last n)) := by
  have eq : edgeClass R (Fin.last n) ≫ (first R n).hom = cokernel.π ((2 ^ n : ℕ) • 𝟙 R) := by
    rw [edge_class_read]; simp
  have h : edgeClass R (Fin.last n) = cokernel.π ((2 ^ n : ℕ) • 𝟙 R) ≫ (first R n).inv := by
    rw [← eq]; simp
  rw [h]; infer_instance

private lemma inclEdge (i : Fin (n + 1)) : edge R i ≫ (chainIncl R n).f 1 = edge R i.castSucc := by
  change Sigma.ι (fun _ : Fin (n + 1) ↦ R) i ≫ Sigma.map' (f := fun _ : Fin (n + 2) ↦ R)
    Fin.castSucc (fun _ ↦ 𝟙 R) = _
  rw [Sigma.ι_comp_map', Category.id_comp]; rfl
private lemma inclTri (i : Fin (n + 1)) :
    triangle R i ≫ (chainIncl R n).f 2 = triangle R i.castSucc := by
  change Sigma.ι (fun _ : Fin (n + 1) ↦ R) i ≫ Sigma.map' (f := fun _ : Fin (n + 2) ↦ R)
    Fin.castSucc (fun _ ↦ 𝟙 R) = _
  rw [Sigma.ι_comp_map', Category.id_comp]; rfl

private lemma edgeIncl (i : Fin (n + 1)) :
    edgeClass R i ≫ HomologicalComplex.homologyMap (chainIncl R n) 1 =
    edgeClass R i.castSucc := by
  let K := chains R (n + 1)
  have := K.isIso_homologyι 1 0 (by simp) (edge_d R (n + 1))
  apply (cancel_mono (K.homologyι 1)).mp
  dsimp only [K]
  simp only [edgeClass, Category.assoc, HomologicalComplex.homologyι_naturality,
    HomologicalComplex.isoHomologyι_inv_hom_id, HomologicalComplex.isoHomologyι_inv_hom_id_assoc,
    HomologicalComplex.p_opcyclesMap, Category.comp_id]
  rw [← Category.assoc, inclEdge]

/-- **A stage inclusion doubles first-homology residues.**
The final edge at stage $n$ is the penultimate edge at stage $n+1$. In the marked
quotient coordinates its inclusion induces $[a]\mapsto[2a]$ from $G/2^nG$ to
$G/2^{n+1}G$. This formula does not require multiplication by two to be injective on $G$.

Source: Derived for the stage filtration of the complex posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 6, p. 131. -/
theorem first_transition (n : ℕ) : edgeClass R (Fin.last n) ≫
    HomologicalComplex.homologyMap (chainIncl R n) 1 ≫ (first R (n + 1)).hom =
      2 • cokernel.π ((2 ^ (n + 1) : ℕ) • 𝟙 R) := by
  rw [← Category.assoc, edgeIncl, edge_class_read]; simp

/-- **A stage inclusion preserves the first-triangle coordinate of a two-cycle.**
On second homology the map $G[2^n]\to G[2^{n+1}]$ is ordinary inclusion, not doubling:
extending the chain by a zero coefficient on the new triangle leaves its first coefficient
unchanged.

Source: Derived here for the complex posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 6, p. 131. -/
theorem second_transition (n : ℕ) : HomologicalComplex.homologyMap (chainIncl R n) 2 ≫
    (second R (n + 1)).hom ≫ kernel.ι ((2 ^ (n + 1) : ℕ) • 𝟙 R) =
      (second R n).hom ≫ kernel.ι ((2 ^ n : ℕ) • 𝟙 R) := by
  have e : (chainIncl R n).f 2 ≫ readFirst R (n + 1) = readFirst R n := by
    apply Sigma.hom_ext; intro (i : Fin (n + 1)); change triangle R i ≫ _ = triangle R i ≫ _
    rw [← Category.assoc, inclTri, tri_read, tri_read]; simp
  apply (cancel_epi ((chains R n).homologyπ 2)).mp
  simp only [second, Iso.trans_hom, Iso.symm_hom, Category.assoc, cy_first,
    HomologicalComplex.homologyπ_naturality_assoc, HomologicalComplex.isoHomologyπ_hom_inv_id_assoc]
  rw [← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc, e]

universe u
variable (G : AddCommGrpCat.{u})

/-- **With abelian group coefficients the last edge gives a dyadic residue.**
For a coefficient group $G$, the first homology of the stage with $n+1$ triangles is
$G/2^nG$. The quotient uses the image of multiplication by $2^n$, not the subgroup
of elements killed by $2^n$.

Source: Derived for the computation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 6, p. 131. -/
def residues (n : ℕ) :
    (chains G n).homology 1 ≃+ (G ⧸ (nsmulAddMonoidHom (α := G) (2 ^ n)).range) :=
  ((first G n) ≪≫ AddCommGrpCat.cokernelIsoQuotient _).addCommGroupIsoToAddEquiv

def torsion (n : ℕ) : (chains G n).homology 2 ≃+ (nsmulAddMonoidHom (α := G) (2 ^ n)).ker :=
  ((second G n) ≪≫ AddCommGrpCat.kernelIsoKer _).addCommGroupIsoToAddEquiv

@[simp] theorem residues_edge (i : Fin (n + 1)) (g : G) : residues G n (edgeClass G i g) =
    QuotientAddGroup.mk ((2 ^ (n - i.val) : ℕ) • g) := by
  have e := CategoryTheory.ConcreteCategory.congr_hom (edge_class_read G i) g
  change (AddCommGrpCat.cokernelIsoQuotient _).hom ((first G n).hom (edgeClass G i g)) = _
  change (first G n).hom (edgeClass G i g) = _ at e
  rw [e]; change (AddCommGrpCat.cokernelIsoQuotient _).hom ((2 ^ (n - i.val) : ℕ) • _) = _
  rw [map_nsmul]; change _ • ((cokernel.π _ ≫ (AddCommGrpCat.cokernelIsoQuotient _).hom) g) = _
  simp [AddCommGrpCat.cokernelIsoQuotient]; rfl

/-- **The integral first homology of the doubling triangles is cyclic of order $2^n$.**
In the complex formed from $n+1$ triangles, the last oriented edge generates a copy
of $\mathbb Z/2^n$. This includes $n=0$, for which the modulus is one. The second
integral homology is zero, unlike the answer over some finite coefficient groups.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 6, p. 131. -/
def integral (n : ℕ) : (chains (AddCommGrpCat.of ℤ) n).homology 1 ≃+ ZMod (2 ^ n) :=
  (residues (AddCommGrpCat.of ℤ) n).trans
    ((QuotientAddGroup.quotientAddEquivOfEq (Int.range_nsmulAddMonoidHom (2 ^ n))).trans
      (Int.quotientZMultiplesNatEquivZMod (2 ^ n)))

@[simp] theorem integral_edge (i : Fin (n + 1)) :
    integral n (edgeClass (AddCommGrpCat.of ℤ) i (1 : ℤ)) = (2 ^ (n - i.val) : ZMod (2 ^ n)) := by
  simp only [integral, AddEquiv.trans_apply]; erw [residues_edge (AddCommGrpCat.of ℤ) i (1 : ℤ)]
  change (((2 ^ (n - i.val) : ℕ) • (1 : ℤ) : ℤ) : ZMod (2 ^ n)) = _; simp

theorem integral_two (n : ℕ) : IsZero ((chains (AddCommGrpCat.of ℤ) n).homology 2) := by
  have : Subsingleton ((nsmulAddMonoidHom (α := ℤ) (2 ^ n)).ker) := by
    constructor; intro a b; apply Subtype.ext
    have h (x : (nsmulAddMonoidHom (α := ℤ) (2 ^ n)).ker) : x.val = 0 := by
      have hx := x.property; change (2 ^ n : ℕ) • (x.val : ℤ) = 0 at hx
      simpa using hx
    exact (h a).trans (h b).symm
  have := (torsion (AddCommGrpCat.of ℤ) n).injective.subsingleton
  rw [IsZero.iff_id_eq_zero]; ext x; exact Subsingleton.elim ..

end DyadicTriangles
