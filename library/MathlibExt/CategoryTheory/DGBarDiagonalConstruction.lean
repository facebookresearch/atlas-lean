/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBarAugmentedContraction
public import MathlibExt.CategoryTheory.DGFreePathLifting
import MathlibExt.CategoryTheory.DGPerfectExtension.AttachmentLifts

/-!
# The projective bar diagonal

Lift successively along the filtration by path length. A new column only has to match the
lift on the preceding column through the alternating boundary.
-/

open CategoryTheory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGBar

universe u

namespace MathlibExt.CategoryTheory.DGBar

variable {k : Type u} [Field k] {C : DGCat k} (F : FreeDiagonalSystem C)
  {N P : RightModule k (enveloping C C)}

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits

section
variable {U V : RightModule k (enveloping C C)} {d : ℤ}

/-- `dgComp_zero` for precomposition by a closed degree-zero module map. -/
private lemma pre_zero (u : U ⟶ V) : pre u (0 : DGHom k d V N) = 0 :=
  dgComp_zero k (DGFunctor.homEquivDGCycles k U V u).val (zero_add d)
/-- `zero_dgComp` for postcomposition by a closed degree-zero module map. -/
private lemma post_zero (p : N ⟶ P) : post (0 : DGHom k d U N) p = 0 :=
  zero_dgComp k (DGFunctor.homEquivDGCycles k N P p).val (add_zero d)

private lemma pre_diff (u : U ⟶ V) {e : ℤ} (h : d + 1 = e) (a : DGHom k d V N) :
    (dgHomComplex k U N).d d e (pre u a) = pre u ((dgHomComplex k V N).d d e a) := by
  subst e
  exact MathlibExt.DGPerfectExtension.d_pre (DGFunctor.homEquivDGCycles k U V u).val
    ((mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k U V u).property) a

/-- `DGPerfectExtension.pre_post` for closed degree-zero module morphisms. -/
private lemma post_pre (u : U ⟶ V) (a : DGHom k d V N) (p : N ⟶ P) :
    post (pre u a) p = pre u (post a p) :=
  MathlibExt.DGPerfectExtension.pre_post (DGFunctor.homEquivDGCycles k U V u).val a
    (DGFunctor.homEquivDGCycles k N P p).val

private lemma pre_twice (n : ℕ) (a : DGHom k d (column F n) N) :
    pre (external F (n + 1)) (pre (external F n) a) = 0 := by
  apply part_ext
  intro X
  rw [part_pre, part_pre, part_zero, component_external, component_external,
    ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp, boundary_boundary,
    Cochain.ofHom_zero, Cochain.zero_comp]

private lemma column_ext (n : ℕ) {a b : DGHom k d (column F n) N}
    (h : ∀ v, pre (inj F n v) a = pre (inj F n v) b) : a = b := by
  apply part_ext
  intro X
  apply Cochain.ext
  intro i j e
  apply col_ext F (n := n) (X := X)
  intro v
  have hv := congrArg (fun z => (part z X).v i j e) (h v)
  rw [part_pre, part_pre, Cochain.zero_cochain_comp_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, component_inj] at hv
  exact hv

private lemma assemble_column (n : ℕ)
    (a : ∀ v : PathVertices C n, DGHom k d (F.free n v).module N) :
    ∃ b : DGHom k d (column F n) N, ∀ v, pre (inj F n v) b = a v := by
  let b (X : (enveloping C C)ᵒᵖ) : Cochain (colObj n X) (N.toEnrichedFunctor.obj X) d :=
    Cochain.mk fun i j e => (pathCofan F n X i).desc (Cofan.mk _ fun v => (part (a v) X).v i j e)
  have eq (X : (enveloping C C)ᵒᵖ) (v : PathVertices C n) (i j : ℤ) (e : i + d = j) :
      (injectPath F n v X).f i ≫ (b X).v i j e = (part (a v) X).v i j e := by
    unfold b
    rw [Cochain.mk_v]
    exact (pathCofan F n X i).fac _ ⟨v⟩
  have hb : Commutes (U := column F n) (N := N) b := by
    intro X Y p f i j s t e h l
    apply col_ext F (n := n) (X := X)
    intro v
    rw [column_map, ← Category.assoc, colAction_inj, Category.assoc, eq, Linear.comp_units_smul,
      ← Category.assoc, eq]
    exact part_natural (a v) f i j s t e h l
  refine ⟨graded (U := column F n) (N := N) b hb, fun v => ?_⟩
  apply part_ext
  intro X
  rw [part_pre, part_graded, component_inj]
  apply Cochain.ext
  intro i j e
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, eq]

private lemma lifts_column (n : ℕ) : Lifts (column F n) := by
  intro N P p hp i j h a c hc ha
  have hv (v : PathVertices C n) : Lifts (F.free n v).module :=
    lifts_free (B := enveloping C C) (K := middleComplex v)
      (op (endObject C (pathRoot v) v.val.tail), pathRoot v) (F.free n v)
  have lift (v : PathVertices C n) := hv v p hp i j h (pre (inj F n v) a) (pre (inj F n v) c)
    (by
      have he := pre_diff (inj F n v) rfl c
      change dgDifferential k j _ = pre _ (dgDifferential k j _) at he
      rw [he, hc, pre_zero]) (by rw [post_pre, ha, pre_diff _ h])
  choose b hb hd using lift
  obtain ⟨g, hg⟩ := assemble_column F n b
  refine ⟨g, column_ext F n (fun v => ?_), column_ext F n (fun v => ?_)⟩
  · rw [← post_pre, hg, hb]
  · rw [← pre_diff _ h, hg, hd]

end

private abbrev Pieces (N : RightModule k (enveloping C C)) :=
  ∀ n : ℕ, DGHom k (-(n : ℤ)) (column F n) N

private def Compatible (g : Pieces F N) : Prop :=
  dgDifferential k (-(↑(0 : ℕ))) (g 0) = 0 ∧
    ∀ n : ℕ, (dgHomComplex k (column F (n + 1)) N).d (-↑(n + 1)) (-↑n) (g (n + 1)) =
      pre (external F n) (g n)

private noncomputable def includeColumn (n : ℕ) (X : (enveloping C C)ᵒᵖ) :
    Cochain (colObj n X) (totalObj X) (-(n : ℤ)) :=
  Cochain.mk fun i r e => ModuleCat.ofHom (put X.unop.1.unop (op X.unop.2) n i r (by omega))

private lemma includeColumn_v (n : ℕ) (X : (enveloping C C)ᵒᵖ) (i r : ℤ)
    (e : i + -(n : ℤ) = r) (z : (colObj n X).X i) :
    (includeColumn (C := C) n X).v i r e z =
      put X.unop.1.unop (op X.unop.2) n i r (by omega) z := rfl

private lemma twist_degree (p : ℤ) (n : ℕ) :
    (p * -(n : ℤ)).negOnePow = ((n : ℤ) * p).negOnePow := by
  rw [mul_neg, Int.negOnePow_neg, mul_comm]

private lemma includeColumn_natural (n : ℕ) :
    Commutes (U := column F n) (N := bar F) (includeColumn n) := by
  intro X Y p a i j r s h e l
  rw [column_map, bar_map]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (includeColumn n Y).v j s (by omega) (((colAction F n p a : Cochain _ _ p).v i j h) z) =
    (p * -(n : ℤ)).negOnePow • ((totalAction F p a : Cochain _ _ p).v r s l)
      ((includeColumn n X).v i r e z)
  rw [includeColumn_v, includeColumn_v, totalAction_put F n p a i r j s _ l (by omega),
    twist_degree, smul_smul, Int.units_mul_self, one_smul]

private noncomputable def entry (n : ℕ) : DGHom k (-(n : ℤ)) (column F n) (bar F) :=
  graded (U := column F n) (N := bar F) (includeColumn n) (includeColumn_natural F n)

private lemma entry_part (n : ℕ) (X : (enveloping C C)ᵒᵖ) :
    part (entry F n) X = includeColumn n X := by
  rw [entry, part_graded]

private lemma entry_zero : dgDifferential k (-(↑(0 : ℕ))) (entry F 0) = 0 := by
  apply part_ext
  intro X
  rw [part_d, entry_part, part_zero]
  apply Cochain.ext
  intro i s h
  obtain rfl : i + 1 = s := by omega
  rw [δ_v _ _ rfl _ _ _ _ i (i + 1) (by omega) rfl]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (totalObj X).d i (i + 1) ((includeColumn 0 X).v i i (by omega) z) +
    (-(↑(0 : ℕ) : ℤ) + 1).negOnePow • (includeColumn 0 X).v (i + 1) (i + 1) (by omega)
      ((colObj 0 X).d i (i + 1) z) = 0
  rw [includeColumn_v, includeColumn_v, total_d_apply, diff_zero,
    show (-(↑(0 : ℕ) : ℤ) + 1).negOnePow = -1 by simp, Units.neg_smul, one_smul,
    add_neg_cancel]

private lemma signed_cancel {A : Type u} [AddCommGroup A] (n : ℕ) (x y : A) :
    (-1 : ℤ) ^ (n + 1) • x + y + (n : ℤ).negOnePow • x = y := by
  have eq := Int.coe_negOnePow ℤ (↑n)
  rw [Int.cast_id, Int.natAbs_natCast] at eq
  change _ + _ + (n : ℤ).negOnePow.val • x = _
  rw [eq, pow_succ, mul_neg_one, neg_smul]
  abel

private lemma entry_succ (n : ℕ) :
    (dgHomComplex k (column F (n + 1)) (bar F)).d (-↑(n + 1)) (-↑n) (entry F (n + 1)) =
      pre (external F n) (entry F n) := by
  apply part_ext
  intro X
  have hi : -(↑(n + 1 : ℕ) : ℤ) + 1 = -↑n := by omega
  rw [part_diff hi, part_pre, entry_part, entry_part, component_external]
  apply Cochain.ext
  intro i s h
  obtain ⟨r, rfl⟩ : ∃ r : ℤ, r + 1 = s := ⟨s - 1, sub_add_cancel ..⟩
  rw [δ_v _ _ hi _ _ _ _ r (i + 1) (by omega) rfl, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Int.negOnePow_neg]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (totalObj X).d r (r + 1) ((includeColumn (n + 1) X).v i r (by omega) z) +
    (n : ℤ).negOnePow • (includeColumn (n + 1) X).v (i + 1) (r + 1) (by omega)
      ((colObj (n + 1) X).d i (i + 1) z) = (includeColumn n X).v i (r + 1) h
        ((boundary X.unop.1.unop (op X.unop.2) n).f i z)
  rw [includeColumn_v, includeColumn_v, includeColumn_v, total_d_apply, diff_succ]
  exact signed_cancel n _ _

private noncomputable def restrict (g : DGHom k 0 (bar F) N) : Pieces F N :=
  fun n => dgComp k (entry F n) g (add_zero _)

private lemma restrict_v (g : DGHom k 0 (bar F) N) (n : ℕ) (X : (enveloping C C)ᵒᵖ)
    (i r : ℤ) (h : i + -(n : ℤ) = r) (z : (colObj n X).X i) :
    (part (restrict F g n) X).v i r h z = (part g X).v r r (add_zero r)
      (put X.unop.1.unop (op X.unop.2) n i r (by omega) z) := by
  rw [restrict, part, DGFunctor.dgApp_dgComp, dgComp_v k _ _ _ i r r h (add_zero r),
    mul_zero, Int.negOnePow_zero, one_smul, ConcreteCategory.comp_apply]
  exact congrArg ((part g X).v r r (add_zero r))
    ((congrArg (fun c => c.v i r h z) (entry_part F n X)).trans (includeColumn_v n X i r h z))

private lemma restrict_injective : Function.Injective (restrict (N := N) F) := by
  intro g t he
  apply part_ext
  intro X
  apply Cochain.ext
  intro r s h
  obtain rfl : r = s := by omega
  apply total_ext (X := X)
  intro n z
  exact (restrict_v F g n X _ _ (by omega) z).symm.trans
    ((congrArg (fun b => (part (b n) X).v _ r (by omega) z) he).trans
      (restrict_v F t n X _ _ (by omega) z))

private lemma restrict_surjective : Function.Surjective (restrict (N := N) F) := by
  intro b
  let w (X : (enveloping C C)ᵒᵖ) : Cochain (totalObj X) (N.toEnrichedFunctor.obj X) 0 :=
    Cochain.ofHoms fun r => ModuleCat.ofHom (DirectSum.toModule k ℕ _ fun n : ℕ =>
      ((part (b n) X).v (r + n) r (by omega)).hom)
  have eq (X : (enveloping C C)ᵒᵖ) (n : ℕ) (i r : ℤ) (h : r + n = i) (z : (colObj n X).X i) :
      (w X).v r r (add_zero r) (put X.unop.1.unop (op X.unop.2) n i r h z) =
      (part (b n) X).v i r (by omega) z := by
    subst i
    exact DirectSum.toModule_lof k (M := fun m : ℕ => ↥((colObj m X).X (r + m)))
      (φ := fun m : ℕ => ((part (b m) X).v (r + m) r (by omega)).hom) n z
  have hw : Commutes (U := bar F) (N := N) w := by
    intro X Y p a r s t u e h l
    obtain rfl : r = t := by omega
    obtain rfl : s = u := by omega
    rw [mul_zero, Int.negOnePow_zero, one_smul, bar_map]
    apply total_ext (X := X)
    intro n z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    erw [totalAction_put F n p a _ r (s + n) s rfl e rfl, map_zsmul_unit,
      eq Y n _ s rfl, eq X n _ r rfl]
    have h' := part_natural (b n) a (r + n) (s + n) r s (by omega) (by omega) e
    rw [column_map, twist_degree] at h'
    have hc := congrArg (fun f => f z) h'
    rw [ConcreteCategory.comp_apply, sign_apply, ConcreteCategory.comp_apply] at hc
    erw [hc, smul_smul, Int.units_mul_self, one_smul]
  refine ⟨graded (U := bar F) (N := N) w hw, ?_⟩
  funext n
  apply part_ext
  intro X
  apply Cochain.ext
  intro i r e
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (part (restrict F _ n) X).v i r e z = (part (b n) X).v i r e z
  rw [restrict_v, part_graded]
  exact eq X n i r (by omega) z

private lemma entry_detect (t : DGHom k 1 (bar F) N)
    (h : ∀ n, dgComp k (entry F n) t rfl = 0) : t = 0 := by
  apply part_ext
  intro X
  apply Cochain.ext
  intro r s e
  apply total_ext (X := X)
  intro n z
  have he := congrArg (fun a => (part a X).v (r + n) s (by omega) z) (h n)
  rw [part_zero, Cochain.zero_v, part, DGFunctor.dgApp_dgComp,
    dgComp_v k _ _ _ (r + n) r s (by omega) e, sign_apply, ConcreteCategory.comp_apply] at he
  have hi := congrArg (fun c => c.v (r + n) r (by omega) z) (entry_part F n X)
  erw [includeColumn_v n X] at hi
  change (-(n : ℤ) * 1).negOnePow • (part t X).v r s e
      ((part (entry F n) X).v (r + n) r (by omega) z) = 0 at he
  rw [hi, smul_eq_zero_iff_eq] at he
  rw [part_zero, Cochain.zero_v]
  exact he

/-- Specialize `dgHomComplex_d_dgComp` to a graded map followed by a degree-zero map. -/
private lemma diff_comp {U V : RightModule k (enveloping C C)} {i j : ℤ}
    (h : i + 1 = j) (a : DGHom k i U V) (t : DGHom k 0 V N) :
    (dgHomComplex k U N).d i j (dgComp k a t (add_zero i)) =
      dgComp k ((dgHomComplex k U V).d i j a) t (add_zero j) +
        i.negOnePow • dgComp k a (dgDifferential k 0 t) (by omega : i + (0 + 1) = j) :=
  dgHomComplex_d_dgComp k h (zero_add 1) h a t (add_zero i)

/-- `DGPerfectExtension.pre_post` with an arbitrary degree-zero map on the right. -/
private lemma pre_comp {U V : RightModule k (enveloping C C)} {i : ℤ}
    (u : U ⟶ V) (a : DGHom k i V (bar F)) (t : DGHom k 0 (bar F) N) :
    dgComp k (pre u a) t (add_zero i) = pre u (dgComp k a t (add_zero i)) :=
  MathlibExt.DGPerfectExtension.pre_post (DGFunctor.homEquivDGCycles k U V u).val a t

private lemma compatible_iff (t : DGHom k 0 (bar F) N) :
    Compatible F (restrict F t) ↔ dgDifferential k 0 t = 0 := by
  have z : dgDifferential k (-(↑(0 : ℕ))) (restrict F t 0) = 0 ↔
      dgComp k (entry F 0) (dgDifferential k 0 t) rfl = 0 := by
    rw [restrict, dgDifferential_dgComp, entry_zero, zero_dgComp, zero_add, smul_eq_zero_iff_eq]
  have step (n : ℕ) : (dgHomComplex k (column F (n + 1)) N).d (-↑(n + 1)) (-↑n)
      (restrict F t (n + 1)) = pre (external F n) (restrict F t n) ↔
      dgComp k (entry F (n + 1)) (dgDifferential k 0 t) rfl = 0 := by
    have h : -(↑(n + 1 : ℕ) : ℤ) + 1 = -↑n := by omega
    unfold restrict
    rw [diff_comp h, entry_succ, pre_comp, add_eq_left, smul_eq_zero_iff_eq]
    have eq {U : RightModule k (enveloping C C)} {i j : ℤ} (e : i + 1 = j)
        (a : DGHom k i U (bar F)) :
        dgComp k a (dgDifferential k 0 t) (by omega : i + (0 + 1) = j) = 0 ↔
          dgComp k a (dgDifferential k 0 t) rfl = 0 := by subst j; rfl
    exact eq h _
  constructor
  · intro h
    apply entry_detect F
    rintro (_ | n)
    · exact z.mp h.1
    · exact (step n).mp (h.2 n)
  · intro h
    exact ⟨z.mpr (by rw [h, dgComp_zero]), fun n => (step n).mpr (by rw [h, dgComp_zero])⟩

private noncomputable def pieces (N : RightModule k (enveloping C C)) :
    (bar F ⟶ N) ≃ {g : Pieces F N // Compatible F g} :=
  (DGFunctor.homEquivDGCycles k (bar F) N).trans
    (Equiv.subtypeEquiv (Equiv.ofBijective _ ⟨restrict_injective F, restrict_surjective F⟩)
      (fun t => (mem_dgCycles k (f := t)).trans (compatible_iff F t).symm))

private lemma pieces_comp (f : bar F ⟶ N) (p : N ⟶ P) (n : ℕ) :
    (pieces F P (f ≫ p)).val n = post ((pieces F N f).val n) p := by
  change restrict F (DGFunctor.homEquivDGCycles k _ _ (f ≫ p)).val n =
    post (restrict F (DGFunctor.homEquivDGCycles k _ _ f).val n) p
  apply part_ext
  intro X
  apply Cochain.ext
  intro i j e
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [part_post, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  change (part (restrict F _ n) X).v i j e z =
    (moduleComponent p X).f j ((part (restrict F _ n) X).v i j e z)
  rw [restrict_v, restrict_v, part_closed, part_closed, Cochain.ofHom_v, Cochain.ofHom_v,
    moduleComponent_comp, HomologicalComplex.comp_f, ConcreteCategory.comp_apply]

private lemma lift_pieces (p : N ⟶ P) (hp : IsModuleTrivialFibration p)
    (f : Pieces F P) (hf : Compatible F f) :
    ∃ g : Pieces F N, Compatible F g ∧ ∀ n, post (g n) p = f n := by
  let I (n : ℕ) := DGHom k (-(n : ℤ)) (column F n) N
  let Good (n : ℕ) (b : I n) := post b p = f n ∧
    dgDifferential k (-(n : ℤ)) (pre (external F n) b) = 0
  have init : ∃ b : I 0, Good 0 b ∧ dgDifferential k (-(↑(0 : ℕ))) b = 0 := by
    let i : ℤ := -(↑(0 : ℕ))
    have e : post (0 : DGHom k (i + 1) (column F 0) N) p =
        (dgHomComplex k (column F 0) P).d i (i + 1) (f 0) := (post_zero p).trans hf.1.symm
    obtain ⟨b, hb, hd⟩ := lifts_column F 0 p hp i (i + 1) rfl (f 0) 0
      (map_zero _) e
    refine ⟨b, ⟨hb, ?_⟩, hd⟩
    exact (pre_diff (external F 0) rfl b).trans ((congrArg (pre (external F 0)) hd).trans
      (pre_zero _))
  have step (n : ℕ) (b : {b : I n // Good n b}) :
      ∃ c : {c : I (n + 1) // Good (n + 1) c},
        (dgHomComplex k (column F (n + 1)) N).d (-↑(n + 1)) (-↑n) c.val =
          pre (external F n) b.val := by
    have h : -(↑(n + 1 : ℕ) : ℤ) + 1 = -↑n := by omega
    obtain ⟨c, hc, hd⟩ := lifts_column F (n + 1) p hp _ _ h (f (n + 1)) _ b.property.2
      (by rw [post_pre, b.property.1, hf.2])
    refine ⟨⟨c, hc, ?_⟩, hd⟩
    have eq := (pre_diff (external F (n + 1)) h c).trans
      ((congrArg (pre (external F (n + 1))) hd).trans (pre_twice F n b.val))
    have aux {V : RightModule k (enveloping C C)} {i j : ℤ} (h : i + 1 = j)
        (a : DGHom k i V N) (ha : (dgHomComplex k V N).d i j a = 0) :
        dgDifferential k i a = 0 := by subst j; exact ha
    exact aux h _ eq
  obtain ⟨b, hb, hd⟩ := init
  let g : ∀ n, {z : I n // Good n z} := Nat.rec ⟨b, hb⟩ (fun n z => (step n z).choose)
  exact ⟨fun n => (g n).val, ⟨hd, fun n => (step n (g n)).choose_spec⟩,
    fun n => (g n).property.1⟩

private lemma cofibrant_bar : IsCofibrantModule (bar F) := by
  intro N P p hp f
  obtain ⟨g, hg, h⟩ := lift_pieces F p hp _ (pieces F P f).property
  refine ⟨(pieces F N).symm ⟨g, hg⟩, (pieces F P).injective (Subtype.ext (funext fun n => ?_))⟩
  rw [pieces_comp, Equiv.apply_symm_apply]
  exact h n

end MathlibExt.CategoryTheory.DGBar

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

/-- Construct the projective diagonal from the fixed path differential, augmentation and all actions. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_bar_diagonal (k : Type u) [Field k] (C : DGCat k)
    (D : EnvelopingModuleModel (diagonal C)) (F : FreeDiagonalSystem C) : BarDiagonalModel D F where
  module := bar F
  augmentation := augmentation D F
  cofibrant := cofibrant_bar F
  trivialFibration := trivialFibration D F
  termIso _ _ _ := Iso.refl _
  differential_eq := by
    intro x y r
    exact (Category.comp_id _).trans ((total_d x y r).trans (Category.id_comp _).symm)
  augmentation_eq := by
    intro x y r
    have h : moduleComponent (augmentation D F) (moduleIndex C C x y) ≫
        (diagonalValueIso D x y).hom = aug x y := by
      exact (congrArg (· ≫ (diagonalValueIso D x y).hom) (component_augmentation x y D F)).trans
        (show (aug x y ≫ (diagonalValueIso D x y).inv) ≫ (diagonalValueIso D x y).hom =
          aug x y by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    exact (congrArg (fun f => f.f r) h).trans (Category.id_comp _).symm
  action_eq := by
    intro x x' y y' p r n v a z
    let X := moduleIndex C C x y
    rw [bar_map]
    have e := totalAction_put F n p a _ r (r + p + n) (r + p) rfl rfl rfl
      ((injectPath F n v X).f (r + n) z)
    have h := congrArg (fun f => f z) (colAction_inj F n v p a (r + n) (r + p + n) (by omega))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    rw [h] at e
    exact e

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
