/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Complexity
public import MathlibExt.ModelTheory.GroupLanguage
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Squarelike and discriminating groups

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 15.86 (D.
Spellman). UnsolvedMath record UM-00701174 (`KOU-15.86`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

First-order logic uses MathlibExt's `groupLanguage` (multiplication, inverse, identity) with the
canonical structure on a group. Universal equivalence compares the universal sentences
(`BoundedFormula.IsUniversal`: universal quantifiers in front of a quantifier-free formula), and
elementary equivalence is Mathlib's `ElementarilyEquivalent` (the same complete theory) for these
structures. Groups are taken in `Type`.

Transfer finite multiplication tables and inequations from the square into the group. The
resulting local maps pack two elements into one in an ultrapower. To make packing internal,
take functions of finitely many coordinates of an infinite sequence, modulo iterated ultrafilter
equality. Packing uses a fresh first coordinate. Finite dependence is preserved by Skolem
witnesses, so this group still has the complete theory of the original group.
-/

@[expose] public section

namespace MathlibExt.ModelTheory.SquarelikeDiscriminatingGroupKourovka15Problem86Wanted

open FirstOrder FirstOrder.Language

/-- `G` is discriminating: for every finite set of nontrivial elements of `G × G` some
homomorphism `G × G → G` maps none of them to `1`. -/
def IsDiscriminating (G : Type*) [Group G] : Prop :=
  ∀ S : Finset (G × G), (∀ x ∈ S, x ≠ 1) → ∃ f : G × G →* G, ∀ x ∈ S, f x ≠ 1

/-- `G` satisfies the first-order sentence `φ` of the language of groups. -/
def SatisfiesSentence (G : Type) [Group G] (φ : groupLanguage.Sentence) : Prop :=
  @Sentence.Realize groupLanguage G (groupLanguageStructure G) φ

/-- `G` and `H` satisfy the same universal sentences of the language of groups. -/
def UniversallyEquivalent (G H : Type) [Group G] [Group H] : Prop :=
  ∀ φ : groupLanguage.Sentence, BoundedFormula.IsUniversal φ →
    (SatisfiesSentence G φ ↔ SatisfiesSentence H φ)

/-- Kourovka 15.86 (D. Spellman): every squarelike group (one universally equivalent to a
discriminating group) is elementarily equivalent to a discriminating group. -/
def squarelikeElementarilyEquivalentToDiscriminating : Prop :=
  ∀ (G : Type) [Group G],
    (∃ (D : Type) (_ : Group D), IsDiscriminating D ∧ UniversallyEquivalent G D) →
      ∃ (D : Type) (_ : Group D), IsDiscriminating D ∧
        (letI := groupLanguageStructure G; letI := groupLanguageStructure D;
          groupLanguage.ElementarilyEquivalent G D)

noncomputable section

open Filter

attribute [local instance] groupLanguageStructure

private def Table {J A B : Type} [Mul A] [Mul B] (v : J → A) (w : J → B) : Prop :=
  (∀ i j, v i ≠ v j → w i ≠ w j) ∧ (∀ i j k, v i * v j = v k → w i * w j = w k)

private abbrev BF (n : ℕ) := groupLanguage.BoundedFormula Empty n

private def bv {n : ℕ} (i : Fin n) : groupLanguage.Term (Empty ⊕ Fin n) := .var (.inr i)

private noncomputable def tableFormula {n : ℕ} {A : Type} [Group A] (v : Fin n → A) : BF n := by
  classical
  exact (BoundedFormula.iInf fun ij : Fin n × Fin n => if v ij.1 ≠ v ij.2 then
    ((bv ij.1).bdEqual (bv ij.2)).not else ⊤) ⊓
    (BoundedFormula.iInf fun p : Fin n × Fin n × Fin n => if v p.1 * v p.2.1 = v p.2.2 then
      (Term.func GroupFunction.mul ![bv p.1, bv p.2.1]).bdEqual (bv p.2.2) else ⊤)

private theorem qfInf {n : ℕ} {J : Type} [Finite J] (f : J → BF n) (h : ∀ j, (f j).IsQF) :
    (BoundedFormula.iInf f).IsQF := by
  classical
  have aux (l : List J) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons j l ih => exact (h j).inf ih
  exact aux _

private theorem table_qf {n : ℕ} {A : Type} [Group A] (v : Fin n → A) : (tableFormula v).IsQF := by
  classical
  apply BoundedFormula.IsQF.inf <;> apply qfInf <;> intro p <;> split
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  · exact BoundedFormula.IsQF.top
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · exact BoundedFormula.IsQF.top

private theorem realize_table {A B : Type} [Group A] [Group B] {n : ℕ} (v : Fin n → A)
    (w : Fin n → B) : (tableFormula v).Realize default w ↔ Table v w := by
  classical
  simp only [tableFormula, BoundedFormula.realize_inf, BoundedFormula.realize_iInf, Prod.forall]
  constructor
  · rintro ⟨hd, hm⟩
    constructor
    · intro i j h
      specialize hd i j
      split at hd
      · exact hd
      · contradiction
    · intro i j k h
      specialize hm i j k
      split at hm
      · exact hm
      · contradiction
  · rintro ⟨hd, hm⟩
    constructor
    · intro i j
      split
      · exact hd i j ‹_›
      · exact BoundedFormula.realize_top.mpr trivial
    · intro i j k
      split
      · exact hm i j k ‹_›
      · exact BoundedFormula.realize_top.mpr trivial

private theorem universal_alls {n : ℕ} {p : BF n} (h : p.IsUniversal) : p.alls.IsUniversal := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (.all h)

private theorem transferFin {A B : Type} [Group A] [Group B] (h : UniversallyEquivalent A B)
    {n : ℕ} (v : Fin n → A) : ∃ w : Fin n → B, Table v w := by
  classical
  by_contra! hn
  let p := tableFormula v
  have bad : SatisfiesSentence B p.not.alls := BoundedFormula.realize_alls.mpr fun w =>
    BoundedFormula.realize_not.mpr fun hw => hn w ((realize_table v w).mp hw)
  have ha := (h _ (universal_alls (table_qf v).not.isUniversal)).mpr bad
  exact BoundedFormula.realize_not.mp (BoundedFormula.realize_alls.mp ha v)
    ((realize_table v v).mpr ⟨fun _ _ => id, fun _ _ _ => id⟩)

private theorem transferTable {J A B : Type} [Finite J] [Group A] [Group B]
    (h : UniversallyEquivalent A B) (v : J → A) : ∃ w : J → B, Table v w := by
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin J
  obtain ⟨w, hd, hm⟩ := transferFin h (v ∘ e.symm)
  refine ⟨w ∘ e, fun i j h => hd (e i) (e j) (by simpa using h), fun i j k h => ?_⟩
  exact hm (e i) (e j) (e k) (by simpa using h)

private theorem squareTable {J G D : Type} [Finite J] [Group G] [Group D]
    (hD : IsDiscriminating D) (h : UniversallyEquivalent G D) (v : J → G × G) :
    ∃ w : J → G, Table v w := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨a, ha, ma⟩ := transferTable h (Prod.fst ∘ v)
  obtain ⟨b, hb, mb⟩ := transferTable h (Prod.snd ∘ v)
  let z (i : J) := (a i, b i)
  let S := ((Finset.univ : Finset (J × J)).image fun p => z p.1 / z p.2).erase 1
  obtain ⟨f, hf⟩ := hD S fun _ hx => Finset.ne_of_mem_erase hx
  have hs (i j : J) (hne : v i ≠ v j) : f (z i) ≠ f (z j) := by
    have hzij : z i ≠ z j := fun he => hne (Prod.ext
      (by by_contra hn; exact ha i j hn (congrArg Prod.fst he))
      (by by_contra hn; exact hb i j hn (congrArg Prod.snd he)))
    have hmem : z i / z j ∈ S := Finset.mem_erase.mpr ⟨div_ne_one.mpr hzij,
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
    intro he
    exact hf _ hmem (by rw [map_div]; exact div_eq_one.mpr he)
  have hm (i j k : J) (he : v i * v j = v k) : f (z i) * f (z j) = f (z k) := by
    rw [← map_mul]
    exact congrArg f (Prod.ext (ma i j k (congrArg Prod.fst he)) (mb i j k (congrArg Prod.snd he)))
  obtain ⟨w, hw, mw⟩ := transferTable (fun φ hp => (h φ hp).symm) (f ∘ z)
  exact ⟨w, fun i j hij => hw i j (hs i j hij), fun i j k hij => mw i j k (hm i j k hij)⟩

private theorem localPacking {G D : Type} [Group G] [Group D] (hD : IsDiscriminating D)
    (h : UniversallyEquivalent G D) :
    ∃ (I : Type) (_ : Inhabited I) (U : Ultrafilter I) (q : G × G → I → G),
      (∀ a b, ∀ᶠ i in U, q (a * b) i = q a i * q b i) ∧
      (∀ a b, a ≠ b → ∀ᶠ i in U, q a i ≠ q b i) := by
  classical
  let U : Ultrafilter (Finset (G × G)) := Ultrafilter.of atTop
  choose w hw using fun s : Finset (G × G) => squareTable hD h (fun j : s => j.val)
  let q (x : G × G) (s : Finset (G × G)) := if hx : x ∈ s then w s ⟨x, hx⟩ else 1
  have mem (x : G × G) : ∀ᶠ s : Finset (G × G) in (U : Filter (Finset (G × G))), x ∈ s :=
    (eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)
  refine ⟨Finset (G × G), inferInstance, U, q, ?_, ?_⟩
  · intro a b
    filter_upwards [mem a, mem b, mem (a * b)] with s ha hb hab
    simpa [q, ha, hb, hab] using
      ((hw s).2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨a * b, hab⟩ rfl).symm
  · intro a b hne
    filter_upwards [mem a, mem b] with s ha hb
    simpa [q, ha, hb] using (hw s).1 ⟨a, ha⟩ ⟨b, hb⟩ hne

-- Finite-coordinate functions and the ultrafilter that evaluates them from the first
-- coordinate outwards. A predicate of width n has stabilized after n integrations.
private abbrev Seq (I : Type) := ℕ → I

private def Width {I X : Type} (n : ℕ) (f : Seq I → X) : Prop :=
  ∀ s t, (∀ i < n, s i = t i) → f s = f t

private def Cyl {I X : Type} (f : Seq I → X) : Prop := ∃ n, Width n f

private theorem width_mono {I X : Type} {f : Seq I → X} {m n : ℕ} (h : Width m f) (hm : m ≤ n) :
    Width n f := fun s t he => h s t (fun i hi => he i (hi.trans_le hm))

private theorem cyl₂ {I X Y Z : Type} {f : Seq I → X} {g : Seq I → Y} (hf : Cyl f) (hg : Cyl g)
    (op : X → Y → Z) : Cyl (fun s => op (f s) (g s)) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  exact ⟨max m n, fun s t e => congrArg₂ op (width_mono hm (le_max_left m n) s t e)
    (width_mono hn (le_max_right m n) s t e)⟩

private theorem cylTuple {I X Y : Type} {n : ℕ} (x : Fin n → Seq I → X) (hx : ∀ j, Cyl (x j))
    (op : (Fin n → X) → Y) : Cyl (fun s => op (fun j => x j s)) := by
  classical
  choose k hk using hx
  exact ⟨Finset.univ.sup k, fun s t e => congrArg op (funext fun j => width_mono (hk j)
    (Finset.le_sup (Finset.mem_univ j)) s t e)⟩

private def prepend {I : Type} (i : I) (s : Seq I) : Seq I := fun n => Nat.casesOn n i s

private def peel {I : Type} (U : Ultrafilter I) (p : Seq I → Prop) (s : Seq I) : Prop :=
  ∀ᶠ i in U, p (prepend i s)

private theorem peelWidth {I : Type} {n : ℕ} (U : Ultrafilter I) {p : Seq I → Prop}
    (h : Width (n + 1) p) : Width n (peel U p) := by
  intro s t he
  apply propext
  apply eventually_congr
  apply Eventually.of_forall
  intro i
  apply Eq.to_iff
  apply h
  intro j hj
  cases j with
  | zero => rfl
  | succ j => exact he j (Nat.lt_of_succ_lt_succ hj)

private def stage {I : Type} (U : Ultrafilter I) : ℕ → Seq I → Ultrafilter (Seq I)
  | 0, s => pure s
  | n + 1, s => (stage U n s).bind fun t => U.map fun i => prepend i t

private theorem stable {I : Type} (U : Ultrafilter I) {n : ℕ} {p : Seq I → Prop} (hp : Width n p)
    (m : ℕ) (hm : n ≤ m) (s t : Seq I) :
    (∀ᶠ x in stage U m s, p x) ↔ ∀ᶠ x in stage U n t, p x := by
  induction n generalizing p m with
  | zero =>
    have he (x : Seq I) : p x ↔ p t := (hp x t (by simp)).to_iff
    simp only [he, eventually_const]
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact ih (peelWidth U hp) m (by omega)

private def streamFilter {I : Type} [Inhabited I] (U : Ultrafilter I) : Ultrafilter (Seq I) :=
  (Ultrafilter.of (atTop : Filter ℕ)).bind fun n => stage U n default

private theorem cylinderEvent {I : Type} [Inhabited I] (U : Ultrafilter I) {n : ℕ}
    {p : Seq I → Prop} (hp : Width n p) :
    (∀ᶠ s in streamFilter U, p s) ↔ ∀ᶠ s in stage U n default, p s := by
  change (∀ᶠ m in Ultrafilter.of (atTop : Filter ℕ), ∀ᶠ s in stage U m default, p s) ↔ _
  have hn := (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
  exact (eventually_congr (hn.mono fun m hm => stable U hp m hm default default)).trans
    eventually_const

private theorem freshEvent {I : Type} [Inhabited I] (U : Ultrafilter I) {p : Seq I → Prop}
    (hp : Cyl p) : (∀ᶠ s in streamFilter U, p s) ↔ ∀ᶠ s in streamFilter U, peel U p s := by
  obtain ⟨n, hn⟩ := hp
  have hn' := width_mono hn (Nat.le_succ n)
  exact (cylinderEvent U hn').trans (cylinderEvent U (peelWidth U hn')).symm

private def raw (I G : Type) [Group G] : Subgroup (Seq I → G) where
  carrier := {f | Cyl f}
  one_mem' := ⟨0, fun _ _ _ => rfl⟩
  mul_mem' := fun hf hg => cyl₂ hf hg (· * ·)
  inv_mem' := fun ⟨n, hn⟩ => ⟨n, fun s t e => congrArg Inv.inv (hn s t e)⟩

private def toGerm {I G : Type} [Inhabited I] [Group G] (U : Ultrafilter I) :
    raw I G →* Germ (streamFilter U : Filter (Seq I)) G :=
  MonoidHom.mk' (fun x => Germ.ofFun x.val) (fun _ _ => rfl)

private abbrev model {I : Type} [Inhabited I] (U : Ultrafilter I) (G : Type) [Group G] :=
  (toGerm (G := G) U).range

private abbrev cls {I G : Type} [Inhabited I] [Group G] (U : Ultrafilter I) :
    raw I G →* model U G := (toGerm (G := G) U).rangeRestrict

private theorem cls_eq {I G : Type} [Inhabited I] [Group G] (U : Ultrafilter I) (a b : raw I G) :
    cls U a = cls U b ↔ ∀ᶠ s in streamFilter U, a.val s = b.val s :=
  Subtype.ext_iff.trans (show Germ.ofFun (l := (streamFilter U : Filter (Seq I))) a.val =
    Germ.ofFun b.val ↔ _ from Germ.coe_eq)

private theorem termMap {A B J : Type} [Group A] [Group B] (f : A →* B) (t : groupLanguage.Term J)
    (v : J → A) : t.realize (f ∘ v) = f (t.realize v) := by
  let F : A →[groupLanguage] B := {
    toFun := f
    map_fun' := by
      intro n g x
      cases g with
      | one => exact map_one f
      | inv => exact map_inv f _
      | mul => exact map_mul f _ _
    map_rel' := fun {_} r => nomatch r }
  exact HomClass.realize_term F

private def ev {I G : Type} [Group G] (s : Seq I) : raw I G →* G :=
  MonoidHom.mk' (fun a => a.val s) (fun _ _ => rfl)

private theorem termTuple {A B : Type} [Group A] [Group B] {n : ℕ} (f : A →* B)
    (t : groupLanguage.Term (Empty ⊕ Fin n)) (xs : Fin n → A) :
    t.realize (Sum.elim default (f ∘ xs)) = f (t.realize (Sum.elim default xs)) := by
  convert termMap f t (Sum.elim default xs) using 1
  congr 1
  funext j
  cases j with
  | inl a => exact a.elim
  | inr i => rfl

private theorem cylinderLos {I G : Type} [Inhabited I] [Group G] (U : Ultrafilter I) {n : ℕ}
    (p : BF n) (x : Fin n → raw I G) :
    p.Realize default (cls U ∘ x) ↔ ∀ᶠ s in streamFilter U, p.Realize default (ev s ∘ x) := by
  induction p with
  | falsum => exact eventually_const.symm
  | equal a b =>
    simp only [BoundedFormula.Realize, termTuple]
    exact cls_eq U _ _
  | rel r => exact nomatch r
  | imp p q ih jh => exact (imp_congr (ih x) (jh x)).trans Ultrafilter.eventually_imp.symm
  | @all n p ih =>
    simp only [BoundedFormula.realize_all]
    have step (b : raw I G) :
        p.Realize default (Fin.snoc (cls U ∘ x) (cls U b)) ↔
          ∀ᶠ s in streamFilter U, p.Realize default (Fin.snoc (ev s ∘ x) (ev s b)) := by
      simpa only [Fin.comp_snoc] using ih (Fin.snoc x b)
    constructor
    · intro h
      by_contra hn
      have bad := Ultrafilter.eventually_not.mpr hn
      let pick (v : Fin n → G) := Classical.epsilon (fun a : G => ¬p.Realize default (Fin.snoc v a))
      let b : raw I G := ⟨fun s => pick (ev s ∘ x), cylTuple (fun j => (x j).val)
        (fun j => (x j).property) pick⟩
      obtain ⟨s, hs, hbad⟩ := (((step b).mp (h _)).and bad).exists
      exact (Classical.epsilon_spec (not_forall.mp hbad)) hs
    · intro h a
      obtain ⟨b, hb⟩ := a.property
      have he : cls U b = a := Subtype.ext hb
      rw [← he]
      exact (step b).mpr (h.mono fun s hs => hs _)

private theorem sameTheory {I G : Type} [Inhabited I] [Group G] (U : Ultrafilter I) :
    groupLanguage.ElementarilyEquivalent G (model U G) := by
  apply elementarilyEquivalent_iff.mpr
  intro p
  have ht := cylinderLos (G := G) U p (default : Fin 0 → raw I G)
  simpa only [Unique.eq_default (cls U ∘ (default : Fin 0 → raw I G)),
    Unique.eq_default (ev _ ∘ (default : Fin 0 → raw I G)), eventually_const,
    Sentence.Realize, Formula.Realize] using ht.symm

private def packed {I G : Type} [Group G] (q : G × G → I → G) (a b : raw I G) : raw I G := by
  refine ⟨fun s => q (a.val (s ∘ Nat.succ), b.val (s ∘ Nat.succ)) (s 0), ?_⟩
  obtain ⟨n, hn⟩ := cyl₂ a.property b.property Prod.mk
  refine ⟨n + 1, fun s t h => ?_⟩
  have he := hn (s ∘ Nat.succ) (t ∘ Nat.succ) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
  exact congrArg₂ q he (h 0 (Nat.zero_lt_succ n))

private theorem packingHom {I G : Type} [Inhabited I] [Group G] (U : Ultrafilter I)
    (q : G × G → I → G) (hm : ∀ a b, ∀ᶠ i in U, q (a * b) i = q a i * q b i)
    (hd : ∀ a b, a ≠ b → ∀ᶠ i in U, q a i ≠ q b i) :
    ∃ f : model U G × model U G →* model U G, Function.Injective f := by
  classical
  have eqv (a b c d : raw I G) : cls U (packed q a b) = cls U (packed q c d) ↔
      cls U a = cls U c ∧ cls U b = cls U d := by
    rw [cls_eq, cls_eq, cls_eq, ← eventually_and]
    apply (freshEvent U (cyl₂ (packed q a b).property (packed q c d).property Eq)).trans
    apply eventually_congr
    apply Eventually.of_forall
    intro s
    change (∀ᶠ i in U, q (a.val s, b.val s) i = q (c.val s, d.val s) i) ↔ _
    by_cases h : (a.val s, b.val s) = (c.val s, d.val s)
    · exact iff_of_true (Eventually.of_forall fun i => congrArg (fun z => q z i) h)
        ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact iff_of_false (Ultrafilter.eventually_not.mp (hd _ _ h))
        (fun he => h (Prod.ext he.1 he.2))
  have mul (a b c d : raw I G) : cls U (packed q (a * c) (b * d)) =
      cls U (packed q a b) * cls U (packed q c d) := by
    rw [← map_mul, cls_eq]
    apply (freshEvent U (cyl₂ (packed q (a * c) (b * d)).property
      ((packed q a b * packed q c d : raw I G).property) Eq)).mpr
    exact Eventually.of_forall fun s => hm (a.val s, b.val s) (c.val s, d.val s)
  have sur (x : model U G) : ∃ a : raw I G, cls U a = x := by
    obtain ⟨a, ha⟩ := x.property
    exact ⟨a, Subtype.ext ha⟩
  let repr (x : model U G) := (sur x).choose
  have hr (x : model U G) : cls U (repr x) = x := (sur x).choose_spec
  let F (p : model U G × model U G) := cls U (packed q (repr p.1) (repr p.2))
  have spec (a b : raw I G) : F (cls U a, cls U b) = cls U (packed q a b) :=
    (eqv ..).mpr ⟨hr _, hr _⟩
  have mult (x y : model U G × model U G) : F (x * y) = F x * F y := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro (sur x.1) (sur x.2)
    obtain ⟨⟨c, hc⟩, ⟨d, he⟩⟩ := And.intro (sur y.1) (sur y.2)
    have hx : x = (cls U a, cls U b) := Prod.ext ha.symm hb.symm
    have hy : y = (cls U c, cls U d) := Prod.ext hc.symm he.symm
    rw [hx, hy]
    change F (cls U a * cls U c, cls U b * cls U d) = _
    rw [← map_mul, ← map_mul, spec, spec, spec, mul]
  refine ⟨MonoidHom.mk' F mult, ?_⟩
  intro x y hxy
  obtain ⟨h₁, h₂⟩ := (eqv (repr x.1) (repr x.2) (repr y.1) (repr y.2)).mp hxy
  exact Prod.ext (by simpa only [hr] using h₁) (by simpa only [hr] using h₂)

/--
Resolved true: Belegradek proved that every square-like group is elementarily equivalent to a
countable discriminating group (see also Fine, Gaglione and Spellman); the Kourovka Archive answers
15.86 "Yes, it must". Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 15.86 (D. Spellman); resolution: O. Belegradek, Discriminating and square-like groups, J.
Group Theory 7 (2004), no. 4, 521-532; B. Fine, A. M. Gaglione and D. Spellman, Arch. Math. 83
(2004), no. 2, 106-112, Belegradek, abstract (any square-like group is elementarily equivalent to a
countable discriminating group); Kourovka Archive, Problem 15.86 (answer: Yes, it must).
-/
public theorem squarelikeElementarilyEquivalentToDiscriminating_holds :
    squarelikeElementarilyEquivalentToDiscriminating := by
  rintro G _ ⟨D, _, hD, h⟩
  obtain ⟨I, _, U, q, hm, hd⟩ := localPacking hD h
  obtain ⟨f, hf⟩ := packingHom U q hm hd
  exact ⟨model U G, inferInstance, fun _ hS => ⟨f, fun x hx he => hS x hx
    (hf (he.trans (map_one f).symm))⟩, sameTheory U⟩

end

end MathlibExt.ModelTheory.SquarelikeDiscriminatingGroupKourovka15Problem86Wanted
