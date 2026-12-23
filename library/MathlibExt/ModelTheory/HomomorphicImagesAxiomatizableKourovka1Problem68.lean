/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.GroupLanguage
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# First-order axiomatizability and quotients of groups

Suppose a first-order theory defines a class `𝔎` of groups. Can a first-order theory also
define the class `Q𝔎` of all quotients of groups in `𝔎`? We give a counterexample.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.68 (A.
Tarski; Yu. I. Merzlyakov) (not read; unverified).
UnsolvedMath record UM-00700059 (`KOU-1.68`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A class of groups is a predicate on groups in `Type`; it is axiomatizable if it is the class of
models of some first-order theory of the language of groups `groupLanguage` (MathlibExt), with the
canonical structures. `Q𝔎` consists of the groups that are images of surjective homomorphisms from
groups in `𝔎`.
-/

@[expose] public section

namespace MathlibExt.ModelTheory.HomomorphicImagesAxiomatizableKourovka1Problem68Wanted

/-- The group `G`, with its canonical structure for the first-order language of groups, is a model
of the theory `T`. -/
def IsModel (T : FirstOrder.Language.groupLanguage.Theory) (G : Type) [Group G] : Prop :=
  letI := FirstOrder.Language.groupLanguageStructure G
  FirstOrder.Language.Theory.Model G T

/-- The class `K` of groups is axiomatizable: it is the class of models of some first-order theory
of the language of groups. -/
def IsAxiomatizable (K : ∀ (G : Type) [Group G], Prop) : Prop :=
  ∃ T : FirstOrder.Language.groupLanguage.Theory, ∀ (G : Type) [Group G], K G ↔ IsModel T G

/-- The class `QK` of homomorphic images of groups in `K`. -/
def homomorphicImages (K : ∀ (G : Type) [Group G], Prop) (G : Type) [Group G] : Prop :=
  ∃ (H : Type) (_ : Group H) (f : H →* G), K H ∧ Function.Surjective f

/-- The assertion that taking all quotients of groups in a class preserves first-order
axiomatizability in the language of groups (Kourovka Problem 1.68). -/
def homomorphicImagesOfAxiomatizableClassAxiomatizable : Prop :=
  ∀ K : ∀ (G : Type) [Group G], Prop, IsAxiomatizable K → IsAxiomatizable (homomorphicImages K)

noncomputable section

open FirstOrder FirstOrder.Language Filter

private def ExampleClass (G : Type) [Group G] : Prop :=
  (∀ x ∈ Subgroup.center G, ∃ y ∈ Subgroup.center G, y * y * y = x) ∧
  (∀ x : G, ∃ c y z : G, c ∈ Subgroup.center G ∧ c * (y * y) * (z * z) = x)

private abbrev Z := Multiplicative ℤ
private abbrev A := Germ (hyperfilter ℕ : Filter ℕ) Z

private abbrev GTerm (n : ℕ) := groupLanguage.Term (Empty ⊕ Fin n)

private def v {n : ℕ} (i : Fin n) : GTerm n := .var (.inr i)

private def mul {n : ℕ} (x y : GTerm n) : GTerm n := .func GroupFunction.mul ![x, y]

private def centralFormula {n : ℕ} (i : Fin n) : groupLanguage.BoundedFormula Empty n :=
  .all ((mul (v (Fin.last n)) (v i.castSucc)).bdEqual (mul (v i.castSucc) (v (Fin.last n))))

private def rootSentence : groupLanguage.Sentence :=
  .all ((centralFormula 0).imp (.ex (centralFormula 1 ⊓
    (mul (mul (v 1) (v 1)) (v 1)).bdEqual (v 0))))

private def coverSentence : groupLanguage.Sentence :=
  .all (.ex (.ex (.ex (centralFormula 1 ⊓
    (mul (mul (v 1) (mul (v 2) (v 2))) (mul (v 3) (v 3))).bdEqual (v 0)))))

private theorem axiomatizable_example : IsAxiomatizable ExampleClass := by
  refine ⟨{rootSentence, coverSentence}, fun G _ => ?_⟩
  let _ := groupLanguageStructure G
  change ExampleClass G ↔ G ⊨ ({rootSentence, coverSentence} : groupLanguage.Theory)
  rw [Theory.model_insert_iff, Theory.model_singleton_iff]
  simp only [rootSentence, coverSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, centralFormula, ExampleClass, Subgroup.mem_center_iff]
  rfl

private theorem not_image_int : ¬ homomorphicImages ExampleClass Z := by
  rintro ⟨H, _, f, ⟨roots, cover⟩, hf⟩
  have zero (x : H) (hx : x ∈ Subgroup.center H) : (f x).toAdd = 0 := by
    induction n : (f x).toAdd.natAbs using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_contra hn
      obtain ⟨y, hy, eq⟩ := roots x hx
      have h := congrArg (fun t => (f t).toAdd) eq
      simp only [map_mul, toAdd_mul] at h
      have hzero := ih (f y).toAdd.natAbs (by omega) y hy rfl
      omega
  obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd 1)
  obtain ⟨c, y, z, hc, rfl⟩ := cover x
  have h := congrArg Multiplicative.toAdd hx
  simp only [map_mul, toAdd_mul, toAdd_ofAdd, zero c hc] at h
  omega

private def chains (p : ℕ) : Subgroup (ℕ → A) where
  carrier := {a | ∀ k, a (k + 1) ^ p = a k}
  one_mem' k := one_pow _
  mul_mem' {a b} ha hb k := by
    change (a (k + 1) * b (k + 1)) ^ p = a k * b k
    rw [mul_pow, ha k, hb k]
  inv_mem' {a} ha k := by
    change (a (k + 1))⁻¹ ^ p = (a k)⁻¹
    rw [inv_pow, ha k]

private theorem chains_root (p : ℕ) (x : chains p) : ∃ y : chains p, y ^ p = x := by
  refine ⟨⟨fun k => x.val (k + 1), fun k => x.property (k + 1)⟩, ?_⟩
  apply Subtype.ext
  funext k
  rw [Subgroup.coe_pow, Pi.pow_apply]
  exact x.property k

private def powerChain (p : ℕ) (f : ℕ → Z) : chains p where
  val k := Germ.ofFun fun n => f n ^ (p ^ (n - k))
  property k := by
    rw [← Germ.coe_pow]
    apply Germ.coe_eq.mpr
    filter_upwards [(eventually_ge_atTop (k + 1)).filter_mono Nat.hyperfilter_le_atTop]
      with n hn
    change (f n ^ (p ^ (n - (k + 1)))) ^ p = f n ^ (p ^ (n - k))
    rw [← pow_mul, ← pow_succ, show n - (k + 1) + 1 = n - k by omega]

private theorem split_germ (x : A) :
    ∃ (a : chains 3) (b : chains 2), a.val 0 * b.val 0 = x := by
  refine Germ.inductionOn x fun f => ?_
  have hc : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by decide⟩
  have h (n : ℕ) : ∃ u v : ℤ, u * 3 ^ n + v * 2 ^ n = 1 := hc.pow
  choose u v huv using h
  refine ⟨powerChain 3 (fun n => f n ^ u n), powerChain 2 (fun n => f n ^ v n), ?_⟩
  simp only [powerChain, Nat.sub_zero, ← Germ.coe_mul]
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun n => ?_
  change (f n ^ u n) ^ (3 ^ n : ℕ) * (f n ^ v n) ^ (2 ^ n : ℕ) = f n
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, huv, zpow_one]

private abbrev Lamp := Multiplicative (ZMod 5)
private abbrev W := Lamp ≀ᵣ (chains 2)

private theorem central_fifth (x : W) (hx : x ∈ Subgroup.center W) : x ^ 5 = 1 := by
  classical
  have hr : x.right = 1 := by
    by_contra hn
    let d : Lamp := Multiplicative.ofAdd 1
    let y : W := ⟨fun i => if i = 1 then d else 1, 1⟩
    have h := congrArg (fun z : W => z.left 1) (Subgroup.mem_center_iff.mp hx y)
    apply (show d ≠ 1 by decide)
    simpa [y, hn] using h.symm
  have exp : ∀ d : Lamp, d * d * d * d * d = 1 := by decide
  apply RegularWreathProduct.ext
  · funext q
    simp [pow_succ, hr, exp]
  · simp [pow_succ, hr]

private theorem wreath_squares (x : W) : ∃ y z : W, y * y * (z * z) = x := by
  obtain ⟨b, hb⟩ := chains_root 2 x.right
  have exp : ∀ d : Lamp, d ^ 3 * d ^ 3 = d := by decide
  refine ⟨⟨fun i => (x.left i) ^ 3, 1⟩, ⟨1, b⟩, ?_⟩
  apply RegularWreathProduct.ext
  · funext q
    simp [exp]
  · simpa [sq] using hb

private theorem example_product : ExampleClass (chains 3 × W) := by
  simp only [ExampleClass, Subgroup.center_prod, Subgroup.mem_prod, Subgroup.center_eq_top
    (G := chains 3), Subgroup.mem_top, true_and]
  constructor
  · rintro ⟨a, x⟩ (hx : x ∈ Subgroup.center W)
    obtain ⟨b, hb⟩ := chains_root 3 a
    refine ⟨(b, x ^ 2), (Subgroup.center W).pow_mem hx 2, Prod.ext ?_ ?_⟩
    · change b * b * b = a
      simpa [pow_succ] using hb
    · change x ^ 2 * x ^ 2 * x ^ 2 = x
      rw [← pow_add, ← pow_add, show 2 + 2 + 2 = 5 + 1 by rfl, pow_succ, central_fifth x hx,
        one_mul]
  · rintro ⟨a, x⟩
    obtain ⟨y, z, hyz⟩ := wreath_squares x
    exact ⟨(a, 1), (1, y), (1, z), (Subgroup.center W).one_mem, by simp [hyz]⟩

private theorem image_ultrapower : homomorphicImages ExampleClass A := by
  let f : chains 3 × W →* A := MonoidHom.mk' (fun x => x.1.val 0 * x.2.right.val 0)
    fun x y => mul_mul_mul_comm (x.1.val 0) (y.1.val 0) (x.2.right.val 0) (y.2.right.val 0)
  refine ⟨_, _, f, example_product, fun x => ?_⟩
  obtain ⟨a, b, h⟩ := split_germ x
  exact ⟨(a, ⟨1, b⟩), h⟩

private theorem transfer (T : groupLanguage.Theory) : IsModel T A → IsModel T Z := by
  let _ := groupLanguageStructure Z
  let S : groupLanguage.Structure A :=
    Ultraproduct.«structure» (M := fun _ : ℕ => Z) (u := hyperfilter ℕ)
  have e : groupLanguageStructure A = S := by
    apply Structure.ext
    · funext n f x
      have reps (i : Fin n) : ∃ a : ℕ → Z, (a : A) = x i := by
        exact Germ.inductionOn (x i) fun a => ⟨a, rfl⟩
      choose a ha using reps
      rw [← funext ha]
      refine Eq.trans ?_ (Ultraproduct.funMap_cast (M := fun _ : ℕ => Z)
        (u := hyperfilter ℕ) f a).symm
      cases f <;> rfl
    · funext n r
      exact nomatch r
  intro h
  unfold IsModel at h
  rw [e] at h
  refine ⟨fun φ hφ => ?_⟩
  exact eventually_const.mp ((Ultraproduct.sentence_realize (M := fun _ : ℕ => Z)
    (u := hyperfilter ℕ) φ).mp (h.realize_of_mem φ hφ))

/--
For some first-order theory of groups, the class of all quotients of its models is not
first-order axiomatizable.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.68 (A.
Tarski; Yu. I. Merzlyakov) (not read; unverified).
Resolution: F. Clare, Algebra Universalis 5 (1975), 120–124.
-/
public theorem homomorphicImagesOfAxiomatizableClassAxiomatizable_refuted :
    ¬ homomorphicImagesOfAxiomatizableClassAxiomatizable := by
  intro h
  obtain ⟨T, hT⟩ := h ExampleClass axiomatizable_example
  exact not_image_int ((hT Z).mpr (transfer T ((hT A).mp image_ultrapower)))

end

end MathlibExt.ModelTheory.HomomorphicImagesAxiomatizableKourovka1Problem68Wanted
