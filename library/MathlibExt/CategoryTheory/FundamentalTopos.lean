/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fundamental theorem of topos theory

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.CategoryTheory.FundamentalTopos` —
fundamental_topos_theory (manifest `manifests/problems/fundamental_topos_theory.toml`, rev 1,
submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.CategoryTheory.FundamentalToposWanted` namespace.
Mathematical
statements are unchanged. Source: F. W. Lawvere & M. Tierney (elementary topos, 1970); see S. Mac
Lane & I. Moerdijk, *Sheaves in Geometry and Logic*, IV.7. Knill, *Some fundamental theorems in
mathematics*, §54.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs

/-!
# The fundamental theorem of topos theory

`fundamental_topos_theory` states that every slice of an elementary topos is an elementary topos.
-/

@[expose] public section

namespace MathlibExt.CategoryTheory.FundamentalToposWanted
namespace ToposTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits

/-- **Elementary topos.** A category $E$ is an elementary topos if it has all finite limits, it
admits a cartesian monoidal structure for which it is monoidal closed (that is, $E$ is cartesian
closed), and it has a subobject classifier. -/
def IsTopos (E : Type*) [Category E] : Prop :=
  HasFiniteLimits E ∧
  ∃ cm : CartesianMonoidalCategory E,
    (letI : MonoidalCategory E := cm.toMonoidalCategory
     Nonempty (MonoidalClosed E)) ∧
    HasSubobjectClassifier E

section Helpers

variable {E : Type*} [Category E] [HasFiniteLimits E]

private lemma classifier_product_isPullback (c : Subobject.Classifier E) (X : E) :
    IsPullback (prod.lift (𝟙 X) (c.χ₀ X ≫ c.truth)) (c.χ₀ X)
      (prod.snd : X ⨯ c.Ω ⟶ c.Ω) c.truth := by
  refine IsPullback.mk' (by simp) ?_ ?_
  · intro T f g h _
    simpa using congrArg (fun k ↦ k ≫ prod.fst) h
  · intro T a b hab
    refine ⟨a ≫ prod.fst, ?_, ?_⟩
    · apply prod.hom_ext
      · simp
      · have h : a ≫ prod.fst ≫ c.χ₀ X = b := c.isTerminalΩ₀.hom_ext _ _
        simpa only [Category.assoc, prod.lift_snd] using
          (congrArg (fun k ↦ k ≫ c.truth) h).trans hab.symm
    · exact c.isTerminalΩ₀.hom_ext _ _

private noncomputable def sliceClassifier (c : Subobject.Classifier E) (X : E) :
    Subobject.Classifier (Over X) where
  Ω₀ := Over.mk (𝟙 X)
  Ω := Over.mk (prod.fst : X ⨯ c.Ω ⟶ X)
  truth := Over.homMk (prod.lift (𝟙 X) (c.χ₀ X ≫ c.truth)) (by simp)
  mono_truth := by
    have : Mono (prod.lift (𝟙 X) (c.χ₀ X ≫ c.truth)) :=
      mono_of_mono_fac (by simp : prod.lift (𝟙 X) (c.χ₀ X ≫ c.truth) ≫ prod.fst = 𝟙 X)
    exact Over.mono_of_mono_left _
  χ₀ U := Over.homMk U.hom (by simp)
  χ {U V} m _ := Over.homMk (prod.lift V.hom (c.χ m.left)) (by simp)
  isPullback {U V} m _ := by
    apply IsPullback.of_map_of_faithful (Over.forget X)
    have h : IsPullback m.left (U.hom ≫ c.χ₀ X)
        (prod.lift V.hom (c.χ m.left) ≫ prod.snd) c.truth := by
      have ht : U.hom ≫ c.χ₀ X = c.χ₀ U.left := c.isTerminalΩ₀.hom_ext _ _
      simpa [ht] using c.isPullback m.left
    apply h.of_bot _ (classifier_product_isPullback c X)
    apply prod.hom_ext
    · simp
    · have ht : U.hom ≫ c.χ₀ X = c.χ₀ U.left := c.isTerminalΩ₀.hom_ext _ _
      simpa [← Category.assoc, ht] using (c.isPullback m.left).w
  uniq {U V} m _ χ₀' χ' hχ' := by
    have h := (hχ'.map (Over.forget X)).paste_vert (classifier_product_isPullback c X)
    have hc : χ'.left ≫ prod.snd = c.χ m.left := by
      apply c.uniq m.left (χ₀' := χ₀'.left ≫ c.χ₀ X)
      have ht : χ₀'.left ≫ c.χ₀ X = c.χ₀ U.left := c.isTerminalΩ₀.hom_ext _ _
      simpa [ht] using h
    apply Over.OverMorphism.ext
    apply prod.hom_ext
    · simpa using Over.w χ'
    · simpa using hc

private lemma slice_hasSubobjectClassifier (X : E) [HasSubobjectClassifier E] :
    HasSubobjectClassifier (Over X) :=
  ⟨HasSubobjectClassifier.exists_classifier.map (fun c ↦ sliceClassifier c X)⟩

section CartesianClosed

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

variable [CartesianMonoidalCategory E] [MonoidalClosed E]

private lemma family_equalizer (c : Subobject.Classifier E) {T Q S B : E}
    (m : S ⟶ T ⊗ Q) [Mono m] (f g : S ⟶ B) :
    ∃ (P : E) (i : P ⟶ Q) (_ : Mono i),
      (∀ {Z : E} (z : Z ⟶ S) (t : Z ⟶ P),
        z ≫ m ≫ snd T Q = t ≫ i → z ≫ f = z ≫ g) ∧
      (∀ {Z : E} (t : Z ⟶ Q),
        (∀ {W : E} (z : W ⟶ S) (a : W ⟶ Z),
          z ≫ m ≫ snd T Q = a ≫ t → z ≫ f = z ≫ g) →
        ∃ a : Z ⟶ P, a ≫ i = t) := by
  let k : equalizer f g ⟶ T ⊗ Q := equalizer.ι f g ≫ m
  let u : Q ⟶ (ihom T).obj c.Ω := curry (c.χ m)
  let v : Q ⟶ (ihom T).obj c.Ω := curry (c.χ k)
  let i : equalizer u v ⟶ Q := equalizer.ι u v
  have hi : (T ◁ i) ≫ c.χ m = (T ◁ i) ≫ c.χ k := by
    apply curry_injective
    simpa [u, v, ← curry_natural_left] using equalizer.condition u v
  refine ⟨equalizer u v, i, inferInstance, ?_, ?_⟩
  · intro Z z t hz
    have hm : lift (z ≫ m ≫ fst T Q) t ≫ (T ◁ i) = z ≫ m := by
      apply hom_ext <;> simp [hz]
    have hh : (z ≫ m) ≫ c.χ k = (z ≫ m) ≫ c.χ m := by
      rw [← hm]
      simpa only [Category.assoc] using
        congrArg (fun a ↦ lift (z ≫ m ≫ fst T Q) t ≫ a) hi.symm
    have hχ : (z ≫ m) ≫ c.χ k = c.χ₀ Z ≫ c.truth := calc
      _ = (z ≫ m) ≫ c.χ m := hh
      _ = (z ≫ c.χ₀ S) ≫ c.truth := by
        rw [Category.assoc, (c.isPullback m).w, ← Category.assoc]
      _ = c.χ₀ Z ≫ c.truth :=
        congrArg (fun a ↦ a ≫ c.truth) (c.isTerminalΩ₀.hom_ext _ _)
    let a : Z ⟶ equalizer f g := (c.isPullback k).lift (z ≫ m) (c.χ₀ Z) hχ
    have ha : a ≫ equalizer.ι f g = z := by
      apply (cancel_mono m).1
      simp [a, k, Category.assoc]
    rw [← ha, Category.assoc, equalizer.condition, ← Category.assoc, ha]
  · intro Z t ht
    let b : T ⊗ Z ⟶ T ⊗ Q := T ◁ t
    let p : pullback m b ⟶ S := pullback.fst m b
    let q : pullback m b ⟶ T ⊗ Z := pullback.snd m b
    have hp : p ≫ f = p ≫ g := by
      apply ht p (q ≫ snd T Z)
      simp only [p, q, ← Category.assoc, pullback.condition]
      simp [b]
    let a : pullback m b ⟶ equalizer f g := equalizer.lift p hp
    have hak : a ≫ k = q ≫ b := by
      simp [a, k, q, p, pullback.condition]
    have hsq : IsPullback q a b k := by
      refine IsPullback.mk' hak.symm ?_ ?_
      · intro W l l' hq _
        exact (cancel_mono q).1 hq
      · intro W l r hlr
        let w : W ⟶ pullback m b :=
          pullback.lift (r ≫ equalizer.ι f g) l (by simpa [k] using hlr.symm)
        refine ⟨w, by simp [w, q], ?_⟩
        apply (cancel_mono k).1
        simp only [Category.assoc, hak]
        simpa [w, q] using hlr
    have hm : IsPullback q p b m := (IsPullback.of_hasPullback m b).flip
    have h : b ≫ c.χ k = b ≫ c.χ m := by
      have hkχ : b ≫ c.χ k = c.χ q := by
        apply c.uniq q
        simpa using hsq.paste_vert (c.isPullback k)
      have hmχ : b ≫ c.χ m = c.χ q := by
        apply c.uniq q
        simpa using hm.paste_vert (c.isPullback m)
      exact hkχ.trans hmχ.symm
    have h' : t ≫ u = t ≫ v := by
      simpa [u, v, b, ← curry_natural_left] using congrArg curry h.symm
    exact ⟨equalizer.lift t h', equalizer.lift_ι t h'⟩

omit [HasFiniteLimits E] [MonoidalClosed E] in
private lemma graph_pullback {D N Z P B : E} {d : D ⟶ N} {m : D ⟶ Z}
    {r : N ⟶ P} {h : Z ⟶ P} (sq : IsPullback d m r h) (e : N ⟶ B) :
    IsPullback (lift (d ≫ e) m) d (B ◁ h) (lift e r) := by
  refine IsPullback.mk' (by apply hom_ext <;> simp [sq.w]) ?_ ?_
  · intro W a b h₁ h₂
    apply sq.hom_ext h₂
    simpa using congrArg (fun k ↦ k ≫ snd B Z) h₁
  · intro W a b hab
    have hs : b ≫ r = (a ≫ snd B Z) ≫ h := by
      simpa using congrArg (fun k ↦ k ≫ snd B P) hab.symm
    let w := sq.lift b (a ≫ snd B Z) hs
    refine ⟨w, ?_, by simp [w]⟩
    apply hom_ext
    · have hf : b ≫ e = a ≫ fst B Z := by
        simpa using congrArg (fun k ↦ k ≫ fst B P) hab.symm
      simp [w, ← Category.assoc, hf]
    · simp [w]

private lemma partial_family_mono (c : Subobject.Classifier E) (B : E) :
    ∃ (P N : E) (r : N ⟶ P) (_ : Mono r) (e : N ⟶ B)
      (i : P ⟶ (ihom B).obj c.Ω) (_ : Mono i),
      IsPullback (lift e r) (c.χ₀ N)
        ((B ◁ i) ≫ (ihom.ev B).app c.Ω) c.truth ∧
      (∀ {Z : E} (t : Z ⟶ (ihom B).obj c.Ω),
        (∀ {W : E} (a b : W ⟶ pullback ((ihom.ev B).app c.Ω) c.truth)
          (z : W ⟶ Z),
          a ≫ pullback.fst _ _ ≫ snd B _ = z ≫ t →
          b ≫ pullback.fst _ _ ≫ snd B _ = z ≫ t →
          a ≫ pullback.fst _ _ ≫ fst B _ = b ≫ pullback.fst _ _ ≫ fst B _) →
        ∃ h : Z ⟶ P, h ≫ i = t) := by
  let Q := (ihom B).obj c.Ω
  let ev : B ⊗ Q ⟶ c.Ω := (ihom.ev B).app c.Ω
  let M := pullback ev c.truth
  let m : M ⟶ B ⊗ Q := pullback.fst ev c.truth
  let q : M ⟶ Q := m ≫ snd B Q
  let b : M ⟶ B := m ≫ fst B Q
  let S := pullback q q
  let s₁ : S ⟶ M := pullback.fst q q
  let s₂ : S ⟶ M := pullback.snd q q
  let j : S ⟶ (B ⊗ B) ⊗ Q := lift (lift (s₁ ≫ b) (s₂ ≫ b)) (s₁ ≫ q)
  have hj : Mono j := by
    constructor
    intro W a a' haa
    have h₁ : a ≫ s₁ ≫ b = a' ≫ s₁ ≫ b := by
      simpa [j] using congrArg (fun k ↦ k ≫ fst (B ⊗ B) Q ≫ fst B B) haa
    have h₂ : a ≫ s₂ ≫ b = a' ≫ s₂ ≫ b := by
      simpa [j] using congrArg (fun k ↦ k ≫ fst (B ⊗ B) Q ≫ snd B B) haa
    have hq : a ≫ s₁ ≫ q = a' ≫ s₁ ≫ q := by
      simpa [j] using congrArg (fun k ↦ k ≫ snd (B ⊗ B) Q) haa
    apply pullback.hom_ext
    · apply (cancel_mono m).1
      apply hom_ext
      · simpa [s₁, b, Category.assoc] using h₁
      · simpa [s₁, q, Category.assoc] using hq
    · apply (cancel_mono m).1
      apply hom_ext
      · simpa [s₂, b, Category.assoc] using h₂
      · have hq₂ : (a ≫ s₂) ≫ q = (a' ≫ s₂) ≫ q := by
          simpa only [Category.assoc, s₁, s₂, pullback.condition] using hq
        simpa [s₂, q, Category.assoc] using hq₂
  obtain ⟨P, i, hi, hc, hu⟩ := family_equalizer c j (s₁ ≫ b) (s₂ ≫ b)
  let N := pullback q i
  let n : N ⟶ M := pullback.fst q i
  let r : N ⟶ P := pullback.snd q i
  have hr : Mono r := by
    constructor
    intro W a a' haa
    have hq : (a ≫ n) ≫ q = (a' ≫ n) ≫ q := by
      simpa [n, r, Category.assoc, pullback.condition] using congrArg (fun k ↦ k ≫ i) haa
    let z : W ⟶ S := pullback.lift (a ≫ n) (a' ≫ n) hq
    have hb : (a ≫ n) ≫ b = (a' ≫ n) ≫ b := by
      have hz : z ≫ j ≫ snd (B ⊗ B) Q = (a ≫ r) ≫ i := by
        simp only [z, j, Category.assoc, lift_snd, s₁, pullback.lift_fst_assoc]
        simpa [n, r, Category.assoc] using
          congrArg (fun k ↦ a ≫ k) (pullback.condition (f := q) (g := i))
      simpa [z, s₁, s₂, Category.assoc] using hc z (a ≫ r) hz
    apply pullback.hom_ext
    · apply (cancel_mono m).1
      apply hom_ext
      · simpa [n, b, Category.assoc] using hb
      · simpa [n, q, Category.assoc] using hq
    · exact haa
  refine ⟨P, N, r, hr, n ≫ b, i, hi, ?_, ?_⟩
  · have hn : lift (n ≫ b) r ≫ (B ◁ i) = n ≫ m := by
      apply hom_ext <;> simp [b, q, n, r, Category.assoc, pullback.condition]
    have hm : IsPullback m (c.χ₀ M) ev c.truth := by
      have h₀ : pullback.snd ev c.truth = c.χ₀ M := c.isTerminalΩ₀.hom_ext _ _
      simpa [m, h₀] using IsPullback.of_hasPullback ev c.truth
    have hg := graph_pullback (IsPullback.of_hasPullback q i) b
    have hbm : lift b q = m := by apply hom_ext <;> simp [b, q]
    have h : IsPullback (lift (n ≫ b) r) n (B ◁ i) m := by
      simpa [n, r, hbm] using hg
    have h₀ : n ≫ c.χ₀ M = c.χ₀ N := c.isTerminalΩ₀.hom_ext _ _
    simpa [h₀] using h.paste_vert hm
  · intro Z t ht
    apply hu t
    intro W z a hza
    have h₁ : (z ≫ s₁) ≫ q = a ≫ t := by simpa [j] using hza
    have h₂ : (z ≫ s₂) ≫ q = a ≫ t := by
      simpa only [Category.assoc, s₁, s₂, pullback.condition] using h₁
    simpa [b, Category.assoc] using ht (z ≫ s₁) (z ≫ s₂) a h₁ h₂

omit [HasFiniteLimits E] [MonoidalClosed E] in
private lemma of_graph_pullback {D N Z P B : E} {f : D ⟶ B} {m : D ⟶ Z}
    {d : D ⟶ N} {r : N ⟶ P} {h : Z ⟶ P} {e : N ⟶ B}
    (sq : IsPullback (lift f m) d (B ◁ h) (lift e r)) : IsPullback d m r h := by
  have he : d ≫ e = f := by
    simpa using congrArg (fun k ↦ k ≫ fst B P) sq.w.symm
  have hw : d ≫ r = m ≫ h := by
    simpa using congrArg (fun k ↦ k ≫ snd B P) sq.w.symm
  refine IsPullback.mk' hw ?_ ?_
  · intro W a b hd hm
    apply sq.hom_ext _ hd
    apply hom_ext <;> simp [← he, ← Category.assoc, hd, hm]
  · intro W a b hab
    have hprod : lift (a ≫ e) b ≫ (B ◁ h) = a ≫ lift e r := by
      apply hom_ext <;> simp [hab]
    let w := sq.lift (lift (a ≫ e) b) a hprod
    refine ⟨w, by simp [w], ?_⟩
    have hw := sq.lift_fst (lift (a ≫ e) b) a hprod
    simpa [w] using congrArg (fun k ↦ k ≫ snd B Z) hw

private lemma partial_map_classifier (c : Subobject.Classifier E) (B : E) :
    ∃ (P N : E) (r : N ⟶ P) (_ : Mono r) (e : N ⟶ B),
      ∀ {D Z : E} (m : D ⟶ Z) [Mono m] (f : D ⟶ B),
        ∃! h : Z ⟶ P, ∃ d : D ⟶ N, IsPullback d m r h ∧ d ≫ e = f := by
  obtain ⟨P, N, r, hr, e, i, hi, hpb, hu⟩ := partial_family_mono c B
  let ev := (ihom.ev B).app c.Ω
  let n : N ⟶ B ⊗ P := lift e r
  have hn : Mono n := mono_of_mono_fac (lift_snd e r)
  refine ⟨P, N, r, hr, e, ?_⟩
  intro D Z m hm f
  let g : D ⟶ B ⊗ Z := lift f m
  have hg : Mono g := mono_of_mono_fac (lift_snd f m)
  let t : Z ⟶ (ihom B).obj c.Ω := curry (c.χ g)
  have ht : (B ◁ t) ≫ ev = c.χ g := uncurry_curry (c.χ g)
  obtain ⟨h, hhi⟩ := hu t (by
    intro W a b z ha hb
    let μ := pullback.fst ev c.truth
    let a' : W ⟶ B ⊗ Z := lift (a ≫ μ ≫ fst B _) z
    let b' : W ⟶ B ⊗ Z := lift (b ≫ μ ≫ fst B _) z
    have hap : a' ≫ (B ◁ t) = a ≫ μ := by
      apply hom_ext
      · simp [a']
      · simpa [a', μ] using ha.symm
    have hbp : b' ≫ (B ◁ t) = b ≫ μ := by
      apply hom_ext
      · simp [b']
      · simpa [b', μ] using hb.symm
    have hχa : a' ≫ c.χ g = c.χ₀ W ≫ c.truth := by
      rw [← ht, ← Category.assoc, hap]
      have h₀ : a ≫ pullback.snd ev c.truth = c.χ₀ W := c.isTerminalΩ₀.hom_ext _ _
      change (a ≫ pullback.fst ev c.truth) ≫ ev = c.χ₀ W ≫ c.truth
      rw [Category.assoc, pullback.condition, ← Category.assoc, h₀]
    have hχb : b' ≫ c.χ g = c.χ₀ W ≫ c.truth := by
      rw [← ht, ← Category.assoc, hbp]
      have h₀ : b ≫ pullback.snd ev c.truth = c.χ₀ W := c.isTerminalΩ₀.hom_ext _ _
      change (b ≫ pullback.fst ev c.truth) ≫ ev = c.χ₀ W ≫ c.truth
      rw [Category.assoc, pullback.condition, ← Category.assoc, h₀]
    let a₀ := (c.isPullback g).lift a' (c.χ₀ W) hχa
    let b₀ := (c.isPullback g).lift b' (c.χ₀ W) hχb
    have ham : a₀ ≫ m = z := by
      simpa [g, a'] using congrArg (fun k ↦ k ≫ snd B Z)
        ((c.isPullback g).lift_fst a' (c.χ₀ W) hχa)
    have hbm : b₀ ≫ m = z := by
      simpa [g, b'] using congrArg (fun k ↦ k ≫ snd B Z)
        ((c.isPullback g).lift_fst b' (c.χ₀ W) hχb)
    have hab : a₀ = b₀ := (cancel_mono m).1 (ham.trans hbm.symm)
    have haf : a₀ ≫ f = a ≫ μ ≫ fst B _ := by
      simpa [g, a'] using congrArg (fun k ↦ k ≫ fst B Z)
        ((c.isPullback g).lift_fst a' (c.χ₀ W) hχa)
    have hbf : b₀ ≫ f = b ≫ μ ≫ fst B _ := by
      simpa [g, b'] using congrArg (fun k ↦ k ≫ fst B Z)
        ((c.isPullback g).lift_fst b' (c.χ₀ W) hχb)
    exact haf.symm.trans ((congrArg (fun k ↦ k ≫ f) hab).trans hbf))
  have hh : (B ◁ h) ≫ ((B ◁ i) ≫ ev) = c.χ g := by
    rw [← Category.assoc, ← whiskerLeft_comp, hhi, ht]
  let a : D ⟶ B ⊗ P := lift f (m ≫ h)
  have ha : a ≫ ((B ◁ i) ≫ ev) = c.χ₀ D ≫ c.truth := by
    have hag : g ≫ (B ◁ h) = a := by apply hom_ext <;> simp [g, a]
    rw [← hag, Category.assoc, hh]
    exact (c.isPullback g).w
  let d : D ⟶ N := hpb.lift a (c.χ₀ D) ha
  have hdn : d ≫ n = a := hpb.lift_fst a (c.χ₀ D) ha
  have hde : d ≫ e = f := by simpa [n, a] using congrArg (fun k ↦ k ≫ fst B P) hdn
  have hd : IsPullback g d (B ◁ h) n := by
    have h₀ : d ≫ c.χ₀ N = c.χ₀ D := c.isTerminalΩ₀.hom_ext _ _
    have hfull : IsPullback g (d ≫ c.χ₀ N) ((B ◁ h) ≫ ((B ◁ i) ≫ ev)) c.truth := by
      simpa [h₀, hh] using c.isPullback g
    apply hfull.of_bot _ hpb
    simpa [n, g, a] using hdn.symm
  have hbase : IsPullback d m r h := of_graph_pullback hd
  refine ⟨h, ⟨d, hbase, hde⟩, ?_⟩
  intro h' hh'
  obtain ⟨d', hd', he'⟩ := hh'
  have hgraph : IsPullback g d' (B ◁ h') n := by
    simpa [g, n, he'] using graph_pullback hd' e
  have hfull := hgraph.paste_vert hpb
  have hχ : (B ◁ h') ≫ ((B ◁ i) ≫ ev) = c.χ g := by
    apply c.uniq g (χ₀' := d' ≫ c.χ₀ N)
    exact hfull
  apply (cancel_mono i).1
  rw [hhi]
  apply uncurry_injective
  change uncurry (h' ≫ i) = uncurry (curry (c.χ g))
  rw [uncurry_eq, uncurry_curry, whiskerLeft_comp, Category.assoc]
  exact hχ

omit [MonoidalClosed E] in
private lemma pullback_lift_mono {A Z X : E} (a : A ⟶ X) (z : Z ⟶ X) :
    Mono (lift (pullback.fst a z) (pullback.snd a z)) := by
  constructor
  intro W f g h
  apply pullback.hom_ext
  · simpa using congrArg (fun k ↦ k ≫ fst A Z) h
  · simpa using congrArg (fun k ↦ k ≫ snd A Z) h

omit [MonoidalClosed E] in
private lemma pullback_whisker_isPullback {A X Z Z' : E} (a : A ⟶ X) (z : Z ⟶ X) (z' : Z' ⟶ X)
    (s : Z ⟶ Z') (hs : s ≫ z' = z) :
    IsPullback (pullback.lift (pullback.fst a z) (pullback.snd a z ≫ s)
        (by simp [hs, pullback.condition]))
      (lift (pullback.fst a z) (pullback.snd a z))
      (lift (pullback.fst a z') (pullback.snd a z')) (A ◁ s) := by
  refine IsPullback.mk' (by apply hom_ext <;> simp) ?_ ?_
  · intro W f g _ h
    apply pullback.hom_ext
    · simpa using congrArg (fun k ↦ k ≫ fst A Z) h
    · simpa using congrArg (fun k ↦ k ≫ snd A Z) h
  · intro W f g hfg
    have h₁ : f ≫ pullback.fst a z' = g ≫ fst A Z := by
      simpa using congrArg (fun k ↦ k ≫ fst A Z') hfg
    have h₂ : f ≫ pullback.snd a z' = g ≫ snd A Z ≫ s := by
      simpa using congrArg (fun k ↦ k ≫ snd A Z') hfg
    have hw : (g ≫ fst A Z) ≫ a = (g ≫ snd A Z) ≫ z := by
      rw [← h₁, ← hs, Category.assoc, pullback.condition, ← Category.assoc, h₂]
      simp
    refine ⟨pullback.lift _ _ hw, ?_, ?_⟩
    · apply pullback.hom_ext <;> simp [h₁, h₂]
    · apply hom_ext <;> simp

omit [HasFiniteLimits E] in
private lemma whisker_curry {A Z Y W : E} (y : Z ⟶ Y) (φ : A ⊗ Y ⟶ W) :
    uncurry (y ≫ curry φ) = (A ◁ y) ≫ φ := by
  rw [uncurry_natural_left, uncurry_curry]

omit [HasFiniteLimits E] in
private lemma whisker_curry_ev {A Z W : E} (φ : A ⊗ Z ⟶ W) :
    (A ◁ curry φ) ≫ (ihom.ev A).app W = φ := by
  rw [← uncurry_eq, uncurry_curry]

omit [HasFiniteLimits E] in
private lemma curry_whisker_ev {A Z W : E} (k : Z ⟶ (ihom A).obj W) :
    curry ((A ◁ k) ≫ (ihom.ev A).app W) = k := by
  rw [← uncurry_eq, curry_uncurry]

attribute [local instance] Over.cartesianMonoidalCategory in
private lemma slice_exp (c : Subobject.Classifier E) {X : E} (A B : Over X) :
    ∃ (R : Over X) (u : A ⊗ R ⟶ B), ∀ (Z : Over X) (g : A ⊗ Z ⟶ B),
      ∃! h : Z ⟶ R, A ◁ h ≫ u = g := by
  obtain ⟨P, N, r, hr, e, hP⟩ := partial_map_classifier c B.left
  obtain ⟨P', N', r', hr', e', hP'⟩ := partial_map_classifier c X
  obtain ⟨pβ, ⟨dβ, hβ, hdβ⟩, -⟩ := hP' r (e ≫ B.hom)
  let a := A.hom
  let Q := (ihom A.left).obj P
  let ev : A.left ⊗ Q ⟶ P := (ihom.ev A.left).app P
  have hmY := pullback_lift_mono a (fst X Q)
  obtain ⟨κ, ⟨dκ, hκ, hdκ⟩, -⟩ :=
    hP' (lift (pullback.fst a (fst X Q)) (pullback.snd a (fst X Q)))
      (pullback.fst a (fst X Q) ≫ a)
  let u₁ : X ⊗ Q ⟶ (ihom A.left).obj P' := curry ((A.left ◁ snd X Q) ≫ ev ≫ pβ)
  let u₂ : X ⊗ Q ⟶ (ihom A.left).obj P' := curry κ
  let ι := equalizer.ι u₁ u₂
  let ρ : equalizer u₁ u₂ ⟶ X := ι ≫ fst X Q
  let Φ : A.left ⊗ equalizer u₁ u₂ ⟶ P := (A.left ◁ (ι ≫ snd X Q)) ≫ ev
  have hΦ : Φ ≫ pβ = (A.left ◁ ι) ≫ κ := by
    rw [← whisker_curry]
    simp only [Φ, whiskerLeft_comp, Category.assoc]
    rw [← whisker_curry ι ((A.left ◁ snd X Q) ≫ ev ≫ pβ)]
    exact congrArg uncurry (equalizer.condition u₁ u₂)
  have hR := (pullback_whisker_isPullback a ρ (fst X Q) ι rfl).paste_horiz hκ
  rw [← hΦ] at hR
  have hd₀ := IsPullback.of_right' hR hβ
  set d₀ := hβ.lift _ _ _ with hd₀def
  have hd₀β : d₀ ≫ dβ = _ := hβ.lift_fst _ _ _
  let uE : pullback a ρ ⟶ B.left := d₀ ≫ e
  have huE : uE ≫ B.hom = pullback.fst a ρ ≫ a := by
    simp only [uE, Category.assoc, ← hdβ]
    rw [← Category.assoc d₀, hd₀β, Category.assoc, hdκ]
    simp
  let Rr : Over X := Over.mk ρ
  let u : A ⊗ Rr ⟶ B := Over.homMk uE huE
  have key : ∀ {Z : E} (ζ : Z ⟶ X) (h : Z ⟶ equalizer u₁ u₂) (hh : h ≫ ρ = ζ),
      IsPullback (pullback.lift (pullback.fst a ζ) (pullback.snd a ζ ≫ h)
          (by simp [← hh, pullback.condition]) ≫ d₀)
        (lift (pullback.fst a ζ) (pullback.snd a ζ)) r
        ((A.left ◁ (h ≫ ι ≫ snd X Q)) ≫ ev) := by
    intro Z ζ h hh
    have := (pullback_whisker_isPullback a ζ ρ h hh).paste_horiz hd₀
    simpa [Φ, Category.assoc] using this
  have hleft : ∀ {Z : Over X} (h : Z ⟶ Rr), (A ◁ h).left =
      pullback.lift (pullback.fst a Z.hom) (pullback.snd a Z.hom ≫ h.left)
        (by simp [a, pullback.condition]) := by
    intro Z h
    apply pullback.hom_ext <;> simp [a]
  refine ⟨Rr, u, ?_⟩
  intro Z g
  have hmZ := pullback_lift_mono a Z.hom
  have hg : g.left ≫ B.hom = pullback.fst a Z.hom ≫ a := Over.w g
  obtain ⟨φg, ⟨dg, hdg, hdge⟩, hφu⟩ :=
    hP (lift (pullback.fst a Z.hom) (pullback.snd a Z.hom)) (g.left : pullback a Z.hom ⟶ B.left)
  let t : Z.left ⟶ Q := curry φg
  let y : Z.left ⟶ X ⊗ Q := lift Z.hom t
  have hy : y ≫ u₁ = y ≫ u₂ := by
    apply uncurry_injective
    rw [whisker_curry, whisker_curry]
    have e₁ : (A.left ◁ y) ≫ (A.left ◁ snd X Q) ≫ ev ≫ pβ = φg ≫ pβ := by
      rw [← Category.assoc, ← whiskerLeft_comp, lift_snd, ← Category.assoc,
        whisker_curry_ev]
    rw [e₁]
    have s₁ := hdg.paste_horiz hβ
    have s₂ := (pullback_whisker_isPullback a Z.hom (fst X Q) y (lift_fst _ _)).paste_horiz hκ
    exact (hP' _ (pullback.fst a Z.hom ≫ a)).unique
      ⟨_, s₁, by rw [Category.assoc, hdβ, ← Category.assoc, hdge, hg]⟩
      ⟨_, s₂, by simp [hdκ]⟩
  let h : Z.left ⟶ equalizer u₁ u₂ := equalizer.lift y hy
  have hh : h ≫ ρ = Z.hom := by simp [h, ρ, y, ι]
  have hhs : h ≫ ι ≫ snd X Q = t := by simp [h, ι, y]
  refine ⟨Over.homMk h hh, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    rw [Over.comp_left, hleft]
    have hk := key Z.hom h hh
    rw [hhs, whisker_curry_ev] at hk
    have hd : _ = dg := (cancel_mono r).1 (hk.w.trans hdg.w.symm)
    simp only [Over.homMk_left, u, uE]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) hd).trans hdge)
  · intro h' hh'
    apply Over.OverMorphism.ext
    have hw' : h'.left ≫ ρ = Z.hom := Over.w h'
    have hk := key Z.hom h'.left hw'
    have he' : (A ◁ h' ≫ u).left = g.left := by rw [hh']
    rw [Over.comp_left, hleft] at he'
    have hcl : (A.left ◁ (h'.left ≫ ι ≫ snd X Q)) ≫ ev = φg :=
      hφu _ ⟨_, hk, (Category.assoc _ _ _).trans he'⟩
    have hs' : h'.left ≫ ι ≫ snd X Q = t := by
      rw [← curry_whisker_ev (h'.left ≫ ι ≫ snd X Q), hcl]
    have hι : h'.left ≫ ι = h ≫ ι := by
      apply hom_ext
      · simpa [ρ, hh] using hw'
      · simpa [Category.assoc] using hs'.trans hhs.symm
    exact (cancel_mono ι).1 hι

end CartesianClosed

section Closedness

variable {C : Type*} [Category C] [MonoidalCategory C]

open MonoidalCategory

private lemma closed_of_rep (A : C)
    (H : ∀ B : C, ∃ (R : C) (u : A ⊗ R ⟶ B), ∀ (Z : C) (g : A ⊗ Z ⟶ B),
      ∃! h : Z ⟶ R, A ◁ h ≫ u = g) : Nonempty (Closed A) :=
  let R : C → C := fun B ↦ (H B).choose
  let u : ∀ B, A ⊗ R B ⟶ B := fun B ↦ (H B).choose_spec.choose
  have hu : ∀ B Z (g : A ⊗ Z ⟶ B), ∃! h : Z ⟶ R B, A ◁ h ≫ u B = g :=
    fun B ↦ (H B).choose_spec.choose_spec
  let e : ∀ Z B, ((tensorLeft A).obj Z ⟶ B) ≃ (Z ⟶ R B) := fun Z B ↦
    { toFun := fun g ↦ (hu B Z g).choose
      invFun := fun h ↦ A ◁ h ≫ u B
      left_inv := fun g ↦ (hu B Z g).choose_spec.1
      right_inv := fun h ↦ ((hu B Z _).choose_spec.2 h rfl).symm }
  have he : ∀ Z' Z B (f : Z' ⟶ Z) (g : (tensorLeft A).obj Z ⟶ B),
      e Z' B ((tensorLeft A).map f ≫ g) = f ≫ e Z B g := by
    intro Z' Z B f g
    refine ((hu B Z' _).choose_spec.2 _ ?_).symm
    change A ◁ (f ≫ (hu B Z g).choose) ≫ u B = A ◁ f ≫ g
    rw [whiskerLeft_comp, Category.assoc, (hu B Z g).choose_spec.1]
  ⟨⟨Adjunction.rightAdjointOfEquiv e he, Adjunction.adjunctionOfEquivRight e he⟩⟩

end Closedness

end Helpers

/-- **Fundamental theorem of topos theory.** If $E$ is an elementary topos and $X$ is an object
of $E$, then the slice category $E/X$ of objects of $E$ over $X$ is again an elementary topos.

Source: F. W. Lawvere & M. Tierney (elementary topos, 1970); see S. Mac Lane & I.
Moerdijk, *Sheaves in Geometry and Logic*, IV.7. Knill, *Some fundamental theorems in mathematics*,
§54. Via leanprover/lean-eval@38361be, problem `fundamental_topos_theory`. -/
public theorem fundamental_topos_theory {E : Type*} [Category E]
    (hE : IsTopos E) (X : E) : IsTopos (Over X)
    := by
  obtain ⟨hlim, cm, hclosed, hclassifier⟩ := hE
  let : HasFiniteLimits E := hlim
  let : CartesianMonoidalCategory E := cm
  let : HasSubobjectClassifier E := hclassifier
  let : MonoidalClosed E := hclosed.some
  refine ⟨inferInstance, Over.cartesianMonoidalCategory X, ?_,
    slice_hasSubobjectClassifier X⟩
  obtain ⟨c⟩ := hclassifier.exists_classifier
  let : MonoidalCategory (Over X) := (Over.cartesianMonoidalCategory X).toMonoidalCategory
  exact ⟨{ closed := fun A ↦ (closed_of_rep A (slice_exp c A)).some }⟩

end ToposTheory

end MathlibExt.CategoryTheory.FundamentalToposWanted
